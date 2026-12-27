import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138554169589866) (lf 155655) (lf 155655)) (lf 62126769446957) (lf 51133398229021) (lf 3408193)) (node (lf 43432789794823) (lf 68723839311925) (lf 1908841) (lf 3342709)) (node (lf 120407060603027) (lf 129206375243915) (lf 132506990543024) (lf 131951865233436)) (node (lf 56628003282983) (lf 8265082710607389065360) (lf 1139544861982818492) (lf 827450))) (node (node (lf 4764917767) (lf 3825639475) (lf 139103322218709) (lf 3162443)) (node (lf 1204243) (lf 811075) (lf 136905372803241) (lf 3383707)) (node (lf 18144022454287) (lf 15906480331) (lf 134156727894226) (lf 16107044894)) (node (lf 11879653543) (lf 1089990970819895442) (lf 3490065) (lf 16643981376))) (node (node (lf 1812045835) (lf 1515687) (lf 193520556802080) (lf 3539291)) (node (lf 7748434236364146507923) (lf 15503843527) (lf 62129722712141) (lf 136349106503696)) (node (lf 53328528777241) (lf 936862535504150670) (lf 139104933028053) (lf 15033720928)) (node (lf 90068884478223274941366282) (lf 1728663) (lf 3490079) (lf 131955220676686))) (node (node (lf 9887797121271134789642) (lf 33539064487963) (lf 958565) (lf 3359083)) (node (lf 10330428900450345598996) (lf 15638077641) (lf 132507057627309) (lf 16107044888)) (node (lf 1368227) (lf 62128917192721) (lf 16712114409) (lf 548910)) (node (lf 12684992653) (lf 1558296054712582170) (lf 3408175) (lf 133055940280416)))) (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 132503030800529) (lf 68725987057741) (lf 3522881)) (node (lf 79174434898054) (lf 139100905971869) (lf 66528037642313) (lf 3309943)) (node (lf 119857237680266) (lf 129207314768011) (lf 7852679267) (lf 286750)) (node (lf 15503532199) (lf 50033483997203) (lf 3227907) (lf 16241279034))) (node (node (lf 11208351879) (lf 3825639445) (lf 139103322218653) (lf 3359055)) (node (lf 5570224147) (lf 1679561) (lf 59930564976683) (lf 9664053264)) (node (lf 1318945) (lf 14027432077) (lf 2007157) (lf 376867)) (node (lf 11879653513) (lf 6241820693) (lf 3375385) (lf 15033172035))) (node (node (lf 2885902347) (lf 1368215) (lf 123709890896033) (lf 3440993)) (node (lf 99516339626131) (lf 1035941177416278150) (lf 68727060930605) (lf 286744)) (node (lf 35736342700049) (lf 1712209) (lf 1117027414004367540) (lf 15704342563)) (node (lf 1417261) (lf 2040021) (lf 3227941) (lf 123159932829786))) (node (node (lf 112710479093899) (lf 1414163272302936090) (lf 7047274535) (lf 3539307)) (node (lf 17044376608779) (lf 1663051) (lf 1135039063399170220) (lf 10469228572)) (node (lf 434211) (lf 123709085573321) (lf 2072701) (lf 827438)) (node (lf 1360113478899417126) (lf 120960977617098) (lf 3162419) (lf 16107044965)))) (node (node (node (lf 1335443) (lf 63225878454323) (lf 123709890977997) (lf 3227973)) (node (lf 82209907429036952849072136) (lf 35738222010417) (lf 108807751456828358694338600) (lf 3187075)) (node (lf 103914654638235) (lf 1679437) (lf 7718330451) (lf 524318)) (node (lf 3288670247) (lf 16309199059) (lf 3350935) (lf 13825065024))) (node (node (lf 13356032135) (lf 16443154611) (lf 8265136760400524181660) (lf 3539279)) (node (lf 10403094675) (lf 1630279) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 68727597867061) (lf 524323)) (node (lf 15637749897) (lf 14295916693) (lf 3277083) (lf 16241279043))) (node (node (lf 13624254603) (lf 66524816023605) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 17044108140563) (lf 4899528713) (lf 139104396091627) (lf 524312)) (node (lf 123705863938193) (lf 62127843434569) (lf 991335) (lf 16241279011)) (node (lf 4094042157) (lf 16711950549) (lf 3162407) (lf 131956025983066))) (node (node (lf 1171471) (lf 35738222026797) (lf 128108608643271) (lf 3285391)) (node (lf 32437673615379) (lf 99739700883462732043010058) (lf 1657386792527921200) (lf 10469457948)) (node (lf 1384611) (lf 123709085573265) (lf 1711436585126035516) (lf 16241279022)) (node (lf 1450033) (lf 120410617757850) (lf 3359035) (lf 128658296356966)))) (node (node (node (lf 1543626759) (lf 16308936883) (lf 121510733455517) (lf 3211591)) (node (lf 7674638247921714299016) (lf 1441187618644951072) (lf 136904835915977) (lf 3416479)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 134706483716307) (lf 15033171998)) (node (lf 3825606697) (lf 16309248211) (lf 3383707) (lf 15435874368))) (node (node (lf 9740205152083120300038) (lf 16443220149) (lf 9298167940976408625308) (lf 3359067)) (node (lf 12013723795) (lf 12027736542807803314182) (lf 129758144315562) (lf 126453501706256)) (node (lf 35736342749201) (lf 1504246261309030414) (lf 136905641320629) (lf 13825761358)) (node (lf 32438747488267) (lf 16443482325) (lf 3359007) (lf 123159127523406))) (node (node (lf 11476885643) (lf 11511308765289616048152) (lf 133056612294818) (lf 3342691)) (node (lf 1237127) (lf 1646791) (lf 139104127639725) (lf 15033171992)) (node (lf 319523) (lf 62128917192781) (lf 8121131113) (lf 16912449571)) (node (lf 12684992683) (lf 51133398278171) (lf 3195179) (lf 15033213024))) (node (node (lf 43433863553039) (lf 68723570860085) (lf 127558852821158) (lf 3482023)) (node (lf 50031738740763) (lf 129206509478091) (lf 132507057660081) (lf 119857237147676)) (node (lf 1482921) (lf 132505178579089) (lf 139104597410012) (lf 548922)) (node (lf 62125695688745) (lf 68725987057755) (lf 3522875) (lf 138553901154406))))) (node (node (node (node (node (lf 155659) (lf 133057014022256) (lf 155659) (lf 155659)) (lf 62126769446953) (lf 68725718605853) (lf 3440961)) (node (lf 43433863667727) (lf 68723839311917) (lf 66528037642343) (lf 3162487)) (node (lf 120407060603019) (lf 129207314800843) (lf 132506722107568) (lf 133051376877596)) (node (lf 56628003266567) (lf 8855446076609772716176) (lf 3162371) (lf 15435874362))) (node (node (lf 9597689991) (lf 4094074931) (lf 123709890928797) (lf 3244363)) (node (lf 5570207763) (lf 630857) (lf 1117020816129196200) (lf 9663873040)) (node (lf 1288047087694594070) (lf 13758980237) (lf 134156727894194) (lf 16241279006)) (node (lf 11342766217) (lf 1744981) (lf 3522833) (lf 16912449600))) (node (node (lf 1812062219) (lf 1466535) (lf 1585320401323032608) (lf 3318163)) (node (lf 29139004497941) (lf 13893165191) (lf 62129722712109) (lf 138548129792016)) (node (lf 35736342732817) (lf 114363102478478) (lf 139104933028021) (lf 1335397)) (node (lf 90068884532266470469812234) (lf 1630359) (lf 3522847) (lf 133054732320846))) (node (node (lf 86321394720907) (lf 33539064422427) (lf 1892455) (lf 3391851)) (node (lf 10330428900450345598984) (lf 14027399305) (lf 139104127393965) (lf 16241279000)) (node (lf 1400995) (lf 123709085573325) (lf 16712114361) (lf 13825065006)) (node (lf 15906349229) (lf 1558295504352788506) (lf 3457327) (lf 136354475212896)))) (node (node (node (node (lf 1335431) (lf 138554706460786) (lf 1335431) (lf 1335431)) (lf 97318323159184) (lf 53332555702301) (lf 3547567)) (node (lf 113259295359110) (lf 139100905906333) (lf 66528037642281) (lf 3342711)) (node (lf 119857170497674) (lf 981897982156300426) (lf 7852679251) (lf 1335326)) (node (lf 15503515783) (lf 63228026183699) (lf 3260675) (lf 16643981370))) (node (node (lf 13355835527) (lf 7852204085) (lf 139103053717661) (lf 3408207)) (node (lf 3422773267) (lf 1745097) (lf 1630362445917470794) (lf 9664151568)) (node (lf 18144022470681) (lf 15906611405) (lf 68727597867123) (lf 1335342)) (node (lf 15637815465) (lf 1745107) (lf 3424537) (lf 15435874371))) (node (node (lf 5033385995) (lf 101167016493206) (lf 15101206689) (lf 3473761)) (node (lf 116560313360530) (lf 1646665) (lf 110016382146554406048989228) (lf 1335320)) (node (lf 53328528744465) (lf 53331750412365) (lf 1135041812513849524) (lf 15704809578)) (node (lf 3288703019) (lf 1843401) (lf 3260709) (lf 14630559834))) (node (node (lf 112710479126669) (lf 1414162721943142426) (lf 6913024071) (lf 3244397)) (node (lf 32437673631771) (lf 58829979639883) (lf 1974385) (lf 10469269532)) (node (lf 368681) (lf 132505178595529) (lf 1711436585663037532) (lf 15435874350)) (node (lf 1360113478899417102) (lf 990912328639266970) (lf 3309875) (lf 16241279077)))) (node (node (node (lf 89070240874630) (lf 63225878437907) (lf 139103322218715) (lf 3293509)) (node (lf 97317584773263) (lf 1441187618913452080) (lf 136905372803303) (lf 3219847)) (node (lf 103914654638221) (lf 6241755211) (lf 7718330419) (lf 548894)) (node (lf 3825541159) (lf 14295916691) (lf 3482023) (lf 14630469696))) (node (node (lf 7305658333200028598407) (lf 12685090997) (lf 9298167940976811344028) (lf 3162451)) (node (lf 12013707411) (lf 56630151028807) (lf 130307900334283) (lf 119856431841296)) (node (lf 18144022437905) (lf 1695823) (lf 112434528969722038816768052) (lf 1335360)) (node (lf 1400875) (lf 1810645) (lf 3375389) (lf 16643981379))) (node (node (lf 10403045515) (lf 35737953443865) (lf 133606435250403) (lf 3195235)) (node (lf 17044108140551) (lf 7047094345) (lf 132507057873101) (lf 548888)) (node (lf 10805805200) (lf 62128917192783) (lf 942183) (lf 16241680498)) (node (lf 7315267629) (lf 16711950537) (lf 3211559) (lf 133055537627226))) (node (node (lf 43431850270727) (lf 35738222026781) (lf 128108608643239) (lf 3375473)) (node (lf 50029859659795) (lf 99740291179273090748661770) (lf 1657386792527724592) (lf 10469507100)) (node (lf 1417379) (lf 132505178595473) (lf 139104664527069) (lf 16643981358)) (node (lf 35737416622125) (lf 1810525) (lf 3391803) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 16308920467) (lf 139103053766861) (lf 3342663)) (node (lf 7674638256168252850316) (lf 581699) (lf 136904835915945) (lf 3473789)) (node (lf 8117414157133615939724) (lf 7315496973) (lf 134706483716275) (lf 827422)) (node (lf 7046832169) (lf 14698569875) (lf 3178761) (lf 15704342592))) (node (node (lf 109962438189190) (lf 16443154581) (lf 1843297) (lf 3391835)) (node (lf 12013756563) (lf 13893181639) (lf 129207784521898) (lf 128652524994576)) (node (lf 53328528793617) (lf 1504245711217672206) (lf 139104664576213) (lf 14630469667)) (node (lf 58827831894059) (lf 14832803989) (lf 3408159) (lf 13825253454))) (node (node (lf 13624369291) (lf 16711622837) (lf 827491) (lf 3178857)) (node (lf 31337759301641) (lf 15638012103) (lf 130307900154029) (lf 827416)) (node (lf 352291) (lf 53331750395921) (lf 8121131065) (lf 16912769148)) (node (lf 15906218155) (lf 50033349713947) (lf 3244331) (lf 126458870415456))) (node (node (lf 25840603750411) (lf 68723570860077) (lf 1044962122311188646) (lf 3506545)) (node (lf 50031738707987) (lf 113813212455051) (lf 132506789224625) (lf 123155772080156)) (node (lf 1482925) (lf 132506252353737) (lf 139104597409980) (lf 13825065018)) (node (lf 35737416622097) (lf 53332555816989) (lf 3277117) (lf 131957099724906))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446929) (lf 68725987057749) (lf 3473729)) (node (lf 113809185431691) (lf 68723839311901) (lf 62129454243913) (lf 3211639)) (node (lf 85772310036618) (lf 120410416439435) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 10847144904496058220550) (lf 1728595) (lf 3187075) (lf 15704342586))) (node (node (lf 13355786375) (lf 7852171315) (lf 139103322218701) (lf 3293515)) (node (lf 1812127763) (lf 696393) (lf 1117024664621220008) (lf 85771570872336)) (node (lf 1288047087694594062) (lf 14832771277) (lf 134156727763122) (lf 16643981342)) (node (lf 15637749927) (lf 6241820755) (lf 3277077) (lf 13825065027))) (node (node (lf 2885804043) (lf 1466519) (lf 193520556703776) (lf 3375457)) (node (lf 46731190542357) (lf 127007486173319) (lf 68726792478765) (lf 10469212184)) (node (lf 53328528777233) (lf 114363102445710) (lf 139104664330421) (lf 15435874339)) (node (lf 129204227498123) (lf 14094483606) (lf 3178789) (lf 136353267253326))) (node (node (lf 95117487743115) (lf 1414163272303001642) (lf 7047274595) (lf 3457387)) (node (lf 10330428900450345582600) (lf 1908937) (lf 1080994218401956012) (lf 16643981336)) (node (lf 1466531) (lf 132505178595533) (lf 16712016057) (lf 14630469678)) (node (lf 15906218125) (lf 121510733373595) (lf 3506479) (lf 138553498501216)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 131953275011240) (lf 68725987057693) (lf 3178821)) (node (lf 1187857) (lf 103915929829532) (lf 62129453998121) (lf 3424633)) (node (lf 85837127663781805736280084) (lf 1053955576194228362) (lf 7852679219) (lf 376862)) (node (lf 1035920284480454790) (lf 12470512450370236071954) (lf 3293443) (lf 16912449594))) (node (node (lf 11208417415) (lf 4094074901) (lf 139103053652125) (lf 3457359)) (node (lf 5570256915) (lf 1745101) (lf 1630362445917470762) (lf 9664200720)) (node (lf 18144022470673) (lf 14832738445) (lf 68727329415221) (lf 475171)) (node (lf 12416524425) (lf 14832804051) (lf 3522841) (lf 15704342595))) (node (node (lf 10403029131) (lf 1515577) (lf 123709823778976) (lf 3490145)) (node (lf 116560313417877) (lf 5436416071) (lf 110016824868412175078228012) (lf 376856)) (node (lf 53330676293657) (lf 62127843434573) (lf 1135043461982617780) (lf 16107044899)) (node (lf 4094009387) (lf 2040033) (lf 3309861) (lf 126458467762266))) (node (node (lf 112711552868493) (lf 1548349) (lf 6913024039) (lf 3260781)) (node (lf 50029859676187) (lf 50033081278475) (lf 62129722695761) (lf 10940022812)) (node (lf 434217) (lf 114912858284177) (lf 1711436585663037500) (lf 15704342574)) (node (lf 1360113478899384334) (lf 120960977617050) (lf 3326259) (lf 16643981413)))) (node (node (node (lf 1543577607) (lf 11289920812058490978322) (lf 123709890977949) (lf 3342661)) (node (lf 6493974569610265067656) (lf 1441187618913452064) (lf 132506789404873) (lf 3375485)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 7718199347) (lf 13825064990)) (node (lf 2751782921) (lf 133605361361107) (lf 3514795) (lf 15033172032))) (node (node (lf 13745036271623) (lf 12416622741) (lf 9298167940976811278492) (lf 3277139)) (node (lf 14161191059) (lf 43435608825863) (lf 129758144512202) (lf 123154966773776)) (node (lf 35736342749209) (lf 1504246261309063238) (lf 139104933028083) (lf 1335363)) (node (lf 32438747504683) (lf 2007253) (lf 3391773) (lf 16912449603))) (node (node (lf 11476787339) (lf 66524816023593) (lf 128658297348258) (lf 3260771)) (node (lf 1252013892092182534) (lf 12101532530700077023240) (lf 132507057873069) (lf 13825064984)) (node (lf 15033704604) (lf 53331750412305) (lf 205616728391782) (lf 16643981347)) (node (lf 7315365933) (lf 136354475966664) (lf 3309863) (lf 136354072559706))) (node (node (lf 25840603766799) (lf 68723839311931) (lf 127008828350631) (lf 3408241)) (node (lf 32437673615371) (lf 99740291233316286277107722) (lf 1657386792259289136) (lf 10469531676)) (node (lf 1482915) (lf 132506252353741) (lf 139104664395965) (lf 16912449582)) (node (lf 62125695688749) (lf 53332555817045) (lf 3473723) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 1089970077883973778) (lf 121510733389981) (lf 3375433)) (node (lf 7674638256168252850312) (lf 614467) (lf 128108608430249) (lf 3506557)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 134706483585203) (lf 15435874334)) (node (lf 3825541129) (lf 16309182611) (lf 3178765) (lf 16107044928))) (node (node (lf 109962438246537) (lf 9002857885867424759956) (lf 53332555735073) (lf 3473755)) (node (lf 14161240211) (lf 127007486189767) (lf 1941613) (lf 131951059927056)) (node (lf 53330676293663) (lf 113813078204559) (lf 139104664576181) (lf 14631067738)) (node (lf 58827831861259) (lf 16443416725) (lf 3440927) (lf 126457662455886))) (node (node (lf 13624500363) (lf 16711622825) (lf 860261) (lf 3309929)) (node (lf 31337759285257) (lf 13490512009) (lf 139104396091597) (lf 15435874328)) (node (lf 417827) (lf 62128917192777) (lf 8121032761) (lf 475182)) (node (lf 12685025453) (lf 1558296054712647754) (lf 3309867) (lf 128657893703776))) (node (node (lf 43432789794827) (lf 68723570860061) (lf 127558852591782) (lf 3539313)) (node (lf 50031738707979) (lf 129207314784459) (lf 132506990739664) (lf 126454307012636)) (node (lf 98967590600866) (lf 132505178546321) (lf 139104597278908) (lf 14630469690)) (node (lf 62126769446959) (lf 68725718605909) (lf 3350935) (lf 133056611369066))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 132503030833297) (lf 53332555767837) (lf 3506497)) (node (lf 113809185431687) (lf 95509714816837451367415836) (lf 62129454243881) (lf 3252619)) (node (lf 119857237680274) (lf 129206509461643) (lf 1990771) (lf 138548935098396)) (node (lf 11342766215) (lf 63228026200147) (lf 3195139) (lf 16107044922))) (node (node (lf 10134610055) (lf 4094107701) (lf 123709890863261) (lf 3342667)) (node (lf 3422740499) (lf 11953940565911115726914) (lf 1925227) (lf 9663922192)) (node (lf 1288047087694561294) (lf 15906513101) (lf 133605831098546) (lf 16912449566)) (node (lf 12416589993) (lf 7852433491) (lf 3277079) (lf 14630469699))) (node (node (lf 5033287691) (lf 12013854871) (lf 15101305041) (lf 3408225)) (node (lf 10182981059645553156114) (lf 15503777927) (lf 68727060930637) (lf 245784)) (node (lf 53330676293661) (lf 113813011087502) (lf 1135043461982863540) (lf 15436374118)) (node (lf 94569476931722) (lf 1843413) (lf 3195173) (lf 138552290541646))) (node (node (lf 112709673787531) (lf 1414163272303001626) (lf 7047274567) (lf 3506539)) (node (lf 1269787) (lf 15638012041) (lf 1135037413930401964) (lf 16912449560)) (node (lf 1859747) (lf 114912858316945) (lf 136905574121656) (lf 15033172014)) (node (lf 26941189349391) (lf 120410684874907) (lf 3522863) (lf 15435874405)))) (node (node (node (lf 1335435) (lf 1466419) (lf 123709890978005) (lf 3195205)) (node (lf 82209907429036952849072140) (lf 138551150149804) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 1053962173263995018) (lf 64329148424243) (lf 475166)) (node (lf 1384489) (lf 14698586323) (lf 3326211) (lf 548928))) (node (node (lf 13355901063) (lf 12685058227) (lf 9298167940976811344076) (lf 3490127)) (node (lf 5570453523) (lf 14228750536) (lf 1630362445917274154) (lf 9664225296)) (node (lf 35736342749213) (lf 15906480269) (lf 68727597867093) (lf 1335354)) (node (lf 15637881001) (lf 16443416787) (lf 3244315) (lf 16107044931))) (node (node (lf 11476770955) (lf 35737953542169) (lf 1859683) (lf 3514795)) (node (lf 1237015) (lf 7047028807) (lf 110016824881924623227781164) (lf 475160)) (node (lf 53330676293649) (lf 53331750412361) (lf 991347) (lf 16107462768)) (node (lf 7315234859) (lf 2040009) (lf 3326245) (lf 128657491050586))) (node (node (lf 918828891648401546) (lf 35738222026805) (lf 6912794663) (lf 3342701)) (node (lf 50031738724379) (lf 58829174300683) (lf 1657386792527921232) (lf 10469359644)) (node (lf 10773348927599370633250) (lf 132506252353743) (lf 1711436585662906428) (lf 16107044910)) (node (lf 1360112928808026126) (lf 120960977551514) (lf 3211577) (lf 16912449637)))) (node (node (node (lf 4764803079) (lf 12148170899) (lf 139103053766869) (lf 3162439)) (node (lf 7674566190327676371080) (lf 1441187618913386528) (lf 132506789404841) (lf 3391869)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 63228563054643) (lf 14630469662)) (node (lf 7046766631) (lf 133604958691475) (lf 3547567) (lf 827456))) (node (node (lf 40133852209159) (lf 16443187381) (lf 9298154428528259072156) (lf 3342675)) (node (lf 10403111059) (lf 56630151012359) (lf 129758144512170) (lf 9664503824)) (node (lf 53328528793625) (lf 1504246261309063182) (lf 136905641320661) (lf 13825064995)) (node (lf 58827831877675) (lf 1745045) (lf 3522845) (lf 119860592590926))) (node (node (lf 13624270987) (lf 66524816023577) (lf 133056343859362) (lf 3309923)) (node (lf 1237139) (lf 14027399367) (lf 139104127639757) (lf 14630469656)) (node (lf 15033704592) (lf 62127843434513) (lf 2039929) (lf 16644333688)) (node (lf 11879686315) (lf 1794139) (lf 3162411) (lf 138553095848026))) (node (node (lf 43432789811215) (lf 33539064504349) (lf 127558852821190) (lf 3457393)) (node (lf 50029859659787) (lf 120410416455883) (lf 132507057856721) (lf 113260167282716)) (node (lf 1417385) (lf 123709085556881) (lf 139104127525053) (lf 524346)) (node (lf 35737416622121) (lf 53332555817037) (lf 3506491) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 139103053766813) (lf 3424585)) (node (lf 7674638256168252833928) (lf 680003) (lf 136905372803273) (lf 3539325)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 133605898215603) (lf 15704342558)) (node (lf 7046897705) (lf 133605361344659) (lf 3457297) (lf 16241279040))) (node (node (lf 1138699) (lf 1515699) (lf 193520556802128) (lf 3490139)) (node (lf 14161436819) (lf 15503794375) (lf 68727060930667) (lf 133050571571216)) (node (lf 35736342732825) (lf 114363102478534) (lf 134706483601589) (lf 15033172003)) (node (lf 90067113590792198824411146) (lf 1728711) (lf 3473695) (lf 128656685744206))) (node (node (lf 7453250302387237781643) (lf 136351858458792) (lf 893029) (lf 3342697)) (node (lf 10330320810210796666888) (lf 1712329) (lf 139104396091565) (lf 15704342552)) (node (lf 811043) (lf 53331750363153) (lf 1693419988130267192) (lf 524334)) (node (lf 15906250925) (lf 1558296054712647706) (lf 3359023) (lf 131956428636256))) (node (node (lf 25840603750407) (lf 35738221977629) (lf 127008761233574) (lf 3309941)) (node (lf 85232590957988797898440714) (lf 120410282221707) (lf 132506990739632) (lf 128653330300956)) (node (lf 1368103) (lf 132506252353681) (lf 139104060407996) (lf 15033172026)) (node (lf 62125695688721) (lf 51133398294557) (lf 3375425) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a407c45f0999 0x1ab2408c1ff040a 0x204e40886a903fa 0xaba40ac3530669) (w 0xb5c1a1481785be 0x1d40f54819868e 0x207635085b89037 0x1a842ff481f8bfe)) (q (w 0x208e40f82969043 0x4f4412c0f90245 0x209e3ea87250f16 0xd0a414c0550111) (w 0x165c304482b86ce 0x181a416c2990c13 0x20be2e082990b2a 0x180c346c68f0d19))) (q (q (w 0x20ce07c877e9063 0x177a41ac45308ed 0x4f422248378d42 0x1f3407c87829073) (w 0x20f640e86449077 0x19142f8c6a10be1 0x1fcc1b086b8907f 0x1c841b086a69083)) (q (w 0x21160a784449087 0xfa22efc8210bbd 0x69425248478606 0x205e18e88169093) (w 0x1a84339484b868a 0xd9c1b682ae909b 0x214612b86de909f 0x170a429c2fb055d)))) (q (q (q (w 0x1a1c33545c38b2e 0x5bc26685c910ab 0x133442a861090af 0x193c2d044cd854e) (w 0x215628c84b48b43 0xa6242cc8370ce5 0x19e42df485b83fa 0x9cc380485d8bc6)) (q (w 0xa5413986f890bf 0xd840a5844490c3 0x219607c812490c7 0x212c1a34867827a) (w 0x21a60c487f29097 0x1c3c435c1bb03d5 0x4e435a486d8e1a 0x1914222486f827a))) (q (q (w 0x21ce1b8834490e3 0x8542e286910bd1 0x9d414945e982de 0x8de11b854c90eb) (w 0x15ea43bc85d0249 0x17fa43cc1d903b6 0x134427e487b8be2 0x21fe26884b890fb)) (q (w 0x1492440c3ab102d 0x207c09348838a6a 0x1a643234885852e 0x166434a48878d2e) (w 0x222e327864c9113 0x223e221888d8c0e 0x19e43164891852e 0x18be327862e8c5b))))) (q (q (q (q (w 0x22242dc48938bca 0x222641e84428b73 0x225634b86990c01 0x225e08081030025) (w 0x191444cc6a10c71 0x22762ca85f69137 0x16ec44fc6990be5 0x227644e863e9143)) (q (w 0x225e39788970ef9 0x1a5239ec73d0025 0x1d6c00948a39132 0x1cce3998012914b) (w 0x4a3a0c7410025 0x164430a472f8e5e 0xaba453c5cf054e 0xb0419f48a986d2))) (q (q (w 0x22a620888a89157 0x22b62128421055d 0x22be20d82f707dd 0x178a458c88d052d) (w 0x18140f685e38b26 0x42400681069167 0x4261b182ae820f 0xfa245ac20f04cd)) (q (w 0x22de209844d102e 0x179a45cc3270af1 0x106c15745e78b2e 0x22f634c86969177) (w 0x1c622cac5950b81 0x171a2e0c7111122 0x22fe0b785ef0d26 0x5f2460c60d054d)))) (q (q (q (w 0x16442e7475b8eb6 0x20dc322459182de 0x137427e45cf83da 0x1e842a7879e9187) (w 0x231e29a8522918b 0xa5a464c453096d 0x1a8431448cb9166 0x18ea467c645119b)) (q (w 0x124c40348d18d32 0xb041a248d38ff2 0x235e31685be91ab 0x137428048d98672) (w 0xcfc02b808891b7 0xc141f448dd868a 0x9d4139870691bf 0x1e0c13986fc91c3))) (q (q (w 0x1c0c139878891c7 0x1bbc142877491cb 0x23a6417812691cf 0x22fe3f688bf04b1) (w 0x4a475c72b0025 0x217409347398e72 0x5840c648ed83da 0x6840d28502831b)) (q (w 0x13fc17084a291df 0x3ac37e48f18a02 0x140a479c7830e3a 0xe0a47ac2df05ca) (w 0xd141a382df063a 0x23e62c9867691ef 0x23ee02d84b908b1 0x1bec3f284030f91)))))) (q (q (q (q (q (w 0x7640f184b891fb 0x240619384e891ff 0xd12481c6a10cc1 0x6ec1344905858a) (w 0x7ec14c490784fa 0x242e45982989213 0xc3a486c85909e1 0x2134330490f863a)) (q (w 0x13fa426c4ad09e2 0x20843304911897a 0x225414a4661852a 0x244e1a483449043) (w 0x171448ac6910b05 0x140248bc16f000a 0x6ec0f7491983e2 0x24762ff82969237))) (q (q (w 0x247e0f585df052d 0x160e2c285830009 0xd122c2c8bd0ce9 0x1a642f0402f805e) (w 0xa522f9c5f30ceb 0x21ec134492190f6 0x1e2c0dd877290f7 0x24961b582ae9247)) (q (w 0x115a2cbc5970bf1 0x17c434a445782ce 0x16402d84ba8bf3 0x24a61818346924f) (w 0x24ae02a80570975 0x1812496c4d1096d 0xa642c9c6770b26 0x13442bc467789e6)))) (q (q (q (w 0x22ee20b88ba925f 0x24340f5493187d2 0x24d633c86649267 0x8e42bc49378bea) (w 0x24dc13449398afe 0x24ee34c8662926f 0x13f249ec4bd0afd 0x21640f5493f892a)) (q (w 0x198e33a866290b3 0x18ca33ac3b90afd 0x1882319c60d0d22 0xbc430686218d22) (w 0x103c4544941854e 0x250e18183f09153 0x1af24a2c5410af9 0x7f44a3c76f03f6))) (q (q (w 0x251e40989469293 0xaba4a5c4bf0ae1 0xf1415d894d878e 0x254616c82c8929f) (w 0xe641f84953878a 0x255e25f84f292ab 0xd1a486c90d03d9 0x10441f749598582)) (q (w 0x2576029834292b7 0xfa24afc411055d 0x9f437949618822 0xb401883c492c7) (w 0x25961d982ae805b 0xcfa4b3c32505be 0xc7c1f649698576 0x14040d584a292d7))))) (q (q (q (q (w 0xed4157496d89fa 0xf1c1e582ae92df 0x25ce0ee828c92e3 0xfb24bac2c30789) (w 0xaba4bbc2af0766 0xb64157497987a6 0x97e0bb825e92f7 0xaba4bec1bb0eed)) (q (w 0x154009497f875a 0x103e207895e9303 0x13ca084c3690211 0x1b2c009495f90b2) (w 0x166434a85708d97 0x1448a860c8b33 0x5c4009460d854e 0xdee1bd82ae82e3))) (q (q (w 0x5ba48ac4810acd 0xed42bc48a7914e 0x261645884409307 0x10ce21982ad0869) (w 0x19ea21ac3610889 0xbf41f749878c9e 0xee429049898836 0x26361ca83ed1317)) (q (w 0xf124c7c303067d 0x20f4220499185b2 0xfcc4cac1231327 0xe644aa83e901ce) (w 0x25ae4b583f0932f 0x9a24ccc0bb0209 0x1a642dd499b84fa 0x267e2298520933b)))) (q (q (q (w 0xc324d0c8a104d1 0x268e1f683e900b6 0x139a4d2c2850529 0x166431c49a78656) (w 0x233c21f459987ba 0x12aa4d4c353066e 0xb7401d49ab897e 0x124c28142dd804a)) (q (w 0x18ee4ce863a935b 0xdea4bcc3d112f1 0x3b41f0437b86ea 0x77c4d3499d85d6) (w 0x18f24d3c50309fa 0xaba332c6650cf2 0x26be47a84ff09c2 0x4944d8c83d0889))) (q (q (w 0x26d603b83551367 0xc2a4dbc0eb0245 0xea4dcc2af071e 0x8e04f809b0046) (w 0xf824ddc2c10789 0xa446e49bd87f2 0x16c4ae49bf868a 0x270644d844092bb)) (q (w 0x135c25a49c387be 0x19324e3c2f9138b 0x80c2784987930e 0xe643b2448b8916) (w 0x272e09b86cc9393 0x273622288cf0669 0x13ba4e7c9b10245 0x125c23c49d186a6))))))) (q (q (q (q (q (q (w 0xd3c22249d38312 0x275e1a9876e93ab 0x1b324ecc1a10319 0x191c22049db8296) (w 0x277e4e5870c93bb 0x1b3230ac615054d 0x15443b949e1829a 0x1daa4f2c76b13c7)) (q (w 0xf244f249e78aa2 0x27ae44a857093d3 0x1d7c4f6c2750eb9 0x27c630489a493df) (w 0xcfa4f9c349067d 0xd1a4fac3430056 0x27de4ba82c3004e 0x10fa4fcc27d04cd))) (q (q (w 0x14824fdc4ef130e 0x27fe22989fd876a 0x260425d49e993d2 0x10fa4c0c9f70686) (w 0x1cac4c0876306a6 0x1a5c34c86470436 0x148429385290ad6 0x20f409249818eea)) (q (w 0x3e41b0813b0886 0x4c042870d0d52 0x1cac1a189f500e2 0x3e44e7483d8eba) (w 0x1b3438681371403 0x280e3ae83c5019e 0xd4c12e891513f5 0x20f43b589e30ec6)))) (q (q (q (w 0x146c10d821902fa 0x28161fc876f0e56 0x191c503c9df0881 0x14a42b586970d32) (w 0x12f44c08a050a4a 0x1dbc26d83270642 0x135c3ba83f909a6 0x13ca34bc9e9055e)) (q (w 0x1540e3498186a6 0x1dac1e689e2940b 0x1a5e34b87671413 0xc8434b83e90ec9) (w 0x1a5e4f482af0656 0x282e24d818908f1 0x149c118817d0a9a 0x136c34b84530a42))) (q (q (w 0x1cac4f482af09ae 0x20f61ce883c8d2f 0x4f41ef889b0885 0x1d74386875f01f2) (w 0xfe441e876306a6 0xe1426b83270eea 0xaba41ec76f0d2e 0x1a5c41e89e98756)) (q (w 0xe44157483d8ece 0x1a5c41e84d3141b 0x20f41908a0c907b 0xf3434b89c90d2e) (w 0x283612b86cc907b 0x283e3b5883d13c5 0x1d7c07c813d1385 0x1d9a508c75d0e1a))))) (q (q (q (q (w 0x8642914a13879a 0x18441534a158a72 0x13bc2c2856a8c23 0x11dc424847e8b0b) (w 0x285e24084ee9093 0x114c42483bf0d2d 0xd1241ec83d141e 0x134c4f44a0f8052)) (q (w 0x1c3234bc697107a 0x2866135883d81f2 0x1934327875d0bee 0xbe43b18353087e) (w 0xfe425b84b50366 0x149c29a820f0eea 0x286e3b786970a42 0x63c2f480af07bd))) (q (q (w 0x5f413d827904c2 0x149429485390ade 0x1a7431c8a19041e 0x191432786a10bee) (w 0x1ca41fc843f0c9a 0x98628387690e56 0x1dd231cc5350af1 0xd24192863904c2)) (q (w 0x71402a875d0686 0x98617c84b90366 0x92c0e381770319 0x86c06b85250ac6) (w 0x1cac1308a1d8026 0x1a5c17c89f70972 0xb261648a0284c3 0x280e29285630495)))) (q (q (q (w 0x287e0d982e90971 0x17dc3148a19102a 0x1934322864f0d42 0x18a61a983f9087e) (w 0x10b418f88ff0519 0x18a43ba86390af6 0x280c107851b0432 0x3641e282b10eba)) (q (w 0xd4c34b82c9005a 0xabc50d82610ec6 0x287425c42618ede 0xb2639589f712ba) (w 0x12e40d9899b0eb9 0x10fc326864f0bee 0x1dd4164876306a6 0x107419288bb0dde))) (q (q (w 0xbf407383e907e6 0x1a5c130876512d6 0x986509876f055e 0x1aa2164c0f904d5) (w 0xbf44b04629829e 0x11340a886a88c9b 0x1c32350c34906ae 0x864292496180ee)) (q (w 0x3e41f0499b8a72 0x184e30982a69407 0x279250dc2fd07d1 0x8c42a6426184c2) (w 0xa5a50ec5210a4e 0x75c5024a218b26 0xd9425c83430a02 0xde42804a0585f2)))))) (q (q (q (q (q (w 0x26d44c286a903e2 0x1d7409b827501f2 0x288e1fc870d0ebe 0x1b32512c14d0ebd) (w 0x98450287631446 0x284c3958697055e 0x12840be49e593ca 0xc9411788ff09fa)) (q (w 0x18e4292857b063e 0x27943ba89e30a6a 0xabc3b586970e56 0x233c22149e584c2) (w 0x284e03b8a05866e 0x1402511c0f90eb9 0x16419281c703ae 0x12e4395896b07d2))) (q (q (w 0x18cc1534a2785fa 0x279451387648c67 0x98634b82af04c2 0x83c0d98a190eb9) (w 0x2866327863e93cb 0x1dac4f183c904c1 0x110441f826684c3 0x278e09e80f9107f)) (q (w 0x12dc25a805d0615 0x28a6506875e944f 0x14ec515c4210af1 0xfe42bc8774945b) (w 0x22b42bc4a2f87e6 0x28ce0ec81c69463 0xc7c2bf83cd1439 0x17451989fd055e)))) (q (q (q (w 0x9844648453096a 0x26f24fec72b0d2e 0x17dc327863f107a 0x98231fc9e50eba) (w 0x18fc3ba464f93fe 0x27962fc856e8c7f 0xc7c3b2857f0c7d 0x1d9c32782af05fa)) (q (w 0x17451982e913fa 0x23242298527096a 0x986395869704c2 0x49231fc49309f9) (w 0x2364092464f80ee 0x59c22a472b80ee 0x8760b2821c88ab 0x71a22cc16708b1))) (q (q (w 0x59451941c782c6 0x7060ad81c091b3 0xae2247c45d091d 0xa7417a42b98536) (w 0xbce14e82f285eb 0x70a178c29d05e1 0x117424841c382b6 0x14ce23085328923)) (q (w 0x133a10ac15d0429 0x117c26544cf88be 0xe3614f838c8997 0x6120dfc15b037d) (w 0x57c228418582b2 0x17a60ae85e888a3 0x23ea45fc755117d 0x163400248fb82ce))))) (q (q (q (q (w 0x163e2c780048b1b 0x122c3c5870009 0x162c00245898b12 0x162e2e2816e800b) (w 0x5ba2e2c5c702dd 0x172c0b745c78b92 0x5be2e6816e8b93 0xb52153c60f054d)) (q (w 0x187416a45cb8c3e 0x1736342855485ab 0x1552307c6890aa9 0x1a0c2aa461d8d16) (w 0x16d634c85b48aab 0x172a2d5c68f0b55 0x19e42cf45cb8d1e 0x168e30585a28b3f))) (q (q (w 0x16da2d6c60b0b59 0x1a4430b45b78c16 0x174634885d08c17 0x15522ebc6910bad) (w 0x1a4c32945558d22 0x176634985d88c2f 0x17122c3c6930b0d 0x1a4c15345c58d26)) (q (w 0x16263438588854f 0x18422e3c6870b8d 0x19c432a46118d0e 0x194e338866c8c3f) (w 0x1722002c6710009 0x190c31245c98ce2 0x1636321858c8c4b 0x17b2309c6430c25)))) (q (q (q (w 0x17f42c745ed8bfa 0x5860b080128b1f 0x4a0bac1750025 0x58c009416782ce) (w 0x5960b2801282c7 0x4a0b9c1730025 0x1d0c00945fd8e6a 0x195638580128c87)) (q (w 0x4a336c7470025 0x1d3c00946718ea6 0x1a0e37680128cf3 0x4a342c7570025) (w 0x2c0be40138e96 0x3e007817c8017 0x1142008c01102f9 0x23ea0bec45b0542))) (q (q (w 0x4ec4da445180b2 0x1a260c5847e8d0f 0xb1c344468b858a 0xefc34481628d1f) (w 0x984464805d073a 0x282434b8453096a 0x2fc16381648d13 0x5dc25185028d23)) (q (w 0x27e2251c4e703be 0x2c0b2469381de 0x9cc14a4699801e 0x1c2e07786ee8ddb) (w 0x28c239ac32b0a01 0x13744b6474389ba 0x1d2e13184ae8e8f 0x17aa3a7c63b0249)))))))) (q (q (q (q (q (q (q (w 0x99a3a9c2150b1a 0xeb44c5475784ea 0x148c1d7852691f7 0x26d646b81249317) (w 0x49438649f98676 0xc3e02b830e93fb 0x139a4ffc345067e 0x28ce27e850303be)) (q (w 0xf8a51ac8250e19 0x78c2724a378c76 0x28ac51dc57d1473 0x28f640984f29457) (w 0xf8251fc2830b21 0x100c07785711146 0x9d45104a4184fa 0x290e201899c9443))) (q (q (w 0x19da522c8f909e5 0x1aa4409825706ae 0x4a43af81510d9a 0x182451489a48cef) (w 0x239c20185710d3e 0x1dcc3af85690dde 0x12044df847c948f 0x181447c84f10582)) (q (w 0x1b3440982570532 0x1dcc3af8a4702a2 0x27ac14b4a478252 0x292e22785269493) (w 0x29360be858f0cb1 0x109c1bb81510899 0xbac520875c949f 0x23343398a3c94a3)))) (q (q (q (w 0x28f6344876d097e 0x1aa451e8961066d 0x1bbc21386a1149e 0x12fc4a682eb14a2) (w 0x1a86344876d0ede 0x16e62b885b90249 0x291a4b0c3631155 0x258418f844d079a)) (q (w 0x2824350876306c6 0x1db43b784bf129a 0x22ac3b146a18d12 0x18da4b0c2e905d6) (w 0x291e1c68a3d8b1e 0x6406881bd07fa 0x49413483e107c6 0x20742f888990246))) (q (q (w 0x3e413a82950bfe 0x1ca43b081350eba 0x95c1ba89610a0e 0x1dcc366875f0e1a) (w 0x2824344876d079a 0x23aa1fec94d0d42 0x1a8600780110016 0x83c528c3850a49)) (q (w 0x26d64da833694a7 0x1c345118a5580ee 0xbac366875f0292 0xddc1b186a90ec6) (w 0x2534344876d0692 0xe94244860c94af 0x157c03e801901a2 0x49409183e107c6))))) (q (q (q (q (w 0x180c40e88990d1a 0x9b451182950bfe 0x1da4518857f0a52 0x109418887290ec2) (w 0x95c4a683fd0eea 0x83c1c28a4a874b 0x99c1f184ab1497 0x17fc2f888991206)) (q (w 0x29663ae8273052a 0xd1440e80710249 0x1d8c14a82c10bfe 0x15fc1d2826d1446) (w 0x95c226812912c2 0x1a243b68a090ebe 0x109452b86cd0ee6 0xe961fe8775129a))) (q (q (w 0x19dc37780ed14b1 0x12f419088ab0ec6 0x11340948961074a 0x1db4504875f04ae) (w 0x109452b86cd0ee6 0x1dbc1fe8775129a 0x157a1d2c70d0d12 0x9b424082951062)) (q (w 0x28c42bf84fd0a52 0x1d7c12b83a509ba 0x295c22681290d9a 0xff43ba84250ee6) (w 0x269a1d2c3cd129a 0x7c452443fd8926 0x124c27e8503097a 0x292649d84aa9063)))) (q (q (q (w 0xc7452bc39907d1 0x25341d287650822 0x125c0ee820a94b3 0x137427e85010afe) (w 0x19a44f886ee94b7 0x4a425f89ab0cee 0x36447546778ebe 0x11c41e289f181ae)) (q (w 0x113c33b876f09fa 0x1dcc3b68775143a 0xac427683348cef 0x33c22783c50956) (w 0x1c344cc81230a4e 0x13f43b744ed81ce 0x1a342af848109da 0x180c40e88cd1206))) (q (q (w 0x9b408882950bfe 0x19dc518857f0a52 0xbfc17b83210ec6 0x25ac1f4825705d2) (w 0x4a43af83990d9a 0x2824344876d089a 0xe943b28411055a 0xf3452c8773129a)) (q (w 0x104616383c4874b 0xa52276c4bd0ad5 0x153c3b946778c12 0x18aa4a6c7710d13) (w 0xbac2cc4a099492 0x143c1ef4599897e 0xa52349c56f0d26 0x283414c4a49903e)))))) (q (q (q (q (q (w 0x2966091870c941b 0x12ec52ec1db09d1 0x15e425e84ee94bf 0x298e2688a2694c3) (w 0xf9c4ae89f511d5 0x150451d857887cf 0x299607383ee9477 0xba41f44a6785d2)) (q (w 0x100c077869294d3 0x3b420183de8d27 0x29b611c857e94d7 0x32a537c2390a91) (w 0x29c608f811b0162 0x15fa539c02b0789 0x28e2537c57914de 0xfcc517857d0d2e))) (q (q (w 0x28f251cc2af0a76 0x6f4056838d003a 0x1d741ee83e1066e 0x113c17584b1066a) (w 0xe4413085210eda 0x191446688991206 0xe8c29d8a39087e 0x1dc43948761055e)) (q (w 0xf8a51cc76f06a6 0x1c3407c88391136 0xe3251ec75d0ebe 0x186c31b82b9054a) (w 0x7402180ad0b1e 0x29d640a83dd07c2 0xa5a53bc31f0969 0x13f40f883790c52)))) (q (q (q (w 0xd2427e462989fe 0x12ac0e784ce94f3 0x1aa44458844899f 0x13f431483790c0e) (w 0x1a8424b84fd0692 0x14f4136828b0ebe 0xfcc26e8a2f0afe 0x19da314c3fb0dde)) (q (w 0x1b34334814d04ae 0x9b422784ab0ebe 0x28bc2be8521097a 0x18a4157853b0722) (w 0x51c4c2467787e6 0x1bbc0f8875f108b 0xc94216826d0a02 0x29ee26e85790af6))) (q (q (w 0xf72319c6330719 0x7415c4a7d85d6 0xd4c19b881514ff 0x1836040860c9503) (w 0x1d7a541c88b087d 0x163c30d4a85852a 0xe2c0218a87803a 0xf8440a83371502)) (q (w 0xaba544c35307ba 0x15fc545c42b085a 0x12d417483dc951b 0x2a3e1308453070a) (w 0x7430d80ad0b1d 0xf741f08a918092 0x12bc4d48a81102a 0x27ec3b6848905d6))))) (q (q (q (q (w 0x1ca43b084bd0d2e 0xab41ea448986a6 0x1d9c2a78a391527 0x282251cc7750ee6) (w 0x186432b8a8102fa 0x1d8a504c2a70c26 0xecc4c14a399472 0x1102540c3d51307)) (q (w 0x199c4458a95944a 0x2a5e22786cd0956 0xbac29d83ab0a42 0x1a5c26e876d055e) (w 0xe145084a99897a 0x1dc454c8a809537 0x1dd43b187670d12 0x29ba540c7651472))) (q (q (w 0x19842554a999306 0x1b34227814d04ae 0x15f4136875f0a42 0xabc175853b0756) (w 0x12f434b84dd0eda 0x1dc43b287630ee6 0x18a44f346618eea 0x1dc43308983055e)) (q (w 0x28e454083f30d12 0x1dd43b287730ece 0x28e60a682948cc3 0x132a540c4bf0ad5) (w 0x125423b44cb8cd6 0xafc23b4a9d857e 0x2a861548a26953f 0x13fa551c4531539)))) (q (q (q (w 0x1a5a552c50105c2 0x1a3c4754aa79546 0x289c1308301073a 0x2aa62298aa3096a) (w 0x29fe19b8a7f0669 0xf741f088151522 0x1db417584af1352 0xb2c15f8481106a)) (q (w 0x1d8425e848913f6 0x12263b583530e52 0xf5c2298aa1151d 0xbac53a89a89523) (w 0x240c2448a910eda 0x19143b588cd1132 0x1d841a9843f0aa2 0x1dc43b983330e52))) (q (q (w 0x13743ba44898d12 0xe8c1d382af0ad6 0x114c50e4a75897a 0x2a865538aa89523) (w 0x10c00e80ad1499 0xcdc1f083dd0956 0x233444c8903066a 0x2936175843f0c8a)) (q (w 0x240c255844f1439 0x29d4157869509ba 0x2b41c286330746 0x1d843b483e107ba) (w 0x15aa53ac4bd0ee2 0x195c33086130a5e 0x24d434a84ab02fa 0x1da453a863d1132))))))) (q (q (q (q (q (q (w 0x1db421d87730ec2 0xf5c3b8876b1542 0x2a5c54e452f897a 0x29341a7834b0a5e) (w 0xbac3948761097a 0x15443b58aa10eda 0x1dc4244876f0ee6 0x14be19983d70d12)) (q (w 0x18641c682a514fd 0x2b400285870c6a 0xf841ee8043003a 0x233444c8335066e) (w 0x157a152c43f0c8a 0x1dcc27e84811452 0x281c324868d1453 0xf740568633074e))) (q (q (w 0xbac3b0876907c2 0xf5c3b88aa10eda 0x28343af40ad8666 0x191444c80ac941b) (w 0xd3c1a589df0882 0xbac29782a50692 0x15443b58aa10eda 0x1ca43b084890ede)) (q (w 0x1dc41eb87730666 0x114c25a40ad8d12 0x14be1c885208913 0x12ac2278a9d0ced) (w 0x12f4553876d05d6 0x11f2526c3f90eea 0x2a5e15f8a758312 0x2832554c53b0a5d)))) (q (q (q (w 0x19dc24a850303e2 0xfe43ba8349087a 0xf5c550876d05d6 0x293433486090666) (w 0x1dc405685510ed6 0x111221ec7730d12 0x199c445843d13be 0x15443b580ad149a)) (q (w 0x10f634487710ee6 0x1a841578497152d 0x28bc14582890a76 0xfcc314843d0afe) (w 0xfe43ba83fb0dde 0x1dac3448771015a 0x285a21ec7730aa2 0x1db446688350ce6))) (q (q (w 0x1dac3b88a0914fe 0x1da4153861906a6 0x14f429146778ec2 0x12743508a098432) (w 0x1db4229883509b2 0xb2c15f867705d6 0x198425e876b0ee2 0x1a241eb843b0666)) (q (w 0xfe43ba83f507ee 0x1dbc3b98551015a 0x233c53f4677887a 0x1db44f082eb088a) (w 0x1d7c350849d106a 0xafc165828b0512 0xa9c30c857f0ed6 0xd4c3b087690596))))) (q (q (q (q (w 0x10ec33042a78ede 0x19dc15383f907ae 0x1dd43778551087a 0xfdc1fc83f507f6) (w 0x1a243b880ad07e6 0x11da056c7730666 0xc241f742a78562 0x404475443d8206)) (q (w 0xe645518260893b 0x134c17e84b48c33 0xe6c08188ea8cc3 0x111233bc3e907de) (w 0x36420849e19396 0x283616c83d48823 0x35c29283c5076a 0x104447580bb142f))) (q (q (w 0xe641f483ed00b6 0x15442a7876b0ee2 0x1d941f9843b0ee6 0x164432f4a4d815a) (w 0x25540818438952f 0x2aae44384409543 0x9d409e8aad8ade 0x2abe3af875d0e1a)) (q (w 0x2ac614a888d0881 0x1d7c3868275027a 0x2934557855b0eba 0x13745144ab38ee6) (w 0x2644124847c9453 0x28a2124c2bf092a 0xfa453d831d0a52 0x1a3412488bb1346)))) (q (q (q (w 0x1c3409e84410c92 0x18661cc86190ebe 0x28a615f82e51069 0xaa45494ab584c2) (w 0x2ade19989a31527 0x1c3409b89b70eb9 0x1bbc1e280cf0d9a 0x2adc45d841f057e)) (q (w 0x10fc32885c3156a 0x1dd430c876f06a6 0x1dac3b883991566 0x1dcc19985510a9e) (w 0x293405687650876 0xaa41558aa0815b 0x18661cc82610612 0x2552526c1d9038d))) (q (q (w 0xb6c23c4aa18206 0x9cc42242db88fe 0x2ace11c854c908b 0x21562688855125d) (w 0x114c244831f144d 0x2ade06783c4956b 0x21f255cc8890245 0x13f255dc2df05ca)) (q (w 0xdec22645738ae6 0x28ca55fc3c7157b 0xe92560c2a9092a 0x1d9c4a68ac38796) (w 0x234453540ad815a 0x1374537494d8b76 0x289c24a845694d7 0x1a02562c4d110fa)))))) (q (q (q (q (q (w 0x1f448b4ac78b22 0x80c0688ac981a6 0x48c09281d104fe 0x18242e182950532) (w 0x24460f8891084ff 0x2b2e20e8419055d 0x12d425d832b14b9 0x2b361e782ae94bb)) (q (w 0x15bc12685290acd 0x191c30488bd052a 0x20c41a484430ca2 0x171c2ed81c0959f) (w 0x2b3e2498ace95a3 0x15c2569c5530ed5 0x103413e8443110e 0x2b5e10486a895ab))) (q (q (w 0xd4c56cc3fd0edd 0x2b2c3774adb8692 0x12440df82cb15aa 0x12b432f85db05de) (w 0x14242c885c71356 0x15c40cd81d10a5a 0x12fc27784f30ad6 0x191448187290ed2)) (q (w 0x191c45e864b11f2 0xa620cdc3f30886 0xe6c47542ef849a 0x14b623b84790062) (w 0x14b4259888109f9 0x124c1f683ef0612 0x197e17e82ae8a5b 0xb641df83c907d2)))) (q (q (q (w 0x9342b34ad588ee 0x1d7c1da829915bb 0x13fc27e81f1102e 0xde427e4adf8966) (w 0x223456f4ae189a6 0x2b3256fc9cb088a 0x2b7a566c3e90756 0x2b8456684b314f2)) (q (w 0x2b5407386870d52 0x1d9c05684930a5a 0x14b626984b48967 0xaba53cc49f055d) (w 0x2b22566c3cf0792 0x80c1008221014e 0xa54091812504ce 0x170c2cb80e7052e))) (q (q (w 0x1b3432883ef0c12 0x9d4566883905fa 0x1d7c3ae8353027a 0x154c3b584b30ede) (w 0x2b439487610ed2 0x1d9438687670ee2 0x126423b44b38eea 0x2a7e24c8a9e9593)) (q (w 0x1832177c60905dd 0x134c27e460d80fa 0x124c566896715ab 0x1dc405685530ed6) (w 0x239c075826895bf 0x6cc377875f0eba 0xbf4195841d0972 0x10fc3288597159a))))) (q (q (q (q (w 0x1dbc1a983f3015a 0x1c34259876715be 0x23fc2bf44b38eca 0x11440e34adf89b2) (w 0x135c56f84b9096a 0x2b456682fd1312 0x2b2571c4b30eca 0x12cc57188bb079e)) (q (w 0x9d414a44b38eca 0x2b9608083ec95c7 0x19dc17f88eb0736 0x205c206883095cf) (w 0xfa43af86ef11ce 0xf24566877515ce 0x239e13a82969063 0xb1c36681371061))) (q (q (w 0x2b42498477077e 0x29a44e6483188b2 0x11dc534c2b1077e 0x192c47c84ef0902) (w 0x12fc4e58353088a 0x1db422c88310ede 0x1d943b88ad30eea 0x20c6259870d0ece)) (q (w 0x8840408213122d 0x165c14a812504ce 0x92a4e5c6090b86 0x205c27e4ae9841e) (w 0x2b341e483e909ba 0x2bae2498477077e 0x29824f0c35313c1 0x159a530c4810ac2)))) (q (q (q (w 0x272a576c54304b6 0x9a414b8203037a 0x9b43af875d01d6 0x1a840e484e30afe) (w 0x62457386ef15da 0x29a4530847b0316 0x23e456686cd026e 0x194432586090b2e)) (q (w 0x2bac3b7835313c2 0x2b439487610ed2 0x272e2c685d488f7 0x1dc4418847b15a5) (w 0x116438687670eca 0x2b6223dc4b30eda 0x2b6c36681370336 0x1db4056855708c6))) (q (q (w 0x1dc456989670eea 0x20c620d8acc8337 0x2b4259847b0336 0x66e38687670eca) (w 0x239a23dc2fd1389 0x66a259c75f1026 0x15fa0cdc0ad079a 0x278626c89c58516)) (q (w 0x288c216827f0ddd 0x1ca43b08769055e 0x182414a826d0afe 0x288651084f484ff) (w 0x26aa530c4710969 0x19cc2848ad99206 0xd4c25f84ef0b0a 0x154c3b584930ede))))))))) (q (q (q (q (q (q (q (q (w 0xbac3b880ad0902 0x14260cd83f90eda 0x1616144828b0d41 0x6fe38680f9037d) (w 0x31a56dca230e19 0x48407180df044e 0x31e067870d01da 0x15bc00285a5078a)) (q (w 0xe1c1c582b105a2 0x7402183850a16 0x26f41ee83351512 0x16b439487611352) (w 0x191444c88cd0ca2 0xd4c21f8647117a 0x33c52c40df87f2 0x48653083c481c7))) (q (q (w 0xf6c0908a2501c5 0xf7a090c2e9070a 0x37c0908a5995b6 0x191425e85c31132) (w 0xd4c21f89fb0ca2 0x120428484930ede 0x1b340cd83f908c6 0x31a06fc0ad0ee2)) (q (w 0x15bc2d288c105a2 0xe2c0028583078a 0x10c1c2850b070e 0x26f41ee82b1003a) (w 0x226445e8335066e 0x191432385ad119a 0x1d843b4843f0ca2 0x2612063c3f90e52)))) (q (q (q (w 0x53428181f113da 0xd4c3b786cd0ebe 0x31c3b841218692 0xad424685ca818f) (w 0x162430885c7006e 0x132413c81c10bb6 0xf6c2b5856f04d6 0x142c1c3838b0a2a)) (q (w 0xbac39487610ed2 0x9d44c2403785da 0xdc41e83de8383 0x1dc43668acd0622) (w 0x19442cb8649015a 0x191c45e86451132 0xde0cd83f9087e 0x1aa40a588e70ebd))) (q (q (w 0x13fc27e81f106f2 0x1d7401b876f09a6 0x1db421f86510c12 0xfe409080c705d6) (w 0x2b3418886cd01be 0x204a01bc19b015a 0x1d7c10689850046 0x289413688ff02aa)) (q (w 0x259c18f842d065a 0x135c51785790af6 0x31e3b786cd0ece 0x163425885dd037d) (w 0x74021838b0a22 0x240c19a83e107ba 0x130c32288cd1132 0x1d844d489fb087e))))) (q (q (q (q (w 0x15f200ec3530e52 0xfcc1fd86ef0b0a 0x31c3b6801d01bf 0x1584249849b0ede) (w 0xdc3ba819b0902 0x1dc41e78acd0ece 0xe141f1401d815a 0x33c44c83c50243)) (q (w 0x27344e786450562 0x2b843b78353088a 0x1c3451186870d52 0x1b34566819b144a) (w 0x28944e641bf815a 0xe2e36684770562 0xd241a988c30edd 0x740df84590716))) (q (q (w 0x2b343b380370eea 0x2784377401d815a 0x31a0dfc3f307f6 0x31e2b084930936) (w 0x94c12782710b15 0x165c13f858304d2 0x273c32880d101a6 0x2b843b78353088a)) (q (w 0x288c34386a9018e 0x1d74512875f0e1a 0xf3c39487610ed2 0x6cc17686cd0792) (w 0x2b456684d70972 0x74175876d05d2 0x1d9c01b87750336 0x2b5200ec77115a6)))) (q (q (q (w 0xf3400e403786f6 0x2a6c130401d815a 0xfe400e80ad079e 0x741e782611392) (w 0x20842b740c7815a 0x9fe1cf85268337 0x31e3b380c70ee9 0x10b43ae870b1385)) (q (w 0x18e45178385029a 0x135c13086cd0ebe 0x1d9c29a8acd079e 0x1a5c45d863885db) (w 0x31c1768765079e 0x275a063c0ad003a 0x1d843b582a50926 0x12fc4fd42ed8e52))) (q (q (w 0x14821edc3530717 0xbb423184551536 0x1584175801d0a0e 0x1236056876d07f2) (w 0x14e432882ef0acd 0x8240a686a10882 0x140c3af81f1040e 0xd4c1aa876f0d52)) (q (w 0x1ca43b082a50692 0xa96056801d0a0e 0x10fc2328ad90c89 0x702177c35307b6) (w 0x26bc0f8875f029a 0x11ac13184b088cb 0x22f419a83e10ade 0x191c46688991206)))))) (q (q (q (q (q (w 0xfe4175843f0c8a 0xd5456b85028987 0x119435084c30692 0x266c290875d0a52) (w 0x1dbc1e4801d1536 0x2b436682a505de 0x1412177c2eb07f2 0x130e2708465840e)) (q (w 0xa94231845505dd 0xfe43b682eb0d9a 0x9d456742ef891a 0x142616f8ac0891b) (w 0x1d9c06382ef0ee9 0xbb424d80de85df 0xd4c51e40df8ed6 0x2a6c51784dd0ede))) (q (q (w 0x118c22a8521070a 0x1112176c76d05d6 0x1d7c0a68295111a 0x15f43b7826d06a6) (w 0xa9412683f30c52 0xbb43b580df0ace 0xbac2838acd0d9a 0x7405685350eda)) (q (w 0x37e063876705de 0x12aa152c9870885 0x124c22a42ed9222 0x15841ed85210ede) (w 0x1492177c76d0902 0xfa211fc567047e 0x1a821edc32b0642 0x141435482090986)))) (q (q (q (w 0x2aba261c34906aa 0x2b4177823f0a52 0x18e2177c01d0732 0xbbc3ba850b8836) (w 0x2b41cc8acd07b6 0x1d940638767003a 0xd4c4e742ef81be 0x124c1e2876f019e)) (q (w 0x1584290845508e2 0x273a2d2c6cd026e 0xfb40738a69156e 0x8fc29c84c28b97) (w 0x16942e583530ede 0x1b34073870d026e 0xe6456683ed07b6 0x31c3b380ad003a))) (q (q (w 0xbbc1f980df0eca 0xe641ed8acc818f 0x8fe19282ae81bf 0x37e56680df0a15) (w 0x15ea177c31d09f9 0x137431c44c389be 0x114c54f450b855e 0x31c1e983a48b4b)) (q (w 0x13d200ec0ad003a 0x1aa432588f91022 0x1dbc1a48367087e 0xb0424982f9067e) (w 0x1dc42a9876b159a 0x2b600e87630902 0x26aa063c27d0d25 0x25843b783dd0a22))))) (q (q (q (q (w 0x1dac44c89030926 0x289422085530c8a 0x1d943b687750ee2 0xd941c5876e874b) (w 0x2b3436683a50692 0x12043ba801d0ec6 0xe2a1d2c0ad0eda 0x124c455876f0692)) (q (w 0x2b3417b85530ed6 0xe94240801d0ec6 0x1dd43b380ad0eda 0x22ac56940ad8ee2) (w 0x1d721c5cacd05f2 0x19440a586090966 0xd9c21f876f0d52 0x1b341c5834906ca))) (q (q (w 0x52e00e8763159a 0x1dc21c5c4d3055d 0xb0423b414b8296 0x743b18ad3074b) (w 0x1dc43ba814b08b2 0x211a056c767015a 0xc842bc414b8756 0x154c3b588ab063e)) (q (w 0xf4c4b388b887a7 0x1dc4056801d0ec6 0x2b7a259c561159a 0x62445586a112ce) (w 0x2bb422c847d05f2 0x154c3b583a50582 0x12cc2e5cacd0ee2 0x2b6056801d0ec6)))) (q (q (q (w 0xaba259c07113f9 0x76c0e345db85f2 0x21c04288ea8bbb 0x230431082f28c93) (w 0xee41d7884685e7 0x188651d82ae875f 0x1c32064c0c90479 0x39c259423d824e)) (q (w 0x1c2e4c384f28d27 0x8f2394cacb07dd 0x2046038823d819e 0x208615784d714dd) (w 0x12ec41ec0550685 0xecc0a548b9860e 0x230e15e833e8297 0x2b63b880ad0d11))) (q (q (w 0xfba296c2f90a59 0xf9a488c3030d26 0xc0c42383ef017a 0xe3c06b89ba87cf) (w 0xc1401482af11d6 0x22ac1a282e505ee 0xaac21849618582 0x804101859093af)) (q (w 0x27ee11085e893db 0x278c14a82030152 0x9d44c28201104a 0x28443ae875f0e1a) (w 0x170c30485070ed2 0xf3c13049e38ca2 0x278c3b249fd8732 0x2b43ba876713fa))))))) (q (q (q (q (q (q (w 0x281c3b7876713be 0x27bc2b849e38ece 0x1db425f8647117a 0x19fc29949fd8eea) (w 0x27f4503467f8c26 0x1dcc3b7876713c6 0xabc17c848893c7 0x114c2d28aa90d2e)) (q (w 0x38c4c882608b4b 0x277c50880f9070a 0x37c3b2870d0eba 0x27f650386510b86) (w 0x26ec1e488111095 0x226452c4a238582 0x288c1c289c90c8a 0x1d9c4ef86510b86))) (q (q (w 0xe6450887649393 0x272422a8521070a 0x27f429a801d0ec6 0x1d9c056877313c6) (w 0x25924e4c767140e 0x28944cb49e3863e 0x27c436683050e1a 0x265e067801d0ec6)) (q (w 0x27c63b283991376 0xaac30c849d0871 0x211c4fb83f10552 0x12761cc830304c2) (w 0x20d430cc2e51091 0x1d724fbc2c108a6 0x1b343868a25104a 0x27f63b389bb019e)))) (q (q (q (w 0x1d9c32885c31536 0x1d9c503801d0ec6 0x1d8c056876713e2 0x27264e489e7003a) (w 0xd0a4f8cac70a65 0xbe44154a07860e 0x284619084fc9057 0x288e1b284931156)) (q (w 0x1d7c25e89191309 0x191c45e89ef0ae2 0x1b341b28a250882 0x1d9c00e8763159a) (w 0xcfa4f7c7751392 0xd944924a2f85f2 0x25a61b58968924b 0xaba4f7c9ef0ee5))) (q (q (w 0x28ee2688abb1306 0x1d7c416c82d0ca1 0x1b341268a25152a 0x127c47a856703e2) (w 0x29860d3850294b3 0x115435084930ace 0x149429084df045e 0xecc1d589830afa)) (q (w 0x14d453d8a3b055e 0x159c1268a848d43 0x276c27b826d0c12 0x1aa431c857d0ca2) (w 0xd241b98967087e 0x1d8c29a8a590d42 0x1d9c3b989ef003a 0x2a4a350c9c9015a))))) (q (q (q (q (w 0xd124edc6a10aae 0xc3e16088ab061e 0x2a9c5518a8f0ec9 0x8f44dd449d893a) (w 0x1c424e830f0732 0x98211ec2c1068a 0x279a130c2af0722 0x19142e18899047a)) (q (w 0x1b3451284410ca2 0x2724056876713b6 0x8f6350801d0ec6 0x12764dd80cf1469) (w 0x1d7424e89970ec9 0x289429084551376 0x1b341c883b50b86 0x10fc15782610ca2))) (q (q (w 0x8f41a4836506d6 0x1d8c4e480ad0ece 0xaec4ff423d803a 0x128a3aec2a9093b) (w 0x284451944a38642 0x128e251896c93b7 0x1d94259cadb0965 0x170c40883c50732)) (q (w 0x1d8c1a284410ca2 0x2aa415749e7803a 0x25b434b84dd08aa 0x743b189e70582) (w 0x9144dd49e78aae 0xe44554852508aa 0xd9415782610a76 0x277c00e876313ce)))) (q (q (q (w 0x28ec1cc89fe84c3 0x19442e188111322 0xaa415d83450882 0x743b1826106d6) (w 0x2724350823d13be 0x25fa056c0ad0ece 0x261c222423d863e 0xd24350c4ef04c3)) (q (w 0xe9423f848112c2 0x124c1d248118582 0x154c3b9876b12ff 0xcf41f549c98a9e) (w 0xbc425549e7878a 0xd1c2e1891085e3 0x19dc22282c30ca2 0xfcc1f383030692))) (q (q (w 0xfe43b2840d0dde 0x743b18767015a 0x12fc408876a8cef 0x19dc3b684590aa6) (w 0xfe43b2801d0ec6 0x1dbc3b88767015a 0xe3c15746778eea 0x211c1b2836b0edb)) (q (w 0xfe43b283f307ce 0x743b18767015a 0x744e487629023 0x1dc433b881108b2) (w 0x244c4e746778eea 0x25d401380cf1023 0x40438688eb0586 0xe6446f83ed01ce)))))) (q (q (q (q (q (w 0x1d8c20686ef07e6 0xfe43b28677003a 0x19de3b380ad0eea 0x2b923bac18b08f9) (w 0xb1423e4913873e 0xc9c1e949c98316 0x158424d85850b02 0x1dcc3b585cb159a)) (q (w 0xf4e3b8854f0aa6 0x11f22c2c3ab0741 0x2dc4dd45cb8342 0xc1c0e349ef817a) (w 0x13440df84b5096e 0x741e98762837f 0xfec377867707e6 0xf4e3b380ad0eca))) (q (q (w 0x29aa30cc61908ed 0x26c448846ef855a 0xf9c1818349068e 0xb0405683f30ece) (w 0x38a1f3c01d0ec6 0x24461f689bb01ce 0xbdc4578693068d 0xb04488838f055e)) (q (w 0x25841a482e11362 0xf9c22c83a508fe 0x2b41f987670582 0x743b1867707a6) (w 0xf9e15e8ac887a7 0xaba0dec1bd122d 0xf4c5694693864e 0x16944fb43d38ee2)))) (q (q (q (w 0x743b18453037e 0xf4c3b38765015a 0xf3c34b41bf8cee 0xfcc2a887730c72) (w 0x19dc1e981bf0ed6 0x38c4dd41bf815a 0x18cc050864881c7 0xd241ae86a9068a)) (q (w 0x20743228445086a 0x1da41c283d901c6 0xfdc1e985070ec2 0xb043b380ad07ea) (w 0xd12071c01d0ec6 0xf6616087650966 0xd243b282e91479 0x169425983468b4b))) (q (q (w 0xf66160876507b2 0xab4190863907a9 0xd2418788ab0552 0xf6440e8645088a) (w 0x1d9c00e876301c6 0x6fc3b280ad07e6 0x38e3b7867707a6 0xf6624d825d0acd)) (q (w 0xe4432885c313f9 0xd241b583d5088a 0x38c314830f159a 0x2b43b3801d0ec6) (w 0x6fc3b2867707a6 0xc9c190833e81c7 0x14841e782af077e 0x1dcc55485350c72))))) (q (q (q (q (w 0x1dac22a83f30aa2 0xf4c00e876301c6 0x38e0df80ad0cee 0x23ac01388110e19) (w 0xb044dd89ef019e 0x265c1e241bf81ce 0x115455483d50576 0x237c1f68847037e)) (q (w 0xfcc3b3839901be 0x38c33b83d3015a 0x13d200ec01d0ec6 0xd8421a80ad930e) (w 0x1d9c4ef801c81c7 0x741e68688803b 0x6fc5618770837f 0x2274134401d803a))) (q (q (w 0xf4e4568820837f 0xaa416c8abb13fd 0x16964b385788967 0x13f2314c5610af1) (w 0x13f2319c2af0656 0x13f2314c4dd0c52 0xed42a546498ac2 0xd8438584348a97)) (q (w 0x1a2607783de8cef 0x70234bc4531091 0x10344c241c187f2 0x223c47346a9850a) (w 0x9f42b8470b87f2 0xb0c1d5884a8ec7 0x27ac473476592ea 0x123e247855e8ecf)))) (q (q (q (w 0x7aa3b4c2571561 0x3d42c7476b8bbe 0xa0414a476f81e2 0x8ac2b7481184a2) (w 0x162a410c281052a 0x239a424c1f303ee 0x1632447c27510f6 0xaba475c0f301ee)) (q (w 0x2112488c4270846 0x93c14a496187f6 0x10ac4a2499784de 0x236e1bc88da928b) (w 0x277e0f981f702dd 0x1c2a297c3b50a5d 0x14ba4f5c14f03f6 0xc9c25c49f788a6))) (q (q (w 0x2846117857c93fb 0x17a2238c47109f9 0x2f41f44a25815e 0xa242be4a3587de) (w 0x29661f98440947b 0x1104534c89b07b9 0x29ee467833694d7 0x47a542c3710899)) (q (w 0x8a058c11b0162 0x27e04f81b105ce 0x2a260ee81df0afd 0x297e244845314bd) (w 0x1ba547c1dd0a01 0x1be08b811903c2 0x49254ac0ef120d 0xaf41574a9b81da)))))))) (q (q (q (q (q (q (q (w 0xf60d6803c954f 0xd120a2c1450dd1 0xfb20d6c2c3010e 0x14c1f54aaf9176) (w 0xc1419f834712ce 0x24de49b84b0956f 0x21664ab81bb10b1 0xa5a561c31d0701)) (q (w 0x2e40b24ac790f6 0xfbc1d6823e9593 0x243c1a2423f87e2 0x22064408344875b) (w 0x149a487c39b12a5 0x8c42934acf8732 0x245a569c3990a42 0x25ac4bb4ad5839a))) (q (q (w 0x9cc0a1829692ef 0x2b661d5897495af 0x7ec3ef83730d69 0x26444bb4adb83fa) (w 0x12ec2ee84b495cb 0x198e33184ae8bbb 0x11fa573c2e508f9 0xb5c11f4aeb8582)) (q (w 0x245a577c3470686 0x255a48bc1830302 0xcac21842a5854a 0x162a578c57d0af6) (w 0xc941c145d78bae 0x2bce2f381e88707 0xb044ac88811375 0xeac1df884a9103)))) (q (q (q (w 0x177e2ef81e895eb 0x254257bc2e90961 0x25da4a8c3c50056 0x127257cc3c5057e) (w 0x239a24ec2a905be 0x124c23c4afb83f6 0x2bfe15e8ae695fb 0x13f21c5c8f50715)) (q (w 0xc8425d4b01893e 0x7f44994b03896e 0x1e404186a69267 0x1c5403a86b0960b) (w 0xd5c27a4b07960a 0x1a861a986a09613 0x29ee1a98a7b0889 0x1e54388813b0d59))) (q (q (w 0x256e17e895a9617 0x1dec38a80eb0ded 0x1c840758700961b 0x10342204b0f8f0e) (w 0x2c4e26a84b69623 0x1c4258ac353066d 0x19c258bc7910106 0x1cba58cc00f0016)) (q (w 0x2c6e008800f0016 0x44005800f0ca9 0x3c0088732963b 0xc9c2734b1f8016) (w 0x2812273c4ff0a06 0x11fa590c35505d6 0x114c23c4b2388a6 0x151c33a8548964b))))) (q (q (q (q (w 0xd541b087c08a8f 0xfe41fd87068a93 0xcc1e7803c8ceb 0x1dfc1fd86f08067) (w 0x2c9e4668336807b 0x5f2594c4d109fd 0xcd232cc5910cb2 0xbac19b433585d6)) (q (w 0x2cb61ce89529657 0x1f5a1c9c393055d 0x19d633a86f9081a 0x1392597c5350af5) (w 0x120423c44e58656 0x29462948a509663 0x15f233ac67511f9 0x1b1a272c57b09ca))) (q (q (w 0x22ec21848fd8292 0xee45458325115a 0x2cd626a84b89667 0x195259bc2ad0701) (w 0x110a59cc085010e 0x2cbc3924b3b86a6 0x2cf62a985510e46 0x2c7259fc48309e1)) (q (w 0x2b025a0c2070412 0x2c72560c2ab06f6 0x13f428184df0342 0x2d160a787109687) (w 0xae4113860b0b15 0xa6414b819d002e 0x18bc2ff80910672 0x7b42f288370b42)))) (q (q (q (w 0xd244928715160e 0xaac16584951686 0x1a9c0bf871b0e12 0x29b4497401788c6) (w 0x127c28245a189a2 0x154459e872503ba 0x141626f893f0e3a 0x1c9439185350b49)) (q (w 0x1c42305c5510aa6 0x2d140f8870d002e 0x182c38e847d154a 0xb8416b837d0d4e) (w 0x137c0e4817b0a0a 0x15ec599857e802f 0x28c28a85e885af 0x43413381990452))) (q (q (w 0x16dc2cb89c3052a 0x110c2e086510c12 0x51c38d83fb01de 0xaba051c7110e32) (w 0xe6429d83e9063a 0x16de24984fe8453 0x153c2a987250e3a 0x28e05187168b83)) (q (w 0x15d429d822906f6 0x8a616b826d0692 0x15e451888bb0145 0x1ba42e087230452) (w 0x9b414581dd0e1e 0x137c0e4834905ae 0x8a626f8a8e8147 0x2c1c59045758146)))))) (q (q (q (q (q (w 0x22ac0a1871f0e2a 0x1a9c38687110972 0xc7c2808b4103ae 0xabc38c87170dd2) (w 0x22b445d8a8b0e3a 0x15fc59e83f30772 0x5ec05185750af6 0xdec38c40a389be)) (q (w 0x28c1558505002e 0x28e02d8104802f 0x1c440a6882d0881 0x150c2b3824d0d8e) (w 0x1284530414387e6 0x15cc2b3450592ce 0x141625089670a0a 0x15ea2b9c14d0d8d))) (q (q (w 0x1d0c4bc457589a2 0x170626e8acc8af7 0x18be2b0860b8af2 0x1374388891912c1) (w 0xecc38b86e9055e 0x18bc45d8a8b12ce 0x127c2b0857b0e32 0x7c40a1457b8e1e)) (q (w 0x13744bc87190a06 0x50e4b384fd12ce 0x15ec0a185051639 0x14163148acc8287) (w 0x1c640a788b10889 0xb5c4c1826d06f6 0x1a9c38882df0692 0x14140f88b4109f2)))) (q (q (q (w 0x182456e82948c53 0x1c440a684450ca2 0x1c642a0857d04da 0x13744bc82af0d8e) (w 0xb7c1a4862909fe 0x14160a1857b0a0a 0x159a314c5430af1 0x14142a1857d0466)) (q (w 0x1c5a0a1c57b0286 0xbac1f0450585d6 0x18be1be82ae8af7 0x15e23a1c3211599) (w 0xb94252482d8836 0x852458c565035e 0x17542f5818502da 0x9a400d80ab0b1a))) (q (q (w 0x17c40f481eb04ca 0x6ec14985ff106e 0x7ac02182689463 0x17fc530c8370be2) (w 0x28c60dd82931462 0x12b2530c1bb14c1 0xf0412544ad8376 0x2a3e1fc871694db)) (q (w 0x297c0ed89d31639 0x2c8622984890976 0x7940f1811d0dd1 0x1c9c25e84e91482) (w 0x2cf616386549667 0x19525a1c05d0436 0x149c5a2c2c7073a 0x2d0e229805d1686))))) (q (q (q (q (w 0x2cf405d80b915f1 0xabc4c58309072a 0x114c5a18b03057e 0x2c4c599870e95f3) (w 0xabc47d84b7163a 0x13a259ec4531606 0xef459e817713a6 0xe4455485210a7e)) (q (w 0x2be438b830b00b6 0x12dc58182bf055e 0xb0422982e91686 0x148429f8b208617) (w 0x114c15683911552 0x135c1df8a1c877b 0xc2c24483bd055e 0x7c404c430b88a6))) (q (q (w 0xef60f781e9160e 0xce41ab85030e41 0x2be604c86a7160a 0x1952185c2bf0615) (w 0x158423c80310436 0x2d1422985270616 0x2c145a28520960b 0x21e44644b0588a6)) (q (w 0x8645058b1d09b2 0x21e622985350a46 0x71425b87430975 0x2c74229830b160a) (w 0x114c18582191416 0x2be444983bc9643 0x240438681a10346 0x6cc0ed804f163a)))) (q (q (q (w 0xaba0d1c17f0e2a 0x2c844c58b03057e 0xac40d143bd88a6 0x174244892b0582) (w 0x71458e849b08f2 0x14e443c8b05077a 0x114c1858b210a46 0x126c23c81a10716)) (q (w 0x1740e28489163a 0x148c4c58539077a 0x114c1858b051642 0x134c24a82ae8347) (w 0x12941548a5e8617 0x262c29c853d0616 0x122458e82190a46 0x11fc0d2805d038a))) (q (q (w 0xef60d1883508a6 0x195243cc17b038d 0x11fc10d89018316 0x2c161ce852695f3) (w 0x68c22983bd15f2 0x114c23f83bd1202 0x282458e43bd8346 0x20d423f81a509b2)) (q (w 0x114c1de84b70346 0x2c1c0ff890c9203 0x24ac18380990d4e 0x5fc41a848115f2) (w 0x12f425d81a308fe 0x1c3422983bd096e 0xb84173854d0a46 0x11fc0d284a50556))))))) (q (q (q (q (q (q (w 0x5ec39081a3106a 0x2c0c27481e503be 0x114c1de84b71202 0x2be402d8b328e1b) (w 0xe541d887170e1e 0x14dc47d898b0a42 0x20d43868499055e 0xba458184b70346)) (q (w 0x240422983bd0976 0x2c7410c898a8763 0x6941d88b130616 0x12dc0d1883508fe) (w 0x42a0d1c453077a 0xc0c1a143b180b6 0x2a2c1458580877b 0xb8617084a488ff))) (q (q (w 0x147405fc0bf0439 0xbac400451d8462 0xe1450c86888e1b 0x24360d187229203) (w 0x2be62a8854f0e3a 0x139c2b383b50715 0x1a9c0a787188717 0x135c2bf486f90de)) (q (w 0x2c8632284409627 0x1112599c1b30971 0x20c53d4b3d86a6 0x15162a282ae94f7) (w 0xb5c2be832712dd 0x22424b7c2df12ce 0x103a448c273028e 0xa342bf4b438796)))) (q (q (q (w 0x2c2a5a2c32f00d6 0x4434c486f90de 0x12ce16f84b28d33 0xbca33fc4610cfd) (w 0x51c35442f3853a 0x245e0ac89168d53 0x2b12036c06d1689 0x5343b44ac58552)) (q (w 0x1b6196806c8ed3 0xcb64c5854d0a45 0x412539c02714e5 0x1102585c0070012) (w 0xd543614b459116 0xbac5204b478f8e 0x11e416d84a49693 0x12d402e81c685b7))) (q (q (w 0x75c0e34b4b896e 0x2d36464848900ba 0x1242039c0730121 0x8e42b34a97952e) (w 0x1ad41ab87b88473 0x12dc58184e8969f 0x3c008868489d3 0xbac1f14b518016)) (q (w 0x2d5617584b096a7 0x2d5e27e832f1465 0x12c2173c2e70075 0x151c26146658cca) (w 0x109c4b844c389be 0x3c008816696b3 0x440b04b5b8016 0x17ee2e485fa96bb))))) (q (q (q (q (w 0x163a5afc3990a41 0xb644b24b6181a6 0x7fc3534965878a 0xf7c528856e96c7) (w 0x1c8c0d1871e94a3 0x152e2a585668347 0x2d9612d825d16b5 0x2d9e02c805d12a9)) (q (w 0x2c00780110d95 0x3c005801296d3 0x119c5844b6b8022 0x3e42df872b11f2) (w 0x2db603b835710ca 0x2dbe008800b02c5 0x44007800b0e71 0x2dce07586f896e3))) (q (q (w 0x21aa5bac12510ca 0x1bfa331c1bb0cc6 0x99413381bb01d6 0x2dde5ba85bb113e) (w 0x1f225bcc5350acd 0x2dca5bdc7b905d6 0xfec39e4b7381f2 0x1d025bec6830e82)) (q (w 0x2dfe00780110016 0x2e0607780f90dd1 0x2e0e0f5885d10c9 0x3c008800b0cd9) (w 0x2c660088b18970b 0x2e1e0f58893066d 0x4ec5c4c0751705 0x1ff435f87230376)))) (q (q (q (w 0x2e361b985029717 0x278a5c7c39915c9 0xe641f6895505ca 0x2e4e0fe82969723) (w 0x1ee25cac1350db1 0x1d44744b978106 0xf9c1574b9983f6 0x14cc2f686809737)) (q (w 0x1e72299c225042a 0x12b22f6c9491026 0x5ec12f4681897e 0x204e0df83e084bf) (w 0x154413782511461 0x1d409249498a9e 0x6ec5c44b9d81f2 0x2e862028612973f))) (q (q (w 0x28fa51cc2571471 0x1140e14a3f8502 0x102420286149747 0x7a45d181ec974b) (w 0x2e862048ba09747 0x14ae29585310cb1 0x7a40f5801b0309 0x2e9e1ae84448cb3)) (q (w 0x102420283531281 0x252c4ab8ba707f2 0x181c45e88f91116 0x250614b86010c0a) (w 0x2ea62c585d10cb1 0x15b2482c0871209 0xc642664bab8ab6 0x13361fc84428633)))))) (q (q (q (q (w 0xae25d6c3031469 0x186e2c782b98c36 0x27d216ec2dd0131 0x156c5584baf8606) (w 0x299c258455b955a 0x2ac62f8890304d2 0x2ec604283050685 0x159a5d9c0f50b05)) (q (w 0x171c2654bb58926 0x2ede17c84b88997 0xbf425c4bb989a6 0x8145844bbb89a6) (w 0x15c425483e0977b 0x22f44688a508953 0x13361b084cc94a3 0x9f4075840d107d))) (q (q (w 0x2efe24b8b28907f 0x22ea5e0c63b1339 0x25bc2264bc3954a 0xf461e88abc978b) (w 0x6f25e3c36109e5 0x14d42be41b7836e 0x20641c18342837b 0x2f261a4863e8707)) (q (w 0x140447a832b055d 0x2ece0788bb291eb 0x1134213c42712f1 0x2f3626e82ae9797) (w 0x15f25e7c1f103d9 0x1ec2c64bd19176 0x14ec2be4bd380fe 0x14025ebc2af17ab)))) (q (q (w 0xecc47a4bd989a2 0x2f6e42e81ea91eb 0x2f761fc80f914a1 0x12ec495805915dd) (w 0x277a5efc3030bba 0x22d45ee4be19742 0xbac5014bdd81f2 0x75c0ef84b897c7)) (w 0x29844a084ae97cb 0x17fc48181bb097e 0x250613a81fd052e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(11,139104395567134),(14,46),(17,62871522110316105037914252),(22,14094229639),(23,936862532081139847),(25,616553988218233288327626342535),(27,8892389116998885998797),(30,1008892084679827514),(54,1139523417747366029),(55,544755278406032920444406988938),(57,673463562802440916150167601159),(79,8597119583838905966732),(81,111610900471954),(86,1589832797848731696),(88,8117414157133615882380),(95,133055068405939),(99,940939013525403965817992208413),(100,73751411801025943633633427),(111,139104933011675),(113,4169432588349140631569),(131,14631010459),(132,123709286916303),(144,1558361475654434842),(161,1139547611097038878),(162,702614870398582801),(165,129207314849999),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(190,194621209362531),(194,1324114368224616454),(198,126455112851590),(205,37783211921949166198521888),(209,127001244287006),(214,114363102011527),(219,17780452848009533727295386665674227718),(222,1139547611231649980),(223,1562782060006162458),(224,37782510941170765541015584),(225,10994736881380184383498),(227,11544125578),(266,1378164161628233746),(270,133052988022930),(276,1139543210836074669),(283,1135043461982617785),(284,1121523863249158325),(286,121510196502728),(287,986403230916870298),(292,132506655015113),(303,16644513965),(304,202866405539872),(319,1094498968963268755),(338,309519165923789313519569469472),(339,127558852821063),(348,1837524727892598790),(356,11584965138294637936671),(362,15200585535083281694728),(363,1139540462124204220),(365,9150666051479267508390),(366,62871485216827956612153484),(368,1117024664621293736),(371,128104380047494),(374,109416679050661412314103857),(375,1085497268139303115),(376,7343049349592778218679346689310730),(377,262473514573395310948597170186),(378,12175328519691929477130),(389,8892398125847945208020),(391,8634116677870720508108),(396,2515288693821595332952751874785324),(406,9298276039463032750258),(410,12322906976431257542726),(445,132506252378321),(449,72543814313632103021019278),(453,623997044324500793410673049772),(454,1522279351851835410),(457,116012168577171),(466,127558852821199),(470,70730204160228680669446282),(471,1103511116020621519),(472,119860391796882),(478,1058466322915647630),(488,1121528813467697312),(489,76473708765686172778922184),(492,136905574113449),(493,130306826453197),(499,1121523315976560841),(510,76171514199766513923891408),(519,123709890977992),(520,15503868039),(531,136904298963101),(537,1135030266232520860),(538,1585329197751205905),(542,1058466873409249419),(552,1090000867430719627),(554,15705358563),(555,16242229475),(556,16242262243),(562,8892393620597372199057),(568,8892393620048891740359),(573,1139539913509396685),(575,9335151509361906786461),(580,1094504467595583690),(581,13577348635934797078569),(582,5050916748228279694518374927654944),(583,7627077364375599745628965194629160),(584,13282196222757367775272),(590,128657491878089),(593,623996742093032377856596467912),(596,7708172341677700124820318760296474),(598,13355929156955920621615),(601,1139543211507310793),(609,76473708765689468830515373),(613,2271899778577775211286597128749090),(614,106390084321065885076029457),(615,7383693401798483610300883088785451),(626,9335151511563211866284),(627,9298244509318241452204),(628,9298240006267967209642),(630,1711498158918238300),(642,981843547941068830),(644,1135039612953878729),(645,76473745663681218024734920),(654,16443400371),(661,2535600817310809674953263623241762),(662,1085496717980852429),(663,16309305557),(665,4427745561524495081490),(674,1139545409590984885),(675,9150688575525389566132),(676,1080977166776803345),(677,9298280542513306992820),(682,213863065600102),(685,37783396411922745173442592),(697,53330676293662),(698,1139544862318485692),(701,12765628834750780792858),(705,14351864145614343323654),(706,133055538421906),(707,14499438098204019736582),(708,14647012050793696149510),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,3023169),(714,3514655),(715,3547451),(716,309519165923766794971811274812),(719,3481873),(720,1139543212648267957),(721,3547409),(722,139104597410001),(725,3449113),(726,3547417),(730,3416349),(731,1121528814205984944),(732,309517654212945806846964482062),(736,139104932995309),(737,3547423),(738,14499591230488700059682),(739,14647165183078376472610),(740,14794739135668052885538),(741,1044962120431968425),(742,215512333041766),(743,1589797059895279630),(744,3186983),(747,11031603344631304355874),(748,3219755),(749,1058462474557808840),(750,129207784521866),(751,1445681871819456550),(753,3481903),(755,3547439),(756,34458075442046894512341010),(758,131951059410991),(760,3383611),(761,2580783),(764,3121467),(765,11695686131284848214050),(766,80273610948675),(772,3547457),(773,1139547611298930908),(774,16617053865335653605904364094353457167),(775,222109402808422),(776,14647165200672710262850),(777,14942313105852063088706),(778,15052993570294320398402),(779,3219811),(780,1117024664487215302),(781,252561531298705554139634548742),(782,224308426063974),(783,3285347),(784,76473745650166570851860680),(786,3318091),(788,1139547610761887925),(790,3481935),(791,1085484072456257681),(793,8892375600151817486536),(796,1139547611231781084),(797,2842911),(799,1121528814205984976),(801,80273610948709),(804,1121531013564825808),(806,1058469622188753101),(807,10551893412126692425745),(809,3285357),(810,80273610948638),(812,91284746525813397331984424),(815,1058466323184050376),(816,1085496717980950733),(817,32644945066125572801159182),(818,1562807901146923050),(822,1035908187906162790),(824,1089951383434608754),(826,1135030266030686301),(827,4169450602747650113553),(828,1080944184179867760),(831,297140974714950986839901093940),(832,109412398870107956040917039),(833,702641815480746012),(834,1116972981198831736),(835,436892596644823057),(836,12765561280206010277917),(837,127008761307271),(838,3449209),(839,15503999111),(840,1040447525755445386),(841,130306356682952),(843,74962367014719950362837190),(844,98968060395688),(848,4169450606599229530144),(852,563003284097728541),(869,80273610948632),(886,11806208973589243494429),(887,9335169527061703000269),(901,309514329630138468605683433504),(902,9298212923638247186507),(916,986399382491603098),(917,24181431293125797785845777),(919,80273610948666),(921,80273610948672),(922,1085489020191482032),(924,927821796849270862),(926,981864992377716826),(928,1008886590141939808),(929,16712048843),(931,76473708761179823231574216),(933,109411771653769707727052827),(935,1562766664964194318),(937,282270278151781429998077952006),(939,11585118263981107462170),(941,1135006073687965820),(942,1053962173532463305),(945,14020088505352482938909),(946,113809520967815),(947,309517654212968340240143351840),(948,4464548965583463874585),(949,1445681871819456526),(950,120410684883144),(951,123615100291544634567647238),(954,127558852591751),(1031,13429788191944845393964),(1032,11806479223652350337056),(1033,27808651491857247890653210),(1034,12322934001327489499206),(1035,14228791499),(1036,113813011112078),(1037,11142049619144025038865),(1038,3383583),(1039,2629919),(1040,114859759342597481028821024),(1041,1292568831210160160),(1042,10551947470165694996502),(1043,86447346669357241903620118),(1044,94017909022854),(1045,1058459725644046478),(1046,1139544861982810317),(1047,1292568830941724704),(1048,139104932831451),(1049,1008859099196284955),(1050,1094503917638443206),(1051,3383599),(1052,1585320400517603359),(1053,1035947767907999771),(1054,936862535503929483),(1055,37782510797047329315872797),(1056,8855473062466563088465),(1057,1080943081916342302),(1058,3579082717203458818077),(1059,1058466873409683663),(1060,117269494144196338226946082),(1061,116562125701262),(1062,34156139382775536758947882),(1063,116562259992721),(1064,1053908840372248633),(1065,954876934080757899),(1066,76473524293741835720483018),(1067,2515288693821595256373964144181282),(1068,309519165923712734181814820878),(1069,11806425149669892284448),(1070,2482463),(1071,8855139778499468304443),(1072,792347517355601883927392223264),(1073,1585329197751148561),(1074,10551947470165694996494),(1075,86441775180659589822799886),(1076,1080956830509564006),(1077,11142315338119512449038),(1078,1360145914559447054),(1079,15033565217),(1080,226505905537056),(1081,1013423728900579470),(1082,11806479192865622130736),(1083,1364608281359892494),(1084,12148105354),(1085,1445688469694529562),(1086,1139543212648366288),(1087,1139543212648120490),(1088,127007485771918),(1089,1139547611231568050),(1090,19647258394216945615552526),(1091,3121505),(1092,1292586425543950368),(1093,3514721),(1094,2892097),(1095,37781330205425513064038426),(1096,29319845686888028321480733),(1097,2744623),(1098,3121473),(1099,707150362641645626),(1100,3383643),(1101,2892123),(1102,2842939),(1103,3416379),(1104,2580767),(1105,3121499),(1106,1134987379708313724),(1107,2028448957264014187371642338213922),(1108,1013431426891784399),(1109,127007553347786),(1110,139103322218696),(1111,1139531116141191322),(1112,16108036281),(1113,1445681871819423758),(1114,1414228693312036890),(1115,9335065931623943520416),(1116,1058470171206344843),(1117,139103053766856),(1118,3416445),(1119,74957828291418468139728920),(1120,14315123807345938333762),(1121,1040445877025063113),(1122,16644980800),(1123,1139547611231699122),(1124,1094504467595583658),(1125,19647258394225192422604814),(1126,3383631),(1127,2892111),(1128,3416411),(1129,9298280537558256320614),(1130,127007553347726),(1131,2744607),(1132,103915862712458),(1133,1139543210634641553),(1134,936862535235272838),(1135,990912328639307915),(1136,1134992872366907451),(1137,1035913683047817277),(1138,1089956879381569597),(1139,11806479192865622065184),(1140,19647110820264355939139598),(1141,122407096840658888262115334),(1142,14508844000472858901004302),(1143,132505111175335),(1144,9150670557827942449320),(1145,126454307012635),(1146,132505983910064),(1147,8855446075509857976462),(1148,3481969),(1149,133605831188693),(1150,35736342741009),(1151,129206173802669),(1152,15828256725347812728861),(1153,3383659),(1154,1040445877024596103),(1155,94905289007684416478355482),(1156,11806208971939372072977),(1157,19647110820272602746191886),(1158,129208119345182),(1159,8486488675484553076870),(1160,123709890822301),(1161,1094495670428213395),(1162,136905573728361),(1163,2089335797133173826439968242941962),(1164,132506990542897),(1165,11142315338119445266446),(1166,1855518784631472160),(1167,19647258394225192691040270),(1168,1418669620776599584),(1169,136347495784491),(1170,132505379938511),(1171,129207784136843),(1172,1058466322848465038),(1173,129207784038539),(1174,1139543212648317098),(1175,1139544862318485724),(1176,1139531116342493384),(1177,34156139369243293977493518),(1178,3481963),(1179,32342381569829139229523994),(1180,139104060407989),(1181,3416427),(1182,139102986403949),(1183,1085497268072218825),(1184,20771479611373918284407259527203119136),(1185,1058466323049865370),(1186,1139547609218121885),(1187,131951059542065),(1188,2454436501159933558788927737159714),(1189,14020088508102268911676),(1190,10588994098295986184221),(1191,1013425378772484246),(1192,1035943376841785487),(1193,1035943376841785478),(1194,133605361270938),(1195,13577366650333239574576),(1196,127007486197902),(1197,1058469622188712090),(1198,114363102093451),(1199,34156139261147557071765518),(1200,3579078213603831447581),(1201,702630265642000443),(1202,121510129402006),(1203,1810641),(1204,132505044336841),(1205,120410617782426),(1206,9150670557827942711496),(1207,16980254908),(1208,1843404),(1209,103915929870492),(1210,115462613680263),(1211,120410617741466),(1212,16711950540),(1213,14228750535),(1214,58828167438379),(1215,1121528813870399695),(1216,13577312604388260962352),(1217,16980476117),(1218,3579082717203525926944),(1219,3023201),(1220,1139539913039519898),(1221,133605831123122),(1222,1094498968963555482),(1223,1058466322915647686),(1224,14094508182),(1225,157786428899360),(1226,3579082699059637731350),(1227,11806208973589042167833),(1228,98416760938634),(1229,136905506832565),(1230,104576031414278396255133725),(1231,1099011915513651410),(1232,1292566082363932698),(1233,8634067138824709456076),(1234,11806479192865420607517),(1235,9298244509318241820880),(1236,4169401060405050687502),(1237,13356005721448725102666),(1238,1121528813870252208),(1239,1085495067773632685),(1240,157786428801056),(1241,3579028655864109285390),(1242,24181431311140196295327758),(1243,10551803340134145040406),(1244,7785453852792479875210),(1245,127007687565462),(1246,12765709902292852490266),(1247,936862535235461264),(1248,190771777732640),(1249,3579082731498653351962),(1250,1139540462862180509),(1251,1139539913509298381),(1252,127558852665479),(1253,10883876259756947619846),(1254,3579028681705518579744),(1255,3579028655864109285398),(1256,13577312604388730871887),(1257,132506655146153),(1258,1585320400450560032),(1259,8265136760399987286172),(1260,126455716831366),(1261,9298244509318241714379),(1262,228704928890912),(1263,122105197422654854925770786),(1264,1139539913106366621),(1265,14832722120),(1266,1418702609883824188),(1267,66499000698578620929720463),(1268,14161641672),(1269,309514329630138468605683425297),(1270,123616834470152191827386402),(1271,127007485812883),(1272,2434178864865468816020628893401122),(1273,113813011087441),(1274,114363102478471),(1275,133606435250389),(1276,23879015370781403396653070),(1277,34458075464564892649193490),(1278,1058460825156141226),(1279,8634058125577939419334),(1280,29319808793396580555415574),(1281,12765561280205473407007),(1282,29319845686895725909377038),(1283,1058460275534053515),(1284,139104530219189),(1285,136904701657257),(1286,136354475966663),(1287,936862535235461255),(1288,1139544860908757171),(1289,240188175867049786649616834577),(1290,136905506963637),(1291,9150679558428785262739),(1292,3514715),(1293,1058466873409683661),(1294,9298276039463033012434),(1295,129758143275051),(1296,309519165813032273038830600224),(1297,1121528813870244045),(1298,34458075581659033186435112),(1299,8707921672962785788108),(1300,133606435250377),(1301,626471413208890032881827225804),(1302,1139544312227045589),(1303,1058460275534569670),(1304,155186539809360769894013406616960666820642),(1305,9298244509318241714380),(1306,120960977551507),(1307,1292583126337929242),(1308,11806461196059701379097),(1309,139104396075212),(1310,1139544860908757149),(1311,123617277192009961460531234),(1312,4612172457219889520669),(1313,104576695564619044209549341),(1314,1914091971287842864),(1315,282275719461735382393766887430),(1316,1292568831210225696),(1317,133597307232307),(1318,12684976266),(1319,123708816728209),(1320,1032515441575152628765896966170),(1321,134156726722611),(1322,24181431311140196295327761),(1323,133605428519114),(1324,193528878342176),(1325,76473450461721297466007696),(1326,9298240006267967611082),(1327,76171292834334579537576138),(1329,76473450479738995181469900),(1330,120960977551387),(1331,120960976511003),(1332,1589821252104241226),(1333,3579082731498653696032),(1334,116010826219686),(1335,9335169527061367455956),(1336,66498742345067554189582476),(1337,14094033031),(1338,127558852591785),(1339,1062978719844114637),(1340,1121528814004502732),(1341,34155733428288629485338655),(1342,12765628834750780817487),(1343,100957333674368742474727496),(1344,14020088509751939129436),(1345,235851754471504),(1346,1013430876330262673),(1347,98832305488410670100766730),(1348,139102986313901),(1349,139103053611165),(1350,1139540461520126109),(1351,981853444753825822),(1352,76171477315286115515269330),(1353,16644833485),(1354,94905289007702009469853725),(1355,2434149150677748454006948261855266),(1356,1139547061408858332),(1357,10551947455322220896270),(1358,132506655146185),(1359,136904701657289),(1360,1094495119531548811),(1361,1094507216374653129),(1362,132506990485680),(1363,1040448076048335047),(1364,139104530219221),(1365,209463475404832),(1366,4612208489316651335712),(1367,1139531116342476954),(1368,1022604971449958754996294475818),(1369,1135043461982617789),(1370,73450951463264434129682638),(1371,986403781008212107),(1372,29319845686869884500394006),(1373,139104396075209),(1374,1085491220020101280),(1375,132506252443808),(1376,9298244509318174744777),(1377,8265082710607321956496),(1378,626470808782878213465190285513),(1379,19647258443765338347929626),(1380,98416425255046),(1381,121510733349021),(1382,2040012),(1383,133605831172274),(1384,2150183021712667094620374800023562),(1385,133605831172277),(1386,16616688737389691836617105506075492358),(1387,11806208973588706598929),(1388,117111881121927),(1389,67707557569739948162424879),(1390,136905574121529),(1391,1139539913106604205),(1392,1085496718383489169),(1393,11806479192865622130720),(1394,120410617364630),(1395,127007083511974),(1396,101166211055667),(1397,127008761307302),(1398,139104932921525),(1399,986402131404865678),(1400,76473561110659443088392348),(1401,1950085030084952102),(1402,14161666190),(1403,1630414672719790122),(1404,15771574302),(1405,96718677547955175890878481),(1406,1121528813870399654),(1407,127007486189734),(1408,1121528814205796553),(1409,129207784546474),(1410,133605830836371),(1411,113259361722383),(1412,13577312602188029493265),(1413,10470252679),(1414,113260167282715),(1415,131951865233435),(1416,1585335794820972573),(1417,1139539913106628796),(1418,12322934001327489499150),(1419,113253993013263),(1420,1089970077414260850),(1421,98967590600762),(1422,98967590600734),(1423,98967590600768),(1424,226505905635360),(1425,1094503917571063974),(1426,1094503917638443174),(1427,1860030631871332366),(1428,1139543212648366256),(1429,12322906976431257542670),(1430,8966153560996902494342),(1431,1139547611231781052),(1432,127008760971369),(1433,129758144315435),(1434,1085496716369961130),(1435,8265100726655300206736),(1436,932325396946477086),(1437,12987016787981905813536),(1438,1585329197751590944),(1439,13577348635934797389872),(1440,1085466478122246174),(1441,15101305051),(1442,235851754471456),(1443,9298086833846011830353),(1444,37782916841612276182507549),(1445,129758144512172),(1446,1094504467595583665),(1447,8265069165717538734161),(1448,1116991675178483832),(1449,12765628834200420999194),(1450,13355924648408021327914),(1451,9298244509318241714317),(1452,15101304989),(1453,124806650757288),(1454,6641602578041531351174),(1455,134156727894235),(1456,1012654900665982928595003260938),(1457,648580472037040158),(1458,136904432885932),(1459,133605361016971),(1460,98967590600728),(1461,1053941280395296874),(1462,2292167328366708793777896890294289),(1463,810742502403670154),(1464,927840490828922958),(1465,981870484633411611),(1466,86446239585456102966550542),(1467,38884340828257813667862648739894386702),(1468,1139547611231748280),(1469,8265123242997524987979),(1470,67707889381477186628796509),(1471,1008905284121591904),(1472,85768014356507),(1473,225322920576877649162462814222),(1474,1035926881885814886),(1475,24181431311148993462222862),(1476,225322920576877649162462814225),(1477,4908922523547625601238539262361647),(1478,1085495067438088337),(1479,133605360877718),(1480,133606300934298),(1481,11806425149670160719904),(1482,1008859097451470879),(1483,8265069139324829949967),(1484,19647110815760756311769105),(1485,9187519004480322003148),(1486,86441553675605619815735313),(1487,264946673646399610962649014289),(1488,122408351372412926619615298),(1489,747805852612901954708832616486),(1490,123315045737123898500644930),(1491,1585329197751541792),(1492,50180425894263872336332128754988285986),(1493,14020088512500382269497),(1494,1058466873409659027),(1495,1058466322915647623),(1496,986402681496150155),(1497,117570471193471488694116358),(1498,1121530463808970936),(1499,1062978718568915114),(1500,1085496716705767594),(1501,1085496717511073962),(1502,13577312602188029632529),(1503,9335137998015349260457),(1504,86744375574962615928217629),(1505,9335137998564434337968),(1506,1139534415548350624),(1507,13577312604388260708369),(1508,1121528814205984849),(1509,1121520016233332893),(1510,1139543212782420168),(1511,1360184397399375886),(1512,1139544860841803964),(1513,122406174417886809864421391),(1514,1139544311153205436),(1515,9335146996966455050428),(1516,1139543212648169648),(1517,1292559484488859662),(1518,8458542304514273450104985848602655),(1519,129207784661199),(1520,170157800778040553344717729201773397532706),(1521,104576031414278396255363103),(1522,129206173704365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140428184e114f1 0x18be1bc862e89c3 0x6ec1324a6189c2 0x99405589fa94f3) (w 0x33c4124be784d2 0x6f41728a8a97d3 0x5fc12542e596f2 0x2fb62298a0897d7)) (q (w 0x15f25f7c37d127d 0xdf42814bf187e6 0x15742784bf3892a 0x2fde0fe898497eb) (w 0x2a32272c54309c9 0x7c5d94bef97de 0x2fee51482ae97f3 0x21922acc55909e1))) (q (q (w 0x2a45234bfd8106 0x9fe10d827e948f 0x108e211837b1795 0x6ec43585f304d1) (w 0xfe44c98b9c8be7 0xe2e1c584fe9797 0x2e325ffc2b108f9 0x16bc07f4c01892e)) (q (w 0x21740f745898b12 0x29442dd45af824e 0xa1e2fd82869807 0x15ba2fdc04f0239) (w 0x1d44424c0587f2 0x78c0ee85b6980f 0x301e0fd8c069813 0x152435883530d79)))) (q (q (q (w 0x265607689948a93 0x140a605c07f11d5 0x30361b984a10412 0x49a5ffc17f17fd) (w 0x3c5b74c0f8106 0x2ede26b8bb696df 0x1a62608c59309e1 0x1ffa609c2070412)) (q (w 0x277a60ac80509a2 0xfec4ca4c1791d6 0x7ec03c891e932b 0x291652285be9833) (w 0x2cea4c0c1fd1301 0x274260dc981130e 0x2c5a4e8cb3b130e 0x2b459d4c1d83fa))) (q (q (w 0xbac4de40ad86a6 0x1b0c1fc86b2937b 0x30861928380983f 0x201a547ca8f0e4d) (w 0x1f42611c701050a 0x216a612c70101da 0x30a659d8c27911a 0x18525e0cbc11535)) (q (w 0x2a6a615c40b080e 0x3bc37b4c2d8b86 0x98c0f54c2f8f6e 0x79e0f3826884c7) (w 0x30c630385f7052e 0x6762c1819d0b15 0x42a619c30700bd 0x2e7a61ac0070012))))) (q (q (q (q (w 0x40439c4c3783f6 0x248c3ff4c398206 0x30f624b85029877 0x27e261fc54f0f85) (w 0x3002620c29b053a 0x87c4ef4c018412 0x8ae115856c9887 0x311622a818b02cd)) (q (w 0x311e3df84bf0f81 0x312639285510e39 0x3c00580110cf1 0x31360a386f69897) (w 0x1f2c39d87a7114d 0x1fa43d788a6989f 0xfd430a4c518e9a 0x20041fc87ce98a7))) (q (q (w 0xa3c0f0811698ab 0x315e09886f283c3 0x18fa164c1bb0591 0xfec4ce4c5989ba) (w 0x6ec3328a0298b7 0x317e0eb8b6e98bb 0x30b43204c618356 0x316e62d8131185b)) (q (w 0x318e098813b0d49 0x241a5b1cb630e41 0x2034382872501d6 0x6ec3fd4c658f16) (w 0x30b45214c678f0e 0x318c0a286a6985b 0x1dec041870e828b 0x31a62a987f098c7)))) (q (q (q (w 0x257a4dbc131136d 0x1bea4afc1b3097a 0x4ec5e5412d825a 0x1b840a6879c9797) (w 0x4f409b86d098d7 0x15ce09e857298db 0x44007800b0e79 0x31c6206870498df)) (q (w 0x31ce37b840d0f8d 0x31d6403840d0e01 0x15c2638cc711019 0x32a63bc7c7188e) (w 0x45608a811b0776 0x2d2a1ddc3030bb9 0xebc11b45dd89a2 0x15361d7854c9697))) (q (q (w 0x1f5a23ac4750789 0x140263cc78d01f2 0x15443c54c7b8642 0x3640b34c7d8f06) (w 0x15443fa4c7f81ae 0x31943ff4c818a9e 0x320e2a9880898cb 0x1afc642c54f0d81)) (q (w 0x1f0c1aa86be990f 0x203441f87049913 0xb0430c4c8b8f16 0x1e340dd8800991b) (w 0x31c421e87d4991f 0x324640683f307f2 0x320e6408c830fed 0x1f12649c54f1009)))))) (q (q (q (q (q (w 0x154c3f94c3f987e 0x1ef42a987c2992b 0x19141aa8b26992f 0x3c0058b5c964f) (w 0x318c07c87b696bb 0x326609381230106 0x212a506ca0d0789 0xf43be4c9b8582)) (q (w 0x13d42338338807b 0x140419089fe993b 0x1df264fc2c11156 0x1a12650c6f101da) (w 0x11bc19c4ca38202 0x179c46681ed194b 0x632339c67d0ce6 0x7fc07140318062))) (q (q (w 0x6240d5847881c7 0x329e0b184ba88f3 0x201243bc87703d5 0x1c025e3c6c1178e) (w 0x1f42352c6a506c2 0x15443ea4ca99296 0x15443ff4cab8f9a 0x26c171803a995b)) (q (w 0x6c41734095812a 0xb9e2108a2a85c7 0x130a210c45d152d 0x57c29544c382f6) (w 0x132e22f84ca82bf 0x301a18cc45f0631 0x4e45cc452b8272 0x5a60b489489457)))) (q (q (q (w 0xb9a41fc131107d 0x11840af42e78a76 0x25261038a6082bf 0xcda4cac1311329) (w 0xaac59b4a6186aa 0x2cde2c28a72952f 0x28a0edc1db16dd 0x149c1f683e90436)) (q (w 0x2e66077870696df 0x301e393812b0e0d 0x32be390812b0e01 0x113242cc35710b1) (w 0x4b438c4cb18826 0x1b82096c1450d6a 0x12144534145995e 0x322c3f148a7890e))) (q (q (w 0x99c52986889917 0x7b2344c5f11132 0x2162657c72b08de 0x3ac133485983fe) (w 0x17ca65ac27d1967 0xddc4b845f38106 0x170c5f44377889a 0x1aac03a8a9a97d3)) (q (w 0x287265bc77d0de2 0xe645b78cb991f6 0x174c000818496df 0x60ae85c50bd2) (w 0x422d845f0959 0x7bc0e882230322 0x6ec43582c904d2 0x227c49d85e30003))))) (q (q (q (q (w 0x57607c85bb0b7e 0xb220c8c86d0e3d 0x2dcc38b445b841e 0x32dc387445f9702) (w 0x20c0ae8bfc90db 0x13a60b184e8996f 0x285e1ce821b142d 0x1c4265dc5510cd9)) (q (w 0x262636cc6d0ae6 0x7ba089c09d0226 0x1b3a60ec1e9183a 0x63265ec777029a) (w 0x2d2c2a6824b02f2 0xe6408183ec8a9b 0x1aa41f987cd0dfa 0x9d40fe87690382))) (q (q (w 0x1fe43cc87f30dba 0x14925a5cc7d0aa2 0x259421c82450772 0x31b45a58cba8773) (w 0x320c21d801d142e 0xfe45558c049697 0x32ee08187289557 0x49a65fc5510ff1)) (q (w 0xd4c0418871103a 0x2476136891c90e3 0x22be15d88af055d 0x1b8a2efc5df052d) (w 0x15443cc4cc184ae 0x209440f885a9987 0x312436e87cd04ae 0x216a662cc7d0aa2)))) (q (q (q (w 0xd746294cc78c12 0x34422284410b1e 0x181c445883906b2 0x1f3412b80d310b6) (w 0x1eac3f386dd0e3a 0x7466285510e8a 0x98427a4c53807e 0x281e0428a0684c3)) (q (w 0x984328855d198d 0x330a662c1fd088a 0x238c4c24c5398a6 0x1ef2663c3f3083e) (w 0xfbc174830514f6 0x154438e81fd198e 0x745a58c531986 0x285c6404cc998da))) (q (q (w 0x332e2a8866d0876 0x315c3884cc99992 0xfa41cc8c8098af 0x16c0fe8c53198e) (w 0x746648cc30aa2 0xbca5a5cccb1696 0xbce1f083df074e 0x330c5a5813d1891)) (q (w 0x314e2a887f29697 0xe8c5064b4b9696 0x2a42c78637071a 0x170c41288650032) (w 0x11044e18651070a 0x1da2663c0f90876 0xfcc20f86dd11c6 0x13d23b4c39907da))))))) (q (q (q (q (q (q (w 0x1492664c2990aba 0x4f43744ccb8722 0x1c5262bcc57028e 0x333e3c88ccd827a) (w 0x1b02668c41f07d9 0x1f141a48361140e 0x222c6488b3b0886 0x239c4a086070ffe)) (q (w 0x7f43f687b3101a 0x334e61d82689923 0x1b043e285f1140e 0xd241b083530bfe) (w 0xfec0778891052e 0x1e2c3b981fd04e6 0x11b4579864099ab 0xd041748c5d07c2))) (q (q (w 0xfcc54582bb06da 0x1c403180cb023a 0x28245cf8b830d82 0x11543ff8c3b1552) (w 0x20143b981fd0fee 0x3e4641800d0f42 0x12f45e3436d8f16 0x16fc0d988f90972)) (q (w 0x2bce3608b9d1712 0x16fc47c862d1939 0x2f1e1a98bfd0106 0x20644158a8b17ad) (w 0xdb41838af3010a 0x1f1466a87051906 0x7f43c58c91178e 0x20143fb87730f42)))) (q (q (q (w 0x30ec0318c3286db 0x9a403886c10366 0x20742f88865173a 0xdb413682970bfe) (w 0x1c9407c8bc70f8a 0x7f43ea8cd50e0a 0x1e8440287730f16 0x2e1a031cb4b0fee)) (q (w 0x30ec39283530106 0xba418283090f8a 0x7f4641806312aa 0x2d2c3d088050ee6) (w 0xdb650b8c8280c7 0x2d2c21d80630d0a 0x8ae115829480c7 0x33c32885c3104d))) (q (q (w 0x1ecc3aa8cc70882 0xfc39287d50f16 0x9c413788a695e7 0x229e47c829709ea) (w 0x1114328864b0c12 0x17fc45385be978f 0x154c57948a7903a 0x2f5e5a587f70f42)) (q (w 0x1d544ae8349178d 0x2f1e3c587ed0f66 0x1f141a988a717f9 0x1ecc3aa81fd178e) (w 0x1c943ea878b0fda 0x2f5c1fa83f70ee6 0x1e8403187f70faa 0x2642453cb4b100a))))) (q (q (q (q (w 0x207449889b7019e 0xa5c64185ff0732 0x9cc40281fd1922 0x40c39287730e0a) (w 0x1e8402d878b114e 0xdb2031c0631696 0x18c342836d8876 0x4f439240639696)) (q (w 0x2d2c3d08063114f 0x20f602e883c80c7 0x156a3a3c747055d 0x2f1e1fc89b784ea) (w 0x1d1e492875d0e8d 0x1fc46248cb70f7a 0x1e645e387f91552 0x743aecc7d0aa2))) (q (q (w 0x1154641850700c6 0x331c5f4865097af 0x2aec1ea4be98882 0x10ec1f9892f0a76) (w 0x2f1c3fc8c4917d2 0x15443a287ab0f32 0x320c283803f18fa 0xcb2619c06317ae)) (q (w 0x58c0ba8165125a 0x320c50b817582ce 0x30cc031843b17ae 0xaa4190896c942f) (w 0x27ca5ebc9ff067e 0x15443e649f385d2 0x92a50bca171867 0x2ca447881a5035e)))) (q (q (q (w 0x92c4ec81af89a2 0x24b40ec85dc91e3 0x2f0e2bb8bc293b3 0x6325f0c81117c1) (w 0x8c45084c9191de 0x320c1cc83ec8463 0x26dc3fc4a11942e 0xfcc63e85510f32)) (q (w 0x7c44734a119422 0x15443b48798993b 0x1da650b8c831422 0x92a508c925067d) (w 0x2f42934cc79922 0x1d740314cd58176 0x30cc00e84550a0e 0x48c624475d9906))) (q (q (w 0x33c22086510b86 0x2dbc1f9841b12ca 0x59402d810307d2 0x33540738399159e) (w 0x1da464184550eba 0x2dbe5fe87268ebb 0x134c1cc83b907d1 0x16408184b909a2)) (q (w 0x1da421d817500b6 0x285c641875d00c6 0x2a241f28be480b7 0x23c40d781a716b6) (w 0x15344a941758a7a 0x2f466a852502ea 0x18c02d80bb016e 0x285c641875d0ed2)))))) (q (q (q (q (q (w 0x1c7c2bd871480b7 0x16e636805a82eb 0x28720d7c373140d 0xfc420f830908aa) (w 0x23ec21743b987da 0x15361b98bb087cb 0x6cc406830710fd 0x2e7c43b81c10ffe)) (q (w 0x3e409e807503f6 0x2aa4406475d8e4a 0xbec15d83f9055e 0xd0c1a28af308aa) (w 0x1b041b98085035e 0x141c392813d0eba 0x32ba0d7c78b0faa 0x20c09e81fb06aa))) (q (q (w 0x7dc1118a248ebb 0x9a416483e303a2 0x1ffc61d82eb10d6 0x20c3c580f90fda) (w 0x9d45ee41d18ee6 0xba44fc4223913e 0x6cc23784b90ed3 0x21fe04181eb03da)) (q (w 0x21fc0f888db1475 0x129c111880d182a 0x178c3ae86c103a2 0x16ec2df889f11a2) (w 0x3e40d787c517fa 0x18c27587d50f16 0x1e84392813d0fee 0x141c02d87730d0a)))) (q (q (q (w 0x3ac4fc41af9906 0xee42d7870508de 0x30ec3e2898d0106 0xc2418280cf08aa) (w 0xe644aa8b8f05d2 0x6bc3c587f70ee6 0x1e84392813d1906 0x6be1b6805b0d0a)) (q (w 0x29e20e8c0d7171d 0x8fc4c7436d841e 0x2f940e343b98606 0x25d23aec5010972) (w 0xe860048ad90742 0x92a3b9c009166d 0x2bac28f847d1162 0x23c629d8cca90ff))) (q (q (w 0x253a4c6c0570689 0x285e1b181090722 0x253a512c21b1609 0xfa21c9c3cb0726) (w 0x35c487494f85fe 0xc144ae83ee921f 0x216c0fe88b295e7 0x253e4a789a29167)) (q (w 0x1c5437b8cb50ef5 0x2cde17b8970960b 0x25c25d8c2f912e1 0x2ec4455896d09a6) (w 0xb9c0844c158796 0x26ea173c36f06c6 0xc7c1874caf819e 0x1e442c4cb59156))))) (q (q (q (q (w 0x25c41cc864c90b3 0x268a665c3c707a6 0x13a266bc2ad072a 0xa4a0b9c16702e6) (w 0x4fc37844e98b26 0x15ec3eb4cd98d9e 0x1f5a66dc8010f8e 0x24841344b999732)) (q (w 0x32a665487ce9243 0x118431a81990b91 0xe3447388210396 0x172614a856f074e) (w 0x20743e78bfd0f7d 0xa5c44785ff0376 0x1e8c25f8b4899bb 0x1bcc3c9879b0f22))) (q (q (w 0x3e41ef4b498f3a 0x1f142a887bc99bf 0x209431d8cde8f7b 0x338e0dd8b8299c3) (w 0x1e6a667cccf0f71 0x1e4a672c7dd027a 0x29c2f44ce7827a 0x228c4a54ce98442)) (q (w 0x2dec38c82751406 0x1e543ef87c90fba 0x339e67387169147 0x12a2672cce50e3d) (w 0x17fc3008899117a 0x95c617892115c6 0x9d43e286d51222 0x1edc3c883cd0796)))) (q (q (q (w 0xfcc3dc87bf0f8e 0x1bcc54a801c8953 0xa5a490c1f111ce 0x248438387a304e6) (w 0x15ec32086090b2e 0x72490c1f11702 0x2dcc54ac27519ba 0x7c438b87d70f26)) (q (w 0x200454a879a99bb 0x33745c089210e3e 0xf2c47a891103e2 0x1bda490c3f3088e) (w 0xf2c48886d5027e 0x204a54ac7b90f22 0x1be266ec2eb1702 0x3374675c717025e))) (q (q (w 0x4ac3884ced91c2 0x33b2095c6f30da2 0x4bc37f4ced8376 0x740958ced0e3e) (w 0x33b61f983cb1222 0x204c677c1bb0039 0x1c6413a80f919e3 0x1f243ee879516f6)) (q (w 0x2a541f98ced0fca 0x33ce09a86c499db 0xbac077827d1025 0x222c66684409027) (w 0x1e4413a8c770d3a 0x1e741a982a4999b 0x13144f842a58382 0x6643a687e9074e)))))))) (q (q (q (q (q (q (q (w 0x2b8c4a58c050ae2 0x1d2a262c2751042 0x13143ce894b097e 0x15ec17583dd054a) (w 0x240c44c86510c12 0x110432388bd0c8a 0x1e4c13a8ca8854b 0x1a76541869c898b)) (q (w 0x1d2e3e884c506a6 0x1e4c3cd8be30e21 0x1914304889911ce 0x1c424f8c4410ca2) (w 0xbac1528a03178e 0xa9622086451132 0x9d413480a90b91 0x1e6c07c882519be))) (q (q (w 0x22f4152871f0e92 0x18242e185971132 0x110432886450c8e 0xd4c34e894a854b) (w 0x172613a813d0e42 0xd4c501889b087d 0xbac2e4879d0e22 0x10ec3a582a519ca)) (q (w 0x1f445f18720854b 0xcac47d84368b93 0x204a34ecab508a6 0x14a434447498376) (w 0x9f4571819b0bfe 0x1d2e12b86d48337 0x300a44dc1bb19b9 0x4bc5bb8bfd041e)))) (q (q (q (w 0x226c38f86ff0106 0x226e00e82751702 0x10ba45ac8b514a1 0xf72528c2a90556) (w 0x6ec53c84b11496 0x240c44c85f105d6 0x1e459384429497 0x18ec2bd407986aa)) (q (w 0x2c9e5fe801c8c77 0x3e42bd86410b86 0x2f1e67387c896ef 0x2ad4229832b07c9) (w 0x18042f888b487cb 0x20745fe48b58bfe 0x31ba5f1c01d0bfe 0x1cd2601c209040e))) (q (q (w 0x6fc66f4735864a 0x113c65c41bf81f2 0xc94195896c9953 0x337609a86a29973) (w 0x20c00e4ce58272 0x330e66187a099eb 0x16ec5eec89f17b9 0x165c22d852299ef)) (q (w 0x15ec62e8641089e 0x7222dc0f905d6 0x33e64738c5d83fa 0x2032599cb3317cd) (w 0x12a267dc7f90aa2 0x33b449044a9952a 0x2d22490c43b0952 0x12a41f989211136))))) (q (q (q (q (w 0x1312254c43b0d3a 0x269430088bd1242 0x1e4c37c8257027e 0x1a7425487d50dae) (w 0x12a65ac83cd07e6 0x13161e583cd12d9 0x95c09f80ef0335 0x1e7440286e10e02)) (q (w 0x226e0978cf28337 0x2e0445a8c4919f2 0x13140cd8cc304ea 0x10dc1958cab079a) (w 0xf3422383b307e6 0x228a0cdcb590952 0x29441ea42a5854a 0x1ee221bc19b0766))) (q (q (w 0x10dc1fe82a5199a 0xc9428383f307ca 0x10de0cd83b3085e 0x1c54667822313b9) (w 0x148c2cb836c8447 0x227453c436d803a 0x148c1c2820f07ba 0x1a542b785290a42)) (q (w 0x1f7413a82eb1496 0x88c3c844478f2a 0x72111c7b90f6e 0x29f438f4447888e) (w 0x27c40f888f48953 0xfcc111844718da 0x1944294836c888f 0x339c13a8441155a)))) (q (q (q (w 0x111c3c987c90f9e 0xfcc22a8223054a 0xecc21783250a0e 0x2cca152c4370336) (w 0x2b8c2b8819903a6 0x11843048597117a 0x261455686510c8e 0x1f7a1b6c2750882)) (q (w 0x239c0f888f518ba 0x9d407c8135116a 0x1f243ca87190db2 0xecc217832507e6) (w 0xc7c195836c886f 0x2c9c388436d87e6 0x19442e1836d0f26 0x88c21b8c6d0882))) (q (q (w 0x10bc28383f3054a 0x1f420cdc3b30336 0x2e22111c7b706a6 0x17243fd42a58366) (w 0x10de17589aa86db 0x111e3e48bfd0e31 0x226466d869d197d 0x95c09f82950bfe)) (q (w 0x2e6438383f311c2 0x2d6440686e70f46 0x280a262c19b079a 0x722e4c13d1382) (w 0x19442e187d716de 0x1b9c3e3814d0882 0x13143f287a307e6 0x1544382419b8336)))))) (q (q (q (q (q (w 0x1fc2262c8e304e6 0x4bc38c48a3995a 0x22d662b87950df6 0x12a2490ccb70039) (w 0x2e5438c44a999be 0x33224e0cc6d0f2a 0x192c30488f918ba 0x339c1a98b3b0ca2)) (q (w 0x1f543c987c90fa2 0x314c40249dd8f6e 0x29462688aa493e3 0x10c253ec5510fb5) (w 0x2ad4229832b1552 0x275e15489d6952b 0x1c62552cc290039 0x1f743e487b908b6))) (q (q (w 0x2cce5c0826688b7 0x3ec58a8a8714fd 0x1544175833501fa 0x1c94384871f02ea) (w 0x3ee1a984a9053e 0x1e4207ec3cb1159 0x275c1ea4175989a 0x29fe0cd80fd0766)) (q (w 0x275e4eb8a951971 0x2a74124851908b5 0x2a2c2a887db003a 0x29fc21483f30fc6) (w 0x11c2e4445b8336 0x1e4438a8be910ca 0x170c28387a50e6e 0x922023c4410ca2)))) (q (q (q (w 0x12a46248519870a 0x170c44c804717fa 0x31b422086510c8a 0x116c00e83f31516) (w 0x12b2023ca7f0336 0x7422784bd1206 0x110454e893f0c8a 0x259c5458ce71956)) (q (w 0x28ec02387c90f9e 0xfcc53f8429085a 0x7f44b040478336 0x116e3cd86ff0ff6) (w 0x32da254c85f0f39 0x154400e8719026a 0x1b643dc85070fba 0x28a453e485f8fc6))) (q (q (w 0x1f8c3ca8a8b10be 0x217e0cd8a7f0852 0x95c2208c270039 0x1f143e086d5029a) (w 0x3ec1b64a878f22 0x170c466889917fa 0x15cc22086510c8a 0x2c5c4d440fb87e6)) (q (w 0x3ec3cd879d05d6 0xf541658a87003a 0x10a402383b307e6 0x3ee42f819b14fe) (w 0xe1444c8cdf1891 0x36421f89650c8a 0x27c43de806306a6 0xecc1f983d51452))))) (q (q (q (q (w 0x10a4023885f01f6 0x3ee0cd8a7f085a 0x2772165c2571549 0x11c53f842901f6) (w 0x33c2023c19b07e6 0x1f7437d8b7b01de 0x77447a40fb879a 0x1154463822f051a)) (q (w 0x66c29a8af10c7e 0xecc218832b064a 0x9a21b6c047079a 0x19142cb8a4b185e) (w 0x31aa42fc1bb0ca2 0x110421f817506a6 0x116e42f845a82eb 0x2e045998a5307bd))) (q (q (w 0x191444c86510b2e 0x5d422d801c90bf 0x2bc413680fb06da 0x11c1e685350766) (w 0x10c207dc3f30336 0x5044c281f10e6a 0x9b43e483f30df2 0x66c29a83b315e2)) (q (w 0x1e4c02386d7079a 0xdb462e87d086db 0xfcc1b6c793130a 0x14d41d98af104da) (w 0x1b5c37c81410336 0x11c1e680fb0f92 0x11c1e7819b1516 0x149448085f681f7)))) (q (q (q (w 0x2dfc0d9822f04d2 0x21f425084b911fe 0x116e077826d0a6a 0xd44159848505a9) (w 0xa544f680dd0c2a 0x31422d87df052e 0x17fc2d9810d0186 0x1e54077813f0d12)) (q (w 0x1ee436c86fb0fb6 0xf343ec87a90e7e 0x50a061c26d0a6a 0x8bc2928385037e) (w 0x12e447f8b5b0366 0x14d443e84a1096a 0x217c0ba40c584da 0x9b429a80c3018a))) (q (q (w 0x504136836c8187 0x30c3e486d70df2 0xc44192832b063e 0x14d41d98af10862) (w 0xfcc0cd80fb152a 0xf3c5458047079a 0x1c3a023c19b008e 0x26942ff8899133a)) (q (w 0x1b3c66c825707e6 0x1e34378878b0eee 0x30e023877b0f0a 0x226c363813f0dd1) (w 0x11c63e40c58256 0x1df2061c0c30d3a 0x30e06180dd808e 0x1bc4387894d10d9))))))) (q (q (q (q (q (q (w 0x2e4a077c77d0f1a 0xf3406140fb912a 0xbac03c40c38866 0x1e1400e86ab0efe) (w 0xd5450940798ef6 0x277c06988ea821b 0x170c14c8c99024a 0xa0422086510c12)) (q (w 0x1b3c3c5855b04ae 0x1ddc3878c630efe 0x4ae39687810ef2 0x49209fcac11221) (w 0x82458d41418c76 0xfcc0954175840e 0x30c09f878d003a 0x259c1fe412b808e))) (q (q (w 0x11c3be812b0337 0x6fe65e877e8257 0x30c0958047027e 0x81e0238c7d0257) (w 0x1e450a81750e69 0x10bc3bf870f027a 0x11c1f98777079a 0x81c095845511f6)) (q (w 0x4560ab811480f3 0x1e602380790ef9 0x10dc2b5848b02bd 0x226447c89350d2a) (w 0x16641ee82830c7a 0x199a095c4bf05d6 0x10da0afc3531506 0x2d643bf815f1952)))) (q (q (q (w 0x1e1c3c5812b070a 0x1dec3c2878d0eee 0x30c03c846307e6 0xd4c3fd412b808e) (w 0x57e19d833905d6 0x7425f8cbd1835 0x1e343bb87870efe 0x252a103c77b0f0a)) (q (w 0x7f405640fb81f6 0x4ac1e68206845f 0x1df403c804707e6 0x4ec086412b808e) (w 0x11c0958c7c821b 0x205423584368277 0x2cec32288cd1206 0xfcc3bb870f027a))) (q (q (w 0x1e1c3bd878505d6 0x1e0c1e6877f0f1a 0x4ec0958079008e 0xf9463e407981ba) (w 0x30a06ec04700f2 0x37606e80c396b2 0x331a095c1390c9d 0x8644cd80070782)) (q (w 0x12845b28b1b038e 0x13f425a84b917ca 0xc94195831f0e6a 0x37402383b3085e) (w 0x37603c80c307ca 0x93c23485d71745 0x2b42f384c904a6 0x32f43288c1b1852))))) (q (q (q (q (w 0x740fe843f0d9e 0x1e0439684a707e6 0x1e1c1a987770f06 0x318c0f540ad8ef6) (w 0x374056413b83fa 0xf94023878d0efe 0x316a03cc0c300f2 0x2b63bd870f18c6)) (q (w 0x20d43c3848113a1 0xafc55184bd18da 0x2a2c3bd83f3156a 0x8ba061c079008e) (w 0x229c3f140dd8906 0x8be282871e840f 0x72159c4a109f9 0x1bc407e877f015a))) (q (q (w 0x11c3c2877d00f2 0x31f428c8a6a815b 0xb2a16ac77f197a 0xb543c386cf197a) (w 0xbac3bf87770f16 0x2b42148a8b0f0a 0x11c1f9877d0ef6 0x95c36742cb80f2)) (q (w 0x49440e85ff0532 0x1c3c631812f01da 0x22b455d878703fa 0x1e2c3bb877d00f2) (w 0x11c165801d0de2 0x275c06e878681db 0x51c3c183b30862 0x74076877f152a)))) (q (q (q (w 0x1dec165807907e6 0x11c37887770f16 0x1dfc0618c7c81bb 0xb2c03c80dd0852) (w 0x10b456640c3808e 0x1e406180ad01bb 0x318c0d9891e815b 0xc7c39a84b903e2)) (q (w 0x3b45fb878681db 0x2bc4218826d0aee 0x3f43bf81470766 0x1ddc29a83f30de2) (w 0x30c056801d008e 0x1e406180dd00f2 0x1e66458724808f 0x19042e18cf51535))) (q (q (w 0x13545f28500815b 0x1e145e086f08187 0x289a06ec77d0ef6 0x49a076c37509ee) (w 0x754210414780ee 0x2b32165c4f509e6 0x2e1a16ac8ab06ce 0x2521a8c2eb0376)) (q (w 0xce21b6c1f1009a 0x2b8a1bac1ed17fe 0x721f2c865103e 0x256c4b8442f9726) (w 0x21ac3e980e70ffa 0x207441b8b9d024a 0x1b8c12b89090bfe 0x1d43c481391012)))))) (q (q (q (q (q (w 0x321c3b881fb0e46 0x492218c3cd0f3e 0x3ac56b8433903e 0x116e4498338887f) (w 0x1c404188730f85 0x122e0428344890b 0x20c24282c10f85 0x5445ac8376890b)) (q (w 0x494075870306ef 0x1e2414c85ff103a 0x1c8c09a8771090a 0x320c21886e304ae) (w 0x13561e688090f3e 0xa5227bc8f5157d 0x1c0c47280eb0866 0x200c1bf84f702a2))) (q (q (w 0x95c26a81f103fa 0x1dc424286e3026a 0x1e7c39184310f12 0x10c61e68c831012) (w 0x20742f881e70249 0x239407582950bfe 0x1dc43c4879f0e06 0x23543e141e78e46)) (q (w 0x202a242c0710106 0x1104294826d17e2 0x19142af829515c6 0x16f440e868d0bfe) (w 0xaba26ac4310fc2 0x2b94394838f0642 0x219407380cf0fa6 0x135427bc125024e)))) (q (q (q (w 0x1e243cf812903ce 0x2fcc2428cc10e46 0x14043918c831012 0x7f440185030902) (w 0x2b3226ac79f0ee2 0x6ec3fe850589a6 0x2b9410f80be8a33 0x33c3e989170496)) (q (w 0x5fc07380a501ea 0x7bc092812710ca 0x17d42fb85e30b2a 0x934148851917ce) (w 0x1c8c3c487b10fd6 0x7f440181f303ee 0x2f3205fc79f0ee2 0x2b8c136880b128a))) (q (q (w 0x13dc40e85ff052a 0x1c8c3c480bf03ce 0x1e7c3b881fd1006 0x1f0c3a18342817f) (w 0x1fd405f80710106 0x140c26a8493093e 0x1c8c0fe88030a02 0x79e094879f0ee2)) (q (w 0xce226ac1fd0f3d 0xfdc22144f78106 0x35c33845198696 0x15de1fd88908abf) (w 0x4922afc0d90abd 0x31b4474459981d6 0x10c43f080cf0e46 0x2f6c09345b38f3e))))) (q (q (q (q (w 0x1b8a2fac0750baf 0x10c43f0863b829a 0xd4c4d846898f3e 0x1cd612986e28d3b) (w 0x32323a1c19303d1 0x25641838459159a 0x20c3e180710abe 0x320a40ac7710e46)) (q (w 0xdcc1b38815159a 0x1c8c3b880830f86 0x217e1388788902b 0x1f0c03883c30689) (w 0x205439187710106 0x38411689de902b 0x40c1e08cd090db 0x101440587d30e06))) (q (q (w 0x11042af83f5080e 0x2054093881d0c8a 0x10c43f08723019e 0x7342eb48738d12) (w 0x94c4ef816f110a 0x21b414a4893849e 0x1d443f588930b66 0x16ac37187710f3e)) (q (w 0x49c40e85ff0b7a 0x1c8c34480cf102a 0x1f0c1e1848a8b57 0x21cc2d58613069e) (w 0x11142208349062a 0x10c43f087b10fd6 0x49c40e86450abe 0x1c8c34480cf102a)))) (q (q (q (w 0xfd445787d2862b 0x202c46e895d0746 0x32241af8ba10c2a 0x36422284410692) (w 0x10c43f087b10abe 0x64c113816f0b22 0x7343a88a2b11da 0x1e7c29581fb0bea)) (q (w 0x49c40e86450fd6 0x1dc418a86bf00ea 0xd7e3918689019e 0x19141af835b0889) (w 0x1afc03a8127103a 0x33c3448723062a 0xc563b884310fc2 0x2b5200ac0150339))) (q (q (w 0x294024801f0326 0x49c09281ed03d6 0x64e11385c30bce 0x34412c88811901) (w 0x162c2e285830bde 0xc543a887b10fd6 0xd6e42f879e833b 0x1e7c30487350531)) (q (w 0x14ae5d9878886bf 0xd7c0ce858b139e 0x20c03d87c306b6 0x89c0c9807100fe) (w 0x1ec43f58299052e 0x18243b8879f0ea2 0x10c43f084450ca2 0x2e34171809c8abf))))))))) (q (q (q (q (q (q (q (q (w 0xdcc0f881ad03ce 0x1e7c3b881fb0d7e 0xe6c47a89e6813b 0x16ae1cd89ba85c7) (w 0x19c407382e30fa5 0x21c042812510ce 0xdcc3c4809d00e2 0x7c418a84310fc2)) (q (w 0x1e7c3b881fb0d7e 0x394168803885c7 0x3541278295045a 0x142cd88490b4e) (w 0x294010804b0b06 0x303c27b8337024a 0x7dc17187c30106 0x16b4466855f03f6))) (q (q (w 0x194432286090b86 0x1d443d887eb088a 0x1dc43cf84310fc2 0x1e7c13787888073) (w 0x1104467833a81ab 0xa1c0c28ba508de 0x124074804b03de 0x179c0418bb30b1a)) (q (w 0x16442e18c0f014a 0x34c37140e58ba2 0x3544ef884901ca 0x1d443d887eb052a) (w 0x10c43f08039069e 0x303c3cf81f303ee 0x3563e187710b86 0x2f32072cba50ab5)))) (q (q (q (w 0x394405850117e6 0x1f843d887eb1902 0x14aa072c79f0862 0xe8c072825901a6) (w 0x16442e286130bde 0x1ec43f589df1092 0x7cc0fb81f10ea2 0x3963cf82910ee2)) (q (w 0x354072824f0dc5 0xd243cf85c3181e 0xd2c1a787711912 0x10c43f080390f86) (w 0x1fd405f850081ab 0x2fe24f81f1135a 0x140c3b887c30106 0x184c62140e583e2))) (q (q (w 0xabc24b83a31632 0x2fcc28184df09ba 0x2f8440580e98a02 0x11040728c831012) (w 0x1ec43f580d50ca2 0xd243b8879f0ea2 0x1f0c1a5834f1912 0x7c421887e10072)) (q (w 0x1ec43f580e881ab 0x7c43b8879f0ea2 0x944298848e81cb 0x2e945d085910cba) (w 0x202423180e51016 0x1d443d887eb1906 0x7dc27584310fc2 0x3963cf877103e6))))) (q (q (q (q (w 0x79c0f281e30235 0x140c0f884a11632 0x1644381821f1232 0x1ec43f58ba51622) (w 0x1dc40f981f70ea2 0x1f8422083f30f3e 0x1402074c1f10862 0x394074880b0b82)) (q (w 0x181c346888b0882 0xd2407380d50c06 0x1f0c1a5834f1912 0x7c421887e10072) (w 0x164451f822a81ab 0x12f42e0880b174a 0x1f843a887b10fd6 0x7dc280879f0862))) (q (q (w 0x11043cf877103e6 0x3940f884310fc2 0x1a342ff86450882 0x16ec2de881d117a) (w 0x32241a480d5024a 0xd2c1a787710106 0x10c43f080390f86 0x198c533887681ab)) (q (w 0xfd414387d30376 0x1f842c886151856 0x89c2b483f30862 0x1dc43cf8299052e) (w 0x3963f587b10ea2 0x1f4a074c7350f3d 0x39c17482eb07de 0x3940e68877095e)))) (q (q (q (w 0xa5c0c9866901d2 0x1d443d887eb0532 0xfcc3b880830f3e 0x30ac1fa80fe81d3) (w 0x142c785b10c2a 0x21ac052801f0092 0x303c09281ed03d6 0x3a42ff881d106e)) (q (w 0x1ec43f584d10ffa 0x20c21887e10ea2 0x163a002c4bd0ee2 0x7ac052801f0092) (w 0x20dc607812503da 0x28fa074c083103a 0xa6414b80ff8e6a 0x202c5d280e90bfe))) (q (q (w 0x1d443d887eb000a 0xd2c1a787710f3e 0x10c43f080390f86 0x1fac07f400581aa) (w 0x1e7c14c82970ea2 0x9b42bf880b174a 0x1f843d887eb052e 0x3fe1f9879f0862)) (q (w 0x29bc496863f08ad 0x202c2c4886b0ffa 0x6cc02483a307ea 0x30ac5d280a5003e) (w 0x4940f681eb0c2a 0x207441b80e9181e 0xfcc00280ff0bfe 0xd243a887b10fd6)))))) (q (q (q (q (q (w 0xd2c1a787710106 0x10c43f080390f86 0x64c14c400581aa 0x11044c286510c12) (w 0x1f0c04180d5000a 0x1f843a887b10fd6 0x163b8879f0862 0x6742c5852b0245)) (q (w 0x1c403f807b06be 0xa64113819306b6 0x18242e182e3130a 0x1ec43f584410ca2) (w 0x1e7c21887e10ea2 0x2e6a06ac0050ee2 0x202c26884dd08b2 0x2ed41da878911ce))) (q (q (w 0x1e7c14c824d0c7e 0x3fc660880881ff 0x1c8c00280390692 0x15fa07fc79f0532) (w 0x1e220cecc830b82 0x3fc0ce880b11ce 0xfcc3cf829704da 0x7a207fc72301aa)) (q (w 0x1ff40dd8ab108da 0x20dc3b88af30776 0x9d43c487f508ae 0x1f841fc87d30f12) (w 0x7361f9879f0862 0xd0c1748a4707c5 0x3e4038807f00f6 0x20741fa8867104a)))) (q (q (q (w 0x24e458c41e59132 0x170411484fd0942 0x320c0e6880b033a 0x2ee4157419d87e6) (w 0xeac5758aff08b2 0x7b40f5817f0366 0xc543b884851376 0x3fc2ff8837033a)) (q (w 0x35400280390692 0x2f6464f40ff8e46 0x16ac3e983f91016 0x19c418a84310fc2) (w 0x320c05f8502833b 0x1c40428087033a 0x7c40fd809d0d7e 0xd2400280d501fe))) (q (q (w 0x1c8c3b8879f0072 0x18fc0ef89ac800b 0x6ec473880e8073 0xa8c3378789013b) (w 0x7545d482cb0b22 0xa5c2798227033e 0x18242f388f90532 0x98422286510c96)) (q (w 0x10c43f087510fd6 0x1440184d50f3e 0x67c21040bf8ee2 0x3fe49e84f081ab) (w 0x20dc2ff829901aa 0x200c26a879f0ea2 0x6762318771000a 0x2c64278818f0841))))) (q (q (q (q (w 0x15f42bf8543097a 0x118c3b884d50ea2 0x65c07f419f9012 0x1ff40dd8ba903d2) (w 0x1d443f5819f13c2 0x1e24231877109aa 0x118c05f835d033a 0x1440184310fc2)) (q (w 0x9bc13888e504da 0x1e7c3c482751016 0x1d0c5d440ff87e6 0xabc0c48afe833b) (w 0x150c2a084d71632 0x1ff44f0857d0afe 0x179c14c819d0376 0xfcc07f867d0c12))) (q (q (w 0x1dc426a87510fd6 0x118c05f83530f86 0x1440184310fc2 0x9bc13888e504da) (w 0x1e7c3c482751016 0x94c2e340ff9012 0x13c404e866b0dc6 0x23e414c80d5033a)) (q (w 0x194432586090bce 0x9c413780ff0882 0x1e7c3a887eb0f12 0xd641ae877109aa) (w 0x10c43f08463017e 0x1f4a07fc0051006 0xc6425c83f50606 0x12f43fe87b10ad2)))) (q (q (q (w 0x1f4c18184b8833f 0x12f40cf880b0382 0x13543cf84310fc2 0x1ff40d980051006) (w 0x2c620cfc7710376 0x202c3818aed13c2 0xef43e981c112c2 0x65c0c781ed00e2)) (q (w 0x67c27884810842 0x1e7c3a881bb0ffa 0xd24404877109aa 0x2fc1a987c306ba) (w 0x1440184310fc2 0x6c3a9419787e6 0x177c48f80430156 0x1ec40cb826904ca))) (q (q (w 0x10c43f089850ea2 0x17fc2f8883709aa 0x1e7c5c9860511f2 0x65e3b880051006) (w 0x10c055801b1395 0x9942ef891f0cb2 0x155432d401b84d2 0x6c0cf84f10922)) (q (w 0x1d443d8819702da 0x2fc1a987c306ba 0x135421887e1130a 0x23e42ff85f1106e) (w 0x200c3cf8b930c0a 0x6a021c771000a 0x1ec4021816b036a 0x17c441b84d50ea2))))))) (q (q (q (q (q (q (w 0x200c3cf8b930bfe 0x3fc3c48771000a 0x5fc485401b88c6 0xabc3718aff04ae) (w 0x11640388a2f0756 0x323444089bb0582 0x33141a483530f86 0x10c43f0801b0aae)) (q (w 0x200c26a83150f3e 0x1f4a00dc771000a 0x1ff417b81bb1706 0x200c26a8a2f067e) (w 0x1c8c3c48771000a 0x2ae23485ce8087 0x10c1a48261088a 0x1f841df8af500e2))) (q (q (w 0x1440184d50862 0x320c56687f50ee2 0x2e2c3e940438036 0xd9c19383e9096a) (w 0x10c43f08967102e 0x1dc4002880309aa 0x320c1e48acd08ae 0x2fe02187890036)) (q (w 0x218c07180750155 0xa640c982968157 0x12f407240ff8c12 0x202c589857f0ffa) (w 0xa5c473826d04e2 0x1440184d50f3e 0x1c8c3c483110ee2 0x211c3fe40e587e6)))) (q (q (q (w 0x20dc0f2886b0fa6 0x3fc328844107e6 0x1dc4002880309aa 0x1fac3d887510f3e) (w 0x3920b5c4310fc2 0x5ac2ff829904a6 0x1944222844106ba 0x1d443d887eb01fe)) (q (w 0x13543cf84310fc2 0x1b8c3b880051006 0x1e2400d8c83159a 0x10e05f80430e46) (w 0x202c0f2891d0afd 0x1ff43e989410b92 0xba4190831f05ee 0x10c03883431056))) (q (q (w 0x1c8c05f80ab0d7e 0x1d443d887eb0f12 0x13543cf84310fc2 0x1fd43b880051006) (w 0x6c6418acd0dc6 0x3fc32884448037 0x1ec43f587230106 0x1dc426a879f0ea2)) (q (w 0x1f8400d87c306a6 0x18ec21880051006 0x1621887e10f3e 0x27e200dc4291789) (w 0x233c19c40438106 0x263a055c353088a 0x206a05fc2df05b2 0xfe41ee40e583fe))))) (q (q (q (q (w 0x5b609986d082d7 0x1c620c9c0f90eed 0x65e35a87dd173e 0x67e0dd820f04d5) (w 0xcc20e6c4250ddd 0x15ea0efc04f00ba 0x112456241e587e6 0x26d20f3c413115a)) (q (w 0xfa455782e901ce 0xba407389f88457 0x2712116c3e9155e 0x28dc432425989be) (w 0x134416b428781f2 0x12d418e8a268547 0xb461f984428597 0x432171c3f90881))) (q (q (w 0xf406e410d85d6 0x8ce119823881bb 0x7f442d80830ed5 0xd1417b8aa68473) (w 0x139218ac84f0686 0xc7c19f433982f6 0xd7e430879286b7 0x23c222859f0c95)) (q (w 0xe8e1e58cca811f 0x28e1f480a307d9 0x1b821ddc12f0dd9 0x36433c4431826a) (w 0x33ac3c9444981ae 0x1be450186f0890b 0x12141af448f8dd2 0x3e43c3435f8efa)))) (q (q (q (w 0x7f40f444858fa2 0xa8425587ac8923 0x154c00244a1853a 0x12be2c989808957) (w 0x7662bf81d9096d 0x249445d83af125d 0x10cc14b436b86d6 0xd845228124875f)) (q (w 0x12bc5c9443380ea 0x2f6452882a2895f 0x13560f88bbe896f 0x13962b3854112f5) (w 0x193a19dc0830675 0x23d2295c2051046 0x2254602453192ce 0x293c4bc4543852e))) (q (q (w 0x157e18e89fc8aab 0x15ee3ce8c23052d 0xcea2c4ca8f0e31 0x150a2c9cc0f11ae) (w 0x1ee43c887b703fa 0x1f7a2cdc7c10f8e 0x2522a4c549169e 0x26d2032c00700ca)) (q (w 0x16b63ee85a785d6 0x1f22086c3f90219 0x1d2437d45b1832e 0x1f243ee87e50f72) (w 0x722d9c6750efe 0x57409240438086 0xb4c06a415d81f2 0x14e45da42d389e2)))))) (q (q (q (q (q (w 0xb3c27745bd84b6 0x2ec0b144ef859a 0xd1c18e83448b83 0x6340188a0e868f) (w 0x123c13e87d68063 0x227c468826707c2 0x123e5b98b750b76 0x32c422684b31159)) (q (w 0x143c60245c586de 0x22f4133850f99be 0x3e42dd889f11a2 0xf122e4c3f910ca) (w 0x173e160839d01ae 0x1746155854117a1 0x2aba2f7c8510ffd 0x11522fac2ab071e))) (q (q (w 0x11d6567839908ea 0x319a301c48b11b9 0xab401b463b83fa 0x193e29a8520806f) (w 0x243a32cc41b0ddd 0x237c4a7465b8012 0x100e20188128cbb 0x3052032c17700c9)) (q (w 0x56c568466386de 0x10fe097843e8ce3 0x15fa301c0070c05 0x21fc4dd468989ba) (w 0x2760e7809c8d1b 0x10ca0e7c46105e5 0x22ec11542f383fe 0x16e2ab805a8457)))) (q (q (q (w 0x3b21d1c3cd0745 0x155c5a540ed86de 0x1a36160868c8867 0xeba000c0f90001) (w 0x2cba1d7c07503f6 0x6b235fc57d0656 0x1a4c1a146e3909e 0x23bc23e46939032)) (q (w 0x3ac4d046ef892e 0x145c5aa47038b32 0x23440f2451787c6 0x21ac1a485e1089a) (w 0x3e452a41e586a2 0x1c8e19987c916f6 0x10341f788970de1 0x1ad239ac3d707e6))) (q (q (w 0x15c11f47238e46 0x2c5c143474380a6 0x1d263c987770e22 0xf7a3a8c4410e31) (w 0x33dc433474f8e9e 0x318427e475384ea 0x2c0c26982cb0a02 0x4660f081188597)) (q (w 0x20043eb8cb70f19 0x1e2a0f0c7c70e4e 0x1c423b5c6cf04ae 0x1c5c38787270e16) (w 0x1edc07c877a8ee3 0x3e45a947898e2a 0x2dcc4d08b748f3f 0x1e1c3a9879c8f63))))) (q (q (q (q (w 0x4923e1c8070fa2 0x1f7a3e9cb751942 0xbac14347c38f86 0x1c9c3eb878d1002) (w 0x1c8c3bf47e18f8e 0x1c8e38c87b90fba 0x1a62386c70d0fad 0x231c0de863903c6)) (q (w 0x4a408d88b48fd7 0x81e10387a08feb 0x1ee23fec2cb14c5 0x16b638c87c90b5a) (w 0x1c643dc82390fbd 0x2c1c2f688769007 0x16ec49d8b549013 0x6f40f186389017))) (q (q (w 0x49460b80fe9027 0x170c64c808301a6 0xb8c2ad86510502 0x1de43c086cf07f2) (w 0x20563be877b0e5a 0x1c4439082050d4d 0x6cc43b47718ee2 0x206e5cb8718902f)) (q (w 0x1f02411c3f90f8d 0x1e32428c7210106 0xa1647086f1050a 0x1eda42fc53d1479) (w 0x7ec35948239046 0x1d9e13a876690c3 0x71c45e84ed0971 0xb8c0bb83f90c8e)))) (q (q (q (w 0x27040c685290f46 0x35c12585251106 0x243c885cf0436 0x13b63c98795073a) (w 0x76e25a81db0975 0x25b2431c3051975 0x293425c486d8796 0x14c60f8853090e7)) (q (w 0x18ce1d989670c65 0x21fe3ce83530f21 0x49a449c3091541 0xd4c3c340818102) (w 0xace26982b2912b 0x14f411889e90a49 0x2d6c4c582ae8463 0x2e92118c2310d32))) (q (q (w 0x1a662208445069e 0xe2f480030ce1 0x19c636382570e49 0xaec492898d12d1) (w 0x2a2c34482ae9137 0x23e45fa82928d13 0xa4e34f869b0c12 0x17e62b885f904d1)) (q (w 0xe742e784550a4d 0x23f448f469b8436 0x7435381bb03f6 0x1c3c14280711672) (w 0x229e38f869b0e22 0x3282467c4930c65 0x137c49f48d596e6 0x1bdc139879091af)))))))) (q (q (q (q (q (q (w 0x14ae09c852a91c3 0x87405d80b3022d 0x1af409c80fe8167 0x1d343f487af0bda) (w 0x4bc38048e58f3a 0x13a4279412f8e42 0x23d60fe84f289d3 0x11a01bc03712e1)) (q (w 0x2459648fb92aa 0x76626c81d891fb 0x23fe2db83271359 0x24060948abd10dd) (w 0x7fc03a843f0f29 0x242e3ef86fb0e32 0xd843228b11100d 0x3ac2cc89b3103a))) (q (q (w 0x1aa4388490f80ea 0x2344878b630e4e 0x49c5fc859c921f 0x170c020806103da) (w 0x131c04789b30bce 0x19dc03a86510992 0x1bd4375843503fe 0x1c0435286e90e0e)) (q (w 0x234096890b121e 0x1e5421f877e8083 0x3352030c6fb0e32 0x21ec1dd408d88a6) (w 0x4e41d7408f84e6 0x10ae2158bd4825b 0x106c18f88ab008d 0x11a20dc4dd0afe)))) (q (q (q (w 0xe6412444c7861e 0x2d6c29e857d098e 0x2a7446b847d11de 0xabc51d82bf092a) (w 0xb2a20dc96f0836 0x21d40df42cb8cc2 0x2fc15744c78532 0x2794134414b8296)) (q (w 0x16761e68cc28993 0x19de014802b1646 0x21fc1fc88550f45 0x1d244d989c305d2) (w 0x11c3bb80f91382 0xe143c9871100e2 0x7433b879514e6 0xa1c4f989b28d4b))) (q (q (w 0x21bc3bb86eb81f2 0x19dc3ca86a5010e 0x1c43c98a73070a 0x29ca015c02b0e22) (w 0xae01586778732 0x1a9602981010e65 0x1ccc05c808d171d 0xac229892b159e)) (q (w 0x15c32d87328173 0xe6401589551286 0x9f455647078172 0x22ec1f987950f46) (w 0x2fc42380c50c9a 0x14944a885290296 0x1bcc05d80b70eee 0x1c1c02986a50e66))))) (q (q (q (q (w 0x2e605c83990056 0xac352c0d70e65 0xf542b184ec8e0f 0xf241ce821b0a4a) (w 0x167419987331986 0xf1419e82bb0172 0x1ccc1ce870712a2 0x64c179433d8056)) (q (w 0x7405c87930f3a 0x2b3466142f38d5a 0x1e5443782f31772 0x15c25c84bd0b3a) (w 0x1c4401580891052 0xac042833c8057 0x134453b8a628057 0x12d44af84ba80af))) (q (q (w 0x33940b686ac85e7 0xcf64fb8bfa82db 0x3fa25dc0f907c5 0x1f9c276c1fb00ea) (w 0x167635c87ab0e8a 0x1c1e35e80750e41 0x1dfa35fc5350d7d 0x25043fc4749832e)) (q (w 0x1eac3f387db0f06 0x21be24989c890ab 0xabc1ca85370a49 0xb140138245068e) (w 0x91644089c90932 0x1adc35789410d85 0x38e07186ab0d76 0x2ca122c6770489)))) (q (q (q (w 0xca412581c702f6 0xabc45881570abe 0x2b2c423838f079a 0x263c04380271616) (w 0x91422c89290772 0x1a2c162818b000e 0x2ce4e4886f0932 0x1c63f868d0741)) (q (w 0x2cc122c68b0316 0x207c41240b390de 0x9c017439595c6 0x3bc24788a6804f) (w 0x92c08b820f0cea 0x28542b28c350196 0x161422a84fd0c72 0xc8419189c1003a))) (q (q (w 0x55c17482f7145e 0xe1411e80710052 0x6b44fa8acd079e 0xb0c4ba8ad90eca) (w 0xf34059800901b2 0xa41b28acc8053 0x19442ce871c8053 0x2cc0148841088a)) (q (w 0x7b42348260805f 0x111432885e711ca 0x3bc03888f681df 0x9cc17286e881df) (w 0x3bc136870f0ee2 0x182414c8297049a 0x251c1e684450ca2 0x25d41cc82c30052)))))) (q (q (q (q (q (w 0x3be01784ab01b2 0x45c037832f0c71 0xcc03887d30232 0x222c22083f30482) (w 0x32c2ff8607103a 0x1c126825b0532 0xb0c01489470012 0x30d41e6815715b2)) (q (w 0xce06c89750732 0xc8431c80e30f85 0x2b3411e8481145e 0x23dc28e80710ace) (w 0x1be1cc83cf0496 0x27d403781870061 0x3bc1a488430066 0x12ac06c82c312ea))) (q (q (w 0xbc01483cd0166 0xc606c8764805f 0xbe0178033810e 0x1f7c0fe87490f91) (w 0x7401483cd005e 0x6cc4fe406f8066 0x1bc5c48a2f05f2 0x12ac1cc877f0f92)) (q (w 0x2b3401986b50e32 0x1f6c06c82c312ea 0xbc3ef81fd0166 0xa600e8029079a) (w 0x1d9403886eb0e21 0x1e4c4ba83850586 0x1e5425583990eee 0x25d40598799079a)))) (q (q (q (w 0xf344e0802901b2 0x1ab421a879c8053 0x7f4130402f8f2a 0x1be06c89748067) (w 0x12e2059c25f0495 0x17a071c307107a 0x257417d8067107a 0x2234571405f810a)) (q (w 0x45e1e6854881df 0x2bf208cc8ff1599 0xaba11ecb5d16b6 0x28a44f1432f868e) (w 0x11c160833f196a 0x71a1d0c967068f 0x2ee417c80c38186 0x1c441543b986ca))) (q (q (w 0x4c4a08732891f 0x229433c86430bfa 0xcbe160832e8957 0x281201ac03500e5) (w 0xfc41f682e907e6 0x191416883e880e7 0x4944da881d05d2 0x52039c07301ce)) (q (w 0x208414180a501ee 0xa5c09381250122 0x170c2d188bd1212 0x110c32886470c12) (w 0x5603a81fb07f2 0x1662168c31710ad 0x6ac2e543179142 0xfc61b18a2e8357))))) (q (q (q (q (w 0xa3a28ec0d90d49 0x1544372459d9812 0x190e2a886dc8b97 0x1b944b882f91156) (w 0x172a352c6d5079a 0x23722e5c6dd079a 0x323464f8abf0126 0xf3428384590ee6)) (q (w 0xbdc64d831f0582 0xf1c08485cb1156 0x30da35bc9710daa 0x7436386a31202) (w 0x1b3c36586e3048a 0x1b5436f85cf0da2 0xc7c35b80050dae 0x172c45582fb05ee))) (q (q (w 0xf1c36a810912e2 0xf1c36a81090d4a 0xc7e269886c848b 0x12352c4d31699) (w 0x1b9435286b78a9e 0x25c42698501079a 0x1a962e583c706f6 0x103c1958ab50d6d)) (q (w 0xf3435b86e48657 0x1a5c1df8a908dd7 0xf2c1e685690dd6 0x1a9635285cb078e) (w 0x23240ec8301038d 0xf4c26b8453096a 0xcac1e386a50dce 0x1b9412283330b96)))) (q (q (q (w 0x7661e58971079a 0x113c13a81bb126d 0x287436886cd01ce 0x295c1cc82e912ee) (w 0xf1c2b4854f000a 0x1b3c36f83cd0dca 0xc061e5840f03b2 0x22c0a9817705b9)) (q (w 0x4441468973078a 0x15fc49c86cb016e 0xc842088977116e 0xe6417f831d0646) (w 0x25c42a7800514ae 0xccc1e686e5078e 0x1b9c1e5840f048a 0x4a40f2408b8602))) (q (w 0x7f465b808301f2 0x1b942a786cd0d8e 0x76436f8245079a 0x22c36b86cf08c6) (w 0x1118da2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(1,2312457168329683110406533138440232),(2,1982578),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(10,1393932703973667667987760962823637930990624785),(11,139104395567134),(13,1139534413400637597),(14,46),(17,62871522110316105037914252),(19,114363102060679),(20,16711803015),(21,8966176092193004052544),(22,14094229639),(23,12987588814957059768352),(24,13892698247),(25,34155991763773754454695968),(26,673463562802440916150704545799),(27,132506923630817),(28,1121528813870252205),(30,1008926173768163386),(32,76171182081769100989030417),(33,2914918868503589281818),(35,133605495619790),(43,76473450479738995382894798),(45,126452830773345),(47,936862535705043083),(48,8264843959343528419342),(49,1117024664419352673),(50,6494033124651959435403),(54,1139523417747366029),(55,14094557319),(57,542281209391555010140188172302),(60,76171477229674284435521568),(64,10551893412126692392967),(69,127008694296600),(70,1094503917570711699),(71,19647221536763092773609498),(74,53198934889708114599313542),(78,60486364449180741304786930597185806368),(79,8597119583838905966732),(81,990912328638890130),(85,4169401053257620783118),(86,12802450258153376571421),(88,8117414157133615882380),(89,1116990575733948566),(92,1094503916765306944),(95,129207314800841),(97,8892389103803202625674),(98,1277985),(99,940939013525403965817992208413),(100,73751411801025943633633427),(106,297137347494716231541116469282),(110,4746638510286148659715899820072974),(111,139104933011675),(113,1062978718636040331),(114,11142342353119804121105),(116,8377647825138995449960361045000223),(118,72846451650959024357851345),(119,13023964301730452537376),(125,309519165923766780676683456544),(126,16980386013),(127,71946493676246668789299004826024402958),(131,14631010459),(132,123709286916303),(134,37782879903088132489469969),(136,127008693428248),(137,62871116281940435107168392),(138,554653963754907267075149004940),(139,1121528262436192337),(140,136905372786864),(144,1558361475654434842),(149,10551893430268634284049),(150,2398346971400487780369),(151,1080949679992610849),(157,91281499948405366939050026),(159,76171219020334487509377181),(160,264946977058585738679398121486),(161,1139547611097038878),(162,131951865233441),(163,10551893412126692392977),(165,129207314800844),(174,2312459644815663473041492838440974),(175,827016490425324027076103684110),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(180,299613830707999702000601530415),(181,12765709902292852555850),(182,9663946783),(183,14905419600110310195234),(184,92918531571846),(185,9298240006262598221958),(186,1085466478122246202),(190,194621209362531),(194,1324114368224616454),(198,126455112851590),(200,1360215733547810830),(201,50032074285083),(203,4746638487916962420415619037257760),(205,9298280541963685781725),(206,50180425894265383641185104880162127906),(207,11585361481450729627674),(209,127001244287006),(213,127006882013353),(214,114363102011527),(215,1117019161760940129),(219,17780452848009533727295386665674227718),(222,1139547611231649980),(223,15032860705),(224,37782510941170765541015584),(225,10994736881380184383498),(227,11544125578),(230,9335169527061703041229),(231,57491484122092335728539755907505143818),(232,133605360877715),(236,15772426264),(237,1058470170803470504),(239,8707854109071897878667),(240,5111746641952664290868051273179168),(243,626470808782878217314353397921),(259,136354475212833),(266,1378164161628233746),(270,133052988022930),(273,8855419053355559501905),(276,1139543210836074669),(277,5131991910937064201547978931167246),(278,42041298039091981039655947453574930446),(279,1053962164874338334),(280,76473524199149199772975272),(281,136904768463029),(283,1135043461982617785),(284,279798327561762288056119066655),(286,9187564043223227007144),(287,986403230916870298),(290,15100133400),(292,132506655015113),(300,1139543211641249949),(303,16644513965),(304,4169432588351288246304),(305,91276150149420264703877134),(319,133605831172243),(322,138548934615101),(323,27506087995559712257204238),(329,115154648939325402485588016),(337,9335137998013873062076),(338,423402998674928286149736914961),(339,127558852821063),(345,9187564045424129581225),(348,1837524727892598790),(356,94904624852840169098043423),(357,8892389113699075989684),(360,2515288693821595278891962281033762),(361,500915584819737903047902408737638804979746),(362,1121523314701451409),(363,1139540462124204220),(365,9150666051479267508390),(368,1117024664621293736),(369,1585335794821455904),(370,9335174031207529119901),(371,9335147004664445804751),(374,109416679050661412314103857),(375,1085497268139303115),(376,7343049349592778218679346689310730),(377,581900130225930512271197724686),(378,12175328519691929477130),(389,8892398125847945208020),(391,8634116677870720508108),(394,8523382166934332252302),(395,11621714496409299034126),(396,307042076882487431396084695084),(399,74962293205222908206121165),(406,9298276039463032750258),(407,1040448076048302222),(410,12322906976431257542726),(412,9335174029561348718773),(413,12322780866295170981919),(414,133606435250380),(419,1094501717876883664),(424,264946674421302480245042307086),(429,995409880751382726),(431,1441271737995706424),(437,9335137998014544224463),(438,415996215951816120403678511153),(442,6775072593529606585026371066912782),(443,15100780689),(445,132506252378321),(449,72543814313632103021019278),(453,76171514199765411257778348),(454,1522279351851835410),(457,1013423729303273619),(458,309512515282083774287235506198),(464,133606166733018),(465,139103993340123),(466,127558852821199),(470,70730204160228680669446282),(471,19647258389713345988214801),(472,119860391796882),(476,1085496716705767562),(477,11806208973589243486237),(478,1058466322915647630),(488,1121528813467697312),(492,136905574113449),(493,130306826453197),(498,309512515282083774287235506190),(499,1121523315976560841),(504,1058469621383405766),(510,76171514199766513923891408),(513,37782879876059936313393181),(519,123709890977992),(520,15503868039),(525,9335147008513139179708),(528,297137347494716228791800496162),(529,9187564039927443488925),(531,136904298963101),(533,1139544310683238557),(535,1441214007528095776),(536,1080925487582421023),(537,1080990363399692385),(538,1585329197751205905),(539,109412398870107956041179215),(542,1058466873409249419),(543,19647221500728248306376718),(547,708169410360348741612343779360),(548,131951529902192),(552,1090000867430719627),(554,15705358563),(555,16242229475),(556,16242262243),(557,1364634672860545038),(559,119857236893723),(562,8892393620597372199057),(568,8892393620048891740359),(570,8966171582544116768918),(572,127008761061545),(573,1139539913509396685),(575,9335151509361906786461),(578,1080983764852793371),(580,1094504467595583690),(581,936862535235281035),(582,5050916748228279694518374927654944),(583,1058459725644046351),(584,11142342363015744405542),(590,128657491878089),(592,199027308986435),(593,623996742093032377856596467912),(596,1080949679992578107),(597,41875550224929795667250472380984057888),(598,13355929156955920621615),(599,279807093454649707523289243680),(601,1139543211507310793),(603,1139543212648005808),(605,12765556771658043711519),(609,9335169527061702738093),(610,9150620974240502358075),(611,11806925082214483296304),(612,37783211921946417352228890),(613,277331515939561726010775109666),(614,106390084321065885076029457),(615,7383693401798483610300883088785451),(618,9335137998015349202993),(624,9187564032779745624237),(626,9335174025161289031864),(627,9298244509318241452204),(628,34156139261156903793131568),(630,8782530966338704681682979587874833),(631,1657386792527667271),(635,12322785372643577421855),(642,136905372836075),(644,1135039612953878729),(645,76473745663681218024734920),(647,517286689366230118061172669833153459150879),(651,60154584807748857885839356254906302490),(652,12986944727088460570656),(654,10134569024),(661,34155069282443883503108113),(662,1085496717980852429),(663,16309305557),(664,16175046705),(665,4427745561524495081490),(673,309520072249192106574746091552),(674,1139545409590984885),(675,9150688575525389566132),(676,1080987069696835665),(677,9298280542513306992820),(678,1085487920612253835),(682,136904298438801),(684,13577348638134156230704),(685,37783396411922745173442592),(687,129206643695786),(697,6510092321),(698,1139544862318485692),(699,29319808793399880902377501),(701,96723363809133163582980128),(705,14351864145614343323654),(706,133055538421906),(707,14499438098204019736582),(708,1135030266030170142),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,23879015370789649801011222),(714,3514655),(715,3547451),(716,10551803340134145040398),(717,41875550200192758054972048994059280416),(718,9298280541963484111028),(719,3481873),(720,1139543212648267957),(721,3547409),(722,139104597410001),(723,264946674421302465400494309390),(725,1040451924338589843),(726,4746638510286148389512016805707790),(727,14206428078128464511811598),(728,4746638510283860993235333023129632),(729,623992510225402357356692242479),(730,3416349),(731,1121528814205984944),(732,309517654212945806846964482062),(734,1121529914053157045),(736,806238351946498182),(737,3547423),(738,1139543211977072800),(739,14647165183078376472610),(740,2535585955985303143781221217329166),(742,215512333041766),(743,133606166618259),(744,1139547609620979900),(747,14508844018487257410486286),(748,3219755),(749,1058462474557808840),(750,1139543212648317100),(751,19647258394225192691089440),(753,3481903),(755,3547439),(756,34458075442046894512341010),(758,131951059410991),(759,1117021357562404921),(760,3383611),(761,264943046905883795369207521306),(762,139102919499930),(764,37782916774041237999403034),(765,66497856824778177679360139),(766,80273610948675),(769,114363102445707),(772,3547457),(773,1139547611298930908),(774,16617053865335653605904364094353457167),(775,222109402808422),(776,14647165200672710262850),(777,14942313105852063088706),(778,15052993570294320398402),(779,3219811),(780,1117024664487215302),(781,252561531298705554139634548742),(782,224308426063974),(783,3285347),(784,76473745650166570851860680),(786,3318091),(788,1139547610761887925),(790,3481935),(791,132505379938449),(793,132506722214088),(796,1139547611231781084),(797,8855491033430806093867),(799,1121528814205984976),(801,15436029976),(804,1121531013564825808),(806,1058469622188753101),(807,1139547611231699154),(809,3285357),(810,80273610948638),(812,9335169527061702992077),(813,126458535723155),(814,1053963273782313099),(815,1058466323184050376),(816,1085496717980950733),(817,1117025214511456463),(818,1562807901146923050),(822,1035908187906162790),(824,136343804387358),(825,111527207249060129654824974),(826,1135030266030686301),(827,133605360787591),(828,1080944184179867760),(831,297140974714950986839901093940),(832,109412398870107956040917039),(833,702641815480746012),(834,1116972981198831736),(835,436892596644823057),(836,9335137985368885264541),(837,127008761307271),(838,8966198610740896907414),(839,15503999111),(840,1040447525755445386),(841,1067469673812541582),(843,74962367014719950362837190),(844,1010265462141132823406800551968),(845,133606367944851),(846,1292595221972508704),(848,4169450606599229530144),(852,563003284097728541),(859,1982585),(863,1139547611231527100),(881,116562125267079),(886,11806208973589243494429),(887,1085494517749563561),(897,18136064199188913963900942),(899,1080943082922696719),(901,309514329630138468605683433504),(902,9298212975317508284491),(913,579423646275164624718456815648),(916,986399382491603098),(917,24181431293125797785845777),(919,80273610948666),(921,80273610948672),(922,66196141712057802028720186),(924,927821796849270862),(926,981864992377716826),(928,1008886590141939808),(929,986403230782185611),(931,626472622171603138407065878735),(933,927808048926826553),(935,27808651527870649867649038),(936,1585390220311003166),(937,601676641603635984366515249166),(939,11585118263981107462170),(941,1135006073687965820),(942,8892393622246639878282),(945,14020088505352482938909),(947,37782916774043986778521632),(948,61355900246275644908060686),(949,136343804395577),(950,120410684883144),(951,123615100291544634567647238),(954,127558852591751),(964,119860592492571),(975,104576031409769848825667615),(984,539789007449265794708884676622),(990,136354878570574),(1001,10552519480644684996622),(1008,623992510003987340191705858062),(1013,76473745663672971687264424),(1018,8265132240304329556001),(1022,76473450479738995181469876),(1025,4868332964277222529890815106695200),(1028,594273483849566670856806195226),(1029,10588913037351588585514),(1031,13429788191944845393964),(1032,11806479223652350337056),(1033,1139547611231649965),(1034,36225641371038893187085602948143906847),(1035,51683349887643250088689678),(1036,113813011112078),(1037,1008919572671488015),(1038,3383583),(1039,2629919),(1040,114859759342597481028821024),(1041,9298140911124588765262),(1042,10551947470165694996502),(1043,86447346669357241903620118),(1044,94017909022854),(1045,1058459725644046478),(1046,1139544861982810317),(1047,1292568830941724704),(1048,139104932831451),(1049,1008859099196284955),(1050,1094503917638443206),(1051,3383599),(1052,1585320400517603359),(1053,1035947767907999771),(1054,114363102224523),(1055,4612122900030191558685),(1056,8855473062466563088465),(1057,1080943081916342302),(1058,3579082717203458818077),(1059,1058466873409683663),(1060,117269494144196338226946082),(1061,116562125701262),(1062,34156139382775536758947882),(1063,116562259992721),(1064,1080977167783157775),(1065,954876934080757899),(1066,5111736740242307566282292647551008),(1068,37783101309046414865981457),(1069,11806425149669892284448),(1070,2482463),(1071,1139544311152943261),(1072,8043428983966091583535),(1073,986402131270672523),(1074,10551947470165694996494),(1075,86441775180659589822799886),(1076,1080956830509564006),(1077,11142315338119512449038),(1080,34155733428273785071722518),(1081,1062978718233239690),(1083,14508844018487257410519054),(1084,12148105354),(1086,1139543212648366288),(1087,1080977166776803392),(1088,127007485771918),(1089,1139547611231568050),(1090,19647258394216945615552526),(1091,3121505),(1092,1292586425543950368),(1093,3514721),(1095,37781330205425513064038426),(1096,29319845686888028321480733),(1097,1094503916765421707),(1098,1080917242319331386),(1099,707150362641645626),(1100,3383643),(1101,1085484072322015371),(1102,2842939),(1103,3416379),(1105,136355147202666),(1106,1134987379708313724),(1108,1013431426891784399),(1109,127007553347786),(1110,139103322218696),(1111,9335038906177552965786),(1113,34154552733070276633559054),(1114,15033663521),(1116,1058470171206344843),(1117,139103053766856),(1118,3416445),(1119,74957828291418468139728920),(1120,14315123807345938333762),(1121,1040445877025063113),(1122,16644980800),(1123,1139547611231699122),(1124,1094504467595583658),(1125,19647258394225192422604814),(1126,3383631),(1127,1121528813870358728),(1128,3416411),(1129,9298280537558256320614),(1130,119857236664347),(1132,103915862712458),(1133,1139543210634641553),(1134,936862535235272838),(1135,990912328639307915),(1136,927827290380279867),(1137,1035913683047817277),(1139,11806479192865622065184),(1140,19647110820264355939139598),(1141,122407096840658888262115334),(1142,14508844000472858901004302),(1143,132505111175335),(1144,139104530112690),(1145,126454307012635),(1146,13577312604387119996975),(1147,8855446075509857976462),(1148,3481969),(1149,1094496219311980698),(1150,1094501167113879699),(1151,1121528813870227632),(1153,3383659),(1154,1040445877024596103),(1155,94905289007684416478355482),(1156,11806208971939372072977),(1158,129208119345182),(1161,1094495670428213395),(1162,136905573728361),(1163,2089335797133173826439968242941962),(1165,11142315338119445266446),(1167,19647258394225192691040270),(1168,282282671486287056044931940383),(1169,136347495784491),(1170,132505379938511),(1171,129207784136843),(1173,129207784038539),(1174,1139543212648317098),(1175,1139544862318485724),(1176,1139531116342493384),(1177,34156139369243293977493518),(1180,139104060407989),(1181,3416427),(1184,20771479611373918284407259527203119136),(1185,1058466323049865370),(1187,131951059542065),(1188,1121528812594897041),(1189,14020088508102268911676),(1192,1035943376841785487),(1193,1035943376841785478),(1194,133605361270938),(1195,13577366650333239574576),(1196,127007486197902),(1198,114363102093451),(1200,3579078213603831447581),(1201,702630265642000443),(1202,121510129402006),(1203,1810641),(1204,132505044336841),(1205,120410617782426),(1206,9150670557827942711496),(1207,16980254908),(1208,1843404),(1209,103915929870492),(1214,58828167438379),(1215,1121528813870399695),(1217,16980476117),(1218,3579082717203525926944),(1219,3023201),(1220,1139539913039519898),(1221,133605831123122),(1224,14094508182),(1225,157786428899360),(1226,436899193714614294),(1227,11806208973589042167833),(1228,98416760938634),(1229,136905506832565),(1230,104576031414278396255133725),(1231,1099011915513651410),(1232,1292566082363932698),(1233,8634067138824709456076),(1234,11806479192865420607517),(1235,9298244509318241820880),(1237,13356005721448725102666),(1238,1121528813870252208),(1239,1085495067773632685),(1241,3579028655864109285390),(1242,24181431311140196295327758),(1243,37783396411922745173434400),(1244,7785453852792479875210),(1245,127007687565462),(1246,104576695564622343550132250),(1247,936862535235461264),(1248,1835041),(1249,3579082731498653351962),(1251,1139539913509298381),(1254,3579028681705518579744),(1255,3579028655864109285398),(1257,132506655146153),(1258,1585320400450560032),(1260,1139543212648317117),(1261,9298244509318241714379),(1263,122105197422654854925770786),(1268,14161641672),(1269,309514329630138468605683425297),(1271,127007485812883),(1272,136355549855856),(1275,133606435250389),(1276,23879015370781403396653070),(1277,34458075464564892649193490),(1279,8634058125577939419334),(1280,29319808793396580555415574),(1283,1058460275534078091),(1284,139104530219189),(1285,136904701657257),(1286,1117015867118993558),(1288,1085484072322023622),(1290,136905506963637),(1291,1094498418536603798),(1292,3514715),(1293,1058466873409683661),(1294,9298276039463033012434),(1295,129758143275051),(1296,309519165813032273038830600224),(1297,1121528813870244045),(1298,16309305491),(1301,2398328957001978265617),(1302,1139544312227045589),(1303,1058460275534569670),(1304,155186539809360769894013406616960666820642),(1305,9298244509318241714380),(1306,120960977551507),(1307,1292583126337929242),(1308,11806461196059701379097),(1309,139104396075212),(1310,1139544860908757149),(1312,4612172457219889520669),(1313,104576695564619044209549341),(1316,1292568831210225696),(1323,133605428519114),(1324,193528878342176),(1325,76473450461721297466007696),(1326,9298240006267967611082),(1327,76171292834334579537576138),(1328,12322861933837510909966),(1330,120960977551387),(1332,1589821252104241226),(1333,3579082731498653696032),(1334,116010826219686),(1335,9335169527061367455956),(1336,66498742345067554189582476),(1338,127558852591785),(1340,11585037196439035723823),(1341,34155733428288629485338655),(1342,126458870571104),(1344,14020088509751939129436),(1346,1013430876330262673),(1348,139102986313901),(1349,139103053611165),(1350,1139540461520126109),(1351,1135026959375114270),(1352,76171477315286115515269330),(1353,16644833485),(1355,1008923428546789520),(1356,1139547061408858332),(1358,132506655146185),(1359,136904701657289),(1364,139104530219221),(1365,4612208489316584226848),(1366,4612208489316651335712),(1368,1022604971449958754996294475818),(1369,1135043461982617789),(1370,73450951463264434129682638),(1371,986403781008212107),(1372,29319845686869884500394006),(1373,139104396075209),(1374,1085491220020101280),(1375,132506252443808),(1377,8265082710607321956496),(1379,19647258443765338347929626),(1380,98416425255046),(1381,121510733349021),(1382,2040012),(1383,133605831172274),(1385,133605831172277),(1389,67707557569739948162424879),(1390,136905574121529),(1391,1139539913106604205),(1392,1085496718383489169),(1393,11806479192865622130720),(1394,120410617364630),(1395,127007083511974),(1396,101166211055667),(1397,127008761307302),(1398,139104932921525),(1399,986402131404865678),(1402,14161666190),(1403,1630414672719790122),(1404,15771574302),(1405,96718677547955175890878481),(1406,1121528813870399654),(1408,1121528814205796553),(1409,129207784546474),(1410,11585483105583132950578),(1411,113259361722383),(1412,13577312602188029493265),(1413,10470252679),(1414,113260167282715),(1415,131951865233435),(1418,12322934001327489499150),(1419,113253993013263),(1421,98967590600762),(1422,98967590600734),(1423,98967590600768),(1424,226505905635360),(1425,1094503917571063974),(1426,1094503917638443174),(1427,10551947481162623221791),(1428,1139543212648366256),(1429,12322906976431257542670),(1431,1139547611231781052),(1432,127008760971369),(1434,1085496716369961130),(1435,123709756661963),(1436,932325396946477086),(1437,12987016787981905813536),(1438,1585329197751590944),(1439,13577348635934797389872),(1440,1085466478122246174),(1441,15101305051),(1442,235851754471456),(1443,9298086833846011830353),(1448,1116991675178483832),(1450,13355924648408021327914),(1451,9298244509318241714317),(1452,15101304989),(1453,124806650757288),(1454,98967590600871),(1455,134156727894235),(1456,1012654900665982928595003260938),(1458,136904432885932),(1459,133605361016971),(1460,98967590600728),(1461,1053941280395296874),(1462,2292167328366708793777896890294289),(1464,927840490828922958),(1467,32342160285471893740584991),(1468,1139547611231748280),(1470,67707889381477186628796509),(1473,225322920576877649162462814222),(1474,1035926881885814886),(1476,225322920576877649162462814225),(1479,133605360877718),(1480,133606300934298),(1481,11806425149670160719904),(1486,86441553675605619815735313),(1488,122408351372412926619615298),(1490,123315045737123898500644930),(1491,1585329197751541792),(1493,14020088512500382269497),(1494,1058466873409659027),(1495,1058466322915647623),(1496,129207717454027),(1497,117570471193471488694116358),(1498,1121530463808970936),(1499,1139539912234213546),(1501,1085496717511073962),(1502,13577312602188029632529),(1505,9335137990317962666160),(1507,123159932780577),(1508,1121528814205984849),(1509,37782510941167466200686609),(1510,1139543212782420168),(1511,1360184397399375886),(1513,122406174417886809864421391),(1515,614091105900292572028834799814),(1516,1139543212648169648),(1518,1032515439619671655611281924127),(1519,129207784661199),(1521,11843219566322291834911),(1523,6368958896100940945220405467365416),(1525,101167016362023),(1526,1139544312159985845),(1527,76473450484245341574242449),(1534,86441553765684210439553055),(1535,127558851551271),(1536,1085494517682217105),(1537,8892312527214696603738),(1539,1134992876326101017),(1540,1121528813870096557),(1541,1002758937318736161087940681743),(1542,1121528812259319953),(1543,10551893420373096783894),(1544,1445717610041507888),(1545,1085466478256726161),(1548,23878683284360327426474001),(1549,279807093454708262015361998880),(1550,11142761224169368928294),(1551,9298140877039728304144),(1552,8265136755452319170704),(1553,9298239962829606625341),(1554,8855419025868774957083),(1558,309517351944682983435171766286),(1560,1059696320886729280101571313679),(1561,126458467917914),(1563,264946673867810079443064709137),(1564,8080601732130087682126),(1565,136355146301483),(1566,1085494517749383337),(1567,136355683876942),(1568,2914887322415409610766),(1570,1053967118582825098),(1571,8855491110951476633678),(1572,16644882462),(1573,1080962878159519856),(1575,539769061058762446553242501160),(1576,594245071879327059109264850984),(1578,9298212975316300472413),(1580,9335174030110903369933),(1582,7583834161),(1583,98967926169768),(1585,113253590360079),(1586,94909975115782900746747951),(1587,1080992560945946667),(1588,128658296430698),(1591,981883686357368922),(1592,9298275991627162722397),(1593,9298086840441269624910),(1594,9298239962829606887517),(1595,940910601039015841510602686524),(1596,1135026961186545691),(1597,1085481873164558512),(1598,16644882490),(1599,15234949258),(1601,16644980966),(1602,136349106462736),(1606,1117024664487215311),(1607,1135035757279698987),(1608,1085493967993495686),(1609,136355548913776),(1610,131956831314032),(1611,133056343687246),(1612,86446239810629487265308694),(1614,11806713413031996907552),(1615,72846414748459278496555184),(1617,74961481197161656525832312),(1618,12322888955985366671374),(1619,8670987639219748421766),(1621,136354878668890),(1623,127007687565335),(1625,11584825526706189361181),(1626,8634116679520659046607),(1627,2312459644815663563120083462258719),(1631,138553901154425),(1633,16644882496),(1634,36574175444396339576037408),(1640,1139531116342124698),(1641,94909827478717237681414170),(1643,8966171583096624423118),(1646,648554082684100624),(1647,12765561280206010277919),(1648,27808651527885493341773846),(1649,264946673646399610962649014286),(1652,34458075464564892649193495),(1655,7181131819),(1658,5301854223),(1661,138555109982332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f4114849716d1 0xdec26e857f1272 0xf2c45681110dc2 0x1a8a088c3c712e2) (w 0x100c60c86c506ee 0x76436f82450376 0x1b5c367801d04ea 0x1b4408886e70116)) (q (w 0x1ada0a9cabf0252 0xf1c1bd8153068e 0x54e04583cd0dca 0x8141498bab09d1) (w 0x21641ab875f04ea 0x290436283770d46 0x1b9c0a986e1097e 0x22c36b82eb0222))) (q (q (w 0x1b7c1e686e50d9e 0x1b94321824503b2 0xaac44d408b879a 0x15b447c85588223) (w 0x54e14b82930c0a 0x23020eccb230009 0x120f2c3f507ee 0x15cc36c42298d7e)) (q (w 0xa4e20e8acc848b 0x1216ecacf0009 0x1dc3e2430197ba 0x26cc3dc432b8d82) (w 0x3f455f43478e2a 0xf2e20983ec81fb 0xd0a1e9c9a10b31 0x149c00243f786de)))) (q (q (q (w 0x9dc10882668807 0x13a655a800484ef 0x18e2293c8830009 0x13ec1704559808e) (w 0x12170c477068a 0x337435344fb91fa 0x52409c86c68ae7 0x3e43ab45738ae6)) (q (w 0x2a4429f899e8b97 0x181613a85c88a7f 0x2852321c8c90009 0xe6400246a388a6) (w 0x876283821c8733 0x1210cc2190009 0x14f400245398a72 0x148e29180048a7b))) (q (q (w 0x12290c5210009 0x114c00245258a4a 0x1166283845888a7 0x1228dc51b0009) (w 0x14d4002451f8a3e 0x14ee29d80048a6b 0x121c8c3910009 0xe7c0024397872e)) (q (w 0xe761ce8004873f 0x1229bc5370009 0x141c462421b8436 0x114628384508d4b) (w 0x115a35bc9550009 0x287400244578a0e 0x18e631c80048d7f 0x12362c99b0009))))) (q (q (q (q (w 0x2a4400246cb945a 0x1b7e2838a6e8d9b 0x12375caa90009 0x262c0024749906a) (w 0x122624480048eaf 0x2a6206fc0df0009 0x1a5c00247658a0e 0x14be29780048d2f)) (q (w 0x123b8c9f70009 0x2b4c00247739226 0x20d652f80048f87 0x122a3c5070a8d) (w 0xcb40024857918e 0x21665af8004865b 0x12261c5070985 0x2de4002486d965e))) (q (q (w 0x21d65b3800490df 0x1243dcb910009 0x6f40024883971e 0xb961728004837b) (w 0x12446cbed0009 0x2854002489b9412 0x229e2838c829143 0x30fa456c507192d)) (q (w 0x267c00248b18a0e 0x23165128004916f 0x1213fc27f0009 0x141c32c48c791e2) (w 0x1a3634680048cb3 0x12464ca170009 0x11c00241d183a2 0x235e66b8004808f)))) (q (q (q (w 0x732472ca570009 0x193c00241cd8a0e 0x142e28580048c9f 0x120f3c50703cd) (w 0x16f400248f1964a 0x152e283854a8b7b 0x12283c5070b09 0x173c002447588ea)) (q (w 0x173e40980048b0b 0x12409c8fb0009 0x1fac002485f90be 0x224e44980048fd7) (w 0x1234dc69b0009 0x1d4c00242318462 0xe861d080048ea7 0x1220dc41b0009))) (q (q (w 0x234002442b8856 0xcf619e8004811b 0x1205cc0b90009 0xac00242e785ce) (w 0x19de33b80048057 0x122acc5590009 0x1a8c002453f8a7e 0x12a62548786800b)) (q (w 0x1c443bb82c90f35 0xbac28b46a38f26 0x17ee02c85fa8a2f 0x15fc2be84dd0a89) (w 0x16f422a88a08a8b 0x23ee45e85708afb 0x2c6058810b0235 0x11fa085c2d309e5)))))) (q (q (q (q (q (w 0x53412242d389c6 0x11fe1a989cc848b 0x1d9a47ec0bb0a49 0x11a480c1f1097a) (w 0x7745e14415882a 0x242e26f85cf10da 0xdf624f837d08c9 0x137c1be8a8b04b1)) (q (w 0x13741b2850086fb 0xb6616c8ae688cb 0x137e5c981fd1821 0x1e8a487c349139d) (w 0x13da488c28512c6 0xfcc59d491397fe 0x247653484429233 0x44608888531421))) (q (q (w 0x214e042884f0681 0x1e0c5ef81bb18d1 0x28da494c4570aa6 0x1e0a49ac82501f2) (w 0x1043bb49378aa6 0xa143bb493d8d5a 0x209c3d042859222 0x1ad460f8442904f)) (q (w 0x19d446a83de9223 0x255c4c384cc927f 0x14b4165494586c2 0x253619289a68597) (w 0x2b324a7c45505b9 0x11a40c2495585f6 0x2940ca858d0baa 0x24427a8159003e)))) (q (q (q (w 0x23e40f68127024a 0x192c2f385c30b46 0x6560ff84350ca2 0x10d62f2888b0869) (w 0x10d42eac86b0ef1 0x1de20cac1ff032a 0x24ec25884358376 0x1754150829d0bc2)) (q (w 0x255e5118acc8bab 0x14b6229852d0679 0x12ee14f829d0975 0x256e22986610679) (w 0x5ae14f829d02d5 0x1b4a48ac5351229 0x15543d4495f826a 0x31409c813d0d5e))) (q (q (w 0x31022aac78f0e26 0x1e940808083018a 0x39c17b85fd0e26 0x19344b588e50cba) (w 0x1d841cc89711686 0x2b1a4b1c3990822 0x1de437a81bb04e6 0x1e3c0738103018a)) (q (w 0x18e43da49758f5a 0x25e62a887aa92ef 0xf344bdc5510f65 0x258e4b189818f56) (w 0x11fa20bc4170c41 0xa7414d86d3029a 0x1ebc4b187a90f1e 0x1b4e4c9812488ff))))) (q (q (q (q (w 0x4f44b383bd00e2 0x250c1f980e70e26 0x258c3d4878f108e 0xef623f87a50732) (w 0x1adc3b081fd12e9 0x1a6c03785fd060a 0xe6423f87a5077a 0x25721dec78f0f5e)) (q (w 0xc1446f86b712ce 0x20c3b0447f8732 0xa7414d80e713f2 0x1ea43c78713027a) (w 0x164c3b048df92c6 0x4f446f8883019e 0x1e3c14e829b0e26 0x11fc3d289630f52))) (q (q (w 0x1eac566897a91bf 0x23941de895b05fa 0x1abc609809892b7 0x1a1c012831d0646) (w 0x1e9418682dd0f86 0x3640378455078a 0x258c3d486770822 0x23941de871311be)) (q (w 0x256c1cc83ed01ce 0xf6c18e84708647 0x9fc32d830d078a 0xc8c2fe869b01ae) (w 0xe641de88e512b6 0x14c4422430d91be 0x74408087790dea 0xef44b187a90f1e)))) (q (q (q (w 0x1074082432387e6 0x17f406c888312ca 0xc8c18688df0732 0xa7448e430d861a) (w 0x3c2fe4323853e 0x217c12c80110016 0xfe41fd87b50dea 0x1abc0a7832307e6)) (q (w 0x1e3c1bd862f0f52 0x2e1a4830d0f4e 0x217c12c8b5b0dd5 0xfe41fd87b50dea) (w 0x4618687a707e6 0x10ec00882450645 0x4618687a70f1e 0x24ec25884350ec1))) (q (q (w 0xa7414d83350c56 0x91618687a70542 0x2f62191c3f90ab5 0x274c446892d18be) (w 0x62c0ec433588a6 0x86c34885fd077b 0x18fc3668879065a 0x2c0c00584e903be)) (q (w 0x14b43b889d309a6 0x2e1868453067a 0x286438984bb0ef1 0xa8414e84b10cce) (w 0x2c3d6830d0f4e 0x2c3d68761086a 0x11f416087a48017 0x77e24b8189048a))))))) (q (q (q (q (q (q (w 0x1eb2122c3c706f5 0xd243b8801103be 0x2732008c2450f52 0x18bc3d286af029e) (w 0xa7414d8011124a 0x9143d483490f1e 0x6ec33284ba8023 0xa743bc814f8e26)) (q (w 0x1d8418687a70542 0x4419a87ad03bf 0x14d4305400b8016 0x19144e084408023) (w 0x441f983dd1132 0xa7c14e85510f66 0x2c3d5830d0f4e 0x4f417142458f52))) (q (q (w 0x5ac44c86450f1e 0x1ed4389830d0f4e 0x1eca0b5c7a9048a 0x2c4c04245879a) (w 0x1554143400b82d6 0x4e4357416b8e26 0x25da09cc713050e 0x1ea4357838313d6)) (q (w 0x1a4c1a48109109e 0xc343d3878f0686 0xe0e3d287790016 0xa7c14e807102d5) (w 0x5ae3bc830d0f4e 0xe0c1eec2f91599 0x5ae1e487a502d6 0xa740b5814f0f59)))) (q (q (q (w 0xc343d387790542 0x25644bc414f8ec2 0x1e940ef87ad060e 0x4e20b5c14f0f66) (w 0xa740b58071010a 0xc343d3878f053e 0xa1a09cc7a50ef2 0x1e3c14f829d12be)) (q (w 0x1c4c3bc830d0f4e 0x31fc30c416b80e2 0x15443d582c11102 0x53c3d9813902d6) (w 0x1d82005c00b0f4a 0x12ec31e862d0676 0x2c3bc830d0f4e 0x2e389829d0536))) (q (q (w 0x1eaa09cc2731965 0x22020a7c00b0aa6 0xa1c0b5c0cf00e2 0x4f414f829d126a) (w 0x53c3d4878f0e26 0x2fc3a185fc83bf 0xa44ac85ab1156 0x53c005854f0f66)) (q (w 0x2fe0ef87a70606 0xfcc55c83491155 0xf044a1884701ce 0x1c4c09e80bf019e) (w 0xc0c0a787a90f1e 0x2fe3bc81df0f4e 0x77e17e89b907d9 0xf3c3948acb0612))))) (q (q (q (q (w 0x3ac3d386f50543 0x27e414387b301ce 0x2fc3d280830a9e 0xa7c14e829b0ef2) (w 0x1e3c389813d0016 0x259c45540bf8f52 0x1e9c49a8778861b 0x35c16085fd156e)) (q (w 0xa7c14e80cf0782 0x1ea43c78713027a 0x2fc22c814f0d16 0x7f42ea429f8016) (w 0x153c3d943838f1e 0x1c41c187af12fe 0x11640a787ad1102 0xa7e05f829f0016))) (q (q (w 0x12f40bf8bcf0b6d 0x24ec3d784a115fa 0x18ac1c187b30bce 0xcec041854f0c62) (w 0x1eb422c829f0f4a 0x2c14e829b017e 0x2fe3b0814f0e26 0x2fc005854f0489)) (q (w 0xb041e3884a8017 0x53e5d888aa817f 0x114c122cb030679 0x129415488348537) (w 0x228444d87570616 0x17424481db0432 0x1d240d284530536 0x114c30c41a583b2)))) (q (q (q (w 0x90c2b08522853b 0x21e4196429f88a6 0xa740768243066a 0x1d240ec8453053e) (w 0x3b62298245034a 0x3b20d2c4d70679 0xaf42ed41d9877e 0x15fc46c84028487)) (q (w 0x17412184e903b2 0x114c0d286cb0912 0x1b320d2c29b01da 0x69407683bf079a) (w 0x76a076c4530a5e 0x114c47882190312 0x1f407b8124834b 0x2c0688b6080fb))) (q (q (w 0x90e2a9879883b3 0x1402008c0470021 0x135c56642458c5e 0x126c12e854a8537) (w 0x62624d818911e2 0x62458f84db1599 0x13bc27b41898536 0x7d40fc84210e22)) (q (w 0x192c46688f909e6 0x270435084450c8a 0x1e74455879110fe 0x1e542698321064e) (w 0x62410f83cd159a 0x118c2ab84bd0e62 0x12c30d41898ebe 0x26cc0528021059e)))))) (q (q (q (q (q (w 0x20c53d88710156 0x832010c00b06a6 0x48a011c02303ba 0x20bc092404b9492) (w 0xe3c32f8728814b 0x2ae208818b05b2 0x7761f78a350209 0xe741e282bb09f5)) (q (w 0x87e18186b683eb 0x48a14dc3730359 0x4cc388429d9342 0xa7e2b986d10d5a) (w 0x15aa15ec0f90539 0xcd61fc82e3110e 0x1b0a1c1c0d70b55 0x4dc09987e506ee))) (q (q (w 0x25c2099c727180e 0x242209bc3990c9a 0x11ec19e41498292 0x156454943c188a6) (w 0x3b426b848905f2 0xef2210c33d0782 0x14bc36643bd858e 0x11c6229839d086b)) (q (w 0x202458382f30909 0x1fd404c85490bda 0xa3c0d284790362 0x24ac076832d001e) (w 0x696486801d08a6 0x7bc0d8c85d0fa5 0x17ec142859b0106 0x14a4559823b0fea)))) (q (q (q (w 0x86416d852302fe 0x134c48681a502f2 0x22e40278813003a 0x1740e28489064e) (w 0xef4238816300b2 0xcf458181b3055a 0x3a02ec0ed08a6 0x7142298a0b1142)) (q (w 0x174229833d1606 0x23140b1400f8842 0xcf458183bd001e 0x170416e400f88a6) (w 0x2c0c00788751106 0x3e22983bd067a 0x2c0938c0b0245 0x58e172880680bb))) (q (q (w 0x273202bc0570b41 0x14f445b41a58562 0x15c3fe41c58a7e 0xb74462816480af) (w 0xeb44ac42db8aa6 0x4bc61185b885cb 0x132a179c8070e42 0xbcc08788210636)) (q (w 0x22f42da8c230e9a 0x201c4d281990b76 0x20742ff857b0e02 0xbcc0e98721024a) (w 0x49440e85ff0af6 0x214400e410f8e42 0x27c4649808c83a7 0x14a42868524811b))))) (q (q (q (q (w 0x201c41f827d155a 0xbf40ee893107e6 0x340468991159a 0x1e1c05e80bb016e) (w 0x40438087df0262 0x6640db408d8e42 0xeec14b899704d2 0x2ee00586090b2e)) (q (w 0x243f9845505b5 0xba402141b7801a 0x110463a89310087 0x1e7425480bb0ca2) (w 0x1fa43a680a101a6 0x4c43c380bd01ce 0x2ee39081010e02 0x31d4203860d0459))) (q (q (w 0xd2c322844107e6 0x48c4e7881d069e 0x6dc4f787c10176 0x1fec1e289910562) (w 0x39c3f4874d0142 0x1c0409880bd016e 0x2ee00587210202 0x1c042cc89ef03a5)) (q (w 0x2ea098c7210f0e 0x12c205dc43b011a 0x113c00e82e918ce 0x1fec2a788c511ca) (w 0xf344b888050c9a 0x264405d87df081e 0x4c42dd893b017a 0x4bc05b86e10202)))) (q (q (q (w 0x23205bc1010f3a 0x9fc22a89f1079a 0x24c2046c7f30aa6 0x23205dc1f50606) (w 0x1124572408d816e 0x236046800d0736 0xa5c14a819917cd 0x247a05bc6090b2e)) (q (w 0x2c3c08740bd83e2 0x1f0459587fa825f 0xe5c1da85248263 0x2d6410d844d0212) (w 0x3b41a48130836f 0x112420a84fb089a 0x1dc09585bf0c5a 0x1f0424283770d7a))) (q (q (w 0x2343e8800d036e 0x72095c79d0e42 0x1d40524131875e 0x12140dbc01d128e) (w 0x4a4390808d049a 0x4ac0a886bd0f3a 0x201412b81b683a7 0x1c8424286bd0dc2)) (q (w 0x9d40b141b7811a 0x12140db813104da 0x4a4390808d0f0e 0x4ac0a886bd0f3a) (w 0x9d43c3412b83a6 0x1c1c05241318f3a 0x58e390801d128e 0x6e42c181170069)))))))) (q (q (q (q (q (q (q (w 0x20242c588050b3e 0x95c2df82710f82 0xebc05f822704a6 0x251c0448163173a) (w 0x1d340508009003a 0x1e1c3ce87d10fd2 0x1b840468721090a 0x3254005800d0d7a)) (q (w 0x1e7421883770256 0x109422640098e42 0xf34649403592e2 0xbac2678b54822f) (w 0x48c03e81d88257 0x4ac33485c302c7 0x18dc30f865302fa 0xffc200838d0c6a))) (q (q (w 0x284521899d07c6 0x1c8461287010e9a 0x118c00481450dc2 0x45c07687fb05d6) (w 0x2b43e0808d0fa2 0x23439087010fa2 0x263e08009028a 0x24056c0d709f5)) (q (w 0xf344f84009822e 0x2608b80090b0a 0x99a08bc131100d 0x19441d385970a66) (w 0xfe41718aab1386 0x1e1c2938807022e 0x2343e880a10aae 0x1c843ce813d0436)))) (q (q (q (w 0x2861ce80090fbe 0x231c40381170645 0x35c0508805141a 0x86c04687d1073a) (w 0x1f7c390879d027a 0x2c2c640098012 0x45e005858e8143 0x184a098c00b0c21)) (q (w 0x2c460413d8016 0x6de0058614828b 0x161a0e9c00b0b05 0x2c33f41dd8016) (w 0x9f600588ea83eb 0x245a16dc00b0edd 0x2c51842f38016 0xc9e0058ba08637))) (q (q (w 0x2e920b4c00b02d1 0x2c4a0432d8016 0xe9e0058bd2871b 0xc621d6c00b1765) (w 0x2c07f43198016 0x3a600580e881ff 0x521dac00b0d31 0x2c27640158016)) (q (w 0x2e00581e48777 0x39c0f2c81d0249 0x108c1e843e38bfe 0xffe275843287a3) (w 0x652200c5071375 0x1e6c388879500ea 0x98c14b41958d5a 0x10561828aee84c7))))) (q (q (q (q (w 0x1e12211c3610d55 0x1ddc3c3878d01f6 0x1aec1d7879a81f7 0xeac55b44258e3e) (w 0x642088c2c10222 0x7438886a703f6 0xc144b488628323 0x10c6096801c8757)) (q (w 0x9d41d5871d11e6 0x1e0c3cc86b90ff2 0x4442a6847f0aa6 0x1ad41d787188223) (w 0x256449443ab8f2a 0x1c443878433958e 0x14c073847f060a 0xebc21986aa88e3))) (q (q (w 0x14c073847f060a 0x223a219c5ed08e2 0x24a43c187f903fa 0xc142a98959192a) (w 0x44423f805301ce 0x25643cc4471803a 0x11fc18284710aa6 0x1c92238c0c500a6)) (q (w 0x1c3c2a78041079a 0x10fc38244798d4e 0x1a942a78c850f16 0xfba21fc47f079a) (w 0xc1448f8929061a 0x11e421f893d08fe 0x1c4042801d0bda 0x11c4062811108fe)))) (q (q (q (w 0x4462388415050a 0xaec19fc2df067d 0x446088830510c6 0x17d445d88af067d) (w 0xcfe088830507de 0x22ec15d82df0689 0x10cc0ca879c882b 0x213c08482d704da)) (q (w 0x20643498349124a 0xfa41c780c512ba 0x256422b8bdf082a 0x44423f8305007e) (w 0xcfc0298103003a 0x4445d68ca68223 0x65651a811102ce 0x1b9a16bc39907d9))) (q (q (w 0x147c20841338266 0x194441c430588aa 0x1b0c5a383bb067f 0xa1a20ac7590fde) (w 0x1f5c17486c5070a 0xacc5dd84b90eb6 0xe643f0443389a6 0x31e44fc443f870a)) (q (w 0xb1c3ba44718e1a 0x11e63fc88d3058f 0xde44a481c70865 0x1c9c0418415087e) (w 0x743f286e7029a 0x1e341e68acd0792 0x1c3d180d9078a 0xfa2003c0290f8e)))))) (q (q (q (q (q (w 0x10fc23883db05de 0x253439381330106 0xac40148acd0f8e 0x10fc2b08520829b) (w 0x1f1c39381330106 0x118c22a814d0052 0x53600384eb08f2 0xde44a482b30eb5)) (q (w 0xf3436287e5082a 0x1c9c0998007077e 0xf2456687a3003a 0x53400e40078052) (w 0x38c1dc4007800e 0x7b2071c36509a6 0x13d4234846708b6 0x72c4fd41338ce6))) (q (q (w 0x124133414d8332 0x25f43cd404984ca 0x93414c81e905df 0x19442b386090bce) (w 0x984222848108d2 0xee60e9858a86f3 0x10565d783030329 0x1ca219cb5b03b5)) (q (w 0x2224432443f86a6 0x2a4c0a5445b87f2 0x119e3228b3c8297 0x11e61448a8b0a89) (w 0x1f0223fc35d0015 0x12260f881fd135a 0x242250c2091879 0x72048c29901b6)))) (q (q (q (w 0xeec32840db93be 0x96c12e8c6e894b 0x64e0c9879284b7 0x1ca2258c08b0db1) (w 0xe7447e44bb85fe 0xd461ab83508997 0xfaa267c4550d7d 0xea1f5c39b0202)) (q (w 0xee04b809b0352 0x31204bc991055d 0x26e4e0829f06ee 0xe440d4c5370a49) (w 0x13a626b863889b7 0xf12276c81b0b59 0x9f44ef44ef95ea 0x170c607801c89e7))) (q (q (w 0x36c1d4813c8a0f 0xa6407084410a32 0x17fc2d48645132e 0x3be07782e281c3) (w 0x265c14cc5910769 0x14662ff86450753 0x15a28fc41f0df5 0x9b4217452188a6)) (q (w 0x14ce41987c88a63 0x14fe299888f0fc9 0x7ba2a2c08d0cf1 0x1e420acc15b02b2) (w 0x7b20adc79317fa 0x2c9a2a6c1ef0c76 0x1e2c38283fb1326 0x22d42a787d50fc6))))) (q (q (q (q (w 0x1f741fd89928aab 0x227c06e80010dfe 0x16fc2f185bb1276 0x76a000c8b50fa6) (w 0xe144e982e9038a 0x148433a893f07c2 0x2354231800108a6 0x1f4c2dd88d1003a)) (q (w 0x36c14b4001916a 0x4e4110840b027a 0x264c4ea840704e6 0x1df43c986f906be) (w 0x56400087cb0f92 0x227c2f185ff0c8a 0x1f4c2dd85bf103a 0x22d4199801d0106))) (q (q (w 0xac44fc40db8aaa 0xd7e302880c838b 0x2fbc2a381790415 0x134426184b70aea) (w 0xa5c26a8b5082f3 0x5e413682890516 0x30ec28b82c887c3 0x743c580f90ffe)) (q (w 0x130c1f0835e8987 0x227c468893b0bfe 0x20c5fe85bb103a 0x1f8c103878b003a) (w 0x36c2a786a50faa 0x96449c8b5a86bf 0x3fc49d82ec89ab 0xac419d86310c56)))) (q (q (q (w 0x274c24b844f14ea 0xbac42f82591636 0x1e043968785008e 0x20c06d819301f2) (w 0xd7c1998521003a 0x2c6c15886ee85db 0x217c12c89f90692 0x1e1402382eb1656)) (q (w 0x16fc31683330a42 0x82435d4517824a 0x13dc1a48355187a 0x2dac24b8a750562) (w 0x1f74023885f04b2 0x16fc3168517196e 0x118c29082ed024a 0x20c1af80db0666))) (q (q (w 0x20543c54209803a 0x14cc0c980f918f2 0x20543c642ed8666 0x145e3bf87770f16) (w 0x151e3d087531019 0x1fbc373825701c1 0x38632289d50ea6 0x33c07082e30f45)) (q (w 0x3863228547001e 0xf942aac2570961 0x3843ca87e30fca 0x38604183330a2e) (w 0x145e3bf89bd0f09 0x1e6c3ff8c55136d 0x78428b8cb70fba 0x23442f1815901c2))))))) (q (q (q (q (q (q (w 0x4942dd85bf103a 0x74041820905da 0x26c1af833308c6 0x13fc13680bc81c3) (w 0x28e436b40bd8afe 0x19a4215860904da 0x12f426e84ad055e 0x29d422782bf017a)) (q (w 0x6ec24b89d30106 0x9643e78c6f003a 0xccc023852110be 0x20742ff8a38817b) (w 0x8260678c990dae 0x246c00f83ad04d1 0x207441b85f11932 0x51462788110bfe))) (q (q (w 0x7cc05b865113aa 0x1f3c0dd891f03ee 0x740418209001e 0x9d42ad84050812) (w 0x1cec19980bd0fae 0x1e4c3ea877d0f96 0xd7c07087c9178e 0x153c3c5401f81b6)) (q (w 0x13440f38764817b 0x227c468893b0986 0x3f400e8bfd0b76 0x2f400f83330a9e) (w 0xddc063870481b7 0x321444f88d1117a 0x745fe812d0b76 0x153c352880d04ea)))) (q (q (q (w 0x7c05e80db01f2 0x24e44b940c78136 0x296c26e837711b6 0xf1c20d844b12e2) (w 0xb3415c40db957e 0x34c19d8b2b01d2 0x7ec51586310bfe 0x1dac35583bb0292)) (q (w 0x30b437883770d9e 0x36c3c6801d0106 0x1ddc3c282eb008e 0xccc23187810e5a) (w 0x38600f80c701da 0x7841f282570115 0x1e6c3ff804701b6 0x38400e8083196e))) (q (q (w 0x31c076833308c6 0x10a409f40e1803e 0x5b4062837f089a 0x31c07680e10252) (w 0x4d436b40c7803e 0xddc35940e18f26 0x20c0dd87b11832 0x36c3eb8275003a)) (q (w 0x1e4c3be8333008e 0x153c07687cf01c2 0x7e063801f0faa 0x264c2cc816b1049) (w 0x300464240c787f6 0xa2414583af16a2 0x31c382817904da 0x1e8407c801d0fc6))))) (q (q (q (q (w 0x28ea070c0bd0a9e 0x7c45880e1039a 0x3f600f88b081c3 0x122c03580930161) (w 0xc3c64f8cb505c2 0x2b1a058c3730582 0x2c464f826d03e2 0x1c1461b8c8506e6)) (q (w 0x1f8c3ff8c3b018e 0x3e400e84590a9e 0x3f44e980bd0d4a 0x26fa058c0e108b2) (w 0x2bac1608c9f0126 0x1714063c36f017e 0x38422c80fd0162 0x3864458c308163))) (q (q (w 0x74096c5c905c6 0x1e2c40680f904ea 0x4d62a786a50fc6 0xdbc0a740b18162) (w 0x2af209fc0fd0162 0xdbc1e380c7196a 0x4fc22c80b1018f 0x217c5ad40b181fa)) (q (w 0x2d1461840fd84b2 0x437b88e107f6 0x1e243bd87910162 0x600f87b9003a) (w 0xd1c222826d01c1 0x3863dc834912de 0x217c07084a116e1 0x36c3c4800104b2)))) (q (q (q (w 0x1e4461b86b1008e 0x1dec29087bf003a 0x29d2000c01f0162 0x217c58d413f892e) (w 0xe14657414584b2 0xf437889c3132a 0x1dfc09f814511aa 0x2c41d082c101b6)) (q (w 0x2114341403d8002 0x21c0f8874116fa 0x180c1a28c9f14b6 0x260a0a2c2c1061e) (w 0x24944b7823103c6 0x584575414986ca 0x296c04380fd029f 0xc3c3018345028a))) (q (q (w 0xe8429680db0292 0xb0409f84b30b0a 0x296c043873281b7 0x5241878603068a) (w 0x4fc1d0852d01b6 0x3f616085850966 0x3f20a2c35b13fd 0x601e80010162)) (q (w 0xf63e388230ab5 0x22c0dd8257011d 0x3b41bb87bf0dee 0xebc358803d0f72) (w 0x1f1c13a87c5003a 0x7c3bd87890f22 0x1cba01ec0010162 0x5261b9829b0916)))))) (q (q (q (q (q (w 0x92c0d5825f0415 0x23744df8c7f060a 0xdbc0638c9f0c06 0xeec32882e30efe) (w 0x161400e81490d56 0x1ddc39687810582 0x401e852d0f1a 0x2a4c18741498162)) (q (w 0x273c56d819682db 0x24941c889bb019e 0x3e40b6834906e6 0x97c182824a82f3) (w 0x24c105808918fe 0x327c3018c450356 0xdbc05f80c7157e 0xe842c282c10a5a))) (q (q (w 0x1ab45e587948127 0x5b40bc83730f46 0xf4296801d0126 0x60a480b10002) (w 0x401ec54f0fa9 0x43db877d01fa 0xa6c43040b1803e 0x180c038873d123e)) (q (w 0x1aca063c01d068a 0xd241b98445094a 0x161404987c9018e 0x1e4c3e5873b0582) (w 0x1f3c00e81bb003a 0x1f5c13a803d0a5a 0x1df400f87b70162 0x604d80010f26)))) (q (q (q (w 0xd4c00fccc50039 0x1e2c3bf87870163 0x1a7464940c78ef6 0x3f6458801d17fa) (w 0x3f40a4c54f0fc5 0x31e00080c7007a 0x35200dc1510035 0x9bc47c8bbd059e)) (q (w 0x14ac2df80a504e2 0x219410283570e56 0x1d5407c832b0d82 0x3f65f1842e81ab) (w 0x10ba0bcc70504e6 0xddc0bc41ab903e 0x153c231880501aa 0x31c00080bd1162))) (q (q (w 0x1c44d9403d807a 0x1b0447b8361018f 0xfd418c40d58fc6 0x194433e84410216) (w 0x7f44d980ff06ba 0x25641838c7e82f3 0x9bc21741cd9102 0x20740da85ff02f2)) (q (w 0x1c44328b83014a 0x129c00e81fd039a 0x3e409a84590ad2 0x1d543ea87e3191a) (w 0x118c2a78c930fda 0x4d605e803d0002 0x32344b883f108b1 0x409a81798582))))) (q (q (q (q (w 0x33c5f5403d807a 0x1a9404d803c826b 0x108449087fa807b 0x1b8412b80ef100e) (w 0x1f443c3803d08c6 0x1f0400088050fbe 0x118c49041cd8002 0x73407687fb03c3)) (q (w 0x43e087870fa2 0x2c43bf41cd807a 0x28020f1c77b0f16 0x3c3ff41e786a6) (w 0x1f8c0f380cf03c2 0x155442d41e78f8a 0x20742ff80b1003a 0x8160f181e7104a))) (q (q (w 0x3c05889210fb9 0x79c2318205019e 0xfd409e40b183c6 0x954220820582de) (w 0x331442d835906ba 0x10bc138826f003a 0x1cdc3dd85ff0c8a 0x85405085ea8413)) (q (w 0x1ec1648169014e 0x3c3df801d03fa 0x21944128019019e 0x1ee4104881d0be2) (w 0x78c0f380b10e6e 0x1f24111801e8163 0xf400080b10faa 0xddc46a401f839a)))) (q (q (q (w 0x7f43b588e88163 0x5a60e6801d18c6 0x1aac1e280b10241 0xcdc19d83570562) (w 0x7f407f86310c82 0x5a4067801d18c6 0x1e04396878505d6 0xf400f80ed039a)) (q (w 0x32dc2f7885a8163 0x118c40e85ff003a 0xf400f80ed039a 0x2c60588b270162) (w 0x1ac4090cc370039 0x9d447087c70036 0x33bc134416984da 0x5a421785ff0be2))) (q (q (w 0x2c43bd87890f7e 0xf400f80ed039a 0x2c2400d86b28163 0x9d446a855d0fae) (w 0x21dc11c867d04da 0x20c0dd80ff123e 0x1f543e7801d03fa 0x1cec3e587b70efa)) (q (w 0x7c07681cd0162 0x33c277401f807a 0xd240ae89cf00e2 0x114c3fd816d003a) (w 0x12143ef82c10c32 0x1cba058c4630f0e 0xd1430186ab010e 0x74662834906c2))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c3bf82c10b0a 0x6cc25e864282d3 0x9c4137819d0216 0x178c2ff842f10b6) (w 0x118c2df881d11f2 0x114c64641cd83fa 0x78e00f803d0002 0x30ec0fe819d10b5)) (q (w 0x10bc138826f003a 0x16fc40e85e30bfe 0x79e3aa87ed08c6 0x79c413816b10cd) (w 0x7c05881690fc6 0x5ae0f18001007a 0xec4028811d0df5 0x2564172826d04e6))) (q (q (w 0x6ec1db8071158e 0x65c3ee884f02ba 0xd240fe8cc512ce 0xb042c2816d003a) (w 0x5a407c81e302d6 0xf400084630162 0x57400e4051803e 0x1fec05f80b180e2)) (q (w 0x5a607684630f0e 0x23a40bf80cf0d19 0x743b588b303fa 0x1b020b5c0bf00e2) (w 0x2034382801b0242 0x6e136827504e6 0x10bc2ff85f119a5 0x3e43ff801b0243)))) (q (q (q (w 0x7f412b80a48037 0x2fc038801d0116 0x5a40b580f90036 0xf4000805101da) (w 0x21c39e401b803e 0xd8430183450d66 0x14600e8cc50692 0x3fc455866915ed)) (q (w 0x2fc1e380710212 0x7f40dd80510f92 0x113c22987cf003a 0x1f4416085850c32) (w 0x1cec3e5877d0faa 0x7c01e80010036 0x191459e87948037 0x2ff43cd881d01da))) (q (q (w 0x1e4c231875f196e 0x1e7401e87910eee 0x243a00fc0010036 0x22041a28795019e) (w 0x1e6c0ae8071017e 0x118c1608c8d08a6 0x64c3c9803d0ebe 0x7c000801b0eee)) (q (w 0x93c14c40018136 0x203457186e50037 0x98c1f081f703e6 0x20742f185ff0c8a) (w 0x743aa87ed0b7e 0x13442fa86de803f 0x277c465403d883e 0x146129824f030a))))) (q (q (q (q (w 0x2b8c303888b0769 0x77405085d300a2 0x14613a80d303b2 0x49c01e880d0dca) (w 0x3d40788705003e 0x22c423180e701d6 0x153c00e87550fda 0xbd415a89f8803f)) (q (w 0x6e431280a1027a 0x277c10984070816 0x4e44c98269052e 0x16ec44f827304ee) (w 0xf6092881d0bfe 0x844045c01b117d 0x2b8c13381f703e6 0xf84406827511ce))) (q (q (w 0x17fc322803d0e0a 0x4942dd881d113e 0x22c425383d7003e 0x153c00e87550fda) (w 0x1e2c3f1801d0106 0x7e000854f1162 0x1ca201ec2e90e69 0x1a12050c43d03be)) (q (w 0xfb405580ed8736 0x33d40924109887a 0x119c40e810901ce 0x20141398705083e) (w 0x181c4458b3c8213 0x2014084842f027b 0x2f400f80010a9e 0x18c448941099162)))) (q (q (q (w 0x288407f88cb0902 0x20341a981fd04ea 0x20c3f68755100a 0x2f400f801d0a9e) (w 0x7e0a488b10212 0x10d2084c3c10001 0x408484530732 0x21ea00fc01f0213)) (q (w 0x91c56488f1124e 0x114c00783bd05ba 0x13441b5875c8293 0x20b4c1110606) (w 0x31a00fc01f0296 0x7c35240c78692 0x1144061401f8212 0xc2c1bd86611776))) (q (q (w 0xdc1e3897107de 0xbf44b840379686 0x17fc04181e48187 0x39c13a842f003a) (w 0x2d0c1d183ef101a 0x1e2c0618037100a 0x153c000801f0f8a 0x22a446140378212)) (q (w 0x5e434b40c3881e 0x6541b482c506de 0xdc18180c3082a 0x4243528001003e) (w 0x30ec264401f8136 0x1c1403c80eb0a1a 0x166201bc54f101a 0x1f8c382899319ea)))))) (q (q (q (q (q (w 0xfcc05e854f1162 0x1ffc041891a80f3 0x116454e40c38f8a 0xe3400e4109803e) (w 0x1f8c3ff880d0297 0x2f42a78c930fda 0x1e420f8acb0212 0x81a03cc01f0002)) (q (w 0x203cc0790a9e 0x2a741574109871e 0x432c89a30212 0x1f8a084c01f08b2) (w 0xa142a7803718e2 0x1e400f80bd0212 0xfb425d876c806f 0x328c1f640bd8206))) (q (q (w 0x1a3c05e80ed0822 0x1e401b84590a9e 0x116454e8001003e 0x1db44d14037803e) (w 0x9cc09040798cb2 0x7aa076c78b01d6 0x20c0fe8467106e 0x1f143f188051876)) (q (w 0x7c2a78109803a 0xde35289c1006e 0x116434583830d09 0x48600f80010222) (w 0x444575838302c1 0x153c090416b8d16 0xf5201bc0370243 0xe6412488bb11ae)))) (q (q (q (w 0x183c193844082db 0xd3c0f980b70ca2 0x30ec0418073123e 0x5b44068275003a) (w 0x1e2c3f684630732 0x401b87c50fc6 0x81c084801f040e 0x31fc4dd4109803e)) (q (w 0x5e6088839902d6 0x42601b81090002 0x1e34142840d0ab5 0x42401b800102da) (w 0x616378801f0efe 0xfcc22085070ca1 0x225c44182d7019e 0x1dec1eb83990822))) (q (q (w 0x1dfc0008037030a 0x20c0fe80fe830b 0x11140cbc651003a 0x6143c381b986a6) (w 0x1e04396877b0efe 0x239463d89a2830b 0x7c4322844107e6 0x1cc442881d0692)) (q (w 0xa1400e8083181e 0xdc1cc801f02da 0x33bc14e41dd8002 0x7743df8b0d11c2) (w 0x23920eec185003e 0x2074174864514b2 0x74041812513f2 0xf14158888301ce))))) (q (q (q (q (w 0x41cc81dd019e 0x1d2c04741df806e 0x1efc37b801d0376 0x33c44180e703be) (w 0x614084801f03ba 0x1afa047c0370002 0x235c3b9865d02ce 0x33c4c98c0e83bb)) (q (w 0x7741f98acb1322 0x77e1cc841102da 0x33441f989b70f8d 0x740ef8c3905ae) (w 0x614084801f011e 0xdc00083990822 0x206c18b8906811f 0x42637d80eb003a))) (q (q (w 0x11f4067817f0b5d 0x6ec24a82bf1322 0x77400e8acb1036 0x1f740b687e50212) (w 0x7c1cc8411011e 0x23e0c280370002 0x28c2cc83f31325 0x1cc1a9808d0e02)) (q (w 0x7f456341098106 0x23843e081bb03c7 0x79608487bf161a 0x19740b2816705b9) (w 0x79e1cc841f0ee6 0x741cc841103ca 0x1f1a0f5c01f0002 0x22f46078c7704ea)))) (q (q (q (w 0x110432886470b86 0xfcc5658991019e 0xe6420881e503ba 0x400f81eb003a) (w 0x7ae0478185006e 0x21dc06780e71105 0x206c0dd81fd0bae 0x7ac3ee87df003a)) (q (w 0x7c0008185011e 0xdc0bc89c1006e 0x1c0c379408f8002 0xdc0b681df050a) (w 0x1ddc0dd87950002 0x2c5c3c8801f0f36 0x1ca0b6c08f0ebe 0xdc0b6887f0732))) (q (q (w 0x2c5c3c887950002 0x5e404d808f0ebe 0x319201bc001006e 0x32140a88705062e) (w 0x7461d80831832 0x1e455f880d04ea 0x22c422c8a9d081e 0x1b7a03cc54f0f16)) (q (w 0x42c40685f5097a 0x9c413a826f01ce 0x3fc48f88770cfa 0x20c0fe823916b2) (w 0x3b400e8c3b0e0a 0x1d543c58079100a 0x118c2a788b10fda 0x1a9400f80370002))))))) (q (q (q (q (q (q (w 0x35c23a80b280f3 0x15fc0518999051a 0x19741ed81e71272 0xe6416b89a30822) (w 0xdc00f808f8826 0x92a059c00100f2 0x86c2658475046e 0x77435f80a318fe)) (q (w 0x2d0c46b82d70cba 0x2cc076c3990822 0x403c8037003e 0xde04780ec803f) (w 0x7a03cc0c30f15 0x5e4090801f8136 0x2392000c001003e 0x2a1414f401f966e))) (q (q (w 0xc402d408f8252 0x172a043c3ff010e 0x17c444c88bd0a1e 0x2ce13a85ff0c02) (w 0x2cfc27a81d505a1 0x120c12882550522 0x1b8436d86c90dba 0x445340c384ae)) (q (w 0x39c1f7819281db 0x5b60008c7c8243 0x5b40c2c0f91955 0x107c16b41df8002) (w 0x3ac073880d0e0a 0x1fe466888f283d7 0x81e07385510732 0x8261e58cd10df5)))) (q (q (q (w 0x7aa108c4130a3d 0x40ef816d040e 0x36402d41df81da 0x1b02103c88303d7) (w 0x9b44b683af0c5e 0x24bc2bf8abb0a76 0x2d5210ac01d09a2 0x228c61d807908da)) (q (w 0x16fc49d85e3042a 0x1f140238bfd0b76 0x1e600e87d50fee 0x1d1a10ac0e31475) (w 0x8de10a84550dd6 0x20c099407980f2 0x1f14402823983fa 0x20143fb8353003a))) (q (q (w 0x13145c942478f8a 0x207436085ff06ee 0x1fdc0fe8bfd16da 0x1f8c00e87c5100a) (w 0x1b8c06a4249848e 0x1bc1c882c3100a 0x25c2031c43b00c6 0x745c481b3176e)) (q (w 0x149429e80cc81ab 0xe7406b88c70182 0x281c08386850436 0x1b041b88377035a) (w 0x1f8c00e81fd01aa 0x20143ea824900c6 0x54438240c180f2 0x2b1c01a86c104e6))))) (q (q (q (q (w 0x1ffc61d82e7186e 0x1f8c00e81fd0182 0x20143ea824900c6 0x3b4000880d00f2) (w 0xf52031c16d03be 0x2aec29d896d06f6 0x1e602384d1125e 0x1ef44518cb70f99)) (q (w 0x7403c80c18aa2 0x1e60768001046e 0x27c45c980c310b5 0x207447c85ff003a) (w 0x1ef2061c4a70b7e 0x30e061812519ea 0x406180c10039 0x77c0b6806300f2))) (q (q (w 0x21c42040c181da 0x15444f8801d198a 0x20ac0678392810f 0x281c038804b0cda) (w 0xdc405284c5035a 0x1b7435c825706ee 0x7f42a887db01aa 0x1312066c9f1003a)) (q (w 0xd435c8ac702a2 0x228c1738c370376 0x1f6c00e81fd019a 0x15444f887cd010e) (w 0x18c03c80ed0002 0x32fc06081df02da 0x25b201ac00100c6 0x8aa031c4d11576)))) (q (q (q (w 0x18e55d80630692 0x1154451819f05b9 0x4942dd889f00c6 0x743de83990106) (w 0x1bc0b282dc80c7 0x1e613f81110732 0x18c0b4808788aa 0x30c12387e280c7)) (q (w 0x20c43b40c1826e 0x30e00e8c3b03fa 0x36417481c50789 0x1bf420f81e711ca) (w 0x4942dd889f0272 0x115416e820f0732 0x304061855119ea 0x18e03189f10f7a))) (q (q (w 0x11540b38c7f0175 0x18c088806f00f2 0x40b68cfb0732 0xd601a81df01da) (w 0x2b2c158876911c9 0x7ac5858991078a 0x18e1cc805b040e 0x2afc225831f12e1)) (q (w 0x1f8c67a85468177 0x11c3ea85690176 0x80c00140c18666 0x239c5c982210402) (w 0x207444f85ff0b96 0xe54412829d0b76 0x2012001c0f904ea 0x9d400080c101fa)))))) (q (q (q (q (q (w 0x3b43c587d5006a 0x239c053814c8183 0x17fc2e5826915c6 0x9d42dd881d113e) (w 0x191c17140c381f2 0x1f543f180cd8602 0x1e2c13a866301ab 0xbe41c98172820f)) (q (w 0x232409cc343060e 0x494038803101aa 0x201400180cf0186 0x129c06087c5020e) (w 0x1f5407c87ed01da 0xd42b4878b04ea 0x31f407c8c328183 0x9d41918a7c81ab))) (q (q (w 0x2ec0a6cc33020f 0x2ee63e8333008e 0x27c4092881f1725 0x9d405d801d0106) (w 0xd406080d518fa 0x25c205dc00101da 0x31f40a687bd01c6 0x1c4018813882d3)) (q (w 0x33c06188c9024a 0x15443de87e70006 0x30cc2b484a713e2 0x2ec63e8169029a) (w 0x30401a800101aa 0x128c1fb403181da 0x2ec0d787e28177 0xa6c342849d12ba)))) (q (q (q (w 0x1c43e2869b06e6 0x1b044f8812517fa 0xa741d781fd0186 0x1f54491801d111e) (w 0x228c13a85690fda 0x154449087cc8183 0xaec05880ba81ab 0x2c63e6836f17ae)) (q (w 0x27c425f8c5d02a5 0x41c06a87bd0162 0x228c06085510f9a 0x5b40c282750ad2) (w 0x3b401880350002 0x106418484ce8063 0x1f6a058c7050d0a 0x81c2a888f316b2))) (q (q (w 0x1adc16b80d90162 0x39c1cc81d11106 0x3b42b4800101d6 0x2c601a816d0062) (w 0x8840cc81cb0115 0x17fc322826711ce 0xa742dd881d113e 0x1fb413a81230096)) (q (w 0x10c472404b8eaa 0xf145858acb0562 0x33c44189531322 0x10e1cc83330096) (w 0x132c1f985291559 0x1154342821f108e 0x1f14088807900de 0x10e1cc82750086))))) (q (q (q (q (w 0x83c16e813708a9 0x1f12025c89f04ce 0x4945a18cf5003e 0x10c3f1804b0b76) (w 0x33d4031401f84ea 0xe6402d806f0f7a 0x18042aa8ae28087 0x154402187db0096)) (q (w 0x5b4058801f04ea 0xc401a80ed0002 0x207432282e2803f 0xd618086008063) (w 0x28c5dd83b30871 0xe6400688751126 0x400f8cc28087 0x141431f40018136))) (q (q (w 0x74583891e803f 0xa8c2af826d0366 0x2ca416f838103e2 0x31e4343404b90fa) (w 0x16e3f287c70d86 0x1b3c03b8091028d 0x170c2d188e70d56 0x9d421840638c12)) (q (w 0x244441c877f0a66 0x18c473877a80df 0x16c03786510c12 0xb7c1c088ff03e2) (w 0x124c025801f0692 0x1504317404b8002 0x18e268887d0b4a 0x7c037c3c90c5d)))) (q (q (q (w 0x7b2025c04b0002 0x55c5838a710362 0x18a45ae8c09003a 0xc9419481f10342) (w 0xab447f8c5909ba 0x457e817f159a 0x26b4477820a80f3 0x5ec2a5408b8072)) (q (w 0x23fc0d082410416 0x2a7c03c808b0702 0x12c22c8afd0926 0x2bb411e40798002) (w 0x1bc24980390942 0xa144c285b28123 0x20c23840a38cea 0x9d42f940b18f8e))) (q (q (w 0x2ee3be87b70f9e 0x1dfc40d82751195 0x39c05880bb066a 0x14a411d80a3023a) (w 0x8cc00e8241176a 0x128411e81f1097a 0xe44d6863f16ae 0x11dc1588afd02fe)) (q (w 0x24454f88cf0926 0x4025845900f2 0x12e000807900de 0x1422982cb0679) (w 0xb643198230800b 0x26b462c808b034e 0x1e6249886f0072 0x2a5c2d282df1799)))))))) (q (q (q (q (q (q (w 0x23ea03cc53500f2 0x47c3008675050a 0x159c1268235098e 0x72045c5390466) (w 0x22c2ce8a710146 0x7c45ab83fd02ae 0xab431f84bd135a 0x124c03c80051466)) (q (w 0x28e28d824a8117 0x403c808b00b5 0x1dec08687848117 0x7c447386ab0efa) (w 0xabc32888ff0c12 0x1c8c284805b1072 0x1e40458349152e 0x16e000804b000a))) (q (q (w 0xe425085bd0479 0x1bc02d80010096 0x3fa025c00100b6 0x12a202dc5e702b2) (w 0x1d3a037c26d151a 0x66428a8c5107ea 0x1bc14a829704ce 0x207444f85ff132e)) (q (w 0x2ff40e484d90b76 0x1b84428834b069e 0x12143e087871896 0x145416440798446) (w 0xbac2dd8287113e 0x1e1c3fd885117fa 0x19ac04e408b8f82 0x29642bc40bb8b8e)))) (q (q (q (w 0x22c40e84d70c8a 0x20c24282af024a 0x2dc2060c22306a6 0x1bdc54582d3147a) (w 0x1dec2448acd12c2 0x12641a482230182 0x741e485610936 0x2ec08540c18002)) (q (w 0x17fc0da8253049e 0x207443b80a511f2 0x21941a681fd0b7e 0x1f2429987df0962) (w 0x1dfc39f87d90f72 0x7406080bb9036 0x402584630aae 0x88c03c808a8183))) (q (q (w 0x74c005844080f3 0x2074445882501a2 0x17fc303807b00fe 0x1cdc3c486d5014a) (w 0x7f442d87bb0ef6 0x99a005c35306ba 0x227c1e180d595d2 0x135c2dd847d00de)) (q (w 0x22c5fe886904ba 0x1f043c382af00f2 0x45768463090a 0x6d4102406f8446) (w 0x270a03ccac7130a 0x16440db838707ea 0x94c127807904e2 0x1cdc3c486d50016))))) (q (q (q (q (w 0xd740fe87bb0ef6 0x88c037835306b2 0x118c2ab801d0176 0xf3c1e480c10096) (w 0x21444d9406f8002 0x19bc04e4079890a 0x1cdc36a81d9033a 0x16c631808300f6)) (q (w 0x23d422e822703aa 0x7f4019885b1726 0x3264566831100f2 0x18242f385c311f2) (w 0x1e641c86510c96 0x7f45c184d7143d 0x206c56684ed136a 0x1ee43e485330fbe))) (q (q (w 0x118c00e80790efe 0x1be000804b00de 0x1e1c13a8cf50b91 0x10ba045c353100e) (w 0x1f1c41182750166 0x22c04ec7c10ef6 0x9d407e408b8446 0x1ee43e487e50fbe)) (q (w 0x65c22140bb8efe 0x1df43c6878707f2 0x116a060c7810e5a 0x1f4440380ed99ea) (w 0x7434e8bfc81fb 0xb6c0ec8080820f 0xb3c196408181ea 0x7f407484f71442)))) (q (q (q (w 0x23344458443003a 0x9d421785ff0c0e 0x41c39d87cb0fae 0x1eda060c0c101fa) (w 0x2ec04580c1013a 0x1dea037c04b00de 0x13a43fd408b912a 0x11c00e8acd196e)) (q (w 0x2b7204ec7c108c6 0x9b426f800b0902 0x15640de84bd003a 0x22c04e8535008e) (w 0x7343ee400b8446 0x1f243ef8bfd196e 0x1dfc39f87d90f72 0x2c03c409d88c6))) (q (q (w 0x118c2ab801d013a 0x7442887528017 0xd42174079900e 0x1e41a987c704ea) (w 0x7204ec2230116 0x10dc14181c30276 0x170c481842f00fa 0x19140be86090bce)) (q (w 0x110c30b85d90ca2 0x1dec3c383f90b9a 0x118c00085570f1a 0x3e406789ce80fb) (w 0x78407688008183 0x1c2a007c0c1001e 0x3c3e340c198ba 0x3e03e80790182)))))) (q (q (q (w 0x10bc303888b1071 0x1df43eb87d104ea 0x2c05d809d001e 0x2e000804b00de) (w 0x24ec3cf85110255 0x58c36e400f91a2 0x6dc335800f0b76 0x1d145bb83f50262)) (q (w 0x13ac2a98c690fce 0x3e1a5834f01f2 0x31a41758cf51369 0x24dc456800f01f2) (w 0x3e22b856900ae 0x22b2025c5530ff1 0x12c13a85c919ea 0x3fa007c00f126e))) (q (q (w 0x134c328850103e2 0x746318acd05c6 0x15e1a4872d0f02 0x23b40e988211091) (w 0x11bc15b88bd0bfe 0x32642c985bb103a 0xf14012811280df 0xe1408e895312a2)) (q (w 0x2b3453580cb00d6 0x3cc03780cf09f6 0x3740a080e701ee 0x5d4175801d18c6) (w 0x1aac02b857d0f0a 0x1cb43c0834906aa 0x1e341fc877b0f06 0x15e00883c9008e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,170160127251583925510346532044369136181270),(2,1121528814138876018),(3,9298280541957041127538),(4,1080944732324888602),(5,69823731205987829545173023),(7,40047658867033551606748684966449905695),(8,9335174030110030938226),(9,1053922586415644778),(10,170157800778035604002375252347094693044241),(11,139104395567134),(13,3925101312742167678799194081404364583195639833),(14,46),(15,1121528814138876112),(16,2292172283452076112097323186913311),(17,594274090379151394851773358220),(19,114363102060679),(20,16711803015),(21,8671005656366835449920),(22,14094229639),(23,12987588814957059768352),(24,1292601819042373664),(25,34155991763773754454695968),(26,794795288359371641648386105375),(27,74962034932788728581177458),(28,1121528813870252205),(29,62871522038245865408266374),(30,66193632914315987451994170),(32,76171182081769100989030417),(33,76171219024834238442725490),(35,121510666289266),(36,1414163272303001611),(37,138553901154419),(40,6277727068405099112476466201133901462504067078772358119538698),(43,186345937173345075018580980892955610226381216895205407),(45,1072086299564922611997035716622),(46,1002817873374779577945752330262),(47,936862535705043083),(48,8264843959343528419342),(49,9335174030111172001937),(50,6494033124651959435403),(54,1139523417747366029),(57,542281209391555010140188172302),(64,8296213653474466247241273599811609),(67,1053968771340427378),(69,1080977166776803386),(70,131956093378672),(71,123709823770657),(72,1139547611097522321),(73,74962293187205760447799410),(74,53198934889708114599313542),(75,116562327077014),(77,33),(79,8597119583838905966732),(80,71032509456153477731557530),(81,9039927014399304450162),(82,19647110820264355939172366),(85,8671010166564472438919),(86,126457662824562),(88,5111746641952664290843858326257695),(89,6510963002542203947807878729392159),(91,8782565638935674197615564604915744),(92,1058466318552809536),(94,990912327967809675),(95,127008694198414),(97,47688589932264868859384327928994324503),(98,1277985),(99,7711383090885768241178),(100,73751411801025943633633427),(102,309519467786282296511312429087),(106,94907465989247520872030234),(109,626470506182411861086416937019),(111,139104932814962),(112,42041379143970381433741812689201791002),(113,132506923425997),(114,11142342353119804121105),(116,1022662088029581465168818470943),(119,37782510941170765541081120),(125,623994323982499126950670753824),(127,8782530966035846037480816169443342),(132,39881282241232644088785909360850370591),(133,61146921975065661993044060364001869858),(135,41875550031800872488483635652976656398),(136,14698537099),(138,554653963754907267075149004940),(139,1841990940500246534),(140,136905372786864),(144,990902972991135771),(150,170160293080527696185980710040078572052506),(151,5111761478491317442441850055294990),(152,1787984033285242952),(153,34155954793723862473629710),(154,101167015452695),(158,1445717609303105568),(159,132506654916777),(161,1139547611097038878),(162,8634071641874446803142),(164,129208120205426),(165,309519165923802827066224107552),(167,8523413689378851078278),(173,708167596528753335715554918431),(174,2312459644815663473041492838440974),(175,827016490425324027076103684110),(176,91819019944070),(178,98416089710726),(179,124804368777350),(181,127008761405647),(183,14905419600110310195234),(184,92918531571846),(185,9298240006262598221958),(186,1085466478122246202),(188,127008291545202),(190,194621209362531),(196,1121526615115620416),(198,126455112851590),(200,1360215739990261774),(201,119851062648859),(202,8670960626971927199878),(205,9298280541963685781725),(206,50180425894265383641185104880162127906),(209,127001244287006),(210,7342241034486023798816),(212,1121513419297931378),(213,1292595219824869408),(219,1837523629186318408),(220,279804675603010478263194877983),(222,1139547609687883890),(223,15032860705),(224,37782510941170765541015584),(227,11544125578),(231,57491484122092335728539755907505143818),(233,1751918947952836614),(236,15089589791725851959306),(237,1058470170803470504),(238,41875712484228992996991608041315025010),(241,279794096136939706915794190362),(242,2676407964510988976093374654383867224140283935),(243,9335106464016898244722),(250,36272091640008665385730100),(260,9335038905074483724316),(264,1139532216457232412),(266,139104396075215),(268,12148170866),(269,12013690994),(270,98968060182643),(271,1058466322848104562),(273,8855419053355559501905),(276,1139547608681250930),(278,42041298039091981039655947453574930446),(279,1053962164874338334),(284,34155954793723863614480415),(286,9187564043223227007144),(287,986403230916870298),(289,15435980864),(290,1085497266796888209),(300,1139543211641249949),(301,1121516166399230042),(304,4169432588351288246304),(318,14942272545964605792262),(319,124259511984242),(322,16912711741),(329,136904030511261),(336,9187537015030137725082),(338,423402998674928286149736914961),(339,127558852821063),(345,9187564045424129581225),(350,27505276271257128777539606),(355,15571148935),(356,94904624852840169098043423),(362,1121523314701451409),(363,120960977158258),(364,15503794342),(365,15089702383366206349318),(366,124259512238194),(369,1585335794821455904),(375,128647155802155),(376,7343049349592778218679346689310730),(377,255045873156951779398740230154),(378,12175328519691929477130),(384,1032479775902164654429017956383),(390,127008425763018),(394,8523382166934332252302),(397,18943669410322057190275958781101072418),(403,14942425704640249831496),(406,15053106169082507141192),(407,1040448076048302222),(410,4612208495364301086752),(412,9335174029561348718773),(413,12322780866295170981919),(414,129208120082546),(415,1945608370707243039),(424,2292177231887023076820097089806350),(438,415996215951816120403678511153),(442,6775072593529606585026371066912782),(443,15100780689),(444,41377170856138891892142692139224391712),(446,9335174030107010637969),(453,76171514199765411257778348),(454,2535581007247792759326507889188896),(459,117112149532786),(460,14698569842),(462,14161174642),(463,120410684416114),(466,127558852821199),(467,14942074387581001416719),(468,32156604310669429878189600942421055399524454105113),(469,67705158993091014865190938),(471,19647258389713345988214801),(474,123323420671525002857275424),(476,247603725516224686323537100806),(477,1072086299564918101250582765585),(488,1121528813467205789),(489,148570637919755583192276615182),(492,136905574113449),(493,130306826453197),(494,136904969937099),(497,1445740694684819470),(499,1121523315976560841),(501,990912328102027411),(512,8523377660582100615283),(513,124258908258418),(520,15503868039),(523,626472924366164547869290889416),(529,648580475258544186),(530,70727473587163584075661338),(531,136904298963101),(535,1441214007528095776),(537,1058456975187476648),(542,1058466873409249419),(543,542281209981927381692559122446),(547,708169410360348741612343779360),(548,131951529902192),(552,1062974317032202355),(553,129208120270962),(554,15705358563),(555,15436898419),(556,15705333875),(557,309514329630138465305336471566),(559,119857236893723),(562,1139543210769096880),(563,1855545175393820704),(572,1139543210299138205),(573,1139539913509396685),(575,117269973917192983598030929),(578,1080983764852793371),(582,5050916748228279694518374927654944),(583,1058459725644046351),(584,11142342363015744405542),(592,1085494517749325969),(597,41875550224929795667250472380984057888),(599,279807093454649707523289243680),(601,1139543211507310793),(603,1139543212648005808),(614,106390084321065885076029457),(618,76473450484243144698560669),(621,136903493304434),(623,34156139369243294849949728),(624,9187564032779745624237),(626,9335174025161289031864),(627,9298244509318241452204),(628,9335174026811630264434),(633,16617195807533303664053200469329403910),(635,12322785372643577421855),(642,136905372836075),(645,76473745654662473360932978),(652,4594123668698086373045265703370791723213258777),(654,10134569024),(657,134155586650226),(658,134154512908402),(659,1139547609016713330),(663,15168348274),(664,1441255792191217696),(665,1008926169741123611),(666,139104933027954),(667,136905641074802),(671,41875225666746941717083905890684502047),(673,309520072249192106574746091552),(674,1080984316354281584),(676,1080987069696835665),(678,91282754871937933362118670),(684,9335174027361251868786),(685,37783396411922745173442592),(687,129206643695786),(699,29319808793399880902377501),(702,1121528814071357554),(706,127007485747314),(708,1135030266030170142),(712,15089887040847405711394),(714,3514655),(715,3547451),(716,10551803340134145040398),(723,264946674421302465400494309390),(725,1040451924338589843),(728,4746638510283860993235333023129632),(734,1121528813870030962),(737,3547423),(740,2535585955985303143781221217329166),(741,94905288935630121780789279),(743,1139547609687761010),(744,1139547609620979900),(747,14508844018487257410486286),(750,1139543212648317100),(751,19647258394225192691089440),(753,3481903),(756,34458075442046894512341010),(760,3383611),(764,37782916774041237999403034),(769,114363102445707),(772,3547457),(782,224308426063974),(784,76473745650166570851860680),(790,3481935),(791,132505379938449),(796,1139547610761887858),(799,1121528814205984976),(804,1121531013564825808),(807,1139547610090717298),(810,80273610948638),(813,126458535723155),(814,1053963273782313099),(816,1085496717980950733),(822,1035908187906162790),(824,136343804387358),(828,1080944184179867760),(832,109412398870107956040917039),(836,9335137985368885264541),(838,8855477600705102135410),(839,15503999111),(841,1067469673812541582),(845,128656753188978),(848,4169450606599229530144),(849,11585609240453465915439),(852,563003284097728541),(866,136903292002418),(873,3579082699059637731342),(886,11806208973589243494429),(899,1080943082922696719),(901,309514329630138468605683433504),(916,986399382491603098),(919,80273610948666),(921,80273610948672),(924,927821796849270862),(926,981864992377716826),(928,1008886590141939808),(936,1585390220311003166),(937,309519467786282299260091490318),(941,1135006073687965820),(945,14020088505352482938909),(947,37782916774043986778521632),(953,990912325082046578),(1001,10552519480644684996622),(1013,76473745587108476802629746),(1025,4868332964277222529890815106695200),(1028,594273483849566670856806195226),(1029,10588913037351588585514),(1031,13429788191944845393964),(1035,51683349887643250088689678),(1037,1008919572671488015),(1038,3383583),(1040,114859759342597481028821024),(1041,9298140911124588765262),(1042,10551947470165694996502),(1044,94017909022854),(1045,1058459725644046478),(1046,1139544861982810317),(1048,139104932831451),(1051,3383599),(1053,1035947767907999771),(1054,114363102224523),(1057,1080943081916342302),(1062,34156139382775536758947882),(1065,7822351843439678726283),(1066,5111736740242307566282292647551008),(1067,1139547610090455154),(1068,134155586986098),(1069,11806425149669892284448),(1070,2482463),(1071,1139531664151781490),(1074,10551947470165694996494),(1077,11142315338119512449038),(1078,1139547610761625714),(1081,1062978718233239690),(1083,14508844018487257410519054),(1086,1139543212648366288),(1087,1080977166776803392),(1089,120406859235442),(1090,19647258394216945615552526),(1093,3514721),(1095,37781330205425513064038426),(1096,29319845686888028321480733),(1097,1058466319492538482),(1099,707150362641645626),(1100,3383643),(1102,2842939),(1103,3416379),(1104,136904365744242),(1106,1134987379708313724),(1110,126457662562382),(1117,139103053766856),(1118,3416445),(1122,15167807602),(1125,19647258394225192422604814),(1126,3383631),(1127,1121528813870358728),(1128,3416411),(1129,9298280537558256320614),(1130,119857236664347),(1131,8634067138824910782578),(1134,936862535235272838),(1136,927827290380279867),(1137,1035913683047817277),(1138,120960977551474),(1139,11806479192865622065184),(1145,126454307012635),(1152,71635385522569407101362208),(1153,3383659),(1154,1040445877024596103),(1155,94905289007684416478355482),(1156,11806208971939372072977),(1157,9335174030110097776754),(1158,129208119345182),(1162,1139547607271358569),(1164,12987503185538090393632),(1165,11142315338119445266446),(1167,19647258394225192691040270),(1170,132505379938511),(1171,129207784136843),(1174,1139543212648317098),(1176,1139531116342493384),(1177,34156139369243293977493518),(1179,15435980858),(1185,1058466323049865370),(1186,309519165923789312967666040849),(1188,1121528812594897041),(1189,14020088508102268911676),(1191,1053968771340189810),(1193,1035943376841785478),(1194,136903090856075),(1195,136905372786895),(1205,120410617782426),(1207,16980254908),(1208,1843404),(1209,103915929870492),(1218,3579082717203525926944),(1220,1139539913039519898),(1232,1292566082363932698),(1233,8634067138824709456076),(1237,13356005721448725102666),(1238,1121528813870252208),(1239,1085495067773632685),(1241,3579028655864109285390),(1243,37783396411922745173434400),(1245,127007687565462),(1247,936862535235461264),(1248,1835041),(1249,3579082731498653351962),(1251,1139539913509298381),(1260,1139543212648317117),(1261,9298244509318241714379),(1268,14161641672),(1285,136904701657257),(1293,1058466873409683661),(1296,309519165813032273038830600224),(1303,1058460275534569670),(1306,120960977551507),(1309,139104396075212),(1326,9298240006267967611082),(1328,12322861933837510909966),(1330,120960977551387),(1334,116010826219686),(1338,127558852591785),(1340,11585037196439035723823),(1344,14020088509751939129436),(1348,139102986313901),(1351,1135026959375114270),(1353,16644833485),(1359,136904701657289),(1368,1022604971449958754996294475818),(1375,132506252443808),(1377,8265082710607321956496),(1379,19647258443765338347929626),(1381,121510733349021),(1382,2040012),(1391,1139539913106604205),(1392,1085496718383489169),(1393,11806479192865622130720),(1397,127008761307302),(1398,139104932921525),(1404,15771574302),(1405,96718677547955175890878481),(1406,1121528813870399654),(1408,1121528814205796553),(1410,11585483105583132950578),(1411,113259361722383),(1413,10470252679),(1414,113260167282715),(1415,131951865233435),(1418,12322934001327489499150),(1419,113253993013263),(1422,98967590600734),(1424,226505905635360),(1428,1139543212648366256),(1432,127008760971369),(1434,1085496716369961130),(1436,932325396946477086),(1437,12987016787981905813536),(1438,1585329197751590944),(1440,1085466478122246174),(1442,235851754471456),(1443,9298086833846011830353),(1452,15101304989),(1458,136904432885932),(1464,927840490828922958),(1473,225322920576877649162462814222),(1474,1035926881885814886),(1481,11806425149670160719904),(1486,86441553675605619815735313),(1491,1585329197751541792),(1499,1139539912234213546),(1508,1121528814205984849),(1509,37782510941167466200686609),(1519,129207784661199),(1534,86441553765684210439553055),(1537,8892312527214696603738),(1540,1121528813870096557),(1542,1121528812259319953),(1543,10551893420373096783894),(1545,1085466478256726161),(1548,23878683284360327426474001),(1549,279807093454708262015361998880),(1550,11142761224169368928294),(1552,8265136755452319170704),(1560,1059696320886729280101571313679),(1563,264946673867810079443064709137),(1564,8080601732130087682126),(1571,8855491110951476633678),(1572,16644882462),(1573,1080962878159519856),(1578,9298212975316300472413),(1580,9335174030110903369933),(1585,113253590360079),(1587,1080992560945946667),(1588,128658296430698),(1591,981883686357368922),(1593,9298086840441269624910),(1594,9298239962829606887517),(1595,940910601039015841510602686524),(1596,1135026961186545691),(1597,1085481873164558512),(1607,1135035757279698987),(1608,1085493967993495686),(1610,131956831314032),(1614,11806713413031996907552),(1618,12322888955985366671374),(1626,8634116679520659046607),(1627,2312459644815663563120083462258719),(1634,36574175444396339576037408),(1647,12765561280206010277919),(1648,27808651527885493341773846),(1649,264946673646399610962649014286),(1652,34458075464564892649193495),(1658,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3fc09282b709e5 0x1cb43c08c6309ee 0x208400e85c30ef6 0x191c30488cd117a) (w 0x15c22186510c8a 0x443c683f90f06 0x1b1410c8a6c80af 0xacc570875b0aca)) (q (w 0x25240038c91159a 0x2ff4235880a800f 0x200400e8c8f0162 0x2d1a037c7f90f8e) (w 0x1e1e48349000e 0x1bc00e80831366 0x1be00887c701f2 0x15c03782750199))) (q (q (w 0x3e000800b001e 0x1f3202bc01b0dad 0x3c005806f8aa6 0x1f6282850080f3) (w 0x221446582190269 0x96c03e81f11806 0xd241aa86b31292 0x329204ec01d0106)) (q (w 0x20c02d88cb0c62 0x1f431786b28163 0x27405881f103f6 0x1edc3e587cd0792) (w 0x1df400887d704ea 0x1cec02b409d803a 0xb6c1da40578f96 0x20dc092891b0306)))) (q (q (q (w 0x15c57185ff103a 0x7dc0f980b70ca2 0x7404181bb123e 0x1edc3e5873b0f9a) (w 0x1df400887d704ea 0x2c03c809d0f9e 0x3252007c00f0002 0x745fe881d08ce)) (q (w 0x3c00588ad126e 0x4ca02bc00b00de 0x1e1c3bd8c6303fa 0x1be3c1808b003a) (w 0x201c03cc4e91599 0x20c40e875308ce 0xd4473408b97fa 0x7f403c87c704ea))) (q (q (w 0x11c00e808b0f82 0x3c005800100de 0x32dc3f8403580ae 0x18b42a6815f08de) (w 0x2ff404185bf0bc6 0x172a045c06f003a 0x165c571882519d2 0x80c10086090b86)) (q (w 0x311c4a587670d3e 0x1eec3e3882304ea 0x137a04ec7bf0f82 0x9b412e801d122a) (w 0x15640de87eb097a 0x11c04587c1013a 0xd403784551142 0x15c00780010016))))) (q (q (q (q (w 0x1f4411c801c806b 0xd43e682230f6e 0x1f6a007c00b001e 0x18bc03e40358aa6) (w 0x9d447383ab03e2 0x17fc1e480110fca 0xd400e8447103a 0x1ee4005877f0002)) (q (w 0x7202bc00f0a66 0x1f9400180c3088e 0x1f7c2a9804700f2 0x1dfc00084a700ae) (w 0x1ee43ec800b0fb6 0xaf2001c00f0f92 0x7422381bb0186 0x1dfc00887e504ea))) (q (q (w 0x1f743e487b90fb2 0x7f467140578002 0x15c3ef801d1036 0x1f2400187dd006a) (w 0xe005800f0efe 0xfcc56f813f0865 0x13dc22182e90562 0x3fc318865114c2)) (q (w 0x2bb40f886ab0692 0x1e04594806310fa 0x2e00e84930e5a 0x2b32007c3cf119d) (w 0x3c1f7805785fa 0x1bc416388968117 0x20743228441081a 0xf5c04580e7024a)))) (q (q (q (w 0x2c3c680010926 0x1dec00e8c630002 0x22ec1df822c8017 0x276a04eca9f0562) (w 0xefc03983e90692 0x11dc04e800f0926 0x318c058c49308b2 0x2c000877b003a)) (q (w 0x242c1ec823c816f 0x111205dc5bd0a6a 0x3fc355865106aa 0x1cb43c081f102ea) (w 0x3044d784e68183 0x318c05d819b11ae 0x2c05b85bd003a 0x2e3bd80010926))) (q (q (w 0x1dec39687810371 0x2e001800b0f0e 0x116404ec09d08ed 0xcfc1a4801e816f) (w 0x7404181250b86 0x2c2060c08b01ce 0xc060801d0106 0x299407040b18002)) (q (w 0x7445d8c59063a 0x30e2060c3cf159a 0x30e249808b058e 0x177c065c1f10231) (w 0x5fc00e81bb019b 0x30c22c87bf15fa 0x1f1c13a848d18e6 0x400180b10182)))))) (q (q (q (q (q (w 0x2a2410640b18016 0x158426b882c8183 0x1b419840c3959a 0x2b3445d84d705fa) (w 0x2bb41a48549079e 0xf3c4c482ae81bb 0xe3c2e1812501ce 0x20c06e8073067e)) (q (w 0x30c0008003003a 0x27a06ec0010006 0x19e405e806702aa 0x23445d868f0182) (w 0x282c1a4854906a6 0x126445d862108b2 0x25440440678002 0x2c3c0aa8053009a))) (q (q (w 0x19e417f80bd07de 0x1a3c060803318ce 0x22ec3108a0b003a 0x1cc001839b0002) (w 0x20c240849900ce 0x37422c8003003a 0x1b4a026c0010162 0x5540114067961e)) (q (w 0x1b4271857f0516 0x15241a98c4b0c42 0xefc23b40238692 0x22ec011807300db) (w 0x282c0268aed079e 0x7404180dd08b2 0x8e05880010006 0x1361f98acb025d)))) (q (q (q (w 0x2565878c75021d 0x16ec44f856501a9 0x28422480e7024a 0x129c0268095017a) (w 0x118c46982750932 0xfba026c47319ea 0x5cc184892714ba 0x136046804d0d1e)) (q (w 0x13d43f7805b0cf9 0x27e04181fd1442 0x12040268353003a 0xa4c21e404d8002) (w 0x19e400e8083012a 0x129c1a9808d811a 0x129c0464095858e 0xcfa046c001058e))) (q (q (w 0x7f404f845d00b6 0x254046801d0106 0x2c40058001009a 0x19a026c0030046) (w 0x1b4a033c3f31596 0x1512046cb0f18ea 0x34402840958d1e 0x23405e809480a3)) (q (w 0x424c845900ce 0x8c026801d0106 0x27a033c0030162 0x120400e806706a6) (w 0x1462033c0230016 0x7dc0f98c0f103a 0x9d401f891f00a2 0x319c40380950dc2))))) (q (q (q (q (w 0x1164231874d0fd2 0xa9c27b40518106 0x27c22e805b0c62 0x20c028835303fa) (w 0x1340338459003a 0x2c400580030046 0x135c2728a748047 0x2b7c2288b7116ca)) (q (w 0x136576830907de 0x76a028c0571469 0x1ce4184804d1416 0x30c1638aed00a2) (w 0x1434582404d9062 0xfcc56580578ade 0x39c0508b0c80cf 0xcb41ae8032811b))) (q (q (w 0x84c08b856f003a 0x99c02280190a1a 0x23409282690246 0x1eec240849900ce) (w 0x17fc2f8881d0e6e 0x9d42178601117a 0x19a00cc04d0f8e 0x11602687c7079e)) (q (w 0x5cc21e8c7300ad 0x64163804500a2 0x17fc30085f1117a 0x1343e38275085e) (w 0x138c5b840198f82 0x29e2022c3390afe 0x17fc2f88ab10a26 0x1884022826d085e)))) (q (q (q (w 0x116450587c11176 0x7454f87bf0376 0x52c3e3404588b2 0x1eec00c87bf008a) (w 0x405880230f82 0x1ca00cc00b0006 0x2b3404183db1792 0x72011c399003a)) (q (w 0x5241cc829303ca 0x33d421f40458002 0x8c022865d0a8a 0x40a483990822) (w 0x76c17e833c808b 0x1362298a0b1142 0xc00580190089 0xb5c2088c38808b))) (q (q (w 0x12341f98c730732 0x261202bc0bb0f8e 0x19e1f9841f11c2 0x12f4576848109bd) (w 0x6f431c8b7104da 0x740fe80670b9e 0xbc2033c53507b2 0x188c112817d0092)) (q (w 0xc9c09881f50cae 0x15b45d38409080a 0x240c45e888b18ee 0x17fc30086070be2) (w 0x1f1c13a8c47085e 0x1eec02b87c100ce 0x6402680450f7e 0x42ab84630016))))))) (q (q (q (q (q (q (w 0x12da005c00307ae 0x276449685dd03ae 0x11647986d28033 0x1261f9841f0aa6) (w 0x9b447185d10d11 0x3640c3824a809b 0x8745c2866d04ba 0x15e23c837d017a)) (q (w 0x15c37e88f307a5 0x20c0268c190d72 0x6463481bb0aa6 0x1241e7801d08ae) (w 0x7404189370cb6 0x103437e40498002 0x26840924045808a 0xfbc1908244809b))) (q (q (w 0x13407382af1596 0x306448f86b903e2 0x1fe40dd8275008a 0xabc330855318d2) (w 0x20c22b83cf0792 0x12449b8001003a 0xbd2024c0030016 0x189c59d80f50626)) (q (w 0x1944092886b162a 0x207441b88cd01d2 0x20c0fe846700b6 0x32543f38745003a) (w 0x12403783d70aa6 0x2c45680030016 0xe644b58acc8093 0x268c190864880af)))) (q (q (q (w 0x191422083f311ca 0x15c0738125103a 0x5d403e845510b2 0x1e1c1a483550d56) (w 0xe64362843f00e6 0x327400340678106 0x323a003c34900fa 0x83c133826b04ea)) (q (w 0x37c00384550806 0xba419d40078732 0xf1420e82b111ca 0x40c224806f959a) (w 0x18b42ff80070212 0x16ec2df881d113e 0x1cc02b80e7024a 0x19c0418399087e))) (q (q (w 0x2c044808502800f 0x19e1f98acb093e 0x2c00080070039 0x1efa003c0030092) (w 0xa5c0dd81f100fa 0x207444f85ff04d2 0x253a041c77b0b76 0x239404c82fd1826)) (q (w 0x2c2c012841d00d6 0x1c44a983c5012e 0x20c0918125019e 0x39c1d786b10c5e) (w 0x743e3827500ae 0x1b141e4877b01be 0x22f463b40258732 0x49c39c85bb1126))))) (q (q (q (q (w 0xb5c06780d907e6 0x20e0738b0d1106 0x1f0404181ab0249 0x20e3bd87c704ea) (w 0x1ce41c688930f7d 0x2c3444180d9003a 0x2b43bd87bb01ce 0x28a046c0df0f8e)) (q (w 0xb74292802d0ac6 0x99c067820f12a6 0x17fc2ca85f10246 0x23400e8b931862) (w 0x37c3e382750106 0xe6405680250f82 0x124003877b0002 0x5c2003c0030016))) (q (q (w 0x107c26a8051087a 0xb1c0f886b500c2 0x64594806309a2 0x7440d80b70926) (w 0x2e00084930f72 0x2cd427c8b650715 0xc244938451003e 0xb1c028874100b2)) (q (w 0x6600784930116 0x1f740dd80cb123d 0x9d400e881b0032 0x4001800b0fca) (w 0x1d02005c0070efe 0x1bec108839b087a 0x6607380eb0412 0x2b343378311101d)))) (q (q (q (w 0x93c12985910216 0x6443b80a5036a 0x118c39f8557058e 0x7f402d867d0ad2) (w 0x30c253801d0fb2 0x3c406983b88033 0x93c129827101ea 0x200c48f88770bae)) (q (w 0x1b6400c87dd0376 0x1cfc00e881b03fa 0x1f7200cc7df0fb2 0x21ac07386fb0542) (w 0x206c0fe81250b32 0x17fc40e8837003a 0x643f28275085e 0xc000800b0fbe))) (q (q (w 0x1c01a80070efe 0x7c403e87dc8017 0x17fc13488e70376 0x16ec40e862f113e) (w 0x15c07381250756 0x1f9413a881b0792 0xc005801d01be 0x66003877f0002)) (q (w 0x206c02b83e31725 0x37c3f28275003a 0x2c00c87df0efe 0xe0018001000e) (w 0x53a003c47b1599 0xf24197400b82ce 0x4442d5800a8033 0x1e342668786803f)))))) (q (q (q (q (q (w 0x2512012c77d0d56 0xb63be86ab03fe 0x1d8a024c3cf0031 0x2afa02cc4bf081a) (w 0x37c023406196b2 0x109c047406380f2 0x271c51d407d818a 0x17dc44582e28107)) (q (w 0x23e0388048811b 0x2563bb80030e1d 0x25204bc1c70971 0xfe42464099837e) (w 0x2861558416813f 0x2b3415482f71261 0x222c48c8638814b 0x2e4c2578607097a))) (q (q (w 0xfcc25e8c1a8163 0x2c413681bd10da 0x1c4438c87210e2a 0x4606f80108163) (w 0x2de0b3816115f9 0x282059c0b311cd 0xe5c0d440a1855a 0x3060008c488177)) (q (w 0x32e0008af90e49 0x210c48286030015 0xb043908cc50692 0x2374013868c8017) (w 0x25c459c8363137e 0x1a6c0058719017e 0x2e392854f0582 0x36c3938a8f136d)))) (q (q (q (w 0x2c392854f02f2 0x30438787110196 0x24a013c01d0002 0x9c38c854f02f2) (w 0x30400e80cb0016 0x26c00087110e4a 0x2c4e38acc8017 0xfe4059402788ae)) (q (w 0x154c0fe87cd0ff2 0x7422b8bdf192a 0x2ce2a9871c8127 0x9c05980930069) (w 0x21ca013c9370486 0xc9426b8229107a 0x1e45668bb705f2 0x1aa437840358016))) (q (q (w 0xa41eb821f112e 0x2a03cc7770016 0x19440124093959a 0x1e04038808500b6) (w 0x743bb878703fa 0xd9c00a86aa804b 0x941a180930692 0x1ddc3c0872d060e)) (q (w 0x563c6877d003a 0x63425e8177012d 0x158c05182f9066a 0x35c2928acd0a52) (w 0x1cbc462839d0436 0x1e3403c877d002a 0x1c3c3bf81fd006a 0x2c01487770f0e))))) (q (q (q (q (w 0xd200ac027003a 0x78c05c4035804e 0xc9425c83430366 0x404142843907b6) (w 0xe7c05d894301ce 0x6542a281730436 0xa400e81110606 0x20ac56640798016)) (q (w 0xac0188b9d0d5a 0x1c443ca87a30f26 0x12e2015c00b003a 0x20ac34986c3054a) (w 0x13c204bc2f9055a 0x178c25e81ed08d2 0x6cc33e85bf0972 0x1c45c1805b10ca))) (q (q (w 0x1fe43f787d7012e 0x25e0fe82f90e4e 0x1acc25c81b301c9 0xbe4156882b0d26) (w 0x12e425e84de8147 0x247c46581b308d2 0xc043e680a300e2 0x20dc300827505f2)) (q (w 0x28e0fe88e70bfe 0x7f405181c10e2d 0xeaa051c01d012e 0x1f242998865091e) (w 0x17fc40e80a30e32 0x7f404b827511ce 0xd403c801d0056 0x25e0498027002a)))) (q (q (q (w 0x1d4c038882b0e0d 0x1c843ef88070fa2 0x1e40158093012e 0x740138015006a) (w 0x2edc16a8828802b 0xa4566804905f2 0x652013c0150016 0x2c0148303061a)) (q (w 0xd2422d402b802a 0x1241608071145e 0x1e543d18793159a 0x5400587770e22) (w 0x22201ac02b004e 0x12417c802505aa 0xa4387877f159a 0xac01380150016))) (q (q (w 0x9b408d8284804b 0x14c20080cf110a 0xca40448157001a 0xbe451782d5061a) (w 0x1241608071159a 0x2c014801d03fa 0xd40158027002a 0x9d404785c880f3)) (q (w 0x1e43ef88070fa2 0xac01380150016 0x70203cc025006a 0x1c6438b872703fa) (w 0xd401280790e42 0x9600e80270056 0x282c45083dd03b5 0x2c00a802508a6)))))))) (q (q (q (q (q (q (q (w 0x2a00ac00b079a 0x270400a4025879a 0x56005801500fa 0x154c052839b0cd9) (w 0x9e00581110052 0x2152015c38d0ff1 0x90c0138c690aa6 0xa42a28015003a)) (q (w 0x111201ac1110016 0x14540e989c308fe 0x222c41282c901a2 0x17fc303881d0be2) (w 0x227c10982c880f3 0x6740b785e1074e 0x9c403c885b04a6 0x2b1c03f807b04de))) (q (q (w 0x1f3441d8b830dba 0x6ec3a287e70fb6 0x3254634855303fa 0x90c49b801d002a) (w 0x21a01ac0b3006a 0xba03cc035002a 0x25542fb88531116 0x14bc10786a3077e)) (q (w 0x115400e864f10ae 0x5401a869b0e66 0x5ba017c00b0052 0x246c0f483a703f2) (w 0x2274351407b85e6 0x1ddc05480a719be 0x227c35140978f26 0x48c67085bb015e)))) (q (q (q (w 0x1e4c0c98777012e 0x1ec5a285e4812f 0x17e413d8279012e 0xbc3d184bf07f2) (w 0x1e4c34d8733007e 0x1e6c17787950326 0x1cc43cb879d0f32 0x7400580290eee)) (q (w 0xbe00a803500f2 0x25541bc88530845 0x14d4327852f077e 0x1cbc3c38455003a) (w 0x2c01487830d36 0x11a4236884c812f 0x19ea051c1fd0922 0xf7a052c4f1168a))) (q (q (w 0x207444c805d0152 0x153403f827d074e 0x121c0b78b21106e 0xa0c14080a508d2) (w 0x1e3425f83f901f6 0x1dfc3be81fd012e 0x1e043c287870f06 0xde202ec01d0e5a)) (q (w 0x743ee86bb06c2 0x1c45c1407f8016 0xd241b083410d66 0x6ec005801d06f2) (w 0x1ae203fc01d00fe 0x1fc3e687f1186e 0xefc4aa88530b62 0x215c297821b02ca))))) (q (q (q (q (w 0x2c01485350c9e 0xd403c805d08aa 0x7401781fd002a 0xd6444c81ce80ff) (w 0x3e42ff854306ba 0x239c13a870b007e 0x20040098c550f9e 0xe2466f40978fba)) (q (w 0x16ec0db88d107ea 0x344130812306ba 0x11a40c085910dce 0x28c248807b0982) (w 0x6ec3f78759007e 0x63c0c6407b83fa 0x29c126824b0bd2 0x209442d820f019e))) (q (q (w 0x227c2ca85ff04d6 0x1ec2f085e5106e 0x1f5c563826f04e2 0x2c0148c790fde) (w 0x1ee00e81bb03fa 0x9d423085430f95 0xa4255807b071a 0x1a6c00e81fd0016)) (q (w 0x1ec3f3802a80f7 0x1a6c04b81bb0a7e 0x7419981fd00fe 0xbc02e800b0052) (w 0xae00a803500f2 0x14bc1df895510a5 0x234134407b8c9e 0x1ec403807f84ea)))) (q (q (q (w 0x30dc00486bd0cf2 0x319c3fd87d1090a 0xbc02e802b0fbe 0x2c014801d00f2) (w 0xae01a801508aa 0x59403d884306f1 0x1c9c29a88570436 0x1c7438f838d03fa)) (q (w 0x1c6c38887210e32 0x115401a802b0e1e 0x7400a800b0052 0x49442e891a8057) (w 0x2bac038819302fe 0x7422c804902d6 0xbe3cd87770016 0x2a0437983f30ee5))) (q (q (w 0x1a04481869500b2 0x149c29287a30a52 0x86c13f839f089e 0xd601481110e66) (w 0xd43c9808f02b9 0x1e743cd8795005e 0x7400a800b0eee 0x472017c02b08c6)) (q (w 0x9b404483f300d6 0x2b3400680b50882 0x12143e98533085e 0x33c00f84011376) (w 0x17fc092812701ce 0x179441b85951116 0x640bf80710a9a 0xa422c83e715d6)))))) (q (q (q (q (q (w 0xac017801d0016 0xf4540400d802a 0x66334869f1356 0xeec03883150d55) (w 0x14a429b801900b6 0x113c29385250f1a 0x1cbc10d827f073e 0x7f400580290222)) (q (w 0x663c0872d003a 0xfc13681d91109 0x1b3c39780710452 0x16140248acd0c3a) (w 0x1cb423180290aae 0x34015802f0016 0x124042872e803f 0x7c3c6802d0b0a))) (q (q (w 0xa43c2877f0032 0x3401580150016 0x6600e802f03fa 0x7e10d839f0a4d) (w 0x7c0b381650a45 0x7e29a80290222 0xb0402480c70c05 0x1f3c00980f9005b)) (q (w 0xac00a80290fba 0xd6005800d003e 0x1c4114826d123d 0x6ec01ec049159a) (w 0x7401781fd006a 0x2c006802b0032 0xd6006802b0b0a 0x161401fc4ab0e81)))) (q (q (q (w 0x7400580290222 0x31e43e5838c80b3 0x6ec29f802d01f2 0xa41998097007e) (w 0x16400e81fd0016 0xbc0068019006a 0xac2c280150056 0x12140164019801a)) (q (w 0x22016c00b0222 0xb433c8545090a 0xa400680190fbe 0x1602004c02b0016) (w 0x9b41a484bd196a 0x1c42ef82611266 0x5ac0bf84810ac2 0x116457583a50092))) (q (q (w 0x6ec393803d03fa 0x1c6438f838d03fa 0x1c3c38d87110e42 0x54005802b0012) (w 0x2704004c025003a 0x26004800b00fa 0x115c00480830095 0x1f6c09687cc801b)) (q (w 0x90c13a85531076 0x745ef8937001a 0x85c064400d88ae 0x19b45c2826d11c6) (w 0x252456385650ac2 0x7c427e8c0d00be 0x11941b284dd0d72 0x6ec56683c9186e))))) (q (q (q (q (w 0x31a441d87990f9a 0xa449b80270aa6 0x340058009003a 0x11403383ea802b) (w 0xd9417b834300e2 0x1f6c3cc866d159a 0x4442a987830ff2 0x54004800b0052)) (q (w 0x1f340dd807e8033 0x1e0c3fc883b0fb6 0x64121855318d2 0x255c00e800d002a) (w 0x22006c0090016 0x24940a24015842a 0x193c29783bf0a16 0x7c259801508aa))) (q (q (w 0x24a00ac0090016 0xb8a00cc00901c6 0x17c35583bb0ca2 0x1a6c3978acd06ca) (w 0x1ddc3bf878d0efa 0x21c014872d0f02 0x64006801d002a 0x1b0a00fc0090016)) (q (w 0x22944008c3700be 0x1ab2012c7a30fae 0x1e4c399805f1796 0x2b341b280250f2a) (w 0x64043801f0d36 0xa4004800d002a 0x247a013c01d0016 0x138435981f100ea)))) (q (q (q (w 0x1cf463781bb00be 0xae1b282ad0f9e 0x4e009805f0849 0x1c40f88c7b0685) (w 0x4c0dd804d111e 0x452009c27506ca 0x1a402f8177051e 0x3e446a873d0056)) (q (w 0x9c13a801301ce 0x1a6c5668365004a 0x64043857d003e 0x740058029002a) (w 0x244ab800d0012 0x4e059800d8016 0xd0c0fd8071123d 0x195402f82fb0d4e))) (q (q (w 0x136c34d8acd124a 0x1c5c0468a79041e 0x54393808704ea 0x6438f81bb0026) (w 0x2c004801d0052 0x3438c87110e1e 0xf34004800b12ae 0x1f44e080098016)) (q (w 0x2b32004c00b0012 0xb1c39984511312 0x6241cd80070186 0x1e4403985530f32) (w 0x26ca003c0010012 0x1e3ca80070326 0x1040aa803b0d59 0x13c1548729047e))))))) (q (q (q (q (q (q (w 0x12e4566845100aa 0x5cc1848189096a 0x3ac05586f28017 0xe6c00589b301ce) (w 0x1e4c03985530f32 0x400387a308b6 0x1e443ca887f162e 0x2400e80990e22)) (q (w 0x2e21e8654800f 0xa32006c41f00a2 0x15fc32a897300ca 0x12bc1f984bd00a2) (w 0x1ba40aa82731122 0xdd40388b07001a 0x1c7406182c715da 0x1c6438a83530aa6))) (q (q (w 0x24001809903fa 0x15fc3048530801b 0x2cf426b842d0ca2 0x15dc3744013959a) (w 0x233400687170026 0x1c940fe8467106e 0x1c6438a8353198a 0x1c00180990e42)) (q (w 0x1ba2006c009003a 0xfcc20680510016 0x120444582c71676 0x288438e86070e2e) (w 0x1c9c2a988e70e16 0x7f46628725001a 0x1c54390871906a6 0x7404c80070006)))) (q (q (q (w 0x2403140078012 0x361cc843e8017 0x2c3d1845b0f26 0x1e5443f8b170002) (w 0x1ddc3ce87110f22 0x2e0038009003a 0x2c4393813d11cd 0x1c6448681fd0182)) (q (w 0xc38787150e42 0x2400e80070016 0x2024029836c800f 0x55409083ef10ee) (w 0xbbc39980bd05fe 0x2c5c3ce843f0736 0x22ec00487910f2a 0x400380a1055e))) (q (q (w 0x2a7c505868f0e22 0x43af85530f32 0x2e00384590e22 0x1e440c985a70f25) (w 0x8435040138012 0x4c00587a3097e 0x21fc3af8b170aa6 0x1c443c887950f36)) (q (w 0x2400387310f3a 0x116459880328017 0x20dc60e817f06a6 0x6ec2a9871d08ce) (w 0x1c8438c871f003a 0x25400580030e2a 0x4a005c009000e 0x1e6c43f8b17001a))))) (q (q (q (q (w 0xc3ce87910f2a 0x740058009000e 0x1c9c0588724801b 0x1c7c1a9838d198a) (w 0x1c4438a87210e32 0x74006870f0e36 0x1e00480070016 0x1ab43cd80770025)) (q (w 0x2e00487110f22 0x3600383cd0181 0x243bb815b0e21 0x1ba4139831a8027) (w 0x5638483770ce2 0x5458383510d4d 0xdc0fe81a30e2e 0x1c4438a854f15f2))) (q (q (w 0x2439287210e1e 0x40068463000e 0x1e00383cd003a 0x2c5c3c9815d0f35) (w 0x3600487770e22 0x772003c09b000d 0x156c1f985890732 0x1c3c392872704ea)) (q (w 0x2400087190e22 0x4fc1a481a4802b 0x217c12c8b1d0942 0x540f38047045e) (w 0x1c9400ac54f15f2 0x2438a80610e32 0x6600080070182 0x62c54982d913d1)))) (q (q (q (w 0x18400c801f8822 0x1c5200cc0070182 0x1c940038009002a 0x640a887190182) (w 0x544060801f0002 0x20dc0c840158032 0x19c44848af90bfe 0x54353801d160e)) (q (w 0x2400087110e4a 0xdc1f98750802b 0x9a4073845f05ae 0x17c444581a30376) (w 0x17fc303854f15f2 0x7406086710dda 0x1c9400a86e904e6 0x2400087110e1e))) (q (q (w 0x2400140018136 0x40c28e806e8007 0x10c3cd40158732 0x543798105120e) (w 0x16ec2df889f0c5a 0x1ddc02b80e7024a 0x1e8c0568b170f22 0x1c3cc85530022)) (q (w 0x4004801d0006 0x4c0188792802b 0x154c00887a3002a 0xc3cc8795000e) (w 0x4e0008009003a 0x4e00983cd0001 0x220c50d841d1615 0x10c32a80d9159a)))))) (q (q (q (q (q (w 0x2b400080070022 0xea200ac3990012 0x222c2ff81f303ee 0x39c2fb85f1111e) (w 0x6ec107805704ca 0x5422a871f05ba 0x1b1c38a871b0e12 0x443938275003a)) (q (w 0x2438e87190aa6 0x1c443878001000e 0x7cc4c240158026 0x12f4122401984ea) (w 0x239c2b886a703e2 0x191c30488bd15f6 0x94c00c801b0ca2 0x9d438d870901de))) (q (q (w 0x1c9c00a8717151e 0x1c642a980110792 0x2438a87110e1e 0x4c00e86c70e3a) (w 0x41e680070002 0x157c09088168023 0xf3c5668ac31842 0x124c43e8b2903e2)) (q (w 0x4e00380090122 0x4c22c809d0015 0x124c04886ad06aa 0x2c5c3ca8791000e) (w 0x4008801d0012 0x2dc228806c8017 0x1e4c028808b00e6 0xb1c31f834908b6)))) (q (q (q (w 0x243c884930312 0x4e003800f0f46 0x222c09280810769 0x5fc0f785e50b2a) (w 0x4c22c82ef15fa 0x2c5c00587a30da2 0x1cc43cb87910f2a 0x4400e8099000e)) (q (w 0x2e00180090002 0x118c00380050019 0xc3c887950046 0x1c004800b003a) (w 0x41e680110002 0x1c00b81428007 0x14421e80b6800b 0x332005c493058e))) (q (q (w 0x11640dd8afd02fe 0x3639382750e3e 0x10342c4800b0dd1 0xf343938719091a) (w 0x74002800d001e 0x1c3c0008011000e 0x25ba002c0030e22 0x2e0a180391812)) (q (w 0xecc46b809f0e2d 0x26b41bf862f0e32 0x9d460c86a71682 0x740dd800b0e4e) (w 0x140d1890d0b7a 0xc38787110e2a 0x400380090022 0x3141e889c08007))))) (q (w 0x1c00080030252 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h76 h91 h95 h97 h107 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1197,Z2338,Z3615⟩,⟨Z318,Z1513,Z2647,Z3849⟩,⟨Z651,Z1888,(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨Z924,Z2059,(R Z3229 u128 128),(R Z4057 u93 93)⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1290 18),Z2367,Z3661⟩,⟨Z406,(R u34 (R u1 Z1669 1) 34),Z2691,Z3881⟩,⟨Z726,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R Z3977 u79 79)⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3397,(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z199 1),(R u95 (R u91 Z1372 91) 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3741⟩,⟨Z455,(R u107 Z1789 107),Z2756,Z3916⟩,⟨Z790,(R Z2006 u111 111),Z3003,Z4000⟩,⟨Z1046,(R u108 (R u107 Z2200 107) 108),Z3465,Z4110⟩⟩,⟨⟨(R Z272 u2 2),Z1453,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R Z588 u44 44),(R u98 Z1837 98),Z2795,(R Z3936 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,(R u108 Z3111 108),(R Z4020 u87 87)⟩,⟨(R u82 Z1119 82),(R (R Z2300 u47 47) u61 61),Z3538,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1227,Z2343,Z3619⟩,⟨(R (R Z347 u79 79) u87 87),Z1545,Z2664,Z3856⟩,⟨(R (R Z668 u79 79) u93 93),Z1898,(R u59 Z2914 59),(R Z3961 u79 79)⟩,⟨(R u91 Z952 91),Z2071,Z3321,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1302 18),Z2371,Z3680⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),Z2710,(R Z3900 u87 87)⟩,⟨Z777,(R u98 Z1944 98),Z2965,(R Z3981 u87 87)⟩,⟨(R u82 Z1008 82),(R u34 Z2135 34),Z3432,Z4085⟩⟩,⟨⟨(R u1 Z211 1),(R u95 (R u91 Z1384 91) 95),Z2476,Z3760⟩,⟨Z491,(R Z1795 u97 97),Z2768,(R Z3920 u76 76)⟩,⟨Z794,Z2011,(R Z3015 u114 114),Z4007⟩,⟨Z1076,(R u108 (R u107 Z2252 107) 108),Z3491,Z4124⟩⟩,⟨⟨Z282,(R (R Z1471 u31 31) u61 61),(R u59 Z2603 59),Z3809⟩,⟨Z620,Z1852,(R Z2805 u114 114),(R Z3940 u79 79)⟩,⟨(R u18 Z887 18),Z2042,Z3177,(R Z4026 u87 87)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3553,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1242,Z2357,Z3635⟩,⟨Z378,Z1617,Z2671,Z3866⟩,⟨Z700,Z1905,(R u59 Z2926 59),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u18 Z971 18),(R u107 Z2093 107),Z3328,(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2377,Z3688⟩,⟨(R u65 Z437 65),Z1746,(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z781,Z1955,Z2978,(R Z3987 u96 96)⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3446,Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1407,Z2512,Z3764⟩,⟨Z513,(R u34 Z1803 34),Z2781,(R (R Z3925 u76 76) u96 96)⟩,⟨Z818,Z2017,(R u63 (R u59 Z3023 59) 63),Z4011⟩,⟨(R u18 Z1087 18),(R u108 Z2261 108),Z3498,Z4129⟩⟩,⟨⟨Z300,Z1502,Z2623,Z3823⟩,⟨Z630,Z1874,(R (R Z2881 u55 55) u64 64),(R Z3945 u93 93)⟩,⟨(R u82 Z901 82),Z2046,(R (R Z3201 u61 61) u64 64),(R Z4031 u87 87)⟩,⟨Z1182,(R (R Z2328 u111 111) u125 125),Z3589,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z1265 91),Z2362,Z3644⟩,⟨Z402,(R (R Z1631 u31 31) u64 64),Z2681,Z3875⟩,⟨Z720,(R u34 Z1922 34),Z2946,(R Z3972 u79 79)⟩,⟨(R u18 Z981 18),(R u107 Z2102 107),Z3341,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1332 82),Z2381,Z3733⟩,⟨(R u65 Z446 65),(R Z1770 u43 43),(R (R Z2750 u119 119) u125 125),Z3912⟩,⟨Z785,(R (R Z1983 u47 47) u55 55),Z2995,Z3994⟩,⟨Z1037,(R u98 Z2160 98),Z3460,Z4105⟩⟩,⟨⟨(R u65 Z237 65),(R Z1418 u27 27),(R (R Z2539 u97 97) u114 114),Z3774⟩,⟨(R u107 (R u91 Z558 91) 107),(R u108 (R u98 Z1827 98) 108),Z2788,(R Z3931 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,(R u59 Z3073 59),Z4015⟩,⟨(R u82 Z1107 82),Z2283,Z3519,Z4133⟩⟩,⟨⟨Z310,Z1507,(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z634,Z1881,Z2901,Z3951⟩,⟨(R u82 Z907 82),Z2053,(R (R Z3224 u125 125) u128 128),(R Z4051 u93 93)⟩,⟨Z1189,Z2332,Z3596,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4162,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1200,Z2339,Z3616⟩,⟨Z320,Z1515,Z2652,Z3850⟩,⟨Z653,Z1892,(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨Z936,Z2063,Z3317,(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1293 18),Z2368,Z3665⟩,⟨(R u1 Z415 1),(R u34 Z1719 34),(R Z2697 u114 114),(R Z3895 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨(R u82 Z999 82),Z2117,Z3399,(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u95 (R u91 Z1378 91) 95),(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨Z471,(R u107 Z1790 107),Z2757,Z3917⟩,⟨Z791,(R (R Z2008 u111 111) u119 119),Z3004,Z4003⟩,⟨Z1048,(R u108 (R u107 Z2205 107) 108),Z3467,Z4111⟩⟩,⟨⟨Z275,Z1455,Z2594,Z3803⟩,⟨(R Z590 u44 44),(R u98 Z1838 98),Z2799,(R Z3937 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,(R u108 Z3113 108),(R Z4022 u87 87)⟩,⟨(R u82 Z1120 82),(R (R Z2302 u47 47) u61 61),Z3540,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1229 u87 87) u96 96),Z2344,Z3620⟩,⟨(R (R Z352 u79 79) u87 87),Z1546,Z2665,Z3857⟩,⟨(R (R Z670 u79 79) u93 93),(R Z1900 u97 97),(R u59 Z2915 59),(R Z3962 u79 79)⟩,⟨(R u91 Z963 91),Z2083,Z3323,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),Z2374,Z3682⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),(R Z3902 u93 93)⟩,⟨Z778,(R u98 Z1948 98),Z2966,(R Z3982 u87 87)⟩,⟨(R u82 Z1009 82),(R u108 (R u98 Z2145 98) 108),Z3434,Z4091⟩⟩,⟨⟨(R u1 Z212 1),(R (R u91 Z1391 91) u123 123),(R u108 Z2479 108),Z3761⟩,⟨(R (R Z509 u66 66) u76 76),Z1799,Z2776,(R Z3921 u76 76)⟩,⟨Z795,Z2013,(R Z3016 u114 114),Z4008⟩,⟨(R u18 Z1077 18),(R u108 (R u107 Z2254 107) 108),Z3493,Z4125⟩⟩,⟨⟨Z288,(R (R Z1473 u31 31) u61 61),(R u59 Z2608 59),Z3813⟩,⟨Z621,Z1866,Z2859,Z3941⟩,⟨(R u18 Z890 18),Z2043,(R (R Z3198 u61 61) u64 64),(R Z4028 u87 87)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2324 u111 111),Z3560,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1254,Z2358,Z3639⟩,⟨Z387,(R (R Z1628 u31 31) u64 64),Z2678,Z3868⟩,⟨Z711,(R u34 Z1910 34),(R u59 Z2927 59),(R Z3967 u79 79)⟩,⟨(R u18 Z972 18),(R u107 Z2094 107),Z3335,(R Z4069 u96 96)⟩⟩,⟨⟨Z139,(R u82 Z1325 82),Z2378,Z3697⟩,⟨(R u65 Z440 65),Z1752,Z2732,Z3908⟩,⟨Z782,Z1958,Z2989,(R Z3988 u96 96)⟩,⟨Z1023,(R u108 (R u98 Z2154 98) 108),Z3451,Z4099⟩⟩,⟨⟨(R u65 Z231 65),Z1411,Z2525,Z3767⟩,⟨Z517,(R u34 Z1811 34),Z2782,(R Z3926 u76 76)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2019,(R u63 (R u59 Z3029 59) 63),Z4012⟩,⟨(R u18 Z1089 18),(R u108 Z2266 108),Z3500,Z4130⟩⟩,⟨⟨Z307,Z1503,Z2624,Z3826⟩,⟨Z631,Z1875,(R (R Z2883 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨(R u82 Z902 82),Z2047,Z3220,(R Z4032 u87 87)⟩,⟨Z1184,Z2329,Z3591,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1277 91),Z2363,Z3651⟩,⟨Z403,(R u34 (R u1 Z1663 1) 34),Z2682,Z3877⟩,⟨Z721,(R u34 Z1924 34),Z2947,(R Z3973 u79 79)⟩,⟨(R u18 Z983 18),(R u107 Z2103 107),Z3351,(R Z4074 u96 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1334 82),Z2435,Z3735⟩,⟨(R u65 Z449 65),(R u107 Z1777 107),(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨Z786,(R (R Z1984 u47 47) u55 55),Z2997,Z3997⟩,⟨Z1038,(R u98 Z2161 98),Z3462,Z4106⟩⟩,⟨⟨(R u65 Z238 65),(R u91 Z1424 91),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z573,(R u98 Z1828 98),Z2789,(R Z3932 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,(R u59 Z3075 59),Z4016⟩,⟨(R u82 Z1109 82),Z2294,Z3521,Z4135⟩⟩,⟨⟨Z314,Z1509,(R Z2644 u123 123),Z3831⟩,⟨Z637,Z1882,Z2904,Z3952⟩,⟨(R u82 Z910 82),Z2054,(R (R Z3225 u125 125) u128 128),(R Z4053 u93 93)⟩,⟨Z1190,Z2333,Z3602,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1202,Z2341,Z3617⟩,⟨Z330,Z1516,Z2653,Z3852⟩,⟨(R (R Z665 u79 79) u93 93),Z1893,(R Z2911 u128 128),Z3959⟩,⟨(R Z941 u27 27),Z2064,Z3318,(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1297 18),Z2369,Z3668⟩,⟨(R u1 Z417 1),(R u34 Z1720 34),(R Z2699 u114 114),Z3896⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3417,Z4079⟩⟩,⟨⟨(R u1 Z206 1),(R u95 (R u91 Z1379 91) 95),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3758⟩,⟨Z472,Z1791,Z2762,(R Z3918 u76 76)⟩,⟨Z792,(R (R Z2009 u111 111) u119 119),Z3010,Z4005⟩,⟨Z1059,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3488,Z4112⟩⟩,⟨⟨Z276,(R (R Z1469 u31 31) u61 61),(R u59 Z2596 59),Z3806⟩,⟨(R Z591 u44 44),(R u108 (R u98 Z1839 98) 108),(R Z2802 u114 114),(R Z3938 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,(R u108 Z3117 108),(R Z4024 u87 87)⟩,⟨(R u82 Z1121 82),Z2311,Z3542,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1230 u87 87) u96 96),Z2345,Z3632⟩,⟨Z353,(R (R Z1547 u93 93) u96 96),Z2666,Z3860⟩,⟨Z694,(R Z1901 u97 97),(R u59 Z2916 59),(R (R Z3963 u79 79) u87 87)⟩,⟨(R Z966 u87 87),(R Z2088 u43 43),Z3325,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1305 18),Z2375,Z3684⟩,⟨(R u1 Z424 1),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),(R Z3903 u96 96)⟩,⟨Z779,(R u98 Z1949 98),Z2972,(R Z3985 u93 93)⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),Z3439,Z4093⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R (R Z2485 u111 111) u128 128),Z3762⟩,⟨(R (R Z511 u66 66) u76 76),(R u34 Z1800 34),Z2778,(R (R Z3922 u76 76) u87 87)⟩,⟨Z796,Z2014,(R Z3017 u114 114),Z4009⟩,⟨(R u18 Z1081 18),(R u108 (R u107 Z2255 107) 108),Z3495,Z4127⟩⟩,⟨⟨Z289,Z1500,(R u59 Z2609 59),Z3814⟩,⟨Z622,Z1867,Z2871,Z3942⟩,⟨(R u18 Z891 18),Z2044,(R (R Z3199 u61 61) u64 64),(R Z4029 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3561,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1259 u27 27),Z2359,Z3641⟩,⟨Z400,(R (R Z1629 u31 31) u64 64),Z2679,Z3873⟩,⟨Z718,(R u34 Z1916 34),(R u59 Z2928 59),(R Z3969 u79 79)⟩,⟨(R u18 Z973 18),Z2096,Z3337,(R Z4070 u96 96)⟩⟩,⟨⟨Z146,(R u82 Z1328 82),Z2379,Z3703⟩,⟨(R u65 Z441 65),Z1753,(R (R Z2747 u119 119) u125 125),Z3909⟩,⟨Z783,(R (R Z1979 u47 47) u55 55),Z2992,Z3991⟩,⟨Z1025,(R u108 (R u98 Z2157 98) 108),Z3452,Z4101⟩⟩,⟨⟨(R u65 Z232 65),Z1412,(R (R Z2537 u97 97) u114 114),Z3771⟩,⟨(R (R Z536 u27 27) u43 43),(R Z1824 u44 44),Z2783,(R Z3928 u76 76)⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z2020,(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4013⟩,⟨(R u18 Z1094 18),(R u108 (R Z2275 u76 76) 108),Z3505,Z4131⟩⟩,⟨⟨Z308,Z1504,Z2636,Z3827⟩,⟨Z632,Z1877,(R (R Z2884 u55 55) u64 64),Z3947⟩,⟨(R u82 Z903 82),Z2051,Z3222,(R Z4033 u87 87)⟩,⟨Z1186,Z2330,Z3594,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u93 93),Z2364,Z3652⟩,⟨Z404,(R u34 (R u1 Z1666 1) 34),Z2683,Z3878⟩,⟨Z722,(R u98 Z1932 98),Z2948,(R Z3975 u79 79)⟩,⟨(R u18 Z984 18),(R u107 Z2106 107),Z3372,(R Z4075 u96 96)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1337,Z2450,Z3738⟩,⟨(R u65 Z450 65),Z1778,Z2753,Z3914⟩,⟨Z787,Z1997,Z2998,Z3998⟩,⟨Z1043,(R u98 Z2163 98),Z3463,Z4108⟩⟩,⟨⟨(R u65 Z239 65),(R u91 Z1429 91),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z579,(R u98 Z1829 98),Z2793,(R Z3934 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,(R u59 Z3080 59),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z1113 82),(R (R Z2297 u47 47) u61 61),Z3524,Z4136⟩⟩,⟨⟨Z315,Z1510,(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨Z638,Z1886,(R (R Z2906 u119 119) u128 128),Z3955⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2056,(R (R Z3226 u125 125) u128 128),(R Z4055 u93 93)⟩,⟨Z1191,Z2335,Z3613,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1224,Z2342,Z3618⟩,⟨Z333,Z1525,Z2654,Z3854⟩,⟨(R (R Z667 u79 79) u93 93),Z1894,Z2912,Z3960⟩,⟨(R u91 Z951 91),Z2070,Z3319,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1299 18),Z2370,Z3670⟩,⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2700,(R Z3897 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3427,Z4083⟩⟩,⟨⟨(R u1 Z207 1),(R u91 Z1381 91),(R u108 Z2472 108),Z3759⟩,⟨(R Z484 u2 2),(R u107 Z1792 107),Z2767,(R (R Z3919 u76 76) u79 79)⟩,⟨Z793,(R (R Z2010 u111 111) u119 119),(R Z3013 u114 114),Z4006⟩,⟨(R (R Z1070 u87 87) u93 93),(R u108 (R u107 Z2250 107) 108),Z3489,Z4113⟩⟩,⟨⟨Z277,(R (R Z1470 u31 31) u61 61),(R u59 Z2602 59),Z3808⟩,⟨Z618,(R u98 Z1841 98),(R Z2804 u114 114),(R Z3939 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,(R (R Z3119 u123 123) u128 128),(R Z4025 u87 87)⟩,⟨Z1132,Z2320,Z3543,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,Z2356,Z3633⟩,⟨Z377,(R (R Z1548 u93 93) u96 96),Z2670,Z3861⟩,⟨Z695,(R Z1903 u97 97),Z2922,(R (R Z3965 u79 79) u93 93)⟩,⟨Z970,(R u107 Z2091 107),Z3327,(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2376,Z3686⟩,⟨(R u1 Z426 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨Z780,(R u98 Z1950 98),Z2977,(R Z3986 u93 93)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3445,Z4095⟩⟩,⟨⟨(R u65 Z226 65),Z1406,Z2488,Z3763⟩,⟨Z512,(R u34 Z1802 34),Z2779,(R (R Z3924 u76 76) u93 93)⟩,⟨Z797,Z2016,(R u63 (R u59 Z3019 59) 63),Z4010⟩,⟨(R u18 Z1083 18),(R u108 (R u107 Z2257 107) 108),Z3496,Z4128⟩⟩,⟨⟨(R Z296 u66 66),Z1501,(R u59 Z2614 59),Z3817⟩,⟨Z628,Z1868,(R (R Z2880 u55 55) u64 64),(R Z3943 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2045,(R (R Z3200 u61 61) u64 64),(R Z4030 u87 87)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3582,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u91 Z1264 91),Z2361,Z3642⟩,⟨Z401,(R (R Z1630 u31 31) u64 64),Z2680,Z3874⟩,⟨Z719,(R u34 Z1917 34),Z2932,(R Z3971 u79 79)⟩,⟨(R u18 Z974 18),Z2100,Z3339,(R Z4071 u96 96)⟩⟩,⟨⟨Z150,(R u82 Z1329 82),Z2380,Z3706⟩,⟨(R u65 Z443 65),Z1765,(R (R Z2748 u119 119) u125 125),Z3910⟩,⟨Z784,(R (R Z1982 u47 47) u55 55),Z2994,Z3993⟩,⟨Z1032,(R u108 (R u98 Z2158 98) 108),Z3458,Z4104⟩⟩,⟨⟨(R u65 Z233 65),Z1413,(R (R Z2538 u97 97) u114 114),Z3773⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1826 98),Z2787,(R Z3930 u76 76)⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z2021,Z3071,Z4014⟩,⟨(R u82 Z1103 82),Z2276,Z3517,Z4132⟩⟩,⟨⟨Z309,Z1506,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨Z633,Z1880,Z2897,Z3949⟩,⟨(R u82 Z906 82),Z2052,Z3223,(R (R Z4050 u93 93) u96 96)⟩,⟨Z1187,Z2331,Z3595,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,Z2365,Z3654⟩,⟨Z405,(R u34 (R u1 Z1668 1) 34),Z2690,Z3879⟩,⟨Z723,(R u98 Z1936 98),Z2958,(R Z3976 u79 79)⟩,⟨(R u18 Z985 18),Z2109,Z3395,(R Z4076 u96 96)⟩⟩,⟨⟨Z194,(R u95 (R u91 Z1368 91) 95),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3739⟩,⟨(R u65 Z452 65),(R u107 Z1780 107),Z2755,Z3915⟩,⟨Z789,(R (R Z2005 u111 111) u119 119),Z3001,Z3999⟩,⟨Z1044,(R u108 (R u107 Z2198 107) 108),Z3464,Z4109⟩⟩,⟨⟨Z244,(R (R Z1446 u76 76) u96 96),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R Z587 u44 44),(R u108 (R u98 Z1836 98) 108),Z2794,(R Z3935 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,(R (R Z3097 u44 44) u64 64),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u82 Z1115 82),(R (R Z2299 u47 47) u61 61),Z3536,Z4137⟩⟩,⟨⟨Z317,Z1512,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨Z643,Z1887,(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨Z917,Z2057,(R (R Z3227 u125 125) u128 128),(R Z4056 u93 93)⟩,⟨Z1192,Z2336,Z3614,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
