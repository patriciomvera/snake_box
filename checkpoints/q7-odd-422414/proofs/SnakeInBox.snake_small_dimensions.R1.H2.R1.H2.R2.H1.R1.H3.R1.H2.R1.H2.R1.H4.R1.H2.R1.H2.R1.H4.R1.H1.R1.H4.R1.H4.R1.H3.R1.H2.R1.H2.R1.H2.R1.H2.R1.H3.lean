import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622097) (lf 118211594469526) (lf 8657838145)) (node (lf 113259362508934) (lf 549471593488007194) (lf 6376087631) (lf 128652524994576)) (node (lf 32437673631771) (lf 58829979639883) (lf 1925227) (lf 15436374118)) (node (lf 1368103) (lf 132505178595473) (lf 134156727763122) (lf 123159664394326))) (node (node (lf 10134610055) (lf 1482805) (lf 123709622509769) (lf 3162411)) (node (lf 3422773267) (lf 581699) (lf 123709555343520) (lf 128653061865496)) (node (lf 10537312397) (lf 5436448843) (lf 62129722712109) (lf 827438)) (node (lf 11879653543) (lf 50033618214931) (lf 8121147479) (lf 128657893703776))) (node (node (lf 900812294115631238) (lf 12416606375) (lf 1794139) (lf 3162467)) (node (lf 117108525703317) (lf 127007486189767) (lf 65427989127207) (lf 133051376877596)) (node (lf 35736342732825) (lf 4058707078566841499662) (lf 7584210991) (lf 16241279034)) (node (lf 90068884532266470469812234) (lf 1089990970819895442) (lf 136905574121688) (lf 133057014022256))) (node (node (lf 112709673787531) (lf 66524279021593) (lf 1794253) (lf 3187075)) (node (lf 1253401) (lf 7047094345) (lf 108807456308923179341512744) (lf 376867)) (node (lf 319523) (lf 53331750412305) (lf 132506990739664) (lf 15033172035)) (node (lf 11611234445) (lf 1761367) (lf 1056891) (lf 11611234445)))) (node (node (node (lf 1138823) (lf 132503030833297) (lf 53332287348809) (lf 3326211)) (node (lf 2951695242168969052172) (lf 35738222026781) (lf 6375989279) (lf 85772107743256)) (node (lf 50031738724379) (lf 120410416455883) (lf 4501501009324950700106) (lf 16107462768)) (node (lf 10847144904496058220550) (lf 132506252353737) (lf 13724918087123332661300) (lf 131955757547606))) (node (node (lf 13355901063) (lf 4094107701) (lf 119311441666201) (lf 3178821)) (node (lf 10403111059) (lf 598083) (lf 106994141370980030466244642) (lf 10469228572)) (node (lf 1318945) (lf 14027432139) (lf 132507057873101) (lf 16241279022)) (node (lf 11879653513) (lf 133605092925651) (lf 13798705064518622167126) (lf 15435874405))) (node (node (lf 5033385995) (lf 12416508055) (lf 549490837693218842) (lf 3211625)) (node (lf 47830836387863) (lf 127007083520135) (lf 4353927054535982366758) (lf 475166)) (node (lf 53330676293661) (lf 114912858267791) (lf 7449927759) (lf 14362001472)) (node (lf 1053936882281627786) (lf 5704933397) (lf 1121530463204868280) (lf 1053936882281627786))) (node (node (lf 25840603766799) (lf 12416524441) (lf 15101239453) (lf 85771570872336)) (node (lf 101715631349911) (lf 14564270279) (lf 132506789404873) (lf 524323)) (node (lf 1368227) (lf 62127843418129) (lf 1990771) (lf 16241279043)) (node (lf 12684992653) (lf 3468384250458863616022) (lf 1007735) (lf 12684992653)))) (node (node (node (lf 1335435) (lf 131953274978448) (lf 66526963769429) (lf 3178789)) (node (lf 97317584773263) (lf 12684992669) (lf 436900846807679008) (lf 10201022488)) (node (lf 85772310036618) (lf 129207314800843) (lf 130307900137643) (lf 16644333688)) (node (lf 1035920284480454790) (lf 8855446076609906966728) (lf 16443662549) (lf 14630559834))) (node (node (lf 9740205152083120300038) (lf 16443154611) (lf 136903762026649) (lf 3293509)) (node (lf 14161240211) (lf 1745101) (lf 133056612294818) (lf 10469531676)) (node (lf 53328528793629) (lf 1712333) (lf 130307900154029) (lf 13825065018)) (node (lf 15637749897) (lf 133604958691475) (lf 66528440164409) (lf 16643981413))) (node (node (lf 13624270987) (lf 1368215) (lf 14698504347) (lf 3244397)) (node (lf 10268893331) (lf 127008023044231) (lf 128108608413863) (lf 14362001438)) (node (lf 53330676293649) (lf 114363102445710) (lf 70926084153425) (lf 15435874368)) (node (lf 3020251149) (lf 16443416787) (lf 8255266907) (lf 3020251149))) (node (node (lf 25840603750407) (lf 136901614182553) (lf 1745053) (lf 9664151568)) (node (lf 101715631349897) (lf 15638077641) (lf 136905372803273) (lf 13825064995)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 4501537042520553046066) (lf 123159127523406)) (node (lf 61026184060971) (lf 119311441748167) (lf 974943) (lf 61026184060971)))) (node (node (node (lf 2617368583) (lf 12148170899) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 7674638256168252850316) (lf 576496490458316848) (lf 576514084523606048) (lf 117657945423896)) (node (lf 270233571774644244) (lf 1053962173398221003) (lf 129758144315562) (lf 13825065006)) (node (lf 7046766631) (lf 1728595) (lf 136905641074869) (lf 133055537627226))) (node (node (lf 110511187370119) (lf 16443220149) (lf 136903761928345) (lf 3244369)) (node (lf 46730922074131) (lf 56630687948871) (lf 958565) (lf 123155772080156)) (node (lf 35736342749201) (lf 15906480269) (lf 15906480301) (lf 827450)) (node (lf 58827026571307) (lf 133605361344659) (lf 4722911483302723125304) (lf 136354877866086))) (node (node (lf 7453250302387237781643) (lf 66524816023605) (lf 1843419) (lf 3162487)) (node (lf 14429659287) (lf 1646665) (lf 127558852591782) (lf 15704342558)) (node (lf 123705863905425) (lf 62127843434573) (lf 4722875450107657584688) (lf 16643981376)) (node (lf 4094009357) (lf 14564368533) (lf 2007277) (lf 4094009357))) (node (node (lf 113809185431687) (lf 67623924883483) (lf 6510338135) (lf 117657408552976)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 1117024664621465768) (lf 14631067738)) (node (lf 1417385) (lf 132505178595529) (lf 134706483585203) (lf 131955220676686)) (node (lf 495421800352890894) (lf 118761685926086) (lf 8658034785) (lf 495421800352890894))))) (node (node (node (node (lf 155655) (lf 62126769446959) (lf 1777753) (lf 3162371)) (node (lf 113259295359110) (lf 1548349) (lf 6376087583) (lf 131951059927056)) (node (lf 50029859676187) (lf 50033081278475) (lf 59930564976683) (lf 15704342563)) (node (lf 56628003282983) (lf 132506252353741) (lf 1099011914909499570) (lf 14362124374))) (node (node (lf 11208351879) (lf 3825639475) (lf 136904298930391) (lf 3162419)) (node (lf 5570453523) (lf 614467) (lf 1859683) (lf 131951596797976)) (node (lf 12684861589) (lf 7315497035) (lf 13429720636300764741676) (lf 15435874350)) (node (lf 12416524455) (lf 63228026183699) (lf 7986896999) (lf 131956428636256))) (node (node (lf 900812294652502150) (lf 12416606359) (lf 50033349713947) (lf 3260771)) (node (lf 954862087519248530) (lf 113812943986823) (lf 65427854647335) (lf 136349911810076)) (node (lf 53328528777241) (lf 4058707078566841466894) (lf 7449960551) (lf 16643981370)) (node (lf 129204227498123) (lf 1089990970954113170) (lf 136905574121656) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 11511308765289616048152) (lf 14698520733) (lf 3219847)) (node (lf 48932092846089) (lf 7047159881) (lf 108807751456828358694338600) (lf 1335342)) (node (lf 352291) (lf 62127843434513) (lf 132506990739632) (lf 15435874371)) (node (lf 15906218155) (lf 48934106587207) (lf 1056887) (lf 15906218155)))) (node (node (node (lf 1204359) (lf 132503030800529) (lf 66526963769431) (lf 3350935)) (node (lf 2951695242168969052168) (lf 35738221977629) (lf 1843297) (lf 10200793112)) (node (lf 50031738740763) (lf 129206509478091) (lf 4501501009324950700074) (lf 16241279011)) (node (lf 11342766215) (lf 123709085524113) (lf 16712114419) (lf 133055269191766))) (node (node (lf 13356032135) (lf 3825639445) (lf 136903762043033) (lf 3195205)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 133606435250403) (lf 10469359644)) (node (lf 18144022470681) (lf 1679563) (lf 132507057873069) (lf 16643981358)) (node (lf 15637815465) (lf 118211795902611) (lf 2039929) (lf 15704342629))) (node (node (lf 11476770955) (lf 1466535) (lf 4501428942383386017818) (lf 3309929)) (node (lf 47830433718279) (lf 127008023109831) (lf 4353927053985891008550) (lf 524318)) (node (lf 35736342700049) (lf 114363102478534) (lf 7449927727) (lf 14630469696)) (node (lf 128654337392778) (lf 5973385237) (lf 8255332459) (lf 128654337392778))) (node (node (lf 43432789811215) (lf 16711622825) (lf 1843405) (lf 9663922192)) (node (lf 119307817394327) (lf 15638012103) (lf 132506789404841) (lf 1335360)) (node (lf 1400995) (lf 62128917192777) (lf 65428660052019) (lf 16643981379)) (node (lf 15906349229) (lf 4353854988144777773078) (lf 1007727) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 1466419) (lf 53332287332377) (lf 3195173)) (node (lf 6493974569610265067656) (lf 103915929829532) (lf 576514084926324768) (lf 10201071640)) (node (lf 119857237680274) (lf 120410416439435) (lf 129207851638955) (lf 475182)) (node (lf 1384489) (lf 8265082710607389065360) (lf 16443662517) (lf 126458467762266))) (node (node (lf 9740205152083657170950) (lf 12685090997) (lf 136904298930377) (lf 3342661)) (node (lf 14161436819) (lf 14228750536) (lf 827491) (lf 113260167282716)) (node (lf 18144022437905) (lf 15906513101) (lf 16175177933) (lf 14362001466)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 66527500640313) (lf 128658296356966))) (node (node (lf 11476885643) (lf 101167016493206) (lf 120410617757850) (lf 3342701)) (node (lf 118207768879251) (lf 963883583378350214) (lf 127558852821190) (lf 14630469662)) (node (lf 88521223381137) (lf 113813011087502) (lf 4722875450107926216784) (lf 15704342592)) (node (lf 7315234859) (lf 14295916693) (lf 8255266875) (lf 7315234859))) (node (node (lf 43432789794823) (lf 1116994424494424216) (lf 1679517) (lf 9664200720)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 136905372803241) (lf 13825761358)) (node (lf 1384611) (lf 132505178595533) (lf 4501537041969656250418) (lf 13825253454)) (node (lf 495422350444281894) (lf 119311441748119) (lf 909407) (lf 495422350444281894)))) (node (node (node (lf 9597689991) (lf 16308936883) (lf 123709622509781) (lf 3162407)) (node (lf 7674638256168252850312) (lf 576496490458316832) (lf 15101272273) (lf 119856968712216)) (node (lf 270233571774644236) (lf 981897982156300426) (lf 1062978719843958954) (lf 14362001454)) (node (lf 3825606697) (lf 50033618231379) (lf 1117027414004367540) (lf 136354072559706))) (node (node (lf 92919001391241) (lf 16443154581) (lf 9150593986187843240136) (lf 3162451)) (node (lf 86321931657363) (lf 47834057990151) (lf 1892455) (lf 126454307012636)) (node (lf 53328528793617) (lf 1695823) (lf 7584211051) (lf 15435874362)) (node (lf 58827831877675) (lf 1089990970954121427) (lf 136905641238745) (lf 131957099724906))) (node (node (lf 9887797121271134789642) (lf 35737953443865) (lf 15101288605) (lf 3252619)) (node (lf 14429642899) (lf 7047028807) (lf 127008761233574) (lf 16107044894)) (node (lf 88521156264080) (lf 53331750412361) (lf 132507057856721) (lf 13825065027)) (node (lf 7315365933) (lf 2007253) (lf 2007229) (lf 7315365933))) (node (node (lf 79174434898054) (lf 549472143847866410) (lf 6510338127) (lf 119856431841296)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 15033172003)) (node (lf 1482921) (lf 114912858284177) (lf 133605898215603) (lf 133054732320846)) (node (lf 1450033) (lf 972895731106496662) (lf 8658034753) (lf 1450033))))) (node (node (node (node (lf 548871) (lf 62125695688721) (lf 53332287348821) (lf 3187075)) (node (lf 1187857) (lf 35738222026805) (lf 6376054863) (lf 133050571571216)) (node (lf 32437539397651) (lf 99740291179273090748661770) (lf 67627146567755) (lf 15704809578)) (node (lf 56628003266567) (lf 123709085556881) (lf 133605831098546) (lf 126458199326806))) (node (node (lf 13355835527) (lf 4094074931) (lf 123709622509721) (lf 3211577)) (node (lf 10403094675) (lf 680003) (lf 63229100089443) (lf 133051108442136)) (node (lf 12684861581) (lf 7315529805) (lf 13429734148748914294828) (lf 15704342574)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 7986896983) (lf 133055940280416))) (node (node (lf 1138699) (lf 1515687) (lf 549490837693284426) (lf 3342691)) (node (lf 954862087519273109) (lf 127008023060679) (lf 4353927054535982596166) (lf 1335326)) (node (lf 35736342732817) (lf 4058707078016750108686) (lf 7449960527) (lf 548928)) (node (lf 94569476931722) (lf 1744981) (lf 136905573990584) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 12416622745) (lf 1794205) (lf 3277179)) (node (lf 3246771085906328846344) (lf 5973286921) (lf 108807751488355205353373736) (lf 475171)) (node (lf 417827) (lf 62128917192781) (lf 132506990543024) (lf 15704342595)) (node (lf 12685025453) (lf 65426915254355) (lf 1056879) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 97318323159184) (lf 53332287348761) (lf 3293449)) (node (lf 97316511015053) (lf 35738221912093) (lf 53332287299617) (lf 10939990040)) (node (lf 120407060603027) (lf 113813212455051) (lf 4501501008774590709802) (lf 16241680498)) (node (lf 15503532199) (lf 132505178546321) (lf 136905641320661) (lf 136353804124246))) (node (node (lf 7305658333200028598407) (lf 12416622771) (lf 136904298930389) (lf 3227973)) (node (lf 14161207443) (lf 1679561) (lf 128658297348258) (lf 10469457948)) (node (lf 18144022470673) (lf 15906480331) (lf 15906726093) (lf 524346)) (node (lf 12416524425) (lf 133605361361107) (lf 66528440295513) (lf 16107044965))) (node (node (lf 10403045515) (lf 1466519) (lf 14698569931) (lf 3342697)) (node (lf 47830836371475) (lf 118211393151111) (lf 128108608643271) (lf 548894)) (node (lf 53328528744465) (lf 936862535504150670) (lf 7449731119) (lf 15033172032)) (node (lf 1417261) (lf 14564368595) (lf 8255332443) (lf 1417261))) (node (node (lf 43433863553039) (lf 16711622809) (lf 15101173917) (lf 10939924496)) (node (lf 119307280507017) (lf 13490512009) (lf 136904835915977) (lf 548899)) (node (lf 1466531) (lf 62128917192721) (lf 63228563054643) (lf 117661569302606)) (node (lf 15906218125) (lf 4353854988144777674774) (lf 1007711) (lf 15906218125)))) (node (node (node (lf 89070240874630) (lf 63225878437907) (lf 53332287234073) (lf 3227941)) (node (lf 7674566190327676371080) (lf 35738222010417) (lf 576514084926259232) (lf 10201096216)) (node (lf 119857237680266) (lf 129206509461643) (lf 129758144512202) (lf 524334)) (node (lf 3288670247) (lf 8855378520966094717072) (lf 16712114389) (lf 128657491050586))) (node (node (lf 84122371432583) (lf 12416622741) (lf 123709622395033) (lf 3162443)) (node (lf 7748434236364146507923) (lf 1630279) (lf 860261) (lf 117658213859356)) (node (lf 35736342749209) (lf 1941709) (lf 16175177901) (lf 14630469690)) (node (lf 1400875) (lf 120410953375891) (lf 4722911483303528562776) (lf 131956831289446))) (node (node (lf 13624369291) (lf 1515577) (lf 15101288661) (lf 3285391)) (node (lf 10268893319) (lf 1035941177416278150) (lf 127558852821158) (lf 15033171998)) (node (lf 123705863938201) (lf 1712209) (lf 4722875450107926216752) (lf 16107044928)) (node (lf 4094042157) (lf 1777877) (lf 8255135803) (lf 4094042157))) (node (node (lf 43433863667727) (lf 67624059232299) (lf 1008926177527169180) (lf 9664225296)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 132506789159081) (lf 14362001443)) (node (lf 1417379) (lf 114912858316945) (lf 134706483716307) (lf 126457662455886)) (node (lf 495422350444281870) (lf 119311441649815) (lf 576527830432464990) (lf 495422350444281870)))) (node (node (node (lf 11208302727) (lf 16308920467) (lf 136903762043093) (lf 3211559)) (node (lf 7674638256168252833928) (lf 576496490458251296) (lf 15101272225) (lf 123155503644696)) (node (lf 10805813397) (lf 1053962173263995018) (lf 129207784521898) (lf 14630469678)) (node (lf 7046832169) (lf 63228026200147) (lf 8121147507) (lf 15033213024))) (node (node (lf 110511187435657) (lf 9002857885867424759956) (lf 8265118743802991411352) (lf 3277145)) (node (lf 99516339626131) (lf 56630151012359) (lf 65427989127267) (lf 128653330300956)) (node (lf 53330676293663) (lf 61028331806795) (lf 7584211047) (lf 15704342586)) (node (lf 58827831894059) (lf 981902380739747986) (lf 136905641238713) (lf 133056611369066))) (node (node (lf 86321394720907) (lf 66524816023593) (lf 1794261) (lf 3277175)) (node (lf 14429642887) (lf 4899528713) (lf 1908841) (lf 16241279006)) (node (lf 123156108116120) (lf 62127843434569) (lf 132507057856689) (lf 14362001475)) (node (lf 11879686315) (lf 1745045) (lf 1941693) (lf 11879686315))) (node (node (lf 927820697673220230) (lf 549472143847866394) (lf 6510338079) (lf 123154966773776)) (node (lf 7969822190145161560200) (lf 1663051) (lf 1117020816129196200) (lf 15033720928)) (node (lf 1482925) (lf 132506252353743) (lf 134156727894226) (lf 136353267253326)) (node (lf 35737416622125) (lf 118761685926038) (lf 8657969249) (lf 35737416622125))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 48934106603545) (lf 3293443)) (node (lf 1771031555610981269512) (lf 35738222026797) (lf 6376054815) (lf 136349106503696)) (node (lf 50029725442067) (lf 99740291233316286277107722) (lf 67627146371115) (lf 16107044899)) (node (lf 10846892702916925472774) (lf 132505178579089) (lf 2007157) (lf 128657222615126))) (node (node (lf 11208417415) (lf 7852171315) (lf 136903762043081) (lf 3350935)) (node (lf 14161191059) (lf 811075) (lf 106994141352965631956762658) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 5436448781) (lf 16175177963) (lf 16107044910)) (node (lf 12416589993) (lf 120410953392339) (lf 7986798679) (lf 136354475212896))) (node (node (lf 5033287691) (lf 1515671) (lf 549490837693284378) (lf 3178857)) (node (lf 1237015) (lf 118210990497927) (lf 4353927054535982596134) (lf 376862)) (node (lf 53328528777233) (lf 114912858300615) (lf 7449960495) (lf 13825065024)) (node (lf 128654404575394) (lf 7852433491) (lf 136904768684216) (lf 128654404575394))) (node (node (lf 1171471) (lf 16711622837) (lf 1843413) (lf 83572547584016)) (node (lf 3246879176145877778440) (lf 14027399367) (lf 136905372803303) (lf 1335354)) (node (lf 811043) (lf 53331750395921) (lf 132506722107568) (lf 16107044931)) (node (lf 15906250925) (lf 4353854988144777773126) (lf 1056863) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 131953275011216) (lf 66526426882073) (lf 3293453)) (node (lf 88520417992841) (lf 12685058205) (lf 576514084926324816) (lf 10200924184)) (node (lf 120407060603019) (lf 129207314784459) (lf 130307900334283) (lf 16643981347)) (node (lf 15503515783) (lf 132506252353681) (lf 136905641320629) (lf 123159932829786))) (node (node (lf 13745036271623) (lf 12685058227) (lf 123709622493337) (lf 3260741)) (node (lf 12013756563) (lf 1745097) (lf 133056343859362) (lf 10469507100)) (node (lf 35736342749213) (lf 13758980237) (lf 15906726061) (lf 548922)) (node (lf 15637881001) (lf 120410819158163) (lf 66528440295481) (lf 16241279077))) (node (node (lf 11476787339) (lf 12013854871) (lf 14698569883) (lf 3178861)) (node (lf 47830836371463) (lf 127007486173319) (lf 128108608643239) (lf 13825064990)) (node (lf 53330676293657) (lf 114363102478478) (lf 1974385) (lf 827456)) (node (lf 4094009387) (lf 1745107) (lf 8255332411) (lf 4094009387))) (node (node (lf 25840603750411) (lf 136901614280857) (lf 1843357) (lf 9664053264)) (node (lf 101715631349909) (lf 14564335817) (lf 136904835915945) (lf 1335363)) (node (lf 1859747) (lf 101553901350691461164236816) (lf 4501537042520553046098) (lf 119860592590926)) (node (lf 8707709976289488486540) (lf 4353854987594686316566) (lf 974959) (lf 8707709976289488486540)))) (node (node (node (lf 2617319431) (lf 11289920812058490978322) (lf 66526963769369) (lf 3309861)) (node (lf 7674638247921714299016) (lf 292766964886405152) (lf 4722803383716452892704) (lf 113259898847256)) (node (lf 1286173) (lf 129207314768011) (lf 129758144512170) (lf 548910)) (node (lf 3825541159) (lf 8855446076609772716176) (lf 16712114357) (lf 131956025983066))) (node (node (lf 92919001325703) (lf 16443187381) (lf 136904298930329) (lf 3342667)) (node (lf 15944596496403) (lf 47834058006599) (lf 893029) (lf 119857237147676)) (node (lf 53328528793625) (lf 1679501) (lf 132507057627309) (lf 15033172026)) (node (lf 32438747504683) (lf 133605092909203) (lf 4722911483303528431672) (lf 133056342933606))) (node (node (lf 13624500363) (lf 35737953542169) (lf 15101288653) (lf 3342709)) (node (lf 118207768879239) (lf 1035945575462789254) (lf 1044962122311188646) (lf 15435874334)) (node (lf 123705863938193) (lf 53331750412365) (lf 4722875450107926020144) (lf 16241279040)) (node (lf 3288702989) (lf 16443449557) (lf 13946292525157864652858) (lf 3288702989))) (node (node (lf 113809185431691) (lf 67624059232283) (lf 6510338139) (lf 113259361976336)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 136904835670185) (lf 14362632278)) (node (lf 1482915) (lf 123709085573321) (lf 134706483716275) (lf 128656685744206)) (node (lf 495422350444249102) (lf 118211661586583) (lf 8658034801) (lf 495422350444249102)))) (node (node (node (lf 13355786375) (lf 1089970077883973778) (lf 119311441764505) (lf 3326247)) (node (lf 1204243) (lf 576496490189815840) (lf 15101206689) (lf 126454038577176)) (node (lf 12684894365) (lf 1679437) (lf 1941613) (lf 15033172014)) (node (lf 7046897705) (lf 63228026216531) (lf 8121147495) (lf 126458870415456))) (node (node (lf 756688309946753158) (lf 1515699) (lf 9150593986187708924056) (lf 3318163)) (node (lf 99516339658901) (lf 118211393167559) (lf 65427989127239) (lf 131951865233436)) (node (lf 18143888220177) (lf 4058707078566841499718) (lf 7584211023) (lf 16107044922)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 136904835801273) (lf 136355146301546))) (node (node (lf 95117487743115) (lf 66524816023577) (lf 14698586269) (lf 3342711)) (node (lf 963853893275631750) (lf 5973352521) (lf 66528037642343) (lf 16643981342)) (node (lf 123156108116112) (lf 62128917192783) (lf 132506789224625) (lf 14630469699)) (node (lf 12684992683) (lf 16443416725) (lf 16376496316) (lf 12684992683))) (node (node (lf 113259362508938) (lf 549472143847800858) (lf 6376087639) (lf 126453501706256)) (node (lf 1269787) (lf 50033081294923) (lf 1117024664621220008) (lf 15435874339)) (node (lf 98967590600866) (lf 123709085573265) (lf 134156727894194) (lf 119861129461846)) (node (lf 35737416622121) (lf 118761685827734) (lf 8657969217) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7a3e3c3b307f1 0x148a3e4c67d040a 0x81c38a47cb896e 0x80c33947cd840a) (w 0xcfa3e7c7cd0cde 0x1f461af853f08f6 0x1f4e29e853f0ee9 0x131e0b08167098d)) (q (w 0xd3a3eac2ef0565 0x13123ebc35305ce 0x150439147d98b3e 0x152c39347db8f6a) (w 0x7d23edc7db0a7a 0x80414f47dd80d2 0x1e7c26f87a68fbf 0x1f8e20b869e8fc3))) (q (q (w 0x1a8a3f2c2890539 0x1f9e3e187a3082e 0x1e7a3f4c04f00f5 0xa7a3f1c7b90fc6) (w 0x42c39b47eb840e 0x1fbe25584d28fdb 0x125a3f8c4290565 0x1fd609e87f388fa)) (q (w 0x19fa3fbc5d50be9 0x19aa3fcc7b506da 0x17d23fdc6db06da 0x69427f47fd8a7a) (w 0x200601083508fff 0xd44401c3290fa9 0xdd41bd82b2900b 0x202618682b2900f)))) (q (q (q (w 0x1942405c2b507cd 0x148e29186150cb6 0xa7a406c355092d 0xa2435f480f8406) (w 0x204e06b83fe9023 0x20562e885d30e69 0x205e2cf85a10f09 0x206629d85430f69)) (q (w 0x205c3dc85a70f19 0x1cac2d0871a9037 0x20164028352903b 0x207e23b847d0da5) (w 0x207c3c784830da9 0x20860de81f4903f 0x209636388238d92 0x209e09e81390cf9))) (q (q (w 0x125c2d9c5b30ab1 0xdfc1a84829853e 0x184433086229057 0x7ca10bc171042e) (w 0xbbc1ff46238406 0xdcc159482d85ce 0x177a417c2e705aa 0x1d32418c1df03c6)) (q (w 0x1582419c74b08b2 0x149c28c48358a4e 0x200e1e68802906f 0x160241cc42b0b8d) (w 0x149c28a483b8b16 0x20fe1be84a0907b 0x3ca420c6f70029 0xe24250484384d2))))) (q (q (q (q (w 0x1b5430086ca908b 0x212623e8494908f 0x1cda425c47f0da5 0x1d2a426c72d0c02) (w 0x52427c78f0c02 0x1bac00a46f98df2 0x214637e80148dd7 0xaca373c6e70029)) (q (w 0x11ac233885386ee 0xd2a42bc4a110ab 0x115c42948598596 0x216e23582b290a7) (w 0x217642b8435085e 0x11ac42fc4670565 0x1fc620f87f090c3 0x44a431c8490e99))) (q (q (w 0xaca089c115001e 0x84c13e411586e2 0x219e23082b290cb 0x5c431286630c25) (w 0x1e042d087a690d3 0x1bde37b817e90d7 0x1d0a436c6290555 0x1b7a437c7330b42)) (q (w 0x1b3a438c6d10b42 0x1862439c6db0a7e 0x18cc305c1710c16 0x1712115c2ab0456) (w 0x11e436a46198b16 0xed41fe4875890e 0x21e6299856090ef 0x21ee3ac859d0ead)))) (q (q (q (w 0x21f63a485a50ead 0x15fa291c52302e1 0x12ac28b487f8b16 0x220e1c488609103) (w 0x17ec36f48858db6 0x13c443048878d96 0xd42445c5c71113 0xe7c223488d8596)) (q (w 0x22462fd878c911f 0x1d62449c58b0b81 0x1e9a44ac5f70bfe 0x159244bc5f70bfa) (w 0x17e43ac48998a66 0x17ec3d3489b8e9a 0x1c9a44dc89b0c02 0x1ea44ec72309ce))) (q (q (w 0xd441a5889f80a2 0x228e19582b29143 0x17543ca48a58696 0x2292453c8150e7a) (w 0x122436348a586e2 0x212c36848a98e32 0x121c241877e9097 0x14ec36c484b9096)) (q (w 0x152436748ab8db6 0x151436c48ad8dae 0xa2435d48af8d9e 0xa243a048b18e76) (w 0x15343a348b38d82 0x1b7c241879a916b 0x21a64348262916f 0x5245cc6e30029)))))) (q (q (q (q (q (w 0x11f436846f38de6 0x1b5a43ac8750f02 0x1b6245dc79f08fa 0x1e8245ec6dd094a) (w 0x22f423e87a5094a 0x1bf423e86c4917b 0x1ae4081878e8dfb 0x6460b48190917f)) (q (w 0x23060d081a50acd 0x15942b182f109f9 0x150c29e87ba9187 0x169c2d1878a918b) (w 0x1b5c08086ba918f 0x17e43e148c98e76 0x159a44bc8970f46 0x1c9a465c2ef05ea))) (q (q (w 0x1c92466c7bb0a8e 0x233646685410a76 0x233e02a85190961 0x234638d840b0e55) (w 0x234e38f85470f41 0x23561bc84e905f5 0x7ae0ef81eb0a31 0x235e15782b1072d)) (q (w 0x16da46cc2cf06a1 0x137c2a948db881e 0x237e0d3820c91bb 0x155a470c1af05f5) (w 0xd42471c36d040a 0x6f40fc48e586aa 0x23a6330860291cf 0x23ae0b880070c22)))) (q (q (q (w 0x7d2476c1810995 0x23c62f988ef8402 0x180e3028603000d 0x155a302c2e705ad) (w 0xa41a848f386da 0x23de1aa855691eb 0x18161a98605069d 0xa6a47cc1b504fd)) (q (w 0x7ec14e48fb8252 0x23fe141829a91fb 0x1432480c1fb053d 0x6f43954903894a) (w 0xde415949058e86 0x840548014920f 0x12be0b784ae9213 0x242e02980550a39))) (q (q (w 0x1472486c31106a5 0x145a487c04f00a2 0x11f436749118a4e 0x122436a491388f6) (w 0xc44489c9130ee2 0xa2414d4915903e 0x24661018558922f 0x155a48dc06703e9)) (q (w 0x1174433491d8a3e 0x1bf637e8014923f 0x24863f880d307f5 0x248e38f847d0d8d) (w 0x1b62492c2bf123d 0xd42493c7a108fa 0x13a42b0492986f2 0x24b61b684989257))))) (q (q (q (q (w 0x18ea497c2830539 0x16da31dc6290cc2 0x198431a49318b0e 0x214e22a88528c6b) (w 0x16e2499c31108a5 0x804341493589ba 0x24e610189378e4e 0xaca49bc7cf126d)) (q (w 0x10041fe82bf0836 0x24f623e86ca9277 0x24fe21082bf07fd 0x114a4a0c3cf0565) (w 0xb2c1a949438766 0x251e22b82b2928b 0xaca4a4c04d069d 0x120c365494b857e))) (q (q (w 0x253e1ea82b2929b 0x2546198882d07fa 0x251a49ec93d0e99 0xafc1a5494788aa) (w 0x255622c874a92a7 0xb544abc2e907f9 0x200e40183fe92b3 0x15842b281ab09f9)) (q (w 0x106c21082b292b7 0x257e0f2829292bb 0xc724b0c2cd0801 0xba44a749638656) (w 0xaca4b2c40107fa 0xba415949678866 0xab415888a492d3 0x25ae0bc8272914b)))) (q (q (q (w 0x1d4a4b6c32b12b9 0x25344aa496f8a32 0x8440bc820e929b 0x84603681f4841f) (w 0x155249ec94d1279 0x6bc27d494d89be 0x17024aac5c10b8a 0x128c284497187b6)) (q (w 0x25d61bb811492e7 0x524bbc37d0695 0x23a4314468d8d1a 0x52314c2ab000e) (w 0xe24159417382e6 0x25e619884a091d3 0x1ad24bdc20503ed 0x1c724bec77f0212))) (q (q (w 0x1c7a4bfc71b08fe 0x125a4c0c71908f6 0xecc1fe498386da 0x204e3f88812930b) (w 0xeb44c3c3db0af9 0x262e2f0829a9313 0x124a4c6c3110695 0x17b42f0898f881a)) (q (w 0x13dc21385c09323 0x17040d785c49327 0x255e4ab8400932b 0x17543e083b30f2d) (w 0x17a41f549978b9e 0xcac22949998bda 0x26762ce85f49337 0x18a24cfc5d5111d))))))) (q (q (q (q (q (q (w 0x13624d0c2ff0606 0x15f24d1c2f105ce 0x40413f49a58956 0x26a621183fc934f) (w 0x16d24d5c5ff0be9 0xd7c1a049ad8b0e 0xbb402149af8a7e 0x6b60d689b1803e)) (q (w 0x11224d9c4e70acd 0xe6c31449b58216 0x10bc15943a18742 0x13742b3442f886a) (w 0xa7c2dc862983f6 0x10b44b349b784be 0x23a61c188e892cf 0x174418081030891))) (q (q (w 0x26ee180850c9373 0x26f6064840d07d9 0x26fe333812d0d11 0x27404c801b0085) (w 0x270e16584009383 0x27161a880231141 0x17d24a4c0551291 0x97c2dc49c78a9a)) (q (w 0x272e2cf85f49393 0xc2c4e6c52d0a29 0x27461af8552939f 0x274e2c382130b01) (w 0x17dc4eac5270e4d 0x276626f89d093af 0x276e0c684eb09a9 0x1f6a4eec4170925)))) (q (q (q (w 0x6424efc5f50a4e 0x4dc34749e18342 0x277e2ea89de93c7 0x1c8c4f2c5490be9) (w 0x277e4ef871293cf 0x1a3a319c6330555 0x12ac4c349e981ee 0x27b612683fc93d7)) (q (w 0x27be2c6841d0b02 0x277e363848313bd 0x27c639587230b3e 0x1f6c4f9c4df0fb1) (w 0x36434749f58e4e 0x27be4f789f093ef 0x12524f8c9f50e45 0x27bc38e49f586aa))) (q (q (w 0x1b1c09b849293df 0x100c21889f98d1e 0x25542ad85c093f7 0x25524fdc58d13f6) (w 0x1c7a4fec42d12ee 0xd2c2c689fd13f6 0x1f6c46e49fb85ae 0x149c1aa87230e4e)) (q (w 0xb5c1a5872b0a3e 0x23764f7897f13f6 0x27544ecc54913b1 0x107438f872b0a3e) (w 0x1c8c15883f912ba 0x27be3fb871293ab 0x120439185490fed 0x1c6c39185a70e26))))) (q (q (q (q (w 0x237438c82d513aa 0x128c26248dd8e3a 0x237622e88dc93ab 0x261a4fdc7db0be9) (w 0x237646e89fd8a1e 0x1b1a4ffc10904f9 0xa41fe4a018206 0xd541a54a0387f2)) (q (w 0x281e0a78492940b 0x28261a780250695 0xd4a505c355091d 0x28364b082cd0042) (w 0x1c6438f89d90e55 0x280c506895d083a 0x169c4ef49d98562 0x1c9c4ec871b0e46))) (q (q (w 0x147c39188dd0a4e 0x124a46ec9fd0e3a 0x117446e49d98292 0x277e1be8a0891bb) (w 0x1c7a46ec9eb11b9 0x1c9c4aa85fd12ce 0x16342be84ab0a4e 0xac446e89d70e56)) (q (w 0x280c16a83f891bb 0xd2c50482d693af 0x27f61af855693d7 0x124a507c403091d) (w 0x108c4aa4a118806 0x285606483ec9427 0x237450bc52d0565 0x2866085844691bb)))) (q (q (q (w 0x11dc50dc7130d8e 0x287e136868e943b 0xf9a4e8c5fd13a1 0x4c424a4a218572) (w 0x289619a82b29447 0xd8c2a94a278752 0x28ae20783e69453 0x2502516c2fd0889)) (q (w 0x124a46ec8dd0a5a 0xd7c2474a2f91a2 0x286a519c7191463 0x171a50dc5f10bd2) (w 0x28d627784d50346 0x135251bc23f0afd 0x15fa51cc4ef031a 0x287a51dc58f0436))) (q (q (w 0x18b41554a1f881a 0x16b62d685528c5b 0x134c26a802b05a5 0x28fe16784da947b) (w 0x1ffe26987ff09b5 0xd42520c4e70b81 0x283c4eb4a438046 0xcc41a74a4586be)) (q (w 0x291e1858519009e 0x291c2c588310389 0x291e18585190dc6 0x34c4f1c9e30d8d) (w 0x1c52524c6e3002a 0x23745234a4b82a2 0x293617e8518948f 0x11cc35581430925)))))) (q (q (q (q (q (w 0x275c201842b0d1e 0x291e1598477148e 0x248c1fe81311421 0xd3c4a489090d8e) (w 0x2912484c48b0dc6 0x1aac48487191302 0x266c18784630662 0xacc2458a470e3a)) (q (w 0x162c50949098e4e 0xa02484c9090e3e 0x4c424949818216 0x291e430871e948b) (w 0xd404a4a4f8bfa 0x294e18589ea94a3 0x1c7a52ac2b312ea 0x100c4f5897f1466))) (q (q (w 0xcac198891f08d6 0x2424159858b12aa 0x13ea484c727149e 0x86c2c0497f834a) (w 0x9b421e4a338b1e 0x100406c843e949f 0x18c41554a5787f2 0xd4c1ba87e88c63)) (q (w 0x128c3ec82b50696 0xc2c50685190a2a 0x1f6639582b311ba 0x17dc25189ad0af9) (w 0x1c9c39184df0b3e 0x100c2fb848e935b 0x1f6438c89d706be 0x137c3ed871f08ee)))) (q (q (q (w 0x1c8c39389090e56 0xcc44f547d990c2 0x26b44f84a598616 0x234452c87190572) (w 0x26b638d872b0e46 0x137c2cf85f70b69 0x1f644d68a468b6b 0x2424159891f0e3a)) (q (w 0x24260a787148fb3 0x13924d6c42b13f1 0x132e26284cb0332 0x105c1fe80d30d1d) (w 0xdcc4ad44e58806 0x1584279817e948f 0xcac198822f03d6 0x29662c585810bbe))) (q (q (w 0x1b8c52c833112b5 0x1b8e3ec82b311ba 0x15923ecc06b0681 0x1ac1a14a5983ba) (w 0x18ee31d82aa94b7 0x171252ec13d0e29 0x292c24a4a5f8862 0xd541c08a618cde)) (q (w 0x1c4c2ea89fe94c7 0x177c23882830d56 0x26d62ea89b494cb 0x1122533c2b90989) (w 0x1b8a534c5d50212 0xae44f84a6b8b22 0x29b62cf89fa93e3 0x84c37188dd14c9))))) (q (q (q (q (w 0x1c72532ca6b0b02 0x1b8e3718a6508ba 0xc6a4f8c9f10e45 0x299628b851500ae) (w 0x29ae38a825f13ed 0x1282537ca230d55 0x261c4514a7187aa 0x237437184ab0a2a)) (q (w 0x228e16583f88dc7 0x1582539c2b50fa1 0x40c2234a7589ce 0x12b60b784ac94ef) (w 0x12c210fc16d043d 0x5ac0e244b182de 0x71e0b581c6838b 0x72a0e4c16b0391))) (q (q (w 0x12d427041cb82d6 0x1fd630087f489c3 0xc12183c2a3060d 0x58c0e043058546) (w 0x138e25a84e28383 0x61a25cc4b90b11 0x12dc292418782c2 0xe9615283a48a4b)) (q (w 0x129a0c4c1610311 0x59c25444a782ce 0x12a616088d482cf 0x85a2c4c5fd1305) (w 0x5bc467421782ca 0x235615189a0919f 0x26f24c1c6010925 0xa941d049a188fa)))) (q (q (q (w 0x26f623b84468743 0x20a252dc48914b5 0x17f449648298bf6 0x181e303800694f3) (w 0x5c2003c609000d 0x184c0b846098c22 0x184e30a81708c23 0xaaa0b8c61702e1)) (q (w 0x18bc15546158c56 0x185e32e85a88557 0x16a2315c65f0b51 0x19942eb45a98cb2) (w 0x18be33086408baf 0x188230dc6610c35 0x19842d446218cc2 0x184633186108b53))) (q (q (w 0x184a30ac6630c29 0x196c31646138cb6 0x190632a86428c5b 0x1832155c6550555) (w 0x18fc307460d8c7e 0x181e31f86068c1f 0x187a318c63f0c61 0x189c003461f8c4e)) (q (w 0x5a60b48014800f 0x520bbc1770029 0x5ac00a416f82de 0x5b60b6801482d7) (w 0x520bac1750029 0x1b1400a46278dde 0x190e38080148c7f 0x5232ac70d0029)))))))) (q (q (q (q (q (q (q (w 0x1c4400a46598e12 0x197638280148cb7 0x5fa00ac66d0029 0x440bf400d801a) (w 0x4e009817e8023 0x59a0bfc2a7094d 0x12cc0bf4167854e 0x59e259816682ff)) (q (w 0x26d2253c47b135d 0x1504311465f8906 0x198602988ce8c47 0x1452331c47f133d) (w 0x13c45c46658656 0xad41a5466d869e 0x1bbe19589408d8b 0x5b2380c4ad0af9))) (q (q (w 0x17d2382c011001a 0xcac1a747098a86 0x1c4612f89168e1b 0x1aaa467c5d10be9) (w 0xc04222499f8212 0xef4059857e935f 0x29ee299895a936b 0x15f253ec30913d5)) (q (w 0xf3c4c34a7f8b16 0x15fc1e885849503 0x2a162a288ce9507 0x17d2543c8cd0be9) (w 0x14418e4a898a8a 0x2a361a8834b1517 0xa6a19fc2b5067d 0x2a243924a8f84be)))) (q (q (q (w 0x2a4e2c68a409523 0x112254ac3a91145 0xd8c3ec4a979402 0xc0442c87188fb3) (w 0x23344674a9985fa 0x24042b24a9b8e4a 0x4c00688b89203 0x147c4b94a9d8022)) (q (w 0x36c06e88b8953f 0x3244cc85f49543 0x2a9627388789547 0x17d2553c4a50add) (w 0x2aae2ce8aa98b9a 0x223a46ac3a311a9 0x29dc3634aad8b9a 0x2ab65008aac94ef))) (q (q (w 0xd42557c109088d 0x2ac6028800905ae 0x154a559c9eb063a 0x14fc2fa45538a3e) (w 0x29ac12f89e8956b 0x1caa4f4c71504aa 0x161c2b74a6b933a 0x2ae65108722956f)) (q (w 0x138255dc52714c9 0x2882270c6110c92 0x14445c4a21873e 0x2afe55a8726957b) (w 0x17d2560c255053d 0x35c45c4ac38b9e 0x167454449219242 0x2b1e1198a9c958b))))) (q (q (q (q (w 0xff2564c2470b89 0x173455a4acb8732 0x1112567c59d159b 0x942004ad18b9a) (w 0x2b56516851495a7 0x1c5456bc1491305 0x11cc56dc6ab15b3 0xe9631d83a495bb)) (q (w 0x299231dca310e4d 0x1caa332c8dd0cca 0x17345354adf959e 0x2b8652e86c694d7) (w 0x2b9638f8ae38926 0x2b9e23884730565 0x2bae0988ae98d56 0xa0c4f4823b0bbd))) (q (q (w 0x2a7438a829d053e 0x19bc0fd820b0412 0x12541aa83610aca 0x27a657586c68477) (w 0x1124363810315d1 0x149c4f4823a95d3 0x14fc2a287270e4a 0x234438e87191556)) (q (w 0xe64222423b8e56 0x147c2d685f495db 0xe6456a45ad86be 0x2ba256ac6e30956) (w 0x2b5656a87250602 0x2ba62fa859f0e46 0x15f2577c71d0b5a 0xc042c883a912e6)))) (q (q (q (w 0x237429987250566 0x2bbc3938ae90a3e 0x1c4a4b9c71d0e32 0x1c744b98ae98baa) (w 0x8ec394872b11a2 0x1996255866492e7 0x15242a287230e4a 0x1ca44b98aef8e32)) (q (w 0x8ee38f8ae50476 0x286a4b9c60b0ca5 0x82454e4a1b8732 0xacc2018adc95e3) (w 0x8ee11d871f07aa 0xffc1fc80ad0781 0x12bc57ac2c515e7 0x149c15682af14ca))) (q (q (w 0x2344201848b0476 0x2be627484d295ef 0xcec57b4afb858a 0x4a424a4af78882) (w 0x1514392856915ee 0x54c54b86aa95ef 0x158433784e90476 0x2bdc1aa833d06c2)) (q (w 0x1104245833b0a4e 0x15243918adf0e4e 0x1a3c53585450e4a 0x111a19ec72b082e) (w 0x13a411d4af78732 0x124c1aa81290ac2 0xcec293848b091e 0x1c8c56f87270882)))))) (q (q (q (q (q (w 0x29ac2a287250a92 0xb14269423b867a 0x16b629f85ac867b 0x29ae11d8ad50e51) (w 0x29ac56ac2c507fd 0x2afc2cf872301b2 0x1a3c46884030b5a 0x16b6393872b082e)) (q (w 0x158256fc4ab15f5 0x1c8a57ec2eb05ce 0x17d42a48aef15be 0x1c942d684410676) (w 0x8ec39488d11512 0x1594178856295df 0xacc1d483fc95ff 0x1ca456a80d90a66))) (q (q (w 0x1c8a580c0d90e46 0x2bbc2cf8b0114d6 0x1cac20b868f0b5a 0x29ae11d840311a2) (w 0x2c045358afd07fd 0x100c577859f01b2 0x105c347823b11a2 0xaca11dc5ad0e56)) (q (w 0x8ec57145ad8a66 0x29ae25585148477 0x2bbe2c883a90af9 0x1362580c0d907fd) (w 0x164c2bf4b03858a 0x1c52583c21b160b 0xeb43714b098292 0xc3c28a4b0b8566)))) (q (q (q (w 0xcbc04a4b0d8a52 0x292406b89e2865f 0x2c3e1da88b89493 0xfe2588c60b0c99) (w 0x4f414d4b13858a 0x255c12884d8962b 0xfe258bc2c509d2 0x1b8c16287ef05ea)) (q (w 0x2c6e1628b009633 0x77c0e24b1d923e 0x2bf449083fa963f 0xc3c18b844d123e) (w 0x149c58e84af0a2a 0x1a3c46884031522 0x1c743958ae3082e 0xb144f349218476))) (q (q (w 0x24841d983f9123e 0x8ec38e88d10806 0xb1448f492195c6 0x4c423286aa963b) (w 0x43c4a14b218d8e 0x24864908abe9647 0x1ca4592c0d91309 0x105c34789210b3a)) (q (w 0x1c74571840311a2 0x6ca11dc72b0476 0xbac26a49218076 0xd7c24b4b2789b6) (w 0x291652286c69653 0x2b6a595c2550535 0x15f256dc8d108ca 0x2ba438e4b2d8bb2))))) (q (q (q (q (w 0x2b6e11d8adb165f 0x12ac535832b14c9 0x2cce16883fe9663 0x100c59acafd07f1) (w 0x174c3928ad90a4e 0xd7c51186c695b3 0x11943558ad90e4e 0x173c39483b3123e)) (q (w 0xbbc17a88349447 0x2cd62938b3515b3 0x2b6c11d8a230e25 0x2b6e2ba85de9447) (w 0x8ee11d8a23165d 0x288e06b80d31171 0x2992597c0bb0169 0x2b143954adb95b6))) (q (q (w 0xc6c00783bc958b 0x2ae61cc8ab8966f 0x2ce615782e715e5 0x272a57ac2af15e9) (w 0x2b644224b3b8a7e 0x108459c84a0967b 0x1aac38e8aad0e36 0x1c7c430846f08b2)) (q (w 0x1c9a556c7290476 0x13a42574acf959e 0x2cfe293883514ca 0x116438e85cd1589) (w 0x2b16394823b0e3e 0x2b143928b3f159d 0x11ac22c849f0e3a 0x1c7c19d8aad10c2)))) (q (q (q (w 0x2ab639587290476 0x1c942e88301152d 0x1c7423786ab167a 0x8ec38f886108b2) (w 0x1fbc59d8722958b 0xbc41738a850e4a 0x116438e872b0942 0x8ec38f8aad10c2)) (q (w 0x61a567cac50e4e 0x191413080cb0c3e 0x59c2dc84c907da 0x1c8c4f884df0572) (w 0x15a439585010fde 0x2a44393853f155a 0xba417a871b0d1e 0x2b3c2018421086a))) (q (q (w 0x2b1411d871f10c2 0x1c7c22c871d15d2 0xc043ec40cb8476 0x1fbc33786c70e4a) (w 0xb1425082f10716 0x167c40e87230842 0x2b14393853f0196 0x218439584590e3a)) (q (w 0x32e11d871f155a 0x1c8c39284e91069 0xd020c3c5490a8a 0x61c39342618602) (w 0x16842fa41878a7e 0x218424f81870e56 0xfb611d871f0196 0x32c24f81870be9))))))) (q (q (q (q (q (q (w 0x61e11d871f10c2 0xb141fc839914ed 0x1c6c0c3859f0e46 0x1274430872b07da) (w 0x1c7423786ab0196 0x32e11d871f08b2 0x32a0c3c937053d 0x1c7c22c871d15d2)) (q (w 0x117c15940cb8476 0x168c2fa423b88c6 0x125222fc72307db 0x187e393849d86be) (w 0x191639185a313c9 0x2bfa3ecc2c707fd 0x20d247ec52711fa 0xd541af872709e2))) (q (q (w 0x27c612285c693cb 0x2bc41c94aad89aa 0x2b162b18561034e 0xaca567c5290a29) (w 0x10741594af189e2 0x100c3fa4b3b884e 0x2d0627684d28feb 0x2cca19ec4ed0679)) (q (w 0xba451e4b4381ba 0x10c41594b4589a6 0xcc43ea4b478872 0x14a42b047d587aa) (w 0x2d2e0d38a9c9693 0x20325a6c24707fd 0x139c56c856115d6 0x29ba406c4030a4e)))) (q (q (q (w 0x29be48f846513ca 0x1b1c38f871d0196 0x2c3e58783f895d7 0x135e1ff824909ad) (w 0x2d3e2cb82670b85 0x13b416284d70b8d 0x168c38d87231676 0x247c23085f50b4a)) (q (w 0x2bac39284b10a8a 0x135e38e87290196 0x1c724e6c30f1399 0x1c94363871f14de) (w 0x32c39484d70b96 0x247c4f2848e89af 0x1c7422c84d693cb 0x29be554872889af))) (q (q (w 0xe642218a7307f1 0x29ce13385c48887 0x293252eca5d0929 0x69c54e8ad103ba) (w 0x29042b185c70b2e 0x2bae1cf852709ce 0x2afa5a8c2fd15a1 0x173406585a515d6)) (q (w 0x29825a9c72909ae 0xd541988ac5071a 0x29042b085c70b2e 0x1c7c19d852709ce) (w 0x2b3426b4ac58196 0x2d563938acd8e52 0x171a52eca5d0d8d 0x29725abc4ef04d6))))) (q (q (q (q (w 0x1c7c562872706be 0x158c0d385c6958b 0x3ea5acc52709e6 0x17341f6403b8076) (w 0x1c8c2a4872909ae 0x77410643ed958a 0xabc158885e958b 0x152429f889c96b7)) (q (w 0x2d762668514913b 0x17342d28b5313cd 0x1c8a5a9c72909ae 0xcac2fa85a316ba) (w 0x2274175885f0a5a 0x110457987290b9a 0x1c6c1f68b5b09ae 0x20d242fc0cb16a6))) (q (q (w 0x217c5aa8b5d91d2 0x218242fc3ed16b6 0x168c3918b5595ea 0xfb45a9871b10be) (w 0xfb626b84410e52 0x1c9439485cd1511 0x2a7242fc3ed09ae 0x1112544c28f0522)) (q (w 0x139c39384490886 0x16942d1871b0e46 0xc0439485cd10be 0x1c7c26b83ed0e4a) (w 0xd5419f44438196 0x2a7429c856109a6 0x1654159859716ae 0x1c540a7861f0b82)))) (q (q (q (w 0x1c6c57a826d0d1e 0x11042e3885f0b4a 0xc042a284b10e52 0x1c7c26b83ed0e4a) (w 0x173422f84430196 0xfb439285450e52 0x13b4430433f89ae 0x16945aa871a8887)) (q (w 0x135c220872910be 0x1c942a2845f067e 0x1ca426b85cd07da 0xfb61ce88d4867f) (w 0x260a22fc4e70c75 0x100c22f45398806 0x187e19f80cb0e3e 0xd541af88790e4d))) (q (q (w 0x2cec38f861f141e 0xcfc39485a50e36 0x2034393461f8196 0x1b1c19f80cb159a) (w 0x1ca426b85cd1522 0x288230fc71f0c3e 0x187c322463b8b46 0x187e39484d70b9a)) (q (w 0x16942e6889d0be9 0x32c30f84230e36 0x191626b8729067e 0x173455f88e91691) (w 0x1c6c2d2896716b6 0xcfc065861f0846 0x2a4432284d70e52 0x187c211871b0b4a)))))) (q (q (q (q (q (w 0x1ca426b85cd067e 0xfc4371433f8196 0x1fbc25582e9168a 0x187e17583f889af) (w 0x28741cc86458dc6 0x163c539480d8bd2 0x1594104866e90bf 0x191246ac35506c2)) (q (w 0xee42c24a1d8766 0x2ab62558aac9443 0x286e17a8a1b0dc5 0x11cc389899f1379) (w 0x2cec21386e30732 0x135c39185a70e36 0x1c4e2f4833b1436 0x1c7c389880d0b81))) (q (q (w 0x13b4332480d8b16 0x169c406871a8ccb 0x1c4c2e086650e46 0x162c38f833b0882) (w 0x1c6c2d387228e27 0xbd421387ef101b 0x13b4406499f85d2 0x247c4cf85c1143a)) (q (w 0xcfc2c587130e3a 0x117c39147138196 0x2036576857c88bf 0x27e24cfc14f1305) (w 0x26b24dec5c304da 0x117a50dc0cb0806 0x162c20189bd0b4e 0x286c38d80cb067e)))) (q (q (q (w 0x2c24355445f8e3e 0x154c2ef49bd9512 0x154e1af8495137a 0x170426e89950bde) (w 0x286e065833f0b16 0x1c9c27384ad1019 0x1c9418085e91436 0x32c19f858b0b82)) (q (w 0x1c4e389871f08be 0x247a406c4611675 0xcc41594a1b85ea 0xecc30f891e943b) (w 0x2a26276891e8c3f 0x187c38d85a70e46 0x1c7422f858b0b82 0x117e065833f0e26))) (q (q (w 0xcfc19d84d713cd 0x26b438f44d788be 0x1b8a30fc0cb0806 0xcec17a86651572) (w 0x135a332c71b0806 0x32c22f866515d2 0x135e220861f067e 0x1c7c26b89e50e39)) (q (w 0x233a26bc0cb0806 0x135c392854508be 0x82c1378a9c89af 0x15842b3868f0a6a) (w 0xd84393866f1212 0x123c249835506be 0x100c38f8a1b0b86 0x1c74065833f0b16))))) (q (q (q (q (w 0x9bc4f144d789ae 0x14ac5a5461f953a 0x1c7a332c5610ace 0x227426e89950aa6) (w 0xcfc26b858b0b82 0x14d42ef45538196 0x187e30f89bd0e27 0x2b1a22fc45f1521)) (q (w 0x235629385df11aa 0x247c38e85d108bd 0x187c24a88d50e4a 0x1c7c2a9872709e2) (w 0x162c2e285c1132a 0x117e065833f09ae 0xcf226bc9b50af9 0x29dc35545538956))) (q (q (w 0x117c22c871d08de 0x162c2e086450732 0x32c19f88610866 0x18bc304464588be) (w 0xa34145819502ce 0xa6c14f84c9098a 0x1c6c15c85a70e2a 0x15a437087210c8a)) (q (w 0x171412a889d09ba 0x128409484ed0e46 0x1704178846f0d56 0xcfc43084330b16) (w 0x2ba4280845f0196 0xa2e22f84590e3a 0x171414584ad146d 0x10cc2c585c109da)))) (q (q (q (w 0x32c19f845f10c2 0xa2e17e86c48197 0x1f6a19fc04f0389 0xc2c42c84af159e) (w 0x2334273872288bf 0x2a1a264c7250a86 0xb2c269464589ce 0x1b861cf83e68d8b)) (q (w 0x22761a582e913d5 0x2424347843913d1 0x1c7c46ac4030926 0x26d621c891e935b) (w 0x235a4dec30b0565 0xc541a5835300ee 0x290412484db0962 0xffc1e88aa10b8a))) (q (q (w 0x1c8c45182cb15e6 0x1ca42d285a30e36 0x27960f181c493c7 0x1c8c4f3c4a50989) (w 0x29de1a58859056a 0x2a1e1658aa107fd 0x2006166880107fd 0xacc548c59512a9)) (q (w 0x145429685271543 0xd2c42c82bf095e 0x2afe23882b29573 0x712563c2af1521) (w 0x159428b8acd83ba 0x2a1c25787db0a4e 0x1c8a543cab9062a 0x12c426485430d8a))))))))) (q (q (q (q (q (q (q (q (w 0x29bc5438ab98e4a 0xaca543c0cb0e32 0x278c5374b4987a2 0x32c38c89ad0882) (w 0x2d4e1e78af29697 0x22e25afc2cb1601 0xd4a5b0c07900ee 0x290446b8b61145a)) (q (w 0xe6457983d10756 0x173422088a30596 0x298c38c4b638e52 0x2a1c5b187db0196) (w 0x1c7c065871913c6 0x2a1e5a589ad0882 0xc1643686350609 0x2afa31ac5950565))) (q (q (w 0xc1435582c1063e 0xbf40248a010696 0x1c5c3908445088e 0x1014024c5010e32) (w 0x17341cf848f0812 0x124c16089e8860b 0x12417e84050696 0xc141b58719088a)) (q (w 0x17340658aeb0e4e 0xd5452e4049873e 0x2a1c38d87290092 0x712024c71f135a) (w 0x14542b281dd062a 0x32c38c85270a2e 0x298c53787db095e 0x278c53780490fb6)))) (q (q (q (w 0x26b406587190882 0x10341f340498e3e 0x134c15a826d0d1e 0x13242a185c70e46) (w 0x29bc02487250962 0x278c543871b073e 0x1c7c06587190882 0x27d2024c9ad0e52)) (q (w 0xc4c347834b1212 0xed41ff88b901b2 0x1c8c45182cb1686 0x1c642d285a30e36) (w 0x2d8453043058196 0xc441a5835306aa 0x29da222c0cb0e32 0x1374484830913ea))) (q (q (w 0xcf4362868f0566 0x1c942588ab916be 0xb2c1da83a7088a 0x1ca4182871b1146) (w 0x247a264c0cb0e32 0x1c86188834b0582 0x247c4d184ed13e1 0x1c7406587190e42)) (q (w 0x171a390c9ad0092 0x1916347864504da 0x278e39285cb081a 0x278c24989090c89) (w 0x1c8439285cb060a 0x26b4394871f0992 0xd3a264c0490e3a 0xbc42e0433f867e))))) (q (q (q (q (w 0xcfc322c91f0bb2 0xc4428a851d03c6 0xc4c15a8b0e867f 0x20042528a77098a) (w 0xe6449283f88e43 0x13742e085870ade 0x12942e58ab90e42 0x1252390c7290e4a)) (q (w 0x292424949e39642 0x278c1aa872093d3 0x32c38c871b067e 0xcfe394871d060a) (w 0xbac390c5d90b81 0xc4428a89eb0696 0xc4428a8645095e 0xc143844645895e))) (q (q (w 0x191439487250b96 0x1c8c257833f07c2 0x132406587190e3a 0x1264d6871f0092) (w 0x21644008abd06a1 0x2f411e43058596 0x8f63ed8aa8817b 0x27e219fc7090e45)) (q (w 0x216418584c98fe2 0x191620180cb0e32 0x100c384c80b0695 0x1c6c1cf8a2d0e36) (w 0x1cac2ce871f0c8a 0x173406587190092 0x2b41ff480b8e52 0xc1645182cb060a)))) (q (q (q (w 0x23441cf8a2d0e11 0x1c7c40583050e36 0x1c64024872b0b3a 0x1c2639485cd0196) (w 0xd4a405c355141d 0x235c1d58b6116a2 0x228c165839915e6 0x123a46bc71d0e52)) (q (w 0xd5440588d711a2 0x1c7c06587190e12 0x1ca2384c71d0092 0x1c2411e480b9556) (w 0x1ca4024872b0b3a 0x282c322423d8e3a 0x2d4c45146458806 0x32c38c82cb0c8a))) (q (q (w 0x100c22f84c88c8b 0x1cac201880b1416 0x2bca22fc0cb0e32 0xd3a264c2af057e) (w 0xc5428e8709809e 0xff427289e89017 0xacc40588b90756 0x1cac400895b0a52)) (q (w 0x117c25780cb0e32 0x191422f84c914c6 0x117e38e80cb0e32 0x117c272c8d115c5) (w 0x8f6024871f047a 0xc4422fc9250695 0xfe405684448c8b 0x1f5448f82bf105a)))))) (q (q (q (q (q (w 0x111606587190c8a 0x23442328a450d55 0x8f4024871f088a 0xffc511868e847b) (w 0x2b3a222c403082e 0x200445c46458616 0x2bb452b48d79016 0xbd4028831d0562)) (q (w 0xc1442c83511532 0x1ca439285cb0092 0x8f425886c50596 0x26b638e80cb0e32) (w 0x26b41aa848f0e3d 0x105c4fb83fe935b 0x36c4e149e38806 0x8c15988b9074e))) (q (q (w 0xd4417a83090626 0x282c165830510b2 0x1b1426d89e3135a 0x124395871f0596) (w 0x32c38c823d0962 0x278e1cf8a2c935b 0x12438f89ad09c9 0x1cac2ce833e89cb)) (q (w 0x139439487250b96 0x11d2024c049047a 0x88c10b423d855e 0x139617e834e8447) (w 0xaca4d6c2bf0dc5 0x22e437189e98762 0x1a3a4f8c2cf0582 0x27de48483050856)))) (q (q (q (w 0x2374159830b14d5 0x154e255855315de 0xdec2158a950565 0x27dc337868f06ea) (w 0x253a4fbca4b1212 0xbd446b49f98656 0x1fbc3ff83b705e2 0x235e16584ab1632)) (q (w 0xb043f782f10695 0x12ac18889cd1616 0xd544fb84949417 0x2b2c22349f7860a) (w 0x288e175834a941f 0xff2522c315069d 0x15f2524c3b701b6 0x26b41fc4a5d8b1a))) (q (q (w 0xbac5a6871a935b 0x171439189550b4e 0xf3c26b4a618b82 0x12ac2a98a0b134a) (w 0x27bc38e45538b16 0xbc41a5831113df 0x1f6c4aa8a6105d6 0x170406587190aa6)) (q (w 0x2b9420180490b16 0x27dc38c4a0b8e56 0x2b94201871f0196 0xffa4fbc0490e56) (w 0x12b4175857f0486 0x287c38d89f712aa 0x162c2e085c50e3e 0x1cac57284030092))))) (q (q (q (q (w 0x2d7c39149f79416 0x235c54d4a0b8b3e 0x282c16587c70e3a 0x16ac46884170d1e) (w 0x235e06587190806 0x1c644d683b313dd 0x282c2fa49ef8196 0x16ac46884170d1e)) (q (w 0x1f6c06587190806 0x24943e34a1f91ae 0x1c742e88a1e94c7 0x1f6c4f7872514c6) (w 0x23443478a0b11ae 0x100c4fb85ab082e 0x1c7c065871915ca 0xcb42b048d78092))) (q (q (w 0x27be1b984e710b2 0x241a4fbc30b0695 0x2004336490786e6 0x2374159851906e6) (w 0x19b64d683b70752 0x2ab24a9c37912a5 0xab45294a0b89ce 0x171c2c78664943f)) (q (w 0xeb42be46658b82 0x13c418a866c94a7 0xedc40086651172 0x26b41d48907135a) (w 0x19b656c894e8ccb 0x1b8a4d6c1a70acd 0x12b45404a6f879e 0x29041b982b314de)))) (q (q (q (w 0x29be2c585c109e2 0x17144ca861f0925 0x177a30fc8d50b16 0x2a7453bc56503ca) (w 0x15fc159822d0a66 0x171433284ad15de 0x17042788a41132a 0x29da116ca6f0b16)) (q (w 0x1a3c1378a9d0a6a 0x187c116871b081a 0x23542e2899514de 0x12438f872b0b16) (w 0x8b6065871911ae 0x187e45c802309b5 0xb2c42c8a8b06a1 0xab4158843a8ccb))) (q (q (w 0x235617a843a9173 0xab4537c2bf1519 0xec430f8350950f 0x191440582b313e2) (w 0x187e4ad86e30956 0xd2c02884450925 0x32c38c844586a2 0x27c657782b28dc7)) (q (w 0x2374545c533095a 0x1c6437182cb12b6 0x1b8e4fa85ab0196 0x28ba30fc5270c3d) (w 0x1002371c5ab0dc6 0xd445b083b701a6 0xb2c545895a91bb 0x187e1c0861f11ba))))))) (q (q (q (q (q (q (w 0x1aaa468c8d115b9 0x23441598b0908e2 0x292c347866f0c3e 0x1c642d586e31212) (w 0xafc222461f8196 0x32c38c861f06f2 0x2bfa222c5ab145e 0x2b84222461f8a4e)) (q (w 0x12438f88d7045a 0x8b627386c48093 0x28fa222c2b511c9 0xb3c26c466f831e) (w 0xf341e046e3831e 0xffc05688a291a3 0x97c38a48d78596 0x134c17a87fe91bb))) (q (q (w 0x24261608b4091cb 0x170a517c3330565 0x1fca51fc4ef04d6 0xb0c1a84a4b86aa) (w 0x2a661cf83ea9517 0xfe254dc81b0be9 0xd2a54ec2bf076e 0x32454c4a2d945a)) (q (w 0x132438d4aa98b4a 0x1b82556c5690b4a 0x91426c46e18b4a 0x13b455cc2c10b8e) (w 0x1c6c2d3881d0e46 0x2afe15f83f8957b 0x278c1a54acb8766 0x218421082e90e36)))) (q (q (q (w 0x32c38c8b5b12ea 0x1c7439485cd0092 0xba456c8a8c93c7 0x2bd44fd4acf855a) (w 0x2184556871d0b9a 0x32c38c89e30e52 0xb045164add8092 0x1c6c1cf85f50fb6)) (q (w 0x2ab438e85cd15ba 0x25d44f1872910c2 0x124065871916b6 0x2b763908560945b) (w 0x2b8e4308ae189e2 0xd4428b80911589 0x13d41758565095e 0x12845ae852709d2))) (q (q (w 0x2d6c4ba89e310c2 0x32c38c8a2d0092 0x2a34160833e945b 0x11ac5568a2d0e4a) (w 0x1ca42e689e310c2 0x32c38c8b5b12ea 0x1caa4f1c71d0092 0x10d4347843311ba)) (q (w 0x1c8c26f85b910c2 0x2d6c4ba8a8d0fde 0x1c9c15680cb0e32 0x1cac17482f50806) (w 0x21842198421103a 0x17d2347c04913c6 0x162c2a987db14c2 0x32c38c868f13c6))))) (q (q (q (q (w 0x167c18287228aa7 0x1122182c72b103a 0xb041a58a0105fa 0x11bc35588610e3a) (w 0x32c38c8b5b12ea 0x154c18289fb0092 0x1245ad89750d1e 0x1c7457480cb0e32)) (q (w 0xafc55e85f4860b 0x1c944668a8d0ba2 0x2184156871d060a 0x1c645ad89750d1e) (w 0x2a5a182c0490196 0xbac4bb82fd15d2 0x11bc355871d16ba 0x1c645ad8861060a))) (q (q (w 0xcfa2a9c0490196 0x174415f82c1157a 0x2b3c2a98725151a 0x1c7443082ad060a) (w 0x32c38c8b5b12ea 0x12602484590092 0x177a065c5970b89 0xf6c1594305866a)) (q (w 0x154e19885df067f 0x1a3e38f86010e29 0x198a355c7d50b81 0x10cc43046638212) (w 0x1c52391c4a10e3f 0x1c9602487270bfe 0x1a3c393c71f15c5 0x23762c985de903b)))) (q (q (q (w 0x207439585fb0e29 0x1c9444187250092 0xaca024c0490d1e 0x2b3c430468f90f2) (w 0xdc44b3472586fa 0x21e61bc891e903b 0x278e01380ad02d1 0x8aa4fdc2cd07fd)) (q (w 0x66c0eb83270796 0x7d208dc11b0232 0x10941ff419b836a 0x8ae1af882883af) (w 0x1472193c2031051 0x144c26d43cb8956 0xf34402451386a6 0x28064b082cd07fe))) (q (q (w 0x7d2516c2070539 0x80c14e4a6180ea 0x7f40ff8608952f 0x11b423482b2955b) (w 0xa1412b829a957b 0x2b8e1c38898958b 0x2b960fe81ff02e1 0x26c40d681b10b8d)) (q (w 0x2ba612e860a9363 0x2bae1eb83cd0af9 0xf341de4aed8956 0x28e05182169613) (w 0x17d2585c5410be9 0xbe44e04b0f8c02 0xaca4e0c09d0362 0x12ac5768b4505ea)))))) (q (q (q (q (q (w 0x2c860f285649633 0x112254cc5a51531 0xb041594b418602 0x28ba5a8c4611697) (w 0x2d4e4c68515105a 0x207a5adc1470d51 0x1f541fc4b63923e 0x244c1bd8b6296cb)) (q (w 0x2d9e0de850a96c7 0x2da616680790699 0x207a47cc8f90a31 0x21d45b1891308be) (w 0xb3403c835088bf 0x2db60c081f696d7 0x21d406d80dd0df9 0x117c189840116df))) (q (q (w 0x21d448982bf103e 0xed45b586fc96e3 0xc4c5b1887516e2 0x247c22f8913103e) (w 0x1f541a5445f903e 0x100c24c4b638626 0x2dc61bc834a8933 0x1bf415983331015)) (q (w 0x145443a82cd057e 0x26325b9c9151226 0x1bf25b2c92516ca 0x2d4c1a98021009e) (w 0xe9c257851d16e6 0x24545b283b50766 0x2d4e40f891310ea 0xde436d82051049)))) (q (q (q (w 0x19c49184610566 0x244c2f9834b06a6 0xe9c493845f0cd6 0x12ec5a98875103e) (w 0x2ade55b85c096cb 0x21d4489892516c9 0x2d9640f844d103e 0x22825b9c25f101d)) (q (w 0xde44ab83510042 0x244c43a891f057e 0x2dd65b2881f08be 0x1aa41fc81470931) (w 0xdb448f8465057e 0x21d42f38b750db6 0x19ac36a881f1226 0x156224ccb6508be))) (q (q (w 0x271426c4b65840e 0x228c48f87d505ea 0x126436b82cb08be 0x2dd640f88751226) (w 0x2cec1598afb11c9 0xb2c48a83090962 0xecc48984990dae 0x2dde40f8875074e)) (q (w 0x2ddc5bcc7d510b1 0x126436b891310ea 0x247428c4b7796ea 0x6044bd86da96f7) (w 0xacc4d189531246 0x21641a9806708c2 0xb2c22f866b0be6 0xe9c48984990dae))))) (q (q (q (q (w 0x117e40f887516ea 0x12c415989e3164d 0x117c48a83090626 0xecc1d38b7707fe) (w 0x1b5c165881f16ea 0x117e43a89130932 0x12661fc89e307fd 0x244c2008b6316dd)) (q (w 0x249443a83f9103e 0x245640f88751226 0x1bf2492c1bd0a19 0xed4489807900ee) (w 0x1bf643a881f122a 0x1cdc49e81bd11e1 0x19c37e867d08fa 0x244c42c8b53124e))) (q (q (w 0x21d440f8915089a 0xd3c491845f08fa 0x207c48a844d1226 0x23c65b689a28dfb) (w 0x22f42ac8ab70fc1 0x179c47888bb16a6 0xe642f685f10be6 0x1f541aa83b30f4a)) (q (w 0xde43d187c905e2 0xdec33e892300d2 0x24541d383310566 0x244c37e881f10ea) (w 0xffa22fc45f08fa 0x2ac0b645ed91a2 0x114c1e78a1c8be7 0x1f2640183508dfb)))) (q (q (q (w 0x1002401c2e905a9 0x21d61da881f92b2 0x253a45dc3b30b09 0x53c34d48bd9336) (w 0x23c60a287e491a3 0xffa489c3b7165d 0x24561668961079a 0x1ae2491c2fd0a19)) (q (w 0x255c45e492788ca 0x279428a48bd87fa 0xbd426c49598a3a 0x287616584da92f7) (w 0x1ad255bc2ed01e9 0xb9c37e4b5388ca 0xaca5b1c353069e 0xc4428e4b6d858a))) (q (q (w 0x2dd610281f296df 0x6160c2818311d5 0x23ae2ef833508e9 0x2dde10f82310b85) (w 0x2df62e384dd0aa9 0x270a5bfc331072d 0x1f2616589450f92 0xffa5c0c2cb09b1)) (q (w 0x200a5c1c2f505d6 0x200e20083fd004a 0x2e16011802509b5 0x14625c3c20303e9) (w 0xf3c1df4b898336 0x1f963f286b49717 0x13925c6c18103e5 0xb0c49444e586aa)))))))) (q (q (q (q (q (q (q (w 0x2e3e27384d49253 0x2e46250846912e9 0xa725c9c86108bd 0x12942854b958402) (w 0x2e661608860972f 0x17125cdc2eb05ad 0xba416b4b9d87b6 0x41c05b8118973f)) (q (w 0x41e2788560816f 0x2e8628b832d0a39 0x14fc2ff836316c9 0x2e8e1b18a5a96cb) (w 0x2e9603680750cd5 0x2e9436780690ced 0x22a64548048974b 0x2ca25d3c3630ab1))) (q (q (w 0x4ec3394ba98bfa 0x1aca5d5c74d0d96 0x2eb639886cf0202 0x1afa4e8c53f13a1) (w 0x2ebe39f86db0202 0x2eaa5d8c52b0a2d 0x2ece094809d104e 0x2ed63a380750d95)) (q (w 0x2ede008800d0ca9 0x4c008800d0dcd 0x34008863e9773 0xf6c2cd4bbb8026) (w 0x4400986ea8b37 0xd8424a4bbd801a 0x2f06167802c977f 0x1d225e1c4ab09b5)))) (q (q (q (w 0x13525e2c7510572 0xf3c1de4bc78956 0x2f2e01c80f49793 0x1de25e6c52f0a2d) (w 0x1a6a5e7c36106da 0x159a5e8c79b082e 0x149c2b14bd391d2 0x2f5e1db881e97ab)) (q (w 0x177a1d5c3ab0565 0xbfc1d04bd98b16 0xe2c15943038606 0xbd44bf4385870a) (w 0x15621d0c5c30b8a 0x5c019497f8a82 0x18340b8403385ca 0x22404581d10066))) (q (q (w 0x7460d385628067 0x18fa172c26d10e1 0x25325edc07700f2 0x2eea5eec54b0406) (w 0x12ba5efc2090416 0xf407a4be18aee 0x17c42f1849497c7 0x2f9627385628be3)) (q (w 0x1252590c5351641 0x1b2c0a88be78c02 0xe2436a845f06aa 0x21841c4c38d0cd6) (w 0x2fa4198839297d3 0x2f9c36a4be98712 0x5145f4837d08be 0xa4435483550cd6))))) (q (q (q (q (w 0x14d41c485530d96 0x18040a4849497cf 0x2f9c1c7845f0daa 0x154c14886a90d96) (w 0xe2629a83550712 0x267a557c5d5155d 0x1b2a5f3c48b08be 0x17225f4c68b133e)) (q (w 0x15842b385d9034e 0x221421985c989e6 0x742442c54f10c2 0x13cc4ca85c70bb2) (w 0x117c1388be883a3 0x221620188850daa 0x170c5f4c5d90ac1 0x13cc0e887d5110a))) (q (q (w 0x16544ca48859776 0x2fb62cb85c097d7 0x53c57389170d51 0x1a2c43086d50c02) (w 0x13c412a826f0d96 0x2fc629385de97df 0x17125f9c39f155d 0x2eec2cb8bed17de)) (q (w 0x248a5f6c6c903a2 0x2b5c3654bef837a 0x117c36a8ae70d52 0x2fb420184f110c2) (w 0x259c5f386d497eb 0x1a2c36584030a66 0x15842cb85c304de 0x2fd45f688850faa)))) (q (q (q (w 0x2f9e5d281f4910b 0xaca5f6c14f1321 0x2c16a4bf5871a 0x2c225fbc3c115e6) (w 0x12ac51b4bf99676 0x2fee17a84fe946f 0x1fba5fec5bf035e 0x2eea5ffc2f505d2)) (q (w 0x15f42c78c01831a 0x14b45354c038956 0x2bb41598c058616 0x28d45dd4c078582) (w 0x2eea604c4ab0b1e 0x30242bf821b1472 0x27a2603c4ab180e 0x70c535863f0616))) (q (q (w 0xb041678c0703c6 0xacc1d8863e93d3 0x27a428e8ba1062a 0x27a616082cf0956) (w 0x300c5dd84ef09a9 0xacc1858a6b0a62 0x27a42be858d0b1e 0x2c2a298c2c10956)) (q (w 0x149c4f4c6db0bee 0x29ac36486c70baa 0x1b4c425863f062a 0xacc4c383ad0762) (w 0x14c436f8871180a 0x12ac16582cf0582 0x14c42888b308a63 0x2c2e4c482b2930f)))))) (q (q (q (q (q (w 0x18fc1648987061e 0x261e02b84ab043a 0x300e169800b0779 0x301616883b70c7d) (w 0x300e159830f1805 0xb2453283b90c7d 0x2a0c6028c03055a 0x144402b89870b0a)) (q (w 0x18fa288c5310956 0x2cb459b83b9062e 0x14c415782c50592 0x12ac2888ba10a2e) (w 0x14445d08b0b130f 0x2bbc1694b0b8956 0xacc585831b0012 0x12ac2888ba1130e))) (q (q (w 0x12ac57745118a62 0x261e2888a6b142e 0xf4c07c8a2b0d15 0x13fc2be81af0732) (w 0x285c57685270b22 0x28f4169801f0052 0x12044c386d110e2 0x1b3c15a84ab0da6)) (q (w 0x144453586df0a62 0x25c514866a942f 0x21cc27f85f70356 0x2c3419c83330db6) (w 0x2e1400f89890566 0x1b3c51e82d309ba 0x29ac28f86df0a62 0x261c50b84ab0a22)))) (q (q (q (w 0x2e940fd809685a7 0x1b1c2a681f903e6 0x6d4367890f0096 0xbb417385110a3a) (w 0xb4c59381810a62 0xee459643398956 0x78c2c98c008a63 0x135c255851d14d6)) (q (w 0x2c9c19c863f0a62 0xb4c15782c50592 0xb26255851114d6 0x2eec29788311101) (w 0x162c2bf821b1472 0x2eea164c2c90956 0x6940e182d3960e 0xb243f784ab09b6))) (q (q (w 0x712288c9e50673 0x18fa298c33902fa 0x261e26d821d031e 0x212c36f89e90d8d) (w 0x15fc2c583b710e2 0x16141dc86d30baa 0x12ac3648339130e 0xe242b249e58592)) (q (w 0x25c5ba866a93d3 0xbc417c863f170a 0x1b6c27f89e50a82 0x261c2bf858b13d2) (w 0x2eec0ee81e10d8e 0x6d419c85110a62 0x12ac26d81a50302 0xb4a19cc2c90fde))))) (q (q (q (q (w 0x1fbc26d81a50a5e 0x12ac19c85170592 0xb4e12883fe8593 0x1b7a19cc311069d) (w 0x179c24845118b8e 0x103c3484531881a 0xbc427f45e78e86 0x15e4059821e930f)) (q (w 0xac41ca40b38462 0xbac4eb4395855e 0x10343d2457987f2 0x102c3ac49e58d4a) (w 0xab4217884493d3 0x28a616486dc942f 0x28ae2cf859d0dae 0x186c30a80050311))) (q (q (w 0x66427186470c92 0x54436a4005896a 0x25fa30ac8270cd6 0x166415946478bfa) (w 0xcce19985188c93 0x257425048278652 0x2cb621088609617 0x2fc07e4b378942)) (q (w 0x2eee2a385f496eb 0xa72410c5471041 0x2dd2600c2890292 0x3f2601cb4704de) (w 0x301627e82f505f2 0x1c125d5c6151755 0xde408347058026 0x2a6623f8a98980f)))) (q (q (q (w 0x2ce24dcc4811371 0x120431d4b3985de 0x2b3e1778ace8c77 0x127223ec47d161d) (w 0x14fc5d3449d8bfa 0x2d9e2e98b66974f 0xe925eec5f717b9 0x4ac29843a5854a)) (q (w 0x29f61568a7c8a63 0x2a3a55ac5fd1569 0x11fc2254c098bf2 0x2aa62418aa89817) (w 0x28520c2c1610309 0x17e424b4a15890e 0x121e2438aa2981b 0x26da480c5fb1201))) (q (q (w 0x11dc24949b78bf6 0x1fc00480809547 0x20623f86e080ff 0x127223fc4270991) (w 0x151c5b3449d88f6 0x2d9e23b8ad68dc3 0x2e1a5d4c47b1751 0x15144dd4c0f8a82)) (q (w 0x11ee23d8ab49823 0x2cfa542c4811509 0x53c6044ab5855a 0x30262ff880e967f) (w 0x442569c02115a5 0x27ca609c0090016 0xc445b149f38a7a 0x305e16a83fe982b))))))) (q (q (q (q (q (q (w 0x306626a8b2709fd 0x306e28a80570389 0x15c5664c1d8a2e 0x138a566c88114d6) (w 0x8e42e14b119622 0x302e1cf8c0a8473 0x196a5f9cbf31065 0x307e00680110026)) (q (w 0x25be17e830112dd 0x308600483150c09 0x1c4a611c2f90085 0x11b44ae4c258b36) (w 0x44009816e984f 0x4c0b44c29801a 0x1a141b1877a9857 0x13ec1788a22985b))) (q (q (w 0x30be1d9857c9447 0x1b6a618c3b31405 0x13431f4c33893a 0x23b615a88ec986b) (w 0x30de2ca83d50b89 0x30e617882ef0b8d 0x155261ac0211869 0x3643454c3b8a3e)) (q (w 0x30fe1028ba6987b 0x1b5a620c2050cd5 0xae43674c438a7a 0x311e2058492988b) (w 0x312636e82c90db1 0x312e133826b1851 0x313602980571285 0x1972627c45908bd)))) (q (q (q (w 0x31460098011001a 0x296c2fa84bf174d 0x5aa5d3c3630baa 0x1bca629c013001a) (w 0x1bce0098011001a 0x31562a585470f65 0x7da62bc1010d6d 0x40435e4c5980d2)) (q (w 0x316e13d827d037a 0x1e3a62ec58b0b85 0x9fa62fc7710602 0xae44d04c618ba6) (w 0x315e0858c5698c7 0x197a632c5bd0bbd 0x172c39e4c678602 0x17e42fa4c698b9e))) (q (q (w 0x1a442fc89dc98d7 0x2142636c45f0e6e 0x31be0088013001a 0x51e0a381430ccd) (w 0x31c6084810b0d51 0x31ce24084830d9d 0x44009800d0c85 0x2ede0098bb698eb)) (q (w 0x17d2554c40f1551 0x6f43ee4c7788be 0xe042b34c798a8e 0x31f61d988bc98f7) (w 0x31fe17582f50f8d 0x320617382ef0f8d 0x2ac0b683130af1 0x30c43e38581099a))))) (q (q (q (q (w 0xacc4fc83db1502 0x266c63e894318fe 0x12241a24c838766 0x97c09a8c08990b) (w 0x322615c8c84990f 0x322e06980d702d5 0x1dc2646c5971135 0x1d40fb4c8f80ea)) (q (w 0x152c2fa4c918a9a 0x325648482b29927 0x1d525a9cb530efd 0x1dda64bc9390f9e) (w 0x1f0a64cc54d0a8e 0x1b5a64dc5ff0bf6 0xd0a64ec69f026a 0x25aa64fc2b90a92))) (q (q (w 0x1754224496b82fa 0xa1412c82989943 0x18044974ca38bc6 0xdf43c08151194b) (w 0x1552653c3810cf2 0x640c444bd897a 0x2ba200cc1f303ea 0xa744078287050a)) (q (w 0xbf432f480f8406 0x182430d801895d3 0x32a614182988033 0x7060c480010381) (w 0x129a655c07911b1 0xc4c4f14cad85fa 0x32c61888a08995f 0x32ce03b8313069d)))) (q (q (q (w 0x171265ac4e70b85 0xe3c2b24cb7886e 0x32ee18585189973 0xdfc2504cbd8a52) (w 0x33062348384997f 0x330e236842f0942 0x4bc3c086790d6a 0x1a64094813d0272)) (q (w 0x2a0c1de4cc5826a 0xe142504cc78b0a 0x332e2758bd49993 0x333629a8aff15cd) (w 0xa721d2c3c90749 0x2bfc48f43c98c02 0x33462ff829e999f 0x12e2669c6011801))) (q (q (w 0x55442e43c7878e 0x117c22c884a8973 0x119c2788bd299ab 0x335e2e9878697a7) (w 0x2dfe3eb8b7f069d 0x2f6266cc5cf0f15 0x173c3c3878b0a5e 0x128c3704cdb8ba6)) (q (w 0x337e28f86e099bb 0x2892670c4ed0b8d 0x1284671c5651196 0x30e41594ce594e2) (w 0x33a6236896699cf 0x259c2504cbf997e 0x33ae234846d12ea 0x2c52674cce90941)))))) (q (q (q (q (q (w 0x149c6674b158c02 0x1e043008c7699db 0x15c41e3857298ef 0x12ac3708786878f) (w 0x11c423284d70946 0x1e142c58bd90a3e 0x2d4e2ea8b528ae3 0x181a677c9a31255)) (q (w 0x3172303c07100de 0x159250dc6191436 0x19e41c78cf18a4e 0x7ec10182010f12) (w 0xa2423786b499e7 0x338e1ea8ce299eb 0x328267bc4590efd 0x14c5b14ca18602))) (q (q (w 0x256467cc51d121e 0x9ac37b4cfb8622 0xaac30b4cfd84ce 0x294e2c68a528c2f) (w 0x33fe0ee81e70a31 0x15942b3853715e1 0x2fd61c38bf48a6f 0x28411145378a6e)) (q (w 0x17d2050c27f04f6 0x231c5dd4223918e 0x340609e86d09777 0x8de11b82330bbd) (w 0x874465891f0779 0x15fc30c857d15d6 0x16743c54d038b16 0x341e06888409a0b)))) (q (q (q (w 0x186462e82f515cd 0x13ec17a85c49a13 0x3092685cb4f0b2e 0x177a686c6f703ca) (w 0x343e3008593125e 0x343c2578c1b1221 0x5ec0be88c303f6 0x306e29387490f02)) (q (w 0x2d4a687cca50f01 0x117c3998c6b1802 0x7ec3a487810c02 0x2d4e38d87850a96) (w 0x154c600cae70525 0x33c44618aff02f2 0x206c293878d16a6 0x12ac5834b539836))) (q (q (w 0x1f9657387e49837 0x1f94688c38d1255 0x149c3a481fb041a 0x34564fa8cf09a27) (w 0x1ccc0bd817d1a26 0x1d243c0860108be 0x1bdc0ef85529a27 0x22046788ccb15fe)) (q (w 0x154a566c527159a 0x68441a89a3125e 0x149c3c0860109d6 0x6865668d0d03f6) (w 0x34362fa854d0ed9 0x1e04300845f194e 0x19e41c08d0c994f 0x2bfc2a98ca70402))))) (q (q (q (q (w 0x16742e781a119e2 0x2d4c6898acd0f16 0x180422f87330a4e 0x1d2438d878d0f02) (w 0x2b361018d0e8343 0x2d4e1448ae70d69 0xdac31984110925 0x80c414880f06ca)) (q (w 0x1d740d087890a82 0x117c39986f50f06 0x1c6c3a487810c02 0x1a436841a18f1a) (w 0x203e4b985248823 0x174c22f85471535 0x1e1c3c086010e66 0x1ccc2e98c7692e7))) (q (q (w 0x337c2ef4c778a8e 0x164c58384a3194a 0xc8c2924ca78e66 0x6266fc6e10a1a) (w 0x1bdc0c983c9050e 0x1e0c63b8ca3194e 0x151c3c687810dea 0x64e25d8733037a)) (q (w 0x82433c841103e9 0xa7414486b5199a 0x151c3c086010326 0x1e2a0c9c733037a) (w 0x117c0c98411933a 0x174c3c687810c02 0x85a0c9c7330a8e 0x1ad413d827f020a)))) (q (q (q (w 0x174c3c18221051e 0x4162b48733037a 0x158c26a851f19b9 0x159a13dc4eb031a) (w 0x25024cec4e9071a 0x4142c085df0a66 0x9ec37b821b0b26 0x3282082c99d0e66)) (q (w 0xacc22e877f12fa 0xe041c382910eda 0x41429a85650aa6 0x4164ce873316a6) (w 0x7fc0fe86790822 0x117c0c981fb0402 0x174c3c687810c02 0x25cc39987870a8e))) (q (q (w 0x6f42a380188327 0xe1c12e829e870f 0x2a5c14282870406 0x1e343c486010976) (w 0x64c3c186f50e66 0x1d240d0878712e6 0x2f620c9c71b0f02 0x6862938601125e)) (q (w 0x6843c588c71585 0x6863c286010e66 0x18040d081fb1a29 0x33f20d0c7850a96) (w 0xe1e2c58d090e26 0x7cc1918183101d 0x1e2c25286e10a1a 0xa2414286b5070e)))))))))) (q (q (q (q (w 0x1e0c14e8283050e 0x174c2a5854f0dea 0x340a0c1c733037a 0x1ccc2e98bbb1656) (w 0x337a191c18303f6 0xe1c329878b094a 0xa2414286b50c16 0x7fc0fe83230506)) (q (w 0x12b42e981bd0306 0x1e142a581a10f0e 0x180439986f50f06 0x27d441a41838a9e) (w 0x6860c184e70c02 0x2f9429a827b0ded 0x2d3c399829d03f6 0x2b9a13dc78709ce))) (q (q (w 0x134c37b853515fa 0x1ad42b884b11472 0x68413d82830512 0x60c25d84e7169e) (w 0x1e04300845f0e66 0x60c56687888307 0x68638d87490326 0x137413dca110b8d)) (q (w 0x12bc60e851f0aaa 0xf2414486b51a12 0x180422f873319fa 0x2f6411143238f02) (w 0x1e14191852f19b6 0x1e04300845f0e66 0x60c3c482030a82 0xc8e10183c88447)))) (q (w 0x9ec10186011581 0x68411187e509da 0x1e04300845f0e66 0x64c0c187890406) (w 0xd0c71b0e92 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(12,18278953995425891386640759308260016162),(25,9135377725378476221837874714749569226125850320910),(29,65288783422205408773849233),(36,770094),(63,13825605775),(64,517963990832963654),(80,2474736252199820223822533220450344),(81,34458075581659033186435112),(89,16443400371),(91,3357577654986913030163),(94,73751411801025943633633427),(101,136903694680245),(130,22199243671215978464204530387009521411332300439592),(131,1121528814205796553),(137,14631010459),(138,1013426478418354376),(141,1115158413909048965409736184528169674993803290),(163,684626314707345437),(179,194621209395299),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,194621209362531),(193,616566985609856320933038776352),(194,2089335797133173826439968242941962),(195,8855085744100032839712),(196,1324114368224616454),(200,126455112851590),(201,1117015867252195360),(205,770176012641493006),(208,1058469072096378912),(214,109413823348873),(224,6044886002671595206749601975828519),(226,11544125578),(227,15704883371),(228,128654404575370),(229,15704875146),(232,136905372663977),(235,1013428126947156118),(245,129206173802669),(263,16107577488),(264,4058639506978097152017),(267,34458075442046894512341010),(271,133052988022930),(277,2454451369739769748374146609709088),(278,9187564043226314367183),(283,15839207605),(284,1121523863249158325),(285,14698479773),(286,1008926176990273692),(304,33249408066022474269712398),(325,114363101438023),(341,14794739153262386675778),(356,133606435250206),(361,118761685827751),(370,963872035351486494),(385,2028466291749516073564784185065478),(386,16376242364),(387,12175328519691929477130),(401,4169401045560368422944),(403,2454451369739769748374696365514784),(407,62871706699349633019265160),(409,1058460825156141226),(412,1058466322915647630),(414,1121523315976626377),(415,16443343048),(450,123709286916241),(452,132505178316830),(458,1080981022584717456),(464,9187577558973266985127),(466,282280555275770889639756472338),(469,968389932053233811),(483,921064265893571236389594759218),(485,1094503917571096746),(502,2332724719933924086383570313297926),(535,123709622419609),(545,136904835916001),(546,113808983597127),(559,1835103),(573,549504033309335631),(574,4501537039220809932831),(575,9187568539678377894089),(579,316948317427416042752398581785),(588,972895730300936330),(590,62128917176352),(595,508960089509019662),(596,8892371093803075444872),(598,15705358563),(599,16242229475),(600,16242262243),(604,123708950945945),(606,316948619769650501590033653808),(611,531485236149411875),(612,8929206035155875651785),(613,59817693991661355734168767835734081606),(619,9003105606939157643476),(624,2271889873848535090615370251567138),(625,13282196222757367775272),(626,113808983597131),(648,1044953873154768926),(649,71032915230475503820652686),(657,269902968788123804504984715298),(658,1639371844329504812),(664,38991436742779240664244249),(667,9187564032777598115985),(668,977334451762110496),(681,129756399468732),(696,5050921694852826662652064544809007),(700,8597218685024632193230),(708,4169401061505165950993),(717,136355885498548),(724,14352107386729908715606),(726,132507057684680),(729,316949224232560298457716695088),(730,544999334170386520),(740,1121528812863619241),(747,14757949264401084923962),(755,1116976276444995642),(758,73148055835491134084399250),(760,65427452067872),(761,98416425255046),(769,14351864145614343323654),(770,8486466158039661658246),(771,122406174417886809864421391),(772,14315123789751604543522),(773,15089887040847405711394),(774,3318025),(775,3318029),(776,14499591230488700059682),(777,14647165183078376472610),(778,123154966519841),(779,19940833825797732897540601842516951106),(780,136905506881720),(781,3186983),(783,132506923376816),(784,3186987),(785,508942495175229478),(787,80273610948675),(788,132505110650929),(789,15053083661530871677014),(790,14647165200672710262850),(791,3187043),(792,14942313105852063088706),(793,15052993570294320398402),(794,136905641001160),(797,4243215057748501389391),(799,80273610948638),(800,3285347),(801,1035908187906162790),(802,1085496717980852429),(803,4169432588351288246319),(804,1121531011081502901),(810,1089951383434608754),(812,1080944184179867760),(813,1116972981198831736),(814,1053922586415644778),(815,50032745603103),(816,1090000867430719627),(817,517963990765625373),(818,70730683825120790760251596),(822,132506923507916),(823,127008761307271),(838,684627416971264024),(839,1085495067773894856),(853,136905574121681),(866,1044962122311327951),(880,486447590205251631),(881,127558852665479),(883,80273610948666),(885,80273610948672),(887,14161633480),(889,927840490828922958),(891,963869287847886934),(892,981864992377716826),(894,986403230916870298),(896,1099011915446534354),(898,98968060395688),(900,936862535503929483),(902,114363102503054),(904,38690090632500384821911577),(905,134156593365165),(911,16711950553),(912,136905104359640),(913,136904298856608),(914,1085491219885924559),(915,136905372737744),(995,1094495120471548102),(996,1040449725315334286),(997,1639370194860736556),(998,7583703057),(999,9664602161),(1000,508960089509019718),(1001,126457662546031),(1002,1777873),(1003,113813011112078),(1004,972895730502123655),(1005,16108011631),(1006,4058499894839557218321),(1007,4722659247634904252433),(1008,9150621011627119288416),(1009,9150621011629736509529),(1011,9150666047626010296409),(1012,94017909022854),(1013,4722875425365424341009),(1014,1008859099196284955),(1015,1094503917638443206),(1016,119311441690777),(1017,4722803380417380745247),(1018,977334450822586399),(1019,4722897968105123438651),(1020,8855473062466563088465),(1021,1080943081916342302),(1022,4722915986902954598494),(1023,9150666051479267770566),(1024,972895730972352647),(1025,8486470663288824971407),(1026,977397681265098894),(1027,116562259992721),(1028,954876934080757899),(1029,1058470171206344843),(1030,136903896277207),(1032,8855139778499468304443),(1033,968386083359498375),(1034,14630740075),(1035,126458199482487),(1036,131956831281259),(1037,136354878636151),(1038,1121520016837714127),(1039,8486470663288824971398),(1040,481917598943272974),(1041,4058765607767663427598),(1042,495454786104311822),(1043,129206643695786),(1044,2454451369739769748374696365522976),(1045,1013423728900579470),(1046,118211527385238),(1047,8892366588004559020166),(1048,16375980203),(1049,6443188288),(1050,132506923630800),(1051,132506923385002),(1052,1121523864993988761),(1053,136905506832562),(1054,132506923581642),(1055,1085491219751624864),(1056,963850593868234838),(1057,6235720156976914792584),(1058,1085491219751575712),(1059,15033442334),(1060,576514083986341919),(1061,14631485535),(1062,15033442362),(1063,123159933100122),(1064,1008886590141939808),(1065,123709756678351),(1066,15101206735),(1067,123709555335328),(1068,1040449725382910154),(1069,15101231304),(1070,123708950970521),(1071,136905506881717),(1072,1843400),(1073,8264717849758942887967),(1074,806211407535628314),(1075,14698578120),(1076,297135834677144667480610062360),(1077,1117015867252465760),(1078,14315123807345938333762),(1079,136353804116026),(1080,136353804115998),(1081,131955220668446),(1082,69521315270132641979064454),(1083,986407080079573139),(1084,132505849700559),(1085,136355683164224),(1086,133055269232704),(1087,136905506963634),(1088,1094504467595583658),(1089,16175079633),(1090,136905372303390),(1091,16644055070),(1092,136905372803297),(1093,1121528813467664568),(1094,1040449725382910094),(1095,4501523519625432326170),(1096,1117010363989803073),(1097,136905507012824),(1098,16644055153),(1099,136355549806721),(1100,132505111470256),(1101,16644833409),(1102,8486479672687237652682),(1103,111610095067270),(1104,936862535235272838),(1105,1040450275608510671),(1106,123708951339206),(1107,15705260155),(1108,1687598),(1109,131957099716638),(1110,126457662529566),(1111,128656685785118),(1112,1035913683047817277),(1113,1089956879381569597),(1114,113257147269167),(1115,136354072559711),(1116,1117015867454570701),(1117,1094498968963571890),(1118,986406529988247702),(1119,8265123215508995563547),(1120,132505111175335),(1121,9150670557827942449320),(1122,131957099716711),(1123,133055269232743),(1124,126454307012635),(1125,132505715417264),(1126,16108044399),(1127,4722897968105995878491),(1128,8043465016613079097377),(1129,128657893744736),(1130,9150634522432981614804),(1131,1040450275608486035),(1132,1040445877024571527),(1133,38690090871222504845148185),(1134,133606502006965),(1135,101716705247376),(1136,65289669010057027776749704),(1137,38689795687284131097862161),(1138,9150666051479267909830),(1139,4058765613814977445902),(1140,132506252378321),(1141,9003020034147788226716),(1142,7342556307352741273698),(1143,4058576456033222402062),(1144,4722659249284238778385),(1145,38689795687284131097870353),(1146,936862532081139847),(1147,7711315545692685828144),(1148,71335294236771963762073626),(1149,725149913113395256),(1150,72846451506789949473521696),(1151,851250702679736352),(1152,72846488431799445993488416),(1153,36876480744837932821069866),(1154,136347495784491),(1155,132505379938511),(1156,1121523315976560841),(1157,129207784136843),(1158,1058466322848465038),(1159,129207784038539),(1160,132506923581610),(1161,601703845423247139973876596883),(1162,968391031765778567),(1163,4722659249284775673885),(1164,38689795687281930933903407),(1165,644075223075119146),(1166,8744333213820420489264),(1167,1794248),(1168,70124486732194071539032209),(1169,7489927593560938135594),(1170,36876296263881447094837295),(1171,123159999938588),(1172,1085481323139809415),(1173,1085497268072218825),(1174,4722875442959757869073),(1175,851250702679670816),(1176,9039481123398356762680),(1177,1058466323049865370),(1178,8596759265629327523896),(1179,131951059542065),(1180,1080943079768596527),(1181,8302003222551797006486),(1182,778304),(1183,1013428127551529110),(1185,1094495120404332698),(1186,1040449725315760270),(1187,15101288648),(1188,114363102093451),(1189,968390482010407111),(1190,38690090848701209583083568),(1191,14564294856),(1192,118211594559638),(1193,1085485721589465289),(1194,9187577558973267247304),(1195,118211594494102),(1196,129207784521866),(1197,9150670557827942711496),(1198,123709622509772),(1199,103915929870492),(1200,968389382498336903),(1201,128657491845258),(1202,118211594518678),(1203,136904298930380),(1204,119311240364231),(1205,136351858401432),(1206,123709622509771),(1207,8707628864760642625600),(1208,136904768684245),(1210,123709286916303),(1211,1085491219147604166),(1212,123709555318944),(1213,1040450824424702118),(1215,4722875446807511826479),(1216,4501415413990170116127),(1217,436900846807556128),(1218,1094495120471548054),(1219,1117024664621293736),(1220,133605831172309),(1221,553978492321464352),(1222,1058466322915647686),(1223,4722803383716385390617),(1224,553996086319251481),(1225,1121530462063894697),(1226,136905573990569),(1227,8855405545307201470523),(1228,553991138517336086),(1229,120410617782426),(1230,1085494517279621265),(1231,436900846807556121),(1232,4353868498392762802201),(1233,127007620407462),(1234,1099011915513651410),(1235,4501275802401184669725),(1236,1121520016703504534),(1237,4501537040870950027329),(1238,1085495067505270953),(1239,4501487490828413321295),(1240,1121515067826962569),(1241,1121528813870252208),(1242,136903896277145),(1243,596749967542816792195077767193),(1244,481935193209561117),(1245,36876296263881448235851818),(1246,1058462474557808840),(1247,5756068777307792465944),(1248,70427603630808318149271692),(1249,1040449725517127830),(1250,936862535235461264),(1251,4722915986901679333423),(1252,38690090871215907842564121),(1253,4722915988552020713566),(1254,129207784661197),(1255,129207784562893),(1256,508966138500882511),(1257,133604756594739),(1258,8375353294700285845574),(1259,8486475169637500305608),(1260,4722803383716452769821),(1261,132506655146153),(1262,4722911471757179486233),(1263,1085491219147604103),(1264,126455716831366),(1265,116009685147786),(1266,8929233021562488823895),(1267,35667554925223303713710150),(1268,1116946039875231808),(1269,8486466158589753508040),(1270,118761685926067),(1271,9187564043225576104141),(1272,1094498968695046344),(1273,544997684231815238),(1275,1058460275534569670),(1276,14564286664),(1277,972895730904776839),(1278,38689795687284131098124336),(1279,4501415414540529975325),(1280,968387729405624455),(1281,118761685926023),(1282,113813011087441),(1283,4722803383716452769817),(1284,114363102478471),(1285,9187573055923731357912),(1286,968389382498762887),(1287,65289927034748691165175834),(1289,75264635363109005894017224),(1290,4353827965996116467737),(1291,1085491218744606873),(1292,4501428942383385894943),(1293,136905506906296),(1294,1040455773166624934),(1295,8671005660219488985293),(1296,1094498968963268755),(1297,8855486620551492485288),(1298,15906537672),(1299,1094505016009056456),(1300,129208119345182),(1301,129200737411102),(1302,4722875425365692776465),(1303,130306356682952),(1304,4722875442960160981071),(1305,136905506832565),(1306,1121523315976634537),(1307,1099011915513651385),(1308,136904701657257),(1309,136905506963637),(1310,8560329705974331457736),(1311,136905574113449),(1312,1121530463808970968),(1313,936862535235461255),(1314,1058460275534053515),(1315,74962293209726506625507528),(1316,133605160050835),(1317,7711315536895115788319),(1318,129758144053323),(1319,75263897389754469116870841),(1320,62870046267194771252543623),(1321,1121529913046425813),(1322,71032878418060948539039944),(1323,74961665925842512922607814),(1324,1085497266528428203),(1325,4058644027621698166801),(1326,1121529913046376658),(1327,1121530461929537689),(1328,4058639506978097152031),(1329,1094495120471548111),(1330,8707921672962785788108),(1331,35667370430758769427931215),(1332,423388397718429725),(1333,1094504467595583690),(1334,72544035255679487509848158),(1335,70730204196260227071967433),(1336,123709354016928),(1337,136905573990581),(1338,1121528814205984976),(1339,1099010816068944045),(1340,508960090112655377),(1341,9150670554527931408584),(1342,8486488679886492393677),(1343,136905506963666),(1344,16309305557),(1345,133605831123122),(1346,576525630670856271),(1347,8634058129426297249993),(1348,136904835915995),(1349,936862535436583047),(1350,8634058125577939419334),(1351,4722911454162711740441),(1352,9187559539076260077768),(1353,9187573055923462799573),(1354,8966158070098450620623),(1355,4722875425365692899360),(1356,517963990832963606),(1357,74961887282221612415172702),(1358,8966090515553747280019),(1359,8744779075131332714570),(1360,9187559539076260004040),(1361,576514084724998176),(1362,1121528813870252237),(1363,36876591452328371157786706),(1364,4464630029828476887065),(1365,4722911481653858386011),(1366,117269494144196338226946082),(1367,423388398255300637),(1368,69521130771167260804972683),(1369,579425459663930110651060027592),(1370,73148904475794366233428169),(1371,65289410746611903719719060),(1372,9187523510828996878537),(1373,8892389113699881304268),(1374,15101132957),(1375,972895731106570441),(1376,833236304170188832),(1377,4722897970854976274491),(1378,4722659249284574347289),(1379,1121528264047395029),(1380,136905573990551),(1381,8966104026902922125513),(1383,1085487371528036553),(1384,517965640301690954),(1385,118211594018951),(1386,1040450275608436886),(1387,436900846807556125),(1388,132506923507913),(1389,601710194387003692096840892604),(1390,1121528813937426640),(1391,8966203116541158547657),(1392,1121528812863619273),(1393,132504909906065),(1394,122105197422654854925770786),(1395,1638557),(1396,111606537609247),(1397,133605831155925),(1398,1094503917571219669),(1399,133605831139541),(1400,1121528814004502732),(1401,8929206035155875692742),(1402,8929264583050610270409),(1403,950326597893447706),(1404,1085494518957547718),(1405,1085494518957662409),(1406,132506990485703),(1407,132506990485680),(1408,118761685827737),(1409,1044962121573015718),(1410,133605830860978),(1411,16309305525),(1412,981904030141407378),(1413,1013428127618662560),(1414,1085496717980950733),(1415,4501537039220810170433),(1416,2434149150677748454006948261855266),(1417,1040450275608510665),(1418,436884902009831455),(1419,1085494518219423945),(1420,73450914551754191149842636),(1421,1040450275608436889),(1422,127008291610823),(1423,12684976266),(1424,132505111339181),(1425,8966104026352293486731),(1426,1094495120471548057),(1427,127008761258150),(1428,38689795628729638756933664),(1430,15101272279),(1431,63475173277808086433841299),(1432,8966180598543021719758),(1433,1040450275608019079),(1434,1085496717242679497),(1435,123709488234656),(1436,1089990971021205705),(1437,136903762043084),(1438,1085496717913694368),(1439,544988885588344857),(1440,4501487490828413296666),(1441,127008090284167),(1442,8560329705974532849870),(1443,136903761952921),(1444,134704336044232),(1445,1040448076048335047),(1446,118761685827769),(1447,16712007861),(1448,1040451924674601159),(1450,8929264586899035193559),(1451,136904701575337),(1452,1121528814138753193),(1453,702614870398582801),(1454,1085496718383653076),(1455,1040450275608486041),(1456,932325396946477102),(1457,986402131404865678),(1458,508963937799643153),(1459,436899197540114461),(1460,7933036814230610911367),(1461,968388282986668167),(1462,1040449725651321031),(1463,1058470171944542378),(1464,1085481323207401670),(1465,38690090848676466477236249),(1466,65288783476248604570755208),(1467,9187568547372878684306),(1468,1040450825364299978),(1469,581892875490488775919251619888),(1470,616559428347356908882406244400),(1471,8855446075510126411918),(1472,1044962121573064870),(1473,128107534688406),(1474,127008760782983),(1475,4169459592354651783182),(1476,71335294236765365886902286),(1477,133055269986450),(1478,752161614132011050),(1479,1121528813870399654),(1480,1013428677307007133),(1481,1638495),(1482,4722659249833927507985),(1483,36876480744838482845556778),(1484,127008694198471),(1485,1049465171377447046),(1486,136903694917816),(1487,1035947225669755014),(1488,129207784546474),(1489,4169459600052776591377),(1490,113259361722383),(1491,174243349440281055692843524432628765941777),(1492,508960090113040416),(1493,15033565217),(1494,113260167282715),(1495,131951865233435),(1496,1085496717980573866),(1497,67707520536664406315245599),(1498,113253993013263),(1499,1089970077414260850),(1500,98967590600762),(1502,98967590600768),(1503,4722803383715848519697),(1504,69823103782471361639809159),(1505,1094503917571063974),(1506,1035945567341568064),(1507,1094503917638443174),(1508,119861130453138),(1509,65289410570967669760229511),(1510,129207784284330),(1511,1080977166776803345),(1512,9150566928848098377817),(1513,1121528813467541680),(1514,132506923630768),(1515,73450730012249808406995078),(1516,136905507045564),(1517,932325396946477086),(1518,4464621031976145002543),(1519,1085466478122246174),(1520,134705611301043),(1521,65289410570967669760229521),(1522,1121528814205984944),(1523,7600707137191037755434),(1524,134706349539536),(1525,136903694917801),(1526,553996086319521817),(1527,61357486846451205206925359),(1528,134156593750204),(1529,34760159512168939030798365),(1530,132505379938449),(1531,4908912642396202648349303235002568),(1532,9187460452737296728210),(1533,1117024664621359272),(1534,131957033476281),(1535,1094503917571219657),(1536,109963847827628),(1537,75263159357832243644145800),(1538,614088687900872197106937569428),(1539,1121528814205788361),(1540,508942495779250208),(1541,4501523517975896342554),(1542,4464548966684519170080),(1543,508942495175229454),(1544,4501487493027436552234),(1545,10470252679),(1546,1058466322848104590),(1547,69521204589668203077222534),(1548,9150666051479267508390),(1549,133606435250357),(1550,129758144512172),(1551,1116991675178483832),(1552,8671005660219421343883),(1553,1049431082355728518),(1554,9150675064173530349741),(1555,123709622509725),(1556,124806650757288),(1557,6641602578041531351174),(1558,8929151952371149840465),(1559,1099011914909573335),(1560,1094495120471548039),(1561,1080917242184728606),(1562,698140965169389598),(1563,16711852216),(1564,136903225057464),(1565,8744333213820420685872),(1566,118207633670168),(1567,4722875446807444709393),(1568,648580472037040158),(1569,126451421405214),(1570,927798153926205470),(1571,4722911471757179936800),(1572,127001244287006),(1573,136904432885932),(1574,1094495120404078731),(1575,1794143),(1576,1053941280395296874),(1577,810742502403670154),(1578,128658296397871),(1579,981870484633411611),(1580,4058499894839288782865),(1581,579403090993798741592325349407),(1582,136905507012792),(1583,8265123242997524987979),(1584,481918149437243418),(1585,35667112144807742734065689),(1586,1121526065225236665),(1587,481935193209790495),(1588,15704481907),(1589,4501550554418611232862),(1590,1008889887535349792),(1591,1008905284121591904),(1592,85768014356507),(1593,13825204315),(1594,1035926881885814886),(1596,3947868970543292342289),(1597,1085495067438088337),(1598,1094495120403939478),(1599,1094502817254269129),(1600,1094495120404390089),(1601,1094502817254269082),(1602,4058639521273291726862),(1603,4464621008332886630425),(1604,33249260460538089728892942),(1605,968367938397724810),(1606,134705208270977),(1607,8265069139324829949967),(1608,355810761995763743),(1609,4722915986902283436079),(1610,9187519004480322003148),(1611,131951059410991),(1612,128656685785135),(1613,136355549028417),(1614,1035911484024561697),(1615,3800452665383265624078),(1616,3948026620171898019866),(1618,851233660249440288),(1620,851250702679736368),(1621,1040445877024596103),(1622,914292853273387022),(1623,8080624277619236724887),(1624,1058466322915647623),(1625,986402681496150155),(1626,1121530463808970936),(1627,1121530462734844057),(1628,1085497267669303441),(1629,1062978718568915114),(1630,1085496716705767594),(1631,9187491972433707245713),(1632,123709085163665),(1633,1013397887625928849),(1634,963817603619627039),(1635,8966135553199758000274),(1636,1013428677642551441),(1637,1085496718316142761),(1639,132506990633136),(1640,508942495779258400),(1641,436884901942657053),(1642,1753183),(1643,1053959968803962939),(1644,1089988765822926907),(1648,1121523315305423032),(1649,132505715474608),(1650,1085491219214500000),(1651,1121512869475221688),(1652,1121520016233332893),(1653,1121520016166224029),(1654,132506923524272),(1655,1085497268072161446),(1656,132506923434160),(1657,71032693901010236931973167),(1658,8301998650772918083643),(1659,123709420159062),(1660,8670987648569691422859),(1661,129207784661199),(1663,129206173704365),(1664,963823652343128097),(1666,1089988765688979542),(1667,7895895597313065795670),(1668,136905506619549),(1669,9187559539074112331944),(1672,1085497268072161425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1a111c2031949 0x61430582150cae 0x20840f98197008e 0x231c252829f0a1a) (w 0x1bd43c1875d0f16 0x135a023c1bd0ba6 0x11c2c58a8108ca 0xa1c14482850d6a)) (q (w 0x16ac3c284ad053a 0x1e1c3c482030a82 0x15045c684d4808f 0x6160c187890406) (w 0x12c40c284ed15cd 0xc8c14486b50ae2 0x6f411180470976 0x60c3c481a10f0e))) (q (q (w 0x1804399871b0326 0x25fa023c7490f02 0x3444573418389be 0x13b421c85c6830b) (w 0x3404023419384da 0x8aa023c7490f02 0x206c64941a18406 0x8ae67a829c8447)) (q (w 0x1e340238cf30bf6 0x9ee399871b0e92 0xc8e2a385fb1555 0x1ad434c815710b9) (w 0x19e4144825f0eda 0x1f7414e829f00ea 0xaca1c3c5fb03ea 0x2c1c54086f709ea)))) (q (q (q (w 0x2b8c0828535095a 0x19e41c785650ace 0x8040ff81fd0f12 0x1e2c1c381fb0406) (w 0x6f42a380470646 0x1c6c13d87870e66 0x41636887490f1a 0x33da13dc21d1441)) (q (w 0xa5a082c047020a 0x1c7c445825519ea 0x33cc11585ff0f12 0x11c3a487330e36) (w 0x6f40858c608457 0x1dfc3c387330da2 0x1ccc67a822b0e36 0x116408280470e92))) (q (q (w 0x11c22c884b008e 0x41626081f6808f 0x1d240238cc50da1 0x11a44748ce8808f) (w 0xa5e1328b748457 0xc8e40c88c50f65 0xe1e2d085a50f89 0x18ca1e3c0c71531)) (q (w 0xb24621436786ce 0x111a1e4c8ab0db6 0x1f721f2c49307ca 0xb2445644118402) (w 0xc7c15944d5915e 0x15c627b85c68a1b 0x14ee2a2853b0ef1 0x2f3c33b835f0d05))))) (q (q (q (q (w 0x15342a587748ca7 0xdb420587c28caf 0x10f234cc4950926 0x170c1ea86f585ea) (w 0x82c2b3471b8b8a 0x314a3c1c38109e6 0x9bc2e247e58022 0x162c26b426f8b2e)) (q (w 0x20662968cba901f 0x22be2e685d10f79 0x17d2462c0c301f1 0x73c0fa494198aa) (w 0x824105870492e7 0x1f0c29387be92fb 0x20615a808093eb 0xf962fa85e907c9))) (q (q (w 0x1e8a508c5d10f41 0x80c3d14a218a4e 0x1ddc2e5877a959b 0x27f610189fc9657) (w 0x2d4e3b785d10eed 0x1de2108c2010421 0x159a5c6c54d0a82 0x1b43394bbb89ea)) (q (w 0x2a1436c4bcf8e8e 0x314e24e87549887 0x31de35f81030f2d 0x1d22327c6030c9d) (w 0xa7a651c7810c02 0x17541f24ca58b62 0x7c414e43e58216 0x1b5a0f8c5eb04fe)))) (q (q (q (w 0x4243594ca79892 0xa244ff4cbb8ede 0x331627385c693ff 0x22bc3ca85cb0f31) (w 0x1e40c78bc0915f 0x23325e0c03501aa 0x1712666c7db0956 0x173c3bd46498c92)) (q (w 0x2fe05f80f299b7 0x7c266ec20118f1 0x1efa66fc13d0c02 0x13ac2b34905920a) (w 0x33d62ce877a99e7 0x2f6201dc2690075 0x31ea67bc52f0522 0x25267ec20b09ea))) (q (q (w 0x17fc54b4d0180ba 0x7c62f281f09a07 0x1e7a1b7c63906dd 0x151c46746399396) (w 0x5240a88668919f 0x343e1ea80f49a1b 0x34161c38d050f19 0x111a689c0d10c7d)) (q (w 0x1eda1f6c44907da 0x1e1646387850b4a 0x345636f859f0dad 0x10c621880c101ed) (w 0x4400680130cb1 0x34660a486b29a2f 0x24a68dc03d1a01 0x34760768b4700c2)))))) (q (q (q (q (q (w 0x1aba68fc59f1925 0x6f44c04d218262 0x348e2e7872c9303 0x6ac692c1dd0fc9) (w 0x2ee42e98c509a4f 0x1d042e987bc9a53 0x34b62fa8d2b98d2 0x34be39885d30eed)) (q (w 0x34c63a185d30f7d 0x34ce36c85d30d91 0x34d6098813b0cd1 0x331a620cc410db5) (w 0x6f43dd4d378e0a 0x2d6c3354d398e7e 0x1d43644b5b9a6a 0x168c3d94d358e62))) (q (q (w 0x34f62e786dc9a77 0x34fe36485d50da5 0x1df26a0c12d0d71 0x272c36f4d438b42) (w 0x53c3aa4d458dae 0x17543a04d478d46 0x4dc3494d498b9a 0x173c3cc4d4b827a)) (q (w 0x1a2a6a6cd490e6a 0x1a426a7c13d029e 0x34da6a8c69b0baa 0x1ed269bc0131852) (w 0x105c3be4d538572 0x17445a04d558d2e 0x355e20b87429683 0x19a26acc2670195)))) (q (q (q (w 0x51e0a38689029a 0x356e1e581e314d5 0x25a6abcd570d21 0x168437b41ed83da) (w 0x357624e87968def 0x12546aa835f0fcd 0x1db26afc48b0926 0x169c3c9476d9a86)) (q (w 0x103434f4d438efe 0x1e6c2d0877e9ac3 0x1e242d087c29ac7 0x359e18889589acb) (w 0x10f26b4c70510fd 0x317430c8aeb09ee 0x1eec2e9873e9ad7 0x35be15c8a149adb))) (q (q (w 0x263260ec5271839 0x174c3d94d7186aa 0xcb42b24d738e76 0xffa6bac66510b2) (w 0xb2c2bd8d7791ca 0x167c3a14d799386 0x3740b74d7b8e76 0x167c3db4d7d81b6)) (q (w 0x168c3e24d7f8b3a 0x360e2ce86869b03 0xd843424d858d0a 0xb2c6bb4d878ef6) (w 0x2bd465788589aef 0x23943ff89871146 0x1ffe60c82cb0d8a 0x261e03a835f0685))))) (q (q (q (q (w 0x30666bf8d810f71 0x16743e14caf8bea 0x33d667a877c9b03 0x1dea6c4c5a30f69) (w 0x2bca6c5c7750b46 0x363616588a307a2 0x1cca6c7c2cb07fd 0x346154cd799ae)) (q (w 0x30644a04c2b8022 0x1cc42ea876e9b23 0x265e4cb873e9b27 0xff420082e9087d) (w 0xe862c583a09b2b 0x87a6cbc2cb1009 0x30646964d998462 0x25fc25f83429a5b))) (q (q (w 0x366e0158190897f 0x1f0a6ceccd90e65 0x1b42479c68711e6 0x169c3c34d9f8b4a) (w 0x10343c44da18f66 0xd443294da38d46 0x169c3c4465386aa 0x169c35a4da58f6a)) (q (w 0x167c3cd46b58d76 0x167c3df4da78f26 0x26417980429b53 0x6c461140938126) (w 0x12162428c9e8133 0x236a608c5d11821 0x17dc4a648db8b42 0x2c4625a8b10929b)))) (q (q (q (w 0x330a611c17d1849 0x15344fe4c2582a6 0x8462a6821093fb 0x1f7a64fc1391729) (w 0x17444c04cc38272 0x36ae2a681f49303 0x1a624e3c489138d 0x167c2dc447988f2)) (q (w 0x11de23b84948d33 0x240a49ec93d17e5 0x17341f649038a86 0x173629f8ba687db) (w 0x30d2019c1630065 0x14f44a64ba78152 0x2d062408b40929b 0x14da4fec5ff13f9))) (q (q (w 0x4c423b45378412 0x2fce0758d1c88ef 0xfb2481c5cb1205 0x12042e643ed8902) (w 0x173624188ce8903 0x17b656980250bd9 0x1a1a0f1c1e30fc9 0x307a33cc6790b42)) (q (w 0x81441046f78dee 0x233e62286d6840b 0x30d634285cf0ce1 0x311635285cf0d21) (w 0x347635085d30d21 0x19ea243c40f090d 0x8126d6c6710baa 0x179c399420580d2))))))) (q (q (q (q (q (q (w 0x36be2a081f68bcf 0x1a2a6d8c1330cd1 0x4ac6d849bf937e 0x2b42c24db1937e) (w 0x1e1c20786a09b67 0x1ccc20587368f0f 0x1ed42a487788e67 0x1ff43dc47d38fa6)) (q (w 0x1e7c2a487709b6b 0x19f46a086d49b6f 0x102c2da4b5b96b6 0x36e62dc87429a83) (w 0x36ee20b836d0ccd 0x36f64eb83a90565 0x36fe52d84c303ed 0x28746bb81a50ffd))) (q (q (w 0xad45d146c58d8a 0x2c4e58982b28fff 0x2e8e1ff897916d9 0x6226bbc9410091) (w 0x184410b861d0006 0x12dc370400382ca 0x8940ca80030966 0x260463081f903aa)) (q (w 0x151c001c1bd1042 0x15143ba41658216 0x85e41286d8832b 0x12ce39d85d50f25) (w 0x26fc354813f0cd5 0x14f43cf413f9b62 0x34f436444b78f46 0x2ee42e78bb68c3b)))) (q (q (q (w 0x1edc2e7873a904b 0x1cdc2e787a4937f 0x36c62e7873e9a7b 0x102c3d14dc18f82) (w 0x1d0a6e1c7c30f12 0x371e3e28dc58b9e 0x371c2058cd90e65 0x206c6da4cd99a7a)) (q (w 0x1cce39987429b6b 0x179c69885d30f0d 0x37262e987a08bcf 0x315c3694dcb8e6e) (w 0x4245a04dcd98e2 0x1ecc00187929b9f 0x1d40b24dd198aa 0x1a6626f86989ba7))) (q (q (w 0x36526dcc4df1b71 0x87406d858107ae 0x21da6eac3b71492 0x97c6044dd781b6) (w 0x352c6a786ca9bb3 0x25c02e815c9bb7 0x5343394ddd8136 0x1cb40a78690829b)) (q (w 0x378603b8c209bbf 0x1d1a6f1c9cb0ea1 0xdec1a64b299652 0xc4c22983f7123e) (w 0x17443a54de580ee 0x162412f86669bcf 0x376434f4de99812 0x80c6dd88289bd7))))) (q (q (q (q (w 0x219e15f88669b77 0x2ca2683c0d91a0d 0x19cc3fb874b1bca 0x1a4c2cf84170b12) (w 0x2f42594c7510e5a 0x37b62498d570fee 0x37ae6f6859f1bd5 0x97c6f281a10d2d)) (q (w 0x35526f4cde91812 0x36ee6dd81a11bca 0x37a20d0c1a10ee9 0x37c5948deb1b76) (w 0x2ca600780490fb6 0x36ee39887f70edd 0x3646f2cc47008d 0x167c3fb4b299652))) (q (q (w 0x1f6c3a8872d0e96 0x37ae6f580489bd3 0x364c522c0771489 0x229c4bf835506be) (w 0x80c2c489ab1b5a 0x26aa6f6c4df0b3e 0x29146d64def8b3e 0x20a4453835506da)) (q (w 0x37c44c38d929be3 0xffc15a8def1a7e 0x37b4201840b008e 0xf457349878406) (w 0x1746f9c0951be3 0xd543fc807702a6 0x1aec24b835f0eea 0x17542234df596ce)))) (q (q (q (w 0x11c1fe83990e76 0x42c6fa84030816 0x261c39d86d70f26 0x1243ed8de91bd6) (w 0x2b0c3ab4deb9652 0x124c205804718fa 0x2b0e3a8872d0b3e 0x1cc26facad70d65)) (q (w 0x12745b18cdb99b6 0x12bc6958317121e 0x11c6f783fd0766 0x37de24984030816) (w 0xffc1d388670341 0x100c205804707fa 0x37ac5618df71306 0x68602487db1652))) (q (q (w 0x1dc6f9837b15cd 0x60c36b4ac380ba 0x1aa456186cf06be 0x52409e8ddb1756) (w 0x122c6f48ac38406 0x1a4a594c1290092 0x1194357414d829a 0x2b0c59486cb0262)) (q (w 0x12424581a10252 0x21de06c88768343 0x102c20b80470d26 0x1fdc3a584930806) (w 0x2b0e375859f0e5a 0x4c0318291024d 0x37c4079826504d2 0x34409886af0176)))))) (q (q (q (q (q (w 0x4a46ed8bab0d96 0x122c3a886eb1586 0x1be2561c1a10fb6 0x3ca594c6e70baa) (w 0x2ca26f4c0bb02a6 0x20926f5cd4d1492 0x5d40bb8d0718fa 0x37ac6eb868d02e6)) (q (w 0x100c2058417008e 0x244a6f5cdef0926 0x35fc06d8dd5043a 0x1cec24587f7102e) (w 0x100c52449138f26 0x26ac5b388171afe 0x244e3c989130d76 0x102c3f18877008d))) (q (q (w 0x122c48989830806 0x102c524804690ef 0x173c3db89830806 0x37ac39d864310ee) (w 0x21de56181a10fb6 0x1aa40688df11bd1 0x95431f8ddb1756 0x137c2cf848b0b72)) (q (w 0x4f436b8183091a 0x2b0c10188770292 0x1d1a0d0c0490342 0x125c1aa835f148a) (w 0x1a4a246c5890ce6 0x102c20b8047164a 0x1d4c3ab848d0806 0x17542e985cf0e96)))) (q (q (q (w 0x11a246c72d1bc6 0x1626201840b07fa 0x21de05480b10926 0x1d42246c48d0dd6) (w 0x43c3a585d514da 0x1cb436581310d5e 0x1b2a489c7db091a 0x2c960868ac39a42)) (q (w 0x1bac59287f70e95 0x1cb42cf848d1226 0xa02246c7db0ea2 0x1dd2140c1bd0426) (w 0xc9c1aa835f1292 0x123402487db1bde 0x3644c349138342 0x102c20b80471aa2))) (q (q (w 0x37d24c3c4b31bda 0x25fc1aa835f069e 0x43c02a820309be 0x12340268913130e) (w 0x2c960d087db0092 0x2c94690c8b10539 0x244c4c3810f0406 0x6843ed8049091a)) (q (w 0x31145318d5e964b 0x14746954a6381b2 0x298c1fe83b3095e 0x100c2058417008e) (w 0x14c4898987164a 0x123402487db00aa 0x16244c149138342 0x37bc32180a90162))))) (q (q (q (q (w 0x244c0d0848d0fb6 0x2c9643b8b28930f 0x35fe0548d070d19 0xecc37385cf0ca9) (w 0x11c6bf85890162 0x2c944c1840b082e 0x6842468913130e 0x261e08786a89227)) (q (w 0x244c09e87db1a89 0x34fa592c1a1091a 0x4343544987930e 0x2c944c38d3f0c7e) (w 0x12344898149027a 0x370c24941a18342 0x1eec3e083171286 0x17542e985cf0f2e))) (q (q (w 0x1cfc3ed848b1396 0x1ed2246c1a10f6a 0x320448f491394da 0x17543cb83391842) (w 0x173c3e085d30f76 0x265c40f49878e7e 0x124c2018dc314c6 0x1afc1448987167e)) (q (w 0x244c2ea8797021e 0x1d54245848d009a 0x1f7a246c1a10e7e 0x31f4023491384be) (w 0x1a8c64280d10572 0xa2436d8b3f00ea 0xc4423287790d7e 0x1f041dc845305fa)))) (q (q (q (w 0x174c2e787970f76 0x1cfc3aa89cb0baa 0x123432c88770cb2 0x6843da80490fb6) (w 0x123409e86da891b 0x2cfa0d0c1a10eaa 0x364232869f1162 0x16bc2ac448d98fa)) (q (w 0xea42c045af853e 0x1cb42ea874a90ef 0x52409e86a8930f 0x1b3a531cac31397) (w 0x1b5a536c747027a 0x18fa561c751027a 0x261a592c6eb027a 0x17543cb4d45827a))) (q (q (w 0x1ff43e14d7f8e7e 0x1cac1018cd29bc7 0xd326f5c74319a7 0x2b9c15f837b15d2) (w 0x31e40fa868700ce 0x1ee429e87bf120a 0x1d643e1872b0406 0x23ca574c7431036)) (q (w 0x1f740da85190a3e 0x1d425f48f38d0e 0x2b9a25fc53d06be 0xc5447980770fae) (w 0x37ac361853d15d2 0x80c6f184bf0efa 0x1f0c3dc872b0eb2 0x12fe0d0879b0dbe)))))))) (q (q (q (q (q (q (q (w 0x241436f80751b55 0x250c18983170efa 0x378c40d8c19097e 0x1f0c39582030f72) (w 0x375225fc1a10eb2 0x1e6c5b386c30176 0xedc63e8403016a 0x306406d8a49043a)) (q (w 0x12fc32d87fd1036 0x1d643dc87c30916 0x139442444bf8342 0x1e6c3a186df0cbe) (w 0x1ff623286c289cb 0x1b0a479c5d50e85 0x1e6c3a1846519a6 0x1e6a574c75911e6))) (q (q (w 0x12743be48f391e6 0x68457487c296cf 0x13945b344bf897e 0x6843e184bf009a) (w 0xa2454b87c289cb 0x1394087872b0d86 0x12fc0d087590e86 0x10041748ae689cb)) (q (w 0x2a405883fd0226 0x139432d87c31b6a 0x247a574c4bf0342 0x2d9e1fe840105d2) (w 0x2a40588ae91b6a 0x6843e184e50cb6 0x1d424244e5897e 0x30843be835f0e56)))) (q (q (q (w 0x357a574c7b90f1a 0x32044b2833901b2 0x2ba41d9891f055a 0x2ba63e1804d0dbe) (w 0xa243ac8a970e55 0x2ba432d810d0d86 0x34c46e385d50f36 0x1f0c25f84e50e86)) (q (w 0x1b7a25fc1a10eb2 0x1d6425f84e5827a 0xf3460b41a18342 0x1d4a25fc3c1055e) (w 0x1c22574c7510a86 0x150c32e470980ae 0x36440244c178c86 0x12fe25f881e9903))) (q (q (w 0x15343ba83151079 0x1246408caf0a96 0x2a6a41ec1a1095e 0xaca54dc04918aa) (w 0x241c5438cd394f6 0x34546e98775150f 0x167c5778d918f66 0x2a6e54d8d771af6)) (q (w 0x20f42b481a10092 0x42c5074db5895a 0x35ec649873a9bc7 0x1f5c2a94deb8092) (w 0x1464141804f0e12 0x1dd4085831519be 0x152c2a687510dae 0x1240d085270bea))))) (q (q (q (q (w 0x334a66fcdb51bd6 0xffc1d48afd105e 0x1f8c417c0d90b12 0x167c29384930806) (w 0x20f42458cdf102e 0x2a6a41ec1a11b6a 0x6842568c810ad2 0x77c6114a9b8092)) (q (w 0x12bc640cc1d1222 0x36d60d08a9b19bf 0x37ae0b7816b1221 0x1fc42148529148d) (w 0x292406d8dd5103e 0x36d46f58de5076e 0x20f40d0848b1536 0xab4196895a907b))) (q (q (w 0x2812523ca8d0696 0x97c46d4a0585fa 0x12468f879291b7 0x94a41ec83d1537) (w 0x2f5446181a5035e 0x94c4f08db58a4e 0x1ccc4178d569bab 0x229c29384930806)) (q (w 0x68424585d51a92 0x77c60e4d49907a 0x260c3a54d579222 0x2f4441780469bdb) (w 0x149c6f684030816 0x20f46a48d4d114e 0x2a9c3a9482f8342 0x1774667483d8ea2)))) (q (q (q (w 0x36418b868c999f 0x375c20b858908a6 0x1626201840b008e 0x6840248c811281) (w 0x3e24a0cc19095e 0x1d1a6a4c2e905da 0x6543d94dd7978a 0x167c2468750832b)) (q (w 0x20bc4a085f5102e 0xde457e834a891b 0x37be293891f0622 0x152c2a68c550eea) (w 0x6844178049091a 0x6846408d2a891b 0x34726f9c4af091a 0x11c63e80d913ba))) (q (q (w 0xecc6f249dd988e 0x20bc4ee848c988f 0x1624249448d9be6 0xd2a246c82f091a) (w 0x311c2464589920e 0x32ba246cdf3105e 0x15243bb49dd9a9a 0x1220cac1950a86)) (q (w 0x32044ee8c4798aa 0xb5a4eec1a1095e 0x311c69642d79a92 0x149c2288514988f) (w 0x68425789dd188e 0x229c6bb49dd891a 0x3642657c81b188f 0x2bbc6238d7b0b3e)))))) (q (q (q (q (q (w 0x32bc25685690342 0x27744538a9b0092 0x2bc05885849537 0x1a4c2cf8b0e988f) (w 0x124c20b87e31a3a 0x3154230896501b2 0x122c6f283b30092 0x20da3f1c9dd1536)) (q (w 0x12346f5805500a6 0x33fa54dc7e30342 0x36d40d38c2908a2 0x311c2c085931baa) (w 0x2a6c05780a90162 0x27743f1848d0342 0x53c3334451905e 0x351469f448d82a2))) (q (q (w 0x20be5618d1f0fc7 0x11424eec3811489 0x298a417c049105e 0x1146228882f08ca) (w 0x1cac2a588f30be9 0xe04659482f8f72 0x2c3e649872a9537 0x25062288dc71281)) (q (w 0x20da417c451105d 0x7d43df81b5062a 0x152c034820118f2 0x27c2649c6df0f72) (w 0xd44256830d057e 0xe0403b89dd069e 0x27763a18c930d0e 0x152c10083611b7d)))) (q (q (q (w 0x89405149f180ea 0x260422581d503fe 0x2414180882118c2 0x1d0c08587b10f7e) (w 0x3212051c72b00ea 0x6d4261851905fa 0x1d42a581f503ee 0x2bfc3368dbc83ab)) (q (w 0x27d40ea81fb15c6 0x27c434380a30a02 0x20bc40d89dd0efa 0x6842a7879b11e6) (w 0x196c3ac86df0f72 0x25042b484510e56 0x7e42618c848147 0xc4c482877d00ea))) (q (q (w 0x206c4a182fd062e 0x7563dc872b0a96 0x16240fd8a610ef9 0x146457e8aff036a) (w 0xc5c48f89f5055e 0x75458785d31a62 0x152c4a080a30e86 0x1ee40d0854f0e56)) (q (w 0x28e228865b0dbe 0x334a0eac2230f71 0x2d44ab83d9120e 0x7541db80db1492) (w 0x250410e872b0342 0x207a0eac4510146 0x11f440d83b701b6 0x1ee4395854b03aa))))) (q (q (q (q (w 0x1b7c3ac80a31282 0x1e6c3a185d508a2 0x36c63e41d588a2 0x88c644878c8447) (w 0xbf4188877d00ea 0xee42c28453095a 0x152c4a0821d03aa 0x114436f87b90e56)) (q (w 0xc244b340a38146 0xc4437e898c83ab 0x1b4c244876e844b 0x4d434b43d998e6) (w 0x1e4c24186d688fb 0x24fc45282b28913 0xf64166891508be 0x1cae66a80dd189e))) (q (q (w 0x2c48a83c112c1 0x17b600585ec8f1b 0x94a40fc2ad10c1 0x28742bd84d917fa) (w 0x18fc24186f88af7 0x1e5c24186da905f 0x1cd4102867a9283 0x81624187950e3a)) (q (w 0x120e38e84830d8d 0x21da363c9750695 0x1441a8471d8b22 0xafc4eec34b10ef) (w 0x1c744f8c97510c2 0x20bc1ec845f049a 0x313c425872b01b6 0xea41fb86c693eb)))) (q (q (q (w 0x25d41fb887708be 0x22da363c45f0752 0x100c21185870b6a 0xedc5248581116f) (w 0x208257fc45f043a 0x81436c86c91882 0x19c03b84831282 0xea4159830d069e)) (q (w 0x12244a08aff105e 0x27d422f893f0e56 0xff2102cc4f1096 0x8142be845f116e) (w 0x250457f882f1016 0x313c42589f50912 0xea449d42058e56 0x24ea241c37112ea))) (q (q (w 0x1c2428c8a27066a 0x20bc10284ad062a 0x122449f872b15fe 0x212c4fa84831282) (w 0x1612102c45f189e 0xf62241c21d076e 0x24ea102cc4f040a 0x21821d5c93f0756)) (q (w 0x212e06d8489927e 0x218445bc4210991 0x335462783d91277 0x3d2102c45f040a) (w 0x1084669494187a6 0x10861be84230836 0x36c1fc86c7105d 0x2e4c49f82bf0992))))))) (q (q (q (q (q (q (w 0x3354102845f0842 0xc546f542058e56 0x81662782048843 0xf62264c0db10e9) (w 0x81610283d9989e 0x235c24c816f1439 0x1444b686c78596 0x117c42c82cb06a2)) (q (w 0x81666a82050e56 0xf62395c2030aa9 0xb4c26c4205840a 0x21d627482c5105f) (w 0xf62417c2f1105d 0x816102845f10aa 0x19921ecc44d0699 0x218222fc8590656))) (q (q (w 0x1c240e248d7857e 0x27d612f890092db 0x289e341814b0d45 0xfea57fc0090639) (w 0x2db43e343fb858e 0x1cc45b2873e961f 0x139c5a24b6d8ce2 0xf661ec83f89727)) (q (w 0xf3c1ed88a31425 0xc741a94bfd8846 0x3ec11a80c2989f 0x5043564c7381ea) (w 0x8142fa4c938d22 0xc661958318995f 0x32ce29d853f0f75 0xffa66ac1bd1b55)))) (q (q (q (w 0x1ab268fc0250042 0x1cd4398873d1372 0x1b646388b409a5b 0x19a26a2c6d30d9e) (w 0x1b3a334c139025e 0x2862621c6d31886 0x167c3ba4a19840a 0xe6450c4d498efa)) (q (w 0x317c32f86d49aef 0x29b43b84d918f42 0x1e8409e875294db 0x36d609e874a9b57) (w 0x1dc43a381510ced 0x36466c8878e9b7b 0x1b4a6dfc2050929 0x36ac36c4db59b6a))) (q (q (w 0x1b4c09786b69bab 0x1a4c09586ca9bcb 0x4d4344412b8d5e 0x2346468874a9be7) (w 0x12726fac2050925 0x2d043a94df7827a 0x2efe1028bbe9bf3 0x19f26fdc58f1481)) (q (w 0x1236246869d0296 0x37f63a385450ea5 0x29824d7c9af0db1 0x7ec4548a61837a) (w 0x37fe6da878e9153 0x1d4244cc3311131 0x1e82700c7470a92 0xcc453d4e0398ce))))) (q (q (q (q (w 0xcac67f88989c0b 0x38266bb8b129c0f 0x382e3ac859f0ea1 0x14ee29d8cb30eed) (w 0x162659cd770af1 0xcdc4e0407f80fe 0x13342be49c18662 0x4dc24e4e0d8b82)) (q (w 0x384650c86ce9c1f 0x2942706ce0d07f1 0xe2c2504a519a3e 0x37ce0978df29c27) (w 0x1ed2701ce030da9 0x71428c4e158b3e 0x1d1c50386969c2f 0x38666ed8492940f))) (q (q (w 0x386e3b7835f0f2d 0x1ddc14481bd18c1 0x1dde3a38cbb0d66 0x22c4144859f0d85) (w 0x387610284469977 0x81470fc8a70be9 0x8143bb80489c43 0x1e6c5a087be8eef)) (q (w 0x12403a8dd10b3e 0x37461028d1518ae 0x17d2711cd49195d 0x21d40ca8e231ba2) (w 0x11bc43088a70ad2 0x38443b74e25840a 0x111e63884469c23 0x2dcc3cb4e27840a)))) (q (q (q (w 0x389c3cd869b0e96 0x229c58983990092 0x1c4434b4b73840a 0x1c463a3877d0d66) (w 0x369a3d9cda90f65 0x345462b87b31682 0x2dcc3888da79c42 0x384c09f47118a76)) (q (w 0x388a09fc7110252 0x1282388c8a71b4e 0x1c421c5c38b02b2 0x389429d813f1636) (w 0x11bc430846708d6 0x1d1c2fd877c827f 0x1efc0848ca08e23 0x2c6e10285fb0d86))) (q (q (w 0x2dce3cd85fb0e95 0x225644a8c9b0ea9 0x204a58dcb1b1bf1 0x31c458d4c9b858e) (w 0x11bc09f871116e6 0x1e3c5e88492827f 0x267c34b4b1b840a 0x2f466e786b8933f)) (q (w 0x1e8435c8c5f14d1 0x234458d4a69840a 0x1764198856091a3 0x16142c08475099a) (w 0xff41fc824d0e3a 0x81463888a715ee 0x11d4432871c95ef 0x2efc33d88a915c6)))))) (q (q (q (q (q (w 0x524144854518ae 0x1adc3c787950da6 0x229c57b876f0e96 0x374471048659136) (w 0x21940ca889b0eee 0x378a3bbc13f0ad2 0xa2459f869701b2 0x1d1c3be86b30d9e)) (q (w 0x357a432c2050ee2 0x36450748a9840a 0x229c70182051152 0x1b52454c89b18e2) (w 0x298c3a686b9025e 0x229c4548864941f 0x35743c74865941e 0x1ddc50788650ede))) (q (q (w 0x21d46a44777827e 0x81444d8ae70bea 0x22a643a8ae690cb 0x81409f889b1c3d) (w 0x167c6e9804895c7 0x319c3d94af78daa 0x2b8c4548b1b9a2a 0x229c09f877710ca)) (q (w 0x65470484d490cb 0x11c423988a710ca 0x22a43c948658eee 0x1e542a28caf0b3e) (w 0x229c432876f0f36 0x21963bb813f1136 0x22a6102853b1c3d 0x38441028a19135d)))) (q (q (q (w 0x11c44538b130732 0x2c6c6a449af88e6 0x4fc44d88a9135e 0x12723bbc8650eee) (w 0x1dbc3c787971b6a 0x4fe09f88650eee 0x1dde3b885450f41 0x3d2432ce150f85)) (q (w 0xb22454c0bb01a6 0x17d24d7c5d51c12 0x17545ae8cb309aa 0x8143fb44d5840a) (w 0x26bc26a87d28fef 0x2cc226ac46b08ce 0x1dc46db853f1442 0x135609f87f709aa))) (q (q (w 0x2d7443084e91965 0x226c44a888708ce 0x13562ea813f09aa 0x12ac19a8aef135d) (w 0x2a3c34f44e99662 0x26be2f1859f1162 0xe92510c5d51c39 0x197c17f8119016e)) (q (w 0x1a9c36182891442 0x15a41f089af0f62 0xff44eb80d905b2 0x382c6a48a210732) (w 0x135463884e91a2a 0x36dc31c40b7827e 0x226c3d384e90233 0x175409f80b708de))))) (q (q (q (q (w 0x2bbc23a40b7840a 0xe9659884ab066a 0x2cc42ec8d771349 0xb4c59344d58baa) (w 0xffa31cc4ab058a 0xe2c06c8dad0ffe 0x1e5c48b825f1aa2 0x15242cf8caf11fa)) (q (w 0xa2436986390f26 0x2dcc430846f0d6e 0x1dbc3cd874b0f1e 0x8f205bc13f016e) (w 0x31c4510423d855a 0x1dbc6698d5c8fff 0xf3c23a83310ffe 0xe9411e89d70732))) (q (q (w 0x23f605b848b027e 0x149c4d7cd5d0edd 0x1b6a274cb3109d2 0x122510c6cf06be) (w 0x24ba547c2050cae 0x2cd430f8adb03f6 0x1dbc3a58d5d0a4e 0x226c5738a8f0fee)) (q (w 0x23f427484730916 0x2cd2571c13f016e 0x3743ec4b139aee 0x1144589879a8fb3) (w 0x345457387d90342 0x23f42748ae30bd2 0x2dc245889b027e 0x175450c40b7840a)))) (q (q (q (w 0x38141e7847489d3 0x8f247ec86113ae 0x149c59888fd167a 0xbc417387ee91fb) (w 0x2b8e1d284a110c2 0x2c4e1028aaf0d71 0x2c6e4eb839910c2 0xb9c1fc8399088d)) (q (w 0x2b8c58d823d0942 0x175405b8129027e 0x135436a4447840a 0x111c23787a70232) (w 0x46610285d5027e 0x226c44a846f11f9 0xe140a2867a888f 0x119c23784a10d6e))) (q (q (w 0x111c08c874b0f1e 0x46609f80b70252 0x135608c8a63016d 0x82c07e848d0299) (w 0xa4461481a70352 0x187c56d828f0246 0x149c53282b3166a 0x11c4239848b0252)) (q (w 0x1c1401e8b748247 0x376c3f781a50482 0x14bc2ec857f1756 0x2cc425582c509b6) (w 0x1220a6c48b0252 0x288426f85590406 0x1f4c09e86df0db6 0x17d20d4c2051586))))))))) (q (q (q (q (q (q (q (q (w 0x6a410285d51c16 0x5343e98129088e 0x46426a812315ce 0x4646da813f016e) (w 0x2f443b840b7816e 0x12b4121857e8233 0x2184091c4ed1706 0x4fe2c585c10c32)) (q (w 0x2d0c4e0807f02e9 0x20c4136833702ba 0x23ac119829303ca 0x38341db83cf08ea) (w 0x162c2e086190632 0x1fe05b813f0226 0xa0c0248c5b1a89 0x2bbc2bf88eb0426))) (q (q (w 0x229c2c5807f095a 0x1fe10280b7027e 0x186403f812315cd 0x1fe05b858b0b82) (w 0xa6a091c58b146d 0x1adc3cb82890bfe 0x1c8c09487ff0e96 0x170443084f105e2)) (q (w 0x4fe30c82550b16 0x1bbc11981eb0525 0x162c09f823d11d6 0x4fe1e783990c32) (w 0x6a62fe86010ea9 0x9063c784e90da9 0x175450c8c331c21 0x376a18cc241135e)))) (q (q (q (w 0x13c418c824104da 0xe6409f846f15ce 0x186403f81230af2 0x1fe05b858b0b82) (w 0x149c56d8b350565 0x4fe68c8746816f 0x100c5348a0f0925 0x81403f8b2d1136)) (q (w 0x8f41d28e048483 0x1e3c4ec86b68633 0x11d418c82410e96 0xf542018b2d1136) (w 0x1dc219bc20500fe 0x3642223c7a1150a 0x386226ac33708de 0x226c23984030fe2))) (q (q (w 0x1fc26a820508de 0x1fc446844d5866e 0x19b426a45f58f1e 0xcde03f833708e6) (w 0x1afa08cc1190f41 0x4fc23d87550292 0x1d5226ac2050926 0x274c13e47ff9022)) (q (w 0x42414483990b6a 0x1ae43d18b130f3e 0x16d62ea87a70e9a 0x20464328a311a91) (w 0x9041d285b509aa 0xcdc44a84030baa 0x906102807f165a 0x1d2c3c78ad70d6d))))) (q (q (q (q (w 0x1fc2018b2d0482 0x2bdc2234241840a 0x1e9c3b885690f42 0x1a643cf4447840a) (w 0x1a7412f844717fe 0x1d343d18ae70fe2 0x225403f84030f4e 0x904239846f066e)) (q (w 0x11ec4cf8746888f 0x2254503447b9a8e 0x353c24944d5840a 0x129a2dac205112a) (w 0x1d4c3aa8301176a 0x100c26a80490b6a 0xcdc03f87f1040a 0x129e223824108e6))) (q (q (w 0x2254201847b0925 0x204223dc7f1040a 0xf54201843f17fe 0x11ec3f88205112a) (w 0x1fc2ea8447094e 0x904239846f066e 0x90423784730bea 0x90603f8337112a)) (q (w 0xcde33684730631 0x338a08cc4230231 0x21fc117829303ca 0x162c4758a75095a) (w 0xf5423a83350662 0x10fe03f82410846 0x123c09f835f1a8d 0x4fe10281a90926)))) (q (q (q (w 0x4642158403087e 0x124a08cc07f0482 0x100c35b8143109e 0x10ac34d84230f1e) (w 0x10fe102807f0482 0x1adc0a184031bd9 0x4643c7842b0d36 0x81403f82410846)) (q (w 0x1fc120842715ce 0x175414188f88233 0x42621186b90212 0x16041cc8a191109) (w 0x14540f58c29045e 0x17542c5883509e6 0x10ac2018109027e 0xcd4195843f0213))) (q (q (w 0xf5447584750662 0x90421181190b16 0x9042138ae700fe 0x26e4365407f80fe) (w 0x1a2c0a086a88233 0x2ee2095c12b1be6 0x19f209fc2090416 0x109425041438fbe)) (q (w 0x10fe12a8c088483 0x111e39b8ddf18d9 0x11ee1e783d513ad 0x7d2249cd350335) (w 0x1cfa253c2031a6a 0x26e436444d5893a 0xc6426a45b58e62 0x2b7c0a684d48633)))))) (q (q (q (q (q (w 0x1fc573873117fe 0x1abc4dc8752829b 0x1b0c4dc87be8beb 0x31aa408c5f50bf6) (w 0x51433548d1840a 0x30243bc48f98d52 0x139627287a691fb 0x267e293855312b5)) (q (w 0x1224d7cc291ad1 0x1ab24e0c2051812 0x1fc39e87350b6a 0x1f6443a84508b6b) (w 0x10a422349d3840a 0x1d0c39685fb13a6 0x2c046ef44478e6e 0x1f642288495058a))) (q (q (w 0xd7c3a1872d0bf6 0x377c24e4495840a 0x111c39f84950852 0x16d42378ae70e6e) (w 0x24ba223c07f0e62 0x2cf405b81fb0252 0x97c34840b78c3e 0x4bc5b6829f0716)) (q (w 0x1cfc10184df0d92 0x218431c873b016e 0x17ec2358467165a 0x12435687430e5a) (w 0x2de102807f088e 0x52423d831908e9 0x2dc39b823d074a 0x1ab43968731088e)))) (q (q (q (w 0x52424e40b780fe 0x1cfc12f8db88633 0x326c20183370d22 0x114439d8d7b0fb2) (w 0x11bc5738737029a 0x17ec22380b708e6 0x81403f87430e5a 0x12b4121887e816f)) (q (w 0x18642e084ed1706 0x16d42398ae71676 0x1cfa0a6c0b70b16 0x9b42788c931812) (w 0x218430c85c104aa 0xcde396858b165a 0x226428c81fb0925 0x111e19587310a9a))) (q (q (w 0x1774223853912a9 0x52423d88eb08ea 0xcdc39b823d074a 0x1fc396858b0d5a) (w 0x81405b814d0092 0x264c42f8bb8866f 0x11cc67b8ae71676 0x1fc0a683370b16)) (q (w 0x19a447c40b7816e 0x275c23d8bf6829b 0x309c57a4337816e 0x8141f343a5957a) (w 0x111e102849687cf 0x1242224c2050891 0x814247447b840a 0xfbe10283ee891f))))) (q (q (q (q (w 0x112a1f5c20507d5 0x8141f4444b840a 0x1246102882887d3 0xd0a1a0c2050681) (w 0x8141a24343840a 0x124e1028982868b 0x2aaa24ac20515a1 0x8140244497840a)) (q (w 0x14e61028aae8093 0x2b5a2dac2051819 0x8141f24639840a 0x19a6102898e87cb) (w 0x223a414c2051355 0x814130488f840a 0x1146102845084c3 0x36ea0d0c2050341))) (q (q (w 0x8141934899840a 0x28e10280a2864f 0x1dea102c53517c9 0x112247cc7991372) (w 0x178c50a492f8206 0x1c9e44187269307 0x2272441c1b51499 0x756211837d03aa)) (q (w 0x171c2c781a71a6d 0x41c27881e70b82 0x33fc2b2498f97a6 0x4cc33949938a56) (w 0x9400d82fa9357 0x21844b3898e93a7 0x119c235845911d2 0x108c44485c0931f)))) (q (q (q (w 0x1aea444c58b131e 0x263e39d86d7134e 0x269e1c1855b14c9 0x15642ab81db1621) (w 0x1dc59d86c693b3 0x281e4a2885906ea 0x228a2f6c0210bd9 0x347c3634a318dde)) (q (w 0x29361e78ba2946f 0x128443084591671 0x29a661286c094c7 0x29021d2c45b0749) (w 0x2cec1598aab8b2a 0x104c20a8632955f 0x2b5e1d286c095a3 0x29d21c1c3831549))) (q (q (w 0x2edc4748adb8a6a 0x259c52081d10b2a 0x2b8e2738b4f0706 0x2ad43de88f90db9) (w 0x218422c86c1180e 0x99c5db853508de 0x1e1421181d11116 0x108c531849f15c6)) (q (w 0x2312531cae30f0a 0x13ec1e8817b0362 0x24fc1fe8cb71072 0x1ec06c826d001e) (w 0x23162118d1f02b6 0x347c03b884b0ca9 0x212e53188c50846 0x1dc462c0d902b5))))))) (q (q (q (q (q (q (w 0x212c1658a3707fe 0xdfc0ad484b8846 0xb2c3e4835101b2 0x23141fe4a379096) (w 0xddc4ba8a1307a2 0x231651b842314c6 0x218415f83d908fd 0xdfc46243d98846)) (q (w 0x11fa1ecc84b07b2 0xf661ec8abd08b6 0x12841bb8bfd12e9 0xf66531842307b2) (w 0x4b43ab82550fd5 0x11a41ed86c10b8a 0x20741bf89750d0a 0x212e53187c10bc6))) (q (q (w 0x1c8a462ca970091 0x22cc462484b9096 0x298c3e085e30eae 0x28de36e884b0252) (w 0x22c043836900b5 0x183c0c48001005e 0x73c30481710c36 0x7dc114825b03ea)) (q (w 0xa7439480691986 0x1d5c3528685040e 0x28dc08b815502ae 0xf64463884b0252) (w 0x17bc2f1870b0f5e 0xbe36e8a630f82 0x276404582dd0685 0x1fac64f822904b6)))) (q (q (q (w 0x80c03a85ef0bc6 0x171c26e8b6480b7 0x16c352826d086e 0x16ac3858685185a) (w 0xbc3bd8a630f82 0xe6c183405b8dba 0x1554203850307d2 0xd741ac84e30c66)) (q (w 0x415d8343068a 0x18dc326861b0312 0x7d40e7860b0c12 0xa7414f81970452) (w 0x80c03a80c91922 0x65c11488688003 0x7dc14e829f03b6 0x1374043c2030aaa))) (q (q (w 0x9b421b85c7022f 0x1da43d780010d4a 0x16ac2f785e30e16 0x1dec03a8a630f82) (w 0x12ec3c586dd005e 0x4bc53486a485bb 0xb7636e82dd026a 0xb74342813900b5)) (q (w 0x2b5a02dc4bb0dba 0x96c30542dd825e 0xa7414f8229051a 0x45c41c428d8bc6) (w 0x1b0414686a504da 0x178c38587af074a 0xbc3bd80750bde 0x18ac53187c10406))))) (q (q (q (q (w 0xb7425d85ab07c2 0x1d5c02486dd00b6 0xbac22c8af280b7 0x1e142118861055e) (w 0x29943de411780b6 0x116423786c111f2 0xab408b85c10bb2 0x108c257802f10c2)) (q (w 0xbe36e805b0f0a 0x1f1402dc9130d49 0x361439486dd0272 0x45e2f1802f0eae) (w 0x45c0aa88f10d81 0x36143a087290402 0x45e2f1802f0eae 0x3642128a4d07f9))) (q (q (w 0x3064394805b051b 0x1d5c6c281390f8a 0x1b742f1802f1a0a 0x1dc1a8405b822e) (w 0xa360ac828c822f 0x97c36e8135053d 0x306402d828d0d4a 0x1f142f18d050eae)) (q (w 0x22cc14d42dd805e 0xe3c672815706bb 0xb740fd82030f82 0xa34352813504be) (w 0x1d5c36e805b0e52 0xbc60c8d050f8a 0x178c1ae402f8bc6 0x22343bd405b8eae)))) (q (q (q (w 0x37d2146c06700ea 0xb7601787a50bc6 0x16c0a986a5082e 0xd76094802f0f4a) (w 0x5fc3708cf10f79 0xd7412c8aad0c5e 0x1ebc60c87c50976 0x159428f87410e16)) (q (w 0x1d5c39482030f82 0x2edc59d864882ff 0x6f43de8bb10a52 0x95414a80a1036a) (w 0x7fc3a085e90f5e 0x1ca410187c103fa 0x11c42d640a18eae 0x80c3e080a100b6))) (q (q (w 0x12bc02dc7570e52 0x5fc27384f109e6 0x80c3e085650ace 0x28609487570e52) (w 0x9b40d681ed176d 0xffc1e885c504ce 0x80c3ab417f87fa 0x25c031815c835b)) (q (w 0x2364189865482bb 0x4ec6df41ed869e 0x1e942f1868506da 0x9b466287c1005e) (w 0x1d4024413b8f0a 0xaca1b4c77b06bb 0xdd41bd83a5973a 0xf920f6c78503da)))))) (q (q (q (q (q (w 0x178c3ab8741027a 0x1e6401787a50bde 0x279409d826d03da 0x1b741f0802f070e) (w 0x4f43ab413b8806 0x27620f6c02f0f4a 0x664002822906ca 0x6b40fb80871812)) (q (w 0x1c2c3d788c50e52 0x9b466287c10bde 0xbc3d2875703da 0x4ec1b440058bc6) (w 0x1b74201800500ce 0x103420485a10b4e 0xf843c287a5080a 0x21e1c3802f13ca))) (q (q (w 0x21b409dc3651b7d 0x14038806f0c06 0x27c38587690f5e 0x1d5c09e8cc50f82) (w 0x1e942f1826d0e52 0x10143c28087005e 0x10241c389e5081a 0x1e941f085a70b42)) (q (w 0x1636e8403005e 0x106431e813b0555 0x143b487af01c2 0x1b742f18757027a) (w 0x1be2d5802f0f4a 0x2df2043c0dd13f5 0x95c12d817103b6 0x302454b863104aa)))) (q (q (q (w 0x1c2c3b487af0276 0x1e942f187570bde 0x100c03786a5005e 0x1e9436e8757027a) (w 0x2d7c3bd406f805e 0xc9c20b835f0d4a 0x17bc0378c190f8a 0x4f4002878b0806)) (q (w 0xbc3d286dd0eae 0x4f465287c480df 0x27e36e85e30eae 0xaaa09dc02f0f4a) (w 0x13c431e83d10a1a 0x20e420c85c507fa 0x100c070826d01b2 0x13c45a441998b56))) (q (q (w 0x2b040f6c5c70b8a 0x178c3ab813d063e 0xaae1fe802f0f4a 0x2eda1b4c0750685) (w 0x17143058597039a 0xa7c12a825704b6 0xe1e2f1870b0f5e 0xf462e280b304a5)) (q (w 0x4f415583870c65 0x7443d286dd0eae 0x4ec0cc86a50806 0x143c5806f0f82) (w 0xaae3d78769005e 0x178c3ab813d1581 0x2eda1ecc02f0f4a 0xc3410482b30b32))))) (q (q (q (q (w 0x1dec1c0834f1bba 0x101636e806700ea 0x1dc5db82091bb9 0xacc2bc85990702) (w 0xe1c319831f03da 0x1d5c09e87690f5e 0x74401787a50dba 0x13c42e28cc50d4a)) (q (w 0xe1c1b341ed8b8e 0x1a466180e30116 0x171c04c81ed0d0a 0x37406d865507b2) (w 0x178c3ab813d0556 0x100c0e887a50dba 0x1f0409d81990d4a 0xbc002878b00de))) (q (q (w 0x36fa037c7af0ed2 0x36c32a408b86aa 0x2e0c27d40e381ba 0x105c12f80e68277) (w 0x14cc59d4017802e 0x39e27981d10ac6 0xf14223841500dd 0xdd43e082b3035a)) (q (w 0x1f045f98cc48333 0x7ec10081ad0d0a 0x34143c287290eae 0xd7c384877a83db) (w 0x1f0426e897f06aa 0x1e942f18cc50b8e 0x252155c729005e 0xaac07680eb1496)))) (q (q (q (w 0x12c0f687dd0d0a 0x34406a816b009e 0xbc3d285ef0bc6 0x1b7412381b50e52) (w 0x1e2c0028d050f0a 0x2400780de81d7 0x24cc1f2879881db 0x17bc2f180ad0152)) (q (w 0x1b743a0802f0f4a 0x84167851283db 0x43bd81ed02d6 0x7140ee82050f82) (w 0x3ac35280ed0396 0x231c3c28d050b42 0x1c2c3b487af0f16 0x1ca43ab85ef0bc6))) (q (q (w 0x1b02000c6dd04a2 0xd543cc847715ce 0x178c3848b630fae 0x13c36e802f0f4a) (w 0x4071805700a6 0x24c1aa80a080a7 0x306426180e706d2 0x7ec36e85ef0f6e)) (q (w 0x1f043ab82010d0a 0x622049c729035a 0x24c25d85a9002e 0x2b140ff8aad0c36) (w 0x1dec03a81f903ea 0x13c02586a500a6 0xf8407180dd01b2 0x1ebc3a086dd0002)))))))) (q (q (q (q (q (q (q (w 0x1e942f785e30e16 0x31c3948757005e 0x4f436e4001836a 0x1d5c01787a5002f) (w 0x7ca000c0010097 0x12c16e4053832e 0x39e3c580050127 0xd541c0837b0331)) (q (w 0xbc3d285e301d7 0x39c06c86a50096 0x1b7439480750ef6 0x1054209806e8313) (w 0x1be394802f0f4a 0x142a0ccc5e3088d 0x178c0dc8521097a 0x3920dcc5e90bde))) (q (q (w 0x181c31880310172 0x95c12d81710c1a 0xdac1b281b9053e 0x1ebc0d6806f0332) (w 0x1e942f1870b0ed2 0x12c0638757005e 0x1c406c86a5010a 0x38c0c48a450f7a)) (q (w 0x1ca403a877b01ce 0xf642e240318dba 0xfd46ee840503f6 0x1e0c1a8847f0086) (w 0x306401887c11536 0x374071802f0f6e 0x1d43bd806701b2 0x62407386dd0e52)))) (q (q (q (w 0x1b743948189051a 0x3ac1a8403181ce 0x1e942f180770596 0x1a940718729005e) (w 0x10e02580e701b2 0x37d420b84130c2d 0x1dec2f8835b06ae 0x1da43d784bb0086)) (q (w 0xf8401787a50bc6 0x12c07380d90d4a 0x5c44b9829c8087 0x1c612b825b15ca) (w 0x18c4278831f0c69 0x95403885c70b8a 0x178c38587690f5e 0x100c02580310bde))) (q (q (w 0xbc3d28413082a 0x1bc0d687c10eae 0x39c06c86a50126 0xc60218c190e52) (w 0x1dc2b380991bb9 0x1e941aa83570ef6 0x1e942f18dbf005e 0x12c06e80e3005e)) (q (w 0x1bc0d687c103f6 0x39c06c86a50126 0x17c0f740718e52 0x182c1108bb70a6a) (w 0xa6c141807115a2 0x7f43e081d10062 0x1bc0fd81ad03fe 0x10c60c80930806))))) (q (q (q (q (w 0x39c07180d90d4a 0x178c38587690f5e 0x1ca43ab802f0f4a 0x37d2000c0010096) (w 0x1e9406c86a500de 0x178c3ab8201005e 0x12c39480010d0a 0x361c160843c8063)) (q (w 0x111c26c83d701c2 0x139c6628cb504c6 0x1e1468285a1000a 0xbc3d280310f16) (w 0x1844312818104aa 0x1a40fb81970452 0x8043ee81cf1986 0x1a1464f85ef0096))) (q (q (w 0x1ca43ab86dd0002 0xc63d7870b0bc6 0x29e41b6806f0065 0x1f7401787a50f5e) (w 0x7dc0cb8c9f0452 0x1d5c66185ef0402 0x434280690bc6 0x636e804b0e52)) (q (w 0x600080310f81 0x1f2468284e718f5 0x2645a3817e8063 0xafc04d832d0566) (w 0xd440508c7b0aca 0x30645b58783069e 0x7ec00080310f0a 0x1ca410086850702)))) (q (q (q (w 0xed44e140318eae 0x10e6cd83d08067 0x2eda025c05b0ac9 0x14d45a784b11472) (w 0x16e53a84e70a4e 0x7ec01883490095 0xf4413686a500de 0x12bc60c81d10322)) (q (w 0xffc1fe82bf0596 0x1e2c2018001010e 0x26a018c2dd000a 0x13c42b3404b82ba) (w 0x12c68f82d500bf 0x99c1368bb71362 0xffc1fe8d9b07a2 0x30640e88001005e))) (q (q (w 0x1ca4100868503f6 0xc4002878b0eae 0xff2025c2dd0806 0x9b4021c3ff0086) (w 0x744025806f0d4a 0x1e2c20180011832 0x27a025c2dd000a 0x16e01787a500b6)) (q (w 0x63427582691241 0xe9c6e9879880e3 0x14cc3de82b30e82 0x1dec36e8cf10aca) (w 0xb141fe84bb0062 0x1e2c201800107fe 0x16c0fd8729000a 0xda2025c04b05ba)))))) (q (q (q (q (q (w 0x42f783ff056a 0x1ca4002878b0806 0x1dec1aa805b8dba 0xc602582dd0062) (w 0xc9a025c1bd0f95 0x67c58840938bde 0x6602980188133 0xbc3d2835f00b5)) (q (w 0x14e16e80310f82 0x1dec6c780050f15 0x416e840300a6 0xf440d2813a800b) (w 0x1a92029c3fd0b8e 0x100c029826d00de 0xc43e081ad0002 0x143c28c190e52))) (q (q (w 0x1e943ab801705ba 0xd542474005805e 0xc62a08cae805f 0x1e9200bc0170ead) (w 0x32ba029c01708de 0x14fc657405b8a9a 0x5141c5868480df 0x11bc43086c1086a)) (q (w 0x5e3ab80170f4a 0x1b0204fc0771a01 0x5c352814100a6 0x1d464240178eae) (w 0x28620789b680a7 0x20a205cc8af195d 0xba44c640e18a82 0x11844a780e385de)))) (q (q (q (w 0x39e1b1834281cb 0x2532075c4510eb1 0x112a0a2c755192e 0xd542da415d85fa) (w 0x5fe11b85c482e3 0x6260f281e90139 0x14920cbc9e70ead 0x375c4c141998c9e)) (q (w 0x6b629c86ae833f 0x56a0dcc5e514b5 0x180463741cb84da 0x31e436a41e9977a) (w 0x1b2a0f6c67d0f42 0x1804339875318f2 0x1c320f7c84d03da 0x7ec0f741f380f6))) (q (q (w 0x7a40ee89110092 0x171427984af191a 0x222c30c85c7198a 0xafc2108a8c83df) (w 0x218445b8a9d12a6 0xdf4400845908d6 0x222449d41ff9136 0x32340f4420588b2)) (q (w 0x13c4110c5350b82 0x65c3a94263980e 0x8dc0f441978ea2 0x69c13182b30a66) (w 0x29dc0ff81ef040a 0xacc29985610b7a 0x241c10281a704c6 0x16b20f7c1ff03de))))) (q (q (q (q (w 0x7bc2b3856509e2 0x1baa0f7c1ff120e 0xd2c02886590bfe 0xffc056880106a2) (w 0x17fc3a6426387f2 0x98a146c1a90f46 0x235c131c28d12ea 0xa320f7c1ef051a)) (q (w 0xaae157889517fa 0xfe4590834703d5 0x8dc1e785df03d2 0x17144ca82050a4e) (w 0xb5615581ff0b2a 0x65e2f285e3032d 0x1e7c3d089e70f49 0xfe415a81970c02))) (q (q (w 0xb542568aef079e 0x165455585c109ba 0x7bc15581ff040a 0x8320cbc5e50bc6) (w 0x16ec27985df1642 0x107448385650ac2 0x14cc0cb8423051a 0x65c211828d1676)) (q (w 0x7bc596889a83df 0x17ec3964197832e 0x221c32f81ef8e86 0x218457e897705fa) (w 0x226c44a845916e6 0x1d5c2fd87c483ff 0xe641cf8583040b 0x17ec29c86c28557)))) (q (q (q (w 0x11645b9846f035a 0x135c3ab41ad9136 0x2dcc2568047073e 0x17ec4ff86c285ab) (w 0x6b4155821305aa 0x119c23785e1008e 0x2a3416084ad16e6 0xdf4430846b08b2)) (q (w 0x6b60f788951136 0x7fc29385d9032e 0x1c240e441ef912a 0x25c448341c983ba) (w 0x7bc0e4820f0abe 0x26540ef87e48393 0xa320ffc5c50466 0x198c35c42ab90aa))) (q (q (w 0x1d5a16ac6010f4a 0x213416a86af0cc6 0x71c29a81df17b2 0x65c651837915ce) (w 0x7bc155837d109e 0x1e7c3008750838f 0x13c418e89ea83bf 0x15942b387090a66)) (q (w 0x17fc3ab42ab9366 0x17040f742dd8f82 0x1d241cf8832865b 0x1e241cf8796868f) (w 0xd1e0d483470bfe 0x17843dd8aa70f69 0x17fc41e43498bc6 0xcb42c383470692))))))) (q (q (q (w 0x28245cd889305ba 0x17843848a8d063a 0xaac146846b0bc6 0x65c0f781c9038e) (w 0x171411987e4865b 0xd5e5cc8a8c8693 0xaac146846b065a 0x7bc0cb81c9038e)) (q (w 0x3e42de8830838f 0x9bc06184f70fca 0x2c4e980210036 0x7bc1a888a102b6) (w 0xbac0e585c68393 0x12840f788610392 0x726146846708de 0x722155c9950691))) (q (w 0x177a0e4c28d10aa 0x287a196c8310556 0x301c48382b314ea 0xd242ca832c8693) (w 0x724293819703de 0x18043a941c7838e 0x1c98f42 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133051041374322),(1,18943730269941452245670596312761057294),(2,16241320050),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,16241279009),(12,18278953995427402691493735433433858082),(23,114907555831896),(24,576527830432489519),(25,8523382168583599734931),(29,7969754636150751019153),(33,75264118746180301880623254),(35,1753174),(36,46),(37,110016271317445334008168491),(41,4058639521273291857951),(45,576527830432210991),(47,1121528812326690992),(55,576527830432489551),(56,8892371071810292359313),(63,1094494570648551483),(64,896279553872953431),(67,118761685901447),(69,114907555831840),(73,299617459219596615550576746528),(76,297137347494716231541116469282),(79,62871780292669494613074056),(80,596749967542816791645321953305),(81,9150620973145621790817),(89,16443400371),(91,133605294268622),(92,8929278093843586007150),(94,73751411801025943633633427),(95,55617266144289887205113992),(101,136903694680245),(112,549504033309073455),(113,1058466323519627465),(114,129207314882767),(115,4169459600052776476686),(117,9150620962150102605888),(118,117657945956491),(130,35969601890166022993207310),(131,1121528814205796553),(132,22747329092769402982813894293158243882187973419067),(137,14631010459),(138,1013426478418354376),(139,936862535235281035),(140,481935193209831453),(141,1115158413909048965409736184528169674993803290),(145,1121529913650503865),(149,10470228001),(157,8855486620552029077654),(159,1085466478122246202),(161,554640663652155353976856240160),(162,72540862384165914285703215),(163,702645114417979425),(166,85771571175457),(174,914297800673083418),(178,282282671486287045049010348046),(179,194621209395299),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,941318849084194848),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,1121530463473303733),(193,38690090848697359412887599),(194,1085497268071800977),(195,8855085744100032839712),(196,7674696810111240904840),(200,126455112851590),(201,136904701452441),(202,128658297176175),(203,118211392700545),(204,2271899769509577041454780643360774),(205,770176012641493006),(207,4665484109441137706754544442269721),(208,9150666050923337351265),(212,16107184225),(214,9150684067526239445121),(220,4759620302422661128209),(224,6044886002671595206749601975828519),(226,11544125578),(227,8043753307467806802049),(228,128657893892202),(229,1121498022846627984),(232,136905372663977),(234,75264524637605818181296335),(235,1013428126947156118),(239,126458870636646),(241,130304208887976),(244,1008905284121591937),(245,129206173802669),(246,70730425237371955458736175),(247,136353334558849),(248,33550089841283958229434394),(249,7674777892495645819014),(255,1121530462130905259),(258,136355683246194),(263,16107577488),(264,355820107844632593),(267,1053902789165694990),(271,133052988022930),(272,616566986089552807519216533633),(273,1094495120403939475),(274,8670956116774760267930),(277,1121528813467205789),(278,9187564043226314367183),(283,15839207605),(284,1121523863249158325),(285,14698479773),(286,123159933690012),(288,1013428127618302105),(304,4058765631409378418702),(305,72543519138708075019026561),(311,136903694655641),(317,133605831172243),(320,6604483876370390573082),(325,114363101438023),(326,16107962497),(331,7969808679346547925128),(341,9187577545776375890091),(356,133606435250206),(361,118761685827751),(362,599230684615987637667888635963),(363,569517102945257196904988704902),(366,133057014145138),(370,963872035351486494),(385,2028466291749516073564784185065478),(386,16376242364),(387,12175328519691929477130),(396,508960089508945949),(401,131957100691567),(403,299615645720186729164557377568),(407,62871706699349633019265160),(409,1058460825156141226),(411,8486484177386846404808),(412,1058466322915647630),(414,1121523315976626377),(415,16443343048),(416,495439944778072078),(417,495439944778039310),(418,495439394686681102),(419,8855419057755753701459),(427,70730683856647637419286732),(430,5301854223),(436,4058644027621698297887),(439,119687788644910898784829456),(449,1121528813870391501),(450,123709286916241),(452,132505178316830),(453,1013428676904296593),(458,1080981022584717456),(464,9187573055373639614631),(466,1121515068162900152),(469,8302003220902327795859),(483,680106771759169623),(484,133606769811486),(485,1094503917571096746),(488,9187451442237694853270),(498,316945899096174978374939443231),(499,531473140380483654),(500,396364601467912214),(501,531473140380483606),(502,284756435538791074326567403526),(503,531472590289027094),(509,7969961829224621981831),(520,4058576456033222516753),(535,123709622419609),(536,75263491412736369298186390),(543,833228057832972320),(545,136904835916001),(546,113808983597127),(547,576514084523606048),(548,67076316807194),(549,549489187821797402),(552,9150620962150102802529),(559,8634116677871190278351),(572,74962255829776473872662545),(573,53332220182560),(574,7600743148397011410975),(575,9187568539678377894089),(576,2596428234849489828522301130530833),(577,133605831139475),(578,463918595744325646),(579,316949224417027738095434588185),(580,123709488226454),(582,1008889889078911009),(584,299615645720186729164557385760),(585,53332220059680),(586,63228026175562),(587,576527280475324507),(588,972895730300936330),(590,62128917176352),(595,62263849169745757887389738),(596,8892371093803075444872),(598,15705358563),(599,16242229475),(600,16242262243),(601,126458467934310),(603,1080990369439408224),(604,123708950945945),(607,599232500292500697545736077446),(611,531485236149411875),(612,8486488680436113498246),(613,59817693991661355734168767835734081606),(618,1080917242184941600),(619,9003105606939157643476),(624,2271889873848535090615370251567138),(626,1117015860943790113),(628,50033282474015),(648,1044953873154768926),(657,269902968788123804504984715298),(664,38991436742779240664244249),(667,1121528812594897041),(669,131957100494959),(681,129756399468732),(696,1121515067961442473),(700,8597218685024632193230),(701,40380168722265586348964992461672071318),(708,1085484072322023622),(717,136355885498548),(727,2596448046726633469427593897181216),(729,316949224232560298457716695088),(740,1121528812863619241),(742,4722897966455654309919),(747,14757949264401084923962),(755,9150639020530688024665),(758,1089990971020664967),(761,98416425255046),(762,8633778838071021142047),(770,8486466158039661658246),(772,14315123789751604543522),(773,15089887040847405711394),(777,14647165183078376472610),(778,123154966519841),(780,136905506881720),(781,3186983),(782,16241352734),(783,132506923376816),(784,3186987),(785,508942495175229478),(787,80273610948675),(788,132505110650929),(790,14647165200672710262850),(792,14942313105852063088706),(793,15052993570294320398402),(796,53332220059677),(797,4243215057748501389391),(799,80273610948638),(800,3285347),(801,1035908187906162790),(802,1085496717980852429),(803,4169432588351288246319),(809,8855328947281171587153),(811,126457662529583),(812,1080944184179867760),(813,1116972981198831736),(814,1053922586415644778),(815,50032745603103),(816,1090000867430719627),(817,517963990765625373),(818,70730683825120790760251596),(820,576514084456103961),(822,132506923507916),(823,127008761307271),(828,1117010364996706320),(838,684627416971264024),(839,1085495067773894856),(844,4722911480553876947000),(853,136905574121681),(858,1035945572509343772),(866,74962330121229603585056975),(867,8523368657784717525126),(881,127558852665479),(883,80273610948666),(885,80273610948672),(887,14161633480),(889,927840490828922958),(890,8597191663976556691608),(891,9150548929847785488503),(892,981864992377716826),(894,986403230916870298),(896,1099011915446534354),(898,98968060395688),(900,114363102224523),(904,136353267327054),(905,134156593365165),(909,9187577550176100221080),(910,133605092925618),(911,16711950553),(912,136905104359640),(913,136904298856608),(914,1085491219885924559),(915,16712081633),(917,38689795687284131567771695),(921,1117015867252219962),(950,1117010369157455950),(955,1053965471932342368),(961,1121528812259319953),(962,133056343752823),(963,8634040080387332194393),(966,8929206034605582499975),(985,1117021365884346474),(995,1094495120471548102),(996,1040449725315334286),(998,7583703057),(999,9664602161),(1000,508960089509019718),(1001,131956832059503),(1002,1777873),(1003,113813011112078),(1004,118761685852295),(1005,16108011631),(1006,4058499894839557218321),(1007,4722659247634904252433),(1008,9150621011627119288416),(1009,119855022612513),(1010,98967590625448),(1011,9150666047626010296409),(1012,94017909022854),(1014,1008859099196284955),(1015,1094503917638443206),(1016,119311441690777),(1017,4722803380417380745247),(1018,977334450822586399),(1019,576525630872182843),(1020,8855473062466563088465),(1021,1080943081916342302),(1022,136354139668508),(1023,1080949679992578107),(1024,972895730972352647),(1025,8486470663288824971407),(1026,977397681265098894),(1027,116562259992721),(1028,954876934080757899),(1029,1058470171206344843),(1030,136903896277207),(1031,9187573047676253159636),(1032,74962034594965971379281951),(1033,968386083359498375),(1034,14630740075),(1035,126458199482487),(1036,129206509478058),(1037,136354878636151),(1038,1121520016837714127),(1039,1843405),(1040,481917598943272974),(1041,4058765607767663427598),(1042,1089970077414260859),(1043,129206643695786),(1045,1013423728900579470),(1046,118211527385238),(1047,8523368657784852259014),(1048,16375980203),(1049,6443188288),(1050,132506923630800),(1051,132506923385002),(1052,1121523864993988761),(1053,136905506832562),(1055,1085491219751624864),(1056,963850593868234838),(1057,6235720156976914792584),(1058,1085491219751575712),(1059,15033442334),(1060,576514083986341919),(1062,15033442362),(1063,123159933100122),(1064,1008886590141939808),(1065,123709756678351),(1066,15101206735),(1067,123709555335328),(1068,1040449725382910154),(1069,15101231304),(1070,123708950970521),(1071,136905506881717),(1072,1843400),(1073,8264717849758942887967),(1074,1117024664419229808),(1075,986406530122899655),(1077,1117015867252465760),(1079,136353804116026),(1080,136353804115998),(1081,131955220668446),(1082,1085494518286573769),(1083,936862535571259531),(1084,132505849700559),(1085,136355683164224),(1086,133055269232704),(1087,136905506963634),(1088,1094504467595583658),(1089,129758143275051),(1090,136905372303390),(1091,16644055070),(1092,136905507086561),(1093,1121528813467664568),(1095,549502382565416986),(1096,1117010363989803073),(1097,136905507012824),(1098,16644964481),(1099,136355549806721),(1100,8043708228037266751566),(1101,16644833409),(1102,8486479672687237652682),(1103,111610095067270),(1104,936862535235272838),(1105,1040450275608510671),(1106,123708951339206),(1107,15705260155),(1108,65289927079803932852248712),(1109,131957099716638),(1110,126457662529566),(1112,1035913683047817277),(1113,1089956879381569597),(1114,113257147269167),(1116,1117015867454570701),(1117,1094498968963571890),(1118,986406529988247702),(1119,8265123215508995563547),(1120,132505111175335),(1121,9150670557827942449320),(1122,576522879072960544),(1124,126454307012635),(1125,132505715417264),(1126,16108044399),(1127,1035941169831927838),(1128,549505682912428129),(1129,128657893744736),(1130,9150634522432981614804),(1131,123709488226503),(1132,1040445877024571527),(1133,4722911482202070458393),(1134,133606502006965),(1135,101716705247376),(1136,65289669010057027776749704),(1137,38689795687284131097862161),(1138,9150666051479267909830),(1139,4058765613814977445902),(1140,132506252378321),(1141,9003020034147788226716),(1142,7342556307352741273698),(1143,4058576456033222402062),(1144,4722659249284238778385),(1145,136354072584312),(1146,936862532081139847),(1147,7711315545692685828144),(1149,725149913113395256),(1150,72543149586752627638919200),(1151,851250702679736352),(1152,72846488431799445993488416),(1153,517972787932512298),(1154,136355146301483),(1155,132505379938511),(1156,1121523315976560841),(1157,129207784136843),(1158,1058466322848465038),(1159,129207784038539),(1160,132506923581610),(1161,38690090632493787752112145),(1162,968391031765778567),(1163,4722659249284775673885),(1164,38689795687281930933903407),(1165,644075223075119146),(1166,8744333213820420489264),(1167,1794248),(1169,7489927593560938135594),(1170,36876296263881447094837295),(1171,123159999938588),(1172,1085481323139809415),(1173,1085497268072218825),(1174,4722875442959757869073),(1175,549489187284574237),(1176,9039481123398356762680),(1177,1058466323049865370),(1178,8596759265629327523896),(1179,131951059542065),(1180,1080943079768596527),(1182,4243183530350475698205),(1183,1013428127551529110),(1184,65289853522512868277403784),(1185,1094495120404332698),(1186,1040449725315760270),(1187,15101288648),(1188,114363102093451),(1189,968390482010407111),(1190,544997684567400496),(1191,14564294856),(1192,118211594559638),(1193,1085485721589465289),(1194,9187577558973267247304),(1195,118211594494102),(1196,129207784521866),(1197,9150670557827942711496),(1198,123709622509772),(1199,103915929870492),(1200,968389382498336903),(1201,128657491845258),(1202,118211594518678),(1203,136904298930380),(1204,119311240364231),(1205,136351858401432),(1206,114363102232747),(1207,8707628864760642625600),(1210,123709286916303),(1211,1085491219147604166),(1212,123709555318944),(1213,1040450824424702118),(1214,1085466478256726161),(1215,4722875446807511826479),(1216,3948013091778883608607),(1218,1094495120471548054),(1219,14630740032),(1220,133605831172309),(1221,553978492321464352),(1222,1058466322915647686),(1223,8486204902525318430762),(1224,553996086319251481),(1225,1085496716772851885),(1226,136905573990569),(1227,1080982122229882992),(1228,553991138517336086),(1229,120410617782426),(1230,1085494517279621265),(1231,9150670557278186832060),(1232,4353868498392762802201),(1233,127007620407462),(1234,1099011915513651410),(1235,596758131924656327539518218446),(1236,1121520016703504534),(1237,648553532928286745),(1238,1085495067505270953),(1239,1121529909959033000),(1241,1121528813870252208),(1242,136903896277145),(1244,481935193209561117),(1245,36876296263881448235851818),(1246,1058462474557808840),(1247,133056343007334),(1248,62126769504288),(1249,1040449725517127830),(1250,936862535235461264),(1251,4722915986900672438303),(1252,38690090871215907842564121),(1253,85768417058849),(1254,129207784661197),(1255,129207784562893),(1256,508966138500882511),(1257,8560262142083443318919),(1258,8375353294700285845574),(1259,8486475169637500305608),(1261,132506655146153),(1262,114363102445707),(1263,1085491219147604103),(1264,126455716831366),(1265,116009685147786),(1268,1116946039875231808),(1269,8486466158589753508040),(1270,118761685926067),(1271,9187564043225576104141),(1272,1013428127887122571),(1273,544997684231815238),(1274,72846488431799445993291801),(1275,1058460275534569670),(1276,14564286664),(1278,4169450602749730758703),(1280,968387729405624455),(1281,118761685926023),(1282,113812741693515),(1283,75264155635160452833616006),(1284,114363102478471),(1285,9187573055923731357912),(1286,968389382498762887),(1287,15033663521),(1288,1053965466362183771),(1289,75264635363109005894017224),(1290,4353827965996116467737),(1291,1085491218744606873),(1292,549489187821674527),(1293,136905506906296),(1294,1040455773166624934),(1295,8671005660219488985293),(1296,1080977166776803358),(1297,8855486620551492485288),(1298,15906537672),(1299,8855121781696299016225),(1300,129208119345182),(1301,129200737411102),(1302,4722875425365692776465),(1303,130306356682952),(1304,8523368657784718057672),(1305,136905506832565),(1306,1121523315976634537),(1308,136904701657257),(1309,136905506963637),(1310,8560329705974331457736),(1311,136905574113449),(1312,1121530463808970968),(1313,936862535235461255),(1314,1058460275534078091),(1315,614091105900292572028834799814),(1316,133605160050835),(1319,75263897389754469116870841),(1320,534855084408654759800486330503),(1321,1121529913046425813),(1322,71032878418060948539039944),(1323,74961665925842512922607814),(1324,1085497266528428203),(1325,4058644027621698166801),(1326,1121529913046376658),(1327,1121530461929537689),(1328,33249407998450885525364767),(1330,8707921672962785788108),(1331,35667370430758769427931215),(1333,1094504467595583690),(1334,123159127375905),(1335,70730204196260227071967433),(1336,123709354016928),(1337,136905573990581),(1338,1121528814205984976),(1340,508960090112655377),(1341,9150670554527931408584),(1342,8486488679886492393677),(1343,136905506963666),(1344,16309305557),(1345,133605831123122),(1346,576525630670856271),(1347,614091105900292572029304602831),(1348,136904835915995),(1349,936862535436583047),(1350,8634058125577939419334),(1351,15436726383),(1352,9187559539076260077768),(1353,9187573055923462799573),(1354,8966158070098450620623),(1355,4722875425365692899360),(1356,517963990832963606),(1357,1085487920612253835),(1358,8966090515553747280019),(1359,8744779075131332714570),(1360,9187559539076260004040),(1361,576514084724998176),(1362,1121528813870252237),(1364,4464630029828476887065),(1365,1121528813870317781),(1367,9187564043225576079560),(1368,69521130771167260804972683),(1369,579425459663930110651060027592),(1370,73148904475794366233428169),(1371,65289410746611903719719060),(1372,9187523510828996878537),(1373,8892389113699881304268),(1374,15101132957),(1375,972895731106570441),(1377,126450683093025),(1379,1121528264047395029),(1380,136905573990551),(1381,8966104026902922125513),(1382,8855446014478036377647),(1383,1085487371528036553),(1384,123314123386405014953541657),(1385,118211594018951),(1386,1040450275608436886),(1388,132506923507913),(1389,1121528813870252205),(1390,1121528813937426640),(1391,8966203116541158547657),(1392,1121528812863619273),(1395,1638557),(1396,128658296397888),(1397,133605831155925),(1398,1094503917571219669),(1399,133605831139541),(1400,1121528814004502732),(1401,8929206035155875692742),(1402,8929264583050610270409),(1404,1085494518957547718),(1405,1085494518957662409),(1406,132506990485703),(1407,1053962173263995015),(1408,118761685827737),(1409,1044962121573015718),(1410,133605830860978),(1411,16309305525),(1412,981904030141407378),(1413,1013428127618662560),(1414,1085496717980950733),(1415,73450766923757856256327884),(1418,436884902009831455),(1419,1085494518219423945),(1420,73450914551754191149842636),(1422,127008291610823),(1423,12684976266),(1424,132505111339181),(1425,8966104026352293486731),(1426,657601420891791393),(1427,127008761258150),(1428,981864992377716859),(1429,1089999766509543502),(1430,15101272279),(1431,63475173277808086433841299),(1432,8966180598543021719758),(1433,1040450275608019079),(1434,1085496717242679497),(1435,123709488234656),(1436,1089990971021205705),(1437,136903762043084),(1440,58829979639834),(1442,8560329705974532849870),(1443,136903761952921),(1445,1040448076048335047),(1446,118761685827769),(1447,16712007861),(1448,1040451924674601159),(1449,1053962173397557326),(1450,8929264586899035193559),(1451,136904701575337),(1452,1121528814138753193),(1453,123155772473377),(1454,1085496718383653076),(1456,932325396946477102),(1457,986402131404865678),(1458,508963937799643153),(1459,120410953367702),(1460,7933036814230610911367),(1461,968388282986668167),(1463,1058470171944542378),(1464,1085481323207401670),(1465,136354072633434),(1466,65288783476248604570755208),(1467,9187568547372878684306),(1468,1040450825364299978),(1469,581892875490488775919251619888),(1471,8855446075510126411918),(1472,1044962121573064870),(1473,128107534688406),(1474,127008760782983),(1475,4169459592354651783182),(1476,71335294236765365886902286),(1477,133055269986450),(1478,131955220668463),(1479,1121528813870399654),(1480,1013428677307007133),(1481,75264524642109967430238414),(1482,4722659249833927507985),(1483,36876480744838482845556778),(1484,127008694198471),(1486,136903694917816),(1487,1035947225669755014),(1488,129207784546474),(1490,113259361722383),(1491,85222285762590),(1492,508960090113040416),(1493,15033565217),(1494,113260167282715),(1495,131951865233435),(1497,67707520536664406315245599),(1498,113253993013263),(1499,1089970077414260850),(1501,1085481872895901865),(1502,98967590600768),(1504,1040445323644903559),(1505,1094503917571063974),(1506,1035945567341568064),(1507,1094503917638443174),(1508,119861130453138),(1509,65289410570967669760229511),(1510,129207784284330),(1511,927820692370874383),(1514,132506923630768),(1515,73450730012249808406995078),(1516,136905507045564),(1517,932325396946477086),(1518,4464621031976145002543),(1519,1085466478122246174),(1520,134705611301043),(1521,65289410570967669760229521),(1523,7600707137191037755434),(1524,134706349539536),(1525,136903694917801),(1526,553996086319521817),(1527,61357486846451205206925359),(1528,134156593750204),(1530,132505379938449),(1531,4908912642396202648349303235002568),(1532,9187460452737296728210),(1533,1117024664621359272),(1534,75264487721594174664466632),(1535,1094503917571219657),(1536,109963847827628),(1537,75263159357832243644145800),(1538,614088687900872197106937569428),(1539,1121528814205788361),(1540,508942495779250208),(1541,4501523517975896342554),(1543,508942495175229454),(1544,481939042305957930),(1545,10470252679),(1546,1058466322848104590),(1547,8634112134683976319087),(1548,136355684073591),(1549,133606435250357),(1550,132506923581612),(1551,1116991675178483832),(1552,8671005660219421343883),(1553,1117025764669620397),(1554,123705595469969),(1556,124806650757288),(1557,98967590600871),(1559,1099011914909573335),(1560,1094495120471548039),(1562,133050571644944),(1563,16711852216),(1564,136903225057464),(1565,8744333213820420685872),(1566,118207633670168),(1567,4722875446807444709393),(1568,1080943078694838302),(1569,8634058124473125486622),(1570,133051108515864),(1571,133605830647955),(1572,127001244287006),(1573,136904432885932),(1574,1094495120404078731),(1575,70730204160229230425260170),(1576,1053941280395296874),(1577,1080917242184990752),(1578,128658296397871),(1579,981870484633411611),(1580,4058499894839288782865),(1582,136905507012792),(1584,481918149437243418),(1585,35667112144807742734065689),(1586,1121526065225236665),(1587,481935193209790495),(1588,15704481907),(1591,1008905284121591904),(1592,85768014356507),(1593,534854175943384603354314457224),(1594,1035926881885814886),(1595,8855419025868774957083),(1596,3947868970543292342289),(1598,1094495120403939478),(1599,1094502817254269129),(1600,1117025764670005474),(1601,1094502817254269082),(1602,4058639521273291726862),(1603,4464621008332886630425),(1604,33249260460538089728892942),(1605,968367938397724810),(1606,134705208270977),(1607,8265069139324829949967),(1610,9187519004480322003148),(1611,131951059410991),(1612,128656685785135),(1613,968386083560824967),(1614,1035911484024561697),(1615,4722659249833927499793),(1617,123159664664662),(1619,62679277158430),(1620,851250702679736368),(1621,1040445877024596103),(1622,914292853273387022),(1623,70376932425838),(1624,1058466322915647623),(1626,1121530463808970936),(1627,1121530462734844057),(1628,1085497267669303441),(1629,74961887021007882399752251),(1630,1085496716705767594),(1631,9187491972433707245713),(1632,123709085163665),(1633,4722659247634904244241),(1634,1121528813870317752),(1635,8966135553199758000274),(1636,1013428677642551441),(1637,1085496718316142761),(1638,133606770761839),(1639,132505849536688),(1640,508942495779258400),(1642,3947959048583220944910),(1643,128657222754390),(1644,9150675054829425877081),(1645,133054732394574),(1646,3947895998188370518033),(1647,1117025764670005478),(1648,1121523315305423032),(1649,132505715474608),(1651,1121512869475221688),(1652,1121520016233332893),(1653,1121520016166224029),(1654,132506923524272),(1655,1085497268072161446),(1656,132506923434160),(1657,1085494517749383337),(1658,1117025762320244814),(1659,1121529913650028701),(1660,8670987648569691422859),(1661,129207784661199),(1662,1085481323140030609),(1663,129206173704365),(1665,508942496047685664),(1666,136355683942519),(1667,689133765377704022),(1668,136905506619549),(1669,9187559539074112331944),(1670,702640713217089569),(1671,7859033635463355334792),(1672,1085497268072161425),(1673,689133765377703966),(1674,136354877857822),(1675,1080962878159519856),(1677,515043810768819082324989821067),(1678,128653062004760),(1679,118761685377159),(1680,69518990588509006684618784),(1681,8255332416),(1682,98967926169768),(1683,128105185681579),(1684,1053941280395296891),(1685,16242262139),(1686,8634058124475004043295),(1687,128656685883470),(1688,136355146326136),(1689,15704481822),(1690,113253590360079),(1691,8966099522201434030248),(1692,1080992560945946667),(1693,1053968764628787306),(1694,133055940354144),(1695,14630739998),(1696,4464634545523806445655),(1697,1035947775424913498),(1700,1117019165250478158),(1701,83569393541151),(1702,16242131067),(1704,119856968982552),(1705,8855473044873370263623),(1706,9150512885652569923662),(1707,132506923581629),(1708,16711876789),(1709,1094503917571096749),(1712,8486186877131357364311),(1713,1117012568717582426),(1714,1117024663345487984),(1715,1058470171944542346),(1717,616567590146598210915469172888),(1718,131957099815024),(1719,35667112104275346087731225),(1720,1058466322848464977),(1721,128658296496230),(1722,596757829619378413292138127536),(1724,614091710584567810178229362838),(1725,136354877857850),(1726,124808999395466),(1727,131956026073200),(1728,1117024656970113136),(1729,1116971880411979792),(1732,1080990362393010288),(1733,1089997567486255182),(1734,74055635715979087561023695),(1735,1040450275608486038),(1737,119860592861262),(1738,74961665925842512922214550),(1739,8523373161384681005198),(1740,134706416214162),(1741,126457193234599),(1742,133055269265494),(1743,117655731068958),(1744,1053968771004162154),(1745,8855401009271242760281),(1746,1080990368768385136),(1749,1053965465220816927),(1750,119856432111632),(1751,508933149326360590),(1752,131949650665584),(1753,1094498966211584147),(1754,119853277724705),(1758,1008919575892967457),(1759,70375254392864),(1760,133057014095984),(1761,9150666047630171045977),(1762,136347697217651),(1763,136355683197048),(1764,1053965466362183739),(1765,128657893843040),(1766,119857236893723),(1769,282282671486287056044932063263),(1770,128657893703713),(1771,1035945575864393792),(1772,4464621008332886638617),(1773,10201341985),(1775,83569393745953),(1776,8671005660219421368459),(1778,981870486714064929),(1779,119855022694464),(1780,55616380669045303061651592),(1781,1085496712611577990),(1783,132506923524303),(1784,86321931624585),(1786,70375254458400),(1787,508960089508945951),(1789,9187573055923462799541),(1790,128656685785152),(1791,123159932780577),(1792,126457662529600),(1795,132506923409581),(1797,136354877857856),(1799,508960089508667417),(1803,1062978718233100426),(1805,8855419053355559501905),(1806,67076316872730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c3a685310d5d 0x2a0413682d50d26 0x65c6518ae7186e 0xd5442684ad109e) (w 0xde41b982b31556 0x160216ac37d03de 0xd2661b832d847e 0xb5448884af079e)) (q (w 0xdcc15985951556 0xb560e381ef06f2 0x2aca1adc4f31359 0x26cc2b3853309e2) (w 0x7a21b3ccf10aca 0x31921bacb210466 0x15821c3c3670aba 0x65c1ba83870442))) (q (q (w 0x8860f782d506b6 0xd6e60384f10e41 0x8860f7822110c2 0x258a1bac55d0b8d) (w 0x27ac2578ab11222 0x18641ba8c0714ea 0x65c16a83670442 0x2182110c1c703de)) (q (w 0x7bc2e38a8d05d6 0xb56110828d08d6 0x145c4308ce1095d 0xa340e382d50a5e) (w 0x71e0f786190442 0xb5668b85ff1779 0x71c16a857110c1 0x32c110828d03de)))) (q (q (q (w 0x72c0f741c783de 0xa3423781c70942 0x88414688550442 0x72e1ad891e838f) (w 0x8860e584590519 0xb563d286010ead 0x71a1adc9d31251 0xa320e3c1ef0442)) (q (w 0x1d4a110c8950866 0x170a1bac7bf0bf6 0x14d446585d911be 0x88417782f50ac2) (w 0x2b3c0e384591136 0x1b2a1c3c1c70442 0x14cc4a743a7942a 0xe1c0f789eb14ea))) (q (q (w 0x71c3ea8197038e 0x45608a828c83df 0x1a4c1a582b5074d 0x65c2f185ff0e92) (w 0x10b408a84370806 0xa341c38895038e 0x285436d43a783de 0x1e24351834b056a)) (q (w 0x10b421b8115074e 0x178c0f78895051a 0xe1c0e38403032e 0x4561c381c713f2) (w 0x65e39f85ff0e59 0x71e35f85ff0d5d 0x7be3a585ff0f2d 0xe1e36d85ff0d95))))) (q (q (q (q (w 0xe9e35185ff0d25 0xf163a485ff0f11 0xa321ebc92b129d 0xf6608a838106fe) (w 0x8240f48c8d02fd 0xa343c183d90aca 0x7a20bfc89b022a 0x5fc29a85d914e6)) (q (w 0x226c08a828d0f06 0x19c410884c82ff 0xacc0e482e9100a 0xf540fd85330a4e) (w 0xf640bf8ce30092 0x366c1294405851a 0x8bc44e834b07ea 0x29d411b85df13f2))) (q (q (w 0x7a46468405180e 0x1e0c0bf83d50a6e 0xf6408a889b051a 0x2bf4048835082ff) (w 0x17640d644058aca 0x149c2358a8d057e 0x21845678845080a 0xf640bf8459022a)) (q (w 0x1d2208ac17f0e4e 0xafc13141ad9122 0x119c23582b30442 0x288a131c11502fe) (w 0x162c449899509da 0x197c1a382fd05ba 0xe1c13181971432 0x225415981ef0442)))) (q (q (q (w 0x1164233846b022a 0x227208ac5e102fe 0x2a3459d8b9f15fe 0x1d1c300877082ff) (w 0x178c2624263822a 0x15ca1ecc4a50bca 0x178c2f083a3042a 0x6fc0dd8198842b)) (q (w 0x17942f082151376 0xf6415082bd098e 0xa342a785e50bc6 0x137428484a504c6) (w 0x2cec18f85330ac2 0x1784252863b1946 0x226c14684030bca 0x135a0ccc2630602))) (q (q (w 0xb542c58aeb00fe 0x226c08a884f0332 0x66630086ae80ff 0x14d40d38b4f03d1) (w 0xa342b085670b86 0xbd408385d91136 0x724256807f123e 0x1fe0ef828d1136)) (q (w 0x160400781091611 0x213c11781c5095e 0x177c14985190a2a 0x11cc195891f1c0e) (w 0x19b429388350b76 0x226c08a807f15b2 0x317203fc84d051a 0x2cec5a284b11896)))))) (q (q (q (q (q (w 0x29d456d88350a66 0x226c08a807f09ce 0xdd203fc7d5051a 0x812084c07f12ce) (w 0x259c3dc41bb8e4e 0x6fe03f87510bf6 0x2d12102c49b00fd 0x856159895d05ea)) (q (w 0x6b422c863b16e5 0x1fc201895d037e 0x8520dfc1150e22 0x11ac33681bf0962) (w 0x1fc0dd83d5022a 0x1fc235807f12ce 0x1ee42fd87508377 0xf5c54f8214837f))) (q (q (w 0xf5410285e50bc2 0x42422c8b730602 0x1c444308ad908d6 0x42608a807f0e4e) (w 0x4242568be909ad 0x11645968ad905ea 0x8141ea81bb10c2 0x17fc3da410980fe)) (q (w 0x3241f541bb8ea2 0x1d1c2ff8778840b 0x10b442d4215822a 0x1fc08488950442) (w 0x13b40cf83a680ff 0xf8444a81150716 0x224c430807f051a 0x225403f8a9905ba)))) (q (q (q (w 0xc0c1a04109851a 0x6e415d82b707d6 0xd8c03585e50bc6 0x1ba43a781090ce6) (w 0x64c43041098eaa 0xd8c03584850376 0x3243498755051a 0x21820cfc8950212)) (q (w 0x1a4c0cf86730716 0xa3403f81090192 0x128c26281ba8213 0x186440785510246) (w 0x1d4c16e80730686 0x319c49e830307c6 0xb640cb865f1432 0x178c2f0886108ce))) (q (q (w 0x1d3c44a81a90bca 0xf8422087550dd2 0xa3423781c70212 0x29943a9410980fe) (w 0x40c2e085d91682 0x2bcc0e384af05d6 0x11ac23780b715ea 0x1fc08a886108ce)) (q (w 0x4241e28441051a 0x6a44194109912a 0x132a084c3870212 0x15f432581bb0946) (w 0x18c415d858b134a 0xe6c18182ff05ba 0x11243dd8399068e 0xe1c63b89b91c3a))))) (q (q (q (q (w 0x17942f185e1078a 0x1d9c38388950b56 0x17fc43082d90f5a 0x71c22c81ef0212) (w 0xd0a091c28d08de 0xbfc039862d06de 0x56c042844907da 0xe641ce896501d2)) (q (w 0x1c1c0d485e50bc2 0xb6423587ad0ece 0x171c15a82dd03de 0x1fc2338af305d6) (w 0x45405b8b390e46 0x31dc44a812310c2 0x4242ff8459070e 0x31dc70e828d08de))) (q (q (w 0x11bc0f785e1070e 0x4242ff828d08b2 0x216422886080e7 0x2904074c5790b81) (w 0x48e03f85c08213 0x65e2b08afd0aa5 0x2aea0cfcbf70775 0x15820d4c5150656)) (q (w 0x23a453a41bb91d2 0x7be4958860838f 0x127c55a42218bb2 0x17d2146c45910c2) (w 0x127c41980b7156a 0x221c08a845910c2 0x1cc44d80850916 0x40c36142b780fe)))) (q (q (q (w 0xdd415b8b410bf6 0x127c5b980b7156a 0x45422c846f10c2 0x1cc44d8085110e) (w 0x299c0df42b780fe 0x2aec59884dd0946 0x178c293828d16ba 0x11ac23381150bca)) (q (w 0x21415b81ad08b2 0x204403f80731136 0x221c22c846f16e6 0x180433941ad9136) (w 0x17640dd41bf8cfa 0x119c43084f10b82 0x117457082b28377 0x6b403f807308c2))) (q (q (w 0x6e615c81b8856f 0x77a15dc07f1699 0x328c12284d90372 0xb9c0df8c390576) (w 0x13c415b8355071a 0x118422e88470566 0x6e60d6807308b2 0x224c51a8b590961)) (q (w 0x7440d641bf89e6 0x22fa0efc07f00e6 0x66642781030332 0xade1cf8af31945) (w 0xaaa091c1230359 0x177c17e851903d6 0x2d040e485270892 0x48c2788ae70332))))))) (q (q (q (q (q (q (w 0x6b4039807f0bc2 0x48e0dc884f108e 0x6647038b410391 0x211c0398ae70566) (w 0x7a42ca81b9109e 0x77c0d681230b2e 0xbf415b84948333 0x1fc5ea8afd19fe)) (q (w 0x17642ca81b9109e 0xb540ef859703d2 0x66427881230b16 0x2bca0efc073035a) (w 0x12541cf8ca3032e 0x176c2ec859500fe 0x1cc0cc84f105aa 0xc040d681230b16))) (q (q (w 0x6e442781df0392 0x65e085844a8247 0x48a0cccaab038d 0x1ce03981ad0e4e) (w 0x1c44131807f0375 0x1ce0398215022a 0x19dc6de87df0e31 0x1bcc29a85370332)) (q (w 0x6fc55580730e8e 0x331412a8a410b2e 0x30a42998c9480ff 0x1fc4838adb14ea) (w 0x290455581bf0b2e 0x1314145850880ff 0x2edc2e585a3094a 0x314463a8c1710fe)))) (q (q (q (w 0x4c008800d0e0a 0x147c29a85271852 0x45656e84f309ba 0x172c091c073195d) (w 0x1c1443f8bb70b46 0x244460b865d1852 0x4400687e518ea 0x2b742798c290026)) (q (w 0x21845d5829e835b 0x6e6278807304aa 0x348205cc4610171 0x94c05c80010b46) (w 0x2b9c4308bab043e 0x1cc2ca85bd0566 0x1712000cc5517b2 0x8240fd80010372))) (q (q (w 0x12bc488804913c2 0x2c842b281dd17b2 0x2b742788115035a 0x131415a88a08003) (w 0x1d443ab84a50b46 0x12462a80010ea6 0x24441048add09ba 0x7745908bd9095e)) (q (w 0x608a8565035a 0x177c2ca81f30565 0x824000800f09e2 0x15940d68b2115ba) (w 0x72c4b14001822a 0x12bc48880091412 0x15940ee8b2117b2 0x356408a81ad0002))))) (q (q (q (q (w 0x2e63fb874a8003 0x1b2a000c07f0001 0xa6c08ac07310c6 0xdf45d5835500e6) (w 0x6b614180010702 0x6b412a8b9d120d 0x245c35c41ad8002 0x6e6039874d0e6e)) (q (w 0x6ee1bc85350aa5 0x1cc0dd8dbf18dd 0xe041be8bab06aa 0x241a0d6c001035a) (w 0x356400081ad17d6 0x6b60398dbe8003 0x1d320ddc5270aa5 0x29920a3c147091a))) (q (q (w 0x1c4a0dfc5150652 0x1a5c359814111fe 0x13c412a826d15ce 0x356437985c10b8a) (w 0x195c38c41c783a2 0x1cc42e78cae8393 0x162c6c5877b0392 0x1cc03f8747038e)) (q (w 0x113428d407f8002 0x1bcc6c9852f1062 0x162c2be8267035e 0x336c0e3c6191126) (w 0x17ac61d41c99a5e 0x72c6548bd88397 0x12bc3a380730406 0x224c38c84dd04aa)))) (q (q (q (w 0x1de40e484af0c32 0x12ac0e341c980fe 0x2d4c5448892838f 0x71c66d41cb9656) (w 0x134a0e3c1c90396 0xa7a0e4ca3d05ce 0x4bc35941cb8b66 0x7a61c0856483bf)) (q (w 0x210a0f9ca171579 0x3d210ac03701aa 0x1cc6fa42638042 0x30a155c4030517) (w 0x8cc11c42b787ba 0xaee5a386188473 0x2d2a15ec7d7123d 0x201c1a783510612))) (q (q (w 0xe2a16ec45d05ab 0xc0e43082ff886a 0x7ca0cec19d09c1 0x151c65741f382aa) (w 0xd1e3ea8ce2863f 0x21821b7c54b195d 0xcac1a5437595fa 0xe2e2a48cae870f)) (q (w 0xfa1c6c8210f75 0x68c047801b01e2 0x171c17d84d906a2 0x10cc27682c10942) (w 0x9941348d16807f 0x36c06e8658811f 0x68e6f2874a81e3 0x1cfa1cdc5a10245)))))) (q (q (q (q (q (w 0x1d321d1c7970216 0x14d446143a79a96 0x19b403f43bb82f2 0xf5e2d18004878b) (w 0xf666a683391a55 0x37d202dc05b0091 0x11646a643e38816 0x101600287f687db)) (q (w 0xb0432f8a051091 0x14fc29e877b0f6e 0x11943d28799080a 0x5c459846f15ce) (w 0xa7403987410dba 0xc2202c073002e 0x80c394403180e6 0x1cc18f4405880a))) (q (q (w 0x22cc2938184880f 0x151c0f887b70f7a 0x140858caf0a96 0x1cc3a086dd002e) (w 0x102620287c10092 0x263425784cd1069 0x104e54d83811ace 0x1e6420984070f79)) (q (w 0x1f0400280490812 0x101c0244409880a 0x106600287bd082b 0xde4603892b19bd) (w 0x23c4360852715ce 0x1cc3a080490402 0x1f0420486850832 0x1402d4409880a)))) (q (q (q (w 0x16e204877b00e6 0x1d5a204cb510b11 0x28243f4405b80b6 0x1464209887907b2) (w 0x34ac2938d4d0622 0x17ac0fa43d980b6 0x104c13a829c8827 0x1ca420cc5e100ea)) (q (w 0x18743a0801703f6 0xf643bd875700b6 0x16c6958d4d19da 0xf6600b829e80b7) (w 0x1062210c91d0a29 0xc4467c44198406 0x104c13a8a968893 0x1d5a23bc2030bc2))) (q (q (w 0x16e02d87c1080a 0x2ea2197c329065d 0xe407c44058816 0x12560a98be2891f) (w 0x20d21c8c4690721 0x155a234ccf10356 0x25fa24dc0490406 0x29c07c44a58406)) (q (w 0x12f618887d6814f 0x36fa261c2ad1935 0x35468344c78bc2 0x33c430f81ba8997) (w 0x3dc17b894e89c3 0x7ec66540f381e6 0x13ae1aa88d889c7 0x68c6da846f0f1d))))) (q (q (q (q (w 0x16544b485c68347 0x178414f45038b86 0x17fc09c8a2c8a13 0x32bc1eb879e8a17) (w 0x79c083820e8a1b 0x1b5409a83a68a27 0x121d3cddb0d3a 0x353465740058b4a)) (q (w 0x14860028cae8a37 0x14964ba881d158d 0x14c659d8b4701bd 0x12c229ccda30f45) (w 0x153e50e8945062a 0x1e3a2a8c2610f41 0x7b439b45538baa 0xb8617080988abb))) (q (q (w 0x157e26e872b0091 0x32d22b1c157197d 0x171a2b8c2670b1e 0x29522c1c26d086e) (w 0xd422ccc9751516 0x1b22194c3530652 0x290a2d4c67118b2 0x1c922d6c1911b36)) (q (w 0x10022d9c85708b2 0x16d616583b701b6 0x1b3a2dec40b088d 0x37643be447d88fa) (w 0x17962f48d6e8bb7 0x247a2f8c2af123d 0x17ee01b802d0586 0x18061598b3b0fb1)))) (q (q (q (w 0x2301cbdd0091 0x24a2303c33b1676 0x174c3a9460d80f2 0x3724399460f8e5a) (w 0x18462d580470816 0x26620dcc9910371 0x16dc69840c98192 0x16de2c085870b16)) (q (w 0x17a42f080c90732 0x16da064cd331a56 0x178406480470766 0x34744538d2b0bd2) (w 0x2c7425645b784aa 0x229c69588bb0f8e 0x224c54484ac8c2f 0x100c30b85e710fe))) (q (q (w 0x16de4538d2b0b6e 0x16dc4538a1b1a55 0x179c12f80c88b6f 0x183c6988d1d19ae) (w 0x100c49840c98b6e 0x3241d986170b02 0x16dc698860f04be 0x229c69585e90bc2)) (q (w 0x2c5c48f40c99a3a 0x9b44da86188b6f 0x32606488a71a56 0x7e40fb82031a71) (w 0x18ae2328a0e8c4b 0x36ac09e85d30e6d 0x174c340462d8c1e 0x33bc48f462f8ce2)))))))) (q (q (q (q (q (q (q (w 0x100c30b86108c63 0x229c0648d3108b2 0x3242f08df48193 0x34cc22c862d1b96) (w 0x174c35e40c9914e 0x52430746178d5a 0x18d622c8dca8c5b 0x1abc365812d0ce5)) (q (w 0x28443c7412d829a 0x18f606a8d128c77 0x132201fc377007d 0x15341b444c98016) (w 0x1c6105807086d3 0x39a324c54d00a5 0x17e422840e78a7e 0x17e61578bfc88a3))) (q (q (w 0x65a1adc37906b5 0x56442e464b8baa 0x3ae03980ea82b3 0x672326c5a111a1) (w 0x169c1c5419d896a 0x12d609b86688717 0x60a327c5f70b71 0x17fc46241838bee)) (q (w 0xe4615783908bff 0x129a2bdc57b1385 0x74c02544a78a82 0x1956039829c8097) (w 0x1a62228c5ab08a1 0x99c68545f78bee 0x19a61be89a68cbf 0x15ea1c8c2b10721)))) (q (q (q (w 0x1cc2e6457b8596 0x16be2f785ae8b9b 0xa2fec5fd11c5 0x7ec32a40038216) (w 0x1a666f387528d0b 0x1a963ac83e31065 0x1ce2360c4650185 0x1cba36ec7ab0ba6)) (q (w 0x2f62370c7650ba6 0xdc0d94335866a 0x6760fe819c8e0b 0x7f636c85d10da5) (w 0xd3a2e8c80716d5 0x3042369c7d7145e 0x1b422b6c44b0ada 0x1bf2385c6d70b4e))) (q (q (w 0x1602386c04d00a2 0x377c39b47118486 0x37406d81748e27 0x1d2c2fa87468e33) (w 0x159469385608beb 0x6fe5d08529037e 0x1c86348825f0e85 0x1b3c3b7810b0e61)) (q (w 0x1ca61018a608e4b 0x72a395c25f0d39 0x13943ac41cb840e 0x1d3e4c38cae8e83) (w 0x15463c785510ee1 0x22a23b4c0d31bd1 0x1fdc396477b8fe2 0x1e66039874e8f17))))) (q (q (q (q (w 0x6ac2b047a59c16 0x323c36a47af8aca 0x1de42ed86968f6f 0x1ef622387708bb7) (w 0xfe23e2c4170d25 0x2e2c22947cb91ae 0x1f96429898c8fb3 0xc541de89e3014d)) (q (w 0x33345bd40a78622 0x19cc487804f0f9a 0x347c1aa88070dd6 0x1d5403983530696) (w 0x1d1c1fc83b70752 0xedc10e883a87f3 0x14540f1851c8f9b 0x1fae1be870883c7))) (q (q (w 0x20463aa853d0ea1 0x353240ecd530ef1 0x1c4c5d4482988c2 0x19b45a38d3d0e7e) (w 0x100c695882912ce 0x3532389c05b0b9e 0x2c7c28c483d88ca 0x38c41482b29087)) (q (w 0x35343898cdb07aa 0x27446e047139a56 0xbc4175898d19b6 0x247c5f8851f1a7a) (w 0x8cc11b845909ba 0x34ac6a680cb0b82 0x3532065c5970e26 0x2f344124233923e)))) (q (q (q (w 0x18722cbc4af1a56 0x4ec6458c451c1e 0x34ac0e18cdb1b82 0x1b404b8c349053) (w 0x20a46ce848500ce 0x1242cb8d2503c2 0x26344128cdb06be 0xbac17c84f7137e)) (q (w 0x34f411984ed05e2 0x32c6958d4d07da 0xc64396406d9b82 0x16c04bc5cf0d5a) (w 0x2a5a0f0cdc1107a 0x25c00b87571166 0x116469e883d0bc2 0x12466d8dc11a9a))) (q (q (w 0x359c55c84ae802f 0x1b438981c3002e 0x34ac0658825123e 0x78469e40179a9a) (w 0x14641888cdb08b2 0x32c412852f002e 0x145a00bcd4d1a56 0x173c3ab4097895e)) (q (w 0x53c28440cb8e5a 0x31146a684591a7a 0x78610180488387 0x9546e080cb0386) (w 0x1b42e3801704e2 0x34346df40178e26 0x2d741aa8bf51a7a 0x247c15784f1020e)))))) (q (q (q (q (q (w 0x20f400b85270196 0x5e2f08d4d1a56 0x372c68e8bed19ad 0x19b421c84270c1e) (w 0xab400b88891126 0x1f54347406d89e2 0x25b465e410787aa 0x2fc40f286070faa)) (q (w 0x162c48f80b7068e 0x2dc453833b00fe 0x70e00b806d123e 0x1464377823f1075) (w 0x2fc4293861903fe 0x3c58441ff8b16 0x14641178581038a 0x79457389f912be))) (q (q (w 0x149c5f881ff068e 0x5c2c5806d114e 0x1b6036891f0386 0x5ec11c8c1b09f5) (w 0x247c4538c010387 0x18e20ffc01700da 0x22044c389550806 0x1adc0ff82339062)) (q (w 0x229c03685d50f1e 0x162c48f886115ce 0x8ca0ffc5dd002e 0xa4c45380170b16) (w 0x70c0ff86ad0e6e 0x2b9c453806d0bba 0x70e00b891f10c2 0xf541e789a5158d)))) (q (q (q (w 0x2b9c43081c311d6 0x162c036891f114e 0x99c4d741c3802e 0x8ce30c81ff932a) (w 0x229c11e852f12ce 0x70c15680170b16 0x5c2c582328473 0x2d3c13589ae8467)) (q (w 0x10e421382f50e36 0x5c2c5852f0466 0x8ce11c84590386 0x264402383b312c9) (w 0x70c15680c90486 0x11646e586170c5a 0x5c5ec82330472 0x317463f871a84cf))) (q (q (w 0x347413384590b16 0x2f6411982390386 0x9b415d4233802e 0x5c0e182ad0466) (w 0x162c0ff8d088467 0x8cc23288a70a5e 0x135a0ffc01717b2 0x14bc0ff84271896)) (q (w 0x8cc2328d09114e 0xabc00b858b17b2 0x12344c541ff8386 0x47c0928987013a) (w 0x26bc0d3829308ca 0x8dc12a8283002e 0x9540dc411f8bba 0x49621380470866))))) (q (q (q (q (w 0x51e0948189028d 0x51c092829b0d25 0x10cc17b811f0522 0x70c2f0843905de) (w 0x47e0ff82550506 0x183c4c6849d038d 0xa6c22087551066 0x6245ad41258bc2)) (q (w 0x1b422c81250252 0xbac17882550506 0x26bc148889305f2 0x8dc2c5811f132a) (w 0x7fc00b81c30bba 0x261c47d872280db 0x26bc148806d047a 0x47c449899505e2))) (q (q (w 0x162c2f08255046e 0x177414181c3002e 0xbd430c406d83fe 0x5c0e1806d18ba) (w 0x1d541af8746802f 0x47e18b8b2280db 0x2f62092c3d51521 0x1cfa0a3c52f03d6)) (q (w 0x28ec0f1418986be 0x6e600b88f2834f 0x4400680131651 0x1a2c12f86de8023) (w 0x46e16f811a8387 0xafc483887712a5 0x102c6188046838f 0x330467441eb8806)))) (q (q (q (w 0x34ac2ce8cae83ff 0xe141c783908467 0x2c2a11cc46d1616 0x8e611c846d06fe) (w 0x23ba11ec54b0245 0x2f6c024866b037a 0x1612133c6cb00ce 0x8741db85b5095a)) (q (w 0x1242a3826684d7 0x9c60398b9484cf 0x292404389f10c7d 0xd44195894a8527) (w 0xa4a16fc975069e 0xb2468a84230bf2 0x9ac13386c88527 0xb7a133c2930db2))) (q (q (w 0x1f5451842938bf2 0xb2c4a2835106ee 0x99c1498d150593 0x99c22c80b684cf) (w 0x10cc276889284cf 0x99c385887110c2 0xff426883d084cf 0xa4e06c826d07fe)) (q (w 0x32da16fc0e10091 0x13744ea42f784da 0x1e4c49786ba8633 0x1221a3c5eb0dae) (w 0xbac41a838598aa 0xe3e3ed837d10c2 0xe3c0ca852706e9 0x152c02441958fb6))))))) (q (q (q (q (q (q (w 0x25dc17e834706eb 0x65422c846f151e 0x306465741958fb6 0x146a68122868f) (w 0x6540f281e717b2 0x11a1c7c4590886 0x2184175838f15e6 0x7940f38bd908ce)) (q (w 0x1cc1ec438f88b2 0x7ec2e382550eae 0xe3c0f281e717b2 0xe7c27486a88723) (w 0xf4622c846f0d6e 0x1a6c3a58141122d 0x171c12a83d10cc6 0xe441c780730b06))) (q (q (w 0x116439a414188b2 0x387408186c887a3 0x11646a683d1073e 0x1ab40f281e717b2) (w 0x11c1c8814108de 0x1abc08c87468283 0x1d4a08cc073053e 0x1d2a1c8c073053e)) (q (w 0xe421e8c073053e 0xf4423780970232 0xafc250812908b2 0x21841738255058a) (w 0xe3c0a08af30b8e 0x7940f381fb17b2 0x25e22c846703ba 0x353457a8195068d)))) (q (q (q (w 0x25c039886108b2 0x15d428b8a6e8233 0x2dc2ef89750f96 0x7940f388610232) (w 0x1164235846703ba 0xa7c3c588328233 0x8415b848f04aa 0xd440ad88a10016)) (q (w 0x256c0ca881b05d6 0xdf409482210ac2 0x1cc237848b107e 0x25bc1a241418bbe) (w 0x20cc3a38bcf1bae 0x1cec69a8c88856f 0x1cf2162c6c9008e 0xb1417e83010a32))) (q (q (w 0x206c03987f70092 0x19ec4788734858b 0xb1444c43478d6e 0x11bc24582b7068e) (w 0x654024807308b2 0x5042ef82211036 0x7ec10488e902fa 0x119c0ee81e503ce)) (q (w 0x3d204bc119012e 0x1ab208cc0fb046a 0x315c39a810318e2 0x5062c589948207) (w 0x35420bec0050a35 0xa243a341e7890e 0x10dc66242218d66 0xade14485fe846b))))) (q (q (q (q (w 0x35fa162c017195d 0x261c0dc84b317ba 0xe3e0a089ae868f 0x1d2c3cd88db0d35) (w 0x1afa1c8c0730efe 0x1a2a1e8c6db025e 0x1b1a1ecc6df081e 0x200442c835100a2)) (q (w 0x11b612f86ae881f 0x37d223ec47d0e8d 0xa7414d8dbf0236 0x2c5eb411b8512) (w 0x11b62368688853b 0x17e159890700bd 0x241c2c683ad0691 0x121e26080988693))) (q (q (w 0x327a246c4ab188d 0x2c340df44c18bc6 0x13461b989f6837f 0xeac0e2852914b1) (w 0x20dc3f5816b01b6 0x832274c37d13be 0xd12234ccf108d2 0x152c3a744f7978a)) (q (w 0x1d242d380730092 0x8c0128bc30ea2 0xffc21187a489f7 0x945e184fb0042) (w 0xdd43a845098046 0x178605b84fa8b2f 0xdb44fb866d0ea9 0x19cc5d5844706aa)))) (q (q (q (w 0x14243a685e100f2 0x1cc27d83ff0806 0x945e185970042 0x22c4c644fb8046) (w 0x22e03987e50e9a 0x1d62284c3b315a5 0x48c03983e3002e 0x1d443a485a70b2e)) (q (w 0x945e184fb0a12 0xbf427b40258046 0x110401288328b2f 0x10d4639402589f6) (w 0x115422d89470256 0x13ec012862b0252 0x6e00580210036 0x1242a582c501d5))) (q (q (w 0x6c039845b0e9a 0x20ca012c5a70976 0x32bc1f3801713d2 0x1242a5808b056a) (w 0x11040398077025a 0x114c1cc80250b4e 0xc84242408b80a2 0x251a075cc85060e)) (q (w 0x18dc0754307807a 0xfbc06680cf000e 0x1b2c22086e90e8a 0xbfc4a340078b4e) (w 0x38046eb8006819b 0x114c1cc808b0e8e 0x1404033804500a2 0x165a003c4bb07c2)))))) (q (q (q (q (q (w 0x24cc22987471c02 0x19c00386eb0772 0x1e25d83e10036 0x32bc022c0170d49) (w 0x3d2045c44100e6 0x4ac22b842f060e 0x1f40458129141e 0x1f62d384bb1c02)) (q (w 0x115c2178ab7128d 0x4a4507812b0fca 0x11603980448117 0xf8c201807f0eb1) (w 0x204441980731bea 0xcec0458045195e 0x1bac05280a900fa 0x1cc0128007009a))) (q (q (w 0x169c25d84410036 0x243c13d86ea800f 0x6c00387510956 0x2ac2468c7c800f) (w 0x12ac48788bb0dd6 0x9600387490036 0x24cc02884c90dd5 0x1d241d9801b1286)) (q (w 0x200a022c025000e 0x1bac054898501ca 0xecc00d8045009a 0x1e01280070e92) (w 0x152c09187cd1c15 0x6c37587510092 0x512012c007130e 0x1d44211875909d2)))) (q (q (q (w 0x49451240458a3e 0x1d5464b894d0eb2 0x12428f875109d2 0x254c15f83f880fb) (w 0xcec024804500fa 0x152c2fe8754808b 0x149c33987510092 0x146428f80450e9a)) (q (w 0x6c03d87e900a2 0x11403b8024808b 0x1d4c18084f6804b 0x11619d8e010e96) (w 0x325a03ec5270351 0x1d42045c37f06fa 0x32c65740a586de 0x259c38d40ab80e6))) (q (q (w 0x33e2c582bb0c32 0x1d5434181390db5 0x2a344e28bc281cb 0x2eaa075c9750582) (w 0xaca092c12d08de 0x20d20a2caed17fe 0x16f43ac41a98376 0x102c0b8430780e6)) (q (w 0x1243e78c7882e3 0x2f0c3a986730e5a 0x139c3aa82cf031e 0x1d642d387510dc6) (w 0x2fbc02443218b42 0x136c25183530e5a 0xc8403c82cf031e 0xb3c5e187530d96))))) (q (q (q (q (w 0x21f42d38751031e 0x1bac3a485ef0bd2 0xf863078cae8643 0xc7e3a9860f063d) (w 0x1d2a1fcc5871a81 0xc2c18487530b9a 0x201c5458a090566 0x115e02486cb00f2)) (q (w 0x13260248073063d 0xabc60a823b1825 0x268422287f289d3 0x1cc3498ddb081a) (w 0x30468744458d96 0x1cc5e080a489ef 0x152c46c8750814b 0x11143a687f706fe))) (q (q (w 0x13a43a58987014a 0x1d2403984570992 0x1bac024872d00f2 0x152c05540a58642) (w 0x1cc1f040ab8092 0x1cc18880b887c3 0x1242a583e10e5a 0x1b4c64b8b888173)) (q (w 0x1fdc3a584e9120e 0xf8400d80b91412 0x1cb4039854b0156 0x1b2c339804900d2) (w 0x1d345d583068037 0x15043aa837d09ce 0x1d2450483550246 0x12ac06586e30092)))) (q (q (q (w 0x1d44167818f09b6 0x1bac19080a50036 0x1d2c1cf864a8157 0x1d5c05582fd0622) (w 0x1b2c39687490956 0x1d44167818f09b6 0x1bac19080a50036 0xc840398049063e)) (q (w 0x29620583e68037 0x2ae34180690db5 0x2e635381350dbd 0x25fc0c18ac30fc1) (w 0x60e27280730406 0x60c36d813d0f45 0x8bc1828b468307 0x2822117c26f0462))) (q (q (w 0x18643ea82318656 0x2c117821f0576 0x8be1858958843f 0x94a118c3310461) (w 0x87e13680d5043e 0x30e42e283df0565 0xca45a3826f81f2 0x8c13680d50b5a)) (q (w 0x74015818b031e 0x5c091421f843e 0xc1627386e28577 0x1b8c26e84eb0c8d) (w 0x24005801b0406 0xf946a1431f8092 0x117437a43218bde 0xc7c190861918ba))))))))) (q (q (q (q (q (q (q (q (w 0x122c10f800500e6 0x1fcc3d1431f808e 0x117415943218db6 0xc8629c832087bf) (w 0x1b8c276823107bd 0x2ccc2bd878c87bf 0x19bc0c780091afa 0xe5c03c8352888b)) (q (w 0x10f4158831d151a 0x13b41678009043e 0xc141ef84450dc6 0xe5c4528966872f) (w 0xe5e167818f1786 0x129222bc40308f5 0x6c37184dd00e6 0x111402480090016))) (q (q (w 0x3342264c30507be 0x15dc12944e584aa 0x63c46c85c50042 0xd5421f83970cde) (w 0x24005801b0992 0x111410f83a70092 0x1b6a1cbc30507be 0xe5c3d186a3096a)) (q (w 0x11140238073043e 0x2a321cbc30507be 0x2f0c1cb88550462 0x8c61ef82cf031e) (w 0x1a0c47884710d7d 0x12449b897f0e7e 0x1cc1bf897509ba 0x24005801b0dc6)))) (q (q (q (w 0xd5418283df088a 0x1242528320872f 0xd541cb821f074e 0x6c37184dd00e6) (w 0xf7c22280090016 0x1416f4321860a 0x6c00b8231008e 0xf7c22280090016)) (q (w 0xe7c1024397860a 0x1f043cb86db0d46 0x1410f83970a72 0xf7c22280470462) (w 0xbdc0ad4205860a 0xacc5388abd07b6 0xc8410289f71956 0x19bc27682310962))) (q (q (w 0x9ba102c2cf0dc6 0xac00e85ad0652 0x81412980230316 0x76136843701aa) (w 0x2f840598a7f1b31 0x2c1368cb7003a 0x1664380401d840a 0x2c1de858b040a)) (q (w 0x10cc52a87008047 0x2c1de858b040a 0x1284237815a8057 0x25d401180790056) (w 0x1bbc196401d803a 0x10b44aa85c513be 0x162c102801d055e 0xbf44ef87da803b))))) (q (q (q (q (w 0x32bc023805b1816 0x5c102878500e6 0x5c11e40238216 0x8143c282ba8057) (w 0x8c3c940b3803a 0x8e00e82050dae 0x124011854b0165 0x8c015873a8047)) (q (w 0x7402482050f0a 0x8e2118086803b 0x22c44c7401d803a 0x6f4208867f0ac6) (w 0x1c2c6d0873b0092 0xc8c00b80470b4e 0x1cc5048311195e 0x7410287db002e))) (q (q (w 0x2400580230036 0x8c10285248047 0xae0ea80008047 0x81419d801d0046) (w 0x94c6b58b76803b 0x2714010820d11be 0x13c4494860d0a26 0x2c159805f0586)) (q (w 0x12b453e801d043e 0x8e1028a090622 0x1202fc02111e9 0x11c01182bb14a6) (w 0x28241888c55095a 0x5fa011c049040a 0x2b3c21e82b1078a 0x87c011833b0002)))) (q (q (q (w 0x1bba011c01d040a 0x2584059ca09084e 0x8e011808701ba 0x8c1b98b3b010d) (w 0x10343ef866682b7 0xd540398143088e 0x2c00d80230702 0xe9c02480470012)) (q (w 0x50e00e815b043e 0x11c206836f0d3d 0x5fc1b7879e82ff 0x100c2e2858d0f0a) (w 0xdba0bfc01700e6 0x111c00b879f0b4e 0x241c0a1825502fe 0x11c10f8049074e))) (q (q (w 0x1cc011835502b6 0x3582011c01d040a 0x100c0438047043e 0x1fe40398447040a) (w 0x21a0a1c2050046 0x50c2d3804708ae 0x56c1aa80b282b7 0x11c04380dd12c2)) (q (w 0x1f6c15d81430b4e 0x3692059c2050046 0x8c3ed82bb1812 0x28020a1c255040a) (w 0x1e40a1815b81ba 0x1e40ad41438166 0x1cec18f86d682b7 0xaec6d280470b4e)))))) (q (q (q (q (q (w 0x1e4011820502b6 0x50c10280230fb6 0x80c2ae40b38166 0x8c00e80b30f46) (w 0xb120a1c15b0092 0xcca0bfc07307ae 0x1f744fb830b036a 0x56c33e86d50286)) (q (w 0x1f6c04382cd1676 0x2cc3d18203040a 0x50e0248023003a 0x50c3c085a70575) (w 0x12400e80b30f3e 0x2ce10280230fb6 0x100c2e8892d0ce5 0x1d3404380dd122a))) (q (q (w 0x24059801b0eaa 0x8c00e80730016 0x8c10f83a68047 0xcbc5b4401d803a) (w 0x1e41668813100e 0x35448a8129006a 0x2ce13280be8047 0x18c04a84f7100d)) (q (w 0x304161843a817f 0x62c10a803b005a 0x283c05980bf001a 0x2eac03c80350046) (w 0x8e06a801d0252 0x20843c780e30f41 0x1e7c39b854b0fee 0xee13a8b94805b)))) (q (q (q (w 0xaac01640b38826 0x206c0fd804900ce 0x1b8c0d982ef1516 0x7403988d50876) (w 0xb6134818b0046 0x83a05fc907148d 0x11dc39b414380f2 0x11dc6e1415b8f46)) (q (w 0x56c0398df50e66 0x1d0a0adc04900ce 0x124a01dc6870076 0x756209803b0816) (w 0x18bc6d6887919e1 0x1cda102c1fb0402 0x229a059c67d0166 0x2802107c30b0612))) (q (q (w 0xe0405042158a12 0x8540238cc30c5e 0x4d412f8d2b0bd2 0x3474024824d1a66) (w 0x229c064860f1a62 0x2822050c01d00e6 0x210a10fc31110f2 0x28241bc81bb0a4e)) (q (w 0x2e546d642318012 0x256c1be83811756 0x1244c3801d00e6 0x11a2132c21f0a4e) (w 0x992137c3790c1a 0x2204137899f0506 0x353400e8009038a 0x992137c21f0a4e))))) (q (q (q (q (w 0x2fc441882831102 0x149c6a682b30b22 0x9bc10f8231041e 0x4e40ea80b284cb) (w 0x36b41028067012e 0x99430689290c3e 0x19b4043804704de 0x34fc0248231041e)) (q (w 0x87c00e8073130e 0x1a40ea8dca812f 0x25f431784590272 0x11c483856503f6) (w 0x34ac29a821508ba 0x1eba102cd330192 0xb210fc45d120e 0xdc159835b086a))) (q (q (w 0x1b8c25689890356 0x14cc06a82150356 0x13d448f402d843e 0x156c0d942158ace) (w 0xdc10f802d042a 0x92c11f82051a52 0x86c06a860f0092 0x229c69580c90142)) (q (w 0xb600e8073012e 0x30a01bc2f1123d 0xbd424780fb023a 0x2824107845d0566) (w 0x229c00580d5006e 0x86c69481af0362 0x179a01bcd2b0192 0x347204bc403010e)))) (q (q (q (w 0x183c6998037190e 0xb46b6801d1a62 0x25e00e8096806f 0x17a468e825f0c9e) (w 0x7469884df0c1e 0x1c12050c02d1ada 0x1b8c6b980a104d2 0x34a40c58049006e)) (q (w 0xde69580c90436 0x50c0c580d50bf5 0x6ac3718d730142 0x229c0168d29006e) (w 0xde69580c90436 0x2846b989350dc5 0x1cc68e809704be 0x74698860f0bd2))) (q (q (w 0x2c360848e812f 0x4e427282af01aa 0x13fc5fd862f1a66 0x86c45386e31782) (w 0x80c01b8179003a 0x3246b6860f0092 0x28604b802d1a56 0x476161803905f5)) (q (w 0x50e094885d0045 0xd5442a86471b95 0x35b430782030317 0x6ac08e891e8357) (w 0x5e427c8049114e 0x34c40508d7309be 0x25c0168d6d003a 0x11342be4037806e))))))) (q (q (q (q (q (q (w 0x1fc46e5804707f2 0x229c504820f085e 0x35b400e8d311ae6 0x34ac01b8097005a) (w 0x137c0c580a1095a 0x12410180a11ae6 0x743078d311ada 0x80c3234037805a)) (q (w 0x28606e8960812f 0x12ca0c5c5530e6d 0x35fc26e84df0dc6 0xe9a0d5c1b9005a) (w 0x102c23d40238046 0x8c02381b90316 0x24dc01d84128367 0x12f41bd80670092))) (q (q (w 0x7403981eb123e 0x24005801b005a 0x1f5404381b30046 0xee223803706aa) (w 0x19c02489370165 0xec48f84bd06f6 0x6c01183550366 0x2400587d5010e)) (q (w 0x6e039802d006e 0x1f5400d849f10ad 0x7466c847a8037 0x89201dcd3d0046) (w 0x374166882d1826 0x353441e83ed0076 0x6e01b83550036 0xee09a81431aa1)))) (q (q (q (w 0x17ac03989190091 0x6ac4c3802d1afe 0x2ce01b801b1962 0x6c658803b130d) (w 0x5ec061403b806e 0xe427c81af01f2 0x119c43080eb023a 0x217421781550606)) (q (w 0x34fc01d8dd91aa2 0x35fc00e800b0092 0x35344c381b9005a 0x2824107805f1962) (w 0x3e201cc0370036 0x302412a89f907ba 0x27246a8403b8092 0x7c20582b30076))) (q (q (w 0x2dac1a880470586 0x62c1b68dad00f2 0x83c05980390046 0x17a4039805f1412) (w 0x261c0dc802d1afe 0xdc00d8cb10356 0x3364017898c8037 0x38c22886c70582)) (q (w 0x371c1f6891f1a7a 0x6c0398d2b1a9a 0x2b340fa401f802e 0x1c67f83bb0342) (w 0x12f402481c500ce 0x17ac039891f08b2 0x12ac0da80170036 0x874064831104f6))))) (q (q (q (q (w 0x604311402d803e 0xacc30f8b271afe 0x3246ad84ab041e 0x2172017c987043a) (w 0x9544b58c090252 0xeec0c582531afe 0x164401784510322 0x7140bc81dd1062)) (q (w 0xb40dc89870092 0x6d400b801b043a 0x7e00d816b003e 0x1b9c2e98b6f0cb9) (w 0x1462016cb2902de 0xee418885810bb2 0x7c016821d0192 0x4ac6ec402f8036))) (q (q (w 0x62c17f846f1aa2 0x1144369807b0092 0x17642c083b10566 0x146429685271afe) (w 0x32425589870372 0x6c00f802d043a 0x21740954037805e 0xbfc0f340398252)) (q (w 0x177c1418b951b5a 0x17a42f583990aea 0x23b4129403b8372 0x217418180ef1142) (w 0x160405a8593018a 0x44c02380390076 0x119c23783ab06ee 0x34fc024818b10c2)))) (q (q (q (w 0x17a42f5807308a2 0x128c4c381b90036 0x87406484ab0966 0x874064850f041e) (w 0x6c00f802d006e 0x176428b402f805e 0x874064802f0afe 0xb600d801f005a)) (q (w 0x1b4c4c6880700f5 0x12bc22e891f0582 0x353418885190a3a 0x6c00f802d1a56) (w 0x1346c787d8803f 0xc4c00784bd01c6 0x147c24d8dc0805b 0xbe330835510f2))) (q (q (w 0x1124257802d123d 0x11a016c01f1a56 0x35e4024893703aa 0x1f5c2c4806700ee) (w 0x372c0a484510582 0x247c23284590c2e 0x3243078d3108ba 0xc4c00b801b00e6)) (q (w 0x56a01bc01f005a 0x119422c8527029a 0x13c28c8077002e 0x1c63e80398626) (w 0x113c4a8403b809a 0xec60a834f1842 0xc4c01b84490956 0x202a016c02d003e)))))) (q (q (q (q (q (w 0x149c6bf820311ee 0x1cc28a80490a3e 0x229c18a89870bd6 0xd1a01bc01f005a) (w 0x13c28c851f0a4e 0x122401dc3151842 0x6c228818b0092 0xdc255801f0372)) (q (w 0x7e01688a71a9a 0x440c6855f178d 0x261c2f580731836 0x35fc297851f1a9a) (w 0x12ca008c8a70a4e 0x149c6bf80110c06 0x229c4c381b90a3e 0x34401d8b288023))) (q (q (w 0x7c4c38c871aa2 0x229c00d8d3f0092 0x1c2428c402d8372 0x4d44fa4037862a) (w 0x3440168d511afe 0x34fc01b8b2901b6 0x11440c5846712ea 0x261c0dc801f0036)) (q (w 0x36ca016c8a70022 0x29ac18a8b290be6 0x229c008802d0956 0x4600f801b1a9a) (w 0xb605680a91265 0xc4400d816f12b1 0x6e00f8011005a 0x38c0038acb0071)))) (q (q (q (w 0x6c008891f097a 0x894177882e8073 0x25141658859009a 0xbc4a4403b8622) (w 0x32c257803b0fb2 0xb400d84490072 0x7c2f580730622 0x93400f40118022)) (q (w 0x1282008c0110192 0x564096401b8252 0x283a00fc12b141e 0xb6096812b0606) (w 0xc34030870900b1 0x48a017c0771292 0x6c427f40398a9a 0x30a45c7405985f2))) (q (q (w 0xca415940619856 0x117c5ff89f88167 0x2dc165834b081e 0x241c3ea8a948187) (w 0x1282061c0b70186 0x1c442e240c98846 0x32e1d4858d07fa 0x264c0e240eb8566)) (q (w 0x3be1b98cbd0616 0xabc20e83a913ad 0x2ce16580b2823b 0x11a0a1c8a30752) (w 0x55c11c41498572 0x34ac4998d4c829b 0x53e0a7891282ab 0x308a0adc1fb0335))))) (q (q (q (q (w 0x148a0bcc4691642 0x139c0e44191864a 0xdc44fb41ab95b6 0x6c61568a7a835f) (w 0x1c520d9c2610e95 0x8cc02d41c58a82 0x79e0a6866683ab 0x81654e81c70d19)) (q (w 0x103a0e3c2af038d 0x2004102420f8596 0x1164233849f016e 0x816596808510c2) (w 0x65434f83d70245 0x85622c82051a9a 0x116410a8b2d16a9 0x110c4494205840a))) (q (q (w 0x1504024421580b6 0xa2423786888437 0x86c091421f8d26 0x4ac09c81e6844b) (w 0x340a0f3c68b0d26 0x79c3488693043e 0x79e02482050d46 0x8162558b0d1631)) (q (w 0x16a10fcbc300b5 0x2dc02d4231866a 0x3ae59d80ea816f 0x2e5a119c8bb00b5) (w 0x11e43d3424d8a86 0xd5a130c8970d0e 0x2cb4042426588b2 0x25e41ca8ce684d3)))) (q (q (q (w 0xb0e2c2805a84df 0x13f415782eb017d 0xabe598805a817f 0x16a162c10b111d) (w 0x1cc54242cd9076 0xa7614e805a859f 0x182132c46b04c9 0x1d1a177cadb1bf6)) (q (w 0x4e43a841df83be 0x14fc2ac42f58cfe 0x1cc03742f980e6 0x19ac09a866680df) (w 0x52c09c868a85f7 0x1cc4e3414b85f6 0x1cfc4f9873a85f7 0x206c2558d0485ff))) (q (q (w 0xc262a68048860b 0x1640d880f0009 0x16a18fc88100b5 0x163c02d43218766) (w 0xcb62c9805a864b 0x16a197c57f00b5 0x12ac02d43338b02 0xd1e2b484b0866b)) (q (w 0xa6214fc073053d 0x15a41e0429980e6 0xd5e2c5805a869f 0x16a1adc0730b71) (w 0xeb402d436f8752 0xe5e1d8805a872b 0xf0a1d4c569077d 0xee402d43ab8ad2)))))))) (q (q (q (q (q (q (q (w 0xec61db805a875b 0x15521d9c0730aad 0x163402d43b780e6 0x87610e805a8773) (w 0x156214dc0730535 0x1cc42443bb80e6 0xf062b4887c877f 0x16a1e1c56910f5)) (q (w 0x15a425743d79286 0xfe603987f287bf 0x2bca207ca3300b5 0x2a4c02d442d8ad2) (w 0x10ce577805a885f 0x16a21acadf00b5 0x2a0402d443d8fde 0x1116541805a8887))) (q (q (w 0x16a223c073092d 0x29ac02d444d9416 0x11a62b48af488af 0x2ce223cc7c700b5) (w 0x135c02d44898ad2 0x125e524805a891f 0x16a24dc85f00b5 0x2b2c02d449f95d6)) (q (w 0x11fe2b4847e894b 0x2a8a255caed00b5 0x1cc47844af80e6 0x12d62b4859a8963) (w 0x25fa264c0730fed 0x2ffc02d44d780e6 0x13ae43f805a89cb 0x308a27acc2f00b5)))) (q (q (q (w 0x2f6402d44f78ad2 0x13ee582805a89f3 0x16a27ecc5d00b5 0x320c02d4509989a) (w 0x144e63e805a8a1f 0x16a240c0730901 0x342402d45158c32 0x147660d805a8a2f)) (q (w 0x16a291cb0700b5 0x331c02d45439476 0xf2e1e5805a8aa7 0xf921e4c3c900b5) (w 0x333402d43e580e6 0x155e0398c9e8aab 0x34122acc0731985 0x15a43c2455b8ad2))) (q (q (w 0x157e2b48c188abb 0x362a2b1c5690d89 0x15a467a45758ad2 0x15f60398c3e8aef) (w 0x16a2bfc5691b19 0x15a469e43a18742 0x68603981a08b03 0x16a241c48300b5)) (q (w 0x1c7402d427b84f6 0x162e03985ae8b0b 0x17b22c6c5691901 0x15ec02d458f8ad2) (w 0x12fe2b484be8af7 0x28a2c8c5690c39 0x88c02d40a380e6 0x164e623805a8447))))) (q (q (q (q (w 0x16a2cbccf700b5 0x1cc6214599961e 0x16b669b805a8b37 0x16a0cfc569033d) (w 0x29fc02d45af901e 0x16f6449805a8b73 0xfb2146c5690519 0x1cc48b43ed8ad2)) (q (w 0x177e5e3805a8b9b 0xf8a1c5c0730715 0x1cc28643e380e6 0x1cc290450d8ad2) (w 0x15c402d45218ad2 0x17862b48d4c8ae3 0x16a2a7c5690a9d 0x297402d45b58b6a))) (q (q (w 0x179e2b487d88bc7 0x16a133c26700b5 0x26bc02d4147828e 0xe3e1c7805a8bdb) (w 0x16a0e5c0730395 0x15a441e41418282 0x7ae0f5805a8bf3 0x5f6039856902f9)) (q (w 0x16a08fc11f00b5 0x9ac02d43498692 0x46e039811a84d7 0x16a0d3c1a700b5) (w 0x33c02d40c38186 0x1236246805a819f 0x53a0a2c14500b5 0x1c02d414f80e6)))) (q (q (q (w 0x61e0398186800f 0x16a0bcc56902f1 0x32c02d41438286 0x17ee4c2805a8197) (w 0x552210c0730841 0x47402d41558ad2 0x5fe2b4817e823b 0x146e03985690a35)) (q (w 0x752012c02500b5 0x16a0eac56900e6 0x3ac02d4205840a 0x1ce03987bc81d7) (w 0x16a2b4c8dd00b5 0x1ffc39f405b85de 0x1cb44c0875285df 0x20e22fec74b0d96))) (q (q (w 0xc042b642938526 0x1e3c205879a8adb 0x18362a380488c07 0x18662b884ad0a85) (w 0xb861d982e1076d 0x197a30ec5a30245 0xc8c091462382f6 0x18be46681228c5b)) (q (w 0x3ce15883dd01e5 0xa7a1eec0af0665 0x1ddc091463784aa 0x13e40f28cce8c8f) (w 0x315409141e58a6a 0x193e57e8af889f3 0x48a32fc2550a29 0xdcc2b24661832a)))))) (q (q (q (q (q (w 0x100c1e346638a66 0x1da45ba8de9008e 0xf409482370ad2 0xb3c6d543c7851e) (w 0x14167ca6d0b36 0x68c1e38527095a 0x1dec023847108ca 0x4a45d58ae7007a)) (q (w 0x159a002c473074e 0x49c30280bf011a 0x2b3c08c84a90152 0x177418e80131806) (w 0x3c00585270a6a 0x2ec2388bf508ca 0x33f4239803d0ef6 0x8dc009408d95ce))) (q (q (w 0x15846038209180a 0x33f40468d1103d2 0x2eac5fa8ae70252 0x2361d380bb08e2) (w 0x6142d08527059d 0x68c60180050e82 0xf43bd804708ca 0x11cc1d38bab15ce)) (q (w 0x272002c08d0252 0x2eea046c20900c6 0x1404680130416 0xe9c5738bf5007a) (w 0x283c23881291756 0x12542148044800b 0x2c9403c802114da 0x26c090805d00ce)))) (q (q (q (w 0x4a44ce861f1766 0xf45078465000a 0x11609e8bab074e 0x1a640238c990c99) (w 0xe9c56c8429159e 0x300c3a08297027a 0x1141058049177a 0x2342328473027a)) (q (w 0x283c5d583a7007a 0xa5c63740458252 0x283c01e808d0416 0x8442840bf8252) (w 0x26c090805d01ea 0xf409480bf1766 0x2eac5fa8045074e 0x11c423980050566))) (q (q (w 0x234c09140bf941e 0x10e4214863b10d6 0x2fd402280bf15b2 0x11c45d583a70566) (w 0x116507847308ca 0x2b6436c81fd0829 0x2214232842910e2 0xacc1d3803d011a)) (q (w 0x2eac2388bf508e6 0x2360228129141e 0x1745ed82630105 0x20e04e809b0242) (w 0x234041829717bd 0x2eac1d38bf5007a 0x11415980050252 0x16507847108e6))))) (q (q (q (q (w 0x1e8a022c2e912f5 0x2e3409140838062 0x1164315408d8092 0x2761aa83f88137) (w 0x149c22e864f0565 0x11ea05fc335161a 0x12c435c41a386aa 0x7a63a687370cfa)) (q (w 0x48a0fec0110245 0x2c9442842378b3a 0xa5e5d5807704c7 0x1872167c61d0641) (w 0x1fec0d6431d8a96 0xfdc18e836f0b12 0x12431f80510022 0x1b5c365866b02a2))) (q (q (w 0x48a0a8c021015a 0x152c0a8831d8e16 0x54602480110dae 0x48c6cf88231891) (w 0xf1e365866b0402 0x183462485e70755 0x1445d38067078e 0x12401080ad0c7e)) (q (w 0x91c2bf85c480a3 0x30f40a786df0076 0x124365863f0cd6 0x44010805107e6) (w 0x1b6a1e3c0ad02a2 0x287411681811b5e 0x8b41e38346845b 0x14461e814f0dbe)))) (q (q (q (w 0x1b2c10081510022 0x8b603380490cd6 0x1b7c11682470a29 0x1441f98c3d029e) (w 0x19ac365801102a2 0x8f402440518092 0x1b5c0a8c011029f 0x741ec422d8e16)) (q (w 0xfaa1e3c63f0c7a 0x37c1e3801d10e2 0x1b441cc80c701da 0x2b45e443c7815a) (w 0xea422a83aa8873 0x1b6a22ac60d1892 0xd541be808b09ae 0x3f2045c04913ba))) (q (q (w 0x9240e580410252 0x1b6c33586df031a 0xdfc2c184d907a6 0xd541bb897506fa) (w 0xad404589dd09ba 0x1b2c1f583ef0806 0x8b41e3863d01aa 0x115406383990da2)) (q (w 0x142045c22d015a 0xfbc15a835317b6 0x22c36a84390626 0x1b440568399018e) (w 0x142045c3c70c7a 0x1b544ee8353100e 0x10e41ca863d0626 0x3f60458d9f078e))))))) (q (q (w 0x272c02482710cd5 0x8ec35482890daa 0x10e411680fd0582 0xb5207ec6c90d96) (w 0x10e41ca80fd00ee 0x367c1e3863d045a 0x8d413340fd8116 0x367c43882e501fa)) (w 0x22e11683c70116 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121528812863610958),(1,2312467073967462432332836463960078),(2,16175071265),(3,1058466318552809536),(6,98967590600839),(8,1695867),(9,98967590600851),(10,657604719695413264),(11,2039931),(12,18278953995427402691493735433433858082),(13,123709555343393),(14,16711803015),(15,13892812833),(17,123159194951713),(18,71032878373021099343364160),(21,75264524637605818181214286),(22,1277985),(23,936862535705043083),(24,67078129066031),(25,8523382168583599734931),(27,1062978718636040331),(28,67078128787503),(29,8671010166568365187211),(31,1121523315909451977),(33,75264118746180301880623254),(34,127008157278374),(35,1753174),(36,46),(37,13429720619805338624043),(40,63778474616840922887626782),(41,4058639521273291857951),(44,136355549880457),(45,75264524642104469267742834),(47,114363102060679),(48,9187564043223227007144),(54,1080977166776803392),(55,67078129066063),(56,1085494515131949201),(57,8265069134928998416416),(62,1085496717980942542),(63,136905372663886),(64,896279553872953431),(65,8855446028775244693551),(66,132506252411040),(67,118761685901447),(69,963886332626788382),(70,131955220758646),(71,1080965626938466416),(73,299617459219596615550576746528),(75,4169432588351288385583),(76,297137347494716231541116469282),(77,1794081),(78,941305654340223007),(79,62871780292669494613074056),(80,118211594543239),(81,1117019161760940129),(82,4464643543925894299718),(83,319901318402528953920729856787854046470280),(85,1080943082922696719),(89,8523364152535823220878),(91,119861197521010),(92,1116976278525190177),(94,73751411801025943633633427),(95,1085496718316494962),(97,1085494518420791410),(100,1121520016703488160),(101,1121515068901204082),(102,123709756219537),(103,1121513968651141234),(112,549504033309073455),(113,1058466323519627465),(114,131951059927073),(115,508950193299922958),(116,75264635318065312367788238),(117,1121514518407086194),(118,117657945956491),(119,1085496716705767562),(120,1080982118203474032),(121,959367886438342806),(129,119857236664347),(130,35969601890166022993207310),(131,132506722181320),(132,75264635367604908268863694),(137,14631010459),(138,123150671544352),(139,936862535235281035),(140,7969808679346279465096),(141,2028481140682462772270091043315738),(142,9187514494833447780466),(143,8670956121169920614514),(145,8188248174),(146,1179681),(149,10470228001),(150,10470162465),(157,8855486620552029077654),(159,1085466478122246202),(160,136903694557298),(161,69823436044572410126647410),(162,1058472920589369458),(163,1121525513388925042),(164,117654657032263),(165,83572547919905),(166,123709487816849),(167,8188248167),(168,13892501607),(170,945869731537051763),(172,123708950913169),(173,797231149671112718),(174,914297800673083418),(178,282282671486287045049010348046),(179,194621209395299),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,941318849084186656),(185,92918531571846),(186,95117554827398),(187,99515601338502),(188,9150670557276709978227),(190,119854485848151),(191,136896916078695),(193,614090803521236618308200292385),(194,1085497268071800977),(195,1080943079768653856),(196,1080917242319331386),(197,123159933050976),(200,269902968788146322503121567778),(201,136904701452441),(202,15436882031),(203,4501415426636164587551),(204,9187564045975429062872),(205,770176012641493006),(206,2271889873847502041422045460684834),(207,569518312498392242719450267763),(208,1117024664419352673),(209,114905475383328),(211,9187537018878160076914),(212,1085496718383448252),(213,75264524642109967228846253),(214,6510215200),(215,1058469621383405766),(216,1117025214175772877),(217,65890515934622652018720782),(220,14630740088),(221,1085496716839944380),(223,8892389113699075989684),(224,6044886002671595206749601975828519),(225,1116976274834137118),(226,7584211008),(227,1085485721589457035),(228,8560329705974331482318),(232,136905372663977),(234,128650981564526),(235,1013428126947156118),(239,927827290380050463),(240,7583834161),(241,1058470170803470504),(242,1121528813064659058),(243,123709487775768),(244,1008892088102420528),(245,8080281956762583310425),(246,70730425237371955458736175),(247,1085497268072358096),(248,33550089841283958229434394),(249,132506251927705),(254,13892501614),(255,1121520013012082833),(258,596758131850837821648973447282),(263,1040450275608494287),(264,355820107844632593),(266,1121523315909525618),(267,1053902789165694990),(269,925807),(270,12013690994),(271,1058472919313989746),(272,927827290380279867),(273,986406526230093938),(274,8188248177),(277,1121528813467205789),(279,1058470171139219594),(280,136902956515442),(281,1017933926738837618),(283,67078330409070),(284,1013428124397052049),(285,14698479773),(286,67078128984111),(288,1013428127618302105),(294,4501523527323087593514),(304,74962256262147878838525984),(305,1008886590141939745),(306,1053969321498902735),(307,1080987613613932574),(308,132506252402848),(309,1053960524197421170),(311,5050914270538170206223134920802448),(312,292766964282294289),(317,124259511984242),(320,6604483876370390573082),(325,6510280736),(326,8892389113149319815283),(329,9187518998982965002393),(331,8265073670418691309601),(332,35738154893360),(333,35738154893344),(334,8486470661086043594866),(335,35737886392352),(341,14563418144),(343,8707921675711564857458),(347,508942495980453917),(349,16711073902),(350,120410416431246),(353,124258908258418),(354,4501523517975896219679),(356,1040455223410811022),(358,136903291977842),(359,8080642294211333177447),(361,118761685827751),(363,569517102945257196904988704902),(366,1040451924338548878),(367,67078129066049),(368,19940712121438404135620792215157440546),(375,131951865233469),(378,1035907085977788447),(379,136905574064281),(380,508963937866866736),(381,549504031027224607),(383,8855473049821910712378),(385,15100747921),(386,1117021915439612023),(387,9150021957557917581344),(388,909391),(396,8597205120342633013318),(398,1035945570227568670),(399,1062978720179241074),(400,120410953375858),(401,131957100691567),(402,136905640812658),(403,299615645720186729164557377568),(404,113813212414094),(406,16443154546),(407,134155586650226),(409,134154512908402),(410,129208120270962),(411,8486484177386846404808),(412,1058466322915647630),(414,1121523315976626377),(415,16443343048),(416,495439944778072078),(417,495439944778039310),(418,495439394686681102),(419,15705333875),(420,9187564036628103684210),(423,981901281160478835),(427,16712114290),(429,545000433077911608),(430,5301854223),(435,75264524583556574600618160),(436,360331405596942367),(439,118211795902578),(442,909415),(449,1121528813870391501),(450,15705358447),(451,114363102503110),(452,132505178316830),(453,67077122220111),(454,72544182757539843632652302),(455,1121515066552057970),(456,9150566962936650039386),(458,120410819158130),(459,117112149532786),(461,67078330368087),(464,9187559539074112217202),(465,1080983764852793371),(466,1121515068162900152),(467,15033630753),(468,963886882650996851),(469,981902380672106611),(470,120410684416114),(472,118211661160562),(473,508967238280806448),(475,508967238281003056),(476,136905641074802),(477,508967238012370992),(479,53331682918431),(480,117655731068992),(481,136347428741184),(482,1121528814138654798),(484,131949046652958),(485,1058472919582457970),(488,1080949679992610849),(491,986406529451376754),(492,1116976276444995614),(494,1098993768202395762),(495,15436898419),(496,128650780196928),(497,66526963752992),(498,33249039117628000763641887),(499,531473140380483654),(500,396364601467912214),(502,15100502131),(503,531472590289027094),(508,436897547735531551),(509,7969961829224621981831),(514,4464621025927757422624),(515,67078129016879),(516,8892371095452678480074),(519,136903292002418),(520,4058576456033222516753),(521,553969145600098318),(522,8188248171),(524,304567404733485990960005644319),(528,71032730740470035249758256),(534,8043753311868605218931),(535,9187564043225643262066),(536,75263491412736369298186390),(537,124259244089458),(538,8892389116448459006066),(540,119861130453143),(542,1058473471284658290),(543,833228057832972320),(545,15168348274),(546,124259109585010),(547,66528171901019),(548,1058470171944542347),(549,549489187821797402),(550,9187564045425673175154),(552,126452830773345),(555,1062978720179503218),(559,8634116677871190278351),(564,8523377665534265466995),(566,702645112874147868),(571,37178638210076920007360526),(572,986407080079966322),(573,53332220182560),(574,113259898847265),(575,9187460451637516640371),(576,279805582076014257052965920785),(577,124259243548786),(578,463918595744325646),(579,2434183813904509724143495172907042),(580,981902930294153331),(582,1058472916428152946),(583,9003029041347177382002),(584,299615645720186729164557385760),(585,53332220059680),(587,118761685409906),(588,972895730300936330),(589,136903694655602),(590,62128917176352),(591,124259378307186),(594,8080646800015688802418),(595,7600567500864248733738),(597,1058472920589443186),(598,15705358563),(599,53332421574688),(600,292766414593564689),(601,126458467934310),(602,136355884990579),(603,1080990369439408224),(604,123708950945945),(606,1058466322848489614),(607,569518312461471699435135221875),(608,4390617856507155570705),(609,118210990121095),(611,67626475323424),(612,64878568759355),(613,84122774093910),(616,1085496716705767622),(618,1080917242184941600),(619,508963937866612783),(624,132506923270320),(625,1085496718316085297),(626,1058472920589344882),(628,8670956120073764454535),(629,136904365719666),(634,1099002568590942322),(635,1117025211356913779),(636,1053968764830138415),(637,124256962101362),(638,136904768422002),(641,1121523864255914168),(644,986406527370879090),(645,508942496047554577),(646,8486511147300852449376),(647,1049459124130234482),(648,1044953873154768926),(649,986406526230118514),(650,136903694680178),(651,136901546975346),(653,119854687215726),(654,129208119894130),(656,67077927714903),(657,15168086130),(658,9187559539076864024783),(664,9187455941986816770182),(667,1121528812594897041),(668,8855446079355061403737),(669,131957100494959),(673,136904365744242),(679,69823399115032921807872115),(680,579423646275164606026759143438),(681,8338910223695174844530),(682,131956629979247),(683,292766964282286097),(684,292764765259030545),(685,136353804116083),(686,126458199466099),(687,136354877857907),(689,74962256293718162583183475),(694,302092130150959810438226067482),(696,1121528813870030962),(698,1035941171979771982),(699,1117005965272440910),(700,8597218685024632193230),(701,594281042329920592506843742322),(702,508963937799495697),(704,123153557643360),(706,118211795632242),(708,1085484072322023622),(709,36574396877382818128592928),(710,1117025214511464563),(711,981902925864427635),(712,8255332382),(713,124255217016946),(715,1121525511442636914),(716,69823546729544850863652978),(724,5313157721076420436006),(726,8043744285425212391538),(727,9187496482084272898162),(729,132506252337312),(730,1040449725315309682),(731,1085494518487900370),(732,136904365981810),(734,136904768684146),(740,1121528812863619241),(742,292766415130460189),(744,968390482009923719),(747,14757949264401084923962),(749,614090802635468642497459511328),(751,1058473471284396146),(752,14630740083),(753,1121520566325100658),(754,37178269378793632556113945),(755,8080637785666051260531),(758,1121495274805854322),(760,1794261),(761,98416425255046),(762,8634058124475004092447),(763,544997684231733304),(764,10537099379),(765,986407080079573106),(766,1053962163867500591),(767,62126769537056),(768,1121514518943989895),(769,9150593986729276547159),(770,8486466158039661658246),(771,1121528812796502220),(772,14315123789751604543522),(773,15089887040847405711394),(774,909419),(775,15704481856),(776,8634085150468600701017),(777,14647165183078376472610),(778,123154966519841),(779,128653330440220),(780,1121528814071357554),(781,3186983),(782,67077927714919),(784,3186987),(785,136905305669813),(786,72544182748535942845612046),(787,80273610948675),(788,132505110650929),(789,15034179617),(790,1080992568865407094),(791,131957099806838),(792,1085497268072308902),(793,15052993570294320398402),(794,128657558298720),(795,101709188038688),(796,53332220059677),(799,80273610948638),(800,3285347),(801,1035908187906162790),(802,1085496717980852429),(803,8634085146070487056480),(804,355825057190502431),(805,409872651033993247),(806,549505682375450711),(807,1085497268072366281),(809,8855328947281171587153),(810,35738154827808),(811,126457662529583),(812,1080944184179867760),(813,1116972981198831736),(814,1053922586415644778),(815,136903694106681),(816,126458937688182),(817,132505044361392),(818,70730683825120790760251596),(820,72846451650959024357851345),(822,132506923507916),(823,127008761307271),(828,1117010364996706320),(834,97311141625888),(853,136905574121681),(858,1035945572509343772),(867,8523368657784717525126),(878,15704481893),(880,15704481859),(883,80273610948666),(885,80273610948672),(887,14161633480),(889,927840490828922958),(891,9150548929847785488503),(892,981864992377716826),(894,986403230916870298),(900,114363102224523),(901,126458199466014),(902,986403230782185611),(908,118209111056522),(911,16711950553),(912,1116976274834145337),(914,119860592492571),(915,16712081633),(916,279807698286494396312000520223),(917,8264825958692135903289),(921,1117015867252219962),(928,136354475212833),(950,1117010369157455950),(955,1053965471932342368),(957,64987289796530653948436616),(961,1121528812259319953),(963,8634040080387332194393),(972,119854687174720),(978,1117019166055710784),(985,1117021365884346474),(987,1008919572671488015),(994,684613670324084800),(996,1040449725315334286),(1000,508960089509019718),(1001,131956832059503),(1002,1777873),(1003,113813011112078),(1005,16108011631),(1009,119855022612513),(1011,9150666047626010296409),(1012,94017909022854),(1014,1008859099196284955),(1016,119311441690777),(1018,977334450822586399),(1020,8855473062466563088465),(1021,1080943081916342302),(1022,136354139668508),(1023,1080949679992578107),(1026,977397681265098894),(1027,116562259992721),(1028,954876934080757899),(1029,1058470171206344843),(1030,136903896277207),(1034,14630740075),(1035,126458199482487),(1036,129206509478058),(1037,136354878636151),(1038,8855473096552094556231),(1039,1843405),(1040,481917598943272974),(1043,129206643695786),(1045,1013423728900579470),(1046,118211527385238),(1050,132506923630800),(1052,1121523864993988761),(1056,963850593868234838),(1057,1062978718233239690),(1066,15101206735),(1068,1040449725382910154),(1072,1843400),(1074,1117024664419229808),(1075,986406530122899655),(1077,1117015867252465760),(1079,136353804116026),(1080,136353804115998),(1081,131955220668446),(1082,1085494518286573769),(1084,132505849700559),(1089,129758143275051),(1090,136905372303390),(1093,1121528813467664568),(1095,549502382565416986),(1102,8486479672687237652682),(1103,111610095067270),(1104,936862535235272838),(1105,1040450275608510671),(1107,15705260155),(1109,131957099716638),(1110,126457662529566),(1112,1035913683047817277),(1114,113257147269167),(1116,1117015867454570701),(1118,986406529988247702),(1120,132505111175335),(1124,126454307012635),(1126,16108044399),(1127,1035941169831927838),(1128,549505682912428129),(1129,128657893744736),(1135,101716705247376),(1136,65289669010057027776749704),(1138,9150666051479267909830),(1139,4058765613814977445902),(1150,72543149586752627638919200),(1152,72846488431799445993488416),(1153,517972787932512298),(1154,136355146301483),(1155,132505379938511),(1156,1121523315976560841),(1157,129207784136843),(1158,1058466322848465038),(1159,129207784038539),(1160,132506923581610),(1165,644075223075119146),(1167,1794248),(1169,7489927593560938135594),(1170,36876296263881447094837295),(1171,123159999938588),(1173,1085497268072218825),(1177,1058466323049865370),(1179,131951059542065),(1180,1080943079768596527),(1183,1013428127551529110),(1184,65289853522512868277403784),(1186,1040449725315760270),(1187,15101288648),(1188,114363102093451),(1190,544997684567400496),(1194,9187577558973267247304),(1195,118211594494102),(1196,129207784521866),(1198,123709622509772),(1202,118211594518678),(1203,136904298930380),(1210,123709286916303),(1216,3948013091778883608607),(1219,14630740032),(1222,1058466322915647686),(1225,1085496716772851885),(1227,1080982122229882992),(1229,120410617782426),(1232,4353868498392762802201),(1233,127007620407462),(1236,1121520016703504534),(1237,648553532928286745),(1241,1121528813870252208),(1244,481935193209561117),(1246,1058462474557808840),(1248,62126769504288),(1249,1040449725517127830),(1250,936862535235461264),(1254,129207784661197),(1255,129207784562893),(1261,132506655146153),(1262,114363102445707),(1265,116009685147786),(1269,8486466158589753508040),(1270,118761685926067),(1271,9187564043225576104141),(1275,1058460275534569670),(1278,4169450602749730758703),(1281,118761685926023),(1283,75264155635160452833616006),(1286,968389382498762887),(1287,15033663521),(1289,75264635363109005894017224),(1292,549489187821674527),(1294,1040455773166624934),(1295,8671005660219488985293),(1296,1080977166776803358),(1299,8855121781696299016225),(1300,129208119345182),(1301,129200737411102),(1306,1121523315976634537),(1308,136904701657257),(1311,136905574113449),(1314,1058460275534078091),(1319,75263897389754469116870841),(1320,534855084408654759800486330503),(1323,74961665925842512922607814),(1325,4058644027621698166801),(1327,1121530461929537689),(1330,8707921672962785788108),(1334,123159127375905),(1340,508960090112655377),(1347,614091105900292572029304602831),(1348,136904835915995),(1350,8634058125577939419334),(1351,15436726383),(1357,1085487920612253835),(1360,9187559539076260004040),(1362,1121528813870252237),(1364,4464630029828476887065),(1365,1121528813870317781),(1367,9187564043225576079560),(1374,15101132957),(1375,972895731106570441),(1377,126450683093025),(1379,1121528264047395029),(1380,136905573990551),(1383,1085487371528036553),(1384,123314123386405014953541657),(1385,118211594018951),(1386,1040450275608436886),(1389,1121528813870252205),(1395,1638557),(1396,128658296397888),(1400,1121528814004502732),(1405,1085494518957662409),(1406,132506990485703),(1408,118761685827737),(1409,1044962121573015718),(1414,1085496717980950733),(1418,436884902009831455),(1430,15101272279),(1431,63475173277808086433841299),(1433,1040450275608019079),(1434,1085496717242679497),(1435,123709488234656),(1437,136903762043084),(1443,136903761952921),(1447,16712007861),(1448,1040451924674601159),(1451,136904701575337),(1454,1085496718383653076),(1456,932325396946477102),(1457,986402131404865678),(1458,508963937799643153),(1459,120410953367702),(1460,7933036814230610911367),(1461,968388282986668167),(1463,1058470171944542378),(1464,1085481323207401670),(1468,1040450825364299978),(1471,8855446075510126411918),(1472,1044962121573064870),(1473,128107534688406),(1474,127008760782983),(1475,4169459592354651783182),(1476,71335294236765365886902286),(1478,131955220668463),(1479,1121528813870399654),(1480,1013428677307007133),(1481,75264524642109967430238414),(1484,127008694198471),(1487,1035947225669755014),(1488,129207784546474),(1490,113259361722383),(1492,508960090113040416),(1493,15033565217),(1494,113260167282715),(1495,131951865233435),(1498,113253993013263),(1508,119861130453138),(1509,65289410570967669760229511),(1514,132506923630768),(1517,932325396946477086),(1523,7600707137191037755434),(1528,134156593750204),(1530,132505379938449),(1532,9187460452737296728210),(1539,1121528814205788361),(1540,508942495779250208),(1543,508942495175229454),(1546,1058466322848104590),(1547,8634112134683976319087),(1550,132506923581612),(1551,1116991675178483832),(1554,123705595469969),(1556,124806650757288),(1557,98967590600871),(1564,136903225057464),(1568,1080943078694838302),(1572,127001244287006),(1573,136904432885932),(1575,70730204160229230425260170),(1577,1080917242184990752),(1578,128658296397871),(1580,4058499894839288782865),(1584,481918149437243418),(1585,35667112144807742734065689),(1587,481935193209790495),(1588,15704481907),(1591,1008905284121591904),(1593,534854175943384603354314457224),(1594,1035926881885814886),(1595,8855419025868774957083),(1602,4058639521273291726862),(1611,131951059410991),(1612,128656685785135),(1614,1035911484024561697),(1619,62679277158430),(1621,1040445877024596103),(1622,914292853273387022),(1624,1058466322915647623),(1628,1085497267669303441),(1629,74961887021007882399752251),(1634,1121528813870317752),(1636,1013428677642551441),(1642,3947959048583220944910),(1646,3947895998188370518033),(1652,1121520016233332893),(1653,1121520016166224029),(1654,132506923524272),(1656,132506923434160),(1657,1085494517749383337),(1661,129207784661199),(1665,508942496047685664),(1670,702640713217089569),(1672,1085497268072161425),(1674,136354877857822),(1677,515043810768819082324989821067),(1678,128653062004760),(1681,8255332416),(1682,98967926169768),(1686,8634058124475004043295),(1687,128656685883470),(1688,136355146326136),(1689,15704481822),(1690,113253590360079),(1692,1080992560945946667),(1693,1053968764628787306),(1695,14630739998),(1697,1035947775424913498),(1700,1117019165250478158),(1704,119856968982552),(1706,9150512885652569923662),(1707,132506923581629),(1708,16711876789),(1713,1117012568717582426),(1714,1117024663345487984),(1715,1058470171944542346),(1718,131957099815024),(1720,1058466322848464977),(1721,128658296496230),(1722,596757829619378413292138127536),(1725,136354877857850),(1726,124808999395466),(1727,131956026073200),(1728,1117024656970113136),(1729,1116971880411979792),(1732,1080990362393010288),(1735,1040450275608486038),(1737,119860592861262),(1738,74961665925842512922214550),(1739,8523373161384681005198),(1743,117655731068958),(1746,1080990368768385136),(1750,119856432111632),(1752,131949650665584),(1761,9150666047630171045977),(1762,136347697217651),(1765,128657893843040),(1766,119857236893723),(1769,282282671486287056044932063263),(1770,128657893703713),(1772,4464621008332886638617),(1776,8671005660219421368459),(1780,55616380669045303061651592),(1781,1085496712611577990),(1783,132506923524303),(1784,86321931624585),(1787,508960089508945951),(1790,128656685785152),(1791,123159932780577),(1797,136354877857856),(1803,1062978718233100426),(1805,8855419053355559501905),(1806,67076316872730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f643081c704cd 0x21820e5c3c90245 0x3f40e5422d838e 0x21c31f822d0022) (w 0x187404583f3015a 0x1b5c11686db0a7a 0x18fc0088975041e 0x2b404583f3010e)) (q (w 0x201c08b40fd879e 0x71c4048588822f 0x145412184ea8397 0x1b7a116c1a1095a) (w 0xbc402485bd064e 0x45c3fd822d041e 0xc54159834f1156 0x1b54365830d0626))) (q (q (w 0x1b6c06c80fd074e 0x21c31f83cf0396 0x22c1fb80ad07e6 0x1b540288352822f) (w 0x22c1fb811701fa 0x1dc403834c80a3 0xf3c08b805101fb 0xfcc04383f70c7e)) (q (w 0x196a028c0ad0116 0x48c2d1859f0bda 0x1b1c0bb86430a96 0x1dc5b081730e32) (w 0x21c00880ad06a6 0xd541d9408b87e6 0x1ecc28c834b0a3e 0x95428a8d7b1042)))) (q (q (q (w 0x150460487e90246 0x8b208bc0671272 0xe9c08b874d004a 0x364043801112ea) (w 0x96024834b0b12 0x48c14f865f10c9 0x1f6c0128755144e 0x12464b80d90022)) (q (w 0x13741dd40258b12 0x7d40c08d391702 0xf2c1aa88cd03ee 0x1fa40338025041e) (w 0x12464b83f3010e 0x1bf2012c5890116 0x34ea08bc20f1346 0x168c39d8cfb037a))) (q (q (w 0x48c0c0811707be 0x45e00881f703ea 0x45c3ed803b1199 0x325c012804d085a) (w 0x21c2c4804900f6 0xf3c033808b07e6 0x65c338402586a6 0x4400a83130cf6)) (q (w 0x208439d401585fa 0x121a01dcd3b0b46 0xb6469c83bb0b16 0xec1b782b3120e) (w 0x1be201dc16306aa 0xc5418886e70c96 0x104462c81230076 0x8a417e80110732))))) (q (q (q (q (w 0x1a404481d90ab2 0xee2ab820106aa 0x152c62a83150c85 0xe6401d80148113) (w 0x192c39640158112 0x5437583130e96 0x79a00ac2fd0732 0xee5d5814b1356)) (q (w 0xb4c2a789a30285 0xd4401d80150d8e 0x21c06c80250652 0x124056805107e6) (w 0x941f98087113e 0xd441e78806802b 0x340a00ac01500ee 0xb3c37c403b8512))) (q (q (w 0x12404486e7032e 0xbf400a86c70c86 0xe641f98087004a 0x560288011015a) (w 0x2434012c4f90091 0x37c00e80211036 0x22600a8011015a 0x305a045c0110479)) (q (w 0x5ac008812316de 0x132c32185a702de 0x10e4056808901aa 0x87c6274089802a) (w 0x3561de83ab0562 0xd1c4d183950565 0x136c486805f0652 0x5bc01080d50042)))) (q (q (q (w 0x54056808909b6 0xa5c1a9402193c6 0x24189801f08b6 0x169c11e40899792) (w 0x1af414481f081ab 0x45e30687530e7a 0x50e05680151791 0xd544ba81ad03d1)) (q (w 0x16240248c9713ba 0x206a0e5c31301fa 0xbc4128812309b2 0x27720ecc01113ba) (w 0x7640f4c26d1872 0x162446681cb0476 0x2b40768089072a 0x840a18313002a))) (q (q (w 0x72c1e783a88397 0x9820e5c015015a 0x155409181e90b42 0x1341bb83790bce) (w 0x263467d80770e1a 0xc4c02381cb121a 0x8407680890286 0x5600880ad002a)) (q (w 0x1d641e589050821 0x11c2d0881b0cf2 0x8413685148043 0x48c02483e90806) (w 0x441cc8077009e 0x2d8c0238313056a 0xfba010c44f0626 0xad41cc80210bde)))))) (q (q (q (q (q (w 0x16941f74021808e 0xe6406380470042 0xa406f82b500a2 0x2f2400a83f7015a) (w 0x8600a83f7015a 0x16b2028c6f707dd 0x5d41fb81730756 0x54014802102ee)) (q (w 0x5cc02840df815a 0x1460bb81751082 0x5cc2f6845d0751 0xe64028817702ea) (w 0xa401080df056a 0x31c056801507ee 0x86183874c802b 0x48a014cdcb0245))) (q (q (w 0x31a431640518fb6 0x31e1ab8954815b 0x37e1fa841f1009 0x2da076c015157d) (w 0x13cc41c4143869e 0x5d62fc812282e7 0x5de15884630285 0x329a0dfc645037d)) (q (w 0x72e024860d0a96 0x766189830d17f1 0x1cba0f4c3f1173d 0x1834492420f9042) (w 0x1b8415382a30092 0x363a116c72f0a02 0x2cec11ac8a3002a 0x1c5a124c9ef0487)))) (q (q (q (w 0x19140a242518c92 0xf542c44261866a 0xa94151819684cf 0x2c3419f84f4832f) (w 0x1922167c335086a 0x99a16ac2a30542 0x99e18882350596 0xb2c11a84d10cd9)) (q (w 0xb9616a875a85b3 0x29615282a10149 0x1b32183c5d5032d 0xc1c3664197832e) (w 0x1a52186c72f060f 0x4d433a87610606 0x1d8219fc139027a 0xcd467d434f8fa2))) (q (q (w 0xdde211823486a7 0x38e48f80e30949 0x1cbc35882890ca9 0xea63a2810f005a) (w 0x1d121d5c01701c1 0x1d6a1d9c71701c2 0x4f41d980110832 0x1d843a287170d9a)) (q (w 0x1d921d9c72f08b2 0x5aa1e3c22d06a6 0xc441e5827b0892 0xb7433a416b866a) (w 0x80c107806700d2 0x5ac3b286cd0e2e 0x1dac3a2875b003a 0xecc2d387630b42))))) (q (q (q (q (w 0xd3a034c75d0ece 0x5ae15082a308b2 0x1d9a034c76700d2 0xd541df416b82d6) (w 0x189c1558496841f 0x1b3409e820f1292 0x1d141888933141a 0x1a419084590ec2)) (q (w 0xea216ec16b0eb6 0xc4c1eb87170406 0xb7413580a10c4e 0x1a4190816b0eb6) (w 0x1b32034c7450ece 0xf5c6868949041e 0x71c54d83130476 0x1a422c87610e8a))) (q (q (w 0x1d8c1e5876482d7 0x1c5a107c5490a8a 0x83c16ecc8500ea 0x1b3415182a100aa) (w 0x1d942a282dc80ab 0x1b3402a83d7062e 0x1d6c28482a30542 0x18e4358405582d6)) (q (w 0x125c111810d0806 0x5ae22c87610e8a 0x144c4b284630221 0x154190862701ba) (w 0x1684052405582d6 0x11643b080550eba 0x74424d8c288223 0xf1c44e8cfb1326)))) (q (q (q (w 0x1d943ad83490622 0x1b3402a822d05aa 0x4443b5871700d2 0x1134130820480ab) (w 0x24446928cf080d3 0x44619a89db0a3a 0x15602a830d0ebd 0x5ae15182a10689)) (q (w 0x15415282a70ae5 0x1c5c2a08766840b 0x1dac34a826d198a 0xf9c0528403081a) (w 0x17bc15282a10eba 0x1d8c2a58716814b 0x1542e7872e841f 0x1d8c2d1820f0246))) (q (q (w 0x21643ae420f80aa 0x48c1df85a506aa 0x1d14366813d00aa 0x1d7c188820f0ec2) (w 0x99c05242dd832e 0x1d7c16e85410ece 0x1cbc1078761032e 0x8d2052c6cd05ca)) (q (w 0x148402a419796f2 0x2941168764841f 0x9443ad40a58e2e 0xa8436680a50022) (w 0x1d436640a58546 0x44107416b82d6 0x672107c16b0eb6 0xa7c604835b044e))))))) (q (q (q (q (q (q (w 0x167412f82050ade 0x108c212876b0d2a 0x83c3ae82350806 0xa9c0b5875b0022) (w 0x1d1415482a50dda 0x5ae25d80a500aa 0x5ac3a2833f0d99 0xb044a3416b8e2e)) (q (w 0x296052837d131a 0x1cbc05283070ebd 0x15343b387650eb6 0x1c5c0b585410a8e) (w 0x1542d181fc814b 0x1c5c05287630a96 0x1c5c16a86cc80ab 0x87a02ac0550eb6))) (q (q (w 0xe5c2f140a5831e 0xcd412582c282d7 0x92c222418f843e 0xef20cec21f066a) (w 0x5140c7819d05a6 0x3c10f83351742 0x15c29181e2831f 0x10f40d28335031e)) (q (w 0x38741c84057843e 0x11bc51480a70206 0xb0c0088399048a 0x25642c3821d0636) (w 0x1264156848f02d2 0xcd447284ff00b2 0x87c052843d034a 0x1bbc161405980ae)))) (q (q (q (w 0xcd427681a70496 0x19a4088418f834a 0x87c19a818f00b2 0x8740b44059887a) (w 0x29402b8059088a 0x123a02bc335043e 0x2e6422185d9016e 0x26f202cc057066a)) (q (w 0x119c22b82af0582 0x70202bc05700b2 0x974304861b0c42 0x340c0fb81cf04b2) (w 0x1b9410184a71812 0x18c202ccd350e72 0x33b2052c1f70302 0x1cfc29380a503f6))) (q (q (w 0x348c6e28d3500b2 0x172c2f085eb002e 0x12ec02480110b9e 0x4dc145405998d2) (w 0x4de22c8736814b 0xec420082bf0539 0x19cc09986ca831f 0xca099c14b0d26)) (q (w 0x51456a403381b6 0xcac22b414b8566 0xcd4219814b0a5a 0x100419081428297) (w 0xb445c284ab1b2e 0x67619a800b1666 0x11c119848302d9 0xa2a0d2c5a70b46))))) (q (q (q (q (w 0xf8c3d141a78a72 0x2e0c58141c188b2 0x7de22c87a2839f 0x47c12f82ef0535) (w 0x4d400b8d7f0f86 0x1a8c07887550db6 0x2d9a08fcdb101b2 0x35b408f8d7f132e)) (q (w 0x9c168821e823f 0xcec05b4027833a 0x81616588e4833b 0xfe415a8d711039) (w 0x16146ca420f9342 0x1f9c1078789043f 0x17a46d88017091a 0x4c405880af0152))) (q (q (w 0x1b6c08686bf0f46 0x2a45b340af8d46 0x1694246420f8162 0x83c3c481231b4a) (w 0xaac1fe40af815e 0x1afc09880b10152 0x1e8a098c6db021a 0x2c44ab8131128e)) (q (w 0x1eec69c8c608263 0xbbc39f80ff091a 0x1e22107c049021a 0x4c605485a50262) (w 0x16409881f10245 0xf44177873f01fe 0x124107810d0eaa 0x26a421580ae8263)))) (q (q (q (w 0x2a46d288650bf6 0x6840fb40a98162 0x2c0548123002e 0x2a63ed827b095a) (w 0x1e8a057cdb10245 0x168c05781950236 0x1c1c3aa83d10152 0x1afc39f80ff0f5a)) (q (w 0x2a602a87b5021a 0x2a2057c18f123d 0xd5c6b240a98262 0xeb410e82230666) (w 0x3c445e40b18152 0x2c42d28789076a 0xb32058c0a9001e 0x63e1d68131843a))) (q (q (w 0x1e220fbc45b0f45 0x11643d187c307c6 0x8740548223059a 0x4f40fb420f875a) (w 0x1d5410786db005a 0x2ae055804883ef 0x3052107c38d0091 0x2c64b820f00f6)) (q (w 0x1cfc02480a9001e 0x2c431740ab8156 0xf7a107c1f71b62 0x83c6b3898d16a2) (w 0x3c1d780ab100e 0x24cc31740ab83ee 0x7dc05480ab02aa 0x2c404640a98162)))))) (q (q (q (q (q (w 0x2360fb8db10152 0x2a646680570fb5 0x9ca055c88f0f2d 0x14ea058c4eb09f6) (w 0x2aa0aac7d300ae 0x2342378c770bc2 0x2cb43c440ab8db6 0x38743cb41f78156)) (q (w 0x178436d846f18ee 0x3c41fe8399011a 0x7dc0558789001e 0x1b6c4dc86be8157) (w 0x2ac02b87bb08de 0x7de3bc808d0f2e 0x5546d28d7f0245 0x83e05581f7011a))) (q (q (w 0x83c111c0db0539 0x125a0fbc0ab03ee 0x2ac4328da50846 0x1ed40a881f6841f) (w 0x21541324151841e 0x2340fb815100ae 0xf405340ab8156 0x11144ac81450566)) (q (w 0x1554466822f0586 0x34410e8253001e 0x16d458a82550992 0x6843cb80390ef2) (w 0x2346bf873f0016 0x4f402482710d06 0x1b6c3aa80ab0f46 0x1de46e987ba814f)))) (q (q (q (w 0x2343cb85b50296 0x29a0a8c4bb0db6 0x1cfc02481511aca 0x2ac3d1800b0342) (w 0x133c27e40a781a2 0x7de12983a109d6 0x83e068821d04da 0x1f5417484e51519)) (q (w 0x194a113c43b1172 0x1ec020847b0582 0x89c07b80f902a6 0x35946e180390ef2) (w 0x684024818d02a2 0x874007825308e2 0x1e8c36d8755027a 0x1cfc05d80d10156))) (q (q (w 0x234107800b1afe 0x164c2aa83e48083 0x61c0a98063024e 0x1d5409e808d0f2e) (w 0x2ec05587a30db6 0x83c05382830e7e 0x1e24020808f04aa 0x6840a880488083)) (q (w 0x1e8c005873f0082 0xbbc10780d10156 0x4c2020c20f014e 0xec406d821f0762) (w 0x69c02080ab043a 0x1b6c3aa813d0082 0x18ca020c0ab0f46 0x154568408f80aa))))) (q (q (q (q (w 0x15602a811a814f 0x2f2207bc0a90245 0xdf429240f98286 0x49e3bb85508237) (w 0xc4c22983950811 0x50e2d381228263 0x19fa0a8c0d50ea1 0xa2413881f10286)) (q (w 0x8f435d41538202 0x35439d418d8d6a 0x356023818d02a6 0x54406a81cb0639) (w 0x3560248047005a 0x4454d813108ca 0x452098c31307ae 0x2d8c03b867306da))) (q (q (w 0x4c43aa83130e9a 0x1d6401f8750822b 0x251c09185a10b4e 0xc4c1eb80470022) (w 0x54e0988755038a 0x8ec02e82ed0129 0xb40448297100e 0x54c08a81291756)) (q (w 0xe541eb800f0012 0x346a02ec31308a6 0x18541d38297100e 0x4a4016823b08b6) (w 0x2d8a044c00f0012 0xdb433841158626 0x302423686c282a7 0x16a432a87ff0512)))) (q (q (q (w 0x268c2de8c730302 0x23343ea82f105e6 0x24dc16083cb0696 0x3c027804901aa) (w 0x45403b815f0022 0x4c400a83d708ca 0x114c1ca805d0112 0x2772027c91f0626)) (q (w 0x45403b80d50582 0x13c22d8975128e 0xc4c22983d7072a 0xc4c3eb404f8022) (w 0x13e48f804f009a 0x1cfc35f84b10d05 0x1484023405d8eaa 0x456416834a8113))) (q (q (w 0x452098c55d0245 0x17c400a891f10ce 0xc4c00785e708a6 0x13415e404f809e) (w 0x48a026c313009e 0xe64325404f8abe 0x14a401b80ee822b 0x41426b403786e6)) (q (w 0x4162cf812281df 0x48a0afcb7113d5 0x21bc091418d9036 0x72e32b8122834f) (w 0x1e1a107c3050245 0x1a8a10fc6110606 0x4f409a87a3184a 0x1d5436d83d101ca)))))))) (q (q (q (q (q (q (q (w 0x105c05286da81cb 0x16f40a0813a814b 0x1cb409e86c88277 0x100c26e8510844f) (w 0x2ea417c849104aa 0xb8c04c422d853e 0x195414f8ba90452 0x8ee2ce88d08453)) (q (w 0x8f63b7853f0f2d 0x48a125c25f053d 0x82c67942518aea 0x35c01a81188417) (w 0x32e20e80ca8233 0x9a129c1e70d39 0x173c09142678b1e 0x9ce23987f084e3))) (q (q (w 0xa5e639894107f9 0x37e3e480df0469 0xa6e21480d71795 0x48a14ec3b107b9) (w 0xb1c47042a19af6 0x19403182b3001a 0x18e0948a50801b 0x4a403184a11755)) (q (w 0xa8e25083a680c7 0xa8a031c12900c6 0x48414d42a38252 0x3040064121957a) (w 0xd408c80fb01ea 0xa8c06b81211756 0x283a006c12900c6 0x36094800d0942)))) (q (q (q (w 0x1cda031cac30f3d 0x5dc56940fb844e 0xd404a80790016 0x283c3f880650252) (w 0x3600684251756 0x196095814d0265 0x360068095874e 0xbcc5d58abd0259)) (q (w 0x5340954119801a 0x46401a8121874e 0x2af407c83fa806b 0x2c060897508b6) (w 0x109406b80f5001a 0xa5c01a812900ca 0x4a403280d7084a 0xaca032c0350016))) (q (q (w 0x2c2618a0302ee 0x35c07a80c1100e 0x283c1d380350252 0x2e00680651756) (w 0x62a01ac8a70245 0x1f5400640658fc6 0x334096400b8016 0x122455e400d8256)) (q (w 0x1d4a060cb91016e 0x4bc36440cd82ca 0x4a411c40d78d5a 0x4a406040f5805a) (w 0x4cc09684250136 0x2b9c50740c181ea 0x111a07ac0c105ce 0x1f5458040f98a7e))))) (q (q (q (q (w 0x30606083a701ea 0x2eaa076c0ed127d 0x3d609481330482 0xff200dc0c10035) (w 0x167c0a741198762 0x6c0a7c0630e82 0x5dc212814e82ef 0x3d606080f50242)) (q (w 0x90205cc0b90eb1 0x48604a80c10252 0xe9c0948df1013d 0x46204fcbab141e) (w 0x2dc04f826301a6 0x3241d3842b0016 0x11fc573409f8252 0x27c09480c9141e))) (q (q (w 0x1dec06c84be81a7 0x34c19b82ad007a 0x2eac507800b013e 0x4a406483a70856) (w 0x2e07a80c10136 0x283c05b846915cd 0x2c11a801b0136 0x6e13682928017)) (q (w 0x2c2128273141d 0x35c691400b812a 0x19204ac5f90b9e 0x2e00581210136) (w 0x1a0204fc7b7024d 0xaac11a40c194f2 0x34e634861c8193 0x16f206bc0170a41)))) (q (q (q (w 0x350c09140f59512 0x4862ad81228233 0x1f2093c2870ca9 0xf54217414f866a) (w 0x1e3a0c5c53702ef 0x23432c42278fda 0x58c0b081f8811b 0x58e0818e1c82c3)) (q (w 0x21ac3a183e50f35 0x7e602385a10bde 0x2cba11ccdcb0c8d 0xeb410e80d1021a) (w 0x9064388122821b 0x1e9c3a180550d85 0x16741e187b10e1e 0x17840918103141e))) (q (q (w 0x1af402a87a084e7 0x34b42fa80030f56 0x53c50781610206 0x1ada001c0490976) (w 0x1e3c39a874b00aa 0x1d40b080030f22 0x40c507833b0092 0x53c01a400384e6)) (q (w 0x5ec10641618676 0x13845f88185096a 0x307a0bdc52709ee 0xa3c148865509c6) (w 0x26020bdc17b0506 0x42c3df89050ada 0x5ec139c0490e86 0x16741e1879b0e82)))))) (q (q (q (q (q (w 0x178409185e10006 0xcec05b886e8007 0xa4605b8046851f 0xa4e6e987bf0b42) (w 0xcec25d814f051e 0x58214bc0490006 0x358a14bc2970006 0xa5c0b0819d833a)) (q (w 0x111c3a140038006 0x9a4146827282c3 0xc19d859d0ab6 0x9a60b084c90bc2) (w 0xa3a139c00b0241 0xa4c024428f84d2 0x15c19d84bb051e 0x229c091800304d2))) (q (q (w 0x9a6001826900ae 0x674147c5e1046d 0x229c09182690f36 0x9a43cd828f00ae) (w 0xa3404240038006 0x1af2042c46b0cda 0xc24001419d88de 0x1cc42bb84c88007)) (q (w 0xa3611b874284d3 0x1b0a147c10b00a9 0x1e9c147817b82f6 0x111c3ac87b10e1e) (w 0xdf40f7428f851a 0xc2938269051e 0xc13441ef8bc2 0xa3e1c0845e84d3)))) (q (q (q (w 0x1a12146c5e10519 0xa3c6c142938506 0x16742ad87bf19ba 0xa3426483c30092) (w 0x27120f7c1ef04d2 0x28741658d750122 0x6a2134c37d0592 0x11a42668bd50526)) (q (w 0x1f42018d551602 0x5e40c282208353 0x1d1c039835503e2 0x11a0c2c0490a4e) (w 0x7bc0c2840b0352 0x1df439287310e8e 0x1220c2c0030ee2 0x7bc0c281a99932))) (q (q (w 0x1240428c98830b 0x12ba042c1ef030a 0x28620c2c7370e66 0x11c1cf81850bc2) (w 0x1cf20c2c08505b2 0xa3c45041f18c1a 0x100c165847b06aa 0xa3633788d3046a)) (q (w 0xbf41aa80810695 0x2061cf864b08f6 0x234c30687bf0816 0xd1c0f8828d008e) (w 0x61604281ef030a 0x5e426680911055 0xdf42c6883519e2 0x1a840f9811683e3))))) (q (q (q (q (w 0x1efc023810b1552 0x12430682690e7a 0x6142d981f1068e 0x1612042c1ef010a) (w 0x2da0c2c36f13da 0x1db426441ef810a 0x6a4001873103de 0x30a0a7c085029e)) (q (w 0x440d341ef810a 0x6ee6ab81ba834f 0x149c08883350c9e 0x1240d385470e7a) (w 0x69e0a7808503de 0x6ea0f7c1691439 0x446088833506f2 0x13220ddc3871519))) (q (q (w 0x45e57381f9022e 0x42c13281bb0582 0x4440d380c30092 0x45a0fcc085029e) (w 0xdf41bc80490216 0x4440d380c303f2 0x295a042c085029e 0xab415882fd022a)) (q (w 0x456165866510b2 0x75208bc5a10991 0xb640a7c7950c1a 0x34407941a78f36) (w 0xd4434d82b30122 0x1be412a825f13ee 0x24ac48084cd1956 0x20d46788179148a)))) (q (q (q (w 0x5c4293879b0e96 0x16ca079c79b0f1e 0x1634079817183e2 0x1e6c0d38047029e) (w 0x53e00180850ede 0x4446b184150f29 0x1dbc008814f0186 0x77a042c003010a)) (q (w 0x44623e8a6d03e6 0x44409485b30009 0x1cfa001c0850006 0x216398874301f2) (w 0x3e60248b8d064d 0x135c0fa81d30451 0x1c3c1af820313fa 0x1d401c859d1b02))) (q (q (w 0x53e25d80490a9a 0x53c3bc85770449 0x1e8c2ce806e829f 0x53c0bcc7710f4e) (w 0x69e1af80f8829f 0x53e2f08003029d 0x262042c0030109 0xa1c1428b6505b6)) (q (w 0xd8c52d850b053e 0x14fc3878687040e 0x53415b86c28133 0x14fc091855b0132) (w 0x2662f084bb0f86 0x16740e9c0390091 0x111a04cc5e10132 0x2643bc877d0436))))))) (q (q (q (q (q (q (w 0x2160a78003010a 0x1e6a04cc46f0441 0xc042823d046e 0x86c0b040858bc2) (w 0x53e00187350e7e 0x100c3d38a790d0d 0x251418a8d7c82c3 0x3243d341df8f92)) (q (w 0x326042859d0ab6 0x1f0c0f8c21b0991 0x1fc43f4881883f3 0x202103c23504ce) (w 0x2063d180471b86 0x1a8c040820701bd 0x37e466818704be 0x112c40382fd10b1))) (q (q (w 0xb2c2008399079a 0x1dc04080f1046a 0x77c2b140778216 0x37c46680770102) (w 0x11a03bc5e10992 0x206201840b046a 0x7e403b821b0a35 0x3240a780850006)) (q (w 0x86c064851a80ef 0x1de00180770f2e 0x97c02e84b90d45 0x1763e18187126e) (w 0x32ac4668a450cb1 0x2ac264805d06fe 0x6bc1a3405d9b02 0x8d4165856312ba)))) (q (q (q (w 0x1dc09180c98ab6 0x86c00185e1010a 0x21403b814f00ba 0x8943cb405d8006) (w 0xc03b80c900ba 0x39202ec0850bc2 0x17203bc05d0006 0x1dc10d85e104e6)) (q (w 0x1d2c0e284c880bb 0x71409140778e5a 0xf0c00187550bc2 0x1dc3aa405d80ba) (w 0x2166e9804880ef 0x1a8a064c14b0f76 0xc3e187a3014a 0x29406c80c8814b))) (q (q (w 0x1cfc3bc84bb1aca 0x74c02e80030f2e 0x2960018d7f0ef2 0x15c3dd84bb0109) (w 0x1de439f8797014a 0x1cda042c05d0006 0x2963988743034e 0x3261af82290775)) (q (w 0x1e9c06fc35f077d 0x36412940f18efa 0x30243d0825f0296 0x12ec0d380491ba6) (w 0x29407885a1008e 0x30242d8828a814b 0x3c405287710092 0x1e3c70d80f8814b))))) (q (q (q (q (w 0x29605280f18f36 0x14fc2648df70e6d 0x7c439840f9814a 0xc07880a501f2) (w 0x75a052c08500ba 0xa7c15a872101b2 0x214024820300a6 0x1cf4180800302aa)) (q (w 0x21bc02e80a500ae 0x340c144819c81e3 0x21425d80491ba6 0x3c402e80a500ae) (w 0x1cc404c85fe81e3 0x48c052808501e2 0x15c453800302aa 0x12204cc05d014a))) (q (q (w 0x1dbc39a87950e52 0xc0aa80850132 0x21602e80a500ae 0x239419a809d0229) (w 0x1e8c11a82cb0806 0x1b9a04cc73f1aca 0xd444ee867100f2 0x124193835506da)) (q (w 0x1cdc43782cb0b6a 0xc7a052c5ef0e86 0x6417081b50a3e 0x17fc6048287050a) (w 0x124078c2030976 0x2942f787b10e1e 0xc02e80850132 0x53e102823481f3)))) (q (q (q (w 0xcd407c85a1008e 0x3e6042805d0006 0x80c00cc0191811 0xa1c1428049120a) (w 0x1c3c3d884bb0bfe 0x21404c80a50bde 0x55607c800300ba 0x11c11a87d50229)) (q (w 0x29407c81550b42 0x21402e80030132 0x19c0b280488133 0x1cfc6b287bb0592) (w 0x3022052c0570976 0x8d421280490e42 0x11bc36140f990de 0x79a08ac5ff0512))) (q (q (w 0x8d421280491bb2 0x3e408a85a1008e 0x1740018099014a 0x1e437c4099810a) (w 0xdb44ee83510cf6 0x1e6024832706aa 0x106c4ba892310b1 0x1240de80790f1e)) (q (w 0x239425183350f2a 0x358c11a82cb0b6a 0x26439a879b0f2e 0x4402e80030bde) (w 0x370c1fc4079810a 0x202c4878355128a 0xcd43378659062a 0x1eea04cc7a30082)))))) (q (q (q (q (q (w 0x2660088099082a 0x262052c01105bd 0x4402e800305be 0x132204cc079010a) (w 0x26416f873f0152 0x214008805d0006 0x2943cb409980f2 0xc04c8079010a)) (q (w 0x2ea406c87c480f3 0x11c02b814b0e9a 0x48c6e985a10ea6 0x261c3a584bb0e2a) (w 0x1743a3853f0e5a 0xc03c87550eb2 0xd4404e874c810b 0x1d4c0b280670592))) (q (q (w 0xb2c0a78403066a 0x26638a84bb046a 0x71404c8117008d 0x1d64396874b00ba) (w 0x21400180790eaa 0x2161f1804680f3 0x14fc01ac0570069 0x1cc407d873f10de)) (q (w 0x1e402e800b0006 0x1e8c435806e8133 0x4f4005805714da 0x19e461280b880df) (w 0x2c02385a110d6 0x48c09c813d005a 0x2642ea806f0a76 0x1be03c805d0006)))) (q (q (q (w 0x8f46ff8d630069 0x174005800300de 0x21ac112403580f2 0x2c00180570f46) (w 0x4403c813d00ba 0x10546ea4057806a 0x1e409e800b10d6 0x15e02b80350022)) (q (w 0x168433c81590171 0x15c09c800b008e 0x15c07b8079006a 0xd402e80030022) (w 0x16840018076806b 0x2c02380350eb2 0x4040bd400380f2 0x1540bd40358b3a))) (q (q (w 0x167438787b1006a 0x48c2ce87430f4e 0xd41848730806b 0x1194359405780b2) (w 0x153433b82010962 0x16401a80030092 0x344448f403580ae 0xd600180350a4e)) (q (w 0x1cfc39880df0e6d 0x14fc0644057806a 0x1c3c25d828700b3 0x7843e185ff0f86) (w 0x173c0e9405d8f86 0xd402e859d00ae 0x173c018405d80ae 0x1743bc85770092))))) (q (q (q (q (w 0x173c0bc8057006a 0xa01ac03500ae 0x17601a8057817e 0x1be1018cad0841) (w 0x12429f835f1a6a 0xcd439b805d0e7e 0x168401c4079806a 0x1f0c1af806e8133)) (q (w 0x10cc2cc406f80ea 0xcd44e68145010a 0x1245c6806f0006 0x1be02e8035066a) (w 0xa7a02cc12700b1 0x21ac0a580d90e56 0x12420c82030062 0x1bc02e87a30f4e))) (q (q (w 0x143a02ec03500f2 0x93c2f985df1216 0xcd40a580270466 0x17fc2328220804f) (w 0xc39880570ef2 0xa01ac03500ba 0x68a02bc0351bde 0x8d442c805d8806)) (q (w 0x156c112406f8622 0xc3d387c300de 0x1e602b80350022 0x32c204ec0310e7d) (w 0xc4026808d0346 0x4403780470816 0x15c02480790b3a 0x1240418003006a)))) (q (q (q (w 0x4402b80790b3a 0x65c0424057806a 0x15c1a9406f8622 0x1d1a01ac003006a) (w 0xf0c69180578072 0x2fc03cc0350092 0x8402340838006 0x1d340368003004e)) (q (w 0x8603c80350106 0x843a6806f0eb1 0xa010c0350006 0xd2a010c02108b2) (w 0xa013c2c106f6 0x3201ac0210c56 0x84001803508b6 0x862328002801b))) (q (q (w 0x12457d8c990241 0xc6348347123e 0x8ec39b4035801a 0x40402a406f8e86) (w 0x1c3c3d386c300f3 0x1bc091859d0f62 0x3463480350a76 0x1d0c1f18736806b)) (q (w 0xc232803480df 0x16201ac0030c56 0x5d450740598406 0x48a041c00b0ab6) (w 0x31a401a83c31bfa 0xcc0904035801a 0x31a41a3866f0cb6 0x2a60068003009a))))))))) (q (q (q (q (q (q (q (q (w 0x13450e803302d1 0x75405440338cde 0x1efa054c035001a 0xcc04240b98c1a) (w 0x2a446980b9068e 0xd6001800d006a 0x346ea860d0105 0xc842db4035806a)) (q (w 0xcc6be89c28107 0x303a019c04d0642 0x1e43fe40a980ce 0xc3a1870f0f62) (w 0x11a05cc7410f4e 0xd4001808300de 0x2fe69a804880df 0x1cc439b806f09a9))) (q (q (w 0xc01a808280df 0x32669781228107 0x174c080870300a9 0x12404c86dd0c2e) (w 0x168400680c9001a 0x11c010800d0352 0x8e405c806f0106 0x3404180470b42)) (q (w 0x2ebc02a40218172 0xd7c38387ad0d7e 0x340c3bc4099835a 0x12423280990442) (w 0x326010806f0006 0x1243db81bd170d 0x3243d087a301ef 0x3403780210a76)))) (q (q (q (w 0x21ac2a280288043 0x2c6ea8a6d027a 0x7f2010c00d0042 0xcc02380298b42) (w 0x32639e860d00df 0x1eac23280790d79 0x324014860d0e06 0xc0198047001a)) (q (w 0x8403780028053 0xa446980350172 0x8405c8035001a 0x1be1cd80468053) (w 0x283c011810d04c5 0x13401a8029074e 0x1ba010c0030042 0x151c30787590106))) (q (q (w 0x8438a800d0ea6 0xa603681ac8047 0x8e010874d0046 0x1d64011800b00dd) (w 0x1d4c38a85470c1e 0x1ba011c00d0042 0x1c542a380230066 0x183c3ac8003006a)) (q (w 0x36010800d0ea6 0x32010c0310f85 0x1632001c00308b2 0x92006c00307be) (w 0x3463480030abe 0x8e23288c8801b 0x1f6c2f08003009d 0x1cc2012c00d0006))))) (q (q (q (q (w 0x33ec006873f01be 0x9c4001802507be 0x48a012c0030abe 0xc2af80250b02) (w 0x2b400680030fb6 0x36001855f001a 0x1a7a012c55f0cc1 0x9201ac6bb03e6)) (q (w 0x642012c00d0006 0xa544a683bb03b6 0x13e26f825904ba 0x3600683ed0049) (w 0x1e4a012c0030541 0x94085879b020a 0x4043fe406d8006 0x8e2cf802280df))) (q (q (w 0x48a03cc459124d 0x1b4012806f0046 0x4405b40238006 0x6e4006808500db) (w 0x1bc237873680df 0x122037c0230206 0x3403640838832 0x89c30181a2815b)) (q (w 0x36b40fd8cb919e2 0x12410880750826 0x175413c80110e4a 0x2e64538527008e) (w 0x2e439280830f2d 0x1bc2ea80ad0022 0x374228406f8046 0x2e622c8737015b)))) (q (q (q (w 0x4da064c0ff0a26 0x324023874307c6 0x1bc00680030e86 0x2b605685128193) (w 0x7ec67684650d79 0x9dc08085d30caa 0x1df404187c281bf 0x101435f40f98022)) (q (w 0x2b40238465175a 0x3e403c810101fe 0xc06f80110202 0x3240378023001a) (w 0xc6c1048e168047 0xd840d885651b5a 0x1144263800906aa 0x2645385270022))) (q (q (w 0x137426280b70291 0x2439b846716ba 0x35ec3a1807d0946 0x4439888a70e76) (w 0xa7c02786548013 0x1cfc027c0490406 0x1d0c37287390012 0xc01288150e76)) (q (w 0x241c4a44009801a 0x21c0c280a31bd6 0x1be01b866d092e 0x28e2568433150d) (w 0x19b43d380ed10c1 0x2dc051803700de 0x1d4077406f831a 0x1df43e180210406)))))) (q (q (q (q (q (w 0x1f0c3dc835f0092 0x32ec68140ad8efa 0x80c2408687029a 0x1df43e187b90042) (w 0x8605687a70092 0xdbc3e185d102c1 0x122c0d080a1010e 0x13042378cba8193)) (q (w 0x31206fc04900a2 0x161405a8333065a 0x196c10e83b101b6 0x5345b58a450226) (w 0x37c343830306fe 0x1e6c01080c90f4e 0x55c36140b580de 0x195459b86870512))) (q (q (w 0x2d43df885519ba 0x3243d380490406 0x1bc3e1879b0042 0x240068003031a) (w 0x1ecc6e987928043 0x1be091859f1a92 0x1bc03e80b7041d 0x71c159406f8092)) (q (w 0x125c04381851bd6 0x21e05180370cda 0x1e7c34f83030cfd 0x1bc043818c8147) (w 0x1e7a037c00d0006 0x162c65d835f08de 0x21942cf82031a06 0x2d60918d490092)))) (q (q (q (w 0x24010806f0006 0x1fe40ae8b68818b 0xe64024809306aa 0x219440b84510142) (w 0x92c05140938b3e 0x80c2cf879f01be 0x1e4c04988650092 0x1bc00181230b3e)) (q (w 0x31401180090042 0x1f418c88348043 0x1bc0418d7e80df 0x229c2f4848506aa) (w 0x12cc0088d930572 0x364c036804706ba 0x2401080030022 0x2cd448f4009801a))) (q (q (w 0x1ecc14082328043 0x206c1908021095a 0x8ca036c0490246 0x13419080a102da) (w 0x2b43d3406f84f6 0x1b60368459016a 0x1bc0b78d7d015d 0xc84036804d0142)) (q (w 0xc01281231036 0x8e0048023001a 0xc843a180b916cd 0x33c40ad8518804b) (w 0x18a4262406d8a4e 0x1cf4283850503ea 0xbf41b4835500da 0x17a40248075190a))))) (q (q (q (q (w 0x1cc401280470572 0x175a036c73b0022 0xbfc28281670c82 0xae403680bf190a) (w 0x1cec3988025008e 0x9600884410e86 0x82036c0211a61 0x7ac14540218642)) (q (w 0x1b4010863508a2 0x9d432a406d8642 0xf8c6e5406f8826 0x87c2f28d1d0606) (w 0x1a046988d731a5e 0x1bc0fd820119da 0x1242e980110006 0x7ac228406f808e))) (q (q (w 0x1df422c87b70926 0x124036806f00ea 0x2401180250022 0x247a036c003001a) (w 0x1edc2ed81a10986 0x1164024841908ee 0x122037c011023e 0x24e3e1808388ee)) (q (w 0x24c02484190381 0x1de2037c06f008e 0x1be008806f0106 0x1dd43b986f1009d) (w 0x1bc1ae877d0ef2 0x1b401285d30022 0x2400680230006 0x8e1ba87b88013)))) (q (q (q (w 0x152c04380850f3d 0x6543ed8a8f0092 0xc00680090046 0xc5478008804b) (w 0x21e457e815e809f 0xc440718527123e 0xc004804f070a 0x12da027c00d004a)) (q (w 0x38c023845907c6 0x8c02787d30646 0x3401280030012 0xdd400187a50013) (w 0x8e00480030ea2 0x8c3ac80210109 0x243a6800d0012 0x243a6874718a6))) (q (q (w 0x181414e86ea8043 0xc4402684e907b6 0x2dfa012c007182a 0xce40128907100e) (w 0x3401080070622 0x1e01180030012 0x1e00384590045 0xf82006c38b008d)) (q (w 0x24705800715d2 0x2c0c640078006 0x152401a40098006 0x4d409787d30222) (w 0xbd40ac8c9c8043 0x19400440218042 0xc0318375000e 0x240034023800e))))))) (q (q (q (q (q (q (w 0x36b46128d508013 0x241ba8020804b 0xc0168023004a 0x2600381350272) (w 0x2409e812f00f1 0x206c3cc4009800e 0x1c00580090006 0x8404d80068043)) (q (w 0xc004875106ea 0x6d45f380488007 0x12241c981fb104e 0x1694023883517aa) (w 0x5c091800309ce 0x16545fa40078006 0x139c004c8350d56 0x2a92003c0070006))) (q (q (w 0xc19e8aaf0662 0x26cc46f8cc48043 0x139c0e481ab1726 0x26cc460820c8047) (w 0x84011402595b6 0x860018007068e 0x2b6c1058b4f00c1 0x1074555402389ce)) (q (w 0x139c0118bf50392 0x1c1a380210047 0x14ac61540078006 0x6fc0a28a65146a) (w 0x139c28e83350bbe 0x9402281068043 0xd5c35584e70b7a 0x172402d402589ce)))) (q (q (q (w 0x1c0128002806b 0xc9431b85c2804b 0x26cc10581fb00c2 0xc00384e715b6) (w 0x5dc5fa4045804a 0xc0038025008a 0x9657382ee800f 0x9413e856b1c39)) (q (w 0xc00b83a30e7e 0x29c14540259c36 0xa7c12d82570c16 0x1bcc34b81cd0406) (w 0xd7c1b287730de2 0x116001804909de 0x114012c0250245 0xc2768007002e))) (q (q (w 0x1160018d590036 0x12e30986510095 0xa7c12d8257076e 0x1243db820303ea) (w 0x6c6378253039a 0x1cdc27784dd1ab2 0xd643d1879d0df6 0xc02287710f46)) (q (w 0x35c023401b800e 0x5c00d8088808b 0x12c170401b8006 0xa7c0db825b04ae) (w 0x94c1ac820303ea 0x1bec3ce87710f46 0xaac025c7b70e6e 0x1c25d85ab0092))))) (q (q (q (q (w 0x6e00d80030856 0x6e00d817d008d 0x5c0248c090049 0x1e8a027c00308d2) (w 0x954003804f1382 0x6e001801b0b8e 0x182c047839d1c39 0x96c12b8655050e)) (q (w 0x1bc439286971812 0xdac10187730e62 0x386c012835f06ca 0x1240258003002e) (w 0x109c00384bb0b56 0x114001801b0856 0x1654564401b8006 0xd0c15a842d07fe))) (q (q (w 0x25c3bc402580ea 0xda447e4025804a 0x9542ca842d056a 0x9426e85c70b82) (w 0x14bc17e8b88804b 0x31bc04f83410406 0x943db87710f46 0x965ab8d590092)) (q (w 0x80c0fa852d1105 0x1edc59d809f0682 0x1243fa87710f46 0x6c00b8089004a) (w 0x1cc200dc003000e 0xf9402340258312 0x94025c0b7008b 0x3c43d0404f9c36)))) (q (q (q (w 0x1dc43c787a31ba6 0x12ec39b86fb0f3a 0x16c02781ac80b7 0x1c00d85ab0092) (w 0x34c39d40078006 0x48c6338d3a8037 0x5c128404f802e 0x1f400d804f0006)) (q (w 0x1cea00dc3df0006 0x1cea027c0170c3a 0x2dc02383e50286 0xc003801b002e) (w 0x1e4c0bf80028037 0x46202dc01b000e 0x3aa032c017016e 0x15942b3852909e2))) (q (q (w 0x1c02d806480db 0x12200dc01b0006 0x5c39d85a3013a 0x362437f805880b7) (w 0x16ac02480390b46 0x132202cc05b002e 0x1c02d80590aea 0x1e4a02cc01b0006)) (q (w 0x1c00b80590c3a 0x3bc04e40598006 0x12439f8d350406 0xc00b873b004a) (w 0x16400d80070096 0xc410180ee804b 0x1dbc3cb804900ea 0xc00b87931c36)))))) (q (q (q (q (q (w 0x6e003801b004a 0x168c012c5a70521 0xc00b81230063 0x1e00d80070f3e) (w 0x18200dc33d123d 0x15c41ab81e5147e 0x91c0e7891e8097 0x1c40685c7048a)) (q (w 0xc0038a890006 0x16600180170112 0x78c187814501e9 0x16e19a8a390a86) (w 0x16407a84030925 0xa032c0070006 0x774270406f809e 0x1d66ab8911183a))) (q (q (w 0x1bfc35d88c900a9 0x119430e80558f52 0x1940378003002e 0x119402a406f800e) (w 0x1b425685b880ab 0xd541b08671027e 0x103c24e81ad0e7e 0x5c39d800d0642)) (q (w 0xd5c4068108801b 0xad423c406d8642 0xbf406e853100a6 0xc8422985131336) (w 0x234231860080a7 0x14c0368099021e 0x34111811d093a 0x342d3805480a7)))) (q (q (q (w 0x5c01c8053008e 0x1bc03280030092 0x2034074400d800e 0xc029c32106ae) (w 0x1e60a1804680ab 0x1bc006877500aa 0xc003801700ca 0x5c02c850c801b)) (q (w 0x1e8202ac00d0006 0x12c3d1805b01ee 0x1e402980598e6e 0x3402a80590f3e) (w 0x1e0038003002e 0x139c00483470045 0x3623488608013 0x2ca011c16f03dd))) (q (q (w 0x297a029c235083a 0xb3c03440558772 0x1660248c990042 0x85a02dc47f00a5) (w 0x22ac0248c41174a 0x1a6005804680cb 0x1d32037c4ed0749 0xcc450f40298052)) (q (w 0x11fc59d8aa080f3 0x20e0ab81fe80fb 0xb4042c12919d5 0xcec4e783c4810f) (w 0x15457885c6811b 0xdc1e2408f968e 0x2d1c03785c6806f 0x5ac11782b280df))))) (q (q (q (q (w 0xca4121400f801e 0x1b405b40938596 0x25e23f886080db 0x1b5a04cc03f10c1) (w 0xc0248d150116 0x37bc25780f28117 0x20416c804700ea 0x28ac07086db0daa)) (q (w 0x1b2c02480111452 0x1d6001808b0dbe 0xc04581711451 0x28ac07086db0103) (w 0x12436f86cb0022 0x8a03ac0750006 0xd543fd8cab13ba 0x8e16586db064e))) (q (q (w 0x2714450805f0af5 0xb244ae8bdb06e2 0x8d413580230daa 0x48c2ce88710596) (w 0x1b642a380110dbe 0x1b642a381fc8047 0x17e001804900ea 0x167443880330185)) (q (w 0x1d401186df00be 0x124001808b0d96 0x2c43882248047 0xce00180110046) (w 0xcc36d80050045 0xcc36d80810006 0x101c36c40058006 0x2c4388049000a)))) (q (q (q (w 0x1600180110046 0x273c03e855d00a1 0xf7c67d8005002e 0x8e3ed81fc8023) (w 0x2cec23a8597071d 0x8c438488428067 0x206418583310a5a 0x38c019c0cb0066)) (q (w 0x188c05285a7008e 0x1cec39f872d000a 0x1cfc1d5800480a3 0x14202fc0490e5a) (w 0x312c06740518022 0xc44071814700f2 0x1203ac00519f6 0xf943cf40338066))) (q (q (w 0x11c3858d430b4e 0x188c01180750066 0x14400887db000a 0x12f4013807a8023) (w 0x8e0268311123e 0xc2c40c8a070fd1 0x9e011824300b6 0xeaa019c5a500bd)) (q (w 0x7401380470b4a 0x1ba028c049000a 0xb143cb405b84da 0x1dc01980510db6) (w 0x8c01380470b4a 0x44002801d002e 0x90c0b685528047 0x3c0f1830b062a)))))))) (q (q (q (q (q (q (w 0xd4c51c89090a86 0x740088023066a 0x25c098400f800a 0x1f6c002800f002e) (w 0x1d42008c3df19f6 0x8e3ed800502fe 0x38438581631a85 0x5bc1cc81510156)) (q (w 0x2c44ee82cd008e 0x11bc11f8247127e 0x1454063814105d6 0xbdc40f89670b7a) (w 0x1241ab80750236 0x14007801d002e 0x3c00280990022 0x201c4fb82b2801f))) (q (q (w 0x2ec218803d05ae 0x378413180d11bd2 0x283c0058129003a 0x461d3826d1756) (w 0xe9c002847300b5 0x3c0028011141e 0x3e002800f010e 0x9e39d85a301c1)) (q (w 0x1400788cd0575 0xf646681fc8067 0x1400b80270e7d 0xa1c00c40278092) (w 0x1bfc3d48655050a 0x34ec2d18203037a 0x3c46680331b12 0x6601180270092)))) (q (q (q (w 0x190a011c49f158d 0x74026827b034a 0x6400784ad000a 0x13ac10985fc804f) (w 0x3c00c84ad0092 0x3c01e8027000a 0x11ec07e815280a3 0x4ec20181e903b2)) (q (w 0x12b42dc8023002a 0x11c13586e70e7e 0x1400e873b0b4e 0x1e8202dc03d0e6e) (w 0x246c1a6405f8182 0x6f4024847b06aa 0x3f40f6804900be 0x4ec20181e903b2))) (q (q (w 0x16bc00a821d02da 0x742dc84eb0046 0x16c25688cd000a 0x3c00c803d004e) (w 0x9e02480510406 0x4ec0f481d901f9 0x742dc8023002a 0x104341865900bf)) (q (w 0x9c3dd8da519ba 0x12401e805100b6 0x3c2568005003a 0x1fec23d40278032) (w 0x16bc09d805f0806 0x5410e816d009a 0x1b542dc84eb0046 0x742568019004e))))) (q (q (q (q (w 0x239a011c00f000a 0x24c50e80670302 0x1402483470782 0x1baa013c7530e5a) (w 0x14600e804d031e 0x59403380930089 0xcc01380510e96 0x1439687530e9a)) (q (w 0x12ec024800f119a 0x19c31240278046 0x11c50e80530302 0x141a385a51212) (w 0x9c01e8049119a 0x1452019c00f0046 0x9c00286370556 0x9c10187370066))) (q (q (w 0x5b4197403d8092 0x74026818f02de 0x1744ee404d86ae 0x11602282cb046a) (w 0x743d087950cba 0x134011800f119a 0x24a028c0050066 0x13341a540539236)) (q (w 0x13f4067832b0faa 0x16e4166823f0a2a 0x1440de80531792 0x9c101800f119a) (w 0x134011803d0092 0x7da01ec0050066 0xb3400a8051887e 0x14024803d043a)))) (q (q (q (w 0x1962013c033004e 0x1343cb8041008a 0x1cfc4668005003a 0xcc01387a3001e) (w 0x2a404940278046 0x1f540dd40339b3e 0x8fc28a84fd099a 0xf602685b9059a)) (q (w 0x545e4821d00a1 0xcc029804d007a 0x1b6410181bd0246 0x9c36486cb0db6) (w 0x233400280170046 0x222011c049001e 0x1400b801906ee 0x66011800f119a))) (q (q (w 0x123c00a893f1425 0xd5c23384ad0b72 0x64026885504ca 0x56011800f000a) (w 0x233400cc52100d1 0x540028017001e 0x8e1368516801f 0x3c0028015074e)) (q (w 0x7c0428015003e 0x234007c015000a 0x13a00ac00507be 0x14024801518aa) (w 0x5462a82ba803f 0x2013c0050092 0xcec002800f0556 0x22c410c80bc8067)))))) (q (q (q (q (w 0x16ec3218c750506 0xbc29b86550b7e 0x19fc0fd85610f06 0x337433183730a66) (w 0x15743a88607083a 0x7c01385a31a76 0x12400e833b0002 0x5600a8005001e)) (q (w 0x2e3c26982450a05 0x139c6f78461068e 0x7c5678106803f 0x7e273833b0002) (w 0x560078005002a 0x14007833b006d 0x7a448381ba804f 0x9c25685b9093e))) (q (q (w 0x7419d8001009a 0x54013c00f000a 0x106130844c806f 0x13f456783cd149d) (w 0x139c19d8001007a 0xdc020804b0492 0x56002800f002a 0x5600a80330da9)) (q (w 0xae00f833b0055 0x2e7c19480911141 0x16cc04b836712ce 0x741be833b0002) (w 0x1400780150056 0x60078005003e 0x41c01a401f804e 0x400f84e7007e)))) (q (q (w 0x3c00a837d000a 0xbf460389ea8003 0x5612689030a3e 0xbc29b801304c5) (w 0x5404780550c32 0x18c0088dd5037a 0xe9c136800b003a 0x465d587830702)) (q (w 0x139c0c981071989 0xe9c07d826d0022 0x140078049002e 0x1400080870002) (w 0x2c0570003 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,207),(1,2031647),(2,67078128664623),(3,8265069147022619312159),(4,9187564043224971616371),(5,1761313),(6,8523409191831235911795),(11,2039931),(12,67077927714849),(13,1121523315976659159),(16,75264524660127114785833074),(17,136899735003250),(18,981897976451317863),(20,1080987069696180256),(22,1277985),(24,119860592828519),(28,67078128787503),(29,4169256927072885145629),(33,75264118746180301880623254),(35,1753174),(36,46),(37,1121528813870342258),(44,9187564043224971362415),(48,9187564043223227007144),(49,126458870415393),(50,1080992567254974494),(52,704545),(54,1121528812796493938),(56,1085494515131949201),(57,8265069134928998416416),(63,136905372663886),(65,136904298438801),(74,8255332385),(91,119861197521010),(102,4746366128414413941763607793754126),(106,8486466129998222671986),(114,16107044897),(115,508950193299922958),(145,8188248174),(146,1179681),(149,10470228001),(150,10470162465),(153,10201727009),(166,123709487816849),(185,9187564034427402395801),(193,614090803521236618308200292385),(197,9187564043222757023858),(204,9187564045975429062872),(205,770176012641493006),(207,569518312498392242719450267763),(217,65890515934622652018720782),(225,1116976274834137118),(229,1035941172181123119),(232,136905372663977),(245,8080281956762583310425),(255,1121520013012082833),(266,1121523315909525618),(277,1121528813467205789),(278,2292184661340684502093176129191966),(288,1117010363520237598),(311,5050914270538170206223134920802448),(332,35738154893360),(335,35737886392352),(349,16711073902),(379,136905574064281),(381,549504031027224607),(385,15100747921),(419,15705333875),(449,1121528813870391501),(452,132505178316830),(453,67077122220111),(467,15033630753),(480,117655731068992),(492,1116976276444995614),(534,8043753311868605218931),(552,126452830773345),(649,986406526230118514),(686,126458199466099),(696,1121528813870030962),(700,8597218685024632193230),(702,508963937799495697),(712,8255332382),(742,292766415130460189),(763,544997684231733304),(796,53332220059677),(806,549505682375450711),(811,126457662529583),(858,1035945572509343772),(901,126458199466014),(911,16711950553),(915,16712081633),(1001,131956832059503),(1043,129206643695786),(1050,132506923630800),(1080,136353804115998),(1081,131955220668446),(1082,1085494518286573769),(1090,136905372303390),(1093,1121528813467664568),(1110,126457662529566),(1114,113257147269167),(1127,1035941169831927838),(1203,136904298930380),(1287,15033663521),(1296,1080977166776803358),(1300,129208119345182),(1334,123159127375905),(1367,9187564043225576079560),(1379,1121528264047395029),(1389,1121528813870252205),(1447,16712007861),(1478,131955220668463),(1490,113259361722383),(1493,15033565217),(1498,113253993013263),(1514,132506923630768),(1540,508942495779250208),(1572,127001244287006),(1585,35667112144807742734065689),(1612,128656685785135),(1636,1013428677642551441),(1642,3947959048583220944910),(1652,1121520016233332893),(1674,136354877857822),(1689,15704481822),(1695,14630739998),(1732,1080990362393010288),(1746,1080990368768385136),(1766,119857236893723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8b2007c0010051 0x1b54367835f0406 0x2e3400780070db6 0x1d1a007c0010092) (w 0x17da008c0010366 0x4e36f81c307b2 0x19cc3a9806b0021 0x4600086cb0e8e)) (q (w 0x345200ac459001d 0xec35a401d8006 0x70c181866a803f 0x1b6c26f8c090afa) (w 0x1b7c36b86cb0d9e 0x12400780010006 0x9e00087d30576 0x5400080310ea1))) (q (q (w 0xbac0cf4029804e 0x2b1c2e3842d0af2 0x80c211829f04aa 0x1240008d890aba) (w 0x9439d402b801e 0x9601380150002 0x2dc041801f1b49 0x94024800f0002)) (q (w 0x9c00e80290056 0xac05b401f802a 0x54013801d0052 0x11bc06a40258002) (w 0x3c015801f004a 0x9c00e85e9002a 0x28a469940158052 0x96091801f8b22)))) (q (q (q (w 0x40248b8d0006 0x1245c682bb002a 0xa2414c40278002 0xc0c0a681c30d52) (w 0xa45d28cd48053 0x1b3c2ce82031892 0x21c436d86c90d96 0x5400780010dbe)) (q (w 0xa60248003004e 0x19aa006c4590019 0x108c006402b81ce 0x9c00a85a5008e) (w 0xa410a800f0052 0x1d2a006c00f002a 0x1cb43658bb5019a 0x1c7c00640158002))) (q (q (w 0x122006c00f0052 0x3436a8a210306 0x3e00180010d96 0x3403483030025) (w 0x3c00186d70d96 0x1b3c5d2802a801f 0x1a44678049001e 0x3e0018001001a)) (q (w 0x21cc51480950245 0x1932009c00d0002 0xc43986df1a66 0x4c00680690002) (w 0x3400588710daa 0x902009c00f0006 0x3451480950016 0x3c000800310e6))))) (q (q (q (q (w 0x34237812a801f 0x192009c0130606 0xc0008013001e 0x3c00186da801f) (w 0xbdc1ed8cc8801f 0x4e0ff812b086e 0x33a421b826d04dd 0x45d5812d0266)) (q (w 0x9e006800f0252 0x5c536853f0031 0x34000800f01ca 0x3c1d38a0f0046) (w 0x4a40138013001a 0x62006c00d001e 0x119405b400f802e 0x48c2328d3e8027))) (q (q (w 0xc00088ad003a 0x1b7c2ce80128033 0x1242a6812310e2 0x6400f80010d9e) (w 0x70c2e640138006 0xc01c86ce8033 0x7ac31c40238002 0x34fc22c86d508a2)) (q (w 0x4c35486df0b22 0x7409180030d96 0xc36780490a9a 0x144c6e6401d8002) (w 0x3640de827f01fe 0x8c2ce88711892 0x1b2c35482890dbe 0x64001801f0d92)))) (q (q (q (w 0x4c3548049003a 0x4e00186cb0d92 0x153400588710049 0x4c00080030d9e) (w 0x1a001c01d0092 0x5cc02140078002 0x5c17d400b8856 0x11c06c800a8027)) (q (w 0x1d4413680130b4e 0x195c00680070e8e 0x9b4445400b8002 0xc024800b086e) (w 0x40e5400b801a 0x662d1806c8027 0x1d4400b800d0026 0x40248657000e))) (q (q (w 0x169c63140138006 0x1a4c3a88013008e 0x2c00387470e9a 0x1c9c00080490cae) (w 0xaea005c003001a 0x2c0018001115a 0x2c36b80010032 0xaea009c00d0006)) (q (w 0x445680030e16 0x21d2005c00b0026 0x66c4134013884e 0x2f540fd8013155e) (w 0x445a84e7106a 0x6c0084013801a 0x141e08013068e 0x5c004867306c2)))))) (q (q (q (w 0x2ed43a68747001a 0x2c0248001116a 0x100c03940058006 0x153441a807f06aa) (w 0x3427380071932 0xc00580010092 0x8400a4005800a 0x12c25d800d0002)) (q (w 0x140248059000e 0x2c001800d0002 0x66429a8060800b 0x2d3c1c1896703a2) (w 0x34005800309ce 0xe2456d4005800a 0xc005800d110a 0x3c0014005800a))) (q (q (w 0x40248657000a 0xc0008008800f 0x182003c00d000e 0x262b8818b00e2) (w 0xe9c004838b00c5 0x1c016822b14da 0x140948069024a 0x340008003002e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h91 h95 h97 h110 h114 h126 h143
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1190,(R (R Z2222 u111 111) u123 123),(R u63 Z3274 63)⟩,⟨(R (R Z351 u79 79) u87 87),(R (R Z1473 u31 31) u157 157),(R u63 Z2396 63),Z3913⟩,⟨Z621,Z1866,Z2700,Z4006⟩,⟨Z917,Z2047,(R (R Z2961 u123 123) u125 125),Z4115⟩⟩,⟨⟨(R u65 Z125 65),Z1288,Z2254,Z3517⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u111 111) u128 128),Z3935⟩,⟨(R u110 Z715 110),(R u34 Z1906 34),Z2757,(R Z4026 u87 87)⟩,⟨(R u82 Z997 82),Z2077,(R u63 Z3024 63),Z4136⟩⟩,⟨⟨(R Z190 u66 66),(R u91 Z1369 91),Z2276,Z3765⟩,⟨Z498,Z1778,Z2603,Z3958⟩,⟨Z789,(R Z1982 u167 167),(R u63 Z2815 63),(R Z4062 u93 93)⟩,⟨Z1048,(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128),Z4162⟩⟩,⟨⟨Z277,Z1414,(R u126 (R u110 Z2363 110) 126),Z3866⟩,⟨Z565,(R u34 Z1811 34),Z2670,(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,(R (R Z2906 u119 119) u128 128),Z4085⟩,⟨(R u82 Z1108 82),Z2170,(R u63 Z3232 63),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1224,Z2228,Z3327⟩,⟨(R Z377 u136 136),Z1503,(R u63 Z2402 63),Z3918⟩,⟨Z628,Z1880,(R Z2721 u181 181),Z4010⟩,⟨(R Z941 u27 27),Z2054,(R Z2991 u62 62),Z4120⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),Z2258,Z3632⟩,⟨(R u65 Z443 65),(R u34 Z1714 34),Z2513,(R Z3940 u79 79)⟩,⟨Z777,(R u98 Z1932 98),Z2782,(R Z4031 u87 87)⟩,⟨(R u82 Z1008 82),Z2093,(R Z3042 u27 27),Z4141⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1375 91),(R (R Z2300 u46 46) u173 173),Z3794⟩,⟨Z519,Z1782,(R Z2619 u179 179),(R (R Z3965 u79 79) u93 93)⟩,⟨Z793,Z1991,(R u63 Z2823 63),(R Z4068 u96 96)⟩,⟨(R Z1074 u93 93),(R u34 Z2126 34),(R Z3123 u128 128),(R Z1074 u93 93)⟩⟩,⟨⟨Z308,(R u91 Z1428 91),(R u110 Z2368 110),Z3896⟩,⟨Z597,(R u98 Z1827 98),Z2679,(R Z3987 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2027,Z2912,Z4097⟩,⟨(R u82 Z1119 82),(R Z2192 u171 171),(R u63 Z3237 63),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1233 u87 87) u96 96),Z2235,Z3488⟩,⟨Z387,(R u126 Z1546 126),(R (R Z2457 u46 46) u176 176),(R Z3924 u93 93)⟩,⟨(R (R Z665 u79 79) u93 93),Z1892,Z2736,Z4014⟩,⟨(R Z966 u87 87),Z2058,(R u126 Z2997 126),Z4125⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1323 82),Z2265,Z3639⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z2539 u97 97) u114 114),Z3947⟩,⟨Z781,(R u110 (R u98 Z1942 98) 110),Z2789,(R Z4053 u93 93)⟩,⟨(R u82 Z1012 82),Z2100,Z3081,Z4149⟩⟩,⟨⟨(R u65 Z233 65),(R u95 (R u91 Z1384 91) 95),(R u110 Z2311 110),Z3813⟩,⟨(R u91 Z541 91),Z1792,Z2630,(R Z3970 u79 79)⟩,⟨Z797,(R (R Z2009 u111 111) u119 119),Z2876,(R Z4073 u96 96)⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),(R u63 Z3138 63),(R u18 Z1082 18)⟩⟩,⟨⟨Z317,Z1440,(R u126 (R u110 Z2374 110) 126),(R Z3902 u93 93)⟩,⟨Z608,(R u98 Z1837 98),Z2690,Z3993⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,(R Z2934 u185 185),Z4105⟩,⟨Z1133,Z2198,(R u63 Z3242 63),Z1133⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1264 91),Z2247,Z3496⟩,⟨Z403,(R (R Z1628 u31 31) u160 160),(R (R Z2461 u46 46) u176 176),Z3929⟩,⟨(R (R Z694 u46 46) u142 142),(R Z1899 u97 97),(R (R Z2750 u119 119) u125 125),(R Z4022 u87 87)⟩,⟨(R u18 Z974 18),Z2064,Z3007,Z4130⟩⟩,⟨⟨Z176,(R u82 Z1332 82),Z2269,Z3691⟩,⟨Z463,Z1763,(R u34 (R u18 Z2561 18) 34),Z3952⟩,⟨Z785,(R u98 Z1950 98),(R u126 Z2799 126),(R Z4057 u93 93)⟩,⟨Z1027,Z2109,(R Z3096 u188 188),Z4156⟩⟩,⟨⟨Z244,Z1407,(R u126 (R u110 Z2358 110) 126),Z3850⟩,⟨(R u91 Z548 91),Z1799,(R (R Z2645 u119 119) u123 123),(R Z3976 u79 79)⟩,⟨Z821,Z2014,(R Z2884 u184 184),(R Z4077 u96 96)⟩,⟨(R u18 Z1093 18),(R u98 Z2158 98),(R u126 (R u110 Z3220 110) 126),(R u18 Z1093 18)⟩⟩,⟨⟨Z333,Z1467,(R u63 Z2388 63),Z3907⟩,⟨Z615,(R u98 Z1841 98),(R Z2695 u114 114),Z3998⟩,⟨(R u82 Z906 82),Z2043,Z2948,Z4110⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2217 u111 111) u123 123),(R u63 Z3270 63),(R (R Z1155 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1191,Z2223,Z3317⟩,⟨(R (R Z352 u79 79) u87 87),Z1500,(R u63 Z2398 63),Z3914⟩,⟨Z622,Z1867,Z2710,Z4007⟩,⟨Z924,Z2051,(R Z2963 u125 125),Z4116⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1290 18),Z2255,Z3553⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2488,Z3936⟩,⟨(R u110 Z716 110),(R u34 Z1911 34),(R Z2778 u62 62),(R Z4028 u87 87)⟩,⟨(R u82 Z998 82),Z2083,(R u63 Z3029 63),Z4137⟩⟩,⟨⟨(R Z191 u66 66),(R u91 Z1370 91),Z2294,Z3771⟩,⟨(R Z510 u66 66),Z1779,Z2614,Z3959⟩,⟨Z790,(R Z1983 u167 167),(R u63 Z2817 63),(R Z4063 u93 93)⟩,⟨Z1059,(R Z2116 u97 97),(R (R Z3119 u123 123) u128 128),Z4163⟩⟩,⟨⟨Z287,(R Z1418 u27 27),(R u110 Z2364 110),Z3868⟩,⟨Z585,(R u34 Z1813 34),Z2671,(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,(R (R Z2907 u119 119) u128 128),Z4091⟩,⟨(R u82 Z1109 82),Z2172,(R u63 Z3233 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1227,Z2229,Z3328⟩,⟨(R Z378 u136 136),Z1512,Z2435,(R Z3919 u79 79)⟩,⟨Z634,Z1881,(R Z2722 u181 181),Z4011⟩,⟨(R u91 Z951 91),Z2055,(R u126 Z2992 126),Z4121⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1302 18),Z2259,Z3633⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),Z2525,(R Z3943 u87 87)⟩,⟨Z778,(R u110 (R u98 Z1936 98) 110),Z2783,(R Z4032 u87 87)⟩,⟨(R u82 Z1009 82),Z2094,Z3071,Z4143⟩⟩,⟨⟨(R u65 Z226 65),(R u95 (R u91 Z1378 91) 95),(R Z2302 u173 173),Z3799⟩,⟨Z521,Z1789,(R Z2620 u179 179),(R (R Z3966 u79 79) u96 96)⟩,⟨Z794,(R (R Z2005 u111 111) u119 119),(R u63 Z2824 63),(R Z4069 u96 96)⟩,⟨(R (R Z1075 u87 87) u93 93),(R u34 Z2132 34),(R u63 Z3135 63),(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨Z309,(R u91 Z1429 91),(R u126 (R u110 Z2369 110) 126),(R Z3897 u79 79)⟩,⟨Z598,(R u98 Z1828 98),Z2680,(R Z3988 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z2928,Z4099⟩,⟨(R u82 Z1120 82),(R Z2193 u171 171),(R u63 Z3238 63),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,Z2236,Z3489⟩,⟨Z400,(R (R Z1547 u93 93) u96 96),(R (R Z2458 u46 46) u176 176),(R Z3925 u96 96)⟩,⟨(R (R Z667 u79 79) u93 93),Z1893,Z2745,(R (R Z4018 u87 87) u93 93)⟩,⟨Z970,Z2059,(R u126 Z2998 126),Z4127⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1325 82),Z2266,Z3641⟩,⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨Z782,(R u98 Z1943 98),(R u126 Z2793 126),(R Z4054 u93 93)⟩,⟨Z1021,Z2102,Z3091,Z4153⟩⟩,⟨⟨(R u65 Z237 65),(R (R u91 Z1391 91) u123 123),(R (R Z2328 u111 111) u125 125),Z3817⟩,⟨Z542,(R Z1794 u97 97),(R (R Z2641 u119 119) u123 123),(R Z3971 u79 79)⟩,⟨Z814,(R (R Z2010 u111 111) u119 119),(R Z2880 u184 184),(R Z4074 u96 96)⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),(R u63 Z3139 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z318,(R Z1446 u96 96),(R u126 (R u110 Z2375 110) 126),(R Z3903 u96 96)⟩,⟨Z612,(R u98 Z1838 98),Z2691,Z3994⟩,⟨(R u82 Z901 82),Z2040,(R Z2938 u185 185),Z4106⟩,⟨(R (R Z1151 u31 31) u151 151),Z2200,(R u63 Z3244 63),(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u91 Z1265 91),Z2250,Z3498⟩,⟨Z404,(R (R Z1629 u31 31) u160 160),(R u110 Z2472 110),Z3930⟩,⟨(R (R Z695 u46 46) u142 142),(R Z1900 u97 97),(R Z2751 u125 125),(R Z4023 u87 87)⟩,⟨(R u18 Z981 18),Z2065,(R Z3015 u114 114),Z4131⟩⟩,⟨⟨Z184,(R u82 Z1334 82),Z2270,Z3697⟩,⟨Z486,Z1764,Z2594,Z3955⟩,⟨Z786,Z1958,(R u63 Z2808 63),(R Z4059 u93 93)⟩,⟨Z1032,(R Z2111 u97 97),Z3111,Z4158⟩⟩,⟨⟨(R Z272 u2 2),Z1411,(R u110 Z2359 110),Z3854⟩,⟨(R u91 Z554 91),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),(R Z3977 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),Z2016,Z2897,Z4079⟩,⟨(R u18 Z1094 18),(R u110 (R u98 Z2160 98) 110),(R u126 (R u110 Z3222 110) 126),(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1469 u31 31) u157 157),(R u63 Z2390 63),Z3908⟩,⟨Z616,Z1850,(R Z2696 u114 114),Z3999⟩,⟨(R u82 Z907 82),Z2044,Z2958,Z4111⟩,⟨Z1182,(R Z2218 u111 111),(R u63 Z3271 63),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1192,Z2224,Z3318⟩,⟨Z353,Z1501,(R u63 Z2399 63),Z3915⟩,⟨Z624,Z1875,Z2717,Z4008⟩,⟨Z936,Z2052,(R (R Z2964 u123 123) u125 125),Z4118⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1293 18),Z2256,Z3582⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),Z2499,Z3937⟩,⟨(R u110 Z717 110),(R u34 Z1917 34),(R Z2779 u62 62),(R Z4029 u87 87)⟩,⟨(R u82 Z1000 82),Z2088,(R u63 Z3030 63),Z4138⟩⟩,⟨⟨Z194,(R u95 (R u91 Z1372 91) 95),(R (R Z2297 u46 46) u173 173),Z3774⟩,⟨(R Z511 u66 66),Z1780,(R Z2615 u179 179),(R Z3962 u79 79)⟩,⟨Z791,(R Z1984 u167 167),(R u63 Z2820 63),(R Z4065 u96 96)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2117,(R (R Z3120 u123 123) u128 128),Z4165⟩⟩,⟨⟨Z288,(R u91 Z1423 91),(R u126 (R u110 Z2365 110) 126),Z3870⟩,⟨(R Z587 u140 140),(R u34 Z1814 34),Z2673,(R Z3985 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,(R (R Z2909 u119 119) u128 128),Z4093⟩,⟨(R u82 Z1113 82),Z2173,(R u63 Z3234 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1229 u87 87) u96 96),Z2230,Z3357⟩,⟨Z382,Z1514,Z2453,Z3921⟩,⟨Z651,Z1882,(R Z2726 u181 181),Z4012⟩,⟨(R u91 Z952 91),Z2056,Z2994,Z4122⟩⟩,⟨⟨Z139,(R u82 Z1316 82),Z2261,Z3635⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R (R Z2537 u97 97) u114 114),(R Z3945 u93 93)⟩,⟨Z779,(R u98 Z1937 98),(R u126 Z2787 126),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 Z1010 82),Z2096,Z3079,Z4145⟩⟩,⟨⟨(R u65 Z231 65),(R u95 (R u91 Z1379 91) 95),(R u110 Z2307 110),Z3800⟩,⟨Z525,Z1790,Z2623,(R Z3967 u79 79)⟩,⟨Z795,(R Z2006 u111 111),(R u63 Z2826 63),(R Z4070 u96 96)⟩,⟨Z1076,(R u98 Z2145 98),(R u63 Z3136 63),Z1076⟩⟩,⟨⟨Z310,(R u91 Z1430 91),(R u110 Z2370 110),Z3899⟩,⟨Z600,(R u98 Z1829 98),Z2681,Z3989⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z2932,Z4103⟩,⟨(R u82 Z1121 82),(R Z2195 u171 171),(R u63 Z3239 63),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1254,Z2241,Z3491⟩,⟨Z401,Z1617,(R (R Z2459 u46 46) u176 176),Z3926⟩,⟨(R (R Z668 u79 79) u93 93),Z1894,(R (R Z2747 u119 119) u125 125),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u18 Z971 18),Z2060,(R u126 Z3003 126),Z4128⟩⟩,⟨⟨Z172,(R u82 Z1328 82),Z2267,Z3661⟩,⟨Z455,Z1746,(R u34 (R u18 Z2557 18) 34),Z3950⟩,⟨Z783,(R u110 (R u98 Z1948 98) 110),(R u126 Z2794 126),(R Z4055 u93 93)⟩,⟨Z1023,Z2103,(R Z3092 u188 188),Z4154⟩⟩,⟨⟨(R u65 Z238 65),Z1394,(R u110 Z2356 110),Z3823⟩,⟨(R u91 Z546 91),(R Z1795 u97 97),(R (R Z2642 u119 119) u123 123),(R Z3972 u79 79)⟩,⟨Z816,Z2011,(R Z2881 u184 184),(R Z4075 u96 96)⟩,⟨(R u18 Z1087 18),(R u110 (R u98 Z2154 98) 110),(R u63 Z3140 63),(R u18 Z1087 18)⟩⟩,⟨⟨Z320,Z1456,(R u110 Z2377 110),Z3904⟩,⟨Z613,(R u98 Z1839 98),Z2692,Z3995⟩,⟨(R u82 Z902 82),Z2041,Z2946,Z4108⟩,⟨(R (R Z1153 u31 31) u151 151),Z2205,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u91 Z1277 91),Z2252,Z3500⟩,⟨Z405,(R (R Z1630 u31 31) u160 160),(R u110 Z2474 110),Z3931⟩,⟨(R u110 Z710 110),(R Z1903 u97 97),(R (R Z2752 u119 119) u125 125),(R Z4024 u87 87)⟩,⟨(R u18 Z983 18),Z2070,(R u63 Z3019 63),Z4133⟩⟩,⟨⟨Z185,Z1337,Z2271,Z3729⟩,⟨Z491,Z1765,Z2596,Z3956⟩,⟨Z787,Z1961,(R u63 Z2811 63),(R Z4060 u93 93)⟩,⟨Z1038,(R Z2112 u97 97),Z3112,Z4159⟩⟩,⟨⟨Z275,Z1412,(R u126 (R u110 Z2361 110) 126),Z3855⟩,⟨(R u91 Z558 91),(R u34 Z1803 34),Z2647,(R Z3978 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),Z2017,Z2898,Z4081⟩,⟨(R u82 Z1103 82),(R u110 (R u98 Z2161 98) 110),(R u126 (R u110 Z3223 110) 126),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1470 u31 31) u157 157),(R u63 Z2392 63),Z3909⟩,⟨Z617,Z1852,(R Z2697 u114 114),Z4000⟩,⟨(R u82 Z910 82),Z2045,(R (R Z2959 u123 123) u125 125),Z4112⟩,⟨Z1184,(R (R Z2219 u111 111) u123 123),(R u63 Z3272 63),Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2227,Z3325⟩,⟨(R Z374 u136 136),Z1502,(R u63 Z2401 63),Z3916⟩,⟨Z625,Z1877,Z2720,Z4009⟩,⟨(R Z938 u27 27),Z2053,Z2965,Z4119⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2257,Z3613⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1669 1) 34),Z2512,Z3938⟩,⟨Z718,(R u34 Z1918 34),(R u126 Z2781 126),(R Z4030 u87 87)⟩,⟨(R u82 Z1007 82),Z2091,(R u63 Z3035 63),Z4139⟩⟩,⟨⟨(R u1 Z207 1),(R u95 (R u91 Z1373 91) 95),(R (R Z2299 u46 46) u173 173),Z3793⟩,⟨Z512,Z1781,(R Z2616 u179 179),(R (R Z3963 u79 79) u87 87)⟩,⟨Z792,Z1985,(R u63 Z2821 63),(R Z4067 u96 96)⟩,⟨(R (R Z1071 u87 87) u93 93),(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128),(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨Z300,(R u91 Z1424 91),(R u126 (R u110 Z2367 110) 126),Z3895⟩,⟨(R Z590 u140 140),(R u98 Z1826 98),Z2678,(R Z3986 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2026,(R (R Z2910 u119 119) u128 128),Z4095⟩,⟨(R u82 Z1115 82),(R Z2191 u171 171),(R u63 Z3235 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1232 u87 87) u96 96),Z2233,Z3378⟩,⟨Z384,(R u126 Z1545 126),(R (R Z2456 u46 46) u176 176),(R Z3922 u87 87)⟩,⟨Z653,Z1886,Z2732,Z4013⟩,⟨(R u91 Z963 91),Z2057,Z2995,Z4124⟩⟩,⟨⟨Z146,(R u82 Z1319 82),Z2262,Z3637⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z2538 u97 97) u114 114),(R Z3946 u96 96)⟩,⟨Z780,(R u98 Z1938 98),(R u126 Z2788 126),(R Z4051 u93 93)⟩,⟨(R u82 Z1011 82),Z2097,Z3080,Z4147⟩⟩,⟨⟨(R u65 Z232 65),(R u91 Z1381 91),(R u110 Z2309 110),Z3810⟩,⟨Z530,Z1791,Z2624,(R Z3969 u79 79)⟩,⟨Z796,(R (R Z2008 u111 111) u119 119),Z2859,(R Z4071 u96 96)⟩,⟨(R u18 Z1081 18),(R u110 (R u98 Z2148 98) 110),(R u63 Z3137 63),(R u18 Z1081 18)⟩⟩,⟨⟨Z314,Z1436,(R u126 (R u110 Z2371 110) 126),(R Z3900 u87 87)⟩,⟨Z603,(R u98 Z1836 98),Z2682,Z3991⟩,⟨(R u82 (R u65 Z866 65) 82),Z2037,(R Z2933 u185 185),Z4104⟩,⟨Z1126,(R Z2196 u171 171),(R u63 Z3241 63),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1259 u27 27),Z2242,Z3495⟩,⟨Z402,(R (R Z1627 u31 31) u160 160),(R Z2460 u176 176),Z3928⟩,⟨Z671,Z1898,(R (R Z2748 u119 119) u125 125),(R Z4020 u87 87)⟩,⟨(R u18 Z972 18),Z2063,(R u126 Z3004 126),Z4129⟩⟩,⟨⟨Z175,(R u82 Z1329 82),Z2268,Z3670⟩,⟨Z460,Z1751,(R u34 (R u18 Z2560 18) 34),Z3951⟩,⟨Z784,(R u110 (R u98 Z1949 98) 110),Z2795,(R Z4056 u93 93)⟩,⟨Z1025,Z2106,(R Z3094 u188 188),Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1406,(R u110 Z2357 110),Z3849⟩,⟨Z547,(R Z1796 u97 97),(R Z2644 u123 123),(R Z3975 u79 79)⟩,⟨Z818,Z2013,(R Z2883 u184 184),(R Z4076 u96 96)⟩,⟨(R u18 Z1088 18),(R u98 Z2157 98),(R Z3149 u62 62),(R u18 Z1088 18)⟩⟩,⟨⟨Z330,Z1457,(R u63 Z2385 63),Z3906⟩,⟨Z614,(R u98 Z1840 98),Z2693,Z3996⟩,⟨(R u82 Z903 82),Z2042,Z2947,Z4109⟩,⟨(R (R Z1154 u31 31) u151 151),Z2211,(R u63 Z3269 63),(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1286 u93 93),Z2253,Z3506⟩,⟨Z406,(R (R Z1631 u31 31) u160 160),(R u110 Z2476 110),Z3934⟩,⟨(R u110 Z713 110),Z1905,Z2753,(R Z4025 u87 87)⟩,⟨(R u18 Z985 18),Z2076,(R u63 Z3023 63),Z4135⟩⟩,⟨⟨(R Z188 u66 66),(R u95 (R u91 Z1368 91) 95),Z2275,Z3756⟩,⟨Z497,Z1777,Z2602,Z3957⟩,⟨Z788,(R Z1979 u167 167),(R u63 Z2814 63),(R Z4061 u93 93)⟩,⟨Z1043,(R Z2114 u97 97),Z3117,Z4160⟩⟩,⟨⟨Z276,Z1413,(R u110 Z2362 110),Z3857⟩,⟨(R Z560 u79 79),(R u34 Z1810 34),Z2652,(R Z3979 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),Z2019,Z2904,Z4083⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z1471 u31 31) u157 157),(R u63 Z2394 63),Z3912⟩,⟨Z618,Z1854,(R Z2699 u114 114),Z4005⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2046,(R (R Z2960 u123 123) u125 125),Z4114⟩,⟨Z1187,(R (R Z2221 u111 111) u123 123),(R u63 Z3273 63),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
