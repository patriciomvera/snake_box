import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2073891 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 14564384919) (lf 3342661)) (node (lf 5570256915) (lf 100617327796375) (lf 1843415) (lf 9664512016)) (node (lf 8043618172539944263826) (lf 175926222913568) (lf 110016382146554406048989228) (lf 14362001443)) (node (lf 8265006124671624773784) (lf 15906480269) (lf 712759) (lf 12885737536))) (node (node (node (lf 84122371432583) (lf 138554706460786) (lf 84122371432583) (lf 84122371432583)) (lf 97318524526737) (lf 136903762043081) (lf 3539291)) (node (lf 117108525703317) (lf 16711688345) (lf 12986944727638820388896) (lf 123155503644696)) (node (lf 121508719730829) (lf 1679561) (lf 1974385) (lf 13087653934)) (node (lf 1876137) (lf 132506252353743) (lf 139104664527037) (lf 15705071722))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 14832853195) (lf 3408241)) (node (lf 118209782161559) (lf 102816283967642) (lf 1876195) (lf 119857237147676)) (node (lf 18144022470673) (lf 15638012103) (lf 63228563054643) (lf 117659958689846)) (node (lf 1450153) (lf 63228026216531) (lf 3547567) (lf 138552290541646))) (node (node (lf 3154370571) (lf 1482805) (lf 139103053766869) (lf 3539325)) (node (lf 50029859659795) (lf 139100906021021) (lf 1080992018976014504) (lf 123155906297886)) (node (lf 53330676293657) (lf 8634058124478159274122) (lf 139104933028053) (lf 123157785346106)) (node (lf 129204361715851) (lf 7852433429) (lf 3359035) (lf 133055537627226)))) (node (node (node (node (lf 1597575) (lf 16107044966) (lf 1597575) (lf 1597575)) (lf 96768768688294) (lf 972895731106496662) (lf 3408207)) (node (lf 12013707411) (lf 16711606453) (lf 1794255) (lf 136349106503696)) (node (lf 85837127537679366701088780) (lf 614467) (lf 132507057873069) (lf 1876131)) (node (lf 1368227) (lf 114363102478534) (lf 136905641238745) (lf 136352327729216))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 123709622493337) (lf 3473761)) (node (lf 1237015) (lf 1116992775226982552) (lf 15101272273) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 1876173) (lf 1657386792259289136) (lf 123156980039726)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 139104597409980) (lf 16644595832))) (node (node (lf 95117487743115) (lf 102816619602099) (lf 14698569931) (lf 3539313)) (node (lf 6715326495144419672198) (lf 68723570860085) (lf 7047274595) (lf 133051376877596)) (node (lf 35736342749209) (lf 15638143177) (lf 134156727894226) (lf 12214648886)) (node (lf 1908905) (lf 133605361361107) (lf 3522841) (lf 15369683030))) (node (node (lf 5301985311) (lf 12685058227) (lf 123709890928797) (lf 86871082516496)) (node (lf 85231410240267290920763402) (lf 139101174472877) (lf 1630362445917470794) (lf 131951999451166)) (node (lf 106113677910173) (lf 5436448781) (lf 9150688575524852891828) (lf 131953878499386)) (node (lf 8633913990596238000266) (lf 14832836821) (lf 3350935) (lf 15033221216)))) (node (node (node (node (lf 1335443) (lf 131957099724906) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 66526426882073) (lf 3162451)) (node (lf 14161207443) (lf 12282306713) (lf 1695903) (lf 10939990040)) (node (lf 121506840682651) (lf 1663171) (lf 139104396091597) (lf 16107462768)) (node (lf 368675) (lf 62128917192783) (lf 136905574121688) (lf 14362001475))) (node (node (lf 106507) (lf 106114751766673) (lf 8265118743802991411352) (lf 3309923)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 1859683) (lf 10940022812)) (node (lf 2214846491) (lf 56630151028807) (lf 132506990739632) (lf 131953073193006)) (node (lf 100617059360903) (lf 132506252353681) (lf 3162371) (lf 123159127523406))) (node (node (lf 112711552966797) (lf 133602810945683) (lf 53332555817037) (lf 3277175)) (node (lf 10330573015638421454868) (lf 106115557187765) (lf 66528037642343) (lf 95668115193886)) (node (lf 53330676293663) (lf 50033081294923) (lf 133605831098546) (lf 136351656640566)) (node (lf 102816082665643) (lf 133605361344659) (lf 3359007) (lf 133055269191766))) (node (node (lf 936836693155217544) (lf 1482901) (lf 139103053717661) (lf 102264245534736)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 129758144512202) (lf 11678277678)) (node (lf 88521223381137) (lf 14832738507) (lf 991335) (lf 12885450816)) (node (lf 11879686315) (lf 16443416725) (lf 3506497) (lf 136354475212896)))) (node (node (node (node (lf 11208302727) (lf 133057014022256) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 136903762043093) (lf 3359067)) (node (lf 29138736029715) (lf 16711688373) (lf 1585320401323098192) (lf 13087473688)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 9298240007368016167116) (lf 16912769148)) (node (lf 1417379) (lf 62128917192721) (lf 1711436585662906428) (lf 1876163))) (node (node (lf 10403029131) (lf 132504104607913) (lf 1558296054712647706) (lf 3244397)) (node (lf 100615582834835) (lf 103916399648939) (lf 827491) (lf 105563585773596)) (node (lf 10671579287) (lf 963883583311200390) (lf 1990771) (lf 102266795671606)) (node (lf 11879653543) (lf 8855446076609906966672) (lf 3326211) (lf 128656685744206))) (node (node (lf 5301739527) (lf 133603213598867) (lf 68725987057749) (lf 3375485)) (node (lf 32437673631771) (lf 103916399665309) (lf 136905372803241) (lf 13087522846)) (node (lf 53328528777233) (lf 99740291233316286277107722) (lf 136905641320661) (lf 13087752250)) (node (lf 129205167038635) (lf 5973385299) (lf 3490079) (lf 15369715802))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 9298167940976811344028) (lf 117657408552976)) (node (lf 102815008776339) (lf 1581121) (lf 129207784521898) (lf 12886237248)) (node (lf 123705863938193) (lf 15906513101) (lf 942167) (lf 119859653066816)) (node (lf 12685025453) (lf 5973401623) (lf 3195205) (lf 15705350250))))) (node (node (node (node (node (lf 1138823) (lf 16644874360) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 14430134471) (lf 3162439)) (node (lf 5570453523) (lf 100617260679318) (lf 1843407) (lf 128652524994576)) (node (lf 8043618172539944263818) (lf 12953559217) (lf 110016824868412175078228012) (lf 14362632278)) (node (lf 8265006124671624741008) (lf 8707854109071898132620) (lf 13798705061769037660214) (lf 128655746220096))) (node (node (node (lf 110511187370119) (lf 138555109113976) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849709) (lf 119311441666201) (lf 3318163)) (node (lf 810733705035423890) (lf 16711491737) (lf 15101305049) (lf 15369175064)) (node (lf 6936696433977169445004) (lf 1745097) (lf 1657386792527921232) (lf 113261375242286)) (node (lf 1482925) (lf 132505178595473) (lf 139104664395965) (lf 16107724912))) (node (node (lf 13624500363) (lf 1466419) (lf 14832853147) (lf 3457393)) (node (lf 118209782145171) (lf 1548349) (lf 1908965) (lf 123155772080156)) (node (lf 35736342749213) (lf 14564335817) (lf 134706483716307) (lf 119858981978166)) (node (lf 11879653513) (lf 63228026183699) (lf 3383707) (lf 119861129461846))) (node (node (lf 5301854219) (lf 7852171315) (lf 139103053766861) (lf 3383707)) (node (lf 32437673615371) (lf 106115557138589) (lf 1117020815994978472) (lf 15369224222)) (node (lf 53330676293649) (lf 1679437) (lf 139104933028021) (lf 15369453626)) (node (lf 129205167022219) (lf 14564368595) (lf 3391803) (lf 136354072559706)))) (node (node (node (node (lf 1204363) (lf 16241279078) (lf 1204363) (lf 1204363)) (lf 11812593834) (lf 1777753) (lf 3457359)) (node (lf 14161191059) (lf 12953510057) (lf 1794207) (lf 138548129792016)) (node (lf 85837127663781805736280084) (lf 680003) (lf 139104127639757) (lf 835619)) (node (lf 1400995) (lf 1712209) (lf 16712114409) (lf 138551351017536))) (node (node (lf 110512261243017) (lf 106114751783057) (lf 136904298930377) (lf 3490145)) (node (lf 17044108140563) (lf 1116998272785121432) (lf 15101272225) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 1876181) (lf 132507057856721) (lf 15369355310)) (node (lf 100617059377319) (lf 132506252353737) (lf 139104597278908) (lf 16913031292))) (node (node (lf 95118293049483) (lf 133602945179827) (lf 14698569883) (lf 3309941)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 7047274567) (lf 136349911810076)) (node (lf 53328528793625) (lf 15638012041) (lf 134156727894194) (lf 128655075131446)) (node (lf 15637749897) (lf 133604958691475) (lf 3244315) (lf 14362132566))) (node (node (lf 1187857) (lf 12148170901) (lf 139103322218701) (lf 10939924496)) (node (lf 85232590957988797898440714) (lf 139101174472861) (lf 1630362445917274154) (lf 133051511095326)) (node (lf 88521357598865) (lf 7315628109) (lf 9298262528114529304756) (lf 133053390143546)) (node (lf 1417261) (lf 16443449557) (lf 3375425) (lf 128657893703776)))) (node (node (node (node (lf 1597587) (lf 133056611369066) (lf 1597587) (lf 1597587)) (lf 35737416622097) (lf 53332287332377) (lf 3277139)) (node (lf 12013756563) (lf 16711606441) (lf 1008926177661403294) (lf 95667712540696)) (node (lf 86322065875085) (lf 1728707) (lf 139104396091565) (lf 16241680498)) (node (lf 368681) (lf 53331750412305) (lf 2072701) (lf 14362894422))) (node (node (lf 2885787659) (lf 132504104607917) (lf 9150593986187708924056) (lf 3211625)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 95667980976156)) (node (lf 2080595991) (lf 98531217821732469624815622) (lf 132506990543024) (lf 133052584837166)) (node (lf 819750800968704162) (lf 8855446076609906966728) (lf 3187075) (lf 13825253454))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 68725987057755) (lf 3449251)) (node (lf 10268876937) (lf 106115557187757) (lf 62129454243913) (lf 100066161770526)) (node (lf 35736342732825) (lf 58829979639883) (lf 2007157) (lf 138550679928886)) (node (lf 96218878664843) (lf 8043744303020015894674) (lf 3408159) (lf 136353804124246))) (node (node (lf 936845489248239752) (lf 2007221) (lf 139103053652125) (lf 105562780467216)) (node (lf 102814874558611) (lf 9298023808194401697964) (lf 129758144512170) (lf 12215148598)) (node (lf 106113677893785) (lf 15906480331) (lf 991319) (lf 13087801408)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 3522881) (lf 138553498501216)))) (node (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 119311441764505) (lf 3391835)) (node (lf 86321931657363) (lf 16711590041) (lf 1585320401323098144) (lf 113259898847256)) (node (lf 121508719730843) (lf 1646787) (lf 8855504637150434525356) (lf 100067235512366)) (node (lf 1482915) (lf 101553901283135817486237712) (lf 1711436585126035516) (lf 835651))) (node (node (lf 11476770955) (lf 132503030800529) (lf 1558296054712582170) (lf 3309933)) (node (lf 87421443301511) (lf 103366643826858) (lf 860261) (lf 13087506460)) (node (lf 87971601793174) (lf 5973352521) (lf 7852679251) (lf 105565330604086)) (node (lf 1384615) (lf 8855446076609906933904) (lf 3350935) (lf 131955220676686))) (node (node (lf 3154370577) (lf 6863008549520194945170) (lf 68725987057741) (lf 3391869)) (node (lf 50029859676187) (lf 139100906021045) (lf 132506789159081) (lf 113260301500446)) (node (lf 53330676293661) (lf 129206375243915) (lf 136905641320629) (lf 113262180548666)) (node (lf 129204227498123) (lf 7852433491) (lf 3522847) (lf 14630568026))) (node (node (lf 1543675923) (lf 12282388647) (lf 9298167940976811278492) (lf 119856431841296)) (node (lf 102815008776331) (lf 175926223011888) (lf 1941613) (lf 1597603)) (node (lf 123708011454621) (lf 14027432077) (lf 942135) (lf 123158187999296)) (node (lf 11879686285) (lf 5839151127) (lf 3227973) (lf 16107044965))))) (node (node (node (node (node (lf 1204359) (lf 16913309820) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 14430134423) (lf 3162443)) (node (lf 82814444134824463330082835) (lf 12953510069) (lf 1843359) (lf 131951059927056)) (node (lf 8043618172539877081226) (lf 106115489988768) (lf 139104396091627) (lf 14631067738)) (node (lf 417827) (lf 1695823) (lf 2039929) (lf 131954281152576))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 136903762043033) (lf 3375457)) (node (lf 954862087250813074) (lf 864791196094234776) (lf 15101305041) (lf 10201382936)) (node (lf 8117288054694580748428) (lf 1876169) (lf 1657386792527921200) (lf 117659421818926)) (node (lf 1876141) (lf 132506252353741) (lf 139104127525053) (lf 16241942642))) (node (node (lf 9887797121270329483274) (lf 63225475784723) (lf 121510733439179) (lf 3482023)) (node (lf 100615985488007) (lf 35738222026781) (lf 1941733) (lf 15369207836)) (node (lf 53328528793629) (lf 15638077641) (lf 134706483716275) (lf 123157516910646)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 3244301) (lf 123159664394326))) (node (node (lf 3154370567) (lf 7852236853) (lf 139103053766813) (lf 83572547584016)) (node (lf 50029859659787) (lf 139101174472885) (lf 1925227) (lf 10604036126)) (node (lf 88521357631641) (lf 7315497035) (lf 139104664330421) (lf 12483084346)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 3506491) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 16643981414) (lf 1335435) (lf 1335435)) (lf 11812593830) (lf 66526963769431) (lf 3539279)) (node (lf 10403111059) (lf 12953510041) (lf 1761487) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 811075) (lf 139104127639725) (lf 1335398)) (node (lf 1466531) (lf 53331750412365) (lf 16712114393) (lf 13825065027))) (node (node (lf 900812294652502150) (lf 132504104607919) (lf 123709622395033) (lf 3514795)) (node (lf 17044108140551) (lf 1531963) (lf 15101206689) (lf 138548666662936)) (node (lf 8117414157133615890572) (lf 1026937276964864194) (lf 132506789224625) (lf 11677777966)) (node (lf 96218610196615) (lf 123709085524113) (lf 139104060407996) (lf 117661569302606))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 1810525) (lf 3342709)) (node (lf 7896026205551422750854) (lf 68723839311925) (lf 6913024071) (lf 138548935098396)) (node (lf 35736342749201) (lf 8560262142083443769480) (lf 134156727763122) (lf 131953610063926)) (node (lf 1400875) (lf 133605361377491) (lf 3490077) (lf 128657222615126))) (node (node (lf 114910844559501) (lf 16443154611) (lf 123709890863261) (lf 95667175669776)) (node (lf 87421711769747) (lf 139100905971869) (lf 1630361895557480490) (lf 136350046027806)) (node (lf 106113677910161) (lf 7315496973) (lf 9298276040562678857908) (lf 136351925076026)) (node (lf 7315365933) (lf 16443482325) (lf 3408193) (lf 131956428636256)))) (node (node (node (node (lf 873787397950750854) (lf 136355146301546) (lf 873787397950750854) (lf 873787397950750854)) (lf 62126769446959) (lf 53332287234073) (lf 3293523)) (node (lf 14161240211) (lf 16711606425) (lf 1843297) (lf 100065759117336)) (node (lf 121506572230805) (lf 1859779) (lf 132507057627309) (lf 16643981347)) (node (lf 434221) (lf 62127843434513) (lf 1711436585663037532) (lf 14631329882))) (node (node (lf 221195) (lf 132503030833297) (lf 1794139) (lf 3359083)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 1053967672365564066) (lf 100066027552796)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 132506722107568) (lf 136351119769646)) (node (lf 783718705347707014) (lf 8265082710607389065360) (lf 3227907) (lf 15369617486))) (node (node (lf 918828892453707914) (lf 133603213631667) (lf 53332555816989) (lf 3187075)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 108807751456828358694338600) (lf 102265185058846)) (node (lf 53328528777241) (lf 50033081278475) (lf 112434528969722038816768052) (lf 105565599039546)) (node (lf 129204361732267) (lf 8929206034056095482002) (lf 3440927) (lf 138552827412566))) (node (node (lf 936845490254913676) (lf 16443220149) (lf 9298167940976811344076) (lf 13087408144)) (node (lf 102814874558603) (lf 9298010295745849426076) (lf 129758144315562) (lf 12482723875)) (node (lf 123705863938201) (lf 13758980237) (lf 991287) (lf 113262583201856)) (node (lf 11611234445) (lf 1761367) (lf 3547567) (lf 835685)))) (node (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 136904298930391) (lf 3473755)) (node (lf 99516339626131) (lf 12953395353) (lf 1585320401323032608) (lf 117657945423896)) (node (lf 121508719763613) (lf 1679555) (lf 9298226494919463764140) (lf 102266258800686)) (node (lf 1417385) (lf 132505178595533) (lf 14020088509751603462204) (lf 1597542))) (node (node (lf 13624254603) (lf 132504104607889) (lf 1558295504352788506) (lf 3285391)) (node (lf 100615985504407) (lf 103366643826842) (lf 893029) (lf 113260167282716)) (node (lf 1318945) (lf 7047159881) (lf 64329148424243) (lf 13087719478)) (node (lf 11342766217) (lf 1728595) (lf 3482023) (lf 133054732320846))) (node (node (lf 5301854225) (lf 8929043885775664726162) (lf 68725987057693) (lf 3416479)) (node (lf 50031738724379) (lf 103916399599773) (lf 136904835670185) (lf 117658348077086)) (node (lf 35736342700049) (lf 129207314800843) (lf 139104664576213) (lf 117660227125306)) (node (lf 102816082649227) (lf 5704933397) (lf 3326245) (lf 128657491050586))) (node (node (lf 1812111379) (lf 12282388631) (lf 9298154428528259072156) (lf 123154966773776)) (node (lf 120409073901723) (lf 175926223011872) (lf 68727060930667) (lf 13825064995)) (node (lf 123705863905425) (lf 15906611405) (lf 843863) (lf 12885729344)) (node (lf 15906250925) (lf 14564384979) (lf 3260741) (lf 16108003440))))) (node (node (node (node (node (lf 1335431) (lf 15704342630) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 14430036119) (lf 3359055)) (node (lf 10403094675) (lf 12282405017) (lf 1794263) (lf 133050571571216)) (node (lf 1286173) (lf 581699) (lf 132507057873101) (lf 15033720928)) (node (lf 811043) (lf 1504246261309063238) (lf 8121131097) (lf 133053792796736))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 136904298930389) (lf 3408225)) (node (lf 954862087519248530) (lf 1116998272919437480) (lf 15101304993) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1657386792527724592) (lf 119858445107246)) (node (lf 1876149) (lf 123709085556881) (lf 139104597410012) (lf 16643981379))) (node (node (lf 86321394720907) (lf 92487031301390908245950482) (lf 121510733439131) (lf 3506545)) (node (lf 118209782145159) (lf 68723839311931) (lf 2007269) (lf 10469818396)) (node (lf 18144022437905) (lf 14027399305) (lf 134706483585203) (lf 15369420854)) (node (lf 1384585) (lf 133605092925651) (lf 3424531) (lf 14362124374))) (node (node (lf 5301854215) (lf 1482931) (lf 139103322218709) (lf 85771570872336)) (node (lf 50031738740763) (lf 106115557073053) (lf 59930564976683) (lf 128653464518686)) (node (lf 88521357631633) (lf 7315529805) (lf 9298276040563618513076) (lf 128655343566906)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 3522875) (lf 15369764960)))) (node (node (node (node (lf 1597579) (lf 16912449638) (lf 1597579) (lf 1597579)) (lf 11745444006) (lf 53332287348761) (lf 3211601)) (node (lf 12013723795) (lf 16711688375) (lf 1761439) (lf 86871619387416)) (node (lf 103914654638235) (lf 1630403) (lf 130307900154029) (lf 15704809578)) (node (lf 1859747) (lf 53331750412361) (lf 16712016089) (lf 13826023502))) (node (node (lf 900812294652559497) (lf 132503030849681) (lf 136904298930329) (lf 3539297)) (node (lf 30238650343447) (lf 33539064422427) (lf 1013430876934635680) (lf 86871887822876)) (node (lf 1302559) (lf 1630279) (lf 132506990739664) (lf 128654538260526)) (node (lf 100616656707719) (lf 132505178546321) (lf 1139544861982818492) (lf 119860592590926))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 53332555817045) (lf 3252619)) (node (lf 48929945346069) (lf 68723839311901) (lf 1908841) (lf 10940039198)) (node (lf 53328528793617) (lf 1663051) (lf 1099011914909499570) (lf 133053121708086)) (node (lf 58827831894059) (lf 133605092909203) (lf 3522845) (lf 131955757547606))) (node (node (lf 792721505079361672) (lf 1548469) (lf 139103322218653) (lf 100065222246416)) (node (lf 87421711769739) (lf 139100905906333) (lf 130307900334251) (lf 138549069316126)) (node (lf 123705863954577) (lf 14027432139) (lf 991347) (lf 138550948364346)) (node (lf 7315234829) (lf 14832803989) (lf 3473729) (lf 133055940280416)))) (node (node (node (node (lf 188423) (lf 138554169589866) (lf 188423) (lf 188423)) (lf 62125695688721) (lf 66526963769369) (lf 3342675)) (node (lf 14161436819) (lf 12953493657) (lf 53332555800657) (lf 105563317338136)) (node (lf 103914386186381) (lf 696397) (lf 139104127393965) (lf 16644333688)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 1711436585663037500) (lf 15033983072))) (node (node (lf 614411) (lf 106114751733905) (lf 1558296054712647754) (lf 3457387)) (node (lf 87421443301523) (lf 1414162721943142426) (lf 1089996469384528034) (lf 102265050841116)) (node (lf 10805829787) (lf 927851487757353094) (lf 1085497268139327664) (lf 138550143057966)) (node (lf 819747502366670982) (lf 8855378520966094717072) (lf 3260675) (lf 13825261646))) (node (node (lf 2080514059) (lf 133602945163411) (lf 68725718605853) (lf 3219847)) (node (lf 1269787) (lf 139101174472891) (lf 136905372803273) (lf 105563719991326)) (node (lf 35736342732817) (lf 99739700883462732043010058) (lf 139104933028083) (lf 12482797626)) (node (lf 102815948431499) (lf 1744981) (lf 3473695) (lf 123159932829786))) (node (node (lf 936845490254913672) (lf 16443154581) (lf 8265136760400524181660) (lf 113259361976336)) (node (lf 120409073885339) (lf 9298023808193998979228) (lf 1062978719843958954) (lf 12483584058)) (node (lf 106113677893777) (lf 14832771277) (lf 942183) (lf 117660629778496)) (node (lf 15906218155) (lf 5973401683) (lf 3178821) (lf 1876070)))) (node (node (node (node (lf 891803995751907463) (lf 136355683172466) (lf 891803995751907463) (lf 891803995751907463)) (lf 106114751783085) (lf 123709622509721) (lf 3490139)) (node (lf 99516339658901) (lf 16711688361) (lf 1585320401054597152) (lf 119856968712216)) (node (lf 121506572181645) (lf 1745091) (lf 9298240007367613317292) (lf 105564793733166)) (node (lf 1482921) (lf 132505178595529) (lf 139104664527069) (lf 15704342595))) (node (node (lf 11476885643) (lf 8855301943827497320616) (lf 14832853203) (lf 3375473)) (node (lf 100615582834823) (lf 103366643761306) (lf 958565) (lf 117658213859356)) (node (lf 18144022470681) (lf 14027399367) (lf 7718199347) (lf 113261912113206)) (node (lf 15637749927) (lf 63228026200147) (lf 3514795) (lf 136353267253326))) (node (node (lf 5301985297) (lf 8929061900174174208146) (lf 139103322218715) (lf 3506557)) (node (lf 32437673615379) (lf 139100906021037) (lf 1117024664621449384) (lf 119857371365406)) (node (lf 53328528744465) (lf 8043708269824413548682) (lf 139104664576181) (lf 119859250413626)) (node (lf 129205167055019) (lf 7852466261) (lf 3326259) (lf 131956025983066))) (node (node (lf 3422740499) (lf 12282290327) (lf 1843419) (lf 15369109520)) (node (lf 8043492070650799079562) (lf 1441187618913386528) (lf 68726792478797) (lf 13825761358)) (node (lf 123708011454609) (lf 14832738445) (lf 843831) (lf 15369502784)) (node (lf 12684992653) (lf 14564384967) (lf 3293509) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209610b821d0e3d 0x209433682150ce5 0x209e1c88386904b 0x1f4a414c3430659) (w 0x16c340482b8afa 0x20be33185d0905b 0x20ce09a88318bd6 0x17aa41ac4170d49)) (q (w 0x105c35348378cc6 0x4d241cc81b0fda 0x17042f9483b81ce 0x203441a87e88be7) (w 0x108e211832c906b 0x178241ec82f0c49 0x2106312883f8cc6 0x18fa421c82d0dc9))) (q (q (w 0xe0c19648458cc6 0x176e2e085da908f 0x140c2fd864f0c71 0x77c10745038632) (w 0x18e610a83008bf7 0x21262b885730f95 0x20ae424882b1019 0x212e2b985810ea1)) (q (w 0x212c3e985750e81 0x15c42ba87489097 0x1d442bf880c909b 0x53433e484d909a) (w 0x96400a484f82a2 0x15c43ed4851831a 0x2156139856c90a7 0xcfc19b839d0659)))) (q (q (q (w 0x2166111820a90af 0x99c12d485b83aa 0x7cc0fb85a890bb 0x218641f85ea90bf) (w 0x14ba431c2fd0562 0x155c2a648658a0a 0x21a628284f090cf 0x21ae3c582d50edd)) (q (w 0x21ac17582e10ea9 0x196c32e862690d7 0x52437c49d10db 0x1962438c7930e06) (w 0x18b431548738b86 0x127443bc5f110eb 0x182e322860a90f3 0x17b243dc83d0939))) (q (q (w 0x186243ec65b0cba 0x2206312887f8cc6 0x178a441c5bf0bc9 0x22162e985e38cba) (w 0x52441c8830c3d 0x1962382c7950e0a 0x1eac00a488790fe 0x1be400a47ab8e32)) (q (w 0x1e5c00a46f98ee6 0x1bdc00a47078e0e 0x119c19646f78eb2 0x7f4182488988d6) (w 0x108a445c2e90b5a 0x21dc17f44238836 0x223e17885a8911b 0x406081800b0201))))) (q (q (q (q (w 0xaca081c7090029 0x131c2d347098486 0x15cc4114891898a 0x21142e848938faa) (w 0x1efc2ba873e8ba3 0x22562c086dc908b 0x1bcc00a48978da6 0x74c10546f38e7a)) (q (w 0x226e10f83049133 0x16043a9489d85d2 0x118e231832c913f 0x1762450c65d0cb5) (w 0x15cc3f845d98b7e 0x18ac24e48a38f8a 0x1c0c0d445bf8b7e 0x17dc18c47038f92))) (q (q (w 0x131426385a8914b 0x201438c81a8914f 0x1d742b9876c8e33 0x1b742b986ec9153) (w 0x1b4c2ba86ec9157 0x65c2dd85dc915b 0x16ee0ee820e832f 0x177615d827b041d)) (q (w 0x131c2a548af83a2 0xaea459c4c11163 0x82245ac2bd007e 0x77c27a48b783be) (w 0x22ee2ab854a9173 0x181a439c8730c0d 0x197430d46078cc6 0x22fe2ab8590917b)))) (q (q (q (w 0x1b32460c2330609 0x1b1a461c2c7058a 0x1daa462c765058a 0x52463c6c9058a) (w 0x29a464c6f10e42 0x232e04383ef022a 0x1bfe3c786ff0029 0x1522135c26b014d)) (q (w 0x82a466c4c1098e 0x215c29a48cf83ba 0x6d60c481b490af 0x14cc298834509c5) (w 0x6ac112820c91a3 0x15f42bb87d091a7 0xd0c1a4853491ab 0x235e2de86428693))) (q (q (w 0x1b0c3f984570fad 0x7cc10084f491b3 0x13141bc851e91b7 0x237e331863491bb) (w 0x1ba470c2130601 0x21f417e48e38076 0xbd613782f491cb 0xaf2473c4c50a39)) (q (w 0x82a474c26704de 0x17ac17e48eb83a2 0xbf443082b291db 0x23c632a85b091df) (w 0x2479c2110a65 0x13aa2d8c5b30b62 0x7a22d9c5c30c6a 0x218415a41e983e2)))))) (q (q (q (q (q (w 0x6ce0c481b28c6b 0x179a47ac39f0659 0x13ec2cd45c18b82 0x63c26084b68bcf) (w 0x23de41f8658896f 0x23e601f804109f1 0x82a2dec5bd0bdd 0x16f432148fb83be)) (q (w 0x118623084628b7b 0x82a231c6450c6d 0x7e4105464383fa 0x16b447fc1f311fb) (w 0x6e60dc820a9203 0x832481c2e50b55 0xfb42d64905844e 0x17dc32a8610920f))) (q (q (w 0x181632a86048c23 0xd5e18c83570bee 0x166a484c2d70b55 0x13f4293490b89fa) (w 0x243e0dd81b4921b 0x138a488c3e90659 0x244e2978533038a 0xcb248ac1f905e1)) (q (w 0x13ec479442b8856 0x24660ce82aa922f 0x15aa48dc3e50659 0x164248ec59104e6) (w 0xa9248fc4cf0aa6 0x724270492184ce 0x243c14149238b22 0x1a643488014924b)))) (q (q (q (w 0x249e13783048d23 0x170e2e186590b35 0xc6400088f10bed 0x168c13a856c8bef) (w 0xb5c16a847c91e3 0xc140e082a888fb 0xeae1d5832c8553 0x24a62c884c71239)) (q (w 0xb02495c2550505 0x1704159492d84aa 0x12d626084b4925f 0xa60d080290659) (w 0x11ea446c88d0935 0x127a23cc479064e 0x18b4323447b8732 0x24c61f685488c8f))) (q (q (w 0x24ce26e84210b21 0x82a49ac1c90b21 0x31c00a49378456 0x20f424d49398186) (w 0x4d249ec1351277 0x9542a8493f8162 0x250e32e85d29283 0xd461a883550bed)) (q (w 0xbf21aac2010b4d 0xdf428e4945859e 0x10dc2e186188a3b 0x251e27e84e88b87) (w 0x20ec4a1c9430c35 0xcb24a4c0e70876 0x10aa216c42d0852 0xe941d54427884e))))) (q (q (q (q (w 0xd4c06d843a8757 0x14bc0fe851c8857 0x191430e451d8a6a 0x13b421b86378c6e) (w 0x1454196464586a6 0x127a4a5c3490a62 0x36409a494d907a 0x2546229843a929f)) (q (w 0x126a0dcc1b9041d 0x255621c89539102 0x152a315c6470c55 0x5ac09d464784aa) (w 0x255e02e866c82d7 0x6a24acc4190811 0x24d449182670a12 0x25762bf872c92b7))) (q (q (w 0x1c6a4a6c94d0269 0x256c2a6495d92ba 0x148a4adc5590832 0x78c496495f8722) (w 0x1cd42b8872c92c3 0x259620b849a92c7 0x1cd24b3c57d0e49 0x189c24d49698ae2)) (q (w 0x24e419b840892d7 0x256c4b3496d891a 0x256e396872b0de2 0x25a2300c6010631) (w 0x166a4adc72d12b6 0xb1c0b082fd10fa 0x25c61c5849c92df 0x21424b9c52b0b21)))) (q (q (q (w 0xe2c1c3497583c6 0x25e641e813492ef 0x25ee31785f31289 0x25f6392857d0e59) (w 0x12624bfc2cb0565 0x1c724c0c5230c56 0xe4429349838576 0x261e2468966930b)) (q (w 0x92c0d4829312d1 0x1cb428786f112ba 0x1cac390895b065a 0xa7c03c88249313) (w 0x1cd42ad81a9038e 0x149c09e84d10422 0x1c8c1c8849d0a46 0x19743138641130e))) (q (q (w 0x15342a985950cb6 0x13ec37884531312 0x1cc41c0850f06f2 0x142c39b85070e5a) (w 0x1cac390895b065a 0x196e24089668c83 0x190639686410e52 0x2096393848712cd)) (q (w 0x1272320c72d0c82 0xb1c4c1495b9102 0xa4c0d449838586 0x248c28789898ab6) (w 0x1c6c1e383fd065a 0x15c42bf87250e6a 0x1c8439586f10afa 0x1c7a39ac72d0c82))))))) (q (q (q (q (q (q (w 0x262e09e8151060a 0x141c19683c712cd 0x190439587210e6a 0x92c2a546418e5a) (w 0x155c2d347358ab6 0x263e2c6854c931b 0x1c744c8c0e7056d 0x10244c7824312ea)) (q (w 0x1b442468721066e 0x7342438727091e 0x263c00e840892eb 0x1c7a4c9c2551256) (w 0x39c15a82c7051e 0x1b444ba89930e3a 0x1c6c2438727091e 0x25d60e6872d0afe))) (q (q (w 0x12740a582950d25 0x17843318625132b 0x1c6c24786d112ea 0x1ca4229872d0afe) (w 0x178624387270902 0x24e449181db1311 0x1bc427a85e10802 0xe4432087210e56)) (q (w 0x1204394848d0e46 0x1cb42bf871b0e62 0x5412b898e92eb 0xcbc204496d92da) (w 0x182424c88270816 0x186c331865d0c4a 0x1c74073843b0c32 0xd6c49c896d1326)))) (q (q (q (w 0x1bc42298975069e 0x1c9c24786d10e42 0x12343918391090e 0x1c6c39884810e52) (w 0xac2197c72d0afe 0x1c7424c81cd1082 0x90c12a840b09ea 0x248c22683710586)) (q (w 0x155c4c685a90a9a 0x15fc38d832f0e6e 0xe4439686410e56 0x1204394848d0e46) (w 0x1cac390832d0e62 0x1532197c72d12ce 0x10ea1adc55b0496 0x17fc18c461b81ce))) (q (q (w 0x1544136856c8bff 0xcbc4b4465d8a92 0xea4299432f8e5a 0x21064c3872c8cc7) (w 0x13640d4823512ad 0x1cac378852f0a66 0x24e41d489569273 0x1cb42bf871b06b6)) (q (w 0x1904390832d065e 0x1b4442087230e56 0x99c2a6432f891e 0x1cb4197896692af) (w 0xc62197c72d12d2 0x8f433646118c22 0x25b60a8814f0e3e 0xd7a30fc62d0c3d))))) (q (q (q (q (w 0x178419b84f50006 0x15fc38d827d12b2 0x190439089390716 0x1cac4918435064e) (w 0x1064133848f0da2 0x1c8c19785590a9a 0x25622f0c72d091a 0x252400180a9066e)) (q (w 0xd3c1af871f02b6 0x236c17486b30e3a 0x16a4226847105be 0xc9c3208721131a) (w 0x1204394848d086a 0x99c0d4848f0da2 0x156420c89350a9a 0xcbe39586f1065e))) (q (q (w 0x259c19785e10e6d 0x20dc30c432f8e5a 0xcbc41245e185fa 0x25ec24d432f8e5a) (w 0x13c4021835e8c33 0x119c2d346f189e6 0x114c2d38736904b 0xcbc4b44837889a)) (q (w 0x90c158432f8e5a 0x23de47b85989273 0x9aa25bc315096d 0x63c25a426b8112) (w 0x97e0c6825e896b 0x15a21e9c31307a5 0x131c2b54569898e 0xce618783388ad7)))) (q (q (q (w 0x79212ec18d04b9 0x62c0f341e58316 0xd7e188835e83cf 0x6da1eac31307a9) (w 0xc3c19b41b78312 0x159e2638566866f 0x215212dc18d04b5 0x131c2b64855898e)) (q (w 0x146e262851a8adb 0x137a1b0c31106c1 0x130c27044df8986 0x147e262851e89c3) (w 0x138a28cc4c50a31 0x63442e44e38986 0x7a60c581e890bb 0xcca478c3ed11e1))) (q (q (w 0xc241ac4307860e 0xd6625d84d48667 0x91a25dc4bf0aa9 0x12f42804185830a) (w 0xf1618583c4848f 0xd420c3c1870965 0xc3c42b43098612 0x12ce2dc800086a3)) (q (w 0x226ac5b50001 0x171c04240018b6e 0x14062fc8318810b 0x160a18cc5fd0631) (w 0x194c04245558ca2 0x160e31685cc810b 0x173a2dac5f50b91 0x195430145b78bea)))))) (q (q (q (q (q (w 0x140632b85008b73 0x226ac64f09a9 0x18f418c40018c7a 0x171e31186148633) (w 0x177a2e4c6230bfd 0x17a425945cd8bd2 0x6260c480148967 0x520cdc19b0029)) (q (w 0x62c00a418f831e 0x6360c680148317 0x520ccc1990029 0x1c3400a45cf8d9e) (w 0x17a638980148bbf 0x522fac7110029 0x1c5c00a45f98d62 0x17fe38780148bfb))) (q (q (w 0x6a200ac66b0029 0x340d44007800e 0x4600881a8801b 0x61a0d4c6fb0351) (w 0x40a0c3c4b9061a 0xc5425a41038f32 0x12e626388f0861b 0x6a20c7c315031d)) (q (w 0x1b642e741a98f32 0x177e3ce85de8b9f 0x17d22f4c7a50bd1 0x1aec2fc45f58f46) (w 0x17f63d485fc8bf3 0x522ffc7a10bfd 0x22f430440158cea 0x67427185348c07)))) (q (q (q (w 0x138e48988e703fa 0x2172304c0dd12fd 0x640da461584fa 0x34003818c8c47) (w 0x18f6073893e8c5b 0x1aca327c2c505f9 0xdf4299465181ba 0x195601f81e68ca7)) (q (w 0x195e15e803f01fd 0xb0415e81f303cd 0x19d615784ea8cd7 0xad421d84e70b39) (w 0x139e2f188bd1142 0x15422cec3e51261 0x1cb21f3c54b07ce 0x7f4473465b8cb6))) (q (q (w 0x146a358c52f0a6a 0x10ea367c5ab0402 0x115c06e859b110e 0xb9c18246fb8596) (w 0x1c3e04b83d28e1b 0x1542388c56d0a99 0x1c46447138962 0x153238bc00d0022)) (q (w 0x215e12187a3877a 0x1c4e12183bd0e25 0x232606180c71191 0xbf2184c3c30611) (w 0x21cc1c348f18be6 0x21ce27e83530b2a 0x170e27e83530b85 0x1cb2498c9430871))))) (q (q (q (q (w 0xbf24acc7330aee 0x147a418c1351062 0x172431d496983ee 0x7b60f68247848e) (w 0x176c31dc147127d 0x25fe27e852292eb 0x14fc29d88f70c11 0x1b3c2d3460988ae)) (q (w 0x15842d346cf8ac2 0xc042de852891ef 0x36c22b8438930f 0x4a404380a49313) (w 0x70c0384087825a 0x264e24786d0931f 0x223238bc72b0e2d 0x18441e2499782b6))) (q (q (w 0x266643a84988c23 0x266e23884730659 0x10e24cec16105f9 0xc124cfc0d7077a) (w 0x1acc17589a1847a 0x57c0aa871f0cda 0x14ba4d1c13d02c2 0x14c219fc341067e)) (q (w 0x18c24d2c533068a 0x2040c383c50b8e 0x237c4a8843709d2 0x61e2ca865910fe) (w 0x15222e3c23d0a69 0x152a318c55d078e 0x5dc18249a78abe 0x26ae4c586d09353)))) (q (q (q (w 0xde1c380370665 0x1664199c86d0935 0xbf443b849a90db 0x26be478862e935b) (w 0xafa4d8c5db0269 0xb144cb49b385ae 0x21ee43d8134932f 0xafa4dac5430b51)) (q (w 0x26d437849b781ea 0x26d60ec82be8de3 0x25a2498c9310269 0x25a627884f906fa) (w 0xde01b86051149 0x19b2302c5110b4d 0x135c19649b98476 0x108420c832c9377))) (q (q (w 0xfa41bb8828937b 0x143446d85ac9053 0x2706285832c937f 0xbfa4e1c2c705f9) (w 0xb7c2d649c5858e 0xb6c2d549c78a1a 0x24c12e49c98ac6 0x247212ec2bb057e)) (q (w 0x148a4e5c323068a 0x18a446b8595123e 0xaf248fc6271142 0x16b24e6c2d90492) (w 0x274628689cf85de 0x15aa4e9c1d90e2d 0x1c5a2b5c4e1033e 0x237c4a349d589ba)))))))) (q (q (q (q (q (q (q (w 0x16fe1c585be93af 0x276617682ef0e2d 0x2232184c3bf0611 0x4f403843bf858e) (w 0x11544e886b293b7 0x220421d49dd889a 0x10841fe832e93bf 0x258c396857d0e4a)) (q (w 0x76c4ea49e192b2 0x1014464832f06b6 0xcbc1a0840893ab 0xa244e9871c93c7) (w 0x150c21c893501ce 0x1b444ea89e3077a 0x25844644543891e 0x35c07389e30e3a))) (q (q (w 0x232621b843b077a 0x258645e86271329 0xe4424786d11192 0x25b4331866c9193) (w 0x1b424b6c49d00ba 0x13d4247854312c2 0xe44464834f09e2 0x14cc11a866c9193)) (q (w 0x25b2336c38b0726 0x10dc4b0c8bd0c4e 0x150c4c5895a92db 0x13c427a88db03e2) (w 0x123c368896d069e 0xef41e3832d0cda 0x136426b8717065e 0x1cac39088c90e62)))) (q (q (q (w 0x123c4d545438512 0x8041c8891f093a 0x135c28f873103fa 0x150c27d86410642) (w 0x15fc38d873708a6 0x258c4ac89e10e5a 0x1662320c72d12ce 0x76415d48c991ca)) (q (w 0xb1c38e88e584aa 0x1a4c0b088c90586 0xa4c14a871f0e2e 0x154c2ad895d051e) (w 0x258c22986410b22 0x190639b89e112b2 0x259e393848712f9 0x2552320c7290c82))) (q (q (w 0x584239871d0ca2 0x16a441b83bd05be 0x1a4c38b871f131a 0xa4c147850b065e) (w 0x26f421084250512 0x15f42bf87250e36 0x1cac390840b0e5a 0x27742a1432f8aae)) (q (w 0x164414487170a1a 0x155c394832f126a 0x15f42bf87250e36 0x256432089670e5a) (w 0x13f44c0432f92c6 0xff42a445438722 0x2564320c721096a 0x19464be89630b12))))) (q (q (q (q (w 0x126426489d70c49 0xefa264c3910a86 0x8cc108871f02c2 0x102c39587211296) (w 0x133415784ec8a87 0x22841c3843b0b32 0x189c303887f11be 0x114c1a984990c4a)) (q (w 0xe4c4dc8534855f 0x150c38b82af0716 0x25042a4871d0aa6 0x10644ac83fd06b6) (w 0x1324398857f0e36 0x258c21286930e5a 0xabe1a9840b08a6 0x1c740b082c70bc1))) (q (q (w 0x14da264c71f086e 0x12d41574543846a 0x25f4328872f0e42 0xabe394832f0e6e) (w 0x11542d589d90d65 0x155c3204651889a 0xabc4be895912c6 0x132434942af865e)) (q (w 0xa5414783bd04aa 0x258c4ac85490a96 0x4c44c944c988a6 0x127431f887f0876) (w 0xe4427e891f0a46 0x2542098c45306a6 0x1c7436880e712c2 0x18fe2298941091e)))) (q (q (q (w 0x18fc1de896d1325 0x15fc38d84530cda 0x156419685150e5a 0x1c6c14487170992) (w 0x135c39684b50afe 0x1c84098873109b2 0xd4c4b189590e56 0x10da264c4cf0e5e)) (q (w 0x19640c3887f07b2 0x247c2ca84cb0932 0xe4427e813110e6 0x4c61fa845306a6) (w 0x14dc30584cd12ed 0x7dc0f8861d0c8a 0xef44c18437039a 0xb1c38e894104aa))) (q (q (w 0x1a4c38f81611192 0xa4c14a828f0e2e 0x1cb42bf84b50e36 0x154c2ad81310e62) (w 0x256429c87210b22 0x114c397835312c6 0x4c64be87370992 0x148c16184fb0b51)) (q (w 0x18a42f988d705fa 0x1c7c0b0849d0c5e 0x257414a828f0d26 0x155c2c884cf0722) (w 0x23c20c3c96312b2 0x16a431089a30586 0x144421b86930e3e 0xcb41de8295051e)))))) (q (q (q (q (q (w 0x15fc31885490e36 0x1cc426b872d096a 0xd4c3958721030e 0x4c42ab85910e5e) (w 0x19444be896312b2 0xabc0988557126a 0xcbc394896312b2 0x61e05781348263)) (q (w 0x127a098c13112cd 0x95415e42af82c2 0x13261c8897e865f 0x18fe2ad824f0a99) (w 0x11da320c04d00dd 0x155c4c685a905c2 0x194628985a88c8b 0x19b62a4870f0a95))) (q (q (w 0x10e2098c65b0261 0x7f403941338266 0xc8c2b089228cb7 0x1ace28685a88d27) (w 0x1b4628482350a65 0xcb2367c6cf0659 0x149a387c46111ee 0xc8c23b471d8c56)) (q (w 0x172432584ba8e3f 0x192e1b889108b93 0x99613283df0b91 0xf1c390c5590a91) (w 0x166c13285948e53 0x1cae487892a84cb 0x14d2396c39d11e9 0x9a412d472f8382)))) (q (q (q (w 0x1cde0b483048e63 0x246a128c2510a99 0x2104391483786e2 0x18ac24f41318262) (w 0x103424f47238a46 0x21ce31585289083 0xad2478c8510579 0x7f42d448839106)) (q (w 0xe6438e847a91eb 0x23de04680ca8e3b 0x12d2487c0dd0871 0x114c1df491183be) (w 0x246e07686f2877f 0x271230cc45d0c31 0x62a43cc45310f2 0x734105494b8036))) (q (q (w 0x3bc48d4959856a 0x25760f182c09237 0x1cfa4b0c5bd1219 0x1a4369496380d2) (w 0x25b620b89ac92cf 0x37e06f80e30965 0xcb2071c2cd05f9 0x265a166c46d08d2)) (q (w 0x9a4160446988aa 0x25f602e866e92ef 0x1d1c008800d0de5 0x2606277820a92ff) (w 0x25fa4c1c45512a9 0xf8c2a4497f800e 0x17439f43eb87d6 0x264e4c085309317))))) (q (q (q (q (w 0x12624cac22f0415 0xf4a4cbc0e713be 0x6dc10743e387c6 0x9a42d549a38372) (w 0x8340f4820e9357 0x13cc1b9835e83d3 0x1d1c4bf49b989f2 0x1c36118870c92ff)) (q (w 0x49a4e9c2590579 0xb8c4bf49d581e6 0x2744ea49d785ce 0x93c2ad854a813b) (w 0xafc04982ba93ab 0x27760fc853293b3 0x14a4efc37d1225 0x2786092812703fe))) (q (q (w 0xa5c4f1c29d12fd 0x24742b5892293cb 0x24760fb820a8ad7 0x279e0ce822311a1) (w 0x27a60fc826905ed 0x96a4f5c08f0319 0x27b62a8854904da 0x258610e89611389)) (q (w 0x27be0c58189041d 0x27c6162815705fd 0x1286486862b0941 0x16ac2d4837d08ed) (w 0x27d6205859093e7 0x131c0d284c5111d 0x13542e28044911f 0x27e6100851e93ef)))) (q (q (q (w 0x19b228bc5170b59 0x191a412c557104a 0xae412d49fb8aae 0x16a41b8826909ee) (w 0x13da285c50b0b4e 0x169c2d484450572 0xae421f85aa888b 0x19b442e844909f2)) (q (w 0x25c2858313137a 0xfac2ab854b0a92 0x191420f82a489ef 0x16a422282d70cda) (w 0x69c0d084c504b6 0x25c28583eb09ee 0x107e2ab854b0a92 0x18b428682df0b51))) (q (q (w 0x164442e82670986 0xc4c04b841f126a 0x107e2ab854b0a92 0xdce279837309f1) (w 0x19a2222c3fd0cd9 0x19da27bc05f00d2 0x13dc285c6db00b6 0x1eda4fec07309ef)) (q (w 0x1c8a4ffc73f0afe 0x15fc40447238722 0x1a4370474d8e9a 0x280e16786c29403) (w 0x1dec36b814f0ce5 0x1b742be86e4940b 0x28262bf87f6940f 0x15fc3a04a0b8e8e))))))) (q (q (q (q (q (q (w 0x16043a44a0d8afa 0x15fc39f4a0f8f96 0x28365068a0e9423 0x15242228549079a) (w 0x36435e444587d6 0x126a507c75b0db6 0x14242794a1388ba 0x1d0c2c087c2942b)) (q (w 0x227e44f87d4942f 0x18b40ec8a151245 0x25c42e893504ce 0x164426183130a96) (w 0x281250ac549088a 0x286609e8079109e 0x11262a484490cd9 0xafc246804106bd))) (q (q (w 0x28541918449079a 0xdcc27c84f30402 0x99c316885d03b2 0x11142c884c3126a) (w 0x152c2a48313012e 0x112627b8130888b 0x14941c882150ee9 0x27e415f45258a46)) (q (w 0x1b5a4fcc37309e6 0x17a250ac77500d2 0x286e3ff800d000e 0x2876112821f000d) (w 0x287e112821f0c59 0x1d8c00680070ded 0x3f607e82c08def 0x1c0c581890411)))) (q (q (q (w 0x1bda510c1a9001a 0x4451046f78022 0x1c00685ce9443 0x288e37180110dc6) (w 0x1c00680110df1 0xf9c42a4a258efe 0xde44734a278a96 0xafa514c5310a6a)) (q (w 0x7cc15e4a2b91fe 0x9bc15d4a2d8582 0x28c616f825c945f 0x15a2519c3e507a5) (w 0x7540f44569920e 0x144c4f34907841e 0x28ae0e88a2a946b 0x70451bc1bb0419))) (q (q (w 0x28be1338a2e9473 0x1eea2b3c5690acd 0x1b322b4c3930732 0x1a7a51dc45308aa) (w 0x1d6a51ec7e3082e 0x14142984a3f80be 0xe1e1a983869483 0x1a521c1b10505)) (q (w 0x1f92522c299053e 0x291e51d86c108ba 0x179a524c5570b51 0xdf428d45e79142) (w 0x6b60d6820c9497 0x1e8a526c1df09f1 0x291c46c47a38aa6 0x291e27e86e691b3))))) (q (q (q (q (w 0x292e2d48a4b0b55 0x824527c1df1451 0x11fc24083d294a3 0x105c0af871c94a7) (w 0xe9c1d6832c94ab 0xd1429583b294af 0x6c1064a5986f2 0x2224230847694b7)) (q (w 0x29761f6899b06ee 0xeea47ec8fd0575 0xed21dcc3b90642 0xa5436943b5864e) (w 0xeee36e88ab0b02 0x288a52fc3910939 0x352530c2350476 0x29742d64a63804e))) (q (q (w 0x26bc24e4a5d8b52 0x1b92533c45514cb 0x144c4ee4a698aee 0x158c16d85a893bb) (w 0x29b62bb86ea94d7 0x1b6437284b513aa 0x1b4a25aca6b0a0a 0x155c14986eb0af6)) (q (w 0x15fc3724a6b926a 0x288c1498a6f8da6 0x1b4a25ac4b514e3 0x288c37282890afe) (w 0x22243024a6b94d6 0x181637186d9084e 0x1b72536c98d14d9 0x29b428889bd0afa)))) (q (q (q (w 0x29b637286d90dc6 0xb9436b88f308d1 0x1abc19685110b52 0x266c41483e90dbe) (w 0x18143708a6d08c2 0x136426b85891446 0x12d436a86e30db2 0x2252234ca6b0816)) (q (w 0x1b643718511137a 0x20a429782890da6 0x29ac53886d90dc6 0x2354372446988d2) (w 0x144613785aa896b 0x11a453886058ac6 0x22561a9843a88d3 0x16aa479c3af0659))) (q (q (w 0xd415a4a6b85da 0x1b7a536c1cf107e 0x11342d64a7188a6 0x29d6020810494e7) (w 0x82a437c86f0b31 0x8044684a77843e 0x103420886a094f3 0x1aac20787f08823)) (q (w 0x105c34e44118822 0x25c12f4a7b8f8a 0xeda12fc26d0a8e 0x14c22a3c323064e) (w 0x1f4a53ec223123a 0x1542208c41114f6 0x67453c4a7b861a 0x29fe0ea820a94f3)))))) (q (q (q (q (q (w 0x2a0617382e31445 0x14a541c1e10415 0x4b42d680390702 0xa645114a85824e) (w 0x15c43724a87853e 0x61e09f81869513 0x291400680110bfd 0x2a2e14f82990ff2)) (q (w 0xcac26184310b21 0x27aa218c325098e 0x27ae15e82bf03ba 0x213c33481630dc1) (w 0x8c411b897e909f 0x262e4c5866e951b 0x1bca547c391093d 0x2792548c0b70176))) (q (q (w 0x213c50249e5851a 0x192e188864a909f 0x2a4241bc313106d 0xb6404e4a05817a) (w 0x18b6008862c813b 0x290a51ac1a51469 0x233432e4a43818e 0xc2e18586108cbb)) (q (w 0x1722308c32b0d25 0x4bc50c45c9897e 0x13cc021835e8d27 0x6a43164a1989e2) (w 0x279e0d289e68c5b 0x25b2304c2cb0c11 0x24488496d82c2 0x1bc618986f09223)))) (q (q (q (w 0x1bda548c1f70a35 0x15b42a546f78ec6 0x15f43b24a9387ce 0x2a5e16788c8952b) (w 0x2a663e083930d15 0x2a6e33383930d79 0xa2c54ec2851441 0x1bee1a986fa953f)) (q (w 0x2a8610681ab1441 0x2862551c36f06bd 0x2a9e1948aa5898a 0xa1438b4aa98982) (w 0x131429847178516 0x6ac4684aab8986 0x2abe47f8304955b 0x792558c04d00e9))) (q (q (w 0x10e27984f10086 0x1ec2559c1b10311 0x147a1cac67d072a 0x27ba55ac4f306e6) (w 0x287455bc00d0022 0x2ae610f82250352 0x1c00680110bf9 0x123c43845fd9006)) (q (w 0xd4c21e4abb8012 0x2afe1a984ec957b 0x3fa560c1d110b1 0xd2c0164ac3811a) (w 0xb4c1688a20958b 0x23604682bc958f 0x289a32ac6550579 0x18dc2764ac984aa))))) (q (q (q (q (w 0x2b2e28985ac8c6f 0x2a7a566c1f70575 0x440c74a9f8982 0x2b3e2608007001a) (w 0x622568c2490c59 0x10407f4ad38022 0x152256ac9d9057e 0x2b425943cd879a)) (q (w 0xafc16e8ad095af 0x95415d4ad98582 0x2b760e8820e95b7 0x288a56fc1b10419) (w 0xf4a570c26f05be 0x120c27b4ae3888e 0x2ad40fe84f295cb 0x2ba60d5820c95cf))) (q (q (w 0x1e8e21c87a30b31 0x2bae51781b9159d 0x2bb61448293159d 0x1a8c00680110d21) (w 0x16aa348c6a3000e 0x1c2ff435586aa 0x2bbe3fc8011001a 0x62a578c1d113b1)) (q (w 0x2a4a579c011000e 0xa3c1458af5959e 0x121c24687ae95ef 0x3400386fe95f3) (w 0x1b0257dc7b50022 0x28fc3384afd81b2 0x1ec41a987d6947f 0x2bf60738afc95ff)))) (q (q (q (w 0x17a4147857b12fd 0x22ec0068011000e 0x144c56784c50c5a 0x25222f4c29f0532) (w 0xb5c15d4b0186a6 0x25fc2bf85de9607 0x2c1614c829f051e 0xa3c583c57f12fd)) (q (w 0x2c2e14c829f1613 0x1fda586c2d70b51 0xa6458280071616 0x28240064b05853e) (w 0xa7c147897f160a 0x2c243fb4a098532 0xa6414f8a090022 0x2c165558a209413))) (q (q (w 0x202a584c1b70419 0x2c3e2bd8b0b8afe 0x2c4605a80af0d39 0x1a92589c57f0f95) (w 0x15fc3ed4b158afe 0x2c2e585874e962f 0x2c662bb857b0e91 0x29241478b0b9616)) (q (w 0x17a62f48a0905d2 0x3400880070e0d 0x5640aa86648e0f 0x49c01c80529413) (w 0x15ec3a84b1b825a 0x15d43a74b1d903e 0x1fc258ecb1d0ade 0x1aba58fc7ef0ade))))))))) (q (q (q (q (q (q (q (q (w 0x1eba590c0dd01ce 0x1f8a591c6df00ba 0x1ada592c7e10ade 0x2c43a04b2781b6) (w 0x19f2588cb110d2a 0x52594c1470296 0x1f9c3834b2b801a 0x4400385de8e0f)) (q (w 0x286a2efc7f7001a 0x4c0824b2d8022 0x5b41824b2f801e 0x2cc612789a682db) (w 0x1ec2599c0690f61 0x85417f4b359402 0x2ce60a482fc966f 0x147a59dcae70415))) (q (q (w 0x12345994b3d8702 0x2cfe4a189889667 0x61425d85cd0c99 0x130c2c8418584c6) (w 0x70411f44bb898e 0x1c40e1823e8b9b 0x52437241c380ea 0x8ac182423f8d4a)) (q (w 0x2d0613d82088c9b 0xc7c32e4b438576 0x2bea5a2c3150626 0x15325a3c29b0546) (w 0x8c41824b4984aa 0x24660d189189697 0x1f0a441c8830875 0x7342754b4d8ae6)))) (q (q (q (w 0x8841138702969f 0x116c22c860096a3 0x2d5612682bc96a7 0xe5c291833d093d) (w 0x148e03486dc872f 0xe441ab4b578f5a 0xd5e229845b08b2 0xd5a47ec1dd11f9)) (q (w 0x21d4485890d072e 0x17bc2f888a111ae 0xd5e27e82ff0bda 0x140a1cbc0f310e1) (w 0x114c24e436b86d6 0x2d6622e86be8a07 0x2d6e3e180e70db9 0x26b646485871359))) (q (q (w 0x1eb23a0cb130e81 0x245c17f4b1380ba 0x3b409d49178b36 0xf9c1e940b7816e) (w 0x73449b40ed8aa2 0xf6419d85c8926f 0x228445e87a296bb 0x2d7e17387028f47)) (q (w 0xc14173829d0e05 0x297a5b0c173052e 0x17044ac4b638c4a 0x2d9e14c884a96cb) (w 0x1c0a17ac8ff05e9 0x2d8414b8225043e 0x2d7e1718b5e844b 0xb32281c3990a05))))) (q (q (q (q (w 0xcec2fb4b61804e 0xc41f0807b002e 0x126c24e859906d2 0x1964086810b026a) (w 0x20fc2c185d910ea 0x36422e82b30bca 0x8ac4d440178596 0x39c229887a8063)) (q (w 0xbb4177870280f7 0xf8641f895886d3 0x144c2d689a51335 0x127427d8a728b07) (w 0x17c446b88750a4e 0x155c42545d98bde 0x269423045e58b56 0x26a621f854c8bef))) (q (q (w 0xaca539c455121d 0x24bc3174b6981b2 0x2dae0f982f0925f 0x14ca5b6c5570b55) (w 0x2c4c36e497192e2 0x1c0a589c4850906 0x1a43d64b6f85d2 0xd241be832c96e3)) (q (w 0x16c33c43498a66 0x2dd6229859896e7 0x2dba5bbc5610e59 0x16743674b6f85ca) (w 0x96a367c323064e 0x14142994b79812e 0x2df658886dc96f7 0x2d5a1a4c3e90691)))) (q (q (q (w 0x19b25abc4850906 0x39c3d14b7f861a 0x19c06f4b8188a6 0x15bc3e94b83826a) (w 0x1c245c04b858fa2 0x17b441f8b8181ce 0xd945ae4b878bd6 0x12742cc859b01c6)) (q (w 0x198430d84390936 0x8445b286210c5e 0x114c0738b87138a 0xb1c3c884890f86) (w 0x20ac2c2875d0faa 0x38e3e281510a72 0x27d21b2c3530c35 0x257c24f8553099e))) (q (q (w 0x228446b88750b2e 0xe442f685ef0be2 0x19e4117853293eb 0x1f3c1c5839309f6) (w 0x228452f849d0b36 0x2d762f888750bda 0x2d9614482930e05 0x2e2611482890e05)) (q (w 0x165c38182610b91 0x14cc29a84fb09b2 0x16143c8838b071e 0x165e42d8b6484c3) (w 0xde26984cb006d 0x132e10581d516c9 0xcf401b83190aa9 0x127c26582110a52)))))) (q (q (q (q (q (w 0x13942cb87cf0722 0x161413c87c70f22 0x17ac30384350a72 0x17c443a85ef11ae) (w 0xde5ae845908b6 0x1a7218cc2231711 0x37c09480ad02e2 0x19e402682011706)) (q (w 0xe4c130853316a6 0x1f1c3c8838b071e 0x116422d844d0e02 0x98606b845d0d7e) (w 0x2d4c5c180ad01bd 0xa5434e40df882a 0x98424f80df067b 0x1f1c3c8831912b2))) (q (q (w 0x20bc3a085390e02 0x17b445085eb107e 0x1d745ae85f110ea 0x1f3c27e89f481bf) (w 0xbf401b87cd01be 0x20ac3ae87d5058e 0x1eb43e281510e82 0x1b74071849301c6)) (q (w 0x7c40fe84f4806f 0x29b41ab84ea81bf 0x17ac46f81cf09fa 0x38e163821505fe) (w 0x12243e18b8705f9 0x5443ae87d5058e 0x26ea130c7c50dba 0xc6629985350a2a)))) (q (q (q (w 0xc641abc3a911e5 0x1c941308b7088b3 0xbf201bc6dd006e 0xb1c24887ad16ba) (w 0x122c3e184530eba 0x9863ea87c5006e 0x21d422dc4fb12e1 0x1a7411185f112de)) (q (w 0x1d0414a8b6505fa 0x1d743ea82c70f8a 0x122c3e184531056 0x132e3ea87c5006e) (w 0x91c158c1cf0561 0xf7c2e4819504c6 0x22842cd859906ce 0x17ac2f6833b107e))) (q (q (w 0xb1c17f8879077e 0x116c2cd419588a6 0x17b42f888a110ea 0x1c940ca821105fa) (w 0x122c3e184530996 0xb1c3e287c70f22 0x20ac2c2875d0faa 0x91e29080370a72)) (q (w 0x91c131c1610679 0x91e3a0882b0f8a 0x21e41c884910f59 0x1f0c1308725042a) (w 0x1f543e2875d0916 0x98c12387cf006e 0xde3a0882b0f8a 0x91e3e885770f95))))) (q (q (q (q (w 0x2a441d4037806e 0xde01b877684c3 0x822131c26f0b51 0x9cc131433b955a) (w 0xcf64d28a5c84c7 0x292205cc0b910e1 0x13cc25b850d11fe 0x1d045b2850d03aa)) (q (w 0x116e52488d4877f 0x2d02265c1fd03f2 0x23542ab88bb10be 0xc343a08b650996) (w 0x1c9441583bf0f96 0x92c4d344cb806e 0xe2c0fc8b7a89a7 0x17c443a849d16ca))) (q (q (w 0x2634161844d05fe 0x235428287411492 0x299c35f44e58f96 0x1c3c1b482c30f86) (w 0xe2c1d484d914ba 0x2dec52089a50cf2 0x141427282110426 0x22ea109c7930f92)) (q (w 0x17ac46a883f1272 0x19445b243a985fe 0x139616188d50aae 0x1d7445d824310c5) (w 0x13943ae81cf11aa 0x1f2c10987cd061a 0x11da109c7c50e82 0x1eb4205835d0c22)))) (q (q (q (w 0xdc42268a5f0936 0xda428688db131a 0x15dc3e8829316ca 0x21d43e787410f96) (w 0x1f1416182ff0be2 0x20ac10987cf042a 0xd7601b84cb0eee 0x116a1b4cb650e81)) (q (w 0xd743e583690a1a 0xea21aec0371056 0xb0c1b4c7cb061a 0x1d743e681cf042a) (w 0x2db4232866c8753 0x1afc46a85570d9e 0x1f2c1868369058a 0x1f3c10a87930f92))) (q (q (w 0xd741d487cd039e 0x132c41582130f9e 0xde01b87770eba 0x1a74109c2951055) (w 0x1f143a0803702c2 0x11fc5ad40378eee 0x2d441f0435d890a 0x1742f582890cf2)) (q (w 0x1d043ae82c7138a 0x8441f088ec86d3 0x1b741b4875d058e 0x120c242835d0f5a) (w 0x1ddc3ae87d5006e 0x2d5c01b435d9056 0x1e8a1aec35d0e4a 0x1a4392436988ae))))))) (q (q (q (q (q (q (w 0x11fc18688248753 0xdc1ae83bf048e 0x144c5b243bf9056 0x1d042868b6487c3) (w 0x116e1df882b06ba 0x1e4c3e486cf0cd9 0x1f2c18688d50aae 0x1d041df83e108b6)) (q (w 0x20ac01b847f06ba 0x120c36e87ad0752 0x1d021aec037090a 0x1b740a4869d0426) (w 0x1ddc1ae8037090a 0x84e47f812c806f 0x1b721aec04d0259 0x7bc4fb43bf890a))) (q (q (w 0x2ac056836d0066 0x253c08682b50b36 0x176c2db85c11142 0x364165862f0c4e) (w 0x2d7c5a587028067 0x1d0401b82850516 0x15cc2bc881e81b3 0x208c22987e2821b)) (q (w 0xdb602e877483df 0x1a221f0c1dd136d 0x624141445b8ae6 0x6a40088007001a) (w 0x15cc2fe44cb95a2 0x10341c987be89cb 0x23aa28ac49b093a 0x7cc17b45558442)))) (q (q (q (w 0x3aa17bc2bd0582 0x1f02075c4d50b96 0x7dc15f459780d2 0x15dc40645ef8402) (w 0x1b3e02e87b08c23 0x25e2392c20d0261 0x1f1e4aa849b07f6 0x1f1c1fb83f91261)) (q (w 0x16042be874887f3 0x15f42bc880a8f8f 0x143e28784f4901b 0x1d3a412c2210415) (w 0x4c2431c5810af2 0x19c07548f380d2 0x122c36040eb80c6 0x24c651d845d0d5e))) (q (q (w 0x1b82287c1d90a1d 0x103434446cf8d9e 0x210228ac5150936 0x210249cc6cb1536) (w 0x24e422e88231532 0x17435e45158a2a 0xe4434248418cce 0x1a1a2b4c5690cee)) (q (w 0x36c49e468580ba 0x24f603487be9273 0x47608e81110579 0x127c22983930f5d) (w 0x8ec29a49598936 0x1a4347497189b2 0x258e4b186d292f3 0xfd458880b30d1d))))) (q (q (q (q (w 0x269603486ee8167 0x286a4d3c22715d1 0x15bc40149b78af2 0x6ac0e0820c9377) (w 0x6a40068af293eb 0x286e2ab866c93ef 0x155c45d8935159d 0x4400680fe9483)) (q (w 0x143456a84f494cf 0x29b6248848903b2 0x1c1a54dc0db07f1 0x132a556c2df05b6) (w 0x2b32265c291050e 0xb7c5364acd85be 0xb6c13985a894db 0x24e622a893895e7))) (q (q (w 0x26b25a0c8cd0ffd 0x110c15f4b53859e 0x110e16f81f706aa 0x263232ac6550575) (w 0x2cb24d4c5571352 0x1a457d4b2d8ffe 0x2b3c4fb84f296af 0x26d616f89b496b7)) (q (w 0x26125aec2df1595 0x11dc4484985842a 0x1bfa5b8c3290656 0x1efa5c1c5cf00d2) (w 0x1a44554b898ae6 0x2e362bb87e89717 0x18ae4c2862b14bd 0x21ce1c8887314bd)))) (q (q (q (w 0x1f7a4a8c35312a1 0x19ea4c2c81d08a6 0x21ca5c7c68b08a6 0x29c43774b91842a) (w 0x18b44fb82c094e3 0x2e5619b84089727 0x299e4fb8a670581 0xfe22fbc5f70b59)) (q (w 0x1a436a43f981ce 0x1ada5ccc75b172f 0x2e5c0984a9b9536 0x2e6e2be8680972f) (w 0x1eda5cec57d0fb5 0xbbc5654b9f8afa 0x2e862be87e89597 0x13da5d1c4911155))) (q (q (w 0x29025d2c48f091a 0x15d43654a418c5a 0x2a243764ba78d6a 0x2ea65cd86789513) (w 0x7b25d5c45b0cf1 0x7b62ca859906ce 0xafa1b3c04f00e1 0xa545064bad83ae)) (q (w 0xe5e07a8396975f 0x4a2086c10d1709 0x1407f4b85809a 0x16fc2f84bb18006) (w 0x2ece5d7882a8b7f 0x299a5dac4e50e05 0x7d40914a678c5a 0x2eb25dbc2dd057e)))))) (q (q (q (q (q (w 0x445954bad85ba 0xb7c5c94b2b800e 0x140824b9385b6 0x13c0924bb98006) (w 0x4c4f688629777 0x25fa5dec3150626 0xbbc5c24bbf8b02 0x2f0622983f8970b)) (q (w 0x4925e1c02700f1 0xbb40934bc58142 0x2f044114bc7813e 0x2f0645485730fc6) (w 0x27fa5e4c04700dd 0xc19b4bcb891a 0x2b425e6c35f0812 0x1ef25e7c5330bde))) (q (q (w 0xb7c4724bd18ade 0x2f562b887b697a7 0x2f2a5ebc069091a 0x4c45d98bcb80d2) (w 0x14341778a4897b3 0x2f6414a893c97b7 0x2f5c5d9848d0262 0x1f1249ec1311766)) (q (w 0x2bfc3f54bd79742 0x122424886de97b3 0x1b6c24587ae97bb 0x172c0744bdd97ba) (w 0x1f2a040c08109aa 0x289a074c8d5101a 0x235612a85cb861a 0x29ba265c8e50995)))) (q (q (q (w 0xc2421c4a27891e 0xa5454443098876 0x198a5efca27091e 0x114c40746638a0e) (w 0x91e431824697c3 0x218e4fb862d0575 0x2f8e3dc84fd0f75 0x17e25f2c05f0d15)) (q (w 0x2f9e00680070022 0x2fa617782ed0ded 0x1d25f5c25501d1 0x442fa4bed809e) (w 0x1af22fac00d000e 0x6f43114bef82b6 0xbcc0ff8124837b 0x152c04b885c8c47))) (q (q (w 0x2de42a54bf18a92 0x29240744bf38a92 0x2fde186854897eb 0x2eca5fcc48f1511) (w 0x2f5a49ec93d17be 0x21ac35c4bb3891e 0x1ddc2468a1490d7 0x1cec2bf878097bf)) (q (w 0x2ff62be877697f7 0x1e025ffc4410b59 0x51435c4bfd97fa 0x26460e789909803) (w 0x10aa601c1451271 0x18dc30d4c0588aa 0x221c2ca4637839e 0x30260f889f6980f))))) (q (q (q (q (w 0x2d5c5114c0b838a 0x303e03486e6981b 0x1b7a608c0690dc9 0x148e291848700d2) (w 0xaf416082d313ed 0x1b3e367867c9827 0x3056316801101d9 0x305e17482e5159d)) (q (w 0x306617482e50bf9 0x8e4119862d0ca9 0x195631680ec8473 0x306e245848f1829) (w 0x307613482750a95 0x1d6a60fc48f1095 0x2b3c60d4b97972e 0x5602e80149837))) (q (q (w 0x1c0a57ac62d15e9 0x208a610ca67090e 0x2832611c7530aea 0x121c3ed4c25891e) (w 0x1eec10b8676984f 0x30a60a2894e842f 0x27da2f3c5e70a65 0x2a9e56789b9154e)) (q (w 0x3fa615c2d31695 0x2a6a45ac2bd116a 0x123450343f987f2 0x12345d14a9b8922) (w 0x1a9c0b087849747 0x5440a58696985b 0x5440b0868e985f 0x2c5658a86949863)))) (q (q (q (w 0x2ff2619c57d0f01 0xa142fe4c35891a 0xc141188237186f 0x2b3c32a4c3982ee) (w 0x1c38246558022 0x1a4261dc011001a 0x53c0a586650462 0x30642b98b6e987b)) (q (w 0x15cc05886aa96df 0xf7402281089833 0x171430983c5062e 0x16c03084d50002) (w 0x126c4aa862f0b6e 0x1234147882a8003 0x52c0a2868c808b 0x1a3c0aa86ae8213))) (q (q (w 0x1ff42fa41098212 0x1160228c34862f 0xf7634d84170f7d 0x2b400044d580d2) (w 0x24e422a856f0156 0x283c57d8af903d6 0x1bf43c686bd0f7e 0x81c49e869b07ea)) (q (w 0x2b65ea87be8003 0x15dc3de41eb80d2 0xa3c0f545c58f6e 0x17d41478a888beb) (w 0x184e0bb8b4a8beb 0x30d657d8bd589ee 0x199261dc7d91875 0xf741c98689082e)))))))) (q (q (q (q (q (q (q (w 0x13da61fc49b093a 0x2f545114c4182ee 0x1142fa8a1497ab 0xbac3098baa8beb) (w 0x123c147805f176a 0x3116118816c9887 0x1c0c60d8011136d 0xa3c22d49b7891e)) (q (w 0xba4622805f0cf2 0x12546218b71136e 0x2e2222dc48f0916 0x123c22d87ad051e) (w 0x2c0a22dc2850922 0x229c56889b793ee 0x2e26247882a95a3 0x19e222dc28b08b5))) (q (q (w 0x2caa60dc69d02be 0x57c3334b2b8cfe 0x3112504ca090d1a 0x123c5fe4c4385d2) (w 0x116e2fa845b188b 0x17d6034838517a9 0x2f5651186130cd1 0x2e3c22986130e31)) (q (w 0x10d424f849b0726 0x12345b98ba2988f 0x12343ad4b738a16 0x2bec24687029893) (w 0x312c3098b729897 0x31243ae45f58bea 0x2f061fa8bc096e7 0x17d41fa84931746)))) (q (q (q (w 0x208a2fac435092a 0x1a42624c6ad082e 0xa143098c39082e 0xa142fa4c39851e) (w 0x1a454445f5851e 0x313400086da989b 0x621a84950926 0x1e4435f805b0065)) (q (w 0x2dcc34e87d50e02 0x24f41c2848d1746 0x10d424a88d9040e 0x125446c849b0002) (w 0x13545444001886a 0x81c49e8411091a 0xfe45d14033892a 0xcc00083f50926))) (q (q (w 0x125421a85f511b2 0x1eb226ac28f050a 0x184c33d45f595f2 0x148c2fa47019876) (w 0x2dce1fa8b8a8a47 0xa3c26a8523186a 0x16c3804b8b850a 0x2e2c2448ba300b7)) (q (w 0x1c0626a828f050a 0x125420884871479 0x121c5ac87d49717 0x1f0a5acc49511b2) (w 0x148e2918489091a 0x283e34d8a0f127d 0x1d7c36080b11851 0x2f7450784890d3e))))) (q (q (q (q (w 0x148c31785db16e6 0x24c2291c207127a 0x1f02498c9a500d2 0x117649886bd08ba) (w 0x148c24d88d90912 0x24f426a8b8b0e02 0x13561478495040e 0x5540af8bd50d5d)) (q (w 0x4f41828c3d0d1e 0x81c49e828509aa 0x126c2298a9889ab 0x121c33c4701893e) (w 0x24c62fa83930cf6 0x12245c7847b1309 0x11ee24f849b0ad2 0x312226ac28b09a9))) (q (q (w 0x1f524c2cc3f08a6 0x2f3a4d2c6ad081e 0x8cc2724a0f9556 0x124c07b82bd141e) (w 0x11ec49883f50a2a 0xe2c1478285092a 0x8f418b447b893e 0x184c5ab8bd489cb)) (q (w 0x8c4272406b80d6 0x11ec035845c89cb 0x81c49e8b8b0936 0x11ee147828509aa) (w 0x1f0228ac9850e01 0x126c51d8453188e 0x2ec456280728c27 0x14cc53385ef0406)))) (q (q (q (w 0x13941c585c71556 0x28ec52f849d1072 0x14543098c3907ba 0x81c49e847b086a) (w 0xa3c14284d5092a 0x126c02d88d888f7 0x1254103893d0822 0x16c229889280b7)) (q (w 0x12345d184110936 0xa14147847b0912 0x16e24a8207127a 0x95408684871649) (w 0x2f443df447b857a 0x13dc142806a8b8f 0x1a6c05885f480d7 0x22aa2f7c13500d2))) (q (q (w 0x35c2f786df090e 0x176c103893d08f6 0x135402d862f051e 0xf141eb885488f7) (w 0x1efc2e3856f1692 0x2ac2598617077a 0x1e341ee89391312 0x1af43e0869b0dfa)) (q (w 0x24f4034806100ca 0x124c54483f5040e 0x1254035847b086a 0x16c147862510fe) (w 0x2d343f1405b89aa 0x17f42b98c4a80c3 0xa3c47288d480cb 0xe142468065021a)))))) (q (q (q (q (q (w 0x1354142828f00b6 0x8c4334405b8516 0x30f43478a2302be 0x4f418282850516) (w 0x16e103893d00b6 0x148c5c5845d0935 0x2032c207127a 0x10d4019849307ea)) (q (w 0xce60682e700ca 0xb9c46c85230935 0x2d7a032c4951876 0xfe4000406b9782) (w 0x1044032806b11b2 0x125401940019746 0x122424680008067 0x1254103893d0066))) (q (q (w 0xce2b78b2c8003 0xb4c56785fd1592 0x16c142828f0002 0xb9c0a586908003) (w 0x408482e31502 0x602d8207127a 0xf7402dc3911071 0x125424d849d00cb)) (q (w 0x53c0af868e80d7 0x19a40a58664870b 0xa2c0004385870a 0x41478b888003) (w 0xf165ce87c28003 0x1f541ebc57d101d 0xfe620786a487bb 0xfbc052445d8afa)))) (q (q (q (w 0x30ca1f7c1230252 0x45ef845b0002 0x116c0008c4508b6 0x116e0bb89a08003) (w 0x223dc62d1175 0xb4c47244d585f2 0x3660bb80d88a47 0x25622e3c5710fed)) (q (w 0x14545c787e5147a 0x5dc03a4515987e 0x1dbc07387e48bdf 0x184e1bb84748beb) (w 0x1db230bc1770e19 0x2bda37ec7650ae2 0x31c0c74701850a 0xcc2fe40c38186))) (q (q (w 0x15bc2b8880a8e1b 0x20e62b886889017 0x224e3de83930d0d 0x200441180170d95) (w 0x5e3b687a70e2a 0x18464058611103d 0x249238ac5771011 0x2b4a3d3c62d000e)) (q (w 0x22ae00681a9000e 0x1aca46ac8f51495 0xa2c3d346b385d2 0x23d659082b28f4f) (w 0x1a92416c5711059 0x1a92492c6ab0ae2 0x17434449318aee 0x1b024acc7bf1273))))) (q (q (q (q (w 0x1d24c2c94f1076 0x1b145f34a0f8462 0x201c2be87cc9477 0x292e48587de947b) (w 0x1f3e404857d0f9d 0x2a06363857d0d7d 0x2a66346840f0d7d 0x203a569c571100d)) (q (w 0x1f8a57bc8230ae2 0xb2592c7db0ae2 0xd1e0378075068e 0x2b12460c2e71181) (w 0x80c59e41cb8396 0x2ce13c80b2958b 0x139259ec0f51759 0xb845f444e5846e))) (q (q (w 0x36606c8036969b 0x2da55dc00f1575 0x23c04640b782ca 0x59655588d0811b) (w 0xdaa468c3251395 0x2aac1a8436b897a 0xc660d2831886a3 0x2c2222cc1a508b1)) (q (w 0x6942c144bd833a 0x272e0098aba8b07 0xd221a1c34311a1 0x8d422c43499556) (w 0x18660ad861888b3 0xed22c1c2ef0b05 0x15c440443b58646 0x7dc4fb48d19036)))) (q (q (q (w 0x26de31689b69577 0x79a4c1c0dd1305 0x15c43404b5783e2 0x229c3d34b5f8d12) (w 0x13f43f547a785ae 0x2e2626a88a296e7 0x253a22fc45f0cd9 0xc4c2a44b8f8162)) (q (w 0xc140f88ad0973b 0x2b4614282d715b6 0x131c195845f1121 0x6ae0d588b688bf) (w 0x177a0c6c2530319 0x247451042538ae2 0x1c36145870c916f 0x4c411689271609))) (q (q (w 0xb9c44d4b058516 0x1fa42b887f09137 0x2eb602e86809747 0x1fc25e0c05d0d05) (w 0x15c43f44017802e 0xacc42b890e979f 0x177a5e8c83f10fe 0xb2c5b44bd59136)) (q (w 0x9862ed826097bb 0x152a4c8c2431321 0x16a456784c50c5a 0x10343834bdf8d66) (w 0x19c2206c7030bfa 0x2eb25f3c75b00ba 0x5dc49c4be982ee 0x297c4408894981b))))))) (q (q (q (q (q (q (w 0x2b42614c0dd08aa 0x2f043734ad18516 0x11241748b4a9783 0x30d60e889f69697) (w 0x30e610581f5068d 0x30f66178c310dad 0x2dd261fc15f0ce5 0x1e02199c4530666)) (q (w 0x11c03a4c458ae2 0x312612a80ec988f 0x1a5a05cc0c10171 0x300436b4c3f987e) (w 0x313e1e3854c9803 0x30040ad81510d5d 0x1dd40a886da9803 0x1e040a886e498a3))) (q (q (w 0x173a62ac57118a7 0x1b2a37cc6f902a2 0x180c1c34c5788ca 0x31662bb87868c07) (w 0xb1c4d64c5b8f02 0x2ba262fc45318bb 0x14244f34c618452 0x9b613689aa93cf)) (q (w 0x15c43c08c5d101d 0x1d427b49ab8dfa 0xa41a64c5d8302 0x2f843ed4c6389b6) (w 0x1542632c5711356 0x1992633c093012a 0x1b6a634c16302c2 0x2892635c6e7112a)))) (q (q (q (w 0x12544278a6102a2 0x31be2ce847498db 0x31c637181510efd 0x31ce2f182c71701) (w 0x1a6a63ac5f105f9 0x9ac06a4c778292 0x83c0e08c3498f3 0x15746274c35841a)) (q (w 0x31ee1e78550989f 0x107425d4c7d84ae 0x1ac426184e298ff 0x130c262852e89c7) (w 0x16ce0e685b28d63 0x152059c0b316f9 0x24842a5405583f6 0x6841524b7d926a))) (q (q (w 0xfb42a74c81834e 0x7744d14c8387ca 0xc4c00989ec9347 0x9c40534c85862a) (w 0xb2c6114c8781aa 0x180c44a4ba7974e 0x1f0444a87e48c07 0x15fc3b24c89902e)) (q (w 0x292c3ee4c8b8e72 0x22f464484391497 0x13f437d4c8d9142 0x1de43c187750f16) (w 0x17b237dc7850d72 0x8342244c8f991a 0x1bfc58087049923 0x2a406385cf0bfe))))) (q (q (q (q (w 0x5340a186668b9f 0x199e02e867a8bff 0x250c37fc0e70871 0x2c5c3a147059076) (w 0x184e1da86129287 0x1b8258bc5750cdd 0xe161c286a11652 0x1ec2594c22d0891)) (q (w 0x5443c14c5198a2 0x5443bc4c938fd6 0x325e0348a6e992b 0x1a82301c0e70c05) (w 0x242a64cc77b0292 0x1b84163861b110e 0x1fb43eb87eb15fe 0x325436f4c9b8ef6))) (q (q (w 0x327664986e6992b 0x1a427589370261 0x187402e84630cfa 0x2bfc37084fd0c36) (w 0x24de3f687d70fd6 0x23ca57fc22b00e9 0x15fc3a24c9f845e 0x1a5c09f86d69943)) (q (w 0x5243464ca38d72 0x37416588828d1b 0x13f433a4ca586a6 0xd4c4e187851216) (w 0x21fc31785f3112a 0x189c450862511be 0xb1c5254ca78936 0x266432f4ca98ef2)))) (q (q (q (w 0x1f7c65483911333 0x329c4e187829953 0x32ae24d862f0be6 0x1ba41c889991215) (w 0x265a4ccc2c702a2 0x26643c286d70722 0x32a46558c9d06a6 0xa3c39f4997892a)) (q (w 0xd943744999815e 0x19d444a43658fbe 0x19d646f887f06a6 0x1dca333c1770ccd) (w 0x15d43794c9d8292 0x2b4e56988149953 0x20ce59c80af1065 0x2a92285c50b0261))) (q (q (w 0x1743394aa58982 0x1c243d14b398dae 0x32b662f81949957 0x32be190832308e9) (w 0x32c6337857f0d01 0xac42768713086d 0x21fc41f8353039e 0x1e7c65644ed91be)) (q (w 0x166425f84ed0fd6 0x27142f585ed1142 0x19f225fc2c70a72 0x13b663486a102ba) (w 0x1c4e3a9857f101d 0x21fc6398bd90c35 0x27142f585ed14de 0x250c4278bfb0f3f)))))) (q (q (q (q (q (w 0x11d41be85330422 0x184c226830d0b3a 0x1c1c63985ec97b3 0x88c14489c51446) (w 0x14cc4898211038a 0xc342ce847506fa 0x213c358851d195e 0x2f6427b81310c26)) (q (w 0x2ce659c877497b3 0x228448b4bd997b2 0x127431786270be6 0x1de433d82c70726) (w 0x2f6448bcaf90fae 0x123c2268613109e 0x8443cf4af98902 0x11d41bb837d0a66))) (q (q (w 0x1e7e226830d0b3a 0x2f663708c5f0dd9 0xa2409884bf15f5 0x84411d822f046a) (w 0xddc1be85331226 0xc342ce84750652 0x32bc290844d0f3e 0x12fe57c8481091e)) (q (w 0xddc1be8c9f0a65 0x1e7e186859d08ea 0x123c25f86df0f5e 0x99225fcaf90902) (w 0x14cc27d85950b0e 0xe2c1c6838f045e 0x1a424e849b0262 0x225443f86250cb2)))) (q (q (q (w 0x1dec36b878301ce 0x1df43bc87750ee2 0x123c29c844d097e 0x11d2132caf90902) (w 0x14cc2a6837707ca 0x8bc121855309f6 0x4c415985990b36 0x21fc0e785c10cb2)) (q (w 0xd4c44a88830c42 0x12fe2268c9301ce 0xdf4299822f1279 0xc342ce847506ee) (w 0x2be425f86e1187a 0x1204247826518a2 0x31b429944bf858e 0xdf422c82910512))) (q (q (w 0x11d43c4873b06ee 0x1e042ce85710afe 0x123c3bd8c3d061a 0x99457c84bf0902) (w 0x12fc64a87d6897f 0x996247848104ca 0x127410885e70c4d 0x1b6c334839310f2)) (q (w 0x153225fc2c70dc2 0xf941f685c10e12 0xdf42cd84750cc2 0x32aa2c3c44d09f6) (w 0x179e2f585ed107e 0x161c2998211138a 0x113430984bf01ce 0x216c31644bf858e))))) (q (q (q (q (w 0xf941f6854d126a 0xa24117866308ea 0x13642848a228cc7 0x270a384c5350a66) (w 0x220e317877d8be6 0x1c241c58af9893a 0x2f64537828914c2 0x298625f844d0dc2)) (q (w 0x5940df820d11e5 0x2f660568c9f0a62 0x1ec43d9878d0329 0x8441178c9f0262) (w 0x21844e141958a42 0xfb42a682430566 0x14cc1bb847507ca 0x161c5ec8585032a))) (q (q (w 0x14e425f8a6101ce 0xb1c2408265091e 0x1b8c3318a6e832b 0x1b8461e8a89127a) (w 0x123c0ca884f04ca 0x198c49e44bf8902 0x15c42bf87f10e8a 0x5243f387e90d42)) (q (w 0x65442784bf02a2 0x6562408265091e 0x1cec25fc66311e5 0x19cc2b8857f0f12) (w 0x1e043ba877f00ba 0x65436b848104ca 0x184c48b4195891e 0x12043eb8c95089a)))) (q (q (q (w 0x30ea290c195091e 0x194a2c3c23b046a 0x16fc368461386ee 0x11d42ce8aed1386) (w 0x1d0c14485870c26 0x26b43f185210afe 0x1de43ed8c95058e 0x123c22681950fae)) (q (w 0x2a1a0cac48104ca 0x11d430982658466 0x1204544830d0b3a 0x19ba290c195091e) (w 0x2c1222dc9d708b6 0x8b4285458789aa 0x23ca285c613047a 0x11d42858613045a))) (q (q (w 0x1204290830d0b3a 0x277a285c195091e 0x185c1da452186ee 0x11d414c8a870e12) (w 0x11e45fc82650c26 0x12042858195091e 0x11d454f859c84cb 0x4c411689e70c26)) (q (w 0x6545d1884d09aa 0x184a1dac4810a16 0x3282285c37101be 0x12040ca87e9051e) (w 0xa3c50845bf876a 0xa3c33746538f6e 0x198e0bb86810afe 0x1a042ef823d124d)))))))))) (q (q (q (q (q (w 0x23042c3845b0afe 0x194c02e8663053e 0x11e413283b50b7e 0x2e520cac481032a) (w 0x17ba132c005011e 0xed61bf8377047a 0x31ba22dc57f0e85 0x1a2a2c3c613061a)) (q (w 0x1f04377805d0f3e 0x208c25f87528b7f 0x16fc40785710afe 0x2014240805d0d16) (w 0x65424786ef0f82 0xa3c132885c832b 0x12fe1f283ed0a9a 0x1b7a2dfcc450f11))) (q (q (w 0x123c62945ef8cce 0xab42b887e918ca 0x5443138a5e8cc7 0x1e2424786ed18e6) (w 0x198c3f887bf1036 0x198e0ca844d0902 0x2f52371c3cf04b5 0x4c45f482850516)) (q (w 0x2bd2384c7e909aa 0x3034142828b1136 0x1fc440184d50262 0x123c54487090ae2) (w 0x120423c884d015a 0xc2a331cb250cc6 0x10dc24e879f871e 0x17ac2f8887f10ea)))) (q (q (q (w 0xd4c65383df1386 0x13fe2cd859909fe 0x12741ec838d0f3d 0x197c43f8875086e) (w 0xd4c65384ff0cb2 0x170403f82b289ff 0x18842e9883b09fe 0xd940738c7302a2)) (q (w 0x1fe29c87fb0dd2 0x544159c5e705f9 0xd963c186e701ce 0x13fe403857f0e95) (w 0x2252047c08f0c29 0xaca2cdc4fd180e 0x314416382b381ce 0x179e22687750db6))) (q (q (w 0xe1c27484cd18a5 0x247c30388df14be 0x242c27e83910cb2 0x326c1b2835300fe) (w 0xa5461e407f87ea 0x1ba4370836594be 0x73415a80e714de 0xdc42e0887509ea)) (q (w 0x11d4330865f06fa 0x1fc2a983ed0b32 0x198c240848f0bce 0x248a03fc44d032a) (w 0x198c03f84e98976 0x1fe0ca8481195e 0x166432f887506c9 0x1cec274844d0aa6))))) (q (q (q (q (w 0x1e143c0877b0afe 0x179c657866300fe 0x1fe0ca8481091e 0x11d419883630b91) (w 0x1674301859b07be 0x11341868783132e 0xe443c087710a72 0x1b5c073877b0f0a)) (q (w 0xa546178a5e8663 0xef437f887f0c4a 0x30c2044363889a 0x151452181e1066e) (w 0x427a84f10262 0x11d41be837106c6 0x6543c28caf07da 0x1cec19884e90ef6))) (q (q (w 0xb2436b87810afe 0x123c2f3807f058e 0x16140ca8481195e 0x178c5c0407f8cc6) (w 0x152a198c5d30593 0x188425885c11322 0x39c1a988950c6e 0x13dc5078a2286c7)) (q (w 0x21d40a7850286cb 0x165430b865f0cee 0x1eec36d8be315f6 0x291c37443df8f62) (w 0x17444a86828963 0x22842ca84b101ce 0x1274312862710fe 0x4f40bb89370ad2)))) (q (w 0x226c1b281308b0b 0x166c18b43659446 0x226c47945c995de 0xd9407385c90bc7) (w 0x152c14c86e286cb 0x140a2e4c28f0a92 0x2f8c33b8569123e 0x2f3c7b10f76)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,100611824025647),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,5387097863744825974815),(11,5111781306086415285293226949607455),(20,7822338328240803946633),(24,869298093920854161),(25,1089970077414260857),(27,117660630597718),(33,8707921672960638042284),(34,13893034048),(42,918831641232777354),(45,614090803299551439597974724687),(48,136354073329754),(50,614090803299794664214959431761),(53,871584749913088801011032358944),(61,309514329630138465305336471574),(63,2810224686199851151726968290613135101592821819),(64,1683603422718953213516427619811334),(66,127242468005662085500534803),(67,544757697290793403921059741836),(70,103366643605651),(71,12483715223),(78,8117409665079062012051),(86,16644685902),(89,7896026205551489114135),(91,87421711753363),(92,6752197464743073595478),(97,1022435325195247754),(108,963872585375948886),(111,129206173704365),(113,20771479611373918284407259527203119136),(116,1982678),(117,1825612478804273427332050008104978),(118,8966135553199758000274),(126,986391134678106271),(128,981886983952629915),(129,125903880405126),(132,711654513232846881),(134,16644980950),(142,995398333932773533),(152,1425454),(153,12765561280206010048535),(178,1117025214578163880),(181,716157013416132753),(182,869298093987979409),(194,36272091640008663909163026),(195,10551785325185745502233),(196,873790146729820294),(197,873792345753075846),(198,7158178974346951868550),(199,124804368777350),(202,41875611089512437483223254212376281147),(203,15089887040847405711394),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(213,8670811988390934077609),(214,96768768680071),(217,100067236446375),(218,95668787273862),(219,100066833784966),(220,11745444009),(222,11678310537),(225,594274090083935937877033230476),(229,128103306305670),(242,837765199746654346),(243,1053937981860438154),(244,1053944579131490442),(245,136353266655263),(246,517249969260297448407461202620828797698114),(247,9298276025712023183453),(265,66497377218441109954527372),(267,8855364976073895190575),(274,7896075754493575372886),(284,4888640139334331138165801559138478),(287,711652310853885985),(291,16242098358),(296,1099011913835520147),(297,98967590600825),(301,837769598330101906),(302,8929070911221921120426),(303,134704335896755),(304,15975560461407943393311),(305,16980476085),(306,65289927305010855410032787),(309,116560246309013),(310,139102986346675),(340,74960522106096258303393944),(343,12986944725439260139545),(344,11585037196439035723823),(345,4928935046505828709412758087794719),(356,1032515439619671655611281924127),(358,8412728729037172129949),(378,1135011022429872284),(379,76169411027718040785748122),(387,12027736550504451858438),(388,57491443542417847953778846112267059206),(389,282280555275775397087943393298),(390,1917155),(395,1080962878159519856),(396,75264524556531677361733805),(407,1094478076094898330),(408,710651029405472784137509625887),(409,37783211944481459865616416),(411,113263121064070),(412,117661570228358),(413,614091105974070521880817033386),(414,626470506366924338924667502768),(415,132506990485703),(417,1135044011537080521),(419,53198934889711963091337350),(420,8892326058356624605360),(424,8892375595203142484102),(426,139104597278893),(427,8892357580805304238225),(428,13282196222757367775272),(429,1121529911972389045),(430,66497856833787026402869393),(431,981897982156300426),(432,1053962173398212746),(433,4949509614492260563728624028868639),(434,98742025448911461528170942766197323396733728566792929709472211003),(435,7674768860558251925640),(436,1032515441575152628214060523546),(437,307042076882487431396084695084),(438,927847080649809937),(441,129207784546474),(450,1008893188151312417),(451,12322906976431257542726),(458,8265069165717538734161),(459,7896048723000072126550),(468,963865983540912159),(469,8892357587952331268290),(474,8892326051758547902609),(476,1080987069898670224),(477,117658348625950),(479,123709420126238),(482,14631485530),(486,1099011914909573335),(489,981902380739747986),(490,1089990970954113170),(491,16912449623),(494,16913186940),(495,179610698154631202021096814316113897391482653641498702),(496,846779546028187787),(497,981904030141407378),(499,133605831123122),(501,133605831155925),(503,465519862336850895076083253388),(508,684603224963620951),(518,74961665921321318558793817),(520,1117015867252736089),(527,9335174031210683580598),(529,8412692696941886718105),(531,9187505493132019597506),(533,104576031414278396255133725),(534,8412728726838417309849),(536,1121522216330772632),(545,9335151509912937783469),(546,9187577560622870315190),(548,113261375897744),(556,9187564032778806075537),(557,119858982084698),(558,83569393999959),(559,9335147001915733975254),(560,9335079443522806939842),(561,3481963),(564,9335174030106943537182),(572,1135030266232520860),(573,626472924476817994559859818664),(574,66801195268999683409158331),(592,2535581007247682056356713288040480),(600,8855491084563197567006),(601,15089733908562725388294),(602,133055269552158),(603,1982691),(604,136355885326525),(605,16711983320),(606,819751900950143110),(607,41377150541573981191500617092993392826),(612,111225787599529900205940815),(613,601709891897159250223108923542),(617,1139544311555612853),(618,106115153797167),(623,136355549880488),(624,131957033337000),(625,76171477306278364961145032),(626,869293696008462448),(627,8458074324795364698291946002014234),(628,1121530463741739208),(630,1008889889078911009),(635,113260302041135),(639,15704965226),(640,14499591248083033849922),(641,106390084321065885076029457),(645,1085496717645291693),(647,1058458625931436205),(648,139104597278901),(650,7140032177226632345236223594078240),(651,1139531665762648237),(652,1135039063399416012),(653,1080994218401956012),(654,76171219020335037466517712),(655,1135039063399170220),(656,9150670553429292196040),(657,8966176071850697089197),(658,911186135677808726171221499951),(673,8892393620597372199057),(675,1080981022584717456),(682,102816082665617),(691,9150688575525389566132),(692,1080977169931051089),(693,623997044361407790160098787528),(694,1135043461982617780),(705,9335137975471669878941),(706,1471370839282872629124859220021537624567917094094336811067),(707,623995230935757856272465739952),(715,1135020364116910111),(717,309520072839559989372977274906),(718,133605831188693),(728,14351864145614343323654),(729,1860080661596823626),(730,3547417),(731,3547421),(732,3187015),(733,102816082608267),(734,3023169),(735,16644571200),(736,3547451),(737,309519165923766794971811274812),(738,16242032718),(739,1876089),(740,75264635376617605081604282),(741,1135043461848580274),(742,1080969475564880044),(743,2609483950179218982131597948852956820717133856),(744,3023135),(748,794833976715789493584905240608),(749,3547423),(750,846779546565206186),(751,98967590600806),(752,190769629986848),(753,7121222423158888980511),(754,9335146996967126040758),(755,2776769487173769353358490985398902126799339552),(756,139104932995265),(759,65893578337376153870483535),(761,3547457),(762,9298140900131283918875),(763,626470506366924344422225641648),(764,702641815480746012),(765,129205167055014),(766,1116991675178483832),(767,702640711069343775),(768,15052993570294320398402),(770,139104932823221),(771,3383631),(772,4612203982417885093917),(773,3481935),(776,2031858),(777,132505983885488),(779,106114483200145),(780,563003285641371677),(781,12765561280205473407007),(783,3514715),(785,41875144472763757057525538908229812372),(789,279807093454708262015361998880),(790,1026919683100868776),(792,1139544311555875029),(794,1445688469694529562),(796,1441214007527989280),(797,10551929440373620023313),(798,86441553801713006451875865),(799,1121529911972421813),(800,6494033124652764766344),(801,130303873360042),(802,5132066197314388150353245138157755),(803,1099011914909311159),(805,1026942225639629000),(806,869298093920878737),(807,1441187618846146589),(808,1139544862318100653),(809,136903023665230),(810,73450656238788712510881960),(811,539798683541831705747122258066),(813,8744693534778308264072),(814,9298276039463033012434),(817,343045836853348072642288804235093673484347),(819,65893578337375599618285599),(821,8633918497494601515146),(822,9003105606939157643476),(826,1022571117394871315027036971067),(834,1089950282311917599),(838,5756068733877083168796),(840,810742502202212376),(841,554660008826812758685718421535),(856,16175112400),(857,1139544861915488429),(871,1008919576833032288),(872,1085496716772614289),(888,5132051339918259620950751416254652),(889,819735405792378934),(891,837768498281513018),(892,58034269170230913495998497),(893,5111761502069282085085689812615227),(894,16644522042),(895,12765561280206010277919),(896,9298253493974219505836),(897,963869287847886934),(898,27808651527885493341773846),(899,1008905284121591904),(900,67706967165876735987802143),(902,9150675037784915738796),(903,626472924218563573681246240962),(904,76171477315273469722001586),(905,16912924796),(906,16107069552),(907,869295345074798638),(908,1135006073687965820),(910,34156139337730741036646417),(911,8265136760399987286172),(912,1121529913046376658),(913,34156139369260888915304480),(914,11812519982),(916,1121529913046393045),(917,8965959893570152480902),(918,8892357580805304344770),(919,132506722107561),(920,851282596369686674),(922,1121529913046130869),(923,869298093987979421),(928,14362787926),(934,16107618416),(958,1950127362490720288),(977,1032515441575152628765896966170),(979,626455997449105366223542386838),(981,1134987379708313724),(995,1491031),(999,16107880560),(1029,1982585),(1030,1982551),(1042,96218878656657),(1043,12322934001327489499206),(1044,1026942225639678146),(1045,2031830),(1046,79172957757471),(1047,3383583),(1048,2398346963154150572054),(1049,19647258425742143007178777),(1050,1117015863091576921),(1051,1026942225236975816),(1052,136349106364432),(1053,10551947470165694996502),(1054,2892063),(1055,3383611),(1056,927827294809219100),(1057,86871083106351),(1058,136353267761230),(1059,4787213233618450788608549353701516),(1060,1753209),(1061,16644751542),(1062,2031798),(1063,1008911880251637793),(1064,8965991420966902775942),(1065,14630723674),(1066,138555110105300),(1067,134156726722611),(1068,132502896615594),(1069,132506923163821),(1070,102266796662930),(1071,139104596893867),(1073,8412562077157919391912),(1074,1139543212648366288),(1075,1139547611231568050),(1076,1139543212648317130),(1077,7084400972808057208860),(1078,37783211944482009621430304),(1079,37783211944482009084559392),(1080,963850593868234838),(1081,34155991763780352463994912),(1082,3514721),(1083,2892097),(1084,309514329630138468605683433504),(1085,29319845686869884500394006),(1086,3121473),(1087,3383643),(1088,2892123),(1089,1589839392301080608),(1090,2580767),(1091,3121499),(1092,9335079445721964413122),(1093,1139531664957218976),(1094,29319845722916825407553568),(1095,9335083931177300951196),(1096,16980418780),(1097,8929151952371149709393),(1098,12765628834750780792858),(1099,117659959279646),(1100,96768768712843),(1101,869290946961080477),(1102,1139516820342284448),(1103,138552827887740),(1104,3416445),(1105,136354475982944),(1106,14315123807345938333762),(1107,16980418748),(1108,136353804664890),(1109,1026919682631073959),(1110,136351656951838),(1111,846779546565206189),(1112,133606032556210),(1113,16309330098),(1114,65893393987040002270527634),(1115,8744783610621227032744),(1116,1062978718233223343),(1117,1139547611231699122),(1118,3416411),(1119,1139547611231748312),(1121,1134992872366907451),(1122,837755299443515453),(1123,8929061886975671803965),(1124,4612208486566060326944),(1125,121508115734677),(1126,16309330130),(1127,102816149790859),(1128,16644964464),(1129,106115154436265),(1130,9335151511563211866289),(1131,3481969),(1132,1135030266030686301),(1133,129206173802669),(1134,1135039063399211180),(1135,3383659),(1136,1441187618040840209),(1137,6494024117452704669832),(1138,8966176069101918019757),(1139,1135037413930401964),(1140,12550840474),(1141,102816149790893),(1142,226503757889568),(1143,2398346977998832664602),(1144,73449401725068866288173190),(1145,11677589535),(1146,94906506713487256108621874),(1147,7895918117511165567110),(1148,129207784136843),(1149,129205167063215),(1150,842270998598623371),(1151,12685009069),(1152,1139540462862196909),(1153,1139544860908855477),(1154,96218610188433),(1155,837765749569536138),(1156,1139544860908855483),(1157,14020088508102268911676),(1158,13577366650333239574576),(1159,12765561280206010277917),(1160,1022419931495751815),(1161,9150670557827808493768),(1162,7084401006900703273116),(1164,136352328163480),(1165,6715331001493094449206),(1166,130303940485293),(1168,864791196027125912),(1170,16644243480),(1171,106115020226720),(1172,9298280542513307254996),(1173,1094477526070509718),(1174,1094477526070542490),(1175,1589803657770450970),(1176,10201489432),(1177,1121530462063894697),(1178,136905573990569),(1179,2676407965341918732746961102916586848884744251),(1180,1116971880478793759),(1181,1292586425544015904),(1182,1425561),(1183,10551929440923711389721),(1184,1094498968359362743),(1185,14631223386),(1186,1441220604597633053),(1187,13356005721448725102666),(1188,27808651491856696322809878),(1189,7158106907954941935754),(1190,29319698112917294823981078),(1191,10551803340134145040406),(1192,104576695564622343550132250),(1193,1562802403186245664),(1194,29319845736440270149648410),(1195,134156727763125),(1196,1117005966950203423),(1197,1562802403186180128),(1198,1058448728715903115),(1199,13577312604388730871887),(1200,309519165923712737481087778833),(1201,927841589400092719),(1202,12987052816778924392473),(1203,819741998902067247),(1204,9298240006267967611082),(1205,1873550777474809888),(1206,4464548965583463874585),(1207,37782916796576828725092377),(1208,1121528812326428817),(1209,9187577559523492823249),(1210,15975272198044228198417),(1211,851283146058317978),(1212,711652309310234648),(1213,1589839392300859421),(1214,819734302320672799),(1215,819754099772031030),(1216,1067482319538225327),(1217,29319808829438023770046493),(1218,86446239585456102966550550),(1219,4169432579004432777248),(1220,12765709898993713274909),(1221,927841588460568607),(1222,1139547611231781084),(1223,7674642764716689203340),(1225,8892389116999019921583),(1226,132502896590993),(1227,326709956585018344042453795633099811971131),(1228,75263233198806645577293847),(1229,9335079443521531822237),(1230,1441205211435073561),(1231,1558361479949549659),(1232,1085473625686147217),(1233,842273197621600390),(1234,9298122867041077305433),(1235,100617059377297),(1236,9335174031210750632114),(1237,623996740285035225920112918560),(1239,194068164870176),(1240,1950076232918056982),(1241,1139516821147566234),(1242,1139539910891774106),(1243,76472970675220451356410024),(1244,8670987648019868237962),(1245,16644874355),(1246,9187505488733838868674),(1247,1139539913106604205),(1248,76473302905787504613982402),(1249,1441220604597854240),(1250,11806479192865622065184),(1251,1139539913106481325),(1252,1139547609687875765),(1253,13087531094),(1254,842273747780214938),(1255,1139540462862180509),(1256,1139539913106366621),(1257,1094478076094660755),(1258,1121529913046163637),(1259,7121294492848293650486),(1260,103366643761299),(1261,936828446482432033),(1262,1139543210836074669),(1264,544755278406032920444406988938),(1265,7121262966551658831926),(1266,106114416058422),(1268,9298023808193931911324),(1269,58639839069350577686372486),(1270,8966135548799832473746),(1271,873794544776331398),(1272,11806208973588706598929),(1273,76473561110659443088392348),(1274,12282355881),(1275,1026919682631098536),(1276,76171182131347188388020378),(1277,9335174031210079281335),(1278,62871743471239490652143663),(1279,13825917006),(1280,1008893184392683567),(1281,8264843975289668640829),(1282,716156463526002742),(1283,14362591262),(1284,702645114417979425),(1285,1876150),(1286,1753270),(1289,12987070831177165439005),(1290,927847086958313519),(1291,119861130215514),(1292,8707921672962785788108),(1293,76473745663672971553325268),(1294,8412584591307564245127),(1295,564559297937638673671957897362),(1296,8412526042313250930856),(1297,810742502202261534),(1298,864790096045736000),(1299,14429896734),(1300,9298244509318241452204),(1301,102816082665626),(1302,102816283992218),(1303,12550840490),(1304,76473487157030168680571050),(1305,995415378779332754),(1306,1139547061341249709),(1307,11812593833),(1308,1433769),(1309,810742502202245148),(1310,15705227370),(1311,927843787483856943),(1312,626472924476817989062301679784),(1313,968374537145409671),(1314,1121521664494239879),(1316,1139547611231781052),(1317,940906974040123966614305194044),(1318,1058470170803527855),(1319,623994626140594960057253593259),(1320,623994626140594960057253593254),(1321,123709286932626),(1322,36574175493945280184918033),(1323,8412728724089973784721),(1324,1067481219825541326),(1325,96768768532615),(1326,76473265980763713637466300),(1327,12987016787981905813536),(1329,65289410570967669760229521),(1330,3579082725450198777888),(1331,564566551271195428713596698780),(1332,10604142622),(1333,1139544860908757149),(1334,9335110961021469434012),(1335,12215107614),(1336,9298140884736309698590),(1337,12765583798204147130397),(1338,8043694749126906568850),(1339,106114617548970),(1340,9150670553427144474797),(1341,133606367969458),(1342,132506721837229),(1343,129204428857517),(1344,14362574876),(1345,129204428857483),(1346,626464157735231702525732356240),(1347,1121502421631352862),(1348,16644292638),(1349,1121524963029123178),(1350,7121262966551994310710),(1351,12987016787981637378080),(1352,1080994218401956011),(1353,9298276039463032750258),(1354,12482961466),(1355,4612208486566060097565),(1356,7895909108658951888924),(1357,1695774),(1358,68915892985501815422681256),(1360,8412539555311223431340),(1361,981899631557959818),(1362,1058471821144867020),(1363,71032435610616092207415434),(1364,129207985979598),(1365,16175112368),(1366,9335061411529963667552),(1367,869291496851218592),(1368,7674638263316085186705),(1369,7158160955549590634634),(1370,9298240006267967209642),(1371,68915929865478614002499718),(1372,1026926829993599151),(1373,1067478468093370536),(1374,12765628834200420999194),(1375,13355924648408021327914),(1376,132503701938349),(1377,8043492070650799120522),(1378,138554573168781),(1379,68915893012529460567990440),(1380,9298276039463032807607),(1381,1139543211641249949),(1382,1139541010403442861),(1383,124806650757288),(1384,9335146982121907085472),(1385,16644915306),(1386,65893947393870761792094364),(1387,1012654900665982928595003260938),(1388,68915671624569631903293594),(1389,1094478076094898346),(1390,102816082665638),(1391,100617126535303),(1392,9334903784442218922014),(1393,8154424767462272884882),(1394,123705662505007),(1395,9298240006267967250602),(1396,100617126535337),(1397,1022419931495760042),(1398,136904432869548),(1400,846779546028318867),(1401,139104060137653),(1403,16913465468),(1404,37782510945682611908337696),(1405,927840490828922958),(1406,981870484633411611),(1407,7674714825609262014604),(1408,264946977058585753522872246294),(1409,1139516821147631786),(1410,8892199938872944361518),(1411,819754099772031079),(1412,819751900950102150),(1413,1982646),(1414,1139544861982597307),(1415,1982519),(1416,963870386016215063),(1417,123709420126225),(1418,12215058456),(1419,100065222795280),(1420,1491059),(1421,544755279439118145865691332752),(1422,16644980918),(1423,136355684024416),(1424,711654509138894875),(1425,981897979068366865),(1426,16644784218),(1427,6862891406993494630427),(1428,8892258491165993844880),(1429,810742502202146832),(1430,1089970077414260850),(1431,981891933634019483),(1432,1139544311555645621),(1433,1008924520473813023),(1434,1008919576832639023),(1435,11806425149670160719904),(1436,927847086958968896),(1437,9298240006267967234218),(1438,102815948316811),(1439,10588994098295986184221),(1440,15369650290),(1441,6936818045462236225706),(1442,138555110088899),(1443,1121509568456892494),(1444,1099011913835569335),(1445,76472159018474060840698014),(1446,1139514620849135674),(1447,1630397080600928330),(1448,7896017208799139078230),(1449,37783396411922745173213213),(1450,846779546430816403),(1451,1053939631262097546),(1452,1134992874514653270),(1453,8707921674059747000488),(1454,1139543211641364653),(1455,16644177936),(1456,564568668145821393474341183625),(1457,15200626076827052007456),(1458,1121513967241756758),(1459,117660697673909),(1460,11584825526706189361181),(1461,7084401006900703223964),(1462,1139547611231649980),(1463,9335169511665318731944),(1464,1139536614840287388),(1465,8634085101539662078048),(1466,14020088509750865256508),(1467,626472924550663518751311913154),(1468,950361788171845811),(1469,1139543212648169648),(1470,616567893005251421378190950552),(1471,9003105611337204154580),(1473,7600770207383070752815),(1474,76472675437228434505547921),(1475,794830952076878642830650073119),(1476,9150593984537166274607),(1477,1116976276981891161),(1478,15033327712),(1479,86441406101644783734988825),(1480,279805884528888647386187292704),(1481,9335079425928473149594),(1482,65289927305010855409795206),(1483,927843789497942074),(1484,927843788423381039),(1485,9664389136),(1486,134156727894211),(1487,13825138766),(1488,15033172055),(1489,16644833376),(1490,14429585455),(1491,9298276005923229507643),(1492,14362476560),(1493,136353804320784),(1494,79171682951199),(1495,16711860377),(1496,981871590655615111),(1497,15033688160),(1498,1117010367413059752),(1499,6899861494274374975636),(1500,981886983952621703),(1501,66498483964537087903039633),(1502,107214867447895),(1503,819754099772031063),(1504,1053929183887835215),(1505,62871559003799853940744332),(1506,66498779112442267255906444),(1507,76472675473257231524511897),(1508,6493974576207536152712),(1509,118209714184223),(1510,4422100148680546801350220403245206),(1511,15033376864),(1512,8377239354492949303023205873852442),(1513,9335147005211651268781),(1515,15034138720),(1517,9335174031210683146397),(1518,11585118260681968443421),(1519,626471413319574983329378107560),(1520,1134963187700703323),(1521,8855491110951476633678),(1522,1134986279256711215),(1523,927843787483856927),(1524,7121168378310402105375),(1525,117660295028915),(1526,7674768869354546372753),(1527,7600761173241754034209),(1528,1099011914909302966),(1529,9003105606937009897652),(1530,1139547610761838780),(1531,134156727959762),(1534,14362869824),(1535,1139540462795317436),(1536,864778000343506977),(1537,3579078226246335963158),(1538,104576031436796394391986205),(1540,1026919682966642856),(1541,1049464069583937707),(1542,74960521984485320441847839),(1543,1053929181337477167),(1544,86868264345647),(1545,68915893003518413156712602),(1546,601707776203323071159241900200),(1547,1139535513248047272),(1548,1116976276310319127),(1549,7895891089862395871265),(1550,133605830926517),(1551,16644489375),(1552,564557181837802967308845678678),(1553,138555109589116),(1554,1491103),(1555,14429241434),(1556,279806791223248854758038175773),(1557,869297544030847121),(1558,8855301930079440609313),(1559,864774697848676383),(1560,711652310518341665),(1561,12885614656),(1562,1026923531458699430),(1563,9150454355904878149752),(1564,435807790716392139002920181894),(1565,981883686357368922),(1566,864778000075071521),(1567,7084234350619175419937),(1568,7600927841617708294191),(1569,1139516820207952017),(1571,7674638256169058181259),(1572,73450582451812418142527634),(1573,810742502201671758),(1574,136350045691951),(1575,1139544310817661106),(1576,8265069192108837552161),(1578,864777997994696737),(1579,9335169515515353694236),(1580,133053792706624),(1581,16241918016),(1582,37222603133264535107638522633937584175),(1584,132503433502889),(1585,40047374898444427758836872034806734993),(1587,133605830647955),(1589,856725236946700783730016108570),(1592,1031429878388105249),(1593,1032515439619671655611617468447),(1594,235299850911776),(1595,7600743148397011410975),(1596,534854176644378894203255701640),(1597,1094498968694833299),(1598,1094498968694874259),(1599,136904567431383),(1600,125906967773336),(1601,1094498969097773234),(1602,133603750527158),(1603,534854175943384603354314457224),(1604,856730678146176996341057290266),(1605,12483739706),(1606,69291121041790809157195973726378098714),(1607,53340385092371818682350289003013963802),(1608,927838291402932368),(1610,8043645194133748531233),(1611,100066161975343),(1612,8265006119719660691487),(1613,326709956706777189055988631770224998973499),(1614,878307482668359705),(1616,123157516968032),(1617,7084261378817700397089),(1618,309517351981630540618521722909),(1620,819735405792379001),(1623,1135030266232520905),(1624,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2073891,get4 s2073891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2073891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd921efc29f07bd 0x154c1ef8585053e 0x37c182436589d2 0xa3c53743df85ce) (w 0x1742bf866e8b0b 0xa3c301c17717d2 0xa7c1ef8b5a8c2b 0xd9432985850c2a)) (q (w 0xddc1be837f06e2 0x13a425f832d0ab6 0x123c2408479195e 0x12ec0ca82ad089a) (w 0x21ba03fc66300fe 0x123c2748c950aa6 0x120465787d70722 0x198c2268779058e))) (q (q (w 0x65403f87df0f5e 0x1ebc0b485ee86cb 0xa7c2f18c3a87bf 0x156c24786df07be) (w 0x120423c8caf09d2 0x198c03f87af06ca 0x256c30d407f832a 0x290c5ca436582a2)) (q (w 0x13a42a28131077a 0x1d4c4b480690dfe 0x2a440b887f1046 0xd4c31285710afe) (w 0xd9424e887b069e 0x1bbc1c880e702a2 0x12042478caf0fe6 0x1f94226878b101e)))) (q (q (q (w 0x1fc3e08195103a 0xa7c1448718832b 0x1a2c41187530c2e 0x203c02e85710afe) (w 0x120424784790dde 0x1fe03f87c1032a 0x200a0cac1430d19 0x265c64d43df8b8e)) (q (w 0x31cc0a8896a897f 0x16163c487f10dda 0x25aa2e3cb730fd9 0x178e36d8c5118e6) (w 0x2f3c62a82ad1355 0x178c3ba45858b0a 0x126a2f1c7b10f5e 0x17be226840b1106))) (q (q (w 0x13fc27e86751215 0x126431286271142 0x4d230ac74d0722 0x126c31785db1332) (w 0x1a6c36d814b01ce 0x1fa231bc40b089a 0xa7456746539942 0x198e0b982971136)) (q (w 0x24f433185851649 0x102c22684330cba 0x32bc1fe8479091e 0x161603f83e90946) (w 0x14bc18685890a91 0x12fe25f85e28b13 0x18de3d886370f5d 0x292a331c353128d))))) (q (q (q (q (w 0x84445083050586 0x126c25086270cce 0x1b7c3ef814b0722 0x113434f87d70fba) (w 0x24dc14786148943 0x12fc31b84790942 0xfa423a837d0b12 0x102c1fe88cd1052)) (q (w 0x123c2c28425089a 0xaca250c07f0946 0x1a8437082c70292 0x2bb2159c7d70ef6) (w 0x1cec25fc13103aa 0x1b5c3c0857f00d2 0x178c1598c3d0bde 0x1094247840b089a))) (q (q (w 0x128427a84f10b0a 0x32bc1fe88cd0c96 0xfa4251847506fa 0x2ca41a442b380fe) (w 0x2bfc33744a1876a 0x1a402e80af0262 0x250c0a5860300f6 0x1d345378b150722)) (q (w 0x1284147865313fe 0xdfc2c284250566 0x233423c84751052 0xfa41fe84a3091e) (w 0x107457b407b80fe 0x186a159c07b00fe 0x2bda250c15112a6 0x123c377458580f6)))) (q (q (q (w 0x21fc3f28c8901ce 0x1ab40b0849b0c4a 0x1626226840b084a 0x4c44fa81d516b5) (w 0x13d41ad86ef00d2 0x15fc3a983fd091e 0x1e2c2c28589101e 0x32bc32587f30f82)) (q (w 0x11d41be807b100a 0x1fe03f83e90566 0x203c2bf828f0ea5 0x1ee03d807f0b0a) (w 0x231416285710d95 0x187c03fc2ad18ea 0xb1447642b3912a 0x1b0c0a186e08b0b))) (q (q (w 0x2b22c4cc010ef6 0x2c842df8ad30566 0x1022159c48f089a 0x126c1de862f04c2) (w 0x27ba130c0e712aa 0x1ac451a800d000e 0x1a409889f511a2 0xd4c1b2838b0722)) (q (w 0x16fc56984d318fa 0x2e8c186884d1512 0x123c03d844d015a 0x12045d144d38902) (w 0x2a240a885be8bc7 0x134c59245ef8bc6 0x1856190871e8c07 0x186e36d83910dd1)))))) (q (q (q (q (q (w 0x12741618243125d 0x11dc1c58a5d189e 0x113428285211226 0x1fa30fc4950c2a) (w 0x202403fca5f10ea 0x1fc40d46378ae2 0x2a2457e861f0c6e 0x11345b885bf015a)) (q (w 0x1fe247849500f6 0x13d403481e10261 0x2a40618949069e 0xb0c2f0461f909a) (w 0x10241de86f10dfe 0x141419f8a190c3e 0x21ec02d8260867f 0x125405484070182))) (q (q (w 0x157c567405b81ce 0x286427a85a903aa 0x15341258ace84c3 0x984286859f0a92) (w 0x4c41de89f504c3 0x31d403486ff0586 0x189443a834f10fe 0x23441c88a5f06ca)) (q (w 0x21342df8a89067e 0xcb4247844d015a 0x1fc2398aa508e2 0x2c9403d86030bc6) (w 0xcfc24785ee867f 0x1fb41ca8986867f 0x30fc3bd44078ef6 0xa5465044ed89da)))) (q (q (q (w 0x1fa437081490d42 0x23c43345e18ef6 0x7e430945ef880a 0x11dc4f982670c5a) (w 0xc3427486310a96 0x155c49a84bb0c2a 0xd8c37046038902 0x187e3f587d70f62)) (q (w 0x1eec40883630dd1 0x18e42de852486c7 0xd8e1b187de8a4b 0x41b18c3d0a49) (w 0x82427d81310c3e 0xbbc42f85a911aa 0x9ec133862d052a 0x135c186854b17e2))) (q (q (w 0xab422686031336 0x164426789350976 0x120403d833f0aae 0x20dc5e64363891e) (w 0x98c5ad88db06e2 0x185427485051492 0x12042ab89350976 0x4c453f87068a4b)) (q (w 0xc0431c82890422 0x18842bf85f30e8a 0x1fa43f686e10dfe 0x2d8a2dec7d70ef6) (w 0x29bc37f89ff10fe 0x13ec37846038e9a 0x235c17e895f0586 0x297c31786290be6))))) (q (q (q (q (w 0x180c3d787790fbe 0x164426789350b7a 0x17822dec3bd0aae 0xa6c14485bd187a) (w 0xd042048bdb1482 0x1494239899b09ae 0x120424785ef06c6 0x155c25d8591126a)) (q (w 0x1ec156844d067e 0xd062cf854c867f 0x1ac09e864d0709 0x11dc186859c86c7) (w 0x16f6240822d0c26 0x167c25c8a5d1225 0x135430f45e18c2a 0x11342de81310bc2))) (q (q (w 0x120403d8b71091e 0x29741458c168b7b 0x148428289131432 0x185403d8b710b7a) (w 0x459a45bd8902 0x92c50f45e18262 0x1400e8a43041a 0x10e41de8409066e)) (q (w 0x2a2402d862510fe 0x2e8c084806b015a 0x18545b8844d051a 0x120419f884d0b7a) (w 0x16e2478b2100f6 0x16c09880011745 0x120419f884d05f2 0x17441c405b964a)))) (q (q (q (w 0xc40568a890e12 0x17842dec07b05d6 0x213402d848f05f2 0xc3202dc481067e) (w 0x172414c8acf0d66 0xcfc02d8557126a 0x1dd202dc07b055a 0x1fc5d1433f97de)) (q (w 0x16c25185890566 0x98203fcb25091e 0x31d409889f50586 0x21342508069069e) (w 0x134c2df80ad1512 0x2e8c61e849b10ea 0x128c247840b089a 0x1ec03f84730846))) (q (q (w 0x2c9402d83fd119a 0x10cc146884c80ff 0x1fc02d83e90c2a 0x4c2130c5e3092a) (w 0x123c42680010b7a 0xbe42f1849504c2 0xe44616407f80fe 0x98624d8499067e)) (q (w 0x2c8447a88570871 0x189443f862f0b82 0xbe61fe8bf68567 0x1ec02d807f0aae) (w 0x10ce06e8bd0867f 0x84423b83770691 0x102c3608155111a 0x27cc16187d7089a))))))) (q (q (q (q (q (q (w 0x107403d855707d2 0x16c03f84250d3e 0x2f4447643498ef2 0x1b0c3bd80dd02a6) (w 0x10942ab841d0d42 0xff42a644998586 0x13c446d8acf04d2 0x134e2ab886509b2)) (q (w 0x134c130848f0565 0x10942ab840b0932 0xa7c5ad44998586 0x155c24c86b305ca) (w 0x18bc2f9899c8933 0x102c3bc834904c2 0x1f5c212869f0586 0xddc1be83710932))) (q (q (w 0xfa44f984770652 0x113403d833f0aae 0x98602d807f083a 0x1acc172829f1875) (w 0xdf41b8849904c2 0x11dc4f9832906ee 0x155c20e83e9089a 0xcfc02d807f00f6)) (q (w 0x11cc552899a84c3 0x1fc210833f04c2 0x11da02dc07b00b6 0x1ee18e831f0902) (w 0xc7418f848108e9 0x102420584a080ff 0x243b986f90b9e 0x4c007830f0626)))) (q (q (q (w 0x1e5c1fa89cb0db2 0x1e3c3ca87a106a6 0xd8c116833a84c3 0xa3415b8131039a) (w 0x9842e0862509aa 0x1e8444a862110fe 0x155c237879709e2 0x1ec03f859f0b46)) (q (w 0x272c12186d901ce 0x1e3c64285510a92 0xc4c3cc83110f2a 0xfd4156805b062a) (w 0x54c357405b889a 0x1ee65181950d1e 0x13da0a9c05b0df9 0x70e28781958386))) (q (q (w 0x61a130c05d162d 0x1a44ff418781b6 0x165218fca6f063b 0x120423c433b97c6) (w 0x93c0e8862c867f 0xd8e1f088f08693 0x225401a80590101 0x1274312887f086e)) (q (w 0xaf201ac3530726 0x19aa02cc2bf0692 0x3cc0c5408190a2 0xd2656d832f007e) (w 0x32bc23a83290a41 0x1086186859d0902 0x19c40b1805d0069 0x11d43b08613045e))))) (q (q (q (q (w 0x1d9c3ab87550902 0x16c22686f50eb6 0xc342ce833f020e 0x41e0038ab6806b) (w 0xca430982290446 0xd44ea848108ea 0xd6210830d0b3a 0x16c098848f1731)) (q (w 0xc7c0984479806a 0xd601a848f063f 0xd4323858b0a39 0x120423a832906ee) (w 0xc342ce842108f2 0xaec0f88536806b 0xa4c61d82dd0b16 0x15fc3a182550c8e))) (q (q (w 0x120423a837706fa 0x1d7c3ed8b2513aa 0x16c186859d006a 0x12042c34035867e) (w 0xed451f4479845a 0xed6098848108ea 0x11d419482390c25 0xed416a89d50902)) (q (w 0x11e4210830d0b3a 0xd601a833f00b6 0x24aa11cc0f3031d 0x62c15d43b5880a) (w 0xd8c210c85101e6 0x3d411c436387c2 0x11e6258862a8473 0x1266088807109ed)))) (q (q (q (w 0x1082258c06918d5 0x2cf4006442181ea 0x206210808089a7 0x25fa24cc4990cd5) (w 0x102c38e451d8aea 0x1eec33b85e7042e 0x85e3d887c117c6 0xec1278c4107dd)) (q (w 0x20415f89d3057a 0x4c415082d50842 0x5dc6158a448103 0x1b6c34d814b042e) (w 0x85e15087b10f6a 0xe44545890d0e31 0x235c27b84e51856 0x70410884b10c3a))) (q (q (w 0x2d5c15f43ef8532 0x310418283ef01ae 0x20400182171402 0x123c09882d5089a) (w 0x1a424786de8103 0x1bf4564884c842f 0x1ce21f7c05b061a 0x133433144218afe)) (q (w 0x189430388df104e 0x123c36a815114be 0x1d9c1a9844d0eaa 0x1d843b787690eb6) (w 0x12c414784208963 0x62a210c7650902 0x16cc15f44b183ba 0x166c2ca80d70cb2)))))) (q (q (q (q (q (w 0x18b2266c4fd06a6 0x13ac2a881cd0372 0x19642e188df077a 0x13342ca82c305ba) (w 0x27541a9874d09fa 0x13a42a984ff061a 0x1b840a488c889cb 0x30f419945378ef6)) (q (w 0x154c26682c30a6e 0x13fc2a4874d162a 0x1394205842507fa 0xca4657848f0e26) (w 0xc342ce847513fe 0xfbc02d84210902 0xcce226833f006a 0x1dec3708149166d))) (q (q (w 0x139461e8a5e89cb 0x198432f85f310ea 0x13f426685950586 0x15241fe8b7c899b) (w 0x1d3458a84cd0aa6 0x123c49e8713181e 0x11344ff83330262 0x120402d83ef0842)) (q (w 0xb02199c035061a 0x290c1a4811b0962 0x6424c411b84aa 0x1014395892b0006) (w 0x31f44a0811b0262 0x10841998255091e 0x16c19f803507de 0x120423a837f06ee)))) (q (q (q (w 0xc12160c30d0b3a 0x287402c83338222 0x20416a8363053e 0x120423a83290582) (w 0xcfc02d842113aa 0xfbc186859d006a 0x116c63e811a806b 0xd43af87db067e)) (q (w 0x1c9a02cc30d00b6 0xd43d78059042e 0xdf41b888b8806b 0xfb45a4884c80b3) (w 0x120402c847507ca 0x11d2040c153006a 0x2d2208dc3290656 0x70a10bc3e507da))) (q (q (w 0x123c08e81310a42 0xddc08d8caf067e 0x85c23a837106fe 0x1c020e1c255006a) (w 0x213412a81c30a46 0xd40a980810902 0x70e02d8c8a8103 0x18fc49a8859159d)) (q (w 0x26f41f283ed0b3a 0x46c0ef805908ea 0x18fc49a82a48583 0xc7a19fc3e507da) (w 0x12042478c8b0582 0xb0602d80350102 0x11d44de83ed09d1 0xc7a1bfc11b195e))))) (q (q (q (q (w 0x322c160837f00b2 0x120401a808100b6 0x241c5cb42c1891e 0x9f420483370006) (w 0xf941f6854d04f6 0xa4c37b850b08ea 0xfbe02d8caf0512 0xd6c27884d9159d)) (q (w 0xff41be850b0a5e 0xfbc32589bd1052 0xd46578081091e 0x46e24082c10236) (w 0x13c427a8b99097d 0xdfc1be8371091e 0xd4040805b0236 0x2bb208dc4810582))) (q (q (w 0xdf41b884f10a1e 0x20408d821708ea 0xd616080350902 0x20635781570cd1) (w 0x46e3f881510dd9 0x55e3a281510da5 0x2c0a11dc23b09ed 0x13c2160c2d70cae)) (q (w 0x18c423b837106fa 0x2cc4277826286ff 0xcfe1f4833e87df 0x24d2210cacf08f5) (w 0xb6c16f8c2105f2 0x155c1fa833f13e6 0xbe62408b71091e 0xb7c0e886431491)))) (q (q (q (w 0xa6c49e893514ce 0x123c5b882f9084a 0x21342ab81c30902 0xff443342f9806a) (w 0x13d461082b9126a 0x169416d82df06e2 0x155c1fa89f308ee 0x194215cc48f0902)) (q (w 0x24d42748a6705be 0xae41f283e90c7e 0x1304240848f0c2a 0x155c0e182f9083e) (w 0x13a215cc035109a 0xdf44de84810c2a 0x17a416b8b0d114e 0x21342ab81c30572))) (q (q (w 0x82c49e42b9806a 0x2354548830d16fa 0x229c4de859109ae 0x2b3a17cc55705c2) (w 0x107c28684ef145e 0x155c239893305f2 0xbe617088a71336 0x2aec46a83331365)) (q (w 0x135c17c829917be 0x266c4de89330b22 0x11bc1708645114e 0x155c15c847308e2) (w 0x70e01a81c3109a 0xfe197803f15b5 0x191c25c832f01fe 0x54c247830d18fa)))))))) (q (q (q (q (q (q (q (w 0x24f448c42b98386 0xfc52181e705f3 0xae4170834915b6 0x70c01a815304aa) (w 0x24ac0d7872a807f 0x2bcc0f18c210186 0xdf41b8805909ea 0xfd45b8837f08ee)) (q (w 0xd40e18bd3042e 0xaaa02cc48f0902 0x24ac26581af07de 0x2a941a48adb018e) (w 0x54c02c847305c2 0xfe0e18035007e 0x954160830d18f9 0x79c08e8ad083cf))) (q (q (w 0x95401a803f091e 0x1e9a08ec1c302a6 0x1641a48285018e 0x2c0c08e852303be) (w 0xfc0a9825505ae 0x14ca01fc1c3006a 0x8bc4ca82891576 0x127452f838b0ed2)) (q (w 0x4c443f8625134e 0x19c43b18b990856 0x1663ad86d500ba 0xd1452482030cb5) (w 0x16445a68a410696 0x266c4de89330512 0x19c402c86b708e6 0x1d8436a815100ba)))) (q (q (q (w 0x11343b38481091e 0xd401f85570386 0x1d543ad875f0ec6 0xa2437b405980b6) (w 0x155c5ed899b1266 0x30c29240c78ec6 0x8bc5bd8a831052 0x12041bf803f0386)) (q (w 0x31c3b18b97006a 0x123c01a81c3007e 0xd6c178411d80b6 0x192c1fe89f311b6) (w 0x19c408e84e907d2 0x123c30a86d500ba 0x1d6c02c80c70902 0x155c0e1805b0ec6))) (q (q (w 0x2bb202cc035007e 0x31e4fd830d17a6 0xfc063828f00b1 0x32a201ac0350386) (w 0x2400780131282 0x155c3d483150626 0xc4c3ac807f0a92 0xd602d8035062a)) (q (w 0x1bb201fc5ff0101 0x30d40984017802e 0x16e18a8b9c80b3 0x1fe58880b30da5) (w 0x206336855b1829 0x28a059c2350891 0x28e1f9854f0112 0x1532063c5591269))))) (q (q (q (q (w 0x4762ac83e51242 0x54e09a883b164d 0x11540e1c4870fc1 0x85e22987e083cf) (w 0xae620984150c01 0x3a2160c2730549 0x1340c043338902 0xfdc185433f80e6)) (q (w 0x12343de430b87b2 0xd6e3e886eb00d2 0xdf61c684510939 0x1e1a1adc80d06b5) (w 0x1844587874f051e 0x996246826486ff 0x3a21ecc48d01d1 0xcf429943e9891e))) (q (q (w 0x204a19ec2230a26 0xd941a7835309e2 0x1f84375844d0722 0x121c24785ad0f7a) (w 0xdfc19987ef091a 0xcf440c84b70ed6 0xa4c1448b2d01d2 0x1ffc3d28b0f0e9e)) (q (w 0x1d3c1498289116e 0x17621f7c7ff161e 0x88418086870732 0x1aa40b083ef0422) (w 0xdfc19987ef052a 0xa24596833d1032 0x1e94587874f0526 0x2254409433d8ffe)))) (q (q (q (w 0x79c3de87e11642 0x1234243848f1372 0x7cc3b584b701d2 0xa2459682ef0d92) (w 0x26742f5887f0526 0xa54354833d0586 0xccc3f78b0f0e9e 0x84410541e786fe)) (q (w 0x74416f85dc867b 0xa4c1448b2d03ce 0x17620f3cb0f0e9e 0x88418088191126) (w 0xa2459682110446 0xa5435481610526 0xccc3f78b0f0e9e 0x2264596439986fe))) (q (q (w 0x2c3c3a782930512 0x23fc1ec81e70732 0x1d3c1498289165a 0xcf418041e7961e) (w 0xe6605584b2867b 0x1ef4243821714bd 0x85e07483330fde 0x1a1c28184890fc1)) (q (w 0x2cb410b820b0442 0x1aa40b082930512 0xdfc19987ef052a 0x2c3c3a781e71042) (w 0x206419e85f110ea 0xa4c1448b2d10b2 0x1d3c14a86a902c2 0xdfc19987ef161e)))))) (q (q (q (q (q (w 0x1bac07381c2842f 0x20fc15a80e9091e 0x1dac16389c30bd6 0x208410b81cd03a2) (w 0xa4c1448b2d03ce 0x1d3c14a86a902c2 0xdfc19987ef161e 0xd6c39941c38c22)) (q (w 0xcfc03b41c38386 0x85e1f481c283cf 0x2ac068807d0269 0x34608c807080fb) (w 0x49208cc0fb12b9 0x12ba077c04701de 0x2ffa19ec17d085a 0xcfe28680df03f2))) (q (q (w 0x77451581b90019 0x6000877a86b7 0x21aa1bfc06900b1 0x1e3a1f7c0e701b6) (w 0x240078013002a 0xdc61b8835e802b 0x9721fbc85b020d 0x1364397425d945e)) (q (w 0x116e0338308883f 0x177a238c9730b5d 0x158c59684738aee 0x14bc2c88513083e) (w 0x15dc596441f917e 0x2b3c31685df1176 0x1364358851308eb 0x1ac423a447b883e)))) (q (q (q (w 0x210a23ac41f09b2 0x4c411a81c30aee 0x12442998a490446 0x70e23d847513ba) (w 0x2c2a11ac4610b55 0x11d60e184618512 0x4744cd888913e5 0xa2411a847516da)) (q (w 0x70c2b1829b04de 0x1ac420f84d709b2 0xc3c1888388823b 0x15f43c9411d823a) (w 0x8d63ce848d0387 0x1d543128bd118b1 0x1dec16f83ef093a 0x28943c087790d72))) (q (q (w 0xb0c42785930dae 0x10cc2bb87ee8713 0x1f5c3f486c30ec2 0x17c443a849d155a) (w 0x213c1c482fd0bd6 0x1cb438785610586 0xe741cf838b0976 0x47411a83a30742)) (q (w 0x14ac2d085908713 0x28945328706873b 0xb0c1c5838905de 0xe841d1884f073a) (w 0x193c3614389823a 0x29721cec77b0ec2 0x8d41cf81a50a26 0x107e453886287df))))) (q (q (q (q (w 0x17cc20f864f0ded 0x1c1c51d849d0c5e 0x213c1c583ef144a 0x29221d0c3a30742) (w 0x11c21f7c8bf0a56 0xe7c396899b0ac2 0x8d41c483a10976 0x22fc5854389823a)) (q (w 0xe261c484d90526 0xe7e4c281530ebd 0xe2413783ef08c1 0x131c5bb4389823a) (w 0xfbe58385de8743 0x8d41d089730b4d 0x47608e8389089a 0x8d6278836f1431))) (q (q (w 0xdc21b7c1491065 0x37c4e389b50082 0x7160e284de8713 0xaea1d0c0f301d9) (w 0x754412441f85c2 0x118655c820c8867 0x120c2408b9f0f59 0x11d60a4893e88e3)) (q (w 0x4d223dc2df0a2d 0x5fc615449987f6 0x1e8421585f882ff 0x23ca215c009001e) (w 0x9a42a644b18416 0x8403b426984ea 0x21c41cb8b54897f 0xf8611783e1097e)))) (q (q (q (w 0xf8456081c913ed 0x8bc29a87c90416 0xefc3e243e1827a 0x12fe0ad8143077f) (w 0x19343bb83e10d7e 0xa7456343e1827a 0xe040ef88e68997 0x940df80790412)) (q (w 0x1afc16c82e10e06 0x8042658777097e 0x14cc09e87c907c2 0x1d0203cc22f0a6a) (w 0x26821f0c037051a 0x4ea265c22f0996 0x233c05b820d1296 0x1afc36e80f1132a))) (q (q (w 0x132c3bb815b02a2 0xf8403c83b10f8a 0x8bc09e87c90f26 0x5840a483be80f3) (w 0x6e40e48a4e87c3 0x268456382d305ae 0x4f43e483e10eee 0x1e603c869d045e)) (q (w 0x2684582828f14f1 0x8bc03c80370e82 0x1e609e87c9040e 0x1a740aa813f077d) (w 0x36435f828d077f 0x132e01b80d98e82 0xefe35f829d077d 0x268449382d50e06))))))) (q (q (q (q (q (q (w 0x132c09e823d1856 0x8f41f08776847b 0xf8625f8776847b 0x1e411e893d0d39) (w 0xa2c142870280f3 0x2d9c09e80d91856 0xc1416a83be847b 0x30ac11e8703046e)) (q (w 0xf8406cc13d01b2 0x128c5dd842c847b 0xefe2368bba85ab 0xb342528b511785) (w 0x1e4c091812505b2 0x27ac06a43e18f92 0x4861668121004e 0x2743818b51146d))) (q (q (w 0xdc5db83e10242 0x26c3c987c905aa 0x1b740a4869d10e2 0x1afc06c8777090a) (w 0x11c41d4813d047a 0x311a04dc4850dba 0x4941f084a50b9a 0x52434e8079027a)) (q (w 0x8f435f8b3d008e 0x1ddc24286dd006e 0x263c623407981b2 0x28404f8a570e06) (w 0x26c0238b3d00f2 0xdc09e87c90f26 0x52434e823d0d7e 0x3643bb84850dba)))) (q (q (q (w 0x1e401089da80f3 0x52434e80a114ae 0x3643bb84850dba 0x1f243c9823d0d7e) (w 0x13c08f833c8137 0x1e4c0508a570136 0x1a7411e86bf0f92 0x1ddc24286dd0292)) (q (w 0x6c1bf409b81b2 0x26c16a80d511d2 0x11c434e80790042 0x1e4c24286dd0292) (w 0x1ddc01b813d0f92 0x1e611e86bf01b2 0x30d403682d90259 0x6c034813114b6))) (q (q (w 0x4f43e484a901aa 0x52434e802108e2 0xe5c3bb80f10dba 0xdc11e86bf00f2) (w 0xd9c19e401b81b2 0x4f43e487930036 0x1b740a4869d0042 0x1e41cb877701e2)) (q (w 0x36401b823d0d7e 0x6c25280d08037 0x52434e8021027a 0xe5c3bb80f10dba) (w 0xdc11e86bf00f2 0x295c038401b81b2 0x8400d80a10226 0x3c436e81490d3a))))) (q (q (q (q (w 0x1f243c98079072e 0x3643bb8037027a 0xd6a00dc23d0d7e 0x2ec43889eb05b2) (w 0x24f4078813b016e 0x5840a8869d0dba 0x8f435f801b0f8a 0x1e4c06c80370eee)) (q (w 0x24f200dc13d0f92 0x306c3bb86bf044a 0x19e43e2816302b2 0x2c4c33c406d8036) (w 0x126a00dc06d0036 0x9cc153406d88a6 0x30a437340798b1a 0x1b5437086e90dbe))) (q (q (w 0x1d2a04dc6af0db6 0x29da04ec7cd0b02 0xb042c840d983a2 0x25422583d28227) (w 0x307415e855107ce 0x292412e411f849e 0x10ea090c1f103fa 0x319c571422588aa)) (q (w 0xf4a11ec2bd0aa2 0x9761f28447012a 0xc14160c1c11811 0x89606e822485ab) (w 0x1da1b3c1430c9d 0x39c3b443a996c2 0x30bc3bd43e18fbe 0x674289816487cb)))) (q (q (q (w 0xe741628634888f 0xe7636182ad0ef6 0x2f720c3cb3f030d 0xb4c5a144bf910a) (w 0x85a265c21f03a2 0x2bc4d844cd8aee 0x13960b88a6289bf 0x34205cc0bf0171)) (q (w 0x1c8c37040bf8222 0x44647984b481a3 0xf9225ac8dd0469 0x30f435086e10292) (w 0xbfc43e8b7487cb 0x11ee235847a85ff 0x1b5a068c0d10dd1 0x1ba436d86e11722))) (q (q (w 0x1b82277c6e114e2 0x85417f44fd94e2 0x1f043d887750f5e 0x280c3bd42158f76) (w 0x140e63887e685ff 0xe562b483950fd9 0x1b5c37784fd08f1 0x11e637486db0dc2)) (q (w 0x142e09e806f109d 0x78e0f188f913f1 0xd1a28bc25507b1 0x16ea024c0030092) (w 0x13343fb452184f6 0x92412a82930c5a 0x1ddc24080008a47 0x67400181b48a4b)))))) (q (q (q (q (q (w 0x1b92290c5210a46 0x69426685c506fe 0x95428b85230a42 0xdfe12a83e90492) (w 0x2c7a1f4c2950861 0x132c12a813109aa 0x9543864431851e 0x92614784310492)) (q (w 0x69440186470065 0xa1414784c1098e 0xc0c15d40338516 0xa142658a9d13ee) (w 0x135438b44318516 0x132e14582850e0e 0x13543708b331145 0x304c16a8137099b))) (q (q (w 0xb4c15d828b050a 0x92401984310996 0xcc2188131051e 0x157c40540338492) (w 0x123401a41378b52 0x159c4248249890e 0x4de2d485ad026e 0x16742a4843f0cd9)) (q (w 0xc0e1818a2085ab 0xc0c5b8848716dd 0xba417582e511a6 0x29543484137826e) (w 0x8ac14683171656 0xa145108211045a 0x4dc14584fb098a 0xb9610f891c845b)))) (q (q (q (w 0x1f8a09bc137045a 0x124424486ed0c7a 0x124c5c78c56845b 0xc0e3e9822d0dda) (w 0x82c61481d515a5 0x122c39b87e30d96 0x176c11687bf0606 0x1db440d849b0c5e)) (q (w 0x227409e821f0066 0x4dc3e9844d0d56 0x16a42b382490822 0xba417285ad0346) (w 0x17dc23b4303851a 0xfb418185830c26 0xba417285a90b5a 0x4dc40187a9043e))) (q (q (w 0xb941458c3685cb 0x20f45094137826e 0x1f4c3558b8b171e 0x122c3768145090e) (w 0x17f2172c28d0fc6 0xc0e142828b1136 0x1efc17286cb181a 0x1f8c24584890dda)) (q (w 0x104449d822c85cb 0x1743df848d0fa6 0x5a434486ab0dda 0xc0c09e817702e6) (w 0xcc3b682e508a6 0x6120b4c1371046 0x21b404183db0a7a 0x5ce16584531306))))) (q (q (q (q (w 0xc2c3d1862706f9 0x20040418609103e 0x90c06e82cb08a6 0xa3406786aa8107) (w 0x1c1431085b70216 0x1efa067c0dd14e6 0x104420a848d0106 0x5c067828d0d56)) (q (w 0x208c16584530dda 0x20e019876d0d96 0x20c247828d0821 0x284c0b9892e8107) (w 0x208c16582790106 0xcc3b686cb01ba 0x55414686aa8107 0xb940b486cb0106))) (q (q (w 0x4dc019876d1046 0x282417a864c8107 0x94a067c13d051a 0xa2c06782851136) (w 0x312a067c131027a 0x126c02e862f12ea 0x2cac511841701ce 0x2334405410b8d22)) (q (w 0x1bfc11583bd1442 0x189443f8a230216 0x42e34884170936 0xa34085848f1769) (w 0x234c37b871908a6 0x4dc04180cf050a 0x172a019c0330262 0x1184105827b03aa)))) (q (q (q (w 0x202c10f81a50346 0x4c401981370106 0x15c461388488067 0xe2c2998568819f) (w 0x20c01980ce8217 0xa3c5d18207051e 0x15f424687c48067 0xcc5c481308107)) (q (w 0x1b820b4c48f026f 0xa3c0b4417389aa 0x4c414784cc82d3 0x1e720b4c03302d2) (w 0x12644c441858afa 0x1b9443f882f01b6 0x1e02116c57d0bd6 0x8b62be822d128a))) (q (q (w 0xe82129c36d0ce5 0xb74472832f061a 0x203412a83f51502 0x4c213cc22d086a) (w 0x9e450642858442 0xa4c040427987ea 0x191c1f384c710aa 0x2bb4415408184aa)) (q (w 0x23a44fb428b87ea 0xa2c040428d8376 0x20341fa82790f8e 0x15f43b28593086a) (w 0x20ac1478a0c8103 0x270a145c3f504f3 0x39c49f882f0bd6 0xb2c14a86a48597))))))))) (q (q (q (q (q (q (q (q (w 0x1e041fa8a0d1056 0x15f4372857d0516 0xb2e2be83c5101e 0x5a2172c4bf129d) (w 0x31dc36d416988e2 0xa3456788b085eb 0x6ec12a892d03e6 0xc4c4a0430384de)) (q (w 0xcba0c5c18b031e 0xc0e12a82830606 0x13da185c1a31461 0xc2c28d431786ae) (w 0x131455d432f9522 0xdb60e9820e86af 0x1ae436b81410ce5 0x155c2a4403f807e))) (q (q (w 0xb5612482d48283 0xefa077c16701dd 0x130422f416782f2 0xe8622b8ca486fb) (w 0x12219fc33f0711 0x6a40834049833a 0x25e04b8264820f 0x4820d4c0130855)) (q (w 0xcbc28c412183f2 0xcbe1918c6284cb 0x8f207dc0fb06b5 0x12ec2b5423d9906) (w 0xe260ce8c3886b7 0xe22197c3af065d 0xb6c56743898442 0xf6e2d583bf85be)))) (q (q (q (w 0x4b4113809f1811 0x3521f6c17100de 0x5ca211c04f0846 0x4c409b848f00d2) (w 0x2afa019c1690066 0x4c209bc43d0a82 0x169a0b4c06914fe 0x131c26287ff006a)) (q (w 0x2cac02e8a22806b 0x10ae240882a82e7 0x87c55740338066 0x18b406582828863) (w 0x4600888ab000e 0xb5e16b88a7136d 0x10fe5538aa90019 0x1b1c40782e50dc9))) (q (q (w 0x1d942be875c85cb 0xce147803288af 0x70e24081c30f39 0x1bb2147c2cb1529) (w 0x11a222fc6e112ca 0x117c234c98d0a26 0x89404d887f0c4a 0x1b6c3738353055a)) (q (w 0x1b7c37086af08aa 0x117c23486e8844b 0x1b5a22fc6e114be 0xacc36a8909133a) (w 0x11542ab8b6d0586 0xace31785f30d5e 0x35c45681cd1259 0x1344372446989d6))))) (q (q (q (q (w 0x1ba437686db01a2 0x1b5c01986d281a3 0x16b4161899d0aea 0xd4c23486d488ef) (w 0x1414373822518d6 0x105c23b84fb01a2 0x21fc46f82b30dda 0x117c31786250be6)) (q (w 0x1b8435784550db6 0x2d4c36b40d18dbe 0x115437688ad0066 0x120430c86e0844b) (w 0x123c35780330dae 0xf1c2ac80a28567 0x288c3688459061a 0xe2c1c982930cd2))) (q (q (w 0x25ec52f849d0dd2 0x1b5c159840b0512 0x115436d86d90066 0x92406886ef044a) (w 0x1b84357848d0212 0x1a3c24386df0902 0x28e2478a6f091e 0x2712068c26d0c59)) (q (w 0x2862112c2c7170e 0x302c297426d8a3e 0xdcc28382350a66 0x79c41680168567) (w 0xcc051802d0d26 0x4ac12d893d0262 0xc47c81e30416 0x7f410081f71372)))) (q (q (q (w 0x147c1d98ac5033a 0x1ca41218249091e 0x15241f884810c62 0x12342438a19078e) (w 0xc8c1f38097064e 0xb9437e41e787d6 0x5c20480a90ae2 0xc00bc12b066e)) (q (w 0x13e44dc803d14ea 0x121c240848f091a 0x23e401d801684b7 0x123412d81e50006) (w 0x5e1038481091e 0x1bbc27e896f0da9 0x326201dc68f0dc2 0x24f401d801702a2))) (q (q (w 0x123c24382070002 0x4c200bc0330902 0x954179801718c2 0x1ca431882490066) (w 0xf1c2a483f10486 0xc8c1f3809709f6 0x79c284843f07d6 0x121c24683271432)) (q (w 0x4f4093807a802f 0x1a7c05787428077 0x1ca400b884c812f 0x1ac1c584e2802f) (w 0x1ca44264151893a 0x114c1a984a083cf 0x15c40678835101e 0x5442738626819f)))))) (q (q (q (q (q (w 0x208c22980e7058e 0x2b4c37e80cf0fc6 0x30f454485bf015a 0x7400181e8819f) (w 0x24f40608409066e 0xcc12a8ba3019e 0x1204247848d03ce 0x1ca41f583270646)) (q (w 0xf1c2a4855307ce 0x5e3188487002e 0x33e37785f51911 0x41408080390259) (w 0x54647980a28203 0x5440008a970d79 0x1f04240848d0262 0x188c09341e782a2))) (q (q (w 0x10e4443833a840f 0x96e3d787c108a6 0xb9616f8acd0b59 0xb742318b4f0575) (w 0x166c21e88d90c3a 0x1fb42e387eb06a6 0xcee3eb87b10fe6 0x19cc34588790cf5)) (q (w 0x21e436b43738ce2 0xece36f86d50dde 0x1b6c3d780e70eb5 0xfae034825a878f) (w 0x27f21f8c0e71579 0x8943ad445f94b2 0x25b2231c7af0f62 0x1241c2446988a6)))) (q (q (q (w 0x11544b64049827a 0x1ec43df86bd0d36 0x4c40a880010f5e 0x1204243848d127a) (w 0x36c2cd41518066 0x1dbc3b387690d6e 0x23ba23bc75b0ebe 0x11dc57e86fb1186)) (q (w 0x126646c85890136 0x32c225fca7f087d 0x29bc265c9ff00ba 0xe041ba84f0899b) (w 0xb061608ae689ab 0x2aa41608a37097d 0x27f2271c48d090e 0x2aa424781c70582))) (q (q (w 0x67413684d5096a 0x138c098848d090e 0x4ac18e80a28583 0x145dc84e7814a) (w 0x5c1248487091a 0x13ae2478131127a 0xc84275802d13f9 0x7d40fb82351432)) (q (w 0x24f40ec81f103e6 0x123421f848f0262 0x804273402d890e 0x13cc00588f9007a) (w 0x10fc01689b909f2 0x138c49e81310582 0x123424380170492 0x76414989f6805b))))) (q (q (q (q (w 0x78c32389b910aa 0x6040ca41e39552 0xbcc26a88f90256 0x92425a826d03ca) (w 0x29424780330262 0x31f40f18481127a 0x121c2468017005a 0x4ac11a8c5c832b)) (q (w 0x76c0fa81f7020a 0x9240ca81f103e6 0x29424780330262 0x31f40f18481127a) (w 0x12342438017005a 0x6041a384f6832b 0x23e401e82010256 0x13cc573819d0006))) (q (q (w 0x65455a89b909f2 0x123449e8131014a 0x120400b8249090e 0x123c016803318fa) (w 0x10fc0ea8b3a832b 0x121c0ca802d13ea 0x954426402d891a 0x76e19784f6832b)) (q (w 0x2419689bd066a 0x10fc00b848f0262 0x2aa41598a190a12 0x78e243848d005a) (w 0x8d61e782590aa1 0x197419a83fd03b5 0x2e0c00481e3065a 0x5c4dc81e5046a)))) (q (q (q (w 0xacc50c8509087e 0x4c4243848d1552 0x76a0f1c48f005a 0x19740edc3fd0806) (w 0xcb424781310526 0x142421f8017001e 0x123455482b31432 0x7960f1802d090e)) (q (w 0xcb424781db0261 0x142421f8017001e 0x123455482b31432 0x76e0f1802d090e) (w 0x26f420481c106a1 0x79406481db0cba 0x3c005832d09b6 0x123c49e81e30006))) (q (q (w 0x2864284843f002e 0x12340168aa90566 0x8a451b40c9890e 0x2864284843f0192) (w 0x121c0168aa90566 0x724514402d891a 0x11e2064c19d0382 0x4c45d18c3d03d6)) (q (w 0xcc14882931542 0x1eea0edc1a1033a 0x1ee43e08c5101c6 0x2e643c687b30f62) (w 0x40401d40e380d2 0x38c23c403b827a 0x7961da894083c7 0x8d6202827d0aa1))))))) (q (q (q (q (q (q (w 0x123406481c103b5 0xb4240848f090e 0x12602481e28193 0x78a0edc30f0332) (w 0x2ee4136c207027a 0x123c246800103b6 0xcc243802d0492 0x31f400b80a50902)) (q (w 0xa5424c84090e4a 0x197431685530b1a 0x121c24688cd0a92 0xcc01680170902) (w 0x90c0f280c9091e 0xcc02441db8506 0x4c4000801f0332 0x12ec1a5862d041a))) (q (q (w 0x12342c884e9052a 0x31f4240802d090e 0xc4c064848f0066 0x76c12f840307fa) (w 0x211a024c28303ca 0x83449e41db869a 0xcc024825f8556 0x163420440498192)) (q (w 0xace189830f00b6 0x4c4159845909ed 0x2aac316825f041a 0xcc00b848d0092) (w 0x12614180c9091e 0x123c24682230165 0x289463882248167 0x1bdc61d87071446)))) (q (q (q (w 0x212fc62d0e32 0x121c246813103c6 0x83c24780330902 0x123c24380a50076) (w 0x7c40fc80330492 0x83c49e403b8166 0x84412f81f10076 0x120424782830092)) (q (w 0xcc243802d002e 0xee0f280c918fa 0x1440c1810513c1 0xea024c04d0096) (w 0xdb40f4403b846a 0xa04202855080a3 0xc044618c8e8167 0x11dc10886fb15fa))) (q (q (w 0x6240e988590416 0x154c0f380330362 0x152c4558313077a 0x31f424688b30aa2) (w 0x121c46c803b0192 0x1204019848f0b12 0xec13d802d0146 0x79e14a856c83cb)) (q (w 0x9ec2a541e9802e 0xec0f281e9041f 0x79c107803a83cb 0x74c08241e7802e) (w 0x88447f820b0256 0xff446641d38092 0x74c0c141e98976 0x74e01980490426))))) (q (q (q (q (w 0x2ee45d2845904d9 0x4c40da80010012 0x12340f488ab03a6 0x12040168249090e) (w 0xec064848f0066 0x5c0f380a503ca 0x5940f141e998fa 0x2ee409581f90402)) (q (w 0x74c09881b50002 0x11a2000c0330092 0x30ec51285fd058e 0x438c86910dee) (w 0x2940f48ba3187a 0x120424681e503ce 0x121c01680170492 0x324247803318fa))) (q (q (w 0xfac19d40018076 0x4c4285853108f2 0x640fb81f103ea 0xb740c48adb0362) (w 0x22ac12a803309a6 0x2ec447e81b48093 0x22ac2c5804901fe 0x15b418983bd01ae)) (q (w 0x25041818553098e 0x2cc000864704aa 0x123463e80c90076 0x5c240848f090e) (w 0x261c3a64001805a 0x114c43987748077 0xec3c287790f16 0xd3426784070ad2)))) (q (q (q (w 0x123c4278487137a 0xee24684810772 0x19740e283fd0699 0xee41c1832d0076) (w 0x2b0410881fb03fa 0x123406c88eb0aaa 0xee0d282490902 0x7f411083b903b5)) (q (w 0x189a024c1a503f6 0xe74461849d191a 0x26c23b8afd0df6 0xe2c1dc83ed11b2) (w 0x7dc0fa850b03b6 0x694024820b039a 0x2ce0ce811311fe 0x21fc43d83f1012d))) (q (q (w 0x27fc27f862515fa 0x2364051849d08ee 0x2cc15086170ca6 0xe2c1dc806f027a) (w 0x82c0fb81f503b6 0x12042468a7d0092 0x69424784870492 0x235c26480ce8093)) (q (w 0x13fc312862910fe 0x2ce24e874d13fe 0xef41fe858b0091 0x15b42a9800513da) (w 0xc1b0803b17e6 0x2400c801d091a 0x6dc00b8487005a 0x260ce80010366)))))) (q (q (q (q (q (w 0x4c200cc4531285 0xee27b801d80a2 0x64389404988b2 0x194c02480b30033) (w 0xb42408487091a 0x15b46428009091e 0x133c00b800117e6 0x2fcc2c6856c8167)) (q (w 0x72064c001002e 0x26c23b86fb01c6 0x1234024858911b2 0x123c0168481090e) (w 0x15b42a98c850012 0x7600b800117e6 0x28c230831d0261 0x694246801d0542))) (q (q (w 0x45f9856d0012 0xb401d401d802e 0x2400e8617091a 0xb40284049891e) (w 0x22463d40518012 0x42c0594089814a 0xff40fc82010226 0x81c63389ed0202)) (q (w 0x123442781830ca6 0x674124848f090e 0x740008bf30ada 0x14449e80890092) (w 0x96a04dc0170902 0x194c3a680b30722 0x13841a28071027a 0xef41fe81130396)))) (q (q (q (w 0x35c5dc8c6713da 0x121c016848f091a 0x24f40248553033a 0x15b422c848100a2) (w 0x4642801717e6 0xb600e809b009a 0xe4405980c90225 0xb0c329874d042a)) (q (w 0xb4103812b027a 0x22404d8459009a 0x124028893d0262 0x2fcc2a9856d003a) (w 0x1204243848d190a 0x67400080170492 0xc1410f8448802f 0x13dc56e8130803b))) (q (q (w 0xb42aa831e805b 0x242478001091a 0x123c4b34009802e 0x304200bc48d13fe) (w 0x4c44ff80170afe 0x400483ef120a 0x29ba00bc48d091e 0x5c266402d80ba)) (q (w 0x5e2478001091a 0x400b81bb07dd 0x24f41c240018012 0x2fcc2ab884c8013) (w 0x12662680ac802f 0xcc15540518262 0x22405c82828113 0x26e455862d001a))))) (q (q (q (q (w 0x12340248a390261 0x18b2059c293091e 0x22ec5b6898d0402 0x7cc10581508173) (w 0x32616182ef03f2 0xd5c019820b05f1 0x26c06485ad03fa 0xd405982490172)) (q (w 0x123424385390002 0x46c3c4409b87ea 0x404d80168167 0x2e41fe8934802f) (w 0xd412485570282 0x123424385390002 0x24aa05cc84d0137 0x5c20280b90376))) (q (q (w 0x32618b85348173 0x5c05c89411099 0x2ec44d140b98136 0x22428e40cf81fe) (w 0x24f40ca82e50bfa 0x27dc20f8c208113 0x190c2d640e38c5a 0x22407182df03a2)) (q (w 0xd400b809b0172 0x123429c83f50002 0x6124848f090e 0x109405281830259) (w 0xd7c190832709d2 0xc3406f80cf0082 0x364560822103f6 0x1204243848d11d6)))) (q (q (q (w 0x123c12a8259159e 0xafc12480010a8a 0xe45514017832a 0x1424102853309ea) (w 0xdd41af40898466 0xe6101803909ea 0xbc20083ff003d 0x63c190861709d2)) (q (w 0x1234020835f15aa 0x24f415f848f090e 0x13a41a5845e803f 0x37c27a89bd0b22) (w 0x22401c801f0a1e 0x121c24681b3054a 0x96456784c1062a 0x24f40ca82bf04aa))) (q (q (w 0x151400b81310902 0x4186848f0002 0x7e0ec830c802f 0x5e0008acf002e) (w 0xa92017c30d0001 0xbc25f8089927a 0x5c16982dd13d2 0x12342a2825507b6)) (q (w 0x45678249090e 0x12fc03a8448802f 0x15b420484250302 0xc84193854d066e) (w 0x2a8c1af8ac3079e 0x236c5d88041031e 0xe416982dd03f2 0x121c24681d90576)))))))) (q (q (q (q (q (w 0x9241728481091e 0x45678017145a 0x1c4200bc001061a 0xc3204dc3fd0836) (w 0x123410f80b9897e 0x33e2438001159e 0x27fc019848f192d 0xcc24680cf0262)) (q (w 0x185c44d8008819f 0x8044c64009827a 0x118c3ba40d996da 0xdca06fc6db0f82) (w 0x213c06f856900ba 0x186c1d940e38d9e 0x88442780e30dc2 0x1dd2071c2110446))) (q (q (w 0xdca085c75b18e6 0xb4089c67d0ad2 0x7e442785ad01be 0x216c108822103fa) (w 0x123449e802f097e 0x924240848f090e 0x33c00b8001159e 0x2e40718ace805b)) (q (w 0x4243848d0892 0x1204067802f802e 0xb1c1b740e3891e 0xf1c3ad87750d36) (w 0x88405c411b8e7e 0x123424380e3159e 0x1a408d40b98002 0x2e40988a6f0b2e)))) (q (q (q (w 0xb400b8487091a 0x2132016c48f019e 0x4567824901b2 0x3645d1402d805a) (w 0x1b1c22a84a08173 0x26fc4e885bf069e 0x105c2b8830d01b2 0x38e24082490172)) (q (w 0x12841b2844700c9 0x1b2c2d6845503f2 0x26fc4e8850d069e 0x3640718789061a) (w 0x123424082490172 0x2c9412480d90dfa 0x2a2412480d9090e 0x2494247824901b2))) (q (q (w 0x1a2a032c24901b2 0x1a402e81310442 0x19f205cc211044a 0x280402e81310442) (w 0x17408940b98172 0x4c442d822101c7 0x5a410880b90a4a 0xf94032830d07ea)) (q (w 0x12342438481091e 0x44e2f682fc8173 0x1f043ba810b058e 0xf9403280b90f62) (w 0x2e62468481091e 0x1740b482210ce1 0x2e43ad80690262 0x19ea05cc48d061a))))) (q (q (q (q (w 0x1740348169050a 0x121c24687af061a 0x2be437740b98172 0x19a2085c6d50dae) (w 0xe2c30d83930da2 0x1b6c37084fd0216 0xf94246830d0172 0x121c032848f0902)) (q (w 0x26c1918b9480cb 0x95c2a682950ada 0x194060848d079e 0x2b3c00b80cf005a) (w 0x29fc186409b8002 0x33c0168065127a 0x2e600b8001159e 0x84411080e301bd))) (q (q (w 0xc3442d848f0172 0x33c0168065127a 0x45678481002e 0x2a0a05cc48d090e) (w 0x87433440c18442 0x2e41d986d70dd2 0x216c247884f0ad2 0xb4032893d061a)) (q (w 0x2b3c2408017019e 0x2e624684870002 0x8840608ab30411 0xc5412b8ba30172) (w 0x24f4186829503aa 0x2b3c06780650902 0x2e600b8001005a 0x26c0c780c1005d)))) (q (q (w 0x24f424780b91486 0xb4032830d0902 0x45678017019e 0xbc2868900805f) (w 0xb4032893d061a 0x9245678017019e 0x89c0d640178002 0x6ec4828016805b)) (q (w 0x89c51b402f802e 0x26e4c0853280cb 0x270205cc419018d 0x155c4c680b91266) (w 0x426083150492 0xc1802e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605831139508),(3,1026919682631073927),(4,8265010634868321919009),(6,1026919682631073931),(8,564565342197801861494745579672),(10,113262785069087),(11,133605092655272),(12,1135026965079400541),(13,14362001441),(14,62266801000137702824460432),(15,124807120527531),(20,7822338328240803946633),(22,96218610016391),(23,1094492919032045713),(24,869298093920854161),(25,1581239),(26,9335083945472898482290),(27,117660630597718),(28,71032435610612243782393997),(29,70729761343778824643657872),(31,864778000343892001),(33,8707921672960638042284),(34,13893034048),(36,136353267564591),(40,136353267695774),(42,918831641232777354),(44,1026923531458625582),(45,16376553667),(48,136354073329754),(50,11745435793),(53,871584749913088801011032358944),(54,12987070831177367224352),(60,1103501218603778216),(61,864778000343957537),(62,86448526675461624815624211),(63,963870386419859479),(64,58034269075629479643529248),(65,123159194689632),(66,127242468005662085500534803),(67,544757697290793403921059741836),(68,864791196094283944),(70,103366643605651),(71,12483715223),(75,8043600154838469697559),(77,8892389114248965783727),(78,128657223237738),(81,1094492917421244446),(86,16644685902),(89,9150593972440189042721),(91,87421711753363),(92,1121529912308179113),(95,8154397715624180719752),(96,9335174031210683490484),(97,1022435325195247754),(100,4888635187574875053988144240377903),(104,9335079442970366541992),(108,1139547611231649965),(116,1982678),(117,1825612478804273427332050008104978),(118,8966135553199758000274),(119,8117283551094550700171),(125,8412557569709665673355),(126,986391134678106271),(128,4462669911486872350414054666436754),(129,125903880405126),(131,1026919682832433320),(132,711654513232846881),(134,16644980950),(136,1089988769246068815),(137,228702781145120),(140,1058448728715944075),(141,36225641536942506632260676486966132767),(142,76473745654660274002067614),(143,1094498968627798197),(144,9335174000420800831661),(152,1425454),(153,12765561280206010048535),(155,60154584807748857885839356254906302490),(169,86445058993852977741291542),(171,8264961087019841667105),(179,8301958157414907936913),(180,1058442681065791519),(181,716157013416132753),(182,869298093987979409),(185,6641602578040927420495),(191,1013416031581216913),(194,1597527),(195,37782289539703984942719001),(197,73449143448125039587704966),(198,7158178974346951868550),(203,15089887040847405711394),(204,873793445264703622),(205,873797843311214726),(212,856725236540863406909151633439),(213,8670811988390934077609),(220,11745444009),(222,11678310537),(225,1843395),(245,136353266655263),(246,517249969260297448407461202620828797698114),(247,9298276025712023183453),(267,1982578),(278,58034269075629479643316253),(284,1022419930287661190),(285,8892258482369363951663),(286,73450582465323217091780786),(287,711652310853885985),(291,16242098358),(292,16309264599),(296,1099011913835520147),(297,927847086018789407),(302,121510397894811),(304,819734305139449887),(305,16980476085),(306,73148867591322213893497014),(308,133604757184693),(309,116560246309013),(316,1753281),(325,1581143),(326,8412557565311350792346),(327,76170370380010360813576224),(340,74960522106096258303393944),(343,12986944725439260139545),(344,11585037196439035723823),(348,123314123386405014953541657),(356,1032515439619671655611281924127),(357,76170370379994962885828640),(358,8412728729037172129949),(362,134156727894237),(363,9334921798841533825192),(370,1139531664554606765),(378,7600770210677578539041),(379,76169411027718040785748122),(383,8265006121920630620221),(385,1094477526070411414),(387,12027736550504451858438),(388,57491443542417847953778846112267059206),(389,9335142475223409205418),(390,1917155),(396,75264524556531677361733805),(408,710651029405472784137509625887),(409,1982689),(412,117661570228358),(414,564568668108990981562980049041),(415,9335110960471713652909),(416,9335147006313444819122),(417,1135044011537080521),(420,73449401725068868234485894),(426,139104597278893),(427,130304208887976),(428,13282196222757367775272),(429,76171514204273411079438536),(430,66497856833787026402869393),(431,981897982156300426),(433,73449401725068867697614982),(435,1441187618846138397),(436,1032515441575152628214060523546),(437,307042076882487431396084695084),(440,995415378242396298),(446,1139544311757283542),(447,1121499123834839179),(450,1008893188151312417),(451,12322906976431257542726),(452,6457139636505010118790),(458,1080987069696835665),(459,7896048723000072126550),(460,1012654900665982928595003195398),(463,86446239720617418101612566),(464,37782879876059936313393181),(468,37887561969263292668491353677217603729),(469,8892357587952331268290),(477,117658348625950),(479,1139535512979595432),(482,14631485530),(483,8043708259925788049435),(486,1099011914909573335),(489,981902380739747986),(490,1089990970954113170),(491,16912449623),(492,1982671),(494,16913186940),(495,2031845),(496,8855419042361449373723),(497,981904030141407378),(498,1008911880251703329),(499,133605831123122),(500,1121522216330772663),(507,72846451628423431014703272),(508,684603224963620951),(518,74961665921321318558793817),(520,1117015867252736089),(528,76473745663674068514472104),(529,310373245569466249669661114908320040329352),(531,9187505493132019597506),(533,2031841),(534,8412728726838417309849),(536,106114617548960),(537,129204361732241),(545,9335151509912937783469),(546,9187577560622870315190),(548,113261375897744),(555,14362820666),(557,57491443542417847953778846112267100186),(558,83569393999959),(560,1026926829993582758),(568,1843278),(569,98967590600819),(570,10551929459065653248025),(573,1139534414541709485),(574,66801195268999683409158331),(600,96768432398367),(601,15089733908562725388294),(602,623994324019996184319710838956),(603,1982691),(604,136355885326525),(605,16711983320),(606,819751900950143110),(613,113261912653855),(623,15975128083406243708953),(624,131957033337000),(626,65289410557456870878118033),(628,1121530463741739208),(630,1008911879848984609),(631,343044507239979073989135290770696922464286),(635,113260302041135),(640,14499591248083033849922),(641,1031447472856350753),(648,139104597278901),(650,7140032177226632345236223594078240),(673,8892393620597372199057),(675,1080981022584717456),(691,9150688575525389566132),(706,1855518784564232221),(708,1008911880251736097),(728,14351864145614343323654),(730,3547417),(732,3187015),(735,16644571200),(736,3547451),(738,16242032718),(744,3023135),(749,3547423),(751,98967590600806),(753,16644759648),(754,9335146996967126040758),(761,3547457),(765,129205167055014),(770,139104932823221),(773,3481935),(776,2031858),(779,106114483200145),(780,563003285641371677),(796,1441214007527989280),(797,10551929440373620023313),(799,1121529911972421813),(800,6494033124652764766344),(803,1099011914909311159),(807,1441187618846146589),(808,1139544862318100653),(809,15033876576),(810,73450656238788712510881960),(822,9003105606939157643476),(834,1089950282311917599),(840,810742502202212376),(856,16175112400),(871,1008919576833032288),(889,819735405792378934),(891,837768498281513018),(894,16644522042),(895,12765561280206010277919),(897,963869287847886934),(898,27808651527885493341773846),(905,16912924796),(906,16107069552),(908,1135006073687965820),(912,1121529913046376658),(917,8965959893570152480902),(920,851282596369686674),(922,1121529913046130869),(928,14362787926),(934,16107618416),(958,1950127362490720288),(977,1032515441575152628765896966170),(981,1134987379708313724),(995,1491031),(999,16107880560),(1030,1982551),(1044,1026942225639678146),(1045,2031830),(1047,3383583),(1048,2398346963154150572054),(1055,3383611),(1056,927827294809219100),(1058,136353267761230),(1061,16644751542),(1062,2031798),(1063,1008911880251637793),(1065,14630723674),(1069,132506923163821),(1070,102266796662930),(1071,139104596893867),(1075,1139547611231568050),(1076,1139543212648317130),(1082,3514721),(1083,2892097),(1084,309514329630138468605683433504),(1087,3383643),(1088,2892123),(1089,1589839392301080608),(1092,9335079445721964413122),(1093,1139531664957218976),(1095,9335083931177300951196),(1096,16980418780),(1098,12765628834750780792858),(1099,117659959279646),(1101,869290946961080477),(1102,1139516820342284448),(1103,138552827887740),(1104,3416445),(1106,14315123807345938333762),(1107,16980418748),(1108,136353804664890),(1109,1026919682631073959),(1110,136351656951838),(1111,846779546565206189),(1113,16309330098),(1114,65893393987040002270527634),(1118,3416411),(1119,1139547611231748312),(1121,1134992872366907451),(1123,8929061886975671803965),(1125,121508115734677),(1128,16644964464),(1132,1135030266030686301),(1133,129206173802669),(1135,3383659),(1136,1441187618040840209),(1137,6494024117452704669832),(1138,8966176069101918019757),(1140,12550840474),(1141,102816149790893),(1145,11677589535),(1146,94906506713487256108621874),(1147,7895918117511165567110),(1149,129205167063215),(1151,12685009069),(1153,1139544860908855477),(1155,837765749569536138),(1157,14020088508102268911676),(1159,12765561280206010277917),(1160,1022419931495751815),(1162,7084401006900703273116),(1165,6715331001493094449206),(1172,9298280542513307254996),(1173,1094477526070509718),(1174,1094477526070542490),(1176,10201489432),(1178,136905573990569),(1180,1116971880478793759),(1182,1425561),(1183,10551929440923711389721),(1184,1094498968359362743),(1185,14631223386),(1186,1441220604597633053),(1190,29319698112917294823981078),(1192,104576695564622343550132250),(1195,134156727763125),(1196,1117005966950203423),(1200,309519165923712737481087778833),(1201,927841589400092719),(1208,1121528812326428817),(1211,851283146058317978),(1212,711652309310234648),(1214,819734302320672799),(1215,819754099772031030),(1221,927841588460568607),(1225,8892389116999019921583),(1229,9335079443521531822237),(1231,1558361479949549659),(1234,9298122867041077305433),(1235,100617059377297),(1236,9335174031210750632114),(1239,194068164870176),(1242,1139539910891774106),(1245,16644874355),(1246,9187505488733838868674),(1249,1441220604597854240),(1250,11806479192865622065184),(1251,1139539913106481325),(1252,1139547609687875765),(1254,842273747780214938),(1255,1139540462862180509),(1258,1121529913046163637),(1259,7121294492848293650486),(1260,103366643761299),(1265,7121262966551658831926),(1266,106114416058422),(1269,58639839069350577686372486),(1272,11806208973588706598929),(1274,12282355881),(1275,1026919682631098536),(1279,13825917006),(1282,716156463526002742),(1283,14362591262),(1285,1876150),(1286,1753270),(1289,12987070831177165439005),(1290,927847086958313519),(1291,119861130215514),(1292,8707921672962785788108),(1293,76473745663672971553325268),(1297,810742502202261534),(1298,864790096045736000),(1299,14429896734),(1302,102816283992218),(1305,995415378779332754),(1309,810742502202245148),(1310,15705227370),(1313,968374537145409671),(1316,1139547611231781052),(1318,1058470170803527855),(1320,623994626140594960057253593254),(1321,123709286932626),(1323,8412728724089973784721),(1327,12987016787981905813536),(1331,564566551271195428713596698780),(1332,10604142622),(1333,1139544860908757149),(1334,9335110961021469434012),(1335,12215107614),(1341,133606367969458),(1344,14362574876),(1345,129204428857483),(1346,626464157735231702525732356240),(1347,1121502421631352862),(1348,16644292638),(1350,7121262966551994310710),(1351,12987016787981637378080),(1353,9298276039463032750258),(1355,4612208486566060097565),(1356,7895909108658951888924),(1357,1695774),(1361,981899631557959818),(1365,16175112368),(1368,7674638263316085186705),(1370,9298240006267967209642),(1376,132503701938349),(1377,8043492070650799120522),(1380,9298276039463032807607),(1381,1139543211641249949),(1383,124806650757288),(1387,1012654900665982928595003260938),(1388,68915671624569631903293594),(1389,1094478076094898346),(1391,100617126535303),(1392,9334903784442218922014),(1394,123705662505007),(1396,100617126535337),(1397,1022419931495760042),(1398,136904432869548),(1400,846779546028318867),(1403,16913465468),(1405,927840490828922958),(1406,981870484633411611),(1408,264946977058585753522872246294),(1412,819751900950102150),(1420,1491059),(1421,544755279439118145865691332752),(1422,16644980918),(1424,711654509138894875),(1425,981897979068366865),(1426,16644784218),(1430,1089970077414260850),(1431,981891933634019483),(1436,927847086958968896),(1438,102815948316811),(1440,15369650290),(1442,138555110088899),(1443,1121509568456892494),(1444,1099011913835569335),(1445,76472159018474060840698014),(1446,1139514620849135674),(1452,1134992874514653270),(1454,1139543211641364653),(1455,16644177936),(1458,1121513967241756758),(1459,117660697673909),(1460,11584825526706189361181),(1461,7084401006900703223964),(1462,1139547611231649980),(1468,950361788171845811),(1471,9003105611337204154580),(1474,76472675437228434505547921),(1478,15033327712),(1481,9335079425928473149594),(1485,9664389136),(1488,15033172055),(1491,9298276005923229507643),(1492,14362476560),(1493,136353804320784),(1494,79171682951199),(1495,16711860377),(1496,981871590655615111),(1497,15033688160),(1502,107214867447895),(1503,819754099772031063),(1504,1053929183887835215),(1506,66498779112442267255906444),(1507,76472675473257231524511897),(1508,6493974576207536152712),(1509,118209714184223),(1515,15034138720),(1517,9335174031210683146397),(1520,1134963187700703323),(1522,1134986279256711215),(1523,927843787483856927),(1525,117660295028915),(1526,7674768869354546372753),(1528,1099011914909302966),(1529,9003105606937009897652),(1530,1139547610761838780),(1534,14362869824),(1537,3579078226246335963158),(1538,104576031436796394391986205),(1540,1026919682966642856),(1548,1116976276310319127),(1551,16644489375),(1553,138555109589116),(1554,1491103),(1560,711652310518341665),(1561,12885614656),(1565,981883686357368922),(1569,1139516820207952017),(1572,73450582451812418142527634),(1581,16241918016),(1589,856725236946700783730016108570),(1596,534854176644378894203255701640),(1599,136904567431383),(1600,125906967773336),(1602,133603750527158),(1603,534854175943384603354314457224),(1605,12483739706),(1608,927838291402932368),(1614,878307482668359705),(1623,1135030266232520905),(1624,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2073891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc513848d0995 0x33e0e081aa818f 0x1743e080c10159 0x37e10e848d10f2) (w 0x2a22071c19d15d9 0x121c5928b5f01be 0x2344240848f109e 0x1bf42468481072a)) (q (w 0x33c36780e31672 0x400b848d018e 0xbe240848f005e 0x8a410681bf1325) (w 0xbe0008017005e 0x12202fc05f1961 0x123c0178131091a 0x123c246823a8093))) (q (q (w 0xc5424680c9002e 0xbc09880010982 0x5c05c84d9091e 0x2f2c53740498092) (w 0x2e60178131091e 0x4c4063c48d03d5 0x30454480c1005e 0xa4c37640c1891e)) (q (w 0x1b9427786e909a2 0x12042478487091a 0x67457680008193 0x31c06440df802e) (w 0x120449e83e50182 0x5c247802f0262 0xc3402480b901be 0xa7c42640018002)))) (q (q (q (w 0x60008033002e 0xd8c09680210845 0x24f40d3824905b2 0x5e0b88001013e) (w 0xbe00082490c09 0x178c00082890ca5 0xa6400040498902 0x2e44818c228173)) (q (w 0x308a05cc0010492 0x405c855b0abe 0x30611588f28173 0x1bb2063c2730001) (w 0xef40c340c18182 0x5dc13386cb0a9a 0xcc43b640c9860a 0xb0c16882e3073e))) (q (q (w 0x2bc4ac80c10192 0x1d443df86ab0296 0x15d4057c6ed0fc6 0xb4416487388183) (w 0xc409840c98586 0x164c1648069174e 0xaf44cf854c8063 0x3240188739049e)) (q (w 0x1b4312862710fe 0x1a54229814b082e 0x98405780c10e86 0xa644568845015e) (w 0x123c02480b9018e 0xa5c000848d090e 0x156c42640318002 0x414d884c815f))))) (q (q (q (q (w 0x41e782508173 0xe7c09980968183 0x22d42f5882f10fe 0x15341de826f05fa) (w 0x28c018848f0b12 0x42ad80c10172 0x121c426802f11b2 0x25e00082670902)) (q (w 0x230c35b82cf0edd 0x31c12788b4818f 0x123c24380970586 0x21342ad80c1005e) (w 0xef44ab40978002 0x1a5c35c878b030e 0x25c2ad873b0ef2 0x2e4051884d005e))) (q (q (w 0xbe0188001090e 0x250a04bc55f14d5 0x99c00040b9890e 0x31e08081268183) (w 0x32603489110261 0x188439f84df0d35 0x27544a184390192 0xaec00c863f077a)) (q (w 0x8e414d82bd01ae 0xb6415e884d13aa 0x92404b80c114de 0x123c0008049005e) (w 0x26a00cc48d090e 0x1bfc645409b845e 0x32c404d874c8193 0xe4c0348131061a)))) (q (q (q (w 0x189424e8a5f0716 0x46a04dc0c910fe 0x26c3e08845168e 0x68c2a5854d077a) (w 0x92404b80c114de 0x40248031005e 0x642468487091e 0x121c4a18001015e)) (q (w 0x2e422987128033 0xbc04b80490032 0x200cc2490002 0x9cc2a6409b8536) (w 0x2e600080c1015f 0xf3c00b826f018d 0x26c5a280b9080a 0x4f442783e5013e))) (q (q (w 0xc401780970032 0x924240848f090e 0x6c402840178002 0xc4c247848d0692) (w 0x101413782830512 0x6600080170496 0x8bc180887700d5 0x290c0cd8a830422)) (q (w 0xa1c1f280690262 0x152c18683cf0626 0xa241258273015a 0x120400b80330002) (w 0xbe246848f0092 0x7bc2b88be110a5 0x9cc13785ab005e 0x5c00082890492)))))) (q (q (q (q (q (w 0xcc2df84870092 0xbe00080170512 0x640638a890306 0xcc240848f090e) (w 0x9c414483cf050e 0x924000801704de 0x2ce446189ae8033 0x22d401786fd0a2a)) (q (w 0x9bc2d580190146 0x12341e7828904e6 0x92c0248249090e 0xcc000828707ca) (w 0x2bc2478481002e 0x600080170496 0x5e278835709f1 0x6601b80330e81))) (q (q (w 0xbe28688db1491 0x5c2ad87350889 0x25404988668063 0x1abc16288f4806f) (w 0x1462408a068093 0x2832035c0210c81 0x119c2868a1b15da 0x25f42bd86848127)) (q (w 0x7f42408bf48137 0x120c59140a383f2 0x182056c47f090a 0x7ec1138c3b0536) (w 0x1a403880770e4e 0x2224056867b004e 0x1b7c3d787d90f2a 0x129423f84810906)))) (q (q (q (w 0x352056c485094e 0xd0427a40af84e2 0x90c1a786eb039a 0xef41e08c6b056a) (w 0x37416280490876 0x1abc36a86d7121e 0x12643f883f089a 0x2e623784811501)) (q (w 0x31e2046c08d1169 0xa1c066408f811e 0xc005800d190e 0x1dc0e081fb00aa) (w 0x11bc240848500e2 0x129c252846b08ce 0x62006c3250946 0x15e43e440c1901a))) (q (q (w 0x3c444837d0ffe 0x34038807700aa 0x1294235846f0902 0x1ac4120400d894e) (w 0x2ea202ac1a1034a 0x11c4006848100ba 0x1242f589f0818f 0x32636b86af0daa)) (q (w 0x9f45118121054d 0x2b8404681c104ce 0x30244ec408d8382 0x2b8404680af190e) (w 0x1b7433480c90382 0x12141088055018e 0x11bc23f84810906 0x128c25384a508ce))))) (q (q (q (q (w 0xaf202ac00d015a 0x354057826b1196 0x1b540248584811b 0x121424083ba8093) (w 0x3262a6880c818f 0x26e04d8867054d 0x26c14a8a7b0acd 0x7dc42f81d508e2)) (q (w 0x83410581bb1156 0x9c423780a70116 0x2b92045c8a708ce 0x2dac045409b890a) (w 0x9c404d81310416 0x193c39c408b88de 0x9fc2c086b50e76 0x54c41785eb1922))) (q (q (w 0x23c04580d50152 0x119c24084830032 0xfc05684a3094e 0x1542378485001a) (w 0x120c224408b818e 0x5cc57d408f890a 0x36c09a80a9015e 0xfc241882f0172)) (q (w 0x82c0e8820d0376 0x11bc25384a3011e 0x154063808b090a 0xa32053c0ad001a) (w 0x236453808d1586 0xb0c13782fd1449 0x77405385eb011a 0x83410581bb03a2)))) (q (q (q (w 0x11fc02a808b011e 0xfc25184a708ce 0x362378485001a 0x12635780490dad) (w 0x21fc1cf83fb0871 0x64226847f105e 0x11bc2428b210902 0x17ac327884080ab)) (q (w 0x2f9c237848300aa 0xfc02482530906 0x120c4448055804e 0x34056848508de) (w 0x223c00784810032 0xa9a045c46f050e 0x302046c1a70976 0x2c8435b40a78902))) (q (q (w 0x157c15340af81b6 0x217405388670a9a 0x120400583d30116 0x340e3846708fe) (w 0x1ad405a87048117 0x193c39d40b98d6e 0x1c1431080b50be6 0xef405c8be7121e)) (q (w 0xa9c13382730a9a 0x3214444834b117e 0x128c0e3808d089a 0x120400c803f0092) (w 0x2034242848308de 0x222201fc4810032 0x23401f8027177a 0x120400c80ad0946))))))) (q (q (q (q (q (q (w 0x222201fc00d038e 0x2222024c7730efe 0x23623786c50d76 0xc543c780170351) (w 0xdf42f5888910fe 0x1204241880d0c9e 0x1214028846f089a 0x1d644444017811a)) (q (w 0x50c00b40b58ec6 0x144024808d016a 0x1542408019090a 0x22c1b8803f050e) (w 0x11bc23f8483038e 0x6400680ad090a 0x15e459640178902 0x69c0d2837d0f92))) (q (q (w 0x47c153403f8902 0xafc406818b1436 0x4c3c980ff1726 0xfc4448315001e) (w 0x11fc24080250042 0x3400b846708de 0x120c00a400f890a 0xfa009c48500a2)) (q (w 0x3c00988890342 0x66c0cc8a66801f 0xb7c578808e8027 0x8c009802714ce) (w 0x3c18d83250056 0x11fc237800d002e 0x9740644015890a 0x9343a082bd04e6)))) (q (q (q (w 0x4c00a82db050e 0x5c237847f0902 0xac192831b090a 0x4e006800f0046) (w 0x5616d82671169 0xb7c01388af011d 0x11bc015847f14ce 0x121400b800f064a)) (q (w 0x22fc1534023801a 0x299c0eb80230616 0x11fc009800b002a 0x121400b84a308de) (w 0x3c1a5802b064a 0x22745a5400d801a 0x2bf4057875e801f 0xcc5df87408027))) (q (q (w 0x3414b829d0902 0x129c2418485001e 0x28c154400d801a 0xcc0d182e9060a) (w 0x560198896801f 0x5e01985730e81 0x4fc38240238902 0x1b2c355876d0057)) (q (w 0x1262408b66807f 0xcc50b40558066 0x23601480768117 0x5c49c40a3846e) (w 0x168c02d84710146 0xdf432a829f0552 0x129400a80550066 0x11ac253800d001e))))) (q (q (q (q (w 0x1214240847f08ce 0x207c1e0803e802f 0xa7c154847d0046 0xcc03f8741089a) (w 0x3400a80550116 0x11bc233846b094e 0x5c242848108fe 0x1bdc1e0802a8047)) (q (w 0xb5c3488a3b165a 0x15404580170046 0x1d0403f800f002a 0x11fc24084850066) (w 0x34253846f089a 0x562428050801f 0x76419f80390409 0x11fc241850d136a))) (q (q (w 0x954425401785be 0xccc16f823d1436 0xc34240847f08ce 0xdf423f8655002e) (w 0x205200bc4810666 0x18460c88a91602 0x286a011c0190ae6 0x11342388023061a)) (q (w 0x34007807b08ce 0x5400b84810666 0x36242847f08de 0x3c48a816908e1) (w 0x19542378015002e 0xccc23f848106fa 0x2924415400f801a 0x1954006850d001e)))) (q (q (q (w 0x11fc240833306fa 0x3e2ab8934801b 0x3425183330856 0x91c144810c801b) (w 0x2dfa00bc00d0902 0x11fc240800d0abe 0x24c131402388ce 0x11fc24080231056)) (q (w 0x1db2006c017001a 0x2db42b986cb06ce 0x3417e82c3118e 0x6449f882f0bd6) (w 0x1ec23f80130902 0x120400c8579090a 0x4e24080191866 0x6400bc57d0d49))) (q (q (w 0x23ca009c4810026 0x9bc23882f111fe 0xae52b833c8047 0x2eac0be822700e9) (w 0x2db424083790702 0x11c4034813100ba 0x29c00680230b5a 0x269c64240398026)) (q (w 0x120401c8bab0056 0x4c402e8b6d1122 0x16ac2ae847100d2 0x4c053800d0046) (w 0xd5c0fe84b08027 0x157c00980398caa 0x11c401185ad0b56 0x34448847f0902)))))) (q (q (q (q (q (w 0x12142408a07014e 0x2244213800e8027 0xa2c00c4023801a 0x49a009c0130902) (w 0x30ec17685ab04ee 0x19ec0bc89a7170a 0x1d0c034805d0262 0x120c06b83c701ce)) (q (w 0x4c242800d08fe 0x15613985aa807f 0xcc4bf406185da 0x4c2030c061144a) (w 0x1cec50a8673134e 0x16ac32a82eb00f7 0x1fe04b889106aa 0x22e01982eb0551))) (q (q (w 0x1ec0308039139d 0x1fc2ab808b0eea 0x11d449f863b027a 0x224423f8483007e) (w 0x25c24284810032 0x540068013014e 0x5ec5b6808a8073 0xfe006809705d6)) (q (w 0xbf2030cb6d1055 0x20bc2f580610586 0x30cc00a80390292 0x640538013007e) (w 0x15f43528481001a 0x642c084810032 0x120422b40158902 0x13c0154015802a)))) (q (q (q (w 0x34448812d150a 0xae009801502ea 0xe61bc838100e1 0x16ac59785650055) (w 0x68c1768bc7013e 0x5d4006847f090a 0x2032015c013002a 0x10ac240801916da)) (q (w 0x3c210403f801a 0x1ee2c0873c80c3 0xfc1778061014d 0x54015842b085e) (w 0x4e00688910026 0x3444fb8b4d0575 0x56156889114ce 0xcca015c07b14ad))) (q (q (w 0x4c4e4889100c2 0xa4c123403f801a 0x225c2c0897c80c3 0x16c011803900f7) (w 0x169c3a08471101a 0x12042c68293038e 0xfc2558485001a 0x11fc24289c9002a)) (q (w 0x12044158013001a 0x12042f28264802b 0x16b44e38b5d08f6 0x4c00a800d05be) (w 0x4c00a82e517d6 0x1dd2006c481001a 0x7d456d401385ea 0x9cc288401583fe))))) (q (q (q (q (w 0x12ec13784208047 0x3e06c8b6d001e 0xf9201cc03317f9 0x3a201fc0330922) (w 0x1224002830d1892 0x28b416e80fe80ff 0x954144800711ca 0xc14983e901d2)) (q (w 0x120c03f882b000a 0x1a03fc4890922 0xc03f890707d2 0x6c410681c10362) (w 0xa3c00c40038512 0x24e001893c8117 0x1ba41f084750d4d 0xfc03f808a812f))) (q (q (w 0x14ba051c4830126 0x28c08e85130b1e 0xcc1448293000e 0x123424884890d62) (w 0x17cc4708b9a8147 0xe405183a30c5e 0xc098807f0032 0x120c2468093007e)) (q (w 0xe422e849e8073 0x64051838b1742 0x1234049803f00fe 0x24c1fc40398906) (w 0x28e241848d0032 0x203c03684890789 0x21d424d844d01b2 0x15f42f885df0146)))) (q (q (q (w 0x1fc3e780190c72 0xf6414982890072 0x12340014039891a 0x20c3f440038906) (w 0xc09884830072 0x12340494039808a 0xe62418039007e 0x3b404a80910605)) (q (w 0x1b5a01fc2551282 0x1532022c6e912c2 0x25da041c7310972 0x2464f580fb03ba) (w 0x2b6a049c3f90fd1 0xe6415c40a385c2 0x2be00b869c815b 0x2d63508c31091e))) (q (q (w 0x2e622784511149 0xa7c30b82990d21 0x31e01982468183 0x160404e81cf0e71) (w 0x219c10b40cd8e82 0x376000821681a3 0x15f43c081431501 0x1624240801b00a2)) (q (w 0x38e186803e81bf 0xf7411680190e82 0xf14006847f0002 0x2a0406f800108fe) (w 0x23a417b40fb8002 0x450640ff84aa 0x2b6c47f8aea8203 0x11fc01f80fb03be)))))))) (q (q (q (q (q (q (q (w 0x1caa085c0010202 0x2ec4085829511ee 0x404415808b01fe 0x3423f800101be) (w 0x7f4475808881ff 0x9e456783bf0b52 0x2d434b40018002 0x10c414f88aa8113)) (q (w 0x52c54340b588c2 0x4241c280090182 0xe8439c4009892a 0x285c44f80cd0d6a) (w 0x6a04ec581013a 0x67425a40c18f8e 0x156452b83150062 0x12ec006848309d2))) (q (q (w 0x2f12018c3ad0762 0xd7c01e8a570082 0x2fca01ec3a70622 0x195407d8b3d061a) (w 0xa6c14a89350542 0x12a424284810ab2 0x88408340cd88fe 0x216c22440fb844e)) (q (w 0x11c4242807a8203 0x42614a84810e82 0x12a425d81850755 0x120414a82468217) (w 0x46e0e18a56821b 0xae240802b0e81 0xf2c16e80cd0209 0x2841f98125025a)))) (q (q (q (w 0x134018802b0ab2 0xa8432a80ff007a 0x43414d82950546 0x11fc24184850212) (w 0x12ec25684a50902 0xeb4274402b8952 0x156425480318762 0xf625484bb0236)) (q (w 0x121424181010a8d 0x120449a8655007a 0x13625484bb08fe 0xd1402683ab09c1) (w 0x12ec02d8591126a 0x7407f404d8952 0x16e25684850906 0x2a8c020804b0251))) (q (q (w 0x7d410184f48083 0x120c02d8041010e 0x10625684a508fe 0x236c5518a830891) (w 0x121423f804103f2 0xb4c07f40418906 0x102025c48505ba 0x292020c5590056)) (q (w 0xdec58d80530016 0x17ec224400b810e 0xbcc0dd84850906 0x34252802b0016) (w 0x1214256829f01fe 0x10423f84810caa 0x12ec0268559007a 0x13dc02c40418952))))) (q (q (q (q (w 0x120424186550376 0xf425484bb090a 0x38c152404d88fe 0x104015848108fe) (w 0x12c00e804d033a 0xf42568485009a 0x7ec043401d8906 0x62025c2e7060a)) (q (w 0x2d4098404d813a 0x1294238804b009a 0x11fc25484bb095a 0xcc0158481001a) (w 0x15641868bf08097 0x7402080330096 0xf9c13d803a8097 0x10401e8483061a))) (q (q (w 0x12c1528485003a 0x11c201dc02b033a 0x574022404d975a 0x1b5c37786690daa) (w 0x15f402640458d1e 0x42c2388bc1008a 0xe2c242804b0076 0x34020803d0056)) (q (w 0xee240801d0032 0x3fc17985590015 0xec32a829f126a 0x11fc242803d003a) (w 0x12b42528481001a 0x2e01584a90976 0x120424280110549 0x7600580a68023)))) (q (q (q (w 0x24a42a38a510891 0x6740e481bb0382 0x2c25484850906 0xd6a01dc01d001a) (w 0x12a42418ac10a8e 0x44047800d0686 0x12a425d801d0076 0x1204063800b0056)) (q (w 0x15e43a0401d8016 0x2c24080c68077 0x44456f8388807b 0x11c425684850902) (w 0x7401e819d054a 0x442020c02b0016 0x121424080410442 0x7600e84710016))) (q (q (w 0xf400e80610021 0x12a425d84810016 0x9cc018400b8056 0x2032008c4a90016) (w 0xedc1bd812d01fe 0xa6425684a50906 0xa243a0826f04e2 0x16441a284850902)) (q (w 0x44254800b04e6 0x145848130803b 0xfcc07f83d50136 0xe94085852d1636) (w 0x16443a08011003a 0x9cc138826f0512 0x2c0cf81a30532 0x1294242848108fe)))))) (q (q (q (q (q (w 0x1992002c4ad0952 0x1a3a005c6690292 0x2e005815d029a 0x4600c803f0e81) (w 0x17a002c0050855 0xcc4ff82310066 0xae2a48216803b 0x85a018c54d042d)) (q (w 0xf2410b403d8aae 0x1161e882168083 0x85a025c255042d 0x95c10b404d8ab2) (w 0x16629c84b680a7 0x85a02dc5391251 0x19b410b405f9256 0x21e564821680c3))) (q (q (w 0x85a047ca93042d 0x191c10b409b879a 0x28656d8216813b 0x85a052cb49042d) (w 0x239410b40a78c7e 0x31e0768216816b 0x85a066c7a3042d 0x14e407440e39352)) (q (w 0x3b629c861081d3 0x316a080c5390b89 0x14e458e41058a72 0x42e1a482168213) (w 0x85a086cbdb042d 0x195410b4111925a 0x47645f82168237 0x85a08fc269042d)))) (q (q (q (w 0xda410b412185aa 0x49e1818216824b 0x85a094c8b3042d 0x36410b412b8e42) (w 0xde01b821681b3 0x85a017c02f042d 0x5410b41338842 0x28e0518216802b)) (q (w 0x85a041c083042d 0xfc10b400f801e 0x3fe07f8216807f 0x85a000c001042d) (w 0x37441540118022 0xd4c09b414181da 0xbac1ae89e4826f 0x42420e803a8287))) (q (q (w 0xa7c4eb816c8077 0x52c0b086d30e76 0x54614c8c1e829b 0x1ad41758305151a) (w 0x554369873b0cde 0x4f40a5816102be 0x57624286d282a7 0x1d1423786b5027e)) (q (w 0x279209fc69502a6 0x7438d41539886 0x25fc174889d060a 0x1d14241829d052e) (w 0x4f40a9866f02b2 0x343a2401d827e 0x5620b2c15b02b3 0x743694169828a))))) (q (q (q (q (w 0x760b2873b02d2 0xa843a885710e91 0x1d1409f81630e76 0x5c600e86b508de) (w 0x1c409d80471409 0xa6c3a84071817e 0x11c03780fb0ae6 0x2fe3a3813b140a)) (q (w 0x2fc08a813909c9 0x1d0449e80711052 0x1cf44cd8027091e 0x2a3432040718e8e) (w 0x55c39d829713ca 0x5c4337802700e2 0x7435a899b08de 0x4f439e8747027e))) (q (q (w 0x2a340698640803b 0x1cec14b814313ca 0x3400e813d02ae 0x2e145e3897e804f) (w 0x1c601080251236 0x4ec07d8bc91409 0x19044bf40bf978e 0xb4011874701f6)) (q (w 0x1c449e80bf1236 0x1d1c00e813d004e 0x1cec0a986d2804f 0x9c35a816502d2) (w 0x1ad40aa8158804f 0x2a32038c0270d2a 0x156175816d00aa 0x15439d816102b1)))) (q (q (q (w 0x1c40138695003a 0x1b4c0a5815880ab 0x9e013869500aa 0x19bc369814f02b1) (w 0x222c4f24055804e 0x57c0ac40718d2a 0x19bc00e813d00e2 0x12143a2401d804e)) (q (w 0x15400e873b02c6 0x1b4a00ec0270cde 0x1d1435a8145184a 0x9c2408a0c804f) (w 0x1560b3842c804f 0x1d2038c9630e35 0x25fc19681f906ee 0xc40418275009a))) (q (q (w 0xc6398873d0e8e 0x1d614b889b13c5 0x24f424181570e76 0x20e013813d0922) (w 0x1d6013813d00e9 0x28cc09185790061 0x3bc0238091195e 0x1d1c48d86f302d6)) (q (w 0x1d04245813d0e7a 0x19bc05b801d091e 0x1cec0ab874502c6 0x9c04f893d00ea) (w 0x99c1f180c8803b 0x8405d80d500f2 0x122c09e809f003a 0x19bc05b848f0e82))))))) (q (q (q (q (q (q (w 0x1cec0ab874502c6 0x76013893d00ea 0x41c07d806b0979 0x19bc09e8747003a) (w 0x1d439d874502c6 0x1bca00ec027127a 0xb40dc822711c6 0x19bc05b801d004a)) (q (w 0x1d439d816302ae 0x9c09e8745127a 0x940e08076803b 0x262c00e8005027a) (w 0x7424286d30106 0x1b4c041898a8043 0x212a012c01d090a 0x25452940318536))) (q (q (w 0x11c01d811e808f 0x10a402a804f025a 0x1c201dc4a3085a 0x11e00e84850106) (w 0x4f439e87470075 0x9c04f8025003a 0x884018897e8077 0x8400e8481008e)) (q (w 0xea42574031804a 0x4f439e87470076 0x9400e8005004e 0x2ac44bf403b8062) (w 0x8401280310076 0x9c09e801d000a 0x185c0e3897e803b 0x121436981490e76)))) (q (q (q (w 0x8600e8695004e 0x4f4010800500ed 0x1cec0a4815c8043 0x7434a8021151a) (w 0x19bc0a3815c8043 0x8600e86950042 0x19bc546814d183d 0x1cec0a586d302be)) (q (w 0x1a54010874502c2 0xaa010c027003a 0x5443694025877a 0x1d140b0814b0e76) (w 0x9e010801d0d2a 0x12439d402b890a 0x9c01586d30292 0x7600e86950042))) (q (q (w 0x8626b83af0a85 0x694010899b1595 0x24f404440218a26 0x26f43a04027890a) (w 0x1d1c39e85790212 0x15f463f87c88057 0x6840d385df07be 0x6842394031834a)) (q (w 0x282a01dc1a7034a 0x131c260803b013a 0x4a45bc8b40808f 0x15dc04d4049834e) (w 0x102c25d840d0fee 0x17c43ec8875093e 0x19fc0b189c510f2 0x2aac1c58211045e))))) (q (q (q (q (w 0x130c26384c10a5e 0xc43f38a25098a 0x69c0d281a10e32 0x1a8a027c0470ec6) (w 0x17c414a8875055e 0x102c17d857b0056 0xcac19489bb00b6 0xb1c01887e70986)) (q (w 0x6940d08719144a 0x9c281402b834e 0x20fc2f589c502c2 0x1f9c09482430562) (w 0x68451282c70062 0xac09881a5034e 0xe2c10880430ff2 0x130c260852f1556))) (q (q (w 0x1c640238763098a 0x13c0d381a50342 0x1842468034804f 0x169c45382f108ca) (w 0x13040d382ad0076 0x131419581a5098e 0x11c3b14027804e 0xff41f44027804e)) (q (w 0xf7c5a084c3023a 0x140a015c0310092 0x320201ac031091e 0xaa023c4bb084a) (w 0x1304021402b8076 0x2862021c1a5098a 0x15f400187c90136 0x7842ef83df0206)))) (q (q (q (w 0x1240948ab500a6 0x13040d380430076 0xca40d284c70342 0xe0158027098a) (w 0xd4485877d0cc1 0x1f2404d87d908a6 0x131c26085df0afa 0x9c3fe80310fce)) (q (w 0x28940158719058e 0x1d8c0d281a70342 0xe01d80030ff2 0x15d43e480471005) (w 0x272013c7470b02 0xc26384c10076 0xcc5054003804e 0x15ec00e40038006))) (q (q (w 0xae0018426804f 0x2b62003c003000d 0xc16640318006 0xee00183f6806b) (w 0x4ca021c0030235 0xc07d40478006 0x106020812a8007 0x3743c8857d0f35)) (q (w 0x13e57580868093 0x2da2029c5770f35 0x14c0244055858a 0x2ff408280dc8093) (w 0x1240558ad680a7 0x186149800680b7 0x13da035c0dd0925 0x17c03780c300fe)))))) (q (q (q (q (q (w 0x6bc0e081c70262 0x184003804f010e 0x8e406e80c6800f 0x1c02580f701e6) (w 0x43c08b82d905ba 0x3c407a80a10146 0x13e06e83c4800f 0x302038c5810039)) (q (w 0x1b5a03bc0dd0066 0x2c34b8673028e 0x134236808c8017 0x25e203cc935095e) (w 0x1403c407f890a 0xae5f6802a80f3 0x5243b9807980f2 0x2c07f8005027a))) (q (q (w 0x1b6403c4083890a 0x2c0e0807f0106 0x120c07f81310026 0x1dc09e8485000a) (w 0x2ecc0b080528027 0x1dc009808907ca 0x19603284ec8027 0x1e636c8c9d0d31)) (q (w 0x3fc00582270056 0x4f40328485000a 0xd32015c01300ee 0xb401484dd0672) (w 0x2c03c846d006a 0x1424180ff095e 0x13409e80dd090a 0x4c0158065126a)))) (q (q (q (w 0x2832002c2a300ee 0x14186808b007e 0x2e06e8485001a 0x34165808107ad) (w 0x3740278005090a 0x1b7406788f2800b 0x1400c87ad0e82 0x120c06e84850016)) (q (w 0xa4c5064005853e 0xa24030400b81ba 0xb6416e80428027 0x332014c0dd0216) (w 0x2d451682c301ae 0x24c3e5402b8096 0xd6207849e805b 0x177c01881d111e5))) (q (q (w 0x1d9436389cd0526 0x1b943ed80e701b6 0x3b458c848f090e 0x16a018c0d701d2) (w 0xe6a026c13500c6 0x12ca027c06300ae 0x12428040578092 0x19602485b080c3)) (q (w 0x7b203bc04906d5 0x12407540798092 0x20e02482b880ff 0x2b2043c0490171) (w 0x1c08840498092 0x2261cb8018800f 0xf72046c48501fd 0x3743ea4091890e))))) (q (q (q (q (w 0x23c00f87188127 0x1c14a82870522 0x4bc0a480df0d5a 0x7e019878b0096) (w 0x5bc3f988d90939 0x2f94039806f0716 0x23ec02f8131037a 0x1eac01c80c50f82)) (q (w 0x12c08c80fd01f2 0x24a02fc0070222 0x21d402f86ef127e 0xbf42f585f1105e) (w 0x44416181f901ae 0xcc3c581d9016a 0x2bb4356830d002a 0x24401f8af7052a))) (q (q (w 0x5843f9401581ba 0x49c05e86ad090a 0x7c37780330f16 0x12143f9405f802a) (w 0x17c07886cd02b6 0x1e2c00a801f0dde 0xa540a040158066 0x15f411f808a803f)) (q (w 0x121423f800d0032 0x64619801f0902 0x20aa00fc4810066 0x1c18681d90026) (w 0x11fc019803f011a 0x1204074801f0902 0x7e2a98024800f 0x184032860f009d)))) (q (q (q (w 0x962278451010e 0x12342438a6900d5 0x1aa027c481091e 0x123424784870202) (w 0x384032405f8902 0x25c401185de80df 0x15dc07686c71596 0x123c243848d00d6)) (q (w 0x1ac2bb880f0902 0x12042478487091a 0x123438a806a8047 0x1ce240848f090e) (w 0x115403980230d01 0x15dc24d806d089a 0x123c243848d00d6 0x9418440238902))) (q (q (w 0xc409a80670156 0x21fc1c785770e16 0x8c31786250bb6 0x121c246806b0716) (w 0x17c0278481091e 0x15dc018805e8047 0x123c243848d00d6 0x15dc34040258902)) (q (w 0x201c4a8880e811f 0x1e742ef803b0042 0x27d404781410512 0x13c01280690262) (w 0x1234035857700be 0x21fc240848f090e 0x1d92010c49f0c4a 0x14fc1a78a4d00aa))))))))) (q (q (q (q (q (q (w 0x10e421d88070262 0x1b1c22a8c0500d2 0x842bb80590062 0x18942e0887f00e6) (w 0x1ac011849f0c5e 0x13c2478487091a 0x1204019805300be 0x73409b82b68043)) (q (w 0x10cc2588765100e 0x4c42ef800311d6 0x4c44fa828900d2 0x504340803100d2) (w 0x18942e0887f11be 0x13c0108a8f0c5e 0x1234035857700be 0x174240848f090e))) (q (q (w 0x149a001c05f009e 0x1834324838700ee 0x8e2f983008043 0x174409a40218042) (w 0x15c1ac80e10a52 0x840c8819300b6 0x1842dc8633060e 0x114c22880870106)) (q (w 0x18c1c884150826 0x8c317402180ce 0x861c88021093a 0x8e24e88810611) (w 0x91404c80850ba9 0x1940cb81350786 0x114404380830092 0x86438580310046)))) (q (q (q (w 0x18c03380210436 0x10542b785770722 0x203c43488068043 0xd3c011c0591012) (w 0x22f4305843d070e 0x4d41e185d30bae 0x114c031804900ca 0x9620a808708a2)) (q (w 0xc1c01280e500dd 0x19c20a80870b72 0xcc02980210aee 0x1234035804f00be) (w 0xfd4240848f090e 0x1ac2bb870b0006 0x12042478487091a 0x1c2c018845a804b))) (q (q (w 0x9424e862510fe 0x1ac2bb805f009e 0x12042478487091a 0x8a012c003082a) (w 0x10ec29d834f00f2 0x22f44508439112a 0x15dc018804d0ba6 0x9424b838d0106)) (q (w 0xfd401980530042 0x17c0018413082a 0x121c246806b009e 0x15dc3858481091e) (w 0x123c243848d00d6 0x12340358b190902 0x1f6c240848f090e 0x121c246806b0aee))))) (q (q (q (q (w 0x15dc3fa8481091e 0x123c243848d00d6 0xa5449840038902 0x123c243848d00d6) (w 0x2c640a080030902 0x1234243848f00d6 0x2e3403540038902 0x12042478487091a)) (q (w 0x1d2001c0030043 0x8e49e80330af6 0x121c240856f00d5 0x9a012c48d091e) (w 0x8c01280b3052a 0x123c243848d00d6 0x1bb2011c0030902 0x72012c6ab0296))) (q (q (w 0x2401280330aea 0x84011848107ca 0xb2001c48f0006 0xc34e80098afa) (w 0xa241ab80a0803b 0x23a412e80a68043 0xefc2d480210002 0xc32000c1210006)) (q (w 0xdfc0c64021805e 0x26d40448a6c8047 0x3a2012c0030032 0xf400040278006) (w 0xa2438180d9005b 0xc3a080190526 0xb3c0928112805f 0x124c01c80291532)))) (q (q (q (w 0xcc3bb87930036 0xa243818a2d01ae 0x643a0804b0526 0x1f0c208802f134a) (w 0xc600e840f0006 0xc3401585ed1289 0x114c01880f11532 0x1ddc00d87c3007e)) (q (w 0xa243818a2d0066 0x643a0804b0526 0x74207802f134a 0x2a5a018c0030822) (w 0x29454c8b590aa6 0x2694018844b01ee 0x1ddc3818a2d005e 0xcc144804b0526))) (q (q (w 0x103c00d87410032 0x9c00e80030822 0x7400487c4803b 0xb400740098006) (w 0x3dc17f8830801f 0x12c3bd8a2d01ae 0x24424586e10066 0x1c014808c803b)) (q (w 0x643c98033005b 0xbe23f80030e82 0x1214018c00d0115 0xee004847f0006) (w 0x23402182391459 0x1c144804b007e 0x11fc00280030066 0x1ec0bf8042800f)))))) (q (q (q (q (q (w 0x227c040873f0532 0x121400680030b02 0x11fc002802f0906 0xc50b8007055a) (w 0x50401d800708fe 0x30ca002c0270012 0x1e001801b0066 0x6c03880050292)) (q (w 0x12140288003000a 0x5c00d40098012 0x1600480050006 0x8fa004c88300d9) (w 0xc00d8c330afa 0x186435f400d890a 0x8c5168089002f 0x1424180390f8a))) (q (q (w 0x1e4c00c87410282 0x1afa011c0030faa 0x124c60180390052 0x1f0c149802f0f8a) (w 0x1d040978141000a 0xce00187930032 0x110c09380130195 0x344071844b008a)) (q (w 0x640258141007a 0x502009c0030e82 0xee001874116ca 0xec51680f7002d) (w 0x11fc3e28013002a 0x12c09780050066 0xce00187410032 0xe401180250619)))) (q (q (q (w 0xbc097803f0926 0x50400c8b650526 0x52011c0030e82 0x8c00980f7002e) (w 0x49c149802f0f8a 0x643bb80330152 0x50400280030e82 0x502009c027025e)) (q (w 0x18e409840178512 0x844328820b012e 0x176c17e83010586 0x8e42f812f0be6) (w 0x8c317849b0fd1 0x1401e80d9089a 0x5c021808b0282 0x15f4097800300a6))) (q (q (w 0x50401382930026 0x8e09780030062 0x3c068803707c5 0x126c3eb400f8006) (w 0x3c00a88d90102 0x35c49f882f0c4a 0xe40218029145a 0x4bc0028493002e)) (q (w 0xab40a082930026 0x8c01f83150096 0xc5401680270006 0xc1498023007e) (w 0x11a007c0270282 0x50200ac1410512 0x8409040178526 0x5c00a80d90882))))) (q (q (q (q (w 0x177a00ac141007a 0x2e6a00bc1410512 0x4c4574822700ba 0x862be87b700d2) (w 0x1f43ad86f500fd 0x17cc2ed85b51386 0x2c401a894d0c5e 0x10418c40238c32)) (q (w 0x88c18680230716 0x1e7421a802710b6 0x1edc03481310282 0x11fc3f480130912) (w 0xe440114025800a 0x1fa43db80250f9e 0x140018021002e 0x11fc0298489086a))) (q (q (w 0x4c2be80150122 0x5a010c00f004e 0x5e2be81410526 0x20bc3128a131501) (w 0x28b406b80f7127e 0x840258017003a 0x3c23f80150122 0x2c401380050006)) (q (w 0x3e0018a0d0026 0x4e21b801f0b31 0x56001800f140d 0x2a04029864f0ec9) (w 0x18bc086857d0be6 0x424d830d0032 0xf406c844d0242 0x60a080050006)))) (q (q (q (w 0x642be80090ec9 0x114c03686270056 0xa24021800507ba 0x260a0800b0006) (w 0xb1c43f88a10025 0x1d94312862706a6 0x15f4229806d0f6e 0xc340018a3d07ba)) (q (w 0x241868011007e 0xc1e28003000a 0xa24021800100a6 0x9c0a0800b0006) (w 0xc00a848517ae 0x42458a068003 0x2832000c00f0006 0x3c54d80010006))) (q (w 0x1c0b08ba08003 0x283400080030036 0x9e4000800d0006 0xc05740018006) (w 0x5040018baf0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h59 h92 h95 h111 h115 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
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
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2073891 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u111 Z2203 111),Z3641⟩,⟨(R u1 Z424 1),Z1381,(R u127 (R u111 Z2414 111) 127),(R Z3912 u115 115)⟩,⟨Z667,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2776,Z3995⟩,⟨Z826,(R u98 Z1950 98),(R u63 (R u59 Z3037 59) 63),(R Z4073 u115 115)⟩⟩,⟨⟨⟨Z172,Z4166,Z172,Z172⟩,Z1211,Z2257,Z3741⟩,⟨Z498,(R u92 Z1439 92),(R Z2461 u64 64),Z3931⟩,⟨Z717,(R u98 Z1735 98),Z2859,Z4021⟩,⟨(R u82 Z909 82),Z2045,Z3221,Z4094⟩⟩,⟨⟨(R u65 Z238 65),Z1234,(R u111 Z2304 111),Z3827⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3951⟩,⟨Z779,(R u98 Z1828 98),Z2932,Z4039⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2076,Z3339,Z4113⟩⟩,⟨⟨(R u7 Z314 7),Z1288,Z2361,Z3879⟩,⟨Z631,Z1536,(R Z2696 u115 115),Z3972⟩,⟨Z796,Z1904,Z3003,Z4056⟩,⟨Z1065,(R u34 Z2137 34),Z3589,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4154 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2220 u123 123),Z3682⟩,⟨(R u65 Z440 65),(R u92 Z1424 92),(R u127 (R u111 Z2422 111) 127),Z3916⟩,⟨Z693,(R u34 (R u1 Z1666 1) 34),Z2783,Z4004⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2007 u71 71) u119 119),Z3111,Z4077⟩⟩,⟨⟨Z186,Z1215,Z2262,Z3761⟩,⟨Z512,(R u92 Z1444 92),(R u111 Z2466 111),Z3937⟩,⟨Z721,(R u98 Z1740 98),(R (R Z2884 u55 55) u64 64),Z4025⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,(R (R Z3225 u125 125) u128 128),Z4100⟩⟩,⟨⟨Z276,Z1262,(R u111 Z2313 111),Z3832⟩,⟨Z559,Z1507,(R u59 Z2596 59),Z3958⟩,⟨Z783,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),(R Z4044 u115 115)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2096,Z3439,Z4117⟩⟩,⟨⟨(R u7 Z320 7),(R u82 Z1319 82),Z2368,Z3897⟩,⟨Z639,Z1541,(R (R Z2721 u55 55) u61 61),Z3977⟩,⟨Z806,(R u34 Z1918 34),Z3015,Z4061⟩,⟨Z1074,(R u98 Z2154 98),Z3613,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2233,Z3697⟩,⟨(R u65 Z447 65),(R u92 Z1428 92),(R u127 (R u111 Z2428 111) 127),Z3921⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),Z2793,Z4010⟩,⟨(R u18 Z886 18),Z2019,(R (R Z3118 u123 123) u128 128),Z4081⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1222,Z2271,Z3773⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),Z2488,Z3942⟩,⟨(R u7 Z726 7),Z1752,(R (R Z2907 u119 119) u128 128),Z4030⟩,⟨Z960,Z2057,Z3317,Z4105⟩⟩,⟨⟨Z293,Z1271,Z2331,Z3855⟩,⟨(R Z588 u28 28),Z1527,Z2652,Z3963⟩,⟨Z787,Z1854,(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨Z1051,Z2109,Z3460,Z4121⟩⟩,⟨⟨(R Z401 u71 71),(R u92 (R u82 Z1328 82) 92),Z2374,Z3902⟩,⟨Z647,Z1547,(R (R Z2747 u119 119) u125 125),Z3982⟩,⟨Z814,(R u98 Z1936 98),(R u63 (R u59 Z3023 59) 63),Z4065⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3618,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2252,Z3733⟩,⟨Z462,(R u92 Z1433 92),(R (R Z2456 u47 47) u64 64),Z3927⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2800,Z4016⟩,⟨(R u82 Z902 82),Z2031,(R (R Z3200 u61 61) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z225 65),Z1226,(R (R Z2299 u47 47) u61 61),Z3813⟩,⟨Z541,Z1478,(R u34 (R u18 Z2551 18) 34),Z3946⟩,⟨(R u111 Z763 111),(R Z1798 u115 115),Z2912,Z4034⟩,⟨(R u82 Z997 82),Z2061,Z3327,Z4109⟩⟩,⟨⟨(R u7 Z307 7),Z1280,Z2341,Z3873⟩,⟨Z621,Z1532,Z2691,Z3968⟩,⟨Z792,Z1877,Z2994,Z4052⟩,⟨Z1058,(R u34 Z2119 34),Z3465,Z4126⟩⟩,⟨⟨Z405,Z1341,Z2378,Z3907⟩,⟨Z656,Z1606,(R (R Z2752 u119 119) u125 125),Z3988⟩,⟨Z818,(R u98 Z1943 98),(R u63 (R u59 Z3030 59) 63),Z4069⟩,⟨(R u82 Z1113 82),(R u59 Z2180 59),Z3633,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4150,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R u111 Z2207 111),Z3642⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2416 111) 127),Z3913⟩,⟨Z668,(R u92 Z1643 92),Z2778,Z3996⟩,⟨Z828,Z1955,(R u59 Z3042 59),Z4074⟩⟩,⟨⟨⟨Z176,Z4167,Z176,Z176⟩,Z1212,Z2258,Z3756⟩,⟨(R Z506 u66 66),(R u92 Z1440 92),(R u111 Z2462 111),Z3933⟩,⟨Z718,(R u98 Z1736 98),(R (R Z2880 u55 55) u64 64),Z4022⟩,⟨(R u82 Z910 82),Z2047,Z3222,Z4096⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u111 Z2306 111),Z3829⟩,⟨Z554,Z1500,(R u98 (R u82 Z2583 82) 98),Z3952⟩,⟨Z780,(R u98 Z1836 98),Z2946,Z4040⟩,⟨(R u82 Z1008 82),Z2083,Z3341,Z4114⟩⟩,⟨⟨(R u7 Z315 7),(R u18 Z1297 18),Z2363,Z3881⟩,⟨Z632,Z1538,(R Z2697 u115 115),Z3974⟩,⟨Z797,Z1905,Z3004,Z4058⟩,⟨Z1069,(R u98 Z2145 98),Z3591,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4155 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2223,Z3684⟩,⟨(R u65 Z441 65),(R u92 Z1425 92),(R u127 (R u111 Z2424 111) 127),Z3917⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2787,(R Z4005 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,(R u92 Z3112 92),Z4078⟩⟩,⟨⟨Z187,Z1216,Z2266,Z3762⟩,⟨Z513,(R u92 Z1446 92),(R u111 Z2468 111),Z3938⟩,⟨Z722,(R u98 Z1742 98),Z2897,Z4027⟩,⟨Z948,Z2054,(R (R Z3226 u125 125) u128 128),Z4102⟩⟩,⟨⟨Z281,Z1265,(R u111 Z2315 111),Z3848⟩,⟨Z560,Z1510,(R u59 Z2602 59),Z3959⟩,⟨Z784,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4045⟩,⟨(R u82 Z1012 82),Z2100,Z3445,(R Z4118 u115 115)⟩⟩,⟨⟨Z353,(R u82 Z1322 82),Z2369,Z3899⟩,⟨Z643,Z1542,(R (R Z2724 u55 55) u61 61),Z3978⟩,⟨Z808,(R u34 Z1922 34),Z3016,Z4062⟩,⟨Z1076,(R u98 Z2157 98),Z3614,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,Z2236,Z3703⟩,⟨(R u65 Z449 65),(R u92 Z1429 92),(R u111 Z2430 111),Z3922⟩,⟨Z702,(R u98 (R u65 Z1694 65) 98),Z2794,Z4012⟩,⟨(R u18 Z890 18),Z2020,Z3177,Z4082⟩⟩,⟨⟨(R u1 Z200 1),Z1223,Z2275,Z3794⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),Z2512,Z3943⟩,⟨(R u7 Z735 7),Z1770,(R (R Z2909 u119 119) u128 128),Z4031⟩,⟨(R Z965 u115 115),Z2058,Z3318,Z4106⟩⟩,⟨⟨(R Z296 u66 66),Z1273,Z2332,Z3861⟩,⟨(R u92 Z605 92),Z1528,Z2653,Z3964⟩,⟨Z789,Z1866,Z2965,Z4049⟩,⟨Z1052,Z2112,Z3462,Z4122⟩⟩,⟨⟨(R Z402 u71 71),(R u92 (R u82 Z1329 82) 92),Z2375,Z3903⟩,⟨Z650,Z1548,(R (R Z2748 u119 119) u125 125),Z3984⟩,⟨Z815,(R u98 Z1937 98),(R u63 (R u59 Z3024 59) 63),Z4066⟩,⟨(R u82 Z1107 82),Z2166,Z3619,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,Z2253,Z3735⟩,⟨Z486,(R u92 Z1436 92),(R (R Z2458 u47 47) u64 64),Z3928⟩,⟨Z707,(R u98 Z1730 98),Z2802,Z4017⟩,⟨(R u82 Z903 82),Z2034,(R (R Z3201 u61 61) u64 64),(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1227,(R (R Z2300 u47 47) u61 61),Z3816⟩,⟨Z543,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3948⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1810 34),(R u59 Z2915 59),Z4035⟩,⟨(R u92 (R u82 Z998 82) 92),Z2062,Z3328,Z4110⟩⟩,⟨⟨(R u7 Z308 7),Z1282,Z2343,Z3874⟩,⟨Z622,Z1533,Z2692,Z3969⟩,⟨Z793,Z1888,Z2995,Z4053⟩,⟨Z1059,(R u34 Z2125 34),Z3467,(R Z4127 u115 115)⟩⟩,⟨⟨(R u1 Z408 1),(R u92 Z1369 92),Z2379,Z3908⟩,⟨Z658,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2753,Z3992⟩,⟨Z819,(R u98 Z1944 98),(R u63 (R u59 Z3031 59) 63),Z4070⟩,⟨(R u82 Z1114 82),(R u59 Z2186 59),Z3635,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R u111 Z2209 111),Z3661⟩,⟨Z429,(R u92 Z1421 92),(R u127 (R u111 Z2418 111) 127),Z3914⟩,⟨Z670,(R (R Z1656 u95 95) u128 128),Z2781,Z3998⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3071,Z4075⟩⟩,⟨⟨Z184,Z1213,Z2259,Z3758⟩,⟨(R Z509 u66 66),(R u92 Z1441 92),(R u111 Z2463 111),(R Z3934 u115 115)⟩,⟨Z719,(R u98 Z1737 98),(R (R Z2881 u55 55) u64 64),Z4023⟩,⟨(R u82 Z912 82),Z2051,Z3223,Z4098⟩⟩,⟨⟨(R Z270 u2 2),Z1245,Z2307,Z3830⟩,⟨Z555,Z1503,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨Z781,(R u98 Z1837 98),Z2947,Z4041⟩,⟨(R u82 Z1009 82),Z2088,Z3375,Z4115⟩⟩,⟨⟨(R u7 Z317 7),(R u18 Z1306 18),Z2365,Z3895⟩,⟨Z633,Z1539,Z2700,(R Z3975 u115 115)⟩,⟨Z804,(R u34 Z1911 34),Z3010,(R Z4059 u115 115)⟩,⟨Z1070,(R u98 Z2148 98),Z3595,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4156 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2229,Z3688⟩,⟨(R u65 Z443 65),(R u92 Z1426 92),(R u127 (R u111 Z2425 111) 127),Z3918⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),Z2788,(R Z4006 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2013,(R u92 Z3113 92),Z4079⟩⟩,⟨⟨(R Z191 u66 66),Z1217,Z2267,Z3763⟩,⟨Z517,Z1447,(R u111 Z2470 111),Z3939⟩,⟨Z723,(R u98 (R Z1745 u66 66) 98),Z2904,(R Z4028 u115 115)⟩,⟨Z949,Z2055,(R (R Z3227 u125 125) u128 128),Z4103⟩⟩,⟨⟨Z287,Z1267,Z2329,Z3849⟩,⟨Z564,Z1513,(R u59 Z2608 59),Z3960⟩,⟨Z785,Z1850,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨Z1023,Z2102,Z3456,Z4119⟩⟩,⟨⟨Z395,(R u82 Z1323 82),Z2370,Z3900⟩,⟨Z645,Z1545,(R (R Z2726 u55 55) u61 61),Z3979⟩,⟨Z811,(R u34 Z1924 34),Z3017,Z4063⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3615,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4160,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1191,Z2241,Z3704⟩,⟨(R u65 Z450 65),(R u92 Z1430 92),Z2435,Z3923⟩,⟨Z704,(R u98 (R u65 Z1695 65) 98),Z2795,Z4013⟩,⟨(R u18 Z894 18),Z2021,(R (R Z3198 u61 61) u64 64),Z4084⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1224,Z2276,Z3801⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),(R Z2537 u115 115),Z3944⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,(R (R Z2910 u119 119) u128 128),Z4032⟩,⟨(R Z966 u115 115),Z2059,Z3321,Z4107⟩⟩,⟨⟨(R Z298 u66 66),Z1274,Z2333,Z3866⟩,⟨Z613,Z1529,Z2671,Z3965⟩,⟨Z790,Z1867,Z2989,Z4050⟩,⟨Z1053,Z2116,Z3463,Z4123⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1332 82),Z2376,Z3905⟩,⟨Z652,Z1551,(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨Z816,(R u98 Z1938 98),(R u63 (R u59 Z3025 59) 63),Z4067⟩,⟨(R u82 Z1108 82),Z2170,Z3620,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,Z2255,Z3738⟩,⟨Z491,(R u92 Z1437 92),(R (R Z2459 u47 47) u64 64),Z3929⟩,⟨Z713,(R u98 Z1731 98),Z2804,Z4018⟩,⟨(R u82 Z906 82),Z2040,(R Z3202 u61 61),(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1228,(R (R Z2302 u47 47) u61 61),Z3823⟩,⟨Z544,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3949⟩,⟨Z777,(R u34 Z1813 34),Z2922,Z4037⟩,⟨(R u82 Z999 82),Z2064,Z3335,Z4111⟩⟩,⟨⟨(R u7 Z309 7),Z1285,Z2345,Z3875⟩,⟨Z628,Z1534,Z2693,Z3970⟩,⟨Z794,Z1892,Z2997,Z4054⟩,⟨Z1063,(R u34 Z2126 34),Z3496,Z4128⟩⟩,⟨⟨(R u1 Z411 1),(R u92 Z1370 92),Z2380,Z3909⟩,⟨Z660,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2755,Z3993⟩,⟨Z821,(R u98 Z1948 98),(R u63 (R u59 Z3035 59) 63),Z4071⟩,⟨(R u82 Z1115 82),(R u111 Z2197 111),Z3637,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4153 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u111 Z2214 111),Z3680⟩,⟨(R u65 Z437 65),(R u92 Z1423 92),(R u127 (R u111 Z2420 111) 127),Z3915⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2782,Z4000⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),(R u59 Z3074 59),Z4076⟩⟩,⟨⟨Z185,Z1214,Z2261,Z3759⟩,⟨(R Z510 u66 66),(R u92 Z1442 92),(R u111 Z2465 111),Z3936⟩,⟨Z720,(R u98 Z1739 98),(R (R Z2883 u55 55) u64 64),Z4024⟩,⟨(R u82 Z914 82),Z2052,(R (R Z3224 u125 125) u128 128),Z4099⟩⟩,⟨⟨Z275,Z1259,Z2309,Z3831⟩,⟨Z558,Z1504,(R u98 (R u82 Z2587 82) 98),(R Z3955 u115 115)⟩,⟨Z782,(R u98 Z1838 98),Z2948,Z4043⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2093,Z3405,Z4116⟩⟩,⟨⟨(R u7 Z318 7),(R u92 (R u82 Z1316 82) 92),Z2367,Z3896⟩,⟨Z634,Z1540,Z2710,Z3976⟩,⟨Z805,(R u34 Z1917 34),Z3013,Z4060⟩,⟨Z1072,(R u98 Z2151 98),Z3596,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4157 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2230,Z3690⟩,⟨(R u65 Z446 65),(R u92 Z1427 92),(R u127 (R u111 Z2427 111) 127),Z3919⟩,⟨Z700,(R u98 (R u65 Z1689 65) 98),Z2789,Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,(R u92 Z3117 92),Z4080⟩⟩,⟨⟨(R Z193 u66 66),Z1218,Z2268,Z3764⟩,⟨Z518,Z1455,(R Z2487 u128 128),Z3940⟩,⟨Z724,Z1746,(R (R Z2906 u119 119) u128 128),Z4029⟩,⟨Z951,Z2056,(R Z3229 u128 128),Z4104⟩⟩,⟨⟨Z288,Z1268,Z2330,Z3854⟩,⟨Z569,Z1516,Z2647,Z3962⟩,⟨Z786,Z1852,(R Z2962 u123 123),Z4047⟩,⟨Z1038,Z2106,Z3458,Z4120⟩⟩,⟨⟨(R Z400 u71 71),(R u92 (R u82 Z1325 82) 92),Z2371,Z3901⟩,⟨Z646,Z1546,Z2733,Z3980⟩,⟨Z812,(R u98 Z1932 98),(R u63 (R u59 Z3019 59) 63),Z4064⟩,⟨(R u18 Z1095 18),(R u98 Z2161 98),Z3617,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4161,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1192,Z2242,Z3706⟩,⟨(R u65 Z452 65),(R u92 Z1432 92),Z2446,Z3925⟩,⟨Z705,(R u34 Z1723 34),Z2799,Z4014⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,(R (R Z3199 u61 61) u64 64),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1225,(R (R Z2297 u47 47) u61 61),Z3806⟩,⟨Z539,(R (R Z1473 u31 31) u61 61),(R Z2538 u115 115),Z3945⟩,⟨(R u111 Z754 111),(R Z1795 u115 115),(R Z2911 u128 128),Z4033⟩,⟨(R Z967 u115 115),Z2060,Z3323,(R Z4108 u115 115)⟩⟩,⟨⟨(R u7 Z302 7),Z1277,Z2339,Z3868⟩,⟨Z618,Z1530,Z2690,Z3966⟩,⟨Z791,Z1874,Z2992,Z4051⟩,⟨Z1057,Z2117,Z3464,Z4124⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1334 82),Z2377,Z3906⟩,⟨Z654,Z1552,(R Z2751 u125 125),Z3986⟩,⟨Z817,(R u98 Z1942 98),(R u63 (R u59 Z3029 59) 63),Z4068⟩,⟨(R u82 Z1109 82),(R u59 Z2173 59),Z3632,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R Z139 u71 71),Z4165,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1210,Z2256,Z3739⟩,⟨Z497,(R u92 Z1438 92),(R (R Z2460 u47 47) u64 64),Z3930⟩,⟨Z715,(R u98 Z1732 98),Z2805,Z4019⟩,⟨(R u82 Z907 82),Z2043,Z3220,Z4093⟩⟩,⟨⟨(R u65 Z237 65),Z1230,(R u111 Z2303 111),Z3826⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3950⟩,⟨Z778,(R u98 Z1826 98),(R u59 Z2928 59),Z4038⟩,⟨(R u82 Z1000 82),Z2070,Z3337,Z4112⟩⟩,⟨⟨(R u7 Z310 7),Z1286,Z2358,Z3878⟩,⟨Z630,Z1535,(R Z2695 u115 115),Z3971⟩,⟨Z795,Z1900,Z2998,Z4055⟩,⟨Z1064,(R u34 Z2131 34),Z3561,Z4129⟩⟩,⟨⟨(R u1 Z420 1),(R u92 Z1375 92),(R u127 (R u111 Z2411 111) 127),Z3911⟩,⟨Z666,(R (R Z1630 u31 31) u64 64),Z2761,Z3994⟩,⟨Z823,(R u98 Z1949 98),(R u63 (R u59 Z3036 59) 63),Z4072⟩,⟨(R u82 Z1119 82),(R u111 Z2201 111),Z3639,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
