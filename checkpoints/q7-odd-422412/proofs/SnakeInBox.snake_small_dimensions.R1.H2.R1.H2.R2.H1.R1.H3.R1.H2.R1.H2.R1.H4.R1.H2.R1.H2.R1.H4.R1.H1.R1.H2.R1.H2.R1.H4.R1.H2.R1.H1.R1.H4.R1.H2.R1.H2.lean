import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16644874360) (lf 548871) (lf 548871)) (lf 1360121175480811534) (lf 14564384919) (lf 3408175)) (node (lf 113811198697611) (lf 3825655833) (lf 827491) (lf 3359083)) (node (lf 32437539397651) (lf 1876173) (lf 139104396091627) (lf 15369175064)) (node (lf 56628003266567) (lf 12322848423588720623630) (lf 70926621024345) (lf 117659958689846))) (node (node (node (lf 13355786375) (lf 138554706460786) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 16711885001) (lf 3506491)) (node (lf 1812127763) (lf 1116994424628641944) (lf 15504007335) (lf 3473779)) (node (lf 1286173) (lf 1035941177416278150) (lf 132507057660081) (lf 131951865233436)) (node (lf 7046897705) (lf 62127843418129) (lf 16980549821) (lf 128655343566906))) (node (node (lf 1138699) (lf 1482805) (lf 1794261) (lf 3440973)) (node (lf 954862087519248530) (lf 102816283967642) (lf 136905372803273) (lf 3416479)) (node (lf 1319065) (lf 1663051) (lf 16309313715) (lf 14631067738)) (node (lf 58827831877675) (lf 63228026216531) (lf 3227907) (lf 15369617486))) (node (node (lf 24740957888523) (lf 11437260579666835947542) (lf 6376054863) (lf 3473755)) (node (lf 14429905047) (lf 21475344440) (lf 129207851638955) (lf 117657408552976)) (node (lf 1384611) (lf 1679437) (lf 9298262528114529304756) (lf 102266258800686)) (node (lf 8633859947400709554314) (lf 2007253) (lf 3375389) (lf 14630559834)))) (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 1777753) (lf 3162419)) (node (lf 13892968591) (lf 8120639529) (lf 1876195) (lf 3539307)) (node (lf 50031738724379) (lf 56630687948871) (lf 139104396091597) (lf 133051108442136)) (node (lf 100617059377319) (lf 114912858300559) (lf 13872528070709319761976) (lf 126456051843126))) (node (node (lf 11208417415) (lf 32439284424723) (lf 1794139) (lf 3408193)) (node (lf 10403111059) (lf 1414164371814629418) (lf 66528037642343) (lf 3252619)) (node (lf 10805813403) (lf 7047028745) (lf 132506990543024) (lf 11677319203)) (node (lf 12416524455) (lf 14027448521) (lf 1056831) (lf 138550948364346))) (node (node (lf 2885902347) (lf 12685090997) (lf 16980336853) (lf 3457359)) (node (lf 30238247673863) (lf 139100906021037) (lf 9150666052579048063144) (lf 3359103)) (node (lf 1335331) (lf 58829174300683) (lf 68727597867123) (lf 15436374118)) (node (lf 90068884478223274941366282) (lf 120410953375891) (lf 3350935) (lf 133054732320846))) (node (node (lf 25839664226315) (lf 101717107957911) (lf 1712289) (lf 3318163)) (node (lf 31337759301653) (lf 175930450886712) (lf 129207784521898) (lf 131951059927056)) (node (lf 1482921) (lf 14027432139) (lf 2040023) (lf 119858445107246)) (node (lf 7315234859) (lf 48934106587207) (lf 3178789) (lf 131956025983066)))) (node (node (node (node (lf 1335443) (lf 131957099724906) (lf 1335443) (lf 1335443)) (lf 96218677297294) (lf 66526426865689) (lf 3408183)) (node (lf 1225023080250851340) (lf 136901614297269) (lf 1892455) (lf 3408241)) (node (lf 12550627475) (lf 118211393167559) (lf 9298226494919463764140) (lf 95667980976156)) (node (lf 127005338427527) (lf 936862535504150670) (lf 1121530463204868280) (lf 136351656640566))) (node (node (lf 13745036271623) (lf 92484965266054652776169490) (lf 1558297154224275482) (lf 3522881)) (node (lf 14161240211) (lf 103916399648939) (lf 57731273269289) (lf 3449251)) (node (lf 10805764239) (lf 13490512009) (lf 64329148555315) (lf 12482723875)) (node (lf 15637815465) (lf 16174948557) (lf 8658067569) (lf 15435874371))) (node (node (lf 13624254603) (lf 16443220149) (lf 2072781) (lf 3408215)) (node (lf 10268893331) (lf 1135011022429847708) (lf 59930565173291) (lf 3473791)) (node (lf 811043) (lf 113813212455051) (lf 68727329415221) (lf 16107462768)) (node (lf 102815948431499) (lf 1089988771796639890) (lf 3514795) (lf 14362124374))) (node (node (lf 43433863553039) (lf 12416639127) (lf 63229100089443) (lf 3342691)) (node (lf 101715631349911) (lf 680003) (lf 68726792478797) (lf 10939990040)) (node (lf 1876149) (lf 15906513101) (lf 1990839) (lf 128654538260526)) (node (lf 12684992683) (lf 52232641470487) (lf 3326245) (lf 15436914790)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 797232803100295312) (lf 16711885015) (lf 3522871)) (node (lf 114910844690577) (lf 136901614280857) (lf 1612345848116068390) (lf 3539313)) (node (lf 14698373275) (lf 127008023109831) (lf 1657395039200706664) (lf 117658213859356)) (node (lf 8486322024707295297670) (lf 1712209) (lf 208915800236148) (lf 117660227125306))) (node (node (lf 756688309946753158) (lf 102816619585683) (lf 14698569931) (lf 3293509)) (node (lf 15944596496403) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 10738647182) (lf 15638143177) (lf 1666395641519685682) (lf 13825761358)) (node (lf 1400875) (lf 16174948497) (lf 1056881) (lf 16912449603))) (node (node (lf 11476885643) (lf 31339772796967) (lf 16980222109) (lf 3539287)) (node (lf 12282159251) (lf 516143) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 1859747) (lf 129207314768011) (lf 139104664576181) (lf 16644333688)) (node (lf 129204361715851) (lf 14564368595) (lf 3522833) (lf 131955757547606))) (node (node (lf 11745239183) (lf 828762948696850582) (lf 1053968771944571042) (lf 3457383)) (node (lf 7969822186296669536392) (lf 1679561) (lf 68727060930605) (lf 10201096216)) (node (lf 56628003282983) (lf 52232238784583) (lf 1117025763931635894) (lf 138550143057966)) (node (lf 15906349229) (lf 12617969311018801217558) (lf 3244331) (lf 16108003440))))) (node (node (node (node (node (lf 548883) (lf 16912449637) (lf 548883) (lf 548883)) (lf 1360121175480778766) (lf 14430134423) (lf 3440943)) (node (lf 11745222791) (lf 8120639543) (lf 860261) (lf 3391851)) (node (lf 50029725442067) (lf 1876181) (lf 132507057873101) (lf 126454038577176)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 13872528070710125199448) (lf 119858981978166))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 14564270233) (lf 3522875)) (node (lf 3422740499) (lf 1116994424494424216) (lf 15503777959) (lf 3506547)) (node (lf 156132597514260) (lf 1035945575462789254) (lf 132506789224625) (lf 133051376877596)) (node (lf 7046766601) (lf 62127843385361) (lf 16980484285) (lf 131953878499386))) (node (node (lf 2885787659) (lf 7852171315) (lf 1794253) (lf 3359055)) (node (lf 954862087519273109) (lf 103916399665309) (lf 136905372803241) (lf 3441021)) (node (lf 1319057) (lf 50033081294923) (lf 16309182643) (lf 1335397)) (node (lf 32438747488267) (lf 50033618214931) (lf 3260675) (lf 126457662455886))) (node (node (lf 24740957921293) (lf 11437260579666835849238) (lf 1576312102422495310) (lf 3490139)) (node (lf 7896026202252887867526) (lf 175930450886712) (lf 129758144512202) (lf 119856431841296)) (node (lf 1417379) (lf 5436448843) (lf 9298276040562678857908) (lf 11677491246)) (node (lf 8633913990596238000266) (lf 1745045) (lf 3391773) (lf 15369715802)))) (node (node (node (node (lf 1335431) (lf 133056342933606) (lf 1335431) (lf 1335431)) (lf 96768768688294) (lf 48934106603545) (lf 3195187)) (node (lf 7600842263877932630150) (lf 8120639513) (lf 1908965) (lf 3309933)) (node (lf 10537361555) (lf 56630151012359) (lf 139104396091565) (lf 136349643374616)) (node (lf 127005338443943) (lf 114912858267791) (lf 16712114409) (lf 128655075131446))) (node (node (lf 13355901063) (lf 63225878470707) (lf 52232909905947) (lf 3440961)) (node (lf 12013723795) (lf 1414164371814629402) (lf 62129454243913) (lf 3375481)) (node (lf 10537361557) (lf 14027399367) (lf 132506722107568) (lf 11678277678)) (node (lf 15637749927) (lf 132505178595529) (lf 778303) (lf 13825065027))) (node (node (lf 5033517067) (lf 12416622741) (lf 16980336845) (lf 3490127)) (node (lf 47832447000599) (lf 139100906021021) (lf 8855486620552901755048) (lf 3383707)) (node (lf 319523) (lf 58829979607051) (lf 66528306159701) (lf 15704342563)) (node (lf 102816082665643) (lf 133605361344659) (lf 3416479) (lf 136353267253326))) (node (node (lf 43431850270731) (lf 12416639155) (lf 14564335777) (lf 3514795)) (node (lf 48932092846089) (lf 21475885112) (lf 1941613) (lf 133050571571216)) (node (lf 1876137) (lf 1679563) (lf 2039991) (lf 11677769774)) (node (lf 7315234829) (lf 48934106587159) (lf 3195173) (lf 133055537627226)))) (node (node (node (node (lf 89070240874630) (lf 133056611369066) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849709) (lf 66526426767385) (lf 3424567)) (node (lf 1225023080250851336) (lf 101717107875993) (lf 57731273482311) (lf 3441009)) (node (lf 14698111123) (lf 127007486189767) (lf 9298240007367613317292) (lf 100066027552796)) (node (lf 8486322024707362447522) (lf 114363102478478) (lf 2072701) (lf 138550679928886))) (node (node (lf 22541129293831) (lf 102816619602099) (lf 1558297154224209946) (lf 3547567)) (node (lf 14161436819) (lf 103916399648923) (lf 66528037642313) (lf 3473785)) (node (lf 10403111055) (lf 14564335817) (lf 64329148424243) (lf 12483584058)) (node (lf 12416524425) (lf 14027432081) (lf 1056893) (lf 15704342595))) (node (node (lf 10403045515) (lf 16443154581) (lf 1679517) (lf 3424599)) (node (lf 10268893319) (lf 1135011022027194524) (lf 1630362445917470794) (lf 3506559)) (node (lf 1368227) (lf 129207314800843) (lf 68727597867093) (lf 16241279011)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3547567) (lf 15369683030))) (node (node (lf 43433863536647) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 119307817394327) (lf 811075) (lf 68726792478765) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 1941709) (lf 1892567) (lf 131953073193006)) (node (lf 15906218155) (lf 52232641372183) (lf 3211559) (lf 15704342629)))) (node (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 1080961229026328720) (lf 14564384921) (lf 3359035)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 1612345298024710182) (lf 3359091)) (node (lf 120409073868947) (lf 118211393151111) (lf 1657395039200706640) (lf 119857237147676)) (node (lf 1384489) (lf 44535523155985) (lf 208915800236140) (lf 119859250413626))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 14698569883) (lf 3342661)) (node (lf 29139004497941) (lf 103366643826858) (lf 136905372803303) (lf 3219847)) (node (lf 10335993998) (lf 14564270217) (lf 1666395090623021106) (lf 14362001443)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 3162371) (lf 117661569302606))) (node (node (lf 13624369291) (lf 31339772698647) (lf 1135026967093543068) (lf 3359067)) (node (lf 14429642899) (lf 4228341815) (lf 130307900334283) (lf 100065222246416)) (node (lf 368681) (lf 981897982156300426) (lf 139104933028053) (lf 16912449571)) (node (lf 129205167022219) (lf 1745107) (lf 3424537) (lf 133055269191766))) (node (node (lf 13892722831) (lf 1515577) (lf 1089997568963535010) (lf 3506535)) (node (lf 7969822190145161576584) (lf 1745097) (lf 62129722466349) (lf 113259898847256)) (node (lf 56628540153895) (lf 52232104501263) (lf 2039929) (lf 102266795671606)) (node (lf 8707709976289488486540) (lf 12617996333166656798742) (lf 3309867) (lf 16241279077))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913309820) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 14430036119) (lf 3457327)) (node (lf 13892706439) (lf 66524279136281) (lf 893029) (lf 3457387)) (node (lf 32437539397643) (lf 125358554317000) (lf 132507057873069) (lf 128653061865496)) (node (lf 88858040197222780681601030) (lf 12322848423038629232654) (lf 13872528070710125199416) (lf 12214640694))) (node (node (lf 11208351879) (lf 63225610018867) (lf 16711884953) (lf 3350935)) (node (lf 10134659219) (lf 1531963) (lf 1044962122311188646) (lf 3539315)) (node (lf 156132597514252) (lf 1035945575865442438) (lf 132506990739664) (lf 136349911810076)) (node (lf 10920940896786378440712) (lf 14027448525) (lf 139104597409980) (lf 133053390143546))) (node (node (lf 1812062219) (lf 12416622771) (lf 2072795) (lf 3408207)) (node (lf 1237015) (lf 139100906021045) (lf 132506789159081) (lf 3473789)) (node (lf 10805813401) (lf 58829979639883) (lf 1099011914909499570) (lf 1876131)) (node (lf 58827831894059) (lf 63228026183699) (lf 3293443) (lf 128656685744206))) (node (node (lf 918820095555379338) (lf 11437260579116744491030) (lf 1777873) (lf 3539291)) (node (lf 1253401) (lf 175930450886712) (lf 129758144512170) (lf 15369109520)) (node (lf 1482915) (lf 7315529805) (lf 2040051) (lf 113261375242286)) (node (lf 8633913991695749628042) (lf 1761367) (lf 3490077) (lf 126458467762266)))) (node (node (node (node (lf 1204363) (lf 136354877866086) (lf 1204363) (lf 1204363)) (lf 96768768688270) (lf 66526426882121) (lf 3277107)) (node (lf 44531361898505) (lf 66524279021593) (lf 1941733) (lf 3285391)) (node (lf 10537361547) (lf 98530627489893313900199942) (lf 139104127393965) (lf 138548666662936)) (node (lf 100617059360903) (lf 113813078204559) (lf 16712016089) (lf 131953610063926))) (node (node (lf 13356032135) (lf 63225610002451) (lf 50033349713947) (lf 3473729)) (node (lf 14161207443) (lf 1414164371814563866) (lf 66527500755017) (lf 3408249)) (node (lf 10805797015) (lf 14564270279) (lf 1990771) (lf 12214255651)) (node (lf 12416589993) (lf 16174948559) (lf 210015311609918) (lf 14362001475))) (node (node (lf 9597722763) (lf 16443187381) (lf 2072789) (lf 3539279)) (node (lf 47832446984211) (lf 851282596235411612) (lf 9150634525732254580904) (lf 3408255)) (node (lf 352291) (lf 120410416455883) (lf 66528306159669) (lf 15704809578)) (node (lf 96218878664843) (lf 1089990970954121427) (lf 3449251) (lf 138552290541646))) (node (node (lf 25839664226311) (lf 101717107859607) (lf 14497218720) (lf 3162467)) (node (lf 10330573028832560988180) (lf 581699) (lf 68727060930667) (lf 136349106503696)) (node (lf 1482925) (lf 15906480331) (lf 1990887) (lf 15369355310)) (node (lf 1351139264859291660) (lf 52232775721031) (lf 3227941) (lf 136354072559706)))) (node (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 14564384981) (lf 3473719)) (node (lf 114908697059465) (lf 136901614297257) (lf 1612345848116297798) (lf 3457393)) (node (lf 12550627467) (lf 113812943986823) (lf 1974385) (lf 102265050841116)) (node (lf 8486285992611741450374) (lf 114363102445710) (lf 1711438235534524524) (lf 12482797626))) (node (node (lf 22541666230281) (lf 102816485367955) (lf 1558295504352788506) (lf 3178821)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 66528037642281) (lf 3506553)) (node (lf 10738679958) (lf 15638077641) (lf 1666395641519816786) (lf 1335363)) (node (lf 15637881001) (lf 16174948553) (lf 8658034801) (lf 16107044931))) (node (node (lf 11476787339) (lf 9002857885867424759956) (lf 2072733) (lf 3473751)) (node (lf 12282175639) (lf 516155) (lf 1630362445917470762) (lf 3539327)) (node (lf 1400995) (lf 120410416439435) (lf 68727597867061) (lf 16241680498)) (node (lf 102816082649227) (lf 1744981) (lf 3383707) (lf 126458199326806))) (node (node (lf 9731956875) (lf 12282388631) (lf 106994141352965631956762658) (lf 3408231)) (node (lf 7969714099905612644488) (lf 630857) (lf 59930564993069) (lf 100065759117336)) (node (lf 1368103) (lf 1695823) (lf 1892535) (lf 133052584837166)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3309863) (lf 15705350250)))) (node (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 1080961229026295952) (lf 16711885013) (lf 3391803)) (node (lf 7674638256168252850316) (lf 833265998702641304) (lf 15638257863) (lf 3391859)) (node (lf 120409073868939) (lf 127007486173319) (lf 1657395039200673872) (lf 126454307012636)) (node (lf 3825541159) (lf 62127843434569) (lf 16980549869) (lf 15369453626))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 14698504347) (lf 3211591)) (node (lf 46731190542357) (lf 103366643826842) (lf 132506789404873) (lf 3375485)) (node (lf 10805813401) (lf 15638012041) (lf 16443662563) (lf 14362632278)) (node (lf 25841543503883) (lf 1728595) (lf 3187075) (lf 119860592590926))) (node (node (lf 13624500363) (lf 34638307581975) (lf 6376087639) (lf 3391835)) (node (lf 12282159239) (lf 4228341807) (lf 130307900334251) (lf 102264245534736)) (node (lf 434221) (lf 1053955576194228362) (lf 139104933028021) (lf 16912769148)) (node (lf 6862972516324592599178) (lf 1777877) (lf 3490073) (lf 136353804124246))) (node (node (lf 11745222795) (lf 3825655861) (lf 1089999767986790562) (lf 3539303)) (node (lf 7969822190145161560200) (lf 1876169) (lf 68726792233005) (lf 117657945423896)) (node (lf 30239724199943) (lf 12322848423588720623686) (lf 66528306077785) (lf 12214362166)) (node (lf 1433647) (lf 12617996332616565440534) (lf 3391789) (lf 16242221170))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 972895731106496662) (lf 3522863)) (node (lf 113811198697607) (lf 3825541145) (lf 958565) (lf 3506539)) (node (lf 50029725442059) (lf 1630279) (lf 139104127639725) (lf 131951596797976)) (node (lf 88859811084653856798556166) (lf 114912858300615) (lf 13872528070710125068344) (lf 15369420854))) (node (node (lf 13355835527) (lf 63225878454323) (lf 9150562459341049888920) (lf 3375425)) (node (lf 10403094675) (lf 32439015923739) (lf 1908841) (lf 3309941)) (node (lf 156132597465100) (lf 1646665) (lf 132506990739632) (lf 138548935098396)) (node (lf 11879653543) (lf 132505178595533) (lf 1056863) (lf 136351925076026))) (node (node (lf 2885804043) (lf 12685058227) (lf 1794205) (lf 3440975)) (node (lf 47830433718291) (lf 103916399599773) (lf 136904835670185) (lf 3539325)) (node (lf 10805813393) (lf 50033081278475) (lf 2007157) (lf 15435874339)) (node (lf 90067113590792198824411146) (lf 120410819158163) (lf 3326211) (lf 131955220676686))) (node (node (lf 1171471) (lf 101717107957927) (lf 1777825) (lf 3211615)) (node (lf 13745439023113) (lf 21475885118) (lf 129758144315562) (lf 128652524994576)) (node (lf 1417385) (lf 12249124497688531386380) (lf 2040039) (lf 117659421818926)) (node (lf 3020251149) (lf 52232775721043) (lf 3522845) (lf 128657491050586)))) (node (node (node (node (lf 1335435) (lf 138553901154406) (lf 1335435) (lf 1335435)) (lf 96768768655502) (lf 66526426882073) (lf 3359031)) (node (lf 1224988445433233416) (lf 101717107974297) (lf 2007269) (lf 3375473)) (node (lf 12550643867) (lf 98531217785703672605851654) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 127005875364007) (lf 114363102478534) (lf 16711884985) (lf 133053121708086))) (node (node (lf 7305658333200028598407) (lf 63225878437907) (lf 1558297154224275530) (lf 3506497)) (node (lf 12013756563) (lf 11584834533905444192282) (lf 66527500754985) (lf 3424633)) (node (lf 10805797007) (lf 15638012103) (lf 64329148555347) (lf 12215148598)) (node (lf 11879653513) (lf 14027448465) (lf 8658067577) (lf 14630469699))) (node (node (lf 10403029131) (lf 12685058197) (lf 1745053) (lf 3359063)) (node (lf 47832446984199) (lf 1135011022429913244) (lf 1925227) (lf 3441023)) (node (lf 417827) (lf 129206509478091) (lf 68727329415253) (lf 16107044899)) (node (lf 129204361732267) (lf 981902380739747986) (lf 3482023) (lf 119861129461846))) (node (node (lf 43431850270727) (lf 12416639143) (lf 1859683) (lf 3309923)) (node (lf 10330573028832560988168) (lf 614467) (lf 62129722712109) (lf 138548129792016)) (node (lf 1876141) (lf 1712333) (lf 1990871) (lf 126455514972206)) (node (lf 11879686315) (lf 52232775720983) (lf 3309861) (lf 138553095848026)))) (node (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 14564384969) (lf 3506487)) (node (lf 97317584773263) (lf 136901614297241) (lf 1612345848116297766) (lf 3482023)) (node (lf 14698111115) (lf 118210990497927) (lf 13577380161132188991568) (lf 113260167282716)) (node (lf 8486322021408760414342) (lf 113813011087502) (lf 1711438235534524524) (lf 113262180548666))) (node (node (lf 40133852274697) (lf 133602810945683) (lf 12765570287405265141786) (lf 3195205)) (node (lf 1220629) (lf 102816351084699) (lf 108807456308923179341512744) (lf 3539321)) (node (lf 10738679950) (lf 14027399305) (lf 1666395641519816754) (lf 13825064995)) (node (lf 8560118009301034123400) (lf 14027399313) (lf 1056889) (lf 16643981379))) (node (node (lf 13624270987) (lf 1499191) (lf 16980287645) (lf 3490135)) (node (lf 14429659287) (lf 516151) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 1466531) (lf 129206509461643) (lf 112434676543674628493180980) (lf 16643981347)) (node (lf 129205167055019) (lf 7852466261) (lf 3457297) (lf 128657222615126))) (node (node (lf 9731956871) (lf 12282290327) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 7969822190145161576596) (lf 11953940565911115726914) (lf 68727060930637) (lf 102264782405656)) (node (lf 30239724216359) (lf 52232238784587) (lf 1761463) (lf 136351119769646)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3424553) (lf 16107044965)))) (node (node (node (node (lf 11208302727) (lf 136355683172466) (lf 11208302727) (lf 11208302727)) (lf 1080961228892078224) (lf 14564368537) (lf 3440955)) (node (lf 1204243) (lf 1116994424628740248) (lf 15638257831) (lf 3424627)) (node (lf 8043618171440365453450) (lf 963883583378350214) (lf 132507057856689) (lf 128653330300956)) (node (lf 7046766631) (lf 62127843434513) (lf 139104664527037) (lf 126456320278586))) (node (node (lf 900812294652559497) (lf 8929043885775664726162) (lf 120410617757850) (lf 3342663)) (node (lf 117108257235091) (lf 103366643761306) (lf 128108608430249) (lf 3391869)) (node (lf 1319069) (lf 8560262142083443769480) (lf 16309313747) (lf 14630469667)) (node (lf 58827026571307) (lf 50033618231379) (lf 3195139) (lf 13825253454))) (node (node (lf 15944059559947) (lf 11437260579666835947558) (lf 6376087631) (lf 3440987)) (node (lf 14429642887) (lf 4228309039) (lf 130307900137643) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 1053962173263995018) (lf 9150688575524852891828) (lf 100067235512366)) (node (lf 8633913991695816810658) (lf 16443449557) (lf 3522841) (lf 138552827412566))) (node (node (lf 13892706443) (lf 3825655849) (lf 1876069) (lf 3342697)) (node (lf 1269787) (lf 1745101) (lf 110016824868412175078228012) (lf 119856968712216)) (node (lf 56628540203047) (lf 12322785372643846045710) (lf 66528306077753) (lf 113261912113206)) (node (lf 1360121175480811558) (lf 119311441649815) (lf 3359023) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125227fc48509fd 0x125a412c2ed05e6 0xc12413c14b02a2 0xcac1c948298666) (w 0x1b2c339482b872e 0x180a417c627105b 0x1b2c31348318d62 0x20d62e986309067)) (q (w 0x1ac4357483785d2 0x161441dc62b1073 0x1ac4349483d85d2 0x1b2c2ff483f8d5e) (w 0xb6416b875e9083 0x2116254851c9087 0x16b2423c4a90b05 0x1b242d646d38da6))) (q (q (w 0x1aac425c5d51093 0x213e36586aa909b 0x1abe2e686af0b0d 0x20b435548518506) (w 0x2156365861a90a7 0x161c42bc83b05d1 0x216e2e7867890b3 0x2134423485d8936)) (q (w 0x20ce41985fe909b 0x213c307485f85d2 0x172c30e82a8909f 0x218616a85ad0d9a) (w 0x218e1ca83691051 0xc12432c6cb0d1d 0xb54424486786a2 0x174435a48498baa)))) (q (q (q (w 0x21a631382e68d6b 0x21ae2d686c90baa 0x75c108486d85aa 0x21c60bf81fe90df) (w 0x804434c84110d1 0x21d6085813690e7 0x4e242fc85f03fd 0xb5c3bd487781a6)) (q (w 0x218c1cb487985aa 0x21ee0e2820090c7 0xb6443ec2d50ec1 0x55c11e801290ff) (w 0x220e0a181389103 0x4ea304c6b90c11 0x2194339488581c2 0x162441f8518910f))) (q (q (w 0x22262d784ed0952 0xcac19083a70609 0x223631382e49117 0x7cc2d2488f8baa) (w 0x2154313489183e2 0x225617282a91127 0xb8244bc5010a49 0x11b244cc5d50c4e)) (q (w 0xeb4236489b8846 0x227e16582bc913b 0x1eea450c0d70271 0x4d409b80d70112) (w 0x229604481369147 0x3d2453c73d0025 0x1dfa454c41b01ae 0x4a455c75f0112))))) (q (q (q (q (w 0x22b63af872f00fa 0x80a457c5d50d79 0xb5417345ff8bfe 0x22ce34b86489163) (w 0x17fe31385d50bfd 0xed423648b59162 0x22e6335864a916f 0x184a45dc27b05c1)) (q (w 0x1b0431448bd8b9a 0x230617388bf8d7e 0x1882461c6cb0cb5 0x1b0430e45d18ba2) (w 0x17462e886628c3b 0x1af2310c7410025 0xb6417347419186 0x1fbc22e87de918b))) (q (q (w 0x23263ae8012918f 0x18ea399c7330025 0x17262f882f70b92 0x11342f8c3a90609) (w 0x233623688cb88a2 0x17c2467c319071d 0x1b3c2d645f18886 0xc12469c5cd11a3)) (q (w 0x2356211841f08a2 0x113418248d7919a 0x235c3de48d988a2 0x2243de48db8fc6) (w 0x11843e748dd8ed2 0x1afc2cc48df88be 0x1f4c46b87ba91c3 0x1ef2471c45d08be)))) (q (q (q (w 0x1812472c62100fe 0x50445446058b9e 0x239e03f80129153 0xc12474c8410d79) (w 0x11743c148eb874a 0x11743f148ed8f02 0x1d1400948ef8fa6 0x4a478c3050e8b)) (q (w 0x1cf43e78113022e 0x183a479c45f08c2 0x213c13148f58d96 0x1ad635a858691ef) (w 0x23e613188f50c4d 0x193a47dc6b10ca5 0x23fe35588fd8d96 0x240628e85d30d31))) (q (q (w 0x212c31346318c62 0x241639780129207 0x181a483c6970da1 0x242e10189098ba6) (w 0x191a35ac6b50cad 0xa0c3ee490d91f6 0xc12488c781121f 0x1b0435f444b8896)) (q (w 0x175430d82aa9227 0x245e45889158c4e 0x4da48cc0890275 0x236a48dc11500fe) (w 0x22410648db888a 0x1f4c39e8172923b 0x247e31a82f68e7b 0x1d76402875d02e5)))))) (q (q (q (q (q (w 0x842490c62905cd 0x1f409b492384ee 0x249e0688134924b 0x1cbc00989298222) (w 0x18bc173472f8ef6 0x24b608c813a9257 0x24be03f807d0ec9 0x46408a81110c41)) (q (w 0x24ce0eb820a9263 0x45449ac07d0275 0xb6416b88aa926f 0x44416b89049273) (w 0x444009493b822a 0x75c273493d822a 0x23e647c82ea927f 0x4d24a0c5ff05cd))) (q (q (w 0x1b2c32149438226 0x251e360865c928b 0x252e21889498ca2 0x193a4a6c5b70fb9) (w 0x216c32a464f9132 0x20c641886129133 0x253e1c7836b0609 0x63c1084951874a)) (q (w 0xe4c191805d12a7 0x1f924aac081072a 0x12624abc80b0782 0x1cac00949598952) (w 0xf8c09580c092b7 0x1ce4009412b814e 0x2040ea820c8e73 0x222e445852a92bb)))) (q (q (q (w 0x13320cac1530329 0x257e2948527066a 0x14744b0c5cf0d29 0x1a06365868092c7) (w 0xab24b2c31d0729 0xab24b3c5d50c36 0x5a414f4969838a 0x172c470429f8542)) (q (w 0xa862a485870d5a 0x23862d585a710ad 0xba22cbc4d10b2d 0x16ac2d385ff8bfe) (w 0x1a7a4b6c17f12d7 0x25be30f869f8d62 0x25c62d585a705c5 0x14424b9c6cb0d35))) (q (q (w 0x6d4295852706e2 0x8e415e437182d6 0x25de0d6821892eb 0xb924bcc31b005d) (w 0x25f62cc897b917e 0x18424bfc6810d79 0x22bc34d49818d82 0x169c11585370b32)) (q (w 0x260e3558588915f 0x202a4c2c48d0a21 0x1f6a4c3c5730ade 0x26264c387d50ada) (w 0x262e12282490579 0xb924c6c9130d59 0x7c40f04915922a 0x21449e82bd0582))))) (q (q (q (q (w 0x1ae42dd498f80fe 0x57c00285e91323 0x265625385849327 0x1a724cbc06712d9) (w 0xfbc13049998d82 0x172c35586110b0e 0x169c34d869d0baa 0x213c2c343ef8b56)) (q (w 0x14e41f883e704c2 0xfbe2d585a707de 0x1f542a485670fb9 0x22321f8c9890fbe) (w 0x263a2e5c5ab0b4e 0x1b0433a469b8472 0x15cc3ee469d8d3a 0x15a43ea498f901a))) (q (q (w 0x25024c7c98f0ace 0x15a43ed499b82fe 0x15bc3ee499d8aca 0x1f6a4cfc99d103e) (w 0x1e3a4d0c7810ae2 0x26864d085770ade 0x268e2d585a710e5 0x16ec00249a5838a)) (q (w 0x8ac4c445bb8b7a 0x269e19583228b7b 0x38c1cb83930aea 0x26a6003800d06aa) (w 0x1a42357c6af0d85 0x26a409d46919226 0x26ae01583949353 0x16224d4c1171351)))) (q (q (q (w 0x172a427c263109e 0x172e131860f0baa 0xe4a4d6c5ab0502 0x183a4d3c397134e) (w 0x7bc0f149af911e 0x26ce36086009363 0x83a4dac8c10b31 0x9824d8c2111362)) (q (w 0x55410849af935e 0x26c64d889b782a6 0x26e614082830e15 0x64a4ddc8930559) (w 0xcdc01f419382a6 0x1dda01fc19312f2 0x1d7a0c9c7a7038a 0x17421f49798506))) (q (q (w 0x25fe4bf84d8937b 0x188a4dfc17f04c5 0x15242cc45d38ba6 0x1eec2b487ca8c47) (w 0x270e062813a9383 0x27160ac848908f5 0x4e24e3c8550d79 0x173c30a49c9810a)) (q (w 0x16402d84e89397 0x273e0dc82ac939b 0x186e2ea82110c36 0x16524e8c353072d) (w 0x15c27449d392f6 0x15241f749d580aa 0xba24ebc22b07df 0x12a42c449d98506))))))) (q (q (q (q (q (q (w 0x277628084e493b7 0x18b2321c8650c85 0x6e410848658b9e 0xb410749df82ea) (w 0x16ac2d3891493c3 0x278e0eb820c922b 0xba4432c8650d29 0x279e115891493cb)) (q (w 0x27a62b585690f01 0x11ea4f5c62d05cd 0x11ea4f6c5670aca 0x7724f7c5710aea) (w 0x1640428089127a 0x27c60aa81350272 0x4ea225c4490895 0x4d24f9c43b0806))) (q (q (w 0x129c19f49f5815a 0x27e634b868493ef 0x27ee0f981f70419 0x27f60f881f50419) (w 0x65a4ffc1a70419 0x83410881a70052 0x26c402c82109403 0x272e4e586789407)) (q (w 0x1a0a502c22b0555 0x18463088a078d82 0x282627585470b49 0xe52505c4eb0a35) (w 0x3440094a0d8756 0x11c44cf4a0f81a6 0x169c4584a11931e 0x285619d81b69427)))) (q (q (q (w 0x129250bc4bd0a49 0x26cc3414a1982ea 0x26ce0bf82028d07 0x1f3250dc4eb0a49) (w 0x11042f84a1d8a92 0x256a50fc46d0be3 0x1ce2510c0850112 0x44c51087650106)) (q (w 0x4e409a805311ba 0x21de04288769447 0x1622512c1130e65 0x169c4ed4a27881e) (w 0x28ae276859a9453 0x28b604280290275 0x19da517c4ed0a35 0x110c1824a318d62))) (q (q (w 0x28d61ee83049467 0x146251bc0890725 0x13460ff849709a2 0x149429481b10999) (w 0x105420b83049473 0x98c41881fe9477 0x28fe2108304947b 0x1972520c32d0609)) (q (w 0x28ec203465d9302 0x290e0b382a29303 0x26061b584391301 0xc12522c853092d) (w 0x11045194a4787b6 0x242e48586b69493 0x86a525c40f0b0d 0x98a10dc21d02ce))))) (q (q (q (q (w 0x134210ec4991396 0x173c34786030cf2 0x184c30a85d50b9a 0xa1425482630c1e) (w 0x13460bf85ab0b4e 0x169c28e88870931 0x173e1ac843e8b9b 0x23aa443c9f909ad)) (q (w 0x23a42cd48eb8752 0x169c0e284ed0402 0x1ec1c848e98b56 0x2241cb49cb875e) (w 0x293e1d6838e949b 0x16ac0bf890b1451 0x181e48086069217 0x2406310845d114d))) (q (q (w 0x1f8a378c6f10025 0x166a528c7c108be 0x29562ea8a538d7a 0x18d2418c83104c5) (w 0x18d617b80051322 0x2f405c80370062 0x264a01bc0ed01de 0x158a4c8c2230452)) (q (w 0x1fb22b1c5a104a2 0x4a52bc7cb08be 0x117c39c416182c2 0xed41824a598c42) (w 0x1e0c22f877e94b7 0x1bec22f86fe94bb 0x29861b7846c94bf 0x298e17c82ff084e)))) (q (q (q (w 0x237c3de845d0f75 0x1f4c23087c094cb 0x1ce423088a694cf 0x29ae11d82c094d3) (w 0x1f5a2e4c5c902bd 0x1b7a536c7c508c2 0x1d9a537c6e108c2 0x1f1a538c76508c2)) (q (w 0xaaa539c7d908c2 0x11743cd4a758ba6 0x42438c4a778f32 0x5fc3ba4a798f9e) (w 0x984131822b1016 0xba431385d50c1e 0x1f922eac5ab0b4e 0x1da2307c7d508ba))) (q (q (w 0x1bfa53dc76708ba 0x28aa53ec6fd08ba 0x11743f44a7f8b4e 0x50c09b4a818fb2) (w 0x9441694a8380ea 0x122423c4a858b42 0xc7e196831e88f3 0xe3a543c1411251)) (q (w 0xdac21f4a8986a6 0x2a364a386cc9517 0x3ba547c5ad085e 0x11ea146c035051a) (w 0x98223dc56f0ae6 0xf0411584310cba 0xd1c31a465d85b6 0x16cc1724a918686)))))) (q (q (q (q (q (w 0x21662db88589527 0xaf2288c3730a21 0x295432d4a958232 0xcc401e465b885e) (w 0x12ec29540218042 0xf0c1df8634807b 0x108c20f8304952f 0x28fe20e8a3e9533)) (q (w 0x144252dc3b114b5 0x2a6e295852503ee 0x1a1634286970cc1 0xd1454ec4d9085e) (w 0x27fe4ff8210953f 0x2a8602d80530725 0x1a8a366c6cd0b59 0x2a8e33185350cd6))) (q (q (w 0x1b22552c1b30075 0x184a447c5ad111e 0x16b2309c26111a6 0x14043bc48d38da2) (w 0x2a9e2da85af0ee6 0x2aa644081f303b9 0xfea31dc63b05ed 0x19e212ec49b04ba)) (q (w 0x12a424a85ad120e 0x214c2c446798ee6 0x1dbc3b984a9092a 0x22fe45f859a90a7) (w 0x1dba429c97910a5 0xa7c0db46798cf2 0x13a402a8aa8836f 0x2a9407a49078a82)))) (q (q (q (w 0x1bcc05f814101ee 0x25e42c48409081e 0x103c1428588817f 0x4c05f8a0f0de6) (w 0x1acc2b8875f00fe 0x12a428b86950d2e 0x1ddc52783af0ee6 0xe5c1c783990aca)) (q (w 0x1cac2b787670646 0x195a34ac76f09d6 0x29543644a0f8cd6 0x76c4404a558b5a) (w 0x1d8449e82c0954b 0x29d436a4aa985b6 0x1134529877894eb 0x12a424a86730d96))) (q (q (w 0x7cc46c85128ce7 0x11bc4294a5389d2 0x214e17f876d14a6 0x4dc09d814101c5) (w 0x2a940ee800d139a 0x15c42a284e9120e 0x11b41cc837c920f 0x12b420f81411522)) (q (w 0x32c06784950de6 0x1ac41fd8677019a 0x19ac367864b0cae 0x1ca43b186d30b5a) (w 0x117c18483d50ed6 0x150426e8aa9019f 0x214c282890708de 0x15943bb830907c2))))) (q (q (q (q (w 0x1a543b2856f0ece 0x15c43af876f0ed2 0x11bc33944dd8e56 0x13ac3b6877314a6) (w 0x1cac483464b85fe 0x16542be84948caf 0x1b2c35886bd0cee 0x16b2339c6c90d9e)) (q (w 0x195c23786731086 0xf843bc864b0a0a 0x1ddc2b884dd089a 0x15bc3b383090aca) (w 0x1da434a876508be 0x1376220876f09d6 0x4da30cc6330c31 0xa14309464b80ae))) (q (q (w 0x210c52a46578196 0x23643bc46738ae2 0x13ac3b686730d2b 0x11b2339c56f14f6) (w 0xb6c52a49078282 0xf842a288810ec2 0x11243bc49cd94e2 0x19cc1a98359139a)) (q (w 0x136c2b8856f0ebe 0xe3a224c4eb09ba 0xe5a26ec393004e 0xc1c1848765010a) (w 0x1d9c2b8876f10a6 0x15bc22485650eee 0x214e1d684dc8ce7 0x1bcc4e6c1410269)))) (q (q (q (w 0x210c3098657018a 0x13a411082b712f2 0x1d9c2b8875f0a8a 0x184e2b287770ade) (w 0x976328867504b9 0x97436086bf0b35 0x13ac309846f019e 0x1de418485650eee)) (q (w 0x1d9c2b8875f0a02 0x11bc067425d8ade 0x1d840ee82db09d2 0x1414429876504ba) (w 0x1c3b7872b0ce6 0x1ddc3b385710ebe 0x1da422483e10aca 0x3d2067c56f14f6))) (q (q (w 0x50406981390036 0x102420786f307c6 0x15943bb8767019e 0x1622067c56f0892) (w 0x97636586ab12f2 0x210c309c8570b11 0x1dbc3b984a912f2 0x195c0a086f28ce7)) (q (w 0xe5401588430272 0x1d7c00480071442 0x1ddc2b787670ae2 0x19cc1d682210aca) (w 0x29ec2b287770ae2 0x50443b46578ade 0x195c20786f30ce7 0x33c26d835b0a8a)))))))) (q (q (q (q (q (q (q (w 0x15bc3b3800705fe 0x11241f085650eee 0x1dda067c56d0882 0x33e0678aa70aca) (w 0x11261c784dd0645 0x9762d6825d0d91 0x1db406783730609 0x8ee11d887e819f)) (q (w 0x13a232bc4a90929 0x1a442ca46bf8682 0x291a52ac51714a7 0x33e067876d06e6) (w 0xd5c2748055072d 0x1a52552c3230026 0xff234ac76d0b62 0x33654b8a91019a))) (q (q (w 0x23ac553c34f0891 0x12ac28e4aa9860a 0xf0c1df80171522 0x1b2c34783f507f6) (w 0x1b3c35886530d92 0x1a5c324838306fa 0xbda1dfc3090da2 0xa2c37943c38c72)) (q (w 0x18e64bc82e48957 0x125424d819f0971 0x198e33586628973 0x10fa11dc23b1085) (w 0x29d42d64aab823a 0x1dbc426877294eb 0x2abe4bc8a92955b 0xd6a558c3ad1471)))) (q (q (q (w 0x2ace27284e300ba 0x1de255ac44114f5 0x19e255bc5af089a 0x10a4559846f1086) (w 0x1dbc3b2830905fe 0x2aee22087689573 0x15943bb85711572 0x2ae62b78767019e)) (q (w 0x60c1a383430199 0x125424d837d095a 0x1a5c32986770c92 0x16b436786d10d62) (w 0x10a4559846f1086 0x1d7c3b587290ec6 0xbfc2b287770ae2 0x1d9c3b2830907aa))) (q (q (w 0x28e41cc8abb0ade 0x15943b7876d1572 0x239c09b40cd819e 0x2fa324c93d1252) (w 0x151455286ab0156 0x19e4364846f0d96 0x19243b082db0b5a 0x504339846d075e)) (q (w 0x1cac204840f0de6 0x1dcc25487670ebe 0x15943bb80cd0ede 0x210a05fc5710ade) (w 0x96c24c46d18ae2 0x194c33b858907f6 0x1b3c36586b10d56 0x2fc36885ad0d92))))) (q (q (q (q (w 0x1dcc25487670ebe 0x15bc2b287770ede 0x2a3421840bf8ae2 0x1c4416d81090b5a) (w 0x19cc324844f0ec2 0x103c1f486f30282 0xf74236425b8e56 0x96c368825c87d3)) (q (w 0x1d9c2b8875f017e 0x1dcc25480cd0ade 0x2ac43b785650eee 0x1db406684410ed2) (w 0x241a05fc565019e 0x102420786f306de 0x1ae41ce891e819b 0x154c23b866d077e))) (q (q (w 0x1d8c2d68aad0cf2 0x1dbc184876b0e52 0x133c06688430ee6 0x28e212dc76506c2) (w 0x1da412d825d94b6 0x2aa446c87790886 0x1d9c2b880cf0a5a 0xc142b287770ade)) (q (w 0x2aa205fc76d017e 0x96e3b68a71156a 0x21321dfc30906f9 0xf8418280cd1086) (w 0x15c43b7876d0ee6 0x151c2b287770ece 0x3362b7825b017e 0x33451c83e114b5)))) (q (q (q (w 0x96c05f85650eda 0x1dca05fc0cf0ade 0x2fc2da8ab704ba 0x33c3b685650eee) (w 0x33625d8524817f 0xba205fc56d017d 0x56423c425b8502 0x6660a9819884bb)) (q (w 0x158223cc48f0abd 0x56423e455f891e 0x8fe0ab823e88fb 0x77a0eec15503b9) (w 0x5540f141df82aa 0x7860aa81e083c7 0x7920cbc153032d 0x123428741e582aa))) (q (q (w 0x132624584c88a1f 0x144a265c48b0995 0x122c2664513891a 0x158603f8a20899b) (w 0x27ba324c15913d9 0xf842b1465382b2 0x11ee0ac847a8ac7 0x211a0e4c14d0391)) (q (w 0x120c25b466d8b6a 0x155e2438556896f 0x612118c14f0461 0x5340e341858296) (w 0x61e0a58186838f 0xc32187c2ed061d 0x54423a430d85da 0x11ce0a8847288eb)))))) (q (q (q (q (q (w 0xb8a23bc15108ed 0x26dc500467785aa 0x1ae603f89a88cf3 0x2a5a177c2ef1521) (w 0xbe44a846c985e2 0x1b3e2d9886a8d97 0x1234dc0110d35 0x171c00245c58b8a)) (q (w 0x16fe2df80048b8f 0x122e0c5c10009 0x17a40af40058b86 0x17a62f5815e8b87) (w 0x57a2f5c5ed02bd 0x17dc0d2415f8bde 0x7b62fe81ec834b 0xd9a17bc63705ed))) (q (q (w 0x199c23143678c82 0x16b636a85ac88c7 0x7b22f1c6c10bc5 0x1ac42ed41ed8d82) (w 0x69635881a48bb7 0x17722ebc6970bad 0x19ac2f245dd8cd6 0x176631985d88bcb)) (q (w 0x179a2efc6330bbd 0x1aec30545e78c66 0x16fe35d85be8bdb 0xbda2f4c6bb0bd1) (w 0x1aa42e042f78d76 0x17ae35485ea8b83 0x1712002c68d0009 0x19a41e145c58cd2)))) (q (q (q (w 0x171e31285c68787 0x4a0a9c1530025 0x564009416582ca 0x5260a4801282b3) (w 0x4a0aac1550025 0x58c009415782ae 0x17be39a801282c7 0x4a2fbc7430025)) (q (w 0x1d5400945fd8e92 0x18963a880128c17 0x4a319c70f0025 0x1d3400946378eb2) (w 0x2e00581728027 0x5ca007c00f02e5 0xbcc23a40118022 0x11ce179847282e7))) (q (q (w 0x5ca23ac2f308ed 0x120423941738902 0x11d6240847488e7 0x158a23bc48908f9) (w 0x16cc33b447d891e 0xb7616e89688ac7 0x2552320c5b51089 0xc043654667800e)) (q (w 0x19ae044869a8cd3 0x125232ec45d0cb9 0x1db452346779132 0xdac271468d817e) (w 0x33c346853f0d2f 0x16dc3bb40bf817e 0xefe1a283be819f 0x14aa346c9470c89))))) (q (q (q (q (w 0x26140fb8167099a 0x55a354ca390d37 0x2a3a358c00f0016 0xdcc29446bb868a) (w 0x1b2e41a82e68d83 0x172236ac98d0cd9 0x782256c4ad095e 0x7c4169470f80b2)) (q (w 0xaf40f881e08e57 0x23fc1fb47358582 0xec434a87728e87 0xd361a684488d2b) (w 0x8ec4258627155d 0xf6c1f087790a8a 0x1ddc2b8825d089a 0x29ec3b683050aca))) (q (q (w 0x1ddc2db80bf0ade 0x2794320423b8aca 0x1db422083048c83 0x24341c2423b8476) (w 0xe7402286c88e93 0xe14219842f0306 0x22cc33184990a2e 0x234c3698a310d1e)) (q (w 0xc2436888d11096 0x1d9427684a9068a 0x28e422487790ee6 0xdcc1b588d906de) (w 0x1dbc394876b0eda 0x1ddc3b385710ebe 0x29ec11d83610aca 0x2fc3b887690ade)))) (q (q (q (w 0xd862848a38817f 0x16bc2da87790ee6 0x15943bb876d0d2a 0x110c05f439d8476) (w 0x10da05fc23b073a 0x3fc09b423b9292 0x145e02b835e873b 0x261234ac395071e)) (q (w 0x1b46292852b03ee 0x1b4e06e80d902b1 0x19923a6c8651161 0x23042cd47518d96) (w 0x1d6605683ce8eab 0x782422c1f712ed 0x1a3421b484780aa 0xafc5508880909b))) (q (q (w 0x1494253861290cb 0x44005895a9133 0x2408f48e7801e 0x12ee25d8a9a9253) (w 0x134a3aac4ed0ea9 0x151c42c493d940e 0x2fe2b680be92a3 0x15242cc89630d89)) (q (w 0x11343bc80bf0eea 0x12a41cc876d060a 0xe0a4aac76f0ee6 0x10ba4b1c06f0616) (w 0x103431a49698d1a 0xfd41a383430206 0xf04184842f0862 0x258c42185770ece))))))) (q (q (q (q (q (q (w 0x251447e88c31096 0x1b6422f85990d7a 0x25541d683b90eca 0x1ca43b1876b0732) (w 0x1da4227871107aa 0x1dd43bb85490882 0xc142268779017e 0x1612206c76f0eda)) (q (w 0x1b0c41c81410956 0x12a43bc85490b32 0x2fc3ba877307d2 0x1dbc3b68305089a) (w 0x18d63a084308957 0x1bcc184840f07e9 0xd0422481410eca 0x1dd43b383c1085e))) (q (q (w 0x18e2394c76f017e 0x230c39485771086 0x1b1c35e883511fa 0x11b451c84eb0b2a) (w 0x1524220876907ba 0x11343bc80bf0eea 0x1034255876d060a 0xa2c4e946398eee)) (q (w 0x50451c86f309d6 0x12ac31c85ab08da 0x1ddc2a483dd081a 0x11343bc80bf0eea) (w 0x25f2206c76d060a 0x15242ba884312f2 0x1dd43bb844d0ef2 0x10343b68305017e)))) (q (q (q (w 0x103649e8644817f 0x19ea255c56914f5 0xc2424a842f0cc6 0x210c3674639868a) (w 0xc1422687790ad6 0x2fc25580bf0eda 0x2fe3b683050882 0x1b1c255c83505d5)) (q (w 0x1c19183948e53 0x1dae1af874180ae 0x3644ad493d8892 0x15244da495581ba) (w 0x25e60f9851292c7 0x19fa4d4c4e309d2 0x12de25b867f8b8e 0xa2c4dac54910b1))) (q (q (w 0x27b62808ab2936f 0x134c4f7c9f90ca9 0xd14184847107ea 0x1dc09c4a018782) (w 0x22860a088a09443 0x1de2546c0dd0271 0x13dc2e44a8f8a92 0x13cc2e44a9189f2)) (q (w 0x1b3c3bc44f189e2 0x21164228524952f 0x26a2552c63f061d 0x18c417449a986a6) (w 0x16ac4608a7e955b 0x18c631882e69183 0x10ba53fc69f0cbd 0x1db44734aa39546))))) (q (q (q (q (w 0x115c22c830491cf 0x1166276859488af 0x2abe197832b0a49 0x2ac629483350a4d) (w 0x8fa22cc54908b1 0xb0415f8ab5848e 0xccc19c8896956f 0x186411082609573)) (q (w 0x2af618483f49577 0x13a427181d30a25 0xbe425e86d0957f 0x2acc25e89c49583) (w 0x1472561c501112e 0x2940604ac5873e 0x239a052c0fb01fa 0xdcc4bc40fd8592))) (q (q (w 0x20a24bcc4e309d2 0x1492414c3dd06de 0x2bc11f4ac78a06 0x157a564c2bb057e) (w 0x7bc10c4acb84a2 0xbec17f80be959b 0x1d363a6851c959f 0x2af2568ca5b112d)) (q (w 0x296c5634abd8782 0x2b4e1998ac0958f 0x169256ac36f0609 0x92407e4ad78a16) (w 0x2b66234813681fb 0x2b6e1c7832d0891 0x25e256ec1f303b9 0x1541c94adf86a6)))) (q (q (q (w 0x2b8e1ab84e915c3 0x125a572c2f70c79 0xe4a573c4af02f6 0xdac51a4ae98682) (w 0x2bb6197838e95d7 0x1492577c3570725 0x13043684af186da 0x2a9a579c3050756)) (q (w 0x2ae451a4aa785f2 0x233c28b8394946b 0x16c09b45178632 0xdb434d4af5872e) (w 0x2bde57886d08d37 0xb0234dc69b1471 0xdac5234af9847a 0x18363068230948f))) (q (q (w 0x1a8a41bc8370d49 0x1b2c3524afb941e 0xbfc28746cb8a6a 0x2bfe18a839495fb) (w 0xfd2580c3c107ed 0x36409a4b038782 0x10bc4a483fc960b 0x17462e882ac960f)) (q (w 0x1a52584c32d0d29 0x2c2e17c832d1572 0x236232ec1090cb9 0xefa586c46d0842) (w 0x1dca587c34512d2 0x25da588c86b0b72 0x142c2ce85910286 0x236426085250a56)))))) (q (q (q (q (q (w 0x33c3b68b0d08ce 0x33e5888a9710d6 0x296a589c8b90d0d 0x33c3b68b15889a) (w 0x21aa067ca971622 0xe9451f4a978b72 0x2c5e06a81389623 0x10c258cc5a90541)) (q (w 0x2b40a94b1b8212 0x75415f4b1d8052 0x2c860dc8200963f 0x1e42591c3cb087d) (w 0x75c1604b258516 0x2ca6255864c964f 0xbaa481c9030ac5 0x12d45484b2b8516))) (q (q (w 0x210c17344b38966 0x2cbe0ed82c0965b 0xc124ddc9bb1161 0x10fa598c453089e) (w 0x91c1604b338232 0x91c0054b35857e 0x69c15f82c113fa 0x241259bc20d0422)) (q (w 0x2ce63c38011001e 0x127c1054b3b8016 0x2cf60eb82be893f 0x8421e7c3d9079d) (w 0x252a59fc9ff032e 0x28ca4a5cb030782 0x2b1c51f4a3387ba 0x4fc09b4ac7883a)))) (q (q (q (w 0xe525a1c10f1683 0x119c09a4b458112 0x75c1ae4b478232 0x2b41608a8b087e) (w 0x1f404188ad0156 0x4da5a4c1190112 0x4645a38b4908ce 0x2d1e42182d910f2)) (q (w 0x2ce21ecc3d90eb1 0x12943c9818b058a 0x15b43c784770542 0xfec2a386b48317) (w 0x9742bc83090a8a 0x1dfc0c586b58f12 0x11ac19c832d168a 0x10243c884270516))) (q (q (w 0x1e0443c85ab0b52 0x1bd45a383d9018a 0x1d6642189fd01e6 0x28dc43183330645) (w 0x13641a083450efe 0x11c41fb865513f2 0x159c3c787890782 0x10243c387590aca)) (q (w 0x2d1c3c188430b56 0x1d663c580c50f02 0x2ce612e85450af1 0x129c1e087430b11) (w 0x2ce42b6818b0f1e 0xa2c2358393063e 0xf7c1af841d0f22 0x6e40eb875905fe))))) (q (q (q (q (w 0x2ac15e82c113fa 0x16a42048009001a 0x1e0c42188790b56 0x2d1c1ec80c50f02) (w 0x1d0e09b80f30dea 0x129c3acc8fd1305 0x11dc1e084a507ee 0x19621fbc56d0f1e)) (q (w 0x2d262d489838956 0xe5c5a5c36906bd 0x27bc26c4b4d968a 0x1e3c3c48471157a) (w 0xd1420485650ace 0xc245a483fa969f 0x1e4414583f70f12 0x1e2c5a6877f169e))) (q (q (w 0xac59b81b903ae 0x1d0c07180070052 0x1e1c09b80f30dea 0x21e42d585a90812) (w 0x1e045a387831086 0xfdc35a40f3818a 0x1dfc5a787910516 0xadc0eb878b169a)) (q (w 0xac37a82110372 0x2a448280d30052 0x16a420480f3022a 0x1e0c42188790b56) (w 0x2d1c1ec80c50f02 0xfdc23e8b3881e7 0x1e2c5a787910516 0xb040dc820703ae)))) (q (q (q (w 0x1cbc05586f5057a 0x4c44568133063e 0x224455807d0106 0x102406283d901e6) (w 0xb5443c85ab0b52 0x2d1c3c1884305b2 0x149c3c640f38f02 0xe121ecc4eb094e)) (q (w 0x16ac2d480671652 0xa2c5a38783068a 0xe6c03586c887ef 0x1b6c1df838507ea) (w 0x50c193894511fa 0xf7c2c384270d56 0x241459c80150a8e 0x4e408882b7079e))) (q (q (w 0x1bd414583f70276 0x16a420487850e5a 0x21e40ea834501e6 0x6e45a787911086) (w 0x16ac5a387830f16 0xfde3c087890612 0x50409c80830e5d 0x75407982d507ee)) (q (w 0x22b21fbc84310f2 0x4e235ac083150e 0x1ad635a87438282 0x1e4c26b8a090b0d) (w 0x197c15089f91072 0x3fc15a84370cc2 0x21e42d585a90812 0x28260dc8b470f06))))))))) (q (q (q (q (q (q (q (q (w 0xce45a4c3dd084d 0x20c103831f094a 0x1bd41458a090276 0x1e3c23b83c10d6a) (w 0x2d3c3c883f70ada 0xb6443c85ab0372 0xd1407987811086 0x1e2c5a387830efe)) (q (w 0x62c0d8849e87ef 0xa843c982c90022 0x1e1c3c885790516 0x1d2455e418b8f1e) (w 0x159c0c5449f8612 0x1ad437a849f0f12 0xb0415f878f046a 0x22b418f811115f2))) (q (q (w 0x16a420480670106 0x210c16c88790b56 0x1dfc1a280f30f02 0xfdc3c58b470f06) (w 0xf0411d8abc8317 0x10dc4a483f48477 0x10cc2558664863f 0x1e3c2b287910516)) (q (w 0x1e240a086f50476 0x45408889050322 0x4ec09c821101fe 0x1dfc1a283f70316) (w 0x21e42d585a90812 0x1e045a387831086 0x109a0c5c78b01e6 0x15942a283df0ce6)))) (q (q (q (w 0xf7c4a5878e87bf 0xb412e8211056e 0x2414183832d063a 0x4540888b4d079e) (w 0x62c044813b01fe 0x210c43c85ab0812 0x3cc3c08b470f06 0xb42358b448317)) (q (w 0x4540888905079f 0x22409d81390422 0x1afc11d43df83ae 0x3fc0c88789138a) (w 0x1e1c0418b370422 0x24121fbc52d03ae 0x127a235c1150222 0x10243c489c50d7e))) (q (q (w 0xdb41ad46b58a5a 0x1bd235fc4e909ca 0x20d4175828b150e 0x1afc237853b0d4a) (w 0x88435a85670f22 0xb04033807d115a 0x1dfc1fb846b0276 0x16a420483c107be)) (q (w 0x2d1c3c182d90b56 0x62c0eb80f30f02 0x24fa1efc8791086 0x166c21984eb0682) (w 0x19d43c986631226 0x2c24d82c50cf6 0x8444fe8175034e 0x3fc235808313c6))))) (q (q (q (q (w 0x11bc2a082bb0582 0x15b43c481d70f0e 0x1f402d813a87ef 0xc241fb84e90d7e) (w 0x1e240eb87830efe 0xf3c10843f78ada 0xfdc0448b3f0272 0x75c1ef878f0ada)) (q (w 0x16a43c080f30316 0x2d1c42188790b56 0x62e417849681e7 0x4d404181111159) (w 0x3cc20084670272 0x3ce43c82d91086 0xaf21e7c7871675 0xdac520423d847a))) (q (q (w 0x821efc393072a 0x8604d809d035e 0xcbc22485690999 0x12a4309409b893a) (w 0xfde2518196813b 0x1006015840501c5 0x133615f80af0575 0x109a309c1f50a51)) (q (w 0x19d61ee8ad30976 0x1e43c6839f0db5 0xe643c4846d0cea 0xe141c087810612) (w 0xd1422f80db01a2 0x19c01188ab115a 0x19d63c5875f0f0e 0x28ac3628961145d)))) (q (q (q (w 0xb744e38a2a8d6b 0x5fc47b8a2885bb 0x1d2611585368d8b 0x55a34ec69d0a69) (w 0x257a455c0ab0046 0x25c247bc1670426 0x181c101493f906a 0x36c089813a8c0f)) (q (w 0x16ac2d3891692bf 0x169c14089ae938f 0x282611589af8b56 0x29060fa824705a5) (w 0x2b5259bc0ab02ad 0x78a56ac43f07b6 0x26c459f819702ce 0x2d1e59f80591677))) (q (q (w 0x23e25a5cb4b0729 0x36c4a14b4f8502 0x2d460ea8ab69287 0x16ac2d389b911f1) (w 0x5540a9821091f3 0xc6402e8b3e96a7 0x2bd218cc3950726 0x16ac51e4af580fe)) (q (w 0x25960428964947b 0x138a5aac0cb1359 0x135a56ec4e915ba 0x36c09a4b578d06) (w 0x8ac160879696b3 0xcac56a4b5b8442 0x14ea5aec3970726 0x5e44c94b5f877a)))))) (q (q (q (q (q (w 0x8ac29c4b618302 0x2d8e14082628a73 0x5fc2e5c5ab0b95 0xbb4572830c96cb) (w 0x2d9e115825e95cb 0x217a419c83303fd 0x12044c94b69838a 0x14943fc4b6b85e6)) (q (w 0x97a5b6c48b091a 0x2b2a5b7c62711ea 0x7e428945a18b42 0x2dc629487a29597) (w 0x1e8c3b989a51021 0x44c056813a96e7 0x37406c88a696eb 0x2de60ba896a96ef))) (q (q (w 0x2104590cb210581 0x96c4d786270442 0xf4212dc5ab0b4e 0x2aae5558b7b87b6) (w 0x2df6003800d01c5 0x2dfe0dd81c31325 0xe52506c3151419 0x2e061d586d1065e)) (q (w 0xaa25c1c3ab0645 0x29f216dc2db0446 0x18825c2c14116aa 0x4e25c3c0d101a6) (w 0x189c420820300ce 0x2d5437f8b8705ce 0x2e1422e85ab0b4e 0x231c44b835e9713)))) (q (q (q (w 0x22642a484a706da 0xeb442985870b12 0x2743158a811072 0x183c145840f05d2) (w 0x15c42ba87ed0fd6 0x29942d585a70ad6 0x2e2e22e814114fa 0x5fc307846912c9)) (q (w 0x29945c588ed170a 0x171c55283f89717 0x3bc03485330652 0x103c10088590b12) (w 0x176c3f687eb0372 0xb0442088fd1072 0x189c31585670ada 0x26bc174860f0442))) (q (q (w 0x32c140817f02fa 0x237c2d585a7170a 0x50453e87af0e7e 0x2a9622e81430dc6) (w 0x9e4145806716f1 0x36411c87ed0276 0x24c455287830ad6 0x27c0a08a7d08ba)) (q (w 0x71423884d4954b 0x226444b84eb0fce 0x2a0446384a7075a 0x103c04e89b50b12) (w 0x1fb43f5860f0516 0x169c2b585710aea 0x2de622e8a650b56 0x183c115856d0fd5))))) (q (q (q (q (w 0x2e14065817f135e 0x1a0441c8b7911da 0x29dc45886270c56 0x29f45c58901154a) (w 0x2a9622e85a70282 0x16fc0de806910e5 0xfe4187863d0bd2 0x162407785330652)) (q (w 0x23f441c85db0b0e 0x8b411286270c56 0x16ac2d389af05d2 0x1a620780cb0506) (w 0xebc23683e907bd 0x1a453e41bd80f6 0x1cfc3f088df170e 0x1fac0bb817d0f5e))) (q (q (w 0x2a940de86e30ada 0x159c3f688ef14ca 0x11745c4817f0c1e 0x24c44f38a7680d3) (w 0x4e409a808501fe 0x1fac5528a6500d2 0x159c3f682830ada 0x11745c4817f0c1e)) (q (w 0x47c042813680d3 0x2c4458641bd8c42 0x16ac362430f919a 0x1a603488ec87f3) (w 0x2a6421183230cd1 0x29944778673083e 0x29dc0ba88b4883f 0x364057893104f2)))) (q (q (q (w 0x19c04288e5160a 0x299446f85ab0b4e 0x37406c89008a67 0x18f429981388c7b) (w 0x1a622e8aa500d2 0x21cc0c0817916fd 0x1fac48a896b044e 0x1f842d585a70ae2)) (q (w 0x1a413d87af0e7e 0x29dc04f80ff00ce 0x21446f88e51262 0x18f409a8a650272) (w 0x1fba0bcc60f08ba 0x5e20c0c7eb0a92 0x2c2446c41798aea 0x23341878a631052))) (q (q (w 0x14ce53288ef11ae 0x1fac2a486af08b1 0x169c485860f0ada 0x253c1b5809a8cd3) (w 0x2a6c19c81b5060a 0xf7c03386691502 0x163c41483dd0fda 0x23bc532827b0812)) (q (w 0x2a02334c7e70fde 0x11b41cc83ad0d6a 0x1f9c29987ef0cd2 0x14ce53288ed0b4e) (w 0x17341f983ed07f1 0x14721f9c17f0952 0x244c4b085950966 0xfe62d386ad0d66))))))) (q (q (q (q (q (q (w 0x16142598a530a35 0xfbc2a4822507f2 0xfcc307856d0fd6 0x1ebc39f87e10b4e) (w 0x282c27243f388ba 0x28f430a81b912c2 0x5fc09c80c504c6 0x159c4bc860f0712)) (q (w 0xf541f987ed0c92 0xe641d688eb1502 0x23bc53285ab0b4e 0x2c821eac45d0fde) (w 0x29dc35b89311212 0x15244eb82210b0e 0x11742d585a707de 0x80c065883087df))) (q (q (w 0x183c20f817f14fa 0x16ac1f787eb0ada 0x19c042840908ba 0xfa42c783df0fda) (w 0x299413d83d508da 0x23b422e87ef11de 0x235c187829e87ab 0x23bc0bc853307aa)) (q (w 0x5e6034845d14ca 0x23b4307817f1709 0x5e41eac56b0ace 0xeb4422852a87df) (w 0x183c2ba829e87e7 0x129c1f98a81013a 0xfbc3f6840f0b12 0x29f4174862b1072)))) (q (q (q (w 0x9ec0bc81430282 0x29942d585a700d2 0x170a034c1fd08ba 0x2e428d85bb09f6) (w 0x3b41d080310176 0x5e62d3803701de 0xfbe0038357134d 0x10841a883230721)) (q (w 0x1fc00388ef147e 0xf543f6435194ca 0xfe62d38a2687e7 0xba4315883907e6) (w 0x50453e85ab0b4e 0xc8a1f9c4a708ba 0x15ac3f6441f865e 0xa04145878309f7))) (q (q (w 0x11740a08a7d07e6 0x2e401884b687e7 0x3b4077817905ea 0x2a844e1828d006e) (w 0x1ebc39f87e10922 0x103c03f804108ba 0x134c0df8b6a851b 0x2e40188a1b09ae)) (q (w 0x270c07680ef0176 0x2a044d38aa10682 0xfbc25484af0fce 0x1c39f828d0c1e) (w 0x2994034807f0082 0x103c1f9813f0e36 0x25842ed86270d02 0x18ac41c83f90c5a))))) (q (q (q (q (w 0x50c37185a705d2 0xf543f6828b0b56 0x6fe0a08a7d08ba 0x5e406585750f05) (w 0x2a0404e84b50c1e 0x25841fc81bf075a 0x18ac31688390bb6 0x1fb4207828b05d2)) (q (w 0x1c6c3718a7d07aa 0x169c09f81430282 0x1ebc39f87e10b56 0x2994034804108ba) (w 0xa360628138837f 0x28bc3f3856707dd 0x1fb43f7846d0732 0x169c204840f119a))) (q (q (w 0x1a403f845d11de 0x25c217ac1bf14ca 0xbd40bc85dd0c5e 0x1043d7873f0fc2) (w 0x1a403f81bf051a 0x1a620bcc45d14ca 0x5e60bc83d5927e 0x2bd21a8c35108d9)) (q (w 0x159c1a883a90646 0x1fb21a8ca65000e 0x11740bc83510516 0x219a0bcc1bf00d2) (w 0x11b41c983dd065a 0x3ba1f9c3ad072a 0x18b42ed896105ea 0x169c45882870c56)))) (q (q (q (w 0x4dc4988a77051a 0x2a040bc8035000e 0x1a403f81bf07e6 0x5e64778a6508ba) (w 0x1b8c1d780211395 0x4dc02d804f02f2 0x1a403f845d01ca 0xc8a010c1bf14ca)) (q (w 0xd443f6404f865a 0xaac42a86bd0c46 0xfbc2b687eb0456 0x23b453b82dd0fce) (w 0x4dc06a80ff1262 0x1c2d585a70272 0xfcc54088d70fde 0x1bfc4778a6500fe))) (q (q (w 0x6fc034845d0042 0x5e608681368043 0x1fc0df80210e36 0x8622e8a6500d2) (w 0xc8c034c4a30421 0x2e1c0698af500b2 0x237c46e81370272 0xea422e802114f6)) (q (w 0x254c19141bf94ca 0x1c57a805916fa 0x6f2146c1370272 0x8445a681d7089e) (w 0xa3431080290056 0x4e409b80a9037e 0x237c01088dd14f6 0xea4477845d11d6)))))) (q (q (q (q (q (w 0xac31041bd94ca 0x2a40de83951542 0x117446e8139026e 0x6f6532802111be) (w 0x15b42a284e11671 0x26d442c87eb0a8e 0xa042d5857b081e 0x11740a08a7d11da)) (q (w 0xbec22d41bf837a 0x159c191828d85f2 0xe541c981bf0fda 0x237c01088dd14ca) (w 0x164c0de845d027e 0x23d413181750422 0x3142d58a930c4e 0x2b431e88ed0502))) (q (q (w 0xe540158b371202 0x8446e8a6514f6 0x11740a08a7d11be 0x11441af41bf837a) (w 0x282453b82c103ae 0x231c09683930fd6 0x18f447680c5037e 0x23741ca802b166e)) (q (w 0x11740a08a7d11be 0x29940108a7b037a 0x13844a88544837f 0xc8c20782f906be) (w 0x15942b687ed0cf2 0x23b40568281037e 0xac31e8901166e 0x6f40a08a7d0b56)))) (q (q (q (w 0x299453d83950726 0x237c22e802111ba 0x5d430d8626837f 0x16ac2d38b5505ca) (w 0xdac1af42dd8502 0xb410881d705eb 0xb7453b83f39262 0xe540de814114fa)) (q (w 0x4ec07f8a650726 0x237c22e88dd037e 0xe4a16ec02114f6 0xfce09d839507e6) (w 0x29941f98a1314ed 0x237c22e88dd037e 0x1392251c02114f6 0x116c44b821f13f6))) (q (q (w 0xbec237835f041a 0xc8c20f849b05f2 0x27fc0ba818f0c1e 0x20b415681b90422) (w 0x24251862710aa 0x1e0c1f98a77023e 0x6fc09d80ff05ba 0x6f409f81430b56)) (q (w 0x29ec1ca83070726 0x117401088dd14ca 0x9dc5be41bf91be 0x16c02e813b0422) (w 0x237c46e8393037e 0x1174532802114f6 0x28a2010c1bd0282 0xa2c20782e91076))))) (q (q (q (q (w 0x820dfc5ab0b4e 0x264a010c1bd08d2 0x48a02fc05f00c6 0x1492031c1030172) (w 0xdb427441038982 0x43c09a41bd89ca 0xb7628284e484ef 0xfce2d985b91039)) (q (w 0x4a6236812908b5 0x6f42728acb057d 0x12de2b887748947 0x71e0e385c50bf5) (w 0x1ff4007800b0c15 0x3c00587328a37 0x20c09c451d8f3a 0x44c493453381a6))) (q (q (w 0x1736294878c8b1f 0xe022eec399073e 0x186e2d584330d1a 0x19a61cc839f16e1) (w 0x1472346c3450f41 0xf6c1e946ad8022 0x190c1c046af8876 0x1ace1cf8345145e)) (q (w 0x11e235ac7291455 0x1b162d286b787c2 0x1ace2d585a90d65 0x83c0e6808302a9) (w 0x10fa0e6c2130416 0x194c35f47298166 0x20ee12482ba9063 0x21160d681a90415)))) (q (q (q (w 0x219e16485070d89 0x2b2245ac85d0cc1 0x2241ae48dd8592 0x26c2472c43f1516) (w 0x23da485c211039e 0x20c09d49278a16 0x72c4fe82be927f 0x25462ba85fc929f)) (q (w 0x34407888ad026d 0xb644e680d501a6 0x91441d40f185ae 0x11ac0a085329077) (w 0xb5c16a88430ef6 0x63410849c381e2 0x270c06a87429397 0x20c60b78830939b))) (q (q (w 0xc241e0884d0709 0x15d43cc87a50f3e 0x1e841a285770ae2 0x44c3cb879b1062) (w 0x19c07f85ab0222 0x27344e1808900fa 0x1f40b182d501e2 0x1692418c9cd0106)) (q (w 0xa843bc80fd0a1a 0x11e407a84091532 0x5bc13d8acf0182 0x6c2b887750eee) (w 0xa3c2d4850d825e 0x270c14b80d50526 0x43c088811512b6 0x20c416c80f110fe)))))))) (q (q (q (q (q (q (q (w 0x20c64e180d50e86 0x2136088879d0021 0x239c06a80830e85 0x230c21b49d785b2) (w 0x4c17583450c4e 0xf0404487390d7e 0x24c42b8860b0422 0x1cf44eb815902a6)) (q (w 0x147408a81190aee 0x16a441888e7109a 0xb6416a827b0b56 0xa4c14780f101fe) (w 0x275c0aa451d9386 0x20c602c82d5109a 0x43c0e5850d1399 0x20c406a82d90b52))) (q (q (w 0xa3c14b82930a3a 0xa5e00480f11386 0x73c0c680831405 0xa4c418829710fe) (w 0x147407889c3051e 0x21fc137890a852f 0x270c14782931062 0x9be078851d00b2)) (q (w 0x1e5c1a286690c35 0x19c03c80890dba 0x44c3d0879b04de 0xb5443f8733039e) (w 0x7cc0f7805901fe 0x270c14782931062 0x9be14b851d01e2 0x9bc08881cb12b5)))) (q (q (q (w 0xa3c16c8831052e 0x147402c89c30526 0x296c29540f181e2 0xa3e280852684df) (w 0x4da149c34506f9 0xd141c042979406 0x143602c867886fb 0x24ea28ec57710f1)) (q (w 0x186e09c813701be 0xa7a334c11116b1 0x20c62bb80f10ad2 0x213621f8a8b06b9) (w 0x24fa485c2d70db5 0x23944af493b81be 0x46449d81550792 0x1e2a472c1d703aa))) (q (q (w 0x1acc3c6493b85ae 0x20c16b88ac8d67 0x19a430d88ad83fa 0x270e16b87828c37) (w 0xafa473c2d911cd 0x9c09d49cd8232 0x2cdc045813a93af 0x275e06f89d69427)) (q (w 0x25a62d589690709 0x1f2250dc05d02a9 0x15244094a1d943a 0x1bbc2a486ea944f) (w 0x4dc02a82be947b 0x22ac15e4a53822a 0x143a455ca53026e 0x14cc37a450f86e6))))) (q (q (q (q (w 0x1cba529c84305ae 0x11ac09b472f80fa 0x1bd415288430e5e 0x4da397c2d714a6) (w 0x1afa529c843115a 0xb5c3c44a7783ae 0x2b2e16b83ce954b 0x1e443c7840f1601)) (q (w 0xefc3c485670ada 0x197c1cc88b311f6 0xd14219846d0cc2 0x16ac5a680f30efe) (w 0x24ec01580c5022a 0x1e0c09c802910de 0x3fc30d87810232 0xb5c421846b0e5e))) (q (q (w 0x186e5298843115a 0x1e4a456c56d1671 0x44409b4a5385ae 0xcec0db4b118c36) (w 0xc1423684210672 0x5ac072844f08a6 0xb5c3598782836f 0x6dc0b5844f14b6)) (q (w 0x4d4056884d1216 0x8141038acb1276 0xb0416382c303ae 0x444006872f057a) (w 0x24e404480670c36 0x6de4218b1100f2 0x4440db889f14a5 0x27d442641b78c36)))) (q (q (q (w 0xb5c3c742c3801a 0x12945528471058f 0x23642a2832b066a 0x281c26c846f150a) (w 0x16ac1cc83810c8a 0x285219dc9c3068a 0x11b414f88d90672 0x4d4056833b161a)) (q (w 0x2b2c49d816b0586 0x6e40eb8205040e 0xaf416082c9058a 0x186c088872f01ca) (w 0x2c4449c808900ce 0xb1a19dc1b71086 0x1664237852f0a8a 0x281c489842f09b2))) (q (q (w 0xe062d585a9128e 0xe0432282d70ce9 0x270c12880ad068a 0x24ec16182d3026a) (w 0xb040dc81d70396 0x186c08881fd057a 0x210c58889390112 0x6de19d8a53036e)) (q (w 0x4440db80ab0269 0x143c2d241b78c36 0xb8a19dc24d04a3 0xedc182438196de) (w 0xa410743b38766 0x73c16e444f8046 0x114e254851885bb 0x143e17d8a5b1581)))))) (q (q (q (q (q (w 0x14662ae82c50b49 0x14be41d870f1315 0x10ca30dc9090cb1 0x1a7424a4675868a) (w 0x80402282ac8d3b 0x1160e2884110aa 0x170a359c1c509a9 0xd4c1c946098c12)) (q (w 0xb3c0b682d08e1f 0x11c442e88d2859f 0x1cbe1e08b0685a3 0x1bda41dc0f101ed) (w 0x1d9a42ec7a7081e 0x15ac2bb8777081e 0x1bf244fc75f0de6 0x1bd2485c6f50aee))) (q (q (w 0x18da49dc791081e 0x54a4e1c6f1081e 0x82a4fac113022e 0x20418c4a1580aa) (w 0x285650a820e8633 0x294e17c8a99116d 0xf045808afb0a75 0x6c40d5820e950b)) (q (w 0x2b0617c8b808357 0x2b2e17c835f1055 0x4ec57dc2070581 0x10da586c0d90472) (w 0x16ac1a28471116a 0x4540888152916b 0x2cda590c13b1623 0x2d6615e82bf03aa)))) (q (q (q (w 0x9525b5c2d70f01 0x166405b82210a8e 0x187448981230556 0x105c5194b6f8bc6) (w 0xdd42308a5d0f02 0x34c4824b718f0e 0x12243244b7981a2 0x194e24486528c93)) (q (w 0x8223dc48908f5 0xf842d0402187ca 0x1abe05886ae8b43 0x3ca288c48d0a21) (w 0x3845bb40f385ae 0xfde01683f696ef 0x22c25bcc0d516f1 0x16c45174b7f8b66))) (q (q (w 0x1ac600886b0945f 0x188a1d5c3ab0205 0x16c451546238b5e 0x2c0622e8b009457) (w 0xefa493c16f124d 0x117c55e43bf88be 0xcce1998b0a957b 0x114a433c16d10cd)) (q (w 0x16bc1504b0b8b6a 0x26ee16a89ba8543 0xf7a18cc0070631 0x5340e343df87ba) (w 0xb0e08982c2838f 0x295254fc45f153d 0xbe41a64a558b62 0x258e2d78962869b))))) (q (q (q (q (w 0x25f2460c5b11181 0x16c43a6497d8b66 0x2a462428a908e9b 0xc7a11dc45f0475) (w 0x1174583431f88ba 0x12ce24184b2960f 0x2d3a439c2d910e5 0x52c5b04b4f85ae)) (q (w 0x12b624184ac96c3 0x27235ac5b90d69 0x118431c409d85b2 0x22662db88988c73) (w 0x1162581c45d1605 0x16cc4dd44598b6a 0x23162d988c49703 0x23da1efc82907bd))) (q (q (w 0x345a8482982de 0x1aee22f86ba91ef 0x252a561c2f91585 0x118424f494b88ba) (w 0x2c3e2308b0e893f 0x21b25a6c0891699 0x16cc4304b518b66 0x1cbe22e872e90c3)) (q (w 0x272500c4611401 0x15044e2409d8b72 0x10f41af45418942 0x1e743564b8580b6) (w 0x2e1e10b826e8d5b 0x11d2494c0071251 0x2e0c5264b898ce2 0x12342934b83946e)))) (q (q (q (w 0xc244074b8b8916 0x15d40ca4b8d8f9a 0x42c582419582d2 0x2d345658322971f) (w 0x2e4e02e89a69723 0xc24254875907f5 0x208a3acc5ab0b52 0x4d25cac80f0952)) (q (w 0x1740ee4b9781aa 0x28320eec4e509c6 0x3745a94b99810a 0x248c48c4b9b81b2) (w 0x28dc0448aa100ba 0x2e7e1a989b0973b 0x26aa441c0791105 0x6f428949ab810e))) (q (q (w 0x37413c451389ca 0x4431b4ba1831a 0x2e8e400800b001e 0x2e963ed85490fbd) (w 0xaf25d3c34509b1 0xf0429a4ba98152 0x2eb60a0889e9757 0x2b1256bc6b715ad)) (q (w 0x10445724baf8952 0x1ff42a4880495cb 0x152428d4bb19002 0x3c00886371192) (w 0x7ea5d9cbb10016 0xe7c3e4406580ca 0x152440c4bb58dd6 0x129c2c84bb7903a))))))) (q (q (q (q (q (q (w 0x21c4f083969773 0x1e3c2a4879093c3 0x24ee49d87809777 0xcd6265833515d9) (w 0x46e08d87290579 0x48c05c80bb00bd 0x1a445174729824a 0x5b419d46919456)) (q (w 0x2bb62078b008677 0x9443628afd08f1 0x16ac31a862284a3 0x7dc36244798782) (w 0x7dc272425184a2 0xf0431c46358a26 0x2bf61a984488d8b 0x16862d084670b21))) (q (q (w 0xa1420780cb109d 0x2ef61158260909f 0x166a5dfc2c50579 0xb9a5e0c4ed0b5e) (w 0x1b1c41a85ab0b5e 0x29f25e0c7051782 0x2f0e38085f10ae6 0x1c1c5e085670e15)) (q (w 0x1c341898a890a1e 0x11042218445060a 0x1c045e1857314fa 0x15ac4cd86f49783) (w 0x1bcc03385ab0b4e 0x2be42bc499b8112 0x6e40e286f70cd6 0x1bcc378899b10e6)))) (q (q (q (w 0x169c0338089010a 0x1c1a4cdc7050e06 0x1c144cd8ac10eaa 0x169c21e835306aa) (w 0x11041828bc10b56 0x111438684430e02 0x1c1c27687049337 0x166c275852509ce)) (q (w 0xb9c0dc86291226 0x1bcc197806710e6 0x266c51b838f0726 0x110418285ab0b4e) (w 0x111438684430e02 0x6e44bf862289cf 0x152445786f70582 0x2cdc48585690e16))) (q (q (w 0x260421e83550046 0x1c341c783950682 0x1c2423883e5088a 0x1c145e087030ade) (w 0xc1427383111512 0x139e22187010882 0x22be273856914f9 0x1c242a489b912f9)) (q (w 0x1c2c2d5890b0ade 0x29f401088af12ff 0x26e44b648af89ce 0x19c379890b0ad2) (w 0x23641888395168a 0x8453e88af0e1a 0x2f04381870109ce 0x16ac2d3863089cf))))) (q (q (q (q (w 0x15a438584a90c63 0xeb42f8870714fa 0x2f0438184e70732 0x192c21f44e78e02) (w 0x15a44bf464b822e 0x1184222870d0dfa 0x139e27386fb14be 0x22be06c80dd0de1)) (q (w 0x44007800b0025 0x2c0aa497f8fea 0x2c39c49818022 0x266e3e08011001e) (w 0x2f063e1817f0efd 0x1b1243ec87d019d 0x2d5c43d46c588e2 0x1a0c1014b57838a))) (q (q (w 0x11c416f817f09a6 0x1a0e3d2877b0f3e 0x1a0e34182d516ad 0x5fc359861104bd) (w 0x184611582df08e2 0x1f22032c1e500c9 0x5fc10e41e580e2 0x2d5e16a8b66843b)) (q (w 0xdf63c5837d0efd 0x3c008800b0bf9 0x4428d4b678fe2 0x1e440bf880c8a37) (w 0xb542d888d29787 0x234e16a8a748b63 0xb8a4f2c9e51615 0x8a4132418b8316)))) (q (q (q (w 0x722132c2d50142 0xb5415482ab0092 0x14e61e0853894eb 0xee19b80950075) (w 0x21ec3c5817f100d 0x16cc45f40958406 0x16cc481487b8ac6 0x16e42db881a917f)) (q (w 0xa6414d899a9207 0x2f1e1848382978b 0x290a44dc1411135 0x21457f4a4382da) (w 0x17442194bc991d6 0x2f2e2d9859a8ba3 0x2f2c363883516fd 0x293c1828aaf09d6))) (q (q (w 0x2ddc09a46c78fa6 0x35404481389797 0x22ae4558134979b 0x144a5e7c35909d1) (w 0x56c0c34bd182da 0x8ac5ab801914ea 0x56e42a88f5177a 0x61e3ed8ba50e91)) (q (w 0x1352304c6090461 0xd541c9474993f2 0x1d260dc874894eb 0xf2c2a284e1087d) (w 0x28e4557839489c3 0x112417d86c697a7 0x17ec0ad46c7875a 0x56e02485c50bea)))))) (q (q (q (q (w 0x15122fac3af08d9 0x1b1c21c897d0a8e 0x97416a83ad069a 0x1f64276887a8bf7) (w 0x24422fdc4cf0bf6 0x110457946c78aca 0x3fc5a08a7890f7 0x8444ff83f697ab)) (q (w 0x2f5e5ea82ad0372 0xaac06280ff1231 0xb5447a8855177a 0x4f44514bd98456) (w 0x2782451c0ff14f2 0x1c3c5c184e30a42 0x241a4f0c08906a6 0x640ad4bdb875a))) (q (q (w 0x2d5c15582a90142 0x189c47a8855177a 0x56e11582d505ca 0xb545a2870f17ad) (w 0x12a43a64bd78112 0x2f5c1cc83ad0fb2 0xb54172862710aa 0x2d323a6c7d50b66)) (q (w 0x84459f8007005a 0x2f5e5ea82ad0372 0x22416a88550bf6 0x14b44cf874d0fae) (w 0x1e642d982d5111a 0xc2c02f80908bf7 0x15f4573849506f2 0x13ac2a2889908de)))) (q (q (q (w 0x1c6452d85470aaa 0x111c220897d0b36 0x1b84453809f0796 0x19c03c808300fa) (w 0x1cec3e987d10f5a 0x244c416852d133e 0x212c31685d70c52 0xde62d982e50c4e)) (q (w 0xdc20884130c75 0x16ec2e181ed09fa 0x60c0bd805f0b8e 0x41409d80c511f2) (w 0x176c31480ff054e 0xb542d982e50c56 0x1cf2082c2290446 0x8340d3821316de))) (q (q (w 0x41415681b90422 0x1bf414f8719059e 0x50c0a0813f0dc2 0x164c39d87d10f5a) (w 0x2154296899f0aca 0x212c53283790c52 0x1eec2d982e50c4e 0x1e6416a87d50bf6)) (q (w 0x3fc4e741058f02 0xb5409c81370cf2 0x7b607f813a834f 0x41413082ab018a) (w 0x23d43dd8379034e 0x189c4258a6510aa 0x1e642d982d505ca 0x4162fd87810faa)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(16,14630510679),(27,3122240455364105195389349438561857214248787978),(29,941344690694856838),(30,1121528813870252208),(31,2564878375396853967686837950728964239877324935),(34,15237492524133038546955),(39,1035947225669755014),(47,16616688715103144019930474951534026758),(49,1279072323898646547),(50,321265438430319699119964784956359499186314),(52,1040440927074992270),(74,747786514375139104973186785294),(77,8597119600884155211944),(78,4464621029226359226415),(82,534854176828936409132123234440),(95,918844286824349742),(102,1121528814205984976),(103,95663820357678),(120,12416393279),(121,14564114495),(126,76471531802160004332847150),(129,1121528814205796553),(130,330794508306009310475535714536930497183800),(141,986399381686542483),(148,76170370389031857075880091),(149,12080865429),(164,80273610948643),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,21269980672137192280696419118645362722),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(185,194621209362531),(188,87971467477131),(192,9298249004114326233178),(194,10846928735012546469894),(195,7505115548278825726657081645686839),(197,38689463614360107027464230),(201,9150422825756194070571),(202,824258249289425030),(203,1035927981128999046),(204,1035927981531652230),(210,15532626915213766344712),(211,94909163161773646795620411),(213,128104850071694),(219,102816552321087),(222,129207784546474),(223,4464621029226829242393),(227,163425616307353245215308726278),(228,10994736874783114616842),(230,1085463729074913426),(238,8707921672960638042284),(239,1053944579064430763),(240,1053937981860438154),(241,1053944578930204810),(242,8929151935873978343439),(246,10067492891),(269,131953275027600),(270,257522660594037598166517669910),(280,11289668611578937106450),(285,284757342233196325944452268058),(286,1094478076094660755),(287,1089971177462849682),(296,626472622208523650349258932401),(301,463036121841916483860019986446),(302,15705358563),(306,11437247068317056983059),(311,1085495068847669424),(315,102815075901590),(326,138553096478876),(327,1139543212648366256),(329,100949253964441708053258310),(331,8633913992245169881230),(335,136351858475160),(336,563016481593032760),(353,1053962723153674387),(355,133053121708095),(359,138551150198940),(360,316947410622438425180156444710),(365,1414162722278776874),(366,1085496717980590253),(375,2028466290842674116885172300431366),(378,128657491845258),(379,14499591248083033849922),(390,12027664488512367419398),(391,1139547610224910496),(396,7933036814229268979851),(399,27506309415048039130251290),(409,9335137988668561154249),(410,8855486620551492485288),(413,9335133493863080468661),(422,8486488679886492393677),(424,9187460451084606201951),(432,626472622171585122908373622984),(435,15495751454661412470796),(440,76171219020309195453202601),(446,6774904225824438227951665614864398),(448,4722645736836559159334),(462,10738581531),(469,1121528814205788361),(473,125358554357905),(479,100949254004974105169363023),(481,14942313105852063088706),(487,819754099772031030),(490,24763949112),(492,6715407537944660877366),(495,125358889885838),(500,14295892128),(503,8671005660219421343883),(504,1135024761694109782),(505,16913399937),(507,109413622153383),(508,113643491624267574021652505),(512,896316391606640786),(518,1508765255978467402),(527,1049465171377447046),(548,8486466158589753508040),(549,139103523528904),(551,96768768532615),(553,13577380165530571079783),(555,139103523373213),(556,14020088512500852465771),(561,1765463286772056142),(565,842273196279382070),(569,194620672491619),(570,194621209395299),(571,16242262243),(572,37783396492986990186717210),(573,1859799),(574,16645005501),(591,284757342233196325944452268046),(593,76171182131347188388020378),(597,29059186744),(598,2454431560583041301546289728946210),(601,2535600816102142132265419658395682),(603,100616991817774),(604,7302553858654636807934968194465862),(605,76171514199766513923948752),(612,1117024664621465768),(613,1080992019110232232),(614,103366643761299),(616,2454451368833296749082463522988054),(622,114363102478471),(624,604188190085763263703031169171),(627,10201325592),(632,20771398481735503198137239968799850530),(637,119859049332826),(639,13429788191944845393964),(646,69519950030899164897984651),(647,9298244509318174769353),(648,138554371817644),(649,9298240006267967209642),(651,70730683825120790760251596),(652,1139547610761617589),(653,8929251051358054056050),(654,14429929535),(663,8633918501343362138284),(665,96218006102151),(668,111829918476942290041921591),(672,15235178663),(683,13724936101522781667380),(687,1135041812513849524),(688,113809252540462),(689,175930249535544),(711,120407261913235),(715,114852675792886373519482923),(720,9187568547373214269601),(726,237503102304318),(728,1909594969065898043),(733,14351864145614343323654),(734,459414444951658547),(735,14499438098204019736582),(736,14647012050793696149510),(737,14315123789751604543522),(738,14942159955973048975366),(739,15089733908562725388294),(740,2028448957264014187371642338213922),(741,427872754617073686),(742,8707800051580771631158),(743,1058466323049431179),(744,28413114401665661989634074),(745,3547451),(746,599232498668646706283597455382),(747,3481873),(748,3547409),(750,71333338764784021524627473),(751,3547417),(753,3416349),(754,3514653),(755,3547421),(756,14499591230488700059682),(757,14647165183078376472610),(758,3219763),(759,80273610948675),(760,125359024120015),(762,118761148645521),(763,80273610948709),(765,330792680292979221397233749695218003394616),(766,1035908187906162790),(767,4722645736836022190094),(770,3481903),(771,316946806048744553038152515598),(772,2028384577732141402395546015252498),(773,1089951383434608754),(774,14757656497436332810258),(775,1035947775424774239),(776,284758853980834193189330411567),(777,1085497266528559277),(780,3547447),(781,2810159),(782,3416379),(784,981864992377716826),(785,208915598876787),(786,1080944184179867760),(792,62129387069520),(793,702641815480746012),(794,9298240006267967250602),(795,1116972981198831736),(796,264950604278852041168223092815),(798,8043744287073070301279),(800,38690090848697359413002296),(801,3023183),(804,2040035),(805,120410617413771),(807,23018848312),(809,1859767),(811,13208413754460270772294),(813,38690238400127003888599114),(814,284753715308032908034016780310),(817,3514715),(819,64685206127272410331078795),(820,118210050654355),(821,8634008574435555172495),(822,13872496542763753201752),(825,13892788359),(826,12765628835850292420634),(827,1544791853705740358),(828,8486322025257252348046),(831,13318846477486608433158),(832,3383659),(833,4908912632723541230892363903524878),(834,2974043),(838,8633913946059842347066),(840,68727060914256),(842,8634058125577939419334),(843,129758144512205),(845,5111781311226121239412233716981960),(846,35063091988392191936053318),(847,3449203),(852,5111781311226121239412233716990152),(854,837768498281513018),(855,16242073755),(856,1026919683100868776),(857,13355929156955920621615),(858,68727060914232),(859,136355885498548),(860,986405980031090827),(861,4722848418063056494654),(863,8670987648019868237962),(864,132505111470256),(866,34760565385583354819829839),(867,1094492369409720377),(868,2028466291749516060052333485178886),(869,4722888963654916128830),(870,228707009282110),(871,8389378110),(872,9298244509318241714380),(873,124806851911818),(874,14056963983500848717912),(888,684627416971264024),(903,1058466322915647630),(916,47189622254745054353503103640284569606),(917,1135011022027186332),(919,4243161012353010024470),(921,837749804301860922),(922,8633918497494601515146),(924,927821796849270862),(926,963869287847886934),(928,69521130771167260804972683),(929,10268885134),(930,125903880405126),(932,1914123857125269602),(936,23287824446),(938,576529479364337726),(940,2454451367623817491130021256298518),(942,1135006073687965820),(949,4746653365566915466453483746058440),(1042,196819561537603),(1043,196819561537571),(1044,9150670557827942441133),(1045,113813011112078),(1046,3383655),(1047,2941249),(1048,14429921343),(1049,1445689568400850982),(1050,3547457),(1051,203967997395000),(1052,3449209),(1053,7969714099905612644415),(1054,4722911482203211284536),(1055,3088753),(1056,3383599),(1057,12215238719),(1058,101716571013289),(1059,1053937981860438159),(1060,227057741840443),(1061,227057741840446),(1062,8634062630277010899082),(1063,316949223900415307494430392345),(1064,15532735037343984713783),(1065,132505044336775),(1066,3383611),(1067,207266532278328),(1068,544999332492329016),(1069,3481959),(1070,9150422813659485626426),(1071,4722645736836022222886),(1072,563001634427650090),(1073,8412692695292820635790),(1074,601701730873113600380110192774),(1075,9335169527061300076717),(1076,20335034430),(1077,8590704702),(1078,8590704699),(1079,1058448728514674830),(1080,11142297325370740170794),(1081,70371898638350),(1082,87971467518094),(1083,113810192146567),(1084,12483739711),(1085,623997044324487280415116746956),(1086,102266259095598),(1087,12483674175),(1088,1094477525801844870),(1089,11745280145),(1090,118209782169742),(1091,1914089222441615402),(1092,37783396483988588098945080),(1093,596757225119620152176533700742),(1095,70375052918840),(1096,139104596893867),(1097,2629947),(1098,4722645738485893709866),(1099,1139543212648366288),(1100,72846488431799447537041464),(1101,13960290457),(1102,132505648357536),(1103,783709904019308590),(1104,14429659278),(1105,539806541116824706342430662683),(1106,113811198836890),(1107,963850593868234838),(1108,118207768854664),(1109,103366643679386),(1110,614092012926716688527107997874),(1111,824242304827080728),(1112,21475885115),(1113,3481935),(1114,19109822912278910582534009236425588762),(1115,132505648308384),(1116,3514703),(1117,21476352062),(1118,3449143),(1119,563001634629050424),(1120,68727060914271),(1121,3383643),(1122,21475860527),(1123,1135026967227105375),(1124,1134987379708313724),(1125,139103523446991),(1126,1139536064547512480),(1127,1040449725382910154),(1128,230906032537662),(1129,576512433309761562),(1130,139103523512473),(1131,1139536063943147673),(1132,16980410568),(1133,1139498676923351118),(1134,76473487157030168680571050),(1135,119861129502799),(1136,25300820024),(1137,9335016359588489060443),(1138,986406528444915883),(1139,810743601982406719),(1140,37783101309055210959003662),(1141,125358554357967),(1142,981902378725531702),(1143,125908712865887),(1144,7822338331537795268742),(1145,963855541401804879),(1146,3383607),(1147,8929066404873044705419),(1148,9150269659933791535126),(1149,3449175),(1150,3383639),(1151,3088727),(1152,8043744266731232739423),(1153,16644964481),(1154,819735405792378934),(1155,14497218713),(1156,3547439),(1157,83568655515672),(1158,2810191),(1159,1117010361103884343),(1160,1117010367546572857),(1161,3416445),(1162,427874403951722522),(1163,576494841123717146),(1164,113811198787734),(1165,113812004143243),(1166,113811266068650),(1167,14315123807345938333762),(1168,27918336062),(1169,824254950485975182),(1170,96218006110347),(1171,9335169526511208620205),(1172,981886983818403975),(1173,28723642430),(1174,120409073827982),(1175,78624410157102),(1176,102814740168794),(1177,1058448728581857446),(1178,96217603424395),(1179,102816082477195),(1180,100065155334207),(1181,9150548930945954291766),(1182,579425459663930110651060027592),(1183,96217603424391),(1184,576494840318312462),(1185,120410952958099),(1186,3383631),(1187,3416411),(1188,2842967),(1189,4243161012903638253594),(1190,136353804197974),(1191,842269349196808334),(1192,824239005419749478),(1193,1040432130981970062),(1194,824254399454986286),(1195,8929260079443331440723),(1196,13208413754460270542886),(1197,783706608773414958),(1198,932347939015483531),(1199,120410952851598),(1200,3481969),(1201,68727597850686),(1202,127007553347719),(1203,1860020734924242970),(1204,27506088018085959281664014),(1205,427872754080202766),(1206,3800457151938784780302),(1207,3039547),(1208,21475614776),(1209,3383667),(1210,846779546565034131),(1211,833263249520951440),(1212,1135039063265132746),(1213,209465555533880),(1214,68727261872184),(1215,1053941280395296874),(1216,8412526040113959207050),(1217,23019388984),(1218,1135037413930401964),(1219,14429339750),(1220,7651246166),(1221,102816753819802),(1222,3121529),(1223,8053899350),(1224,16616688732438838669006218255830958086),(1225,2028404384168011861222355525255174),(1226,13873000952519625441336),(1227,5276232728073111789615),(1228,3416435),(1229,927840490828922958),(1230,16711041110),(1231,8053997654),(1232,7651115062),(1233,52229956780046),(1234,481937390890770446),(1235,8486466158039661658246),(1236,76171182131347190535807180),(1237,936862533691826311),(1238,427872203720302614),(1239,427872204525608982),(1240,8633913992245169733770),(1241,11142297325370740170766),(1242,4612231017210124419128),(1243,4612231017210124419097),(1244,136349642858551),(1245,70372703944730),(1246,986403778591932555),(1247,93695551328666912121282582),(1248,113257751429198),(1249,74959009283906837427200087),(1250,16242229475),(1251,52230762151962),(1252,113810192121991),(1253,824254950485901447),(1254,120409141239978),(1256,1058466322848465038),(1257,4722929496601989201976),(1258,129207784038539),(1259,118210855911559),(1260,1441222257623416887),(1261,113643749955255696299327544),(1262,1139543212648317098),(1263,96216797241383),(1264,596758131813975859798457573551),(1265,1058448728581857422),(1266,38690090848700109735575608),(1267,4243179011357148635162),(1268,16710811702),(1269,28455206974),(1270,76473450479738995181469900),(1271,2974039),(1272,932339692342608022),(1273,120410953375886),(1274,120407731691654),(1275,7969930299079226622057),(1276,3481963),(1277,130303873360014),(1278,103915594293390),(1279,96218677321870),(1280,284758853980834210783664201807),(1281,8633913992245169840270),(1282,11585073226335566356506),(1283,3416427),(1284,4243179011357081280534),(1285,1657454963591094352),(1286,1085481323139809415),(1287,3514711),(1288,65977879126102),(1289,62266284428242797739458694),(1290,96768768655499),(1291,1085497268072218825),(1292,1044962122311188519),(1293,111611907031174),(1294,9298248997517256466510),(1295,1026941126060925088),(1296,87970997739655),(1297,720658409791799342),(1298,8080511659036887793722),(1299,8929278042715825545322),(1300,113643491664804369251631160),(1301,208915598811243),(1302,113810661916807),(1303,1657393389933256784),(1304,3449191),(1305,125359024185544),(1306,9335137998015148269772),(1307,114363102478511),(1308,74962293209726508034818248),(1309,125358889951436),(1310,9298248963432396005392),(1311,136904500256972),(1312,1135011021960126620),(1313,136351858401432),(1314,1697914241036337190),(1315,125358487199944),(1316,15302615240),(1317,113643749955257344492765209),(1318,113813011087535),(1319,132505044336838),(1320,125908712800351),(1321,1085492868012048537),(1322,4612208498113818460240),(1323,1117012568180719711),(1324,8043708237934213775455),(1325,132506453704913),(1326,981897980679020598),(1327,981897978665754648),(1328,14497194144),(1329,1117010369090683032),(1330,119861130412127),(1331,125908444364895),(1332,7896134285344537362527),(1333,1094477526070542490),(1334,1053959974374162527),(1335,963883579619401744),(1336,963883581632667694),(1337,1080981572138434655),(1338,986402681496125579),(1339,71032730812578761746538634),(1340,8043744272225300602907),(1341,981902378188660782),(1342,981902376712265752),(1343,3039579),(1344,1080983771698561119),(1345,10335953035),(1346,284755831186615783449415794710),(1347,12550611091),(1348,1058466322915647686),(1349,120410617782426),(1350,100616052523143),(1351,9297942706013082640430),(1352,2535581007851665260734022372622370),(1353,175930249560120),(1354,120409141239986),(1355,7584071742),(1356,125358889861273),(1357,9298244509318241878224),(1358,32342381659918175750930474),(1359,3948044634570608992298),(1360,114363102093451),(1361,35063091961365645899743306),(1362,126456051843135),(1363,8671005660219488985293),(1364,71032878431571747421151432),(1365,73148092724470733335576715),(1366,4722875446807511941176),(1367,132506990485703),(1368,132506990485680),(1369,8707921672962785788108),(1370,1089975025887764626),(1371,8929066404872709161106),(1372,1139543212648243401),(1373,15975686546254390026262),(1374,103367400792108542938767439),(1375,76171182131347189529133243),(1376,9298244509316563935374),(1377,626470808782878213465190285513),(1378,13577380161131920351249),(1379,9187564045425740382425),(1380,8929070911221921120426),(1381,8634058125027780444298),(1382,797232803033186448),(1383,117109666349102),(1384,9335137998015416795348),(1385,9298244509318174679241),(1386,8412701700842472407194),(1387,76473708765689468830515373),(1388,14027014286),(1389,8486479672687237652682),(1390,8670987639222433071242),(1391,9298240006267967594703),(1392,936862535503929483),(1393,1058470171206344843),(1394,20106601897586539520666268628722851846),(1395,13208413748962376736809),(1396,114363101986891),(1397,125358889853128),(1398,103367622207080622914215958),(1399,1058460275534053515),(1400,1085495067505434827),(1401,623997044324487280414646984908),(1402,113812742340747),(1403,9298244509318241714379),(1404,1094477525197996179),(1405,6899884020519520125071),(1406,71032878391039350506381512),(1407,936862535436583047),(1408,12618090910408166268950),(1409,12618090910408166268998),(1410,100616052621459),(1411,3357699279667662995478),(1412,70730204205267426326708425),(1413,1657391190910009447),(1414,6899906538517656977555),(1415,32342566113845914941128783),(1416,102815545647238),(1417,2974031),(1418,139104396017873),(1419,100616052613262),(1420,4612231017210124427320),(1421,12765570287405265018909),(1422,116009685147786),(1423,846779546028163211),(1424,842264949606695046),(1425,1094495119531524243),(1426,1116992766971658265),(1427,1058448728716075162),(1428,22482518072),(1429,175930451370009),(1430,175934075682944),(1431,1058448728715903115),(1432,15302459549),(1433,120410617757883),(1434,102816485294234),(1435,98416425255046),(1436,614092012594657280801826586802),(1437,579425458483194356599268393094),(1438,1058449279075868826),(1439,8486322025257252274310),(1440,10537353358),(1441,12550643854),(1442,114363102445743),(1443,579425458483194356600140841094),(1444,1117012018962432152),(1445,70730204160228680669446282),(1446,8634058125027579388042),(1447,576490991423528982),(1448,8389378107),(1449,788210208669253766),(1450,427889797047304217),(1451,11437499272096421175334),(1452,6936818041062713122950),(1453,62265952296756033513513011),(1454,8412701699742960402574),(1455,1666447868322136114),(1456,2089335797133173826439968242941962),(1457,11437260579115939078166),(1458,3800457151938784780310),(1459,1035926881885814886),(1460,38689574110155523683115046),(1461,117659958689855),(1462,15369633904),(1464,977381181073514550),(1465,72544183090869442272026638),(1466,120410684416142),(1467,100615448510550),(1468,84122774093878),(1469,133055269986450),(1470,963870386017198219),(1471,21475860539),(1472,68723436503066),(1473,72846267097939447437975686),(1474,128656552321179),(1475,8892375604000107913361),(1476,224308023345251),(1477,16175112368),(1478,9298194954321929101383),(1479,100616052646035),(1480,4746653365566915461932287771361414),(1481,69521130766643865874161798),(1482,9298276032309361516649),(1483,100616052621465),(1484,132505044328583),(1485,824254949210833034),(1486,936862534228893835),(1487,542280306608377477140784988298),(1488,828762948696924295),(1489,1116991675178483832),(1490,9298249001915302977622),(1491,13355924648408021327914),(1492,846779546229465235),(1493,13651113095330339184727),(1494,783714851821633582),(1495,111225898316026437949841425),(1496,1135043461781430389),(1497,76171477310752275358351477),(1498,8929151952371149840465),(1499,9298249016208954138736),(1500,1121530462130864233),(1501,9150675031733708955702),(1502,93695994050526330485137430),(1503,1139513522210095258),(1504,8486430115490425069607),(1505,9150620988537844391975),(1506,9187406391946964574286),(1507,100949106390486919353589774),(1508,1026937277166198919),(1509,824246703074918486),(1510,932345739924996249),(1511,1058470171944239243),(1512,9298240006267967283370),(1513,614091105974079553821231145102),(1514,8043744264528719208475),(1515,3501535538684472805633742338286087928105386043),(1516,124829228615450138711097399),(1517,132505648357529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8403c8143034d 0x4143ec84a9158a 0x189c316885512c2 0x1e642d982d505ca) (w 0x267c2fd87bb0faa 0x16445341058a5a 0x2a414b86790052 0x15b43638104834f)) (q (w 0x1394275859a820b 0x21342388b5e852f 0x4ec03e82970fae 0x299406280ff0372) (w 0x244c5de82ab0552 0x21544b9884b17b2 0xb94313862911ea 0x1f6c11585b305aa))) (q (q (w 0xa5e4e287d50f02 0x19cc3a180d11201 0x22445183ef11a6 0x29945a840d186ea) (w 0x3462d980d1054f 0xde64e289e115bd 0x1f445381410b1d 0x23cc09b44fd8106)) (q (w 0x13f45a881410a66 0x164c06883790f76 0x19cc1a88b3a81a3 0xa9c0448b510282) (w 0x69c09b42a78f32 0xa9c27e81410e86 0x1bf43ed822b01a2 0x1e043cc82970502)))) (q (q (q (w 0x3463cc82971222 0x244c1548597030d 0x189c314885512e6 0x1cec3d6815b05ca) (w 0x1f6c11585b305aa 0x263c141859307e2 0x414068849103fa 0x2f5a068c7990f02)) (q (w 0x21544258a650112 0xe941a6410585aa 0x69e53c88d282b7 0x4d409b807d166d) (w 0x3fc48b42978a66 0x88416a8141052e 0xa5e3cc85b301a2 0x133c2cd81e90391))) (q (q (w 0x1f445380b3109a 0x4ec48c85f90106 0x98400c80c50b82 0x1c6453c810104be) (w 0x7f416a873b0f5a 0x12602480ff0442 0x4dc055808301c5 0x3fc024813f026a)) (q (w 0x215448982ab0552 0xb94313862911ea 0xb5414b86fd0502 0x16cc06882210f02) (w 0x168c55840498f32 0x406260826e81a3 0x47a14bc2d51409 0x4dc054889b16fa))))) (q (q (q (q (w 0x11140a18883076e 0x1243ef87d311b2 0x11543ef42a780f2 0x12bc0d243518092) (w 0x17ac2e0803302f6 0x72426781048067 0x1f7448880330bf2 0x79c2b685650faa)) (q (w 0x1f6c11182290086 0xa5c15682ab024a 0x18a431588550bc6 0x29e437088b10c4e) (w 0x1f443d68445054e 0x7f43c082d50e76 0xd4438c80490fbe 0xa5c4ce40338f32))) (q (q (w 0xa04170862710aa 0x296c53c889b0dfa 0x115446c8445089a 0x16dc2dc87dd0fb2) (w 0x1e6416a87d30066 0xce02487df0f02 0x234a021c17f131d 0x16b430c822904ca)) (q (w 0x1cc4c9404985aa 0x9fc13e81c30376 0x242445f81ff0406 0x5fc02482d50b5a) (w 0x9640ff40738b66 0x16cc2d68909117e 0x2b9a082c86105aa 0x17142e1866f08ea)))) (q (q (q (w 0x70c0dd80170b76 0x23d441681ff04c6 0x8ac11182291082 0x158c1c085ff0c4e) (w 0x4960bf85b305aa 0x28433881c30b8d 0xa5c23982a902fa 0x61c1158b57177a)) (q (w 0xb5439d87ad0fb6 0x23d442a89730ada 0x158c09286270faa 0x1cec3e887ad099e) (w 0xcc3ef87670f02 0x49648887dd0f32 0x61e16a88330ac5 0x1f5c0e287df02fe))) (q (q (w 0x13cc0b986b28393 0x16ec2e285c30cde 0xaa416d822b0452 0x5dc42a8681008a) (w 0x158c0c3862702fa 0x1f5c0e481c505aa 0x1f443d68911024a 0x1f7c3b387810e76)) (q (w 0xc32022c7990066 0x125c24d84b106f6 0x170c337863f08ea 0x5c2dd85c50b8e) (w 0x8a447a882d04c6 0x70c0dd822b0446 0x61c1c085ff0c4e 0x16cc16a88bf0ac6)))))) (q (q (q (q (q (w 0x1b4370412582fe 0x80c0af85f50b8a 0x24240e181bb0f76 0x16b4024810500e6) (w 0xb5439d87d10f5a 0x2672024c17f0b66 0x180430e82a90456 0x2992036c2d503fe)) (q (w 0x1f4c5ed8a5b0882 0x18c2039c14108da 0x1f4c47583e11772 0x292082c399084a) (w 0xc1419b864917a2 0x41453284470882 0x1b40dc80730fb2 0x1094530846d0092))) (q (q (w 0x9f414086fd0282 0x5fc092827b04fe 0x1cec3e987d10f5a 0x1e044c784cf0fbe) (w 0x10c03640498af6 0x15ec02487d7038a 0xcc3b38781008a 0x2e2457340458f32)) (q (w 0x12611489910b8e 0x14da036c0170405 0x19bc0af84730a9a 0x296280852880e7) (w 0x20b4024806d04c5 0x70c0dd884111ea 0x1eb4171885f0c4e 0x16dc16a873b0fa2)))) (q (q (q (w 0x16dc16a8b6902fe 0xb541c0404982fe 0x1b4115804880db 0x16f4024c17f0b6e) (w 0xcc3b387dd1222 0x2622082c7990f02 0x70c0dd85c500e6 0x98415582a90142)) (q (w 0x189c47a885512e6 0x1cec3e887ad05c6 0x5dc0be804905aa 0x2252024c5b700da) (w 0xb540828049038a 0x1d9c3ee89110b6e 0x1263cc87810066 0x122036c3ad0a55))) (q (q (w 0x294c46c40738aca 0x10c5ab40a18282 0xb54170862711ea 0x10e3c087670af6) (w 0x11142dc8a65034d 0x235c05087d908aa 0x10c14086fd0282 0x1f4c03987db0456)) (q (w 0x11401987810f32 0x71443940338092 0x93412485a48087 0x126238853a808b) (w 0x1362039c86903fd 0x28623886cd140e 0x41653281411799 0x2dfc31489130c45))))) (q (q (q (q (w 0x1e643ef85710fb6 0x114a092c0330fba 0x1f520b9c62d12c2 0x1f45e541878aea) (w 0x3fc53c8bd5027e 0x4920d3c0330f32 0x2f4a092c0330ad6 0x16dc45841c9875a)) (q (w 0x1f742db88490c4e 0x131418241e78f32 0xcc2b581e68407 0x72604481c883cf) (w 0x1f4c0e4844514c9 0x125a0e4c0330aea 0x215441682ad13be 0x14c416a82e50c4e))) (q (q (w 0x215441c82ab0b0a 0xa2c17286270c56 0x4140d380890dfa 0x169c3cc82d514ca) (w 0x1f5425485710fb6 0x7243ec80330aea 0x11143ee812503ce 0x2f544b34105824a)) (q (w 0x21cc45880670c4e 0x69e0e285a705aa 0x22420e4c14111c5 0x774272816d0d6e) (w 0x15c40d387d70ca6 0x79c09280330f32 0x49422281050ece 0x28dc5ce835e820b)))) (q (q (q (w 0x88e2808509075a 0x1f642d3817312e1 0xcc2ba87d50446 0xa2c532810509d6) (w 0x79c3e781c90dfa 0x1f5a0b9c7dd024a 0x61a0d3c501034e 0x1d9c0d387d913ca)) (q (w 0x72437e828b02e6 0xcc3cc82d50f9e 0x1f740f385a7024a 0x494222810509d6) (w 0x21ca082c0330ad6 0x1524393412580e2 0x1cac16041738e46 0x21c1084187857a))) (q (q (w 0x26e459286f4810f 0x79e16c86f2834f 0x146a111c00f1301 0xb644ad42298ffa) (w 0x1dd455e876e849b 0x1eca12cc7690eca 0x99617887af0d76 0x9f614b896f0a71)) (q (w 0x205213fc1b910e5 0xb6454b41938326 0x1f1427687c6854f 0xf3c1418ba28553) (w 0xb8e16c894085b7 0x3c00580110c49 0xd4634084d8861b 0x88a1bcc4ed14a9))))))) (q (q (q (q (q (q (w 0x18821bdc1b103de 0xe06008800f0016 0xe02186c7f90619 0xaa43e643818fc6) (w 0x1f34154859a879f 0x1f745d285988553 0xd4c56e43f18fbe 0x11ce28081dc88a7)) (q (w 0x13a223ac3e10abd 0x13b451344b183b6 0x1d408b813689e7 0x13f606e8a2080eb) (w 0x1f2a28dc1131609 0x1baa298c6ed00e2 0x1fc09d41e583ca 0x14e61b58b848a6f))) (q (q (w 0x22ba01dc01b0075 0xb54155455f81aa 0xab616a82ac8557 0x143a157c2d5055d) (w 0x11845e3450f85fa 0xcee124833a8ac7 0x2b12149c45f0525 0x2ac5d445978b72)) (q (w 0x170616c82e88b7b 0x2c322e1c16d15ad 0xb542e845c78222 0x40617d81008ba3) (w 0x222a2edc2d913b1 0xb5404a45eb9716 0x87616f821c812b 0x2ef216fc2fb1791)))) (q (q (q (w 0x117c33a45f585aa 0x176e2db85da8bf3 0x2aaa22ec45d1509 0x3640aa45fb80ae) (w 0x2dec42645ff81ba 0x1f645db8a4a8c3b 0xb02318c7071036 0x17ec2ff863b82ae)) (q (w 0x4dc09a8b050046 0x244c22c463f8232 0x19c600685fa8cdf 0x1a7c2c184930a69) (w 0x10c44a5865f1072 0x11c422e44938782 0x19ce13582ba88bb 0x19d623683e9084d))) (q (q (w 0x1c9a359c85d0f31 0x65413c46b78212 0xc243f24195848e 0x19d2363c3fb1602) (w 0x19d6531846d1612 0x1b363eb840f0e09 0x1c7638e81090fc9 0x19b6585883f0cd9)) (q (w 0x55a391c1891265 0x1524336472b8472 0x14306466d89da 0x1f542078702800b) (w 0x1e7c207866c8c1b 0x1e643d487a50f46 0xfba336c7a10dee 0xe8c1e140818102))))) (q (q (q (q (w 0x161407585828787 0x1a4c2ec88390126 0x24e1cf8ac50d32 0x2ecc2c284a916cd) (w 0xe841e140eb861a 0x160e10283928787 0x17222ecc18d13e9 0x88a2e4c7470f62)) (q (w 0x62450a46938396 0x1d1e0aa85128d33 0x8e406c85c704f1 0x171c49b86248b8f) (w 0x1e6616c87728e9b 0x55213fc27f0581 0x1ebe15f82bd0472 0xb02419c1d9179d))) (q (q (w 0x2462424c1d70472 0xd4c4d3484b81b2 0x44408a863690bb 0x218609e8b9690bf) (w 0x21a616082750275 0x2b82439c1db13aa 0x262c0ca488b80ba 0x1261e08048832b)) (q (w 0x18ee42481d70c75 0x1a621b0c3610609 0x7c42e14699842a 0x28e22e1c47313ba) (w 0xbe4180888d86da 0xd8244ac695071e 0x82a17fc2ff074e 0x20a21b0c2150312)))) (q (q (q (w 0x7c423943a78a0a 0x34555447393ba 0x1ebc451c05d1053 0x2c7c3d748af939a) (w 0x341ac8aaa917f 0x238e16a8a2491a7 0x23ce02d8053134d 0x244623089150f2d)) (q (w 0x187227ec14309f9 0x41248ac009000e 0xfb424c49119222 0x57c25782890b12) (w 0x70c0dd85c516c2 0x21544168839055a 0x189c3158227045e 0x6ee2d388b1138e))) (q (q (w 0x26ea0e1c8930559 0x20c10882278372 0x1f0c0dd8a71031a 0x1eac3cb87370f92) (w 0x41423087cb0f7e 0x3fc2b580150b4e 0x2872117c5750ae2 0x6fc42c8a730b86)) (q (w 0x1f0c37d828b081e 0x41404184610f96 0x4d409d89150282 0x3742b585ab045e) (w 0x8be2ba85710ca6 0x292c0dc89dd1439 0x18ac42088390402 0xa2c53985c10c4e)))))) (q (q (q (q (q (w 0x1f2c3e186fb037e 0xa262d585a708c2 0x2c2c169850114e5 0x273427284eb03f2) (w 0x21044b082010372 0xa2c2e086270c5a 0xa243ee890b0faa 0x4fc538827f0466)) (q (w 0x245403380830282 0x8bc08c892d0c7e 0x169c32985710aea 0x3742b582570b56) (w 0x1c140df8810845f 0x1bda144c815100e 0x6fc37942ad837e 0x12663b987770ede))) (q (q (w 0x12be41181bf0e19 0x18fe0e28b81088a 0x1fdc40d81bb1031 0x6ee31f874f0f6a) (w 0x6ec3d382ad0f45 0x1e7c0e289ba8377 0xa2424c85a70376 0xab629c88528377)) (q (w 0x5400384530376 0x41407f87430ad6 0x374042813b0232 0x8bc2b885750ca6) (w 0x214c2228ade8377 0x6ec0c689b106a6 0x21409d81190ca6 0x6ee00380dd045e)))) (q (q (q (w 0x8be1f383ed0d39 0x83c10881ad0d25 0x1dd44da877887cf 0x6ee2bb81ba87db) (w 0x20e424a8ae50b11 0xe8c313862b105a 0x12a455689710742 0xe8e14585ab0b4e)) (q (w 0x214c1d6888d06bd 0x2b2c23883a31502 0x23bc00a80070fae 0x843e887dd11be) (w 0x114e3078a65010a 0x1f7c1ca831511b1 0x12a455689630732 0x231a24cc5ab0b4e))) (q (q (w 0xeb451c850112c6 0x114c24c8a811732 0xa2c2ba89a10c1e 0x214370874314fa) (w 0x299431e87dd09fa 0x1c12b85ab11de 0x6ee0dd80210ad6 0x95e3f2845f0f85)) (q (w 0x114e3f4845f0f8d 0x60224cc45f0dc5 0x6ea0c0ca1d08be 0x2b641c841bb8aee) (w 0xc8c08b835500fe 0xb021c8c2fd0e8a 0xa2c55644fd83aa 0x18f62d585a70952))))) (q (q (q (q (w 0xfe231fc8e11451 0x16ac2d3828b10ae 0x1a765bd843e8d27 0x132442bc039067d) (w 0x2236145897c8993 0xe6431e48938b56 0x6fe0df86fa91bf 0x1f2a470c4610df5)) (q (w 0x24563ee890b88c2 0x12a4238822f0da9 0x182c2a484ed0b2a 0x229c31b80130bfa) (w 0x8be2d388c90c4a 0xa2c336804307d9 0x10e2d585a7081e 0x208c3bb88e90f4d))) (q (q (w 0x4145b982890086 0x50403384e70cd6 0x44c28d884b0276 0x27142228adf01b2) (w 0xd5434e40438ae2 0x6ec021822f022e 0x15c44e2844515be 0x6fc3e540438aee)) (q (w 0x24a0dfc4610f86 0x1eec37e84a9174a 0x29bc0df87d50fba 0x4ec0a0814300ce) (w 0x169c06c81130a36 0x10c53984450ae2 0x41416988ae8127 0x13240df816902ce)))) (q (q (q (w 0x4dc06a846708d2 0xc9422285710276 0x45c541844714e6 0x29a42208443060a) (w 0x10c53381bb0126 0x8bc02b869c845f 0x6ec0498a69022e 0x15ac2bb80430ae2)) (q (w 0x9d416081048087 0x23cc4d3813b00ba 0x1fc02180210376 0x41411c827e8127) (w 0x4ec425806714f6 0x412117c0210b4e 0x6ec453822f0222 0x10c049802116ee))) (q (q (w 0x203c4da880a8127 0x24e2bb8092845f 0x10c049857714c9 0x1a6c2458af68087) (w 0x1b4424586a88127 0xc4451c83730513 0xce457b466d912a 0x1a6e56d83530126)) (q (w 0x232430585491125 0x268c3bb469d8c6e 0x19ac08286930326 0x2b045a280670d3a) (w 0x2a6c14484a7083e 0x1ae42b8815b0376 0x15ac34d8bdb09ce 0x64e02183ad088a)))))))) (q (q (q (q (q (q (q (w 0x74c457819505a5 0x13a4097813115ba 0x27141a9885d1706 0x1b4424581928513) (w 0x2f6c09f86b90512 0x6ec2b5869b113a 0x10c2b8815b075a 0x28d444a415b888a)) (q (w 0x64e199804f05fe 0xd0415f812f134d 0x1a0426a84d30372 0x13ac2d182e90c4e) (w 0x22543eb8aaf08e2 0x236430785ab0b4e 0x64c1458105113a 0x72453e83ad11de))) (q (q (w 0x72601087dd0f9e 0x6c4144c1d70431 0x29456889dd10ce 0x50c22681050392) (w 0x6ec2b58193113a 0x1f6c4778043075a 0x56c2b889c50042 0xc8c17c86d08327)) (q (w 0xa820e4c895083e 0x2e3c22d466b8516 0x29f2349c46707ba 0x24043498bdb111a) (w 0x2e940e48aa715c6 0x6ec2d5856b0fba 0x27140108043075a 0x56c0c988c70ae2)))) (q (q (q (w 0x122c246852482b7 0x7261d688d90327 0x192a0adc57702b5 0x119c28d8a6907a2) (w 0x29942b881bb0882 0x26dc37d451b82b6 0x11843e487cd0f96 0x192e2d58141020a)) (q (w 0x192c082840f1215 0x212428885288c97 0xb0404581cb040a 0x29a406c82390276) (w 0x15ac2b8864b0232 0x50427381bb0286 0x10c28d846d088a 0xb020ddc15b14ca))) (q (q (w 0x174434469384ea 0x6ec0068aab0bf6 0x15ac2b8864b0232 0x11b4222814109ce) (w 0x6ee0ad8a650a36 0x504082864b11c1 0x192e2208a5a8a37 0x10c5328a670376)) (q (w 0xd44313404382b6 0x1e6a0adc8c5038a 0x7163cb81bb88be 0xd463f7845f0f99) (w 0x10a368c18110b1 0x1fc57740438aee 0x18a448982a88dab 0x50437d828b12e2))))) (q (q (q (q (w 0x1b8a154c4610b4e 0x1da2424c45f073e 0x1b7a425c76508be 0x117c38d44998932) (w 0x15d402146df8e2e 0x16ac2d389d28087 0x22360bf8b4e90bb 0x1e22462c28316c9)) (q (w 0x10c3c686f50c7a 0x20a61aa882891c3 0x28ea474c34f1475 0xf54517490b8a06) (w 0x200418243d58732 0xb8a48bc419082e 0x10c2d387771786 0x3ac4c684589283))) (q (q (w 0x20143fe88010fea 0x5c40b5816f0ff2 0x1fd4254837881d7 0x20144008bb10fe2) (w 0xa1427343798ff2 0x169c2048a990b0e 0x2a24569869a92cf 0x169c2cd469b865a)) (q (w 0x233c1b5851692df 0x233c51c466d8cda 0x25f24c0c36b06e6 0x5fc0c5498d8a92) (w 0xa0c25485ab0b4e 0x1d7c4d2877a8317 0x21624c8c0430f16 0x264e31f85ab176e)))) (q (q (q (w 0x1e8a4cec39f0c79 0x1e7a4d1c81913ce 0x1b424d2c80b13ce 0x46445546d18b56) (w 0x26de06f8a20936b 0x16ac0c9890b1131 0x264c117490b8812 0x242e20485ab1216)) (q (w 0x264e0218b710efd 0x271e2d58bb110b1 0x15bc22284091466 0x10542218917050a) (w 0x1f9a20ac41b09ce 0x9943d5491788be 0x1f12132c5ab0b4e 0x15bc3684917922e))) (q (q (w 0x294452b828511b2 0x106c2738993082a 0x241c0d346d18812 0x2ec44be49078086) (w 0x1d164a18744939f 0xc142d589cf1009 0x241c22184410ade 0x602368c4450da2)) (q (w 0x16ac4be89d38ade 0x295c0218a5d0506 0x276652888d906a2 0x1abc09a46d18da2) (w 0x278606589ae93bf 0x29924f2c4610f99 0x1b463688a671492 0x16ac0a081a71525)))))) (q (q (q (q (q (w 0x1ad45b649e78086 0x204a502c7f5100a 0x25f42a48bb70d6a 0x60c24b46b58b56) (w 0x11c431383a3105a 0x20744078971172a 0x200c3c988170dde 0x139c2b986b51042)) (q (w 0x50c1f283750cda 0x1b440218141034e 0x2743bc4a158ade 0x69c35a881d101e) (w 0x19b45758a370086 0x11b4204841b0ae6 0x2762b786d1142a 0x205433688c11035))) (q (q (w 0x276368809d1046 0x1e1c0a089b91409 0x64c075466d8086 0x11b420d84e7050a) (w 0x20043c385170cda 0x10c2d3809d0602 0x2d1a04ec56f0da2 0xffc5a989190222)) (q (w 0x2245a283190636 0x236404e40eb8086 0x60c0648b4e8633 0x50c38086e50746) (w 0x1e1c23f85a70282 0x29142c443a38086 0x139c3b6828502fe 0x11b4204841b01d6)))) (q (q (q (w 0x1fe423884a90746 0x1ff428b81c90fe2 0xc0440087870fea 0x169c2b7809d0632) (w 0x1b441f283750086 0x3ae35a881c813b 0x72609b85390725 0x203418cc96d0eed)) (q (w 0xc6c26f8b3e87ff 0x10c0448b45146e 0x4ec08887a888ff 0x25b406d8b5700ce) (w 0x208440788c902fe 0x23d4489896f0a2f 0x176e2ed86270c52 0x16ac51e897d0ddd))) (q (q (w 0x1b9606f84068cdb 0x2eec2ca4a058636 0x244c50285db0f26 0x11fc05f85c10c52) (w 0x28e418284eb07b6 0x15cc36a85a71302 0x5040d386d111b2 0x2742b7846d0086)) (q (w 0x60c394817288ff 0x209c41285850902 0x178c41c865712b2 0x189c314862b105a) (w 0x26944d189710952 0x4fc0a1866d0b4e 0x1e4c5dd889282e7 0x954111819b02e6))))) (q (q (q (q (w 0x4ec16780ff015e 0xc1c20281cf03ae 0x2245a28b3f16a6 0x69c14f813f0daa) (w 0x202a0b9c0430282 0x7fc0bf819b92c6 0x145c27584e50372 0x23d442089c50bb6)) (q (w 0x16ac2d382e90c4e 0x1e4c4b189a0839f 0xf840b980bf039e 0xdac502830507c6) (w 0x169c23f8979148e 0x69c36a83e50b56 0x11b40a084e70086 0x2742b78573138a))) (q (q (w 0x1e9a0b9c6d111b2 0x4ec07f81111702 0x18dc06d8407071a 0x139452381b9140a) (w 0x166c2758a3912f2 0x208c4f386291226 0x1b542d388d902e6 0x1b442b989c508da)) (q (w 0x1db20b9c09d0ade 0x21040dc81d710e2 0x169431384e5059a 0x1e1c3f8845b12e2) (w 0x5bc1808303091a 0x27140b98171091e 0x4fc0a081a70ae6 0x15bc02185ab08da)))) (q (q (q (w 0x23644854173813a 0x1b4447488cf0ade 0x73e021841b034e 0x69c0e783ff0f21) (w 0x28dc467841b0086 0x1b44474839300ce 0xa1431f87f0839f 0x64c380830d0ae6)) (q (w 0x5ac0b788010f0e 0x102420d81cf02e2 0x27604e804302e6 0x273a0b9c1630e8d) (w 0x15bc3c388051372 0x11142368a490282 0x73e04e80430b56 0x9560e78a330139))) (q (q (w 0x73c12a84150f0d 0x69204ec09d0086 0x104c548803502f6 0x28e45408a290952) (w 0x166c2b684eb0c1e 0x20e45d285550aa6 0x18a4315897d1226 0x1b8446c87df13ce)) (q (w 0x23bc39d87ad0fba 0x16ac2d3802111da 0x10c0d38143013a 0xd6236814109ce) (w 0x151421c856d0891 0x103c4d789c70442 0x1f4c40087870196 0x11145248489091e))))))) (q (q (q (q (q (q (w 0x5040d384e7006a 0x274368804308da 0xd45758ada806b 0x1b4404e856d11de) (w 0x1f7448782a0834b 0x137403f88a6839f 0x10240e742558726 0x1f6c02188ed006a)) (q (w 0x69604e8021034a 0xe345508b7d0275 0x73e021869506be 0x23bc0d288d9118d) (w 0x2eec3c941a5813a 0xb3652481a4853f 0x151443b8b370269 0x2b6c21c843d06aa))) (q (q (w 0x50424784890ada 0x116442886c2859f 0x1fd416787fd1762 0x169c0c989a90ff2) (w 0x200418084890812 0x236c40280430f0e 0x109c0a086d106ea 0x10a401a809d0606)) (q (w 0x1b9201ac2cd034a 0xbec1e98a59062e 0x79204eca65082e 0x5fc4b6849b08e2) (w 0x1f2422f87ea834b 0x7041bb879683cb 0x90402f815f0122 0x1714266801100ce)))) (q (q (q (w 0x12c0dc82150422 0x120c0ba814b0306 0x2b9c26984d51096 0x175c0d284950936) (w 0x189c316882d0d02 0x7dc27585a305d2 0xc1c19785eb155e 0xbf417d85ab0b4e)) (q (w 0x11c424c804314ba 0x27c004825703ca 0x2d6c11581ba8097 0x14ea048c04314ba) (w 0x169c0f18091106e 0x81406840918b56 0x249c04882c1057a 0x2c4059813b0116))) (q (q (w 0x36c0258407077a 0x105c52b809d0012 0x99436f828d14ca 0x245c12b81e508e2) (w 0x6e403e82108097 0x126c26a884b02ea 0x189c4168681034a 0xc1c55784eb05d2)) (q (w 0x10c52e85ab0b4e 0x24612b81e508e2 0x71447b88c51095 0x101c062812d1412) (w 0x12c00683d30122 0x297417d8ac3122e 0x95c2b781e50086 0x50c09f828d0ae6))))) (q (q (q (q (w 0x241c236889b14be 0x299401a841714ae 0x13bc573815e8097 0xf0c559891708e2) (w 0x1efc208854d09d6 0x209451485851616 0x20e44b08849104e 0x18ac316863d105a)) (q (w 0x114c4b884a90c4e 0x11ec2b781e50096 0x50c24c857304ae 0x169c44d846d14be) (w 0x241c0218a5d05f2 0xd4532841714ae 0x2efc16482228097 0x170c4ee84c5057a))) (q (q (w 0x1e7a048c2fd112e 0x1dbc21a827f0e3a 0x1dca058c5a70fca 0x346021878d12da) (w 0x41c04780310b75 0x13fc21a871103d6 0x774345846304fe 0x12141e182f7123e)) (q (w 0x20941d0841109d6 0x18f45148b0b104e 0x230c26780d10952 0x18ac41c8627105a) (w 0xba431685d712c2 0x1b62018c5ab0b4e 0x10c2d586db1366 0xc418c879081a3)))) (q (q (q (w 0x210446180b101a2 0x132417481670c4e 0xf4c059809f0122 0x164c2b7847b077a) (w 0x4bc0d3828d080e 0xd0403380850262 0x139c09f81430ae6 0x2d1434a838f072a)) (q (w 0x169c20b831108da 0xbec17c80430b56 0x12c1ba8021064e 0x1ca2018c0351136) (w 0x1294237853b0856 0x88411a86b1097e 0x5dc0be89730bc6 0x189c314827f02ea))) (q (q (w 0x4bc2e0896b1202 0x29ec36a886700ce 0x26245a28695072a 0x124418989650ada) (w 0x12c17e82f90b4e 0x1f443d6873b0f9e 0x23b444d8a7d050a 0xa340a186e10e32)) (q (w 0xcc3ee8035027e 0x24602180210062 0x28dc415899714f5 0xaf2058c04311da) (w 0x2d1410c81110592 0xcbc26289011102 0xcc44b8b99014a 0x3460a180430042)))))) (q (q (q (q (q (w 0x1a9c27f815d0aad 0x2c2c1eb83c30d16 0x20e44b085851452 0x18f4315862d0742) (w 0x34454089710952 0x2c40e784cf0daa 0x24430785790a5a 0xbe42d3828d0b26)) (q (w 0xa143e887ad0096 0x23b401a889b14fa 0x1b8409f87dd0086 0x24601080310286) (w 0x44409a80ab04fd 0xe544808a7b00ce 0x19d419686d5168a 0xcc048846d05be))) (q (q (w 0x10c2d3889b0062 0x12c010803505fa 0x12e1cf86908063 0x24640e8bb70b31) (w 0x263c4c3898d101d 0x1dd2068c3e50b56 0x231414f4107951e 0x18ac41c8585020e)) (q (w 0x69c2d585a705d2 0x17433c80430282 0x4b4098869d087e 0x31406d80df0806) (w 0x10c0a081a701a2 0x1f4041869c82bb 0xa7a0afc14109ce 0x5040d3810712da)))) (q (q (q (w 0x19c0af883d0086 0x57420383c913e6 0x34427385ab0b4e 0x5760218141034e) (w 0x125c2cd817b09e1 0x153c2a8882d1226 0x279c4be86270c52 0x208c40a881f1422)) (q (w 0x1e443ab87b70ffe 0x15bc19780d102ba 0xc9c2d585a7094e 0x5040d3841707ca) (w 0x1a720bbc5730086 0x4b40988679137a 0x10c06d80df0806 0xc5c0a9417d8ade))) (q (q (w 0x4ec20381171406 0x105c496895f13e6 0x57c1e4884c834b 0x5f40d2812f00fa) (w 0x5f62b7814109ce 0x2c2c2548597079d 0x18a4489866d0122 0x169c174862d12c2)) (q (w 0x14c44a041a58b56 0x3440be81a50eee 0xbf40bb8a9b0ade 0x5040d38143088a) (w 0xd401885730086 0x4b42e7869c82ef 0x15bc06d80df0806 0x2d4c18b840682fb))))) (q (q (q (q (w 0x105c089812f0876 0x23c0738126834b 0x2d5c064817b00be 0x8d4160405f9412) (w 0x1c9c410805f0f52 0x1d6c3dc88030f26 0x178c48985d712de 0x18a4316824111ea)) (q (w 0x85417480110c4e 0x2abc2f584eb09be 0xf24203843f065e 0x57c0338083013e) (w 0x20cc16e81a50276 0xbf417d85ab0b4e 0x19b42b984e7082e 0x50c0218141034e))) (q (q (w 0x10f456e405f827e 0x572047c119022e 0x22c18b801b13ee 0x50c047813b13aa) (w 0x5f42b7847b0ae6 0x11140a084e702ee 0x23e01a8031082e 0x32650e899d176d)) (q (w 0x2072073c5ab12f9 0x32407387cd133a 0x50c336808f00be 0x15cc068856f08f6) (w 0x5dc0be8043034e 0xc4222814109ce 0xe7c40d405f806a 0xc1c557806706fe)))) (q (q (q (w 0x10e421e84070276 0x166c27584e30682 0x189c31489451226 0x1f2c41186ed13ce) (w 0x5dc23d817d00be 0xc422285a709ce 0x50c0a08035082e 0x23e0ac817280bf)) (q (w 0xd420b805f08d9 0x244c278859a80bf 0x1eb43e887df02f6 0x104431485cb0e76) (w 0xba449d840f0c1a 0x88c28882411132 0x16ac2d38679039a 0x131427381a7064e))) (q (q (w 0x31401a82fd1536 0x32609880430282 0xfe43c088c51311 0x29c42e0862b1072) (w 0x21341e58b1d0192 0x169c0628b7d025a 0x14b45368043034e 0x24540a084e70ada)) (q (w 0x2a6c253803100be 0x213a064c03505fa 0x1184017877f02ea 0x45c097803314d2) (w 0x16ac2d381190226 0x1184019402f8086 0x25ac068c27f1782 0x150c534808314e2))))))))) (q (q (q (q (q (q (q (q (w 0x10c2d3884d0796 0x342093c0670ada 0x29c421f896b0a86 0x19c093893500ae) (w 0xcf4064802f0276 0x169c54d84a7065e 0x15b402181a705fa 0xd448a814109ce)) (q (w 0x1f7a017c03100be 0x29cc15487bb0096 0x326536814314de 0x324287802f0af1) (w 0x17c0218915006a 0x21bc4628a70805f 0xfe43c080331312 0x169c174862b1072))) (q (q (w 0x32625380430b56 0x1004014801d067e 0x346062804301c6 0x75c44c840f0065) (w 0x10c2d5867909be 0xcfc0d78038824f 0x66406480398a56 0xf2c192843f024e)) (q (w 0x4b409880d10012 0x24540188035018a 0x5040d3805f0286 0x3262b6852d0086) (w 0x5ec39485e50c5d 0x1f0c06589e7135a 0x1eac3bf87cd0e2e 0x53c23080150f7e)))) (q (q (q (w 0x45c488803314d2 0x29bc09f80ff0232 0x139c02181a70286 0x14fc21f41278282) (w 0x26220a7c35913aa 0x1184021878112da 0x20c538896b1782 0x4ec033814f14d2)) (q (w 0x10c0a081a7024e 0x2262093c56d0a5a 0x151401984db081e 0x2d41278253047a) (w 0x13141d38011046e 0x4ec21f80390116 0x3408983cb064a 0x15b406481270012))) (q (q (w 0x245401a82fd0b56 0x17c02181a70286 0x50427384670062 0x2ebc4c44039805e) (w 0x169c2b681bf0f76 0x18b44b0852d122a 0x69c0a18a6f12e2 0xe453980430282)) (q (w 0x27943ef403980be 0x13ac4bd896e8193 0x49e2d585a7142e 0x742a48995067d) (w 0x169c071840101a2 0x49450e401d8086 0x6e40eb8a7112fa 0x3242d585a70582))))) (q (q (q (q (w 0x4c4055801c81a3 0x6e44e6401d8282 0x8fc53882470402 0x146c02185ab02be) (w 0x2904499415d80ce 0x75c25182bf0942 0x24b40ae80091426 0x210441c80d1003a)) (q (w 0x49c4b886270c56 0x146c08c88d30af2 0x119c273802f0072 0x29bc09f8915006a) (w 0x10c0a081a70286 0x111402f80c90062 0x12d42e4401d8062 0x29cc51484f709f2))) (q (q (w 0x166c2c484eb1132 0x18a431589131072 0x2a4c24385530aaa 0x15b40d3840910b2) (w 0x16ac2d3889b08da 0x245401a83270086 0x162200ec05f003a 0x244c41c859b0966)) (q (w 0x154c2aa86290c56 0x169c20788591526 0x74064402f8b56 0x11843e4401d80be) (w 0x259c4c940398fb6 0x25f2068c2fd05f2 0x1b0c41c80d1120e 0x152401a85ab0c46)))) (q (q (q (w 0x7401c805f122a 0x2be200ec05f0192 0x111400e405f89c2 0x10e4203401d8062) (w 0xc41c783950262 0xd400e8311082e 0x34601a841708da 0x2ce41fc88810065)) (q (w 0x25f431585471072 0x69c2d585a705ca 0x10e40a084e70086 0x129c197807f071e) (w 0xbf454d850f1582 0x2e64018844501a2 0x582093c035003a 0x141421f82190796))) (q (q (w 0xcbc55785eb025e 0x1c3c36a8a370626 0x50c17d83531512 0xd400e8b990062) (w 0x1de44b6880e82bb 0x49c03380890f26 0xd40ae850f1582 0x10c0a081a7003a)) (q (w 0x2462093c031088a 0x10f45a98b390156 0x28dc18a83550872 0xd40218089168a) (w 0x576068801d0062 0xc5459c8b370275 0x20ac1ca8439087a 0x7401880350086)))))) (q (q (q (q (q (w 0x32c019415f81a2 0x10c1108881135e 0x524017862482e7 0xf2c21c82550bde) (w 0x57c04281730a8a 0x69c2d5897d0a8e 0x1ae409384e70086 0x74068856d04ba)) (q (w 0x1e320afc1410062 0x1e043be872d005e 0x10c0d380d102be 0xbe093814109ce) (w 0x13740978b2302b1 0xd4c38789a90daa 0xc400e803505f2 0xc42228127005e))) (q (q (w 0x203c257881c805f 0x344093802f0fbe 0xc4222856d0282 0x224387815c805f) (w 0x25f40bf85470eee 0x208c40680cb11f2 0x139c01787dd0f22 0x34400e85ab088a)) (q (w 0xc40218141034e 0x1b342c3402f8ada 0x169c4b784f309da 0x282412d87a8824f) (w 0x1f7c41087790196 0x20520acc0430f26 0x18c40ac81271456 0x18a431589131072)))) (q (q (q (w 0x143c21e806705d2 0x2a245a2838f072a 0xd42d585a70626 0x10c0d380d1003a) (w 0x5042738031088a 0xbc06880430af2 0x49e514822e805f 0xd444e84450d35)) (q (w 0xbc068801d0062 0x161c2a38b3882bb 0x18ac09a8839166e 0x10e421e808505d2) (w 0x2b6c4318a8906aa 0x16ac2d38409065a 0xd417e82fb0086 0x15b401780d1003a))) (q (q (w 0xd417e8a1f0062 0x69c017801d0062 0x57e01a889b0086 0x28ac044870f1029) (w 0x18a45e189130eee 0x742d58a9311f2 0x57440d856d0062 0x1e4438580cb034e)) (q (w 0x208c06887dd0086 0xd4222889b02be 0x49c048415f8062 0x5d44898839094a) (w 0xba44b586290c56 0x2d14033847707da 0xce419688631512 0xbec2d585a70812))))) (q (q (q (q (w 0x74018803505fa 0xbf450f815f02ba 0xc4017801d006a 0x22412d87768123) (w 0x1e9c08c813700ce 0x1e4440f80cb1412 0x10c0d380910fba 0x57c01780d1003a)) (q (w 0xc200ec4e70062 0x226c00e402f888a 0x1dfa00ec035005e 0xbe021878108c2) (w 0x2992018c5650039 0x5ec5aa40358ad2 0x130454d40919522 0x745368a2b14e6))) (q (q (w 0x1f0a068c0c914ce 0x1eac39b89c10122 0xcc0eb8a708123 0x29cc0488461024a) (w 0x34427281b90206 0x18a4489859b09d6 0x25f4172854f0aa2 0xe45248281064e)) (q (w 0x299c53780c9005e 0x11142b486490ace 0x16ac2d384e7006a 0x50400e857b0086) (w 0x1e5a048c0310286 0xcc23080cb1412 0x73a017c02f0086 0x15a4048814106d6)))) (q (q (q (w 0x2c422440d1803a 0x7bc14440b18122 0x14a427285250362 0x1d9c0bf8072824b) (w 0x13ac27281b903ae 0xcc2d585a70b36 0xc5459f40738086 0x10c0448b4503ae)) (q (w 0x13942d182ba824f 0x7fc12f81b90442 0x2364093876702fe 0x23d448980730fbe) (w 0x25c431386291082 0xcc14080b101a2 0x159c4f4898f11de 0x16ac01085690c92))) (q (q (w 0x24400e857b0086 0x2bca058c14109ce 0x59c1fb40d18326 0x1682093c9b103c6) (w 0xaf44a782d30492 0x2d4c48c80ab024e 0xc54197843d167e 0x10c0448b45146e)) (q (w 0x1ae42228031027e 0x159c0a080b10ad2 0x1e820aec091003a 0x56406585d51456) (w 0x19c0978b731322 0x169c17486291226 0x56602180330b56 0x1e843d18a2b0f51))))))) (q (q (q (q (q (q (w 0x1d7c238815a82bf 0x1e4c3c5878f0f12 0x4ec062815f0baa 0x5641c98341087a) (w 0x50427380310086 0x18a448985670ad2 0x110c22080d105d2 0x7404880b1088a)) (q (w 0x1f7a0acc5ab0b4e 0x56e3eb87d91456 0x1e4c3c58a2b0f19 0x1cd4110815b13c2) (w 0x18a448981590232 0x10c2d585a705d2 0x5042b486b909ce 0x1114221844101a2))) (q (q (w 0x56600e80910162 0x1e4c3c587550f19 0x16ac2d381590502 0x3440a084e70086) (w 0x2c422284430882 0x24620acc01d0122 0x574191843d0056 0x2440ac8b45146e)) (q (w 0x742b385690162 0x25dc2d0811a82b3 0x64c08081f302aa 0x13a42718add065e) (w 0x26a457e8a3710a6 0x159c0ac83531512 0x110c2b486b90c92 0x50400e80b1088a)))) (q (q (q (w 0xc604880310286 0x24647785671551 0x112425d88c11501 0x2bac18788c70fae) (w 0x844778a650842 0x74018846d0832 0x10645338a488163 0x74018846d0842)) (q (w 0x1a0c16985bc8237 0xe4405f84ed026a 0x5c40b787f5100a 0x2243fc8341087a) (w 0x11245248067010a 0x15942b381c901a2 0x111422184470236 0xfa402185a70162))) (q (q (w 0xc423684210832 0x24453240b1803a 0x11b4210841907d2 0x246058801d0062) (w 0x24408d856715f9 0x11b420c84210162 0xea00ec01d0062 0x228445480f70366)) (q (w 0x74232846901ae 0xee4ec8a648063 0x101a048c8df0039 0x74232846913be) (w 0x1f428689248163 0x134452f40d18086 0x27406880d71096 0x114c05880c501b6))))) (q (q (q (q (w 0x95c01d83b50656 0x299452b856f0ae6 0x11a40218a5d122e 0xee5328569003a) (w 0x201a04ec3d50039 0x3ac40d40d18122 0x3ae00e803b075a 0x2e5404e86b51029)) (q (w 0x169c0d380eb155a 0xeb41cc80430b56 0x3de072801d0076 0x2e5404e80d11029) (w 0xe642d585a7155a 0x10c07281a7003a 0x44408a862481a3 0x46e234801c81cb))) (q (q (w 0xa0c51d88cd01d5 0x10c3fc878d1036 0x7401d83ad074a 0x139a075c11b0ade) (w 0x23ac1f180f70062 0xec1d6839906f2 0x3de2b9856f003a 0x20043f882db0c81)) (q (w 0x23340b8816b02de 0xe6402185ab0b4e 0x3dc00e8465003a 0x15cc01d811b01d6) (w 0x23b4141809c81d7 0x2a043eb87dd0086 0x74010803b075a 0x23bc46c80eb118e)))) (q (q (q (w 0x7401d83a901d6 0x23043eb409d8ad2 0xec00e83ad1502 0x1f7a075c09d0042) (w 0x27447780eb11b2 0x74010803b0752 0x276325801c8077 0xa0c075cbb701cd)) (q (w 0x10c04e878d1036 0x207207bc56f0076 0xec00e80f70c96 0x2ec416d80e681ef) (w 0x5c40b5816f100a 0x3de021856f01ee 0x2c406b80d109cd 0xec00e8a490656))) (q (q (w 0x3462b9856f01ee 0x50c03a89b70e89 0x34417e83010776 0xec00e80f70a2a) (w 0x7203ac03b088a 0x34603a803b0be2 0x4e408c80df168d 0x62c3b68089026e)) (q (w 0x15cc3f884710746 0x1fd43fc856f0452 0x5ac0b788010f0e 0xdd41d680d102e2) (w 0xec00e804300ea 0x29ca03ac56907ca 0x299c0648a5b0d22 0x7403a839914da)))))) (q (q (q (q (q (w 0x1d601d8441088a 0x2012064c7f90609 0xe642f887f50d22 0xeb41d480c9088a) (w 0xdbc01d844100ea 0x159401c403b803a 0x274c4494075805e 0x2992068ca6506a2)) (q (w 0x34452b40f78ade 0xcc2b681be81a3 0x10c52d856f14e6 0x299a0acc441003a) (w 0x20720acc1590ade 0x110452d881b01d6 0x37c50d40eb803a 0x250c05884e509c6))) (q (q (w 0xcac01d846908f6 0xe20adc01d1492 0x282c0ad402f805e 0x3ac4b8862d12c2) (w 0x69c00e83990b4e 0x2ec444940398086 0xbc01c8801100a 0xbe27380d102b2)) (q (w 0x139c017856900e9 0xe60418210805f 0x2df4071888100bd 0x4dc23e80230ade) (w 0x10c23489b5026a 0x3dc01d8119003a 0x13ac42e405f805e 0x741b7847b1566)))) (q (q (q (w 0x29741428a650076 0x297c52b81810086 0x55203ac05f06a2 0x10c55a82c103b6) (w 0x75c04540d18076 0x2ac53382c10766 0x8c068800d01b6 0x11044da8135026e)) (q (w 0xec08c801d08d2 0xbc02f80750157 0xd203ac56500bf 0xbc02f80750156) (w 0x4e406d808e805f 0x25e4502838906ae 0xeb401d88eb07b6 0x741d28a3b003a))) (q (q (w 0x36c06f88f0806b 0x144c27189f106ae 0xd40b78303091a 0xe9401d811b08f6) (w 0x7401783a9075a 0xd602180210066 0xd44d484891491 0xea41d683a50076)) (q (w 0x267a01ac01d005e 0x1bf454089890122 0xbc1d6852d0ade 0x278a02fc021003a) (w 0x203a03ac1d70c6a 0x2f0c470817f0336 0x17c1cc80430b56 0x169c05f85730ad2))))) (q (q (q (q (w 0x2afc1c480750752 0xec01a847b074a 0x2ae00e802f075a 0x4b40b3803f02c5) (w 0x6e425185130222 0x189c42080ab03fe 0xd5c03a80bf05d2 0x15cc55f81a70712)) (q (w 0x16ac2d3847b0ad2 0xea41d783a50086 0xec017801d075a 0x1924039403f806a) (w 0x18a44c787dd1226 0x231c140897112c6 0xfc37e87db0f02 0x8401d80430b56))) (q (q (w 0x37c4e4403f80be 0x741d68669011e 0xbc01a891b0076 0xa145d280e680e7) (w 0x1e0402f86fd0fba 0xfc03988c70086 0x223405f405f8042 0xe2409c8075018a)) (q (w 0x15ec324898f157e 0x1cc37e878100be 0x10c2d38021007e 0xeb401a83a9074a) (w 0xfe01d802f003a 0xd4c4d4848915a9 0xea401a803f0232 0x7401783a5075a)))) (q (q (q (w 0xf8c018402f8076 0x25e201ac01d14b6 0x14c23d8a6106b6 0x50401d8743026a) (w 0x294401a80d70836 0x59201ac02f14ca 0xc4203812b004e 0x1d0c09a80530876)) (q (w 0x106c06b81410b1e 0x53c09b4031805e 0x181a01fc03b022e 0x288c3a18bc100ce) (w 0x12a401f873901a6 0x15942b689150f86 0xe6402185ab0b4e 0x5042c78429003a))) (q (q (w 0x14e533809d14e6 0x17e01d81170b9d 0x3d407d824b0255 0x1ce40698073826a) (w 0x29241e8833700be 0x14c2218a990882 0xbc0a0801d0b1e 0xc4019846114ce)) (q (w 0x302029c043006a 0x6c07a80fb0496 0x34401f8a6880bf 0x26d4543813501a6) (w 0xd401880530232 0x1aba018c02f0282 0x4d41c584070ade 0x7420d80d71142)))))))) (q (q (q (q (q (w 0xd6018802f0282 0xcc543891b011d 0x5040218877006a 0xc41d6803b005e) (w 0x12242f8402f803a 0xeb401780211352 0xec00e8031074a 0x114c1d889ec805f)) (q (w 0x15cc52b82570122 0xbc00e847b0ad2 0xc652f8a650076 0x35c46c832b0161) (w 0x2994528803101ee 0xbc222802f003a 0x36c15a811e8063 0xe241ab89f1026e))) (q (q (w 0x12342d284e309ca 0x2334244848f02de 0x74234846508aa 0xce01d8031005e) (w 0x8401987d311b1 0x7401883a9005e 0x1fba00ec02f088a 0x745a840218d6e)) (q (w 0xc62d987ee805f 0xce00e81090ba1 0x21b201ac36f0d81 0x16dc3e5403b803a) (w 0x10e2db87ec807f 0x21aa029c5011561 0x105c46c4075803a 0x16b441a8b2c811f)))) (q (q (q (w 0x208a048c01d1086 0xa9a04ec5b30b6e 0x5fc17140ab803a 0x3060ea81548163) (w 0x11b2068c01d11a1 0xfd2071c3b70286 0x7421940e7803a 0x3d600e843081d7)) (q (w 0xfea07bc01d085d 0x741fe411b803a 0x4ae00e8436823f 0xe120a7c01d0705) (w 0x743674159803a 0x57600e865a82b7 0x2a8a0afc01d0b59 0x740674173803a))) (q (q (w 0x5de00e8a9c819f 0xb420bdc01d1635 0x741be417d803a 0x62e00e887c8303) (w 0x16c20ccc01d0ba1 0x74050419b803a 0x69600e84928143 0x223a0d7c01d0d8d)) (q (w 0x8c108401d803a 0x8e11c827302ae 0xe6c035806f0d91 0xc241a283bf02b2) (w 0x1be41a82e080d7 0xc24583806b0c9a 0x16a43a987fb068a 0x6fe33c813a8377))))) (q (q (w 0x224565888b1542 0x1c2406581bb0f92 0x9ec14c880b0f1e 0x159c375856b133e) (w 0x85440982290b22 0x225c285859d170e 0xed408184c10202 0x11343f583270842)) (w 0x15ec3fe844511b2 0x377 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(14,8590442552),(16,9298140883638609731611),(17,56524034381555443589898378),(23,1024059),(24,138553095888986),(25,409868251980709917),(26,16174915760),(27,3122240455364105195389349438561857214248787978),(28,96218677297287),(29,1048635),(30,1121528813870252208),(31,136353267327054),(33,136354072633434),(34,139104060121269),(36,111829881547431942942285874),(37,563012083009576977),(39,1035947225669755014),(41,1139543212648112304),(47,4381525409328206670678544033636487),(49,1279072323898646547),(50,321265438430319699119964784956359499186314),(52,1040440927074992270),(53,454635022720153215127120197213664087130129),(54,132506722099376),(55,29058646072),(57,972865490711134344),(58,1048638),(64,8671005660219421614219),(67,932341341542989959),(71,139103523512535),(72,12215238784),(73,623996742093032377856596467912),(74,91282533493058972573622286),(77,8597119600884155211944),(78,16913465473),(80,38689869460746876731506730),(82,1139543212648169648),(85,925743),(88,576517380843626510),(95,918844286824349742),(96,842269349062525062),(100,1080980472493310064),(102,1121528814205984976),(103,11677450286),(104,28186771518),(113,14497161361),(114,1080966725309087856),(115,1540279456911474758),(117,190221619118106),(120,12416393279),(121,14564114495),(122,190221619183642),(123,190221619183690),(126,76471531802160004332847150),(128,1121528813668868272),(129,1121528814205796553),(130,14362820694),(131,9298248979925070422062),(141,1540279456911376406),(143,1540278906820018198),(146,72846488553454369890590864),(147,579416089308092343225110610058),(148,76170370389031857075880091),(149,1558295504352788506),(164,80273610948643),(167,1504246261309030414),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,1504245711217672206),(173,1024062),(174,4722929492202802004042),(175,28992077886),(176,92918531571846),(177,95117554827398),(178,99515601338502),(185,4280162592939940921418),(187,3948044634570608951338),(188,87971467477131),(189,1558295504352665629),(190,38689869460746876463071270),(192,827014676003959742973000204302),(194,10846928735012546469894),(195,9298001285247925452954),(197,12483674158),(201,16175112400),(202,467997858884264306003884032134),(203,1035927981128999046),(204,409868251980709914),(205,233104854622267),(210,2596448045820012860173768320540698),(211,136351656902713),(213,128104850071694),(215,846820508149126327687409426454),(219,102816552321087),(221,76473745659177615376785522),(222,129207784546474),(223,8486322025257252372622),(225,176475576025114),(227,163425616307353245215308726278),(239,1053944579064430763),(240,1053937981860438154),(241,1053944578930204810),(243,95667712679960),(246,10067492891),(257,8892380107599735521449),(269,131953275027600),(270,31435871654542306642878486),(273,1026919682631098536),(275,94016834592794),(276,1089970077414260850),(280,11289668611578937106450),(285,284757342233196325944452268058),(294,783706608773414975),(296,626472622208523650349258932401),(300,6937183316949163745137512682283054),(302,15705358563),(311,1085495068847669424),(315,102815075901590),(318,35063091929836598069747738),(326,138553096478876),(327,1139543212648366256),(329,12322906976431257542726),(331,1414193508872806426),(336,563016481593032760),(341,172627285393434),(342,1085496166949544071),(343,1414162721943142426),(353,1053962723153674387),(355,133053121708095),(365,9150404814659709632569),(375,2028466290842674116885172300431366),(378,128657491845258),(379,14499591248083033849922),(383,626472622171585122908306514120),(390,1080962878159519856),(399,27506309415048039130251290),(409,9335137988668561154249),(410,8855486620551492485288),(413,1139542662825058485),(422,8486488679886492393677),(432,1085468127255675049),(435,15495751454661412470796),(440,76171219020309195453202601),(445,1049464069583937707),(448,981883686357368922),(462,10738581531),(469,1121528814205788361),(492,6715407537944660877366),(495,125358889885838),(499,68915671633582329186009230),(503,8671005660219421343883),(504,114857251139428684068290646),(505,16913399937),(507,109413622153383),(512,896316391606640786),(518,1508765255978467402),(527,1049465171377447046),(548,8486466158589753508040),(549,139103523528904),(551,96768768532615),(555,139103523373213),(558,284758551601751309691830812694),(565,842273196279382070),(569,76473450479738993235148974),(570,138554908754100),(571,16242262243),(572,37783396492986990186717210),(573,1859799),(574,16645005501),(591,284757342233196325944452268046),(593,76171182131347188388020378),(597,29059186744),(598,2454431560583041301546289728946210),(600,1058470170803527819),(603,100616991817774),(604,7302553858654636807934968194465862),(613,1080992019110232232),(614,103366643761299),(622,114363102478471),(637,119859049332826),(638,842270998598467723),(652,1139547610761617589),(654,14429929535),(663,8633918501343362138284),(665,96218006102151),(667,113809789468811),(668,15705137307),(672,15235178663),(687,100615448510488),(688,113809252540462),(689,12322888959833724805134),(705,7674777890848593273003),(715,1657386792259280913),(720,9187568547373214269601),(735,14499438098204019736582),(739,842274297670394003),(742,8707800051580771631158),(745,3547451),(748,986388935453499547),(750,71333338764784021524627473),(751,3547417),(755,3547421),(756,14499591230488700059682),(757,72846340956976084891861126),(758,3219763),(759,80273610948675),(762,11437499272096421175318),(763,80273610948709),(764,1558304301049831450),(765,73148092724462484246880395),(766,1035908187906162790),(767,100616790794378),(770,3481903),(772,2028384577732141402395546015252498),(773,1089951383434608754),(774,8486466127797655748697),(776,284758853980834193189330411567),(777,1085497266528559277),(780,3547447),(781,2810159),(782,599233709255209296722970951818),(784,981864992377716826),(785,208915598876787),(786,1080944184179867760),(793,702641815480746012),(795,1116972981198831736),(796,264950604278852041168223092815),(797,71031291808897980798419078),(801,3023183),(804,2040035),(805,132506453762257),(807,23018848312),(809,1859767),(811,13208413754460270772294),(814,284753715308032908034016780310),(817,3514715),(819,64685206127272410331078795),(821,563016481593032729),(823,15385147573955359285355),(824,8929210537654111821963),(825,846779546699489450),(827,1544791853705740358),(828,8486322025257252348046),(831,13318846477486608433158),(832,3383659),(834,2974043),(838,8633913946059842347066),(840,68727060914256),(841,842273747041992855),(842,8634058125577939419334),(843,129758144512205),(844,1085468127255666827),(847,3449203),(852,5111781311226121239412233716990152),(854,837768498281513018),(856,1026919683100868776),(857,9150548933144977547322),(861,4722848418063056494654),(863,8670987648019868237962),(866,34760565385583354819829839),(869,4722888963654916128830),(870,8634040080387332194393),(873,124806851911818),(874,129206576603275),(888,684627416971264024),(903,1058466322915647630),(913,8670811988390934077609),(916,47189622254745054353503103640284569606),(917,842273747645841542),(919,4243161012353010024470),(921,837749804301860922),(924,927821796849270862),(926,963869287847886934),(928,69521130771167260804972683),(929,10268885134),(932,1914123857125269602),(934,594267742928275589939755794544),(936,23287824446),(940,2454451367623817491130021256298518),(942,1135006073687965820),(949,4746653365566915466453483746058440),(972,131953073193023),(983,6936818045460759527558),(1042,196819561537603),(1044,8929210537655454359691),(1045,113813011112078),(1046,3383655),(1047,2941249),(1048,14429921343),(1050,3547457),(1052,3449209),(1053,7969714099905612644415),(1055,3088753),(1057,12215238719),(1058,101716571013289),(1059,1053937981860438159),(1062,8634062630277010899082),(1065,132505044336775),(1066,3383611),(1067,4706053881015717925517962442309766),(1069,3481959),(1071,1116995522328051832),(1072,100615851294873),(1074,601701730873113600380110192774),(1076,842273747041992846),(1079,1058448728514674830),(1081,8670987630975894372491),(1082,87971467518094),(1084,12483739711),(1085,623997044324487280415116746956),(1087,12483674175),(1089,11745280145),(1090,118209782169742),(1091,1914089222441615402),(1092,37783396483988588098945080),(1093,114363102224523),(1096,139104596893867),(1098,614091105900292572028834799814),(1099,1139543212648366288),(1101,13960290457),(1102,132505648357536),(1103,783709904019308590),(1105,8929210537654112051339),(1106,113811198836890),(1107,963850593868234838),(1109,103366643679386),(1110,614092012926716688527107997874),(1111,599229175598801197092744413318),(1112,21475885115),(1113,3481935),(1114,19109822912278910582534009236425588762),(1115,132505648308384),(1116,3514703),(1117,21476352062),(1118,3449143),(1119,6936818045462168944774),(1121,3383643),(1124,1134987379708313724),(1125,139103523446991),(1130,139103523512473),(1131,1139536063943147673),(1132,16980410568),(1134,76473487157030168680571050),(1137,8080511659036887793727),(1138,986406528444915883),(1139,810743601982406719),(1141,125358554357967),(1145,8486466158036507517062),(1147,8929066404873044705419),(1149,3449175),(1150,3383639),(1151,3088727),(1153,16644964481),(1154,819735405792378934),(1156,3547439),(1158,2810191),(1161,3416445),(1164,113811198787734),(1166,113811266068650),(1168,27918336062),(1169,824254950485975182),(1170,96218006110347),(1171,9335169526511208620205),(1172,981886983818403975),(1173,28723642430),(1174,120409073827982),(1175,78624410157102),(1176,102814740168794),(1179,102816082477195),(1180,100065155334207),(1181,9150548930945954291766),(1182,579425459663930110651060027592),(1183,96217603424391),(1186,3383631),(1187,3416411),(1188,2842967),(1189,4243161012903638253594),(1190,136353804197974),(1191,842269349196808334),(1192,824239005419749478),(1193,1040432130981970062),(1194,824254399454986286),(1195,8929260079443331440723),(1197,783706608773414958),(1198,932347939015483531),(1200,3481969),(1201,68727597850686),(1204,27506088018085959281664014),(1210,846779546565034131),(1211,833263249520951440),(1215,1053941280395296874),(1217,23019388984),(1218,1135037413930401964),(1221,102816753819802),(1228,3416435),(1229,927840490828922958),(1232,7651115062),(1235,8486466158039661658246),(1236,76171182131347190535807180),(1237,936862533691826311),(1240,8633913992245169733770),(1241,11142297325370740170766),(1245,70372703944730),(1247,93695551328666912121282582),(1248,113257751429198),(1249,74959009283906837427200087),(1250,16242229475),(1253,824254950485901447),(1254,120409141239978),(1256,1058466322848465038),(1259,118210855911559),(1261,113643749955255696299327544),(1262,1139543212648317098),(1268,16710811702),(1269,28455206974),(1270,76473450479738995181469900),(1271,2974039),(1274,120407731691654),(1276,3481963),(1277,130303873360014),(1278,103915594293390),(1279,96218677321870),(1280,284758853980834210783664201807),(1283,3416427),(1286,1085481323139809415),(1287,3514711),(1288,65977879126102),(1291,1085497268072218825),(1292,1044962122311188519),(1301,208915598811243),(1302,113810661916807),(1303,1657393389933256784),(1304,3449191),(1305,125359024185544),(1306,9335137998015148269772),(1307,114363102478511),(1308,74962293209726508034818248),(1309,125358889951436),(1311,136904500256972),(1312,1135011021960126620),(1313,136351858401432),(1316,15302615240),(1317,113643749955257344492765209),(1318,113813011087535),(1319,132505044336838),(1325,132506453704913),(1333,1094477526070542490),(1338,986402681496125579),(1339,71032730812578761746538634),(1343,3039579),(1347,12550611091),(1349,120410617782426),(1350,100616052523143),(1354,120409141239986),(1356,125358889861273),(1357,9298244509318241878224),(1359,3948044634570608992298),(1360,114363102093451),(1362,126456051843135),(1367,132506990485703),(1368,132506990485680),(1369,8707921672962785788108),(1370,1089975025887764626),(1371,8929066404872709161106),(1372,1139543212648243401),(1373,15975686546254390026262),(1374,103367400792108542938767439),(1376,9298244509316563935374),(1377,626470808782878213465190285513),(1378,13577380161131920351249),(1379,9187564045425740382425),(1380,8929070911221921120426),(1381,8634058125027780444298),(1382,797232803033186448),(1383,117109666349102),(1384,9335137998015416795348),(1388,14027014286),(1389,8486479672687237652682),(1396,114363101986891),(1397,125358889853128),(1398,103367622207080622914215958),(1400,1085495067505434827),(1402,113812742340747),(1403,9298244509318241714379),(1404,1094477525197996179),(1405,6899884020519520125071),(1407,936862535436583047),(1408,12618090910408166268950),(1409,12618090910408166268998),(1410,100616052621459),(1411,3357699279667662995478),(1415,32342566113845914941128783),(1416,102815545647238),(1417,2974031),(1418,139104396017873),(1419,100616052613262),(1420,4612231017210124427320),(1424,842264949606695046),(1427,1058448728716075162),(1428,22482518072),(1429,175930451370009),(1431,1058448728715903115),(1432,15302459549),(1433,120410617757883),(1434,102816485294234),(1435,98416425255046),(1436,614092012594657280801826586802),(1438,1058449279075868826),(1439,8486322025257252274310),(1440,10537353358),(1441,12550643854),(1442,114363102445743),(1444,1117012018962432152),(1445,70730204160228680669446282),(1446,8634058125027579388042),(1449,788210208669253766),(1452,6936818041062713122950),(1454,8412701699742960402574),(1456,2089335797133173826439968242941962),(1457,11437260579115939078166),(1459,1035926881885814886),(1461,117659958689855),(1462,15369633904),(1466,120410684416142),(1467,100615448510550),(1468,84122774093878),(1470,963870386017198219),(1473,72846267097939447437975686),(1478,9298194954321929101383),(1479,100616052646035),(1480,4746653365566915461932287771361414),(1481,69521130766643865874161798),(1483,100616052621465),(1484,132505044328583),(1485,824254949210833034),(1487,542280306608377477140784988298),(1488,828762948696924295),(1489,1116991675178483832),(1491,13355924648408021327914),(1493,13651113095330339184727),(1494,783714851821633582),(1498,8929151952371149840465),(1503,1139513522210095258),(1506,9187406391946964574286),(1517,132505648357529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16742c880e312ed 0x7dc26084210376 0x7062d988208377 0xeb451f858d15e1) (w 0x4040dd8102838b 0x7043fe88d90ffa 0x6ec3fe8b148377 0x283c08d41bb8382)) (q (w 0x7262d987de8383 0x2e34407867701cd 0x73e2d98792839b 0x203a0eec5b30e19) (w 0x16cc40241e58b66 0x236046815883d7 0x16cc3e680710ddd 0x7ce2d987cc80e3))) (q (q (w 0x205a117c5650375 0xc9442b42378b66 0x9c00d833e847b 0x8fe5638590804f) (w 0x2cba125c50b0c25 0x2ac3ba424f822a 0x24dc13a824e8157 0x9da127c65314ee)) (q (w 0x2d2c1cb4253827e 0x14ec53f812a84ab 0x96e47f8a4a84af 0x111412fc44705a5) (w 0xb02132c98b117e 0x2904104426b84d6 0x2bb42a4825a8413 0x253c4ff800e84eb)))) (q (q (q (w 0x251c07b427783aa 0x1822142c65104ff 0xb5429d85350486 0x8e42fd81568513) (w 0x46445781f10582 0x158c4868abc82af 0xa9e0c88b20853f 0xa9c18e886f1699)) (q (w 0x61a153c9370112 0xaa611c87af032a 0x2d61e680c30169 0x25a2061c18d1641) (w 0x152452542cd868a 0xb462348394859f 0xb7627285050945 0x4aa101c20315a1))) (q (q (w 0x11c431c42df8782 0xfcc0f581c485c7 0x159c22441c5813a 0xec42108419038a) (w 0xfcc0f5809d147e 0x11c42718816838b 0x203c4e284a7039a 0xc406685250782)) (q (w 0x8bc2968a3306e6 0x10640e484210812 0x7ac04e8a3f0762 0x108457581c507e6) (w 0xf420e2c1eb013a 0x16cc0e241cd96ea 0x6b423a823e838b 0x814566423f82d2))))) (q (q (q (q (w 0xe4c274809705d3 0x25c04482188607 0x2a6c11f852503ee 0x8bc29681eb00da) (w 0x71444e83ad013a 0x50c10c430f87e6 0xe541fb8211062f 0x8fc18184df061e)) (q (w 0x149454d81f70ad6 0x27141d6889d00da 0x14b40e281eb0ace 0x7de04e83f3045e) (w 0x32c181c56b039d 0xc1c3978bdb03ba 0x112452483410062 0x71411781eb0ace))) (q (q (w 0x7240fb84c1075a 0x2d8a187c3f3013a 0x33c0e7817f0196 0x2f6c044856b03ba) (w 0x2742b381e50b52 0xe5218cc1c507e6 0x199430c8319061e 0xc41a083c101ee)) (q (w 0x7dc2608a490892 0x8bc0f583ad0ace 0x7de0e4809d07e6 0x772187c36b06b5) (w 0x1ea218cc0cb0282 0xa5c181432b8b66 0x840bd86650ba6 0xc41e085b30e4e)))) (q (q (q (w 0x8604e83f3045e 0x32c100861b023d 0x15ac0ee8071039e 0x11b42d481410286) (w 0x7142b381e50612 0x7241e081f703e6 0x6e404e83f3045e 0xcac53b84e9019e)) (q (w 0x27142d4830f0042 0xc40fb852d0ace 0x2741f9822f0392 0x86010832a8403) (w 0xc6439783410962 0x2741f9822f0062 0x271423682010606 0x14b42b381e50612))) (q (q (w 0x2741f981c5045e 0x8060e481f703e6 0x8bc29684410399 0x7720e6c09d07e6) (w 0x22f42fa81410502 0x10fc07f82af0c3e 0x271427481b9039a 0x72423683190ace)) (q (w 0x15ac0e7832b0456 0x714117852d0402 0xcfa0e6c09d07e6 0x7e0cb801f07ee) (w 0x73e0e2831708d9 0x84443784df0399 0x141411f801f039e 0x130408181010ad6)))))) (q (q (q (q (q (w 0x7ac2b382011492 0xfcc0e2822f0a5a 0x714236813f013a 0xf041718236839b) (w 0x129c2608a490062 0x7dc0f981c91536 0x8bc0f5856703ca 0x8f20e7c09d07e6)) (q (w 0x13040808027047e 0x159c5988147028a 0x25c0a0823c828b 0x13040808027047e) (w 0x7340a282011492 0x7ac2368567039e 0x2741f9822f0a5a 0x4d2013c1f7038a))) (q (q (w 0x3d408f80ff018a 0x1914323894711f6 0xc418485630782 0x159c2348a4903ca) (w 0x72404e822f03d6 0xed41cc81f703e6 0x19c013809787e6 0x8340eb8020828b)) (q (w 0x148404b8071019e 0x2cc452489c51566 0x8bc29685a90ace 0xee40fb81c9013a) (w 0xfcc01383b50762 0x792010c14503d6 0x192a038c3090ace 0x25e1f9802703d6)))) (q (q (q (w 0xd14149827f0c89 0x8bc04b80310782 0x7cc0e4809d07e6 0x8dc013839903ee) (w 0x72404e80710042 0x71a010c1f703e6 0x15a4010402796c2 0xba42724021813a)) (q (w 0x2254280820300a6 0x114446c8311072a 0xeb40c98445089a 0x11ec2b985691206) (w 0x14f42d240318042 0x8644ee824b138a 0x2ac45a28021159a 0x2abc44a8525098a))) (q (q (w 0x64c46c8a17088a 0x14e0108903075a 0x207a038c5b70f4d 0xf042a280978b6e) (w 0x3e4385409d877a 0x9ec05b80e9018a 0x23ec1708123023e 0x199432f88350bce)) (q (w 0x16dc392810902f6 0xc1c02184550b52 0x114422286950662 0xeb40c9802111b2) (w 0x2de15281051206 0x189c1708bdb034d 0x4242b882ab10aa 0x8842db8725103e))))) (q (q (q (q (w 0x41405b83c1013a 0x10c22a85a9054a 0x111434a831304ba 0x64c01088d908a2) (w 0xafa05bc903075a 0x2dc03885b710be 0xc542d1859d0062 0x111402985010d2a)) (q (w 0x64c01088d908a2 0x2b2a05bc903075a 0x2dc44581e1040a 0x140434a832f00da) (w 0x114446c80530a16 0x240c1d68193088a 0x160c0f040538042 0x1b60f7888b06be))) (q (q (w 0xea405bc5b90191 0x1134228806d075a 0x113405b40e98042 0x3e601083a9074a) (w 0x2e4a091c0ff01e9 0x5160f08847000e 0x11220a3c3ad01f1 0x222c28484c106be)) (q (w 0x71601e85290a56 0x5120e3c5b91031 0xc40108891146e 0x1f641e087e88393) (w 0x6433f41cd8b72 0x283c24d84b9023e 0x1a84351834b10b6 0x2024238853502ee)))) (q (q (q (w 0x1ed43fb87e91022 0x7342dc87d90e9e 0x15940e381c90a8e 0x11240aa8327013e) (w 0x1a541af830709ba 0x11440dc857b1116 0x14c0748147038a 0x14c2b380210062)) (q (w 0x1fa40cc87a28033 0x4243d1409f8b72 0x16e404f87e90e42 0x8422a8a370682) (w 0x47a04fc1b903ae 0x50418387070196 0x23ec07b8341071e 0x7fc3008603128e))) (q (q (w 0x1fa4404878d02fe 0x27c06785b90fb2 0x15ac2b281c7039a 0xc42d4846d0ace) (w 0x3e400c81b900a6 0x14c1d588d8813f 0x64010809f0a02 0x3a61d681928033)) (q (w 0x14aa00cc09f0032 0x24f204fc4c3035a 0xf429585090982 0x2cfa01ec0a50a52) (w 0x159c18a856b0112 0x140410c8695014b 0x114446c83ab0a16 0xf40748019013e))))))) (q (q (q (q (q (q (w 0x840188053075a 0x147c2ce8590828f 0x277417a41998042 0x33422489c50e82) (w 0x51c2b281990756 0xc401083ad007a 0xe4a0a3c01900a6 0x7ec032804d00a2)) (q (w 0xcbc2c885a10b3a 0x1144236869511b2 0x1360b7856508aa 0x86c026856b11b9) (w 0x14c2b281470032 0x29446c404d8042 0x114400c804d0d2a 0x136010805302de))) (q (q (w 0x134283864909c9 0x13601080530032 0x9f2028c5b90619 0x2b243c687a30212) (w 0x16442b585a10a8e 0x1fa40648721098e 0x13402885b90fb2 0x1144226846d0032)) (q (w 0x14c2b281c708aa 0x13601881470042 0x242448e89b3019d 0x1e3440480f70cca) (w 0xe5403385b90fd2 0xcd42658341065e 0x87c2c8856b0ace 0x1340b4816d0aba)))) (q (q (q (w 0x16a42b281c7039a 0x8400c80530062 0x19743d1404d828e 0x32c2b282bb038e) (w 0xa6414887070f1a 0x6402982450492 0xc43ec804d04f6 0x11542dc87210fd2)) (q (w 0x26fa00cc1470042 0x28dc32c80cf0c32 0x20240e68341023e 0xc1c18981c70e5e) (w 0x1c1c19f85650196 0xa6c0d981b50f1a 0x32400c830d052a 0x16a42dc87d90fd2))) (q (q (w 0x114422680530062 0x13413d8021028e 0x15ac0a0829c8033 0x13400c816702da) (w 0x51c07c805308da 0x13622280208033 0x27c2c840198032 0x108448140518986)) (q (w 0x1962db881480a7 0xcca04fc5b71745 0x640108053009a 0x5840b2809e814b) (w 0x236401040c982c6 0x51e07480f9814a 0x2b6a0b1c3a5016d 0x240c20e81630ace))))) (q (q (q (q (w 0x29400c8031028e 0x2dc20e8902828f 0x64010834f146a 0x1daa0b6c147014a) (w 0x20041d6816d05fe 0x29401880211206 0xc62db8147009a 0x1362dc8b6d01f1)) (q (w 0x107402683ad02c5 0xc601880a50032 0x42409f85b70e49 0x3e62b68096809b) (w 0x6448180e915d5 0x1e8a00cc147014a 0x16e439040a58b72 0x58e2dc87e8828f))) (q (q (w 0x6601885670031 0x1f62018c5b90e0d 0xccc071416d8b72 0x111400c80e911b2) (w 0x14c07141998042 0x11342288199016e 0x1a5200cc0190042 0x198c2fc4199865e)) (q (w 0x7820e4c687038b 0x28fc03241cf9146 0x6ee0dd809683bb 0x7962db8a3f1019) (w 0x7ae2a286531159 0x16dc38580cb0f21 0x1e440d3826083e7 0xf0414241f78b52)))) (q (q (q (w 0x10c1a28abd03f7 0x28ec0f2894d088a 0x6401f84090042 0x5bc04f41e580ca) (w 0x1e420ffc17102d6 0x186413182018b6e 0x69c0f98b010cb2 0x1294021857502ea)) (q (w 0xce4196894d088a 0xc1451d8a9908ee 0x7fc2288a3503ca 0xf7420480210b52) (w 0x80e51f81e58376 0x1fc407b89491579 0x1f8c06683450782 0x12343e087d30fea))) (q (q (w 0x6401084450406 0x10640dd84650812 0x336010845103ca 0x225c0ddc48b11b1) (w 0x10842328021019a 0x16dc40640cd83ca 0x80e2b680cc83cb 0x2c1c32c8abb0139)) (q (w 0x8040d381f30236 0x253402185a90ae2 0x8de2ce85248437 0x9740f283090436) (w 0x7744a683450406 0x108c55c83390086 0x23642228451011e 0x14b4117803f03fe)))))) (q (q (q (q (q (w 0x640108465019a 0x16e4404408f8812 0x8ec03381ec819b 0x114405b41dd893e) (w 0x23c0298903083a 0x16e43e340538042 0x38c46c408f8032 0x204443780ce816f)) (q (w 0x5d40bf80a500ce 0x98c2fa85630526 0x196432a86191166 0x16a414080cb023e) (w 0xc242dc856b0f1a 0x5b41e08567019a 0x240c2b281c70ad2 0x3d4033839c814b))) (q (q (w 0x19444598947029e 0x1cc38340e38caa 0x38c08f80c50196 0xcdc2b281c7039a) (w 0x58c46c890308d2 0x14c3fc816d088a 0xc2039c5b90042 0x2364039889b014a)) (q (w 0x843fc844502c6 0x159c06640738b72 0x1e3403980a58612 0x15ac2dc816d1206) (w 0x1bc33e40739206 0x60c17740e3892a 0x984131840b045a 0x19642ef8619006e)))) (q (q (q (w 0x734397811f068e 0x3340e382810196 0x15ac2b385650f1a 0x1ed43a789030b52) (w 0x11140b183270fee 0xe6c0b68455028e 0xc402980b70dd2 0x236403983991136)) (q (w 0x2942dc87f90042 0x240c2b4816d1206 0x10401382628063 0x18dc0d3822b044a) (w 0x36c06f80d703ee 0xc1c1858407018a 0xbc41de80530b52 0x1492013c7ff0402))) (q (q (w 0x9c24a84a7162a 0x136426984eb03d2 0x71434386170cf6 0x1942db83451422) (w 0x7fc22881e513da 0x15a42bb857308f6 0x10a401880190042 0x492013c3c50782)) (q (w 0x140427189ed06d2 0x1642020c0190042 0x14940d68a5b0ab6 0x237439e84c30a4e) (w 0x134c0dc84eb0a32 0x28440e2868709b2 0x192402087d7068a 0x1f4c05b856b0af6))))) (q (q (q (q (w 0x84013894d020a 0x14b4214803100a6 0x22dc46c40278782 0x13640dc8ab680e7) (w 0x5fc131861513f2 0x37c06488f7019e 0x8042d480c501b6 0x564275840c814b)) (q (w 0x275c1908067155e 0x294203813b060e 0x794020806508e2 0x15dc2b9847b034e) (w 0x1cc02680710282 0x840ff894d016e 0x10a401880530032 0x8da026c0ff0a5a))) (q (q (w 0x2962ad858b14b6 0x16440d682450445 0x130408082bf057a 0x32628588d90b46) (w 0x134c037c06f0d11 0x11a408140cd89d6 0x1f5c50880cd11b2 0x19244f480410502)) (q (w 0x2dc03981410dfa 0x842d481050fa6 0x15a42bd803100a6 0xf04013842d009a) (w 0x872013c429077a 0x10610081a703e6 0x91c04e846f01c5 0x249c04f85590b4a)))) (q (q (q (w 0x129c262821d019e 0x149410081a703e6 0x25340f283090ae2 0x296c46c856f142e) (w 0x50404b85a9089a 0x8402981ff00e6 0x1360188027045e 0x19c0dc80ff037d)) (q (w 0x198c0ac84d70bf2 0x185430b88b313f2 0x1674456822104c2 0x7cc184834509d6) (w 0x15c40f28201034e 0x1cc0a085a90ada 0x1404032805303fe 0x2761f280210062))) (q (q (w 0x1d5c37688b300d5 0x98424185810c2a 0x24ec1f581a70082 0x124412e821b0ae2) (w 0x1941a284290b52 0xef41f281eb0442 0x1ae2b681e48083 0x27406780b70082)) (q (w 0xc14193859d0b52 0x1cc0a08501089a 0x1342848053012e 0x9c11781ff0042) (w 0x1aa020c031077a 0x8bc04b80410612 0x2532020c031004e 0x8bc04b80410ade)))))))) (q (q (q (q (q (q (q (w 0x10a013c031004e 0x158a020c021088a 0x1ca026c4d51626 0x1ae029803108d2) (w 0x1bc26a409d8042 0x20c4d882bb0372 0x8f400f8245000e 0xa044bb81ad0702)) (q (w 0x13ac28585a308e2 0x1f9437f87830b22 0x2b0c08181010fce 0x27446c84450982) (w 0x2dc03980a50282 0x8402980190b52 0x159c2b5822f0a5a 0xc401380410ad2))) (q (q (w 0x10422287e28083 0x149a013c0270042 0x130446c404183ea 0x198c07b406f891a) (w 0x1642066c345013b 0x334317859d1176 0xc4013806f0b52 0x842066c02100a6)) (q (w 0x47c04186550e92 0x32c184801f047a 0x1e0c3e781ad0432 0x16442b5856904de) (w 0x641828a5b0b3a 0x1bc284850b09d6 0x1f9423880b7004e 0x50437f822f0ace)))) (q (q (q (w 0x14c018848d00e6 0x47a06bc0cd0042 0x38e06583090c9e 0x15a413d87830f9e) (w 0x35c2ad85910ad6 0x1f9403981410dfe 0x1bc24685a9019a 0x14c01880270ace)) (q (w 0x38c3eb40cd8042 0x15ac2b4827b0f16 0x32206bc55b0b22 0x19444d889470246) (w 0x8f408f80070106 0x8640658309003e 0x9bc3c587d7035a 0x16742c8856b0ad2))) (q (q (w 0x1c1406b830514b6 0x201c05b80730282 0x642d480cd0fce 0x1404284850b091a) (w 0xc4013856700de 0x84222802100a6 0x2de1a2817280df 0x84018848f0149)) (q (w 0x2d9c587897e8193 0xe640d6873d0702 0x149429389ed0082 0x16442b480450b4a) (w 0x271422284510192 0x9c02980190042 0x1bc018822f0a5a 0x13040dd40418ace))))) (q (q (q (q (w 0x10601080310082 0x15dc038822b0401 0xb8c04f894d058a 0x149412584a7098a) (w 0x134c29d84eb0b4a 0x84020803108e2 0x197c34f866113f2 0x1be013834501ee)) (q (w 0x47c13183071431 0x16a410081a703e6 0x12f42b9894d0aea 0x186447d806f03ca) (w 0xd1407b86650cbe 0x11a4561806508ee 0x504013801911b2 0x14c01881ff00e6))) (q (q (w 0x104021852d0042 0x19423880b680df 0x6424889c513da 0xc42968451004e) (w 0x151c02080430042 0x7fc035407180de 0x2362035c0210082 0x794035859d142e)) (q (w 0xc402081ff00e2 0x84222806f0042 0x1be02080f900d7 0x2c1c038c57103e5) (w 0x15bc1a2894d0612 0x9c03284450086 0xc40ff80730282 0x1ac04b802100a6)))) (q (q (q (w 0x10e020806f03ca 0x19ec5078071023d 0x11bc4a68309092a 0x114425389ed0ade) (w 0x10c2268ad1088a 0x1ac04b806f03ca 0x1cc0a080270032 0x14c018804103fe)) (q (w 0x11a456140278042 0x77a018c44511b2 0x1a1407a4041839e 0x6e407f804389aa) (w 0x20c4d882111316 0x2f141e0823d000e 0x16444e08569003e 0x40c4cd84eb0b3a))) (q (q (w 0x16dc10b82150426 0x11a429584450f7a 0x1f0c23888d90982 0x1cc29680310f8a) (w 0x8bc01087c100a6 0x9c0478019007e 0x266c2978796803f 0x142c13d81ad0c22)) (q (w 0x294081859109d6 0x33c3e284c10f82 0x14ac2d4877f003e 0xc446c84c108d2) (w 0x1cc01f822f0a5a 0x8404787c100a6 0x15ac00c80270f86 0x159c0138019007e)))))) (q (q (q (q (q (w 0x6600c8027007e 0x7e00c827b0039 0x2543cf80b10ef5 0x9e00c801c8043) (w 0x107c01589291231 0x14642398205072a 0x92c1af89dd0446 0x16943a0836b08ae)) (q (w 0x130c2c5851f0892 0xf432481930982 0x181401040318ad2 0x5844f5859f099a) (w 0x33c4bb82190b22 0x22403f808500f6 0x8600c80671272 0x24201fc3c1023d))) (q (q (w 0xe4c1af8007167e 0x142c284806d0042 0xf401888970a4a 0x159c2b4856b0032) (w 0x442ce80508063 0x5fc0be403d8326 0x182c2fe8013120a 0xc142ad805080a7)) (q (w 0x2e0c98a0d0016 0x2d4c1268053019d 0xc1c1aa803d0016 0x159400c83950726) (w 0x14042b4834d0ad6 0x17f405889048017 0x84295403d8032 0x51401e80110986)))) (q (q (q (w 0x22403f8085019e 0x64c00580671272 0xc42b385690ad6 0x21e400e400b8a02) (w 0x13042c8827b1316 0x640b281130896 0x1574018856b0326 0x1fc53a400b8016)) (q (w 0x2c5cc844a8043 0x2e01880210326 0x1d201ec3ab0895 0x142c00540518032) (w 0x2e0c98031007a 0x1642018c01905c9 0xeb4005401f803e 0xf642180ce8017))) (q (q (w 0x14e27183691565 0x24aa032c2d700a1 0x64365406b8032 0x1c6507806a80df) (w 0x27aa03dc0191241 0x2dac03a408f910e 0x50446b40918032 0x23e1a2808e812b)) (q (w 0x1e2c1e083450255 0x25e3c787830efe 0x2924560893900e9 0x11141ba80190f0e) (w 0x29643282ba813f 0x1b4052803b0ef5 0xcbc2d185790bd6 0x2abc1888313062a))))) (q (q (q (q (w 0x113422888d90d2a 0x27c1d680190f0e 0x1b617c81988077 0x1b434a849d0d51) (w 0x6c404d8a4e80db 0x2a6c036803506d6 0x1e1c04f803b075a 0xb540db877a806b)) (q (w 0x11241b5876a8077 0x15a42b2861c80db 0x187204dc009000e 0x27e004800706ea) (w 0x1e442da89db0f11 0x1e242b38790814b 0x1e4c337878c8163 0x46c2258af70ca2))) (q (q (w 0xc1c1c38313093a 0x1e442b6878f0f0e 0x1e2c2b980910ace 0x3145bc893b05a2) (w 0x15cc21e813b026e 0x2de1b5835d0ace 0x1114421815b0f25 0xdac1ae80b70112)) (q (w 0x3260a08b7c816f 0x2dc02b813b026e 0x2cda02bc573087a 0x2de4378b270052) (w 0x37c06d88f71209 0x15b433c40cd8ade 0x7aa06bc1d511ee 0x21ea071c56508fa)))) (q (q (q (w 0x2e1ba87870016 0x1e3451584450f25 0xf7c34086bd0016 0x11c4545834109b2) (w 0x1e242bc8b91134e 0x1e3c16081b90f0e 0x2cdc48280ad01c6 0x2dc3c580cd16b2)) (q (w 0x11ac48c808901ae 0x1e1c02b8b5c8017 0x9d446c879281f3 0x1e1c07c87831596) (w 0x159c0d385670f22 0x2b4071878f0016 0x241459b80190dea 0x2d6404880b716f2))) (q (q (w 0x246406280cd01ae 0x87a005c08908d6 0x1292066c5230356 0x112a071c56d08ee) (w 0xeb43c641018752 0x1a3c0808793145e 0x1e3c23884d90d02 0x4063c483990f0e)) (q (w 0x1e4a01ac5650069 0xd43c688891196 0x15943c8893b034e 0x33407187890202) (w 0x1e1c05b878b04aa 0x2641cb83411232 0x1c4a01ac089026e 0x27443c1813f0066))))))) (q (q (q (q (q (q (w 0xd0401a877b1362 0x21c1cb81ef0372 0x34c015844f1356 0x246409b8a2d01be) (w 0x26ea019c0070112 0x1dec00c81b901fe 0xcc0038b4d03ae 0xd60158029010e)) (q (w 0xd40448119173d 0x224014802b072e 0x26ea015c033000e 0x6e43bd80358032) (w 0xcc07f808710de 0x11a45a240cd8112 0xac09c80cd005a 0x10f412a402b8112))) (q (q (w 0x1c4d8802d072e 0xb601580890066 0xe641d686910f19 0x2b2c3c388d90f26) (w 0x1c08c878b0112 0x1b4019802d0056 0x2d34565831b063a 0xcc015802d0232)) (q (w 0x2cfa015c089000e 0x49a016c08900d2 0xe541c9802d00ba 0x50420040338112) (w 0x3402c8537124a 0x2c044802d024e 0x3e40cb40698056 0x26c41af816713ea)))) (q (q (q (w 0xe5c1b4805d03c6 0x2c019808900d2 0x15c1af406d8056 0x2bd4064853680af) (w 0x2cfc2b9805700b6 0x1a41cb836900da 0xac00580890066 0x15e04c821e8067)) (q (w 0x14844fd89ff026e 0x84459f84a109ca 0x224016891d168a 0x4e2034c02b0066) (w 0x241403480a900ae 0x13941ab89fb0a42 0xb42508397168a 0x247459f821113fe))) (q (q (w 0xb6019802b0112 0x2c3bd80ff0069 0xd6015802d0372 0x15e45881090385) (w 0xd6044803515b1 0x1c4a034c13f10e9 0x1e0c00c806900ae 0x76448280350e1e)) (q (w 0x1dec019802d0372 0x2e044802b0016 0x24435f8751012d 0x65c2b685730942) (w 0x89c005821113fe 0x343bd88790212 0x2bb2015c7830032 0x1e3c3c883c1050a))))) (q (q (q (q (w 0x24437a856d0ace 0x1e0c3c5877f068a 0x46c2a3825a805b 0x1e4449d81a71672) (w 0xce04886f50032 0x11c408f89ef174d 0xd62b2878f0782 0xb43c483090066)) (q (w 0xb04048878b0372 0x2cdc06d80ad016e 0x11ac543813b018a 0x2c3bf87830056) (w 0xbc3bd402b801a 0x11144268793016e 0xac0898b750276 0x142015c00b001a))) (q (q (w 0x15e3bd803385aa 0x15c23580d7126d 0xb2015c02b120a 0xb63bf856d013e) (w 0x24ec0d389830235 0x1a604880190136 0x22cc077808d0525 0x46c32c86550bbe)) (q (w 0x24437a893b034e 0x1a43c18035068a 0x1e2c01687890612 0x314003877f016e) (w 0x21e403a402d8122 0x1b6c10881b9005a 0x50c06f80290032 0x2c09b813b0282)))) (q (q (q (w 0x26ec3bd402d8056 0x714495403581fe 0x21bc08c878b0f06 0x2c3bf8019006a) (w 0xb4096803b01fe 0xac01482110372 0xbc3c940298e26 0xd646185f8805f)) (q (w 0x1a617582870e51 0x64396877d0f0a 0x119c19f406d8dea 0x1a2046c46911b2) (w 0x1994034c8350bce 0x1df43c2878b0bf2 0x25e00c86db0e5a 0xc2424d882f05d5))) (q (q (w 0x192423d81a70122 0x1e2404b8a7708de 0x1c3bf81750322 0x1bd400c80ff002a) (w 0x189c03640978f06 0x21bc3c580350bc2 0x15c08c8783012e 0xa444187430db6)) (q (w 0xac00a802d01fe 0xa6389800b0efe 0xa4097803b00a1 0x1e3c1e0817a8057) (w 0x2524576402d8f06 0x10a43c8878f005a 0xc240e0892a805b 0x1e242b6802c806b)))))) (q (q (q (q (q (w 0x6401d877f006a 0x15b44b1878e805b 0x11143c980350f12 0xec3bf802d0f06) (w 0x643c88135018a 0x177445c8180805b 0x1e0c04784eb1256 0x6e4102878b0586)) (q (w 0xb43bd82c1164e 0x2c3bf80191276 0x1e436d80670e26 0x2de437a8b370076) (w 0xac09a80db0122 0xa4041807d120a 0x1e0c1a280a0805b 0x6e43c582c30032))) (q (q (w 0x2c3bf82c1164e 0x241409a8b370076 0x15e3c7808300fa 0x66a036c03b00e1) (w 0x1e4c0a7878d1166 0x11145248399076a 0x10241e0846d0f06 0x1dec036811b023e)) (q (w 0x1e3c3c4830900ae 0x24401685650ace 0x1e1c09a80c501b6 0x2414033800b0efe) (w 0xac014808300fa 0x101c1de8a9e805b 0x1a1c45c8159060e 0x11c43bf8345174e)))) (q (q (q (w 0x26842b987890f16 0x23943c181d707ca 0x3cc09880670372 0x5042b481a7003a) (w 0x6400580330ef6 0x1e3202bc02d0052 0x1e4c1cf85a3155e 0xc1c1908623029e)) (q (w 0x18a420389451226 0xb0417580b30c4e 0x740798057057e 0x20c03e890500ce) (w 0xcc3bd80190262 0xa403c86db0056 0x69c3c883e51342 0x15cc01681410ad2))) (q (q (w 0x173202bc00b0efe 0x110c3c989850096 0x8143c58469088a 0x213405982c10396) (w 0x20c03e89050efe 0xac01680330ef6 0x2c01480790db6 0x159c0d382ea8097)) (q (w 0x25a441a83090f12 0xd1407b86bb0cca 0x1e2c02587830782 0x640a080670efe) (w 0xa401680570122 0x12ac352404b8016 0x11bc324853b034e 0x6421483c114ee))))) (q (q (q (q (w 0x1504105406d8442 0x11141698a4105ba 0x2c9c11a806d0f06 0x50402581d7167a) (w 0xcc3bd80570122 0x20c482802b005a 0x12e005802900fa 0xf62036c3cb1099)) (q (w 0x20e426b8589014a 0x5643228647140e 0x1e2c0368783068a 0x6e40eb82050612) (w 0x1e243c8893b034e 0x1dfc2b6856515f2 0x1b6048801900ce 0x15c036804b0f1d))) (q (q (w 0xb40a080330ef6 0x1f404189050056 0xba014c00b0052 0xd2015c02908aa) (w 0x15943c480191276 0xac3bd402d8ada 0xb601680908057 0x47c57683090161)) (q (w 0x3443c788fb0782 0x1e0c37a8091005a 0x24140628b7901b6 0x4d422380830032) (w 0xac0878b43124a 0x1dfc014813f0076 0x39445f400b8016 0xb241864029831a)))) (q (q (q (w 0xa60c48029058a 0x62418682490e99 0x634072402b831a 0xbe0ad881c805b) (w 0x1fa418483c10599 0x1f6403381570f8e 0xbc2bb813b1232 0x20644e284e51022)) (q (w 0x7e40f8802d14d6 0x63c404818d0056 0x63445f40298052 0xa60c680e50052) (w 0x82c42281f50619 0x15ac151402b8492 0xa4015402d8492 0xbe1a281dc8057))) (q (q (w 0x20c01782650fd1 0xad448c87c70276 0x15d420788090056 0x1c8c14a88111036) (w 0x1f640168167035a 0x206407887070aee 0xe4312402b8ae2 0xac13c82390562)) (q (w 0x95a015c9370052 0x3fc408834508e2 0x4ec43787c71012 0x1894041808712a6) (w 0xf0449b82210472 0x1f6401589cd0fd2 0xa42b888190aee 0xb43398278805b))))))))) (q (q (q (q (q (q (q (q (w 0x1892016c02b0052 0x24dc11c82b7127e 0xa8419d881c8067 0x394207808307ce) (w 0x15ac38382bd1036 0xcc13c827b01e2 0x15dc3ec802d03ae 0xa42b888190ff2)) (q (w 0xa600c80750056 0x37431280e509f9 0x8a015c02901b2 0xac139821100fa) (w 0x7542ff40238052 0x2c0a011c0290046 0x84c358402983f6 0x8cc1b0820b0057))) (q (q (w 0xce00c8034805b 0x1da201ac309007d 0x1d9c3b8876f08ba 0x75410840398eea) (w 0x2ac40c403b80fe 0x12e1cf814e807f 0x15e0d4898b0445 0x83c4ae844f02a5)) (q (w 0x2bfc05f406d8112 0x16a456788eb08a2 0x4442b0895b0eda 0x1fe16a8761022a) (w 0x1ddc1f7840f0071 0x15ac4aa8767088a 0x158409d8885018a 0x1bcc15e82210472)))) (q (q (q (w 0x1d842ba876d012a 0x21a201cc07f05aa 0x1d8411c82b10ac2 0x222c4aa408f85aa) (w 0x111405a40978276 0x25c497856112aa 0xb2c04785770582 0x23ac03f8039058a)) (q (w 0x1d942d48095159e 0x15c416a87610eda 0x1ddc08381a48073 0x15dc2b58bad0ece) (w 0x1dd409c85a90ede 0x4544aa85610ae2 0x3fc08c81110ed2 0x15d416a87610ebe))) (q (q (w 0x2ba407b407f8ebe 0x3145808651128e 0x16a456788eb0782 0x20a43b4889f0eda) (w 0x1d9c16a87610a5a 0x3642b0895501c2 0x23e3af84b70ebe 0x8e40ca813f030d)) (q (w 0x4ec04285610f5e 0x1d8404781350a6e 0x1582047c75f05aa 0x14dc09d80850552) (w 0x1fc047886101aa 0x1d843af87650072 0xe616c82d705aa 0x1fe15c89fd043d))))) (q (q (q (q (w 0xe4042c2d70015 0x2e6c1468666811f 0x256214808901c2 0x164c04a85391231) (w 0x25e2678a370242 0x6b42b58a39043d 0x83c0e582b71742 0x634153808706da)) (q (w 0x24c43f18acb06be 0x2a8451b80890232 0x17643cd409b9232 0x2464550809b1362) (w 0xa3204dc08905aa 0x3845cd86670042 0x22426780970136 0x2e6a04bc1210b26))) (q (q (w 0x22404d87e70042 0x21bc0c689308043 0x1c3c5cd879b1232 0x22416a80210daa) (w 0x26e061886e8043 0x13c19182fb0251 0x26c49485770aea 0x1b541a78b9b1232)) (q (w 0x2d1409085930112 0x1a2027c429146e 0x3ac5a98665002a 0x1d0c07f81110e0a) (w 0x1ecc04a89371232 0x13c3d087f30e96 0x164c04485a905aa 0x8451b83410242)))) (q (q (q (w 0x2e6c04d4021812e 0x8437386dd0daa 0x8604482d5012e 0x2e6c04081d912a5) (w 0x4e2027c08901c2 0x1a6044804f08d2 0x2d4c08985771721 0x2060448b9b1232)) (q (w 0xadc10f81ad1741 0x21c10789b10396 0x2245cd8919031a 0x21c2ba8080810f) (w 0x1e8434887a28103 0x27fc139807e810f 0x1b408a81d50076 0x34043803b926e))) (q (q (w 0xe641d680690102 0x22404782d50042 0x22401d40218072 0x45438a403b801a) (w 0x22416a88a502f2 0x2e0c560874080d3 0x75401d8953075a 0x13c034813f0e2a)) (q (w 0xb5406e80e11736 0x23c01085930112 0x15ac049403b8072 0x2b2c15383ad10a6) (w 0x46408886330102 0x4fc38a89370136 0x8401d89190272 0x23c04482d50b26)))))) (q (q (q (q (q (w 0xab45a940218072 0x246404d81110102 0x1114494403b8112 0x22409c813f1232) (w 0xc7c18382d0809f 0x269c35983c10682 0x1e6c2bb856b020a 0x1e942ba804f11c6)) (q (w 0xb5401d87a90ae2 0x3fc04487430272 0x15dc191403b9232 0x164526882b12a6) (w 0x246401d800700b6 0x17449140078112 0x3742ba803b934e 0x1c07080891736))) (q (q (w 0x4540ea8692800f 0x23c0108006809f 0x254c47940078072 0x264107402180b2) (w 0xec4a9818f1116 0x3845cd8021114a 0x1c441808901ba 0x10a003c08f0072)) (q (w 0xa843e6804509d6 0x1bec23887cb081e 0x3c41f387c30ad6 0x2e842ba83c104f6) (w 0x15c40dc82b70f92 0x1ef45a9818d0422 0x1f0407f81190222 0x26c3e285770f76)))) (q (q (q (w 0xe404782d50f2e 0x61a010c13b000e 0x6d40d9813f011a 0x7c4582803b8446) (w 0xc944ba826b1316 0x44411c85c70aea 0x1f0401080830e72 0xb5400387970aee)) (q (w 0xe449b808f0072 0x8616a80070f2e 0x37406c804f0e71 0x23c00387970042) (w 0x4ea003c2d50072 0xe6041802181ba 0x3f40c540438232 0x16e2d782ce809f))) (q (q (w 0x1a02ec759000d 0x45413b4069916a 0x47427e406d80fa 0x14a41bd852480ff) (w 0x14e0de850300a6 0x20637b828b0f4d 0x562029c05313d9 0xaa043cba71626)) (q (w 0xc24073402b842a 0x24e0338158811f 0x195a038c0711601 0x134a04ac30908e2) (w 0x125a04bc36306ca 0x1e7a04cc1a1033a 0x27b204fc7a108e2 0x2caa050c5010d2e))))) (q (q (q (q (w 0x17f2052c62f0032 0x3542998a87126e 0x20c2fe40a98282 0x4d409c81110157) (w 0x113405a40ad926e 0x1834150880f177e 0x2b409f80a90aee 0x202c2e3827b0472)) (q (w 0x1dbc08884290ae2 0xb543cf8aa505b2 0x2ce2b5880c8163 0xb4a058caa50162) (w 0x55c54a8249088a 0x4ec2b880b10fca 0x17f42e381110472 0x4fc49b8aa50aee))) (q (q (w 0x1e7c16c876f015a 0x29438140ad85aa 0x3fc09586630152 0x1f542b889570276) (w 0x10c3f283450aee 0x20c04d8807000e 0x1e7c16c876f015a 0x2a940598aa505aa)) (q (w 0x1fec5d587d0814b 0x2a624384810fc2 0x28e12180a30009 0x2b606c80dd0c65) (w 0x2c6379866b0eed 0x210a059c2d9096d 0xb5c2ba80b58016 0x2d616b80b4816f)))) (q (q (q (w 0x4dc49280830e65 0x3260418a8c817f 0x374041813f0271 0x42c16a810d0e66) (w 0x34e0108732819b 0xb5406980d90275 0x4fc5c740d3819a 0xb5406980830e66)) (q (w 0x1f45a040d390f2 0x33643c80cd01a6 0x332069c07d1685 0x24c5a140d784a6) (w 0xf0408f86551166 0xc24009860b068a 0x1b4c5bb8a770ae2 0x35c06280d901ba))) (q (q (w 0x334069800706ea 0x2e3c05540938852 0x34c049813f1686 0x21605b80cd010a) (w 0x18c144809905d5 0x20d42f3885b0d3e 0x7a433286610cbe 0x16a40bb80f702ba)) (q (w 0x1c1a2847105ae 0x24e0a08b9680c7 0x4c30583c100c5 0x5242fb8a770ae2) (w 0x17f43698b770abe 0x2dc00383750852 0x822031c0dd01b2 0x45445f82c104e6))))))) (q (q (q (q (q (q (w 0x26606e807d03aa 0x164c04c80630159 0x2743514063810a 0x4c02483c1068a) (w 0x8e42fe88a70c16 0x81c09d40998442 0xb040c3898b04f2 0x15c44e28a770132)) (q (w 0x15dc00383750852 0x11e42b586368133 0x44445385710c16 0x21405b809901fe) (w 0x21603185930aee 0x3d41f883c11025 0x18a446189130bf2 0x15ac13d82eb0c4e))) (q (q (w 0x15dc00385a904f2 0x20c04d818d0ae2 0xadc108409981fe 0x214041818d0132) (w 0x20c09d859300c6 0x18c49b8063010a 0x1e92031c2d70016 0x15ac3d340858ae2)) (q (w 0x15c43d285490133 0x27616a806310f2 0x2af4055c1410d65 0x15dc2b881050f4a) (w 0x166435e88fd0ad6 0x1e7c00385a9013a 0x18c16a8879016e 0x2b62b88878813b)))) (q (q (q (w 0x1acc0408b190109 0xb5443c85770f4e 0x2c1405f408580c6 0x21e42b58084816f) (w 0x11e404c408580c6 0xb543d28577020a 0x2fc07f8134817f 0x27404280d5015a)) (q (w 0x1dda031c06310f2 0x3fc23c80858ad6 0x1dd42bb8b970ece 0x18c16c803d0ae2) (w 0x227c058409d8282 0x27401e82d70ad6 0xf204ec06305b2 0x18c04e82d90166))) (q (q (w 0x18e3218ac4807b 0x5340a88ba70e95 0x9ec5948562813b 0x15dc2e3880b0fb6) (w 0x14416b878f0aea 0x1e43e4860b176a 0x19c044808300fa 0x8445f40898032)) (q (w 0x172010c2d70f1e 0x4ea056c28b081e 0x1fc3c785ff0112 0xb0428a803f05ae) (w 0xf43f582d50f4a 0x2241f3403f9042 0x7540c485ff04f2 0xb6416b87750f1e))))) (q (q (q (q (w 0x7c401f8bbf0446 0x1e943fe82bd0582 0x20c010403f85aa 0xb5c3ba878f117e) (w 0x22616a87a505b2 0x2c6041807d0c15 0x202c40f80ad0e11 0x254c06280d50ad6)) (q (w 0x8e43ed80b10276 0x1dd4158878f0aee 0x1e9416c808905ae 0x272a01fc03f05aa) (w 0x1dd43c7860b0162 0xadc16c82d7022a 0x22616a87a5015e 0xcec1f340ad807e))) (q (q (w 0x6345d088210136 0x182c058803d01ba 0x4443ba878f0fd6 0xb6416b8119022a) (w 0x145416a87a50ffa 0x8a201fc0ad007e 0x7c44c5820506e2 0x187416085c716ea)) (q (w 0x1fac54a807f109a 0x1c1ba8821007a 0x206416b878f0aee 0xb643ba8b27007e) (w 0x23203fc2d50f4a 0x9e419281b50366 0x4d409d81890106 0x1b416485ff0452)))) (q (q (q (w 0x1fc5df82bd0582 0x1c1ba87fd0aea 0x1e9416b878f0aee 0x1fe16c877505aa) (w 0xd1427581c909ad 0xf9c40981b9008a 0x2e84410809b0422 0x182c01e8b9b031a)) (q (w 0x45408887eb0162 0x1e3c03f80ff0232 0x1ff416c82d70eea 0x11616a87a5000e) (w 0xac4106407f8112 0x8cc058802b0042 0xb543d287fd0472 0xfc40c807f008a))) (q (q (w 0xb643ba4021858e 0xae0af80218042 0xac41a802105cd 0x15fc00e40218032) (w 0x18c025401d8032 0xfe55c8b488057 0x1e42022c01902bd 0x18e535804b80ca)) (q (w 0x2403180391569 0x8e40254063857e 0x1b2025c0630c6e 0xb04400804b166a) (w 0x18e041885e8097 0x25d4124803b0269 0x15d4521804b064a 0x15dc2e380d901e2)))))) (q (q (q (q (q (w 0x18dc16b87910472 0xdd4041807d00c6 0x1d401dc801000e 0x19c430e404b8032) (w 0x1b601e87a880c7 0x8203ac5710041 0x6417540218aca 0x22600c858880ff)) (q (w 0x342056c52d1389 0x6456740af8032 0x2ce29682508163 0x19c205fc52d04b1) (w 0x14b402040cd8a5a 0x2a629680a88083 0x18a00cc0190055 0x7a4256402b8a5a))) (q (q (w 0x9c141804a80c7 0x33c01e8768804f 0x1b43cd404b8ef2 0x283c55e406d85aa) (w 0x1bc29a80070d46 0x33e1e0879f013e 0x1ce2002c2430009 0x24c416f8013068a)) (q (w 0x9a068c0ff0222 0x15d42b3800b05ae 0x44c08b87328017 0x34e16b8786804f) (w 0x34c245848f003d 0x1c43f1401f8ad6 0xd04232844880e3 0x1fd4276847109a6)))) (q (q (q (w 0x1f0407489a90ff2 0x1d7403d8033140e 0x1c040658071088a 0x34c00f8409084a) (w 0x15ac5b380910f0e 0x5c401085670ad2 0x5bc0b582fd0912 0x258c400401f8602)) (q (w 0x5bc0b5875d003e 0xb6c018402182e2 0x5c40b5816f00ea 0x8400f8045106a) (w 0x10c12f88be8043 0x1e743f1811911ce 0x8416a803d01a6 0x5bc0b581710eba))) (q (q (w 0xa42be81728043 0x1b141e08471068a 0x2d9c39e87f50612 0x1d42ba85771566) (w 0x5c400380d306ea 0xc040b7816b0912 0x1f8c00f8801091a 0x7e0288021088a)) (q (w 0x7c00740118022 0x8600f826e801f 0x1ca014c01f07cd 0x7c0464031803e) (w 0xb600f802c8067 0x2352021c01f00ad 0x7c0294045803e 0x19403a877c803f))))) (q (q (q (q (w 0x1942ba877c80a7 0x1942bb877c80af 0x39c2be882480e3 0x1bc0578a0f1462) (w 0x1eb42b587b700d6 0xb6402b87b100e2 0xbc417982ed0ec6 0x15e02980650efa)) (q (w 0x2bc518801d1049 0x14c17882f300de 0x14cc49b85ee803b 0x15c0a080d5150e) (w 0x1943be82d50f2a 0x17cc2f6823080d7 0x14ec0cf81850a9a 0x266424d88250a6a))) (q (q (w 0x39c32a865110b6 0x1eb403586f9081e 0x1ec400e82d50aee 0xc00082f305da) (w 0x7f4032877d05e2 0x15d402987b700ae 0x1df42b580650efa 0x8c3d1400180ca)) (q (w 0x7603b813a8007 0x8e087813d1155 0xe16a80030f31 0xb5c16a856b0ef5) (w 0x2dc064802680a7 0x21fc16b82d50ef6 0xfc346823a804f 0x1743d1803100ea)))) (q (q (q (w 0x1ccc02c89530f3e 0x1acc06280d901ba 0x1c58b81390102 0x1b43cd8577020a) (w 0x2dc07f87a7004e 0xb5443f82d70ef6 0x102441d86b28063 0x1ccc05381330aee)) (q (w 0x2dc018808300fa 0xb5443f82d70ef6 0xfe184894a8063 0x15d43cf803100ea) (w 0x21fc00380b701fe 0xb5c3bd8577020a 0x9e16a80270f36 0x12545d3854b00c5))) (q (q (w 0x1e8404f80cf1402 0x27e442d83090e62 0x1c1e0808f0caa 0xc600082d50f3e) (w 0xa4a02bc053004d 0x1e8404f8031012e 0x249c35682410142 0xc24056887f06ea)) (q (w 0x27e4459842900da 0x1e7c0038abd0caa 0x1b72018c57b05aa 0xc25485970286) (w 0x15c16b877b0062 0x1c55e865512c2 0x1dec04c82d50f3e 0x1ea2018c2d505ae)))))))) (q (q (q (q (w 0x20416a84451632 0x1e6c0a080530f4e 0x20fc2cb405985aa 0x1e9c04084a90112) (w 0x16202ec00705aa 0x2aa018c0570062 0xc42b5806385aa 0xb5c3bd851d020a)) (q (w 0x1dec03a82d500ae 0x1dec2ba82d705aa 0x1dea018c2d705aa 0x15e16b82d50aea) (w 0x50c0a0805d0db9 0x14c2bb802700c6 0x1dec00180570f3e 0x1b202bc2d705aa))) (q (q (w 0x18c02c8429003e 0x15dc02980270ca6 0x5a4003837500ea 0xd8434c816703c6) (w 0x1dec018887f00ae 0x24b2013c2d505ae 0x9a018c027019a 0x27e45d34053925a)) (q (w 0x10402bc6550ed2 0x1a4c08d81b903a2 0x4543b38007018a 0x10616c8771004e) (w 0x104018802f0ed1 0x1d9c184877108e2 0x227c439800705b2 0x9c16b81150126)))) (q (q (q (w 0x15d4056876f0aee 0x1de2018c2d900ea 0x10616c84451632 0x7c14f839f0005) (w 0x8cc020804b0ed2 0x1b64033802504f2 0x9c1ba801d0276 0x1c3b785770ece)) (q (w 0x9344aa8575015a 0xa2c16b889f0062 0x1d42b5877703ce 0x252c3b4401d85b2) (w 0x227c00e80ff0232 0x1d9c184802705ae 0x1c2ba876f0aee 0x1d0a00ec2d900ea))) (q (w 0x2c40a0804500be 0x8a00fc2d90096 0x9c025801f0596 0x464049401f85b2) (w 0x2554013801d003e 0x76018824d05b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,131953677172799),(2,2373205349243847972272472651284486),(3,639039),(5,127006143799439),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(12,4169432578455012253710),(14,8670798477591917510719),(16,132506722140336),(19,1523775),(20,6899915548466227757198),(21,4746626129676830125962894312071283),(22,72844680538322124993282214),(23,371416772350995155627658633295),(24,100616992022591),(25,1139538262362431624),(26,103367400792108542871592982),(27,3122240455364105195389349438561857214248787978),(28,100617059254407),(29,9150427329907120865343),(30,8389353535),(31,34760417753075723381891098),(33,6899915544067912818842),(36,111829881547431942942285874),(37,138553096257582),(38,2190765187496243285937433220562958),(39,9334903783343110029358),(40,62),(41,120406590734399),(43,849292759826888742563245047850),(45,113643639274792352479641625),(52,2332742054721546701964535277076506),(58,1499250),(63,2621496),(66,100616991866926),(67,264948790447315183715521740814),(68,1693419987324829752),(71,12618036865563303231567),(74,886401642377635721902182555727),(75,1630361895557537869),(77,8670811988390866763918),(78,1630431714076123171),(81,2373205349243847972272472986828806),(82,126453904359487),(84,1666451723256750181),(86,15436898419),(89,626472622134709627167352168563),(90,1491007),(95,6937153602761000571161634881069102),(96,842269349062525062),(97,6899906538517656944782),(104,7018293141068443015225189143044183),(120,12416393279),(143,1540278906820018198),(149,1558295504352788506),(164,80273610948643),(170,94018043199622),(172,1504245711217672206),(194,10846928735012546469894),(195,9298001285247925452954),(215,846820508149126327687409426454),(228,1634865494715129882),(240,1053937981860438154),(243,95667712679960),(285,284757342233196325944452268058),(294,783706608773414975),(295,8670951612624504545455),(297,12550643862),(309,842274847426166938),(327,1139543212648366256),(335,284757342233196325944519417870),(367,12765664862997775466522),(379,14499591248083033849922),(435,15495751454661412470796),(637,119859049332826),(735,14499438098204019736582),(739,842274297670394003),(751,3547417),(756,14499591230488700059682),(766,1035908187906162790),(784,981864992377716826),(797,71031291808897980798419078),(832,3383659),(841,842273747041992855),(847,3449203),(870,8634040080387332194393),(888,684627416971264024),(917,842273747645841542),(929,10268885134),(1046,3383655),(1048,14429921343),(1062,8634062630277010899082),(1069,3481959),(1079,1058448728514674830),(1089,11745280145),(1103,783709904019308590),(1107,963850593868234838),(1113,3481935),(1124,1134987379708313724),(1139,810743601982406719),(1149,3449175),(1150,3383639),(1174,120409073827982),(1176,102814740168794),(1179,102816082477195),(1186,3383631),(1187,3416411),(1188,2842967),(1189,4243161012903638253594),(1192,824239005419749478),(1194,824254399454986286),(1210,846779546565034131),(1221,102816753819802),(1228,3416435),(1249,74959009283906837427200087),(1276,3481963),(1287,3514711),(1339,71032730812578761746538634),(1354,120409141239986),(1405,6899884020519520125071),(1410,100616052621459),(1416,102815545647238),(1424,842264949606695046),(1433,120410617757883),(1467,100615448510550),(1491,13355924648408021327914),(1494,783714851821633582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xdd408c802b1259 0x1d0a00fc027000e 0x227c5d680fb0036 0x7c3b4802f0812) (w 0x2554126801d0ee2 0xb5c00380750062 0xb643b785770ece 0x50c045401b8aea)) (q (w 0x3640888b050276 0xdd400d8009001a 0x1882004c027000e 0x270c009801f005e) (w 0x1c09781410c76 0x17f42bb88a700ea 0x171c49b85750ad6 0x360048083004e))) (q (q (w 0xacc105802d0165 0x9e44648233056e 0x24c4588824f007a 0x20c00681350232) (w 0x24dc2e3800706ea 0x15ac03a80270012 0x84415b8278801b 0x3409d8009004e)) (q (w 0x24013800d0186 0x171c0608692801b 0x3406e80270012 0x8ec1a280128037) (w 0x2ddc2fe89c3049e 0x3fc08a81191262 0x35403a856b0036 0x242e3800d01ba)))) (q (q (q (w 0x9c00383750aea 0xd44a480d08013 0x4cc498886f00ea 0xdd406280dd04da) (w 0x9c08a8009000e 0x11c0638004801b 0x47c0248535002e 0x23ec34f8159174e)) (q (w 0x198432f88b313f2 0x3441e0834508e2 0x24c40a486f10026 0x45416b837505aa) (w 0x1c18480270222 0x11c05140058002 0x2e9c02481590a6a 0xb5c16a834508e2))) (q (q (w 0x41e080070612 0x1b342b588148027 0x5e00480f11062 0x22cc4fc869f0025) (w 0xb7c0a586610cbe 0x1c184834500d2 0x5c4a540138782 0x5418480ff0026)) (q (w 0x12440568a77000a 0xdd40138119022a 0x4e00480f1000e 0x5c01b88830dcd) (w 0xd141a387050e3e 0x27409580a90686 0x177c4fc89471332 0xd432c86550ca2))))) (q (q (q (q (w 0x20c413d83c10026 0x29dc006810f01fe 0x46408a8491015a 0x3c40038375004e) (w 0xd9a006c0010012 0x1841a4809709ea 0x17cc2df82f70bd2 0x2f405c8329030a)) (q (w 0x126c24a81a30176 0x216c4fc80ef01da 0x196432a88fb0bbe 0x124416c82d7035e) (w 0x423880070612 0x1bfc20784fa8027 0x9c08c800901e2 0x2413d807e802f))) (q (q (w 0x56402384d88037 0x6142f985bf0692 0x1a0424d8495033e 0x6c3138945105a) (w 0x11c400b8013018e 0x1f8438d86ff0fce 0x1400a800d0e7e 0xb5c1ba80ad14ee)) (q (w 0x24078827b05b2 0x9c0878119022a 0x400383090922 0xfc003400180ea) (w 0xb642078084800b 0x1400480f103ce 0xb64000876900ea 0x6013811901fe)))) (q (q (q (w 0x1606e85750149 0x9c088811512a1 0x2e9a000c001000a 0x1c10881b90392) (w 0x1d43eb87d508e2 0x20c0c6809b0aea 0x1d9c4538b770f9e 0x45408c81110002)) (q (w 0x20c401382d901fe 0x1601c80018012 0xb02006c0010275 0x3406c82690182) (w 0x1d9c0028001004e 0x36004883105b2 0x6cc1298033030d 0x262c58282a3036a))) (q (q (w 0x2ddc45380f10ad6 0x1c1ba83250e56 0x1244000800d00fa 0x9c16c8767000a) (w 0x15d43ea80091062 0x21a006c0091062 0xa009c007068a 0xa7c1cc839f0a56)) (q (w 0x20c400386e70d9a 0x56006800901e2 0xc2400a84710025 0x6200ac007001a) (w 0x13200bc0070952 0x149c29584eb0732 0x1b8c23880170006 0x1c00683090fce)))))) (q (q (q (q (q (w 0x283c0474015802a 0x1b5c04a840f0cf6 0x8400180170dce 0x5442683bd078e) (w 0x3c400383750612 0xec03c8067001a 0x262c00881b50ad6 0x2940048001004e)) (q (w 0x814005815501b2 0x7540e580050372 0x2e03a802703ae 0x4004898b004d) (w 0x24013800b0052 0x2fc23880568017 0x1c1ba807500a6 0x9c416c876f001a))) (q (q (w 0x6e4006840f0aea 0x1dc400480f103ce 0x2c16c802703b6 0xa54148800e8023) (w 0xb640e880110eee 0x3e0058009004e 0xb6400789550275 0x222007c00b0002)) (q (w 0x23f400186ab0952 0xdd402580bf051e 0x34004827b000e 0x1b62008c2d90ede) (w 0x5616c80170286 0x23c1a083bd1665 0x1aac4a288fd02b2 0xc147877900b6)))) (q (q (q (w 0x1ddc0088135002a 0x239c14a81ad036a 0x3c40f3827b03a6 0x401380750012) (w 0x3416c876f0612 0xac3b44003800e 0x11c40f8801312ea 0x20c41ba877103c2)) (q (w 0x1d403381b90012 0x2c16c800f00aa 0x341848001004e 0xa543bb4007800e) (w 0x74c00188e7081e 0x34013876f000e 0x19c00480f103ce 0xb64007805512aa))) (q (q (w 0x9c2ba898b0016 0x9a001c0010012 0xc13540078582 0xe0008009004e) (w 0x99c0028afb1641 0x9c004800304da 0x13c15e40058002 0x6a4000802705b2)) (q (w 0x14004800304ce 0x2a540f880428017 0x14003800b0096 0x24000800304ce) (w 0x14405a802705b2 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h97 h110 h111 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4150,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1153 u24 24) u55 55),(R u123 Z2206 123),Z3538⟩,⟨Z342,(R u32 Z1400 32),(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨Z624,(R u98 Z1740 98),Z2781,Z3933⟩,⟨Z936,(R Z1982 u55 55),Z3088,Z4039⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u112 Z2266 112),Z3595⟩,⟨(R u1 Z417 1),(R Z1445 u96 96),(R u123 Z2635 123),Z3839⟩,⟨Z671,(R Z1795 u97 97),Z2901,Z3957⟩,⟨(R u18 Z985 18),Z2027,(R u110 Z3222 110),Z4060⟩⟩,⟨⟨Z194,Z1288,(R u112 (R u110 Z2356 110) 112),Z3674⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),Z2690,Z3875⟩,⟨(R u112 (R u79 Z810 79) 112),Z1852,(R u123 Z2953 123),Z3998⟩,⟨Z1032,Z2076,Z3321,Z4107⟩⟩,⟨⟨Z255,(R Z1364 u59 59),(R u63 Z2399 63),Z3738⟩,⟨(R u79 Z557 79),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2745,Z3907⟩,⟨(R u82 Z901 82),Z1905,Z3016,Z4018⟩,⟨Z1072,(R u110 (R u98 Z2160 98) 110),Z3451,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1176 u95 95),Z2223,Z3553⟩,⟨(R u79 Z346 79),(R u32 Z1412 32),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨Z628,Z1763,Z2793,Z3937⟩,⟨Z948,Z1988,(R Z3096 u59 59),Z4044⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2276,Z3615⟩,⟨(R u65 Z443 65),(R (R Z1469 u30 30) u61 61),Z2652,Z3854⟩,⟨(R u110 Z701 110),(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128),Z3981⟩,⟨(R u82 Z998 82),(R u112 Z2042 112),(R u63 Z3236 63),Z4064⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R u110 Z2361 110),Z3684⟩,⟨Z520,Z1535,Z2695,Z3880⟩,⟨Z830,Z1868,Z2966,Z4006⟩,⟨Z1046,Z2103,Z3328,Z4111⟩⟩,⟨⟨Z303,Z1370,(R u112 (R u110 Z2476 110) 112),Z3756⟩,⟨Z568,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u127 (R u123 Z3050 123) 127),Z4024⟩,⟨(R u18 Z1083 18),Z2172,Z3488,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1181 u95 95) u119 119),Z2239,Z3574⟩,⟨(R (R Z377 u16 16) u24 24),Z1424,Z2594,Z3827⟩,⟨(R u79 Z656 79),Z1777,Z2804,Z3943⟩,⟨Z962,(R Z2006 u111 111),(R Z3123 u128 128),Z4048⟩⟩,⟨⟨Z146,Z1256,(R (R Z2299 u46 46) u61 61),Z3619⟩,⟨(R u65 Z450 65),Z1478,Z2657,Z3861⟩,⟨(R u79 Z755 79),(R u98 Z1829 98),Z2921,Z3985⟩,⟨(R u82 Z1009 82),(R u112 Z2051 112),(R u63 Z3266 63),Z4091⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),(R u112 (R u110 Z2369 110) 112),Z3718⟩,⟨(R u79 Z539 79),(R Z1550 u96 96),Z2707,Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,Z2972,Z4010⟩,⟨Z1057,(R Z2114 u97 97),Z3337,Z4116⟩⟩,⟨⟨Z310,(R u123 Z1377 123),Z2499,Z3774⟩,⟨Z597,(R u34 (R u1 Z1668 1) 34),Z2761,Z3921⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R u127 (R u123 Z3057 123) 127),Z4029⟩,⟨(R u82 Z1107 82),Z2183,Z3496,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u96 96),(R u112 Z2255 112),Z3579⟩,⟨Z399,Z1436,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨(R u79 Z660 79),Z1789,(R (R Z2881 u24 24) u55 55),Z3950⟩,⟨Z969,Z2011,(R (R (R Z3200 u30 30) u46 46) u61 61),Z4054⟩⟩,⟨⟨(R Z188 u66 66),Z1273,(R u110 Z2307 110),Z3639⟩,⟨Z460,(R Z1494 u95 95),Z2673,Z3866⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3994⟩,⟨Z1023,(R u112 Z2057 112),(R u63 (R u32 Z3273 32) 63),Z4101⟩⟩,⟨⟨(R u65 Z237 65),Z1343,(R u110 Z2375 110),Z3724⟩,⟨(R u79 Z550 79),(R u63 (R u32 Z1562 32) 63),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,Z2998,Z4014⟩,⟨Z1065,(R u98 Z2145 98),Z3399,Z4120⟩⟩,⟨⟨(R u79 Z334 79),(R Z1388 u95 95),(R Z2537 u97 97),Z3789⟩,⟨Z615,(R u98 Z1735 98),Z2768,Z3926⟩,⟨Z924,Z1963,(R u123 Z3068 123),Z4033⟩,⟨(R u82 Z1120 82),(R Z2194 u59 59),Z3521,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4151,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1154 u24 24) u55 55),(R u123 Z2212 123),Z3539⟩,⟨(R u79 Z343 79),(R u32 Z1401 32),(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨Z625,(R u98 Z1742 98),Z2782,Z3934⟩,⟨Z937,(R Z1983 u55 55),(R Z3092 u59 59),Z4040⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u112 Z2267 112),Z3596⟩,⟨(R u1 Z420 1),(R Z1446 u96 96),(R u123 Z2640 123),Z3840⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z1796 u97 97),Z2904,Z3958⟩,⟨(R u18 Z986 18),Z2030,(R u110 Z3223 110),Z4061⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1297 18),(R u112 (R u110 Z2357 110) 112),Z3680⟩,⟨(R Z511 u66 66),Z1532,Z2691,Z3876⟩,⟨(R u112 (R u79 Z812 79) 112),Z1854,(R u123 Z2954 123),Z4003⟩,⟨Z1037,Z2077,Z3323,Z4108⟩⟩,⟨⟨Z261,(R Z1366 u59 59),(R (R Z2404 u15 15) u48 48),Z3739⟩,⟨Z562,(R u32 (R (R Z1628 u24 24) u30 30) 32),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),Z3017,Z4020⟩,⟨Z1074,(R u110 (R u98 Z2161 98) 110),Z3452,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1177 u95 95) u119 119),Z2227,Z3555⟩,⟨Z349,(R u32 Z1413 32),(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨(R u79 Z645 79),Z1765,Z2794,Z3938⟩,⟨Z950,Z1991,(R u123 Z3099 123),Z4045⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2289,Z3616⟩,⟨(R u65 Z446 65),(R (R Z1470 u30 30) u61 61),Z2653,Z3858⟩,⟨(R u110 Z704 110),(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128),Z3982⟩,⟨(R u82 Z1000 82),Z2043,(R u63 Z3246 63),Z4079⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1328 82),(R u110 Z2363 110),Z3686⟩,⟨Z522,Z1536,Z2696,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,Z2968,Z4007⟩,⟨Z1051,Z2109,Z3331,Z4112⟩⟩,⟨⟨Z304,(R u123 Z1371 123),(R u112 Z2479 112),Z3763⟩,⟨Z585,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2753,Z3915⟩,⟨(R u82 Z909 82),(R u110 (R u98 Z1936 98) 110),(R u127 (R u123 Z3051 123) 127),Z4026⟩,⟨(R u18 Z1095 18),Z2174,Z3489,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4159,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1212,Z2243,Z3575⟩,⟨(R (R Z378 u16 16) u24 24),Z1428,Z2597,Z3828⟩,⟨(R u79 Z657 79),Z1778,Z2805,Z3944⟩,⟨Z965,(R (R Z2008 u111 111) u119 119),Z3177,Z4049⟩⟩,⟨⟨Z147,Z1262,(R (R Z2300 u46 46) u61 61),Z3620⟩,⟨(R u65 Z452 65),Z1479,Z2664,Z3862⟩,⟨(R u79 Z761 79),(R u98 Z1836 98),Z2922,Z3986⟩,⟨(R u82 Z1010 82),(R u112 Z2052 112),(R u63 (R u32 Z3268 32) 63),Z4093⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1334 82),(R u112 (R u110 Z2370 110) 112),Z3719⟩,⟨(R u79 Z543 79),(R Z1552 u96 96),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,Z2977,Z4011⟩,⟨Z1058,(R Z2115 u97 97),Z3339,Z4117⟩⟩,⟨⟨Z319,Z1381,Z2511,Z3784⟩,⟨Z598,(R u34 (R u1 Z1669 1) 34),Z2762,Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u98 Z1948 98) 110),(R u127 (R u123 Z3061 123) 127),Z4030⟩,⟨(R u82 Z1109 82),Z2188,Z3500,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1232 u96 96),(R u112 Z2256 112),Z3589⟩,⟨Z401,Z1440,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨Z663,Z1790,(R (R Z2883 u24 24) u55 55),Z3951⟩,⟨Z970,Z2015,(R (R (R Z3201 u30 30) u46 46) u61 61),Z4055⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R u110 Z2309 110),Z3641⟩,⟨Z471,(R (R Z1495 u95 95) u125 125),Z2678,Z3868⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨Z1025,Z2060,Z3317,Z4103⟩⟩,⟨⟨(R u65 Z238 65),Z1349,(R u110 Z2380 110),Z3733⟩,⟨(R u79 Z551 79),(R u63 Z1566 63),Z2732,Z3901⟩,⟨(R u18 Z890 18),(R Z1900 u97 97),Z3003,Z4015⟩,⟨Z1069,(R u110 (R u98 Z2148 98) 110),Z3434,Z4121⟩⟩,⟨⟨(R u79 Z335 79),Z1394,(R Z2538 u97 97),Z3791⟩,⟨Z616,(R u98 Z1736 98),Z2769,Z3928⟩,⟨Z926,Z1976,Z3071,Z4034⟩,⟨Z1126,(R Z2195 u59 59),Z3524,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4152,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,(R u123 Z2216 123),Z3540⟩,⟨(R u79 Z344 79),Z1404,(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z626,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,Z3935⟩,⟨Z938,(R Z1984 u55 55),(R Z3093 u59 59),Z4042⟩⟩,⟨⟨(R u65 Z126 65),Z1239,(R u112 Z2268 112),Z3613⟩,⟨(R u65 Z434 65),Z1447,(R Z2643 u119 119),Z3841⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z1798 u97 97),(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨(R Z995 u24 24),(R u112 Z2039 112),(R (R Z3225 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R u112 (R u110 Z2358 110) 112),Z3682⟩,⟨Z512,Z1533,Z2692,Z3877⟩,⟨(R u112 Z816 112),Z1866,(R Z2963 u125 125),Z4004⟩,⟨Z1038,Z2083,Z3325,Z4109⟩⟩,⟨⟨(R Z295 u66 66),(R Z1367 u59 59),(R u112 (R u110 Z2472 110) 112),Z3741⟩,⟨Z565,(R u32 (R (R Z1629 u16 16) u30 30) 32),(R (R Z2748 u119 119) u125 125),Z3911⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),(R u127 (R u123 Z3045 123) 127),Z4022⟩,⟨Z1075,Z2170,Z3456,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1179 u95 95) u119 119),Z2231,Z3559⟩,⟨Z360,Z1414,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u79 Z646 79),Z1768,Z2799,Z3939⟩,⟨Z960,Z1997,(R u123 Z3105 123),Z4046⟩⟩,⟨⟨(R u65 Z130 65),Z1251,Z2294,Z3617⟩,⟨(R u65 Z447 65),(R (R Z1471 u30 30) u61 61),Z2655,Z3859⟩,⟨(R u79 Z751 79),(R u98 Z1827 98),Z2912,Z3983⟩,⟨(R u82 Z1007 82),(R u112 Z2045 112),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4081⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1329 82),(R u112 (R u110 Z2367 110) 112),Z3688⟩,⟨Z528,(R Z1547 u96 96),Z2697,Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,Z2969,Z4008⟩,⟨Z1052,(R Z2111 u97 97),Z3333,Z4113⟩⟩,⟨⟨Z306,Z1375,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3765⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1663 1) 34),Z2755,Z3916⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R u127 (R u123 Z3055 123) 127),Z4027⟩,⟨(R (R Z1100 u24 24) u30 30),Z2175,Z3491,Z4131⟩⟩⟩,⟨⟨⟨⟨Z88,Z4160,Z88,Z88⟩,Z1215,(R u112 Z2250 112),Z3577⟩,⟨Z386,Z1429,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u79 Z658 79),Z1779,Z2859,Z3945⟩,⟨Z966,(R (R Z2009 u111 111) u119 119),(R (R Z3198 u46 46) u61 61),Z4051⟩⟩,⟨⟨Z158,Z1267,(R (R Z2301 u46 46) u61 61),Z3632⟩,⟨Z455,Z1481,Z2665,Z3863⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z3991⟩,⟨(R u82 Z1011 82),(R u112 Z2054 112),(R u63 Z3269 63),Z4095⟩⟩,⟨⟨(R u65 Z232 65),Z1337,(R u112 (R u110 Z2371 110) 112),Z3721⟩,⟨(R u79 Z544 79),(R u63 (R u32 Z1557 32) 63),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,Z2978,Z4012⟩,⟨Z1063,Z2117,Z3341,Z4118⟩⟩,⟨⟨(R u79 Z328 79),(R u123 Z1383 123),Z2512,Z3786⟩,⟨Z613,(R u34 Z1719 34),Z2763,Z3923⟩,⟨Z917,Z1958,(R u127 (R u123 Z3062 123) 127),Z4031⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3505,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1233 u96 96),(R u112 Z2261 112),Z3591⟩,⟨Z403,(R Z1441 u96 96),(R u123 Z2628 123),Z3835⟩,⟨Z664,Z1791,(R (R Z2884 u24 24) u55 55),Z3955⟩,⟨(R u18 Z972 18),Z2017,(R u110 Z3220 110),Z4058⟩⟩,⟨⟨(R Z191 u66 66),Z1280,(R u110 Z2311 110),Z3644⟩,⟨Z472,(R (R Z1496 u95 95) u125 125),Z2679,Z3873⟩,⟨(R u79 Z804 79),(R u98 Z1841 98),(R u123 Z2940 123),Z3996⟩,⟨Z1026,Z2064,Z3318,Z4104⟩⟩,⟨⟨(R u65 Z239 65),Z1358,(R u63 Z2394 63),Z3735⟩,⟨(R u79 Z555 79),(R u63 Z1568 63),Z2733,Z3902⟩,⟨(R u18 Z894 18),(R Z1901 u97 97),Z3004,Z4016⟩,⟨Z1070,(R u110 (R u98 Z2154 98) 110),Z3437,Z4122⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1395 32),(R Z2539 u97 97),Z3792⟩,⟨Z617,(R u98 Z1737 98),Z2773,Z3929⟩,⟨Z934,(R Z1979 u55 55),Z3085,Z4036⟩,⟨Z1129,(R Z2196 u59 59),Z3528,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,(R Z2218 u111 111),Z3543⟩,⟨Z345,(R u32 Z1411 32),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z627,Z1746,Z2788,Z3936⟩,⟨Z940,Z1985,(R Z3094 u59 59),Z4043⟩⟩,⟨⟨(R u65 Z127 65),Z1242,Z2273,Z3614⟩,⟨(R u65 Z437 65),Z1464,Z2647,Z3848⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z1799,(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R u82 Z997 82),Z2040,(R u63 Z3235 63),Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R u112 (R u110 Z2359 110) 112),Z3683⟩,⟨Z516,Z1534,Z2693,Z3879⟩,⟨(R u112 Z818 112),Z1867,Z2965,Z4005⟩,⟨Z1044,Z2097,Z3327,Z4110⟩⟩,⟨⟨Z300,Z1369,(R u112 (R u110 Z2474 110) 112),Z3752⟩,⟨Z567,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u82 Z906 82),(R Z1929 u46 46),(R u127 (R u123 Z3049 123) 127),Z4023⟩,⟨(R u18 Z1082 18),Z2171,Z3458,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4157,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1180 u95 95) u119 119),Z2233,Z3572⟩,⟨(R (R Z374 u16 16) u24 24),Z1423,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨(R u79 Z647 79),Z1769,Z2802,Z3942⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),(R u123 Z3107 123),Z4047⟩⟩,⟨⟨Z139,Z1254,(R (R Z2297 u46 46) u61 61),Z3618⟩,⟨(R u65 Z449 65),(R Z1473 u61 61),Z2656,Z3860⟩,⟨(R u79 Z752 79),(R u98 Z1828 98),Z2920,Z3984⟩,⟨(R u82 Z1008 82),(R u112 Z2046 112),(R u63 Z3265 63),Z4083⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),(R u112 (R u110 Z2368 110) 112),Z3716⟩,⟨Z532,(R Z1549 u96 96),Z2700,Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,Z2971,Z4009⟩,⟨Z1053,(R Z2112 u97 97),Z3335,Z4114⟩⟩,⟨⟨Z307,(R u123 Z1376 123),Z2488,Z3773⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1666 1) 34),Z2757,Z3917⟩,⟨(R u82 Z912 82),(R u110 (R u98 Z1942 98) 110),(R u127 (R u123 Z3056 123) 127),Z4028⟩,⟨(R u82 Z1103 82),Z2177,Z3495,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,(R u112 Z2254 112),Z3578⟩,⟨Z387,Z1430,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u79 Z659 79),Z1781,(R Z2880 u55 55),Z3949⟩,⟨Z967,(R (R Z2010 u111 111) u119 119),(R (R Z3199 u30 30) u61 61),Z4053⟩⟩,⟨⟨Z159,Z1271,(R Z2302 u61 61),Z3633⟩,⟨Z459,Z1490,Z2670,Z3864⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨Z1021,(R u112 Z2055 112),(R u63 (R u32 Z3271 32) 63),Z4099⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u110 Z2374 110),Z3722⟩,⟨(R u79 Z545 79),(R u63 (R u32 Z1560 32) 63),(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,Z2990,Z4013⟩,⟨Z1064,(R u34 Z2131 34),Z3395,Z4119⟩⟩,⟨⟨(R u79 Z331 79),(R u123 Z1387 123),Z2513,Z3787⟩,⟨Z614,(R u34 (R Z1729 u2 2) 34),Z2767,Z3924⟩,⟨Z922,Z1960,(R u127 (R u123 Z3063 123) 127),Z4032⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),Z3510,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1234 u96 96),(R u112 Z2262 112),Z3593⟩,⟨Z406,(R Z1443 u96 96),(R u123 Z2629 123),Z3837⟩,⟨Z669,(R Z1794 u97 97),Z2898,Z3956⟩,⟨(R u18 Z974 18),Z2021,Z3221,Z4059⟩⟩,⟨⟨(R Z193 u66 66),Z1285,(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z489,(R (R Z1497 u95 95) u125 125),Z2683,Z3874⟩,⟨(R u112 (R u79 Z807 79) 112),Z1850,(R u123 Z2952 123),Z3997⟩,⟨Z1027,Z2065,Z3319,Z4106⟩⟩,⟨⟨Z249,(R Z1363 u59 59),(R u63 Z2396 63),Z3737⟩,⟨(R u79 Z556 79),(R u63 Z1571 63),Z2736,Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u97 97),Z3015,Z4017⟩,⟨Z1071,(R u98 Z2157 98),Z3439,Z4123⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1399 32),Z2541,Z3800⟩,⟨Z618,(R u98 Z1739 98),Z2778,Z3930⟩,⟨Z935,(R Z1981 u55 55),Z3086,Z4038⟩,⟨(R (R Z1151 u24 24) u55 55),Z2205,Z3536,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
