import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12550824083) (lf 1630362445917274154) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 7084401006900703232156) (lf 3162371) (lf 7674638256168252850312)) (node (lf 1288047087694594062) (lf 1504246261309063238) (lf 3359083) (lf 1288047087694594062)) (node (lf 129205167038635) (lf 1558295504352788506) (lf 131953073193006) (lf 129205167038635))) (node (node (lf 7305658333200028598407) (lf 12013854871) (lf 1135039063399416012) (lf 7305658333200028598407)) (node (lf 1237015) (lf 1679561) (lf 3473695) (lf 1237015)) (node (lf 35736342732817) (lf 114912858316945) (lf 3416479) (lf 35736342732817)) (node (lf 12684992653) (lf 123709890977949) (lf 128656685744206) (lf 12684992653))) (node (node (lf 1155085) (lf 1414163272303001642) (lf 1085497268139327664) (lf 1155085)) (node (lf 87421711769739) (lf 14564335817) (lf 3359035) (lf 87421711769739)) (node (lf 1008911880453079184) (lf 14698569875) (lf 138548129792016) (lf 1008911880453079184)) (node (lf 35737416622121) (lf 9298154428528259072156) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 113809185431691) (lf 68723839311925) (lf 16443580633) (lf 113809185431691)) (node (lf 8043618172539944263826) (lf 1053955576194228362) (lf 3490127) (lf 8043618172539944263826)) (node (lf 3825606697) (lf 14161600663) (lf 119857237147676) (lf 3825606697)) (node (lf 106114751766673) (lf 860259) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 9799024774) (lf 3825639445) (lf 15772442827) (lf 9799024774)) (node (lf 3422740499) (lf 1581121) (lf 3293443) (lf 3422740499)) (node (lf 88521357582479) (lf 14027448523) (lf 3375473) (lf 88521357582479)) (node (lf 1053937981860438154) (lf 120960977551514) (lf 123157785346106) (lf 1053937981860438154))) (node (node (lf 1006739467) (lf 11946737814) (lf 1974447) (lf 1006739467)) (node (lf 10671546503) (lf 1630279) (lf 3227941) (lf 10671546503)) (node (lf 106113677910173) (lf 123709085573265) (lf 3383707) (lf 106113677910173)) (node (lf 26941189349391) (lf 121510733389981) (lf 128657491050586) (lf 26941189349391))) (node (node (lf 112710479126669) (lf 102816351084699) (lf 16376414418) (lf 112710479126669)) (node (lf 120407060603027) (lf 15638012041) (lf 3522875) (lf 120407060603027)) (node (lf 1417385) (lf 7852433491) (lf 1523770) (lf 1417385)) (node (lf 62125695688721) (lf 1585320401323098144) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 96217938911371) (lf 106115557187757) (lf 16376463576) (lf 96217938911371)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 3359067) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 14094483606) (lf 138548935098396) (lf 15637749927)) (node (lf 132504104607913) (lf 581671) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 12685058227) (lf 68727060930667) (lf 11208302727)) (node (lf 14161191059) (lf 1441187618644951072) (lf 3514795) (lf 14161191059)) (node (lf 87421510402190) (lf 53331750412361) (lf 3506545) (lf 87421510402190)) (node (lf 4094009387) (lf 53332555816989) (lf 113262583201856) (lf 4094009387))) (node (node (lf 10403029131) (lf 12953526441) (lf 131957100495022) (lf 10403029131)) (node (lf 1269787) (lf 13893165191) (lf 3162411) (lf 1269787)) (node (lf 123708011454623) (lf 132506252353737) (lf 95667175669776) (lf 123708011454623)) (node (lf 1360112928808026126) (lf 123709890863261) (lf 131956428636256) (lf 1360112928808026126))) (node (node (lf 25840603766799) (lf 103366643761306) (lf 2007157) (lf 25840603766799)) (node (lf 102815008776339) (lf 12175256455500821782538) (lf 3506497) (lf 102815008776339)) (node (lf 1368103) (lf 14564368595) (lf 1835104) (lf 1368103)) (node (lf 62125695639569) (lf 123709890961569) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 113810124955783) (lf 103916399599773) (lf 1711436585663037532) (lf 113810124955783)) (node (lf 121508719730843) (lf 15906480331) (lf 3539291) (lf 121508719730843)) (node (lf 15637749897) (lf 15101272265) (lf 119857371365406) (lf 15637749897)) (node (lf 32439150206995) (lf 16175145161) (lf 32439150206995) (lf 32439150206995)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 139104127639757) (lf 13355835527)) (node (lf 12013756563) (lf 106115490054304) (lf 3375389) (lf 12013756563)) (node (lf 53328528793629) (lf 62128917192781) (lf 3252619) (lf 53328528793629)) (node (lf 12684992683) (lf 68725987057693) (lf 131954281152576) (lf 12684992683))) (node (node (lf 11476885643) (lf 12953526441) (lf 1657386792527724592) (lf 11476885643)) (node (lf 50029859659795) (lf 14027399367) (lf 3457327) (lf 50029859659795)) (node (lf 123708011454609) (lf 1728595) (lf 119856431841296) (lf 123708011454609)) (node (lf 11745452199) (lf 9298167940976811344076) (lf 138554572243056) (lf 11745452199))) (node (node (lf 25840603750407) (lf 68723839311931) (lf 2007221) (lf 25840603750407)) (node (lf 120409073868947) (lf 120410282221707) (lf 3342661) (lf 120409073868947)) (node (lf 11342766215) (lf 16443449557) (lf 86871887822876) (lf 11342766215)) (node (lf 106114751783081) (lf 123709823778976) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1187857) (lf 139101174472885) (lf 139104597410012) (lf 1187857)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 3473761) (lf 8117414157133615939732)) (node (lf 10994736874783114616842) (lf 15101272265) (lf 138549069316126) (lf 10994736874783114616842)) (node (lf 12550840499) (lf 1925227) (lf 12550840499) (lf 12550840499))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 1630361895557480490) (lf 1138823)) (node (lf 7674638256168252833928) (lf 9298023808194401697964) (lf 3187075) (lf 7674638256168252833928)) (node (lf 1288047087694561294) (lf 1504246261309063182) (lf 3506539) (lf 1288047087694561294)) (node (lf 129204227498123) (lf 121510733439131) (lf 105565599039546) (lf 129204227498123))) (node (node (lf 109962438189190) (lf 12349489318) (lf 1080994218401956012) (lf 109962438189190)) (node (lf 10671546515) (lf 1745097) (lf 3490079) (lf 10671546515)) (node (lf 53330676293661) (lf 123709085573321) (lf 3473789) (lf 53330676293661)) (node (lf 15906349229) (lf 139103053766869) (lf 131955220676686) (lf 15906349229))) (node (node (lf 86321394720907) (lf 1414163272303001626) (lf 16443531475) (lf 86321394720907)) (node (lf 102815008792731) (lf 15638077641) (lf 3391803) (lf 102815008792731)) (node (lf 1008911880453062800) (lf 1728659) (lf 1277980) (lf 1008911880453062800)) (node (lf 62125695688745) (lf 9298167940976408625308) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 87420906365063) (lf 68723839311917) (lf 16443580601) (lf 87420906365063)) (node (lf 8043618172539944263818) (lf 1053962173398212746) (lf 3539279) (lf 8043618172539944263818)) (node (lf 11879653543) (lf 14497235142) (lf 123155772080156) (lf 11879653543)) (node (lf 132504104607917) (lf 860231) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1543626759) (lf 7852204085) (lf 15772442795) (lf 1543626759)) (node (lf 5570224147) (lf 1441187618913452080) (lf 3350935) (lf 5570224147)) (node (lf 87971601793174) (lf 936862535504150670) (lf 3408241) (lf 87971601793174)) (node (lf 1053944578930204810) (lf 120410617757850) (lf 128655343566906) (lf 1053944578930204810))) (node (node (lf 1812062219) (lf 1515577) (lf 1925327) (lf 1812062219)) (node (lf 10671546503) (lf 5302181895) (lf 3260709) (lf 10671546503)) (node (lf 123705863954589) (lf 132506252353741) (lf 1179664) (lf 123705863954589)) (node (lf 1360113478899417126) (lf 139103322218709) (lf 131956025983066) (lf 1360113478899417126))) (node (node (lf 112711552868493) (lf 846779546229620890) (lf 16376414386) (lf 112711552868493)) (node (lf 102814874558603) (lf 1663051) (lf 3375425) (lf 102814874558603)) (node (lf 1482921) (lf 7852466261) (lf 1572928) (lf 1482921)) (node (lf 62126769446957) (lf 1585320401323032608) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 113810124955787) (lf 106115557187741) (lf 16376463544) (lf 113810124955787)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 3391835) (lf 85837127663781805736280076)) (node (lf 15637815465) (lf 1777753) (lf 102265185058846) (lf 15637815465)) (node (lf 132503030800529) (lf 1908841) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 16443154611) (lf 68726792478797) (lf 13355786375)) (node (lf 10403111059) (lf 106115557105825) (lf 3547567) (lf 10403111059)) (node (lf 1318945) (lf 62128917192783) (lf 3539313) (lf 1318945)) (node (lf 3288702989) (lf 68725718605853) (lf 119859653066816) (lf 3288702989))) (node (node (lf 13624254603) (lf 1581241) (lf 1974385) (lf 13624254603)) (node (lf 32437673631771) (lf 113263121064070) (lf 3244331) (lf 32437673631771)) (node (lf 106113677893777) (lf 123709085524113) (lf 102264245534736) (lf 106113677893777)) (node (lf 97318524510375) (lf 139103322218653) (lf 138553498501216) (lf 97318524510375))) (node (node (lf 43432789811215) (lf 102816283967642) (lf 204517015191604) (lf 43432789811215)) (node (lf 102815008776331) (lf 12175328513094859710474) (lf 3522881) (lf 102815008776331)) (node (lf 3154452519) (lf 14832804051) (lf 1917034) (lf 3154452519)) (node (lf 62126769446929) (lf 123709622460577) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 6420178585566483398790) (lf 139100906021037) (lf 1711436585663037500) (lf 6420178585566483398790)) (node (lf 103914654638221) (lf 14832771277) (lf 3318163) (lf 103914654638221)) (node (lf 1400875) (lf 1843417) (lf 123155906297886) (lf 1400875)) (node (lf 168228769128466) (lf 16175145129) (lf 168228769128466) (lf 168228769128466)))) (node (node (node (lf 11208417415) (lf 12416606375) (lf 139104396091597) (lf 11208417415)) (node (lf 14161240211) (lf 106115489988768) (lf 3490077) (lf 14161240211)) (node (lf 35736342749201) (lf 62128917192777) (lf 3187075) (lf 35736342749201)) (node (lf 15906218155) (lf 123709890978005) (lf 138551351017536) (lf 15906218155))) (node (node (lf 13624369291) (lf 1531963) (lf 1657386792259289136) (lf 13624369291)) (node (lf 50029859659787) (lf 14564270279) (lf 3506479) (lf 50029859659787)) (node (lf 864779649745649808) (lf 185823102918674) (lf 123154966773776) (lf 864779649745649808)) (node (lf 792729753094504590) (lf 8265136760400524181660) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 43433863667727) (lf 68723570860085) (lf 16980549845) (lf 43433863667727)) (node (lf 120409073868939) (lf 120410416439435) (lf 3162443) (lf 120409073868939)) (node (lf 11745419399) (lf 16443482325) (lf 102265050841116) (lf 11745419399)) (node (lf 97318524493969) (lf 123709555343520) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 82209907429036952849072140) (lf 106115557073053) (lf 139104597409980) (lf 82209907429036952849072140)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 3490145) (lf 8117414155484147122316)) (node (lf 10994736881380184383498) (lf 1558296054712647754) (lf 105564793733166) (lf 10994736881380184383498)) (node (lf 12550824083) (lf 59930564976683) (lf 12550824083) (lf 12550824083))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 15906726115) (lf 1204359)) (node (lf 1543675923) (lf 9298010295745849426076) (lf 3227907) (lf 1543675923)) (node (lf 1288046537603203086) (lf 1504246261309030414) (lf 3244397) (lf 1288046537603203086)) (node (lf 102816082649227) (lf 120960977617098) (lf 113262180548666) (lf 102816082649227))) (node (node (lf 109962438246537) (lf 12349489302) (lf 1974507) (lf 109962438246537)) (node (lf 10671546515) (lf 1745101) (lf 3522847) (lf 10671546515)) (node (lf 53330676293649) (lf 114912858284177) (lf 3506557) (lf 53330676293649)) (node (lf 8707709976289488486540) (lf 121510733455517) (lf 138552290541646) (lf 8707709976289488486540))) (node (node (lf 95117487743115) (lf 1414163272302936090) (lf 16443531443) (lf 95117487743115)) (node (lf 120407194837147) (lf 15638143177) (lf 3473723) (lf 120407194837147)) (node (lf 434221) (lf 14698569875) (lf 1294366) (lf 434221)) (node (lf 35737416622097) (lf 1843297) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 113809185431687) (lf 68723839311901) (lf 16443449529) (lf 113809185431687)) (node (lf 8043618171440365453450) (lf 1679437) (lf 3162451) (lf 8043618171440365453450)) (node (lf 12416524455) (lf 14497235094) (lf 128653330300956) (lf 12416524455)) (node (lf 132503030833297) (lf 860199) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 1062978719843958954) (lf 2617434119)) (node (lf 3422773267) (lf 1441187618913452064) (lf 3416479) (lf 3422773267)) (node (lf 87971601793166) (lf 1712209) (lf 3457393) (lf 87971601793166)) (node (lf 1053944579064422538) (lf 1810525) (lf 131953878499386) (lf 1053944579064422538))) (node (node (lf 2885902347) (lf 12953526453) (lf 1925295) (lf 2885902347)) (node (lf 1302679) (lf 13893181639) (lf 3309861) (lf 1302679)) (node (lf 106113677910161) (lf 123709085556881) (lf 85771570872336) (lf 106113677910161)) (node (lf 1360113478899417102) (lf 123709890928797) (lf 138553095848026) (lf 1360113478899417102))) (node (node (lf 918828891648401546) (lf 103366643826858) (lf 16376283314) (lf 918828891648401546)) (node (lf 120407060603019) (lf 58829979623499) (lf 3408193) (lf 120407060603019)) (node (lf 1482925) (lf 5973385237) (lf 1687630) (lf 1482925)) (node (lf 62125695672337) (lf 1585320401054597152) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 113811198697611) (lf 139101174472891) (lf 16376332472) (lf 113811198697611)) (node (lf 103914654638235) (lf 14027432139) (lf 3473755) (lf 103914654638235)) (node (lf 12416524425) (lf 15101272277) (lf 105563719991326) (lf 12416524425)) (node (lf 8855234388183685070992) (lf 7584161865) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 68726792478765) (lf 10134610055)) (node (lf 12013723795) (lf 869298094524989600) (lf 3383707) (lf 12013723795)) (node (lf 18144022470673) (lf 53331750412305) (lf 3309941) (lf 18144022470673)) (node (lf 7315267629) (lf 68725987057749) (lf 123158187999296) (lf 7315267629))) (node (node (lf 10403045515) (lf 1515689) (lf 1657386792527921232) (lf 10403045515)) (node (lf 50029859676187) (lf 5973352521) (lf 3359023) (lf 50029859676187)) (node (lf 123705863938193) (lf 132505178546321) (lf 105562780467216) (lf 123705863938193)) (node (lf 11879702695) (lf 139103053717661) (lf 131957099724906) (lf 11879702695))) (node (node (lf 43433863553039) (lf 1548349) (lf 2072821) (lf 43433863553039)) (node (lf 120407194820747) (lf 113813212455051) (lf 3178821) (lf 120407194820747)) (node (lf 3154436103) (lf 16443416787) (lf 1966192) (lf 3154436103)) (node (lf 106114751783085) (lf 123709823844560) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 7600842271574581174410) (lf 139100906021021) (lf 1711436585662906428) (lf 7600842271574581174410)) (node (lf 121508719763613) (lf 15906513101) (lf 3375457) (lf 121508719763613)) (node (lf 58827831877675) (lf 1777865) (lf 128653464518686) (lf 58827831877675)) (node (lf 12550840499) (lf 15638012073) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 13355901063) (lf 12416606359) (lf 139104396091565) (lf 13355901063)) (node (lf 14161436819) (lf 106115221553312) (lf 3359007) (lf 14161436819)) (node (lf 53328528793617) (lf 62128917192721) (lf 3375485) (lf 53328528793617)) (node (lf 12685025453) (lf 123709890977997) (lf 119860592590926) (lf 12685025453))) (node (node (lf 13624500363) (lf 33539064422427) (lf 16175145169) (lf 13624500363)) (node (lf 50031738740763) (lf 15638012103) (lf 3522863) (lf 50031738740763)) (node (lf 1008894837821505680) (lf 1745107) (lf 128652524994576) (lf 1008894837821505680)) (node (lf 1450033) (lf 9298167940976811344028) (lf 1450033) (lf 1450033))) (node (node (lf 87420906365067) (lf 68723570860077) (lf 16980549845) (lf 87420906365067)) (node (lf 6862900449933387776138) (lf 129206509461643) (lf 3359055) (lf 6862900449933387776138)) (node (lf 95668787273862) (lf 14564352199) (lf 105563585773596) (lf 95668787273862)) (node (lf 106114751783057) (lf 1859683) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674638247921714299016) (lf 139101174472877) (lf 139104597278908) (lf 7674638247921714299016)) (node (lf 1302559) (lf 8707854109071898132620) (lf 3514795) (lf 1302559)) (node (lf 102816082665643) (lf 1558296054712647706) (lf 113261375242286) (lf 102816082665643)) (node (lf 1532083) (lf 1630362445917470794) (lf 1532083) (lf 1532083))))) (node (node (node (node (lf 1204363) (lf 4094107701) (lf 15906726059) (lf 1204363)) (node (lf 1812127763) (lf 9298023808193998979228) (lf 3285391) (lf 1812127763)) (node (lf 88521357615255) (lf 1504245711217672206) (lf 3309933) (lf 88521357615255)) (node (lf 129205167022219) (lf 120960977617050) (lf 119859250413626) (lf 129205167022219))) (node (node (lf 1138699) (lf 12349390998) (lf 1974479) (lf 1138699)) (node (lf 1237139) (lf 14228750536) (lf 3178789) (lf 1237139)) (node (lf 88521357631633) (lf 132506252353743) (lf 3539325) (lf 88521357631633)) (node (lf 1433647) (lf 139103053766861) (lf 123159932829786) (lf 1433647))) (node (node (lf 95118293049483) (lf 1414162721943142426) (lf 16443400371) (lf 95118293049483)) (node (lf 102814874558611) (lf 14564270217) (lf 3506491) (lf 102814874558611)) (node (lf 160532187676712) (lf 5973385299) (lf 1425454) (lf 160532187676712)) (node (lf 62126769446959) (lf 1585320401323098192) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 96217938927759) (lf 106115557187765) (lf 15638143161) (lf 96217938927759)) (node (lf 8043618172539877081226) (lf 7315529805) (lf 3277139) (lf 8043618172539877081226)) (node (lf 11342766217) (lf 14497136790) (lf 131951865233436) (lf 11342766217)) (node (lf 106114751733905) (lf 811079) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 1941613) (lf 9597689991)) (node (lf 5570453523) (lf 1441187618913386528) (lf 3482023) (lf 5570453523)) (node (lf 87971601760398) (lf 53331750412365) (lf 3482023) (lf 87971601760398)) (node (lf 3288703019) (lf 68725987057755) (lf 138550948364346) (lf 3288703019))) (node (node (lf 5033517067) (lf 1515701) (lf 1695919) (lf 5033517067)) (node (lf 1237127) (lf 13490512007) (lf 3326245) (lf 1237127)) (node (lf 123705863954577) (lf 132505178579089) (lf 86871082516496) (lf 123705863954577)) (node (lf 1360113478899384334) (lf 139103322218701) (lf 128657893703776) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 103366643826842) (lf 15168323762) (lf 1171471)) (node (lf 120409073885339) (lf 58829979639883) (lf 3473729) (lf 120409073885339)) (node (lf 12081004712) (lf 7852433429) (lf 1785946) (lf 12081004712)) (node (lf 62126769446953) (lf 12986944727638820388896) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 96217938911367) (lf 103916399665309) (lf 15571026104) (lf 96217938911367)) (node (lf 121506840682651) (lf 14832738507) (lf 3490139) (lf 121506840682651)) (node (lf 15637881001) (lf 1777877) (lf 113260301500446) (lf 15637881001)) (node (lf 1466419) (lf 7584161833) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 13429734148749316948012) (lf 11208351879)) (node (lf 14161207443) (lf 106115490054320) (lf 3457297) (lf 14161207443)) (node (lf 35736342749213) (lf 62127843434513) (lf 3342709) (lf 35736342749213)) (node (lf 11879686315) (lf 68725987057741) (lf 128655746220096) (lf 11879686315))) (node (node (lf 11476787339) (lf 12953526453) (lf 1657386792527921200) (lf 11476787339)) (node (lf 50031738724379) (lf 7047159881) (lf 3408175) (lf 50031738724379)) (node (lf 123708011454621) (lf 132506252353681) (lf 113259361976336) (lf 123708011454621)) (node (lf 96218744414351) (lf 139103053652125) (lf 138554169589866) (lf 96218744414351))) (node (node (lf 25840603750411) (lf 35738222026781) (lf 2007253) (lf 25840603750411)) (node (lf 120409073901723) (lf 129207314784459) (lf 3293509) (lf 120409073901723)) (node (lf 11745435815) (lf 14832836821) (lf 2064508) (lf 11745435815)) (node (lf 97318524526737) (lf 123709823844512) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 7600842271574581174406) (lf 106115557138589) (lf 1711436585126035516) (lf 7600842271574581174406)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 3408225) (lf 8117288054694580748428)) (node (lf 58827831894059) (lf 15101272277) (lf 131951999451166) (lf 58827831894059)) (node (lf 1482931) (lf 131957033337000) (lf 1482931) (lf 1482931)))) (node (node (node (lf 13356032135) (lf 12416508055) (lf 132507057627309) (lf 13356032135)) (node (lf 116560313360530) (lf 178126521466952) (lf 3408159) (lf 116560313360530)) (node (lf 53330676293663) (lf 123709085573325) (lf 3391869) (lf 53330676293663)) (node (lf 15906250925) (lf 139103322218715) (lf 123159127523406) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 11584825526706189451290) (lf 16175145137) (lf 7453250302387237781643)) (node (lf 87421711769747) (lf 13490512009) (lf 3162419) (lf 87421711769747)) (node (lf 1008911880453079196) (lf 1794259) (lf 131951059927056) (lf 1008911880453079196)) (node (lf 35737416622125) (lf 9298167940976811278492) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 96216999387275) (lf 68723570860061) (lf 16980549813) (lf 96216999387275)) (node (lf 8043492070650799079562) (lf 129207314768011) (lf 3457359) (lf 8043492070650799079562)) (node (lf 3825541159) (lf 14564352151) (lf 113260167282716) (lf 3825541159)) (node (lf 132504104607919) (lf 1917155) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 7674638256168252850316) (lf 139101174472861) (lf 139104060407996) (lf 7674638256168252850316)) (node (lf 1288047087694594070) (lf 1695823) (lf 3539297) (lf 1288047087694594070)) (node (lf 96218878664843) (lf 1558296054712582170) (lf 123156980039726) (lf 96218878664843)) (node (lf 1466515) (lf 1630362445917470762) (lf 1466515) (lf 1466515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ee29d81c90afd 0x16f60e481d30af5 0x16f429881c70a69 0x16f616082a68a63) (w 0x132c24ec5290939 0x170629484ca8b7f 0x3fa2e1c5bf051d 0x61c00445c5817a)) (q (w 0x134e24984d28b8f 0x128c148849109a1 0x172e05e85888b93 0x13d22e6c5290969) (w 0x174608185cf893a 0x14ba260c5290981 0x12d22e9c577063a 0x8ac11244b58b82))) (q (q (w 0x175e19f83848bab 0x14222ecc2ed0b79 0xc9415345db8a52 0x124c25243218642) (w 0x12962e68508864b 0x159a2eec1c70521 0x12822efc5ab0722 0x159a2f0c4b90a1e)) (q (w 0x28411245e384ae 0x179e05e81008bcb 0x5dc0d645e9823e 0x80610080088bd7) (w 0x7cc253851b097d 0x2b408841f3828e 0x17b60088022897f 0x17be15c82c106cd)))) (q (q (q (w 0x9042f8c4c10995 0x17ce08f8259051a 0x121e24384ab028d 0x40a255c4550899) (w 0x222fac28f0b7e 0x148427b45f7830a 0x13f427d45f98a3e 0xf2c2fec4d10bf7)) (q (w 0x137e28784de8bff 0xf6a300c1e90539 0x13f427046038662 0x6bc18284e18976) (w 0x181e13c814e8c0b 0x1332304c5cf0795 0x22305c51f0a42 0x13a2306c0c70196))) (q (q (w 0x184627a860f8a52 0x130a309c491098d 0x185e24f86158a42 0x1472309c61309dd) (w 0x30400446198c1e 0xebc1d582a68c37 0xebe19f83628757 0x6bc25cc48f0971)) (q (w 0x1c070461d899e 0x10bc2bd40e181c6 0xc7c15340e38b22 0x15ee0f78242863f) (w 0x187e21d84930a25 0xa6a310c4930979 0xe9c153462383aa 0x147e290851e8c4b))))) (q (q (q (q (w 0x53a248c4910945 0x7540a744a382d2 0x18a626a829e8c4f 0x122e0a3848b095d) (w 0x82614f820909b2 0x11b2257c0690219 0x76431344d988aa 0xa5c0cb824c8c4f)) (q (w 0x1164251419784d2 0x94a251c46d08de 0x173427a462b806e 0x17f4147462d835e) (w 0x34c06880088c5f 0x18ce03481108c63 0x1154225463581a6 0x187630e828e8c6f))) (q (q (w 0x13d431cc52909b9 0x18f629084ea8c77 0x128231fc45508d1 0x190e182864189be) (w 0xfa322c1e30535 0xb6c1c2464781c2 0x96412b85688c93 0x17262e481028c97)) (q (w 0x19360d785e10205 0x193e13381f50499 0x169a328c48f0a19 0x194e2b185b30726) (w 0x912294c5290a01 0x140232ac25f02ee 0xbbc17045018b82 0xa322e0c3870716)))) (q (q (q (w 0x2232bc4750c16 0x90a32cc0ab014a 0x62232dc28d0be2 0x197612782530332) (w 0x129c32fc51b0901 0x6c2330c1470002 0x12d4147466382ee 0x12040004665835a)) (q (w 0x147c28544818906 0x17c62f882448907 0x7a4333c285052d 0x19ae04980088cd3) (w 0x1472249c4930991 0x1c408744c98982 0x13762ed84dc8cdb 0x123e286848f099d))) (q (q (w 0x22286c16302b9 0xe8c31245db80de 0x14ea312c3850747 0x130c122466f80a2) (w 0x6b2246c48d04aa 0x146c27244a5894a 0x146c26d44c389aa 0xa7c16884d509b7)) (q (w 0xc9e19383d485a3 0x13962c081c50a7d 0x13922c0c1a7038e 0x104423b44e58a62) (w 0x19ce15d82b28ce3 0x2233ac36906ca 0xab41b346778136 0xcfc1c5467986e2)))))) (q (q (q (q (q (w 0x19f620884388cf7 0x157233fc39d054d 0x7c1b4468184be 0xd5c15346838036) (w 0xdb41b882a68d0b 0x1a1e0ce828086e3 0x160a344c2b106d1 0xd4c153468b82ee)) (q (w 0xe6e1cd867e8d1b 0x19fe1f5845108d1 0x11a4236816f07ed 0x1a460b5846e8d1f) (w 0x12f218fc323063d 0x5940ae43238c3e 0x187e11484bd844a 0x125624a851d08ed))) (q (q (w 0xa7c000865f09a9 0x197e21683de89ab 0x19dc1b246938896 0xcc619882a68cef) (w 0x8a234ac05d0219 0xbcc1eb469783fa 0xccc153469987b6 0x1a6e0fe82528667)) (q (w 0x52c116815d0445 0xa740ce82988d3b 0x1a8621283de8d3f 0x109c29b81c50af9) (w 0x4bc086457d89ca 0x18bc1e446a380ba 0xef415283be8c5f 0xef618e83cc854b)))) (q (q (q (w 0x53a1dfc4fd0a21 0xcfc1b246a582ca 0x1aa61ad84488d4f 0x5be234816f08d9) (w 0x1aae1b482bb06c9 0x1ab617982f900f9 0x1abe05380af0011 0x1ac607f85cf0791)) (q (w 0x1ace1c582ef070d 0x127a35ac1fd089d 0xdcc1b245218a42 0xe1401d82e08d6f) (w 0x68c0a742e1870e 0x1aee132828c8d73 0x12561bd849509d1 0xc4c181863b078d))) (q (q (w 0x1af620883fc89d3 0x5b400982bf0045 0x13ae29084ea8d7f 0x148605e837f0b8a) (w 0xdfa195c32b0661 0xf32198c2cf016a 0x2cc07f46c18b9e 0x1fc00780228d87)) (q (w 0xe3c1bf400f8106 0xdf430883c880ff 0xefe1df84fa8d8b 0x10d227dc1fd0895) (w 0x53a363c3ed0636 0x1b0407f46c98472 0x1b2e18984348d83 0xf22366c1870d35))))) (q (q (q (q (w 0x182c23b46cf89ee 0xd8c00e83648da3 0x1b4c15983628da7 0x1b5e1b9868e8dab) (w 0x57236cc37307a9 0x1b6e11182250036 0xbd617b82f507a9 0x89236ec235029d)) (q (w 0x7dc22546df812e 0x115423c46e188b2 0x1b9623282248dc7 0xe12373c0bd048d) (w 0xfda374c2d7073a 0x114423a46eb82d2 0x11640fb844c8ddb 0x1bc605e837e8ddf))) (q (q (w 0xe1226bc4d7053d 0x4c434c42d785ae 0x145628a84528de7 0xf2a37ac3730da9) (w 0xa7a31dc3030c76 0x13f4277429f8986 0xdb61b686d48987 0x53a277c1e3029d)) (q (w 0x220f5c1eb03ca 0xd408746f7812a 0x14c08046f98216 0x1bf615483048df7) (w 0x190e02986430201 0x17b237fc23308d9 0xa2427245ed82ce 0x15f6144857c89cb)))) (q (q (q (w 0x2244c4890001 0x129c0a34001890a 0x129e2548146890b 0x125a0a3c4ad028d) (w 0x13f424d44978a1e 0x12a628d84b08937 0x129a000c5190001 0x13cc24444a78a32)) (q (w 0x12b627984d68913 0x572258c4c908e5 0x5c11440118022 0x13ce0ce814e89af) (w 0x187a27ec0390311 0x1002287c005012e 0x123c21c423d847a 0x146e0f4814e8a33))) (q (q (w 0x113a354c3530d51 0x4021aac44b06aa 0x2c408647018c82 0x1c0e0698008821b) (w 0x2dc23b861906fd 0xa6a382c25f0726 0xe4c198470784f6 0x1c2e1ee844e8e13)) (q (w 0xec4196813507b1 0x146628c828e8e1b 0x1132387c48308e5 0x1c4e0f787118672) (w 0x392380c7010605 0xc5c3804715800a 0xce4385471780a6 0x28c112470b83de))))))) (q (q (q (q (q (q (w 0x2a4004471983fe 0x17560f785d48e37 0xe1238ec1630445 0xe7436c833f05da) (w 0xe7628f847485db 0xdf238fc4d30519 0x182c23a47218c32 0x104416784948e47)) (q (w 0x1b2611b86c8892b 0xc1a390c72108e9 0x16fc146472589be 0x1ca605083668e4f) (w 0x1cae031805d0011 0x141a2f2c1ef0bc9 0x43a283c417095a 0x9dc0a7472d80c6))) (q (q (w 0xa640ce81ec8e5f 0x104421a41ed853a 0x1cce10a814e8e63 0xe1a39ac0b101fd) (w 0xce41b247378162 0x2d41c9837c8e73 0x27604e850e8e77 0xc3c14fc29f0675)) (q (w 0xb3c1bd430f8622 0x1cf62fd83c68a1f 0xed61da83b7054d 0x105a1dbc41108e1) (w 0xcf422444178a0a 0x7dc0a7450588b6 0x1d0604b80088e7f 0x3fa3a1c0cd0cf5)))) (q (q (q (w 0x32c12846098c12 0x1d1e19583d88e8b 0x88a352c2150d49 0x122c28b474983fa) (w 0xea41d282a68e97 0x129c2598178874b 0xabe15783668e9b 0x11e23a7c233052d)) (q (w 0x13c37e441b8836 0xa9a23cc11106ce 0x16f237ec37506de 0xa322dec35705e6) (w 0x3241c3475184b2 0x1d4e12c828e8193 0x1d5622f822f08d5 0x10d23abc1fb0451))) (q (q (w 0x13e432884710cfe 0x11b233fc4f70a3e 0x8d42374759845e 0x1d7612c862e8eb7) (w 0xdfa3afc1f5029d 0x1b9422547618c22 0x1d6622c87588dcb 0x11021d1c3a30dc5)) (q (w 0xe120f2c41f03ca 0x1b8a20fc2f705e2 0x17ec28143a7874e 0xcfc20f86fc8a07) (w 0x1d8e0fe824e883f 0xe9a398c3130e61 0xa5a1d3c6fd083e 0x7f436d441f84d2))))) (q (q (q (q (w 0x1d9e0b583f68ecb 0x1176151845d0d1d 0x1da603280610011 0xb4e31484db05a5) (w 0x93a26dc3f302b9 0x4f414e4629812a 0x181e13e86068ed7 0x122a3b6c2a30775)) (q (w 0x7ca245c1cb039e 0x36c004476f8406 0x4cc14c40d981b2 0x1dce11982988ee3) (w 0x1a12256c4ad0a29 0x1d2c229451585de 0x8341a584ac8e97 0xd0c0538364841b))) (q (q (w 0xcf422b84488eeb 0x11dc10684708eef 0x1de61a18364841b 0x1a323bdc21109e5) (w 0x7bc225468d85de 0x1dfe1df83cc8efb 0x10ea064c3450191 0xc741de8781877e)) (q (w 0x806100824e8f07 0x9123c2c0a30215 0xab41b147878c26 0x117c2354789867e) (w 0x78c0f486c9029e 0xf641bc83aa8f17 0x1074364437987b6 0x67e0cf847a883b)))) (q (q (q (w 0xdf23c6c267029d 0x6c3a0478f816e 0x1e4e15883668f23 0x8223aec38f0eb9) (w 0x5840c982e9069a 0x1d4a0c9c0eb01d2 0x11da104c38f0bfe 0x1b443a9434d84be)) (q (w 0x1b460c382528bff 0x11d2247c48f0cf9 0x1e56130828d0416 0x1e5e0df81c10909) (w 0x1e6612c85f10ea5 0x1e6e05c80bb0911 0x1e761d883ad054d 0x1e7e0df81c1028d))) (q (q (w 0xd661ac83510891 0x9dc3d0c27b029d 0x4940e282088f47 0x2f43b083c68f4b) (w 0x7ce04781f28ec3 0x18461e4861106f5 0x1c1a3d3c32907b1 0x9dc14c470783c2)) (q (w 0x7e422c844a8f53 0x43c00c836683f3 0x1eb6096829c8f57 0x3dc07c81a10099) (w 0x1ebe05b8654809b 0x923d8c0b50201 0x1324338402582da 0xc2a3d9c25f0caa)))))) (q (q (q (q (q (w 0xd9a032c2b100ca 0x6ba3c8c3630f22 0x5dc25243238646 0x17c414744a58cfa) (w 0xd061a086748be3 0x19823dac33f089d 0x123c3a947b78322 0x10ac2d7448f83a6)) (q (w 0x95c090828e8f73 0x1a241a883668243 0x54c33043518562 0xefc1e7415382aa) (w 0xbdc1dd41558cfa 0x1eca1e7c47d08f6 0x72429946618732 0x114438784368f77))) (q (q (w 0x1c3e237846d07d6 0xd9a25ac4b50355 0x19ca3dec2c5057a 0x19ce1b483650032) (w 0x4423dfc2f70819 0x2a437b47c18cb2 0x112a37bc2270446 0x58c33347c387be)) (q (w 0x5740a586678292 0x1f1611282230152 0x14ba3e3c45509f5 0x14da3e4c05500b6) (w 0x1f263e4856f00a2 0x15423e5c3170875 0x9942b147cd86e6 0x1f46215854c8f9f)))) (q (q (q (w 0x16142b780b30abd 0x15dc05985668fa7 0x3bc1e047d58b1a 0xc0a3ebc3d507b6) (w 0x16c2b647d98626 0x6640c547db8b22 0x137626e83028317 0x176a3eec2cf0cfa)) (q (w 0xc742d145db80d2 0xe442b447df862a 0xdd401247e1871e 0x1122010c3670042) (w 0x156a012c36508ca 0xc0a3f1c5890722 0xb3c18047e58c72 0x2fe05f87848603))) (q (q (w 0x53a3c2c3430ce9 0x9c40a747e783ae 0x2ac03781108fd3 0xaa439284ec8fd7) (w 0x56c11444ed86f6 0x2ac00c81108e4b 0x15841cc85ac8fdb 0x1a641e047e18fc2)) (q (w 0x115423d469987ae 0x1fc617b84228fdf 0xf02388c4510e21 0x194a3f9c2a10546) (w 0x8e414e46538fc2 0x1fd620885748fc3 0x1fc623d87f108f9 0x1baa196c32d0665))))) (q (q (q (q (w 0x11ac23687f7858a 0x1fee18983ca8ff3 0x372136c26d052d 0xcac1ea47fd8076) (w 0x2006167837e8fff 0x91219ac335054d 0x173426081ad0056 0x5dc1ff402b82ee)) (q (w 0x200e1c7857087ff 0x107a402c2df0011 0x8cc23748078466 0xb0c21483f69013) (w 0x203616785b69017 0x892109c2130445 0xaf436a480f888e 0x9f414b481186c6))) (q (q (w 0x18c425f481383aa 0xd8c15e846e8c63 0x205e1b883da902b 0x79240cc3130799) (w 0x2bc39241e5865e 0x20561ba88148e4b 0x1d603a800300ed 0x37203bc19b0845)) (q (w 0x6ea06ec003000a 0xc38a418b8316 0x8b413c82968337 0x169418a85408847) (w 0x1c1616787048e2b 0x1b7240dc015044d 0x1fe411346dd845e 0x207e19c844e903b)))) (q (q (q (w 0x20862b981390a5d 0x1ea2411c313062e 0x56c00447a98252 0xc5c2cf48258dee) (w 0xb3c1c048278a76 0x20ae06081429053 0x1cec416c61908e9 0xb261648022905f)) (q (w 0x201a063c0c70011 0x13f4127483183c6 0x13f6133814d0c9e 0x1d22419c3b106e1) (w 0x20de3b2883582c6 0xa5a20fc1d5083d 0x6ce133864f0366 0x193e11c81d9052d))) (q (q (w 0x1b4a41cc33f0891 0x33c1c4483b867e 0x1bb6376846c8713 0x120e33884830cf9) (w 0x94c12882710ebd 0x9bc0fa824a84a3 0x20fe0fe824c907b 0x892420c67f0ff5)) (q (w 0x210e0fe87490036 0x6c0ac875f0449 0xda415d8684908b 0x5c40d42bb86ca) (w 0xb0c160846e8d0b 0x206e065883c8583 0x14ba41ec6850011 0xd7c35a48478392)))))))) (q (q (q (q (q (q (q (w 0xdf438884749093 0xe401e867a8e23 0x213632f85469097 0x190c32883e30f95) (w 0xc5c2f380bd0942 0x2cc2b0484f80a6 0x214e08085e710a3 0x181c14b843f0f15)) (q (w 0x181e0598564887f 0x1854120824302ee 0x11aa3c5c853093e 0xb3c2d3485588aa) (w 0xfa418248578b3e 0x10fc1f9885490b3 0x214605e8850887f 0x148220ec41d087d))) (q (q (w 0x1b2421f4521859e 0x216e2148546887f 0x107421f827d0fdd 0x2dc05e8558883b) (w 0x1fbe05a855a887f 0x21760d685e10bcd 0x14aa13cc2790531 0x1384181485f80a2)) (q (w 0x1442ba44e1835a 0x2172430c1770a7a 0xaec1c3486380a2 0xeba15dc33f0d66) (w 0x204215ec2bd058a 0x113404a800905b6 0xa9c28a835b1076 0x1acc15d867b057a)))) (q (q (q (w 0xc1a432c33f070e 0x60441f486780b6 0x21a60e3828e8303 0x1cea435c2330445) (w 0x1442e4473b89d6 0x14c42cc486d838a 0x10441ff45318b02 0x9941c9882e87ff)) (q (w 0x21be0fe844c905f 0x62632f840b0311 0xdfa438c1e10535 0x14408048738f0e) (w 0x5dc4314875817a 0x122e245851690c7 0x75e0eb81db029d 0x76e105848b08a5))) (q (q (w 0xf32229c4510ef9 0xade18d8435056e 0xe5c1ca831305a1 0x19c433e82b7071e) (w 0x134428f86510bf6 0x104414784cd099e 0x7fc36f844e856f 0xe561c783ca85a3)) (q (w 0x105a1cbc0c10d29 0x44c32b4417894e 0x129e0e987ca8917 0x145e19c84510e41) (w 0x1a5628f863d0e21 0x1b7e22c823708d9 0x13521cac31d0729 0xd3c042800b056a))))) (q (q (q (q (w 0xf2c23a82e90052 0x3a408080ff0792 0x12442fd851d01d6 0x90c26384c10936) (w 0x2e12f80b30732 0xa605e838f0c11 0xf52042c4eb0661 0xe443c740eb863e)) (q (w 0x1d1c1bb83d685d3 0x135622a847c8663 0x1e8c0a782370531 0x1c861c784748e23) (w 0x205a3a3c1bd0359 0x1df61d683b1063e 0x1e8e1ec883307b5 0x15e02c80570911))) (q (q (w 0x1a52244c5e10359 0x21ca2f0c38f017a 0x15ec2f04817859e 0xb3c37845e1817a) (w 0xac15b840090ef 0x132c29481770822 0xae12c81c7051e 0x90215bc32f0669)) (q (w 0x814283832f82ee 0xb9c1a584ad028a 0x130428f847708ea 0x1d7426584cd056a) (w 0xe3c12c828f0412 0x904046876e828b 0x1794121408d848a 0x132c24e84c10b8a)))) (q (q (q (w 0x1d9a173c0bd051e 0xcd626c8855058a 0x215426a82c50769 0xb14236450789b2) (w 0x117e3aa845f07ee 0x85610882150445 0x7ca2f2c05b0bcd 0xf940d741f38406)) (q (w 0x8cc0ef86da8407 0x17462e883cc8eab 0xa1a3a2c1850e89 0x93e12782530332) (w 0x17d23b3c695093d 0x14fa2fac1c500a2 0x1f7e3ef85370626 0x1e6a358c0b50d61))) (q (q (w 0x16c081487980b2 0x1ac61c886b090f7 0x21f60e280550cc9 0x1b2e3fd83bf0d95) (w 0x1fa43fc1c70fb5 0xe3c29c4881859e 0x200c2bc48838a82 0x159c13285b89007)) (q (w 0x1fec2fe85dc910b 0x21604287b08bfb 0x1e92443c38d0795 0x16fc35d47a5862a) (w 0x222e37d853a9113 0xa440a8822b044d 0x6a4122488d835e 0x6a626884c7051e)))))) (q (q (q (q (q (w 0x1b6a447c651086d 0x1406f475f8ebe 0x177444248918006 0x140734885851a) (w 0x9540d240e78006 0x224e0e28862834b 0x159244ac0030565 0x10442d14897859e)) (q (w 0x48c2af48998b42 0x460b380109137 0x59e2db838f0b51 0xa0e14181a101ed) (w 0x157244ec45908d5 0x5dc373489f8232 0x228630c84708dcf 0x14f2451c0b30201))) (q (q (w 0x22962c5857510ea 0x16d2423c8470aed 0x1292453c58d02ee 0x167c29d882700aa) (w 0x161402d856a9153 0x1eee3dd858c9157 0x22b62d181c90a6d 0x14b2457c1190d85)) (q (w 0x1f540e485330166 0x229645285a89163 0x1512459c11f0a95 0x4642a148b5823e) (w 0x1f8245bc5450233 0xa7245cc1e70266 0x8c441a48bb8266 0x22f61898554906b)))) (q (q (q (w 0x151245fc3cb0a9a 0x1802460c52b023a 0x226423b46018462 0x1b840a748c38b4a) (w 0x78414a48c58d42 0x1f7c2e842958266 0x9fc3b845d18f92 0x231e13481808ee3)) (q (w 0x792464c0150d2d 0x1ddc36a82a708c2 0xa5c13d813d102a 0xcfc0a781e30d3e) (w 0xf1436d81f71072 0x19d20f2c42507be 0x1a7e1138369003e 0xe3407f85cf117d))) (q (q (w 0x173e1c583850162 0x40c07f805b0fa5 0x233619f83869197 0xa5c14280ed01ea) (w 0x5240a581e9053a 0x20142e740ed8462 0x1a7c05080af014e 0x8c611885cf867e)) (q (w 0x14418e81c90949 0xa5c0f3813c919f 0x5240a582850532 0x57400182e291a3) (w 0x10f4152822705fa 0x6840d1835f0dfa 0xa5c37f846b04f6 0x231436d81e3088e))))) (q (q (q (q (w 0xa520d0c4310466 0x111c235429584f6 0x89c34f816905c7 0x22ec46842fd844a) (w 0x2f42d648bb83ce 0x4cc38348c58b1e 0x1afc16383668e0f 0x2f429946bf8046)) (q (w 0x40c07f80510a72 0x1b34192873491a3 0x194c45f800909fe 0x8c414b80a704d6) (w 0xf142158765106e 0x8940508843084a 0x8c60fe88c70d92 0x1b262c781770b6d))) (q (q (w 0x1cd611988310ebd 0x1f920fac1f509f9 0x157a27ec4f5062a 0x177c189859d0d62) (w 0x22ac05e859c8bbf 0x1ac608180ff00b6 0xf342ef85cf0861 0x232c24e84f50792)) (q (w 0x2840d385d10ee2 0x67e0cf87f08b9f 0x115426c835f0891 0x173c21583df0ba3) (w 0x177e22a87f88b9f 0x88c36d8163052d 0x1dc63f185868ebf 0x22ec0a78277116d)))) (q (q (q (w 0xa740ce83c50a56 0x18b213bc1130532 0x18b602883bd0392 0x1f8e2ad80b50b0d) (w 0x6f424f848d052d 0x5dc08e886310ea 0x233c295448d817a 0x15242ab85550aa6)) (q (w 0x18b41f287828fcb 0x6ba08ec1c9023a 0x1424310863910b2 0x7243e5862d8a26) (w 0x20241f587d10f07 0x155418e811d06d6 0x4762958051084a 0x150c14a81330e21))) (q (q (w 0x22ec36d81ef0016 0xf142a4855704ee 0x69c08e800b80f2 0x109c0d381e4823b) (w 0x154c295848d0a9e 0x3b408e87e50a92 0x1f94295848d0a9e 0x2c08e85530a92)) (q (w 0x2e1198545034e 0x9fc28340ed883a 0x89a08ec2330016 0x11541b587f90b9e) (w 0x151408c800b09b2 0x2e11980ed023a 0x3b636185c50ac1 0x8941ef88490945))))))) (q (q (q (q (q (q (w 0x7f43a48231032e 0x47600581a70466 0x44c08c826b0ee5 0x9b208cc00b023a) (w 0x2c08c81a7106e 0x146a005c5450466 0x1ea414c829d04f6 0x5dc40b41198252)) (q (w 0x1a7c19f81a0823b 0x10941e28427015a 0x1f020d0c00b034e 0x574001868501ca) (w 0x2b434f8227067e 0x52433441e58e32 0x9ae00180e48463 0x1f140fb82310341))) (q (q (w 0x46600581a70232 0x89a0d0c6710b55 0x7b414e8163015a 0x69c08c800b0252) (w 0x2b417e81e48463 0x69c00582310856 0x9de0d3843084db 0x111c344866702b9)) (q (w 0x9dc05682270ff2 0x8c43e281f70232 0x466136800b034e 0x42c08780c11079) (w 0x9b605f80ad0463 0xe5c38c871b0461 0x7dc3e24231825a 0xa6414e81e1050a)))) (q (q (q (w 0x464118812d034e 0x2a439641198016 0x2fc1cb80088463 0x2b408742958462) (w 0x19121cbc72b05fb 0x8cc08c448d84f6 0x146e03581108233 0x14c20b8c1710591)) (q (w 0xfcc3aa42c9834e 0x173e08d85f48a63 0x211a2fac11b10d9 0x8b40d946459162) (w 0x199e208853c8367 0x53a334c78d0e9d 0x892133c267106a 0x46405681fd0466))) (q (q (w 0x79c3f041198016 0x8b611682788e33 0x107413cc5df044d 0x2c05681190466) (w 0x8b6116814e8233 0x1542396c4110b5d 0x72429e47558232 0x19b23c6c177114e)) (q (w 0x2dc2b4466d8152 0x14408a87b08f83 0x15e42a085ad0ad2 0x99e0ce82668f8b) (w 0x84410c853108d5 0xc5c25245318466 0x1ece05b87b2894b 0xf223f2c25f0a85))))) (q (q (q (q (w 0x75439747f1871e 0x1cbe14e829903b2 0x1ca2311c27b0c45 0x1d542a347298552) (w 0x90c389878e902f 0x1b52389c4c10c1e 0x75414b4831867a 0x1c1c0a741d584f6)) (q (w 0x12960e484a484f7 0x1a52383c6170485 0x2cc12148358726 0x1eca436c25f107b) (w 0x15d42ac85710726 0x16ba1c9c5770ad6 0x1ec23d9c5891152 0x161c2ad853300a2))) (q (q (w 0x1c7638e86da8f63 0x21c23d8c7b10ad5 0xb3c270427d84fa 0x22cc45a856c89c3) (w 0x1f4021813e90e3 0x3cc03e40438102 0x21fc0d840818102 0x12f434b40f38356)) (q (w 0x10bc2a644bd83fa 0x7ec053861e90ff 0x12d625a828e9153 0x15b23bfc77f0875) (w 0xd24169489f913e 0x1132169c37f06fa 0x47c2ac437f867a 0x15ba44fc89f0246)))) (q (q (q (w 0xaca458c591023e 0xf9430248b78bde 0x22ee3c1860587c6 0x113a45fc069097d) (w 0x113a463c1ff068a 0x113a467c1ff013a 0x14aa04cc0990136 0x9642f04125824a)) (q (w 0x175412148d38c2a 0x175626884c7051a 0xd9a46ac12b021d 0x35428d48d7803e) (w 0x236e0c2825291b3 0x202443587f30dd5 0x116c1bf48dd826e 0x116e22b86d686ff))) (q (q (w 0x237e0ff8343089d 0xe1245bc8b706cd 0x87c23742d985b2 0xd06053834091c3) (w 0xb82471c4930489 0x34c31542d985b2 0x1612170c63103fa 0x18ae2b7855f10da)) (q (w 0x23961b88789054d 0x1de2252c0550949 0x74c2414779814a 0x163c13286708907) (w 0x239e2ad858b0b1a 0x1bd2474c64b0a91 0xae41b148eb867a 0x23be132848291db)))))) (q (q (q (q (q (w 0x1b52048c091013d 0x96443948f186a6 0x1b2402a84e091e7 0x16dc2a085a50b5a) (w 0x169440085ac89c3 0x1f042d648f58b6e 0x6860d085a88f83 0x147c31e88f506fa)) (q (w 0x139c0b0848691eb 0xcec3a98795031e 0x63e14684750692 0x5600c801506cd) (w 0x12742d485e50b41 0xa3c3cc84cb02ee 0x15dc20887048033 0x15c42b785750ab2))) (q (q (w 0x90c047818e8677 0xdf2243c24511ea 0x1c1627584e7817a 0x5415948f78b8a) (w 0x23e605684bf06ce 0x167a460c8c10aa1 0x47c2cb48b19162 0x47c2c948fb8b5e)) (q (w 0x23fe438855091fb 0x14ec12c88270905 0x120e2ca85b10b5e 0x96437886190ce1) (w 0x169c2d788570ae6 0x1752480c5950b62 0x15c2481c0a10986 0x23ec2ba48fd91fa)))) (q (q (q (w 0xb3c21f8872920b 0x2dc12f8872920f 0x552485c2cf1213 0x5563ae85990626) (w 0x5841a484150e95 0x1e543a8872108ee 0x104411e434984b2 0x5541a485990ce2)) (q (w 0x134c40082cf06f6 0x13d4294860f09fe 0x5561e484f70a3e 0x6862c982590341) (w 0xc4c11ec73d0a49 0x15b20d0c5ab0342 0x1d4c2c9859710ee 0x13fc27a84d30c1e))) (q (q (w 0x22c0c743498792 0x17142738259048a 0x5542ba8597017a 0xc94249860f0a3e) (w 0x13fc27a84f709a6 0x8f4338418f8792 0x96408f85770626 0x15b41898760847b)) (q (w 0x2414167823d0b32 0x63e1e281a1031e 0x15da0d0c2370f51 0x1c2211ec5ab10ee) (w 0x162c2ad88e70c32 0x4ac30143c58b1e 0x23c41e047098f3a 0x14b2379c7f30de6))))) (q (q (q (q (w 0xb3c0bb890910fa 0x44c097855304b2 0x10a435485470d32 0x14e239ec38d0d42) (w 0x5dc089812f10fa 0x10a435485470d32 0xcdc29c475d8d42 0x1d742d4433787b6)) (q (w 0x216a39ec2590e7a 0x165c2ae890b02ee 0x1cf61c6873d0b26 0x15323aec1771215) (w 0x192c439473d8e7a 0x166c3e086c9059e 0xe3439e85b70b5a 0x8ec21485470a9a))) (q (q (w 0x1c24379473d8e12 0x241a384c4250e7a 0x7bc3b3473d82ee 0x16c08b878b0bca) (w 0x10fc39e85750aca 0xe342a6885b04b2 0x1cf442d47618e12 0x165c2ae825f0ecf)) (q (w 0xe34384854d0ec2 0x195430b88528ec3 0x216c3d4c85100b6 0x16a42c98561022e) (w 0x1c242a687610ae2 0x179432a85588ec3 0x13c41928493114a 0x4e436a833906fa)))) (q (q (q (w 0x10fc47586990226 0xe343f9854d0476 0x1c243b084290a8e 0x44c08a83368cab) (w 0x15c42d485610f52 0x153421485470caa 0x192c3b341158e12 0xa6a19bc38d0b6e)) (q (w 0x1f1412a81bd0272 0x151c39e805b0bd6 0xc9419b859b0852 0x1f0440084f10c42) (w 0x4542db85ad0af2 0x1094384838d0a9a 0x5dc2be8798822b 0x15bc2d08591017a))) (q (q (w 0xcde2a385a50b3a 0x21cc43e80bd0a5d 0x15f60bb82cf04b2 0x15b42f384eb0de1) (w 0x622bec2cf0afa 0x14f405e8259038a 0x1f242be85750b2e 0x5dc12c887c8033)) (q (w 0x16a42c985390afb 0x71442e40198032 0x15e42cd86c90a82 0x1f2419b80190b5a) (w 0x151c0898137026a 0xe34195842907b6 0x1a5200cc3ad0476 0x109400c43378af6))))))))) (q (q (q (q (q (q (q (q (w 0x2200cc1150e12 0xa8c1dc4115802a 0x5dc43e457b8542 0x100c385837a8bd7) (w 0x13041678177065e 0x23e2201c5290c1e 0xb3c0bb88730162 0x642bd838d0aa6)) (q (w 0x96421485470a9a 0x13f41e5464b8a9e 0x152a27ec31500aa 0x4942a8464b8c96) (w 0x192e212864a824b 0x12340d08601029d 0x64152864b0252 0x15040e284e08c97))) (q (q (w 0x155a270c23b0e2a 0x13ac400464b8c96 0xc940d485e68cab 0x2f427384f10986) (w 0x1d44249808c8bcf 0xdec26584f1011b 0x5dc20181c1037e 0x15bc2ba8145059e)) (q (w 0x151c19c85e70ae6 0x10cc1c684290daa 0x96400c864b0af6 0x82c10285f2828b) (w 0x11d4188834b095a 0x13fc29383cb0792 0x134c046420584b2 0x19940e081bf040a)))) (q (q (q (w 0x10a42a3817700b6 0xf7c35483b905ca 0x169c2b885a90b3a 0x192c1c68259028a) (w 0x179442d408d8032 0x51640084f1064a 0x16442b68597017a 0x192c1c6808d0b26)) (q (w 0x6fe4388572811b 0x6fc47d80bd0239 0xe3412c84290a8e 0x64325808d1162) (w 0x192c4388594823b 0x476046811d0032 0x23408e88fd0b4d 0xcda046c64b0032))) (q (q (w 0x47626584cd0982 0x2320dfc22b0dd9 0x1e1c273408d884a 0x4642a341c1817a) (w 0x15cc105c429040b 0xcde046864b0032 0xe342cf81450b5d 0x1c142f24145817a)) (q (w 0x51610581448867 0x1dcc30087590f41 0xa9419b81450226 0x66212808d0032) (w 0x236300848d0e21 0x1d6a00cc0190a9d 0x642ab414587e6 0x82e1ad86fe8033))))) (q (q (q (q (w 0xcde2c882591185 0xaca246c11b0a55 0xd9c3f988f904d6 0x5430d426b815a) (w 0x9ac095810f0216 0x114c23a44ad815a 0xaa418044538486 0xce428e83630c72)) (q (w 0x179e18984950ce2 0x3be15980ef0f55 0x1e8a2f9c4f70ff5 0xb0c3a8861b8226) (w 0x100c28e464b8456 0x124c24346658ce2 0x17e43fd84ff09ee 0xc4414f44878ff6))) (q (q (w 0x183c2fd837b0796 0x1d2a188c4cb09a2 0x1d443a9879502c2 0xb3c0aa834b0622) (w 0x11dc23a8413082a 0xf2c1a3830e8623 0x149430785fb06f6 0xb3c0aa83110a3a)) (q (w 0x124c0448242861f 0x13c424f85c5061e 0x8f405e88d3023e 0x474243430f8aee) (w 0x165c2ba80bd023e 0x1de4256411f8b6a 0x20b427343118476 0x1bd4347833908a2)))) (q (q (q (w 0xcee1c687f30676 0x90c27381ef103d 0x147405e84930c1e 0xcde19b856f0a4e) (w 0x183c249851d08a5 0x8f405e834b89e2 0x87422744138aee 0x104a20ac365102a)) (q (w 0xd2c2734413892a 0xce42098575017a 0xcec3ce8337082a 0xc4400c838d07be) (w 0xce4228882e866f 0x1fcc2af86f50d1e 0x11b432584688677 0xae430d85c48697))) (q (q (w 0xce41b283630142 0x1474192860f09ce 0x104e22884750a4e 0x47419d879d0696) (w 0xe342c8856f017a 0x1a3a19dc3110032 0x1fcc21f86f50a2e 0x129c2974487871a)) (q (w 0x194405e81350aee 0xb0c267811d0f46 0x476234834b07d6 0xae4115848b0f45) (w 0xf6a1a5c363102a 0xa2c089822b0582 0x10b42a381c70ea6 0xd2c19c84e70aee)))))) (q (q (q (q (q (w 0x149c28e84d30c1e 0xe3408e845108ea 0x44c47b411d8f3a 0xb0c05083390f46) (w 0x11a2145c7bd1022 0x4742b6828b0826 0xcdc19d84870f3a 0x4761888019071a)) (q (w 0xcde20888a11001 0x44c05085ef07b5 0x151c3ed85e5020a 0xdf42788325085a) (w 0x4162b680bd0b22 0x102409a8075007d 0x1e8c3eb8183008e 0x105415c8009085a))) (q (q (w 0x11e3ba83630da6 0x165c02383390209 0x1d6c228814f066e 0x1e74145875908d2) (w 0x157405e83ad0762 0x97c2c885990ada 0xe34188811d04b2 0x3bc1b340478032)) (q (w 0x15ec15280ad11f2 0xff2077c04700eb 0x18e4294830107ce 0x19c420883130a3a) (w 0x240408f82cf061e 0x71c1f2843a820b 0x5cc189854701e6 0x10342bb8573085a)))) (q (q (q (w 0xe3419c844309ce 0x47643887fa81e7 0x183c32880f30da9 0x148c17b82ef0c42) (w 0x11d41dc85270a3a 0x4142bd845106b6 0x6402380ef0a9a 0x11c2bd868f071a)) (q (w 0x186440040f38032 0x17ec08e41058ce2 0xe3422884750a4a 0x3cc2cc85950d1e) (w 0x11c077854d0af6 0x22cc3fd40f38032 0xce4273860f09ea 0x16642bd86d5071a))) (q (q (w 0x9642b685950032 0x11c077854d01e6 0x1d61888074808f 0x1782077c8e30a4d) (w 0x47624f80f38c2a 0xb0208fc7f50aed 0x4dc3ce83db0466 0x1d43f284868307)) (q (w 0x60e02381830032 0x14dc3ef867f0729 0xa2e2cf85a31132 0x15cc411811f1081) (w 0x14fa15cc1130aee 0x147437d84710cce 0x139c278860f064a 0x4cc14582b9017a))))) (q (q (q (q (w 0x2284273428b8226 0x1dca15cc56f1132 0x15d42f3830f84aa 0x114a188c5770ae6) (w 0x183c249851d061e 0xc4405e84e709e2 0x167a145c28b0572 0x4642b942b98232)) (q (w 0xc3e15c81130866 0x95431087470535 0x139c0e0805b09e2 0x151c15c830f0a8a) (w 0xa2c2068173085a 0x114436a83390886 0x1a443f0428b8d1e 0xbbc14542b98472))) (q (q (w 0x15ec10582a705ee 0xe3403a8183054a 0x662a780470032 0x155a023c42d0a8d) (w 0x1c942a340198032 0x60e08b854280eb 0x62105c1c7008d 0x63c480428b86e6)) (q (w 0xc3e39685b0831f 0xc462d886650b5d 0x41409380670219 0x19e2d884830b5e) (w 0x15bc45888d30d9d 0xdec309832e820b 0x1124225833903de 0x100c28e847508a2)))) (q (q (q (w 0x16542d78259059e 0x237c39584be821b 0x13d405883c9024a 0xb3c201817710e6) (w 0xf7c08682590aa6 0x153421485470a96 0x9640338546866f 0x154a033c595021a)) (q (w 0x237c1cb410d82aa 0xe340868113024a 0xbf2086c3df06d6 0x5542748113009e) (w 0x4342cb8599059e 0x1534152833700ce 0x641b5828b07be 0x1642033c54f071a))) (q (q (w 0x4162cf859d020a 0x179419c850f0ae9 0x10a423085470892 0x6f4192860f0882) (w 0xf241a484ff09ea 0xdac082855110e2 0x4140c7854f071a 0xdac1c683df00ce)) (q (w 0xd5c1dc82f705e6 0x105a033c0190516 0x11dc0b081950416 0x134c28f87510f2a) (w 0xf2431784ff09ee 0x492086c25907f2 0xe340868113052a 0xa942a8854b06d6))))))) (q (q (q (q (q (q (w 0xa2c1dc806705ca 0x4320aac01906ae 0x4361c6836b05ca 0x164c2b685e5008d) (w 0xf2427f8325021a 0x554082855110e2 0xee41b5838d00ce 0x6600c83570516)) (q (w 0x6f411c827b0f65 0xc4412a829b0532 0x2342d8859f0476 0x53c0ec87e080cf) (w 0x68403385470c46 0x4cc44540678252 0x114c12a87730226 0xc94249851d07be))) (q (q (w 0x2f437884f10c1e 0xb3c1c680670ae6 0xa942d3859f0b5e 0x4a4119826c80cf) (w 0x53c07a864e811b 0x197c37081d50e5e 0x23400585470466 0x641458067054a)) (q (w 0x236145855080cf 0x11a07ac42d0409 0x3d4046400b8016 0x16d200cc01900ce) (w 0xb3c35e4067847a 0x6600c8556811b 0x416220868708f5 0x2b4072889506cd)))) (q (q (q (w 0x95c439410d91f2 0xba42af4129816e 0x5862cf81558b3a 0x16542b181170ae5) (w 0xa843b6418f913e 0x68605782ae832b 0x1ef41ef821d0895 0x11a426c83ab03ab)) (q (w 0x1de408641d988aa 0x15bc39e8574821b 0x3c3e4878b0ae2 0xa0409f8547033a) (w 0xbcc17c82550852 0xeec1e781ef041e 0xf7c34785050896 0x11540b784d9071a))) (q (q (w 0x640ec8195021a 0x654086818f0476 0x3e00c81d90476 0x136400781d50769) (w 0x3e00c845508d2 0x15b427882570e3d 0x10fc47b837d0ab2 0x95c39386c2821b)) (q (w 0x4342c985610ae2 0xde40508113015a 0xe341d582c30f7a 0x1364115845508d2) (w 0x654212868e821b 0x43619c8455021a 0x6562d388f70ae5 0x75605088f70a89))))) (q (q (q (q (w 0x164c2d585fd008d 0x8ac0ca81d50b3a 0x1ef405688ff0142 0x4341d983b507e2) (w 0xe3400788110672 0x6422a846909b2 0x22940bb8246801f 0xdf427883250926)) (q (w 0x91a086c23b087e 0x115437f41958c2e 0x1642007c019001e 0x178c2cc41d59136) (w 0x4fc041810c83b3 0x89c0f285ed031e 0xfcc0ce84290a8e 0xd7c082828108ce))) (q (q (w 0x11240f782110672 0x8ec1c683df0c6e 0x6422a83cf06ea 0xeec17c82f705e6) (w 0x20e007837306ae 0xf241e388bd03a9 0xdec44b8160820b 0xf7c22483390f1e)) (q (w 0x20c08284f50c1e 0xdcc22a87cd06d6 0x20e1c68019001e 0x207205bc0b70e25) (w 0x107411983df0ba2 0x153c00c808308aa 0x3c1ba8019076a 0x13d405b85428107)))) (q (q (q (w 0xdac3e68425020a 0x154205bc25508aa 0x153c1b980b701ea 0xdcc1ab838d079e) (w 0x20c007801908aa 0x640078375076a 0x152c0c18544801f 0x20e00785488033)) (q (w 0x12f205bc35306d9 0x2b407ac69711ae 0x11b411586ba820b 0x134c28e847508a2) (w 0x9941bd84f10c1e 0x163c2ad8583059e 0x4362c385850b16 0x7ac35681710881))) (q (q (w 0x41c09d80df006a 0x7f412780f5015e 0x10a40fc83c105ee 0x1bd419c8343021a) (w 0x1a64089832b07be 0xe34007837311d6 0x1ec2086c7f3054a 0x163c2ad856b0e76)) (q (w 0xfcc39a413f8b0e 0x4e42a3813f1012 0xce408684290de6 0x23ac34c81130dea) (w 0xa941b987f3001e 0x160c1e2856a821b 0xc5c477413f8b0a 0x156c2c1858d0a66)))))) (q (q (q (q (q (w 0x5862c2858b0b1e 0xaca0c1c60b10d1 0x93c08383670e4a 0x2382083c12f02c2) (w 0x6740a481bb07ee 0xe41b3824d050e 0x224406f82b3006a 0xdcc083813f049e)) (q (w 0x1a3c22384590862 0x153c37a834306e6 0xa943f9800f071a 0x111c46e4107821a) (w 0x1a64083868f0dea 0xdcc3f9810d08b6 0x4362128107854a 0x21a2082c10504d5))) (q (q (w 0x20bc13285770e46 0x61c06f824e827f 0x160c09f858e81bf 0x41406f85870ab6) (w 0x151c089800f071a 0x110c206842d11ba 0x1a3c2288459088e 0xf0434c82f7021a)) (q (w 0x2dc19c83430d1a 0xa941b981070dea 0x1d1410040b78fe6 0x4163ca879681bf) (w 0x13b2083c6550201 0x4361b283670672 0x20fc3b18039018d 0x5861af86e4827f)))) (q (q (q (w 0x3d405787e9027d 0x7f435a8161028a 0x2dc214808303f2 0x31c06f418787be) (w 0xc4c2da40c78e8a 0x37e1838305059e 0x16e20c7c30f0b65 0x19c20eac59b10d2)) (q (w 0x58435a41838306 0x30c3f5416183fa 0x3c42fb825283cb 0x10c40fe8725027e) (w 0x61c2a483df11be 0x21ba0c3c00f016e 0x17220fcc35306b6 0xc5c45d42018236))) (q (q (w 0x8160e381350a66 0x14cc11580a10401 0x80619682c10bde 0x71c10082050f45) (w 0xeb42c184250b1a 0x22ac2b5879d0b0a 0x12b40c3842d0a8e 0x3c1b98775016e)) (q (w 0x202416187a2801f 0x1b340044201826e 0x804007813f01e2 0xdcc3ce87750342) (w 0x1a3a007c187016e 0x103209fc6d50886 0x4fc3ba80af0b8e 0x3c434d40f581ea))))) (q (q (q (q (w 0x3d40b0840b107e 0xbbc17b857b016e 0x7e41dc8425085a 0x3e0418187001e) (w 0xe63b18039107d 0x168c07f85bf10d1 0x60205bc5910ade 0xd7c11240f184e6)) (q (w 0xf7c07886dd09b2 0x11543e381fd10de 0xe6c007c00f0106 0x162c042855a8107) (w 0x1fba042c5870b0a 0x1bfa07ac0ff0b8a 0x40a09fc233101e 0x144081416180a6))) (q (q (w 0x61e0a8864c8303 0xc120d0c26508e9 0x2840b041f98e52 0x8bc109846c8403) (w 0xc941008226840b 0x1f2c191851302a2 0xd1c14f420180b6 0xf2c17584388417)) (q (w 0x83e18c84f50a12 0xc12109c0af0f25 0x1ef41fb423980b6 0x33e06782508477) (w 0x14411ec4890205 0x340af87b6849b 0x6bc0d68087005a 0xc9431081030202)))) (q (q (q (w 0x27433a400d840e 0x34147402d800a 0x2232006c4d30522 0x1b42043c4d30c42) (w 0xb1c011409d81a6 0x6b626b861e8047 0x9460fd809304a5 0x1a92135c2350449)) (q (w 0x1a6c3b182250332 0x232136c1fd0d2e 0x13ac1c0408d8a06 0x16bc431857284f7) (w 0x2c41be42818a76 0xa6640884688517 0xa6e18186410df5 0x161a14fc6170489))) (q (q (w 0x1b6a076c0ed01ea 0x45c2af40f588c6 0xa9612a8271051a 0x4e438c827d0459) (w 0x2163b88084845b 0xf2a11bc2371139 0x1e343dd427d863a 0xa6a157c1af0362)) (q (w 0x1ff41c3429b80a6 0x20c36c42b3870a 0x1f7c167829a8583 0xb1e29f85b50b46) (w 0x1632172c0350375 0xa72174c5ab017a 0x99e119877304ce 0x10e2175c61710d9)))))))) (q (q (q (q (q (q (q (w 0x24c31442ef89ba 0xbce028864c8127 0x1bea0c0c11b0301 0x1f217bc1d30b86) (w 0x1e0a0b8c1711016 0x182c39042f9862e 0x1cc42bc42fd851e 0xc0e2ba856f0aee)) (q (w 0x219a183c37308d9 0xbf2188c87b0c82 0x15b42bc8571038e 0x1652191c5770ae6) (w 0x209c2d843378f9e 0x32c329433b8fbe 0xb3c380434781b6 0x16ec46082f28693))) (q (q (w 0x169a1a5c0fd0a76 0x1d742b143578502 0x169c2d785b30b3e 0x19321adc6530b12) (w 0xcb43d1436d8f92 0xcca1bcc3ad026a 0xde41eb83d906ee 0xe5a09ac1350e1a)) (q (w 0x177c142412f825e 0x15ca199c1491172 0x16c41a58377815a 0xccc1b980a10a8e) (w 0x1d7c36d81691012 0x151c08c82330d3a 0xcce110801b02a2 0x16c42dd864d0ae5)))) (q (q (q (w 0x79c0f0873e8697 0x21ac11987ad03c3 0x1dcc3bd829c83cf 0x21ac1bcc2330e32) (w 0x95419787b886f7 0x7843a743978b12 0x1b0c24f8615072e 0x4cc41085890ac6)) (q (w 0x79c1bd81130272 0x7bc050811900f2 0x11540cf41e190d6 0x97c1e8870e833f) (w 0xe4c08f85590566 0xbac36143938aee 0x15940bb824c85d7 0x44c1c982eb0a5a))) (q (q (w 0x12841f2888e8727 0x104402881030c9a 0x16342c585330ad6 0x15e21c9c1130726) (w 0xeae3648541049a 0x8cc1c98447060d 0x4dc04a81ef0142 0x3fa1c9c3ab0262)) (q (w 0x1eec322878d032a 0x7bc0508393108e 0x174409881370226 0x656215823307be) (w 0x16bc0bb824d06ed 0x162429d85b10b76 0x464089842b032a 0xccc0f0886b0142))))) (q (q (q (q (w 0x63c25841958a8e 0x7bc08c83970b66 0xdcc215825510d6 0x5ac235885508a2) (w 0x1dcc14e81ed0572 0x8cc19981e1032a 0x217c0d841958a8e 0x9040f0c4c50972)) (q (w 0x90642387bb0f1a 0xabe0d58861055d 0xcbc12186070ae9 0xabe15784b70c2a) (w 0x4dc09882410a92 0x58c27942418272 0x54412a8241053a 0x97c2ab424183de))) (q (q (w 0x4c42a48543055e 0x1dcc0de8139026e 0x844120425f8e9e 0x89c0a8854704be) (w 0x654119822503de 0x19140f0823e8483 0x78615788470f1a 0x8fe09b827f0ee5)) (q (w 0x78412a819f0e9d 0x8940f781510a8e 0x8fc1198195044e 0x58c0f6419f8482) (w 0x67c2a44163853a 0x90411681630262 0x10ac0ca8233044e 0x6562a381190aa2)))) (q (q (q (w 0x185419a862b0b49 0x15bc3e488a3093e 0x44c09b81310abe 0x4642cf85850466) (w 0x67e43f8547032a 0x7b40f0c3730571 0x6542cf8233033e 0x7bc43f85470232)) (q (w 0x1f2438388a2833f 0x9542af856f0fa6 0xa5c08981370262 0x67c2c28233053a) (w 0x65408c859f03de 0x15ba0cfc87f0a8e 0x58c089813106da 0x89443580a102a2))) (q (q (w 0x167c11988ad033e 0x21fc2a38119032a 0xa741bc871c8263 0x6542cf81310272) (w 0x8cc43f85470232 0x8dc3fb886a8263 0x4c20b1c1f70dbe 0x13ba098c54d084e)) (q (w 0x18043b9829d0a62 0x20dc3a741958466 0x2124404419f8466 0x7f4135822302d2) (w 0xf7c0cf8269029e 0x167c215823303ea 0x7b609885470232 0x88c0ab81b3029d)))))) (q (q (q (q (q (w 0x7b40d9c41f03fa 0x6ca0f6c1310466 0x7f443541b38466 0x65c1b984a283eb) (w 0x7b411981f503fa 0x109c2a641318262 0x7c00e8696832f 0x5e00b88c8803b)) (q (w 0x7e12881990125 0x15e2049c0930011 0x4042b88559106a 0x66626584cd093a) (w 0x166c0808835093d 0xa342b6855d0b26 0x22d42b941998332 0x1ad20f6c56d0646))) (q (q (w 0x94404b801f0312 0x197c25e401f800e 0x1400f826d0132 0x6263e883de803f) (w 0x112c00e846506cd 0x15ba0fbc1fd044a 0x7dc25e422d905e 0x8b42d241f78312)) (q (w 0x157c13980d30b3a 0x240a7860d01b2 0x56c21780e3107e 0x85c0fb81a70372) (w 0x1ad4225833908a2 0x89413681650312 0x7c0fe81310452 0x364115884281c7)))) (q (q (q (w 0x20d4265859d054a 0x45c07f849f093a 0x16442af85a50ade 0x9c412780b104aa) (w 0x4c40a6827303fa 0x7b4304866e81b3 0xc34190831f068e 0xd41b081990616)) (q (w 0x2bc00480db0076 0xd5411584510032 0xf7c36d86b50896 0x364217842b0a8e) (w 0x52412a80a1003e 0x7f4138824f0162 0x366098814d04e6 0x93c06c80d30e35))) (q (q (w 0x4c40a6827304e2 0x57206cc01f03fa 0x52c10c82150d26 0x59605680e2822f) (w 0xf7c2a3842b016d 0xa1c00c87c70cbe 0x95405081310196 0x45c0b2819701b2)) (q (w 0x2407180b103fa 0x8d43a440b7803e 0x66625a81510313 0x6642b6824d0a69) (w 0xc8418f82c91182 0x53c05083610616 0x151c21886b506aa 0xf4366818507be))))) (q (q (q (q (w 0x1a6c0b98009006e 0x95400f8131016e 0x5940cb80e301b2 0x38c05781fd022e) (w 0xe40578092806f 0x155201bc0e3006e 0xfd407a40b78bba 0x38e0ac818881b3)) (q (w 0x112207ac1c7114d 0x14454411788aa 0x596002834082b3 0xb62049c0390125) (w 0xc17041898c92 0x5b60b686be832f 0x1ac20ccc0fd1195 0xa8c22d41ed81fa))) (q (q (w 0x85e02a82f883ef 0xb2114c22f08bd 0x170c080402d814e 0x932116c051038a) (w 0x36c46d4237838a 0x9060c48008847f 0x89411180a1030d 0x9360ab8546830f)) (q (w 0x93e1198455060d 0xf7c0ab85d1044d 0x8cc409842d029e 0x1b8c1d1800e84a3) (w 0xb1421885d1080a 0xbfc11384d910aa 0x1bfa12fc2330262 0x6740a7821906e6)))) (q (q (q (w 0x784119829d0ee6 0x9a6142874e83c3 0xfdc0b1814902d6 0x5ae119846f0586) (w 0x1d3425981f10001 0x914121802f02f2 0x734208874f04aa 0x1f2c21a81bd03a2)) (q (w 0x128415586150ca2 0x1bec38b8643093e 0x60988217062e 0x1b6416082bd0fe5) (w 0x4dc1b9880902d6 0xbe09882ff03c2 0x67a0b5c8070cd1 0x1d6a0bcc02f0366))) (q (q (w 0xa4c0b5816906e6 0x784017874902f2 0xcd2017c24f0466 0x177c12f41698466) (w 0x5a421182510466 0x5e6017881682d3 0x62c3a741b3885a 0x8cc34281b30c4e)) (q (w 0x240bc816303ea 0x8cc4358227012a 0x2411982d0812b 0x5e41ef809502b6) (w 0x1fe204ac179085a 0x89c33a8179888e 0xbfc056818b844a 0x25400182330262))))))) (q (q (q (q (q (q (w 0x1bf422287be8367 0xb7c2eb81871096 0xfac2d3846b1012 0x151c2dd8201109e) (w 0x209c04a8233085a 0x14ec02982ff0b62 0x169a0c3c131005e 0x405880bd10ca)) (q (w 0x16c40b485b307d6 0x2f414d4001805e 0x73617f85a710ae 0x1acc110862705c9) (w 0xcfc42587b50cea 0x440486fd039a 0xf7c2d784a50afe 0x209c2b98163030e))) (q (q (w 0x16c42d9853b0b12 0x2540018169005e 0x60d9813105fe 0x189c15383a90ed5) (w 0xcfc3bb88150312 0x254017823302c6 0x151c0d9816387be 0x151c21680010232)) (q (w 0x19d20c3c0010232 0x2064050836b027e 0x18e419284f502c2 0x4fe09882ff09c6) (w 0x8cc09882ff0315 0x16b20c4c0950006 0x11bc16783eb0e62 0x206413e836b02ce)))) (q (q (q (w 0x128424e865109ea 0x1f640c480a10206 0x8cc0c3800b027e 0x40d980950006) (w 0x62e098805302d2 0x16ac174800b058d 0x4c400081b305fe 0x2c0b1418b8316)) (q (w 0x151c0d9818b039b 0x6220c5c0010232 0x61c29c80290142 0xbfc3ef818b0a82) (w 0x61e0b480010262 0xc0c2ba83e30601 0x13e431c86510016 0x200c2b883cb09ea))) (q (q (w 0x6260b4813105fe 0x62408c81cd0a8d 0x43ef81b3030e 0x161a0c3c13105fe) (w 0x58c3ec858b059e 0x254001813f0016 0x163400081190a8e 0x15ac098853300a6)) (q (w 0x12f2000c1b3030e 0x4643e4834b0142 0xbc09882ff0a8e 0x1d240a880950006) (w 0x4f2005c2330002 0x107c0ab814f1036 0x99c04a800b030a 0x8cc0008749005e))))) (q (q (q (q (w 0x92c149816a8017 0x1d240c281fd02ae 0x25406982670466 0x4f43668430827b) (w 0xbfc000800b01a6 0x169a000c0950262 0x2c406d849f106a 0x10c405086cd10f6)) (q (w 0x20842b181fd097a 0x67c08c82550b66 0x5a409882ff0a8e 0xbc03c80950006) (w 0x4133812d0266 0x55c0ee816a8017 0x411987490016 0x17642eb86468017))) (q (q (w 0x2024011807d0b7a 0x115c0dc804502e2 0x1fe40ab8219029e 0x25402f800b0006) (w 0xa7409987ad0e9e 0x8e000823303ba 0x8540dd817f0509 0x1d3c14e81330046)) (q (w 0x5a411981dd00be 0x8e0058001012a 0x4cc41082eb0ac5 0xdec0f381ef0142) (w 0x1e4119886b044e 0x22e413440458b12 0x574286814b0292 0x151c08c85b3008a)))) (q (q (q (w 0xbc000800b0046 0x604a800302d2 0x2e00181b50a19 0x2c1bd81b31181) (w 0x8cc0008113053a 0x1c72000c095005e 0x7a439f400b8466 0x216a011c00103c6)) (q (w 0x2017c0010eaa 0x77c0054045832a 0xb02005c0230002 0x4c417f844107e2) (w 0x4dc0fe82850346 0x2c3a7841d0422 0x2e000802f008a 0x2c1e9843d08dd))) (q (q (w 0x401780450466 0xbc1b988088017 0x8c21484da8047 0x894111801b0002) (w 0x152c000c2330016 0x96408e85e88017 0x8e14180f88037 0x14d42a082090a71)) (q (w 0x8242b6402f8a66 0x1162b8856b0af2 0x15bc2ce80bd0b09 0x25605e882880bf) (w 0x40206dc0e3029d 0x16b207cc8530fc6 0x1ae43714119901a 0x68c371411d89aa)))))) (q (q (q (q (q (w 0x1f7c017412d89aa 0x74c29741318a76 0x116022856d0aee 0x168a099c38f0b49) (w 0x167209bc57700b6 0x17ec2ea41338266 0x4fe2178546827b 0x17fa0aec1270461)) (q (w 0xb7c3a1416384b2 0x5ae1b8846e82d3 0xe1a0b8c3130b19 0x1b4c16f83650cd6) (w 0x15120bfc5d7067e 0xad40c94185815a 0x62642184bc830f 0x113a077c0ef08ed))) (q (q (w 0x62e0ff834307be 0x161c05a843f0ab5 0x11540b7419390a2 0x65608d82f682df) (w 0xb2429f811b0019 0xdac3f8419f8b32 0xf2c0c383c88347 0x6ce0028784830f)) (q (w 0x135426c816f0e65 0x1544091854a836b 0x4b40da41238a86 0x6e6246854a836b) (w 0x4089866d11fd 0x714028800c839b 0x6e60dc8544838b 0x17120e8c2810b11)))) (q (q (q (w 0x84a0eec7510b7e 0xbfc01b41df86e6 0x6bc1f2877e83c3 0xf3427f8621033e) (w 0x14413c802e833f 0xbe1b58001033e 0x11412b85070ab1 0xb8a022c2550ad6)) (q (w 0x1bdc0cfc2250dd6 0x8ac017804503c7 0x13fc2698291051e 0x13940008003079a) (w 0xdd41b581a7084e 0x2bc344833f0426 0xc0f1402f83c2 0x10ac3e14045884e))) (q (q (w 0x8423281e38436 0x1a241588071008a 0x1161098375015e 0x3dc02682fb0dc5) (w 0x8402780f90046 0x17ec1e4838d03c6 0x27c26584d1093a 0x8ac11784650522)) (q (w 0x109c27280050006 0x5041b583510562 0x39c0ef80010426 0x2bc344833f008a) (w 0x67c113402183c2 0xbc02285d30042 0x84c057868906ea 0x692010c1a7084e))))) (q (q (q (q (w 0x8e148828d037a 0xcbc2c387f10b1d 0x57407380fb04aa 0x17ec1e4865302ce) (w 0x8c26584d10982 0x1a3417881ef025a 0xc8402580650896 0xf7c0c6814f0dfa)) (q (w 0x119419f809f0856 0xd4401b836b06ea 0x8d410980af0d12 0xc17f822b045e) (w 0x840d381df000a 0x89c0bc8224800b 0x8621380af0d12 0x14042004005800a))) (q (q (w 0x63c11581770ea2 0x1b8c01085890b66 0xb2c28a82f1006e 0xc8421580650b5e) (w 0xdd40578351084e 0x151c00282130dfa 0x860ef82ff085e 0x169c0f0804503a1)) (q (w 0x77c00285b1038e 0x842178547084e 0x2bc344842b067e 0x160ef81cd0016) (w 0x165429a83bd0b31 0xbe37483708043 0x11618686d90675 0x12e151836f1061)))) (q (w 0x14aa026c8ed0da9 0x4ac05f4065891e 0x2fe3c083ca80e3 0x18ea073c275107d) (w 0xe2c1c382cb071a 0x1ef 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(2,1695879),(5,64),(6,130868618266211813188427790),(7,14832845006),(8,11678310537),(10,14496686215),(11,12550529159),(12,105563720744993),(13,37782510941170765540876302),(14,13356195975),(15,1532051),(16,871582331471090706600543387680),(17,792352958149339777467081490464),(18,124258908315798),(20,309514329630138465305336471574),(21,309519165923789298674753200160),(22,13825851539),(23,1058469622188810450),(27,1531982),(28,12617998475),(33,4543774792309250200223153719959688),(34,1080984870673580113),(35,1925166),(37,1745102),(38,118761350373582),(43,1823983689688825871),(47,8043708259925788049435),(50,356564514415498566135972323360),(51,7018308004812538888719964559761467),(56,123705729720467),(58,11946483758),(59,1080994218401956011),(63,12765709902292852490266),(64,62871116281940435107168392),(65,123709890871496),(66,38884462676264130927638662805811617806),(67,130871754289266088239955982),(70,106692315775975040398090319),(72,116562393989269),(73,103366643605638),(74,104576031409769848825667615),(76,15167873171),(78,1058448728715944075),(91,11806997106822568337440),(95,34155991763780352531103776),(99,846779546028187782),(100,120960977182867),(103,986391134141218973),(108,1103510015300747438),(109,102816418201735),(110,837756402579759239),(111,827016490425324027076103684110),(112,981886983952629915),(113,12550742151),(115,139100771664029),(117,1013430876934668495),(118,86446239720617418101612566),(119,37782916774041237999403034),(120,139103993028781),(121,126035128817742714512039967),(122,72544183090809514660061227),(123,542281211494560396289652293646),(130,7870515857365382683056121332490272),(131,264946977058585738679398121486),(134,65287528696793287098974222),(138,118757054865546),(139,16980394194),(140,9298212975317508284491),(142,139102986338472),(143,8855491084563197567006),(144,11806208973588706598929),(145,123158188490785),(146,123154966519841),(148,27808651491859996669722653),(151,123705729630353),(152,343044507239979073989135416893476788502544),(153,9298140911124588765262),(154,15100780689),(155,8855364983772758269967),(158,106693237896980102620905498),(159,1695790),(162,16175005865),(163,222104838832168),(169,1918673077040152985610),(170,856720401243413320762238025787),(172,12550783123),(174,87421711687815),(176,10551893412126692392977),(177,37782916774043986778521632),(178,14698528915),(179,9298212975316300472413),(180,129207314391179),(181,127558449987768),(182,101714893021318),(183,16980312233),(184,8855274878243026100282),(191,129207382008024),(192,10551830369978246414353),(193,309519165923766780676683456544),(194,1237022),(195,58491792259051910611248842437237645338),(196,102816686653590),(197,1917075),(199,9298240005718076661856),(201,8043618172539943247899),(202,34155069282443883503108113),(203,12550660235),(204,708163969013839053447290413078),(205,981886983818403975),(208,14020088509750529499165),(209,12987485177736650776608),(212,1059696320886729280101571313679),(214,97868213043343),(217,13825654931),(218,16980345048),(220,105563720646689),(223,14020498342264422498361),(224,27808651527886044909617183),(226,15975173127648921772049),(234,792357796324581012256233742368),(235,98967926202513),(236,8855301932278463569979),(237,4317047066189778853937),(238,309512515282083774287235506198),(240,1695931),(242,842269348257308807),(245,132503232192657),(246,708167596529302768272017711126),(249,373830108576055336),(251,16107970773),(252,12323397862743259406350),(257,1360144815047958542),(258,14496997542),(260,309514329630138468605683433504),(261,400866001669390354),(262,114852565035847542249193544),(263,15200626076826045120544),(265,14497210503),(267,508963937799495697),(276,139104328523944),(278,19647258389713345988214801),(283,19646778751849431402987537),(284,12322785372643577421855),(285,131957033074838),(286,14508844018487257410486286),(287,986391134678147211),(288,8634067138824708964486),(294,11342766126),(310,12550619286),(315,131957100494895),(317,1292583126337929242),(325,1558330689396105298),(330,87971601817745),(332,134154915823822),(333,24181431311140196295327761),(335,1292566082363932698),(345,66499000698567076326113426),(347,132505379938449),(349,14698102934),(350,15638159561),(356,1080969473349263407),(361,57491484122092335728539755907505143818),(363,1058466873409683661),(371,455589439917763151975300726815),(372,8855419042361449373723),(374,15101288653),(375,34156139261164601313984526),(377,14508844000472858901004305),(378,130307229155533),(382,309520072249192106574746091552),(391,8855491120847081283680),(392,23879015370789649801011222),(399,123709286916303),(400,116562259992721),(402,3547423),(403,1085491220020134095),(405,132506252378321),(406,123709286916241),(407,11585037196439035723823),(408,132506252443808),(411,8265006121920630620221),(413,1080987069696835665),(419,9298167922280885215325),(420,264946674421302465400494309390),(422,14020088505352482938909),(426,15168348338),(427,38884462676249622268006569637300264992),(428,15168381141),(429,5111746643766496111482519551737903),(447,16980287666),(452,990912328102273181),(458,106390084321065885076029457),(461,123709890977992),(462,1878069771875614780),(466,121510733349021),(467,16980336857),(469,41875428411633556984606132144085139478),(471,14698610886),(475,14020088509751939129436),(479,3023201),(511,109412398870107956040917039),(525,1139544862318362829),(558,139104328810709),(572,100953275647418391828496463),(576,213856219643910),(578,213308745809960),(582,79169199546399),(583,309519165923712737481087778833),(584,3514655),(585,3547451),(586,309519165923766794971811274812),(587,3481873),(589,3514653),(590,3383583),(596,3186987),(597,16980263090),(599,788217906391629963),(600,1418702609883955260),(602,19647258394225192691089440),(604,3481903),(607,10671571086),(608,3383611),(609,3514715),(612,3121467),(617,3547457),(618,16980345020),(620,16980312248),(623,3481935),(624,41875428490876226608705872226968625199),(626,1080959577744744497),(627,12765561280206010277919),(637,16376414395),(638,29319845682389375690997777),(652,34156139261156903793066016),(653,932332544376094859),(655,3416445),(656,264946977058585753522872246294),(660,3383659),(702,309517351501898090115840081937),(704,1080943079768596527),(735,2629919),(736,8634062630277010899082),(738,10551947470165694996502),(741,8264979067335235330075),(742,3383599),(743,2398346971400487747601),(745,8855148803293056737310),(746,129360597014754399646646298),(749,96217938935951),(750,11806425149669892284448),(754,86441553765684210439553055),(757,264943047090355745753244368913),(760,19647258443765338347929626),(761,15348200029416728420384),(762,2398328957001978265617),(763,842269349062525062),(765,3514721),(766,279803768724178326555694850080),(769,1085491219751575712),(770,3874176586883126386702),(772,29319845686869884500394006),(774,102814874558598),(775,3383643),(776,29319845736440270149992480),(777,2842939),(778,3416379),(779,2580767),(782,19647258394225192422604814),(783,97868213043334),(784,3547439),(786,1139531116342493384),(790,13614057457801769639950),(791,29319845722916825407553568),(792,102815008669830),(793,788217356300238987),(794,842269348257251467),(795,16980394162),(796,3383631),(798,3416411),(799,16980443352),(806,14508844000472858901004302),(808,3481969),(809,1135030266030686301),(811,37783211921949166198521888),(812,10671546506),(813,19647258443769736931311642),(814,8633918497494601515146),(815,1859759),(816,309519165923789295375412863002),(817,11142315338119445266446),(824,14020088508102268911676),(825,115462546571407),(826,115462546571398),(827,972862741730640006),(828,123708951306390),(829,14698496154),(830,13577366650333239574576),(832,7084252354570109820987),(833,14094229639),(837,7084387452663326171179),(839,134156526485704),(843,12550717590),(844,76170628652458287555674268),(845,12550750362),(847,115462546849942),(848,1974499),(849,1013397337668722827),(851,14698610838),(853,14094508182),(855,1237130),(857,120410617782426),(858,15168323771),(859,15101214870),(864,29319698112917294823981078),(866,29319845736440270149648410),(867,1657386792527863881),(868,9298212957725321977899),(869,34156139369260889183739936),(875,134156526559432),(876,15101296848),(877,101167016558760),(878,1515692),(880,1851573),(881,16980476124),(883,94904624852840169098043423),(887,1720501),(892,87971601760395),(894,1777868),(896,24181431311140196295327758),(897,842260551895761030),(914,11946811527),(917,87420973490319),(923,120960977616923),(924,14496743507),(928,116008611299462),(932,12550865062),(936,11806479192865622130720),(937,11806479192865622065184),(939,102815478497427),(946,102816686653608),(948,113809252556943),(951,256733219259744274),(954,1769619),(956,14496817299),(958,1013431426086076573),(959,34155991763778153507848224),(964,120411020452041),(967,12765561280206010277917),(968,118760544723082),(970,114859759342597481028821024),(972,37781330205425513064038426),(973,1824007878944710662),(974,123709890822301),(975,1819489987075645487),(977,123709018079389),(978,309514329630133965006056054801),(979,1013430876330262673),(983,94905289007702009469853725),(986,15168397490),(995,16980394171),(996,927828394320977935),(1001,7600896314770914394139),(1002,8855274911783164182555),(1005,7600923336362504347663),(1006,309519165923762285324668370958),(1011,810745251451175057),(1013,96217939001479),(1014,109412078534791),(1016,12987070831177367224352),(1021,12987016787981905813536),(1023,1085491220020134100),(1026,1058466322579603590),(1032,128107601871054),(1034,14094508216),(1042,828758549375107210),(1045,67706930173310499835478155),(1049,123709890961565),(1050,126037084298715317290639386),(1052,16376414427),(1053,14698610823),(1054,11584825526706189361181),(1055,12617998506),(1057,12550865031),(1058,842274296932130951),(1062,1859630),(1066,16980443320),(1068,1504246261308776462),(1069,1974318),(1070,225322920576877649162462814222),(1074,15638159514),(1076,11806425149670160719904),(1082,86441553675605619815735313),(1084,14942272553111431372815),(1085,10551893420373096783894),(1086,23878683284360327426474001),(1088,104576695564622343550132250),(1089,9298140877039728304144),(1090,792357796324418850233786949664),(1091,1585388571379499040),(1092,10588994084000590200861),(1095,1914091971288039472),(1097,264946673867810079443064709137),(1100,8855491110951476633678),(1105,10551803340134145040398),(1107,8855491099955487432747),(1109,7600896314764337471503),(1111,10551974491763392094230),(1114,86867928686625),(1115,972892432302784646),(1118,131947905556559),(1119,96217939001483),(1121,940910601039015841510602686524),(1122,9298140900131283918875),(1123,15168397459),(1126,14765744282),(1127,15168028819),(1128,708167595791243854139286085654),(1130,1013397337870090382),(1132,986402128519151755),(1135,1851539),(1138,1013430326910378188),(1140,1135009371148263485),(1145,309512818472836928721450778650),(1146,69291121041790809157195973726378098714),(1147,27808651527885493341773846),(1151,123158188507169),(1153,104876713198547078530416663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb2c27a88870709 0x2c40808701093a 0x30425740f781ee 0x4b6246854481f3) (w 0x1320a0c1350a55 0xf543ff8179867a 0x67e1b9818d864e 0xe8403c80010275)) (q (w 0x21ea03cc0fd001e 0x4e42a3854b1112 0x153403c852b0852 0xdcc35380a10226) (w 0x61400783a10a86 0x5ac007822b0d4e 0x20c15083f10c06 0x109c2ab8373033e))) (q (q (w 0xe7c213800e80f3 0x1e61b98079031a 0x4e61b3801d0011 0x1dd4056863506e6) (w 0x34409c418586e6 0x2209cc65906e6 0x4e4088801502b2 0x4e61b981850cb2)) (q (w 0x4e406980ad0215 0x21c271847882b3 0x424035854d062e 0x34c2a581c7009e) (w 0x14ac0ac86310226 0x4e400180d30d46 0x15541b981850a8e 0x10b430f410980f2)))) (q (q (q (w 0xc3428c83fb0aa6 0x1e3c0f7838d07aa 0x130430782430702 0x48412b84cb0be2) (w 0xce42a7854303a6 0x354060852b0226 0x4bc08783650162 0x15242a580ad097e)) (q (w 0x155400180070212 0x138a090c37300f2 0x42c23c8113010e 0x151c2728317015a) (w 0x1a401a852b0a9a 0x484027805d00d6 0x152c03c855506e6 0xdcc3bc8114806b))) (q (q (w 0xd432c8111006a 0x2441d80e480bb 0x43c09583650136 0xdcc08480350cb2) (w 0x5433b406980ba 0xd432c805d00d2 0x46c0a0401586e6 0x152c00a80190a8a)) (q (w 0x153c05086a6806b 0x139a02ec5e510f6 0xd9419c86d9071a 0x171429580a10652) (w 0x542a2854f10ea 0x12741b980350a92 0x1cdc07f40698c1e 0x1a9c3c480a10736))))) (q (q (q (q (w 0xdcc24e8069067e 0x1a601a80150a8a 0xa442ab822b09b1 0x71c03484cb0ea6) (w 0x155401a85490a96 0x1d42034c37300f2 0x4fa043c259037e 0x874237406980d2)) (q (w 0xaf435387b50137 0x192041c083001e 0xf542ab830d065a 0xf7c0418065836a) (w 0x1742a3842d0aa6 0x12740fb80690a9a 0x152400a85450a96 0xdcc03c8555006a))) (q (q (w 0xdcc0fb806480bb 0x15242a580790aaa 0x6542954065806a 0x1b642ab832d04b2) (w 0x153c05e81f7036a 0xdcc032855302fe 0x15142a580790aaa 0x1a42a68549002a)) (q (w 0x3a41a781da80cb 0x1d4c3a884750166 0xe842ab854311d2 0x1941c6800f073e) (w 0x132c24c851d00d2 0x15542a4803500ba 0x542a2854b00f2 0x21a40238552806b)))) (q (q (q (w 0x127428f84cb0ce2 0x28400c80ff093e 0x15541b986a70742 0x542a2854b00f2) (w 0x784007405d871a 0x155c01a805d00cb 0xd41d0806480bb 0x7f411f800880d3)) (q (w 0xc442a3883b0eea 0xab405082cb0a9a 0x1a9c1cd867b0552 0x6405a854f075e) (w 0xd400a85450a86 0x17403483730162 0x994034854280bb 0x1762ab854b00ba))) (q (q (w 0xd402e839f00c9 0xbd4203807680bb 0x4ec13a80e708fe 0x1e40fe837f065a) (w 0xf5c1ea8035002a 0xcb2032c05d06e6 0xdcc1ea832902f2 0xf8c182406980ba)) (q (w 0x151c0e2821709c6 0x1a42958053085a 0x155400a85450a96 0xf5c089830d00f2) (w 0xdcc02e83d5006e 0xe242a74077806a 0x14c17782cb059e 0x1a4295813b03a6)))))) (q (q (q (q (q (w 0xdc03b85530822 0x15142a580790aaa 0xf5c2ab8035002a 0x17403283d5061a) (w 0x7e40b0401586e6 0x400a403580a6 0x1761c788f2802b 0x48c45a81130529)) (q (w 0x19609285510512 0x1a61d6832b0f45 0x152a03bc00f0dc5 0x964121406580ca) (w 0x7642c64079817a 0x160c37385968107 0x50a05ac5930ada 0x2ac08780150002))) (q (q (w 0x6ea073c1e500de 0x38c11782490fce 0x56c07382270e4a 0x1be03780ab0fd6) (w 0x1702055c0d10e06 0x6dc12940e3867e 0x29408881fb0eae 0x22fc055806f0012)) (q (w 0x304319406f8156 0x2ae1ef86e0814b 0xd2073c14b0451 0x133a01ac49d0c72) (w 0x3a643481c7111e 0x166a084c1eb00f9 0xc2a085c8e90d02 0xc82030c0610642)))) (q (q (q (w 0x25c3b4830b067a 0x10dc208817a821f 0x1d4c24283e50952 0x136421583aa822b) (w 0x9c0af8191022a 0x193411e822b040e 0x16042ee886900e6 0x132c2508651034e)) (q (w 0x1ce0278103093a 0x1ca036c06d0d5d 0x4050854b025a 0xbfc01b85470426) (w 0xd7c2138555084e 0x1b62a2810f00da 0xeaa039c03701c1 0x229c08a844708fa))) (q (q (w 0xbfc19f80730196 0x4b401380010592 0xdf418f85a680e7 0xe341a983830796) (w 0x10401f80b100e6 0x132c27a822300f6 0x57c31e8651092e 0x81c0c8817302a2)) (q (w 0x127c250849d04aa 0x1442e7823705e6 0xb2418683390302 0x4b410980090002) (w 0x234201fc52b0456 0x132c01b833f093a 0xbfc096803f0522 0xd7c2a280970142))))) (q (q (q (q (w 0x151c2a580010592 0x109c185842f0856 0xfe000810f00da 0x544111844708d9) (w 0x1062fa82f30456 0x2344028c0bd04f5 0x10401b85390a66 0x2416d800b025a)) (q (w 0x10bc21385470592 0xb2c000833905fe 0x15141af8213007e 0x1712020c0a1012e) (w 0x84c3a0405180a2 0x10440b3406d86be 0x95432b8473061e 0xba409a83b901f6))) (q (q (w 0x147c07f80ed118a 0x8c26584cd093a 0x112c048842108a2 0x8d40a7833d0c6e) (w 0x94c213822b040a 0x1442c1402387be 0x419c80230b26 0xf6c47f402384a6)) (q (w 0x418480230226 0xb7416d82d50596 0x1514050803b0066 0x10410e821f06be) (w 0x1b401e803f00da 0x111c06c4023807e 0xcf4153846d08de 0xfc1af82d5085e)))) (q (q (q (w 0xd7c10980090046 0x160a011c361012e 0x8a019c10b11d2 0xefc1ca4023815a) (w 0x1d2201dc31d0cfa 0xf60a6822f108a 0x1bf201fc2d50df9 0x10622a81b50836)) (q (w 0x20f2036c1a3010d 0xf406d407384ae 0x1ee19686d8807b 0x102043c1270529) (w 0x36c3064041801e 0x24641f826f04e2 0x3fa031c0630221 0x31c19b4097853e))) (q (q (w 0x25a063c2550b66 0xbc0bf40cb817a 0x21e407f402f867e 0x1bc2a340d98206) (w 0x36e463800880df 0x1ca070c8df0011 0xd92039c8af0c2e 0x62a076c5fb0346)) (q (w 0x24434d410b8856 0x43e07e81928123 0xe2a034c0690661 0xb6c06a88d90046) (w 0x44618e853281ab 0x239208ac2db0cf5 0xf0a08dc2a30542 0x10ac1ef811b022e))))))) (q (q (q (q (q (q (w 0x33415982a10546 0xdc08a833f000e 0x162a08dc0d505fe 0x160c2c6858f0306) (w 0x147423a81d48243 0x48412184c10996 0x1124227845103de 0x10bc1ef84270a8e)) (q (w 0xe3400c80b10856 0xcc06a80070566 0xcfc16d811b0c4a 0x33417f80370002) (w 0xd342c44007822a 0x3560c785b30ac6 0x11b440884470db5 0x10ea08ac14508de))) (q (q (w 0x89208dc62d0c0a 0x24e0fe88430126 0x34e06980c10065 0x48e051810b0365) (w 0x49631f816f0475 0x6ac093c68b0b2d 0x134c310822b0522 0xfac1f284ff08d6)) (q (w 0x3da096c77f079a 0x1044365412f8626 0x164c05e85828273 0x400a80648283) (w 0x51635582a68287 0xd8a0a6c1bb0a8d 0x56633c82ad0046 0x1b8a0afc1690011)))) (q (q (q (w 0x1e6c3cf41618832 0x5e605085d482df 0x169a0bdc17d0a8d 0x1e642d9417d8b96) (w 0x17942c8417d82fa 0x3d40d7417f8b26 0x22042c540f58362 0x96411641818b12)) (q (w 0x3da0c1c5370b4a 0x6e207bc05b117a 0x4a20c2c1130f4e 0x20cc0ac41298722) (w 0x2243b7418d8f3a 0x5940578804831f 0x11d20b2c2bb0cf6 0xf7c228802f071a))) (q (q (w 0x90c0f787b5089a 0xbe19f86150a3e 0x2cc1c383a10ab9 0x5c42c240b38162) (w 0x64607984cc82e3 0x132c32684810209 0x12741f482ab0a3e 0x4160f68311093e)) (q (w 0x19cc1b480130101 0x12419c80fb0cea 0xdac37e8611013e 0x41405081b3021a) (w 0x41c05880bb0172 0x10a42a388ab010a 0x2ac2c581eb059e 0xc3418a8533084a))))) (q (q (q (q (w 0x3c2c7838f0b0a 0x20607e80410096 0x3408082ab02dd 0x161407e88ab0472) (w 0x147c3ca885b064a 0x13d427b84d30c72 0xe3c04083cb09fe 0x155a040c0410b1e)) (q (w 0x1ce427340858082 0x1fc426180a106d6 0x127c27b81a90b8a 0x10b400d80f30a8e) (w 0x27e1c78259017a 0x151c02d81070aa5 0x27c1c780bd0852 0xce405080ec8173))) (q (q (w 0x9140e080cb098e 0x1684214854702ee 0xe3c12c80bd0172 0x28409e409f813e) (w 0x20404f80848173 0x138c42c40818a9e 0x3602d800d0c3a 0xa2042c0a70365)) (q (w 0xa618987fb0172 0x22ac04fc1c70235 0x29e2c6858501fa 0x6d205cc171008e) (w 0x16e405dc1610dfa 0x32c189809e8197 0x1d4a00dc05b0036 0x2ec2d282590322)))) (q (q (q (w 0x151c00d85a3038e 0x20405c800f085a 0x55c1af82268037 0x6d408e8117046a) (w 0xf2c1f0808c813f 0x27c2c7838f0272 0x162c0538547001e 0x1b842c2858d02e2)) (q (w 0x240c290408d87be 0x2f407e85b500ce 0x155c12c838f0052 0x2f41ef86e1013e) (w 0x37a014c00f011a 0x12e426f80f507d2 0x151c2f2805b0942 0x1e2014c08d0052))) (q (q (w 0x124c3a885c5031e 0x73c0e584d3064a 0x226433881630a4e 0x168c2d2813304b2) (w 0xfac42a40678b42 0x95411a854701d2 0x135408e809f081e 0xa42d1806700ee)) (q (w 0x2341ef86e1001e 0x6e2a780810036 0xb9c03c81cf03e5 0x127c11581750c2a) (w 0x17140ee809700a2 0x6c2a8402984b2 0x14632f81168037 0x1340eb82bf0085)))))) (q (q (q (q (q (w 0x1bf407182a7075e 0x1bbc02581650d66 0x20ec1204043867e 0x1824360838d06d6) (w 0x9434f4067867e 0xf7c03380a100ef 0x14cc02180b1085a 0x214097804f00a6)) (q (w 0x3f42c68171067e 0x87440a40438852 0x2bc0af83df0f6a 0xaec35983c3074a) (w 0x1440258085070e 0xc4c2b34051867e 0x284066807300ce 0x2c419f867501c2))) (q (q (w 0x19e1ef87b503de 0x20ec05784650d3d 0x10b41ef883900ce 0x10a419f808500a2) (w 0x90a021c01b0086 0x7bc22880b10962 0x19e2278449070e 0x219435986fd0135)) (q (w 0xa62039c33f0576 0x1e619f8455074e 0x1bf418882a9075d 0xaec35982cb0142) (w 0x1b22040c33f0716 0x7bc121824704b2 0x1e421283df089e 0x127c30a80f7067e)))) (q (q (q (w 0xcfc04080b10202 0x10c2a3854900b6 0x1a843da40438036 0x10942d0407380e6) (w 0x127c30a824502ee 0x124084408d8b0a 0xda40a280dd0026 0x404050804f0cea)) (q (w 0x14dc15b808d01fe 0x96403980b1045a 0x10a403c85470b4a 0x1bbc025858501fa) (w 0x147c4614013867e 0x40c004849f02d2 0x233405080af071a 0x3f405887d30576))) (q (q (w 0x151c32f87b48093 0x132c121886903de 0x40424f849d0c2a 0x169412c85a30092) (w 0x5a42d040498b0a 0x2bc2a380090056 0x2c43e982bb00a2 0x1e42d280850b0a)) (q (w 0x11d4264824280a3 0x19c22881ef071a 0xf7c44c8839089e 0x19e03c85a5067e) (w 0x11343418465044d 0x2840f7867506ca 0x124426080ff0486 0x151c43481a90996))))) (q (q (q (q (w 0x1240288067085a 0x168c03c85a504b2 0x3f419f80850026 0x154400d80430b0a) (w 0x6e0e4803a8027 0x85c0e480550405 0x10441cc834c8077 0x1260ad85468087)) (q (w 0x187a028c1a70ec9 0x176c2a34067834e 0x236412854680e7 0x151a04bc1a7119d) (w 0x69c008409b917e 0x2be0d3865c8023 0xb205cc1a70359 0x8fc2a3402d834e))) (q (q (w 0x3760d381888197 0x151a06fc0f90a8d 0x17dc2a340e18fd6 0x296052854681c7) (w 0x452063c0c70a8d 0x27c2a340ed834e 0x3ce0008064813f 0x2ee05d8079001d)) (q (w 0x3de089877d0309 0x6207cc00111fd 0x147403640f781ee 0x131c26085fb0996) (w 0x3de00080f680db 0x16942a081190535 0x3ee2bc88c50af2 0x36a020c0790081)))) (q (q (q (w 0x5740cd40db800e 0x19a031c0a900c6 0x49a051c0a303fe 0x1406d40fd8002) (w 0x40e1ac845c81b7 0x36e21583df01b5 0x131c03085fb0041 0x2d41b5835d007e)) (q (w 0x40c01181ef024a 0xf7c09f81170c6e 0x14215818b0012 0x70c0a340218002) (w 0x54c33181ab00ae 0x139c30980b4820b 0x164c2c1808b0112 0x185405a40898002))) (q (q (w 0x3fc47b849f011e 0x164c0a085830112 0xb3410540898002 0xdf403f83c90d8e) (w 0x173431e85fb0a12 0x22408284b70976 0xe3c077825d04b6 0x9c010859b0822)) (q (w 0x5042c9818b0012 0x16642cb80fd0b2a 0x4fc00280010b06 0x442010c42b01b6) (w 0xd7401f812d00c2 0x40c011812506d6 0x4fc0008455022e 0x62c004858d07be)))))))) (q (q (q (q (q (q (q (w 0x8341e4407f800a 0xc642fd851f0113 0x2fc288850b0636 0x22c1be408f886e) (w 0x15c24e860f01b2 0x22202bc0590f36 0x16627a851d041e 0x1642e6805701e9)) (q (w 0xf941f783ed028e 0x4841318261011e 0x1fc2c78411071e 0x16342c48587038e) (w 0x15e09f80010b16 0x16bc29e831d0259 0x217202cc13f0002 0xc741858539009e))) (q (q (w 0x4fc000812d061a 0xd5c09f805902ee 0xdac1ae803f00c2 0x8c0ff8009024a) (w 0x115408b86370206 0x36c02b83df000a 0x4fc01081c70856 0xc6430782d2809f)) (q (w 0x2f426582fd0636 0x1d4c12c8209004e 0x16dc00481670b52 0xac2ab40278b5e) (w 0x9c0bb817d027e 0xbfc0e3804f0316 0x8402b8005027e 0x182010c42b01b6)))) (q (q (q (w 0x8c092835d007e 0x1552013c1170206 0x174c09640218042 0x24092802706d6) (w 0x45c31b802303fe 0xac0e3857908aa 0x15b42bb85730aea 0x41ef80210ad6)) (q (w 0x8609f842b000a 0xedc2ae838d0191 0xffc294851d0086 0x12ac226859b08a2) (w 0x7fc463834507ba 0xae00280070012 0x45c01186790dad 0x3ba011c45507be))) (q (q (w 0x3ac1c6818d0066 0x504208837303ee 0x16642cb80fd0b36 0x8c09f80010b06) (w 0xfe06d842b0042 0x17c4266839d0d91 0xcc087812110d2 0x1a3c1c6818d08a2)) (q (w 0xdcc0fb815901d6 0x8c09f81c70002 0xfc06d842b0042 0x147422881a08087) (w 0x1304347838d0ace 0x9140ac80eb026a 0x9641b981f70a7e 0xba42d585b91126))))) (q (q (q (q (w 0x10c2c688a70b6a 0x8c09f80db007e 0x12d201fc42b0042 0x47c12c80e907ca) (w 0x71c0bb80230af2 0x15ac2b685770aea 0x10ac0008021007e 0x3dc07c8021827e)) (q (w 0x20aa010c4270042 0x2428d86f9004e 0x4fc0008097015a 0x1572011c0050042) (w 0x146c04380b10cc2 0x42c05680090a6a 0x166c01585930036 0x160c2cc85970b2a))) (q (q (w 0x14010813f0002 0x6e21583df0046 0x161c069838f0241 0x240358007097e) (w 0x4fc00085890b1e 0xf7c01180050042 0x61c2b340278856 0x2214434828f01aa)) (q (w 0x17ec26084cb0a3a 0x175432982430936 0x2c406080d303de 0x6c05684bf00ce) (w 0x24003802100d6 0x10ac1ef8023004e 0x28c000813f000a 0x109c010813f000a)))) (q (q (q (w 0x19c22386d6800f 0xdcc05681590d6e 0x1c010813f000a 0x1512002c143084e) (w 0x2c00080050026 0x5041a48592800f 0x6e00080050b22 0x1400080130015)) (q (w 0x86002854c8027 0x1fec19c81550b09 0xdac30785fb06ca 0x21a431784cb09a2) (w 0x1400086530066 0xf7c04f4023838e 0x92013c04701ce 0xae19f869f109a))) (q (q (w 0x2419c828b0135 0x60201fc0ad0cea 0xfc07080470162 0xe3c3fd84f50c1e) (w 0x142c2858f0b0e 0x1fec2ce40438246 0x175426185fb007e 0x29406980b10ca6)) (q (w 0x1400080090136 0x8ac32d403f815a 0x23405881ef04b2 0xc07080750aae) (w 0x3c0138043007e 0x2c00281230056 0x18ba013c007015a 0xf7c16b8033071a)))))) (q (q (q (q (q (w 0x940a2836b018a 0xcfc35382bb0d3e 0x12c056800100f2 0x2ec13b4025800a) (w 0x167410485a4807f 0x46a021c0050b0a 0xcec098804300aa 0x9401f8023010e)) (q (w 0x4056800b038e 0x15540028027000e 0x8740b540078aa2 0xcfc17687b51022) (w 0x1442683730056 0x3c03d4023800e 0x14c00d402583ee 0x15b42c885350b2e))) (q (q (w 0x1f7200dc0050002 0x14cc2c581d300a6 0x142b585850b0e 0x14dc24785a0804f) (w 0x130c0bc80288057 0x14f405e8095059e 0xa612c852f0a72 0x1d4c2ba80350995)) (q (w 0xac01481d3091e 0x13419c801b004e 0x27c36c804501f6 0x141b9800f004a) (w 0x1c02383df0dc2 0x235200dc5550046 0x37c03980090152 0x22013c12b00e2)))) (q (q (q (w 0x8c01380e501c2 0x1b62013c0070036 0xdcc00780ad116e 0x6c00280030053) (w 0x9a001c0070046 0xe0028003010a 0xe3424f80330739 0x114436c8101019a)) (q (w 0x134059859b0d5e 0x1e435380810532 0x16443ed8373067e 0x1400085830ada) (w 0x14cc18b80a68037 0x142c6856b0b0a 0x13436c40238006 0x141d08373067e))) (q (q (w 0x16fc0cc4027800e 0x1a9c01980a110d2 0x14000837300f2 0x127c01785b88057) (w 0x159c3ea88a300f2 0x1400081370106 0x15240138003000e 0x1c001801b0056)) (q (w 0x15b200dc545004e 0x14000858302fe 0x9401d8534804f 0x164401384a10972) (w 0x1400380010b32 0x8a013c01b0006 0x6c0038005004a 0x140124023804e))))) (q (q (q (q (w 0x60a015c01b000e 0x6d408d800500be 0x1c1b9800f008a 0xb2400d80270046) (w 0xc01587c90002 0x964006402f800a 0xbc0da85a30b72 0x1c1b9800f008a)) (q (w 0x6c0138023000a 0x4001802b0592 0x1143e4811a801b 0x15dc0e3800f004a) (w 0x6c013800d0ade 0xe0018005000e 0x1fb41eb812b0335 0x1a9c1b3800f0052))) (q (q (w 0x360028373015a 0xe0a18003000e 0x1e2a280150025 0x44c00c806911fd) (w 0x1e0018001000e 0xaea009c85b0005 0xe3c27e4015815a 0x162c2c78533059e)) (q (w 0x17ac44140198b0e 0x15f42d7401b82ce 0x8e2cf85b30a76 0x16b408c86c90251) (w 0xcfc03b40278ad2 0xc00286a1015a 0x21c00c4029800e 0xa407984250082)))) (q (q (q (w 0x16142c48003000e 0x14020402b800a 0xac009402f8006 0x7bc05c84be8057) (w 0x1b402e832f0162 0x21f429e8539059e 0x14f2019c259015a 0xcc0bb85a90f4a)) (q (w 0x964010801b0067 0x2c079842509c2 0xa4002802f0056 0xc0098007010e) (w 0xc21280870046 0xbc015800b01e6 0x6e00380050026 0x1b140b6836b01d9))) (q (q (w 0xc419c80b100fa 0xadc0048675097e 0x64031872b03d6 0x2ac07985850b0e) (w 0xa4017835b0ca6 0x1402584250036 0x4c00380ad0246 0x1b43d740198006)) (q (w 0x157c2d2859d0b42 0x5b400882268043 0x12fc01881eb00fa 0x18c39582b70012) (w 0x6401080270066 0x3cc056804b0246 0xd6c32980ab0016 0xa401780050026))))))) (q (q (q (q (q (w 0xc00384250036 0x35c001c007001a 0x1e0618002800b 0xa006c0d10005) (w 0x5ec001401183fa 0x6635a80028027 0xa00dc6970005 0x1f1c001402180a2)) (q (w 0x9e27d80028047 0xa014c83f0005 0xe4001402b8e92 0xc60578002805f) (w 0xa019c69b0005 0x33c0014035813a 0xde01b80028073 0xa01dc0cb0005))) (q (q (w 0xd1c001403f84da 0x7e00f80028083 0xa00bc0170005 0x374001401d803a) (w 0x1160cb80028087 0xa025c0f10005 0x1bc001404d81c6 0xf601e8002809f)) (q (w 0xa028c0910005 0x24c0014053818e 0x8d4126802a8007 0xf4463804c80ab) (w 0x15e02383df0026 0x67402480170299 0xec14380178012 0x8c46380290dc2)))) (q (q (q (w 0x15402b80390022 0xe6000804707be 0xf6009803d0099 0x95432988f50be5) (w 0xcc01480510162 0x640428339007a 0xe402383df0c6e 0x155401b82ff0022)) (q (w 0x10424a404990b6 0x4c00480530066 0x155c04280750672 0x1b8431b8019029e) (w 0x169c02383df0b5e 0x15400080390092 0x155401b82ff0022 0x13c00088ff10b6))) (q (q (w 0x6600f803c8027 0x5c01440338066 0x9409d8698802f 0xa1c00b803b06e6) (w 0xd540288099027e 0x401486e10c6e 0x4c019804707be 0x13c42d80110032)) (q (w 0x5e11580b68027 0x40405080b1007d 0x16c01b801310f6 0x14200cc0370026) (w 0x54414381b102e6 0xac001814b0292 0x5c001c0130042 0x128424e84b90996))))) (q (q (q (q (w 0xdc009805b0032 0x109405d854b0a8a 0xf7c01140178286 0x8ac0a8802a8043) (w 0x4c0e385dd035e 0x5e00b80208047 0x24357801d06cd 0x11941468255005e)) (q (w 0x1a8400180270456 0xdc009805b003e 0x127426584a10972 0x152c01185550032) (w 0xdc009805b002e 0x127426584a10972 0xe2a288ff0032 0xd54007832b0db1))) (q (q (w 0x3e00886a10f6a 0x127425c84cb0045 0x4c00c805b0942 0x3c2aa8545006e) (w 0xe001800b0286 0x12c36e86590085 0x2e00880350026 0x1600180050029)) (q (w 0x2e010800b0005 0x158c2d383371069 0xa4432984cd0bfa 0x71c05880070456) (w 0x2b42aa803f044a 0x155c01b80110026 0x142a580030016 0x11943c8400580ca)))) (q (q (w 0x241ef801d004e 0xc400d8225001a 0x440098045015a 0x140018425000f) (w 0x741b98790800b 0x2b4016801b0012 0x1c00880350026 0xda001c0050006)) (w 0x800305fe 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h59 h61 h76 h95 h115 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u60 := (R u63 (R u59 (R u51 Z3023 51) 59) 63)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u43 := (R u63 (R u59 (R u51 Z3035 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z3923 u12 12) u27 27) u76 76)
  have u107 := (R (R (R Z3929 u12 12) u43 43) u76 76)
  have u121 := (R (R (R Z3937 u12 12) u57 57) u76 76)
  have u124 := (R (R (R Z3938 u12 12) u60 60) u76 76)
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u121 Z1280 121),(R (R Z2724 u55 55) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,Z1547,Z3317,Z404⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3801,(R (R Z748 u31 31) u47 47)⟩,⟨Z1058,(R (R Z2302 u47 47) u61 61),Z4030,Z1058⟩⟩,⟨⟨Z139,(R u91 Z1381 91),(R Z2800 u114 114),Z139⟩,⟨Z512,(R u98 Z1735 98),Z3464,Z512⟩,⟨Z791,Z2041,Z3875,Z791⟩,⟨(R u82 Z1119 82),Z2359,Z4109,(R u82 Z1119 82)⟩⟩,⟨⟨Z247,(R (R Z1469 u31 31) u61 61),(R Z2911 u128 128),Z247⟩,⟨Z646,(R u98 Z1836 98),Z3589,Z646⟩,⟨(R Z828 u76 76),(R u107 Z2103 107),Z3917,(R Z828 u76 76)⟩,⟨Z1187,Z2380,Z1187,Z1187⟩⟩,⟨⟨Z330,Z1513,(R u124 Z3111 124),Z330⟩,⟨Z667,(R Z1901 u97 97),Z3686,Z667⟩,⟨(R u18 Z981 18),(R u107 Z2211 107),Z3951,(R u18 Z981 18)⟩,⟨Z1222,(R u59 (R u51 Z2596 51) 59),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1302 18),(R u119 Z2738 119),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z420 1),Z1606,Z3325,(R u1 Z420 1)⟩,⟨Z755,(R u119 Z1987 119),Z3826,Z755⟩,⟨(R Z1072 u81 81),(R (R Z2326 u111 111) u125 125),Z4056,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u127 (R u119 Z2841 119) 127),(R u1 Z195 1)⟩,⟨(R u91 Z555 91),Z1746,Z3491,(R u91 Z555 91)⟩,⟨Z806,Z2046,Z3881,Z806⟩,⟨Z1132,Z2364,Z4128,Z1132⟩⟩,⟨⟨Z288,Z1490,(R (R (R u121 Z2959 121) u123 123) u125 125),Z288⟩,⟨Z651,(R u98 Z1841 98),Z3596,Z651⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),(R (R Z3924 u12 12) u76 76),(R u82 Z906 82)⟩,⟨Z1192,(R (R Z2458 u47 47) u64 64),Z1192,Z1192⟩⟩,⟨⟨Z340,Z1528,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z340⟩,⟨Z694,(R u34 Z1918 34),Z3733,Z694⟩,⟨(R u82 Z1000 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3960,(R u82 Z1000 82)⟩,⟨Z1226,(R u59 (R u51 Z2614 51) 59),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1319 82),Z2755,(R u65 Z117 65)⟩,⟨(R u65 Z441 65),(R (R Z1631 u31 31) u64 64),Z3337,(R u65 Z441 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2016,Z3831,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2333,Z4067,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1425 91),(R u119 (R Z2855 u115 115) 119),(R u65 Z225 65)⟩,⟨Z618,(R u107 Z1790 107),Z3517,Z618⟩,⟨Z813,Z2054,Z3900,Z813⟩,⟨(R (R Z1155 u31 31) u55 55),Z2370,Z4137,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R (R Z1497 u95 95) u125 125),Z2965,Z308⟩,⟨Z656,(R Z1874 u33 33),Z3618,Z656⟩,⟨Z917,(R u98 Z2145 98),(R (R Z3931 u12 12) u76 76),Z917⟩,⟨Z1201,Z2474,Z1201,Z1201⟩⟩,⟨⟨Z344,Z1534,(R (R Z3198 u61 61) u64 64),Z344⟩,⟨Z707,(R u98 Z1937 98),Z3741,Z707⟩,⟨(R u82 Z1012 82),(R u107 Z2254 107),Z3971,(R u82 Z1012 82)⟩,⟨Z1241,(R u124 Z2690 124),Z1241,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2787,(R u65 Z127 65)⟩,⟨(R u65 Z449 65),(R (R Z1655 u95 95) u128 128),Z3451,(R u65 Z449 65)⟩,⟨Z781,Z2025,Z3854,Z781⟩,⟨(R u82 Z1107 82),Z2345,Z4075,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u124 Z1438 124),(R (R Z2883 u55 55) u64 64),(R u65 Z237 65)⟩,⟨Z631,(R u98 Z1826 98),Z3540,Z631⟩,⟨Z823,Z2064,Z3908,Z823⟩,⟨(R u119 Z1168 119),Z2376,Z4164,(R u119 Z1168 119)⟩⟩,⟨⟨Z317,Z1504,(R u124 (R u121 Z2995 121) 124),Z317⟩,⟨Z663,Z1887,Z3641,Z663⟩,⟨(R u91 Z951 91),(R u98 Z2157 98),Z3940,(R u91 Z951 91)⟩,⟨Z1213,(R (R Z2485 u111 111) u128 128),Z1213,Z1213⟩⟩,⟨⟨Z353,Z1539,(R (R Z3224 u125 125) u128 128),Z353⟩,⟨Z720,(R u98 Z1949 98),Z3761,Z720⟩,⟨(R Z1046 u17 17),(R u124 Z2266 124),Z3980,(R Z1046 u17 17)⟩,⟨(R u121 Z1268 121),Z2700,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R (R Z2726 u55 55) u61 61),(R u65 Z24 65)⟩,⟨Z405,Z1548,Z3318,Z405⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1982 u47 47) u55 55),Z3808,(R (R Z749 u31 31) u47 47)⟩,⟨Z1059,Z2309,Z4050,Z1059⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2802 u114 114),(R (R Z191 u66 66) u76 76)⟩,⟨(R u91 Z550 91),(R u98 Z1736 98),Z3465,(R u91 Z550 91)⟩,⟨Z793,Z2042,Z3877,Z793⟩,⟨(R u82 Z1120 82),Z2361,Z4110,(R u82 Z1120 82)⟩⟩,⟨⟨Z275,(R (R Z1470 u31 31) u61 61),(R u121 Z2946 121),Z275⟩,⟨Z647,(R u98 Z1837 98),Z3591,Z647⟩,⟨(R Z829 u76 76),(R u121 (R u107 Z2106 107) 121),(R (R Z3918 u12 12) u76 76),(R Z829 u76 76)⟩,⟨Z1189,Z2381,Z1189,Z1189⟩⟩,⟨⟨Z331,Z1515,(R u124 Z3112 124),Z331⟩,⟨Z668,(R Z1904 u97 97),Z3688,Z668⟩,⟨(R u82 Z997 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3952,(R u82 Z997 82)⟩,⟨Z1223,(R u59 (R u51 Z2602 51) 59),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1303 18),(R u119 Z2739 119),(R u1 Z99 1)⟩,⟨(R u1 Z421 1),(R (R Z1628 u31 31) u64 64),Z3328,(R u1 Z421 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2006 u111 111),Z3827,(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1074 u81 81),(R (R Z2328 u111 111) u125 125),Z4060,(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),Z1394,(R u127 (R u119 Z2846 119) 127),(R u1 Z205 1)⟩,⟨(R u107 Z556 107),(R u51 Z1765 51),Z3493,(R u107 Z556 107)⟩,⟨Z807,Z2051,(R (R Z3895 u12 12) u76 76),Z807⟩,⟨(R (R Z1151 u31 31) u55 55),Z2367,Z4129,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z289,(R Z1494 u95 95),(R (R (R u121 Z2960 121) u123 123) u125 125),Z289⟩,⟨Z652,Z1852,Z3614,Z652⟩,⟨(R u82 Z907 82),(R u34 Z2131 34),(R (R Z3925 u12 12) u76 76),(R u82 Z907 82)⟩,⟨Z1197,(R (R Z2459 u47 47) u64 64),Z1197,Z1197⟩⟩,⟨⟨Z341,Z1529,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z341⟩,⟨Z695,(R u34 Z1922 34),Z3735,Z695⟩,⟨(R u82 Z1009 82),Z2223,Z3965,(R u82 Z1009 82)⟩,⟨Z1227,Z2647,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1323 82),Z2761,(R u65 Z118 65)⟩,⟨(R u65 Z443 65),Z1646,Z3339,(R u65 Z443 65)⟩,⟨Z777,Z2019,Z3832,Z777⟩,⟨(R u18 Z1088 18),Z2339,Z4069,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 (R u91 Z1427 91) 124),Z2859,(R u65 Z227 65)⟩,⟨Z621,(R (R Z1795 u97 97) u115 115),Z3521,Z621⟩,⟨Z817,Z2055,Z3902,Z817⟩,⟨Z1156,Z2371,Z4140,Z1156⟩⟩,⟨⟨Z309,(R (R Z1499 u95 95) u125 125),(R (R (R Z2989 u50 50) u57 57) u60 60),Z309⟩,⟨Z658,(R Z1875 u33 33),Z3619,Z658⟩,⟨(R u51 Z924 51),(R u98 Z2148 98),(R (R Z3935 u12 12) u76 76),(R u51 Z924 51)⟩,⟨Z1202,Z2479,Z1202,Z1202⟩⟩,⟨⟨Z347,Z1535,(R (R Z3199 u61 61) u64 64),Z347⟩,⟨Z711,(R u98 Z1942 98),Z3756,Z711⟩,⟨Z1023,(R u124 (R u107 Z2255 107) 124),Z3972,Z1023⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R u124 Z2691 124),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u91 Z1369 91),Z2793,(R u65 Z128 65)⟩,⟨(R u65 Z450 65),(R (R Z1656 u95 95) u128 128),Z3456,(R u65 Z450 65)⟩,⟨Z785,Z2028,Z3866,Z785⟩,⟨(R u82 Z1109 82),Z2356,Z4078,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1447,(R (R Z2884 u55 55) u64 64),(R u65 Z238 65)⟩,⟨Z633,(R u98 Z1827 98),Z3542,Z633⟩,⟨(R Z824 u76 76),(R (R (R Z2088 u33 33) u43 43) u57 57),Z3909,(R Z824 u76 76)⟩,⟨(R Z1176 u95 95),Z2377,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z320,Z1507,(R u121 Z2997 121),Z320⟩,⟨Z664,Z1893,Z3661,Z664⟩,⟨(R u91 Z960 91),(R u98 Z2160 98),Z3945,(R u91 Z960 91)⟩,⟨Z1214,(R (R Z2486 u111 111) u128 128),Z1214,Z1214⟩⟩,⟨⟨Z377,Z1540,(R (R Z3225 u125 125) u128 128),Z377⟩,⟨Z722,(R u98 Z1950 98),Z3762,Z722⟩,⟨(R Z1048 u17 17),(R (R Z2297 u47 47) u61 61),Z4019,(R Z1048 u17 17)⟩,⟨(R u91 Z1273 91),Z2710,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),(R u119 Z2727 119),(R u65 Z25 65)⟩,⟨(R u1 Z408 1),Z1551,Z3321,(R u1 Z408 1)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1983 u47 47) u55 55),Z3813,(R (R Z750 u31 31) u47 47)⟩,⟨Z1063,(R (R Z2323 u111 111) u125 125),Z4053,Z1063⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R (R u91 Z1390 91) u95 95) u123 123),(R u127 (R u119 Z2834 119) 127),(R (R Z193 u66 66) u76 76)⟩,⟨(R u107 Z551 107),(R u98 Z1739 98),Z3467,(R u107 Z551 107)⟩,⟨Z797,Z2044,Z3878,Z797⟩,⟨Z1126,Z2362,Z4113,Z1126⟩⟩,⟨⟨Z276,(R (R Z1471 u31 31) u61 61),(R u121 Z2947 121),Z276⟩,⟨Z648,(R u98 Z1839 98),Z3594,Z648⟩,⟨(R u18 Z894 18),(R u121 Z2109 121),(R (R Z3919 u12 12) u76 76),(R u18 Z894 18)⟩,⟨Z1190,Z2435,Z1190,Z1190⟩⟩,⟨⟨Z333,Z1516,(R u124 Z3113 124),Z333⟩,⟨Z669,Z1905,Z3697,Z669⟩,⟨(R u82 Z998 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3956,(R u82 Z998 82)⟩,⟨Z1224,(R u59 (R u51 Z2603 51) 59),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),(R Z2751 u125 125),(R u1 Z102 1)⟩,⟨(R u1 Z423 1),(R (R Z1629 u31 31) u64 64),Z3331,(R u1 Z423 1)⟩,⟨(R (R Z774 u95 95) u111 111),Z2011,Z3829,(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1075 u81 81),Z2329,Z4061,(R Z1075 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u91 Z1421 91),(R u127 (R u119 Z2847 119) 127),(R u1 Z211 1)⟩,⟨(R u107 (R u91 Z557 91) 107),(R u107 Z1777 107),Z3495,(R u107 (R u91 Z557 91) 107)⟩,⟨Z811,Z2052,Z3896,Z811⟩,⟨(R (R Z1153 u31 31) u55 55),Z2368,Z4132,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1495 u95 95) u125 125),(R (R (R u121 Z2961 121) u123 123) u125 125),(R Z296 u66 66)⟩,⟨Z653,Z1860,Z3615,Z653⟩,⟨(R u82 Z910 82),(R u34 Z2132 34),(R (R Z3928 u12 12) u76 76),(R u82 Z910 82)⟩,⟨Z1198,(R (R Z2460 u47 47) u64 64),Z1198,Z1198⟩⟩,⟨⟨Z342,Z1530,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z342⟩,⟨Z700,(R u98 Z1932 98),Z3738,Z700⟩,⟨(R u82 Z1010 82),(R u107 Z2250 107),Z3966,(R u82 Z1010 82)⟩,⟨Z1231,(R u51 Z2653 51),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),Z2762,(R u65 Z125 65)⟩,⟨(R u65 Z446 65),(R Z1653 u95 95),Z3341,(R u65 Z446 65)⟩,⟨Z779,Z2020,Z3848,Z779⟩,⟨(R u18 Z1089 18),Z2341,Z4070,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u124 (R u91 Z1429 91) 124),(R (R Z2880 u55 55) u64 64),(R u65 Z231 65)⟩,⟨Z622,(R u34 Z1810 34),Z3536,Z622⟩,⟨Z818,Z2056,Z3903,Z818⟩,⟨(R u119 Z1162 119),Z2374,Z4158,(R u119 Z1162 119)⟩⟩,⟨⟨Z310,Z1500,(R u124 (R u121 Z2992 121) 124),Z310⟩,⟨Z659,Z1882,Z3632,Z659⟩,⟨(R u51 Z936 51),(R u98 Z2151 98),(R (R Z3936 u12 12) u76 76),(R u51 Z936 51)⟩,⟨Z1210,(R (R Z2482 u111 111) u128 128),Z1210,Z1210⟩⟩,⟨⟨Z350,Z1536,(R (R Z3200 u61 61) u64 64),Z350⟩,⟨Z713,(R u98 Z1943 98),Z3758,Z713⟩,⟨Z1032,(R u124 (R u107 Z2257 107) 124),Z3976,Z1032⟩,⟨(R u91 Z1262 91),(R u124 Z2693 124),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u91 Z1370 91),Z2794,(R u65 Z129 65)⟩,⟨(R u65 Z452 65),(R (R Z1657 u95 95) u128 128),Z3460,(R u65 Z452 65)⟩,⟨Z786,Z2031,Z3873,Z786⟩,⟨(R u82 Z1113 82),Z2357,Z4104,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1455,(R u119 Z2891 119),(R u65 Z239 65)⟩,⟨Z634,(R u98 Z1828 98),Z3543,Z634⟩,⟨(R Z825 u76 76),(R u121 (R u107 Z2093 107) 121),Z3913,(R Z825 u76 76)⟩,⟨Z1182,Z2378,Z1182,Z1182⟩⟩,⟨⟨Z328,Z1509,(R u124 Z3003 124),Z328⟩,⟨Z665,Z1894,Z3680,Z665⟩,⟨(R (R Z966 u81 81) u115 115),(R u107 Z2198 107),Z3946,(R (R Z966 u81 81) u115 115)⟩,⟨Z1216,Z2488,Z1216,Z1216⟩⟩,⟨⟨Z402,Z1541,(R (R Z3226 u125 125) u128 128),Z402⟩,⟨Z724,Z1955,Z3763,Z724⟩,⟨Z1051,(R (R Z2299 u47 47) u61 61),Z4022,Z1051⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2721 u55 55) u61 61),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1299 18),(R u119 Z2730 119),(R u65 Z28 65)⟩,⟨(R u1 Z417 1),Z1552,Z3324,(R u1 Z417 1)⟩,⟨Z751,(R (R Z1984 u47 47) u55 55),Z3816,Z751⟩,⟨Z1069,(R (R Z2325 u111 111) u125 125),Z4055,Z1069⟩⟩,⟨⟨Z194,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u127 (R u119 Z2840 119) 127),Z194⟩,⟨(R u107 (R u91 Z554 91) 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3488,(R u107 (R u91 Z554 91) 107)⟩,⟨Z805,Z2045,Z3879,Z805⟩,⟨Z1129,Z2363,Z4124,Z1129⟩⟩,⟨⟨Z281,(R (R Z1473 u31 31) u61 61),(R u121 Z2948 121),Z281⟩,⟨Z650,(R u98 Z1840 98),Z3595,Z650⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2119 34),(R (R Z3922 u12 12) u76 76),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1191,(R (R Z2456 u47 47) u64 64),Z1191,Z1191⟩⟩,⟨⟨Z334,Z1527,(R u124 Z3117 124),Z334⟩,⟨Z670,(R u34 Z1917 34),Z3703,Z670⟩,⟨(R u82 Z999 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3957,(R u82 Z999 82)⟩,⟨Z1225,(R u59 (R u51 Z2608 51) 59),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),Z2753,(R u65 Z115 65)⟩,⟨(R u1 Z426 1),(R (R Z1630 u31 31) u64 64),Z3335,(R u1 Z426 1)⟩,⟨(R (R Z775 u95 95) u111 111),Z2013,Z3830,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),Z2332,Z4064,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u124 (R u91 Z1424 91) 124),(R u127 (R u119 Z2852 119) 127),(R u1 Z213 1)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u107 Z1781 107),Z3496,(R u107 (R u91 Z558 91) 107)⟩,⟨Z812,Z2053,Z3897,Z812⟩,⟨(R (R Z1154 u31 31) u55 55),Z2369,Z4136,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R (R Z1496 u95 95) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125),Z300⟩,⟨Z654,Z1866,Z3617,Z654⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2137 34),(R (R Z3930 u12 12) u76 76),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1200,(R Z2461 u64 64),Z1200,Z1200⟩⟩,⟨⟨Z343,Z1532,(R (R u124 (R Z3122 u123 123) 124) u128 128),Z343⟩,⟨Z701,(R u98 Z1936 98),Z3739,Z701⟩,⟨(R u82 Z1011 82),(R u124 (R u107 Z2252 107) 124),Z3969,(R u82 Z1011 82)⟩,⟨Z1235,(R u51 Z2654 51),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),(R Z2776 u50 50),(R u65 Z126 65)⟩,⟨(R u65 Z447 65),(R (R Z1654 u95 95) u128 128),Z3395,(R u65 Z447 65)⟩,⟨Z780,Z2021,Z3849,Z780⟩,⟨(R u82 Z1103 82),Z2343,Z4074,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z1433 124),(R (R Z2881 u55 55) u64 64),(R u65 Z232 65)⟩,⟨Z628,(R u34 Z1813 34),Z3538,Z628⟩,⟨Z819,Z2057,Z3906,Z819⟩,⟨Z1167,Z2375,Z4161,Z1167⟩⟩,⟨⟨Z314,Z1503,(R u124 (R u121 Z2994 121) 124),Z314⟩,⟨Z660,Z1886,Z3639,Z660⟩,⟨(R u91 Z948 91),(R u98 Z2154 98),(R (R Z3939 u12 12) u76 76),(R u91 Z948 91)⟩,⟨Z1211,(R (R Z2484 u111 111) u128 128),Z1211,Z1211⟩⟩,⟨⟨Z351,Z1538,(R (R Z3201 u61 61) u64 64),Z351⟩,⟨Z719,(R u98 Z1948 98),Z3759,Z719⟩,⟨Z1038,(R u124 Z2261 124),Z3977,Z1038⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2696 u114 114) u115 115),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u91 Z1375 91),Z2795,(R u65 Z130 65)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3462,(R (R Z509 u66 66) u76 76)⟩,⟨Z787,Z2039,Z3874,Z787⟩,⟨(R u82 Z1115 82),Z2358,Z4105,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,(R Z1468 u31 31),(R u119 Z2892 119),Z244⟩,⟨Z645,(R u98 Z1829 98),Z3553,Z645⟩,⟨(R Z826 u76 76),(R u121 (R u107 Z2102 107) 121),Z3914,(R Z826 u76 76)⟩,⟨Z1184,Z2379,Z1184,Z1184⟩⟩,⟨⟨Z329,Z1510,(R u124 Z3004 124),Z329⟩,⟨Z666,Z1898,Z3684,Z666⟩,⟨(R u18 Z972 18),(R u107 Z2200 107),Z3949,(R u18 Z972 18)⟩,⟨Z1217,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z1217,Z1217⟩⟩,⟨⟨Z403,Z1542,(R (R Z3227 u125 125) u128 128),Z403⟩,⟨(R (R Z747 u31 31) u47 47),Z1958,Z3764,(R (R Z747 u31 31) u47 47)⟩,⟨Z1052,(R (R Z2300 u47 47) u61 61),Z4025,Z1052⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2722 u55 55) u61 61),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
