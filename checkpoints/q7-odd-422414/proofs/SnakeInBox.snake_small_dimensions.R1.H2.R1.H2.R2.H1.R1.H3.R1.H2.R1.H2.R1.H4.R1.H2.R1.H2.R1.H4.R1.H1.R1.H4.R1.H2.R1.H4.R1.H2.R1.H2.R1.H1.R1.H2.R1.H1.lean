import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2209313 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1035941177416278150) (lf 1666395641519816754) (lf 141838208024582)) (node (lf 10403111059) (lf 12470512451469814947858) (lf 3227907) (lf 10403111059)) (node (lf 7046832169) (lf 68725718605909) (lf 3318163) (lf 7046832169)) (node (lf 12416622741) (lf 127558852821158) (lf 128653330300956) (lf 12416622741))) (node (node (lf 13355901063) (lf 12175256455500821782538) (lf 13724936103172250435636) (lf 13355901063)) (node (lf 1269787) (lf 7852466261) (lf 3178789) (lf 1269787)) (node (lf 128654404575370) (lf 123709890863261) (lf 3375473) (lf 128654404575370)) (node (lf 136351858458792) (lf 136905372803241) (lf 128657491050586) (lf 136351858458792))) (node (node (lf 13624369291) (lf 5436448843) (lf 13872528070710125199416) (lf 13624369291)) (node (lf 8117414157133615890572) (lf 118211594469526) (lf 3473723) (lf 8117414157133615890572)) (node (lf 3288653839) (lf 6376054863) (lf 3359103) (lf 3288653839)) (node (lf 16980091037) (lf 129207784521898) (lf 138554169589866) (lf 16980091037))) (node (node (lf 113809185431691) (lf 13893189830) (lf 139104664527037) (lf 113809185431691)) (node (lf 15100813457) (lf 1794139) (lf 3440975) (lf 15100813457)) (node (lf 1466419) (lf 63229100089443) (lf 138548129792016) (lf 1466419)) (node (lf 1630279) (lf 1080994218401956012) (lf 1630279) (lf 1630279)))) (node (node (node (lf 9799024774) (lf 5973352521) (lf 134706483716275) (lf 9799024774)) (node (lf 14161240211) (lf 133605361361107) (lf 3350935) (lf 14161240211)) (node (lf 15637749927) (lf 123709890978005) (lf 3162467) (lf 15637749927)) (node (lf 3825623063) (lf 66528037642343) (lf 117661569302606) (lf 3825623063))) (node (node (lf 110512261177481) (lf 129206509478091) (lf 139104664576213) (lf 110512261177481)) (node (lf 221203) (lf 14832836821) (lf 3440943) (lf 221203)) (node (lf 7315234859) (lf 9298167940976811344076) (lf 3424627) (lf 7315234859)) (node (lf 172627352502298) (lf 1117024664621220008) (lf 126458870415456) (lf 172627352502298))) (node (node (lf 112709673787531) (lf 14832738507) (lf 136905641238713) (lf 112709673787531)) (node (lf 1812127759) (lf 66526963769431) (lf 3309885) (lf 1812127759)) (node (lf 166029477330958) (lf 53332555735073) (lf 3473791) (lf 166029477330958)) (node (lf 1548465) (lf 68726792478765) (lf 1548465) (lf 1548465))) (node (node (lf 113259362508934) (lf 113813011087502) (lf 139104597278908) (lf 113259362508934)) (node (lf 1482925) (lf 12765570287955624935450) (lf 3277139) (lf 1482925)) (node (lf 133602810945683) (lf 133606435250403) (lf 1785946) (lf 133602810945683)) (node (lf 12027664488512367419398) (lf 13577380161132188991568) (lf 12027664488512367419398) (lf 12027664488512367419398)))) (node (node (node (lf 9597689991) (lf 15638143177) (lf 133605831098546) (lf 9597689991)) (node (lf 1237015) (lf 133605361344659) (lf 3547567) (lf 1237015)) (node (lf 15637881001) (lf 139103053766869) (lf 3457383) (lf 15637881001)) (node (lf 170428060712982) (lf 66528037642281) (lf 128656685744206) (lf 170428060712982))) (node (node (lf 2885804043) (lf 129207314800843) (lf 139104664330421) (lf 2885804043)) (node (lf 120407060603027) (lf 12617996333166656897046) (lf 3178801) (lf 120407060603027)) (node (lf 11879686315) (lf 9298154428528259072156) (lf 3375481) (lf 11879686315)) (node (lf 8389107765) (lf 1630362445917274154) (lf 136354475212896) (lf 8389107765))) (node (node (lf 1171471) (lf 1062970472097464460) (lf 136905573990584) (lf 1171471)) (node (lf 1288081172219478030) (lf 136903762043093) (lf 3195205) (lf 1288081172219478030)) (node (lf 7583703081) (lf 106390194929471084095471648) (lf 85771570872336) (lf 7583703081)) (node (lf 1450145) (lf 139104396091627) (lf 1450145) (lf 1450145))) (node (node (lf 792721505079378060) (lf 53331750412305) (lf 8658067569) (lf 792721505079378060)) (node (lf 319495) (lf 120960977617098) (lf 3490135) (lf 319495)) (node (lf 3825639475) (lf 1892455) (lf 1966192) (lf 3825639475)) (node (lf 127007486189767) (lf 132507057856689) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 10134610055) (lf 1663051) (lf 66528306159669) (lf 10134610055)) (node (lf 712727) (lf 5973385299) (lf 3440927) (lf 712727)) (node (lf 7181017131) (lf 139103053766813) (lf 3441003) (lf 7181017131)) (node (lf 8120639529) (lf 132506789404841) (lf 119861129461846) (lf 8120639529))) (node (node (lf 11476770955) (lf 981897982156300426) (lf 1135043461982617780) (lf 11476770955)) (node (lf 121508719730829) (lf 119311441748119) (lf 3309881) (lf 121508719730829)) (node (lf 12684992653) (lf 794719) (lf 3219847) (lf 12684992653)) (node (lf 12685058205) (lf 129758144512202) (lf 136354877866086) (lf 12685058205))) (node (node (lf 122891) (lf 12322848423588720623630) (lf 14020102025498824900668) (lf 122891)) (node (lf 6509830161) (lf 136904298930389) (lf 3211591) (lf 6509830161)) (node (lf 16174686381) (lf 123709823844512) (lf 126453501706256) (lf 16174686381)) (node (lf 1679561) (lf 139104127639725) (lf 1679561) (lf 1679561))) (node (node (lf 5570256915) (lf 1728595) (lf 8657969249) (lf 5570256915)) (node (lf 1384489) (lf 1810525) (lf 3473755) (lf 1384489)) (node (lf 12416622771) (lf 1612345298024710182) (lf 113260167282716) (lf 12416622771)) (node (lf 127007486173319) (lf 16175136944) (lf 127007486173319) (lf 127007486173319))))) (node (node (node (node (lf 1138823) (lf 1035945575462789254) (lf 1666395641519685682) (lf 1138823)) (node (lf 12013723795) (lf 12470512453668838203410) (lf 3260675) (lf 12013723795)) (node (lf 7046897705) (lf 68725718605853) (lf 3375457) (lf 7046897705)) (node (lf 16443187381) (lf 127558852591782) (lf 131951865233436) (lf 16443187381))) (node (node (lf 13356032135) (lf 12175328513094859710474) (lf 139104933028083) (lf 13356032135)) (node (lf 237595) (lf 14564368595) (lf 3309861) (lf 237595)) (node (lf 1417261) (lf 139103322218653) (lf 3482023) (lf 1417261)) (node (lf 4093992987) (lf 132506789159081) (lf 131956025983066) (lf 4093992987))) (node (node (lf 13624500363) (lf 6241755211) (lf 13872528070710125068344) (lf 13624500363)) (node (lf 2214813719) (lf 1777753) (lf 3506491) (lf 2214813719)) (node (lf 2886000655) (lf 778327) (lf 3383707) (lf 2886000655)) (node (lf 139100905906333) (lf 1941613) (lf 136355548954736) (lf 139100905906333))) (node (node (lf 113809185431687) (lf 113813011087502) (lf 139104127525053) (lf 113809185431687)) (node (lf 160532187676712) (lf 50033349713947) (lf 3457359) (lf 160532187676712)) (node (lf 434227) (lf 194620672491619) (lf 1277980) (lf 434227)) (node (lf 47834058006599) (lf 1135037413930401964) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1543626759) (lf 14564270279) (lf 134156727894226) (lf 1543626759)) (node (lf 14161436819) (lf 133605361377491) (lf 3449251) (lf 14161436819)) (node (lf 12416589993) (lf 123709890977997) (lf 3309923) (lf 12416589993)) (node (lf 3422871575) (lf 66527500755017) (lf 119860592590926) (lf 3422871575))) (node (node (lf 109962438189190) (lf 113813212455051) (lf 139104664576181) (lf 109962438189190)) (node (lf 6107127827) (lf 16443449557) (lf 3457327) (lf 6107127827)) (node (lf 4094042157) (lf 8265136760400524181660) (lf 3309941) (lf 4094042157)) (node (lf 172627352436762) (lf 1925227) (lf 128657893703776) (lf 172627352436762))) (node (node (lf 95118293082253) (lf 15906480331) (lf 136904835801273) (lf 95118293082253)) (node (lf 1288081172622163990) (lf 66526963769429) (lf 3350935) (lf 1288081172622163990)) (node (lf 166029074677774) (lf 53332287299617) (lf 3506559) (lf 166029074677774)) (node (lf 1548449) (lf 68727060930637) (lf 1548449) (lf 1548449))) (node (node (lf 113259295359110) (lf 53331750412365) (lf 139104060407996) (lf 113259295359110)) (node (lf 12081004712) (lf 121510733439179) (lf 3342675) (lf 12081004712)) (node (lf 12081062034) (lf 15705358563) (lf 1835104) (lf 12081062034)) (node (lf 12027736546106405347334) (lf 13577380161132188991536) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 10134560903) (lf 14564270217) (lf 2007157) (lf 10134560903)) (node (lf 188435) (lf 981902380739747986) (lf 3383707) (lf 188435)) (node (lf 15637749897) (lf 121510733455517) (lf 3178857) (lf 15637749897)) (node (lf 170427658059798) (lf 13282196226605859799080) (lf 131955220676686) (lf 170427658059798))) (node (node (lf 5033287691) (lf 120410416439435) (lf 1135043461982863540) (lf 5033287691)) (node (lf 120407060603019) (lf 12617996333166656798742) (lf 3424567) (lf 120407060603019)) (node (lf 12684992683) (lf 9298167940976408625308) (lf 3408249) (lf 12684992683)) (node (lf 8389107757) (lf 1630361895557480490) (lf 138553498501216) (lf 8389107757))) (node (node (lf 139279) (lf 1695823) (lf 136904768684216) (lf 139279)) (node (lf 1318945) (lf 123709622509769) (lf 3227973) (lf 1318945)) (node (lf 7583703057) (lf 106390194929471083827036192) (lf 113259361976336) (lf 7583703057)) (node (lf 103366442483872) (lf 132507057873101) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 792721505079378056) (lf 62127843434513) (lf 8658067553) (lf 792721505079378056)) (node (lf 843815) (lf 120960977617050) (lf 3539287) (lf 843815)) (node (lf 4094107701) (lf 1612345848116297798) (lf 1982578) (lf 4094107701)) (node (lf 127008023060679) (lf 16175169768) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 11208351879) (lf 58829174317131) (lf 68727597867093) (lf 11208351879)) (node (lf 10134634630) (lf 6241820755) (lf 3473695) (lf 10134634630)) (node (lf 352267) (lf 139103322218709) (lf 3457387) (lf 352267)) (node (lf 1405189058262892584) (lf 136904835915977) (lf 123159664394326) (lf 1405189058262892584))) (node (node (lf 10403045515) (lf 1053955576194228362) (lf 2039929) (lf 10403045515)) (node (lf 6936696433977169445004) (lf 118761685926086) (lf 3359035) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 6376087639) (lf 3375485) (lf 15906349229)) (node (lf 16980091061) (lf 129758144512170) (lf 138553901154406) (lf 16980091061))) (node (node (lf 122887) (lf 12322848423588720590862) (lf 14020102025498824769596) (lf 122887)) (node (lf 10805813393) (lf 136904298930377) (lf 3342663) (lf 10805813393)) (node (lf 11879653521) (lf 15101296800) (lf 128652524994576) (lf 11879653521)) (node (lf 1745097) (lf 139104396091597) (lf 1745097) (lf 1745097))) (node (node (lf 10134659219) (lf 63228026200147) (lf 3162371) (lf 10134659219)) (node (lf 3288670247) (lf 53332555817037) (lf 3490139) (lf 3288670247)) (node (lf 12685058227) (lf 128108608643271) (lf 119857237147676) (lf 12685058227)) (node (lf 127008023044231) (lf 132506990739632) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1204359) (lf 5436416071) (lf 1666395090623021106) (lf 1204359)) (node (lf 14161207443) (lf 120410953392339) (lf 3293443) (lf 14161207443)) (node (lf 11879653543) (lf 68725718556701) (lf 3490145) (lf 11879653543)) (node (lf 16443220149) (lf 127008761233574) (lf 136349911810076) (lf 16443220149))) (node (node (lf 7305658333200028598407) (lf 12175328519691929477130) (lf 136905641320661) (lf 7305658333200028598407)) (node (lf 6107144219) (lf 14832804051) (lf 3326245) (lf 6107144219)) (node (lf 3288703019) (lf 139103053717661) (lf 3539313) (lf 3288703019)) (node (lf 3422904347) (lf 1080992019110232232) (lf 136354072559706) (lf 3422904347))) (node (node (lf 7453250302387237781643) (lf 6241787981) (lf 13872528070709319761976) (lf 7453250302387237781643)) (node (lf 2214813711) (lf 53332287348821) (lf 3522875) (lf 2214813711)) (node (lf 166029477363750) (lf 778319) (lf 3408255) (lf 166029477363750)) (node (lf 1135011022027194524) (lf 68727060930667) (lf 138554572243056) (lf 1135011022027194524))) (node (node (lf 79174434898054) (lf 13893189774) (lf 139104597410012) (lf 79174434898054)) (node (lf 1417385) (lf 12765570287955625001034) (lf 3490127) (lf 1417385)) (node (lf 417811) (lf 194621209362531) (lf 1687630) (lf 417811)) (node (lf 56630151028807) (lf 1135039063399170220) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 2617368583) (lf 15638012103) (lf 134156727894194) (lf 2617368583)) (node (lf 7748434236364146507923) (lf 120410953375891) (lf 3482023) (lf 7748434236364146507923)) (node (lf 15637815465) (lf 139103322218715) (lf 3342691) (lf 15637815465)) (node (lf 170428060811302) (lf 66527500754985) (lf 123159127523406) (lf 170428060811302))) (node (node (lf 109962438246537) (lf 129207314784459) (lf 139104933028053) (lf 109962438246537)) (node (lf 221195) (lf 16443482325) (lf 3506479) (lf 221195)) (node (lf 7315267629) (lf 9298167940976811344028) (lf 3342709) (lf 7315267629)) (node (lf 172626681348122) (lf 1630362445917470794) (lf 131956428636256) (lf 172626681348122))) (node (node (lf 112710479126669) (lf 15906611405) (lf 136905574121688) (lf 112710479126669)) (node (lf 1288081172622163982) (lf 66526963769417) (lf 3547567) (lf 1288081172622163982)) (node (lf 1450033) (lf 106390194929471084095537232) (lf 3539327) (lf 1450033)) (node (lf 1515697) (lf 68727060930605) (lf 1515697) (lf 1515697))) (node (node (lf 1187857) (lf 53331750412361) (lf 25636634718) (lf 1187857)) (node (lf 1368103) (lf 121510733373595) (lf 3424599) (lf 1368103)) (node (lf 16241819827) (lf 16242229475) (lf 1884262) (lf 16241819827)) (node (lf 12027736550504451858438) (lf 13577380161132188794928) (lf 12027736550504451858438) (lf 12027736550504451858438)))) (node (node (node (lf 11208302727) (lf 15638012041) (lf 68727597867123) (lf 11208302727)) (node (lf 5838659603) (lf 1089988771796639890) (lf 3359007) (lf 5838659603)) (node (lf 1400875) (lf 139103053766861) (lf 3359083) (lf 1400875)) (node (lf 1515577) (lf 136905372803303) (lf 136353267253326) (lf 1515577))) (node (node (lf 2885902347) (lf 129206509461643) (lf 1117027414004367540) (lf 2885902347)) (node (lf 1286173) (lf 12617996332616565440534) (lf 3522871) (lf 1286173)) (node (lf 15906218155) (lf 6510338139) (lf 3449251) (lf 15906218155)) (node (lf 8389107741) (lf 130307900334283) (lf 128658296356966) (lf 8389107741))) (node (node (lf 5301739535) (lf 44535523139599) (lf 2072701) (lf 5301739535)) (node (lf 2214830097) (lf 136904298930391) (lf 3293509) (lf 2214830097)) (node (lf 11216124826914660876304) (lf 123709890961569) (lf 119856431841296) (lf 11216124826914660876304)) (node (lf 630857) (lf 132507057873069) (lf 630857) (lf 630857))) (node (node (lf 792721505079361672) (lf 62128917192781) (lf 8658034801) (lf 792721505079361672)) (node (lf 11275657350) (lf 120960977551514) (lf 3359067) (lf 11275657350)) (node (lf 7852204085) (lf 1612345848116297766) (lf 2031736) (lf 7852204085)) (node (lf 127008023109831) (lf 132506990739632) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13355835527) (lf 58829979639883) (lf 68727597867061) (lf 13355835527)) (node (lf 14362534034) (lf 7852433491) (lf 3490079) (lf 14362534034)) (node (lf 876587) (lf 123709890928797) (lf 3244397) (lf 876587)) (node (lf 16711622837) (lf 136904835915945) (lf 123159932829786) (lf 16711622837))) (node (node (lf 11476787339) (lf 1053962173263995018) (lf 66528306077785) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 118761685926038) (lf 3391803) (lf 8117414157133615939732)) (node (lf 3288686631) (lf 6376087631) (lf 3391869) (lf 3288686631)) (node (lf 12684992669) (lf 129758144315562) (lf 131957099724906) (lf 12684992669))) (node (node (lf 5301723143) (lf 12322848423038629232654) (lf 14020102025498287898684) (lf 5301723143)) (node (lf 123705863938193) (lf 1117012018962530504) (lf 3244363) (lf 123705863938193)) (node (lf 16174686377) (lf 15101264032) (lf 131951059927056) (lf 16174686377)) (node (lf 1745101) (lf 139104396091565) (lf 1745101) (lf 1745101))) (node (node (lf 10403094675) (lf 63228026216531) (lf 3187075) (lf 10403094675)) (node (lf 3825541159) (lf 68725987057755) (lf 3539291) (lf 3825541159)) (node (lf 16443154611) (lf 128108608413863) (lf 123155772080156) (lf 16443154611)) (node (lf 1035945575865450695) (lf 1990771) (lf 1035945575865450695) (lf 1035945575865450695))))) (node (node (node (node (lf 1204363) (lf 7047028807) (lf 134706483716307) (lf 1204363)) (node (lf 12013756563) (lf 133605092925651) (lf 3326211) (lf 12013756563)) (node (lf 12416524455) (lf 105181121517887267174711324) (lf 3514795) (lf 12416524455)) (node (lf 9002857885867424759956) (lf 1908841) (lf 138548935098396) (lf 9002857885867424759956))) (node (node (lf 110510650499207) (lf 120410416455883) (lf 136905641320629) (lf 110510650499207)) (node (lf 6107144219) (lf 16443416787) (lf 3408175) (lf 6107144219)) (node (lf 4094009387) (lf 139103053652125) (lf 3391859) (lf 4094009387)) (node (lf 172627352502314) (lf 1117020816129196200) (lf 138553095848026) (lf 172627352502314))) (node (node (lf 86321394720907) (lf 7315628109) (lf 136905641238745) (lf 86321394720907)) (node (lf 2214780943) (lf 53332287348809) (lf 3178813) (lf 2214780943)) (node (lf 166029477363726) (lf 1843297) (lf 3441023) (lf 166029477363726)) (node (lf 1548473) (lf 62129722712109) (lf 138555109113976) (lf 1548473))) (node (node (lf 113259362508938) (lf 13893157006) (lf 139104597409980) (lf 113259362508938)) (node (lf 1482921) (lf 12765570287955625000986) (lf 3162451) (lf 1482921)) (node (lf 942131) (lf 194621209395299) (lf 1753174) (lf 942131)) (node (lf 56630687948871) (lf 1974385) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 4764852231) (lf 13490512009) (lf 134156727763122) (lf 4764852231)) (node (lf 116560313360530) (lf 133605092909203) (lf 3514795) (lf 116560313360530)) (node (lf 12416524425) (lf 123709890977949) (lf 3424615) (lf 12416524425)) (node (lf 170428060811286) (lf 66528037642313) (lf 126457662455886) (lf 170428060811286))) (node (node (lf 1812062219) (lf 129206375243915) (lf 139104933028021) (lf 1812062219)) (node (lf 745499) (lf 1761367) (lf 3522863) (lf 745499)) (node (lf 7315365933) (lf 9298167940976811278492) (lf 3252619) (lf 7315365933)) (node (lf 1548349) (lf 1630362445917470762) (lf 133055940280416) (lf 1548349))) (node (node (lf 918828892453707914) (lf 14832738445) (lf 136905574121656) (lf 918828892453707914)) (node (lf 1288081172622131214) (lf 123709622509781) (lf 3178821) (lf 1288081172622131214)) (node (lf 7583703085) (lf 106390194929471084095537184) (lf 1179664) (lf 7583703085)) (node (lf 1515681) (lf 13429788191944845393964) (lf 1515681) (lf 1515681))) (node (node (lf 720655664502898824) (lf 62128917192783) (lf 8658067577) (lf 720655664502898824)) (node (lf 335911) (lf 120410684874907) (lf 3473751) (lf 335911)) (node (lf 16241811602) (lf 16242262243) (lf 1917034) (lf 16241811602)) (node (lf 118211393167559) (lf 13577380161131920359472) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13355786375) (lf 1044953874296258696) (lf 66528306159701) (lf 13355786375)) (node (lf 188423) (lf 1089990970819895442) (lf 3408159) (lf 188423)) (node (lf 368683) (lf 121510733389981) (lf 3391851) (lf 368683)) (node (lf 8120639541) (lf 132506789404873) (lf 138552290541646) (lf 8120639541))) (node (node (lf 9597722763) (lf 129207314768011) (lf 1135041812513849524) (lf 9597722763)) (node (lf 121506572181645) (lf 119311441748167) (lf 3178809) (lf 121506572181645)) (node (lf 15906250925) (lf 6510338127) (lf 3187075) (lf 15906250925)) (node (lf 11658900734476825231388) (lf 130307900137643) (lf 131956831289446) (lf 11658900734476825231388))) (node (node (lf 5301739535) (lf 12322848423588720623686) (lf 14020102025498824900700) (lf 5301739535)) (node (lf 6509830173) (lf 136903762043081) (lf 3342661) (lf 6509830173)) (node (lf 11879686289) (lf 15101296856) (lf 123154966773776) (lf 11879686289)) (node (lf 178126521466952) (lf 139104127639757) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 5570224147) (lf 62128917192721) (lf 8658034785) (lf 5570224147)) (node (lf 15436415143) (lf 120410617757850) (lf 3391835) (lf 15436415143)) (node (lf 7852236853) (lf 1612345848116068390) (lf 2064508) (lf 7852236853)) (node (lf 118211393151111) (lf 16175169712) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 11208417415) (lf 50033081278475) (lf 13724936101522781667380) (lf 11208417415)) (node (lf 14362534022) (lf 6241853525) (lf 3522847) (lf 14362534022)) (node (lf 11544125578) (lf 139103322218701) (lf 3285391) (lf 11544125578)) (node (lf 16711622825) (lf 136905372803273) (lf 126458467762266) (lf 16711622825))) (node (node (lf 13624270987) (lf 1679437) (lf 13872528070710125199448) (lf 13624270987)) (node (lf 8117414157133615939724) (lf 118761685827734) (lf 3440955) (lf 8117414157133615939724)) (node (lf 3288686607) (lf 778331) (lf 3416479) (lf 3288686607)) (node (lf 16980091053) (lf 1062978719843958954) (lf 136355146301546) (lf 16980091053))) (node (node (lf 647183) (lf 113813078204559) (lf 139104664527069) (lf 647183)) (node (lf 15100813469) (lf 1117015867454554312) (lf 3342667) (lf 15100813469)) (node (lf 16174686353) (lf 1859683) (lf 136349106503696) (lf 16174686353)) (node (lf 14228750536) (lf 132507057627309) (lf 14228750536) (lf 14228750536))) (node (node (lf 14161191059) (lf 12470404365078758055954) (lf 3195139) (lf 14161191059)) (node (lf 3825606697) (lf 53332555816989) (lf 3342685) (lf 3825606697)) (node (lf 12685090997) (lf 127558852821190) (lf 126454307012636) (lf 12685090997)) (node (lf 963883583378350214) (lf 1666395641519816786) (lf 963883583378350214) (lf 963883583378350214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x95a2e4c1530aad 0x51a12bc26f066e 0x150c24a45cb80a6 0x12a629a84a8892b) (w 0x2bc06545cd8a1e 0x17461b4837e8b9f 0x167a2e9c389087d 0x125428145d5815e)) (q (w 0x124c2a0846c892b 0x175e2a185028927 0x140c2ecc5430a81 0xd4e1a985db88da) (w 0x144225dc5430975 0x17642984511891a 0x17762e9846d0bb3 0xea22efc23105e1))) (q (q (w 0x6413345e18212 0x15042a185208bc7 0x179e248849e8bcb 0xf3c269852f0a39) (w 0x3cc0a243cf83ae 0x14762a5846c89a7 0x127c23684910a99 0x12ac291849a893f)) (q (w 0x17ae0f082668bd3 0x51a2f6c0af0199 0x6c422c45ef823a 0x33220ec46f083a) (w 0x5e40b545f18bd2 0x17d61e883f28be7 0x14122fbc1c1017d 0x148c27145f98a0e)))) (q (q (q (w 0x139628384e489c7 0x6ec07545fb895a 0x122e24584b28bfb 0x13d224ac49506a1) (w 0x123c26144f58a86 0x180629f84bc8bff 0x17fc27d4603892e 0x181627a853a8bff)) (q (w 0x12940eb848909ad 0x18260fa82608c0f 0x77a2a3c54708d9 0xbd2305c31f0636) (w 0xaea306c315044e 0x1234255460f8516 0x18460b081a8891b 0x13b2309c30d06b5))) (q (q (w 0x124429244ed8a6a 0x148c2a4452587de 0x524255c46d0956 0x185e24884ae8c2b) (w 0x14f218ac31503bd 0x123c24e46198a7e 0x123c2828350893b 0x141626781d6891f)) (q (w 0x122607184890949 0x1142252c23305e9 0x108c206461b8846 0x187e1b483ba8c3b) (w 0x99a310c53f09ed 0x108c226462383de 0x96c271849a8c4b 0x11cc23785b08c4f))))) (q (q (q (q (w 0x11d423c85b08c53 0x18b61ed83f68c57 0x15c2254c4a90965 0x18be2bb84b388e2) (w 0x99c130803f00c9 0x98412481de8c63 0x14d4270463386b6 0x18d61c4837689c3)) (q (w 0x18de2d484770b71 0x18e60a485e9019d 0x18ee082810907f1 0x152a31ec0a30afd) (w 0x127c067454b8a0e 0x16b423b85c28c7f 0x8441fc462b8c56 0x4cc09d83bc8c83))) (q (q (w 0x14562a185148c87 0x6aa2a1c1f904cd 0x682322c1b5023a 0x14a2323c0e501d2) (w 0x192e25f86498a6a 0x8ea326c3a707f1 0x193e17982f70492 0x15aa328c0f30b3d)) (q (w 0x14c422246538672 0x115c30c85328cab 0x42c07545338882 0x195e254814a8217) (w 0x128432cc53708f5 0x2232dc0e30002 0x14fc293465d80c6 0x197e08e814a8a4f)))) (q (q (q (w 0x11ee23e847b0001 0x129a23ec4150805 0x2225ec4bd0a7e 0x124426246618102) (w 0x131625d853a8923 0xf02331c23104d1 0xeea332c03d007e 0x6bc234466787a2)) (q (w 0xf4423246698826 0xc4618883148cd7 0x130418ac5230a35 0x11940c284348cdb) (w 0x59c0d4466f88d6 0x19ce08e83b08ce3 0x5aa28bc53f0a2d 0x14d428c467582f6))) (q (q (w 0x12440d345198a52 0x19de1cb83f28a53 0x139a33cc2ad08d5 0x3aa273c4cf0a6e) (w 0x8c417b467b87ba 0x19fe10980748cfb 0x1032340c3c508b9 0x7c413346838872)) (q (w 0x1a1e14582f68d0b 0x77a29ac5350a1d 0xaa40ef46898616 0x1a360f782608d17) (w 0xfcc1fb810d074d 0xb3c16981de821b 0x1a460fb82c08d1f 0x77a254c4a90289)))))) (q (q (q (q (q (w 0x82c0ef469385b6 0x1a5e15281de8d2b 0x11342298183086d 0x1a6e18486888d33) (w 0x113422881110749 0x11a409d83e08d3b 0x12ba350c4650d3f 0x196426744af8a4a)) (q (w 0x196a267c1d70002 0xd72292c16302ca 0x19660ec81dd05ba 0x1192303c60701c5) (w 0x12a40c946a38556 0xa601481de8953 0xcb619681dd065d 0x102a197c28b0579))) (q (q (w 0xa2417986a5855a 0x1aa611882608d4f 0x1142355c30d08d1 0xaf2356c44d0222) (w 0xbca357c2c10416 0x125a358c2f70492 0x3841ad46b38a7e 0x11b42ec84428d6b)) (q (w 0xd3a2ecc4150887 0x18842a245db8bb6 0x1ae623682e50d6f 0x8ea35dc2d50579) (w 0x1af617982f10082 0xeb235fc24d07c5 0x83c01543ad878a 0xfe200bc10f002e)))) (q (q (q (w 0x109c085420f872a 0x13de35984f68217 0xba2349c2d90d25 0x1afa359c21d014a) (w 0x1b061fc83f3026e 0x146e28d852309f1 0x8e2291c0a30195 0x158a361c1df050a)) (q (w 0xaa362c54f01aa 0x4603a80710022 0xba2363c1f50581 0x6c31846c985fa) (w 0xec13246cb84ce 0xf5c1dc46cd8082 0x1b460cf80ea8d9f 0x13c2369c26f07d1))) (q (q (w 0x152e159846d0a96 0x47a36ac54508d9 0xbf42ed46d7826a 0x14f429f85448db3) (w 0x115c29fc46d0a7b 0x135e26b81d68a8b 0xf0236dc53b08b1 0xd3236ec3e5026a)) (q (w 0x13c22a0c5410bae 0x14f422e44f18a0e 0x2642a5453d88da 0x5ac003811e8a97) (w 0x1b7e248854c8baf 0x12d2370c46d035a 0x63c2a684b5899a 0x6d429e44cd88da))))) (q (q (q (q (w 0xaec01082bc8a7b 0x99400e82608043 0x7dc00c82688dc7 0x12d40c946e58d22) (w 0x8410082ba8dcf 0x98437182028dd3 0x1bae16a83568407 0xd5a376c0990195)) (q (w 0x179423646ef849a 0x1bc61c483728bcb 0xe741c0810708a5 0xe0401181fe8de7) (w 0xe1237bc37f0deb 0x11322f0c37f0bc2 0x108c23246f9872a 0x45410c83bc8df7))) (q (q (w 0x1bfe05781ac8dfb 0x1c060ef82290405 0x1c0e116830b05e1 0x75a382c0af05d1) (w 0x5f421c44d589aa 0xf3a383c40b0822 0xb5437443cf825a 0x1c2e098811e8e13)) (q (w 0x75a2a0c54108d9 0x141c27d44e789ce 0x141e36f846c89f7 0x5aa36fc099031d) (w 0x10c11c470d81d2 0x6a2387c3bb0772 0x138428745078a0e 0x143e18d846489c3)))) (q (q (q (w 0x56407547118852 0x11b435b82e68e27 0xd6c154835c8d6f 0x1c5e30584648e2b) (w 0x2238cc133023d 0x7d415d471b8106 0x1c6e38d82bc8e3b 0x33238fc39507e5)) (q (w 0x189c066472180aa 0x11d42e9462780aa 0x173e19f85ce8ba7 0x1b62364c3350d91) (w 0xd1431346d9866a 0x1c8e0ec86328c4f 0x2242c4850001 0x11fc0004487890e))) (q (q (w 0x1206240800088ff 0x38a000c4830001 0x128c07144838942 0x75e26881d681c7) (w 0x11b2250c54d08d9 0x14dc284446d8a92 0x11fe29c847e8947 0x12020ebc53903ad)) (q (w 0x147c00044818a5e 0x121628084848003 0x121a268c50109a9 0xd0c37644878996) (w 0x135623986d88997 0x982280c3430a95 0x109c075450983c2 0x4dc072864c8a3f))))))) (q (q (q (q (q (q (w 0x9341fb452f87c6 0xe2c1c686068a6f 0x14e60ae80ea871b 0x4322a4c2270405) (w 0xa94352454b87b6 0x103415384108a9b 0x1a9601f823c8c9b 0xf8a36cc26704c2)) (q (w 0x1bb61f983f9026e 0xba2287c69f0a1d 0xc0c053845d0c0a 0x109437c469f836a) (w 0x1c9e31086d48e4b 0xa4a359c3030d65 0x22c1494729810a 0x1cb6243850c8e57))) (q (q (w 0x3741ad472f86ca 0x9e420747318642 0x1b0239ac1610e67 0xb643924737872a) (w 0x147424e80ca8e4b 0x1b460ce86d08e73 0xafa39dc13507c9 0x104c1ff473d8122)) (q (w 0x1b8c004473f86be 0x181a3a0c2ef0d9a 0xfa21e5c3cd0796 0x5fc07543e98bca) (w 0x121c26d81ea8c0f 0x1a8621686a089b7 0xb9a3a1c2790579 0x11aa3a2c0a50606)))) (q (q (q (w 0x1f40474747830a 0xb0203ec0c1017e 0x13640f640c1803a 0xa06273828083db) (w 0x1502273c21d0d71 0xc9c0ef454184de 0x77416f46b9864a 0x1a8e15486a28e93)) (q (w 0x21414b474b8cde 0xdfa3a6c2bf0576 0x10023a7c1f3072e 0x8341f9475186c6) (w 0x1d560af83f88ea7 0xee23abc3690e0d 0xa1c205475986d2 0x214004475b8852))) (q (q (w 0xf4c11683b88ebb 0x1d8610582de8ebf 0xaea3b1c15f03a5 0x2cc343476583e6) (w 0x1da60be80ea8ecf 0x1dae1c2820d0701 0x1c3a21cc1db0871 0x1db61b487590492)) (q (w 0x1d223b7c1fb057d 0x1d4c15d474983b2 0x17d610885f48ea7 0x119a3a9c3d10ea6) (w 0xa523b8c70f080e 0x18423b9c2f50112 0x1dd6179840f0142 0x1dde0ed81f30e99))))) (q (q (q (q (w 0x1de60ec83970dd9 0xbd23a1c0910e85 0xd8c1ff477b8432 0x1dfe2fa835c8efb) (w 0x1c044823b05e9 0x77a11dc6bd052a 0x1cea14ac3170626 0x1cee1dc83c1049a)) (q (w 0x3d2247c48f0a39 0x8e1c0837f0046 0xee23c0c3d307e5 0xe7c0ef478387a6) (w 0xb5c16881de8f0b 0xdfc10586f68f0f 0x1be415686988def 0xe7c34c4789872a))) (q (q (w 0x1dcc178469983b6 0xf64321846a8ee7 0x1e2e05882f28c87 0x1b3a3c6c1c108d5) (w 0x19241ff46cf845a 0x61421b478f8a8e 0x1e4621780ea830b 0x3aa3c9c2490dd5)) (q (w 0x1bcc01147958d5a 0x1e6609d84688f2f 0x1e6e126824b05e1 0x10323cec3dd08cd) (w 0xdfa395c40b0e56 0x82c101479f83ea 0xa8c2ef420384c2 0x1e8e11481de8f43)))) (q (q (q (w 0xafa0eac1d503d5 0x77a0f5c1f70bc6 0x10b40ef45e3854e 0x1e9e1ec84668f4b) (w 0xbd2350c6a103bd 0xf5c33747a9852a 0x7bc3a6466f83be 0xf413247ab83b6)) (q (w 0x8d43d6c3c1007b 0x1e8615487a08f5f 0x1e0a3d8c1f104c1 0x2243a047838452) (w 0x1d0611885df05ea 0x13623d9c41508b5 0x6fc2fe41d783ae 0x1ed60ed832a8bfb))) (q (q (w 0x9923dbc099019d 0x6c07a47b98432 0x1ef6124868a8f77 0x9823dfc23504c9) (w 0x1a8c0ef47c18452 0x99a351c3d10bea 0x1a960fa86090d4a 0x1f0e0ec81ef0db1)) (q (w 0x994297c24b0a5d 0x14bc08647c5821a 0xba427b80d08a5f 0x92434b44f7815e) (w 0xa46148878a8d2f 0x1c723c5c2a3052d 0x1f1e0fa82bf010a 0x20604480810d8d)))))) (q (q (q (q (q (w 0x1f261bf82110bc1 0x9823e5c10501e9 0x9f415847cd8496 0x7bc14782ba8f9f) (w 0x17fe2ff81aa8fa3 0x1b62337c60b0cdd 0x17d436c47d38416 0x119a2fac1d90416)) (q (w 0x111c0ef85fd049a 0x1f5615482110742 0x11ac23483db0f49 0x1e961cf83a10bfa) (w 0xd741ad82db0c15 0x1f660e784528faf 0x119a3edc42b08d1 0x56429c47dd8856))) (q (q (w 0x1f8624881aa8fbf 0x1f8e0ef824d07e5 0x1af23f2c3dd0da1 0x114a3f3c1df0546) (w 0x1f543d247e9833e 0x1f5609b84668f4b 0x10de22782ab086d 0x17823f5c0a705cd)) (q (w 0x7c3ae47ed86d2 0x1fbe1b483c08ebb 0x99a3f8c1b508b9 0xe441e547f383ee) (w 0x2b42434391871e 0xc740ef43cb8152 0x6c3e5431d8642 0xaac151840a8f97)))) (q (q (q (w 0x6e40de80ea8feb 0x1fe61b487f48fef 0x1a223fdc17b08d1 0x22417846898552) (w 0xa8c39447fd85ea 0x1ffe15582dc8e53 0x1d408982150021 0x1d641b486dc8227)) (q (w 0x1b7610881de842b 0x1bde1b487f90dee 0x296052833f0199 0x992400c1f103bd) (w 0x1314340480380ca 0x99a402c1b50c8a 0xbca403c1f700c6 0x8cc13043118622))) (q (q (w 0xaec3ae82be9013 0x12be25781489017 0x20360ef82a905e5 0x102c407c17d02d5) (w 0x4d407548118822 0x20561e484589027 0x104240bc28b0821 0x2066145840b02fa)) (q (w 0x104240dc1270cb5 0x2066145881902d6 0x3d2406c6b11019 0x20761bf83850212) (w 0x6aa1b3c72d06cd 0xa8c15f44bd897a 0xeca0fbc1f70d22 0x1b5c1dc42a386be))))) (q (q (q (q (w 0x1abc40646d78782 0x7d41c2472d857a 0x207e0f08378901b 0x2072410c1f303bd) (w 0x934195482383ea 0x100a412c46908ce 0x8cc132482782ce 0x75e0eb81e89053)) (q (w 0x5120f4c5270805 0x59c0c644038c2e 0x20b60fa82669057 0xe0a417c2b704cd) (w 0x83415f483183ea 0x3cc1b148338422 0xbd412683be906b 0x741c243bf845a))) (q (q (w 0x7cc15f401b8036 0x20e630681de906f 0x20ee08b811b0cb5 0xc4241ec0f30b51) (w 0x99a41fc1df0512 0xe02420c6ed041a 0xaac2274843872a 0xe040118797020e)) (q (w 0x58c0d881a68557 0x211e0f8860a908b 0x1142424c39f07e5 0x1b74227484b8be6) (w 0x22c42586dd8be6 0x2136211840d0816 0x213e1eb867508cd 0x213c42587f51099)))) (q (q (q (w 0x108c206840b0116 0x102c04586dc909b 0xf0236ec7f5081a 0x7fa427c3bb0496) (w 0xc3d7881d056e 0x7641e983a5023e 0x213c0b580e901ce 0x8bc08f48518116)) (q (w 0x113c42883b910a7 0x213c0b585f301d2 0x1034205808b0dba 0x17c02985528dbb) (w 0x214602f863e8aa7 0x15e242ac0990561 0x28c2c148578146 0x22c36e884a90b3))) (q (q (w 0x96236ec40d0816 0x11e4369484b84de 0x14a629484a08da7 0xe021c2c3690709) (w 0x19e421a485b86d2 0x11963cc8464886b 0x1a3a219c4350865 0x67407544358496)) (q (w 0x1e6621184668cf3 0x1cca42ec24d07c1 0x76c19847338826 0x21861ad885f83b2) (w 0x2176233885d08d1 0x218e15e80210135 0xd42432c0d306b9 0x15341ab486784de)))))))) (q (q (q (q (q (q (q (w 0x5e420648698fea 0x18ec1c0486b8306 0x3841ae486d8746 0x41c08281d290df) (w 0xf443a3866a90e3 0x1d1e32484048cd7 0x47436a8517075d 0x21d610e82e890e7)) (q (w 0xa5c3a680050401 0x11c41e283e890ef 0x21e608e83ae87d3 0x21ee108820b0ba1) (w 0x7fe0ff80050525 0x21f61e9839703bd 0x99243fc39b03bd 0xb242b548818462))) (q (q (w 0x1ba2441c5670aea 0x203a442c2bb041a 0xa1c15e840b0106 0x2102407c64d0fea) (w 0xe841fc484183b2 0x22261eb846a910f 0xd72445c30f06b5 0xab41ac488d8d1e)) (q (w 0x1a221acc2d908a2 0xae4394488f85a6 0x1c1619f87048573 0x1a02394c46f0f65) (w 0xd0c42a468188e2 0xcee19d87ce8f67 0x1c823a2c33f0e89 0xcf43594721868a)))) (q (q (q (w 0x17b619f85ec8d67 0x219a3dbc3430f6d 0x77439147cf88f2 0x201623888048e47) (w 0x17622eec4750bb9 0x7642a445d988de 0x150623c85408a93 0x19e033800300d1)) (q (w 0x1a604e8005013d 0x1f3a04ec3371095 0xcfc27b409f866e 0x150619b854089ef) (w 0x8f2273c33d09cd 0x161a020c04105da 0x1a0a176c5b301ae 0x6406046838c9a))) (q (q (w 0x1f3e17c82f28183 0x1bd62e883690de9 0x482425c36106e9 0x4861db8043026a) (w 0x16ea09ac21d0d3d 0x96a34fc59703ce 0x1dac1d444e189c2 0x1a2c1ae48558702)) (q (w 0x47a345c65906b6 0x219e1dd83b90086 0x187c3ac80430e15 0xeec42783e48e17) (w 0x167419d859a87cb 0x181422d459b8b5e 0x146e28d83b28b5f 0xaea302c3210d1d))))) (q (q (q (q (w 0xa2c205489185d6 0x225614580209127 0x1ca23e7c2790f9d 0x116a29fc46f0a7e) (w 0x14ec399c2e70e66 0x225e28e849309f6 0x113a44cc15d07ed 0x59c0c7489b833e)) (q (w 0x113c44d8678913b 0x1e5c15586948cf3 0xd0c2b342ab872a 0x226e00b82668687) (w 0x9823e3c7c70011 0xd0c0f7868f1122 0x194c185830903be 0x227e19f85689123))) (q (q (w 0xf042b748919122 0x228e1a285649143 0x3cc2c748919122 0x113c23083f4914b) (w 0x22a60ae8886914f 0x22ae216862d03bd 0xe7c45587a508a1 0xfc422747a587f2)) (q (w 0x28c2bd48ab88ce 0x22be06685ed115b 0x1002455c8ab0f49 0x59c1b088790a32) (w 0x22c61ca80228a33 0x56445487911155 0x1e962fe87918f4a 0x113a454c0a30b01)))) (q (q (q (w 0x8742ce48ab8846 0x2bc45648b38b1a 0x5741d088a6915b 0x1f943c8c7910f4a) (w 0x1f9636887908f4b 0x1e441fa84490f39 0x1e943f281bf02b2 0x112604c856687eb)) (q (w 0x1e460a385e90bd9 0x9623cec0530a9d 0xec22fdc1470bf6 0x12823d2c3c30432) (w 0xa2c39644038806 0x834108860e8fcb 0x241198884914f 0x183c207837b0106))) (q (q (w 0x1ef4156854d112a 0x1f9434388a703be 0x1ac614582f30d62 0x206a442c47108d9) (w 0xc60a481450062 0x64a40dc19503a5 0x5d407148b582ca 0x17c2c648b781fa)) (q (w 0x2ec02683289173 0x13c42cd48bb817a 0x209e13e88268b37 0x5242f780f30b69) (w 0x22fe1e28878917b 0x96a460c0830579 0x17fc17448c383ce 0x2bc02980cc8bff)))))) (q (q (q (q (q (w 0x231e2858364918b 0x23261c480f306e9 0x150a465c05104cd 0x1443dc454380c6) (w 0x1d76119875c919b 0x11ea371c2310dc5 0xe5422748cf815a 0xfe41bd826691a3)) (q (w 0x1f863f084a091a7 0xf4c46ac2290779 0x23661da810c91af 0x9e420985af05cd) (w 0x186431087328b5f 0x1cce06f835a8c33 0x67422848db861e 0x25c23d48dd884e))) (q (q (w 0x238617f87ea91bf 0xfe2210c29d0841 0x108c23448e3873e 0x239e24f872091cb) (w 0xaaa474c35f10f1 0xaae1b485d10f06 0xdd41bc82070725 0x190412681de840f)) (q (w 0x44c1fd439387ee 0x23b61f8802291d7 0x23be04b81990cb5 0x6660cc80ef0319) (w 0x23c605481650dc1 0x23ce0a580c90325 0x23cc07880ef0cb5 0x1b840d380ad0366)))) (q (q (q (w 0x12d430b884511e2 0x233a32dc4a10922 0x22dc3a848cf8152 0x22de04988de8ea3) (w 0x237e38a839306b5 0x1492478c30b0d25 0x45c08d80f101de 0xb36166834c91eb)) (q (w 0xd72294c11d0a51 0xc8434948f78d26 0x101247cc35b06ba 0x14b41b184010842) (w 0x108624184890946 0x1002296c3691099 0x142c07183630832 0x16c02c84848833))) (q (q (w 0x23ee2148468909b 0xe4a47ec3d107ed 0x127c06848ff8552 0x17a62f481469203) (w 0x186617e80af0c31 0x186202ec05d0795 0xef2308c0af0c22 0x1e1230cc131026e)) (q (w 0x1e161fb83f907be 0x1ae2481c11d034d 0x186c45588e50422 0x1114150841e9157) (w 0xe5c1fc42a18882 0x1c541c9835c883f 0x17c2f6439386b6 0x11161d181de8883))))) (q (q (q (q (w 0xec2339c21d0ce5 0x12f42f748cd919a 0xe641fc44bd823a 0x241e0298550920b) (w 0xaaa484c05f019d 0x108c39542ab872a 0x23561eb88d49217 0xfba3cac4230f29)) (q (w 0x3cc30a45e58bca 0x24362f380a48c2b 0x141a487c0af0e71 0x29c2bc491182c2) (w 0xe5422949138b16 0x245e24e80a4922b 0x123c310824105d1 0x2fa120c2fb0daa))) (q (q (w 0x16fa05fc1c30096 0x195c0c941c3823a 0x195e023806e85f7 0xb3248cc1670a0d) (w 0xf142c942cd84da 0x22c2f9491b8b22 0x6da48ec40b081a 0x109c227491f8d92)) (q (w 0x101432581ac9243 0x1bfe08e86fe8c97 0x146e08e851b0e09 0x13f2425c0f31095) (w 0xfd42df490d921a 0x156a491c5c10b7a 0x35c4574925918a 0x249e2c5857b00be)))) (q (q (q (w 0x15421cec39d0bf9 0x21722a8c0d701b2 0x2152494c0e90376 0x179c066492b81ea) (w 0x24be08e85bc925b 0x148a359c90d0d65 0x3542be490d81ae 0x249649285a09263)) (q (w 0x1692499c0d70ac5 0x9bc2b84935815e 0x153a49bc3510aca 0x55c0e9493981b2) (w 0x215c39c493b81b6 0xf44433485790a2 0x24fe1378352927b 0x24ea4a0c5ed0b4d))) (q (q (w 0x2bc2d3493b837a 0x25163e482be9287 0xac00b8213057d 0x14c0578554802f) (w 0x15e2015c0cf0196 0xdf41fc4213900a 0x20160fa894486fb 0x1c743bb875d0c11)) (q (w 0x21540fa87c90bc2 0x195624986548bc3 0x1e9a38ec7d510b9 0x1d84160475d837e) (w 0xe2432a4761857a 0xf64219875c8eef 0x36c05e4433837e 0x1f560ae89048f4f))))))) (q (q (q (q (q (q (w 0x18241fb824b0db1 0x1ac038494583ea 0x17961c485e4928f 0x252629185cf0af5) (w 0x51a4a5c3c50a89 0x15042b245f18be2 0x924020494d8ae2 0xd061a088c28083)) (q (w 0x2432461c33511c1 0x3a421943398672 0xb3623b82cc8867 0x2142287c31b0a1d) (w 0xd144734851868a 0xcd619a8610868b 0x21d2166c3370599 0x10a42874337867a))) (q (q (w 0xcfe19f88c4867b 0x16aa19ac4730669 0x10542bb450f878a 0x24bc0a9855a8c23) (w 0x29c2c34875823a 0x14c06a80a4918b 0x2962b085a70b0e 0x1f4e1ae87d30d15)) (q (w 0x1f4a1a0c2730681 0x19fc00847d38cb2 0x6d42b1401186ba 0x154449885568cff) (w 0x17262e485ac8aa3 0x157239ec1e10e79 0x1faa470c8590e42 0x12ec27a81a90e6a)))) (q (q (q (w 0x1c0c34786e88977 0x38447044f58516 0x4242f0473581a6 0x17863cf880d100a) (w 0x6a23cfc28b05e1 0x77a402c1b50146 0x58437f47658eca 0x154c24f88ae91c3)) (q (w 0x2436291857e91cf 0x20e2498c0b30f51 0x243c2c5483983de 0x1efe03087be929f) (w 0xf24a8c2310dad 0x152c0ef403d8086 0xef23e1c7c312a7 0xdda11ac235007a))) (q (q (w 0x5f43fd4955840a 0x21c04484108ff7 0x255e2a683288113 0x198c36b81f906d9) (w 0x1a420fcc0030462 0x7de00281f7052e 0x1a460ec83d70e2d 0x1dca4acc03f04cd)) (q (w 0x254a3b9c1dd0496 0x254e16a82cf05a6 0x9824adc2270d1d 0x194c4ad82f1056e) (w 0xd0c32983571146 0x8a43474343913e 0x4341e9868e8ca7 0xd5c16986530c12))))) (q (q (q (q (w 0x18ec00a80f48ca7 0x561cb8383042e 0x1a9210bc8910685 0xee21a1c6090492) (w 0xab40ef8249049a 0x18ee34d8356855b 0x22460ee82890d79 0x221a410c8210c1d)) (q (w 0x22c41ca8381020a 0x224634d8890910f 0x227e08d81170a49 0x1712047c07f011d) (w 0x169a451c47508de 0x6415f48b1918a 0x11c42e14019803a 0xf1409a401d88de))) (q (q (w 0x15c42b785650ad2 0x1542aa4135842e 0x253c10b890f0c7e 0x2bc17348c5842e) (w 0x85c28e494f842e 0x24e649c856a92bb 0x85c10e80af0bfd 0x11bc0da87e092bf)) (q (w 0x16542bc8913023a 0x258610b85910b2e 0x85c05381b50bfd 0x15a44b2c21d12c7) (w 0xf1429e49678ac6 0x85c00e85a30af6 0xcdc0d186808a7b 0xc5427d853b0762)))) (q (q (q (w 0x11c4442851d0926 0x1602340c217078a 0xcdc2b74135826a 0x25a610b85da910b) (w 0x225e10b8911112d 0xda4126854d0661 0x29c44b49118eda 0x257e08e895e92d7)) (q (w 0x17c3228603115d 0x1b52322c217115a 0x18844b1858508de 0x2bc10e8337023a) (w 0x11bc44b4963842e 0x258c2c085bf036a 0x179c2204897815e 0x9e4173844189fa))) (q (q (w 0xd7439b80d30dd2 0x217c2b280af112e 0x19124b1c21705f2 0x258c2d0857b10ca) (w 0x21bc05246458aca 0x22c419b84fd0bce 0x159432285c10b4e 0x7441fb40a585f2)) (q (w 0xd7419886ef0c8b 0x29448886e9054a 0x37c1ae40a590be 0xca2052c0a512c7) (w 0x52a4b6c1d903b6 0x12ae10b80f30956 0x1db41b4824d12ad 0x1b54310888492af)))))) (q (q (q (q (q (w 0x159410b80af05f2 0x25be126810c910b 0x16342d58441066d 0x17ba220c0af05f2) (w 0x5340af855700aa 0x185c19485370b1a 0x1c141b584fd0a9a 0x18a42d588b30e6e)) (q (w 0x29417c888508e6 0x253c13c86e88c53 0x25c636a86210e6f 0x25b417c8973842e) (w 0x18a6052862912ae 0x18a423980a50ad5 0x17c08e84aa814b 0x57c06d88ea8c53))) (q (q (w 0x15a2475c24f049a 0x1a02052c577014a 0x6d44b54681843a 0x9e4474840a92d7) (w 0x16442a28413129e 0x1b5428b86211236 0x15c2474c217003a 0x1a06474856f0d02)) (q (w 0x1a02474c3150ce5 0x14f2340c0a505f2 0x14f62d082f912c6 0x15044a5843d07d1) (w 0x14f42ce821704de 0x162c2d185a50b42 0x29400e82f90d02 0x1b54310894e887b)))) (q (q (q (w 0x217c48889708a7b 0x10f4052801d05f2 0xa3c0b54681842e 0x1a064b186809297) (w 0x18844b682f90e6d 0x10f434089570daa 0x15a410b80a5003a 0x164c1098590887b)) (q (w 0x160c49789648427 0x20c2f946818b7a 0x1c242d7869c8be7 0x85c17c885f015e) (w 0x84c4af81348b5f 0x13e209ac0af05f2 0x160419b83c511d2 0x4d410981b50d02))) (q (q (w 0x29417c8911015e 0x180419a413592c6 0x1244470840c8427 0xcdc28d84fd06be) (w 0x221219ac0af043a 0x252a09ac13512ae 0x1144205840d033a 0x1a0606f88f88a37)) (q (w 0x10f409a867f0b5d 0x14f221ec963014a 0x25b44b945af842e 0x12cc17c8135087a) (w 0x2962bb8569014a 0x259a09ac8a30b8d 0x258444b85a1023a 0x29416a82f91222))))) (q (q (q (q (w 0x12ce4b58562887b 0x15a4259810d0039 0x1814347843d049a 0x29417c82d505a6) (w 0x12ce28785ac887b 0x1c12287c5410ae1 0x16ac10e82f90e4e 0x11022e3c2170b1a)) (q (w 0x11c42d688eb1272 0xca4196859d0b8e 0xf1433944418552 0xd3428185150ade) (w 0x24e42ed451584de 0x171e10b82f911d6 0x85c23985150ae1 0xb0c17c85650b8e))) (q (q (w 0x11cc1548329065a 0x29421e85690882 0x162c13785a28883 0x171e21e856a8a2b) (w 0x53408a85530f21 0x23ac47f8939077a 0x15942878249049a 0x171c2b482f90586)) (q (w 0xaa421e832d0652 0x2962bb8441014a 0x85c27387eb0b01 0xca610b86d50c42) (w 0x124a196c1f30029 0x95c2be443d842e 0xaec05381e10b06 0x18842728279066e)))) (q (q (q (w 0x87436a851d0652 0x230c2bc4257842e 0x1c12220c58d0b16 0x1ae2273c5ab1166) (w 0x20c208450f865a 0x139a2e3c2bd1022 0x147431085f9126e 0x181617c82170daa)) (q (w 0x15e414080770a45 0x9544574281842e 0x90410482990502 0x253c1748351069e) (w 0x188424e85f909ce 0x85c05786d50a3a 0x9343ad832a84ab 0x1ed2140c76d06d2))) (q (q (w 0xa9419544e783b2 0x19fe30586e912de 0x85c2be87270fd5 0x1b4c1e783ee8d3b) (w 0x9bc2a083890596 0x16142c1857f059a 0x148427d87eb0882 0xd1c249851d0a06)) (q (w 0xcd42c642cb842e 0x16f2166c5ab0b3a 0xf3e2d18593066a 0x16944938477093d) (w 0xff412a43ef842e 0x248a12ac2cd07de 0x124e23b8595066a 0x124c12ac93304a9))))))))) (q (q (q (q (q (q (q (q (w 0xbe415782cd07de 0x182a24fc3e708aa 0x127e052849f065a 0xb3423b84930b49) (w 0x20940dd816a8927 0xa3c206875b0c16 0x29424f836b0816 0x249408e81ac8da7)) (q (w 0xb9c27e85e70922 0x6b2384c217015e 0x22b445787378c06 0x154c38485a1023a) (w 0x139c1ae80d301c2 0x102c0b082790da6 0xbe424f836b081a 0x95c2c6449f842e))) (q (q (w 0xb32369c62b0b56 0x18ac17c82af04aa 0x956052849f0c16 0xb362ca84750b25) (w 0x16f62df84750b79 0x1c262d284750b45 0x1e4620780830135 0x24023dac2bd0042)) (q (w 0x16bc2c588ad00be 0xcd42d24885842e 0x221423a82cd0b7a 0xdac0f982bf0122) (w 0x9e4147816b081a 0xcd649483cf0f6a 0x102c1e7c76506d5 0x9523b2c1db03b2)))) (q (q (q (w 0x29417c849f066a 0xcd6287836a84ab 0x162c2d086290b3d 0x85c28e84fb129e) (w 0x124c19a874f093f 0xc8c22a82f907ce 0x29435c876504f2 0x191c0e9433584aa)) (q (w 0x1c7442e860501a6 0x954191862b0382 0x1682249c0a5066a 0x10341af849310e6) (w 0xcd4494862b02d6 0xf0c35c8765051e 0x95419181c108ce 0x165212ac217014a))) (q (q (w 0x14da19ac58d08ee 0x10ac21481df0fbe 0x13f2249c0a504aa 0x154c05782e7125a) (w 0x171c13c8569042e 0xcb406980e106d6 0xbe424984e706ba 0x85c393844085cf)) (q (w 0x15e406b8856865b 0xce42c04441842e 0x85c28e8257093a 0x95e31586d30882) (w 0x24412b83ef0b39 0x18ac1944257857a 0x168c06b809e8653 0x140c194859d0af6))))) (q (q (q (q (w 0x95c13c832d087a 0x29417c860b0c56 0xf3c2e3425785ce 0xcb62d785688653) (w 0x38439a84750abd 0x179c432872106ba 0x1c244a780af09fa 0xca413c832d059a)) (q (w 0xb9c12b84e703b2 0x29412a842905f2 0x70c23b85aa84af 0x11dc2ce41c3823a) (w 0x129c310894f0b4a 0x17c07981c30296 0x1d3c24f8637066a 0x85c315853c8387))) (q (q (w 0x101c0e182cd8ad2 0x10a417c832904f2 0x95c35c83270646 0x23f20e1c255014a) (w 0x1db433f877f03a2 0x139c33f425587a2 0x9561e8876d04aa 0xd7406980e111cd)) (q (w 0x7c40e4257842e 0xda40f9876b057e 0x16e423a85b6803f 0x14d4079837885cf) (w 0x7841af80d10932 0xaf415d85c70122 0x21942f64329842e 0x9e44a784fd0bce)))) (q (q (q (w 0x1c2405782e70652 0x7c437855304ae 0x70c12a82f90c16 0xb2c34e4257814a) (w 0x35c24a42cb8c56 0x15ec2d1826f124e 0x8fc165858b0b3a 0x1ba413c82a50656)) (q (w 0x95c27382810c56 0xeac22a82f904aa 0x95610b80a50386 0xf443b8875303bd) (w 0x164c378858e84af 0x2bc068805f0b2a 0x14742a3849d0a6a 0x13843784281842e))) (q (q (w 0x168c2cf805f04de 0xa042c585a50b3a 0x171c04881e106be 0x95c31582bd0576) (w 0x7040ef801f0646 0x29412a8327064a 0xb3200fc2170386 0x70412b801f04f2)) (q (w 0x9541918327064a 0x7e05281c305f2 0xaea0e1c4770ae9 0xe6c1bd81df054a) (w 0x1d743cc836b049a 0x146c0ce80eb0bfa 0x108c30d844d0d5a 0x182a00fc0a5003e)))))) (q (q (q (q (q (w 0x474151425585a6 0x7c12a856a84af 0x1d5449c4281814a 0x84416182f90bb6) (w 0x85c1a382a905be 0x2534140801f0386 0xa0400f82c305f2 0xa0605384ba8387)) (q (w 0x85c48984bb0af1 0xa0610b82808547 0xa8c14085410b05 0xd3c23c85708547) (w 0x85c15185031266 0xb5416183f50ad6 0x20942b481af0846 0x108c16a82a905f2))) (q (q (w 0x1ae400f81c3014a 0x29400f81c305ae 0x2962378574803f 0x15b200ec01d0269) (w 0x1d142bc41359192 0xa8e07985588387 0xeba165c8c110c5 0xb362cb85911236)) (q (w 0x1b5a16fc4b30b65 0x3741ae432786be 0x4d61af81348653 0xcae15282a90dd1) (w 0x121a196c0f30b6d 0x15c25743358126 0x85c35b433984e6 0x1ba41958876869f)))) (q (q (q (w 0x1314394432b803e 0x85c06543cf8352 0x33e10b80ce8197 0x342066c2170199) (w 0x85c17440d1842e 0xb9610b82e485d3 0xd321a8c21706a1 0x85c159434d842e)) (q (w 0xad610b82b48567 0x962158c2170561 0x85c12d4259842e 0x97610b825c84b7) (w 0x18e21f7c2170c7d 0x85c2ec4441842e 0x124e10b8522890f 0x110a24ac2170999))) (q (q (w 0x85c2504443842e 0x128610b8546893f 0x11b2257c2170da9 0x85c370446d842e) (w 0x131610b87388977 0x1faa1a9c21706a5 0x85c1f444cd842e 0x138610b878e87d3)) (q (w 0x1772247c217091d 0x85c2fd44e7842e 0x146e10b85448a1f 0x14fa28ec217115d) (w 0x85c2834523842e 0x14f610b85fe8a0f 0x196a294c2170a51 0x85c201453f842e))))) (q (q (q (q (w 0x151610b86148807 0x1f82120c2170481 0x85c4964547842e 0x163610b89188af3) (w 0x1dda2d7c2170be1 0x85c4a445b9842e 0xae10b802a8bb3 0x215a2edc2170ca9)) (q (w 0x85c49f45dd842e 0x179610b85e48be3 0x24222fdc217121d 0x85c48645ff842e) (w 0x181648b895c842f 0x10dc30ac3a10fd1 0xfd407383a1033e 0xdac1ca8678886f))) (q (q (w 0xaca314c3df07a6 0xe41de463789e2 0x94004822f04a2 0x5a407b806700d2) (w 0x57c0ac802d01d6 0xdac1d0870103fa 0x18a41fb871f07e6 0xb54207840b0d26)) (q (w 0x79c2b6402585b6 0x22941de821904ba 0x138c0a38149022a 0xac427984ef0c2e) (w 0x11242b3802d8aa6 0x53416a82c302be 0xdac38083d307ee 0xe634982db05aa)))) (q (q (q (w 0x1c7c1ca83df0cf1 0x9413c86930072 0xd6c12586448073 0x179c06540678d26) (w 0x1124065c2b109e6 0x19c17a80a10ace 0x9e4161835b01a6 0xb5401c872b004a)) (q (w 0xfcc1ef8538804b 0x111c213869307f2 0x5643c24025804a 0x19e28f872a8073) (w 0x4dc226810b08a5 0x3de4718849073e 0xfda012c02506ad 0xd5a085c3d50c32))) (q (q (w 0x962b9802505b2 0x15ca09bc1b50afd 0xf541fb40f781ee 0x1c942a6836b03fb) (w 0x185446e80eb02b2 0x14dc0ef80250ae6 0x3dc30a80eb02b2 0x3de2b9802511ba)) (q (w 0xbec24e80f3042d 0x103c0a38161095a 0xb41de8279022a 0x80c223836b0aa6) (w 0x1c7c1f986c500ce 0x9340a6815f02ba 0xc7401c81df11fe 0x15cc3de85670892))))))) (q (q (q (q (q (q (w 0xb6c16a82d90586 0xb6c344802501ee 0xd6a012c02501ee 0x614228802d8d12) (w 0x7240e588e306b2 0x1dcc0ef406787ea 0x3de0e9835507ee 0xb6c07b81d10059)) (q (w 0x18ea016c2d905aa 0xfd4033802d0d32 0xd6a016c02507fa 0x73c0e688e30d36) (w 0x12f42da402d805a 0x15a2033c1370c7a 0x70a07bc2b504fa 0x16242cb858b04fa))) (q (q (w 0x6160168568826f 0x78437c873f06fd 0x13b419d82b50586 0x173c24b84990a4e) (w 0x34c15783950892 0x15fa0e1c02504fa 0x4dc34f81e70e8a 0xb9209bc27d055e)) (q (w 0xd5c13082f90432 0xad416181e1026e 0x126431084ed0676 0x9f40e185cf092e) (w 0x37c012802d07ea 0xabc0c2844901a6 0x200a0c2c567026f 0x14003832b0d2e)))) (q (q (q (w 0xe54153829706ae 0x1a64070845308a2 0xaf40e782d507ea 0xff4016818505aa) (w 0x73c2284185804a 0x21414b82a70387 0x941fe802d0572 0xe543ec4085830a)) (q (w 0x8415d86990402 0x159c01283fd07ea 0xb542b341cf826e 0x21409b81cf0403) (w 0x8f415681c2839f 0x1c03282650f26 0x61407080210136 0xb406f885f010a))) (q (q (w 0x73c1ab878906da 0x159c01283fd07ea 0x21609b8201026e 0x182209bc055019d) (w 0x1cf412d4185844e 0x87408e850e8387 0xd4412383ec839f 0x80613a85030a42)) (q (w 0x114c228839f0bc5 0x8f602f825a842f 0x332123c8330749 0x17a406742518146) (w 0x133a14bc05304b7 0x51203cc29b00f2 0xa3436342ad81fa 0x3442f3849e8573))))) (q (q (q (q (w 0xbee47a814885cb 0x195a195c32306b5 0x39c1d4435180c2 0xd6608e84ba86ab) (w 0x172a1bfc20b0d51 0xb74377439f82a6 0x5fe0bf84688743 0x6aa1d4c8470db1)) (q (w 0x8ea094c12f0252 0x284065423b861a 0x92c3cd82f504f2 0xf5637786a08197) (w 0x972226c1670359 0x14c06644ad8432 0x6ae30181aa897b 0x10617580410119))) (q (q (w 0x165a046c30312d5 0x13c415a42eb88e2 0x7a60f484ae8607 0x2482271c05f01a1) (w 0xc5423644ef833a 0x11c421e86da89e7 0x89c400450f878a 0x217228fc26504ce)) (q (w 0x182a217c0e9085e 0x13944ae4539883e 0x52443a814a8b13 0xa6401984ce8b6b) (w 0x904266870500ee 0x1274066800b09f6 0x82405184c512ba 0x135a005c48f12d2)))) (q (q (q (w 0x1d2a019c2c5058e 0x18dc4ae420984aa 0x146a267c1e70483 0x82c3de451b882a) (w 0xeca2e5c26504ce 0x2bc2d144f389e6 0x4ec23186be8b9f 0x178e373849e88c7)) (q (w 0x34225dc1670975 0x17a640280a30c06 0xacc15a82990505 0x11ac09983ba8507) (w 0xace16d83568267 0x1cc03a8037009d 0x13e11887ac806f 0x16ba1ddc05f0139))) (q (q (w 0x1a5422945af80a6 0x1ba216c44f085a 0x1f3c1584027804e 0x113e25084ed12d2) (w 0x1c72229c2970ab1 0x1c5431946038846 0xbac2c9461581c2 0x15c423a857485d7)) (q (w 0x18a612885628c33 0x182a2d7c0a30b5d 0xd74309835b0bea 0x165623785948beb) (w 0xfe2052c0a50aed 0x19041ab4445888a 0xa24207463783be 0x77419e46398852)))))) (q (q (q (q (q (w 0x80623c8200867b 0x25ba00bc10f002d 0x11d42f2463b83b2 0x32e12680ca8bcb) (w 0x146a2dcc4750b71 0x11e42f8451b88de 0x11a412687988be3 0x208c00d882c8c7f)) (q (w 0x19560d988148c8b 0xc34104843505e9 0x11d405185848413 0x11d42ae443590b2) (w 0xf7c1fb46578abe 0x169423785a687bf 0x1584237855e8b4f 0x19fe04880ce8cb7))) (q (q (w 0x1612344c1bb0fb5 0x169c05388b108de 0x168c1a0859e814f 0x160a1a0c5990aaa) (w 0x160a2ccc58508ea 0x103a2c3c58708e2 0x24cc2b545f38be6 0x1a5e3fd80ea8d2b)) (q (w 0x147234cc0af0b15 0x9620d5c8ad0356 0xbfc005469d818a 0xbfe24e80cc8017) (w 0x4ee472813b0df5 0x165a2c4c5890139 0x17c2c9469f85fa 0x1a7e34f858a8d43)))) (q (q (q (w 0xf061dc88130781 0xd5a35bc2331261 0x1f8a35cc10d05a6 0x8dc3b342a98552) (w 0xda437983c08da7 0x109e21386dc8dab 0x8dc15e866105e5 0x863cf828b0042)) (q (w 0x1a321e0c4270781 0x2232330c1ef12b2 0xaa43c446db8e62 0xf0c2994395872a) (w 0x14ce1fc83f7070e 0x21fa370c3230d89 0x962373c31f0636 0x3542c046ef843a))) (q (q (w 0xa401b46f38ab6 0x108c356403782b6 0x1be608e85468d5b 0x18043388669104d) (w 0x19cc2b446698a4e 0xfc3e346718ade 0x1c060f5860904ce 0x22d20bfc18302fd)) (q (w 0x3f41ba4095812a 0xf64099471f8206 0x186c35686068267 0xda4044460791ca) (w 0x21ec405876a8d5b 0x1c6a390c36903e6 0x1c6e143864d0fea 0x1142192c32511f5))))) (q (q (q (q (w 0x4742694725923a 0x1e841bf81de8e4f 0x1ca6272825c86ff 0x181a398c28b0181) (w 0x1b2c1c2413b8276 0x77a303c1f10db2 0xd72365c7f910f6 0x166a39ac3a70422)) (q (w 0xd6a2cdc95d06a6 0x108c31f47398b96 0x1cf611486d68c7f 0x8ac024803d0089) (w 0xba201ec0610d9a 0x44442a40498d3a 0x5c420c422b8702 0x134c42688c682e3))) (q (q (w 0xd921c0c11d0bde 0x38c251884d0956 0xe040a781510906 0x19e21c0c11d117e) (w 0x11a4232836b073a 0x108c18f890b0d22 0x1fca16cc69305b2 0xe7640688230f76)) (q (w 0x1c041a1887b0f79 0x106600f81f504c2 0x109415e85f308a1 0x42c08f4465850e) (w 0x19d2085c8d70452 0xdec2e345f3851e 0x20c16045c78576 0x19e6205840f06f6)))) (q (q (q (w 0x171e33c84470b8d 0x12f206ec0dd0db5 0x54c14b467981aa 0xd6c18588f68d23) (w 0x123417d85ae8d3b 0x254217dc2510936 0xc5446646cd809e 0x99a36dc46d07de)) (q (w 0x172c1ae437d86fa 0x1cfe421868a8b97 0x3423a2c1d90a95 0x184427340d1815e) (w 0x15d41fe86118cde 0xd7c28883728e9f 0xdce22a870708da 0x190c1de8235023d))) (q (q (w 0xdcc2bb860b07ae 0x15b41c4874f0ae6 0x1f0430481e1056e 0x1a3c16982c30452) (w 0xb542ba8475059e 0xadc3e643738aca 0x139c209840b0e2e 0xb4c1b5868f0586)) (q (w 0x15d42b289530ae2 0x18d21dec56d05aa 0x38c2688205027a 0x5d420d80ff024a) (w 0x16e41f483eb0762 0xb0c1c483c509ce 0x144421e8521047e 0x15bc237846d062a)))))))) (q (q (q (q (q (q (q (w 0x1a3c10c82d50aea 0x4940868570824b 0x1a3c16982d50496 0x4961de85770ada) (w 0xb5416782b70e0d 0x15941de812504c2 0x1424378412586d6 0x159423a846d0a22)) (q (w 0xe321dec2d50aea 0x11641d78173024e 0x14c429d8315087e 0x138421e846d0536) (w 0x105423784870a36 0x152c08685770786 0x15b41b08575047e 0x92c3a58576824f))) (q (q (w 0x139c1de84150492 0x15cc1b081270ae2 0xb4c161856d024a 0x15bc34782d50aea) (w 0x20343e58944824b 0xb541fe836f0bc2 0x4943048227105a 0xd6a093c68f0aca)) (q (w 0x9244a283bd83a2 0x15940928609044e 0x19fc36343c58d1e 0x1c5c319840701a6) (w 0x1f241af83ad0aee 0x179c18a83c50ae2 0xb4c16a849f08da 0x92c10c81f50ade)))) (q (q (q (w 0x494304882d00a2 0x15cc3478565059e 0x7244a24127824e 0x11d42bb857108d6) (w 0x92c093857508de 0x49430482270492 0x4962b282d50d1e 0x15c2093c63b0ca5)) (q (w 0x8a4304812706e6 0x1a3c16a8565024a 0x3cc0a98338824b 0x13d400f86b50a9e) (w 0x11d4092825305a6 0x15b416a85750712 0x15d43088572824f 0xb3c16982c3024e))) (q (q (w 0x1ae2093c2d50ada 0x49c2b8863b07a6 0x14c2093c68f05aa 0xfda19cc43f087a) (w 0xdce34783d3077a 0x11bc2b984150671 0x182c34d85770832 0xb0c3c0838706e6)) (q (w 0xb542ba868f05a6 0x6d42914339824e 0x158c3b683738ae6 0xc7434d824d0aee) (w 0x1df21d6c2f90c16 0xe44241827b0946 0x38a097c415025e 0x146c18084d10366))))) (q (q (q (q (w 0x12843248173025e 0x4be1c7810308ea 0xf341c884d102e1 0x4bc22d84590602) (w 0x192421e853b082a 0xe3c08184750942 0xffc1af87c88207 0x15a43818279056e)) (q (w 0x14c4324843f0206 0x1054243843d0942 0x1a3c11f82c30ae6 0x11d409383710756) (w 0xce42b882d50aea 0x1fb415b87568207 0xb4c16a84550206 0x40e19c8127059e))) (q (q (w 0xee430f813310a5 0x15dc33783d706d2 0x49c1d682cf0206 0xb542ba812504a6) (w 0x1dd2081c2d30d1e 0xf0c1f941278516 0x11641c38571025f 0x15ca099c43f0a1e)) (q (w 0x4cc2098415024e 0x1a6c16a85750586 0x14c424f849105a6 0x40c2b7843d0a76) (w 0x4ce3998562824f 0xb4c34d8127036a 0x8241458310824f 0x1e7a0b8c2d305aa)))) (q (q (q (w 0x6bc2b9846b0496 0x28408e86f90976 0x1a3c093857702e2 0xb4c34d81030ade) (w 0x11ac0e483f6824f 0x15dc2b8817187b6 0x1a6c093846f08ea 0xb542ba868f05a6)) (q (w 0x9cc0a981ce824f 0x49402b81710ae2 0x49c2b481030ade 0x182c34786b50a9e) (w 0x15c35941cf85a6 0x1ad406f854f0ac6 0x40c2b781250413 0x73c2bb81270ad2))) (q (q (w 0x34c104427b81a6 0x9ee13d835a8413 0xc7420c83730ac5 0x15d4169827b05f2) (w 0x73c2bb812705aa 0x224c00f86b4824f 0x139c13984130a9e 0x15bc12982c307d2)) (q (w 0xe24081836b024a 0x49c2b682d50aea 0x102c2f9840c839f 0x104c273427b88d2) (w 0xb542ba82c304f6 0x40c093836b0ada 0x73c2bb82d30c16 0x4641d741cf8ae2)))))) (q (q (q (q (q (w 0x79426b8489078e 0x1c7c20b83150de2 0x139c236853502ea 0x15cc1b084a10bb6) (w 0x15c423a8389039e 0x15bc347823f0586 0x49c2b681250206 0x10020e7c2d50aea)) (q (w 0x1054250864902ce 0xd843a2857708de 0x7962ba856d0ae6 0x4ce17c83050265) (w 0x11bc22b83c30219 0x65c1c6427b8aea 0x10fc32a827b0266 0x1a3c0e7823f0886))) (q (q (w 0x14ec29882c305a6 0x40c2b7846f087a 0xb542ba81270ada 0x7c104835a8267) (w 0x4cc20988930ad2 0x7941b582530aee 0x15bc0928127039e 0x1d1416a868f0206)) (q (w 0x73c16a81270d1e 0x6d44b185628207 0xd5c08182f908b6 0x11bc081843d0a76) (w 0x1e42092c5750aee 0x40c145832f112a 0x1fc4140853a824f 0xc741e18563036a)))) (q (q (q (w 0x15a417c846f021a 0x15cc1ab8413024e 0x15d42bb8125082a 0x1984004410d8206) (w 0x7ac08681338fa2 0x15cc1ab8127003e 0x40c0928413082a 0xd72086c5750aee)) (q (w 0x436081810d010a 0x1062092c1f50e01 0x5434d41278c1e 0xaec15281270e9a) (w 0x154302412786ae 0x11bc06980e10a9e 0x15a420c87890aea 0x7cc18e869b0ac6))) (q (q (w 0x15dc1ab835d024e 0x40c08681250aca 0x7c0f58132821b 0x4341ab860b061a) (w 0x7441fc41278206 0x1d34106835d0267 0xd5c18681270c16 0xd5a093c10d0206)) (q (w 0x40c08681270636 0x49e4408564821b 0x18920e7c61f0ae5 0xcba09dc13b0dce) (w 0x4da0f2c5690122 0xb9209bc0550386 0x15a4186857708e2 0xaec0488279129e))))) (q (q (q (q (w 0x125c0f08621057e 0x15405182510c4e 0x3842b1854f04e6 0xd7434082f901a6) (w 0x15c4081856506ae 0x6d42834055821a 0xc343d541b588e2 0x59c0da85770c16)) (q (w 0x15408685710ae6 0x158c08180a306ae 0x1d741b540558d02 0x4ec21187950e4a) (w 0x794262413b91ba 0x15dc23880a3011a 0x34c2b180550276 0x15c4081835d0d02))) (q (q (w 0x1443114055821a 0x179c2bb82510c16 0x11d40b3849f036a 0x34c1ab80550aea) (w 0xd7406f85630146 0x23608685710206 0xaf42b482790999 0x131427d8091065e)) (q (w 0x11d4046857312ba 0x1542ba810d0ae2 0x28c069835705f2 0x40c1ae80df0ac6) (w 0x2341a28564811b 0x3842b1854f0146 0x11d41ae80d301be 0x4342b880550aea)))) (q (q (q (w 0xf0c33940558206 0x40e1c28572811b 0x6bc18a808d08cd 0x87419b853d09f2) (w 0xc642fb408d823a 0x6d608e853e821b 0x8dc02281150a7d 0x1282022c1b50ade)) (q (w 0x114332835f0e8e 0x15dc23981b50ade 0x15cc13c8167021a 0x2cc04d87e50e5a) (w 0x1160018007008e 0x15d41af83bf0f0d 0x6413c847d080a 0xa3433e40198182))) (q (q (w 0x6600c800900d6 0x1ec05d81c900e1 0x1ba035c28d0e5a 0x1b0a009c72d0026) (w 0xd7c36b83bf004e 0x240098279080a 0x59c00c888100d6 0xf92009c5770ae6)) (q (w 0xd7c16b86d1042e 0x11f420281df0aea 0x59c2bb8279050a 0x2743aa8570804f) (w 0x86414a821100d7 0x9c17b82f310c6 0x15c2013c05f000a 0x125404e81950ec6))))))) (q (q (q (q (q (q (w 0xbcc04882190172 0x24146872d05ee 0x4c025804d004e 0x64440856500be) (w 0x19244ae84e5008a 0x59c29f81150942 0x4e2bb84730ae6 0xa540f084ad05e1)) (q (w 0xb9404886af0582 0x3040fc856500be 0xbbc19384048033 0x2c4004801904f2) (w 0x139432480130142 0x15cc0b3895d0942 0x4e2bb8473008a 0x64c17281a50955))) (q (q (w 0xb042b2809100be 0x3cc1bc81e10cc6 0x20641af83690ada 0x12d414580050e62) (w 0x662368511093e 0x8642b2805f00d5 0x2c434386b10cfa 0x257427280190012)) (q (w 0x4c145857708e6 0xa543cf4013808a 0xdac1d9841f0432 0x59c2b9881706be) (w 0x11b40da831502c2 0xe0200cc11d02be 0xc540b3816302ca 0x127c23681b50c2e)))) (q (q (q (w 0xc4c3c38820804f 0x1e34009406b862e 0xa4440c836b076a 0x1ee013857080df) (w 0x4c37684730ade 0xc5c18c88a70aee 0x15ba037c06f052a 0x15dc0098473036a)) (q (w 0x17c23c85888137 0x8c433385650ae2 0x48420985190ade 0x70423584690786) (w 0xdb40b3809b0632 0x15b410c806f0ae6 0x4741b0864a80df 0xdb40b386d70ade))) (q (q (w 0x1e7c13c80a10ae6 0x2c62b682f105ea 0x59c059c8170ae5 0x4c04d836b02c2) (w 0x11403780b10632 0x15bc00c807a80df 0x4e2bb801308e6 0x1e7c05084bb0ae5)) (q (w 0xc541d8821905ea 0xfd42b8401988da 0x1ee23b84790aea 0x8200cc11d0031) (w 0xeec2b240218d96 0xd7c36b86cd0432 0x128427286490802 0x842b9816712ba))))) (q (q (q (q (w 0x15bc44483d10ae2 0xf0c209807b0032 0xc640e0846b08d2 0x24e4022806f0026) (w 0x4e069856b0d2a 0x15da00cc1a103a5 0x120a010c47300f6 0x84c2b9404582e6)) (q (w 0x86010856a80df 0x1ee2d186910aa9 0x131204dc30d0751 0x2c61f789070146) (w 0x2ee1ae825506b5 0x165a060c11d0add 0x11c42ae410d8b2a 0x173442541218ac2))) (q (q (w 0xe0c22941c389a6 0x3cc305820b0d8a 0x79619184a901da 0xd740f280bb0891) (w 0x3ac0be846707e2 0x58406081d10d2e 0x5640af815d029a 0x99c2a940bb8042)) (q (w 0x5e43ef41e580a2 0x7e604280a483d7 0x2bc2d3888b0ac5 0x129c30081ad0146) (w 0x7e432d8053028e 0x1b1414b42098182 0xd6c254831d0546 0x114416a82db0892)))) (q (q (q (w 0x7ac0fc820911a2 0x56401087690176 0x584060815d02be 0x1542b340bb829a) (w 0x82605d862e83d7 0x3842cc85af0cad 0x2152105c0d301be 0x3b4173865702b6)) (q (w 0x12740a284d30cf2 0x6b426084c3091a 0x18ac1958599086a 0x5f40b686030812) (w 0x2ec10481d10e3a 0x2ee0b080c1029a 0x3b4079822b05cd 0x6b425f848b031a))) (q (q (w 0x74c1958195086a 0x195c0a98570835b 0x6b60d680e10416 0xf741ed84450ed1) (w 0x102421481ad07ee 0x19b437f41ad82c2 0x14e42de8709075e 0x11a41af836b0786)) (q (w 0x6b4355840b08ce 0x3040b6816b0116 0x14720d6c0bb02c2 0x794104c8ad0e6e) (w 0x3841fc860b041a 0x74c355832301a6 0x5e40be87fb10ba 0x58406081ad01d2)))))) (q (q (q (q (q (w 0x1a4c09d417d8176 0x10bc0b6813b8c7e 0x5f6010817d07ea 0x2140e9844b06b9) (w 0x43442087c4835b 0x1441fc81ad00be 0x1cc44d81d2835b 0x14c175812101c2)) (q (w 0x1cfa0f2c05100be 0x234c1be80e1073a 0x17c029810d0cb6 0x6b43bc87d5041e) (w 0x5b20d6c05103ca 0xf8c0ef80e910d2 0x1de446982650496 0x1afc35a806483cb))) (q (q (w 0x5b40b780e9000e 0x21a41d081de8417 0x82e1ce801b0416 0x18c41f180050e19) (w 0xdec13086150496 0xfe41fb81e50416 0x21ba0f2c7790faa 0x822105c0e111be)) (q (w 0x83e34d831d0d8a 0xb74045879f02dd 0x1f9c0ee879b0496 0xd6c06980df0412) (w 0x1de40f2820f06ae 0x5be10583f702c2 0x82407387fd02d5 0x34c06f83a70a5e)))) (q (q (q (w 0x5841ab835b0422 0x5ac045870683bb 0x83c07481db02da 0x5bc1b581dd0d7e) (w 0x5841fb83f90416 0xff40bc816c82df 0x5bc042802503a6 0x54c2f485c482df)) (q (w 0x5bc31741db84b6 0x2ec0be8021035a 0x3540ed40bb8182 0x4409080530242) (w 0x161c0e280e50272 0x1aec2b3809911f2 0xd72008c1cb003a 0x93c01b401d8e72))) (q (q (w 0x742a9807106b6 0xc7c01b413980a2 0x3540d5403786b6 0x186a06ac6570b32) (w 0x193c06a86bb05b2 0x4e401b8065003a 0x7040df833d01d6 0x20c043808b0022)) (q (w 0x19d40b68005000e 0x58406081cb038e 0x72405d817b035e 0xff40b640118176) (w 0x4405d817b004a 0xde3628628803b 0x226200ec01d0149 0x24141b5840b08c2))))) (q (q (q (q (w 0x19d404587df01d6 0x740df801102da 0x4601080bb02f6 0x29401080850725) (w 0x23e40298066803b 0x16ec00e814d03f2 0x941fe836f110e 0x221c15180678042)) (q (w 0x8401283fd06de 0x21e079801d02be 0x70c1d78387025d 0x129c28b802506c2) (w 0x19c2ac408b828a 0x221c043856f0116 0x53401283fd06de 0x30400e815f0042))) (q (q (w 0x21e001881c80cf 0x22e2e0846f0b7d 0x2ee39a86c106b5 0x2ea06ac4110ae5) (w 0x7401081f902ba 0x29c19b40bb80ce 0xbe434d831d0b4e 0x51c253862106b6)) (q (w 0x3040a681f900ae 0x22c00e815f0cb6 0x8405d877900ce 0x1a6c1a18658803b) (w 0x43438a835b03be 0x19c05d8779003a 0x4ca00ec02103f2 0xc342fa86d9041a)))) (q (q (q (w 0x159400e831f0c16 0x7409985f480af 0x5c434740678aca 0x72c234408b86ae) (w 0xd5c108808b0ffe 0x15c03385650bea 0x15e010801d07ea 0xfda033c3870ea9)) (q (w 0x61a045c7dd0e26 0x103c149807f039a 0x1a24355831b003e 0xf7400880eb0856) (w 0x15c12980210116 0x21ac0c340a7803a 0xa4c29c807f06d6 0x1aac18d801f081e))) (q (q (w 0x94c008842b0d12 0x3ac00e802100ae 0x7404583dd014e 0x22e33d801c8023) (w 0x8423484310c6d 0x15ba053c01d07b6 0x15c00e80af011a 0xbe4186845f0ad2)) (q (w 0x22c010801d014e 0x129c28b86708117 0x94c0608553028e 0x57c0a683c300ae) (w 0x10c411d408b8116 0xc3435583570d1e 0xf741ed80eb0116 0x8402b8253003a)))))))))) (q (q (q (q (w 0x84430540118022 0xfdc1f981d106ba 0x4400e802108d6 0xfea008c01d0bfa) (w 0x84231860b0746 0x22e00e801102ba 0x17c1ad80d30355 0x6bc01080570182)) (q (w 0x22e00e808b0382 0x8404581cb0c25 0x4441fc408b803a 0x1132046c15d03a6) (w 0x10a435e8573115a 0xc6c3008469054e 0xdc3168445092e 0x38406f815d04a6))) (q (q (w 0x17c008808b011a 0x30400e80570042 0x7644885728023 0xde06081670411) (w 0x48202bc525034d 0xda045c0530fae 0x1f5c36c80d30aa6 0xc8c186831f041a)) (q (w 0xda046c2db10de 0x2343ec808b0dc2 0x21bc191830d0022 0x125a01bc60b05b6) (w 0x22b42ec807b0cd2 0x1b1406580110182 0x11ac34986b50d02 0x4ec2b980370586)))) (q (w 0x8416a84490ace 0xdc23582b307aa 0x44010813b0ae6 0xdc0e587d6806f) (w 0x378042 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,576514084724539421),(8,16175153281),(9,123160000913441),(10,1085494518286459078),(11,968375634777677958),(12,9150431836257742291104),(13,127008760782983),(14,70730462468694406227099762),(15,1094496220117393614),(16,1835137),(17,127558852821160),(18,136905372737650),(19,70377133711467),(20,954875282531164297),(21,1288149349859328022),(22,136905372737755),(24,747734221765796387574675292166),(25,1837521980254511180),(27,139104932937857),(28,136905372631213),(30,113813211979915),(32,579422739617679909790434885779),(34,1747430194349965352),(36,856755455886031752880697458721),(39,1058470171944542347),(42,1843415),(43,94902890647218711393550342),(46,224855429701647),(51,16174424169),(52,1753239),(53,75264598429083513623601309),(55,15385147570105860448316),(60,28110587807869520008265734),(62,66498742345067554189582476),(64,1040449725315375251),(66,136905372737697),(67,127008761233547),(68,133605830647955),(71,116562393989269),(74,170430141087763),(77,76473192207307015183786188),(78,12322934001327489499150),(79,12987016787981905813536),(82,16913465473),(88,702640715297194006),(89,1017933926738837618),(95,76472675437228434505547921),(102,157232310468622),(103,157232310435854),(104,157236269858830),(106,124258908258418),(110,123709487816849),(113,222104838832168),(123,12618554794363857715222),(129,1058472919313989746),(133,1085496716705767562),(137,1049435480939176076),(146,127008090284239),(147,129207314268238),(148,172630640795674),(154,1612415125670535281),(155,827030392408698227366784401425),(191,139102986379445),(194,1040451924875927757),(204,170432422887465),(218,70377133662258),(231,1062978720179241074),(234,12027736546106740891654),(235,25995004526041467670028294),(244,576524531696025650),(245,1843286),(246,14462706768234112671750),(251,8929206034605582499975),(254,132506923172013),(255,65894353330339971014918343),(256,15200626076826045120544),(257,1035947225669820618),(259,891425031574052344718489354278),(266,76171292834334579537576138),(267,9187564034978970435768),(282,129758144356491),(286,183623811194950),(288,576509136654090262),(291,8855486620552029077654),(296,157232310493198),(299,199026839216202),(300,1504246261309063182),(301,216195874005630990),(302,1504245711217672206),(321,846853145309220564801958363154),(328,1094495670428213395),(330,121510733349021),(336,7627107077052457967525339045756980),(337,126453501190160),(340,1085495068377948360),(341,9187573055923731357903),(342,1360118426768850985),(344,1540279456911474710),(346,1540278906820018198),(348,8523382168583599734931),(357,118761685926067),(358,896344759624742151614636867626),(367,9298240005718076661856),(370,70370489188366),(371,1117024664419311718),(372,1558296054712582170),(374,1135030261869674529),(381,1881784085894620389390),(383,235847391854606),(385,1932092074401251350),(394,3481963),(402,1139544310683238557),(404,123709554925713),(405,139103321718941),(406,131956831289383),(407,1094495120471548054),(410,224851671465990),(413,12618090910408166268950),(415,157236269940753),(416,6774919088359793276237139554197518),(422,12987084341976316444752),(423,576511335945879578),(424,7637672708777528352904),(425,576514084523606048),(426,1117024664621220021),(428,70375925235738),(435,4206335084793312657414),(447,1058466323519627468),(457,132506252083360),(458,76171514204273961841959112),(463,166033839439889),(480,9187573052624592257192),(485,27447746566),(487,37783396492987538130485274),(495,132504909906093),(503,70370891841550),(506,16980582641),(513,70371965747238),(526,1711436585998581813),(528,61479310120983581885907971940762877992),(531,1121529913650462901),(534,9335174025161289031864),(537,1139547061408850093),(539,136905439977641),(540,1135043461982527668),(542,3383424),(544,216193674982375438),(548,1753111),(551,542264285573855104046893105174),(562,1121529912375304405),(566,3473536),(573,213856219643910),(575,216055242899462),(576,218254266155014),(577,213308745809960),(578,222652312666118),(581,3449143),(582,3481903),(583,576514084792041504),(584,3547451),(585,157232310493206),(586,70372502683670),(590,3514655),(591,3539072),(592,3440768),(594,990912328437547147),(597,70375656734734),(599,3408000),(601,8855491120847081283680),(602,3547447),(605,70376462041114),(606,157232310468625),(610,70370891874326),(613,157236001505306),(615,4722830402015615115286),(617,166033168400426),(618,563003285842886688),(621,30830486416546749686562822),(625,157235464585238),(626,3514703),(630,3449175),(631,136905507012789),(632,3514711),(633,576519582752784426),(635,414381198463385614),(637,3514715),(640,70374650470470),(642,213310893555784),(643,70372771119130),(650,8855419053355559501905),(651,3416427),(654,1288149350664634382),(655,1040451924674601102),(658,229707772936142854),(659,3416435),(660,70375925317682),(662,1139547611231772903),(665,596740296394545835536370335800),(666,3449191),(667,132505983885488),(672,508960090381549647),(673,127007485730951),(674,70375656783886),(675,70372771053594),(676,1035948325181448397),(678,133605831188693),(680,123155772473377),(681,13825605647),(700,238046415110158),(710,70376462188570),(717,4908897787115657044928363512463382),(730,11142914413083662532622),(739,75264598438096210168004755),(740,1080987065535692849),(741,1013431426086076558),(743,131956025983003),(744,1094503917638443206),(745,13872496542763753201752),(746,126458467762203),(747,98968060395691),(748,1288149350664634390),(749,576527279736946744),(750,927827293735485462),(751,1058466873409683663),(753,70372099932182),(754,544997684231667760),(755,3547423),(757,13892698183),(758,157236269940750),(759,166033436835854),(760,508960090113040416),(762,1139543211977072800),(764,3514721),(765,70374851346454),(766,16980091048),(767,157235464634390),(768,3416379),(771,73450766919249308088344720),(772,127008023109834),(773,139103322218696),(774,1139531116141191322),(777,139103322202272),(779,3547439),(780,16644964481),(782,1139547611231699122),(791,16913399937),(793,8301989710103177642144),(796,1139544311086096562),(798,126454307012635),(800,132505715417264),(802,127008761372879),(803,16644513965),(804,3449203),(806,133605831123122),(808,126458467663911),(811,1117024658647949328),(812,1117016417008984224),(814,932325396946477194),(815,166033436753934),(819,1139543212648317098),(821,1139543212648267957),(825,1630362445917413455),(827,132506990731465),(832,16711950493),(833,9298276039463032750258),(834,127007486189710),(835,1094495120404332698),(837,1117016417008943264),(838,118211393175753),(841,136904298930380),(842,15033663521),(844,119860592492571),(845,123709890977992),(846,136904298946720),(847,9298140911124588765262),(848,131955220676623),(849,1139543212648243404),(850,8634116677871190270156),(851,1094498968963555482),(852,129207314800838),(854,1094503917570711699),(855,118211594494102),(858,15101296785),(859,986402131270672523),(864,1135039612953886941),(866,10470162465),(867,1040449725517127830),(868,12765709902292852490266),(869,1094503917571219660),(870,129207784661199),(871,1139539913509396685),(873,8966176086146227085451),(874,75264598447103409489789108),(875,129207784521866),(877,62566634017987515883192342),(878,1121530463943221474),(879,170430141235250),(881,129207314800775),(882,968389382498762887),(884,8486475169637500305608),(885,136904298954967),(887,12322906976431257542670),(889,1053928084376207393),(890,73450914556265487358607560),(891,73450914551754191149842636),(892,70375925317658),(893,1139547611231781084),(894,129758143275051),(895,172630506954802),(898,190221686366282),(900,1117024663614005338),(901,1094504467595583665),(903,8707921672962785788108),(904,1139544312227045589),(906,15101239456),(908,12684976266),(909,8966135551550423122054),(911,1612345298024603689),(912,8966176092743297212554),(913,1013423729370775712),(915,166033437286448),(916,1932087675817869326),(917,9003105606939157643476),(919,4206317070394803175430),(921,15101296797),(922,9150634525732052992160),(925,9298240006267967611082),(926,1058470171139219594),(928,129207382008015),(929,118761684885527),(932,136354476007629),(936,67133519155187911042231414372339908647),(938,16175136913),(939,76171477315286115515269330),(940,1094504467595583690),(941,1139544311555875029),(943,1085496717980950733),(944,9150593985088197378198),(945,1085470876638642321),(949,127008761258150),(950,73450951463264434129682638),(951,1040450275608019079),(956,1135039612953878729),(957,120960977158219),(961,1085496717980852429),(963,136903762043084),(965,1089990971155439762),(966,139104060407965),(971,1121523866068074712),(974,1179663),(975,1094495670428688586),(977,1058462474557808840),(978,1630433370859986986),(979,8117414155484147122321),(980,986399382491603098),(983,129207784562827),(984,127007486197961),(985,188022394642514),(987,157236001505294),(988,13892698187),(990,121510599155912),(991,129206508986507),(993,5132063720829772909830683879964879),(996,9150666051479267909830),(1001,74962034905763282190721184),(1003,139104932864160),(1006,1139544312226742453),(1010,1094495120403939478),(1014,74962367014719950362837190),(1015,1094503917571096746),(1016,14020102025498287898653),(1019,12684951709),(1027,118211392708743),(1028,120410416398475),(1031,133605831139541),(1032,133605831098514),(1036,1094498968963571858),(1037,103365905481785),(1038,127008761233542),(1039,1612398074918617126),(1040,73450766923757856256327884),(1044,120410415939723),(1045,170432020283430),(1046,127008023109774),(1047,977399330801049742),(1048,1044962121573064870),(1050,194620672466983),(1051,1040450275608436886),(1052,76472638732920062094139546),(1053,234210822807764998),(1054,126458870366247),(1055,9335146996416699236506),(1056,9298244509316563935374),(1058,172631714603050),(1062,27179237391),(1063,129207784546474),(1064,70374046040086),(1068,131951865233435),(1069,1094503917638443174),(1072,9298172442926029996188),(1075,129758144512172),(1076,133605831221461),(1078,1085494518957547689),(1079,15101264017),(1080,103365435777184),(1084,199018853261410),(1086,8892398125847945208020),(1088,129207314800782),(1089,136354475982937),(1093,123709756276893),(1094,123709488201888),(1095,1013431426891849943),(1098,1094495120471548039),(1102,170432020283414),(1103,28040432517126),(1104,124258371321962),(1106,126457662259239),(1108,128653330300955),(1109,9335174031207529119901),(1110,14631010331),(1115,26105536522),(1116,123159127523343),(1117,41875225666782005104206695762565955729),(1118,1360215745761771534),(1119,1630371792169033826),(1121,1558298803491717149),(1122,8043708236834030223382),(1125,13893156879),(1127,26105569286),(1130,1139539912234213546),(1132,74962293205222908340297928),(1133,15101288605),(1134,136905506881717),(1142,8892398123648451748008),(1143,36572109206378306846474250),(1144,1121520017106231513),(1145,11438341440277997469723),(1148,136904298463389),(1150,139104396075184),(1153,172630506700850),(1162,1121528813870317752),(1167,57495520299320238845096499909224529946),(1173,9150666051479267508358),(1177,10469777441),(1178,136354072559643),(1180,15033565217),(1181,101166680875153),(1182,1139543212648317100),(1184,10552672637123050078222),(1185,138553095847963),(1187,62266173684723012628201606),(1191,190221686366290),(1194,13208337187767570735142),(1197,8302021240799134081227),(1198,3506304),(1204,576514084792107040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209313,get4 s2209313 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209313 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x660df81570031 0x1ad203dc09903d5 0xdc30c408b8b96 0x46008862f0022) (w 0x219a01bc7d70c5d 0xfd401c833107a6 0x21841ca836d0e2a 0xb41ad88f907fa)) (q (w 0x4401b83f5004a 0x15cc0b98420804b 0x45c296818f0352 0x149c24580a305f6) (w 0x125c24c856d0c02 0x1edc23880ef01e6 0x14c0a9825b0882 0x15c431785670892))) (q (q (w 0xeac02a854f0ac6 0x384069843b0022 0x96012808501be 0x19dc1b6402d814a) (w 0xf4433587dd0c16 0x15d423a8571127a 0x6ec00880e9004a 0x1db42b94037805a)) (q (w 0x2161b488668073 0x1b2c3b6886f0c0d 0x1c1437e814a811b 0x15e424d84fd091a) (w 0x195c3628053067e 0x29e17380f30022 0x23405380e10031 0xc7c17c8433115a)))) (q (q (q (w 0xc34384860b0646 0xdc07583d908d6 0x6601285fd0022 0x64075815911f9) (w 0x9405280370022 0x18640ae88fc8033 0x440128019005a 0x34c3b189388023)) (q (w 0x4600880208033 0x1bea010c05f01a1 0xbfc4ae4025803e 0xde18f809a805b) (w 0xb2024c21d0091 0x178a016c01100be 0x4425d81670286 0x26e1b48426811b))) (q (q (w 0x15ca052c28b0ae5 0x102c2b940a782d2 0x30620785728177 0xdba065c3690ae5) (w 0x101c2b940d187fa 0x4861438572821b 0x15ca097c2890ae5 0x441f64133851e)) (q (w 0x4ee008845c8273 0xd320a2c01107d5 0x10942b941698022 0x5be00883ee82db) (w 0xdb20b8c6870ae5 0x444b4417b87fa 0x61e353857282fb 0x15ca0c7c0110929))))) (q (q (q (q (w 0x4428041ab8e22 0x6ee3ab8572835b 0x15ca0dfc75b0ae5 0x4421e41c38ba2) (w 0x726008849e838b 0x12ba0e5c0110941 0x444ae41d18022 0x776008846c83b7)) (q (w 0x15ca0f2c54d0ae5 0x4426241eb8c9a 0x8263ac857283f3 0x15ca105c72b0ae5) (w 0xa442b9420f8fda 0x87640c85728427 0xd4a115c6dd0ae5 0x8542b942318022))) (q (q (w 0x8de41f8572842b 0x15ca11dc6f70ae5 0x18742b9423f90d2 0x93e34185728497) (w 0x15ca12ac6f50ae5 0x44247425b912a 0x9ce407857284c3 0x141a13dc8110ae5)) (q (w 0x1f942b942818022 0xa260088528850f 0x15ca145c8ab0ae5 0x14b42b9428d8e16) (w 0xa461558572851f 0x15ca14bc0110541 0x4420142a18fde 0xa9e0088544854b)))) (q (q (q (w 0x151a155c01110a1 0x442c642b38022 0xb3e00885da8577 0x177216cc0110fe1) (w 0x442fd42db8022 0x7de1fe81f685bb 0x15ca044c0890ae5 0x44255401f803e)) (q (w 0xbae3cf857285cf 0xd3a177c8210ae5 0x4446242fb8022 0xc061fe843685ff) (w 0x12ea182c8dd0ae5 0x216c2b943118022 0xc7600884ce8637 0x13ca18fc4ef0ae5))) (q (q (w 0x4400543238022 0xc9e008844e8017 0x902172c01105c9 0xff43c542418022) (w 0x7a600881e88663 0x15ca19bc6390ae5 0x109c2b943398daa 0xcfe0088532867b)) (q (w 0x15ca1a1c01106b1 0xf042b943458da6 0xc961928572869b 0x1be21a7c7210ae5) (w 0x1ab42b943538022 0xd86365857286b3 0x15ca1b4c4650ae5 0xcbc2b9436d8e36)))))) (q (q (q (q (q (w 0x441fe859a865f 0xdce2e3857286df 0x6d21bcc0110db5 0x4401341b58022) (w 0x1ae0358572804f 0x15ca008c0110161 0x942b94085810a 0x26e04d8572804b)) (q (w 0x2c62ce82c90b49 0x16121bdc5ef0add 0x16021bec5b11186 0x59c1a1438181ae) (w 0xcec27681ca870b 0x1ccc190888c8677 0xdf42d2432181be 0xe3643880f486fb))) (q (q (w 0x1672046c08d05c9 0x5221c7c57b01ae 0x22dc24180ef02a2 0x4ac0a340c7818e) (w 0x5260d18173036e 0x69c14481170ea1 0x121428584c90292 0x31405480f301e2)) (q (w 0x2340c78193015a 0x124425a861702ce 0x5260e586490392 0x5dc41588350801) (w 0x1214063850b02e6 0xaec18881170236 0x25c04980c30686 0x185c25a86490292)))) (q (q (q (w 0x30e0b381c90396 0x2cc0448083050d 0xc0c0ed4083843a 0x2ce02884f68113) (w 0x5262ad80270ac1 0x16a42d681530e4d 0x98430b85ab0aae 0x9dc19641538392)) (q (w 0x8762a982e482ef 0x1b320acc15907bd 0x32c32242778196 0x32c002827a8607) (w 0xe56065823e8723 0xfdc08a814d0549 0x77c107884f10fa 0xe441ca8293069e))) (q (q (w 0x1406581c301da 0xd5a002c1030006 0x5b422381df0492 0x14115839b069a) (w 0x40c0e181090196 0x14065881c800b 0x42622f8356800b 0xa4c08487970375)) (q (w 0x7cc11c820b000e 0x73c0ef81f1041a 0x32c42783610542 0xd841ab4109800a) (w 0x32c08481e5109e 0x117c00f820a8213 0x77a0b6c35703ca 0x32c0b681f1047e))))) (q (q (q (q (w 0x5b600283d706c2 0x1e8a0e7c2b703fd 0x1c6423541e583e2 0x82402181e50072) (w 0x424002816d0356 0x1bac223825482db 0x32c0e780bb0376 0x2ee1ab816d000a)) (q (w 0x2ea0d5c1330011 0x794387803903b2 0x8fc10480050196 0x39c01140398196) (w 0x2ea0e7c16b0196 0xe5401c81df049a 0xfe408280228177 0x7643b5820d042a))) (q (q (w 0xedc0b680050196 0x1cf2002c1090072 0x2ec06581df0f5e 0xe0a002c395000a) (w 0x2bc2b44039872e 0x1e603c82b08177 0x7840fa81ad0acd 0xcbc3678360820b)) (q (w 0xd8441b41098196 0x1dbc0d5416d83be 0x213c0218749057a 0xf5c1048229004a) (w 0x6fc0b68109000a 0x56404240258196 0x8aa042c20f07a6 0xd840e18085088e)))) (q (q (q (w 0xc3b781fb069e 0xdb40dd40038196 0x21606580070266 0x4260b58355039d) (w 0x42412780e71255 0x9ec090816d03b2 0x42600180850196 0x5b40acc1210579)) (q (w 0xf4c084416b86c2 0x24021820902d6 0x5ac4278003010a 0xcf419c40438196) (w 0x8bc40e827b056e 0x32c0b58003000e 0x175a042c0250086 0xc6c05380f501ca))) (q (q (w 0x24099837301aa 0x213c0018043010a 0xe01280cb02d6 0xbc055800f09b5) (w 0x5bc0fc8089058e 0x7b2012c27d0676 0x96412e847f04da 0x76c0b784e5012e)) (q (w 0x2160d781a68087 0x642044c6a105c9 0x29e19681c9096a 0x1b1a005c0d70015) (w 0x20a2055c1250662 0x179c0e4403b8076 0x3d60d1814681cb 0x42602880610b69))))))) (q (q (q (q (q (q (w 0x15f20a4c1490ab9 0x5ae16f85b305b2 0x5b641480611271 0x1b140b680d31115) (w 0x1b120b6c82900c2 0x5ba0d1c35b061e 0x20a4028816d0892 0x129434d868d0357)) (q (w 0x5dc0a441bb8466 0x1840a9810902d6 0x185c0dd816d1052 0x13c0e2853b0392) (w 0x186119817102f6 0x185c45e814d0a6d 0x1adc0ef80610392 0x13c404883903de))) (q (q (w 0xbd417c860902f6 0x8cc0b8882900a2 0x6ac11982f7050a 0x294179403b8076) (w 0x1861c58954809f 0x4261e982350215 0x6a2085c02d0ac9 0x4ea01ac1a7006a)) (q (w 0x23ba094c1b30252 0x1074094821f00ee 0x1c14010894f059e 0xfdc1c383c3015e) (w 0x9c42a7815f07f2 0x17e4248853b02d2 0x7240e2849d09f6 0x15d42a0857103b6)))) (q (q (q (w 0x1de2bb856905fa 0x4a606588ed0519 0x76a09dc0cb04f5 0xbea0a9c1e70e52) (w 0x90c13041698142 0x76c272826b04b2 0x5b6168836882d7 0x1e1c1a2825b128d)) (q (w 0x20c035831706d6 0x1ae0b6807d003e 0x185c0d8811b018d 0x2340e482bb0622) (w 0x7f42b840c78186 0x2bc1c2856f018e 0x2d42b4812302ae 0x6740dc80188237))) (q (q (w 0xaea091c30101d6 0x30e06180c70366 0x31e0ad819f03a5 0x5b62b880af0185) (w 0x24e42b4811b0246 0x9c2b7411b816a 0x15dc2b883a50136 0xc14145801905ae)) (q (w 0x39c0ce81b9063e 0xd1c00989330236 0x15dc03781d08137 0x31c037c1af0382) (w 0x15a4069809b01d6 0x4c499811b1272 0x244172409b868e 0x1c403a8051002e))))) (q (q (q (q (w 0x24ec057806b100e 0x3a40de804b02ae 0x15a4069811b0136 0x24cc1a389390026) (w 0x12e323893a802f 0x15a40ad806f03a5 0x174c14e82fa80d7 0x9d400781d7018a)) (q (w 0x1841a5834904de 0xe242f28377054e 0x14d40e2853101e6 0x1d2435240618396) (w 0x15ba037c303024a 0x1bbc10c83c30412 0x17c137809d0272 0x1842b6806f0aca))) (q (q (w 0x7140ed852109ca 0x74c0a68569055e 0x3ac0dc80190ae2 0x34c009857500d6) (w 0x24cc49c80170096 0x4344504061868e 0x1d84339811f0472 0x2441e1804d008e)) (q (w 0x5fc235846900fa 0x15a42b2801f0042 0x11e0e083250096 0x4cc17280910ec1) (w 0xd44039800900a2 0x9e417d404d821e 0x5fc0bc82f90182 0x201c02681a10306)))) (q (q (q (w 0x77424e8315008e 0xc9405781cd03b6 0x4c2b480d30382 0x5c49983471272) (w 0x5e4060404780c2 0x4d42b8406b8306 0x1343aa883104e6 0xe3403580eb0222)) (q (w 0x73410c82790dca 0x12c0578705129e 0xbf403089391266 0x4c2b480470aee) (w 0x14d40ed84fb068e 0x5c2ba80d30396 0x2f413c8168809b 0x22ea035c18100d6))) (q (q (w 0x48404782fb0142 0x10e4060406f84f2 0xc6c03782cb0dd2 0x1ac0758111020e) (w 0x139427d80490ade 0x1dc0ed82c30696 0x34c0268565003e 0x24e449980170096)) (q (w 0x11c2bb82fd00c2 0x71c1a380130ad2 0xbf41e7401f80c2 0x7042bb80af02ce) (w 0x640b64047835e 0x24cc02380b5068e 0x24cc05a80c28033 0x4c2b480af003e)))))) (q (q (q (q (q (w 0x105419f4047868e 0x15bc47e857705fa 0x11c2b8815f070a 0x640ca8939015e) (w 0x15a400b8575003e 0x15aa009c3470026 0x182439a401780aa 0xb5415487bd02ba)) (q (w 0xd741ad839305a6 0x6a444f82b28033 0x8a00fc1c90922 0x4c00b40238196) (w 0x5e1c085aa8027 0x11e2d680d70b05 0xb02024c0d90291 0xbea025c2bf105e))) (q (q (w 0x64a026c1f90e86 0x3fc156405582ce 0x1ae18e856c80c3 0x3c017824500f1) (w 0x5bc0be84f1040a 0x16740ed824103f2 0x1672007c33b06de 0x26402a406f815e)) (q (w 0x163c2f885b680ab 0x132c012806e80e3 0x159c0ed849d0132 0x86010859e804b) (w 0x4da039c0270b41 0x2bc01640778586 0x264001856680f3 0x14441640038122)))) (q (q (q (w 0x23e0f0828280fb 0x1e62b480790ac9 0x1da01ec03d0e79 0x76c11885e709ca) (w 0x28401640778392 0x4bc1ac813a8137 0x1da05ec0cb030e 0xc643bd407784e2)) (q (w 0xbe4050804e8183 0x159a027c17d03f2 0x28419340c3850e 0x7c400a40c783f2) (w 0x39e16480c6802b 0x1760b7805d03f1 0x17602e80970669 0x13a074c1a50325))) (q (q (w 0x29416182c10122 0x154a027c12503ea 0x127406782db01ba 0xaac2b240cf83b6) (w 0xc2c44782ee81d7 0x12f42a741078612 0x41c4ad82ea821b 0xf241d74107824a)) (q (w 0x4b41d7410f8232 0x26406141118232 0x6fc3e140c38122 0x5640ef411986d6) (w 0x12c08481ef0d46 0xb0c02641198232 0xad2026c2fd09aa 0x46e0f3815305c6))))) (q (q (q (q (w 0x47e27f816b060d 0x23f2090c73b05e9 0x48e333893d0262 0x33a08fc29f023d) (w 0x26407540cf80f6 0xb6a067c0cf0ace 0x2bc02640eb91b6 0x4b62b4856b0aee)) (q (w 0xc1a067c0cf0ad5 0x9c2f8809f053e 0x17bc077812b02aa 0x10c11282890cbe) (w 0x2b426f84ff0962 0x5ac12883cb119e 0x127430b805f005a 0x76c0e480770a06))) (q (q (w 0xb841b88167038a 0x159c04b80930132 0xaac06780790132 0x26c14340438aca) (w 0x2642b3804300f2 0x159415585650122 0x16cc25988788087 0x70420a894080f3)) (q (w 0x1941af87a707fe 0x1bc0be82f90c8a 0x33428e89350642 0x20403f849d0c92) (w 0x7dc0ed81cb000e 0x1b1c13c82c30156 0x159c4168051024a 0x1fe02180910132)))) (q (q (q (w 0x2400d86a901a1 0x20b403f803b0572 0x24404c856703ea 0x17ac07b407f8086) (w 0x13c4028882d0ace 0x1fc02181db02de 0x1f603e816e8103 0x10a04dc8cb02dd)) (q (w 0x41404d407d80fa 0xb0c437879c8137 0x33e08282668157 0x5bc028856b0156) (w 0x66a055c07f0086 0x21340b980d18972 0x2a408e828900c2 0x159c1648167113a))) (q (q (w 0x144440856f0136 0x5bc0fc848b0c2e 0x1f402181cb0392 0x1f6055807f0102) (w 0x20b402885ed0ad1 0xca03fc0990ace 0xf2c2d181410402 0x1540ca800d122a)) (q (w 0x3c03782c3113a 0x20b42b38681004a 0x5bc0fc85d900a2 0x10c129837100fe) (w 0x122c0ed849d038a 0x1e1a006c07d0396 0x2642b38125030a 0x3e006807d0086)))))))) (q (q (q (q (q (q (q (w 0x11ec012c4b70335 0x15414480fd02e6 0x16c0b3889d0152 0x220441685670ade) (w 0x5bc0fc8051005e 0x72c245800d001e 0x36021807d0876 0xc8c1af81870a3d)) (q (w 0x220410c856f023a 0x132c02880a104ca 0x159c00680430f6e 0x13c2b5400f81ca) (w 0x3c021800d020e 0xbe16e8568801f 0x3e2b38099001e 0xfc00482570035))) (q (q (w 0x15bc30481330432 0x244001882d0d8e 0x340e8809b0a2e 0x10c00781250586) (w 0x47439783228007 0xba007c56f001b 0x8a00dc5670132 0x77c011c39710da)) (q (w 0xbe06580bd0ebe 0xd72019c0df0fa5 0x2140e9403f8586 0x1ad2021c14d027a) (w 0x1d42027c86f11e2 0xf2c08b84850a1a 0x240c01a81a70152 0x72c32481670576)))) (q (q (q (w 0xd607881c90922 0xd404680c501e9 0x12440ca80550086 0x7240c7848b0c2e) (w 0x159c04c80d30396 0xdc401ac1670026 0x24e4001407d8006 0x4bc32e851e80ff)) (q (w 0x20601d821305e6 0xe0c02080b70225 0x71c0c7838d02c2 0xa403a4041832a) (w 0x1040e987f70172 0x1aa4031800900d2 0xc5c0f886850f62 0xa601d82950626))) (q (q (w 0x6540c78165001d 0x6bc1a9856e801f 0xbc410c800f03a6 0x16428f812f017a) (w 0x284172805100b6 0x34c1b880290102 0xc00985670132 0x150c004400f80fa)) (q (w 0x14428f83130426 0x3c30b814d06f6 0x1f413b803b0392 0x233c02286de8013) (w 0x53c078852500ae 0x2b40a3865f01f6 0x185c0e5848b018a 0x4c2b381c90922))))) (q (q (q (q (w 0x22fc176400f823a 0x147c0f5833706be 0xb941a1805102c2 0x240238017001e) (w 0x9dc0e885170132 0xc009856700fa 0x124060800c8013 0x16d42e480f10ade)) (q (w 0x31405680a906f6 0x15440e486170142 0x99410c800c802f 0x156c1a1802982ca) (w 0x14402d805900a6 0x9dc004801705ca 0x4c2b3809906e2 0x250a004c07d0006))) (q (q (w 0x5e05785cf00e6 0x74c29281950dbd 0x5340a8814f01e2 0x5c1bd865f0382) (w 0x34c06280ad0b9e 0x72430b81cb0916 0x1062b780130ace 0x14402d80590051)) (q (w 0x11617283430053 0x159c04c83710082 0x15bc03e80090026 0xa417240498006) (w 0x1241c788ad0dfe 0x2404c83710ade 0x159c0e4849100fa 0x2072004c0030026)))) (q (q (q (w 0x1b5c342806304be 0xa601e87bf03be 0x219c1e181450ae1 0xe1c34a80cb1276) (w 0x65407680430636 0x7ac0b086df0326 0x124400480cb0052 0x72c0e485210916)) (q (w 0x159c04c80d3038a 0x1fc03e80030026 0x86c16285048013 0xb3403c81e30f66) (w 0xbdc1b2828304f2 0xf2c10c850d09d6 0x197c078800d119e 0x28406280ad0152))) (q (q (w 0x13c42b7811d0132 0x145c0e4861703b6 0xb84009856703a2 0x138c01385968053) (w 0x264014803d8112 0x159c0ed849d0ade 0x3c02340298026 0x3410c82f50632)) (q (w 0x2b4054865f01e2 0x72430b80a1018a 0x11e27185648087 0x2641b880290086) (w 0x12742b7800900fa 0xc009856703b6 0x26400b803c8053 0x4c2b381db093a)))))) (q (q (q (q (q (w 0x10602088ac807b 0x76c24e8029008e 0xc00985670132 0x6940a540298012) (w 0x77c3b580ed0326 0x2840628121045a 0x185c0e5848b0132 0x11c00985670392)) (q (w 0x76c24e80cb0132 0x1eca024c0130ace 0x58406a82791106 0x77c3b580ed0326) (w 0x122c024828f0d9e 0x2640ed81cb09e2 0x2f406580130ace 0x1f401480090006))) (q (q (w 0x78404386d68093 0x145404e823d0432 0x2bc2e7869900de 0x1c09d4057818a) (w 0xbec10c82790dae 0x32c2cb869f0d92 0x1e2c581db09f6 0x12742728057008d)) (q (w 0x4c2b3809903b6 0xa406580090006 0xcca004c04900fa 0xbd43d4812f0a6e) (w 0x3410c87b105ee 0xdec32f814d01e2 0x28406280ad0152 0x72430b856f06e2)))) (q (q (q (w 0x13a404782688053 0x59400680010432 0xd0c028805b00b2 0x76c278809905ca) (w 0x53432080148093 0xa4306837b046e 0xb8402480a1018a 0x15bc004807d06e2)) (q (w 0x4c2b381c90c2e 0xdc402240158006 0x159c00a80bb0132 0xc2b7807d0026) (w 0x78401c81de802b 0xbd4141812f0a6e 0xf2c10c84eb05ee 0x53407680f1001a))) (q (q (w 0x2b4054837b0cbe 0x2641b880a1018a 0x185c0ed84f10ade 0xb8400985670392) (w 0x2403e8099008e 0x4c2b381db093a 0x442014c0150006 0x12c4286815506ca)) (q (w 0x3ec07888cf0796 0x1bc1bd865f01b2 0x72430b856f018a 0xa402381d10a2e) (w 0xdc40ed849d002a 0xc00985670132 0x5600483e700fa 0x77a011c0cb0045))))) (q (q (q (q (w 0xa606580bd0ebe 0x74c05781af0501 0xe6408281290162 0x654076831b0206) (w 0x7ac0b0818f0326 0x34c148878303be 0xa40e5848b0132 0x2403e80cb0046)) (q (w 0xc0098567002a 0x138c00388b88073 0x127401c80bb05ca 0x48c011802903b6) (w 0x159c04c80150196 0x2403e80030026 0xd7c45f8570800f 0x1a4c3e485770ade))) (q (q (w 0xd7416181050e46 0x74428b80d30c26 0x14401f80ce8013 0x264069801705ca) (w 0xd6a00ac0130ace 0x34c0048015006e 0x1bca004c0070006 0x8744458571001e)) (q (w 0x4c2b3809901a6 0x138c01388a8801f 0xc3c2b885650aee 0x26400786b5061a) (w 0x159c00381db093a 0x3e00480030026 0x5c01e84e30b21 0x159c0ed849d0132)))) (q (q (q (w 0x22b402340158026 0x3c00a832b002f 0x34c0ed849d0012 0xc00985670132) (w 0x222c0024009800e 0x21bc32c823a801f 0x9dc00786c5009e 0x4c0698009000a)) (q (w 0x26003807d0006 0x1de416181050c65 0x34c1ae85f50e2a 0x196400e81de801f) (w 0x56309869d0ef2 0x34c47c80130d15 0x741958778803b 0x76c24e8015002e))) (q (q (w 0x159c04c80d3001e 0x2403e80030026 0xbc0024003800e 0x1c03e80090006) (w 0x3cc0da85ba8007 0x4740b3838511e6 0x72430b81cb0916 0x1e18c878c800b)) (q (w 0x1c2ac80bf07c1 0x18342bf839f0632 0x284051832d01e6 0x4740b3838511e6) (w 0x72430b81cb0916 0x1562004c003000a 0x3cc2bf839f01b6 0xe1447980a3065a))))))) (q (q (q (q (q (q (w 0x15bc08e800902ce 0x72430b81cb0916 0x17c08f40098006 0x229402e8071013e) (w 0x2b441e832d01e6 0x59c1c288f30146 0x714281811d0012 0x72430b81cb0916)) (q (w 0xc2b7800508aa 0x3cc02a400585c2 0x260098567006a 0xe1437f865111e5) (w 0x1244004800502ce 0x72c0e4848b0c2e 0x162b7811d0006 0x64a007c0270b75))) (q (q (w 0x3cc0a8814f0a4a 0x56056800f0e4e 0x39c030884501a1 0x16b405385c5109a) (w 0x122c2b7811d002a 0x72424886170396 0x16c26580a90132 0x560ed849d0f6e)) (q (w 0xc6400387a505e9 0x5440a78524800f 0x3cc0c98859003b 0x54003857f0e4e) (w 0x124c05080ad00b6 0x47404c84cb0f6e 0x1404185670ade 0x72c24581db093a)))) (q (q (q (w 0x74428b81c90c2e 0x16da00ac00306d6 0x474173800f801e 0x53440d81908047) (w 0x3c014c72701e6 0x8c0628353035e 0x72430b81cb0916 0xb9c021400f81a6)) (q (w 0x882011c11d018a 0x1364006828303aa 0x11fc01484e909ba 0x5940d780010902) (w 0xd0c1a9805b00b2 0x3c01184e305ca 0x185c00a80d30132 0x72424e84f10916))) (q (q (w 0x20c2b381db0396 0x15bc001836b05c2 0x9c4a14001800a 0x7415240158b9e) (w 0x1342d14023823a 0x16401185ad0b8a 0x3342b380970316 0x5426581f90686)) (q (w 0x7200ac1db093a 0x3cc17388f300b6 0x175405685cf0e4e 0x185c0e5848b023a) (w 0x40429240238392 0x6dc05a837d052e 0x132429582790256 0x213412580d5054a))))) (q (q (q (q (w 0x58c0c5818900b2 0x334049809702c2 0x8c0fc834306a6 0x127427d801508aa) (w 0xdac0e281db0a62 0x142b7811d0006 0xf1c0db40158002 0x16dc1b280d710f2)) (q (w 0xa428584c90b52 0x185c28b8455109a 0x58c0b281af0916 0x7240e8800f05ca) (w 0x2641a183530396 0x34c00985670082 0xc0028001002a 0xc2b640018ade))) (q (q (w 0x100414e827e800b 0x1342dd4015880a 0x2742b840238b3e 0x5ac1e584df044a) (w 0x139406480970aca 0x64a013c0ad03b6 0x9a017c2ab114a 0x1b3401782e10756)) (q (w 0x122c0b3800102f6 0x1b3408580030396 0x9e001817b0002 0x2354123842d0095) (w 0x66c096856501f2 0x24400180010876 0x88c48f4035832a 0x170c2d282010016)))) (q (q (q (w 0xdc0cc883a806f 0x131c26e8173006a 0x11ec240882b096e 0x45408b8143027e) (w 0x25c02880590ace 0x132c15d83110126 0x2ec01681f9019a 0x41d58167004e)) (q (w 0x76c27d849d038a 0x134a013c1cb0916 0x163c2c981a5003a 0x14402d8881005e) (w 0x2b4061816f0556 0x185c0e5848b0142 0x177c2b2401d8392 0x294161817d05f2))) (q (q (w 0x132c0488567065e 0x127400e802d03f2 0x3cc40f401d83b6 0x42c2b680358096) (w 0x14402c856706ce 0x132c0488093012e 0x7405d81f9019a 0x127400083ab004e)) (q (w 0xc0e5853503b6 0x3a4173401d8ad6 0x314002802781e6 0x72c24585670132) (w 0xde00e80058026 0x260e5848b0011 0x159c04c80c5004d 0x2400e40398026)))))) (q (q (q (q (q (w 0x14940958030807b 0x58c1b3871f003e 0x3cc0c98191012a 0x7e02d80590ada) (w 0x185c01e803705ca 0x72c0e4848b0a6a 0x26400180010756 0x600e80130ace)) (q (w 0x159c2aa80770d31 0x7605080990186 0x18f40da80070b75 0x2bc479865101e6) (w 0x4741c281670142 0x72430b81cb0916 0xc600181d10a2e 0x762a9801d02dd))) (q (q (w 0x32406182e70b3d 0x65410b40378142 0x6442af82c305e6 0x31c0738295044e) (w 0x210413282a30ace 0x1c02880530106 0xdc008816f0056 0xdac05080af003a)) (q (w 0x122c0ed849d023a 0xc0e885170396 0x76c24e810d0062 0x159c0738024803b) (w 0x58c0c888cf01fe 0xbc45287270106 0x72c245858f0d32 0x12742ff81c90c2e)))) (q (q (q (w 0xdc0b7805b03b6 0xc08e8031015e 0xfdc1e18378804b 0x4740578037004a) (w 0x960af80310006 0x2e005804d036d 0x162c1bb81e10095 0x554080800b0b3e)) (q (w 0x20c25884c70256 0x14402c88b7054a 0x58c0c580910ace 0xd4c0fc84cb019a) (w 0x1b40128343005a 0x127429a8031003a 0xdac1f381db0396 0x42b7811d0006))) (q (q (w 0xa6414d817c8017 0x38c0ba81e904fe 0xa9c415811701fe 0x541b180f305ce) (w 0xf2c242850d09d6 0x2bc0b380970192 0x192424580a9015a 0x1b3432840158396)) (q (w 0x5200ec02f0326 0x72c245801d0132 0x59c0bd83ab015e 0x4b43668564802b) (w 0x5404c8567005a 0x4005817b0246 0x2c00a81f90006 0x65c10340158006))))) (q (q (q (q (w 0x14d40c6871f01c6 0x45c28981cb0916 0x22dc2428367034a 0x30c328859f006e) (w 0x24c05080af015a 0xd42b2401d812e 0x72c29a802d0046 0x76c24e80cd00a2)) (q (w 0x159408487868047 0x2441fa8023065e 0xd9c01680990ace 0x76c24e80cd00b2) (w 0xeac04980970006 0xbe446c82ea804b 0x29416186af02fa 0x1592015c083065e))) (q (q (w 0x9401580230232 0x334028805906ce 0x2441d581db093a 0x2642b380970126) (w 0xc00e8003005a 0xdd200ec3ab07ce 0x1754328855500ce 0x14415581268047)) (q (w 0x14c1b3802302de 0x72c0b7853500b6 0x2b405483ab0006 0x2c00a801d015e) (w 0x5400e81f90002 0x2e2b580010016 0xd9408740098012 0x16ec258850d02aa)))) (q (q (q (w 0x3c400388cf0796 0x197c31e85d501de 0x2840628039028e 0x185c0e5848b023a) (w 0xc0e885170392 0x343dc858e800f 0x14402d80590052 0xb942718165035e)) (q (w 0x185c003834306a6 0x72c0e4849d0916 0x41f3856f03b6 0x159c04c800301a6) (w 0x2400580d90026 0x16002800a8003 0x122c29a8617003d 0x2640e581c905ca))) (q (q (w 0xeac00280130ace 0x2c00180090002 0x1603d80018ad6 0x2605d800783f2) (w 0x192005c0eb0001 0x1d04185837f10de 0x3601d86e31102 0x34005c0050015)) (q (w 0xe4a006c0090002 0x15241bf401582be 0x2cc2b4401d86ba 0x80c17c85cb0432) (w 0xc00e835d06b6 0x159c04c80d30002 0x1aa00ec00d0026 0x443785650586))))))))) (q (q (q (q (w 0xc00985670132 0x7e06980010346 0x82011c00d003a 0xca42b282c3063a) (w 0x860ed849d0132 0x8c2b38099002d 0x4c00e81db093a 0x46c1a04025801a)) (q (w 0x154c17285d50d32 0x26400080250042 0x13c427280230ace 0x34009801d03b6) (w 0xe42ea40258006 0x154c0e482e5096a 0x740118025002a 0x26400180d30002))) (q (q (w 0x3600680130ace 0x22a00ec8db0001 0x40b7801100a2 0x42011c01d000a) (w 0x7401180e1000a 0x3c2b740118002 0xc00680010c26 0x4c2b3809901a6)) (q (w 0x7c005800f8022 0x844360400b801e 0x1a74309835b0d16 0x42007c01906ba) (w 0x236c00780e10d8a 0x3e000800b001a 0x4007807b05b5 0x54362400f803a)))) (q (q (q (w 0x2c00e800f01a6 0xc84019400b8002 0x3400580010d02 0x344568006801b) (w 0xba42b440078016 0x6b40f082630432 0xd7435a82c305f2 0x22b4172805101a6)) (q (w 0x13ec2b380990016 0x1b14000801303b6 0x6a003c00d000e 0x36000800b01ba) (w 0x2c006800505fd 0x2c0104005800e 0x4c2b38003000e 0x1752000c001000a))) (q (w 0x12d410e8553004e 0x159c04c80010392 0xc00580050026 0x2c0044001800e) (w 0x127400380168007 0x42b3809903b6 0x180130016 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h23 h32 h55 h59 h61 h76 h95 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u96 := (R (R (R Z3925 u12 12) u32 32) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u27 := (R (R (R Z3923 u12 12) u76 76) u91 91)
  have u29 := (R (R (R Z3924 u12 12) u76 76) u93 93)
  have good : Claims4 f s2209313 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1795 u97 97),(R (R Z2934 u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R Z2088 u33 33),Z3321,(R u65 Z443 65)⟩,⟨(R u18 Z983 18),Z2335,Z3756,(R u18 Z983 18)⟩,⟨(R u82 Z1328 82),(R (R Z2642 u119 119) u123 123),Z3956,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1874 u33 33),(R Z2991 u50 50),(R u65 Z129 65)⟩,⟨Z618,(R u34 Z2131 34),Z3488,Z618⟩,⟨(R (R Z1074 u81 81) u93 93),Z2370,Z3826,(R (R Z1074 u81 81) u93 93)⟩,⟨(R (R Z1444 u76 76) u91 91),Z2691,Z4128,(R (R Z1444 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1906 34),(R Z3093 u59 59),(R u65 Z238 65)⟩,⟨Z723,(R (R Z2222 u111 111) u123 123),Z3594,Z723⟩,⟨(R u23 Z1135 23),(R u63 Z2399 63),Z3880,(R u23 Z1135 23)⟩,⟨(R u96 Z1542 96),(R (R Z2752 u119 119) u125 125),Z4161,(R u96 Z1542 96)⟩⟩,⟨⟨Z330,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3221,Z330⟩,⟨(R u96 Z823 96),Z2276,Z3683,(R u96 Z823 96)⟩,⟨Z1235,Z2499,Z3917,Z1235⟩,⟨Z1746,(R Z2802 u114 114),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z1810 34),Z2947,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),Z2096,Z3328,(R u65 Z450 65)⟩,⟨(R u82 Z1000 82),Z2356,Z3765,(R u82 Z1000 82)⟩,⟨(R u27 Z1344 27),Z2652,Z4103,(R u27 Z1344 27)⟩⟩,⟨⟨Z186,Z1881,Z2997,Z186⟩,⟨(R u29 (R u15 Z630 15) 29),(R u98 Z2154 98),Z3539,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u18 Z1083 18),Z2376,Z3837,(R u18 Z1083 18)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2699 u114 114),Z4135,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z277,(R u98 Z1936 98),Z3112,Z277⟩,⟨(R u15 Z735 15),Z2229,Z3603,(R u15 Z735 15)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2450,Z3884,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z2762,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z2010 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R (R Z351 u79 79) u87 87)⟩,⟨(R u82 Z910 82),(R Z2300 u61 61),Z3703,(R u82 Z910 82)⟩,⟨Z1271,Z2525,(R (R Z3930 u12 12) u76 76),Z1271⟩,⟨(R Z1768 u33 33),(R Z2880 u55 55),(R Z1768 u33 33),(R Z1768 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),(R u65 Z115 65)⟩,⟨Z512,Z2109,Z3339,Z512⟩,⟨(R u82 Z1011 82),Z2361,Z3789,(R u82 Z1011 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2665,Z4109,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z206 1),Z1892,Z3010,(R u1 Z206 1)⟩,⟨Z651,(R Z2193 u59 59),Z3545,Z651⟩,⟨(R u82 Z1103 82),Z2380,Z3858,(R u82 Z1103 82)⟩,⟨(R u29 Z1507 29),(R (R Z2724 u55 55) u61 61),Z4139,(R u29 Z1507 29)⟩⟩,⟨⟨Z300,(R Z1955 u104 104),(R (R Z3120 u123 123) u128 128),Z300⟩,⟨(R (R u15 Z750 15) u31 31),Z2252,Z3633,(R (R u15 Z750 15) u31 31)⟩,⟨(R u23 Z1189 23),Z2459,Z3896,(R u23 Z1189 23)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z2781,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R Z403 u104 104),Z2020,(R u63 Z3266 63),(R Z403 u104 104)⟩,⟨(R u27 (R u23 Z934 23) 27),(R (R Z2323 u111 111) u125 125),Z3722,(R u27 (R u23 Z934 23) 27)⟩,⟨(R u18 Z1290 18),Z2594,(R (R Z3936 u12 12) u76 76),(R u18 Z1290 18)⟩,⟨Z1778,Z2898,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1852,Z2969,(R u65 Z125 65)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u34 Z2119 34),Z3463,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u29 Z1032 29),Z2365,Z3805,(R u29 Z1032 29)⟩,⟨(R u27 Z1403 27),Z2680,Z4114,(R u27 Z1403 27)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1900 u97 97),(R Z3017 u114 114),(R u65 Z226 65)⟩,⟨Z717,Z2200,Z3586,Z717⟩,⟨(R u82 Z1119 82),(R u63 (R u15 Z2392 15) 63),Z3868,(R u82 Z1119 82)⟩,⟨(R u96 Z1538 96),(R (R Z2747 u119 119) u125 125),Z4156,(R u96 Z1538 96)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R Z1982 u55 55),(R Z3199 u61 61),(R u23 (R u15 Z314 15) 23)⟩,⟨(R u15 Z786 15),Z2261,Z3644,(R u15 Z786 15)⟩,⟨(R u96 Z1223 96),(R (R Z2484 u111 111) u128 128),Z3912,(R u96 Z1223 96)⟩,⟨(R u98 Z1735 98),Z2788,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2064,(R u63 Z3272 63),(R u1 Z424 1)⟩,⟨Z970,Z2329,Z3738,Z970⟩,⟨(R u82 Z1316 82),(R (R Z2620 u55 55) u59 59),Z3949,(R u82 Z1316 82)⟩,⟨Z1791,(R (R (R Z2910 u104 104) u119 119) u128 128),Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1796 u97 97),(R (R Z2935 u59 59) u61 61),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R Z2089 u33 33),Z3323,(R u65 Z446 65)⟩,⟨(R u18 Z985 18),Z2339,Z3758,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),Z3957,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1875 u33 33),Z2992,(R u65 Z130 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z2145 98),Z3495,(R u29 (R u15 Z621 15) 29)⟩,⟨Z1076,Z2371,Z3830,Z1076⟩,⟨(R u29 Z1455 29),Z2692,Z4129,(R u29 Z1455 29)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1910 34),(R Z3094 u59 59),(R u65 Z239 65)⟩,⟨(R u15 Z725 15),Z2223,Z3595,(R u15 Z725 15)⟩,⟨(R u23 Z1141 23),(R u63 (R u15 Z2401 15) 63),Z3881,(R u23 Z1141 23)⟩,⟨Z1546,Z2753,Z4163,Z1546⟩⟩,⟨⟨Z333,(R (R Z2006 u104 104) u111 111),Z3223,Z333⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2294,Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3918 u12 12) u76 76),(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1751,(R Z2804 u114 114),Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),Z2102,Z3333,(R u65 Z452 65)⟩,⟨(R u82 Z1007 82),Z2357,Z3773,(R u82 Z1007 82)⟩,⟨(R u27 Z1355 27),Z2655,Z4104,(R u27 Z1355 27)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1882,Z2998,(R (R Z191 u66 66) u76 76)⟩,⟨(R u15 Z631 15),(R u98 Z2157 98),Z3540,(R u15 Z631 15)⟩,⟨(R u18 Z1087 18),Z2377,Z3848,(R u18 Z1087 18)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z2700,Z4136,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z287,(R u98 Z1937 98),Z3117,Z287⟩,⟨(R (R u15 Z747 15) u31 31),Z2235,Z3613,(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2453,Z3885,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z2767,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z2013,(R (R Z3227 u125 125) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2307,Z3706,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3931 u12 12) u76 76),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨(R Z1769 u33 33),(R Z2881 u55 55),(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1840 98),Z2965,(R u65 Z116 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z2112 u97 97),Z3341,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z1012 82),Z2362,Z3793,(R u82 Z1012 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2673 u50 50),Z4110,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z207 1),Z1893,(R Z3013 u114 114),(R u1 Z207 1)⟩,⟨Z653,(R Z2195 u59 59),Z3575,Z653⟩,⟨(R u82 Z1107 82),Z2381,Z3859,(R u82 Z1107 82)⟩,⟨(R u29 Z1509 29),(R (R Z2726 u55 55) u61 61),Z4140,(R u29 Z1509 29)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1958,(R (R Z3122 u123 123) u128 128),(R u23 (R u15 Z308 15) 23)⟩,⟨Z777,Z2254,Z3635,Z777⟩,⟨(R u23 Z1192 23),Z2460,Z3906,(R u23 Z1192 23)⟩,⟨(R (R u96 Z1658 96) u128 128),Z2782,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R Z404 u104 104),Z2021,(R u63 Z3267 63),(R Z404 u104 104)⟩,⟨(R u27 (R u23 Z935 23) 27),(R (R Z2325 u111 111) u125 125),Z3724,(R u27 (R u23 Z935 23) 27)⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),(R (R Z3937 u12 12) u76 76),(R u18 Z1299 18)⟩,⟨Z1780,(R (R (R Z2906 u104 104) u119 119) u128 128),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1855,Z2977,(R u65 Z126 65)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z2122 34),Z3464,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2367,Z3806,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R (R Z1420 u12 12) u32 32),Z2681,Z4115,(R (R Z1420 u12 12) u32 32)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1901 u97 97),Z3071,(R u65 Z231 65)⟩,⟨Z718,(R (R Z2217 u111 111) u123 123),Z3589,Z718⟩,⟨(R u82 Z1120 82),(R u63 Z2394 63),Z3873,(R u82 Z1120 82)⟩,⟨(R u96 Z1539 96),(R (R Z2748 u119 119) u125 125),Z4157,(R u96 Z1539 96)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R Z1983 u55 55),(R Z3200 u61 61),(R u23 (R u15 Z317 15) 23)⟩,⟨(R u96 Z817 96),Z2266,Z3651,(R u96 Z817 96)⟩,⟨(R u96 Z1225 96),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3913,(R u96 Z1225 96)⟩,⟨(R u98 Z1736 98),Z2793,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z434 65),Z2070,Z3317,(R u65 Z434 65)⟩,⟨(R u18 Z971 18),Z2331,Z3739,(R u18 Z971 18)⟩,⟨(R u82 Z1319 82),Z2623,Z3951,(R u82 Z1319 82)⟩,⟨Z1792,(R (R Z2911 u104 104) u128 128),Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),Z2091,Z3325,(R u65 Z447 65)⟩,⟨(R u82 Z997 82),Z2348,Z3762,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R (R Z2646 u119 119) u123 123),Z3959,(R u82 Z1332 82)⟩⟩,⟨⟨Z139,(R Z1877 u33 33),Z2994,Z139⟩,⟨(R u15 Z622 15),(R u98 Z2148 98),Z3496,(R u15 Z622 15)⟩,⟨(R u18 Z1077 18),Z2374,Z3832,(R u18 Z1077 18)⟩,⟨(R u29 Z1464 29),(R Z2696 u114 114),Z4131,(R u29 Z1464 29)⟩⟩,⟨⟨Z244,(R u34 Z1916 34),(R Z3096 u59 59),Z244⟩,⟨(R u15 Z726 15),Z2224,Z3596,(R u15 Z726 15)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u63 (R u15 Z2402 15) 63),Z3882,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R Z1551 u93 93),Z2755,Z4164,(R Z1551 u93 93)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R (R Z347 u79 79) u87 87)⟩,⟨(R u82 Z906 82),(R Z2297 u61 61),Z3686,(R u82 Z906 82)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3928 u12 12) u76 76),(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1752,(R Z2805 u114 114),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),(R u1 Z100 1)⟩,⟨Z455,Z2103,Z3335,Z455⟩,⟨(R u82 Z1009 82),Z2358,Z3774,(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2656,Z4105,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1886,Z3003,(R (R Z193 u66 66) u76 76)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u98 Z2160 98),Z3542,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u18 Z1089 18),Z2378,Z3849,(R u18 Z1089 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4137,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z288,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z288⟩,⟨(R (R u15 Z748 15) u31 31),Z2240,Z3620,(R (R u15 Z748 15) u31 31)⟩,⟨Z1182,Z2456,Z3886,Z1182⟩,⟨(R u96 (R u95 Z1637 95) 96),Z2768,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨Z353,Z2016,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z353⟩,⟨Z917,Z2311,Z3719,Z917⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3934 u12 12) u76 76),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩,⟨(R Z1770 u33 33),(R Z2883 u55 55),(R Z1770 u33 33),(R Z1770 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1841 98),Z2966,(R u65 Z117 65)⟩,⟨(R u27 Z528 27),(R Z2114 u97 97),Z3460,(R u27 Z528 27)⟩,⟨Z1023,Z2363,Z3801,Z1023⟩,⟨Z1394,Z2678,Z4112,Z1394⟩⟩,⟨⟨(R u1 Z211 1),Z1894,(R Z3015 u114 114),(R u1 Z211 1)⟩,⟨Z671,(R Z2196 u59 59),Z3579,Z671⟩,⟨(R u82 Z1109 82),(R u63 Z2385 63),Z3861,(R u82 Z1109 82)⟩,⟨(R u29 Z1510 29),Z2732,Z4153,(R u29 Z1510 29)⟩⟩,⟨⟨(R u15 Z309 15),Z1962,Z3177,(R u15 Z309 15)⟩,⟨(R u15 Z779 15),Z2255,Z3639,(R u15 Z779 15)⟩,⟨(R Z1208 u32 32),Z2474,Z3908,(R Z1208 u32 32)⟩,⟨(R u34 Z1719 34),Z2783,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R Z405 u104 104),Z2025,(R u63 Z3269 63),(R Z405 u104 104)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R (R Z2326 u111 111) u125 125),Z3733,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),(R (R Z3938 u12 12) u76 76),(R u18 Z1303 18)⟩,⟨Z1789,(R (R Z2907 u119 119) u128 128),Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1866,Z2978,(R u65 Z127 65)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u34 Z2125 34),Z3465,(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2368,Z3813,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u96 Z1433 96),Z2682,Z4124,(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1903 u97 97),Z3085,(R u65 Z232 65)⟩,⟨Z720,(R (R Z2219 u111 111) u123 123),Z3591,Z720⟩,⟨(R u23 Z1130 23),(R u63 Z2396 63),Z3874,(R u23 Z1130 23)⟩,⟨(R u96 Z1540 96),(R (R Z2750 u119 119) u125 125),Z4158,(R u96 Z1540 96)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1984 u55 55),(R Z3201 u61 61),(R u15 Z318 15)⟩,⟨Z818,(R Z2273 u76 76),Z3665,Z818⟩,⟨(R u96 Z1226 96),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3914,(R u96 Z1226 96)⟩,⟨(R u98 Z1739 98),Z2794,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z437 65),Z2076,Z3318,(R u65 Z437 65)⟩,⟨(R u18 Z972 18),Z2332,Z3741,(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),Z2630,Z3952,(R u82 Z1323 82)⟩,⟨(R Z1793 u97 97),Z2912,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z1802 34),Z2946,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),Z2093,Z3327,(R u65 Z449 65)⟩,⟨(R u82 Z998 82),Z2354,Z3763,(R u82 Z998 82)⟩,⟨Z1337,Z2647,Z3960,Z1337⟩⟩,⟨⟨Z174,Z1880,Z2995,Z174⟩,⟨(R u29 Z628 29),(R u98 Z2151 98),Z3538,(R u29 Z628 29)⟩,⟨(R u18 Z1081 18),Z2375,Z3835,(R u18 Z1081 18)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2697 u114 114),Z4132,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨Z275,(R u34 Z1922 34),Z3111,Z275⟩,⟨(R u15 Z729 15),Z2228,Z3598,(R u15 Z729 15)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2435,Z3883,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z2757,Z4167,(R u96 (R u95 Z1633 95) 96)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨(R u82 Z907 82),(R Z2299 u61 61),Z3697,(R u82 Z907 82)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3929 u12 12) u76 76),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1763,Z2859,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R u1 Z101 1)⟩,⟨(R (R Z509 u66 66) u76 76),Z2106,Z3337,(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 Z1010 82),Z2359,Z3787,(R u82 Z1010 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2664,Z4108,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z205 1),Z1888,Z3004,(R u1 Z205 1)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2170,Z3543,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u18 Z1094 18),Z2379,Z3854,(R u18 Z1094 18)⟩,⟨Z1500,(R (R Z2722 u55 55) u61 61),Z4138,Z1500⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),(R Z298 u66 66)⟩,⟨(R (R u15 Z749 15) u31 31),Z2250,Z3632,(R (R u15 Z749 15) u31 31)⟩,⟨(R u23 Z1186 23),Z2458,(R (R Z3895 u12 12) u76 76),(R u23 Z1186 23)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z2778 u50 50),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩⟩,⟨⟨(R Z401 u104 104),Z2019,(R u63 Z3265 63),(R Z401 u104 104)⟩,⟨(R u27 (R u23 Z922 23) 27),Z2320,Z3721,(R u27 (R u23 Z922 23) 27)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3935 u12 12) u76 76),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩,⟨Z1777,(R Z2884 u55 55),Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1850 u104 104),Z2968,(R u65 Z118 65)⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z2115 u97 97),Z3462,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2364,Z3803,(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u27 Z1398 27),Z2679,Z4113,(R u27 Z1398 27)⟩⟩,⟨⟨(R u65 Z221 65),Z1898,(R Z3016 u114 114),(R u65 Z221 65)⟩,⟨Z715,Z2198,Z3581,Z715⟩,⟨(R u82 Z1115 82),(R u63 Z2390 63),Z3866,(R u82 Z1115 82)⟩,⟨(R Z1526 u32 32),Z2736,Z4154,(R Z1526 u32 32)⟩⟩,⟨⟨(R u23 Z310 23),(R Z1979 u55 55),(R Z3198 u61 61),(R u23 Z310 23)⟩,⟨(R u15 Z781 15),Z2257,Z3641,(R u15 Z781 15)⟩,⟨(R u96 Z1222 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3909,(R u96 Z1222 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2787,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u1 Z421 1),Z2031,(R u63 Z3270 63),(R u1 Z421 1)⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),(R (R Z2328 u111 111) u125 125),Z3735,(R (R (R Z965 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1306 18),(R (R Z2619 u55 55) u59 59),(R (R Z3939 u12 12) u76 76),(R u18 Z1306 18)⟩,⟨Z1790,(R (R (R Z2909 u104 104) u119 119) u128 128),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1867,(R Z2990 u50 50),(R u65 Z128 65)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u34 Z2128 34),Z3467,(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2369,Z3823,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1438 96),Z2690,Z4127,(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1905,(R Z3092 u59 59),(R u65 Z233 65)⟩,⟨Z721,(R (R Z2221 u111 111) u123 123),Z3593,Z721⟩,⟨(R u23 Z1132 23),(R u63 (R u15 Z2398 15) 63),Z3875,(R u23 Z1132 23)⟩,⟨(R u96 Z1541 96),(R Z2751 u125 125),Z4160,(R u96 Z1541 96)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z1997,Z3220,(R u23 (R u15 Z320 15) 23)⟩,⟨(R u96 Z819 96),(R Z2275 u76 76),Z3670,(R u96 Z819 96)⟩,⟨(R u96 Z1228 96),Z2488,Z3916,(R u96 Z1228 96)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2795,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2086 u33 33),Z3319,(R u65 Z441 65)⟩,⟨(R u18 Z981 18),Z2333,Z3749,(R u18 Z981 18)⟩,⟨(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),Z3955,(R u82 Z1325 82)⟩,⟨(R Z1794 u97 97),(R (R Z2933 u59 59) u61 61),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
