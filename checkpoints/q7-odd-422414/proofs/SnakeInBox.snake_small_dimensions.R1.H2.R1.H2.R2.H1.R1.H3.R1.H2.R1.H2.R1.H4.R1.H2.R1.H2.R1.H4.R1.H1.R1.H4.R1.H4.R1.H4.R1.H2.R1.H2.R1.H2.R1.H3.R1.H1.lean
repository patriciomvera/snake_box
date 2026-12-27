import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123155503644696) (lf 155659) (lf 155659)) (lf 53330676293657) (lf 103916399599773) (lf 136905372803241)) (node (node (lf 43432789811215) (lf 16241279011) (lf 43432789811215) (lf 43432789811215)) (lf 8486322021408760414342) (lf 15638012041) (lf 1103514964915290292)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 14564368595) (lf 3227941)) (node (lf 102814874558611) (lf 1396146124410372118) (lf 1810525) (lf 3260771))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 106113677861009) (lf 35738222010417) (lf 1062978719843958954)) (node (node (lf 113810124955787) (lf 128654538260526) (lf 113810124955787) (lf 113810124955787)) (lf 15637881001) (lf 893005) (lf 136904768684216)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 118211661586583) (lf 3277107)) (node (lf 88521223397525) (lf 31339772715033) (lf 1585320401323098144) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 113260301500446) (lf 110511187435657) (lf 110511187435657)) (lf 434221) (lf 1745097) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 133053121708086) (lf 97316511015049) (lf 97316511015049)) (lf 8633913991695816810658) (lf 113813011087502) (lf 14020088509751603462204)) (node (node (lf 1253401) (lf 15033401440) (lf 1253401) (lf 1253401)) (lf 133603213615283) (lf 53332287332377) (lf 3522881)) (node (lf 18144022421519) (lf 106115288604825) (lf 1876195) (lf 3219847))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 56628540203047) (lf 127008023044231) (lf 134156727894194)) (node (node (lf 3422773267) (lf 12885450816) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 133605092925651) (lf 3326217)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7852204085) (lf 136904298930377) (lf 3277139)) (node (lf 35736342749213) (lf 102816351084699) (lf 127008761233574) (lf 126453501706256)))) (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 123705863954589) (lf 1581243) (lf 9150634525732254580904)) (node (node (lf 43433863536651) (lf 1015843) (lf 43433863536651) (lf 43433863536651)) (lf 7046766631) (lf 13893214411) (lf 66528305946681)) (node (node (lf 30238247673875) (lf 16643981379) (lf 30238247673875) (lf 30238247673875)) (lf 62125695688721) (lf 14832836821) (lf 3162407)) (node (lf 12550643867) (lf 12416639127) (lf 53332555702301) (lf 3424615))) (node (node (node (lf 11208351879) (lf 128653330300956) (lf 11208351879) (lf 11208351879)) (lf 7084274890716363292816) (lf 1441187618644951072) (lf 68727060930605)) (node (node (lf 113811198697607) (lf 11677958190) (lf 113811198697607) (lf 113811198697607)) (lf 25841543503883) (lf 13758980237) (lf 1024059)) (node (node (lf 100615985504407) (lf 128657222615126) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 118761685827734) (lf 3424567)) (node (lf 103914386186381) (lf 66524816023605) (lf 15101296800) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 15369224222) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482915) (lf 1630279) (lf 16175136944)) (node (node (lf 720655664502898824) (lf 12482797626) (lf 720655664502898824) (lf 720655664502898824)) (lf 4094009387) (lf 7583948873) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 15705350250) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133603213598867) (lf 123709622509781) (lf 3293509)) (node (lf 1288047087694594062) (lf 9150449853405433594024) (lf 1892455) (lf 3383707))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 88859811084653856798556166) (lf 1035945575462789254) (lf 2007157)) (node (node (lf 10403094675) (lf 12885729344) (lf 10403094675) (lf 10403094675)) (lf 1360113478899417126) (lf 16309215443) (lf 3162395)) (node (node (lf 7969822190145161576584) (lf 133057014022256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170901) (lf 9150593986187843240136) (lf 3424599)) (node (lf 53328528793625) (lf 68723839311931) (lf 66527500755017) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (lf 123705863954577) (lf 1532087) (lf 7181459499)) (node (node (lf 87420906365067) (lf 105564793733166) (lf 87420906365067) (lf 87420906365067)) (lf 7046897705) (lf 15772278987) (lf 1693419988130136120)) (node (node (lf 47832447000599) (lf 13825253454) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 9003002018649834406036) (lf 3244331)) (node (lf 12550627475) (lf 828762948696850582) (lf 15101304989) (lf 3178857))) (node (node (node (lf 13356032135) (lf 10469998620) (lf 13356032135) (lf 13356032135)) (lf 417827) (lf 869298094524989600) (lf 130307900154029)) (node (node (lf 7600842271574581174406) (lf 113261912113206) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129204361732267) (lf 1062970472097464460) (lf 1702428836518248506)) (node (node (lf 118209782161559) (lf 14362312790) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 66526426882133) (lf 3211577)) (node (lf 121508719730837) (lf 101717107974297) (lf 133606435250403) (lf 3375481))) (node (node (node (lf 2885804043) (lf 133051511095326) (lf 2885804043) (lf 2885804043)) (lf 1482925) (lf 127007486189767) (lf 7718330419)) (node (node (lf 792721505079361672) (lf 12483076154) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288702989) (lf 7584096333) (lf 3350935)) (node (node (lf 101715631349911) (lf 16643981413) (lf 101715631349911) (lf 101715631349911)) (lf 8929061901273685835922) (lf 136904298930391) (lf 3244363)) (node (lf 10805829783) (lf 4094124059) (lf 1612345848116068390) (lf 95667175669776))) (node (node (node (lf 95118293049483) (lf 14362632278) (lf 95118293049483) (lf 95118293049483)) (lf 127005875314855) (lf 729161) (lf 66528305913909)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 1089988771796639890) (lf 3359007)) (node (node (lf 17044376608779) (lf 16241361010) (lf 17044376608779) (lf 17044376608779)) (lf 16443187381) (lf 14832787659) (lf 3293529)) (node (lf 18143888220177) (lf 35738221912093) (lf 108807751456828358694338600) (lf 10939990040)))) (node (node (node (node (lf 1006706695) (lf 102265050841116) (lf 1006706695) (lf 1006706695)) (lf 123705863938201) (lf 1499295) (lf 129207851638955)) (node (node (lf 96216999387271) (lf 123156980039726) (lf 96216999387271) (lf 96216999387271)) (lf 15637749927) (lf 1053955576194228362) (lf 136905574121688)) (node (node (lf 30238650327047) (lf 131955220676686) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 1540279456911474710) (lf 3457327)) (node (lf 33537051025429) (lf 66524279136309) (lf 123709890863261) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 1466531) (lf 811075) (lf 1974385)) (node (node (lf 82208726765350394861289480) (lf 15369420854) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 129205167055019) (lf 113813011087502) (lf 8389501021)) (node (node (lf 118209782145159) (lf 128657893703776) (lf 118209782145159) (lf 118209782145159)) (lf 63225878470707) (lf 53332287348761) (lf 3408193)) (node (lf 8117414157133615939724) (lf 136901614297241) (lf 827491) (lf 3506553))) (node (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (lf 1368103) (lf 127007083520135) (lf 134706483716275)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (lf 15906218155) (lf 63227757764691) (lf 3547567)) (node (node (lf 101715094446217) (lf 131956831289446) (lf 101715094446217) (lf 101715094446217)) (lf 3557187605) (lf 136903762043033) (lf 3457359)) (node (lf 720663361889681550) (lf 12685107371) (lf 127558852821190) (lf 9664225296))) (node (node (node (lf 112711552868493) (lf 15704342563) (lf 112711552868493) (lf 112711552868493)) (lf 127005875298439) (lf 15638012103) (lf 136905641320629)) (node (node (lf 7748434236364146507923) (lf 13825065027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 7852433491) (lf 3490079)) (node (lf 10404224881745549475850) (lf 1499191) (lf 14765670602) (lf 3490145)) (node (lf 53328528777233) (lf 106115557187765) (lf 132506789404841) (lf 105563317338136))))) (node (node (node (node (node (lf 548875) (lf 15369175064) (lf 548875) (lf 548875)) (lf 53330676293649) (lf 106115557138589) (lf 132506789159081)) (node (node (lf 43433863553039) (lf 16241680498) (lf 43433863553039) (lf 43433863553039)) (lf 1384489) (lf 1044953874296258696) (lf 1117027413064843444)) (node (node (lf 954862087519248530) (lf 15704342595) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688745) (lf 14832804051) (lf 3260709)) (node (lf 10537361555) (lf 12416639155) (lf 68725987057749) (lf 3309923))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 123705863905425) (lf 1441187618913452080) (lf 129207784521898)) (node (node (lf 113811198697611) (lf 131953073193006) (lf 113811198697611) (lf 113811198697611)) (lf 15637749897) (lf 630797) (lf 1121530463204868280)) (node (node (lf 100615582834835) (lf 14362124374) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 118761685926086) (lf 3309875)) (node (lf 86322065875085) (lf 66524279136297) (lf 15101296856) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 117658348077086) (lf 110512261177481) (lf 110512261177481)) (lf 10773348927599370633250) (lf 1876169) (lf 16175169768)) (node (node (lf 97317584773263) (lf 136351656640566) (lf 97317584773263) (lf 97317584773263)) (lf 8633859947400709554314) (lf 6510207053) (lf 3162371)) (node (node (lf 48930482233367) (lf 15435874405) (lf 48930482233367) (lf 48930482233367)) (lf 133602810945683) (lf 53332287234073) (lf 3547567)) (node (lf 17044242358287) (lf 136902151184537) (lf 1908965) (lf 3375485))) (node (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (lf 56628003266567) (lf 1035945575865450695) (lf 134156727763122)) (node (node (lf 5570256915) (lf 113262583201856) (lf 5570256915) (lf 5570256915)) (lf 15906218125) (lf 16309199059) (lf 3457297)) (node (node (lf 7969714099905612644488) (lf 133056611369066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074901) (lf 123709622395033) (lf 3293523)) (node (lf 53328528793629) (lf 846779546229620890) (lf 1908841) (lf 128652524994576)))) (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 1581239) (lf 9150666052578913616040)) (node (node (lf 25840603750407) (lf 1335420) (lf 25840603750407) (lf 25840603750407)) (lf 3825606697) (lf 129206509478091) (lf 66527500640313)) (node (node (lf 30238650343447) (lf 1015875) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 16443449557) (lf 3211559)) (node (lf 10671579283) (lf 12282388631) (lf 68725987057693) (lf 3457383))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624773784) (lf 12953526449) (lf 110016824868412175078228012)) (node (node (lf 113811198828687) (lf 102266795671606) (lf 113811198828687) (lf 113811198828687)) (lf 58827026571307) (lf 15906611405) (lf 942187)) (node (node (lf 118208171548823) (lf 131955757547606) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 118211594469526) (lf 3473719)) (node (lf 103914654638221) (lf 66524816023593) (lf 15101264032) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 126454441230366) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417385) (lf 56630687948871) (lf 1990771)) (node (node (lf 792713258540826760) (lf 113262180548666) (lf 792713258540826760) (lf 792713258540826760)) (lf 3020251149) (lf 7584096335) (lf 3285391)) (node (node (lf 84122774184073) (lf 16107044965) (lf 84122774184073) (lf 84122774184073)) (lf 6863008549520194945170) (lf 136903762043093) (lf 3342661)) (node (lf 1288047087694561294) (lf 1531963) (lf 57731273252903) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 88859811120682653817520134) (lf 1646665) (lf 68727597867123)) (node (node (lf 12013707411) (lf 15369502784) (lf 12013707411) (lf 12013707411)) (lf 1360113478899417102) (lf 14430134419) (lf 3244315)) (node (node (lf 7969822190145161560200) (lf 136355548954736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443154611) (lf 8265118743802991411352) (lf 3473751)) (node (lf 35736342749201) (lf 68723570860061) (lf 66527500754985) (lf 9664692240)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 123708011454623) (lf 1532079) (lf 130307900334283)) (node (node (lf 96216999387275) (lf 11677491246) (lf 96216999387275) (lf 96216999387275)) (lf 11879653543) (lf 13893197963) (lf 1693419987324829752)) (node (node (lf 30238650327059) (lf 15369617486) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526737) (lf 1761367) (lf 3309867)) (node (lf 12550627467) (lf 1515577) (lf 14832803997) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 811043) (lf 581699) (lf 132507057627309)) (node (node (lf 7600842271574514024582) (lf 117659958689846) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 102815948431499) (lf 1695823) (lf 8389566573)) (node (node (lf 118208171532435) (lf 15033213024) (lf 118208171532435) (lf 118208171532435)) (lf 32439284441139) (lf 48934106603545) (lf 3277117)) (node (lf 6936696433977169445004) (lf 136901614297269) (lf 1053968771944571042) (lf 3424633))) (node (node (node (lf 2885902347) (lf 136350046027806) (lf 2885902347) (lf 2885902347)) (lf 1876141) (lf 113812943986823) (lf 7718199347)) (node (node (lf 1204243) (lf 15369453626) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 7584096329) (lf 3449251)) (node (node (lf 101715094462601) (lf 1015909) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 123709622509721) (lf 3342667)) (node (lf 10805829775) (lf 3959840811) (lf 1612345298024710182) (lf 100065222246416))) (node (node (node (lf 112710479093899) (lf 15033172003) (lf 112710479093899) (lf 112710479093899)) (lf 127004935774343) (lf 860233) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 133053792796736) (lf 12013756563) (lf 12013756563)) (lf 97318524510351) (lf 1744981) (lf 3408159)) (node (node (lf 32437673631771) (lf 16644014200) (lf 32437673631771) (lf 32437673631771)) (lf 12685058197) (lf 14832787611) (lf 3318163)) (node (lf 35736342732825) (lf 68723839311917) (lf 108807751488355205353373736) (lf 95667712540696)))) (node (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 106113677893777) (lf 1433759) (lf 129758144512202)) (node (node (lf 113809185431687) (lf 11677769774) (lf 113809185431687) (lf 113809185431687)) (lf 12416589993) (lf 1679437) (lf 136905574121656)) (node (node (lf 47830836371463) (lf 133054732320846) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607919) (lf 1540279456911376406) (lf 3506479)) (node (lf 51131384569877) (lf 35737953558569) (lf 1008927826794610844) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 102265185058846) (lf 110510650499207) (lf 110510650499207)) (lf 1859747) (lf 696393) (lf 7584194665)) (node (node (lf 79724190736521) (lf 126456051843126) (lf 79724190736521) (lf 79724190736521)) (lf 129204361715851) (lf 113813011087502) (lf 8389500989)) (node (node (lf 6715326495144419672198) (lf 131956428636256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3440961)) (node (lf 8117414157133615890572) (lf 106115288703129) (lf 860261) (lf 3539321))) (node (node (node (lf 11476770955) (lf 12214255651) (lf 11476770955) (lf 11476770955)) (lf 30239724216359) (lf 127008023109831) (lf 134706483585203)) (node (node (lf 1812127763) (lf 133053390143546) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 63227757748243) (lf 3178761)) (node (node (lf 119307280490633) (lf 133056342933606) (lf 119307280490633) (lf 119307280490633)) (lf 7852171315) (lf 136904298930389) (lf 3490127)) (node (lf 1318945) (lf 12550824107) (lf 127558852821158) (lf 113259361976336))) (node (node (node (lf 112711552966797) (lf 15704809578) (lf 112711552966797) (lf 112711552966797)) (lf 6715398561535624495238) (lf 13490512009) (lf 134706483601589)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622125) (lf 7852466261) (lf 3522847)) (node (lf 87421711769747) (lf 1396146674501828646) (lf 14765670554) (lf 3514795)) (node (lf 53330676293661) (lf 106115557187757) (lf 136904835915977) (lf 10201096216))))) (node (node (node (node (node (lf 548883) (lf 126454038577176) (lf 548883) (lf 548883)) (lf 88521357631641) (lf 106115557073053) (lf 136904835670185)) (node (node (lf 25840603750411) (lf 16643981347) (lf 25840603750411) (lf 25840603750411)) (lf 3288670247) (lf 1663051) (lf 2039929)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 35737416622097) (lf 16443416787) (lf 3309861)) (node (lf 102814874558603) (lf 101717107957911) (lf 53332555767837) (lf 3342691))) (node (node (node (lf 13355786375) (lf 15369207836) (lf 13355786375) (lf 13355786375)) (lf 123708011454617) (lf 1441187618913452064) (lf 1941613)) (node (node (lf 96217938911367) (lf 133052584837166) (lf 96217938911367) (lf 96217938911367)) (lf 8560118009301034123400) (lf 14832738507) (lf 1024115)) (node (node (lf 118207768879251) (lf 15369683030) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 972895731106496662) (lf 3326259)) (node (lf 103914386186389) (lf 66524279136281) (lf 123709823844512) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 123155906297886) (lf 110512261243017) (lf 110512261243017)) (lf 1384611) (lf 1745101) (lf 132506990739632)) (node (node (lf 97316510998665) (lf 12214829110) (lf 97316510998665) (lf 97316510998665)) (lf 1417261) (lf 7583948877) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 15436914790) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133603213631667) (lf 66526963769369) (lf 3178821)) (node (lf 10551681742394114621454) (lf 136901614182553) (lf 1941733) (lf 3391869))) (node (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (lf 56628540137479) (lf 963883583378350214) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (lf 8707709976289488486540) (lf 14295916691) (lf 3424537)) (node (node (lf 7969822190145161576596) (lf 136355146301546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7852236853) (lf 136904298930329) (lf 3342675)) (node (lf 18144022437905) (lf 1548349) (lf 66528037642343) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 1581231) (lf 1925227)) (node (node (lf 43432789794823) (lf 100067235512366) (lf 43432789794823) (lf 43432789794823)) (lf 3288670217) (lf 15772262603) (lf 1693419988130267224)) (node (node (lf 47830836387863) (lf 117661569302606) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 16443482325) (lf 3309863)) (node (lf 10671579275) (lf 100617327796375) (lf 15101305045) (lf 3506535))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 319523) (lf 12953526433) (lf 132507057873101)) (node (node (lf 6420178585566483398790) (lf 105565330604086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 58827026554891) (lf 14832738445) (lf 942139)) (node (node (lf 100615582834823) (lf 133055269191766) (lf 100615582834823) (lf 100615582834823)) (lf 7084346957107568115856) (lf 1777753) (lf 3506487)) (node (lf 103914386137229) (lf 66524816023577) (lf 1859683) (lf 3342709))) (node (node (node (lf 1138699) (lf 128653464518686) (lf 1138699) (lf 1138699)) (lf 1482921) (lf 98530627489893313900199942) (lf 7852679219)) (node (node (lf 792721505079378060) (lf 117660227125306) (lf 792721505079378060) (lf 792721505079378060)) (lf 7315234859) (lf 6510206993) (lf 3293443)) (node (node (lf 101715094462613) (lf 16241279077) (lf 101715094462613) (lf 101715094462613)) (lf 8929043885775664726162) (lf 119311441764505) (lf 3211591)) (node (lf 1288046537603203086) (lf 4094124083) (lf 1612345848116297798) (lf 85771570872336))) (node (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (lf 96218610196615) (lf 598087) (lf 68727597867093)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 1360113478899384334) (lf 133605092909203) (lf 3326235)) (node (node (lf 1269787) (lf 16107143280) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 9150562459341049888920) (lf 3490135)) (node (lf 53328528793617) (lf 35738221977629) (lf 66528037642281) (lf 85772107743256)))) (node (node (node (node (lf 89070240874630) (lf 95667980976156) (lf 89070240874630) (lf 89070240874630)) (lf 88521223381137) (lf 1532063) (lf 130307900334251)) (node (node (lf 113809185431691) (lf 113261375242286) (lf 113809185431691) (lf 113809185431691)) (lf 12416524455) (lf 129206509461643) (lf 136905641238745)) (node (node (lf 47830836371475) (lf 126457662455886) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849709) (lf 48934106587159) (lf 3359023)) (node (lf 6862900449933387776138) (lf 35737953558581) (lf 14832738461) (lf 3309929))) (node (node (node (lf 9740205152083120300038) (lf 10940039198) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1368227) (lf 614467) (lf 1067481769849749676)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 1504245711217672206) (lf 8389566557)) (node (node (lf 118209782145171) (lf 15369764960) (lf 118209782145171) (lf 118209782145171)) (lf 63225610018867) (lf 53332287348809) (lf 3350935)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 1089997568963535010) (lf 3449251))) (node (node (node (lf 5033385995) (lf 10604216350) (lf 5033385995) (lf 5033385995)) (lf 1876149) (lf 127008023060679) (lf 63228563054643)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 7584096273) (lf 3482023)) (node (node (lf 119307280507017) (lf 1876092) (lf 119307280507017) (lf 119307280507017)) (lf 3825639475) (lf 136903762043081) (lf 3359055)) (node (lf 10671579279) (lf 3959840795) (lf 128108608643271) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 15033720928) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 7047159881) (lf 112434676543674628493180980)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 5973385299) (lf 3440927)) (node (lf 32437673615379) (lf 16443220149) (lf 14832722075) (lf 3375457)) (node (lf 53328528777241) (lf 68723839311901) (lf 136905372803303) (lf 100065759117336)))) (node (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 864793395251757214) (lf 129758144512170)) (node (node (lf 113810124972175) (lf 15369355310) (lf 113810124972175) (lf 113810124972175)) (lf 11879653513) (lf 630859) (lf 136905573990584)) (node (node (lf 47832447049751) (lf 136353267253326) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849681) (lf 1540278906820018198) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 35737953558553) (lf 1843297) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 105563719991326) (lf 92919001325703) (lf 92919001325703)) (lf 368681) (lf 11953940565911115726914) (lf 7584161841)) (node (node (lf 97316511015053) (lf 128655075131446) (lf 97316511015053) (lf 97316511015053)) (lf 129205167022219) (lf 13893189774) (lf 8389369917)) (node (node (lf 7896026202252887867526) (lf 133055940280416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133602945179827) (lf 66526426882073) (lf 3473729)) (node (lf 1302559) (lf 136902151184565) (lf 893029) (lf 3162491))) (node (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (lf 56628003282983) (lf 118211393151111) (lf 133605898215603)) (node (node (lf 3422740499) (lf 136351925076026) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 12470512450370236071954) (lf 3211529)) (node (node (lf 119309428007061) (lf 136354877866086) (lf 119309428007061) (lf 119309428007061)) (lf 4094107701) (lf 123709622493337) (lf 3539279)) (node (lf 18144022470681) (lf 12550824091) (lf 1044962122311188646) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 8486322024707362447522) (lf 15638143177) (lf 136905641074869)) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (lf 26941189365777) (lf 5973385237) (lf 3178789)) (node (lf 87421711769739) (lf 1396146674501828630) (lf 14765605018) (lf 3539297)) (node (lf 35736342700049) (lf 106115557187741) (lf 136904835915945) (lf 113259898847256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653061865496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631633) (lf 864795044787683500) (lf 8855486620552901755048)) (node (node (lf 43432789794827) (lf 16644333688) (lf 43432789794827) (lf 43432789794827)) (lf 3825541159) (lf 12175328511995280900106) (lf 66528306077785)) (node (node (lf 17044108140563) (lf 16241279043) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446959) (lf 14295916693) (lf 3326245)) (node (lf 10537361547) (lf 12416639143) (lf 68725987057741) (lf 3359079))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 123708011454609) (lf 1441187618913386528) (lf 68727060930637)) (node (node (lf 113810124955783) (lf 136351119769646) (lf 113810124955783) (lf 113810124955783)) (lf 1400875) (lf 15906480331) (lf 1024107)) (node (node (lf 87421443301511) (lf 126458199326806) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607913) (lf 118761685926038) (lf 3359031)) (node (lf 121506572230805) (lf 35737953542169) (lf 123709823844512) (lf 3178869))) (node (node (node (lf 756688309946753158) (lf 10604027934) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417379) (lf 125358554317000) (lf 16175169712)) (node (node (lf 6493974569610265067656) (lf 105565599039546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703019) (lf 6510207049) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 15704342629) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133602945163411) (lf 103972048137830297449857048) (lf 3260741)) (node (lf 1288047087694594070) (lf 7084382990303170461848) (lf 2007269) (lf 3416479))) (node (node (node (lf 13624369291) (lf 548899) (lf 13624369291) (lf 13624369291)) (lf 88858040197222780681601030) (lf 1035941177416278150) (lf 133605831098546)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 133604958691475) (lf 3522841)) (node (node (lf 7969822186296669536392) (lf 15704490090) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622771) (lf 136903761928345) (lf 3359063)) (node (lf 35736342749209) (lf 35738222026781) (lf 62129454243881) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 10201563160) (lf 1204363) (lf 1204363)) (lf 106113677910161) (lf 1581215) (lf 7315742763)) (node (node (lf 43433863667727) (lf 102266258800686) (lf 43433863667727) (lf 43433863667727)) (lf 7046832169) (lf 13758980235) (lf 1693419988130267192)) (node (node (lf 30238247673863) (lf 123159127523406) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446929) (lf 14832803989) (lf 3162411)) (node (lf 12550660251) (lf 12282290327) (lf 15101305037) (lf 3539303))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 352291) (lf 12953460897) (lf 132507057873069)) (node (node (lf 7600842271574581174410) (lf 12214362166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 90068884532266470469812234) (lf 15906480269) (lf 876603)) (node (node (lf 118207768879239) (lf 136353804124246) (lf 118207768879239) (lf 118207768879239)) (lf 8855234388183685070992) (lf 53332287348821) (lf 3522871)) (node (lf 121506572181645) (lf 94300641405253634983526424) (lf 106994141370980030466244642) (lf 3252619))) (node (node (node (lf 1812062219) (lf 131951999451166) (lf 1812062219) (lf 1812062219)) (lf 1876137) (lf 118211393167559) (lf 64329148424243)) (node (node (lf 792721505079378056) (lf 123157785346106) (lf 792721505079378056) (lf 792721505079378056)) (lf 4094042157) (lf 7583948817) (lf 3326211)) (node (node (lf 119307280507029) (lf 16242221170) (lf 119307280507029) (lf 119307280507029)) (lf 8929061900174174208146) (lf 123709622509769) (lf 3162443)) (node (lf 10805829787) (lf 4094124075) (lf 1612345848116297766) (lf 86871082516496))) (node (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (lf 127005338443943) (lf 7047028807) (lf 68727597867061)) (node (node (lf 12013723795) (lf 128655746220096) (lf 12013723795) (lf 12013723795)) (lf 1360112928808026126) (lf 16309182611) (lf 3391773)) (node (node (lf 17044376608787) (lf 136355683172466) (lf 17044376608787) (lf 17044376608787)) (lf 12416622741) (lf 9150593986187708924056) (lf 3539287)) (node (lf 53330676293663) (lf 68723839311925) (lf 108807456308923179341512744) (lf 86871619387416)))) (node (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 106113677893785) (lf 1499311) (lf 130307900137643)) (node (node (lf 87420906365063) (lf 117659421818926) (lf 87420906365063) (lf 87420906365063)) (lf 11342766217) (lf 15772246155) (lf 136905641107641)) (node (node (lf 47832446984211) (lf 128656685744206) (lf 47832446984211) (lf 47832446984211)) (lf 97318524493969) (lf 1540279456911474758) (lf 3440943)) (node (lf 1286173) (lf 31339772813337) (lf 123709890928797) (lf 3342697))) (node (node (node (lf 9740205152083657170950) (lf 95668115193886) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1400995) (lf 680003) (lf 1080994217999302828)) (node (node (lf 2214731791) (lf 12214640694) (lf 2214731791) (lf 2214731791)) (lf 129204227498123) (lf 13893189830) (lf 8389566525)) (node (node (lf 118208171532423) (lf 126458870415456) (lf 118208171532423) (lf 118208171532423)) (lf 32439284424723) (lf 66526963769431) (lf 3375425)) (node (lf 8117414157133615939732) (lf 136901614297257) (lf 1089999767986790562) (lf 3473785))) (node (node (node (lf 5033517067) (lf 11677319203) (lf 5033517067) (lf 5033517067)) (lf 1026919682631073954) (lf 118210990497927) (lf 134706483716307)) (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 11611234445) (lf 1728595) (lf 3514795)) (node (node (lf 119307817394325) (lf 128658296356966) (lf 119307817394325) (lf 119307817394325)) (lf 4094074931) (lf 119311441666201) (lf 3440975)) (node (lf 10671546511) (lf 3959775259) (lf 127008828350631) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 127005338427527) (lf 14564270279) (lf 136905641320661)) (node (node (lf 14161436819) (lf 12885917760) (lf 14161436819) (lf 14161436819)) (lf 792729753094504590) (lf 6241820755) (lf 3473695)) (node (lf 32437673615371) (lf 9002857885867424759956) (lf 14161633435) (lf 3440993)) (node (lf 35736342732817) (lf 95509714816837451367415836) (lf 132506789404873) (lf 102264782405656)))) (node (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (lf 123708011454621) (lf 1581121) (lf 129758144315562)) (node (node (lf 113811198713999) (lf 126455514972206) (lf 113811198713999) (lf 113811198713999)) (lf 15637815465) (lf 761933) (lf 1121530463204868280)) (node (node (lf 47832446984199) (lf 13825441870) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766673) (lf 119311441748167) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 66524816023607) (lf 6510288929) (lf 3441009))) (node (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 434217) (lf 1679561) (lf 1657386792527921200)) (node (node (lf 88520417992841) (lf 131953610063926) (lf 88520417992841) (lf 88520417992841)) (lf 6862972516324592599178) (lf 13893157006) (lf 68727329366077)) (node (node (lf 7896026205551422750854) (lf 136354475212896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 102816485367955) (lf 66526963769429) (lf 3506497)) (node (lf 18144022454287) (lf 136901614280857) (lf 958565) (lf 3187075))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 56628540153895) (lf 127007486173319) (lf 134156727894226)) (node (node (lf 5570224147) (lf 12483264570) (lf 5570224147) (lf 5570224147)) (lf 12684992653) (lf 14430150867) (lf 3293449)) (node (node (lf 101715631349897) (lf 15436054630) (lf 101715631349897) (lf 101715631349897)) (lf 3825639445) (lf 136903762026649) (lf 3162451)) (node (lf 18144022470673) (lf 12550758555) (lf 127558852591782) (lf 123154966773776))) (node (node (node (lf 25840603766799) (lf 16107462768) (lf 25840603766799) (lf 25840603766799)) (lf 8486285992611741450374) (lf 14564270217) (lf 1117027414004498644)) (node (node (lf 99516339658901) (lf 827459) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688749) (lf 7852499029) (lf 3195173)) (node (lf 10671595675) (lf 1396146674501730326) (lf 14094516378) (lf 3162467)) (node (lf 53328528744465) (lf 103916399665309) (lf 136905372803273) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18aa4bac4e90a45 0x2242315c4a10b7a 0x1f5a4bbc309061e 0x25de4bb87d1060e) (w 0x173a4bcc4cb1239 0x1e1a4bdc22d0466 0x25fe39b897d8f92 0x1cdc378c7c90de1)) (q (w 0x1c5a4c1c1c71303 0x261e3c489858f6a 0x12c24c4c0610979 0x179449f498b85ae) (w 0x1f2439b498d926e 0x264603080ac931f 0x1eda4c9c09f0979 0x1ede3c5868f0daa))) (q (q (w 0x10a43a0c6d90e81 0x1e243da86f4932b 0x10a436b873e932f 0x1ed43d949998df2) (w 0x1a3c4cec73b1337 0x1ecc3da879e933f 0x268601384be8f3f 0x111a4d1c5b10bb1)) (q (w 0x1f2438a49a58aae 0x72c37887b0934f 0x1ecc3da87769353 0x26b62f2868c9357) (w 0x1ec24d7c6f10ee9 0x1ecc34849b18f92 0x1f243ba47b38da6 0x26d64be87b09367)))) (q (q (q (w 0x26de2f289ad0b9a 0x26e642784d50f9d 0x90c3a487730e09 0x1e2a4dec43d1377) (w 0x263c38a49bf8daa 0x26c64d887268e2b 0x12da4e0c4910af1 0x116c25b49c38892)) (q (w 0x271e14c860a938b 0x12f24e4c7c90f39 0x124c2be89cb80be 0x273e24584bc939b) (w 0xba237dc6d90df5 0x269c3ce49d184c2 0x2756183842893a7 0x275e38c87a30ded))) (q (q (w 0x145a4ecc449097d 0xae441d49db8892 0x1f44ec49dd906e 0x2786097852893bf) (w 0x278e0f781eb0fbd 0x279611c83490029 0xdea38fc7bf0e3d 0xdc434149e7873e)) (q (w 0xc0c2f6863e93d3 0x1e1e4e487868bdb 0x72a4e4c9d70391 0xd2a4f5c1e90216) (w 0x8942d449ed86ce 0x27c62ac86a093df 0x27ce21389810395 0x16aa4fac5630b55))))) (q (q (q (q (w 0x103441b49f78aca 0x21c400a49f9881e 0x1de63bd877893f7 0x1e8c3ac49fd8e7e) (w 0x1d6e3bd875a8eb3 0x52369c6d30e51 0x21844ffc183030e 0x222c00a4a018312)) (q (w 0x219643280149407 0x5243ac8750029 0x15344d2486190c2 0x1c6636a8718934b) (w 0x52502c73d05da 0x1c9a503c18b031a 0x26c41bf4a098f92 0x282e4ce86909363))) (q (q (w 0xdfc506ca090e6d 0x284636b872c941f 0x1da2509c6f906fe 0x285e37a8a158f6a) (w 0x1f243b34a198a36 0x287636986f49437 0x287e37c8a110701 0x1c7242ec85d0029)) (q (w 0x28543ab46d98db2 0x22cc1cf892e8e3b 0x14dc4614a2191ca 0x1dd2511c8b51166) (w 0x1f1c3e24a259436 0x289e36b86f88f8b 0x24fa4c7c98f0ecd 0x28a645a88e7073e)))) (q (q (q (w 0x90c39887c10dfd 0xbb436b871a8e63 0x1b2c39046d78df2 0x95a365c7030676) (w 0x10f237cc92510e2 0x222c12b48718e8a 0x1b44383488b92aa 0xd7c4dd46d18486)) (q (w 0x124c2be435f887a 0x17042e386608e0f 0x28ae4fe84269377 0x52516c4eb0a4d) (w 0x16c430e4a2f80ca 0x28ce50284269463 0x1d5251ac18b0029 0x28740e247558f92))) (q (q (w 0x257c2fa896c838b 0x28e622d84be946f 0x249a51dc7590ded 0x1daa51ec92b0bea) (w 0x26143944a3f937e 0x143c0d881028e53 0x18c056437386e6 0x72a4c2c4bf096e)) (q (w 0x20dc44b8a419432 0x29163da87569487 0x20ea523c4930af1 0x1a943548851068a) (w 0xf9c4184a4990aa 0xfd44544a4b87d2 0xfd44b34a4d902a 0x17942e84a4f9052)))))) (q (q (q (q (q (w 0x26664cc81ca94a3 0x521d7c731075d 0x69c081473190b2 0x520d3c0e90a1e) (w 0x16540da486d90da 0x17042e3865e94a7 0xbb44eb81ca94ab 0x9fe11a827e94af)) (q (w 0x296614982990c91 0x23544258173104d 0x297623e864894b7 0x229a3d0c6d50f41) (w 0x120a52fc8970a6e 0xb8430f4a618bee 0x117c25f4a6385aa 0x299e2f1864894cb))) (q (q (w 0x15fa534c3050851 0x29b62428a6b89ae 0xf224e9c9d30c7d 0xcb2537c24b04a2) (w 0xa5413e4a718536 0x29ce4d2852484fb 0x130253ac4df088d 0xa842414a7788ba)) (q (w 0x29ee2e2863494f3 0xbba53ec02f097d 0x1efc3614a7f8e52 0x90c00386fd1503) (w 0xab615582ad1507 0x1a42542c5e30d1d 0xe7c4774a878a8a 0x1c542134a8992ca)))) (q (q (q (w 0x1b0c0034a8b85d6 0x124c25e46c38d8a 0xc6e18d86488d8b 0x166a546c18b10e9) (w 0xe7c4064a8f8a06 0xe7c4484a91873a 0x63c2bd4a93911a 0x27fc05482be952b)) (q (w 0x524ffc0610312 0x1a4254bc02701da 0x16b430d4a99874a 0x2a1e1d28a869537) (w 0x16d254ec2610ba5 0x1caa2dac23b0b82 0x19c31146d58daa 0x12442604a9f80ca))) (q (q (w 0x2a8e24884bc9543 0x2a9603080630c45 0x2462553c39f0851 0xe7c41e4aa989aa) (w 0x644275857e9557 0x2abe22784b6955b 0x1094558ca0d06f9 0x42c0e2837c9567)) (q (w 0x6442bd41c5874a 0x1b5636a878a956b 0x12fa55bc325018d 0xc5c0654ab988a2) (w 0x2af62fb86429577 0x1d7a55fc2f90c91 0x2b063a2875f8f7e 0x1d3a561c6690d21))))) (q (q (q (q (w 0x62c501474f8f7e 0x29c0558730958b 0x2b26248857e958f 0x2b2e45183050fc9) (w 0x2b2a566c2e7060e 0x74c2d54acb92ee 0x2b461d288f4959f 0x153c569c44f0a51)) (q (w 0x2b5e28185a295ab 0x15fa56cc4470a02 0x1ed43c44adb89d2 0x274e4e982ec95bb) (w 0x111a56fc58f0af9 0x163c2bc4ae18b1e 0xfae1f5881a95c7 0x111a4d8c9b10d1d))) (q (q (w 0x16342d14ae58a12 0x2ba626787d695cf 0x23c2575c4770a4d 0xa7c3044ae995d2) (w 0x111a576c6430c8e 0x14aa577c5490a9e 0x8242d44af188ba 0x2bd62bb852695e7)) (q (w 0x2bde22385090af5 0x111a57cc561088d 0x12942bd4afb88ee 0x1a841b8868095fb) (w 0x16345704aff8d32 0x2c0e29e86909603 0xdfa582c4890971 0x181a583c5d10daa)))) (q (q (q (w 0x2c2634c869d0542 0x5225cc0270971 0x1b4c1be47f18fe2 0x1c54087449617) (w 0xcdc5414a81887a 0xdd43414b0d8666 0x1c420281b2961f 0x91612280149623)) (q (w 0x16aa589c5ad0cc1 0x2c5621f84450ada 0x1fca58bc5e30d35 0x201258cc88d073a) (w 0x17042d94b1b84c2 0x93c02184468b67 0x28ae51585a08087 0x278258ec4e90a4d))) (q (q (w 0x143432f49e1934a 0x2c86271857b163f 0x1682591c491096d 0xa8434e4b258a72) (w 0x2bac2954b278d32 0x2ca6506842895d7 0x90a595c07f0fa5 0xd6c32686cb8d96)) (q (w 0x71c50b8518965b 0x71c4d785a0965f 0x2b6c2bc816d0b02 0x2bf42bf4b3189d2) (w 0x2cce08681c695fb 0x16d259ac3450ccd 0x89c2d445d78bae 0x2ce62d8865e966f))))))) (q (q (q (q (q (q (w 0x15ec2bc80670931 0xdf450e81ca9677 0x2cfe1fa8424967b 0x18d2505ca0b0849) (w 0x19a434646358956 0x11ec0254b418bc6 0x17d43244b43804a 0x158c2ae8446968b)) (q (w 0x1a4c17c8a668abb 0x2be2533c3ad0852 0xb7431a4af98ab6 0x71a5a3c6490c86) (w 0x14e450c4b4982e6 0x1fb25a5cb33021a 0x14aa5a6c7cb03be 0x19c4e54b4f88b6))) (q (q (w 0x2d4626a87d09397 0x2d4e35284e91149 0x1db25aac4cb1131 0x28741be4a119422) (w 0x12ea5acc1c716af 0x285c0e544bb80fa 0x132c4514b5b8a32 0x286650c81c696bb)) (q (w 0x17e42ed4b5f823a 0x2d8e03780c896c3 0x5823a5c74b0879 0x9cc5b04b658072) (w 0x176a5b0c2570c6e 0x16b43114b678062 0x2dae2d1889896d3 0x1a725b6c1310fe5)))) (q (q (q (w 0x26cc3934b6f93da 0x26ce4fc88908e4f 0x223a5b8c0950979 0x1db25b9c89107d2) (w 0xaf44f24b758ef6 0x2de611185aa96ef 0x525bdc6a9111d 0x149c23380ef092a)) (q (w 0x105441b4b7d8a46 0x1df43a08b3e96ff 0x2e0e26588949703 0x149a397c7430e5d) (w 0x12da5c2c523005e 0x12e25c3c4bd0056 0x2dca25ccaf108ba 0x2e2641b89f9082a))) (q (q (w 0x22525b9c40b16e5 0xf745bd4b8b96aa 0x198c5c7c8a9171b 0x2e462bf85790a1a) (w 0x184c3338b8f1641 0xf8415f4b8f9722 0x2e4e0ed85a89723 0x148a5cac52d0b45)) (q (w 0x20da5cbcb8508ce 0x11a25ccc7d1013a 0x2e0c5cdc4b7170e 0x2e7e4d781c8973b) (w 0x2e425d0c5510b45 0x129c2bc4b9180ca 0x2e3c2238ba38956 0x4740e34b8f913a))))) (q (q (q (q (w 0x228c2748b9c974b 0x138c22384a70c5a 0x2e7644c889d171e 0x154422384ab0b45) (w 0x14145844ba789c2 0x20da584c44715f2 0x15f40c7816d1666 0x1ed437a86a9111e)) (q (w 0x225422585170ed2 0x14b42b287f31736 0x22a42d485a303b6 0x135c58484a70956) (w 0x2e3c5ce8ba7112e 0x2b5a3b4c89f113a 0x1da4316844715f2 0x1da65ce8b8f113a))) (q (q (w 0x88c56bc4cf0fa1 0x2e9e11187f29613 0x10f43bf87bf0e89 0x1734264866d0b5e) (w 0x1dec3d8878d135a 0x145c3b3876d0f92 0x1fca264c44b0bca 0x14b429e85a51612)) (q (w 0x225c5cd88950992 0x129c25588a916a6 0x226c42b88930936 0x2e3c26b860d0c96) (w 0x1da445388a3173a 0x227456c44c9913e 0x2e3c5ce84c90e8b 0x13243168ad88993)))) (q (q (q (w 0x13265c7889d173a 0x14623b3c5e50b99 0x1a723b4c777142a 0xa54350476d8706) (w 0x95a3bdc5fd0bb6 0x141433c84470c62 0x2b661c186608f93 0x2c262fe82710bb5)) (q (w 0x2e7633c833d0cc1 0x9cc2778a2f0af9 0x129c25585db0c46 0x14143e484470bfa) (w 0x16c45c7889d10b2 0x2e442be42738992 0x129c25586310c46 0x1f262d884e3088e))) (q (q (w 0x13242d882730cc2 0x9ce42c889d171e 0x28be2ed803108c9 0x117c2f04b918bb2) (w 0x17644e385e09753 0x543058b66938f 0x15f43418065049a 0x129c25586610c46)) (q (w 0x138c27784470f92 0x227442c8273138e 0x9ce26485b1171e 0x111a264c5f50d31) (w 0x9cc31687c989c6 0x1fca139cb8f113a 0x223454983a5044a 0x2e3e4c4861e96cf)))))) (q (q (q (q (q (w 0xe4415f824b04fd 0x198c29386970822 0x26ca5d5c347026a 0x1fca5d6c1ed0406) (w 0x15644468b310216 0x149c5d581e30a5a 0x281c54b8015106e 0x12e425e89cb0c3e)) (q (w 0x165440a8b8310b2 0x9cc57e848d0af2 0x281e451889d088e 0x226454bc58f1741) (w 0x281e44e8447140e 0x2e0c598c48b1735 0x2eae451889d088e 0x2b8a5d7cbad0fa1))) (q (q (w 0x2e6c5c54ae3891a 0x281e5038baa9717 0x2eae33c833d0cc5 0x111c5038ae31131) (w 0x9443414a07913a 0x64407982bf0cc6 0x187c57e8065002a 0x9cc42c848b0972)) (q (w 0x10f25d8c89d088e 0x12342bc47498e92 0x22645d88b829767 0x1fca503ca071146) (w 0xdac3414b83875a 0x281a5d8c65f0cce 0x281e44e844715c6 0x12342bc858f1715)))) (q (q (q (w 0x228c44e8447140e 0xeb40f98424940f 0x2ed654984249717 0x26ca5dbc1e30b41) (w 0x17ca4d9c1e90402 0xa262e685d30512 0x2e660f782031731 0xafc5dcc2d30c8d)) (q (w 0x216457e83df00ca 0x10f25ddc48d0c3e 0x2eec5034ac19582 0x281e139889d088e) (w 0x7b4448832b0fa1 0x157c34e4bbb83de 0x17342f18642977b 0x2f060c9857e977f))) (q (q (w 0xe245be801516de 0x149c5c2869d01de 0x1db45b743898a96 0x15e41ed80f30a12) (w 0x15ea3b6c61f0afe 0x2df62848b6f971a 0x1aa408e8b7f111d 0x1e2c3d1872b06fa)) (q (w 0xe4c1c185cd111a 0x2df434c869d0bc6 0x124444a844b0662 0x21641c488970eda) (w 0x198c13988a9113e 0x281c33b865f0b5a 0x1db65dc861e8713 0xdf23c5c5e30b99))))) (q (q (q (q (w 0x2bb44514b7d823a 0x124444a8b8d8996 0xe24139889d0af2 0x142c5b58a070a1a) (w 0x22a25b5ca070a1a 0x198c503850916de 0xf740ca4b6f96d6 0x3ac24b81a1039e)) (q (w 0x14442bc85a70af6 0x22745c641cf8b1a 0xd2a0e7c1cf1132 0x65415f841904a2) (w 0x15fc1ed806501e6 0x270424885930c3e 0x14440e788948a23 0x281c139885916de))) (q (q (w 0x73e5b586630712 0x228a1c4cb810b41 0x2e3a288c89f0ece 0xeb45b64859892a) (w 0x1e22503c8911526 0x4744464789948a 0x2c841f08b7a948b 0x148a5b5c8a90cce)) (q (w 0x2dac5184b6d88b6 0x2dae0e782730b62 0x2dac5b7c48d088d 0x73c2d8861b113a) (w 0x17d432141cf84e6 0x2e061ce842896d7 0x73a5c6c58f0b45 0x8ec2d947458e8a)))) (q (q (q (w 0xd3e11c834e8b67 0x19fa13dc23504f5 0x171c340467f8b8e 0x16de11d85b68d03) (w 0xafa1a6c2390699 0x8dc16042bf846e 0xb0e11b82c28583 0xd42140c2350501)) (q (w 0x8e41a543518472 0x27a62e389e88697 0x181a341c5c70d05 0x170c30546078b86) (w 0x18de2e286368c17 0x27b2304c5c30c11 0x107c56549ed8472 0x2b1e0508ac69597))) (q (q (w 0x2c3a13ec23504f9 0x16ec2f74b0f8a1a 0x19d62df86748bdf 0xaba243c435090d) (w 0x16ec2f842af845e 0x17ce2dd85f28be3 0xcea339c5bf0ce5 0x8b4133433b8462)) (q (w 0x137621b84dc84cf 0x9a2135c22d04d5 0x10cc2264269845a 0x16be11985ae889b) (w 0x28d2530c45114c1 0x8dc4ff4a35910e 0x2cb62df8b2c93ff 0x2d82156c22f0559)))))))) (q (q (q (q (q (q (q (w 0x1b340034b61801a 0x1b3e36780068d9b 0x1a363c6c7000d 0x1bf412140078d92) (w 0x1bf637f82428d93 0x90a37fc7010485 0x1c1412147018e06 0x10f63a3843c8487)) (q (w 0x1bba358c7bd0d61 0x1ed437246ef8f8e 0x1b8e3d186e28dcb 0x1dfa373c7430dcd) (w 0x1efc37447038f7e 0x1c163df87088dd3 0x1ac2384c7bf0e1d 0x1f0436346b18f7e))) (q (q (w 0x1bf63e086fc8d8f 0x1bfa003c7af000d 0x1e6c3c046ff8f5e 0x1c063cd87008e1f) (w 0x1b7a21ec79b0879 0x1dcc3b146df8ee6 0x1d1e3b987708e87 0x1d22366c7730d99)) (q (w 0x1cd437047498ee6 0x1bb639a86ec8dc3 0x1b3a392c7350e49 0x8d400a46cf8e6a) (w 0x9261248014846b 0x5211dc23b0029 0x8e400a4237846e 0x91e12380148473)))) (q (q (q (w 0x5239ac8690029 0x21dc00a4763906a 0x1dce44180148ee3 0x523bfc87f0029) (w 0x221c00a47819026 0x5643d80148f37 0x95a006c00d04ad 0x4c12b40118022)) (q (w 0x16e421c85ae8027 0x16be2e085b684af 0x2cb22dbc5c7161d 0x7a45a547a38462) (w 0x1ed62e28b608f5f 0x1d223deca3f0b99 0xafa3dfc53b0a62 0x15f403283df1316))) (q (q (w 0x9cc246861f0b1e 0x9e41a547458e8a 0x92c30486488f83 0x27b2304ca7b05ba) (w 0x16cc32f4385870a 0x4400682388f8f 0x20d62cc85a89027 0x191a434c3e70849)) (q (w 0xeb421448778956 0x17a42f589bc90f7 0x21fe204888e8bd3 0x44441b84191119) (w 0x2045214883821a 0x28fe3668722910f 0x290e45086a71151 0x12245cd47458e8a))))) (q (q (q (q (w 0x2c7e2818b1e961f 0x2cb633085050ccd 0x2d2e25a8a3b0391 0x29ea5b0c1c9106d) (w 0x2e3e321864905ba 0x1b425bdcb7b1151 0x29342134bb987e6 0x29943984bc392ee)) (q (w 0x2b5e1138ad6978b 0x16a25e3c6cf0f09 0x2f2e2cc8bc9843a 0x276a5e6c0610585) (w 0x267434949db89ae 0xbe42f1899d8852 0x1cc25e7c6470c86 0x2f460088013001a))) (q (q (w 0x2c4a5a0cb410c85 0x102c5224b138662 0x1a9c4504a4593f2 0x2f56217864897a7) (w 0x18da5ebc411111d 0x2f6e3118bd985b2 0x4142944bdd8c36 0x2f863a4879497bf)) (q (w 0x14f408681e516b5 0x1bf43c985ee97c7 0x2f9e248857c97cb 0x149c5c280ed0e61) (w 0x3b4033873097d3 0x149c5c285790af6 0x272c5c3873097d7 0x193c3484bed8aee)))) (q (q (q (w 0x1cdc5334bef86fa 0x2fc637a86f11336 0x189e31486271379 0x2e92314c49117b9) (w 0x21ec3f949bd82da 0x87c10c889112ee 0x14aa43dc21d03b6 0xac2954bdd8892)) (q (w 0x2f4644e8bd097e7 0x17ba512ca250a2d 0x17dc2ec4bf58522 0x2fe62d8845517ef) (w 0x1e0a5fdc4790c85 0x11542944bfd8e86 0x3006195864897ff 0x186a601c5b11761))) (q (q (w 0xd8433a4c058b62 0x174a1b0c68d0d26 0x276c4d1426784ce 0x11042fb8b8f1806) (w 0x37c26e49db887e 0x268a06fc5170a36 0x1262603c2730bee 0x125c2be4c09894e)) (q (w 0x10f2606c1871817 0x135c3b081cf08d6 0x224c44d851701be 0x138c0e74c0f914a) (w 0x1cc2608c89d088e 0x268c2778c1388b2 0x1a345fa8690982b 0x305e0c1873097eb)))))) (q (q (q (q (q (w 0x18b460cc48d0c35 0x307620180109837 0x2faa254c4a90191 0x1b443cb4beb89d2) (w 0x30142468c10983f 0x301e4d18c070bee 0x308656d81870b35 0x308e21289fd0b41)) (q (w 0x22746018441039d 0x10fc2208c20984b 0x308627481cf092e 0x2f3a613c18715b5) (w 0x2244549883703de 0x1a944544bcf882a 0x30ae0c98c0a9853 0x304a616cc291149))) (q (q (w 0x30143118273057a 0x304c6084c2f8b62 0x223c617848d092e 0x22a461286a909de) (w 0x10fc31b4c13980e 0x3014311827305b2 0x1943114c2f8b62 0x2d72618c4970afa)) (q (w 0x176a609cc2d1826 0x290a619c5e108f2 0x1da42d04c139826 0x30d635488a88ed3) (w 0x78c2088b5f1119 0x6240c78815106e 0x227c225857b02da 0x225c52f8c1316f6)))) (q (q (q (w 0x16b43098bbe96f7 0x22840e784411762 0x2efe44e88a90d4e 0xb6461bc0690585) (w 0x22a43548bd69873 0x184c2048bce97af 0x1104453889d1762 0x132c4518bd7039e)) (q (w 0x166c0c4857f14be 0x22840e7843f0882 0x16745bd8c2d0d4e 0x2dee45486a9111e) (w 0x2eda5e7c3750d05 0x63c40a88370b16 0x1ad42d04bb78312 0x2a4c41b869103de))) (q (q (w 0x1ddc20484151122 0x223c50d87b1142a 0xbe40674a938d52 0x30ee2f18c0097af) (w 0x1aa444784111525 0x2dec26b85171152 0x229c609889f0896 0x14a2549ca5f112e)) (q (w 0x1dd45db4b7b88c2 0x4140e388a90de2 0x14b40e784770a56 0x20540f1816d17d6) (w 0x15ec0c788370312 0x30d44478a4309d2 0xdf2521ca93185a 0x11f43214bb78c9a))))) (q (q (q (q (w 0x2b6c3098bfb0a46 0x11045d8859b0312 0x1a9c45081cf087e 0x13a42ce889d1152) (w 0x30d44478c2d16ba 0x3e2521ca931486 0x3d42784a9381f6 0x12345718beb8afa)) (q (w 0x16a2609c4450b1e 0x10244484c35843e 0x116452c827a987b 0x301e2d88c071866) (w 0x224261fc4d70a2d 0x29345c54bc39786 0x30f661e8b8b902a 0x205444881f71785))) (q (q (w 0x2e2c5d34bc38fa2 0x227a5d3c8911786 0xad431b4bc39346 0x21ee43d8ba69883) (w 0x146c3b787411879 0x14b42b187f30222 0x1d142d485ab0b22 0x146a5d3c411111a)) (q (w 0xbe40888429131e 0x2e542b18a5d0fe6 0x1d9426e498f8b46 0x147404686cf0a62) (w 0x72c0b8816f0a36 0x286c5bf8ba5023a 0x205459f87370de2 0x215c449898f0b22)))) (q (q (q (w 0x2d9c0ed888d0e8a 0x22644528411114e 0x14f4443498f9486 0x20dc3f987d1023a) (w 0x22441098225044e 0x112c5d381db131e 0x10444468c07113e 0x1a9c4508897114e)) (q (w 0x22943a286a9111e 0x290c44c88a90d4a 0x30bc2b88c02910f 0x1d045c5498f913a) (w 0x158c34987f30f76 0x158c5c18b678a5a 0x263c44f85e50b56 0x110445385a90b22))) (q (q (w 0x2dfe44888a30e8a 0x110444e8c151805 0x15ec50d8c3e9707 0x2d9c34981890f62) (w 0x14b42b187f3075a 0x188c620861a96cf 0x1a9c5bf88a09717 0x226445486a5114a)) (q (w 0x223c20488871486 0x168a5bfc8a90d52 0x2e0e3a28b8308fa 0x112c2f28b670b45) (w 0x1d1444b8b83113e 0x228c44886a5114a 0x226461588a7110e 0x2284354888f1486))))))) (q (q (q (q (q (q (w 0x26b25b3c8a90d4e 0x13143df8c0f0cda 0x112c28882570f06 0x266c5b3898f113e) (w 0x1cdc39d8a1b12fa 0x229c449889b10f6 0x110435388a1112e 0x22a435288a50e8a)) (q (w 0x221c4518a431132 0x228c5bf8ad716fe 0x19b65218899110e 0x168a3dfc54f0b55) (w 0x19b461687450a9e 0x1d12443ca431132 0x22643368c2d0f7e 0x64c5f4498f9486))) (q (q (w 0x2efc3548adb111e 0x2cfc44f873712fa 0x20542248455140e 0x13a42c885230a4e) (w 0x153c44888a9114e 0x76c3368c2d0e8a 0x290c44c8887131e 0x10fc2fb8b8e910f)) (q (w 0x112422a8510940f 0x13a45d885230b5a 0x25f422088a7113a 0x221c451887b0e6e) (w 0x30b43a2854f131e 0x290c44c866d114e 0x1444354887e8a23 0x164c22345119152)))) (q (q (q (w 0x12ac5ec45938b2a 0x2dea336c61b0c46 0x4dc294487b826e 0x1764018827a90ff) (w 0x1a841c388878bb6 0x1a6a1c3c5db0ef6 0x190a4c7c4290726 0x18b430d4a438c5a)) (q (w 0x2d9e2ff844695af 0x2dfe2aa854b088d 0x188c3188065057d 0x4e45bd4b838c36) (w 0x176423b8b90972b 0x159c2af8446974f 0x2efe2868afe8abf 0x2bfa5ecc5f50992))) (q (q (w 0x15e257fc4410bfe 0xf0c3504be997d6 0x301e1f4842497d7 0x109a607c1830af5) (w 0xa6c3244c1587d2 0x190c3178bd1185f 0x30fe1db86a0987b 0x168a620c2d30659)) (q (w 0x147c0e74c438b02 0x268c2d88477174e 0x73c23c8522988b 0x31263bd8886988f) (w 0x199a623c4e9188d 0x16c41c34c4b89de 0x313608581c6870f 0x13a42aa81cf17a5))))) (q (q (q (q (w 0x31466168511189f 0x1dac4df8a9b0b99 0x301444f844b0a2e 0x9cc60884d7091a) (w 0x11f45e98a9b839e 0x225c616852d0bc6 0x220c3f94c5398a2 0x146c26b81cf0ace)) (q (w 0x198a441c52d0a2e 0x263a62ac6790682 0x2f443f986790402 0x300419485671122) (w 0x1f44139862f05f2 0x1d0426686430c92 0x2d5445188830ede 0x12cc622889f0896))) (q (q (w 0x225c61688990a22 0x22a45e98c5318a2 0x263e2088b189107 0x2f0a58cc3bf17a1) (w 0x1a725e1c4490896 0x195c3f982b51632 0x306c24685390c3e 0x304454d81cf04e6)) (q (w 0x225c2f186010bfe 0x1a9c4508b5d188e 0x2a6e45486a9111e 0x30f258cc075018d) (w 0x2d7634c86a10cf2 0x1a9c4508b551146 0x22644418a9b1152 0x2a02441c511185a)))) (q (q (q (w 0x13c0b7801b0a66 0x2ccc0e5851b0ba2 0x4343788a1b12fa 0x1cdc4c78b3e9503) (w 0x224441b87f31502 0x1f4411382110446 0x112c40a84c5099e 0x168c44b81db0b22)) (q (w 0x22844478c470b56 0x17ec44f86a70d52 0x215c449889b0bc6 0x30b43a2856108d6) (w 0x263e45485111106 0x95c027816f178d 0x17340e581c70036 0x149c22481050ba2))) (q (q (w 0x2a6e32584e912ea 0x2a6c44b8bc31501 0x25f43e286c10c76 0x2cfc39b87390de2) (w 0x20dc3f98891149a 0x8441118227102a 0x168c3e881db0b22 0x227c26284cf0b56)) (q (w 0xe4c35388a1070e 0x263c34c86a10cd2 0x11ac42b88931136 0x220c61687450ac2) (w 0x2e3a31dc8a90a22 0x1a643508679187a 0x10fc31d88a30bfe 0x220c61687450ac2)))))) (q (q (q (q (q (w 0x1d142b08c430a22 0x14462888883185a 0x95c31dc7030d91 0x215e24584b6902b) (w 0x2e6a441c45b0bb1 0x270244dc4b708ee 0x124444d489f8a02 0x293624489c4931f)) (q (w 0x2a0603e8ac716c1 0x14a254dc2d9057d 0x111a4d0c45d1342 0x2543984b558a0a) (w 0x124c25b4b618136 0x143428289c09787 0x30f62c9857c978f 0x1254621c9890c45))) (q (q (w 0x227e284889e988b 0x2712623c451096d 0x122c56b4c518922 0x15f407a8bec95af) (w 0x16825f6c4911382 0x4740e549ab9356 0x315e22781ce98a7 0x73c62cc4e7088d)) (q (w 0x227422f84510e62 0x2dce2088b7298b7 0x72a62ec4e90cbd 0x2b9262fc51b13be) (w 0x305c2cd4c61894a 0x15fc21f84411842 0x12440e789c10972 0x144444a8bd309d2)))) (q (q (q (w 0x2d8260bcc2d1152 0x3cc2bd4c2189de 0x270e24889c298c7 0x1cc4632c4950979) (w 0x4d42934c6796c2 0x19dc32f4c6989da 0x315e62b852298d7 0x2d8425f845318cd)) (q (w 0x31b6090816298cf 0x31be2488b610979 0x31c627781910afd 0x12446388c6f16a1) (w 0x22a445186a9111e 0x144444a8899185a 0x190a451c8a917a6 0x17d44e28b51894e))) (q (q (w 0x31ce28081ce98df 0x268c56b8451088e 0x228463ac89d0b62 0x144444a85f50d4e) (w 0x31de45488a3185a 0x263e353898f1141 0x22546168c4f18ee 0x2e3a627c8a90a22)) (q (w 0x315a63bc4470bfe 0x2d4e5e988a916a6 0x22a42888895185a 0x17d41c34c57989e) (w 0x2cc621f8b3098f3 0x2cc45ae85ff1821 0x2d76288889518f2 0x2f4a608c4e30cbd))))) (q (q (q (q (w 0x313c62b88a916ba 0x2d7645388a3185a 0x313e39880290bc1 0x315e21f84450ad1) (w 0x5b40798a811789 0x14043318a470af6 0x144444a850b0a12 0x2a044ed85689503)) (q (w 0x225c4518c2d113a 0x1bec5ae8685182e 0x16843ba8a1b0efa 0x22544c7852d1132) (w 0x263e60b88a90a22 0x31d4280847d0ad1 0x318c5b049db984a 0x198c32f85d5097e))) (q (q (w 0x2a0628585090a02 0x1f445408a070ad1 0x22644ed8b8f175a 0x31cc2b449db98ae) (w 0x22446008bae9503 0x11dc23e84bf1732 0x142c28087c696c3 0x276c5b085691502)) (q (w 0x22642888895131e 0x2d7434288a3185a 0x2d4c44a47c7982e 0x129c304498f8a22) (w 0x263e4c788a88c13 0x316c2738c4f097d 0x16c456b8c45088e 0x227457681cf113a)))) (q (q (q (w 0x1a14288889504e6 0x9ce5a88b8e839f 0x73e45481cf17a5 0x2ed2304c60915d9) (w 0x224441b8b890832 0x27e45228c5e93b7 0x22345b9842693f3 0x146c324811d05f2)) (q (w 0x2f4a522c44908f2 0x276c5228a819646 0x225445489f91122 0x1df437d87410a22) (w 0x225c2d087751436 0x263c0e7868514be 0x20dc07e8c6c9123 0x18bc5dd832917a2))) (q (q (w 0x2c8c23c8bfb0c92 0x1fcc02081db18ce 0x3f65d687d11366 0x11e45d88c21097d) (w 0x298407e8b8f0b66 0x26cc3e887f30082 0x110421f889d175a 0x22643e381cf1122)) (q (w 0x144444a88a3185a 0x1eaa07ecb5d0d0a 0x16045f641cf8e92 0x3f6288889501fa) (w 0x303a272c4e50af5 0x3f45e947ab89de 0x3c45b640fd9152 0x2d3a3e3c45b0a52))))))))) (q (q (q (q (q (q (q (q (w 0x271a3e8c0f501da 0x1a82448c5d908fa 0x176a44cc5fd078a 0x18f4214489d94b2) (w 0x18f64cd87370d26 0x148a451c453097d 0x6ca4c7c44f09da 0x11442da49b38806)) (q (w 0x225423b8a8093b7 0x22943a288a90a22 0x14724fcc0fd1852 0x15fc37a84d7142a) (w 0x272c44b811d18a6 0x1124227807d106e 0x12f44468ac70e62 0x10446388b87096e))) (q (q (w 0x1aa4450888f0922 0x27e42d581db0d4e 0x1d144548511112a 0x3f607e8c29114a) (w 0x2be42a8858f17d1 0x13a422785228a23 0x1d1621686a08e63 0x190a447c10b1679)) (q (w 0x16c433048958956 0x271e2d889c69143 0x27e601680f10469 0xaba522c45d0a51) (w 0x22c252fc6c90e12 0x13f41af4a618996 0x67414582d10946 0x5ec42e42d1833e)))) (q (q (q (w 0x2a062a9852886bf 0x2b1e45f84cb1169 0x22fa1c4c58b0711 0x162c5154aed8996) (w 0x13343e94b5187ea 0x2d761d688c296a7 0x188a5b0c4cf1161 0x298445f4b738b62)) (q (w 0xd7e0be835e9713 0x2e662a283ad1845 0x1b3a5d6c71505d5 0x10925d7c17502ee) (w 0x1b225dac3a907de 0x111a5ddc2fb0602 0x168c2cbc5990b2e 0xbec1808242978b))) (q (q (w 0x4c008885c97a3 0x197a5e9c00d1172 0x188a280c50b0a02 0x16c42804bed8b6a) (w 0x305e2d488b4981f 0x2b82610c41b1071 0x3d42bc4ae18a12 0x4345204c238afa)) (q (w 0x73e0e783609483 0x21725e9c8b917a5 0x2f2c2ae4c259396 0x33414e8b429853) (w 0x100c5e94b438192 0x17944ce4c2d880a 0x26d42e8499d860e 0x25442e49b58d26))))) (q (q (q (q (w 0x16c45ed4c4f8136 0x11f42234bdb980a 0x16c46078ba718b7 0x21744f28c4a98bf) (w 0xd0433c866098c7 0x30960768c2498cf 0x31b61dd83c117a5 0x2002639c451088d)) (q (w 0x31d61ce8a290ab2 0x12da63dc1f91021 0x2efc34c4c7d8912 0x148c4fc8528977f) (w 0x283e507842898ff 0xd2a640c0ef0471 0x320e333865f06d6 0x14ac293847708cd))) (q (q (w 0x1a3a643c4eb190b 0x133c3ef4c899336 0x323627486669917 0x13a432f836b0ccd) (w 0x32461648a82991f 0x13a4647834b0ccd 0x2bde57e8af69927 0x9ea507c39d141d)) (q (w 0x17662ec85e10532 0x32561f381f7084d 0x2a3263acc751169 0x2bac57b4a8d831a) (w 0x2a6c30d4c978a4e 0x116c2f04a9b8c46 0x326e22a84469933 0x1f5264ec4910c45)))) (q (q (q (w 0x1c243644c9f8612 0x170c44189449943 0xc1c5c04ca38b82 0x1c5638a82e89703) (w 0x329639b8a0906f5 0x12342be84ab0c41 0x32a61708636994f 0x32ae014802b0bc1)) (q (w 0x14ac293845515ed 0x13c4281857c95ef 0x3c09e4cad9782 0x2e0c2be413d8012) (w 0x26b2657c6290cda 0x140c2784cb18a7a 0x32d613089369967 0x32de5c78479097d))) (q (q (w 0x1a6a65cc5f50bb5 0x221c62482950a16 0x1e2c34c4cbb8bb6 0x32f623c84688f17) (w 0x16aa65fc47708d1 0x17fc3214cc18aba 0x95462d869a9987 0x18da62dc34b13da)) (q (w 0xf1c125829b0c92 0x157c223847d0d36 0x319c204861d0b8a 0x197c07b8c5b07b6) (w 0x188a62dc5010cc2 0x25b2662c61d094e 0x247a663c8d90d52 0x133c3ea4cc98d52)))))) (q (q (q (q (q (w 0x1aa447b4ccb9196 0x176428f8464999b 0x333e00482bb188a 0x332426786a90fd5) (w 0x32c5c38cc71996 0x178465582f1004a 0x94415f823704ee 0x333c07b83db0696)) (q (w 0x129c257862d0c0e 0xf6c1a5824d087e 0x1a6c60c80f7198a 0x316c66283db13da) (w 0x3066330865f01ee 0x239c62dc4cb11c5 0x20c04787ce99a3 0x210403f87da99a7))) (q (q (w 0x132c4734cd399a6 0x335e645890e99ab 0x132c65accb51169 0x336e08e851899b3) (w 0x23c266ec07701a1 0x7b43eb4cdf99a2 0x2112670c8e7107a 0x33964208ce38996)) (q (w 0x22c256fc48d15bd 0x132c4ac4ce7958e 0x21040b9881e99d3 0x162c2d04ceb9196) (w 0x33be085899899db 0x1f22678c62f0c39 0x204c4f682b5198a 0x170c593869d06ce)))) (q (q (q (w 0x197c07b8c190d32 0x33944274cf38cc2 0x3444f18ce099cb 0x4144cc4cf583b6) (w 0x334c0578acb0066 0x314c4954cf78726 0x1bc43d0863f117e 0x33e621487370e7a)) (q (w 0x24ac67dc11d1679 0x1f467c8307117e 0x3f41c98cf70196 0x339466f8cf504fa) (w 0x104c20485a30472 0x18a42b88497082a 0x197c07b89ed0662 0x120427486250cc2))) (q (q (w 0xb7467985fb08f2 0x3314311861d05c6 0x27b415a8cf10bc6 0x2c9c34e83671026) (w 0x3dc60c86990b86 0x210213ec6610cbe 0x33ce4278c198996 0x19467bc66d0af9)) (q (w 0x23c41e4cf980d2 0x343b94cfd91c6 0x218267fc94f0022 0x34064698011001a) (w 0x340e46584cd0fa9 0x1d8a680c0131a01 0x4c424800d0022 0x133c3e74d059092))))) (q (q (q (q (w 0x4400988649a0f 0x1a42684c8eb001a 0x30cc23249ab9356 0x34362d885e09a17) (w 0x343e476844b11c9 0x173a688c5b10bb5 0x13345544d1392fa 0x236426a87d49553)) (q (w 0x149c34b86629a2b 0x345e57785aa8d2f 0x23c268cc4ed1909 0x132c3f24d1b98b6) (w 0x15fc57e84989a3b 0x347e22588b08933 0x24ea690c03f019d 0x1f6a645c90f1916))) (q (q (w 0x2aa66458aa91a3a 0x4ea645c297019d 0x341268ec527170a 0x76c2d54d2385b2) (w 0x25404d87629a4b 0x34a64248b009a4f 0x34ae1b883670cc1 0x2272696c5e50c7d)) (q (w 0xca4682489d8c06 0x1040b14d2f8646 0x16aa699c2211a63 0x2cb42234d35844e) (w 0x214441d8c1b0682 0x1a9c35286a9109a 0x191269bc8551092 0x19c0ca4d398bea)))) (q (q (q (w 0x34f626687ce9a77 0x1a8269fc3190c91 0xbe44ca4c2f985e 0x35060c4857a932b) (w 0x2b662d88ad904f9 0x92c15f805b0961 0x1044602861f0c0e 0x168c6714d43882e)) (q (w 0x213c6a1848b1082 0x351635488549a87 0x351e23e84771345 0x9bc1a5800f1535) (w 0x2ddc6828d4984e2 0x16c432f86670cf2 0x3dc67c87629a97 0x13bc667876299f3))) (q (q (w 0x198433c8d0504e2 0x16c46628d4b19f2 0x111c2458c050c62 0x1982138c849181e) (w 0x176a667c65f19f2 0x2b5c667869504e2 0x16c44248c0f088e 0x3412138c45108be)) (q (w 0x16c433c8ccf8ef6 0x1d8c2d88c4499f3 0x9c467c866101ee 0x3162138c45f0b62) (w 0xadc60287630916 0x117c424827105b2 0x139c3b1427188a2 0x188c6628495088e))))))) (q (q (q (q (q (q (w 0x117c2d8884904e2 0x17f42ed427188a2 0x18c46a58d0509cf 0x111c662848b180a) (w 0x9c432f86770cf2 0x114422f85b11092 0x13bc622876284e3 0x16c442484451762)) (q (w 0x17e46a485da98b3 0x2f6c16c8b771a0a 0x33e62d88c050c46 0x111c58f84e31381) (w 0x117c228827118b2 0x1192138c5b11092 0x9bc619845f95ee 0x16c44248d05057e))) (q (q (w 0x117a62cc06904e2 0x92c158888708f2 0xd1c07980ef18b2 0x212400580f70686) (w 0xafa62cc2710b62 0x29241a54d49882e 0x111c271865f0cf6 0x31643b18459091a)) (q (w 0x292603485b11092 0x21242468b21088d 0x27941f084590b62 0x1d8a1f0c0691492) (w 0x1d8a524c46109da 0x2cb45b7845909de 0x212403483e10cce 0x125c3b143e18b62)))) (q (q (q (w 0x11645d88c5989de 0x35362d888490882 0x2c07980ef08bd 0x92c678860a88bf) (w 0x1d8c23087b51722 0x138c32f867b08be 0x2cb430e8271092e 0xf846628d4d088e)) (q (w 0x33e21f0c5b11092 0x2cb4270865f0cf6 0x29245d885b1088a 0xf842d8884908c2) (w 0x33e6354883a88bf 0x138c32f867b0f69 0x32c68347b5888a 0x12bc427860b053e))) (q (q (w 0x943da84471836 0x21245c884651956 0x301416c82711082 0x1ed62d883e10c46) (w 0x1ed456d806508bd 0x117e2d883e10c46 0x1f3c2678649109d 0x351441d47b58196)) (q (w 0xf8431182bd1a8b 0x13bc5d843e18b62 0x110422c83e10ec6 0xf862d8884908be) (w 0x301431182d9199d 0x16c423b845918b2 0x348a22fc3e10cf2 0x2e446628c050bfa))))) (q (q (q (q (w 0x292422f844716de 0x19dc13885b11092 0x352a22fc3e10cf2 0x34142fe85db0062) (w 0xf842d88c0505b2 0x9bc5bb82be9493 0x34142fe85db0062 0x1d8a667c3e10b62)) (q (w 0x176c4438031068e 0x11945d08ce29a47 0x350c1a544659082 0x348c34a84650016) (w 0x333c12582b50562 0x12942538b6b109e 0x21242238cc51492 0xf8433c867704e2))) (q (q (w 0x33e2232c5b10cce 0x199c232845913ca 0x117e42a85b108be 0x1196330833d04f9) (w 0x303c5b744a78b62 0xe0c20b869d1536 0x197c33080f70696 0xd1413e4a498b62)) (q (w 0x1d8c22c84a71492 0x117c32f866101ee 0x11661f085b11092 0x116415b84970c45) (w 0xcf45848d050b62 0x312222fc5b107c2 0x111c23b85fb0826 0x19e41a58b77198a)))) (q (q (q (w 0x242d888490cee 0x117c1f08459001e 0xf842d8845f04fa 0xa4c14b87b488bf) (w 0x210416c805b1a0a 0x2462c862280b7 0x16c422f866708b2 0x2a94138805a894f)) (q (w 0x17f42ed8069180a 0x116425382b71a0a 0xf8422f86610cf2 0x17dc223405b8b62) (w 0x10fc5ed42718c5a 0x19e41f0c2710c16 0x341419e8661165a 0xaec15b8c050bb2))) (q (q (w 0xa64424800900d2 0x16c4d185b10bc2 0x3dc13b8762856f 0x319c32f8661057e) (w 0x9dc15f42bb8cf2 0x198407b83410ec6 0x19ec1f0433d8cbe 0x185c68282bb067a)) (q (w 0x178414c884905b2 0xadc02d89a30b62 0x9d420882be87c3 0x1c7c5dd82e888b3) (w 0xdfc1bd80dd0676 0x1a3c3dd86d90e5e 0x20cc204883d073e 0x20dc15f83cb108e)))))) (q (q (q (q (q (w 0x9644d185e30c96 0x214c3348353054e 0xaec19e84591072 0x16c2f082b704a2) (w 0x1aa44ee42bb8b62 0xaee42a82bb05ce 0x3dc19ec7c10ec5 0x1a0c2fd8b6e88b3)) (q (w 0x212422c8661165a 0xad41f08c05056e 0x178414c82bb1a0a 0xf8602d89a30b62) (w 0xcf400583470bb1 0xf84333433d8bc2 0x341415882b5067a 0x178414c82b70576))) (q (q (w 0xade02d89a30b62 0x94413a84130695 0x334c18489d284eb 0x2a9424a80cb0f9e) (w 0x9644d185e3067a 0x1894311805b0bc2 0x20dc2d882b70c3a 0xe641d18ca08577)) (q (w 0xbb41bd8051055e 0x1e9436c872f05d2 0x32c3e783090c7e 0xd1441c85d91956) (w 0x9d441b82bb0796 0x120434186610662 0x20cc429860b0882 0x9642f1860d108e)))) (q (q (q (w 0x16c4d185e10532 0xb14128884f0c4a 0x331431b82e305ba 0x9d62d882b70c3a) (w 0x17ec22386771821 0x16c4d1884904ea 0x9d62d882b7198a 0x17dc6788d371a09)) (q (w 0x268c2f0829904ea 0x9d62d882b700b6 0x9c468283431659 0x178414c884919e2) (w 0xadc30e805b1346 0x271a15dc2750b62 0x111a171c4410cee 0x197c1718bb10bf6))) (q (q (w 0x16c4d1884901ee 0x9d42d882b7198a 0x94431b42758576 0x2cb422385fb0d06) (w 0x331415d82750cc2 0x16c4d182b70c3a 0x9fa02dc8490b62 0xe3c2944275882e)) (q (w 0xaee11285aa856f 0xb8e46e853d0fed 0xcf629b853d1001 0xcf44068539127d) (w 0x24842a287fe867b 0x196c07b834e8687 0xd0c497434586d6 0x14e4486433d867a))))) (q (q (q (q (w 0x11e45cb43438ffa 0x14e449e434f8a46 0x132c404436b9016 0xf8602d8850871f) (w 0x192222cc43f196d 0x774626445f8c02 0x148c23c86a0894f 0x104420c883a8f6b)) (q (w 0x1f3c10188448f83 0x162c462483793c6 0x274e37887750b42 0x277645586a91189) (w 0xc945e949e38812 0x16442d44a49863e 0x16a42cc8cc09613 0x2dde07f816a96df))) (q (q (w 0x2dda608c08f1161 0x2b82626c55f077e 0x49c42e4ae18a9e 0x8442d44c598242) (w 0x278e20589e2996f 0x31b231ac5c50c69 0x20dc67043b5876a 0x31b604e8d26906f)) (q (w 0x204a094c12918b1 0x110c57f48138026 0x316620f8c7495ff 0x1ed2138c5c504e1) (w 0x29545d847b58aaa 0x31d60de8cf49763 0x31325a8c1fb16a1 0x10fc5874c4d84aa)))) (q (q (q (w 0x189e2de8626961f 0x14422f4c5bb0bd1 0x2405845118ab6 0x8045cc40af815e) (w 0x25040f188308163 0x333e4698d009733 0x338659686830cc1 0x6525f9c02717e5)) (q (w 0x1922671c0090016 0x16c4517431d863a 0x1de42d04a2f9346 0x247c26687ea99eb) (w 0x340622585d099f3 0x19162e185c50c89 0x348e48f844b12bd 0x341a693c0690979))) (q (q (w 0x206a683c845044e 0x30cc3054d3783ea 0x132c49b4d438bb6 0x132c6834d4b922a) (w 0x257c2f289729a0f 0x186c03482be9a9b 0x307c2f84d4f8c3a 0x18746628636983f)) (q (w 0x342e68585e09aa3 0x354e2d7865d0afd 0x191a6aac491170d 0x16645774d578c6a) (w 0x44009823a9ab3 0x8d26adc5c1001a 0x14143404d5d8026 0x1a0638087328a0b)))))))) (q (q (q (q (q (q (q (w 0x2e12179c2f30979 0x5bc367473389d2 0x6242be4d5f82e2 0x358e24b8bc09ac3) (w 0x149c295847715c9 0x359e19386489acb 0x2e6a6b4c44b1081 0x16c4264b9b8922)) (q (w 0x16e35286a710a2 0x19226b5c33906f9 0xedc6ad4d6d8642 0x32ec57d43b78766) (w 0x2b6a57dc5f51892 0x16aa624c06500d2 0x28142114cbb8412 0x4400680149adf))) (q (q (w 0x8da6b8c9490026 0x21b26b9c013001a 0x244c0098011001a 0x245413088b09227) (w 0x35de35788609aeb 0x221a4c3c98705d9 0x17143214d798bea 0x2f842f94d7b8b86)) (q (w 0x35f6041891a97c3 0x35fe08e810b0ffd 0x21d2583c261160d 0x36060088013001a) (w 0x1fdc41d810d1199 0x1fd408688b29b07 0x7a43ef4d859afe 0x24d46c04d8783ca)))) (q (q (q (w 0x4c0068770926b 0x33fa6c0c9450022 0x98452b40138026 0x20ec085807f19ff) (w 0x36263fb87d511aa 0x362e461826112b9 0x25d26c6c4e9192d 0xd3a6c7c47908fa)) (q (w 0x175407782390926 0x2c7c39989750cc6 0x363c2238c610a1a 0x15ec57e8d8d15b6) (w 0x23c25a434f89d2 0xdfa6c9c44b1b23 0x1446484d95823a 0x2c4a6cbc2ed05d2))) (q (q (w 0x1a3c4f385cf0cd2 0x2c4e4cd86d315ba 0x109a36ac6d50b9d 0x79c2124d99860e) (w 0x4bc11b4d9b873a 0x23c4874d9d824a 0x36860478a569b3f 0x368e182807f1331)) (q (w 0x36962e385c30d31 0x25de566897711e1 0x2b3640281e71095 0x244e1df83c51225) (w 0x369e1ce8ab11701 0x27d26d4c0ef0a4d 0x1fc0e44dab841a 0x36be03f88429b5b))))) (q (q (q (q (w 0x1d2240ac66f1029 0xfbc5dc4db18b06 0x14602882ae9773 0x160e2c385830e95) (w 0x146174805105d9 0x2ea22c3c5871b61 0x6044fd4ba984ee 0x36c603781b28303)) (q (w 0x18fa5f3c18917cd 0x2a8a35fc68f0d7e 0x30cc2234db380fa 0x36de13085ce9b6b) (w 0x2ad25b8c49316e1 0x26c5324db989de 0x36f62488c229b77 0x27e26dfccab1a15))) (q (q (w 0x5dc3614dc18926 0x37162fa869a9b87 0x139a6e3c5650d39 0x8642d4426f84de) (w 0x6526e4c82109cf 0x122c30f4dcb80ca 0x19bc3474dcd8c5a 0x18b4246861e9b9f)) (q (w 0x30a661485aa9ba3 0x27da6e9c7dd1042 0xbd43244dd583b6 0x7846e989209baf) (w 0x24940ed81ef03d6 0x2a8a6e9c1e70ffe 0x164461a40ab8156 0x376e551890c9bb3)))) (q (q (q (w 0x19226eec4d51241 0x4643614ddf8bee 0x2a163348a849bc3 0x4fa450c8a1124d) (w 0x15742d14de381f6 0x1bc41ea81c69bcb 0x1bd41e68b0a9bcf 0x8642d34b0b838e)) (q (w 0x228e45184469bd3 0x1a8a6f5cde706f9 0x1922351c3c50c02 0x310c54d4ded8bfe) (w 0x2b5c57d4c438922 0x17ca57dc5b11346 0x37be2e785d308de 0x191c52e84ab088d))) (q (q (w 0x2334354893094bb 0x370e0ba8dc29be3 0x37ba6f0c1131bc1 0x2be42d54def84ae) (w 0x37d62d485991be7 0x1b326fbc08f1bb5 0x210a6fcc08b010a 0x142452e4dfb9b0a)) (q (w 0x37f64eb82ea94bb 0x187a6ffc5b11a15 0x2d9a700c2d305ba 0x18ce32386490c66) (w 0x2d9e19483230df1 0x1a72701c09d0979 0x9642e84e0588fa 0x1a4c27d86749c0f)))))) (q (q (q (q (q (w 0x159c35044fb8d1e 0x2f2233ac3b90bf6 0x8746fa4e098b22 0x312e1a38c4a9c17) (w 0xcea706c2230b51 0x314c4564a3f947e 0x2a9e1828aa69c1f 0x59a708c4d512d9)) (q (w 0x1bac0bc40eb81d6 0x1a9433946eb800e 0x1d243d684a10d82 0xe6c1ca8bd10da2) (w 0x275c17744a185f6 0x1d923d6c1cb0ce7 0x38c26e81790dda 0x10cc21b851c8ddb))) (q (q (w 0x8c40708a3e93af 0xe6c1858428947f 0x4745ab8ba48617 0xfde34083f69c27) (w 0x187a340c07f13e5 0xe545e84e158c62 0x1a9c35289629c2f 0x38661fa881e92c7)) (q (w 0x117a70dc44b1539 0x132c51b4e1d8652 0x21c04686ea9c3f 0x196c32e827c9c43) (w 0x389615a8e149c47 0x22fa340c3050d01 0x122713c8bb0bea 0x13343f34e298902)))) (q (q (q (w 0x24e2716c91b1c57 0x1c9c1be4e2f8d4e 0x38c635388c48e4f 0x111a719c3290c91) (w 0x132c48f4e3580ee 0x20e271cc96d1c6f 0xe3c3fe4c119822 0x2a445ae87f4871f)) (q (w 0x2a4456887f896bb 0x361408887ee95a3 0xad46784e3b8a26 0x38fe04781ca9c7b) (w 0x17d457d4e41821a 0x35ce0088d7295f7 0x390e01f83c502cd 0x391619183291025))) (q (q (w 0x4a1adc35b147d 0x20c5454013929e 0x18043214e47860a 0x1a430b8c089c93) (w 0x238c04187d69813 0x20ac1fa896c9c97 0x393e352892c9c9b 0x1d2a728ca710d41)) (q (w 0x279a2c4c5890b0a 0x1a82394c2ef0e52 0x261c2e84e538726 0x39564c08b3e930f) (w 0x1a3272bc0e50f45 0x1a822dfc5bf0b76 0x28346ca4e598bea 0x157c03b80c89cb7))))) (q (q (q (q (w 0x7bc72d84289cbb 0x1af435a8a0a9cbf 0x398e14f80ce9cc3 0x602732c0750191) (w 0x68c0644181830a 0x1bc04a80c8830b 0x39a601f80c69ccf 0x39ae21289d51c99)) (q (w 0x20b2736c15901a1 0x1dc0da4e6f8b16 0x39ce07f81609ce3 0x109273ac9a31229) (w 0x12742434e179c2e 0x160e26385829cef 0xb9253fca7f0701 0x39e603a82b50c5e))) (q (q (w 0x1f3273dc03f02c1 0x236273ec1fb0406 0x19e434e4e7f8996 0x9846804e81877e) (w 0x25b435389609a03 0xe7c29b86929d07 0x3a1e3818bba9d0b 0x24721ffc3ff0df1)) (q (w 0x232a744c8b1073e 0x132c48d4e8b9cfe 0x21b6265886c9d1b 0x1a6a747c29702d1) (w 0x78c40d4e918cf2 0x3a5635488c69d27 0xa7c74bc2d31ae5 0x3a6e0f188189d33)))) (q (q (q (w 0x35c666786af1ae1 0x3a7649686ab1251 0x245a355c6ab12cd 0x259274fc8cb0d5e) (w 0x20ea750c8dd0d5e 0x1f32751c84d0d5e 0x235a752c1e303da 0x1a9c46f4ea78d52)) (q (w 0x2e6442a4ea98d5e 0x22ac35788bc9d57 0x213435388549d5b 0x3a9463d87ce9d5f) (w 0x232c047883a98f7 0x327e64f88d89d4b 0x33e2758c1e31691 0x222a681cd030d52))) (q (q (w 0x25c2667cccf0d52 0x236a759c6ad0d52 0x3ad675988df0d4a 0x208a75bc4cf0fd5) (w 0x16d460d4eb983be 0x202410088f09d77 0x7bc0f487f89d7b 0x7bc10087ee9d7f)) (q (w 0x7a40f187ec9d83 0x1fbc0fa88109d87 0x1abc4654ec39d86 0x178c2f28e749d8b) (w 0x246c5928585039e 0x1ab4224899b0eea 0x1bd437884d309a2 0x33ac48b8eb10f5e))))))) (q (q (q (q (q (q (w 0x244447c881f123a 0x39d608684cb1196 0x2904763c44b12b1 0x39d2764c08f0996) (w 0x237273ac9191d8a 0xb646024ec58a8a 0x1fc3ea4ecb96e6 0x203c2a289729d9b)) (q (w 0x3b1676287f69d9f 0x3b464078e4110a9 0x1aa441d8e410fed 0x3b463be86fb1da2) (w 0x3b4e3fe8ceb1665 0x3b5640f858b123d 0x3b5e0f681ff0fdd 0x3b5c3e781e90f95))) (q (q (w 0x86c18f84309daf 0x3b6e20180129db3 0x2a6a753cea91d4d 0x112c5204edd8922) (w 0x14e40f48ec89dbf 0x3b7e0478ede9d93 0x1aae4b186ab12e1 0x15f42bf865d0cd9)) (q (w 0x3aa4753896692c7 0x235435789569dc3 0x71c0478cea9dc7 0x14045d84ceb8396) (w 0x27a65e389e89dcb 0x3b625e3cbc70d05 0x18041524ed9880a 0x3ba604a84be9dcf)))) (q (q (q (w 0x3072775c8910a51 0x132c76a4c1d880a 0x328c7754ed58b42 0x37044e24eeb88b6) (w 0x116c651889116da 0x32ba448cd430b92 0x25e44b54ca38922 0x37062e48eea995f)) (q (w 0x3bae1fe821b0861 0x188a776c45b0a51 0x346ae4eef857a 0x11dc2b74d5d8022) (w 0x6da778c5270a56 0x3074218421b8436 0x1aa471c4ef3842e 0x3bd626589149c73))) (q (q (w 0x222a77bc2370c45 0x27241754ef98d4a 0x3bee35289309393 0x2332708ce110fd5) (w 0x363277ec7f70a72 0x3bfe274818d14aa 0x25da6becd7d0fcd 0x170c1a7497785ce)) (q (w 0x38ee1bc8e3a869f 0x307a73cc3231cf1 0x8546144c1f8b76 0x1a060f586809853) (w 0x2c326d1c1eb1b45 0x94c3194b0d8462 0x73e2df81ce8c67 0x39e2250c39f0941))))) (q (q (q (q (w 0x191452e4e798802 0x297619186328c8b 0x35ca1c4c1fb0711 0x2c8c48d4f0185b2) (w 0x35a66b4884a9e07 0x3c1646a844b1195 0x1fda783c4491541 0xd1c69d4f098d5a)) (q (w 0x3c2e333857b0af2 0x1f32786c2e31199 0x2d343f74f0f83ca 0x21540ee8830969b) (w 0x213c0ee882a9e23 0x2d260ee8b489e27 0x383478ac58f1981 0x3c6620184309e2f))) (q (q (w 0x3c3e5a681dd1e1d 0x1ff24ebc9d711f5 0x246448e89151962 0x34b43cf89ac9963) (w 0x233429b88ce935b 0x3c7661187729e37 0x31ec3ef8eb91089 0x3ae60518c6498f7)) (q (w 0x3c7e4a085371261 0x23364668d830a31 0x25b2789cf131011 0x1a944b94f218d4a) (w 0x3c960ee88229e47 0x187a793c44917bd 0x2bbc5cb42f385e6 0x2242794c4e915c6)))) (q (q (q (w 0x220c64c8dc10532 0x220e27485788533 0x13a47858b1f1761 0x20440f887ce9123) (w 0x23725a6cf0f169a 0x3c2e4b78dc18d5a 0x8da787cf1b11b9 0xc942184f2b81da)) (q (w 0x3cbe11b8d509e5b 0x3bc2798c07501a1 0xd1c09a86630a16 0x28b2634c4ed18d2) (w 0xeb44ce4ef1826a 0x1dc4432877f0fe2 0x3afc760883c8ee3 0x7fe0ff87d69e67))) (q (q (w 0x6ae06781ab0195 0x203a79ac4191e65 0x104475a4f378d52 0x231c10087f69e73) (w 0x38443548d149e77 0x1aa408688549a2b 0x286c28c88cd1e6e 0x135c2c085a10eea)) (q (w 0x3b8424b857f0afa 0xcf42088df10832 0x1aa446548cd8b3a 0x33cc1c78ec91cea) (w 0x19c0c68187097a 0x3f46f888cd00be 0xe3e2ce833d0822 0x10644cd8ed11961)))))) (q (q (q (q (q (w 0x160424885a10eee 0x198c334857b0afe 0xd1c27786670b66 0xe44126827e919b) (w 0x3b4a13fc9e9178e 0x33cc3be8ed10df6 0x62c0c1827f1daa 0x199c2d988cd01da)) (q (w 0x1dc41a384ef0cc6 0x37c407e8cc7071e 0xcf479c84110816 0x102c79a84170b3a) (w 0xe2c2868662871f 0x61c5d18d650b36 0x295456d85790c3e 0x3b8427484971892))) (q (q (w 0x10646348f330ee2 0x3ad42ce840b01fa 0xe3e20b8411071e 0xe3c76286a91d9d) (w 0x1ad4515438f8822 0x19b461147718d6e 0x3a5447b48cd8922 0x31a620c885494ab)) (q (w 0x26b435d86b91455 0x1ae6354877111aa 0x38e44d6c09518c9 0x237c77081231406) (w 0x13bc13f86628247 0x12f404a823b068e 0x3b8471c84911946 0x345435c88df0246)))) (q (q (q (w 0x102c07e8a55060e 0x48e208838f1e72 0x7bc3e086a918d1 0x102c2088a550246) (w 0x61c61e4123882e 0x10440918cc68d73 0x37c40988b1c8247 0x3ce4091852d0a6e)) (q (w 0x36c2091c38f0822 0x1c54213438f842a 0x135c2c087688e2b 0x1fe23b4c57f0afa) (w 0x8540b041ff83fe 0x149c6f847c181f6 0x20f2634c52d0a6e 0x8540d94ca39d26))) (q (q (w 0x7ec0f788109963 0x7bc4204ca39946 0x7bc4254d1591c6 0x7bc3b14db191da) (w 0x1040644e1190ca 0x13544d687e89c73 0x1b1273ac4cb123a 0x39d47504e938146)) (q (w 0x12444bc4e758822 0x3a8478584ef0afe 0x25ac73a879b0822 0x105c45349798246) (w 0x17c6328cae914f 0x23c551891c995f 0x1cdc37881c900fa 0x23d44538307084e))))) (q (q (q (q (w 0x214c41783e70816 0x32bc3cd8a350306 0x5b420888dd1d42 0x48c47a896b12f2) (w 0x106442943e78816 0x48c47a83e703de 0x85406641238816 0x20be034898887cf)) (q (w 0x8ec124823919c1 0x4c424b87f0914f 0x3bc42a28c690afe 0x25e629685371be2) (w 0x262623b847b02cd 0x24c251acd0f11c5 0x10447704caf9c9e 0x180c02184829a1f))) (q (q (w 0x198c3098b408087 0x1ddc1a3899b0cce 0x160424b85a1114e 0x343c2bd857f12f2) (w 0x25e679c84110246 0x2d0669186a91e09 0x286c28b8449096e 0x15f42c085a10eea)) (q (w 0x229c6f884970a6e 0x25e426b84ef09d2 0x25e66878f390822 0x199a4cac9950ef9) (w 0x15e273ac0f301ea 0x1684764c4d70b02 0x1bc450a87750a2e 0x23c768c1c90dea)))) (q (q (q (w 0x5b4033818d1d46 0x35de6bb80149d47 0x272c74f844b1d45 0x37c429b8d771dc6) (w 0x35de4bc841101fa 0x2cd411c81871121 0x35dc2748c8d0832 0x25e479c85b31cea)) (q (w 0x23c6644891882e 0x3b4459acd451d4a 0x319429b8b411a8a 0x2a8c5cb4d779be2) (w 0x15e42cd84410a12 0x187c3168d7709d2 0x17c032818d030e 0x104407e88a700ce))) (q (q (w 0x48c4bc816d0b3a 0x2b02091cf391122 0x10dc27b84dd093e 0x1a3428b85a108e6) (w 0x266c50a87750b7e 0x2cd40e486f50de2 0x3f413f8b411a8a 0x9fc6428df10cd2)) (q (w 0x6440c5866318d2 0x34c07980ed01ea 0x192c4bc816d0246 0x3d620b8f391122) (w 0x48e10182010f95 0x351213fc1fb0f01 0x10642088a5503de 0x1f5a07ac40b01ea)))))))))) (q (q (q (q (q (q (w 0x7e673e881b03f2 0x2be22dfc4851695 0x79c3fe48918912 0x2b062278bc292f3) (w 0x31a600781931959 0x15e2656c4171535 0x141c0b14d77891e 0x13960c584e49cfb)) (q (w 0x182630485c304e5 0x321a74fc2b90659 0xc1c5024135826a 0x2846324a0593aa) (w 0x31fc11d8c98990f 0x2ad23e3c45b0f8e 0x35dc59d4ab589d6 0x3266183863e98ff))) (q (q (w 0x2bba634c49318d1 0x38ec6fd4d778916 0x271424a87c69bf7 0x8c13d4e3b9342) (w 0x177c2418a5905ea 0x19b2011c5f70c92 0x7dc3e542f5894a 0x11142718b3a9d47)) (q (w 0x7cc0fe87cc9da3 0x3a8e75187ec9da7 0x37c276ac2471e5d 0x8ec76a4ee3882a) (w 0x302e0c68c0a9dab 0x3b52778c1d31545 0x326c4ba4f05970e 0x3c2e2fa8ba69937)))) (q (q (q (w 0x190c14f82d31d3d 0x31da74fc6470c3a 0xa4c22f4f2f9af6 0x117e6bc85f50bb6) (w 0x40a79ac20d0b4d 0x3cde0b1816906de 0x22b2751ced31d45 0x33fc4564ed395a2)) (q (w 0x3cf641e8cfd11da 0x3cfe01580270a51 0x3d060f581e10f99 0x3b5c4008d871089) (w 0x345668a890e9b0f 0x3b5e49c81ef11dd 0x132c4b64f43909a 0x1fe40ee883c9e8b))) (q (q (w 0x79c3f64f479036 0x3af62658ebc9e93 0x3d2e01f832501a1 0x260a7a6c4cb119d) (w 0x13227a7cd9b0216 0x7f43ef4f518cf2 0x3412091c1231002 0x192432386010c5e)) (q (w 0x3f2697cd2f1ea7 0x380443b4f55881a 0x180461f4f57894a 0xe8c12f837e987f) (w 0xe1607783849eb3 0x197e34c85d50cbd 0x16aa7adc4cb1281 0x7847a44f5d843a))))) (q (q (q (q (w 0x177c15b80229e93 0x3d7e22b89e0856f 0x239c41181e11089 0x284c0e34ca39946) (w 0x3d8e18384229ec3 0x48e09181ff11cd 0x7fe1a589ed16ed 0x20427b2cb5d0851)) (q (w 0x3d1c7a487ef03e6 0x386670c891e9e8f 0x23da7a4c5530b55 0x22fa7b3c83103c2) (w 0x1f4a7b4c809073a 0x34727b5c7e104c2 0x4145ee4da99b52 0xf9415383e297bb))) (q (q (w 0x3dbe6ac85aa9edb 0x2a6a7b8c2191be9 0xe7c5894f738b5a 0x3dd620a88549627) (w 0x334c1754f77811e 0x256413088be9ef3 0x3df665080509ef7 0x38fa7bfc14d0365)) (q (w 0x8442d54a139426 0x20418789989f03 0x3e16209888c9f07 0x1f3a7c3c10b1425) (w 0x214a7c4c81103ee 0x20e27c5c93f03de 0x3e1a7c6c8b503de 0x26046cc4f8f84c2)))) (q (q (q (w 0x3e267a08f889f23 0x71a7c9c41701f9 0xa6c0094f958df6 0x3e6620788509f2f) (w 0x37ee6c28dfb1071 0x22423dec7bd0a2d 0x22462a8889b1af6 0x29fa4f6c38313d9)) (q (w 0x18bc3b64f9b84c2 0x3e7610887ea8edb 0x120a7cfca170a39 0x111a7d0c02b003e) (w 0x2c042d14fa390ee 0x3e9e1308da09f4b 0x249a7d2c8911f49 0x3ea642188b319fe))) (q (q (w 0x72a6d7cdaf0fb9 0x1fc0e54fab8102 0x3ebe265893c9f5b 0x14127d8c41b01f9) (w 0x14162648e5906e2 0x15062a085430e95 0x28ca1b8c371078d 0x26040e4454384b2)) (q (w 0x32560b98c951f67 0x3ed62d486450b55 0x23027dbc4810d41 0x17fc5aa4fb98822) (w 0xd125aac6a10d3a 0xd1634e83910822 0x3e5a7ddc1730391 0x37f40e54f9785a6)))))) (q (q (q (w 0x32427dec07f1bfb 0x36c029801d050e 0x72c0e482ed05d6 0x32461ae86fb0db2) (w 0x36c00e80530d9d 0x38fc0e482ed05d6 0x3efe04786f1134e 0x3f065b582dd1689)) (q (w 0x109a60fc291183d 0x32463a084291922 0x41c0a380d5038d 0x214420a8eb481ab) (w 0x7627e1c1ef020f 0x2adc0094fc582fe 0x2ade20284030352 0x3f1e7e1840f11e5))) (q (w 0x31c76c83250025 0x3f260a5814d01fe 0x3a327e5c3bb0025 0x142c33f4fcd897e) (w 0x5ac0c4835106ee 0xc9400983bb189a 0x68c03b8075156e 0xfcf905a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1089970077414260850),(10,1053922586415644778),(17,8892371093802672767158),(33,596752388752150814567853006993),(40,747805852612901954708832616486),(45,127004197232670),(85,129206509232287),(87,927837191354318991),(88,4464548965583463874585),(106,708186330525489717430808944659),(111,103375628089503363965288518),(117,65288783467237556555505800),(122,9150620989088540336225),(126,1425454),(131,16241279006),(145,1008911879848984609),(148,716156463526002742),(154,8486470661088258187398),(158,963870386017198219),(192,7896048723000072126550),(194,48362825760364177378099336),(211,121508115734677),(213,6973661979718022447240),(226,299598114081900267279946555406),(231,62476231120297846563851675032787419202),(252,864776900026572833),(255,4381461043096104420541146531512456),(269,66498041368780108440174737),(282,91819019944070),(283,94018043199622),(284,98416089710726),(285,124804368777350),(289,14905419600110310195234),(290,92918531571846),(291,95117554827398),(292,99515601338502),(299,194621209395299),(307,7261830577983853547571568783458310),(308,10847144907794660253702),(309,10847144912192706764806),(311,1121523315976298665),(312,8892398125847945208020),(313,132506856521931),(314,1035928530884812934),(317,819750800968704134),(318,9187577560622870315190),(319,47153494035810483368894497),(320,1035927981128999046),(324,7302553858654636807934968194465862),(332,9150666051479267893455),(342,2170465435547780508135207559380998),(343,10994736881380184383498),(347,72846340961481884616433862),(349,123709555220633),(351,837765199746654346),(352,1053944579064430763),(353,1053937981860438154),(360,25942769225122153478127861994331950864809295323162),(369,9150422813659485626426),(377,8707921662516351344815),(378,1080993118353596621),(389,11806208971389213605905),(397,132506721984687),(398,132506721837201),(413,11289920815357093109778),(414,1117015867252736089),(417,7896134288640320413774),(418,75263602214811197378969750),(421,837769598330101906),(422,1089971177462849682),(423,133606300901530),(424,1089973376620322962),(429,289712426013869455805281026054),(431,6715331001493094449206),(432,931043344219167655751412547668),(437,8929233021562488823895),(440,9039769388963176186008),(441,121508719665298),(450,102266997989527),(451,75264598447103960252350638),(452,4612122915974116999197),(455,56825306493165181198278795),(471,2434136757675242939008448914014232),(474,869296444452053046),(475,1121521114201645228),(496,1058472916629209118),(499,6493961063209630810252),(501,7084252354570109820987),(507,2515266397298923014271456770277404),(511,64684505060910222651138134),(542,14794739153262386675778),(550,12027664488512367419398),(556,1085496166949920910),(559,9187564043226314096814),(562,9187577560622870315189),(579,1486246156249423882),(588,1053957775351300234),(592,284361177655804617240669902433188085618758873109618722),(595,10551785325185745502233),(596,7564079388915934544008),(604,968389382498762887),(605,113813011087375),(612,1121530463808970968),(622,1522279351851835410),(626,120960574546067),(627,123709823361177),(637,931043344219167655751412285492),(640,133605831155925),(642,9187568552323835429075),(648,9187568545176607203530),(672,123314123386405014953541657),(673,50475051315882719361368078),(686,1026944424662892697),(687,1121521666105114777),(705,123315045737123898500702274),(707,122408351372412926619615298),(708,123314123386407213708361757),(713,125359158263965),(715,1026944424931295389),(727,16242262243),(729,15705358563),(730,16242229475),(731,136355885326525),(735,61355900246275644908060686),(747,133056142303399),(748,8523413684433464967302),(756,2454431560583041301546289728946210),(758,13577348635934796931113),(759,13282160193960348811304),(760,13282196222757367775272),(761,13282196226605859799080),(771,1080992019110232232),(772,9150670556728431042760),(773,1117024664621220008),(787,2535581007851665260734022372622370),(788,1080993118353481932),(789,1639378441399517228),(793,1121528812594921645),(794,130307833176236),(795,131957301805228),(797,13097638680886774136866),(798,1042470036902331519248535846944),(802,132505983983792),(815,75264635376620353927921863),(822,1080993118353596618),(825,1292558934397468686),(826,1121523314298642585),(831,136355885498580),(832,2398346971400487747601),(833,136355885252788),(843,75264598357019869989716118),(849,9187577559522083152025),(853,1982698),(856,1751968432419323962),(860,1026931779137937547),(863,7627097172625338603273428251639856),(865,14351864145614343323654),(866,13892698251),(867,14499438098204019736582),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,3449143),(874,1400676665629884454),(875,1292559484488826894),(876,3547439),(879,3318025),(880,3350793),(881,3481873),(882,3449113),(883,3547417),(884,3186971),(885,163425615864559321056148537350),(886,34457485285851971472023562),(887,3416349),(888,3383583),(892,963869287847886934),(893,3547423),(894,14499591230488700059682),(895,14647165183078376472610),(896,14794739135668052885538),(897,3187043),(898,3186983),(899,120960171851915),(900,3186987),(903,3285347),(906,19647258394225192691089440),(908,3481903),(910,2810191),(911,3186995),(914,3350835),(915,1589801458478759958),(916,299601136580997818180438376462),(919,3547447),(920,1094493471136932041),(921,133605160050823),(922,80273610948675),(928,3547457),(929,3318099),(930,1121523865061171361),(931,3318105),(932,14942313105852063088706),(933,15052993570294320398402),(935,3187019),(938,3383631),(940,3481935),(941,3514703),(943,3187027),(945,711649014735487006),(947,13208413754460270772294),(948,61056435924611024069853206),(950,132506923385005),(952,37783248837967956473675808),(953,1089951383434608754),(956,3514721),(957,1121523315976634537),(959,1080944184179867760),(960,702641815480746012),(963,3023207),(964,2941263),(965,108208048433055081740124230),(973,1116972981198831736),(975,3088753),(976,3481969),(977,4316799350066922192914),(981,133605428011155),(982,14206428078128464511811598),(983,3579060201952221806617),(985,1896081971361808440),(986,1121514518809747640),(987,1616858794464968760),(990,31435871780660690543067206),(991,123709488177312),(992,55616380669045303061651592),(994,3416445),(995,8523368657784717525126),(996,1094500067938238664),(1000,1040449725315375251),(1016,684627416971264024),(1033,1026919683100868776),(1034,20771641895413779856041442210100871202),(1047,13892935819),(1050,123708816752797),(1051,1008911880251637793),(1067,129206509478086),(1068,129758144356491),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1076,11806208973589243494429),(1078,7600716159789227188321),(1080,14315123807345938333762),(1082,1008886590141939808),(1083,132505983885488),(1085,1040450275608092807),(1087,972895730300870791),(1089,133605428486346),(1091,8560329705972183711912),(1093,98967590600828),(1095,16926990841650492131713038),(1096,9187564042676491460815),(1098,132506722214093),(1100,1121523315305160857),(1101,1035947225669820618),(1102,1085494518957547689),(1103,129207180632271),(1104,73753441172575774621614166),(1105,8412670174545702928519),(1107,1117026308049682566),(1126,1080993118353481875),(1161,9187406391946964574286),(1178,1008905284121591904),(1201,8966198612939584725146),(1210,133605160050886),(1211,1080969473349263407),(1212,7600743148397011410975),(1213,196819561537571),(1214,3383655),(1215,2941249),(1216,2629919),(1217,1445673074652561430),(1218,7637843854910089724038),(1219,31435871654537908059422734),(1220,7416487435122425118868),(1221,8707854107422429126827),(1222,9150621011627119288416),(1223,8966090515553747280019),(1224,6420237140058287759494),(1225,113813010899089),(1226,1589867979603378208),(1227,2941215),(1228,19647110820264355939139598),(1229,3449209),(1230,299615645461891771489036132384),(1231,1445722008624889912),(1232,118761685901447),(1233,1094503917638443206),(1234,1026940026482163865),(1235,3383599),(1236,1697874653785276430),(1237,36574286124867380446691360),(1238,129206508986507),(1239,2892063),(1240,36574286156372784414244886),(1241,58337349238422802915295372),(1242,36573843430029008950460454),(1243,36574286196931022469922886),(1244,1080950781651984414),(1245,16309330098),(1246,10552235715936553009183),(1247,3481959),(1248,129207381934287),(1249,15772278855),(1250,127008023109834),(1251,614091710584585833374241325254),(1252,14508844018487257410519054),(1253,13892804747),(1254,14765645963),(1255,129206509478030),(1256,11142297321521979711530),(1257,86747142609090019552657437),(1258,11806425149669892284448),(1259,188030850195478),(1260,13892698183),(1261,1089995918286594247),(1262,12483739702),(1263,13892116495),(1264,8412683683694915035271),(1265,1581110),(1266,1094477525801844870),(1267,11437526296992653131814),(1268,1117027413534564537),(1269,10551974489564368805902),(1270,102266997989522),(1271,123709823656089),(1272,1121523864993988761),(1273,19647258394216945615552526),(1274,123708548317337),(1275,136904298463385),(1276,116009685147786),(1277,963850593868234838),(1278,2892097),(1279,7637726759670443630735),(1280,86322065752122),(1281,80273610948732),(1282,34154552733070276633559054),(1283,132506856513737),(1284,3383607),(1285,36574286084320138514333728),(1286,2629943),(1287,19647073926779507122053142),(1288,2810167),(1289,195611453197918226425913270294),(1290,3449175),(1291,2810143),(1292,26599578080260235488083990),(1293,3383639),(1294,2547999),(1295,1292563332980850710),(1296,9150548936445525671993),(1297,9150593984536427307062),(1298,1589819052812550214),(1299,3514655),(1300,9150593972441799458873),(1301,29319845722916825407553568),(1302,118761685434515),(1303,73450914556265487358607560),(1304,1094504467595583658),(1305,19647258394225192422604814),(1306,8486466157489234174016),(1307,1121524408642306150),(1308,127008023109774),(1309,2744607),(1310,9187528005075795230806),(1311,282270278373146871828672757766),(1312,26599578080260235488075790),(1313,132506923630797),(1314,972895730904776839),(1315,120960373612683),(1316,7121262966551994310710),(1317,85766269542459),(1318,127008023109837),(1319,1053928081825734717),(1320,13208413754460270542886),(1321,7563885732483294199948),(1322,12886425664),(1323,14508844000472858901004302),(1324,16174620839),(1325,8486340030308973068315),(1326,1121528812594897041),(1327,2150183023526277184971203076702218),(1328,927841586380546102),(1329,129206173802669),(1330,127007485706375),(1331,931027632500050764523907579929),(1332,11806208971939372072977),(1333,13557252179),(1334,10335445067),(1335,1116998273120780461),(1336,7084382987553988771984),(1337,68916704763853643288092822),(1338,1026938926702100680),(1339,968387732895285383),(1340,7969898772231695442056),(1341,130307833036972),(1342,113809588076679),(1343,16624574905800796888285198),(1344,1013428126947156118),(1345,2028404384168011861222355525255174),(1346,1693488165703065656),(1347,13872496542762679066649),(1348,9150639008432972570679),(1349,19647258394225192691040270),(1350,1008893738108371040),(1351,1008927826727501980),(1352,1116976274834137143),(1353,63475173277808086433841299),(1354,120960373448863),(1355,136904298913997),(1356,13872496542762075086873),(1357,8670987639222433071242),(1358,13208332681418425950255),(1359,129207784136843),(1360,129206509420686),(1361,15772278926),(1362,129207784038539),(1363,96718529974000387191210001),(1364,131956429406352),(1365,7084261359569871495198),(1366,118211057508499),(1367,118211393175753),(1368,1445686270402904086),(1369,19647258430258388293386262),(1370,120960708993171),(1371,40213061845536907603366091283001049202),(1372,127007486189710),(1373,6457121613859492298888),(1374,132506990731465),(1375,16175136817),(1376,118211393167499),(1377,1693488158186602552),(1378,716157562165182588),(1379,1080987068085690422),(1380,129206710821018),(1381,1080959577744744497),(1382,8486213926217247629345),(1383,123709554942095),(1384,1116998270905163831),(1385,972895730905194646),(1386,1013428127551529110),(1387,1085496717980852429),(1388,9187577560622870356153),(1389,133605092835482),(1390,3449191),(1391,129207717437594),(1392,1026944424931434711),(1393,129207717478605),(1394,1026942225639637192),(1395,15101264085),(1396,1080969473349509184),(1397,118211594494102),(1398,1080963972637253686),(1399,1026944424662982860),(1400,968389382498336903),(1401,123709823377565),(1402,972895730636382358),(1403,8523422700980447428758),(1404,1121521666642092236),(1405,5050921703014810272329389951074478),(1406,14094540954),(1407,1121529364297220297),(1408,125359426871496),(1409,13872496542762007986201),(1410,113813212414094),(1411,31435871654542306642878486),(1412,15100805277),(1413,151046518514938761147261861910),(1414,2028404386284037923462673126735878),(1415,126458200187085),(1416,58337054090517623562469515),(1417,1042418959786412277015595376678),(1418,9150598488137598763160),(1419,136905573728361),(1420,53199119357155448965939336),(1421,8486186851289478258712),(1422,133605160050838),(1423,133605831188693),(1424,133605831123098),(1425,15772278982),(1426,12986944727638752886809),(1427,136905573990569),(1428,1400655221998616608),(1429,6715263390866586460175),(1430,133605831123122),(1431,26599578134303431016529942),(1432,1058472370632253645),(1433,10551929440923711389721),(1434,927843788423290895),(1435,123709823656081),(1436,1099011915513651410),(1437,1053963273178300620),(1438,16926990841650492131688462),(1439,11806479192865420607517),(1440,1035941176475836487),(1441,7342524800849396482188),(1442,136905372786864),(1443,1085496168627863773),(1444,10551803339584254976022),(1445,23879015370781403396653070),(1446,711654513233231905),(1447,1040449725517127830),(1448,4612122915974116933661),(1449,819734303528837174),(1450,75264524628593670587252920),(1451,1292563883072307222),(1452,16926990841650492131721238),(1453,26599578134303431016497166),(1454,1116992773347090489),(1455,26599578080272879938953242),(1456,927841586380193809),(1457,5903665248452677296264),(1458,55616491349509745386070151),(1459,8892294512816187121750),(1460,129206173646947),(1461,136905372827879),(1462,1040450275608510671),(1463,1026944420837302425),(1464,13892722827),(1465,1094503917571096746),(1466,3514711),(1467,65288783476248604570755208),(1468,123709554892945),(1469,1040450275608019079),(1470,11437373169657520209951),(1471,1121521666105204940),(1472,96718234826095207838384153),(1473,71032730754029767500349595),(1474,118761685926023),(1475,13893189767),(1476,1080977172481187894),(1477,8855495625551522644155),(1478,15101264077),(1479,132506856521932),(1480,8560329705974331457736),(1481,15101296673),(1482,1040450275608289415),(1483,8486475169637500305608),(1484,1008892086759727135),(1485,1058472370632253640),(1486,1121529913046130869),(1487,1589788262728417294),(1488,136904298954967),(1489,15906521293),(1490,10551929453568162258970),(1491,8560329705974532849870),(1492,1040455772629491847),(1493,1121529911972389045),(1494,1445681871819456526),(1495,123615100291544634567647238),(1496,1117026313418997970),(1497,129207381934285),(1498,11806479223652350337056),(1499,11437508310082001494038),(1500,123617277192009961460531234),(1501,117269494144196338226946082),(1502,1121530461929537689),(1503,9187568547375831818456),(1504,115462278439051),(1505,13893157003),(1506,1026944424595751069),(1507,1117027413534564532),(1508,123709823361169),(1509,123708816728209),(1510,1053937981860438159),(1511,136355885252797),(1512,122105197422654854925770786),(1513,819754099772031030),(1514,132506721984673),(1515,720655664502865969),(1516,75264561580636860640370904),(1517,8966198612941531087050),(1518,118211593429015),(1519,118761685827607),(1520,2434166482744992868098160277864488),(1521,36573216146123571549315086),(1522,2271889873848535090615370251567138),(1523,1058466872604188829),(1524,1089992070465749194),(1525,1121523865061171353),(1526,1090000317876617386),(1527,7626953570371634206016490371997718),(1528,86749319432977109074837529),(1529,118211594018951),(1530,931039717331005828323848421448),(1531,1085494518957547718),(1532,8966203116541158547657),(1533,132506990485703),(1534,2908499),(1535,1040450275608436886),(1536,132506721984657),(1537,74962366992199753001500882),(1538,1094504467595583690),(1539,11806479192865622130720),(1540,130305953980587),(1541,129207381516427),(1542,129207381500043),(1543,1094503917571219669),(1544,7600878300365559554063),(1545,1090000317541171405),(1546,11806479192865622065184),(1547,990891984317841462),(1548,927828392241012766),(1549,132506923581645),(1550,8412584596254762442891),(1551,297137347494716231541116469282),(1552,100067302621214),(1553,14765605011),(1554,7637771786870221488182),(1555,1094492920508293259),(1556,1026944420635943057),(1557,129207381745803),(1558,7121294492848293650486),(1559,1121528813937426601),(1560,129207784669323),(1561,127008761258150),(1562,123709823656093),(1563,1053953924913266859),(1564,1067481768171782315),(1565,132504104345705),(1566,1026931779137937562),(1567,1121528812863414441),(1568,7084346957107501006992),(1569,1058470171139063982),(1570,129207784562827),(1571,127007486197961),(1572,133605092581515),(1573,133605830877331),(1574,75263159357832243644145800),(1575,7637771781922016583734),(1576,129208120172751),(1577,10551929453568162258958),(1578,1121529911972421813),(1579,1117015867454570701),(1580,67707852753721205614714937),(1581,927847083938684992),(1582,134156727894231),(1583,601709892008019875145216278732),(1584,1026942225639629000),(1585,73450582312183234219262006),(1586,129206508961931),(1587,1121529913046163637),(1588,1089988771460898955),(1589,1121529913046376658),(1590,932325396946477086),(1591,9187564043225576104141),(1592,133604220297363),(1593,8523422699330979070151),(1594,67706930240854047609593887),(1595,9187564044875716001996),(1596,75264598474127207284015278),(1597,1008893188419747873),(1598,13893214406),(1599,1053963273178300555),(1600,98416425255046),(1601,8966135548799832473746),(1602,8486470663288824971398),(1603,129206509101195),(1604,1896081971361939512),(1605,6494015114102747308174),(1606,133605831139506),(1607,133605831139509),(1608,71946493676246668789299004826024402958),(1609,8966135551548611543186),(1610,160950038533970314825782403086),(1611,1026938926634582166),(1612,13577312604388730609711),(1613,73450766964290252902662348),(1614,129207784562858),(1615,8855274904080005603375),(1616,11031603344631304355874),(1617,1008911880251736097),(1618,1445686270402904102),(1619,1058470171004715162),(1620,131957301805245),(1621,127008760782983),(1622,8670987639222433144970),(1623,16242098262),(1624,56825306493165181198278796),(1625,1089992620221554834),(1626,8486511180284925698087),(1627,123709823377553),(1628,1121528813870399654),(1629,123709554942109),(1630,1049465171377447046),(1631,1035947225669755014),(1632,1026944423790117017),(1633,136905372827849),(1634,129207784546474),(1635,16107651184),(1636,13825065019),(1637,927843787484307514),(1638,12885426235),(1639,102266662387880),(1640,1008919579114479680),(1641,927828394320977935),(1642,1008911877231206464),(1643,1008919575893254240),(1644,69521499588903459315114023),(1645,12617969311018801094687),(1646,7563957791726800871560),(1647,1080987069697228864),(1648,1117026313418735794),(1649,837756402579759239),(1650,1080987069696950302),(1651,1080987069697146934),(1652,1080990361252012111),(1653,5801279234161443803717103689916438),(1654,12987070831177165439005),(1655,160949132097932079029763121166),(1656,1085496717980573866),(1657,1080977170870575134),(1658,1932097572630626336),(1659,1080993118353440922),(1660,113259362353249),(1661,26296202859679909463449614),(1662,7600923336362504347663),(1663,255032272593907155633241767950),(1664,108202698242195238399959087),(1665,113262181089377),(1666,810742502202261534),(1667,7121168378860896116766),(1668,864790096045736000),(1669,8523413693231168536710),(1670,1094503917571063974),(1671,1917111),(1672,1094503917638443174),(1673,1860043827621675046),(1674,8265069192108837552161),(1675,1026944424528674976),(1676,73450730012249808406995078),(1677,1080977173152276544),(1678,65289927304997658451706002),(1679,7600878270131204579382),(1680,6494015110253986848910),(1681,1035941172315086919),(1682,15101263905),(1683,113810930253963),(1684,1013431425616298014),(1685,133605830893749),(1686,13577348635934797389872),(1687,75264524660099073212293150),(1688,65289410570967669760229521),(1689,65289410719586457463455889),(1690,123709555220625),(1691,7084252339176946802713),(1692,1121528814205984944),(1693,7490215850328657715346),(1694,711647912471945246),(1695,132506721837225),(1696,120960373448861),(1697,9150666051479267508390),(1698,12483543070),(1699,1094503917571219657),(1700,837770147548979338),(1701,1035951073422876774),(1702,1117019159747502185),(1703,8707921672960638042284),(1704,1080993118353195178),(1705,1053967120931905690),(1706,15772278919),(1707,1085496167889240236),(1708,8412728729038313152669),(1709,124806650757288),(1710,1026919682631073959),(1711,123615100178952994481725446),(1712,120959836577949),(1713,129206710657163),(1714,8412710711340798935190),(1715,132506721984681),(1716,8486430102296889712670),(1717,11437499272096421175318),(1718,132506721984685),(1719,19647258430254539801411598),(1720,1053944579467083944),(1721,1026919682631098536),(1722,8486430115490425069607),(1723,71032804631086303169601739),(1724,75264524642109965081100456),(1725,1974501),(1726,8929151952371149299727),(1727,963853886832238615),(1728,1035926881885814886),(1729,7896044219949998620695),(1730,963870386016215063),(1731,1008893188151312417),(1732,38219077798237607464932362195090923552),(1733,9150620988537844391975),(1734,1094500068206264470),(1735,133606300901577),(1736,12322780866295170981919),(1737,100949106358957323512569887),(1738,11437373169657520111647),(1739,3367548648892260790728930442054176270729756678),(1740,11806425149670160719904),(1741,11806208974138932191257),(1742,968367938397724810),(1743,8265069139324829949967),(1744,23878056036510077672480790),(1745,2398328957001978265617),(1746,16711983320),(1747,279794095952431733781381193750),(1748,65289927304997659861041304),(1749,123708548309145),(1750,10551749296938616569873),(1751,7895918111459421577231),(1752,8486367051903113371681),(1753,15772278799),(1754,8523422707027896008870),(1755,13208337187768711438383),(1756,133605428256915),(1757,127007485730951),(1758,129207381909651),(1759,8523413693231168536719),(1760,136351925076083),(1761,117570471193471488694116358),(1762,1121530463808970936),(1763,1121530462734844057),(1764,8302025742745332269084),(1765,6862958997828122402962),(1766,1085496716705767594),(1767,13872514559910437388341),(1768,132506923409578),(1769,963817603619627039),(1770,136904298405921),(1771,132506721837223),(1772,15101075613),(1773,1058463569706401870),(1774,1008923971859169297),(1775,132506654941360),(1776,117570471175457090184601610),(1777,529893348768813499840763961478),(1778,1026944424864219289),(1779,15237276345301798739990),(1780,1013430876934217881),(1781,1022632166377712273343293677590),(1782,136905372541104),(1783,59822521789457141373682874577469112358),(1784,14362820694),(1785,1121521666641985696),(1786,1121521666641625245),(1787,71032287748381440943054863),(1788,122406174417886809864421391),(1789,963870386419859479),(1790,14508844018487257410486286),(1791,73450914551752541345202310),(1792,129206173704365),(1793,113813010768017),(1794,1121530463271854264),(1795,1612380482799722566),(1796,15100780689),(1797,1121521666641600657),(1798,123709823328401),(1799,708159737625585710627062800398),(1800,58034269170230913495998497),(1801,26296202859679909463449626),(1802,1058458625931321514),(1803,67132504405819075231679726134323593248),(1804,927827290380312637),(1805,108202661326189092844003375),(1806,136905372278929),(1807,9187527955597100851279),(1808,1602473784304346536324238242103311),(1809,9187573052623585460403),(1810,1058458625931436205),(1811,9187527987483609186358),(1812,1049431081818857606),(1813,1089950282312065103),(1814,1089984369185931361),(1815,128657893859424),(1816,12214689846),(1817,132506721788049),(1818,8412670170694258139277),(1819,113258020085857),(1820,7416311777693990502540),(1821,1058472920522350799),(1822,1085496717980688557),(1823,10551893420373096783894),(1824,86441406191725022686732313),(1825,75263602025642968384438417),(1826,8892357563211104788625),(1827,23878683284360327426474001),(1828,136905372827817),(1829,7600923328665922953231),(1830,1080949679992610877),(1831,133055269281878),(1832,616564265231515253681335664784),(1833,136904768684089),(1834,10588994084000590200861),(1835,4316911943906366947368),(1836,1121528813870317752),(1837,11843201539279130247199),(1838,5050884557557309448314703223832712),(1839,240186664156269352916145717279),(1840,37783396393906147640672288),(1841,8596943934656338837640),(1842,6383294111765278867592),(1843,7637672708777528352904),(1844,53198971783200660266270860),(1845,96722920708922994317451296),(1846,55919313131750608111542412),(1847,8928926761944420720733),(1848,66498483964537087903039633),(1849,55617266144289887205113992),(1850,133605830647955),(1851,181426532737034),(1852,8892389092256384262289),(1853,55616823422429918951276689),(1854,65289853522512868277403784),(1855,1080966171660509242),(1856,1121529912375025817),(1857,16108044400),(1858,113643491624268673533354039),(1859,107295856132375647535620130),(1860,9150512902143969075257),(1861,1080977172749623354),(1862,1089984367172657249),(1863,65288783422209257534333078),(1864,1121529913448792245),(1865,13892968587),(1866,105565599539264),(1867,1026919682966642856),(1868,1049464069583937707),(1869,6862891410292029530143),(1870,133056612188246),(1871,72846488553454368816849040),(1872,136355146842232),(1873,702645114417717281),(1874,7600896314764337471503),(1875,15704998013),(1876,1523819),(1877,1008893188419584033),(1878,128655344189494),(1879,15704768542),(1880,10551974491763392094230),(1881,1982523),(1882,1982650),(1883,79173159624783),(1884,129206509232267),(1885,1090003616747274445),(1886,8855301930078433828897),(1887,864774697848676383),(1888,711652310518341665),(1889,711654513232846881),(1890,9150422813660022513722),(1891,8855473044873370263623),(1892,13556752467),(1893,1094503917571096749),(1894,6862837345655286128655),(1895,1116976278793887833),(1896,1094503367077175502),(1897,9150449851754151936057),(1898,1080993112984207494),(1899,8634085138372831223839),(1900,869295894763380881),(1901,73147133381172415805235314),(1902,8670987641971212140682),(1903,255042247670909137507758366745),(1904,1917114),(1905,14362599510),(1906,1117026313419038930),(1907,75264524430413293931511944),(1908,113812742217867),(1909,7121285486749087408273),(1910,1040450275608486038),(1911,1058470170803527819),(1912,129206509117599),(1913,564558995374124356240726499467),(1914,1035941171577012321),(1915,8670987639219748421766),(1916,98967590600819),(1917,14362239062),(1918,7896044216647773003834),(1919,1094492917622554763),(1920,1067478468093370536),(1921,1090000315728412750),(1922,8855495615106027503754),(1923,129206508961863),(1924,102264782872600),(1925,75264524642109967430238414),(1926,9150548933144977547322),(1927,9150593984536695742522),(1928,711654511353274393),(1929,8855148809893817745441),(1930,1026944424930967705),(1931,1026944420837269649),(1932,7121271974300937879709),(1933,8265105217604838694970),(1934,8929215034653381017714),(1935,1008923972597653593),(1936,16107069552),(1937,16643981427),(1938,8264843959342521901081),(1939,118761684787223),(1940,601709891971126391395910795464),(1941,770200758566076550),(1942,7121289990348245041297),(1943,1121528814071611596),(1944,6494033124652764766344),(1945,864778000075071521),(1946,1013430876934234265),(1947,534854175943384603354314457224),(1948,1982647),(1949,7084387477404552478753),(1950,38219483530618670629929661365341126678),(1951,118761685377159),(1952,702640711069343775),(1953,8634085138376321482785),(1954,131949717626959),(1955,864778000343957537),(1956,123709487841433),(1957,7121204408760111603852),(1958,1008908578696323130),(1959,19647258425742143007178777),(1960,9187573055923462799541),(1961,75264524660099074420359198),(1962,1581102),(1963,1085496717645291693),(1964,11437526317883373985814),(1965,123153624735823),(1966,123709554925713),(1967,8412683683695116361863),(1968,16926990787607296603275286),(1969,11806425149670160793647),(1970,96723215973969593341706272),(1971,864776898683871263),(1972,8855256894083166642233),(1973,8486322008206566809616),(1974,842270997188419627),(1975,8412728729038178484381),(1976,1121521666641600665),(1977,8670879544034477555811),(1978,12550373406),(1979,842241305341190159),(1980,91281500151110780208930858),(1981,8855473083357954695207),(1982,411078713539822391126603401842367956041762),(1983,465521373494125413362618785932),(1984,123709554942097),(1985,279798327561762279809043578897),(1986,102816551452718),(1987,195611453197918226425913270297),(1988,711654512695713825),(1989,9150593953745940783137),(1990,8264961087019841667105),(1991,255039526444008785631066185753),(1992,10588940040805330313248),(1993,1499182),(1994,1950076232918056982),(1995,8929057396574412693618),(1996,133053859905566),(1997,31131869222130632009891854),(1998,1013398437515722768),(1999,1292580927314640918),(2000,1044953874295808135),(2001,8892357585753307938992),(2002,75264524637607467851309256),(2003,255039526407083772286255489046),(2004,38219645765129442846264554911344803854),(2005,10551893412126692392977),(2006,10551749296938616537105),(2007,1089994262777307215),(2008,1302574),(2009,1445673074652561422),(2010,132506252083360),(2011,1121515067961442441),(2012,133053457252406),(2013,10551803340134145040398),(2014,14508844018487257410486289),(2015,8377647825138995449960361045000223),(2016,136905372786861),(2017,1089933788496535585),(2018,720663362091008142),(2019,1089958528649273377),(2020,329425402050441039731567489663054241693810),(2021,73147133363158017295720562),(2022,8929115922474619248737),(2023,181103530264957258763330995813722034393957015548215324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c47e5c3c11f95 0x2adc06480751f9e 0x1dcc013812d0042 0x202c47980ed030e) (w 0x4a010c82d0fce 0x3f2c21884031a42 0x11dc7e64ab780ea 0x2ddc10d8509088e)) (q (w 0x25a400980ff0806 0x2adc1958325018a 0x253c03a80771f96 0xc94734421b905a) (w 0x6cc20284030026 0x86e416821b1f92 0x3bac55bceb311b5 0x3fc4d94d219f96))) (q (q (w 0x348405e83250026 0x10147bf8ed89367 0x8410d89b300ea 0x78c40587e7105a) (w 0x3f1c42881e903da 0x867e188f303b6 0x3b6410dce6d0365 0x26ce18f8075080a)) (q (w 0x26cc07f8f4b0025 0x6cc01f8eda9a43 0x26cc7e58d2102c2 0x6b479680129a43) (w 0x4a734cfcb01fe 0x58401f80c51e32 0x26cc7e58d211cd2 0x7b40f187e7105a)))) (q (q (q (w 0x23cc0ed840f10a2 0x5824d9c0211f86 0x6a40d18431018a 0x318425e8e8c8353) (w 0x1042c94d218182 0x39b44a781bb01a2 0xc7c03a84051db2 0x69473d80129cd3)) (q (w 0x3482736cfcb0806 0x5840b281bb0082 0xc944b4801301fe 0x6a473684310656) (w 0x1f9c4168e691f96 0x76c4a781ed03c6 0x26cc0108fc311e6 0x867e188f31f32))) (q (q (w 0x8440581e91f31 0x24f2010cfc311e6 0x6a60ed80210b52 0x1d224d9c1db1611) (w 0x102475a4d21898a 0x7ac6d588509cd3 0x253c0fb882d0b2e 0x39a44798021127a)) (q (w 0x7840834e6d8fce 0x24f44a78c29105a 0x39b473488f30042 0x39ee60986aa9cdb) (w 0x56e0da815b01a1 0x39b40d44edb80ee 0x7cc2c8882c8353 0x39a447981a91016))))) (q (q (q (q (w 0x6d20d4c021127a 0x16a2734c06f02fa 0x76c010893d0352 0x6a637d81ca8043) (w 0x21c2736c3f51b31 0x15142d046b18d62 0x1bd43698d949e33 0x3d2e23b8b229e5b)) (q (w 0x2ee27bfc52d0b41 0x3e662148425050a 0x3427e1c18f0af9 0x1c7425a42df85be) (w 0x3f2607a88f49f8f 0x146a7e5cf9f0399 0xb6c16f4fcd9422 0xb0c5e68d2685bf))) (q (q (w 0xf141df8d72979b 0x111c5b58b309a4f 0x2d747694d739986 0x39060f38e409da7) (w 0x1a627e7c41301f9 0x17d45c84fd18bc6 0x5a40168de29723 0xfc4f882a502d6)) (q (w 0x180461f8329078a 0x42c0f38a0e987f 0x2146f081c69bc7 0x79c7a74fd383c2) (w 0x3a2674488e29e9f 0x3f5629e810d0a31 0x207a7ebc1e71665 0x23c0e64fd983c2)))) (q (q (q (w 0x210c6d781c89fb7 0x3f7e20488e49fbb 0x374c6f884151085 0x3f862048df09ba7) (w 0x39c26e9cdd311ca 0xa6c0674e718b32 0x3f960c48df09fc7 0x3427f3c6491255)) (q (w 0x3fa6265892b16ce 0x10041ff4feb921a 0x10064928c2887ff 0x1b2438f86a50675) (w 0x10941ab82cf07ee 0x4fc37880d30e6e 0x9c0e58b3d1332 0x5ac0b18393020a))) (q (q (w 0x22cc6e9886f1246 0x239414181970796 0x1f44218df10812 0x3fbe14d80d09fdb) (w 0x4fc122816900de 0x85401f8fed01f6 0x38d62418e349fe3 0x5a414d82a101a2)) (q (w 0x4047f880270056 0xfc10a89251fda 0x13fc7df874a9fdb 0x288421486910e6e) (w 0x2d9c76d855f125e 0x132c26185811256 0x1df43dd85a1098e 0x23ec43789231922)))))) (q (q (q (q (q (w 0x248410a8dd3124a 0x1024472824d0802 0x3b6e2968fe51be2 0x11f40b081010ad1) (w 0x85432485698542 0xf147734ff1807e 0xbe4183892b1fe2 0xa444b890d1db6)) (q (w 0x100404c809b004e 0x37c420488e5007e 0x4144d44ee780fa 0x19242f185690d26) (w 0x33742af892f1442 0x100410a8dd3124a 0x1f46f88409007e 0x15a64218fed0a5a))) (q (q (w 0x18f637a86f10c79 0x225c18387711261 0x1dc66e986910826 0x16841f28581036d) (w 0x1ee43a08779084a 0x24bc51087710f76 0x1dc122855f01f6 0x8546e9892500b2)) (q (w 0x102447284011242 0x3b9c2968fe51be2 0x15a449588431fda 0x15a601f821501a2) (w 0x160412280fb0369 0x1df448685a11cce 0x2f444b8c911db6 0x3b9c2b482f9062e)))) (q (q (q (w 0x248c03e8fed0a5a 0x8546e988fb10de 0x239401f84011242 0x210c7f28df10812) (w 0x1a4435a89308ad3 0x2884214873b1336 0x32403b855f125e 0x8546e989250b42)) (q (w 0x239401f84011242 0xbe42b48df10812 0x275472e8a208ee3 0x24943b8877d0e82) (w 0x239401f82151ba6 0x225c2b48df10812 0x38d40644317862e 0x40407d813f005e))) (q (q (w 0xa7c18b816b02d2 0xfc10a89250536 0xfc10a80cf0ad2 0x2d9c06743178ad2) (w 0x93410a83171256 0x5aa18bc569007e 0x15a401f82151fc6 0x120a3b8c3170a5a)) (q (w 0x5a41228447005e 0xa6c14f806f00ee 0x40407d80cf0192 0x15a418b852d0ee2) (w 0x3b8c01f8215124a 0x15a62098df0862f 0x1ac2528e39088d 0x40407d89fb0566))))) (q (q (q (q (w 0x249403a81b30372 0x3f946f8831707fe 0x26540674771842a 0x1ee62c0852d0b42) (w 0x22c37886eb038d 0x10a44cc8737010a 0x1ee40b1810517ae 0x23ec4378c4d1442)) (q (w 0x24840cb83cb1ba6 0x12b444b8ee31086 0x102447280d3036e 0x3fc0d9806f13f6) (w 0x8542008fe50df2 0x1dc46f8831707fe 0x54c07c49958ad2 0x111c286850306ee))) (q (q (w 0x27ec19f89950082 0x6dc0d984ad00de 0x24943b886f901fe 0x3f946f8831707fe) (w 0x23c4cc40f9842a 0x33c25f82f9121a 0x374c1c983bb11ca 0x41444b8ee31086)) (q (w 0xe403a86f9005e 0x15a47f281b301f2 0x37c418b83ff042a 0x239451087b8867f) (w 0x313419f8b770812 0x6cc25680750df2 0xffc4908dd3036e 0x10047f28df1062e)))) (q (q (q (w 0xcfe07c8039042a 0x1dc607f8e650df1 0xe410a8317067e 0x8543b8433f81f2) (w 0xeec3dc88e48ee3 0x58c03a83930df2 0x1dc40db81b302c2 0x374c07c8039067e)) (q (w 0x37c418b83ff1242 0x3e610a84011fca 0x1b2438f8efb0675 0xdf41bf82cf050a) (w 0x23945108429084a 0x1be42048353189a 0x6cc25680750176 0x3ec3698737036e))) (q (q (w 0x4fc37a86f101a6 0x41401381cb0302 0x22cc6e9886f1246 0x3b8c42182150796) (w 0x1f46f8831707fe 0x1adc1fb418181f2 0x109434982cf051e 0x1ddc3a0899b0852)) (q (w 0x23942d089ab0efa 0xeec2968393125e 0x58c0b08353189a 0x12b403a80bb0df2) (w 0x248c0db81b30b02 0x65c1e58dd310de 0xffc2008921042a 0x60407c8df1062e))))))) (q (q (q (q (q (q (w 0xe404d8fea8303 0x3040208fa2867f 0x24342658fe91256 0x6e419f89fb012a) (w 0x3ec07f86f900ea 0x3e47f281810202 0x1004490831707fe 0x3e66f88925042a)) (q (w 0x1bc439b8e1713e5 0x3e43ff41818396 0xcfe07c8820862f 0xe7435085650ffd) (w 0xef474844018726 0xfe41fd86f8877b 0x1a641b886a087f3 0xfee353893086e3))) (q (q (w 0xc1c4ea808f1759 0x1ee61838de28ee3 0x1441bd82410675 0x275439b89a71412) (w 0x134c2264241860e 0x134e308844d8ba6 0x904248864b17d9 0x1c8c3a684d31252)) (q (w 0x44c6fc86c70e26 0x25f4174837f054e 0x275439b89a71412 0x17246e988fb10de) (w 0x2434045808504c2 0x3a72120c307011e 0x1132269c64b1546 0x1cdc155897d04ae)))) (q (q (q (w 0x1d341f88d990e2a 0x37e436387830486 0xc1c0458085011e 0x184655185b2889b) (w 0x1bc439b8e6d1261 0x11340b78113038e 0x9041cd839509a6 0x1ee43ff80f91042)) (q (w 0x23ec437892311ca 0x22cc13083cb1ba6 0x23c4868daf00fa 0x37c444b8ee31086) (w 0x36ba089cdf10812 0x28844ce4241882a 0x16ac2968565125e 0x210c3dc87ff0446))) (q (q (w 0x10244728241082a 0x374c6f881131242 0x44e44b88b304c2 0x3ea40e481711bc1) (w 0x374c47d886f1086 0xfc436484151166 0x1ffc51380f91042 0xe741cd83950e36)) (q (w 0xc1c50282ed1466 0x21bc4918df111ca 0x22cc13085c91ba6 0x44c6f88409112e) (w 0x90c1ca8a04889b 0x2394519830b07e2 0x1cdc6e9886f1246 0x102418482ed134e))))) (q (q (q (q (w 0x21bc6f881710d9a 0x289c7ee80db11f6 0x46413082ed0e36 0x1f7418481131f52) (w 0x374c2e48897089a 0x2482185c8431166 0x281451084d51ee2 0xc2c410840911ca)) (q (w 0x374c6f88fa91bf6 0x1f7418485c9124a 0x225c4598261089a 0x44e6f884150226) (w 0xc2e410839d062d 0x1f40478ddb1251 0x37ec1ce89990d4e 0x210c4598dd30ffe))) (q (q (w 0x3f8447283071dc6 0x273c3144317912e 0x113603e808f121a 0xa9c5908ca71b69) (w 0xbb4175816d04b2 0x24a42d8844d0392 0x1cdc35386f1134e 0xc5c07c88211cda)) (q (w 0x18e44928dd31c9e 0x3b8c4218113124e 0x225c7f088e5060e 0x12fc2448c72862f) (w 0xe744cc444d897a 0x22cc6e987ff1bf6 0xc5c49844d39086 0x3de07b834c862f)))) (q (q (q (w 0x208461983f50a85 0x24a458085910b62 0x248465789310d4e 0x44c493892509aa) (w 0x3b8c18b8daf0fba 0x225c6e988e5060e 0x5b4590434d9fc2 0x30cc6628fdd088e)) (q (w 0x1cdc12c82a70de2 0xfd47368a331516 0x36bc18389251ba6 0x1a9c4948dc90b62) (w 0x134c08989271262 0xc1c77183171b5e 0xd347f0889711ca 0x3a746098de48227))) (q (q (w 0x36bc26989250226 0x23941838ee3062e 0x37741a68fe1112e 0x2de2089c3170fba) (w 0x205434743178ac6 0x28244df87b10b9e 0xd5c365434d8e56 0x37c4209811289a7)) (q (w 0x150e1478be48227 0x2394510899f167d 0x2dba389c6851ba6 0xfd4185474d8432) (w 0x22cc6e984270852 0x20562c98be68617 0x196e32d83dd0af5 0x26561f18c370af9)))))) (q (q (q (q (q (w 0x16b460d87c90cc9 0xdec2e789290662 0x1cdc504897d0d4e 0x2884493842504c2) (w 0x374c30085f90c06 0x24c465789251166 0x23942f181131256 0x95c3878720933f)) (q (w 0xdfc2e780dd0676 0x2284387c26106f6 0x282432586a71252 0x306c3e448a192fa) (w 0x1f262fb85b11672 0x16b437c82d519e1 0x98438785cf06a6 0x192c49287c9124e))) (q (q (w 0x24a44be8a090bc6 0x374c59f87370d4e 0x208447289310796 0x374449442d587fe) (w 0x1ffc2af86a707b2 0xe4c510839d0d3a 0x22cc472899f05aa 0x24ac4988caf124a)) (q (w 0xb561f28df10226 0x2b74347866f0e1d 0xb523e4c99b0da6 0x248216acdf10812) (w 0x1ffc296856519da 0x374c510839d0d3a 0x267e47289311166 0xb566f882d51f9d)))) (q (q (q (w 0xfe41ff87131041 0x249c51e85f9125e 0x24c4089892b1be2 0xfe616a86690bc6) (w 0x288421287c90e75 0xf2c4598dd311ca 0x37c44988caf0c96 0x178c7f083ff925e)) (q (w 0x18ca1fcc3f907ca 0x180433b86f905b6 0x32bc089892b07f2 0x225c35382d506ea) (w 0xb566f889310826 0x2cfc33788a10e6d 0xf2c4598dd30e26 0x178c6f88931195e))) (q (q (w 0x266c6e7437591ca 0x2a9c39b873b1142 0xdd441080f90fba 0x32bc1e588b31ba6) (w 0x23942f18df11262 0x3e455387dc86eb 0x1c4c3dd88210e82 0x24c44598dd30d1e)) (q (w 0x33c207cc8e50bc6 0x1f2449489270b62 0xfe6325873b0d4e 0x2a9c59f833f0fb9) (w 0xf6c1a086f907f2 0x374c07c866906ea 0x24c465783cb1166 0x23942f181131256))))) (q (q (q (q (w 0x3e66f88413112e 0xdf402780e102f1 0x1bec39781c70396 0x1ba435b868f0f76) (w 0x2ed47b28b3f1776 0x19bc51f4179884a 0xdfc347804f0036 0x266c0e381cb06fa)) (q (w 0x1cdc39d86f11412 0x225c07c8dfb02f2 0x248c20a84131086 0x22cc6e988fb10de) (w 0x24c4657864b0796 0x239449785e31be2 0x1c3a07ccfe11442 0xfbc35b834d0f6e))) (q (q (w 0x225c13083ff07e6 0x239451086a70826 0xa0c2fc89270812 0x21bc491892f01f2) (w 0x32bc32583cb1166 0x37c4089892b1262 0x2eec21440f98bc6 0xcec3c7871f0e82)) (q (w 0xdfc1bd80dd0e1e 0x16b4689417984c2 0x109415a8cf10e6e 0x374c1a983ef0df2) (w 0x10a47438256856b 0x28244df87370b9e 0x248c15a81790e56 0x9841e58dd310de)))) (q (q (q (w 0x12346b041798c1a 0x157c4108877056b 0x37c4492869d133e 0x1e343bc81131256) (w 0x98413e85ad0b9e 0xe4c1ce87ff083e 0x3e43008a3d02f2 0x32bc32589310bc6)) (q (w 0x37c445981131256 0x19dc31986f8867f 0xcfc7ef434d8cf2 0x18046f88caf069a) (w 0xcfe08980f91256 0xcfc1a6c6a71251 0xcfe6f88fcf1262 0xa9c30f857707c5))) (q (q (w 0x173c3c786d905d2 0x319c62a85ad0b66 0x1b647be43758682 0x5e43c7839b072a) (w 0x16b42d985cf0c1a 0x9841e5886f1246 0x5e4678834c82f3 0x3a5c162832111ca)) (q (w 0x225c13083750df2 0x22cc2fa8a3d0826 0x24c4657864b124a 0xbe416a85e31be2) (w 0x24ac19f8641053e 0x24a207cc0f90226 0x16c4443417987f6 0x15a407c8caf124e)))))))) (q (q (q (q (q (q (q (w 0x37dc42142d582f2 0x984176807d082a 0xc2c39b89a705aa 0x22cc1268251065a) (w 0x225c17c8df11262 0x3f8447281790ad2 0x36bc36b8fdc8617 0x374c1f1841502da)) (q (w 0x1e5c5538dee867f 0x2ee456e87370f0a 0x1c541418717134e 0xcfc1538e9713a2) (w 0x374c437892304c2 0x2d9c3ee82f9124a 0xa4c2ed433f9256 0x32bc49382d50b62))) (q (q (w 0x28ca16ac17901f2 0xcfc1f2834d8482 0x24ac4988dd316ce 0xc2c13088e505f2) (w 0x37c40898caf0c96 0xb547f081790c1a 0x5e62b488971166 0x2482185cdd30699)) (q (w 0xe4c20086a11efe 0x1de44f3837b125e 0x1af438b871b0da6 0x3914185824105da) (w 0x9840bc83310682 0x225c7f088e505aa 0x22cc6e982f90ad2 0x24ac4988caf124a)))) (q (q (q (w 0x5e607c8df10226 0x5e407c81131fcd 0x44e0e5883881f3 0x5e629785350e95) (w 0x90639b87b114cd 0x6416783631505 0x10a406a8147051a 0x3182146c1cb0292)) (q (w 0xb5625e84bf08ee 0x15ea185c2570b99 0x12d219fc5791a76 0x4347e5434d9e4e) (w 0x7c0af804686c7 0x177c25f8295017e 0x11442d586a10906 0x21a2023c5610bf6))) (q (q (w 0xa3421240bf83c2 0xa364c1842482bf 0x231a1bac2d50b55 0x32da1fcc8dd073e) (w 0x314a04ec09d06ea 0xdd646088510042 0x239a1fdcac91dc1 0xb8431a43ff9d7e)) (q (w 0x15a618382e88803 0x18ce6b58a0d180d 0x146c28e84f509b9 0x19063168d728c6b) (w 0x24b236bc415156d 0x3e7c0e346e99472 0x13040b684d70892 0x4a37cc57d0af2))))) (q (q (q (q (w 0x474374470f989a 0x27241e88a8a8dd3 0x1ede7d984268e27 0x23c38983cf07ae) (w 0xac61182448f93 0x2c8c5518491139a 0x208618387c88fbb 0x1c4c0e483cf1f21)) (q (w 0x102455b4843860e 0x225e10a8d3090df 0x33ba450c43f1ebd 0xe747dc48b3873a) (w 0xe7c59489e69243 0xe740f3888e9247 0x59423f8ae4911f 0x15c243492582c2))) (q (q (w 0x364426287710ea6 0x1fc52b47719f7e 0x24a61ce837e924f 0x1d543b8492b8216) (w 0x1dc618384290e6e 0xa1c164835d14bd 0x37f452b89f31332 0x24be11080d0850f)) (q (w 0x260e08e8f9f18a5 0x267e2be8a8f0afd 0x3de218ac3151025 0x79c1ff49a992ee) (w 0xffe7998801108a 0x202a4e7c6a51281 0x288640789fb8d4a 0x1a0251ec6cf02f1)))) (q (q (q (w 0x257c41387e107ea 0x39342134a6791da 0x1cdc31f8a8391e2 0x2a3e37b86f10f42) (w 0x207c48f8e6d11c5 0xc1c47b4aa79232 0x28ec6c84ae592da 0x26bc0e54a3b9c7e)) (q (w 0x20c47dd88549653 0x1aa44af4b6791be 0x11cc60f4b6f91aa 0x2eb6088851a88e7) (w 0x3cc11b4bd78a72 0x1f45518cd297cb 0x25e64bc884097cf 0x1dca5f6c6011a7d))) (q (q (w 0x64c3b94c0793c2 0x30de7db8166983f 0x275260fc191183d 0x14dc2d04c4d994a) (w 0x31ce0478c9098cf 0x168a652c44d122d 0x266c5814ca78aa6 0x3e422b8a729607)) (q (w 0x414085811d100e 0x104c61c4caf917a 0x10244774c3987c6 0x33c62e28f0099df) (w 0x66442f88c90dd5 0x51c1e8804f0032 0x10940e580d50292 0x1dbc3a086fb0dce)))))) (q (q (q (q (q (w 0x4340f38b2f0a32 0x66677489848033 0x261619283c10861 0x206c41e81df0fad) (w 0x10247704b2f9f12 0x543538a029a27 0x3d1c6ea8ca29a63 0x34fe78a85a89a77)) (q (w 0x1a9c47b81ef1281 0x8844c24d6b9dae 0x4d600581348443 0x39c24c2c2071cd1) (w 0x291c63f4d73843a 0x31fe1118f16948f 0x2d1a459c1e71165 0x36945df4b479af6))) (q (q (w 0x33ae0de8cea977f 0x150a64ac1e11929 0x240cc45438b76 0x10e22080428333) (w 0x3e6261fc215187d 0x25246574d7b845a 0x108621084a0995f 0x228207ac68501e9)) (q (w 0x7ac7c144a18886 0x32be21f8cae9143 0x2c2458089f51e8d 0x76c35589bb0b52) (w 0x3b8420a8eaf1ad6 0x1a043f14daf9a26 0x15cc5808caf062e 0x22f47a788071292)))) (q (q (q (w 0x154c3994caf82da 0x1a0408e80f91b6b 0x201c6578e0d0fc6 0x32be0b688bd1e9e) (w 0x1ede03f83050f6d 0x1bc43998ba501f1 0x109c51587370a5a 0x1f403680ca9b93)) (q (w 0x1bc437781c9033e 0x722036c7370e72 0x128c3a44dcf9fa6 0x67c2d084fd08e2) (w 0x1bc43778775033a 0x90c5dd8dcf0de6 0xc040368425072a 0xe46e482f905f6))) (q (q (w 0x24e42c587b70fc6 0x21e420980fd195e 0x3d3c4038903128e 0x22f40c4882907ea) (w 0x11842d9406d82da 0x4142748c8d0a56 0x1aac5d281c701f2 0x1cca0cfcdaf1a1e)) (q (w 0x2a437c44a38ab2 0x23bc03689668153 0x34c46d78d0f0d56 0x1b677081930322) (w 0x147422484b71a45 0x16cc33384d70aee 0x67c37a8a150d56 0x3b840c981911a62))))) (q (q (q (q (w 0x1a9c462811d02da 0x192227ecd0f00da 0x3f41838ae5146e 0xbe427e85c90826) (w 0x1b435388f71dc2 0x23c532891e89fb 0x2a3c30789c900fa 0x11d406f46f98d4e)) (q (w 0x10ee2f8843b08de 0x10ec37c84131151 0x1aac32585c91cb2 0x64c0c88d3102da) (w 0xe4c34286f5142a 0x1bf43c987010ec2 0x20c421383f107da 0x22244a98ee10312))) (q (q (w 0x1bc439b84290736 0x295a21dc6a711ee 0x2a407e82610976 0x15cc28e84491a46) (w 0x257c33384d70aee 0x28546d786ab0b66 0x644698819f0dea 0x4740b68ee10326)) (q (w 0x1622054cd0f118a 0x28644a085a108da 0x2a421d852d0aca 0xfc41f6839b0da2) (w 0x47427e84270852 0x23dc6d784a301f2 0x22240c488311216 0x1bc43ba873712a6)))) (q (q (q (w 0x1b435388c5033e 0x64c0c88d311a1e 0x2a6355816d1dc2 0xcec29680d7028d) (w 0x1c0407c87210e66 0xb3c1f6828509fa 0x24ac085837d0852 0x2a4407839d1b36)) (q (w 0xf2c6d786ab0c96 0x22240c4883111ee 0x1bd436986e512a6 0x23140cf86f10e6e) (w 0x34c4687806d0d4e 0x5b477081930322 0x198c2968ac28153 0x9a206bc4e90e66))) (q (q (w 0x14ec2e58543060e 0x13ec0728cdb0a3a 0x1c843d4870b0676 0x384c14287010dfa) (w 0x35c07c811d1b2a 0x10a421282cf07da 0x1cdc0548973073e 0x1bc44cd86d3142a)) (q (w 0x22244a9819f0dea 0x1a9c47b8831118a 0x1aac3258d0f00da 0x6240b683cb1b5e) (w 0x64c0c88d31002e 0x395c348406d9dc2 0x102403640a98a32 0x38c445e40d79dc2))))))) (q (q (q (q (q (q (w 0x9a62db857a833f 0x1a434182510585 0x104c2bd857f0a1a 0x1aac331826907c6) (w 0x2de43f542699dc2 0xe7c20980fd1b46 0xaec08e828591ee 0xb3c7ea880e859f)) (q (w 0x144c66d852d1e3e 0x203c15d8284859f 0x144c2968f1f0a7a 0x6c1ad4285823a) (w 0x13c6ca8b7d0d22 0xfc620488f686b7 0x314c142835b073e 0x1bec39787b1174a))) (q (q (w 0x135c167876f1436 0x1aac325897304d2 0x35c77083cb1b5e 0x9a64858d0f033e) (w 0x177c13d80291571 0xb0c24c824b08a2 0x15fc770841300d2 0x35c57e84470bf6)) (q (w 0x255433186771a1e 0x1aac13486670b66 0x23c55c891e80d3 0x2af457289f300fa) (w 0x1a41f183e50802 0x15ec2d98677088e 0x36bc333866315fa 0x343c0cf811d01ae)))) (q (q (q (w 0x3f4355826912aa 0x3b8420488f70826 0xbe45a28ae480d3 0x23c4c189f31a46) (w 0x9ee47b811d123e 0x11346dd80951a61 0x12fc224851c850b 0x1cdc03e82c39436)) (q (w 0x3a0c5728d9913e6 0x9ec1428b0f18ee 0x47428986810fd6 0x23dc20980fd12aa) (w 0x228a13dcee10812 0x1eb403e84bd0912 0x2f3413082b3048e 0xa9c209895512be))) (q (q (w 0xb3e1828fbc8567 0x2b9452e8d571329 0xa14159435b85f2 0xd6c6fe808f123e) (w 0xf8c15382cf0fd6 0x13bc271827b07ca 0x3f447b806909ae 0x255413484130812)) (q (w 0x35c7708daf0d56 0x1a6687819f023a 0x2c3c6988453088d 0x245c142882f097e) (w 0xa9c6fe807d011e 0x1aac27184ef1292 0x1cdc161891684d3 0x27cc213807d011e))))) (q (q (q (q (w 0x135c13483e307ca 0x35c2898ee11b5e 0x1a9c687819f023a 0x23c652426980d2) (w 0x37f213dc94900fa 0x16ca142c9f31eda 0x199c2bd850d04f6 0xa1435582690cc6)) (q (w 0x343c0cf80d7023a 0x1a43538daf1dc2 0x1a3c29d85ee84d3 0x35ec35b80a90f2e) (w 0xe7c2128d9516fa 0xf2c2e48b4512ca 0x251c0cf811d1dc2 0x266c74186a711de))) (q (q (w 0x1cdc37a8a150da6 0x2c3c5aa427b8de2 0x112c2968965122e 0x260c66d8393073e) (w 0x199c13084d71b2a 0x285413d85b312ae 0x1aac0e586f50da6 0x67c08e85131b5e)) (q (w 0xc0417c89491a1e 0x9a41838e8305f6 0x9ee03486a711de 0x122461c82e114f5) (w 0x23c48b8647097a 0xc1c741827b00fa 0x3b84477826905f2 0x102403486a701ae)))) (q (q (q (w 0xb3c67742699dc2 0x1a9c13487e31dc2 0x343c0cf811d00d2 0x1a04477427b9b5e) (w 0xa9c1f183e50812 0x3b8413487e304f6 0x343c0cf811d01ae 0x3b847e780690d4e)) (q (w 0x2b444d5893880d3 0x26945bf8aef12ca 0x16042868c9b0a5a 0x344c0368afd0af6) (w 0x16cc4dd819f1b5e 0x13a43318669191a 0x1aac687806901f2 0x2b444d5894081af))) (q (q (w 0x26945bf8aef12e6 0x16042868c9b0a5a 0x36bc0368afd0af6 0x32342d989bb033e) (w 0x3e427486630cd2 0x1a9c3558d0f00d2 0x1a6770840901ae 0x25ca036ce2f1281)) (q (w 0x3aba06bc9650d4e 0x1a67708069082a 0x62134c5371355 0x2aac41c40198a7a) (w 0xa1617d854284f7 0x1094159c9fd18cd 0x3f3a161c83d108a 0x2e1c42e42e19c7e)))))) (q (q (q (q (q (w 0x13c00d8a3e86b7 0x2e946ca8b7d07da 0x1bec397842518a6 0x6840b3401b8e82) (w 0x10061d289aa8343 0x12cc66b82131a0d 0x250435488ce8427 0x15f450088188877)) (q (w 0x1e02226c5810b16 0x28ea229ca0319da 0x2d042e6446d8896 0x3cec467446f92fa) (w 0x12ee33b865e8933 0x13ee7618f251001 0x13f64228f1910a5 0x18b43238e990c85))) (q (q (w 0xeb446e4589998a 0xd2433345b78fee 0xd5451f45cb89da 0x197e7c588f48be3) (w 0x22aa13dc27b10a5 0xe7c4b543f987f2 0x1f0237cc8bf11e2 0x367c4224701824a)) (q (w 0x213c04789188e17 0x20641fa88de8e43 0xc6418a47819496 0x13bc1a48662862b) (w 0x1ea622585168633 0x1f062be8cb30afd 0x20a630d8cf10c45 0x147235cc4930d71)))) (q (q (q (w 0x246243cc3811422 0x47442548a39d8e 0x106c15f48a99176 0x308c2be8065032a) (w 0x18bc66746178c2e 0x37b43508cc30536 0x17fc221843f15f2 0xb74321492b9dc2)) (q (w 0x24e62ff829b199e 0x20407e841b1a89 0x24e435049478106 0x3b842ff8f4b0c92) (w 0x29747198cce9273 0x340a4b2c5ff0882 0x24ac4b2843b1272 0x247c70d88c49257))) (q (q (w 0x126420d86a901fa 0x26fc3ba85a107fe 0x135c28b876b1436 0x37c433185ad1682) (w 0xd9c6958b6f0876 0x15842aa8f4b0766 0x1a6c56c852d0ace 0x24ac33c83bd0d32)) (q (w 0x160475a85ff1dc2 0x225644a859a8767 0x24ae58085930a12 0x24e612a86790d32) (w 0x333c1298c611c01 0x24e434d86450536 0x24aa49cceb51dc2 0x22522e3c9390b8e))))) (q (q (q (q (w 0x1a6458085930cee 0x171e75a85c71b4a 0x19e42238f57199d 0x170c7708eb50cee) (w 0x1fe244ac5c70c02 0x1cdc3ba8429164a 0x37c40ec846f03b6 0x312409e806500c2)) (q (w 0x349c196841d16e2 0x16b41db82f1057e 0x306c6e882f90856 0x178c2c088771eae) (w 0x10ec2fa8b6f0c02 0x3b842e385c31602 0x4f61c983b31d6a 0x76c4638a690fa9))) (q (q (w 0x12467c81630d52 0xe4c2158e45078e 0x2c1c18367070a 0x191c18a80fd13da) (w 0x3e4564846f0e6e 0x204c29380f30c5e 0xe141b3838313da 0x143c63586630b5a)) (q (w 0x1a7409e844709c6 0x17d45b786010bc6 0x171c2e18b010876 0xecc75a8ee1112a) (w 0x2dbc5a087bc827b 0x2bf426b8df1062b 0xafc4178c4900ca 0x306c6e885ad05e2)))) (q (q (q (w 0x191463084471c02 0x17d409e852d0a12 0x3b842e385e30b86 0x168209ec3b31d6a) (w 0x13a46b242f19d7a 0x239c0fb87de865b 0x3bf20fcc1f91046 0x2aa410a880f0d52)) (q (w 0x37c40ed8b250b42 0x203c35487f686cf 0x3b6417888e28707 0x167459282011552) (w 0x10645c442f18a72 0x2f5c28d810d1a8a 0x166c17887751436 0x4f42c0859d0a72))) (q (q (w 0x2c8c5a08441087e 0x363c6f884791dc2 0x381433c8ccf0bf6 0xbc61c186051d6a) (w 0x3e040718ba51a89 0x133c3af87d50c6a 0x1e3c26286fb10e2 0x34843c182570b9a)) (q (w 0x192c46888d91196 0x27742358ea91d6a 0x3e746a243b38a3a 0x1e3c37d8b49099e) (w 0x34843c182570b9a 0x254c4b6891f1062 0x146c29983b30d52 0x3aa475a864b13ae))))))))) (q (q (q (q (q (q (q (q (w 0x277408881db08d6 0x15c433343b39be2 0xe5c1be866d0662 0x95c12f87850da2) (w 0x17342e885ad0b72 0x1dac39789bf12f6 0x277408883b30ede 0x3b8409e8eb50c96)) (q (w 0xece2c88df11d52 0x33ac1e3c4191a89 0x11e4591876f0df6 0x10ae770841701fa) (w 0xe9c1ae819d1035 0xd437786e5028a 0x33ac05a86f30dea 0x36420c8d450452))) (q (q (w 0x1b7c3a1863501c6 0x98c3c187850da2 0x17442dc825704ba 0x3ad4325897b0b9a) (w 0x76c1c1846b1d52 0x1f5206cc51d0816 0x98e3f5819d8d52 0x8444bb8a83099e)) (q (w 0x1bec5538ceb1a8a 0x10ac06c878f0e82 0x2c8c5a08b6f0bc6 0x17ec6c78df108f2) (w 0x181433c8ccf058a 0x102c23e85ab03b6 0x3ad4770841701fa 0x36408683c681b3)))) (q (q (q (w 0x10ec2c885ab0766 0x4f42c0838305e2 0x2d045b7847d0bc6 0x37c423c8ee11646) (w 0x333c16285fb1b1e 0x181475a8e050cf2 0x133c1eb87d481b3 0x2a9c54189a90392)) (q (w 0x1e3c3a086d90df6 0xbc66698d4512ee 0x146c1d9c4f50a8d 0x59c082842b0a3a) (w 0x312c3c181030e8e 0xbc42e685ad04ae 0x16ac18b820d03b6 0x192c342859d0b22))) (q (q (w 0x11ac2208ea9027a 0x2dbc240847d0bc6 0x37c423c8b231682 0x50433c85fb1b1e) (w 0x105c07e840b01b2 0xbc675a8ee11c0a 0x3a5c12384970c41 0x5a4068812d05ba)) (q (w 0x312c554821500ea 0xb7622185cd0b5a 0x72c1e3c59f0a35 0x1de41b38169020a) (w 0x1e3c3c686fb16ea 0x3b846a28b3505ba 0x106421d8ccf1be2 0x105c07e82f10b36))))) (q (q (q (q (w 0x110421f813d0b02 0x1814240847d0bc6 0x3b845918b4116de 0x17ec6c78df108f2) (w 0x3647028eb50cf2 0xbc6535851c85bb 0x1e341238b75092e 0x17440738105024e)) (q (w 0x5fc130816b02d2 0x106c2cd80fd040a 0x39e220843f1b56 0x38c1aa88d10d95) (w 0xe0428e822f07ae 0x1cbc5ba82ef039a 0x1e3414586d90df6 0x2c1c2e889870f1e))) (q (q (w 0x351408e8261166a 0x247c262843c81c7 0xcec354895312da 0x18d43b087650e4a) (w 0x36541c0835501ca 0x146c27a878f0e5e 0x4743c68b750a3a 0xe54199837c840b)) (q (w 0x247c47b8d210486 0x13d44ee86a912da 0x10ea121c51d0a36 0x133c3ea84cb062e) (w 0x11ac12188d91196 0x254c35488d08487 0x1cbc12f824286cf 0x95c2e6878f040a)))) (q (q (q (w 0x247c102cd210f06 0x3ad4325888912da 0x2dbc23583671d52 0x2d0428e851b09ea) (w 0x232a121c9dd023a 0x1aa442f88d9040a 0x275c28d84f50486 0x3aa475a864b0a3a)) (q (w 0x2d045b7846b06ce 0x8166f889dd023a 0x320c33380ef01d5 0x17342d688290ae2) (w 0x1034102876b137e 0x39c6a280e301fa 0xb1406c82dd13ba 0x2d047028679199e))) (q (q (w 0x363c5b78b231be2 0x17ec23c84810c0a 0x3ad432585e308fa 0x2dba06ccee1027a) (w 0x3b842d685b10b9a 0x12641008ccc81c7 0x15544ba40e78706 0x11244d18b411be2)) (q (w 0x309a075cee11d6a 0x33244654205892e 0xb767a2843a8487 0x10ec16e86a91cfd) (w 0x39fc3548f4485bb 0x90c09e82dc8857 0x11be57c86a0887b 0x2b240c181871e09)))))) (q (q (q (q (q (w 0x3d2c314869f0cae 0x11bc2cd843d0922 0x10fc220844301b2 0x366770813d1d6a) (w 0x18dc20c8dcb0c3d 0x3cc126824b0696 0x143434f86630c0e 0x16c4223899f09c6)) (q (w 0x124433685c10b26 0x2b6c79585268887 0x187c5c3882f09d2 0x16c422184ab1662) (w 0x1682221c4910cda 0x62c6a28ec3173e 0x2b6c0b689cb1daa 0x226c5c3807d0ab2))) (q (q (w 0x164c221852d05aa 0x124433685c10b62 0x3b8409e85811d6a 0x110e21e843b01b2) (w 0x90c23ec4cb0875 0xb7616e8242898b 0x35942658b9b123d 0x143459c8663070a)) (q (w 0x3b8475a859b09c6 0x10ec2c9813d198e 0xe164aa8b010886 0x3b5407680f30d2d) (w 0x187c2748c4915b6 0x14266028b9b170e 0x90a299c3c30705 0x12ac28485478996)))) (q (q (q (w 0x10ec2218385091a 0x331c7708eb51602 0xe163548955027a 0xe0c0f4840f1a89) (w 0x24476a459f8786 0x53407d81d9012e 0x1f458c45b982fe 0x6cc1f282db1ade)) (q (w 0x3f418382610b72 0x5fc02080750836 0x35143f5888b13ba 0x80c1e283b9077e) (w 0x167c47b80e703de 0xe4c6638ee103b6 0x3e0475b459f8876 0x1aa409e8cc70b73))) (q (q (w 0xe1421e85610486 0x2d044ba8df08b87 0x1e047a745c78892 0x34d418b88f70706) (w 0x35140b984cf0fd6 0x90c09e8cc70b86 0x158435485911062 0x35122e1c385087a)) (q (w 0x3f40f988210b72 0xee420b88f70706 0x20c42e189dd0816 0x90c21e85910ac2) (w 0x364354813d198e 0x260405f443d870a 0x10b46a28b6711ee 0x20c42d581db1de2))))) (q (q (q (q (w 0x3641c986a90b22 0xe1425e807d1e96 0x2fe770843d0922 0x5dc08d84d11479) (w 0x7240e585a102ea 0x1cdc39f86f10ef2 0xc3c04f87ea885b 0xc3e4ea842901fa)) (q (w 0x33ec5928de70ee9 0xf0c4ee83831bf6 0x10b418788f70816 0x22244858367037a) (w 0x37c403e83930d52 0xfec2778a02861f 0x35140bf80a70142 0x10ec2cd859f061e))) (q (q (w 0x2f6c3988b6f017e 0x10f42488f4b097a 0xe1421f844101b2 0x3b842c08eb50d52) (w 0x3b5205fc13d198e 0x2841fd80a709de 0x62c76a430f9dc2 0x151c05080a7061e)) (q (w 0x29e6638ee11d6a 0x29c2a38aa31dc1 0x29e21d813d198e 0x7bc0f48533118d) (w 0x314c4d78b24861f 0x1cc425e8df100fa 0x13141c184911e96 0x3ad420583c313ba)))) (q (q (q (w 0x10ec6a2830f1dc2 0x360c5948b24870b 0x1cc42a343fb9be2 0xfec216c5551d6a) (w 0xc3c09e8cc70b02 0x10ec22180a71a8a 0xe0c05f88d30b26 0x4f42168cc687f7)) (q (w 0x2fc46985930876 0x2ccc027815e885b 0x1df43a086fb0dce 0x37c46c18efd164a) (w 0xd9c1c183fb085a 0xc3c1c988c910be 0xe14463843b1a8a 0x110c05388d30b26))) (q (q (w 0x2fc2c0813d198e 0x132c55188ca87f7 0x3b8421ec07d085b 0x2fc09e8cc70876) (w 0x37c4082832c898b 0x1f52196cc530396 0x10b407e88cb013e 0x1cdc4ea84cb09aa)) (q (w 0x2774262832d0de2 0xe1446383fb0772 0x160475a85950b26 0x234c09e8cc71dc2) (w 0x29c6a2830f0726 0xfee05f843b0886 0x12ac27480ed1ac9 0x142477e8adb10c2))))))) (q (q (q (q (q (q (w 0xe14248809b012a 0x231c46587d50786 0x132c26a8ced085a 0x3ad439b8775167e) (w 0x4f46638ee10b02 0xc3c1c988df11a6 0x10ec22180a71a8a 0xe1605f83fb1032)) (q (w 0xcb46f8848d15b5 0xfee0e4816d18a6 0x36344ee83b91b05 0x5b408283fb085b) (w 0x3b8475a81c90396 0x29c6a2830f11a6 0x1bc405f843b0886 0x3b8421d843d070a))) (q (q (w 0x29e05f813d198e 0x103469a8ecd01f9 0x1b6c01a8144861f 0x28fc361823f06b2) (w 0x42c253837d02de 0x105c18b89dd0706 0x21c04680fd0faa 0x2a8c1218b350102)) (q (w 0x1cec3788a090dca 0xc3c4638b3f0e6e 0x3b8475a864b00fa 0x11ac46f88c910be) (w 0x41421640879a8a 0x7240e5832d02da 0xe4c0438d451d6a 0x2be42c8881901b2)))) (q (q (q (w 0x29c4698b010b1e 0x133c1214087817e 0x1f5464f8d89008e 0x34d41e189dd01fa) (w 0x2cfc463840b081a 0x331c04386f10e6e 0x163c57c88df027a 0x3641c985911032)) (q (w 0x2fc46980a71602 0x21e5678aa2808f 0x11c0438f811995 0x2be409e8cc71dc2) (w 0x2fc46980a70b1e 0x29c2c78af91a4a 0x1a62023c0bf11a6 0x3ad42ff89650cf2))) (q (q (w 0x93c1298cce810f 0x374455440a784aa 0x2cc4258807905ae 0x15640238631091a) (w 0x123475a8ecb0aca 0x1e677080a70abe 0x331a05fc19d19f1 0x1f7412184cb17da)) (q (w 0x11c7708ccf0876 0x4f63168e4881b3 0xafc5b98b310a8d 0x516770848d0012) (w 0x91402f8aa30a8d 0x3ad409e8cc7028a 0x3b84246857d1846 0x2c5c18a413d808e))))) (q (q (q (q (w 0x333c06c813c828b 0x159421d855900f2 0x306a03cc0a70abe 0x3b842f1860701c6) (w 0x1ea43b589bf0d36 0x19e41268b6f1682 0x12342bc84d71d6a 0x36612180471dc2)) (q (w 0x16c43308b9d1c45 0x3ad433c856701b2 0x37c403c83bf0af2 0x157c246852d0ab2) (w 0x3660238ee1014e 0x3645c389cd0491 0x157c24680791846 0x1e60538ee1008e))) (q (q (w 0x30145b989ff0c2d 0x15f42238b0f1546 0x3662488f4b113e 0x3d1a09ec67908c9) (w 0x35145af81db106a 0x386c07e819d8836 0x1dac1db89bf13ba 0x178c3d4869b077a)) (q (w 0x16c418a8b6f1682 0x5b426b813d0b5a 0x12342b5857d15c6 0x19e4296843f088a) (w 0x144c12880d90486 0x11c77080a700f2 0x1b843cb423f9d6a 0x131c26680350512)))) (q (q (q (w 0xe4c07384cb0292 0x97c132869b077a 0x26fc07185d30bc6 0x2f5c3b7876b0dce) (w 0x14b41b386850222 0x2dbc12186790706 0x94406c8c5f1682 0x10ec02380790a26)) (q (w 0x16b4053823f15f2 0xd675a8ee1027a 0x2eac1db84d70289 0x4f42d6803513ba) (w 0x8fc62f86790a5a 0x11c770825101b2 0xd628980a71d6a 0x3642238ecb161d))) (q (q (w 0x3662488f4b113e 0x1234023898b1c29 0x3662073cee10c62 0x392c3e681f30f02) (w 0x251c59a8cb702fe 0x2be20a2c243008e 0x84a073c0a701ce 0x2cd40478145041e)) (q (w 0x1b4417f82ed0b52 0x306c3c28355198e 0x8cc12b838106fe 0x192c70d82610b5a) (w 0xd9c75480471d6a 0x3b8456f859d0486 0x10340ce41458222 0x5b41c1814501fa)))))) (q (q (q (q (q (w 0x1cbc36c874115be 0x1ea43b589bf0ede 0x14b457c8ae309ae 0x1e428980d90486) (w 0x3ad40238ee1014e 0x51601a8ccf0506 0x10646a28b3506c5 0x5144ee841701fa)) (q (w 0xe0c5b78b4101ce 0x11c03c851301b2 0x135c56f816d1d6a 0x29c57c8ee115c6) (w 0x2e0c137882881cf 0x2b7c24680e70b62 0x29c7708eb515f2 0x105c1a540e7806a))) (q (q (w 0x198c01a857b01e6 0x39c2b5850b09c6 0x3ad402380790a26 0x5260f48ede828b) (w 0x351427284190695 0x2dbc0a280fd0292 0x138c2858c0f0cc6 0x14b4073843b0ad6)) (q (w 0x36412180350706 0x3b8405380790a26 0x2fa03cceb5008e 0x90c2658cc712ca) (w 0x10ec1218035099a 0x29c28980d90ac2 0x3ad47708079008e 0x220c2468b7e806b)))) (q (q (q (w 0x11c75a80351be2 0x199a01ac0a71dc2 0x15ec64080ed0476 0x13a45c284970a4e) (w 0x168c23e40799106 0x2e941898836817f 0xbdc1e28d45199e 0x3f41c1840d0836)) (q (w 0x1e46f8826117ae 0x3ad40238ee1006a 0x2fc12140d98876 0xd47708491008e) (w 0x2fc6618cc6817f 0x29c3318677088e 0x3ad47708613091a 0x19644f6869c817f))) (q (q (w 0x2fe01a8eb5017e 0x98c21d80870855 0x11c25a89470b46 0x12441218485006a) (w 0x21c66340e79dc2 0x10ec26684cb04c6 0x3b842488243006a 0x51602380350b46)) (q (w 0x37c45a085fb01d5 0x11c770803500f2 0x51422340eb9d6a 0x3ad405380bf18d6) (w 0x10ea05fcee1091a 0xe0c3d781458b46 0x35140b680791be2 0x39d42d885c70316))))) (q (q (q (q (w 0x1244023857b017e 0x67675a80351dc2 0xd40ce83b9186d 0x19dc22380e901da) (w 0x15ec05f80f30cc6 0x3b842468eb5008e 0x3640b2420f814e 0x76c03e82590b4e)) (q (w 0x2b745d281cd0ba6 0x1d743ab86fb142a 0x3a4076816d01ce 0x2dbc33c86190b5a) (w 0x124473a85b10b8e 0x3cc3318677088e 0x277408e80a7091a 0x2fc0c58d45041e))) (q (q (w 0xd403c8df10af6 0x67475a80471dc2 0x145c29c8144817f 0x37c40738757142a) (w 0x135c023803500f2 0x2fc271844701d6 0x1244053848d1d6a 0x381a06cc3831dc2)) (q (w 0x1a841a28b6f0bc6 0x3a601a83b90cea 0x178c2fd8d0116dd 0x3b8401a80791be2) (w 0x231a0a2ceb5008e 0x1b4419982ed060e 0x103c2f982610bce 0x1e4404482ed051e)))) (q (q (q (w 0x1e0c3c287030d9a 0x8cc21c825706f6 0x386c6808261058a 0xe4c1e28b6f199e) (w 0x1a6435083870cf2 0x351420d80fd028a 0x277408e8117023e 0x2b7428e810501d2)) (q (w 0x1d5c36c872f142a 0x3ac06c80e70eba 0x135c271844708d6 0x3aa43258685017e) (w 0x1e46f880a706ce 0x123475a8047006a 0x2fe77084910486 0x306c6638edd0a8d))) (q (q (w 0x3ad427184471dc2 0x264c2a340d9814e 0x331c26a826301b2 0x6344df80e31836) (w 0x145c2238d450ed6 0x5b426b84e30f5e 0x2fc053857d0af2 0x1e46f8843b0a72)) (q (w 0x3ad40238ee1006a 0x151a06cc5e30706 0x17fc23c8cc71646 0x366770843b01b2) (w 0x2064073c6a91061 0x33e4043896c81d3 0x21e01a82430996 0x114c0438fa11545)))))))) (q (q (q (q (w 0x1dd407481f519da 0x351450d817f031a 0x5b426b87af0a2e 0x2fc2be85791846) (w 0xd403c8df10a72 0x21e75a80471dc2 0x1a643168677088d 0x3ad42658cc70c86)) (q (w 0x3ae01a80a71dc2 0x308c5c3823716e5 0x3ac1218b9b139a 0x1e421d80d9010e) (w 0x3ad40238ee1006a 0xd42d18383017e 0x9dc11b4087808e 0x2f6c54f8b830bc2))) (q (q (w 0x16c44d185f516e6 0x36459185c681b3 0x2fc075c57d1846 0x3b8401a80870892) (w 0x3aa043ceb5008e 0x11c77080350892 0x3c12075c0bf1d6a 0x308c2be8ee11396)) (q (w 0x333a0a2c0bf008e 0x2e1c3ee819d8492 0x15f44e581450eda 0x3b8402380bf1846) (w 0x19e41b48660828b 0x940178167199e 0x2a6c11b8d2704de 0x3b2c5b980d9153e)))) (w 0x29c7708eb50b62 0x308c2be8087006a 0x6cc047017e 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1089970077414260850),(10,1053922586415644778),(12,460550267830307604527801688089),(13,589388002770738417019819339684221330645021),(16,16241279009),(17,8892371093802672767158),(26,16711884986),(33,72845750544066088493457553),(35,16711917754),(40,747805852612901954708832616486),(45,127004197232670),(52,1917106),(54,15705309280),(60,1094503916833013975),(67,16711631000),(78,8412728721337906094225),(83,1876154),(84,511841506800300719987525046715560516452374),(85,129206509232287),(87,927837191354318991),(88,4464548965583463874585),(95,16711770298),(106,708186330525489717430808944659),(107,16644915320),(108,16711999674),(111,103375628089503363965288518),(113,13208963256292542840902),(115,10469466140),(116,12483526684),(117,16711630919),(122,1035928528602734689),(123,1089987120515678387),(124,14362787926),(126,1425454),(131,16241279006),(137,86444911428887246354432014),(145,1008911879848984609),(148,716156463526002742),(154,1035946125621125267),(158,1121529913650462901),(162,16711803066),(164,255044967790932804961032200217),(173,4462667431979057076604786407776396),(175,239478555724302879372056982676053456799775627191435274),(188,123314123386405015691821122),(192,549912921612689062071761653171611609776142),(194,48362825760364177378099336),(204,932353986195079307),(206,6862963506924636684422),(207,15704965174),(208,534845713499545293796850974856),(211,121508115734677),(212,1950076232918024206),(213,6973661979718022447240),(226,299598114081900267279946555406),(231,62476231120297846563851675032787419202),(252,1008911880117420065),(255,4381461043096104420541146531512456),(258,1094503916496986251),(269,3813551096499689358700880822673548),(272,869298093518168209),(282,91819019944070),(283,94018043199622),(284,98416089710726),(285,124804368777350),(288,124528251295934270784405529),(289,13825949774),(290,92918531571846),(291,95117554827398),(292,99515601338502),(299,194621209395299),(305,12483428368),(307,7261830577983853547571568783458310),(308,36574286124867380379582496),(309,10847144912192706764806),(312,8892398125847945208020),(313,132506856521931),(314,1035928530884812934),(317,9150449851754554531870),(318,9187577560622870315190),(319,47153494035810483368894497),(320,1035927981128999046),(322,2271889873847502041422045460684834),(323,1182075619270045366252681586821064699804762122),(326,19647258430245742634549270),(332,9150666051479267893455),(342,2170465435547780508135207559380998),(343,10994736881380184383498),(345,11843354684208932642848),(346,1058466872469971101),(347,72846340961481884616433862),(349,123709555220633),(351,837765199746654346),(352,1053944579064430763),(353,37222278495847171376844260680000602142),(359,19646778751849431402987537),(360,25942769225122153478127861994331950864809295323162),(362,1026942225639661710),(366,131956429406394),(367,851275448067432584),(368,10552379826725038841878),(369,9150422813659485626426),(376,12618482758210296528918),(377,8707921662516351344815),(378,1080993118353596621),(389,108211921663782136115421254),(394,569514684613642303519270297682),(395,123708548259985),(396,134156727574675),(397,132506721984687),(398,132506721837201),(413,11289920815357093109778),(414,1117015867252736089),(415,8117513250619136376978),(417,7896134288640320413774),(421,837769598330101906),(422,100953275899578734174461966),(423,133606300901530),(424,1089973376620322962),(429,7637861873705840361526),(431,6715331001493094449206),(432,931043344219167655751412547668),(435,1523813),(437,8929233021562488823895),(440,75264192533143952200892568),(441,121508719665298),(442,86447125146319662665621518),(449,12483493912),(452,4612122915974116999197),(455,56825306493165181198278795),(471,2434136757675242939008448914014232),(473,103972048137830297382748184),(474,869296444452053046),(478,1121529913448865973),(483,12618009843414641942550),(496,1058472916629209118),(499,6493961063209630810252),(501,7084252354570109820987),(504,12550373440),(507,2515266397298923014271456770277404),(508,9150449853955188408377),(511,1008911880251703329),(512,299616551934913580619228512281),(528,34712057819312087065511462699363766470859855093794),(533,131953878376527),(541,15033909344),(550,61057616682885269330567226),(556,1085496166949920910),(559,9187564043226314096814),(566,255041945144283810672975011862),(567,9187523509180333392056),(569,36271648864092855810228258),(574,123157785485391),(579,1486246156249423882),(588,8265006138415116664865),(592,118210990121095),(593,1121529912307687559),(595,10551785325185745502233),(596,7564079388915934544008),(604,968389382498762887),(605,75264598429080764441837767),(612,1121530463808970968),(617,2312442301262406305528384630046738),(622,1522279351851835410),(627,123709823361177),(637,8264852999535111446559),(638,871584749322576784880501506073),(640,133605831155925),(642,9187568552323835429075),(648,9187568545176607203530),(672,123314123386405014953541657),(673,277330306866150144393750085666),(686,1026944424662892697),(687,1121521666105114777),(692,11142342363015744405542),(705,123315045737123898500702274),(707,122408351372412926619615298),(708,8892389114799929794740),(713,125359158263965),(715,1026944424931295389),(727,16242262243),(729,15705358563),(730,16242229475),(731,9150422813657874776121),(735,61355900246275644908060686),(741,1094498968694907027),(747,133056142303399),(748,8523413684433464967302),(756,2454431560583041301546289728946210),(758,13577348635934796931113),(759,13282160193960348811304),(760,282270278373169389826809610246),(771,1080992019110232232),(772,9150670556728431042760),(773,1117024664621220008),(776,126459072602254),(787,2535581007851665260734022372622370),(788,1080993118353481932),(789,1639378441399517228),(793,309519768837001462063827255318),(794,103375628089502813068115986),(795,131957301805228),(797,13097638680886774136866),(798,86744892178370621763682336),(800,616566986015747811328042590413),(813,1103515514134028467),(815,9150593972440189042721),(822,1080993118353596618),(825,1292558934397468686),(831,136355885498580),(832,2398346971400487747601),(833,136355885252788),(849,9187577559522083152025),(853,1982698),(856,2515301073221988146218706173182010),(860,1026934527917006987),(863,7627097172625338603273428251639856),(865,14351864145614343323654),(866,13892698251),(867,14499438098204019736582),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,3449143),(874,1400676665629884454),(875,16241647730),(876,3547439),(881,3481873),(882,3449113),(883,3547417),(884,599232802117798418224710410263),(885,163425615864559321056148537350),(886,34457485285851971472023562),(887,3416349),(888,3383583),(892,9150666030035837517881),(893,3547423),(894,14499591230488700059682),(895,14647165183078376472610),(896,64986551913254707258335368),(897,3187043),(898,3186983),(899,120960171851915),(900,3186987),(901,8265069173412978876431),(903,41377130217061116285878842228112162930),(905,160950038534037874867708354574),(906,19647258394225192691089440),(908,3481903),(910,2810191),(911,3186995),(912,8855364983772758269967),(915,1589801458478759958),(916,299601136580997818180438376462),(919,3547447),(920,1094493471136932041),(921,133605160050823),(922,80273610948675),(928,3547457),(930,1121523865061171361),(931,3318105),(932,14942313105852063088706),(933,15052993570294320398402),(934,125359426347161),(935,3187019),(938,3383631),(940,3481935),(941,3514703),(943,3187027),(945,711649014735487006),(947,13208413754460270772294),(948,61056435924611024069853206),(950,132506923385005),(952,153825243721692025864417567331410237456415),(953,1089951383434608754),(956,3514721),(957,1121523315976634537),(959,1080944184179867760),(960,102265050898493),(963,3023207),(964,2941263),(965,108208048433055081740124230),(973,1116972981198831736),(975,3088753),(976,3481969),(977,4316799350066922192914),(980,12618036865563303231567),(981,133605428011155),(982,14206428078128464511811598),(983,3579060201952221806617),(985,1896081971361808440),(986,1121514518809747640),(987,19647258389713345988214801),(988,34154552728566677006180377),(991,123709488177312),(992,1089988771125084306),(994,3416445),(995,8523368657784717525126),(996,23878683279857277890461727),(1000,1040449725315375251),(1016,684627416971264024),(1033,1026919683100868776),(1034,8670996649171406512285),(1040,34155069282443334821085215),(1044,1058470170803470504),(1051,1008911880251637793),(1057,279794096099992167325771186190),(1067,129206509478086),(1068,129758144356491),(1070,819735405792378934),(1072,837749804301860922),(1074,864771402066083904),(1076,11806208973589243494429),(1078,7600716159789227188321),(1079,16241926258),(1080,14315123807345938333762),(1082,1008886590141939808),(1083,132505983885488),(1084,26297162157928486757777430),(1085,1040450275608092807),(1087,972895730300870791),(1089,133605428486346),(1091,8560329705972183711912),(1093,98967590600828),(1095,2398324455051618361358),(1096,9187564042676491460815),(1099,65289410557456870878118033),(1100,1121523315305160857),(1102,1085494518957547689),(1103,129207180632271),(1104,34155069282441684479819793),(1105,8855473096552094556231),(1107,1117026308049682566),(1108,8486322015906839584791),(1113,2398324453952106733582),(1126,1080993118353481875),(1161,9187406391946964574286),(1168,8929066367482266591257),(1169,36572404367797585294180384),(1170,564567458592767445992035500180),(1171,14508844000472858901004305),(1172,11437274089914821189654),(1173,8892375604000712237256),(1175,7121235930108675588232),(1178,1008905284121591904),(1201,8966198612939584725146),(1210,133605160050886),(1211,1080969473349263407),(1212,7600770210677578539041),(1214,3383655),(1215,2941249),(1216,2629919),(1217,26297162157928485549760526),(1218,8117283551094550700171),(1220,7416487435122425118868),(1222,9150621011627119288416),(1223,8966090515553747280019),(1224,6420237140058287759494),(1227,2941215),(1228,19647110820264355939139598),(1229,3449209),(1230,299615645461891771489036132384),(1231,1008918480274292890),(1232,118761685901447),(1234,1026940026482163865),(1235,3383599),(1237,36574286124867380446691360),(1238,129206508986507),(1239,2892063),(1240,36574286156372784414244886),(1241,15100780577),(1242,36573843430029008950460454),(1243,36574286196931022469922886),(1244,1080950781651984414),(1245,16309330098),(1246,10552235715936553009183),(1247,3481959),(1248,129207381934287),(1249,15772278855),(1250,127008023109834),(1251,614091710584585833374241325254),(1253,13892804747),(1255,15033327712),(1256,11142297321521979711530),(1257,86747142609090019552657437),(1258,11806425149669892284448),(1259,188030850195478),(1260,13892698183),(1261,1089995918286594247),(1262,12483739702),(1263,13892116495),(1264,8412683683694915035271),(1265,1581110),(1266,1094477525801844870),(1267,11437526296992653131814),(1268,1117027413534564537),(1269,10551974489564368805902),(1271,123709823656089),(1272,1121523864993988761),(1273,19647258394216945615552526),(1274,123708548317337),(1275,136904298463385),(1276,116009685147786),(1277,133051108532248),(1280,86322065752122),(1281,80273610948732),(1282,34154552733070276633559054),(1283,132506856513737),(1284,3383607),(1285,36574286084320138514333728),(1286,2629943),(1287,19647073926779507122053142),(1289,195611453197918226425913270294),(1290,3449175),(1291,2810143),(1292,26599578080260235488083990),(1293,3383639),(1294,2547999),(1295,1292563332980850710),(1296,16241590296),(1297,9150593984536427307062),(1298,1589819052812550214),(1299,3514655),(1300,9150593972441799458873),(1301,29319845722916825407553568),(1302,118761685434515),(1303,73450914556265487358607560),(1304,1094504467595583658),(1305,19647258394225192422604814),(1306,8486466157489234174016),(1307,1121524408642306150),(1308,127008023109774),(1309,23879015370789649801011222),(1311,282270278373146871828672757766),(1312,26599578080260235488075790),(1313,132506923630797),(1314,972895730904776839),(1315,128657626120331),(1316,7121262966551994310710),(1318,127008023109837),(1319,1053928081825734717),(1320,13208413754460270542886),(1321,7563885732483294199948),(1322,12886425664),(1323,14508844000472858901004302),(1324,16174620839),(1325,8486340030308973068315),(1326,1121528812594897041),(1327,2150183023526277184971203076702218),(1328,927841586380546102),(1329,129206173802669),(1330,127007485706375),(1331,569510452266649154075951882262),(1332,11806208971939372072977),(1334,10335445067),(1335,1116998273120780461),(1336,7084382987553988771984),(1337,68916704763853643288092822),(1338,1026938926702100680),(1339,968387732895285383),(1340,7969898772231695442056),(1342,113809588076679),(1343,16624574905800796888285198),(1344,1013428126947156118),(1346,1693488165703065656),(1347,13872496542762679066649),(1348,9150639008432972570679),(1349,19647258394225192691040270),(1350,1008893738108371040),(1352,1116976274834137143),(1353,63475173277808086433841299),(1354,120960373448863),(1355,136904298913997),(1356,13872496542762075086873),(1357,8670987639222433071242),(1358,13208332681418425950255),(1359,129207784136843),(1360,129206509420686),(1361,15772278926),(1362,129207784038539),(1364,131956429406352),(1366,118211057508499),(1367,118211393175753),(1368,1445686270402904086),(1369,19647258430258388293386262),(1370,120960708993171),(1371,16241868914),(1373,6457121613859492298888),(1375,16175136817),(1376,118211393167499),(1378,716157562165182588),(1379,1080987068085690422),(1380,129206710821018),(1381,1080959577744744497),(1382,8486213926217247629345),(1385,972895730905194646),(1386,1013428127551529110),(1387,1085496717980852429),(1389,133605092835482),(1390,3449191),(1391,129207717437594),(1392,1026944424931434711),(1393,129207717478605),(1394,1080969472007086127),(1395,15101264085),(1396,1080969473349509184),(1397,118211594494102),(1398,1080963972637253686),(1399,1026944424662982860),(1400,968389382498336903),(1401,123709823377565),(1402,972895730636382358),(1403,8523422700980447428758),(1404,1121521666642092236),(1405,5050921703014810272329389951074478),(1406,14094540954),(1407,1121529364297220297),(1408,125359426871496),(1409,15532703509395867631641),(1410,113813212414094),(1411,31435871654542306642878486),(1412,15100805277),(1413,151046518514938761147261861910),(1414,2028404386284037923462673126735878),(1415,126458200187085),(1416,58337054090517623562469515),(1417,1042418959786412277015595376678),(1418,9150598488137598763160),(1420,53199119357155448965939336),(1421,8486186851289478258712),(1422,133605160050838),(1423,133605831188693),(1424,133605831123098),(1425,15772278982),(1426,12986944727638752886809),(1427,136905573990569),(1429,6715263390866586460175),(1430,133605831123122),(1431,864778000343892001),(1434,927843788423290895),(1435,123709823656081),(1436,1099011915513651410),(1437,1053963273178300620),(1438,16926990841650492131688462),(1439,11806479192865420607517),(1440,1035941176475836487),(1441,7342524800849396482188),(1443,132506856521949),(1445,23879015370781403396653070),(1446,711654513233231905),(1447,1040449725517127830),(1448,4612122915974116933661),(1449,819734303528837174),(1450,75264524628593670587252920),(1451,1292563883072307222),(1452,16926990841650492131721238),(1453,26599578134303431016497166),(1454,1116992773347090489),(1455,26599578080272879938953242),(1456,927841586380193809),(1457,5903665248452677296264),(1458,55616491349509745386070151),(1460,129206173646947),(1461,136905372827879),(1462,1040450275608510671),(1463,15436562534),(1465,1094503917571096746),(1466,3514711),(1467,65288783476248604570755208),(1469,1040450275608019079),(1470,11437373169657520209951),(1471,1121521666105204940),(1472,96718234826095207838384153),(1474,118761685926023),(1475,13893189767),(1477,8855495625551522644155),(1478,15101264077),(1479,132506856521932),(1480,75264524642109967228846280),(1481,15101296673),(1482,1040450275608289415),(1483,8486475169637500305608),(1484,1008892086759727135),(1488,136904298954967),(1489,15906521293),(1490,10551929453568162258970),(1491,8560329705974532849870),(1492,1040455772629491847),(1494,12617969311017995788313),(1495,123615100291544634567647238),(1496,1117026313418997970),(1497,129207381934285),(1498,11806479223652350337056),(1499,11437508310082001494038),(1500,123617277192009961460531234),(1501,117269494144196338226946082),(1502,1121530461929537689),(1503,1121529363693281496),(1504,115462278439051),(1505,13893157003),(1506,1026944424595751069),(1507,1117027413534564532),(1508,123709823361169),(1509,123708816728209),(1511,136355885252797),(1512,122105197422654854925770786),(1513,819754099772031030),(1514,132506721984673),(1515,12618009843414642122777),(1516,75264561580636860640370904),(1518,118211593429015),(1519,118761685827607),(1520,2434166482744992868098160277864488),(1521,36573216146123571549315086),(1522,806238351946498182),(1523,1058432783514722319),(1524,1089992070465749194),(1525,1121523865061171353),(1527,7626953570371634206016490371997718),(1528,86749319432977109074837529),(1529,118211594018951),(1530,931039717331005828323848421448),(1531,1085494518957547718),(1532,8966203116541158547657),(1533,132506990485703),(1534,2908499),(1535,1040450275608436886),(1536,132506721984657),(1537,74962366992199753001500882),(1539,4908907689728908343665829107286130),(1540,130305953980587),(1541,129207381516427),(1542,129207381500043),(1543,1094503917571219669),(1544,7600878300365559554063),(1545,1090000317541171405),(1546,11806479192865622065184),(1547,990891984317841462),(1548,927828392241012766),(1549,132506923581645),(1550,8412584596254762442891),(1551,1089973924563828850),(1552,100067302621214),(1553,14765605011),(1554,7637771786870221488182),(1556,1026944420635943057),(1557,129207381745803),(1558,7121294492848293650486),(1559,1121528813937426601),(1560,129207784669323),(1561,127008761258150),(1562,123709823656093),(1565,132504104345705),(1566,1026931779137937562),(1567,616566985314505793359047762065),(1568,7084346957107501006992),(1569,1058470171139063982),(1570,129207784562827),(1571,127007486197961),(1572,133605092581515),(1573,133605830877331),(1574,279794095989347741577211330592),(1575,7637771781922016583734),(1576,129208120172751),(1577,10551929453568162258958),(1578,1121529911972421813),(1579,1117015867454570701),(1580,67707852753721205614714937),(1581,927847083938684992),(1582,134156727894231),(1583,601709892008019875145216278732),(1584,1026942225639629000),(1585,73450582312183234219262006),(1586,129206508961931),(1587,12987052816778924843040),(1588,1089988771460898955),(1589,1121529913046376658),(1590,932325396946477086),(1591,9187564043225576104141),(1592,133604220297363),(1593,71946493708433412669367604883407241247),(1594,67706930240854047609593887),(1596,75264598474127207284015278),(1597,1008893188419747873),(1598,13893214406),(1599,125359426314385),(1600,98416425255046),(1601,8966135548799832473746),(1602,8486470663288824971398),(1603,129206509101195),(1604,1896081971361939512),(1605,6494015114102747308174),(1606,133605831139506),(1607,133605831139509),(1608,71946493676246668789299004826024402958),(1609,8966135551548611543186),(1610,19647221500728248306376718),(1611,1026938926634582166),(1612,13577312604388730609711),(1613,73450766964290252902662348),(1614,129207784562858),(1615,8855274904080005603375),(1616,11031603344631304355874),(1617,1008911880251736097),(1619,123709823836313),(1620,131957301805245),(1621,127008760782983),(1622,8670987639222433144970),(1624,56825306493165181198278796),(1626,8486511180284925698087),(1627,123709823377553),(1628,1121528813870399654),(1629,123709554942109),(1630,1049465171377447046),(1631,1035947225669755014),(1632,1026944423790117017),(1633,136905372827849),(1634,129207784546474),(1635,16107651184),(1639,102266662387880),(1640,1008919579114479680),(1641,927828394320977935),(1642,1008911877231206464),(1644,69521499588903459315114023),(1645,12617969311018801094687),(1646,7563957791726800871560),(1647,1080987069697228864),(1648,1117026313418735794),(1649,837756402579759239),(1650,1080987069696950302),(1651,1080987069697146934),(1652,1080990361252012111),(1654,12987070831177165439005),(1657,1080977170870575134),(1658,1932097572630626336),(1659,1080993118353440922),(1661,26296202859679909463449614),(1662,7600923336362504347663),(1663,255032272593907155633241767950),(1664,108202698242195238399959087),(1666,810742502202261534),(1668,864790096045736000),(1669,8523413693231168536710),(1670,1094503917571063974),(1671,1917111),(1672,1094503917638443174),(1673,1917121),(1674,8265069192108837552161),(1675,1026944424528674976),(1676,73450730012249808406995078),(1677,1080977173152276544),(1678,65289927304997658451706002),(1679,7600878270131204579382),(1681,1035941172315086919),(1682,15101263905),(1683,9187505471138766872729),(1684,1013431425616298014),(1686,13577348635934797389872),(1687,75264524660099073212293150),(1688,128652659474566),(1689,65289410719586457463455889),(1690,123709555220625),(1691,7084252339176946802713),(1692,1121528814205984944),(1693,1121501870935998497),(1694,711647912471945246),(1695,125359426371737),(1696,120960373448861),(1697,9150666051479267508390),(1698,12483543070),(1699,1094503917571219657),(1700,837770147548979338),(1701,1035951073422876774),(1702,1117019159747502185),(1703,8707921672960638042284),(1704,1080993118353195178),(1705,1053967120931905690),(1706,15772278919),(1708,8412728729038313152669),(1709,124806650757288),(1710,1026919682631073959),(1711,123615100178952994481725446),(1712,120959836577949),(1713,129206710657163),(1714,8412710711340798935190),(1715,132506721984681),(1716,8486430102296889712670),(1717,1053965470992179231),(1718,132506721984685),(1720,1053944579467083944),(1721,8301958157414907936913),(1722,8486430115490425069607),(1723,71032804631086303169601739),(1724,75264524642109965081100456),(1726,8929151952371149299727),(1727,963853886832238615),(1728,1035926881885814886),(1729,7896044219949998620695),(1730,963870386016215063),(1731,1008893188151312417),(1733,9150620988537844391975),(1734,1094500068206264470),(1735,133606300901577),(1736,12322780866295170981919),(1737,100949106358957323512569887),(1738,11437373169657520111647),(1739,3367548648892260790728930442054176270729756678),(1740,11806425149670160719904),(1741,11806208974138932191257),(1742,968367938397724810),(1744,23878056036510077672480790),(1745,2398328957001978265617),(1747,279794095952431733781381193750),(1748,65289927304997659861041304),(1749,123708548309145),(1750,10551749296938616569873),(1752,8486367051903113371681),(1753,15772278799),(1754,1094498418938814599),(1755,13208337187768711438383),(1756,133605428256915),(1757,127007485730951),(1758,129207381909651),(1759,8523413693231168536719),(1760,136351925076083),(1761,117570471193471488694116358),(1762,1121530463808970936),(1763,1121530462734844057),(1766,1085496716705767594),(1768,132506923409578),(1769,14362001441),(1771,132506721837223),(1772,15101075613),(1775,132506654941360),(1777,2398324453952576544793),(1780,1013430876934217881),(1781,1022632166377712273343293677590),(1783,59822521789457141373682874577469112358),(1784,14362820694),(1785,1121521666641985696),(1786,1121521666641625245),(1789,963870386419859479),(1790,14508844018487257410486286),(1791,73450914551752541345202310),(1792,129206173704365),(1793,113813010768017),(1796,15100780689),(1797,1121521666641600657),(1798,123709823328401),(1799,708159737625585710627062800398),(1800,58034269170230913495998497),(1801,26296202859679909463449626),(1804,927827290380312637),(1805,108202661326189092844003375),(1806,136905372278929),(1807,9187527955597100851279),(1808,1602473784304346536324238242103311),(1810,1058458625931436205),(1811,9187527987483609186358),(1812,1049431081818857606),(1813,1089950282312065103),(1814,1089984369185931361),(1819,113258020085857),(1821,1058472920522350799),(1822,1085496717980688557),(1823,10551893420373096783894),(1824,86441406191734919298015257),(1825,75263602025642968384438417),(1827,23878683284360327426474001),(1828,136905372827817),(1832,616564265231515253681335664784),(1833,136904768684089),(1834,10588994084000590200861),(1836,1121528813870317752),(1837,11843201539279130247199),(1839,240186664156269352916145717279),(1840,37783396393906147640672288),(1841,8596943934656338837640),(1845,96722920708922994317451296),(1846,96718677764131256539545629),(1847,8928926761944420720733),(1849,55617266144289887205113992),(1850,133605830647955),(1851,181426532737034),(1852,8892389092256384262289),(1853,133056008208589),(1854,65289853522512868277403784),(1855,1080966171660509242),(1856,1121529912375025817),(1857,16108044400),(1858,113643491624268673533354039),(1859,107295856132375647535620130),(1860,9150512907648506642489),(1861,1080977172749623354),(1862,1089984367172657249),(1863,65288783422209257534333078),(1865,13892968587),(1866,105565599539264),(1867,1026919682966642856),(1869,6862891410292029530143),(1871,72846488553454368816849040),(1872,136355146842232),(1873,702645114417717281),(1874,7600896314764337471503),(1875,15704998013),(1877,1008893188419584033),(1878,128655344189494),(1879,15704768542),(1880,10551974491763392094230),(1881,1982523),(1882,1982650),(1884,129206509232267),(1885,1090003616747274445),(1888,711652310518341665),(1889,711654513232846881),(1890,9150422813660022513722),(1892,13556752467),(1895,1116976278793887833),(1896,1094503367077175502),(1897,1116998272919207993),(1898,1080993112984207494),(1900,869295894763380881),(1903,255042247670909137507758366745),(1904,1917114),(1906,1117026313419038930),(1909,7121285486749087408273),(1910,1040450275608486038),(1911,1058470170803527819),(1912,129206509117599),(1913,564558995374124356240726499467),(1914,1035941171577012321),(1915,8670987639219748421766),(1916,98967590600819),(1917,14362239062),(1919,1094492917622554763),(1921,1090000315728412750),(1923,129206508961863),(1924,102264782872600),(1925,75264524642109967430238414),(1926,9150548933144977547322),(1927,9150593984536695742522),(1928,711654511353274393),(1929,8855148809893817745441),(1931,1026944420837269649),(1933,8265105217604838694970),(1934,8929215034653381017714),(1935,1008923972597653593),(1936,16107069552),(1937,16643981427),(1940,601709891971126391395910795464),(1942,10588822942266880737311),(1943,1121528814071611596),(1944,6494033124652764766344),(1946,1013430876934234265),(1947,534854175943384603354314457224),(1948,1982647),(1950,38219483530618670629929661365341126678),(1951,118761685377159),(1952,702640711069343775),(1953,8634085138376321482785),(1955,864778000343957537),(1956,123709487841433),(1957,129207180583113),(1958,1008908578696323130),(1959,2398346975798534291481),(1960,9187573055923462799541),(1961,75264524660099074420359198),(1962,1581102),(1964,11437526317883373985814),(1965,123153624735823),(1966,123709554925713),(1968,16926990787607296603275286),(1969,11806425149670160793647),(1970,96723215973969593341706272),(1971,864776898683871263),(1972,8855256894083166642233),(1973,8486322008206566809616),(1975,8412728729038178484381),(1977,8670879544034477555811),(1978,12550373406),(1979,842241305341190159),(1981,8855473083357954695207),(1984,123709554942097),(1986,102816551452718),(1987,195611453197918226425913270297),(1990,8264961087019841667105),(1991,255039526444008785631066185753),(1993,1499182),(1994,1950076232918056982),(1995,8929057396574412693618),(1997,31131869222130632009891854),(2002,75264524637607467851309256),(2003,255039526407083772286255489046),(2005,10551893412126692392977),(2006,10551749296938616537105),(2007,1089994262777307215),(2008,1302574),(2010,132506252083360),(2012,133053457252406),(2016,136905372786861),(2017,120959836577951),(2018,720663362091008142),(2019,1544778107864006670),(2020,74961887183172657987985472),(2021,26297162157915291007500302),(2022,1400667868462891030),(2023,1531950),(2024,136905573990505),(2027,10551929459065653248025),(2028,7600761162795520892959),(2029,10551893420373029634070),(2039,6826056503580221866120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb646938b550c6d 0x118c21f861b02cf 0x3b8401a8079014e 0x11c05f8579010e) (w 0x7d606c81451d6a 0x351459a811d1f95 0x181c33c869e841f 0x84e01a8eb5199e)) (q (w 0xce09380a50065 0x1f40408abb04c5 0x4140d08168814b 0x35140ca80a51f96) (w 0x84c136803d0066 0x349c21f8c1b095e 0x186c54d82d902ce 0x1e46f880a703ea))) (q (q (w 0x21c75a8ee1006a 0x15f40b68c2301d6 0x11c05f857909ae 0xce06c81450486) (w 0xf146638dc708f9 0xf604380350d46 0x15e432b80350d39 0x29675a8047017e)) (q (w 0x98c01c820b018d 0x1b64177807d0106 0x386c130820f0f1e 0x277415882d701fa) (w 0xefc1dc8d271d2e 0x16b432b803d014a 0x37c405382a70066 0x3ad4770803500f2)))) (q (q (q (w 0x15f40b680eb010e 0x11c05f857909ae 0x3645b781450486 0xe410581628067) (w 0x3cd4266843a807b 0x5fc081803d04c6 0x1474082811d1a8a 0xd403c8df116ea)) (q (w 0x308c2be80eb1dc2 0x2fc2bc84e309ae 0x5141218eb5008e 0x21c1dc89dd077e) (w 0x1e347e880e28207 0x3ac01a80a50206 0x11c05f85790cae 0x3b8401986231d6a))) (q (q (w 0x91c0ce4033817e 0x2fc6118033048a 0x3a0475a4033808e 0x3b82081c087006a) (w 0x15f401980650c46 0xbda0b3c0bf008e 0xa0410780fd1c02 0x59c05283b913ba)) (q (w 0x37c405381030022 0x3ad4770803500f2 0x135c0b680eb010e 0x2406c81450af2) (w 0xcc02f8065031a 0x21e05f80470afa 0x21c3118657164d 0x15f42bc803300ca))))) (q (q (q (q (w 0x3ad40238ee1006a 0x4f44144033817e 0x336c68f88a8806b 0x145c6b485190a2e) (w 0x34b43c38766808f 0x21e2c185a080cb 0x37c2052c47105a1 0x2fe29685370e66)) (q (w 0x2f6206ccbcb1a2d 0x2c1a075c5f51256 0x58a081c44b023a 0x1a209ec16906de) (w 0x14f412041458662 0x6764518b5e82cf 0x68645681eb0fa5 0x1f1a0fac22513e9))) (q (q (w 0x26844e284bf00c6 0x83e4bc88e28417 0x2bfa109c00b1a31 0xd04034423f8c96) (w 0x111432042418d56 0x9be2d88e7484db 0x208a13bc4550045 0x3d2c223428183e6)) (q (w 0x215c4d24283913e 0x2bca144ceed08b6 0x105452a428f8b2e 0xb1617c8c748563) (w 0x2fca168c02b1645 0x390c00642d789d2 0xcc62a876d034e 0x319c2d088f50a5a)))) (q (q (q (w 0x23ac2bf85790b02 0xb662088032834f 0x260c29b88ad11ea 0x1fe40d384d70f52) (w 0x3f46c987af090a 0x346c26687d70132 0x1bc450a87590eea 0x1f40e486f50dee)) (q (w 0x2394158883d004e 0xb5c51a88e311da 0xb44014802b1a1a 0x121c7e387a8834f) (w 0x5dc261875302f2 0x22b420888c7175e 0x218c47088e91306 0x72c28a85a082f3))) (q (q (w 0x1d743aa86fb0eea 0x15ec2428581096a 0x5e417bc4d70afe 0x183403e81a702da) (w 0x2394158883d002e 0xb5c51a88e311da 0xb44014802b1a1a 0x1bec2088e0e82f3)) (q (w 0x12d4354875d118e 0x1f42bf848511ee 0x29520d3c2d711ca 0x260c456830f8822) (w 0x10442c88ce28627 0x2d7c24288ad0af2 0x135c0d3816d1696 0x239441e807d0626)))))) (q (q (q (q (q (w 0xc2a196c8e705ae 0x120c43885e30e06 0x15e424e84711602 0x1bd45a58add090a) (w 0x13d40d381cb02da 0x192c03e84d70a2a 0x238447488eb0c1a 0x23b4472883d003e)) (q (w 0x5e4196852d11ce 0xb4447182d7146a 0xa40158d0d0562 0x1f41688a350626) (w 0xb5c47282b1107a 0x5e6014802b1a1a 0x2c047a385631e6d 0x76c475858d0b22))) (q (q (w 0xb460ed85a9034f 0x365443c80550be1 0x47413084d7039a 0x10440c488ad0afe) (w 0x12d43548485118e 0x1dac37d872f0eb2 0x2384325807d0ede 0xc2e16b88e5002e)) (q (w 0xc3c456811d078d 0x28d407e88f70616 0x328c04d809911c6 0x5e416888e7106e) (w 0xac441e82d711ca 0x7c0158d0d11da 0x7e00580270052 0xa602f818310c9)))) (q (q (q (w 0x12cc05984131d29 0x23dc56488e3003e 0xac42bf80630133 0xbb20bcc01f0052) (w 0x1b6407e8261058a 0xffc3b780930082 0x4744c1851d106e 0x3f2202cc05900fa)) (q (w 0x164049c8ad05b2 0x144c41e801f146a 0x24a02cc8e70b92 0x20dc59184491306) (w 0x16444738059012a 0x21940318c0d187a 0xa40bc84d709de 0x20f400f88eb00fa))) (q (q (w 0xc4a014c5c90562 0x2545978b230892 0xa4158883d00fa 0x166031857f09ae) (w 0x24e0b98e771695 0x328c0d380411601 0x1b3c3a98093165e 0x43408a811b0ff2)) (q (w 0x23ac0b98fcb020a 0x206c41e886311c2 0x3d1c18b8b008127 0x22b44c18b2f1946) (w 0x28d404988c70822 0x15f426b805911c6 0x3c02680630afe 0x20f4475860d00fa))))) (q (q (q (q (w 0xa42e485130562 0x219427780988053 0xa6158801f0052 0x17c432819114a9) (w 0xa600f802900b3 0x13bc333834914a9 0x23b42d88aa510ca 0x162014c01f0052)) (q (w 0x104c52a4059803e 0x2b6c56480630166 0xa447284e900b2 0x35e200fc01f0562) (w 0xa665c8d390526 0x20c4258f810fc1 0x22cc4254059811e 0x1f841118211100a))) (q (q (w 0x24e1838059099e 0x3bc407c8c531095 0x2a8c591807d089e 0x76c45d8093122a) (w 0x24e4a28af90b56 0x2660e4841114b5 0x1cdc4ab86f10126 0x209c4af8e6d0d4e)) (q (w 0x251457c85ab03b6 0x30c72841799096 0x330c55186490c5e 0x5e44ac8f2f0bfe) (w 0x2be42d5841f05ce 0x1a9c4ab4179928a 0xac64af8aa3034f 0xac403e81d302f1)))) (q (q (q (w 0x2be4580858d0b56 0x5e62c889450b1e 0x1f8410880991095 0x255c37884cf0126) (w 0x76c73686a70e6e 0x164413895f0b56 0x24542c8894515f2 0x2514580858f02f2)) (q (w 0x1b043128cc280b3 0x19a421287390f8a 0x76c35086990726 0x1644ac85ab0bfe) (w 0x257c4138af907ea 0x25142c8858f1602 0xa8c71440598b02 0x1f940f5884e8127))) (q (q (w 0x68441c409991e2 0x303c6a3844682f3 0x25c09381d88343 0xc1403f8c90824f) (w 0x257c1fa882683a7 0xb160138a7c8563 0xb4640681e710a5 0x57a16fc2df080d)) (q (w 0xec4739430b810a 0x23444648c90861f 0x28ac17583d1045e 0x1df437d81c90db2) (w 0xf3c3db43138b42 0x12ac0dc432d87ae 0x214a03dc07b05ca 0x1de463388dd0e26))))))) (q (q (q (q (q (q (w 0x214a172c2eb0e36 0xcce3f488dd065a 0x28ac18983cf1075 0xb9617283330a6e) (w 0x2bc2189cd551a1d 0x9446a443338272 0xcc2778663178e 0x3ce41a380690822)) (q (w 0x521a2c313046e 0x8ec43086af193a 0x93413a8390802b 0x198c2d88bc713d2) (w 0x1a401984ef1896 0x10441a28015068e 0x9d62088eb50626 0x15f402f8c651dc1))) (q (q (w 0x1b021a2c4930822 0x1f1428b80e30d0e 0x1cdc39c8a1b12fa 0x325421388dd11be) (w 0x164422480e90f02 0x7ac172843b1646 0x18946a28263060a 0x363430f84d71be2)) (q (w 0x18400f80fd0afe 0x25405080a300be 0x1604249803300fa 0xd146878aa3188a) (w 0x3ce413a84110816 0x171430d8d708147 0x9542e0824f04a6 0x9d420884930146)))) (q (q (q (w 0x3c40768ac88147 0xc4c11d8cac81c7 0x28c07184910822 0x8bc196828684eb) (w 0xc146a281eb059e 0x98c03e80a1003e 0x3ae44d68c6501fa 0x102c1b3804d0c1a)) (q (w 0x9d405181050822 0x31444e587c0809b 0x9d4622804d0b6a 0x136051849101c6) (w 0x134034838b0145 0x28e0f08824809b 0x212213ac5531a49 0x260a051c8eb0146))) (q (q (w 0x2e12143c44900fa 0xa846a142cf9dca 0xa8c30542a18bb6 0x1adc21242e58902) (w 0x26ac189c77d0e82 0x1144580432d8b42 0x5f404881d8868b 0x17642908c8282fb)) (q (w 0x35746ad8cb8868f 0x191c17982be86b3 0x3734245862d0eda 0xbce3008c2e857f) (w 0x1f4191807507cd 0x152c2708b9686c7 0x81c0be43698882 0x111c25d852282fb))))) (q (q (q (q (w 0x87406c436f96fe 0xe161d28f8681b3 0xe1e25b86130bb9 0x1aaa1c5c413156d) (w 0xe945ab43919592 0x36b21d8c10b094e 0xd4c00943b783be 0x2a8404a87728773)) (q (w 0x3bb4092812f0b5e 0x14dc496829908b6 0x3c7214cc96f0a5a 0x25c21e3c4911aaa) (w 0x1adc4b843cf9cc2 0xf3c4d580b107cf 0x202c10083ad0a8a 0x38fa1d6c86f11e6))) (q (q (w 0xc2c4f543cf8216 0x230420a88510216 0x2534483888105b2 0x23cc0198201114a) (w 0x21bc479892110de 0x1d0437d86e70066 0x23cc10085a10efa 0x112478142d990de)) (q (w 0x256c1308b071426 0xe742f185f50216 0x1b5c460837110a2 0x23cc452841105e6) (w 0x1dca185c80b10de 0x26b46aa85b5119a 0x25a4265891b1c76 0x14b41b5892d0616)))) (q (q (q (w 0x1674355803305b2 0x21bc479880b0402 0x246a16cc3ad12de 0x104455b430b878e) (w 0x39ba1fdc8c106d7 0x34e430989711ac2 0x964130895b1972 0x3e1c083442d8b02)) (q (w 0x214437883ce887b 0xbe421486d70e6e 0x804452843d085a 0x25bc43788f3073a) (w 0x1aac2c08c2b0616 0xb641b588c10066 0xc2e40583ad12de 0x2144416816d094d))) (q (q (w 0x12447e18d610afa 0x1cdc37884cb1236 0x230418589691702 0x1604355803306d6) (w 0x22941d6896f05b2 0x21bc479880b0402 0x98422d895a85b3 0x1f45eb82ed125a)) (q (w 0x286c5918aa30892 0xe745348737134e 0x246c355804d1182 0x1f9c182880b0402) (w 0x229443788f305b2 0x2c0216cc2d91c56 0xe1a185c491155e 0xe741fd438788a2)))))) (q (q (q (q (q (w 0x21bc479880b075b 0x256c1a283c6885b 0xbb44288261190e 0x2c8c460807d1166) (w 0x24f44a7804d1546 0x1cdc4d3830505b2 0x202c0fe842d14d2 0x1f9c452886f11e6)) (q (w 0xc144598106868b 0x1f9c452886f11e6 0x22941a28d7d07f6 0xf3c08343459016) (w 0x1cdc378836b1182 0x202c43788f30852 0x84404e442d914a 0x434185892c813b))) (q (q (w 0x16a416a807d1332 0x214447980210b56 0x192204ec94f013a 0x2c8c58080c308f2) (w 0xb6449e894f1546 0x274061c3c7068a 0x84216891b135a 0x24f41a2886f1016)) (q (w 0x26b4061409d85b2 0xb6449e8fb5068a 0x24f2061c09d05f2 0x2302086c2d91f6a) (w 0x1cdc378836b079e 0x874428882d167e 0x30c48d810d0422 0x229404e82f912e2)))) (q (q (q (w 0x202c16c893d0042 0x2761a2886f11e6 0x5b45ef8adf15dd 0x1dc40e4892d0892) (w 0x22040478e411c7e 0x1bc4306894f120e 0x2744b489d50e6e 0xb6449e8021114a)) (q (w 0x41c43788f31016 0x1f445988508187 0x124455188c11c06 0xc1c061891b009a) (w 0x202c452809d12d2 0xeb41a2886f11e6 0x1aac43788f31016 0x15742a98e7a813b))) (q (q (w 0x30e04e894f0b46 0x8f416580370171 0x1b1c38886dd055e 0x36c0b886e3000e) (w 0x1edc519873d003a 0xfd421389f31516 0x30c580846b12e2 0x1f9c03f8305192a)) (q (w 0x834111882d10a2 0x241c4408d3f0e9a 0x21bc47988a5129e 0x1aac306809d0282) (w 0xde7d7801d8042 0x135c05cc9831259 0x1dcc224839109d6 0x2c8c4d6807d183e))))) (q (q (q (q (w 0x1aac0108aa31aaa 0xdc48d804d1182 0x18f43748eb08187 0x210c1cf829900fa) (w 0x310c0b9896f0b6a 0x27445288db0066 0x23cc00e8021127a 0x2304355863910de)) (q (w 0x30c01b891b009a 0x2c8c4ed8b8a806f 0x253c2488815087e 0x20b47468eb50d56) (w 0x18e400e893d006e 0x30e0d7816a806f 0x2ec086c5930369 0x85407d8163112e))) (q (q (w 0x56e10a815a82e3 0xac03a80430025 0x337406780d1088e 0x4e10a894f0072) (w 0xf1a021c1250511 0x24f40108c670b02 0x3ee446d41af803a 0x1d042148c15073e)) (q (w 0x23cc01081af0efa 0x1dcc021892d10de 0x253c04e89ad1b76 0x1e8a021c96f12e2) (w 0xc0467d82691d66 0x2714021892d05f6 0x1a14010893d114a 0x1604551807d0922)))) (q (q (q (w 0x134460839f078e 0x1dcc069886f11e6 0x1aac00e89ad1aaa 0xa0c0b8899e8087) (w 0x16d454d8ad7183e 0x35543b980e30086 0x253c4d68aa30922 0x25a4355809d003a)) (q (w 0x4743d64043806e 0x23042758261125a 0x2c0c880f50afe 0x74010893d114a) (w 0x16d431182a712b6 0x3e5c00941718d56 0x8544d28169027a 0x267c2be87c10a06))) (q (q (w 0xe400e894f0afe 0x1a242d04013813a 0x1cdc3ba86c1084a 0x1bc42c583f50f8a) (w 0x6240e4882d0de6 0x5c43b9801302da 0x3bbc311861b0c4a 0x23cc00e8021127a)) (q (w 0x10c48d808f10de 0x1aac2da8c1b114a 0x3ad44b8803712d2 0x112c539892c8027) (w 0x5b42bb8b4b0892 0x23c04e8021129e 0x16d460d895b114a 0x121401b89690d56)))))))) (q (q (q (q (q (q (q (w 0x2744a78c0682e3 0x115c53a8b96835f 0x2744a789a5035e 0x1c743d441af8ee6) (w 0x112c29b82f71b26 0x17a42e64211811e 0x21c12b853f0986 0xc045dd86d10e06)) (q (w 0x31cc3ba8bb505f6 0x12d43ae87550e82 0x24f44a689071102 0x21bc479801d0042) (w 0x229404786ab0c1a 0x6be27581ae847b 0x112425a87890479 0x24b44d281af0a4a))) (q (q (w 0x121424b81710422 0x24f44a789710026 0x23c04e801d0042 0x256c45280431236) (w 0x25a435585b51836 0x14dc28d4013806e 0x125c77741718896 0x4bc0928773035f)) (q (w 0x285475a8171125a 0x4c0828e3f0dea 0x24f404e895b0b6a 0x246c355801d0042) (w 0x1a3a009c8a50086 0xf9c1ab82fb0a86 0xe7c59e84250852 0x172404780371102)))) (q (q (q (w 0x1cdc37a899b0026 0x229471f86f1098e 0x84021891b127a 0xfec43788f3003a) (w 0xcb2108c1050087 0x374211ec39f1cc2 0x11543b98447057a 0x14a45bd84eb09be)) (q (w 0x3ad411e852d0a4e 0x8449e894f12e2 0x21bc47986ab003a 0xdac460811d125a) (w 0x10c01b89690422 0x161435840138026 0x18344a689070b16 0x29421340438d56))) (q (q (w 0x10c2d083f5167e 0x1bc437787370eea 0x6240e4882d0de6 0x2534483888102da) (w 0x23cc00e8021127a 0xcc4b883cb10de 0x2f42021c01312de 0x28cc3a486a30772)) (q (w 0x166c1fa84f30a1a 0x25344838881105a 0x23cc00e8021114a 0x2742af897110de) (w 0x10438740a5929e 0x29410a8593187e 0x256c2da82611c7a 0x15ec57e855f17b2))))) (q (q (q (q (w 0x23c26184c70086 0x6f449e88a5129e 0x1aac01984111182 0x4c4b7809d003a) (w 0xe42021c03712d2 0x10c48d8d55183e 0x4c4b780330d56 0x112427580b88087)) (q (w 0x3554591807d0ee6 0x230401089ad1546 0x25bc35580330822 0x29602184d70026) (w 0x2bfc2828ebb088d 0x253c496855909be 0x14b428240b992de 0x112c50a895b19b6))) (q (q (w 0x2e41ba89830dea 0x104446081bd0042 0x25bc04e86ab0066 0x135c01b89690026) (w 0x29448d808f0086 0x30f44cf4013914a 0x16d42ea85d7070e 0x3744311861f1396)) (q (w 0x35545918991015a 0x25a47168aa30922 0x7449e894f09aa 0x1aac00987e7037a) (w 0x11d43458be08027 0x4c083401d8522 0xe941bf40138716 0xde29e8bac8043)))) (q (q (q (w 0x3302021c3bf06ed 0x16442d3409d844a 0x215c28f8ae2814b 0x2e63fe880315de) (w 0x41e40786a7100d 0x153c79440b98172 0x288405c84b31006 0x8462d88c1a8173)) (q (w 0x10442178f650ff1 0x1d0478481db05f2 0x203c335868d0f76 0x14b42d482110026) (w 0x290c2f18551101a 0x200c577862d0c8e 0x200c2a78b010172 0x271c28f8c028423))) (q (q (w 0x153c2a8880313f6 0x203c10880b90a92 0x184c63840b9820e 0x16345fd8d1d1762) (w 0x25d403c8b0109d2 0x200c20a86a50026 0x41c208880f0172 0x2b043f842118706)) (q (w 0x2e84108423d931e 0x7460e887ee8513 0x2e405a87450451 0x38fa05ac1bd0b22) (w 0x89c3f987f91caa 0x1ff405a87cb063a 0x2e458e810503b6 0x2c740e885910fda)))))) (q (q (q (q (q (w 0x2bfc2d5846f0726 0xa24580843f0bfe 0x84440780b91006 0x3e9411e8afe816b) (w 0x200c10880b51342 0x116c10540b58172 0x2c042fb82b683a3 0x1154580420b8b46)) (q (w 0x2d440185a30416 0x10541c140b58172 0x84605c85a28417 0x1bc439b8d991f9d) (w 0x16440828f47038e 0x2d440480b9163a 0xe0c10587ef0ff2 0x28ec7e740b59442))) (q (q (w 0x41424287fd044f 0x2c0456d8449089e 0x200c7a38975163a 0x5b41c1820b0fde) (w 0x2d451085910172 0xfd42c887ec816b 0x8443fc880f016a 0x2e61c180b58812)) (q (w 0x8462d88c1b18bd 0x3b0211ecd0d0025 0xe0a105c8010416 0x323400942898812) (w 0xa660d080788523 0xa2610582890ff1 0xade3e980811161 0x96c6ca828b05d9)))) (q (q (q (w 0x1bdc38c86f50da6 0x37ec08580b48517 0x257c1848cfe816b 0x2e2165c07f12da) (w 0x182425e42d98216 0x102446b42f788b2 0xcb633380128617 0xd1626b85ad0caa)) (q (w 0x2e5a1abc40f1071 0x363c580436b8aa2 0xb6616c8d7e86eb 0x1aaa1c3ca1f1f55) (w 0x3c005806913ca 0x84e10980128717 0xd621d6ced3167d 0x238a1accfc11ea2))) (q (q (w 0x34a470643b99fb2 0x28c0ed8f16878f 0x328c051cf47165e 0x247c353891687cf) (w 0x3a0c216c4cb07f7 0x110e10587f8887b 0x114e3e781e70f95 0x114c0fe81eb0fdd)) (q (w 0x8c41168a7e83fb 0x1d9c46a4231845e 0x19ec59c445391b2 0x28c400944599806) (w 0x1196274801288c7 0x4a1a0c3410025 0x1984009446f8cf2 0x11f6331801288eb))))) (q (q (q (q (w 0x4a240c6650025 0x192c33f44838b62 0x12be4f280128917 0x4a258c6590025) (w 0x195c00944b38cba 0x131627080128977 0x13c2268c4e30025 0x13bc00944e18c96)) (q (w 0x1396276801289c7 0x4a1a8c64b06a1 0xd2400944e98cee 0x13b656d80128693) (w 0x4a277c64b0b69 0x2ec400944f19642 0x13d6601801289e7 0x4a281cbf90025))) (q (q (w 0x2cb40094509963e 0x14963258bd88a2b 0x4a299cc790025 0x192c5f4454792ea) (w 0x152e63880128a93 0x4a2b3c64b1825 0x1cc400945018a02 0x144632585108ad7)) (q (w 0x4a2c1c7ab0025 0x323c00945859926 0x9f613e80128b3f 0x2efa2d7cc630025) (w 0x317c00945b18c96 0x16e667080128b6b 0x4a2e1ca2f0025 0x317400945c78e66)))) (q (q (q (w 0x175664180128ba3 0x4a2ebcc490025 0x3634009434f869e 0x179e57d80128bbb) (w 0x4a2f4cb730025 0x2ce400945f39b72 0x181e3258eb48c0b 0x4a304cf290025)) (q (w 0x3bfc009461792c6 0x188662580128c37 0x31a2318c8a70025 0x39d4009463d8c96) (w 0x191676880128c83 0x4a32ac8830025 0x2c4c00946579936 0x141632585048cb3))) (q (q (w 0x4a32ecd110025 0x196c00943bd877a 0x198632586aa8cb7 0x2882251c4a30025) (w 0x26ec00946638c96 0x199e63580128ccb 0x4a335c64b0f81 0x2fc009407980f2)) (q (w 0x8161028012817f 0x4a2e5c5cb0025 0xd400943198632 0x3ae32580ea806b) (w 0x4a137c26f0025 0x7c00941a18342 0xdbe1b78012803f 0x4a1a3c3470025))))))) (q (q (q (q (q (q (w 0x2c7400946759b6a 0x3de32580f68cef 0xe42167c2cf0025 0xda400943918c96) (w 0xb5e16b801286d3 0x4a325cdff0025 0xa6400942118422 0xdd61ba80128533)) (q (w 0x4a1acc3590025 0x116400946799d02 0x116610a8a528027 0x73233dcecf1281) (w 0x89416c467f943e 0x11ce239863e8d0f 0x1a2641c840f1159 0x22b2345c6a51189))) (q (q (w 0x78c1ab468d93c6 0x22e42b1828e8d2f 0x158e1048b08851f 0x22e42af8077125d) (w 0xf0c2188c2d007e 0x5ac0d6892e8d37 0x205c616803f0d36 0x10c4207883903c6)) (q (w 0x1a221e1c1db0786 0x4a2344c1e90402 0x1a6e0ec80c900de 0x1a7e4568203182d) (w 0x1a5e40b86971169 0x77c3e988b91e2d 0x103c41c81dd0fea 0x1a5e0ed8697102e)))) (q (q (q (w 0x1fd2351ca4901a1 0x7dc3e981f318fe 0x1a5c45681fb116a 0x16920fbc8b9102e) (w 0x1a32061c55d0186 0x76c0b081291f1a 0x1a6c7c688ac8d1b 0x1a3407f81a31492)) (q (w 0x33c03b806f0186 0x7dc0ed88b90192 0x22b40938f8c8d1b 0x68c07d843110ba) (w 0x7dc03781db035a 0x1a6e2018a488d2f 0x1aae048809710b9 0x17c076802710b9))) (q (q (w 0x1b066b9855c8d63 0x76c068869b1961 0x3bac4ee469b83ee 0x3e34456869b017a) (w 0x4a442e80ed0d82 0x9c0b581f71172 0x2f634681db02c2 0x17c09f868b09d9)) (q (w 0x2f4007809100c6 0x1a340ed8161004e 0x1a6e6148f8c817b 0x7dc45c8a49115a) (w 0x1dc06186968d83 0x7dc0ed88b901a2 0x3fc36040c3817a 0x3ec35580c303ee))))) (q (q (q (q (w 0x2f60fb868d017a 0x30e0ed83bb0d45 0x5ec658836d05bd 0x11f20bdc15d082a) (w 0x5ec34d42df81e6 0x2f40fb81db1172 0xdb45e9468d915a 0x3440dd829b8536)) (q (w 0x22e46fa859914de 0x32234bc1f703b6 0x1a5c7c686c18d56 0x2f40ae81db0d1a) (w 0x5ec360468d915a 0x22e4346855d1f1a 0x22b405e81f703b6 0x3e3420a89dc82f7))) (q (q (w 0x22b40bd80770aba 0x30a0bdc1f71172 0x7dc0bd83b500ea 0x49c42e40c3817a) (w 0x4a40b180fb0346 0x7dc03780c303b6 0x1d41da88ad0d36 0x5ee05e81f71172)) (q (w 0x6ca0d1c2db080d 0x292461680c70d62 0x7dc0ed83bb0782 0xa6c06840c7829a) (w 0x3b46fa8cb114de 0x22e4094885d1f1a 0x22b40a681f703b6 0x31e05e817b018e)))) (q (q (q (w 0x17c09f86a509d9 0x31c007809100c6 0x76c06488c5004e 0x5ec06440c782f6) (w 0x3fbc1e4429b83b6 0xa6c3558f8d1bea 0x5ec05e88b9083e 0x31c0b180fb027a)) (q (w 0x2f60fb80c303b6 0x4f405e86a31159 0x76c061817b018e 0x3e3409585dc817b) (w 0x22e461686a5115a 0x1ea061c1f7118a 0x3ec223885d00c2 0x76c45c81b30202))) (q (q (w 0x30c62b407b83ee 0x5940da80c3924a 0x3e34355812101f6 0x1ec61688ad0792) (w 0x7dc0ed88b904a2 0x484061816480f7 0x100c4568f8d0d56 0x3fc65881b506da)) (q (w 0x76c45c807b17a6 0x60c42e407b83ee 0x1040fb807b00be 0x2ec060803f0072) (w 0x3ec086407b817a 0x22b47c686ab06be 0x22e445a807b0786 0xe402081f703b6)))))) (q (q (q (q (q (w 0x30a405e80bb0182 0x7da03dc1f71172 0x261205dc8b91852 0x7640a581290b26) (w 0x30b44568f8d06be 0x1040fb81db1172 0x1ec05e803f0072 0xe3c09440c18176)) (q (w 0x76c1af81d90296 0x1ec05e803903ee 0x164c0fb407b8182 0x30e05e80411172) (w 0x3fc0ac8a490861 0x10c2063c1f703b6 0x6ec03a80c5076a 0x3e3445680c70186))) (q (q (w 0x2f405d80c100f6 0x305a03dc1f703b6 0x76c207883903da 0x76c34f807b0fa6) (w 0x165a05dc07b0fa6 0x5e410188b51b56 0x1f4c0fb88b9115a 0x27205ec0bb00f6)) (q (w 0x7b41ab40c18b32 0x22e405d80c1116a 0x2f40fb807b0fa6 0x1ec34487f480f7) (w 0x76c0fb8b09116a 0x22b4769815e80f7 0x17ec2778b8a8177 0x67a05ec5b1047e)))) (q (q (q (w 0x16444ee8d610922 0x87c7b78c348183 0x1ec52088388187 0x308444640c581f2) (w 0x682040c0830102 0x112c26b88bb15c6 0x22e407c80c517c6 0x20e41c868b0a5a)) (q (w 0x20c577848d0ca9 0x3ab2041c68b1172 0x1a2c2c884651a82 0x10fc26b8b3a818b) (w 0x31407c856d17c6 0x230c3fa80830c8a 0x20e434585911162 0x30470487d30ac6))) (q (q (w 0x22c470487d30102 0x32ec14780818182 0x20e45c82091bea 0x371445683931331) (w 0x159423783bd1bf6 0xbe4149835917a6 0x389c7e085df0c92 0x22e4224844b1176)) (q (w 0x3e431c883900f6 0x31e2c885a2818b 0x17fc1b8410d8aa2 0x4863a68bc505e6) (w 0x2c2410c8081018d 0x12142c88d608103 0x1bdc3ac89dd096a 0x37ec3e9807b1f56))))) (q (q (q (q (w 0x4340628b090432 0x382415b868b0102 0x20e45880831072 0x154457c826d033d) (w 0x22e404080830242 0x2d82040cb09043e 0x1f4c04088bf0182 0x2fec5fb40819c12)) (q (w 0x3061918f308107 0x3161dd83c10021 0x148a063c12f10e9 0x4360648b4308fe) (w 0x239a090c2010501 0x48622181211a6e 0x18fa094cec31089 0x3664183873d0f42))) (q (q (w 0x190407785dc82b3 0x13ca077c5850522 0x59628084650aa2 0x3bc148865b0ba1) (w 0x358c0cf41799172 0x2bf45bf85c710ba 0x3bc148834908ca 0x2924115417b9172)) (q (w 0x9415b80c90196 0x41403e852b15e2 0x20e403d81c70392 0x16843ba818f0de2) (w 0x12b42e384a30a5a 0x6240c9859b0b5e 0x1ec279817b02da 0x22e4077859f08ca)))) (q (q (q (w 0x22d428485810b3a 0x64c2d785c702ca 0x13ca012c8b901de 0x94232850902f6) (w 0x2dac576402582f2 0x22b2065c59d0ade 0x231403d8409075a 0x1ec0e386f10e6e)) (q (w 0x4bc06588b50aa2 0x16cc230852b020a 0x2e8c244848d1162 0x1954012843f088a) (w 0x205c2e3857b02da 0x119454a88391a82 0x120c5328b3a8197 0x22344e98e3e82f3))) (q (q (w 0x16cc24884131162 0x9403d810502f2 0x205c29682d70caa 0x119454a88391a82) (w 0x22e40658aef116a 0x30445a540cb8b8e 0x11244588413111a 0x20e4065852b15e2)) (q (w 0x1954242807b152a 0x2774232857b02da 0x111c2468eac8197 0x19dc23e84770a16) (w 0x17cc07680f30a56 0x15ec03380cb10ba 0x19e23288b90caa 0x22e40338ae1158d))))))))) (q (q (q (q (q (q (q (q (w 0x300405d40cb9162 0x13340e5804f0fa6 0x269408287f5038e 0x12941a785dd16fe) (w 0x22bc42d88b70aea 0x1df437386fb0e82 0x22e457088b50b42 0x19c2c0852d00f6)) (q (w 0x277420a88391162 0x30447c240bb8196 0x2ec276816d0392 0x1bec4ee84151072) (w 0x2b8445a85a10efa 0x1604296807b1172 0x4cc08940bb80ce 0x124c2ee823b020a))) (q (q (w 0x1df437d80250aea 0x22e457088b50b42 0x19c2c0852d00f6 0x32e16b807d0176) (w 0x72411d818b1071 0x32c276816d1396 0x9416a807d05ae 0x22d42d0877d0df6)) (q (w 0x14b403d88b915c2 0x19e05d80670b02 0x2db42d98c251591 0x19dc2e3802508ca) (w 0x358c4ee40bb80ce 0x19dc2e380ed10ba 0x2772065c46500ce 0x20e451d888d0826)))) (q (q (q (w 0x121424b823b0266 0x9403d80cb09da 0x4142a384490b8e 0x2ec45880670cee) (w 0x16b43c54025833e 0x2ee3ca8bf480cf 0x2192065c2830cc1 0xd0c487411384fe)) (q (w 0x5ee1cf842482f3 0x6d65c88f0b047d 0x6360c5818d10c1 0x7de3c083eb11ed) (w 0xaba104c2b302f5 0x16446a04219859a 0x17041ed861c8457 0x1a9c33289490b8a))) (q (q (w 0x93c4458ef9014e 0x2d32053c25304aa 0x93e0538b2f013a 0x254129ce1110e9) (w 0x7bc4784255906e 0xa06565842684ff 0x13407882c5027d 0x21347d687e2851f)) (q (w 0x1a9c16587ea8537 0x3c7c4b942b3833e 0x7dc3c088c6856f 0x984184892683ef) (w 0x258445e87e312ae 0xa3c2908b2285ab 0xa3e14784650cc2 0x75e14781d70979))))) (q (q (q (q (w 0x1124290851d01f1 0x5216dc4d7020a 0xa3c0788237082a 0x124c0eb4015858a) (w 0x61c2bf4015802a 0x5429140f18926 0xa3e52888dc83af 0x11f200ac01501e1)) (q (w 0x52c07f868303fe 0x3c60dc81b30a1e 0x2aa402f80730191 0x29c4d28553042e) (w 0xc8e2a98aa883ff 0xc8c1a1c325125d 0x6cc20184050022 0x5544d2807303fe))) (q (q (w 0x4ec10b813f029e 0x29c00a840b0012 0x2aa40538bc4829f 0x540a78045007e) (w 0x11620580090276 0xdda0aac0a71839 0x7fe2a383510916 0x1c4037840d065d)) (q (w 0x11477981550366 0x2409d821702a6 0x312022c0a70816 0x85c022816b1622) (w 0x53c20580090276 0x125c6894045814e 0xb4c76c80af00d6 0x85c218831100e2)))) (q (q (q (w 0x1745f580f082a7 0x102c23284ed0812 0x1024303405d842e 0x4414f805d01e3) (w 0x85c0a6843101fe 0x169c554405d814e 0x4fc0a9805c85a7 0x1140a6814f002a)) (q (w 0x17620580090276 0x303424782c100d5 0x53c10b82d280d7 0x6c4004813b002a) (w 0xd0c02e840b008a 0x52c02e8155035a 0x102c004813b008a 0x17605380d8808b))) (q (q (w 0x5aa022c1870089 0x26942238b970a0e 0x61c03540d9814e 0x1cc66e80af10ee) (w 0x17e430182a301b2 0xf0419384091ace 0x1ae20682170496 0x1cc057c1870365)) (q (w 0x240498b77134a 0x6ea049c0a701fe 0x2ddc4d2892b00e6 0x29c07f80090092) (w 0x5ac23d81fe8093 0x27c402484410aae 0xc8400880ff0126 0x102c77984090656)))))) (q (q (q (q (q (w 0x460538155042e 0x5340628071015d 0x11403581550022 0x4fc09d8217002a) (w 0x46053840b0012 0x560538b7f1a39 0x1622022cc1b0cc1 0x12342a44049814e)) (q (w 0x904770406b888a 0x1ce053844680e3 0x2782049c0a71349 0x29c57740d9814e) (w 0x5360538a748297 0x320a7c0a709e9 0x29c292400d814e 0x5560538b7e82a7))) (q (q (w 0x157a0b5c0a70b25 0x29c28841b1814e 0x7fe0538c968367 0x2bda10bc0a71025) (w 0x29c2da4241814e 0xb060538c608547 0x1772169c0a71ac9 0x29c2f34311814e)) (q (w 0xc8e0538c288643 0x1822193c0a71be9 0x29c61e432f814e 0xd260538d768687) (w 0x2c021a8c0a70cad 0x29c6ac4357814e 0xd7e0538d1686b3 0x31fa1b6c0a70e99)))) (q (q (q (w 0x29c74b4371814e 0xe3e0538e0a86ef 0x3e921d6c0a71ab9 0x29c35c43b5814e) (w 0x9b6053826c877b 0x682075c0a701d5 0x29c1b741a1814e 0xf0e0538d3e86df)) (q (w 0xdd2141c0a70505 0x29c14c4375814e 0xf260538df28533 0x842009c0a70025) (w 0x29c04e4211814e 0x30e05380c2813b 0x3ba062c0a70189 0x29c57040ef814e))) (q (q (w 0x29e05380ca87d7 0x1092010c1110041 0x147c65f40cb9772 0x23ec08e89d68223) (w 0x111e20a883e880f 0x11de3ad846f9b22 0x74223ec6a71215 0x1226637847f82aa)) (q (w 0x6de0b58183036d 0x104c245c6a91191 0x2b5c0d0448f9216 0x1aa448544f58906) (w 0x20740f188fc8a03 0x23ec0b583571306 0x1f425b89c508a2 0x10cc2488aa30afa))))) (q (q (q (q (w 0x141e23e8903086e 0x1744039850d0531 0xa6624185031836 0xa64281c6a51215) (w 0x1cd2285c47d1206 0x141c31e81911aaa 0x1404464847d1206 0x1dac3ac8d9111f2)) (q (w 0x142c47d811d13ae 0x10d4219848f1126 0x145461980728a0f 0x2df46ca833104b2) (w 0x238456b8909073e 0x141c20484830642 0x1cbc3ac8d9111f2 0x4744eb876f0ed6))) (q (q (w 0x1404464850b11f6 0x10d4219848f1126 0xc8623e890306f2 0x3cc2784507888e) (w 0x1242dc80730696 0x20c0148d4f04a2 0x106c283848306f2 0xc8441f847d1206)) (q (w 0x17e452c865c8053 0x18bc24185b9042e 0x221c26882708093 0x14cc024824d0026) (w 0x106c014862d0342 0x120c190883f06f2 0xa6356847d1206 0x20fc01484151191)))) (q (q (q (w 0x2abc0b540298642 0x12623284911382 0xb4a041c5011191 0x272c15f819501da) (w 0x11940248ac91382 0x2a8c23788f88093 0x9c621a843300fa 0x19dc47d811d088d)) (q (w 0x3734311828309de 0xbbc47c82a70922 0x1d6c21a8271096a 0x20c1bf81050f1a) (w 0x174c3c786d90e5e 0x224c13084330872 0x9c60148901091e 0x1e3c36c8db305dd))) (q (q (w 0x10e421982610ba6 0x224a190c0291202 0x1e32190c3210826 0x224c13085d308ee) (w 0x10cc19088f90826 0xa44808439086a 0x1d6c21a846e8643 0x224c13085d30f1a)) (q (w 0xa448084330872 0x17fc27480728053 0x242c350869d0d4a 0xe7448487fb0362) (w 0xe4c20488e1073e 0xc8415388f91b9a 0x20c20982710052 0xa423e89028053))))))) (q (q (q (q (q (q (w 0x10e42198a9c8053 0xdfc0e0844684e3 0xa4482830705da 0xc9c47e41c1873e) (w 0x238441f8d3b03de 0x74447c432183b6 0x10d42198d91080e 0x9c44808a1b0eaa)) (q (w 0x17a2203c44712fa 0xf741ef832d0aee 0xc4447d441b8906 0x23c51d8983020a) (w 0x10cc20d8aa311f2 0x23ea20dc437086a 0x260c2ec80b308b6 0x106c03e8aa51956))) (q (q (w 0xde421b84330642 0x11f44818483107e 0x106e20a85031126 0xe541cd82c914bd) (w 0x27441908429084e 0x9c43c787410db2 0x23fc20a841b1202 0xc1c1e5800310ce)) (q (w 0x11f4014890511c2 0x7044ea42719126 0x1e3c3a086d90e5e 0x10e421982610ece) (w 0xc861cf8029120a 0xd9431f879f0d1d 0x96c32e86c90bc6 0x241443388ff04b2)))) (q (q (q (w 0xa4c645425b8052 0x178c3ec865d110e 0x1f43d0863f016e 0xde40e082ed0e56) (w 0x120c0148905060e 0x2404231862503b6 0x134a0e0c8930642 0x1b4c3ce837b0bda)) (q (w 0x96c0e08717134e 0x118c15786250e12 0x219c47f82a70592 0xc1c1e580050006) (w 0x24041cf8029120a 0xe44989030642 0x221c3fd82951d1d 0x178c29681430cba))) (q (q (w 0x11d4334868f0d22 0xdfc1bd81050662 0x266c0ed848306f2 0x1afc48540058da6) (w 0x1412c865d0bc6 0x1c5c4d3899b0f3a 0x1fea0e0c029120a 0xcc40b4837d0286)) (q (w 0x14b4302847505b6 0x285434786930cd2 0x120c1bc899b0da6 0x33c3ec414383b6) (w 0x350c172829f016e 0xbac12c807d0cba 0xc1c00181c105d2 0x120c1cf8029120a))))) (q (q (q (q (w 0x224c48483211202 0x50a001c1db1206 0x197415085e305ca 0x1cec0028259047a) (w 0x241418380030846 0x2404241839f0052 0x240c44989090642 0x18fc359890a8007)) (q (w 0x242401489050d1e 0x33140d08406800b 0x197412c8569054e 0x266c3d080050bc6) (w 0x1cdc39d873d134e 0x240424180030852 0x9c4484839f0642 0xa448288e1060e))) (q (q (w 0x140c449847d1206 0xa9c66240038812 0xe0018082800b 0xa014c4831885) (w 0x138c5644003891e 0x123454d408384de 0x242c208848a816f 0x842001c003115e)) (q (w 0x50e29980cf89ea 0x27120e0c3570b45 0xdc47a342118692 0x6f420f8b091e82) (w 0x12542e1425b83b6 0x350c3058031046a 0xc624186370496 0x9c63fe8fd71219)))) (q (q (q (w 0x222c149c67d00e5 0x13bc3008e3d1836 0x396411f869d0d42 0xa7e35286070cc2) (w 0x27e40a685f70bbd 0xa865c2846116f6 0x49422a83570cf5 0x2ad427582410a46)) (q (w 0x3222120c52d0322 0x7240e286f50c9a 0x2b7c15a816d1e22 0x3c8c33d83a50b1e) (w 0x1a9442a86070cc2 0x2a5c7ad42db8cc6 0x247c2e482db146e 0x178c352852d03a2))) (q (q (w 0x1b4c5db868e85b7 0x29478842e99336 0xba437a81cb03b6 0x17ec791867b074a) (w 0x178c04782db00e6 0x4bc2ef80fd0cc6 0x215446281050826 0x2e545bd84df13f2)) (q (w 0x280c5c2846110f6 0x14b40e8891f0c0e 0x3dc1f142db8d4a 0x104431b825114c6) (w 0x198430f84ab0c0e 0x3dc208802281ef 0x137c255807308aa 0x125c6b18c2b0c3e)))))) (q (q (q (q (q (w 0x181c16d82bd0326 0x3d6a16dc52d0cc2 0x54c22a8f2106ae 0x2ad427582410a46) (w 0x181c0e8891f05b6 0x119a120c52d0d4a 0xbe01785210722 0xb6e0398adf1eb5)) (q (w 0xc86352866109be 0xbc591891f0a46 0x904790852d0d4a 0x1ee41f8402f8cc2) (w 0x4dc09788550cc6 0x1a9446286071406 0x8ac78843499e42 0x112424289411476))) (q (q (w 0x15fc33188550996 0x13ac09281330a46 0x10fc314891f0692 0x3c842968105005e) (w 0x13bc20980fd04c2 0x9044af86070cc2 0x149a017c6a5118a 0x105430343498a5a)) (q (w 0x14a422b82da880f 0xd2426f8f210a5a 0x247a16dc6a50cc2 0x13ac50182db148a) (w 0x1a94296802f0692 0x1fac01c8f36805f 0x7241db880f03b6 0xbba16dc831094e)))) (q (q (q (w 0xb6c37b8719000a 0x13bc2968661088a 0x1a94120895f04c2 0x355448f808f1716) (w 0x13bc20980fd0d4a 0x2bd430386610482 0x6440c4816d0a5a 0x1a94303818f10aa)) (q (w 0x178c7298d4c800b 0x3c4456e85cf1426 0x19fc33186f50ca2 0x14082812f039a) (w 0x21546aa891f011e 0x6240c8818f1406 0x3f4130802f02da 0x181c3308f210826))) (q (q (w 0x2314120895f0a5a 0xe4c14f40058d4a 0xd7c5cc402f9e46 0x14b4294429f83b6) (w 0x1cc26f852685b7 0x13bc60d82db08ae 0xb6e330852d0482 0xfc40f3839d1425)) (q (w 0x198c42a891f0693 0x9c09781371546 0x3f413082db020a 0x257c3038a030826) (w 0x198400286a5118a 0xd2442a40278482 0x41409281330cc6 0x6442758391123e))))) (q (q (q (q (w 0x98416986a50c0e 0x198460d86a512be 0x13ac55a824109de 0x140138fcf0c0e) (w 0x6bc35288c50c0e 0x90427786070cc2 0x1b42002c6070822 0x123403940278602)) (q (w 0x9062088606835f 0x366a16dc4130c0d 0xd260f383cf1302 0x1bc43aa834d1c7d) (w 0x5ec017434d811e 0x12141a68737084a 0x247c1a4880f0126 0x123412088c50922))) (q (q (w 0x2502017c6a50cc2 0xa7c0f783919612 0x23dc42a802f03b6 0x1a943038409082a) (w 0xb6c07e8661091a 0x7bc12d8940805f 0x181c35283f10d4a 0x1cdc6cc83f084b7)) (q (w 0x132c4a0814b069a 0x1234242860704b6 0x3f43528491123e 0xf940178f2105b6) (w 0x181c3528f750cc2 0x19344cd8a98805f 0xf3c0e2825b8dea 0x3aac3318f23011e)))) (q (q (q (w 0x52c049815501fa 0x15dc5018b850826 0x140b681890322 0x125c2468241118a) (w 0x21543308491123e 0x7163528607082a 0xa7e5c284a10299 0x32040ffc4eb03fd)) (q (w 0x203c049829f1406 0x23dc198808f111e 0xb6c20483e301fa 0xbc20a8855038a) (w 0x123424b8491123e 0x90446286070cc2 0x9dc277402f8d4a 0x137c039862301ee))) (q (q (w 0x19840c98d631856 0x716303802f0482 0x3dc0e58bf11e45 0x102447b81e7017a) (w 0x181c35286610afa 0x8c73542778cc6 0x188c47b84ef073a 0x231430386610812)) (q (w 0x3c4437887370d4a 0x9dc0b681891fb6 0x4dc07e8855011e 0x198c48f81050826) (w 0x115c2508aa30a52 0x2e1479f84df00e6 0x90400281c51406 0xbc55686610d4a)))))))) (q (q (q (q (q (q (w 0x96c1d840238c0e 0x63c4188855094e 0x181c352816d0312 0x21545f883ce831f) (w 0x105407e820101ee 0x15f4204841311ee 0x198c791818f0afe 0x24c0aa891f1282)) (q (w 0x1401180a70296 0xbc3528241118a 0x329c40740238c0e 0x3d6c5d08f23031e) (w 0x15f45018d55123e 0x37442558f211856 0x1a9412088c5000a 0xbc55686610c3e))) (q (q (w 0x1c9a011c0230c0e 0x7a44d585a10c9a 0x2cf2017c3a50216 0x247c04783cf04b6) (w 0x164479f8f110982 0xe9401789410296 0x160415c80fd000a 0x198c08584570afa)) (q (w 0x15fc26f80730942 0x181c15e8aad046e 0x90446280230cc2 0xbe352840710aa) (w 0xbc79185550179 0x15fc2be84df00e6 0x181c1ef86610c0e 0xf7c303402f8046)))) (q (q (q (w 0x3c82053c57d0046 0x29dc48f843f0642 0x8dc5c285731e7e 0x181c15e86a5155a) (w 0xbc05380230cc2 0x306c28284ee814f 0x2ab411b8b85014e 0x8c3308607057a)) (q (w 0x3ac2be40a7805e 0x198460d84ef07be 0x38da05ec43f0c0e 0x250405e8f211aaa) (w 0x2ab411b80a70366 0x198430382bd0d4a 0x1eca017c02f0046 0xbbc39487170c9a))) (q (q (w 0x23140028f77073e 0xae407e82a70482 0x3c8c33086070046 0x1a9407888f7005e) (w 0xbe43238ae4814f 0x1eec36c8f7705d6 0x17842f186150d26 0x9844af84610bbe)) (q (w 0xa9c00280a704b2 0x2ab411b82b901fa 0x8c3308607057a 0x231407888f7073e) (w 0xbc79186a50482 0x146aa891e800b 0xaf43528aad046e 0x1633086070046))))) (q (q (q (q (w 0x18642678e9f1e41 0x247c30380231812 0x1fac33080050922 0xbe30384090d4a) (w 0x203c4af80930541 0x1bec17783cf04c2 0x29e48f808f0db2 0x96413085e112bd)) (q (w 0x42c06c880e817b 0x12d422480bd0f5a 0x132c79080a70eba 0xaf41538241118a) (w 0x23c30c848d090a 0x181c01182b901fa 0x19840028491123e 0x7bc1f840a78d4a))) (q (q (w 0x29e3528607014e 0x79c7888dd911ed 0x112405e40d9837a 0x36405ec7ad1476) (w 0x25041b88663016a 0x904462802f014e 0x6f430c8485054e 0x8c15c80fd011e)) (q (w 0x14248891f0c0e 0x2f2017c6a50cc2 0x3644a040a7811e 0x29e08580a703d2) (w 0x29c4078d9d05a5 0xbc5018ab509d6 0xaf41538241118a 0x121430382b901fa)))) (q (q (q (w 0x247c0118619091a 0x1a9433080050922 0x4dc0998a02800b 0x181c0028f748047) (w 0x124427640058d4a 0x29e0a682d2805f 0xe046ca804f0be1 0x1bec3978ba518a6)) (q (w 0x79441e40bd8006 0x3660fe87f90fae 0x20c2078c4830b71 0x76c0f982010722) (w 0x21540f4839081ef 0x3dc47b81db081e 0x5342078f10829b 0x1faa07bc0f711ee))) (q (q (w 0x7a40f2894100ba 0x52a0a6c8551e22 0x52e232807915c6 0x120c32e8a8508e9) (w 0xdfc198825900d2 0x63e369899b06fa 0x118411c81931dc1 0x1194188852b01e6)) (q (w 0x6845ff41b380d2 0x119429541c580e6 0x131429341e588c2 0xa420e2c1a1038a) (w 0x33142eb831117ca 0x71624181e5038a 0x28b20fec415109d 0x8f2120c1250ab2)))))) (w 0xb60f2802d08c2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1761395),(3,14647012050793696149510),(6,98967590600839),(8,7121154867514808877195),(9,9150643533480057020530),(10,616559127075475008566062153874),(12,460550267830307604527801688089),(13,589388002770738417019819339684221330645021),(14,277330306792439746886575341625),(15,1058451475145834560),(16,11437526309087280939033),(17,968361341193633916),(18,118209714733110),(19,1012665177679242374300905603106),(20,8671010159969348993138),(22,1058472920454586482),(23,1058464123824849010),(24,2765619115073187683853327991137435515696070770),(25,2039994),(26,9187537018878160076914),(27,12618117929805699014681),(30,65287861012938631364616327),(33,75264635128894884081246356),(34,132506319429747),(35,846820507706706249576388157522),(36,72846451569883783086981234),(38,1695927),(40,747805852612901954708832616486),(44,75264118786715991558070319),(45,127004197232670),(46,123709487816849),(50,36574175493948582075613232),(51,108208048433061136637419590),(52,1917106),(53,1058466873074098291),(54,15705309280),(56,1917109),(57,14228750536),(60,1058466873208397938),(61,12214255649),(64,123707273224246),(65,1058472919917813874),(67,8276094665860160089353458796740640),(73,119311441690777),(76,8855301933380123099169),(78,123708749914265),(81,1013415479879106593),(82,123709554950301),(83,995413728840712342),(84,511841506800300719987525046715560516452374),(85,129206509232287),(87,6936696433976766726283),(88,4464548965583463874585),(90,557129541675814602756499693591),(91,8670987640871700512906),(92,123709487775768),(93,1000369195234265582234898202696),(94,71946777681972486200700469567958466566),(95,6862796847897752903769),(96,8892109854235006476424),(97,123709488111773),(98,869296444452053131),(99,67707778687504694805348448),(101,8296297847301297351307029624668192),(103,8892389116448593330290),(106,708186330525489717430808944659),(107,16644915320),(108,864778000075456545),(111,103375628089503363965288518),(113,129206509035667),(115,10469466140),(116,12483526684),(117,9187564043225978699891),(119,1017931725769457778),(120,9150643533478043730034),(122,1035928528602734689),(123,8321769497),(124,14362787926),(126,1425454),(129,257522661221303457866307723295),(131,15704719384),(134,532377692914555063382530179212),(136,1035947225468428422),(137,58034195383254618657792033),(144,1008911880117485601),(145,1008911879848984609),(147,5903674260600472608903),(148,8264852999535111446558),(154,1035946125621125267),(158,7969808679346279465096),(161,75264524660127114517135474),(162,1916979),(164,255044967790932804961032200217),(165,1058469622255902834),(166,968360789625020441),(167,9150643533480191475826),(169,9187564043225978830963),(170,136903762043084),(172,34156139369243294849949728),(173,544759208005242478348265988236),(175,239478555724302879372056982676053456799775627191435274),(178,1017937225408241778),(179,124528251295933721028591641),(181,14832697501),(184,103367622153040725921095702),(188,8265105228602035347534),(189,11806461178467179749408),(190,716158662482206859),(192,549912921612689062071761653171611609776142),(194,48362825760364177378099336),(198,837756952268292154),(199,127247965455200005283831830),(204,932353986195079307),(206,39881505337821465426856402930716893210),(207,15704965174),(208,1058472920589369458),(209,864795044787683505),(211,128658296512614),(212,1950076232918024206),(213,6973661979718022447240),(215,129206845006024),(216,136903761952921),(217,1053969320827338866),(218,75264524642109967228846195),(219,7379544394185233825939),(224,15101264072),(226,1058472920454709362),(231,62476231120297846563851675032787419202),(232,127008090284239),(233,8782530966338704681682979587874833),(235,972895730905170071),(250,123708548587673),(251,105565599793213),(252,1008911880117420065),(254,131953945608222),(255,118207835979923),(258,1058464120469282930),(260,299610809352780439751368302624),(261,1008889883777048600),(263,7600923336368410181665),(264,8671010169867034353871),(265,8486470661086043594866),(267,98968060395688),(268,10994750418568285085706),(269,3813551096499689358700880822673548),(272,869298093518168209),(275,56520196985852417506795542),(277,123709152518301),(280,247723820377620494),(282,91819019944070),(283,94018043199622),(284,98416089710726),(285,124804368777350),(286,1058472919313989746),(287,1121528812863561843),(288,136903627317395),(289,13825949774),(290,92918531571846),(291,95117554827398),(292,99515601338502),(295,8301953654365170565153),(297,67706930159792552986853409),(298,554659706595276793534137548833),(299,194621209395299),(305,12483428368),(307,7261830577983853547571568783458310),(308,36574286124867380379582496),(309,10847144912192706764806),(310,9187564045424532250829),(311,1058472916428152946),(312,708166387603330048300157231130),(313,132506856521931),(314,123709487783969),(317,9150449851754554531870),(318,9187577556224219463794),(319,8855301908088200896543),(320,96722920790031218923503648),(321,129207180583116),(322,2271889873847502041422045460684834),(323,60149335686491133622616095),(324,123155503128600),(325,86743637538542289527496718),(326,19647258430245742634549270),(327,886440028391846142643997720614),(328,124259243802738),(329,1121531011081502901),(332,1085496718316462194),(333,708172430461504676964849680406),(337,71032915275520298536501362),(342,2170465435547780508135207559380998),(343,10994736881380184383498),(344,1035913683047817277),(345,39881586526902160187205011775408037910),(346,1058466872469971101),(347,1117015867252506713),(349,123709555220633),(351,8892389103253648261258),(352,121510599155912),(353,37222278495847171376844260680000602142),(354,13892771975),(357,4868347794773201938262183125368849),(359,9150602992287317287026),(360,9150296712871999447073),(361,995413729243398294),(362,39881586526902160187200508175780667414),(363,118207097659506),(364,1013393482733314071),(365,1433715),(366,131956429406394),(367,1098993768202395762),(368,10552379826725038841878),(369,9150422813659485626426),(370,136355549880457),(372,127243907144476693860114454),(376,12618482758210296528918),(377,136905372663977),(378,1080993118353596621),(379,9150670556728431075470),(389,128655813328954),(391,55315034689386229911437448),(392,118207835979890),(393,13023964330318157512736),(394,569514684613642303519270297682),(395,123708548259985),(396,134152969150578),(397,132506721984687),(398,132506721837201),(401,123705595469969),(403,136904298463389),(406,124258908258418),(407,71032878418061497892143218),(409,968389382498607239),(413,11289920815357093109778),(414,1117015867252736089),(415,8117513250619136376978),(416,102816485367922),(417,111064097464474),(418,97863179329587),(419,38386042735230309766337391595998986354),(420,23878683284364725808521241),(421,837769598330101906),(423,128107534303346),(424,8523368657785053610098),(427,15101305032),(428,1013431426757615773),(429,7637861873705840361526),(431,123709488201888),(432,931043344219167655751412547668),(433,8892109852585470599183),(435,1523813),(436,9187514494833447780466),(437,75264118786712700272099528),(438,15100780697),(439,75264155635162102235725938),(440,15100747921),(441,121508719665298),(442,1049462423068270706),(443,98967926169768),(449,12483493912),(450,299605367821352953635194265625),(451,195611150781955346336275677201),(452,4612122915974116999197),(453,15705006227),(455,136904298438801),(470,98967590600871),(471,2434136757675242939008448914014232),(473,103972048137830297382748184),(474,9187564042676491378888),(476,7600923335263932129311),(478,113812876533899),(481,15100805273),(483,8301935639966459764766),(484,136904298823840),(487,86441110935733452277014553),(496,1058472916629209118),(499,105563720744993),(501,123709890961623),(507,2515266397298923014271456770277404),(508,9150449853955188408377),(509,15705161806),(511,1008911880251703329),(512,299616551934913580619228512281),(515,1302643),(528,34712057819312087065511462699363766470859855093794),(533,131953878376527),(534,128656685801569),(541,15033909344),(542,131957100494945),(545,1008911879848075288),(550,61057616682885269330567226),(553,886437612163849164542370693178),(556,61963241226527355190780044),(559,9187564043226314096814),(561,1062978720179241074),(562,14430134386),(566,255041945144283810672975011862),(569,61146921975065661993044060364001869858),(575,1121523315238363340),(576,1099002567986659442),(577,129208120270962),(579,1486246156249423882),(580,1121528813870309583),(588,8265006138415116664865),(592,118210990121095),(593,1121514514984001650),(595,10551785325185745502233),(596,7564079388915934544008),(599,842271545871089778),(600,134705409581170),(601,124808731189362),(604,968389382498762887),(605,134705409843314),(612,1121530463808970968),(616,14295916658),(622,1522279351851835410),(624,963886882650996851),(625,14161174642),(626,118211661160562),(627,123709823361177),(628,136905641074802),(630,118211057238130),(631,15436898419),(632,124259109388402),(633,1117016966630621298),(634,8892389116448593272946),(637,8264852999535111446559),(638,871584749322576784880501506073),(642,9187564043225643245683),(644,124259646742642),(650,124259109585010),(665,75264524660127114651353202),(672,123314123386405014953541657),(673,277330306866150144393750085666),(675,118761685827698),(677,111063224967282),(689,15100797085),(691,1058469621853167731),(692,11142342363015744405542),(693,972895730905194610),(705,120956816351346),(707,122408351372412926619615298),(719,124259243827314),(729,15705358563),(731,9150422813657874776121),(732,1117016964482875506),(735,61355900246275644908060686),(737,71032952232058840738758770),(739,118761685311602),(741,1017931725836279922),(744,134155586953330),(746,8338874179505261527154),(748,8523413684433464967302),(756,1058472919582457970),(759,13282160193960348811304),(761,120958829617266),(771,1523827),(776,126459072602254),(779,8855495612355704995954),(781,968361341126533234),(784,124257096065138),(787,2535581007851665260734022372622370),(789,1639378441399517228),(792,1116972981198831730),(793,309519768837001462063827255318),(794,103375628089502813068115986),(797,13097638680886774136866),(805,71032915262005098922950770),(810,120960709116018),(812,1042382087290659613793833115686),(814,1058473471284396146),(815,9150593972440189042721),(816,1917043),(817,10201489432),(819,1121520566325100658),(821,963881381267652723),(822,1080993118353596618),(825,1292558934397468686),(826,1013428123927109746),(827,118761685434482),(828,1121515066619011186),(831,16624574865262352122691598),(832,2398346971400487747601),(833,136355885252788),(835,8301904116411758010391),(837,12214755382),(865,14351864145614343323654),(866,13892698251),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,3449143),(874,1400676665629884454),(876,3547439),(882,3449113),(883,3547417),(885,163425615864559321056148537350),(886,34457485285851971472023562),(888,3383583),(892,9150666030035837517881),(893,3547423),(894,14499591230488700059682),(895,14647165183078376472610),(896,64986551913254707258335368),(898,3186983),(899,120960171851915),(900,3186987),(901,8265069173412978876431),(906,19647258394225192691089440),(908,3481903),(911,3186995),(912,8855364983772758269967),(919,3547447),(928,3547457),(931,3318105),(932,14942313105852063088706),(933,15052993570294320398402),(935,3187019),(938,3383631),(940,3481935),(943,3187027),(945,711649014735487006),(947,13208413754460270772294),(948,61056435924611024069853206),(950,132506923385005),(956,3514721),(957,1121523315976634537),(959,1080944184179867760),(973,1116972981198831736),(976,3481969),(977,4316799350066922192914),(980,12618036865563303231567),(982,14206428078128464511811598),(986,1121514518809747640),(987,19647258389713345988214801),(988,34154552728566677006180377),(991,123709488177312),(996,23878683279857277890461727),(1000,1040449725315375251),(1040,34155069282443334821085215),(1044,1058470170803470504),(1051,1008911880251637793),(1068,129758144356491),(1072,837749804301860922),(1076,11806208973589243494429),(1078,7600716159789227188321),(1080,14315123807345938333762),(1082,1008886590141939808),(1087,972895730300870791),(1091,8560329705972183711912),(1093,98967590600828),(1095,2398324455051618361358),(1096,9187564042676491460815),(1100,1121523315305160857),(1102,1085494518957547689),(1104,34155069282441684479819793),(1105,8855473096552094556231),(1161,9187406391946964574286),(1169,36572404367797585294180384),(1171,14508844000472858901004305),(1172,11437274089914821189654),(1178,1008905284121591904),(1211,1080969473349263407),(1214,3383655),(1215,2941249),(1216,2629919),(1217,26297162157928485549760526),(1220,7416487435122425118868),(1222,9150621011627119288416),(1227,2941215),(1228,19647110820264355939139598),(1229,3449209),(1230,299615645461891771489036132384),(1235,3383599),(1237,36574286124867380446691360),(1239,2892063),(1240,36574286156372784414244886),(1241,15100780577),(1242,36573843430029008950460454),(1243,36574286196931022469922886),(1244,1080950781651984414),(1246,10552235715936553009183),(1247,3481959),(1248,129207381934287),(1249,15772278855),(1250,127008023109834),(1253,13892804747),(1255,15033327712),(1256,11142297321521979711530),(1258,11806425149669892284448),(1260,13892698183),(1262,12483739702),(1263,13892116495),(1267,11437526296992653131814),(1269,10551974489564368805902),(1271,123709823656089),(1273,19647258394216945615552526),(1275,136904298463385),(1276,116009685147786),(1280,86322065752122),(1281,80273610948732),(1282,34154552733070276633559054),(1283,132506856513737),(1284,3383607),(1285,36574286084320138514333728),(1286,2629943),(1287,19647073926779507122053142),(1289,195611453197918226425913270294),(1290,3449175),(1291,2810143),(1292,26599578080260235488083990),(1293,3383639),(1294,2547999),(1295,1292563332980850710),(1297,9150593984536427307062),(1298,1589819052812550214),(1299,3514655),(1300,9150593972441799458873),(1301,29319845722916825407553568),(1305,19647258394225192422604814),(1306,8486466157489234174016),(1308,127008023109774),(1309,23879015370789649801011222),(1311,282270278373146871828672757766),(1312,26599578080260235488075790),(1315,128657626120331),(1318,127008023109837),(1319,1053928081825734717),(1322,12886425664),(1323,14508844000472858901004302),(1326,1121528812594897041),(1328,927841586380546102),(1330,127007485706375),(1331,569510452266649154075951882262),(1332,11806208971939372072977),(1334,10335445067),(1335,1116998273120780461),(1336,7084382987553988771984),(1340,7969898772231695442056),(1344,1013428126947156118),(1347,13872496542762679066649),(1348,9150639008432972570679),(1349,19647258394225192691040270),(1350,1008893738108371040),(1352,1116976274834137143),(1353,63475173277808086433841299),(1355,136904298913997),(1357,8670987639222433071242),(1358,13208332681418425950255),(1359,129207784136843),(1360,129206509420686),(1361,15772278926),(1364,131956429406352),(1366,118211057508499),(1367,118211393175753),(1368,1445686270402904086),(1369,19647258430258388293386262),(1375,16175136817),(1376,118211393167499),(1378,716157562165182588),(1380,129206710821018),(1381,1080959577744744497),(1382,8486213926217247629345),(1385,972895730905194646),(1386,1013428127551529110),(1390,3449191),(1393,129207717478605),(1394,1080969472007086127),(1395,15101264085),(1396,1080969473349509184),(1397,118211594494102),(1400,968389382498336903),(1406,14094540954),(1409,15532703509395867631641),(1410,113813212414094),(1412,15100805277),(1413,151046518514938761147261861910),(1414,2028404386284037923462673126735878),(1415,126458200187085),(1418,9150598488137598763160),(1420,53199119357155448965939336),(1421,8486186851289478258712),(1425,15772278982),(1426,12986944727638752886809),(1429,6715263390866586460175),(1434,927843788423290895),(1435,123709823656081),(1438,16926990841650492131688462),(1439,11806479192865420607517),(1440,1035941176475836487),(1443,132506856521949),(1445,23879015370781403396653070),(1446,711654513233231905),(1447,1040449725517127830),(1448,4612122915974116933661),(1449,819734303528837174),(1452,16926990841650492131721238),(1453,26599578134303431016497166),(1454,1116992773347090489),(1457,5903665248452677296264),(1458,55616491349509745386070151),(1460,129206173646947),(1461,136905372827879),(1463,15436562534),(1466,3514711),(1470,11437373169657520209951),(1475,13893189767),(1478,15101264077),(1479,132506856521932),(1481,15101296673),(1490,10551929453568162258970),(1491,8560329705974532849870),(1492,1040455772629491847),(1495,123615100291544634567647238),(1497,129207381934285),(1498,11806479223652350337056),(1500,123617277192009961460531234),(1501,117269494144196338226946082),(1502,1121530461929537689),(1504,115462278439051),(1505,13893157003),(1508,123709823361169),(1511,136355885252797),(1512,122105197422654854925770786),(1513,819754099772031030),(1514,132506721984673),(1518,118211593429015),(1523,1058432783514722319),(1527,7626953570371634206016490371997718),(1529,118211594018951),(1530,931039717331005828323848421448),(1534,2908499),(1536,132506721984657),(1541,129207381516427),(1544,7600878300365559554063),(1548,927828392241012766),(1549,132506923581645),(1553,14765605011),(1560,129207784669323),(1561,127008761258150),(1565,132504104345705),(1567,616566985314505793359047762065),(1568,7084346957107501006992),(1569,1058470171139063982),(1570,129207784562827),(1571,127007486197961),(1574,279794095989347741577211330592),(1575,7637771781922016583734),(1576,129208120172751),(1577,10551929453568162258958),(1579,1117015867454570701),(1580,67707852753721205614714937),(1581,927847083938684992),(1587,12987052816778924843040),(1590,932325396946477086),(1593,71946493708433412669367604883407241247),(1597,1008893188419747873),(1598,13893214406),(1600,98416425255046),(1602,8486470663288824971398),(1608,71946493676246668789299004826024402958),(1612,13577312604388730609711),(1615,8855274904080005603375),(1616,11031603344631304355874),(1617,1008911880251736097),(1620,131957301805245),(1621,127008760782983),(1626,8486511180284925698087),(1627,123709823377553),(1628,1121528813870399654),(1630,1049465171377447046),(1631,1035947225669755014),(1635,16107651184),(1639,102266662387880),(1640,1008919579114479680),(1641,927828394320977935),(1642,1008911877231206464),(1644,69521499588903459315114023),(1645,12617969311018801094687),(1647,1080987069697228864),(1649,837756402579759239),(1650,1080987069696950302),(1651,1080987069697146934),(1652,1080990361252012111),(1654,12987070831177165439005),(1657,1080977170870575134),(1658,1932097572630626336),(1659,1080993118353440922),(1661,26296202859679909463449614),(1662,7600923336362504347663),(1664,108202698242195238399959087),(1666,810742502202261534),(1668,864790096045736000),(1669,8523413693231168536710),(1674,8265069192108837552161),(1678,65289927304997658451706002),(1681,1035941172315086919),(1684,1013431425616298014),(1687,75264524660099073212293150),(1688,128652659474566),(1689,65289410719586457463455889),(1690,123709555220625),(1694,711647912471945246),(1697,9150666051479267508390),(1698,12483543070),(1701,1035951073422876774),(1702,1117019159747502185),(1703,8707921672960638042284),(1704,1080993118353195178),(1705,1053967120931905690),(1706,15772278919),(1709,124806650757288),(1711,123615100178952994481725446),(1713,129206710657163),(1716,8486430102296889712670),(1717,1053965470992179231),(1718,132506721984685),(1722,8486430115490425069607),(1728,1035926881885814886),(1729,7896044219949998620695),(1730,963870386016215063),(1731,1008893188151312417),(1733,9150620988537844391975),(1736,12322780866295170981919),(1737,100949106358957323512569887),(1738,11437373169657520111647),(1739,3367548648892260790728930442054176270729756678),(1740,11806425149670160719904),(1744,23878056036510077672480790),(1745,2398328957001978265617),(1747,279794095952431733781381193750),(1748,65289927304997659861041304),(1752,8486367051903113371681),(1753,15772278799),(1755,13208337187768711438383),(1757,127007485730951),(1758,129207381909651),(1759,8523413693231168536719),(1760,136351925076083),(1761,117570471193471488694116358),(1768,132506923409578),(1769,14362001441),(1771,132506721837223),(1772,15101075613),(1775,132506654941360),(1777,2398324453952576544793),(1780,1013430876934217881),(1781,1022632166377712273343293677590),(1783,59822521789457141373682874577469112358),(1784,14362820694),(1789,963870386419859479),(1790,14508844018487257410486286),(1796,15100780689),(1801,26296202859679909463449626),(1804,927827290380312637),(1805,108202661326189092844003375),(1806,136905372278929),(1807,9187527955597100851279),(1808,1602473784304346536324238242103311),(1810,1058458625931436205),(1822,1085496717980688557),(1823,10551893420373096783894),(1827,23878683284360327426474001),(1828,136905372827817),(1837,11843201539279130247199),(1839,240186664156269352916145717279),(1840,37783396393906147640672288),(1841,8596943934656338837640),(1846,96718677764131256539545629),(1852,8892389092256384262289),(1854,65289853522512868277403784),(1855,1080966171660509242),(1857,16108044400),(1858,113643491624268673533354039),(1859,107295856132375647535620130),(1860,9150512907648506642489),(1861,1080977172749623354),(1865,13892968587),(1869,6862891410292029530143),(1872,136355146842232),(1873,702645114417717281),(1874,7600896314764337471503),(1875,15704998013),(1877,1008893188419584033),(1878,128655344189494),(1879,15704768542),(1890,9150422813660022513722),(1892,13556752467),(1897,1116998272919207993),(1898,1080993112984207494),(1903,255042247670909137507758366745),(1904,1917114),(1911,1058470170803527819),(1914,1035941171577012321),(1915,8670987639219748421766),(1917,14362239062),(1923,129206508961863),(1925,75264524642109967430238414),(1926,9150548933144977547322),(1927,9150593984536695742522),(1929,8855148809893817745441),(1933,8265105217604838694970),(1936,16107069552),(1937,16643981427),(1942,10588822942266880737311),(1943,1121528814071611596),(1946,1013430876934234265),(1947,534854175943384603354314457224),(1950,38219483530618670629929661365341126678),(1951,118761685377159),(1953,8634085138376321482785),(1955,864778000343957537),(1956,123709487841433),(1958,1008908578696323130),(1959,2398346975798534291481),(1961,75264524660099074420359198),(1962,1581102),(1964,11437526317883373985814),(1966,123709554925713),(1968,16926990787607296603275286),(1969,11806425149670160793647),(1971,864776898683871263),(1972,8855256894083166642233),(1973,8486322008206566809616),(1977,8670879544034477555811),(1981,8855473083357954695207),(1991,255039526444008785631066185753),(1993,1499182),(1994,1950076232918056982),(1997,31131869222130632009891854),(2003,255039526407083772286255489046),(2005,10551893412126692392977),(2008,1302574),(2010,132506252083360),(2016,136905372786861),(2018,720663362091008142),(2022,1400667868462891030),(2023,1531950),(2029,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec0f2c3650a85 0x6440c9877e84b7 0x3cc137806884ef 0x6460c88cc6853f) (w 0x3b414886110425 0xdc43f240ed81e6 0x3c4c0f181df1276 0x24ea079c82b109e)) (q (w 0x2641f381ef1eba 0x166a04cc8f1109e 0x2b2c1b880410356 0x6c404c8a3305f2) (w 0x2f3c47883491012 0x1c84039840907ca 0x14344278f7b07c6 0x186407e89190166))) (q (q (w 0x2b2418c84150906 0x22fc2bd8afd0826 0x2c257832d0822 0x644271857f198e) (w 0x266663838b001e 0x3cc0f7822b1275 0x3c8404c40b3909e 0x2a8c1438b228133)) (q (w 0x64609282d281e7 0x820d5c1330389 0x260462941df84c2 0xd642d4428782f6) (w 0x89611289f68543 0xab215cc1250a4d 0xc00342ad8006 0xc6600186cc800f)))) (q (q (q (w 0x1d22190c0030d9d 0xc43843498006 0xe46001874a869b 0x189a1d8c0030d85) (w 0xc5d743b78006 0x73e00181ce87cb 0x161a1f8c0031abd 0xc6cb44138006)) (q (w 0x108e0018b0c8837 0x1082219c0031b85 0xc37544218006 0x10de0018a3e886b) (w 0x324221cc0031c41 0xc2a0443f8006 0x57e001815e888b 0x31ca00dc0030035))) (q (q (w 0xc04344478006 0x76001801c810f 0xc42001c00303a5 0x13c0e341d384ee) (w 0x1bec373815f13d6 0x1684548877d0e82 0x160400a88bf1012 0x2bf40828139025e)) (q (w 0x21f44a583110af6 0x171c296809908ca 0x168200ac1ef037a 0x1b943ba81470336) (w 0x3d3c25386f50de2 0x51e0f7839d0216 0x128c37c838912d9 0x62441581471012))))) (q (q (q (q (w 0x1024478801502da 0x22fc2e3852d1276 0x89a00ac1fd0822 0x4ec04985230892) (w 0x246420a884f0166 0x41424284930822 0x74c3bf857f15fa 0x1024478801504ee)) (q (w 0x246200ac09908ca 0x148c2b58449044e 0x15ec24283eb06ae 0x8ac41581e10afe) (w 0x10244788465002a 0x2a440c785b28167 0x154445f814b12d6 0x4e437a816507d6))) (q (q (w 0x9dc0e385c70cea 0x23c40f080b302da 0x54115882b0812 0x3a0a059c10508ca) (w 0x213c09b877f1ac6 0x26604c84650166 0xfac230814b0b65 0x74c33b852b02ca)) (q (w 0x5623280150132 0x4204cc1bd09f5 0x2640944011801e 0x762dd801c8133) (w 0x522059c1bd0169 0x11440cc40b58a72 0x51e56a83568253 0x52613d82c310a5)))) (q (q (q (w 0x20f442a8e6d1021 0x14dc08e885282cb 0x145c28e86991446 0x66607c8449197a) (w 0x10ec4dc81ed04c5 0x10240b480c51ada 0x4fc0ed82551b0e 0x11ec65f8cbd009a)) (q (w 0x2840048469001e 0x2d32062c6c5012a 0x3120cdc1db1e6e 0x110423d819b014a) (w 0x76c04a8469197e 0x134004800f027e 0x10ea052c6c50142 0x3161318d4503da))) (q (q (w 0x272052c0a51785 0xd5a0cdc9ef0b1e 0x15f4094ce930252 0x74e36280a10926) (w 0x74c63d8c470779 0x28404a8493014a 0x2b040b540a58d8a 0x28404a8c7b0afa)) (q (w 0x29624980a50d8a 0x16a42c8858f049d 0x28404a81db014a 0x44425b40a58d8a) (w 0x74e15982d48223 0x3f40e9811d033d 0x32a41f141d381f2 0x3abc6a2861f0c2e)))))) (q (q (q (q (q (w 0x1a6403288c283c3 0x16b425d86250612 0x187c45d87d3117e 0x7840e98983188a) (w 0x3e42c78061012a 0x3c2c684e109ae 0x4445e184790892 0x1f405080a50252)) (q (w 0x13474980fd0d8a 0x1c1c1ab80090926 0xf8c1b9898880cb 0x10bc114841d14e2) (w 0x1924622876d0966 0x2f0c23c8065171e 0x124c27081110b56 0x164403080951d26))) (q (q (w 0x4a42c7858d06ae 0x24007813f0e0e 0x15fc36280a1009a 0x1c1c1ab8aaf0926) (w 0x311433040658926 0x271424984ed09de 0x260c0cf40958926 0x1b1403e84b70892)) (q (w 0x135c04a80f9014a 0x3abc02684930afe 0x662088c6c50142 0x11242e9878d16ea) (w 0x21144258261096e 0x319a094c0fd1072 0x1a644618a23144a 0x12dc0798449197a)))) (q (q (q (w 0x12ac141812901f2 0x17a462285ad0976 0x160408880610c3e 0x19ac2bf84d70afa) (w 0x2940328095001e 0x13474986c50142 0x22d209fc0090926 0xa0c094813f01e6)) (q (w 0x17a42d684bb0956 0x135c0888c450c3e 0x3e42bf857d0cd6 0x2840528065012a) (w 0x3c00486c500c2 0x272c749804d0926 0x1846de8ef680c3 0x19661180610476))) (q (q (w 0x3ba04ac4650af5 0x60c75540a18b96 0x2fcc2938a030aa6 0x2b140a6880f00be) (w 0xb5c232831100be 0x29601c84a880bf 0x60c3f586551406 0x250475581ed02d6)) (q (w 0x19dc57580930aa6 0x76c232805f0622 0x140a6880f10aa 0x18b442c82be80bf) (w 0x4a61cf8bee8223 0x348c2258e1f0bbd 0x6c44a08c7d123e 0x9641ce880f0aca))))) (q (q (q (q (w 0x4fe224838106fa 0x1684330858100d5 0x7bc28986f10eea 0x10cc1f8843880d7) (w 0x1ac0e581c7011a 0x7bc2638391069a 0x15940d889410936 0x1364296888912a6)) (q (w 0xb6c07e406b89b6 0x1044462414d811e 0x181c32986d3027e 0x72c5208b5b0dea) (w 0x79c48f852d029a 0x5345ad413f901e 0x1594035894103de 0x1ae296891f027e))) (q (q (w 0x19209fc20d0785 0x17520a6cd550922 0x9fc42741838906 0x231c0f7883a8333) (w 0x21540f788f683a7 0x7f66ad882883c3 0x237476284010fed 0x89e5e88f92841b)) (q (w 0x31a114c62d00e5 0xe409e40c7824a 0x3a6c41d422b825e 0x7a42048d44849f) (w 0x7a62ce8289081e 0x10ea13bc0b91001 0x1024467427f8796 0x9fe02e81e904fe)))) (q (q (q (w 0x2062144c483110d 0x9dc0ee80e70812 0x2cda073c27f03d2 0x39c69a854f1a52) (w 0x266207827f0132 0xd7a073c54f1a69 0x361c5a681db0b32 0x361c2d4840f0132)) (q (w 0x2660ed840f0132 0x9120f4c1db1e92 0x56a008c12f0022 0x6940b48373035a) (w 0xf04380801102c2 0x2641928221007e 0x57479f401183b6 0xfe03a82470376))) (q (q (w 0x356c0adc60701dd 0x1014667415d8816 0x5720b0c0110806 0x58421883bb0022) (w 0xfa0d2c09903b6 0xe42508b1902d6 0x61c10d403f848e 0x2640d28075007e)) (q (w 0xfe0ed81610862 0x3ec0db85571a65 0x2640b0803f024a 0x2d9201fc40903b6) (w 0x1040db40fb825e 0x2ba0b0c0ff0e02 0x3ec0b0824900de 0x10240ae83bb01fe))))))) (q (q (q (q (q (q (w 0xc7c00881db0132 0x100c6674099807e 0xfc18f809907fa 0x39f429340118022) (w 0x78c6a2403f9e6e 0x7a400880e90876 0x102406240118812 0x19da008c1e90022)) (q (w 0x139416f40998126 0x8ec11c85b8815f 0x462078010818b 0x23dc3f582031281) (w 0x75454083110d4a 0x4dc00880970056 0x440bf81f881f7 0x76c09b80fb03b2))) (q (q (w 0x154c1ab8f3482bb 0x61401f41618942 0xe40ec800b007a 0x4dc07d816102ba) (w 0x12b432a400b83b6 0x24c25486070192 0x57401c84150016 0x2e0ed80fb02c2)) (q (w 0xa8201ec1c50365 0xd5c2d4403f83b6 0x76c015887f0a9e 0x4400580970246) (w 0x3ee1f585aa8057 0x5fc09041238b52 0x76c01581d90246 0x2e00581370022)))) (q (q (q (w 0x441f3803f0b8d 0x294049402b8016 0x195401583ff106e 0x171c005801103b6) (w 0x155c1ff402b85ae 0x171c015835902d6 0xae005801107ce 0xffc65184a102d5)) (q (w 0x76c07d800b0022 0xaa052cb93007f 0x29465181890c0e 0x17a015c0110016) (w 0x2415a8f430d4e 0x2c1ff812f1946 0x6e407f81a30022 0x1dc068802b08b2))) (q (q (w 0x328c01f81db0126 0x2941ff88370072 0x29e2015c0110016 0x1d4039800d08ae) (w 0x3cfc064403f80ee 0x58c0b48101007e 0x4bc01c802b0456 0x2941ff8ca3106e)) (q (w 0x2e005801103b6 0x233a015cdb1126d 0x17406c403f83a6 0x49402f405d9e8e) (w 0x3e00883ff001e 0x7fa02fc1e11281 0x32da03ac1330316 0x3d24751807781f6))))) (q (q (q (q (w 0x1dc3eb40a583b6 0x206c7a480b903e2 0x158c0ed8011014a 0x5fc0898a8c80ef) (w 0x33414e804a814b 0x2bac039404b8192 0x3467b38854819b 0x23d207dc1991275)) (q (w 0x1741ff40ff85a2 0x49410941018022 0x40603b81008227 0x110c24c86a901ed) (w 0x292080c0110202 0x4403a83110c36 0x181c080812b0016 0x164403c407780ee))) (q (q (w 0x1dc00883e71dc2 0x94a052c1010aa6 0x1abc0078f43040a 0xf9c052803f0d52) (w 0x2c00880770c0e 0x1040318b62801f 0x2bf40c8816b04a6 0x624232809509da)) (q (w 0x328c1ff800b03b6 0x140078011106e 0x4402e82750017 0x2e00784150016) (w 0x1064007c23b02b5 0x4dc7e24011882a 0x1d41038011012e 0xfe086804a8023)))) (q (q (q (w 0x81c01f840708c9 0x4ac03780910012 0x121a008c01102fa 0xd42003c0070ea2) (w 0xfe0aa836f0882 0x10618583cb1dc1 0x386c1c083310689 0x1adc134404b84c2)) (q (w 0x1ec43978dea80bb 0x285c01b40638f76 0x2854094851880df 0x1eb203ac99b0da6) (w 0x13443334077811e 0x25e26b8b5a8123 0x29606f875f0699 0x37e117822d05dd))) (q (q (w 0x2772080c77718cd 0x3cb4629410d823a 0x95c19087848243 0x49610881d08247) (w 0xee2094c36d05c5 0x6f41078d1506da 0x14b40e88f0e8257 0x4de01b87f88267)) (q (w 0x1b440adc445010d 0x2ea0aec4c3074e 0x131c63386b50826 0xbba05dc77d0f76) (w 0x1c141d8826b00a6 0xc045dd811b022a 0x111c5da8e3f0392 0x2ec3a086d90df6)))))) (q (q (q (q (q (w 0xde420b80fd1d4a 0x217c46885c9037a 0x14e46f863911ba 0x434730818f0201) (w 0x237c02988ab07f2 0x181c14c8df11e1e 0x233c73f88cf11ba 0x406354897280a7)) (q (w 0x13c408d8097029d 0x25e241816d0866 0xd245fa84ff18cd 0x131c261899b0eea) (w 0x25c0e486f50de2 0x89c5dd86fd0f26 0x14dc04785c90752 0xd820b0c2fb0602))) (q (q (w 0x19c4235899b0bde 0x1e9c36480730e76 0x13c42128a0b0f22 0x17240b683d1012e) (w 0x25e35488890906 0x1a4434981e50849 0x1bc4263899b0e6e 0x58404b81c90dea)) (q (w 0x1f24444830105f6 0x23c29b83670d52 0x1724080841701fa 0x120c60d863900a6) (w 0x25e30382991be2 0x1bd40bd83d11749 0x5861cf818f0e76 0x25c086810113ba)))) (q (q (q (w 0x14c30382991be2 0x3f2029c43b0856 0xd3a04bc4171042 0xe34640865d153e) (w 0x120c0e2802d0522 0x14e029824282c7 0x1bd44de4185809a 0x37c408e80750ed2)) (q (w 0x124409988ab18a2 0xe7c0b68e128267 0x7dc46283430672 0x824462418787d2) (w 0x5320c3c1870d4a 0x37c40c3818b8b02 0x311c0c2813318a2 0x4ce6e080530922))) (q (q (w 0x37c44a0811d0c65 0x233c45a8a2918a2 0x4ce0c280530266 0x1d2079c4d701e5) (w 0x20c11b4075823a 0x120c2f48c431752 0x14c24880610266 0xbe4519405394aa)) (q (w 0x30cc0fb864904b2 0x168c1ab85910bee 0x3f41218483011e 0x181c0b180cf082e) (w 0x15c40a7408380a6 0x4ce241858d0cda 0x350c018824b1a9d 0x123413c823d1866))))) (q (q (q (q (w 0x18840b18a9b1daa 0x4cc61884170906 0x181c24180530106 0x17dc6eb8c328063) (w 0x9bc0c1408386ae 0x58e24184f109a2 0x33c2d180830839 0x1cea041c48301de)) (q (w 0x60e0bd80cf831e 0x1f540c18e0903ed 0x236445583f91142 0x60a0c2c8cb11ba) (w 0x4040fb89dd073e 0x60c0b080808307 0x43404181850202 0xc424180ef1be2))) (q (q (w 0xc602981bd0c0e 0xd5a041cc470381 0xc4248814d188e 0x10ea018ca5500a6) (w 0x586018805383de 0x6f40b089b30145 0x233a018ca550062 0x21a051c8dd18ce)) (q (w 0x130c26383910a7e 0x8e411d829082c3 0x46608c81ca8307 0x1f8a0c2c3111be1) (w 0x15a443e41879b76 0xb1411d4191845a 0x1f453241998fa2 0x163c1f583508347)))) (q (q (q (w 0xc477041a58b1a 0x6ce2968f5c835b 0xc440dbc13901e9 0x964152888a8373) (w 0x30418783930bc6 0x85421285cd0ba6 0x203c3a0897d025a 0xec3be877505f2)) (q (w 0x5ac6338a2b0162 0x364c133403b8b02 0x1dac2f58759137e 0x135c24287a9062a) (w 0x95c01d857b0afa 0x2d0413187850e1a 0x37c426683e50632 0x3d40dc8017017e))) (q (q (w 0x5d40bb86af02da 0x22244af837907a2 0x13412181731062 0x3f472387ea8077) (w 0x25042c884171792 0x25cc41882430076 0x1341eb83d102e6 0x25b404b82428077)) (q (w 0x181c0d6804d0076 0x4740c2403b91be 0xe7c55980c1820a 0xf4401d897313ba) (w 0x181c0b688df07aa 0x275432c873a8077 0x18e0318692825b 0x3e4a0c2cb0b0519)))))))) (q (q (q (q (q (q (q (w 0xccc43041bb9d4a 0x3b6030846501da 0x7061968a470471 0x19520e9c3710fd5) (w 0x14ac0b584490b7e 0x6e40db8ce315d6 0x6e623281bd01ea 0x3f41ba8abf0f91)) (q (w 0x6e44a084170296 0x3b84026824311be 0x319c76487a883ab 0x1faa05fc0f5017e) (w 0x203c3e48371060a 0x250420b816701fa 0x112c5a58485017e 0x28543ba81d51be2))) (q (q (w 0x237c0e486f50de2 0x3d6026824312be 0x3d40b3cb351f25 0x25b207ac04d037a) (w 0x25cc12180f5012e 0x181c0d6804d11be 0x4740b840978076 0x7560b88ce881eb)) (q (w 0x319a0ecc07d1e0d 0x384c6f8418b8316 0x3ab40778331073e 0x7862d98ea100d2) (w 0x3a43be874110d1 0x19542c085950b42 0x154c0498941091a 0x37c440786770a5a)))) (q (q (q (w 0x614082811d0216 0x237c4b988c5073e 0x6b401d809703c2 0x3b40dd403b8c0e) (w 0x218204bc07d0622 0x13b409a8139092e 0x364c7c940ed8622 0x1da43b584850eb2)) (q (w 0x121405f413582e2 0x28543ac8775096a 0x2fe37a86f70de2 0x1af42098bd1084d) (w 0x1dd45da80a3098e 0x237442f88d10e6e 0x29b43d441398876 0x4e43aa8a1b096a))) (q (q (w 0x4d40e1841701fa 0x235446e843b1e1e 0x3b46f88b411196 0x4d60268ea702da) (w 0x1bd42428a1505e1 0x105c07e8e3f08da 0x37c45a088cb11aa 0x134753816d01da)) (q (w 0x127402a80068273 0xdc41314007896a 0x3f4003875d0006 0x70c6c1811b082e) (w 0x2d0409a813901b6 0x6f40b680ed1be2 0x1a9c753885f11a2 0x6e202ac04d1196))))) (q (q (q (q (w 0x23740de81b7012e 0x7dc2db828c812f 0xb4c2c881050262 0x25c21d814b15c6) (w 0x1344658ea708ca 0x6b4303803b00aa 0x59c05f81c8812f 0x235446e81bd0876)) (q (w 0x1346f88b411196 0x121c0008634817f 0x12741a6874f0ebe 0x71c37a8a151696) (w 0x286429d853102ce 0x232c35388d1037a 0x1f52026c04d1682 0xdb411181f70f6e))) (q (q (w 0x360c20b80fd0786 0x25c6f880bf009a 0xec0d688dd00aa 0x1a026c1bd0c0e) (w 0x1aa402640078236 0x44c007404d8076 0x1adc058400f825e 0x233c0078383041a)) (q (w 0x3e2c088ab11ba 0x3eac229831d0fa9 0x28ec378897d01fa 0x151c0bd84490e6e) (w 0x3c2c883eb03ee 0x121424b802f1196 0x2542d685b3020a 0x3bc188834f09da)))) (q (q (q (w 0x2374303803b035a 0x3e0b6804d1156 0x39844d586b70411 0x23744678f0f00ab) (w 0x139c1c140979be2 0x16442bd84d70032 0x18d41f887648033 0x2a8c6ca8b4104ca)) (q (w 0x1cdc03e876f1412 0x5ec143816f0036 0x3a9c00c81f71032 0x3c6f8811d012e) (w 0x217c303803b02da 0x22ac0d688d511ba 0x18c2007c04d07f2 0x1a44069852d0b8e))) (q (q (w 0x97c4cd82050d96 0x7dc1f783f30d6e 0xa347b08b590dea 0x217c468803b038e) (w 0xfe445588d511ba 0x181c07785b3001e 0x206200cc1ad009a 0x12341c486550b2a)) (q (w 0x14b42a98093119e 0x41408586770fee 0x6b407785b30032 0xfe4455803b0c0e) (w 0x4a40544019809a 0xfcc12f899b142a 0xa347b086f503ee 0x25c08e8ba51c26)))))) (q (q (q (q (q (w 0xfe400780191be2 0xec46e88d51156 0xec35481ad009a 0x24c5698072801f) (w 0x71c0b687688033 0xee6d98c528037 0x2a8a007c00f14a9 0x2bac197404d803e)) (q (w 0x27c7b9409788ca 0x12dc25e84490ece 0x14e029800e8163 0xe0a05fc10111b9) (w 0x14c1f382630646 0x3c0f581e7037a 0x37c21f400f94aa 0xc3421440538db2))) (q (q (w 0x23408c40d38736 0x3b62428d90811b 0x3b82080c5fb00e5 0x46620580ef0906) (w 0x7d440741298c0e 0xd5c05f818f074a 0x87c14f833e8263 0x336c26b857b0b52)) (q (w 0x285409885a30a5a 0x3f40de8e3f0dea 0x4c66f8811d081a 0x63c1d2819b0fed) (w 0x4c437a86a9017e 0x37c408e82431c7e 0x181c20680fd0252 0xfa094c40b13ba)))) (q (q (q (w 0x4a201fc465152e 0xf46f841298066 0x4c63038105023a 0x4d617783d30701) (w 0x342c0398009016d 0x3bc09a82591866 0x1abc020848302c6 0x73a004c0fd0816)) (q (w 0x3a2c27b80bb1876 0x1464265849f0faa 0x37c478780a3099a 0x237446784c70232) (w 0x1c643ba800911a2 0x1bec4cd86d3142a 0x23c37a86f70de2 0x172420680fd1c7e))) (q (q (w 0x90c09886070252 0x28e20589dd0066 0x2ef200dc9af0035 0x1abc02040b789d2) (w 0x1abc01480408177 0x10340148ee08083 0x6a2051c6070146 0x168451c877d00fa)) (q (w 0x1840cc80950b02 0x2d3c08281d10a5a 0x14dc00d411988ca 0x2c0a00dc4910316) (w 0x2d6c59e86f50c9e 0x4a61d2811d18a6 0x4c62fb889d0511 0x120c0b18c1b00e6))))) (q (q (q (q (w 0x4e662b81a0826b 0x3ac14185051381 0x12446288c4704da 0x59e3098b6a81d7) (w 0x398a0c2c09b1401 0x36fc2ed8d430072 0x15841ab41999a16 0x1020d4cd35166e)) (q (w 0x22020c607081a 0x336c3b786d90e5e 0x2cd415b84f309ae 0x102c03d811d037a) (w 0x181c051800b1ba6 0x26354803301fa 0x19fc0e683d30ce5 0x1040b18008835b))) (q (q (w 0x102c30380bb0906 0x120c0984009881a 0x58c60d80728083 0x247a641318906) (w 0x181c77080291196 0x4c20dbc00911b2 0x3b840db832b1bbe 0x7b43ea86070816)) (q (w 0x103400480a3119e 0x89409985a88013 0x34d458a82a2836f 0x6dc5848b4d0352) (w 0x6f4770840d0052 0x181c051800b03b6 0x103409a40098012 0x181c20580091dc2)))) (q (q (q (w 0xc0c17f84228013 0x4d60178ef48147 0x90a0d4c11d0035 0x2dbc05f81710036) (w 0x28c4e841b78066 0x48e11981228147 0x25620dcc16d0181 0xbc59a8f9b026a)) (q (w 0x28540ea4135837a 0x3e6c37a895d122a 0x179436a41bb98a6 0x35d448e81230702) (w 0x23c0458721122a 0x2fa0ddc1bd0376 0x37c40dd81c38036 0xf540b68033026a))) (q (q (w 0x5dc0ba83d70372 0x1c2a09ac60d0d5a 0x24dc7cd807d1546 0xf541eb81b9026a) (w 0x203a09ac6ad037a 0x11940b58bb30126 0x2bc33489b682d7 0x6545b78cc7017e)) (q (w 0x5ac6718c8500c2 0x14ac575852d0892 0x3bc23286770b5a 0x240de840b0182) (w 0x37c4082810b0066 0x1aa435680af823a 0x132c6ba40c18176 0x245448880a282eb))))))) (q (q (q (q (q (q (w 0x22c042872107a6 0x28e0d68381011e 0x2dbc6638d4d1b6d 0xcc35680ef0b5a) (w 0x71c37a8add0d52 0x362c0ea8d7482ef 0x285436981bd0146 0x71c37b87190dea)) (q (w 0x174c0ec81ac8147 0x6c2d6895d1b16 0x5dc6f880a31886 0x1bd456e803301fa) (w 0xcdc09140a3838e 0xe042e7808b010a 0x24ec65a898d035a 0x2b7405186ad126e))) (q (q (w 0x3040e386f50da6 0x2ec306840b026a 0xcc004840d01fa 0x1dd44be80b08147) (w 0x298403084910316 0x946f884d50fa6 0x22ec45a88bf1186 0x102c35680330146)) (q (w 0x2dba051c0bb0012 0x2420680fd1f36 0x1ec0058dd3023a 0xf5405181bf0816) (w 0x245b740b187ae 0x1f45518b348183 0x6f40608261035a 0x1ec0058dd3023a)))) (q (q (q (w 0x103407e80b10816 0x2b22051c0bb0146 0x6f402440b181e6 0x191c2ff82288093) (w 0x4d605b80f38c92 0x37c20bbc16d0621 0x102c0bb81b9821a 0x2cd47cd41bb820a)) (q (w 0x6f42058b6f13ba 0xba0e6c0fd0012 0xcc0e141cf82da 0x7340e781c39be2) (w 0x1ab41ea83d70376 0x2bac0b58ce28377 0x94232810b190a 0x6f420583110cee))) (q (q (w 0x1ab435481050012 0x6e20b5c40b0372 0x1ab4205816b0092 0x6b613081ac82d7) (w 0x6e60de8b6f166a 0x1ab4004840b004a 0x6dc6f841cd81fa 0x1bd450a8009039a)) (q (w 0x10340dd816b038e 0x70a0dbc0a30176 0x1ab40b581b70092 0x302051c0a30176) (w 0x6fc1ea83d71f36 0x1ec0058dd3023a 0x3f4205843b0146 0x240dc40c1881a))))) (q (q (q (q (w 0x1ec0058dd3023a 0x3f4205843b0146 0x2dba0b5c0c1081a 0x5ac551807d035a) (w 0x47420680fd0182 0x28c0058dd300f6 0x2420580bb0876 0xdfc1aa84368147)) (q (w 0x11242ac828e8177 0xe02060c52b0a4e 0x13c130808b0176 0x13bc6218e8a809f) (w 0x28c004840d119e 0x113467a878c8177 0x124457880c10a5a 0x233c05784650cee))) (q (q (w 0x103407e826111b2 0x37c4082800911aa 0x22ac08587f7023a 0x3a2c05180bb0816) (w 0x310a057c0a3119e 0x5b47ca40bb89de 0x37c42e7802f0f1e 0x306621801b0b5a)) (q (w 0x113c04981d70031 0x13c0e5401980e6 0x5ae37d872f038e 0x237446780bb0181) (w 0x235407e82610066 0x233c0578e8b0183 0xcc46e88d90bca 0x235420588ab081a)))) (q (q (q (w 0x2be77080090146 0x112456481851541 0x2dd428c851b09ae 0x310c2d685cf0f1a) (w 0x103407e8261030b 0x2446a88d90bca 0x4740198f0f11ba 0x102c455800b1ba6)) (q (w 0x2bc12781ed0faa 0x3a2c05181bd119e 0x2be77080a3119e 0x22ac08e80491be1) (w 0x2ec05780a30816 0x249a024c009081a 0x178c60087d5157e 0x3f413080490182))) (q (q (w 0x22ac00488d5081a 0x12605780a30816 0xbbc1538dd10131 0x3a940e486f70e32) (w 0x5dc20680fd04c2 0x42c6f887f70c0e 0x23540de8105023a 0x2bc20588ab0012)) (q (w 0xcea04cc0a30092 0x1c7c1c082af0002 0x1bd436486d30e12 0x1eb416383990746) (w 0x3a946d08a131c7e 0x181c20680fd04c2 0x6f402488cb0132 0x2446a885f11a2)))))) (q (q (q (q (q (w 0xcc46e840b1156 0x612024c60d0146 0x3f41308c010bc6 0x1b2a04cc40b1156) (w 0xdfc16380e106aa 0xbb47ed8f590702 0x1b6437d872f05de 0x232c75281710ede)) (q (w 0x181c07e82610132 0x1034787811d0faa 0x2c6e981ed049e 0x217c46881bd0092) (w 0x102c455800911aa 0x28c01988dd119e 0x37c2024cee1015e 0x47416c86871e92))) (q (q (w 0x102c45580998092 0x173c2d68c428147 0x3f4130816b0f1e 0x102c4558607081a) (w 0x235401988dd0bca 0x2be00488d90146 0xe1464f83710fed 0x103407e82611b42)) (q (w 0x237405180af1196 0x102c46a88ab0066 0x37ea051c0490012 0x2640128b0f013a) (w 0x6f402480090816 0x43404b8df08133 0x242058099020a 0x38c0a340998092)))) (q (q (q (w 0xbc0a580c3032a 0x27603081bd0092 0x14f44ee83a500c5 0x353414182bb0706) (w 0x37c45878cc7017e 0xcc004840b013a 0x28c35680990d52 0xb2c13140638092)) (q (w 0xcbc20680e701fa 0x1ab404c86a90012 0x27603180490146 0x3a2057cdd90091) (w 0x122060c0af02e6 0xdc1c140c38336 0x285406180bf1682 0x37c406081c70dea))) (q (q (w 0x2640198009013a 0x27603180a30d5a 0x133c2968d350fa5 0x37c40b9844b1432) (w 0x2044588025102e 0x18c04e88bb117e 0x26402480090816 0x2b2031c0a30d5a)) (q (w 0xa0c69a84790636 0x2c8c0a6858f06ae 0x6f40308d551546 0x1efa04ec0630092) (w 0x52c197837517aa 0x3c3476f8f548147 0x2446a88cb0fee 0x71a056cdf10066))))) (q (q (q (q (w 0x37c405680c100de 0x2fc5a0838313ba 0x2640cd80a31be2 0x18c02480090816) (w 0x2604e86070066 0x2bc07481dd0705 0x3b8400480490336 0x138c2778a9a8013)) (q (w 0x2b245518c6d013e 0xae2024c0610922 0x1cbc0ef406389d6 0xbe47da406f8ede) (w 0x168c2ff8b468133 0x14ca04ec891076a 0xb9c443409f85ce 0x2b61738a9a8147))) (q (q (w 0x310a057c2e70bb1 0xb9c22f40c185ce 0x3861738c408187 0xa02071c2e7068d) (w 0xb9c0a140e785ce 0x50e1738288821b 0xa2055c0ab01f9 0xb9c05d402985ce)) (q (w 0x10617380408177 0x351207ec00b1ba5 0x17fc03940098012 0x262078008829b) (w 0x14b429c81d101f1 0x240078d4482e7 0x231a0c2cfb102ef 0x241bc83f9025a)))) (q (q (q (w 0x4b613088dd0bca 0x4b44e883d31899 0x1cdc4d3830704c2 0xf344f3412d93aa) (w 0x1d0439788cb1ec6 0x3a144da87bb0896 0x14dc1cf85e504c2 0x66e0048a54832b)) (q (w 0x2dba0d6c7790315 0x61405d8cc7025a 0x2ee16e819b073e 0x3a4131817f0091) (w 0x3c21d81fb0406 0x2ec0cd81770012 0x2dbc0ca8fb0825b 0x66c096843b198e))) (q (q (w 0x2fc0bb80bb01fa 0x21a40d6873e8177 0x632096c39f1062 0x1244232802f0972) (w 0x3e478d8054805f 0xde446f802f00ab 0x1952017c607073e 0x8c0888aaf014e)) (q (w 0x98a011c0610922 0x1df4024874114d2 0x3e4096818b02fe 0x2ac01786a90046) (w 0x2400783790c0e 0x66c1cf80bb02ee 0xe7c1bc80548047 0xdfc5ee8a9c805f))))))))) (q (q (q (q (q (q (q (q (w 0x1561308a0912fa 0x2ed40b083f3004d 0x1cdc3ba817b0852 0x11942d68fb100aa) (w 0x217c46f802f01de 0x66c1cf817706f2 0x8c12183670c0e 0x44131402796de)) (q (w 0x1cdc0bd8a6903ee 0x3bc23285ad00aa 0x181c1cf83790012 0x13fc50d80a48023) (w 0x5ec1048a0b0e6e 0x2afc491402f873e 0x131c2f1802f079a 0xadc69189b50986))) (q (q (w 0x3ec4130801101f2 0x90c5b780270d52 0xde4011860706ce 0x66c1cf80bb02ee) (w 0x138c54940118876 0x4140be8a030047 0xe7c4f3837f0662 0x2ff426e402782fe)) (q (w 0x1a4412b811709f2 0x1ec470d851b0a2e 0x1cb450489bf16ea 0x8c430402f8e56) (w 0xcc408286a902fa 0xbc4f3837f004e 0x49c02482431682 0x3a4131826102fe)))) (q (q (q (w 0x82c7d8860716de 0xe7c0fd82030402 0x3c30685370336 0x3f40ed81770012) (w 0x3e05f843b0022 0x4da008c36d07cd 0x51c04b4023946a 0xdfc07c81050296)) (q (w 0x5ec39b8a090042 0x4fc2b1838303ee 0x66c1cf8fb104c2 0xde4004860716de) (w 0x3a2010c177001e 0x4fc2b1838303e6 0x3c0bb80210336 0x19b4032400f817e))) (q (q (w 0x9f2010c4911aaa 0x534350402780ce 0x2df2024c1b1016e 0x72032c425141a) (w 0x4d43fe401d8a5e 0x3e019800e80cf 0x159c24882830105 0x6ac0714083824a)) (q (w 0x296241802d038a 0x3ec424180c105b9 0x3c018860707c2 0xd2c07840a78012) (w 0x17dc27180a3049a 0x120c0b18131029e 0x2401883e11f62 0x1f0c21084268157))))) (q (q (q (q (w 0x2ac05340bb8e6e 0x29e1bc800f0c0e 0x2b424682a30b45 0xa405581331816) (w 0xf847d880a5014e 0x3c24180090062 0x28a004c60706f2 0x120c172865d052e)) (q (w 0x29bc14a83ac801f 0x1dea014c169027a 0x22018c5fd174e 0x54c2bc40098066) (w 0x189423940a38a0a 0x76c19380d0814b 0x2ae2ac81d0814f 0x32e2056cb0f1e5d))) (q (q (w 0x3b8205fc23b046a 0xdb440840098012 0x2600489dc8183 0xf1a071c4f5013d) (w 0xcc0bb40e9862e 0x3452004c0090832 0x130c0ad403399aa 0x3c61e5800881df)) (q (w 0x28a2088c4090011 0x45e37c8e890996 0x22092c3410011 0x12bc0044127857a) (w 0x4c60c98008825b 0xaba099c1890011 0x3c419d413581e2 0x4f62088008826f)))) (q (q (q (w 0x2209fcfcf0011 0xf6c0044147882a 0x5361ee80088297 0x220a9c3df0011) (w 0x3c4500415b87b2 0x58e07887a282c3 0x220b4c54b0011 0x358c00441779782)) (q (w 0x146078805082f7 0xfda0bec5f30011 0x3894004417f81e2 0x6260788434830b) (w 0x1bb20c5c0f1086d 0x39e4004418d81e2 0x65677780088327 0x1b2a054c0f10151))) (q (q (w 0x38f4004419b81e2 0x6b62e580088357 0x22059c0b30011 0x3c410c41b78716) (w 0x6ee15a80088373 0x2f20decaad0011 0x5400440bd81e2 0x261708008802b)) (q (w 0x5aa027c0f1009d 0xe7c47b40f181e2 0xb3c062416b8d4e 0x28623280a10b3e) (w 0x2843418509148d 0x3162cf85d108ca 0x22b447180f511d9 0xfd421340f591ea)))))) (q (q (q (q (q (w 0x22b40408817118a 0x2f40468e88837f 0x23608e872f1b2a 0x2a2205ec6a711ed) (w 0x1ed41b5416b82d6 0x154433b41c388ca 0x36a20e6c1051bf6 0xa440e183c902a2)) (q (w 0x154454b84650622 0x3d1c1c780d882a3 0x8e01188f48387 0x4820e7ce5b0849) (w 0x260c45641d1873e 0x3e467e8a35107a 0x247c1cf810283ab 0x21544af88f71a9a))) (q (q (w 0x3bec3528f21118a 0x198401080051e46 0x40e088813f09de 0x1461648ca100a1) (w 0x6e61668ca10371 0x257c48f811d1f4d 0x844628ae510aa 0x13bc0028efb0d4a)) (q (w 0x75e088813f0cc2 0x75c35280a700bd 0x1faa053c1110206 0x3d4a081c88b1c3a) (w 0x34bc66941d785f2 0x23dc0e88f2283b3 0x77635280051df6 0x1f40478aa3123d)))) (q (q (q (w 0x198409f81dd03c3 0x2afc52b41dd8d4a 0x3bec445811d0c02 0x19840d586a5000a) (w 0x40a0f1c13f04c2 0x4440ee81e300fe 0x6ac352813f04c2 0x1a944af84ef0cc2)) (q (w 0x29c352868b10aa 0x3441b6866280ff 0x29e35280f700be 0x1fe03f80d18222) (w 0xa4a07bc2511aa1 0xefc0d8869d047e 0x7441ce89730cc6 0x1477d86a50242))) (q (q (w 0x198409f88f703c2 0x11602281110d4a 0x4741538077123d 0x1477d80f70042) (w 0x98402286a50cc2 0x13bc03f86a512be 0x23143528855027e 0x1472022c0d10d4a)) (q (w 0x35543b1404b8096 0x15a40288d9880ef 0x218a028c30701a6 0xa1203fc22f0322) (w 0x25ac348868f0a76 0x26644ea864d066a 0x1bd44cd811d19f6 0x34662986f10e6e))))) (q (q (q (q (w 0x3de352811111ed 0x1bfc23987990c55 0x366417583950592 0x1cdc4a98ae513aa) (w 0x1a9479087a10e32 0x8c437b86f10516 0x40e20f811d18a6 0x3dc081800501f1)) (q (w 0x4fc30685c90d0a 0x247c26589ce8207 0x14b4094880e8323 0x133c3f58d3506e2) (w 0x3c8c47b891f0322 0x1407c86a51e42 0x342094c0450206 0x3c8c4448931073e))) (q (q (w 0x40c09486a5000a 0x34602285c9027e 0x344081c05b10a9 0x1a9447b40d1808a) (w 0x1ac0b380a28253 0x3e40da811d0d4a 0x1ae0888129000a 0xba429d83350509)) (q (w 0xe7c03a8cfb1332 0x314c11886f51e46 0x4fc00280f9023a 0x3dc03586390b92) (w 0x11408180d1008a 0x23c352891e80d7 0x114081813f00d6 0x29430f406b8cc2)))) (q (q (q (w 0xe7c1ca82a70592 0x2b946cc89d505d6 0x1cdc088888911ee 0x1bdc37887a10e32) (w 0x3c842e4813f18a6 0x1a9449886610922 0x1ac3308db3000a 0x6a47914075808a)) (q (w 0x20c07580f91282 0x2ea002c6a5000a 0x1403a40838a5e 0x1e6a002c04500d6) (w 0x1ae030801b1aaa 0x11408180050cc1 0x57406540058d16 0x11607782fb0602))) (q (q (w 0x5c203ac7370eea 0x1a051ce3f142e 0x252a003c0db0896 0x2ee2dd85bd1932) (w 0x203a002c13d0009 0xdc43f440cb83a6 0x29c00240d1901a 0x5d465a40058222)) (q (w 0x4fa053c3070e2a 0x24a43fe40c38186 0x112c02540db9aea 0x3de24881bc81d7) (w 0x4ea002c1470009 0x40e24181c5035a 0x1bec0468c110395 0x964224851b0ede))))))) (q (q (q (q (q (q (w 0x120c1f0864b015e 0x23607c8005027e 0x23b2057c02d0205 0x20f445688e31f1e) (w 0xf3c6ba87b88207 0x40e08187f88253 0x2824608808f01b5 0x275418387371332)) (q (w 0x3541c4818881b7 0x1ff40bc891f04e2 0x1c2c37886e510d6 0x1cec042808b011e) (w 0xc1c4ea89990e6e 0x1bc403a40d59bf6 0x25b445f8c531332 0x2464404894b10fa))) (q (q (w 0x3e406a87211276 0x29423140d59bf6 0xa9c164835d0f42 0x37f44f986f7045a) (w 0x140478e3f1b42 0x29609f83070b92 0x4ee3fe839d1161 0x35409d80a51ed1)) (q (w 0x37ec1f0813f19be 0x5761ff8005015e 0x1a140ae8f0b013d 0x140578483027e) (w 0xffc06a8cde813f 0x240c786f481ab 0xf8445688e311ea 0x17e42e1415d800a)))) (q (q (q (w 0x13cc0098441001a 0x1ff2006c4830356 0x1b9c488886b02be 0x21404787410df6) (w 0x135c28c8b5b0ede 0x23406a815d001a 0xffc04f8ed3067a 0x37ec07c83e1027e)) (q (w 0x6ba006c005015e 0xc40a180350bf6 0x120c09f80910027 0x63c45f4031800a) (w 0x266437a830712d6 0x1409f808f1c7e 0x247406789d4806b 0x57401a89191162))) (q (q (w 0xd600283e1027e 0x16440dd81a10b49 0x23600281db07ce 0x17e428a8125042d) (w 0x306c02085c300e6 0x3b4c04680350356 0x2bc6fd800d0062 0x36002813f0906)) (q (w 0xc60478cd91409 0xc43fe81291161 0x33944ea87370de2 0xffc09f800d0206) (w 0x52018c005002a 0x3682046c00519a2 0x316204fc13f19b2 0x27c08286770996))))) (q (q (q (q (w 0x5409f8307000a 0x20e204fc13b000a 0x27c057c7ef073a 0xffc0068031011a) (w 0xb1c36880ee8063 0x1bc479e87ad0eea 0xe841cb810b04c2 0x33f4476810313d6)) (q (w 0x22b447187f911ee 0x20f443188e911ce 0x1144af408d87fe 0x32d413088051286) (w 0x1cdc04789991426 0x27e71f86f10eea 0x22d43fa80451189 0x1dd406f809f116e))) (q (q (w 0x1bdc37887190e6e 0x11604789991c7e 0x14b409983890fd9 0x200440786770622) (w 0x9408280050216 0x27e09f8045000a 0x37ba067c2f901e5 0x1adc3c28797150e)) (q (w 0x1eec39b84251772 0x3c450483010f1e 0x247c085837f1bc6 0x1ff44588d75122a) (w 0x27c488886b121e 0x18e409f860d000a 0xdfc5048074813f 0x16b414840d5941e)))) (q (q (q (w 0xdec232833100aa 0x20cc00280751412 0x4fc1308855108e 0x3bc044832080ab) (w 0x1cfc4d3877905da 0x43c02a84290e6e 0x215413080d50212 0x210442288391096)) (q (w 0x27c41988470fde 0x37440394055827e 0x11943d687b5054e 0x4fc1ce880504c2) (w 0x140128393000a 0x1d609f808f16ba 0xc4406681531ba1 0x1d4082809f88ca))) (q (q (w 0x4ec1b480af000a 0x14018805516ba 0x4fc006808d07fe 0x1df435e8b248063) (w 0x245448f80f1039e 0x243c3fe88b11aea 0x11609f8005008a 0x212c42a826101a9)) (q (w 0x1fbc42088451072 0x4fc0228833108e 0xe740758804808b 0x2b7450a86d3027e) (w 0x1fd405a88ba80ab 0x38fc37a8055116a 0x11409d80af027e 0x23401880f91bf6)))))) (q (q (q (q (q (w 0xc6006813f07fe 0x1c440cd80010269 0xb1c36986ff0702 0x98479e86f50f5a) (w 0xe840598397079e 0x1fe467e88ed0206 0x218c47488ad11c6 0x609f8005107a)) (q (w 0x23140408b3f102d 0xac410e8098808b 0x284c7bd82611ed6 0x1bc439b8425008a) (w 0x38fc06d8da31332 0x946c24045811e 0x1409f80450166 0x10947048e18804b))) (q (q (w 0x368c50487db0e6e 0x22c46ba80b306fe 0xc4000813f004a 0x2042012c60d001a) (w 0x1f3c39b8b3f1c12 0x283c1bf83051412 0x37ea022c855027e 0x9840228105012e)) (q (w 0x943f788391096 0xc4000813f000a 0x1ffa012c60d001a 0x1561ce80550172) (w 0x22fc067855b15cd 0x1cdc02a81bf060e 0x4fc71f86f50de2 0x2d7400281cd16ba)))) (q (q (q (w 0x3400080250276 0x9405780310c1a 0xc4006860d0002 0x23b403780228003) (w 0x6cc28d40238ff2 0x112c1bf872d16ea 0x3fc0118acd04c2 0x83c6fd83271da6)) (q (w 0x3f41f3807b01b2 0xc400081db0016 0x609e813f001a 0x4006c0bd11dd) (w 0x960a28da68047 0x1a40838331111d 0x4fc1fd808f033e 0x475780230002))) (q (q (w 0xdf2000c147027a 0x69404a40239f9a 0x293423f4031800a 0x120c01040558002) (w 0x4fc0128e8280df 0x140378025820e 0x1a84274810080eb 0x67a046c0050d3a)) (q (w 0x14037813d00ea 0x4f402a8dfb001a 0x156002800100de 0x1da42bd82c10991) (w 0x53425884b302e6 0x3e4061806900da 0x4fc0718a070912 0x38c0838005027a))))) (q (q (q (q (w 0x2fa03ac005027e 0xd5c139817d170e 0x4fc0718a070bea 0x37ec03a8061000a) (w 0x409e80550912 0x1d623284b880ab 0x12440b48d551da9 0x2560008061000a)) (q (w 0x55422e82d71609 0x6b41488d1d025a 0x184002813d08ca 0x34012819e812f) (w 0x2542d980971bf6 0x9602a8001027a 0x3554124824503f9 0x184248876d02d2))) (q (q (w 0x25c0564095800a 0x9404a85b30122 0x9602a8001000a 0x14353804d11dd) (w 0x18c202ac00111ee 0x124455181691956 0x25e03080050906 0xcc409681a3111d)) (q (w 0x67c002810700d2 0x4f40128061012e 0x3aba04bc0550002 0x25e002809707c2) (w 0x124407b80750c61 0x404cc00500c2 0x16cc06240af804a 0x4f40128097015e)))) (q (q (q (w 0x14f405440af800a 0x362c17d899b142a 0x4844cc86f50516 0x2c6c054cc5319f6) (w 0x4fc551807d0242 0x409e80f91da6 0x1f4c62784bc8167 0x368c24881690166)) (q (w 0x14000813d1da6 0x2bc6fd8097027e 0x2ce02a813d004a 0xcc403e89d90045) (w 0x41c03480a90a7a 0x67c09e813f01ae 0x2bc07c8dfb0166 0x9404b80551da6))) (q (q (w 0x13f2054c001027a 0x1cb42a287791cc2 0x214c022837f108a 0x2bc43b1404590aa) (w 0x3abc030846501ee 0x98402281051bf6 0x2a43f788391096 0x947698055012e)) (q (w 0x14000813d027e 0x16442c18630804b 0x41c6aa800500c2 0xffc0e183e703ce) (w 0x11602a8001004a 0x2dd401b89c31d5d 0x16c56681df0e5a 0x15402287ef10aa)))))))) (q (q (q (q (q (q (w 0xffc03d81c301fe 0x4f409f802501fa 0x132000c1470002 0x3ac09f4025800a) (w 0x1160d3895e806f 0x124407b80751da9 0x32d2026c00500c2 0x1aa02acd8b0036)) (q (w 0x16e002849102d2 0x184248816900ed 0x6088800080d7 0x1e414c82f506a1) (w 0x120c04880010ab2 0x1bc0094075800a 0x4fc0488075021a 0x4e0028483027a))) (q (q (w 0xa44016817b0259 0xb6002848308ca 0x145203ac1170069 0x2d4203bc4f1029a) (w 0x231451188bf060e 0x4744568817116a 0xf8409f806f00ea 0x1d601680f9000a)) (q (w 0x4fc60d804100e5 0x106002848300ee 0x27e401482151551 0x125c24680731866) (w 0x1bc0a7813319ee 0x1dc020800f00ea 0x120c009802d0272 0x4002813f027a)))) (q (q (q (w 0x1d643680c680e7 0x90400a804d02f6 0x128c2ac84650cee 0x295a03cc0050002) (w 0x32d4385893b060e 0x35d204bc84511ce 0x2a672f8999011e 0x256462989971539)) (q (w 0x2be42787211146 0xc1c40f8b51123d 0x3662059cc5b0996 0x1bc439b84cb1c32) (w 0x38641db8158816b 0x2d471f886b123e 0xe6c1ca86a10bc6 0x14d429780a90726))) (q (q (w 0x33cc62d80b3060e 0x95c1ca8e86816b 0x252c057812114ae 0x23c4390887d1ef6) (w 0x1404b80b5109e 0x47467240b5827e 0x33cc059819c8173 0x6c4246876902da)) (q (w 0x2e404b80b50a5a 0x3e43068001027e 0x2ce673807300f2 0x18fc35d81b9014d) (w 0x295c07880850f4a 0x2454488886b123e 0x1a842f184cb1aea 0x2a41c9839b072a))))) (q (q (q (q (w 0x183409f8c5b060e 0x306403980f9000a 0x1cc03c813f012e 0x29e03c80f90172) (w 0x95c16383950c75 0xa2c3d68da11426 0x252c057811d18a6 0x1c8443e89191ef6)) (q (w 0x4fc002884f11e2 0x2d62ca81ba815f 0x3e430680a7015d 0x2d40d8807300f2) (w 0x1e667380010166 0x1840b48b870475 0x1e4053c0210922 0x5ec0c14079800a))) (q (q (w 0x425184650482 0x1b4c02540b3800a 0x3c437a876f0f1e 0x238c4768a3518a6) (w 0x474002813f19fa 0x33b40418b3e8173 0x257c41382b10b16 0x1cdc3ba80371286)) (q (w 0x1bc43698a1515ba 0x131c00482310dea 0x2608e813f011e 0x12419483771ba1) (w 0x73c3ed839300ce 0x246ba8e190d02 0x2540008141000a 0x2cc07c811d027e)))) (q (q (q (w 0x3dac0c98d808013 0xd8c3ed406784c2 0x19c50981211226 0x1241c983c51b46) (w 0x4002813f016a 0x2cc07c811d012a 0x1d1c23883b280cf 0x6043b789830a36)) (q (w 0x243c1fa80f10896 0x208c4a089370e16 0x19c004893310e6 0x1409f811d0172) (w 0x25434280010282 0x28ca004c0b301f2 0x4fc1fa81d903ae 0x19e00280010cf2))) (q (q (w 0xf1468281931a79 0x19c40880b50092 0x2114425884104c2 0x19e4004883d10aa) (w 0x1e404a8001000a 0x26039813d027e 0x32436c807d05d5 0x10c02381570ede)) (q (w 0x1a5426b84ad0072 0x15f46ad82f901c2 0x3924323864315fa 0x52c0a9815b046e) (w 0x6140b482a7024e 0x306c316848d1ba2 0x14000852d0362 0x2cc07c813f012a)))))) (w 0x39827a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,1072086299564918101250582765585),(2,115),(3,55497419014480169914902541066792263694),(4,616565172221135964468888920096),(5,1761313),(6,15705047104),(7,614090803705735640322612805679),(8,1013415479879082017),(9,16712032487),(10,131955824672880),(12,968390482010407065),(13,581894384839842749094849404950),(14,33853797202363193859080249),(15,1058451475145834560),(16,131957167767759),(17,26599578080273431238426646),(18,129206509371456),(19,7261719206000008070234621592002630),(20,5030572429837740257951814373261448),(21,8486511185786645037089),(22,15772475607),(23,3467930593980750763120406401560156361378422831),(24,127008694263962),(25,67707446821755599576367137),(26,337599989592382750654911199718434247278614),(27,886468442723354571917809344534),(28,75264524660126564962795678),(29,86446867004453584793501727),(30,127008022642802),(31,1121523315909517426),(32,132506923622582),(34,15705358438),(35,846820507706706249576388157522),(36,9187564028380088311922),(37,59489890163013391590610494728813535254),(38,131957167677647),(39,6287829258592844106737360927113231),(40,3568530311641635819797157393001582385713922080),(41,1072086299564922611997035716622),(42,2765612308262551602835819556983858742467747862),(44,75264118786715991558070319),(45,614089291514839919324492455958),(46,309521583406471140555536924704),(47,1008911880251473953),(48,1695883),(49,118761685459091),(50,215421214094086426220741001247),(52,1917106),(53,1058459722489675806),(54,15705309280),(55,1080993118689026162),(56,1917109),(57,8671010169315600351264),(58,4543792127700191982446165875540081),(59,15168348274),(60,616566683784274881175597858848),(61,12214255649),(63,1360219041746509859),(64,123707273224246),(67,1010265462141132823407404638240),(70,1121523315305447608),(72,136904366006386),(73,119311441690777),(74,16175161551),(75,326709292092749581805500027191474769887254),(76,136355214188751),(78,9187564044875850326223),(79,8892389107652164239474),(80,9150602992285438263410),(81,2454426607009606124568040807063574),(82,39050757909940111800190972420874821654),(83,131957167612018),(84,21011383261128859875984225805367583030409332776982),(85,1121523315238363289),(86,75264524655622965134262479),(87,326709291727631543595469769000533459656736),(88,71032029548008154830471199),(89,16712032471),(90,15772262557),(91,1121513417552896114),(92,38219645824560843257936328801523073055),(93,1657456611046203439),(96,1013396787844857884),(97,1121528813870399670),(98,9150639027131986133106),(101,123703379820560),(104,1117016410699268112),(105,11806425149669825126432),(107,16644915320),(115,96722920654879799057440800),(116,1013396787845799966),(118,12323339315397743992863),(120,1072090532207275337998464704534),(122,56829527426901544016257403370200367135),(124,14362787926),(125,8855446067260836151329),(126,704545),(136,193),(137,8486470661086244921458),(140,571996912623141076705705459743),(144,26296202859673312393682958),(145,4206335084793312657414),(149,927847081589350431),(150,98415552807026),(152,1269899),(153,1286299),(155,1378164161628233746),(156,74962071826276326110314610),(158,183),(159,46),(163,159),(164,41210611604507597074156980532410581022),(166,1466523),(167,9150643533480191475826),(168,41376886882631254195701503049010987122),(176,10537361542),(177,526949196901974034),(178,792339659411858629095474855966),(180,13557194866),(181,9150639008433979203639),(187,14094516363),(189,15772303499),(191,307039355139001662269479469084),(195,8634116671818506780688),(197,4206091864025759563782),(198,4206235996806088712202),(201,1085496714423672977),(202,129207784521867),(204,41210936219633878815707976101895807121),(205,282280554021248159845097685010),(207,15704965174),(209,127007485648911),(216,136903761952921),(219,1917075),(224,70730499366684499979059314),(231,215421214094086426219935694879),(232,299607786041963093164753674254),(234,38219645824560844143699809809333608480),(267,98968060395688),(280,247723820377620494),(298,554659706595276793534137548833),(301,19442231328228242143259605249863049250),(308,36574286124867380379582496),(317,9150449851754554531870),(323,299607786041985620508739362830),(325,86743637538542289527496718),(333,708172430461504676964849680406),(342,264949393471234821048244518918),(377,136905372663977),(379,9150670556728431075470),(392,118207835979890),(393,13023964330318157512736),(396,1823976541990764550),(400,1841990940500246534),(423,128107534303346),(429,7637861873705840361526),(438,15100780697),(440,15100747921),(451,195611150781955346336275677201),(471,2434136757675242939008448914014232),(496,1058472916629209118),(499,105563720744993),(509,15705161806),(521,14942425704640249831496),(525,411077715827796721407849408258558233034758),(534,128656685801569),(542,131957100494945),(562,14430134386),(569,61146921975065661993044060364001869858),(576,1099002567986659442),(577,129208120270962),(593,1121514514984001650),(600,134705409581170),(601,124808731189362),(612,1121530463808970968),(628,136905641074802),(630,118211057238130),(675,118761685827698),(729,15705358563),(732,1117016964482875506),(739,118761685311602),(792,1116972981198831730),(815,9150593972440189042721),(826,1013428123927109746),(827,118761685434482),(828,1121515066619011186),(832,2398346971400487747601),(872,15089887040847405711394),(873,3449143),(876,3547439),(888,3383583),(892,9150666030035837517881),(893,3547423),(901,8265069173412978876431),(908,3481903),(928,3547457),(938,3383631),(940,3481935),(956,3514721),(982,14206428078128464511811598),(987,19647258389713345988214801),(1051,1008911880251637793),(1082,1008886590141939808),(1100,1121523315305160857),(1178,1008905284121591904),(1211,1080969473349263407),(1214,3383655),(1215,2941249),(1222,9150621011627119288416),(1228,19647110820264355939139598),(1229,3449209),(1230,299615645461891771489036132384),(1240,36574286156372784414244886),(1242,36573843430029008950460454),(1247,3481959),(1256,11142297321521979711530),(1263,13892116495),(1267,11437526296992653131814),(1273,19647258394216945615552526),(1276,116009685147786),(1284,3383607),(1289,195611453197918226425913270294),(1290,3449175),(1294,2547999),(1295,1292563332980850710),(1297,9150593984536427307062),(1299,3514655),(1300,9150593972441799458873),(1305,19647258394225192422604814),(1309,23879015370789649801011222),(1319,1053928081825734717),(1323,14508844000472858901004302),(1326,1121528812594897041),(1331,569510452266649154075951882262),(1349,19647258394225192691040270),(1355,136904298913997),(1358,13208332681418425950255),(1361,15772278926),(1368,1445686270402904086),(1390,3449191),(1396,1080969473349509184),(1406,14094540954),(1429,6715263390866586460175),(1438,16926990841650492131688462),(1439,11806479192865420607517),(1449,819734303528837174),(1460,129206173646947),(1466,3514711),(1475,13893189767),(1478,15101264077),(1479,132506856521932),(1490,10551929453568162258970),(1497,129207381934285),(1512,122105197422654854925770786),(1513,819754099772031030),(1523,1058432783514722319),(1544,7600878300365559554063),(1567,616566985314505793359047762065),(1574,279794095989347741577211330592),(1577,10551929453568162258958),(1581,927847083938684992),(1587,12987052816778924843040),(1626,8486511180284925698087),(1641,927828394320977935),(1650,1080987069696950302),(1651,1080987069697146934),(1657,1080977170870575134),(1661,26296202859679909463449614),(1662,7600923336362504347663),(1664,108202698242195238399959087),(1666,810742502202261534),(1668,864790096045736000),(1674,8265069192108837552161),(1681,1035941172315086919),(1688,128652659474566),(1697,9150666051479267508390),(1701,1035951073422876774),(1704,1080993118353195178),(1705,1053967120931905690),(1716,8486430102296889712670),(1717,1053965470992179231),(1722,8486430115490425069607),(1733,9150620988537844391975),(1737,100949106358957323512569887),(1738,11437373169657520111647),(1740,11806425149670160719904),(1744,23878056036510077672480790),(1745,2398328957001978265617),(1768,132506923409578),(1780,1013430876934217881),(1790,14508844018487257410486286),(1805,108202661326189092844003375),(1823,10551893420373096783894),(1840,37783396393906147640672288),(1857,16108044400),(1858,113643491624268673533354039),(1860,9150512907648506642489),(1879,15704768542),(1950,38219483530618670629929661365341126678),(1968,16926990787607296603275286),(2016,136905372786861),(2029,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe4c013897f167d 0x1400080b709d2 0x29741798bd2804f 0x433c802716a6) (w 0x64c5a94027800a 0x2d402483c517a6 0x23142258027102e 0x22b445a88b11176)) (q (w 0x3e401c86790012 0x4f403c80950166 0x260398001000a 0x433b85c700e9) (w 0x9e002846502f6 0x5940e485a10e15 0x1e343a086fb0ef2 0x14ac2248a9d0f1e))) (q (q (w 0x28431885ad025e 0x2ecc57e858102da 0x9c2968093016a 0x54089817b1a96) (w 0x24000800508ca 0x3682013c073027e 0x2a4744839f1b16 0x47404b8c5b060e)) (q (w 0x2bc67280f9027e 0x1cc306802701f2 0x142013cce70012 0x3d8438c8737072a) (w 0x25ac0b686f70de2 0xec47a8951110a 0x183409f801b0162 0x2140c5401b823a)))) (q (q (q (w 0x3d844d8801706ca 0x21d40e78121189a 0x28a449f893b131a 0x47402a801b11ce) (w 0x12440b48061027e 0x6e02680f9000a 0x213c42985371339 0x20f413d88451096)) (q (w 0xec00d835a8077 0x1840b4804d01f2 0x1409f80270922 0x27a00dc00900e6) (w 0x18c42e3812f0a9a 0x14232811302f6 0x28c47640278002 0x1a4201dc8e311ea))) (q (q (w 0xa1c74280a904b6 0x131c4ae839f0a6e 0x1bd44cd808f0462 0x146a021c11d1c7e) (w 0x112c6808a13003a 0x2b74261804304c2 0x4fc71f86f5142a 0x348a00ec0f9023a)) (q (w 0x1eec348851b0d6e 0x73c07885370ede 0x3a246ba8915123a 0x1409f803b003a) (w 0x9c07c811d0c72 0x7603980090036 0x28a465a8a13121d 0x3e409f811d003a))))) (q (q (q (q (w 0x1cc004801b004e 0x398402e8148803b 0x2114429853710aa 0x7401dc83d04f6) (w 0x2400d802701f2 0xc4c134401d80e6 0x722021ce610b42 0x1dd437d8755000e)) (q (w 0xaa4545404d8efa 0x1af419086d117a2 0x131c63380870826 0x10c1d583a9009a) (w 0x28c08a811b118a 0x288c45888bb1822 0x22dc45688b51186 0x3e400e883910b6))) (q (q (w 0x1cc306813f004e 0x16a00dc01b0012 0x2e1c43a401d823a 0x12440b48061003a) (w 0x7604c80f9000a 0xea021c5370085 0x6c04c80f9003a 0x1840b4835b0012)) (q (w 0x4f4002801b0922 0x6e0278ba48013 0x1409f86f11412 0x125c0ca401d823a) (w 0x1b4c513801a8077 0x1409f87170e36 0xfcc1d7401b823a 0x27cc4cc825d07de)))) (q (q (q (w 0x40a0813f14ae 0x7c55180b8809b 0x2cc07c8005115a 0x37a4533404f8026) (w 0xdc42b2813f00b2 0x2f9c52b40558002 0x41b8813f12ee 0x374402440598012)) (q (w 0x4843d68393054e 0x98402c809519a6 0x1409f811d00aa 0x2400083710026) (w 0x15604a80a68093 0x1d743db80071162 0xc1400183f5009a 0x22ec3e98b2b102e))) (q (q (w 0x216c45b88c50102 0x1409f804f0092 0xdc400986850c1a 0x2cc07c80090002) (w 0x38fc50e80368093 0x474078878f0ede 0x2ba201bc005027e 0x238c026c00106e2)) (q (w 0x14004804100de 0x3a2405286f8809f 0x12408e8035073e 0x350c1258d50806b) (w 0x28cc5458259054e 0x304440b830707ea 0xd44628081117e 0x3e4020806f009e)))))) (q (q (q (q (q (w 0x1409f8483005a 0x66a016c0490012 0xa2c1cc82fd01ca 0x314c0908f3d070e) (w 0x3e40ea87d7023a 0x33f4026802706e2 0x24000800511c6 0x12447a88e910c6)) (q (w 0x22b401688ed04c2 0x1400f8aa3027e 0x18c0bd8630803f 0x1433a855308ca) (w 0xc1406840278002 0x299c13081d114ae 0x4741b6837119a6 0xd609f80010282))) (q (q (w 0x1a043db875d000d 0xfd41b887d30006 0x22ec60888b1102e 0x216c45b88c50102) (w 0x154000813f006a 0xb400f802701f2 0x124004860d000a 0x1e1cf8d8a8007)) (q (w 0x334c51983f50181 0x1f3c18282610002 0x14035401f827e 0x2154074801e804f) (w 0x20f40048001004e 0x20e400283e11096 0xa2001c13d0006 0x1dc0cc814f13f2)))) (q (q (q (w 0x120c000803b0042 0x1409f800f0272 0x4c41b800b03b6 0x12a004c0410006) (w 0xca005ca1515ba 0x3422007c003004a 0x40028c3f0cf2 0x3c07d81930072)) (q (w 0x24001883707ce 0xa9c2428b68801f 0x26fc1778d931c36 0x1dbc3b586d90eb2) (w 0x3f409580f519fa 0x4fc001807b04c2 0x24015800f004a 0x2a007c00311ce))) (q (q (w 0x112c17687170da6 0x4fc07e8d150e16 0x5a404d82548017 0x20dc00284911546) (w 0xc1c00580138006 0x32d403d80fd023a 0x24015800f03de 0x24d2005c13f0006)) (q (w 0x40028c3f0cf2 0x2c07d81930072 0x3c0f7883707ce 0x632005c0030012) (w 0x146c28e80570a62 0x112c6c98fdb05de 0x2dd40098d150e16 0x1cb438c8759144e))))) (q (q (q (q (w 0x197c5148d950e56 0x240158cb50016 0x4fc08e800f03de 0x1ec00283e7032e) (w 0x3412004c00301fa 0x33cc0c98c3f0cf2 0x405a80130362 0xc41b800507ce)) (q (w 0x386a005c009108a 0x16e43d885ad12fa 0x66c0b183530d22 0x98400282ed05f6) (w 0x1202007c331027e 0x386c33484d70b5a 0x285456e8691008e 0x7e002813f1336))) (q (q (w 0x4dc3d8866f0d21 0xc6470d872312fa 0x86002813f0246 0x1c5c0108089001d) (w 0xcc406e811f003e 0xbc2f589e706fe 0x4c68a8d69136a 0x211c419805f0c1a)) (q (w 0xf844258261107a 0x9ec09f807b000a 0x3f4005865f0a6e 0x2600488450006) (w 0x4f4004836d0001 0x34001c00307ce 0x47418880f88013 0x10b400a400b820a)))) (q (q (q (w 0x3e00080050156 0x11ca009c4d5030d 0xe54164860f0f4a 0x33ec4f98dfd00a6) (w 0x10a200ac307023a 0x68c00a401f9562 0x4c35389531112 0xcc421e8061025a)) (q (w 0x1434280691d06 0x3c07c813f0b92 0x2bf40d8400f80da 0x12c4259814d0992) (w 0x30c03480050002 0x12942cd400f801e 0x119469881c102ee 0x1404880010946))) (q (q (w 0x5bc0bf4013836e 0x106c15586a7174a 0x27440288a271b32 0x1cb405d873700fe) (w 0x1e94045801d0036 0x4740788a570702 0xe6c1ca801301f2 0xcc41308307189a)) (q (w 0x1403480451d06 0x56007813f0b66 0x121400c8a3b07f5 0x151c2768afd0892) (w 0x4fc000855908ca 0x8600285b30122 0x366415586a702fd 0x1cdc03f89d100a2))))))) (q (q (q (q (q (w 0xe5400e801b0176 0x313452b87a50736 0xcc413080f1060e 0x1403480451d06) (w 0x8407c801b827e 0x540cb81330016 0x2e3a005c00f000a 0x4c0b08afd069e)) (q (w 0x16cc00084a308ca 0xdc1fd4013800a 0x4c07c80ad008a 0x3c2d980910016) (w 0x2600180050012 0x3abc0048003033d 0xc75740098006 0x11240768d528017))) (q (q (w 0xe0412c85df0bb6 0x1bd437b86d30eb2 0x4c41a783311c7e 0x4bc08c8d3107f6) (w 0x4fc01e80c5020a 0x6dc03480050002 0x4e0b580d6801f 0x23c22484bf07f5)) (q (w 0x4c67d802300fa 0x3c07c811d0a6e 0x35c034806d0662 0x67c0048003027e) (w 0x287c71f400f8006 0x540038b3c802b 0x277c48f4007811e 0x28c021802319f6)))) (q (q (q (w 0x11400985370662 0x47406b806900da 0x3e40cf813f001a 0xc2d98005018a) (w 0x4f40058009001e 0x240018d6a8013 0x232004c0031d5e 0x25dc00f8393171a)) (q (w 0x3e410b811d1f82 0x159401f889906e2 0x141988001027e 0x19d40988d308017) (w 0x6dc00080050062 0x32c3538a4e801f 0x4740328da306da 0x2c009800f01f2))) (q (q (w 0x240008141027e 0x67c034833100e2 0x542005c003001a 0x128c00c8d310262) (w 0x2440db8001152e 0xab2007c0050b66 0x34c1f6816f002e 0x27440e3829b01ce)) (q (w 0x3a0c00d89771a62 0x2ec38c8a270e6e 0x1cb4504809d00c2 0xe041fd87a50e56) (w 0x3e408e803701e2 0x40028371001e 0x1a419881b70012 0x2c0228261001a))))) (q (q (w 0x3e09f8003033e 0x1c03e82f707f5 0x3e4741811d03a2 0x35c00980c5189a) (w 0x16cc0228261001e 0x4fc0cf800d0016 0xc0348331000a 0x22001c0031d5e)) (q (w 0x4f400180010022 0x111028e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h40 h59 h61 h95 h97 h109 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,Z796,Z1534,Z2691⟩,⟨⟨Z309,Z4011,Z309,Z309⟩,Z967,(R u98 Z1841 98),(R Z3016 u126 126)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,Z1187,(R u98 Z2145 98),Z3491⟩,⟨Z650,(R (R Z1367 u31 31) u59 59),Z2329,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,Z820,Z1617,(R Z2751 u125 125)⟩,⟨⟨Z341,Z4029,Z341,Z341⟩,(R u82 Z1011 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,Z1223,Z2211,Z3559⟩,⟨Z698,Z1402,(R (R Z2458 u47 47) u64 64),Z3829⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,(R u18 Z894 18),(R u98 Z1736 98),Z2898⟩,⟨⟨Z385,Z4047,Z385,Z385⟩,Z1071,(R (R Z2010 u111 111) u119 119),(R Z3203 u64 64)⟩,⟨⟨Z565,(R Z4140 u126 126),Z565,Z565⟩,Z1268,Z2236,Z3619⟩,⟨Z729,Z1437,(R u98 (R u82 Z2577 82) 98),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,Z935,Z1792,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4065,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),Z2093,Z3359⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,(R u18 Z1303 18),Z2266,Z3703⟩,⟨Z780,Z1490,(R (R Z2646 u119 119) u123 123),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,Z807,(R u127 (R u95 Z1583 95) 127),Z2697⟩,⟨⟨Z316,(R Z4015 u126 126),Z316,Z316⟩,(R u18 Z974 18),(R u109 Z1880 109),Z3087⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1192,(R u98 Z2154 98),Z3498⟩,⟨(R u109 Z654 109),(R u95 Z1373 95),Z2344,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,Z824,(R (R Z1631 u31 31) u64 64),Z2768⟩,⟨⟨Z345,(R Z4033 u126 126),Z345,Z345⟩,Z1026,(R u98 Z1938 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z544,Z4119,Z544,Z544⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨Z705,Z1407,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3847⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3974,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z903 82),Z1746,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4051,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1081 18),(R u40 Z2017 40),Z3321⟩,⟨⟨Z590,Z4144,Z590,Z590⟩,Z1280,Z2250,Z3639⟩,⟨(R (R Z748 u31 31) u47 47),Z1442,Z2594,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,Z940,(R Z1796 u97 97),Z2965⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),Z3441⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,(R u82 Z1322 82),Z2270,Z3719⟩,⟨Z784,Z1504,Z2655,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3940,(R u65 Z29 65),(R u65 Z29 65)⟩,Z812,(R u127 (R u95 Z1592 95) 127),(R u61 Z2718 61)⟩,⟨⟨Z328,Z4019,Z328,Z328⟩,(R u18 Z985 18),(R u109 Z1892 109),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,Z1210,Z2166,Z3521⟩,⟨(R u109 Z663 109),(R Z1391 u123 123),(R u109 Z2359 109),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3960 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z838 1) 18),(R Z1658 u128 128),Z2789⟩,⟨⟨Z351,Z4038,Z351,Z351⟩,Z1053,(R Z1955 u104 104),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z548,(R Z4123 u126 126),Z548,Z548⟩,Z1235,Z2226,Z3582⟩,⟨Z716,Z1423,Z2525,Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3978,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z910 82),Z1778,(R u61 Z2930 61)⟩,⟨⟨(R Z405 u104 104),Z4057,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1088 18),(R u40 Z2025 40),Z3328⟩,⟨⟨Z597,Z4149,Z597,Z597⟩,Z1287,Z2255,Z3665⟩,⟨(R u95 Z756 95),(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z281,Z3996,Z281,Z281⟩,Z952,(R u40 (R u34 Z1810 34) 40),Z2981⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1157 95),(R Z2114 u97 97),Z3460⟩,⟨⟨Z620,(R Z4166 u126 126),Z620,Z620⟩,(R u82 Z1329 82),(R u109 Z2307 109),Z3730⟩,⟨Z788,Z1514,Z2671,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3945,(R u1 Z89 1),(R u1 Z89 1)⟩,Z816,(R u127 (R u95 Z1598 95) 127),Z2745⟩,⟨⟨Z332,Z4025,Z332,Z332⟩,(R u82 Z1000 82),(R Z1901 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z529,Z4110,Z529,Z529⟩,Z1215,(R (R Z2193 u47 47) u59 59),Z3540⟩,⟨Z677,Z1398,Z2370,Z3813⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),Z2859⟩,⟨⟨Z374,Z4043,Z374,Z374⟩,Z1064,(R (R Z2006 u104 104) u111 111),(R u61 Z3185 61)⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,Z1248,Z2230,Z3615⟩,⟨Z721,Z1430,(R u34 (R u18 Z2551 18) 34),Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,Z917,Z1782,Z2947⟩,⟨⟨(R u1 Z415 1),Z4061,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1109 82),Z2067,Z3339⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,(R u18 Z1296 18),Z2259,Z3684⟩,⟨(R Z772 u111 111),(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3904⟩⟩,⟨⟨⟨Z289,Z4007,Z289,Z289⟩,Z963,(R u98 Z1828 98),Z2995⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1182,(R u34 Z2125 34),Z3465⟩,⟨(R Z643 u45 45),Z1341,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3762⟩,⟨Z792,Z1527,Z2680,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3933,(R u1 Z14 1),(R u1 Z14 1)⟩,Z797,Z1538,Z2692⟩,⟨⟨Z310,Z4012,Z310,Z310⟩,Z970,(R Z1850 u104 104),(R Z3017 u126 126)⟩,⟨⟨(R Z510 u66 66),Z4093,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1189,(R u98 Z2148 98),Z3493⟩,⟨(R u109 Z651 109),(R u95 Z1368 95),Z2341,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z821,(R (R Z1628 u31 31) u64 64),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z342,Z4030,Z342,Z342⟩,(R u82 Z1012 82),(R u40 (R u34 Z1918 34) 40),(R Z3123 u128 128)⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,Z1224,(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z702,Z1403,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3830⟩⟩,⟨⟨⟨Z186,Z3970,Z186,Z186⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,Z1072,(R u40 Z2013 40),Z3317⟩,⟨⟨Z572,Z4141,Z572,Z572⟩,Z1271,Z2241,Z3620⟩,⟨Z735,Z1439,(R u98 (R u82 Z2583 82) 98),Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3987,(R u65 Z233 65),(R u65 Z233 65)⟩,Z936,(R Z1793 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4067,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1121 82),(R u109 Z2096 109),Z3395⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,(R u18 Z1305 18),Z2267,Z3704⟩,⟨Z781,(R Z1498 u125 125),Z2647,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R u127 (R u95 Z1586 95) 127),Z2699⟩,⟨⟨Z317,(R Z4016 u126 126),Z317,Z317⟩,(R u18 Z981 18),Z1881,Z3091⟩,⟨⟨Z518,(R Z4101 u126 126),Z518,Z518⟩,Z1199,(R u98 Z2157 98),Z3500⟩,⟨(R u109 Z657 109),(R u95 Z1379 95),Z2345,Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,Z826,(R u95 Z1637 95),Z2778⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,Z1027,(R u98 Z1948 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z545,Z4120,Z545,Z545⟩,Z1228,(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨Z711,Z1412,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3975,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z906 82),Z1763,Z2912⟩,⟨⟨(R Z402 u104 104),Z4053,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1082 18),(R u40 Z2019 40),Z3324⟩,⟨⟨Z593,Z4145,Z593,Z593⟩,Z1282,Z2252,Z3641⟩,⟨(R (R Z749 u31 31) u47 47),Z1447,Z2604,Z3895⟩⟩,⟨⟨⟨Z244,Z3993,Z244,Z244⟩,Z941,Z1799,Z2966⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2103 109),Z3445⟩,⟨⟨Z617,Z4163,Z617,Z617⟩,(R u82 Z1323 82),Z2271,Z3721⟩,⟨Z785,Z1510,Z2656,(R Z3917 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z813,(R u127 (R u95 Z1594 95) 127),Z2732⟩,⟨⟨Z329,Z4020,Z329,Z329⟩,(R u82 Z997 82),(R u109 Z1893 109),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,Z1211,Z2170,Z3524⟩,⟨(R u109 Z664 109),Z1394,(R u109 Z2362 109),Z3794⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z2795⟩,⟨⟨Z352,Z4039,Z352,Z352⟩,Z1057,Z1958,(R u61 Z3182 61)⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,Z1236,Z2227,Z3602⟩,⟨Z718,Z1424,(R Z2537 u97 97),Z3860⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3979,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z912 82),Z1779,(R u61 Z2931 61)⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,(R u82 Z1103 82),(R u40 Z2028 40),Z3333⟩,⟨⟨Z599,(R Z4151 u126 126),Z599,Z599⟩,Z1288,Z2256,Z3670⟩,⟨(R u95 Z758 95),(R u61 Z1465 61),(R (R Z2620 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z282,Z3999,Z282,Z282⟩,Z953,(R u40 (R u34 Z1811 34) 40),Z2989⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1158,Z2117,Z3462⟩,⟨⟨Z621,(R Z4167 u126 126),Z621,Z621⟩,(R u82 Z1331 82),(R u109 Z2309 109),Z3756⟩,⟨Z789,Z1515,Z2673,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,Z817,(R u127 (R u95 Z1599 95) 127),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,(R u82 Z1007 82),Z1905,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,Z1217,(R (R Z2195 u47 47) u59 59),Z3542⟩,⟨Z690,Z1399,(R Z2381 u126 126),Z3823⟩⟩,⟨⟨⟨Z174,Z3965,Z174,Z174⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1720 34),(R u40 Z2871 40)⟩,⟨⟨Z380,Z4044,Z380,Z380⟩,Z1065,(R (R Z2007 u104 104) u119 119),(R u61 Z3186 61)⟩,⟨⟨Z559,Z4137,Z559,Z559⟩,Z1260,Z2231,Z3616⟩,⟨Z723,Z1432,(R u34 (R u18 Z2557 18) 34),Z3864⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3983,(R u65 Z226 65),(R u65 Z226 65)⟩,Z922,Z1789,Z2948⟩,⟨⟨(R u1 Z417 1),Z4062,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1113 82),Z2080,Z3351⟩,⟨⟨Z606,Z4155,Z606,Z606⟩,(R u18 Z1297 18),Z2261,Z3686⟩,⟨Z777,(R u95 Z1484 95),(R (R Z2642 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨Z293,Z4008,Z293,Z293⟩,Z964,(R u98 Z1829 98),Z3001⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1184,(R u34 Z2131 34),Z3467⟩,⟨Z645,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3763⟩,⟨Z793,Z1528,Z2681,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3934,(R u1 Z16 1),(R u1 Z16 1)⟩,Z804,Z1540,Z2693⟩,⟨⟨Z314,Z4013,Z314,Z314⟩,(R u18 Z971 18),Z1852,Z3071⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1190,(R u98 Z2151 98),Z3495⟩,⟨Z652,Z1370,Z2342,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,Z822,(R (R Z1629 u31 31) u64 64),Z2753⟩,⟨⟨Z343,Z4031,Z343,Z343⟩,Z1021,(R u98 Z1936 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z542,Z4117,Z542,Z542⟩,Z1225,(R Z2218 u111 111),Z3561⟩,⟨Z703,Z1404,(R (R Z2483 u104 104) u111 111),Z3832⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,(R u82 Z901 82),(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z391,(R Z4049 u126 126),Z391,Z391⟩,Z1076,(R u40 Z2014 40),Z3318⟩,⟨⟨Z586,Z4142,Z586,Z586⟩,Z1274,Z2242,Z3632⟩,⟨(R Z745 u31 31),Z1440,(R u98 (R u82 Z2586 82) 98),Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R u65 Z237 65),(R u65 Z237 65)⟩,Z937,(R Z1794 u97 97),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4068,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1126,(R u109 Z2097 109),Z3434⟩,⟨⟨Z614,Z4160,Z614,Z614⟩,(R u18 Z1306 18),Z2268,Z3706⟩,⟨Z782,Z1500,Z2652,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,(R u127 (R u95 Z1588 95) 127),Z2700⟩,⟨⟨Z318,Z4017,Z318,Z318⟩,(R u18 Z982 18),(R u109 Z1886 109),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,Z1200,(R u98 Z2160 98),Z3505⟩,⟨(R u109 Z659 109),Z1381,(R u109 Z2356 109),Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z833 1) 18),(R u95 Z1638 95),Z2782⟩,⟨⟨Z347,Z4035,Z347,Z347⟩,Z1039,(R u98 Z1949 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z546,Z4121,Z546,Z546⟩,Z1229,Z2223,Z3578⟩,⟨Z714,Z1413,Z2488,Z3849⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,(R u82 Z907 82),Z1768,(R u61 Z2919 61)⟩,⟨⟨(R Z403 u104 104),Z4054,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1083 18),(R u40 Z2020 40),Z3325⟩,⟨⟨Z594,Z4147,Z594,Z594⟩,Z1285,Z2253,Z3644⟩,⟨(R (R Z750 u31 31) u47 47),(R u61 Z1454 61),(R (R Z2615 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,Z949,(R u40 (R u34 Z1800 34) 40),Z2977⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1154 u31 31) u55 55),Z2106,Z3449⟩,⟨⟨Z618,(R Z4164 u126 126),Z618,Z618⟩,(R u82 Z1325 82),Z2273,Z3722⟩,⟨Z786,Z1512,Z2665,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3943,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z814,(R u127 (R u95 Z1595 95) 127),Z2733⟩,⟨⟨Z330,Z4022,Z330,Z330⟩,(R u82 Z998 82),Z1894,Z3111⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,Z1212,Z2174,Z3536⟩,⟨Z665,Z1395,(R u109 Z2364 109),Z3799⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3962,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),(R Z2804 u126 126)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1058,(R (R Z1984 u47 47) u55 55),(R u61 Z3183 61)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1239,Z2228,Z3613⟩,⟨Z719,Z1426,(R Z2538 u97 97),Z3861⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3980 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z914 82),Z1780,Z2932⟩,⟨⟨(R u1 Z411 1),Z4059,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1107 82),(R u40 Z2031 40),Z3335⟩,⟨⟨Z600,(R Z4152 u126 126),Z600,Z600⟩,(R u18 Z1290 18),Z2257,Z3680⟩,⟨(R u95 Z764 95),(R u61 Z1466 61),Z2623,Z3902⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z961,(R u34 Z1813 34),Z2990⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1160 95),(R u34 Z2119 34),Z3463⟩,⟨Z630,(R u82 Z1332 82),(R u109 Z2311 109),Z3758⟩,⟨Z790,Z1516,Z2678,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,(R u95 Z1600 95),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,(R u82 Z1008 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z531,Z4112,Z531,Z531⟩,Z1218,(R (R Z2196 u47 47) u59 59),Z3543⟩,⟨Z694,Z1400,Z2435,Z3826⟩⟩,⟨⟨⟨Z175,Z3966,Z175,Z175⟩,(R u18 Z890 18),(R u34 (R Z1729 u2 2) 34),(R u40 Z2878 40)⟩,⟨⟨Z382,Z4045,Z382,Z382⟩,Z1069,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u61 Z3187 61)⟩,⟨⟨Z562,Z4138,Z562,Z562⟩,Z1265,Z2233,Z3617⟩,⟨Z724,Z1433,(R u34 (R u18 Z2560 18) 34),Z3865⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,Z924,Z1790,Z2958⟩,⟨⟨(R u1 Z420 1),Z4063,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1115 82),(R Z2089 u45 45),Z3352⟩,⟨⟨Z607,Z4156,Z607,Z607⟩,(R u18 Z1299 18),Z2262,Z3688⟩,⟨Z778,(R u95 Z1485 95),(R Z2643 u119 119),Z3907⟩⟩,⟨⟨⟨Z300,Z4009,Z300,Z300⟩,Z965,(R u98 Z1839 98),Z3007⟩,⟨⟨Z488,Z4085,Z488,Z488⟩,Z1185,(R u34 Z2132 34),Z3488⟩,⟨Z646,(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3764⟩,⟨Z794,Z1529,Z2682,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3935,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z805,(R Z1548 u126 126),Z2696⟩,⟨⟨Z315,Z4014,Z315,Z315⟩,(R u18 Z972 18),(R Z1877 u45 45),Z3085⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,Z1191,(R u98 Z2152 98),Z3496⟩,⟨(R u109 Z653 109),(R u95 Z1372 95),Z2343,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,Z823,(R (R Z1630 u31 31) u64 64),Z2767⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,Z1023,(R u98 Z1937 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,Z1226,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z704,Z1406,(R (R Z2484 u111 111) u128 128),Z3842⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3973,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,(R u18 Z1077 18),(R u40 Z2016 40),Z3319⟩,⟨⟨Z588,Z4143,Z588,Z588⟩,Z1277,Z2249,Z3637⟩,⟨(R (R Z747 u31 31) u47 47),Z1441,(R u98 (R u82 Z2587 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3989,(R u65 Z238 65),(R u65 Z238 65)⟩,Z938,(R Z1795 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,Z2100,Z3439⟩,⟨⟨Z615,(R Z4161 u126 126),Z615,Z615⟩,(R u82 Z1316 82),Z2269,Z3716⟩,⟨Z783,Z1503,Z2654,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3939 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z811,(R u127 (R u95 Z1589 95) 127),(R u61 Z2709 61)⟩,⟨⟨Z320,Z4018,Z320,Z320⟩,(R u18 Z983 18),(R u109 Z1887 109),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,Z1202,(R u98 Z2161 98),Z3517⟩,⟨(R u109 Z660 109),(R u95 Z1384 95),(R u109 Z2357 109),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z836 1) 18),(R u95 Z1640 95),Z2783⟩,⟨⟨Z350,Z4036,Z350,Z350⟩,Z1048,(R u98 Z1950 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,Z1231,Z2224,Z3579⟩,⟨Z715,Z1418,Z2513,Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3977,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z909 82),Z1777,Z2922⟩,⟨⟨(R Z404 u104 104),Z4056,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1087 18),(R u40 Z2021 40),Z3327⟩,⟨⟨Z595,Z4148,Z595,Z595⟩,Z1286,Z2254,Z3661⟩,⟨(R u95 Z753 95),(R u61 Z1456 61),(R (R Z2616 u55 55) u59 59),Z3897⟩⟩,⟨⟨⟨Z275,Z3995,Z275,Z275⟩,Z950,(R u34 Z1802 34),Z2978⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2109 109),Z3452⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,(R u82 Z1328 82),Z2275,Z3724⟩,⟨Z787,Z1513,Z2670,Z3919⟩⟩⟩,⟨⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z815,(R u127 (R u95 Z1597 95) 127),Z2736⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,(R u82 Z999 82),(R u109 Z1898 109),Z3113⟩,⟨⟨Z528,Z4109,Z528,Z528⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3539⟩,⟨Z671,Z1397,Z2368,Z3800⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3963,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2805 u126 126)⟩,⟨⟨(R u40 Z362 40),Z4042,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1059,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u61 Z3184 61)⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,Z1247,Z2229,Z3614⟩,⟨Z720,Z1429,(R Z2539 u97 97),Z3862⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3981,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 (R Z916 u66 66) 82),Z1781,Z2946⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1108 82),Z2064,Z3337⟩,⟨⟨Z604,Z4153,Z604,Z604⟩,(R u18 Z1293 18),Z2258,Z3683⟩,⟨(R u95 Z767 95),(R u61 Z1467 61),Z2636,Z3903⟩⟩,⟨⟨⟨Z288,Z4006,Z288,Z288⟩,Z962,(R u98 Z1827 98),Z2994⟩,⟨⟨(R u65 Z452 65),(R Z4078 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1178 u119 119),(R u34 Z2122 34),Z3464⟩,⟨Z632,Z1337,(R u109 Z2320 109),Z3760⟩,⟨Z791,Z1525,Z2679,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,Z819,Z1606,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z336,Z4028,Z336,Z336⟩,(R u82 Z1009 82),(R u40 (R u34 Z1916 34) 40),(R Z3121 u123 123)⟩,⟨⟨Z532,(R Z4113 u126 126),Z532,Z532⟩,Z1222,Z2198,Z3553⟩,⟨Z695,Z1401,(R u40 Z2453 40),Z3828⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,(R u18 Z891 18),(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z384,Z4046,Z384,Z384⟩,Z1070,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3195⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,Z1267,Z2235,Z3618⟩,⟨Z726,Z1436,(R u34 (R u18 Z2561 18) 34),Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,Z926,Z1791,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z4064 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1119 82),(R u109 Z2091 109),Z3357⟩,⟨⟨Z608,(R Z4157 u126 126),Z608,Z608⟩,(R u18 Z1302 18),Z2265,Z3697⟩,⟨Z779,(R u95 Z1487 95),(R (R Z2645 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨Z308,Z4010,Z308,Z308⟩,Z966,(R u98 Z1840 98),(R Z3012 u126 126)⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,Z1186,(R u34 Z2134 34),Z3489⟩,⟨(R u109 Z648 109),(R (R Z1366 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3765⟩,⟨Z795,Z1532,Z2690,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
