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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133056342933606) (lf 90119) (lf 90119)) (lf 15637749897) (lf 893005) (lf 3350935)) (node (lf 43433863667727) (lf 62126769446929) (lf 136903761928345) (lf 3187075)) (node (lf 118208171548823) (lf 1515577) (lf 7181262891) (lf 10603986974)) (node (lf 53328528777233) (lf 1433759) (lf 207815348928570) (lf 12483035194))) (node (node (lf 4764852231) (lf 129205167022219) (lf 6510206993) (lf 3440975)) (node (lf 88520417992841) (lf 32439284441139) (lf 1089999767986790562) (lf 117657408552976)) (node (lf 84628054252200188107210760) (lf 136901614297257) (lf 16175177901) (lf 1335363)) (node (lf 1466531) (lf 811075) (lf 3482023) (lf 131954281152576))) (node (node (lf 110511187370119) (lf 11611234445) (lf 5973385237) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 8929043885775664726162) (lf 128108608643239) (lf 117657945423896)) (node (lf 10671579283) (lf 3959840795) (lf 7718199347) (lf 16643981347)) (node (lf 56628003282983) (lf 127007083520135) (lf 3522847) (lf 126457662455886))) (node (node (lf 13624270987) (lf 11879702695) (lf 53332287348821) (lf 3244397)) (node (lf 17044108140551) (lf 12685058197) (lf 132506789404841) (lf 786460)) (node (lf 10671579279) (lf 11658617006051033448476) (lf 1117027414004498612) (lf 105565330604086)) (node (lf 1384489) (lf 15638012103) (lf 3522863) (lf 15704342624)))) (node (node (node (node (lf 9518817198302440800262) (lf 136355146301546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 1504245711217672206) (lf 3473729)) (node (lf 96216999387271) (lf 106114751766673) (lf 136354006106264) (lf 3342715)) (node (lf 118208171532435) (lf 35737953558553) (lf 130307900137643) (lf 128653464518686)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 1941693) (lf 128655343566906))) (node (node (lf 10134560903) (lf 8633913990596238000266) (lf 7584096329) (lf 3277139)) (node (lf 792713258540826760) (lf 63225610002451) (lf 958565) (lf 131951059927056)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 1657386792527921200) (lf 14362632278)) (node (lf 1384611) (lf 1867976) (lf 3162391) (lf 14362001475))) (node (node (lf 1138699) (lf 15906250925) (lf 1540279456911474758) (lf 3260771)) (node (lf 14161191059) (lf 7852171315) (lf 127558852821158) (lf 128653061865496)) (node (lf 12550627467) (lf 12685107371) (lf 133605898215603) (lf 105564793733166)) (node (lf 88859811120682653817520134) (lf 127008023044231) (lf 3260709) (lf 136353267253326))) (node (node (lf 95117487743115) (lf 1450033) (lf 53332287348761) (lf 3482023)) (node (lf 30238650327059) (lf 31339772698647) (lf 136905372803273) (lf 16107044892)) (node (lf 18144022470681) (lf 12953559221) (lf 1693419988130267192) (lf 12214599734)) (node (lf 3288670217) (lf 15638012041) (lf 3326259) (lf 15435874405)))) (node (node (node (lf 1204363) (lf 90068884478223274941366282) (lf 13893189774) (lf 3178821)) (node (lf 113811198713999) (lf 132504104607913) (lf 14161633435) (lf 9663905808)) (node (lf 118209782145159) (lf 66524816023605) (lf 129758144315562) (lf 11678277678)) (node (lf 105563922088088) (lf 12953559225) (lf 3195139) (lf 12885450816))) (node (node (lf 13355835527) (lf 4094009387) (lf 12470512450370236071954) (lf 3424599)) (node (lf 1204243) (lf 102816485367955) (lf 2007269) (lf 86871619387416)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 16175169712) (lf 15435874339)) (node (lf 1482921) (lf 98530627489893313900199942) (lf 3522841) (lf 15704342595))) (node (node (lf 2885804043) (lf 8707709976289488486540) (lf 118211661586583) (lf 3424615)) (node (lf 12013756563) (lf 7852236853) (lf 1908841) (lf 10603446300)) (node (lf 10478020867438799962124) (lf 846779546229620890) (lf 133605831098546) (lf 11677728814)) (node (lf 127004935774343) (lf 1035945575865442438) (lf 3309863) (lf 126458199326806))) (node (node (lf 25840603766799) (lf 62125695688745) (lf 53332287332377) (lf 3342709)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 9150666052579048063144) (lf 10940039198)) (node (lf 35736342749209) (lf 1581239) (lf 136905574121688) (lf 128655075131446)) (node (lf 12416524455) (lf 58829174300683) (lf 3473719) (lf 16107044965)))) (node (node (node (lf 1105927) (lf 129205167038635) (lf 7583948877) (lf 3293511)) (node (lf 113811198697607) (lf 8855301943827497320616) (lf 106994141370980030466244642) (lf 102264245534736)) (node (lf 7896026205551489900678) (lf 136901614297269) (lf 13429720636300764741676) (lf 12483584058)) (node (lf 417827) (lf 869298094524989600) (lf 3293443) (lf 12885729344))) (node (node (lf 7305658333200028598407) (lf 3288702989) (lf 16309182611) (lf 3318163)) (node (lf 5570224147) (lf 133603213631667) (lf 1612345848116297766) (lf 102264782405656)) (node (lf 32437673631771) (lf 4094124083) (lf 7852679267) (lf 16107044899)) (node (lf 1876149) (lf 127007486189767) (lf 3408159) (lf 117661569302606))) (node (node (lf 11476770955) (lf 1360113478899417102) (lf 972895731106496662) (lf 3211625)) (node (lf 99516071190675) (lf 16443154611) (lf 108807751456828358694338600) (lf 12482723868)) (node (lf 1288047087694594070) (lf 35738222026781) (lf 16712114419) (lf 131953073193006)) (node (lf 6715398561535624495238) (lf 729161) (lf 3408175) (lf 136353804124246))) (node (node (lf 43433863536651) (lf 35737416605713) (lf 66526963769369) (lf 3449251)) (node (lf 87421443301523) (lf 12282388647) (lf 1925227) (lf 105563719991326)) (node (lf 53330676293663) (lf 1532079) (lf 1121530463204868280) (lf 105565599039546)) (node (lf 11879653513) (lf 129206509461643) (lf 3391803) (lf 16643981413))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 630797) (lf 3375425)) (node (lf 87420906365067) (lf 132503030849709) (lf 136354006221000) (lf 3219847)) (node (lf 100615582834823) (lf 35737953558581) (lf 13355929156955920744490) (lf 10604027934)) (node (lf 53330676293661) (lf 864793395251757214) (lf 2007277) (lf 12483076154))) (node (node (lf 2617434119) (lf 6862972516324592599178) (lf 7583948817) (lf 3457359)) (node (lf 97317584773263) (lf 63225610018867) (lf 827491) (lf 9664462864)) (node (lf 101715094462601) (lf 136901614297241) (lf 1080994218402152620) (lf 13825064995)) (node (lf 1859747) (lf 696393) (lf 3514795) (lf 133053792796736))) (node (node (lf 92919001391241) (lf 15906218155) (lf 7852433429) (lf 3539297)) (node (lf 10134659219) (lf 1482805) (lf 128108608413863) (lf 10201333784)) (node (lf 10671579275) (lf 3959775259) (lf 63228563054643) (lf 16644333688)) (node (lf 56628540203047) (lf 127008023109831) (lf 3178789) (lf 128656685744206))) (node (node (lf 11476885643) (lf 96218744414351) (lf 66526426882133) (lf 3285391)) (node (lf 30238650343447) (lf 16443154581) (lf 136904835915977) (lf 1875996)) (node (lf 10671546511) (lf 12953559227) (lf 2039929) (lf 12214362166)) (node (lf 3288670247) (lf 13490512009) (lf 3162419) (lf 16107044960)))) (node (node (node (node (lf 1138823) (lf 133057014022256) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 113813078204559) (lf 3506497)) (node (lf 113809185431687) (lf 132504104607917) (lf 1728715) (lf 3416479)) (node (lf 118209782145171) (lf 66524816023607) (lf 129207851638955) (lf 131951999451166)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 16376496316) (lf 131953878499386))) (node (node (lf 11208302727) (lf 8633913991695749628042) (lf 7584096273) (lf 3293523)) (node (lf 792721505079378060) (lf 92487031301390908245950482) (lf 1876195) (lf 133050571571216)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 132507057856689) (lf 786467)) (node (lf 1417379) (lf 1630279) (lf 3293463) (lf 786499))) (node (node (lf 1006739467) (lf 12684992653) (lf 1540279456911474710) (lf 3309923)) (node (lf 10403111059) (lf 4094107701) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 837756402512576650) (lf 12550824107) (lf 134156727894226) (lf 11677491246)) (node (lf 127005338443943) (lf 963883583378350214) (lf 3309861) (lf 14362083414))) (node (node (lf 9664831626) (lf 35737416622125) (lf 66526426882121) (lf 3539313)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 136905372803241) (lf 16241279004)) (node (lf 18144022470673) (lf 12953559213) (lf 1693419988130136120) (lf 12214640694)) (node (lf 7046832169) (lf 1044953874296258696) (lf 3359031) (lf 15436914790)))) (node (node (node (lf 1335435) (lf 90068884532266470469812234) (lf 13893157006) (lf 3293509)) (node (lf 113810124955787) (lf 132503030800529) (lf 14094516378) (lf 86871082516496)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 1062978719843958954) (lf 12214255651)) (node (lf 105563922088080) (lf 12953559217) (lf 3227907) (lf 113262583201856))) (node (node (lf 11208417415) (lf 3020251149) (lf 16309215443) (lf 3473751)) (node (lf 1812111379) (lf 133603213615283) (lf 1892455) (lf 10939990040)) (node (lf 1269787) (lf 7084382990303170461848) (lf 16175136944) (lf 15436374118)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 3244315) (lf 16107044931))) (node (node (lf 2885902347) (lf 1433647) (lf 118761685926086) (lf 3457383)) (node (lf 14161240211) (lf 7852171285) (lf 66528037642343) (lf 1335324)) (node (lf 1302559) (lf 1548349) (lf 2007157) (lf 15369355310)) (node (lf 127005875364007) (lf 1646665) (lf 3162411) (lf 128657222615126))) (node (node (lf 43432789811215) (lf 35737416622097) (lf 66526426865689) (lf 3252619)) (node (lf 47832447049751) (lf 12416639155) (lf 8855486620552901755048) (lf 95668115193886)) (node (lf 53328528793625) (lf 1581231) (lf 136905574121656) (lf 131953610063926)) (node (lf 11342766217) (lf 12175328511995280900106) (lf 3506487) (lf 16108003440)))) (node (node (node (lf 1006706695) (lf 129204227498123) (lf 6510207049) (lf 3342663)) (node (lf 113811198828687) (lf 8855301943827497320592) (lf 133606435250403) (lf 105562780467216)) (node (lf 7896026205551422750854) (lf 106115288719513) (lf 16175177963) (lf 12885426211)) (node (lf 811043) (lf 581699) (lf 3326211) (lf 15369502784))) (node (node (lf 84122371432583) (lf 7315365933) (lf 133055269986450) (lf 3375457)) (node (lf 3422773267) (lf 133602945163411) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 32437673615379) (lf 4094124075) (lf 7852679251) (lf 16107462768)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 3440927) (lf 13825212494))) (node (node (lf 13624254603) (lf 1360113478899384334) (lf 118761685827734) (lf 3309929)) (node (lf 12080816274) (lf 12685090997) (lf 108807751488355205353373736) (lf 12885426204)) (node (lf 1288047087694594062) (lf 33539064438813) (lf 136905641320629) (lf 133052584837166)) (node (lf 8486322024707362447522) (lf 860233) (lf 3440943) (lf 827488))) (node (node (lf 25840603750407) (lf 62126769446957) (lf 136903762043081) (lf 3506553)) (node (lf 100615582834835) (lf 12282388631) (lf 7315742763) (lf 10603749406)) (node (lf 35736342732825) (lf 1532063) (lf 942187) (lf 12482797626)) (node (lf 15637815465) (lf 15772246155) (lf 3522875) (lf 16644874360))))) (node (node (node (node (node (lf 155659) (lf 131957099724906) (lf 155659) (lf 155659)) (lf 1400875) (lf 1695823) (lf 3408193)) (node (lf 113809185431691) (lf 132504104607919) (lf 119311374549144) (lf 3244411)) (node (lf 118207768879239) (lf 66524279136309) (lf 130307900334283) (lf 15369224222)) (node (lf 35736342700049) (lf 1581121) (lf 16443613373) (lf 15369453626))) (node (node (lf 4764917767) (lf 8633913991695816810658) (lf 7584096333) (lf 3490127)) (node (lf 97317584773257) (lf 32439284424723) (lf 860261) (lf 126453501706256)) (node (lf 119307817394325) (lf 106115288703129) (lf 1974385) (lf 13825761358)) (node (lf 434221) (lf 11953940565911115726914) (lf 3547567) (lf 136352327729216))) (node (node (lf 110511187435657) (lf 12685025453) (lf 1761367) (lf 3162467)) (node (lf 10403094675) (lf 3825639475) (lf 127008828350631) (lf 15369175064)) (node (lf 12550660251) (lf 11584825526706189451290) (lf 134706483716307) (lf 100067235512366)) (node (lf 56628003266567) (lf 118211393151111) (lf 3195173) (lf 131955220676686))) (node (node (lf 13624369291) (lf 11745452175) (lf 53332287348809) (lf 3375473)) (node (lf 47830836387863) (lf 1499191) (lf 136904835915945) (lf 15435874332)) (node (lf 720663361889681550) (lf 12685107381) (lf 66527500640313) (lf 113261912113206)) (node (lf 3825541159) (lf 15638143177) (lf 3277107) (lf 16241279072)))) (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 13893189830) (lf 3522881)) (node (lf 96217938927759) (lf 132503030833297) (lf 1728667) (lf 3383707)) (node (lf 118208171532423) (lf 66524279136297) (lf 129758144512202) (lf 133051511095326)) (node (lf 88521357598865) (lf 1441187618913386528) (lf 3162371) (lf 133053390143546))) (node (node (lf 10134610055) (lf 1417261) (lf 1728595) (lf 3342675)) (node (lf 792721505079378056) (lf 92487031319405306755432466) (lf 1908965) (lf 136349106503696)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 16175169768) (lf 1335392)) (node (lf 1482915) (lf 56630687948871) (lf 3424537) (lf 827459))) (node (node (lf 2885787659) (lf 15906349229) (lf 1540279456911376406) (lf 3342691)) (node (lf 12013723795) (lf 3825639445) (lf 127558852591782) (lf 133051108442136)) (node (lf 33537051025429) (lf 12550824091) (lf 134156727894194) (lf 113261375242286)) (node (lf 100616656707719) (lf 1035941177416278150) (lf 3326245) (lf 14362124374))) (node (node (lf 11543879818) (lf 62125695688749) (lf 66526426882073) (lf 3277173)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 132506789159081) (lf 16643981340)) (node (lf 35736342749213) (lf 864795044787683500) (lf 1693419987324829752) (lf 15369420854)) (node (lf 7046897705) (lf 1663051) (lf 3408183) (lf 15704342629)))) (node (node (node (lf 1335443) (lf 129204361732267) (lf 113813011087502) (lf 3342661)) (node (lf 113811198697611) (lf 132504104607889) (lf 193520556769312) (lf 95667175669776)) (node (lf 7895918115861830975622) (lf 66524816023577) (lf 129207784521898) (lf 12215148598)) (node (lf 319523) (lf 12953526449) (lf 3260675) (lf 117660629778496))) (node (node (lf 13355901063) (lf 7315234859) (lf 14430134419) (lf 3490135)) (node (lf 3422724115) (lf 133602810945683) (lf 57731273252903) (lf 95667712540696)) (node (lf 17044376608787) (lf 9150449853405433594024) (lf 132506990739632) (lf 15704342563)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 3391773) (lf 16241279043))) (node (node (lf 5033385995) (lf 25841409253391) (lf 972895731106496662) (lf 3506535)) (node (lf 14161436819) (lf 12416622771) (lf 66528037642281) (lf 11677319196)) (node (lf 18144022454287) (lf 35738222026805) (lf 66528306159701) (lf 126455514972206)) (node (lf 127005338427527) (lf 598087) (lf 3309867) (lf 131955757547606))) (node (node (lf 43433863553039) (lf 62126769446959) (lf 66526963769417) (lf 3375481)) (node (lf 47832446984199) (lf 101717107957911) (lf 9150634525732254580904) (lf 100066161770526)) (node (lf 35736342749201) (lf 1581215) (lf 136905573990584) (lf 133053121708086)) (node (lf 15637749927) (lf 15772278987) (lf 3522871) (lf 16241279077)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 7583948873) (lf 3342667)) (node (lf 6420178585566483398790) (lf 8855301943827497287824) (lf 1053968771944571042) (lf 9664225296)) (node (lf 1253401) (lf 136902151184567) (lf 132507057873069) (lf 12886237248)) (node (lf 1368227) (lf 614467) (lf 3350935) (lf 126456722931776))) (node (node (lf 110510650499207) (lf 11879686315) (lf 7852433491) (lf 3440993)) (node (lf 5570256915) (lf 133603213598867) (lf 1612345298024710182) (lf 10201096216)) (node (lf 32437673615371) (lf 4094124059) (lf 7852679219) (lf 16241279011)) (node (lf 1368103) (lf 127008023060679) (lf 3473695) (lf 13825253454))) (node (node (lf 10403045515) (lf 1360112928808026126) (lf 118211594469526) (lf 3342697)) (node (lf 1237015) (lf 12416622741) (lf 136905372803303) (lf 13825064988)) (node (lf 1288047087694561294) (lf 35738221977629) (lf 16443662517) (lf 136351119769646)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 3457327) (lf 1876064))) (node (node (lf 43432789794823) (lf 35737416572945) (lf 119311441666201) (lf 3539321)) (node (lf 118207768879251) (lf 12282290327) (lf 7181459531) (lf 113260301500446)) (node (lf 53328528777241) (lf 1499311) (lf 942139) (lf 113262180548666)) (node (lf 12416524425) (lf 128656686538890) (lf 3244349) (lf 128658296356966))))) (node (node (node (node (node (lf 548875) (lf 133056611369066) (lf 548875) (lf 548875)) (lf 32438747504683) (lf 5302181903) (lf 3440961)) (node (lf 87420906365063) (lf 132503030849681) (lf 136354006220952) (lf 3277179)) (node (lf 118209782161559) (lf 35737953558569) (lf 130307900334251) (lf 126454441230366)) (node (lf 53328528744465) (lf 35738222010417) (lf 2007229) (lf 126456320278586))) (node (node (lf 9597689991) (lf 8633859947400709554314) (lf 6510190609) (lf 3539279)) (node (lf 720655664502898824) (lf 63225878470707) (lf 893029) (lf 128652524994576)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 7584161841) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 1876169) (lf 3391763) (lf 13825065027))) (node (node (lf 110512261243017) (lf 11879686285) (lf 48934106587159) (lf 3228003)) (node (lf 12013707411) (lf 4094074931) (lf 127558852821190) (lf 126454038577176)) (node (lf 12550627475) (lf 12685107379) (lf 134706483585203) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 127007486173319) (lf 3227941) (lf 133054732320846))) (node (node (lf 13624500363) (lf 792729753094504590) (lf 66526963769431) (lf 3457393)) (node (lf 47832447000599) (lf 31339772796951) (lf 128108608430249) (lf 15704342556)) (node (lf 1318945) (lf 12685107373) (lf 1693419988130267224) (lf 117659958689846)) (node (lf 3825606697) (lf 14564270217) (lf 3309875) (lf 16643981408)))) (node (node (node (node (lf 1335431) (lf 136355683172466) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 113813011087502) (lf 3547567)) (node (lf 113810124972175) (lf 106114751733905) (lf 1663131) (lf 83572547584016)) (node (lf 118209782210711) (lf 66524279136281) (lf 129758144512170) (lf 136350046027806)) (node (lf 106113677861009) (lf 1441187618644951072) (lf 3187075) (lf 136351925076026))) (node (node (lf 11208351879) (lf 3288703019) (lf 12470512451469814947906) (lf 3359063)) (node (lf 792721505079361672) (lf 133602945179827) (lf 1941733) (lf 10200776728)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 132506990739632) (lf 1876131)) (node (lf 1417385) (lf 56630151012359) (lf 3490073) (lf 15435874371))) (node (node (lf 1812062219) (lf 15906218125) (lf 1540278906820018198) (lf 3359079)) (node (lf 14161207443) (lf 4094074901) (lf 127008761233574) (lf 136349643374616)) (node (lf 10478020867438799962132) (lf 12550758555) (lf 134156727763122) (lf 117659421818926)) (node (lf 127005875314855) (lf 1035945575462789254) (lf 3162407) (lf 15369683030))) (node (node (lf 1171471) (lf 35737416622121) (lf 66526963769429) (lf 3309941)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 136904835670185) (lf 10603487262)) (node (lf 53328528793629) (lf 1581243) (lf 136905641238713) (lf 126456051843126)) (node (lf 11879653543) (lf 58829174317131) (lf 3424567) (lf 15705350250)))) (node (node (node (lf 89070240874630) (lf 102815948431499) (lf 6510207053) (lf 3211591)) (node (lf 113810124955783) (lf 7084346957107568115856) (lf 1859683) (lf 100065222246416)) (node (lf 7896026205551489900690) (lf 101717107974297) (lf 1941613) (lf 12482723875)) (node (lf 352291) (lf 106115557171377) (lf 3285391) (lf 12885688384))) (node (node (lf 13356032135) (lf 4094042157) (lf 133605092909203) (lf 3539287)) (node (lf 1812127763) (lf 102816619585683) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 17044376608779) (lf 1531963) (lf 1990771) (lf 15704809578)) (node (lf 1876141) (lf 118211393167559) (lf 3359007) (lf 16643981379))) (node (node (lf 9597722763) (lf 1360113478899417126) (lf 118761685926038) (lf 3539303)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 108807456308923179341512744) (lf 12214255644)) (node (lf 17044242358287) (lf 35738222026797) (lf 13724904574675183108148) (lf 128654538260526)) (node (lf 127005875298439) (lf 7047028807) (lf 3359023) (lf 133055269191766))) (node (node (lf 25840603750411) (lf 62125695688721) (lf 53332287234073) (lf 3424633)) (node (lf 84023517438318590189256710) (lf 12416639143) (lf 9150666052578913616040) (lf 102265185058846)) (node (lf 53328528793617) (lf 1532087) (lf 136904768684216) (lf 136351656640566)) (node (lf 12416589993) (lf 13893197963) (lf 3359035) (lf 16242221170)))) (node (node (node (lf 2617368583) (lf 129204361715851) (lf 7584096335) (lf 3359055)) (node (lf 7600842271574514024582) (lf 1466419) (lf 1089997568963535010) (lf 113259361976336)) (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 15906726061) (lf 548899)) (node (lf 1400995) (lf 680003) (lf 3449251) (lf 128655746220096))) (node (node (lf 92919001325703) (lf 12684992683) (lf 7852466261) (lf 3490145)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 128108608643271) (lf 113259898847256)) (node (lf 10404224881745549475850) (lf 3959840811) (lf 64329148424243) (lf 16241680498)) (node (lf 30239724216359) (lf 118210990497927) (lf 3490079) (lf 15369617486))) (node (node (lf 11476787339) (lf 11879702699) (lf 1777753) (lf 3359083)) (node (lf 17044108140563) (lf 16443187381) (lf 132506789404873) (lf 14362001436)) (node (lf 1288046537603203086) (lf 35738221912093) (lf 16712114357) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 3506479) (lf 15435874400))) (node (node (lf 43433863536647) (lf 62126769446953) (lf 136903762043033) (lf 3162491)) (node (lf 87421443301511) (lf 828762948696850582) (lf 7181459499) (lf 117658348077086)) (node (lf 35736342732817) (lf 1499295) (lf 876603) (lf 117660227125306)) (node (lf 15637881001) (lf 630859) (lf 3277117) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d42408c43308a5 0x1462409c6a304ee 0xa043a444a7894e 0x9d434d481584ee) (w 0x1f2240ac8150d2a 0x20343f38817883e 0x193e346864e9033 0x180c2dbc68d0b6d)) (q (w 0x176a40ec1591037 0x2086328881f8cf2 0x1f9a411c05f0821 0x180a412c7df09a6) (w 0x11e436548278d1a 0x272414c80d0fc6 0x244208482b80be 0x18362d2860c905b))) (q (q (w 0x19e42dd482f871e 0x168c30548318ca2 0x19da419c5bf071e 0x20de30388358cf2) (w 0x20ee1c788398ad2 0x131a41ec02d0825 0x11f41d4483f8936 0x210e34685d69083)) (q (w 0x19de33b86790c79 0x18ea422c4d30acd 0x1a3433a48478b6e 0x212e03784109093) (w 0x19d2426c68d0c75 0x211425b884f8c9e 0x1a342fb485189a6 0x214e21586928bef)))) (q (q (q (w 0x18e42e548558e16 0x194a42bc1a70c26 0x209c2eb48598b42 0x209e42485ea8baf) (w 0x1032424c3ab0819 0x7d427b485b8786 0x217e02e841090bb 0x104a2e0c5a50b81)) (q (w 0x19cc33048618116 0x95a28cc5190b8e 0x210c33248638386 0x219e13a838e90cb) (w 0x21a62ee86690b79 0x104a435c3590dd1 0x21be037886d8756 0x1a8a438c10508b5))) (q (q (w 0x5a439c17902ea 0x178a43ac1a1057a 0xc2c17545e38d02 0x9c426a852890ef) (w 0x21e6434815a89ab 0x21ee19d833d04ba 0x21f60b980e302b9 0x162a43fc2d5057d)) (q (w 0x180a440c23f0486 0x146c29648838bee 0x1b741fa86e6910b 0x222628d8510910f) (w 0x15da0e9c1d30991 0x15642a7488b88fe 0x223e28d850c911b 0x22461c6881b02b9))))) (q (q (q (q (w 0x224e1ba83730de5 0x18fa44ac729002d 0x225e305863f8c82 0x1892311c6690c45) (w 0x167c2f746258c82 0x17e634585f88b3f 0x5a334c71d002d 0x1c6400b471d8e5a)) (q (w 0x17762d085dc8e33 0x162a396c60904b6 0x6e425784b106da 0x1cbc00b4899836e) (w 0x226e34685ea8e5f 0x15aa44ec82705dd 0x226c301489f906e 0x17ca451c2ef1143))) (q (q (w 0x16fc17788a58b46 0x18c633c8630914f 0x22ae22688a98b76 0x16ea317c68d0c5d) (w 0x229417848ad8b3e 0x1c5400b48af8b7e 0x17862d285e08e2b 0x1f62458c6310c41)) (q (w 0x22ce3ca87670616 0x1da43b384670eed 0x22de317863a916b 0x1f9a2d1c5a30b7d) (w 0x16fe3b487970616 0x172415685970bc9 0x1f3c39481ba8b2f 0x1ca630883a48bcb)))) (q (q (q (w 0x22e625784b10b15 0x16760d3859d0b99 0xb361d282cd10ad 0x15322e6c5590ae9) (w 0x105242bc4ab0962 0x225c1c648bb88a2 0x22fe21a8456917b 0x23063c980930cd1)) (q (w 0x153228cc519034d 0x126c28748c38ab2 0x231e396838c918b 0x187a464c141002d) (w 0xf0c209461f8d1a 0x23361db84129197 0x16f2467c5590ae1 0x207c2f748d18c46))) (q (q (w 0x207e17080da8bdf 0x104c20680610139 0x2356455815c91a7 0x1b9246bc6790c41) (w 0x1e3246cc78706b2 0x12ea46dc6eb06b2 0x20cc0ae48dd89a6 0x2386388801691bf)) (q (w 0x5a471c0c501b5 0xb5c06d47258e4a 0x12ac258854a91cb 0x96c434815c91cf) (w 0x7760ce81dc91d3 0x23ae0f781f50a65 0x1e1c38381390dc9 0x12b4258857291db)))))) (q (q (q (q (q (w 0x23c61f2853291df 0x1d72479c5a10ccd 0x144247ac74f08ce 0x197a126c23f049a) (w 0xf1c209465f8d1a 0x23de26885328d1b 0x14a247cc273071d 0xf14209486590ca)) (q (w 0x6bc0da833491f7 0x23fe0f881da91fb 0x1152480c3c50071 0xf1420a49039082) (w 0x4340848016920b 0x242601a8412920f 0x16322f7c5ef04b9 0x242e1890b8d02))) (q (q (w 0x824107890d834e 0x243e2688568841f 0x1a622aac5550ad5 0x24463be86f7011e) (w 0x14c2489c4790ad5 0xc2c3cf491584d2 0x175c1c649179012 0x1634004491984b2)) (q (w 0xfdc208458d8b1e 0xbbc413856c8b1f 0xc2418586ce9237 0x76e0ce81da923b) (w 0x247e3a2830b0e91 0x15aa2d2c5a50bf5 0x125c28645fb861e 0x244e18789129243)))) (q (q (q (w 0x127a491c1c30979 0x17c224fc1a30956 0xfd420a49258b42 0x24a61fa8410924f) (w 0x24ae02f80610a29 0x1f12496c30b071d 0x134c2b6492f8856 0x24ce28d850e9263)) (q (w 0x24022d0c5a10c11 0x199a480c1ef03f2 0x199e1c785a18b42 0x1c2a49ac841025d) (w 0xc2c37c49378856 0x219643282589273 0x24ee0a384350925 0xbb249ec3b70819))) (q (q (w 0x25061c5893f9142 0x250e42080fd08a9 0x194a4a2c3b70751 0xee42094653924a) (w 0x251e26f852c924b 0x23824a4c2690a65 0x124a4a5c0970136 0xf84101494d87ea)) (q (w 0x9cc354494f87c6 0x94c13a89518eb2 0x254640a895092a7 0x116a4aac30f0f49) (w 0x10cc2494957876e 0x256e33c865092b3 0x15a220ac3c30829 0xdc22e489d913a))))) (q (q (q (q (w 0x26c208495d8066 0x1e4c04b88c08137 0x257e1ef84569183 0x14b429881fb09e9) (w 0x25861e2845c89eb 0xf7c1d449638cd2 0xa740d7829a92cb 0x12ec32982ee8537)) (q (w 0x15d40ff84f2853b 0x1acc00b49678ae2 0x25a62cf82ec8d67 0xe94004890b0c21) (w 0xa84152890c9217 0x6a60d4801692d7 0x15ca4b6c4970a99 0x12ac24e496f89a2))) (q (q (w 0x22f645e8494893b 0x21c24b8c43308ad 0xfd420648719082 0x12524bac74d12e7) (w 0x7fc2ba497788d2 0x257c22e49798ae2 0x25ee450838e92bf 0x14f42cbc597034d)) (q (w 0x10cc405497d8592 0x22a4225497f8afa 0x211c24a498182b2 0x256409981591307) (w 0x261e0728158930b 0x152a4c4c2b90aa1 0x22b40ae498b8936 0x227c1c5498d85da)))) (q (q (q (w 0x13442a98566931f 0x264e26e85329323 0x15b447bc26911ed 0x5624cac315071e) (w 0x11a445549978272 0x11724c3c98701ca 0xbc46949998786 0x19442f499b8826)) (q (w 0x2676215869490bf 0x1d424cfc2b90a99 0xa7c2a749a1883e 0x229645286349347) (w 0x15ac17685531345 0x269645682ec9347 0x22a40ae49a782b2 0x107c3ac49a98896))) (q (q (w 0x26b60f781dc9357 0x1ad24d7c16f0da9 0x18541d249b182e6 0x26ce08386b48c2b) (w 0x12542f5c84d0bd5 0x224c3a4484d85da 0x247c0bc884c936b 0x10424dbc7450e92)) (q (w 0x1bc0ae49b9810a 0x190431a49bb8822 0x26f61bd86f28c6b 0x115a2fac60f0be9) (w 0x10324dfc453006a 0x1bca4e0c4110062 0xf3422949c381e6 0x23c37949c5937e))))))) (q (q (q (q (q (q (w 0x27041e749c78d2a 0x1d4c1d449c9881a 0x273607981589397 0xe9432286810c21) (w 0x273e26984b68c23 0x274631e86310895 0x139426481f10aed 0x27560e784c893a7)) (q (w 0xf1c26749d789ca 0x131c42e84ce93b3 0x276e26e857090bb 0x3f44d8c9b10de5) (w 0x1c463888017120e 0x241e0bb818b1369 0x26d21d2c6130749 0x271a309c1730312))) (q (q (w 0x14c24e3c1790316 0x134429649dd847a 0x27860a4849293bf 0xbb24eec9dd0a21) (w 0x273c3ac49e381e6 0xc544d949e58eaa 0x19424d9c749123e 0x3cc3a2465191ae)) (q (w 0x279e1e1845291af 0xe3a4f4c4dd0a59 0x31c47249eb8612 0x12760d1849c91cb) (w 0x15820ecc19d03b1 0x68c25045618962 0xb060d082c08943 0x892111c19f0445)))) (q (q (q (w 0x67c1144225833e 0x89e0cf82268453 0xafa0efc19d03bd 0x67c11542bf8342) (w 0x148e25785228457 0x13ca278c4ad09e1 0x12b427b44f3895a 0x21fe0d0887e89ef)) (q (w 0x252a4a8c38512a1 0x67447f494b8126 0x8460cb821091ff 0x155a26bc4a509ad) (w 0xe6c1da45578952 0xfce1ce83f2876b 0x1362109c1970425 0x129426d44d9894a))) (q (q (w 0xab60cc82ac89b7 0x10c2155c1990555 0xe7c2174431873e 0x7260ca81c8885f) (w 0xeca0e3c195038d 0xe6c1d843b38736 0x12660cd84988763 0x25f2464c7431191)) (q (w 0x65c107497d8952 0x16662cc8008841f 0x222cdc59b0011 0x164c00445918b22) (w 0x262ca80088b27 0x69a060c5a70181 0x17140d345958b86 0x170e2e381a68b4f))))) (q (q (q (q (w 0x69a2e2c5c9034d 0x1a142c041a78b96 0x172634385808b8f 0x16022e5c6890b01) (w 0x1a2c2da45818cfe 0x30634580c08b6b 0x16ba2d6c6790b59 0x183c2d845af8c82)) (q (w 0x183e34086448b63 0x173a2d4c6810b51 0x1a042e945cf8d02 0x160634085808ba7) (w 0x169a2c8c6830b21 0x19cc32345a78d06 0x164e33985928c83 0x19222e1c6730b85))) (q (q (w 0x198c00446458cc6 0x171633185c48013 0x18622d5c6390b55 0x18e431546198c72) (w 0x166631c85988c57 0x17a21d2c6390749 0x18042cd45e98c02 0x6760ce80168b37)) (q (w 0x5a0d6c1ad002d 0x67c00b41a38346 0x6860d08016833f 0x5a0d5c1ab002d) (w 0x1bc400b46018e42 0x191e39980168c73 0x5a324c73f002d 0x1b4c00b46638e76)))) (q (q (q (w 0x19e63a180168ce7 0x6ea00bc737002d 0x4c0dd400f801e 0x5600a81ba8027) (w 0x6ee25183a10931 0x25f224cc4ab0941 0x5cc4c344a18332 0x19fe0eb82be8947)) (q (w 0x68217ac2f510fd 0xe2a340c013001e 0xdfc3a2468386b2 0x1a1607280e70de6) (w 0x1d1a343c5990bcd 0x23440ad46898afe 0x56c379468b8812 0x1bc62cd864c8da7))) (q (q (w 0x15b2390c05f044d 0x1344399c38f106e 0x1cde298852d04d2 0x4c00a800f11c1) (w 0x1cfe4c8852c8e77 0x235a3a1c29f12d9 0x238241bc89306e2 0x1d1a46bc10b0222)) (q (w 0x3944c0496d86ee 0xc9c196873a92fb 0x39c22549878ea6 0xe961d2865a9323) (w 0x196e2d3865909ad 0x15aa4f6c06111c1 0x1d5a29fc2ed0a7e 0x41447049ef8af6)))))) (q (q (q (q (q (w 0x50447049439286 0xeb425b49f18286 0x27d61d5845c93e7 0x159a4fbc03108b9) (w 0x1cea4efc83513be 0x60c45e473b8ea6 0x27ee45b844893f3 0x12524fec4bf0a59)) (q (w 0x62435a49ff8c26 0x280e0c4838a9403 0xef4502c4df098d 0x282608381d8940f) (w 0x4b2505c3e10a59 0xa542994a0d85c6 0x284624d850c941f 0x10c2509c55d0a99))) (q (q (w 0x2e6224844d0172 0x26d60b781831369 0x28564e584df107d 0x1c4408681051361) (w 0x26c61d5845a8e23 0xea450bc4df1109 0x286e4da86d49433 0x1a5250ec59d0cb9)) (q (w 0x59c02c805f014e 0xf0424a88e10842 0x18c44e5863d07c6 0x10e424584490a2a) (w 0x287e1d5849b085a 0x1252510c5830a59 0x288e1c58897912e 0x137c4af82fd0999)))) (q (q (q (w 0xf942294a25877a 0x289e4e583bd107e 0x116c26681ef1411 0xef426f853110e2) (w 0x282628d87530752 0xea4505894308a9 0x14341fd848b0ea6 0x250e28d8a09093e)) (q (w 0x1cda504c0490b19 0x1d2448f86f302f2 0xdbc1bb8a2986f6 0x1d5c2be87470a36) (w 0x1d744d58a2b8af6 0x1d62516c75b11ea 0x28663a9841f1432 0x23840eb83c1099d))) (q (q (w 0x1322517c49b0576 0x762518c4cf07c2 0xafc111800d035e 0x23141fd8a2f0696) (w 0x152c16c85831422 0x1d4c1d48a310aa2 0x28544d54a2f8936 0x23d43a78a2f143e)) (q (w 0x101c2264a15945a 0x18ec2e0862f02ba 0x5bc07984950c86 0xddc3a2837b0de6) (w 0x15fc3a388f50e9e 0x101e50a87570daa 0x22f24e8c9d10929 0x1bcc3a4816f06b2))))) (q (q (q (q (w 0x14c41bf837104d2 0x25b42bf87570a36 0xdbc514496d8daa 0x3cc14f89b6942b) (w 0x287e1ac89f8936f 0x1cec2ae83690b15 0x287c3a4828b0522 0x1d5c28d853104d2)) (q (w 0x146c50a4a298afe 0x28563a3841f0eb2 0xdec2a889b70de5 0x285424e874506de) (w 0x25b436a8a290e8e 0x28b4203841f0eb2 0x25b63ae874f11ea 0x18c431e8a1b0929))) (q (q (w 0xeb44b6842d0892 0x23d43a784070eaa 0x25b61e4845a880f 0x117c4dbca0b08a5) (w 0x15fc3ab8a290a36 0x1b544d5857d0eb6 0x15f43ad84330752 0x26d439b4a158ea6)) (q (w 0xa5422a87491366 0x1084442869507ca 0x26ce28d8a0b0a62 0xbb24dac3e51109) (w 0x26cc3ab4a1b8a7a 0x127a4d9c75b0af6 0x26cc245850d1432 0xea428d86d50eba)))) (q (q (q (w 0x1d6c2bd87570ea6 0x250c35a8479080e 0x1d5c203875d136a 0x1d4c3ad83a90af6) (w 0x26ce14f82ec9287 0x26da4a1c9431355 0xbb24dbc51b136a 0xa7c15c8745061e)) (q (w 0x2864510854e9433 0x184c24a86430bea 0x11f41f280dd0d6a 0x282a50cc45308ba) (w 0xef424e854b0b06 0x2862510c433136e 0xea4510845308be 0x26ac219875d0ea6))) (q (q (w 0x101c50a87471286 0x1574159854c880f 0x41407e88e09287 0x28661b78748942b) (w 0x36a510c4df093d 0x30e09781310186 0x1d42514c59d0ce1 0x146c4f44407880e)) (q (w 0x1d642748884945b 0x762517c3a9083e 0x28ce26484c7006e 0x1d4c2bd8a2f0ead) (w 0x28d63a8875b080e 0x274c2bb82f71465 0x13a41d449d38992 0x28e623d83a8946f)))))))) (q (q (q (q (q (q (q (w 0xea251dc4e3098d 0x13744e94a3d8902 0x157c18c8572947f 0x290e03680a89483) (w 0x28ba522c3490a1d 0x131a517c7510ea6 0x7dc2994a4789a2 0x292e19085769493)) (q (w 0x13444424a4d89ca 0x28065008748949f 0x114a4d5c4dd1355 0x294621989cb07c2) (w 0x1d22529c4390aa1 0x1cec36a836b0306 0x38c0ac4a5585b6 0x29660b786f294af))) (q (q (w 0x1a1624086850d69 0x296e2ad82b30a9d 0x26f2517ca2f080d 0xae43a282ed01e6) (w 0x272a52ec301053e 0x153c216844b0d0a 0x18ec2fa862f14ba 0x1d3c2ac845f0c86)) (q (w 0x1cea342c7531472 0x1ad429082930652 0x1a54309852d0a66 0x125420f84210eb2) (w 0x15cc2bf87470d0a 0x156422f87511356 0x28bc3ab8407146a 0x26ae1f283a88d0b)))) (q (q (q (w 0x1d1c52e8a5f8ae6 0x112431b85f50afe 0xeb42a5854d085a 0x1d3c3428755093a) (w 0x156451787571472 0x101c51a875308be 0x261c1948a008d0b 0x18440dd49878e76)) (q (w 0x26f60bc89bc8c23 0x1d62500c5210b15 0x15c43a989a1146e 0x101c51a86850ab2) (w 0x1a163078594880f 0x13ca4d0c00b0225 0x58436944f383f6 0x112421684930266))) (q (q (w 0x190c31d85c10c5e 0x10320b0c06f092a 0x101c3a6875312ca 0x28d61e184c6945f) (w 0xfd420683df1391 0x29863a98a3894bb 0x101c3a683f5145d 0x1b4a517c75b13de)) (q (w 0x10b4249813313e2 0x27041d5806f0892 0x88a369c40d0822 0x20f422d49f18486) (w 0x214470483d878a 0x11a44ff4a638116 0x295428f858a93ff 0x271c3a44a65930e))))) (q (q (q (q (w 0x299e1fb840c938f 0x272a4bac40712e9 0x29a61fa840d0772 0x7624c8c4691321) (w 0x29a43a642f785ee 0x29ae3ad89ef080e 0x88c21a834f0925 0x20f4208805f11c2)) (q (w 0xfd428685150486 0x101c3a6874f13de 0x160c2b84a6d8eb6 0x272420683e114df) (w 0x272624f83f50a1a 0x27244f7c9ef0eb5 0x1d3424f8a6d088a 0x27265178a6b080e))) (q (q (w 0x216c41e89ed0825 0x57437949ed8786 0x112401283b2945f 0x33c22d4a6b8896) (w 0x27b64f383c313da 0x1bc06e8163145d 0x1c46388845a945f 0xfe4536c8230a29)) (q (w 0x29ce4da848294e3 0x1d4c1fa89450819 0x103253ac4070e9a 0x26bc4494a778772) (w 0x23c52c816094f3 0x103420886950756 0x1d3c47a86d50856 0x27243a8875914ea)))) (q (q (q (w 0x586203874d07ea 0x1d3436ac3f510b5 0x127c4474a59880e 0x1d341fa8a5914eb) (w 0x28aa52cc161080e 0x1d440b08a5911ea 0x5863ad89c90eba 0x11e422d8a150d69)) (q (w 0x20f447049c988be 0x5844f74a1594e2 0x19de33b849482c3 0x10341fb88410e21) (w 0x1c4630986b50ea6 0x9ee13d827f0b39 0x1b4a4f7c0f302b9 0x26f450c4a2b87ea))) (q (q (w 0x27b423f86b49433 0x29442b849ed8c26 0x29462ac87531472 0x104252cca2f0825) (w 0xfd45158a79138e 0x17043178a510e9e 0x101c3a686430c76 0x15d44bc8a64938f)) (q (w 0x28ac24089ca9457 0x271c24a86130d6a 0x29644cc49c78ab2 0x1d444f684330786) (w 0x152a515c6430b82 0x28ac24e8a518866 0x271c2ac84070e9a 0x28ae3a881610eba)))))) (q (q (q (q (q (w 0x162c531824f014d 0x261c52a83e9086e 0x15c44bc89670a96 0x1a5423f849d0aea) (w 0x184c21586b513da 0x1d4c515849502ce 0x15643ac84070e9a 0x1d440b0875d138e)) (q (w 0x261e0378412849f 0x27b6226886f02b9 0xdec3a286f301e6 0x1d5c2bf874706ee) (w 0x18bc32185c1138e 0x28ae203874d0c76 0x29562bf8a190e8d 0x28ae4e387571456))) (q (q (w 0x1d3c5158a550929 0x1d744e38757049e 0x2612127c1610ea2 0x1ad41fb86f30c26) (w 0x1d3408388d7021e 0x285246bc0dd080e 0x20fc42e843707ca 0xf0c3a9849b144e)) (q (w 0xdbc48f89a2930b 0x17d441a857f0e8e 0x268e3a286430c7a 0x235c4d187110929) (w 0x1d5c219899901ba 0x158c3a883c3130a 0x101c3a68161049e 0x1d144e189a291af)))) (q (q (q (w 0x1d3443a82b9012e 0x247c2b54985880e 0x26142a783770aa6 0x1d1c1b7863d106a) (w 0x298c4ce49a38afe 0x104c1fb89a30872 0x18bc32185c10da6 0x1d1c1b78749137a)) (q (w 0x29a43ab863b0afe 0x1332369c4070e9a 0xee41d4499d89a2 0x1d343a986d31347) (w 0x26bc37946d3880e 0x268c20949af811e 0x10ac34a89af137b 0x235c3a786d3092a))) (q (q (w 0x1d44203874d0ea6 0x1b4e0b0824f0eb2 0x279446bc3f51091 0x154c2a58497093a) (w 0x18f43278835108a 0x1d563aa87590c76 0x1d5424a89450e21 0x101c3a684330ea6)) (q (w 0x104c53186948e23 0x10e422483ab0856 0x18ec3aa862f085a 0x1d563ac84070e9a) (w 0x1d1c1fa857f0ead 0x1a544d78a190822 0x1d343aa84950856 0x1c443a78759080e))))) (q (q (q (q (w 0x5843a8824f0da6 0x1b4e1fc8410849f 0x1c4621b810b08ad 0x1d1e21c81470925) (w 0x29a44b383e112e5 0x15c4203874d0ea6 0x93c22f81610ab2 0x138c1d447558eba)) (q (w 0x117c2b887530eb3 0x1d740b08559049e 0x152c245840c9387 0x270c4b3849d07c2) (w 0x1d742ac85710eaa 0x584203874d0ea6 0x20423aac24f08be 0x23d43a989c3928a))) (q (q (w 0x93c22f87550ac6 0x5843a884070e9a 0x1d4e4da83a8849f 0x1d243aac82f0c85) (w 0xc041ca861313fe 0x12042b982690d6a 0x15ca1cac4e911e2 0xe544e546139492)) (q (w 0xe562ac8a610e9e 0x15642b884e91395 0x5843a8875d072a 0xf942414395849e) (w 0x224c41b89ec8d6b 0x28bc219895e905f 0x272424a86430b82 0xedc209840d00c2)))) (q (q (q (w 0x20de203874d1396 0x23842ae82b50a9d 0x1484475802f0e76 0x224e26f852d099a) (w 0x12742a889850d11 0x104c20680611126 0x224e3ab84070e9a 0x1d14344c3770d11)) (q (w 0x112c4a586f301e6 0x1d5c449842d0872 0x18ec317841312ea 0x158c47a89cb092a) (w 0x101c3a688370e9e 0xe3c344891e9127 0x2214299875704d2 0x20bc3a4889307c2))) (q (q (w 0x18ec30685c10c5e 0x1d3c47a84950c86 0x1d344e58563106e 0x146c2984689880e) (w 0x104a417c2950e93 0x29543ab4837935e 0x1a5441b83e1110a 0xe544e58689120e)) (q (w 0x1d44203874d049e 0xf1c266416182c2 0x33c4f3424f83ae 0x88a1cac3c308b6) (w 0xf9442e43f987f2 0xcc42bb4407898e 0x28ea34ac4e50d13 0x23ac26447518772))))))) (q (q (q (q (q (q (w 0x15b4293838e8eaf 0x15a2293c8350c06 0xeec209483785a2 0x10cc1db845290bb) (w 0x23862af85749127 0x162a47ac0e31319 0x109430a49078aba 0xcc067819c923f)) (q (w 0x25d621087649297 0x84a4c2c3c508b5 0x1a5a4d7c5950ba6 0x107c3b249b58856) (w 0x100c22082cc938f 0x5440a781e70472 0xfd421c84928473 0x272620f8768859b))) (q (q (w 0x107c3b949cb8ee6 0x1174205849293cb 0xc543bb440b886a 0x285624d851493ff) (w 0x288a50cc9c70ee5 0x962513c479062a 0x4f42cd4a2b8bae 0x9bc2ca4a2f8276)) (q (w 0x9bc0d34a3b84d6 0x4c38a4a5584d6 0x167252cc76d002a 0x3c52c4a618626) (w 0x298e24f851494b3 0x2352532c2650821 0x28a42ab48d581ca 0x29663b68a589453)))) (q (q (q (w 0x1cca534c85f0e29 0x12ea399c27509a6 0x77a427c56d109e 0x21438a41df83ea) (w 0x21d45294a798116 0x156c2a64a7b8e2a 0x32c5344a7d8566 0xb24337855694d3)) (q (w 0xa1614285308cdf 0x218253fc1810da1 0x16241a843c5878a 0x1a4c49b870090c3) (w 0x2a0616c82c0926f 0x2a0e229894b08b5 0x133c26881bd1235 0x228c1c74a85898e))) (q (q (w 0x2a1e06681a09147 0x15442a582d9057d 0xf361ef83cc9513 0x1a8a545c45d08ae) (w 0x10cc2a84a8d8846 0x152c16c8550951f 0x8c44864a918866 0x2a4415f85509527)) (q (w 0xc244514a958866 0x133c0fa81d89147 0x5fc1c644c7898e 0x25c3464a9786b2) (w 0x257e4af83a89533 0x27c628a89f10a19 0x133a54dc3e50999 0x22ec2494a9d8786))))) (q (q (q (q (w 0x2a7e1de83a89177 0x1452550c3c3098d 0x7044864aa387ea 0x23bc3fd41c5838a) (w 0x2a9e2e98594954b 0xbaa45dc3f71175 0x28d43f54aa9854e 0x27aa3f5c4ab095a)) (q (w 0x175c12b49eb84ea 0xf941f0845a8baf 0x180c44d82ea9557 0x115c01883cc955b) (w 0xc426743cd88ba 0x10cc24c4aaf805e 0x2ac60188aaf08ba 0x2782559ca9f08b9))) (q (q (w 0xdfc3b44ab58876 0x81c105890c956f 0x2aee0e187de9573 0xf3a55ec3b91535) (w 0xf7c1e74abf87c2 0x2b06274852c879f 0xd2c287851f0d01 0x15c443f82d5095a)) (q (w 0x1452561c57512f2 0x152c2a6834b0916 0x6e452f434b8ab2 0x2b0c1a582bf10fe) (w 0x15642a6854b01aa 0x219613a88648697 0x1e5c52fc41f0f25 0x1d404086929587)))) (q (q (q (w 0x1bf4038869e958b 0x107c3cb4ac5958a 0x2aee55d8768958f 0x1e82564c0f30895) (w 0x5dc34d4acb9586 0x1c02566c7970df2 0x2b4637e8acf883e 0x1f2a569c41f0f7d)) (q (w 0x272c3b24ad5883e 0x2b6620f87fe95af 0x4e436e4adb8fbe 0x1ba256ec77d0dfa) (w 0x2b7e3c5870b0272 0x143a570c0e311bd 0x2b443854ae38a3a 0x2b9e079898c95cb))) (q (q (w 0x2ba6385841f0df9 0x2bae3ea841f0f71 0x107c576c2750f25 0x20437c4aef8a52) (w 0x16642ea4af18f26 0x4c007864895e7 0x3c38c4af58fee 0x2bde00a87850026)) (q (w 0x18e257cc41f0ef9 0x54382800f0026 0x15842c54afb8e0a 0x4c00a866895fb) (w 0x1e5a57fc79b001e 0x15aa580c69b0842 0xf1c01c4b038cee 0x2c1e51883ca960b)))))) (q (q (q (q (q (w 0x1e52584c49b099d 0x1322585c79d075a 0x147c57e4b0d8936 0x193c25c4b0f86ce) (w 0x2c4e28f850e9623 0x14ba497c421125d 0x10dc5454b158a36 0x2c6652f87a0962f)) (q (w 0x124a58dc41f0d51 0xcb400743fd87fa 0x15bc29a4b1d864e 0x2c8620f86be963f) (w 0x2c8e3e484210d59 0x1d92592c5590b15 0x36c0934b27875a 0x2cae07f803f1653))) (q (q (w 0x1c02596c42b0d1d 0x2a343f1485390a6 0x2c6c34f4a8d8f76 0x162a497ca8d125e) (w 0x26fc0894a8d8a46 0x2ab41c44b1b88ae 0x2140458638965f 0x2cce26985289663)) (q (w 0x13b43ab4b3584ea 0x63c02281288eaf 0x157c1b2858a966f 0x2cee51b85329673) (w 0x1d5424a4b3d8e0a 0xc9c35886f90312 0x15cc22f8a3d0602 0x1c042af87050ae2)))) (q (q (q (w 0x2ce459e82690a56 0x2cf62758a488eab 0x184a59fc4210d25 0x15ec384461389d6) (w 0x1564296870d0a36 0x15da309c4eb0c26 0x184c57d4b419492 0x15f438646138eaa)) (q (w 0x2d0e38283a88eab 0x146c2c54b4589d2 0x22142bf8708968f 0x2d143098b498dee) (w 0xf941ef883e8c27 0x2d2e38289a2968b 0x28c45a6cab30795 0x1c1457d82230396))) (q (q (w 0x2d3e0338b4b0936 0x85451983e11699 0xaec0668b4f035e 0x1c1400680d5056a) (w 0xea25a6cb4b0936 0x1c145a686390782 0xf045a14b4d80ce 0x2d360338b4d10ea)) (q (w 0xea41e084390c71 0x1c140338b4d0aa2 0xfec31c4b4d8936 0x160c2a54b4f8872) (w 0x143c1e08b4f16a3 0x1c141d4849b169a 0x108c299870a969b 0x284a211c0a90d26))))) (q (q (q (q (w 0x2bec5198b53855e 0x87c02c842303de 0x284412186fd1256 0xf8c1f08b4d0a2a) (w 0x126c5a18a311696 0x18e421c8b5080b3 0x28445a183c100b2 0x231202cc49b169a)) (q (w 0x275c57d851f1102 0x15641a5854d055e 0xfec28a41ef8936 0x131c5a98afa8847) (w 0x7d4005821f0436 0x16441f849b099e 0x18e40ea822293af 0x152c2a680d50566))) (q (q (w 0x90c57d8b438aba 0x20fc24d84cf03ea 0x2d0a5a5c9d700b2 0x16424d84cf036a) (w 0x19fc31c4b4393ae 0x3415d84c68cff 0x294c33fc4cf0cfe 0x2bec10c89d7042a)) (q (w 0x126c26781f51686 0x214a5a6c059107e 0xfa431c8aaf0152 0x14c438584f7169a) (w 0x86433f854d0ab2 0x2bec11e8241042a 0x7d44eb8b4b1686 0x16441f849b099e)))) (q (q (q (w 0x11cc33885568483 0x15b42b4826d0b3a 0x23cc33a852909aa 0xc3c17585f11136) (w 0x131c019812d0d62 0x6f438186ef04a6 0x2d3a239c6f5099e 0xb5c23986f303aa)) (q (w 0x153414f82af05aa 0xfa4161855d0a96 0x1c2c27b840715f6 0x7bc28d851f0e1e) (w 0x7d426885370e0a 0x145402c883f099e 0x126c120850f0a2e 0x1e3c23686b880b3))) (q (q (w 0x1ddc23686b683df 0x119c23686c28483 0x1b3c23487e688e7 0x11e4360447388e6) (w 0x135623987d90f96 0x1ee233fcb230fcd 0x2712379c6bf08d2 0x1b224e2c45307c2)) (q (w 0x1e924ebc7e108d2 0xa2c57d4b2388ce 0x1643864b438522 0x2d3627585329697) (w 0x5a52bc16914ad 0x1fbc58e8013002a 0x15da58ec32d064e 0x15c25a7c45307c2))))))))) (q (q (q (q (q (q (q (q (w 0xe9c25884ad090a 0x1a4c0c5870096a3 0x15f43ba487390e6 0x2d5e040876496ab) (w 0x2b325acc3b912e5 0x23c5984acd90e6 0x1a0600a86809663 0x2c3a337c53d0cdd)) (q (w 0x11ec5a74b0f836a 0x2cae0d88b2a969f 0x2ac20e2c1950389 0x3408c4ab1805a) (w 0x345954117822e 0x289e0c48a268233 0x2bda291c2430a45 0xb44fb4af78f0a))) (q (q (w 0x2cae143853293ef 0x77a416c3f51059 0x12ea01bc0370986 0x90c29841df875a) (w 0x12b4257852e8987 0x2d760be86da96b7 0x2d7e2648a3109ed 0x2d8628680670445)) (q (w 0x8f41114b638a1e 0x2d964628a1100ce 0x13625b3c3970b15 0x25c42e44d9943a) (w 0x4c00a8678943b 0x133a5b4c7fb001e 0x15242494b07960e 0xfd44e04b6b8932)))) (q (q (q (w 0x2dbe290853096db 0x28025b8c0cb0225 0x1ac1284b738ac2 0x4c00a81a280d7) (w 0x6725bac4ab001e 0x17142ff4b77802a 0x90612087668bff 0x26fa5bcc4d30ad1)) (q (w 0x4d42cd4b7b8866 0xfec4f04b7d826e 0x2dfe20c861493c3 0x14ca2b0c5611519) (w 0xeb437e4b8189c2 0x11b4073891a9707 0xa9c176491b861e 0xc641908b74970b))) (q (q (w 0x4c0078016970f 0x67a5c4c7ef002a 0x1c925c5c015001e 0x1efc00a8013001e) (w 0x1f040e18764971b 0x2e461488b4c971f 0x2cea5c9c57f0e31 0x15ca5cac563154a)) (q (w 0x96a5cbc58b0a56 0x12543f248219042 0x2e5c5ca4b998af6 0x24cc2bd8b88972f) (w 0x4c0078af5033e 0x15642af8b75002a 0xa2c5c88b970962 0xdcc39d4b91972a))))) (q (q (q (q (w 0x2e562be8af68e77 0x1a044618af506c6 0x158c552801516ea 0x2e5e5c8836906d6) (w 0x2e6e25684af0a59 0x13ac2b985850a69 0x2e465cb82911722 0x136a5cbc5590ae5)) (q (w 0xdbc57b43a5874a 0x146c2908b890afe 0x136e5c8832d064e 0x2bd42bd89331639) (w 0x6840cf8b9d9186 0x2e44193832d16ea 0x21fc1118b9c973f 0xcb45ba831d066e))) (q (q (w 0x2e761298b91064e 0x1e145d0c3630b15 0x2e7c00784b1173a 0x136c5c8832d064e) (w 0x2c745b38b14973b 0x21fc4618af50af6 0x4c25884ad1742 0x2dd418e84db173a)) (q (w 0xc765c88327065a 0x5425683970a5d 0xc9c19684db063a 0x54258858b1722) (w 0xcb419384db063a 0xcb4193873b1722 0x8ac035431d9722 0x15f42bd878880d7)))) (q (q (q (w 0x3cc07186c08457 0x2e4458f858a872f 0x136c18e836b0516 0xa760e1829c863b) (w 0x4c00a800f0e39 0x1bdc072877e89b7 0x3943b3473b8d72 0x136a58ec3970d6e)) (q (w 0x5457a44db8fba 0x2c7e0e188e895eb 0x2d9e3bb81c31005 0x20425c8c43312bd) (w 0xea45cec3e107ca 0x2e860408408973f 0x3cc1774ba3875a 0x95c0288a92974b))) (q (q (w 0x199c59a4ba784b6 0x14e425c466784ea 0x154c3a145398ad2 0x256c2b488770972) (w 0x2c4a3a1c8350b3e 0x194c25c4b138432 0x2ea604584108ca7 0xe325d5c20504ad)) (q (w 0x5c41c54bad84ea 0xa941784baf8612 0x4140cf4bb1816e 0x2043dd4bb381fa) (w 0x2ede04088e8976b 0x2ee6139807111bd 0x15c22f4c5e90ce1 0x1e825ddc4b1095a)))))) (q (q (q (q (q (w 0xa6240ac953102a 0x2ef605580a703f2 0x2efe19483311719 0x2f06184893f13d5) (w 0x1ee25e1c0710dfd 0xc545014bc587ea 0x11bc23a891e9407 0x96c0288212923f)) (q (w 0x6f4518405184ae 0x7560ea89d8978f 0x29824ecc41f1789 0xe34433835706aa) (w 0xc142ce435584ea 0x1bc4944a61861a 0x2f2e51883a89793 0x2f3620f89730f71))) (q (q (w 0x24a404580850345 0x107c21587b90d42 0x26e61fb89b8979f 0x252a5e8c08b0d19) (w 0x13742b94bd387ee 0x2f5e0bc87ca97ab 0x1f2a5ecc9290f71 0xc9c2ba4bdb8856)) (q (w 0x10843dc4bdd8ab6 0x2f8626f853297bf 0x243a5f1c0ef0b19 0x15fc3e9490f8aa6) (w 0x2f9e276853297cb 0x5625f4c5890a61 0x25a25f5c5b70682 0x25a60ac85bb0672)))) (q (q (q (w 0x52a5f5cbeb05d9 0x100c4854bed90be 0x3a4077804b0882 0x56c0a8814f092a) (w 0x16dc2da863f132e 0x4e430186050c16 0x22cc24085748097 0xf4c025838b0602)) (q (w 0x1f343d487cb0752 0x1bfc3b387270f9e 0x1f2a0a7c79506b2 0x1c9c3e687a90096) (w 0x181c41a856907ba 0x1f64459898f0716 0x1d9c0a785530ab2 0x1dfc36f83590dfe))) (q (q (w 0x16dc52b404b8f2a 0x180c5d7414f8272 0x1b7c3608359029e 0x1dfc02587950dfe) (w 0x15f43eb404b8ece 0x100e0de82ea829f 0x1dfc153804b0fad 0x3bc579404b8ece)) (q (w 0x1344cb821101d2 0xd140a8857f0466 0x18142db85f70b6a 0x15d2026c1390c06) (w 0x1f3c0a8c559147a 0xe2c18088b3029e 0x1ea436f804d0f2a 0x1bfc12987670e4e))))) (q (q (q (q (w 0x8461ac86de809b 0x2502026c795009a 0x2c7418486df06b2 0x1dfc025804d0d82) (w 0x2f5c37f87950ece 0x12e1c087950dfe 0x13a44788a6f0a61 0x8ce1b585e4809b)) (q (w 0x1f4c3eb851f1649 0x12a153c57f0afa 0x11061c1804b86e6 0xfd42fbca6d13e1) (w 0x12f410681ba8c0b 0x3dc00e802504ba 0xa9451d860f0b52 0xbac1778aa90542))) (q (q (w 0x23c41d4460f8386 0x12c24d85f69217 0xc340df82ea8bef 0x6ec0f584b894af) (w 0x166c2c6864d0b2a 0x95c12e807700f6 0x3a45f14a6d8386 0x2aa60dd84b894df)) (q (w 0xcfc536826b04ad 0x193c43b82a1054a 0x15f430188431136 0x70c0bc838b0afe) (w 0x95c513860e94db 0x180c421889b0c9e 0x1f2c3d48a6d0386 0x1f52307c7cd0e4e)))) (q (q (q (w 0x9a413a8a6d8e92 0xcfc43b4af38712 0x2bcc301860f1136 0x1f64459857f0fa6) (w 0x183e3b381c30f2a 0x1f541d484e91629 0x2f8e3e7826904ea 0x2bcc2688301172d)) (q (w 0x210c4ad86030972 0xcfc5f182570bb6 0xd2c24b87670386 0x15f43eb857f0fa6) (w 0x12c3a787950c1e 0x28f43604bef8efe 0xc045f8c3090b9a 0x1f5c5f78be3165e))) (q (q (w 0x183c2bf857d0fa6 0x1d9c3bf87cf0386 0x183e3ca804b0e9e 0x2cbe28d8b650a61) (w 0x28ec00e85a901ed 0x95c12e82ef1226 0x181c421889b106a 0x154c0a98af30c06)) (q (w 0xa9419f854d0882 0x1c9c3e6829f0542 0x1f2c025874f0ece 0x1f442bf87d30936) (w 0x1f64459857d0fae 0x21dc3bf87950c1e 0x2bcc301889b0ece 0x22cc3ec857f0fa6))))))) (q (q (q (q (q (q (w 0x1dfc025874f0f2a 0x16a60de8bca8883 0x1f4c3eb849b0882 0x1dfc3e7857f0afa) (w 0xd2a220c60f0fa2 0x1f4c3eb8af38936 0x1f44220857f0afa 0x1dfc108877f0c1e)) (q (w 0xdd437f44418f2a 0x8ca0abc1570c1f 0x29bc307423386d2 0x9a41368a6c96cb) (w 0x2fbe03b860e97c7 0x2fbc4b5827114d9 0x95c00e826917c6 0x1c9c3e687a904ba))) (q (q (w 0xa4458a4a6d8386 0x2fce26884d30faa 0x12ec0dd80250de1 0x146c48346f18972) (w 0x2fcc3ea82330bca 0x19b42ab4bf389a6 0x15b40dd846f0c8a 0x2c525fac4b90ad2)) (q (w 0x134c5f987d50516 0x256c5fa4b1589a2 0x29b41774bf3906a 0x19d45fa4a6d8386) (w 0x29b42f8889b10b2 0x1f4c3ec8bf30bb6 0x183a536c2a10386 0x2fbc5f1896b00f6)))) (q (q (q (w 0x1f343d4825d04ae 0x2fce3ec830d0e4e 0x1f4c1d786050f71 0x183a1d7c77f0afe) (w 0xebc2cc8bef02be 0x12ec24b81bb0c96 0x177c4ad85a30972 0x1c9c3d48bf30bb6)) (q (w 0xb9c1a082a50386 0x1f5c58a833f14da 0x11042bf857d0fa6 0x1dfc025874f0f96) (w 0x183a536c7670fb2 0xd1412e8021145e 0x15325f9c7270f52 0x1ea437880b1057e))) (q (q (w 0x12e424b87d70e4e 0x12c3a787670386 0xebc060859897ef 0x2fcc105834317ee) (w 0x192c326862b085e 0x154c23782c305a6 0x15b45fa84970376 0x19d425c84bb0ad2)) (q (w 0x226c2ee88590bf2 0x1ea417585f10bda 0x1d9c0e187cb0e4e 0x1f5c58a804b0e9e) (w 0x1dfc2bf87d30afa 0x30653684410fb2 0x169417881570689 0x6ec25c86570bea))))) (q (q (q (q (w 0x95c5f18a610c9a 0x1f4c39387cd04ba 0x16ac07b41578386 0x6ec378864b027a) (w 0x12e425d8bb1004a 0x167c4ad834505e2 0x55c2ec85db0bf2 0xc3c0e187270f52)) (q (w 0x17d45b282f0804b 0x19340dd84b90cae 0x82c1038a610b2a 0x304182830d004a) (w 0x1ea40e18b1514da 0x1d3c3b387270f9a 0x1f4c3ec84410096 0x1dfc2be87d70afe))) (q (q (w 0x28cc26f87d4804b 0x3063a781e104e2 0xbbc5f7801d12d5 0x3de39387cd0f52) (w 0xf8c350818f0159 0x135c360883f04ee 0x19d42b4891309a2 0x167432e80f71136)) (q (w 0x1bc1348be30182 0x1c9c3e6825d04ae 0xa843e8849b0e9e 0x4b2060c3d30ece) (w 0xf8c19580f781b6 0x1b0406e883f1466 0x15a448982ef09a2 0x3042ed88350b3e)))) (q (q (q (w 0x2d1414f8a130ece 0x1f443e7849b0752 0x131c1dc87b88183 0x1fe3a7801900fe) (w 0x12403c8bc513e1 0x95c5f1807f12d6 0x1c9c3e687a904ba 0x12c3a787670efe)) (q (w 0x1fe3e7849b0752 0x2043dc83f50bed 0x1fc2ef85a302be 0x10e4060830d05ce) (w 0xcfc2a685510aa6 0x1d3c3b3829f0682 0x1bfc24d87cb0096 0x15fc3e987d106ea))) (q (q (w 0x11043bf857d0fae 0x1bc0408bd880ff 0xfd457540c18e9e 0x9741028a151266) (w 0x15fc3e9849b0f96 0x1b7a0abc57d0fae 0x3a455c83450272 0xbac178830501de)) (q (w 0x176c2fc859f14ae 0x1ea403f81570bb2 0x1d3c3b387270f9a 0xdd437f80c10fb2) (w 0x1f4c01287d10882 0x16a4025877f0afe 0x1f5c01287d10936 0x1f3c2bf857d0fa6)))))) (q (q (q (q (q (w 0x1dc2cc40258efe 0xa9c2f2407f80f6 0x55e193832d0466 0x55c2e689ab172d) (w 0x942be87d702af 0x96220877f0f9e 0x14dc27c8b151551 0x8ce06a82be8417)) (q (w 0x1b7a13bc0e90c1d 0x20dc5fa42a186b6 0x17c444d88590cea 0x742cc42d385d6) (w 0x9741788bef04ee 0x82c32b85e10bea 0xc3453081a70c9a 0x2c5415082d3060a))) (q (q (w 0x1c9c3e687a90386 0x763eb87d30ece 0x1f2c43d816f0dbd 0xdd437f80c10b52) (w 0x1f3c00e87d10936 0x11043e5804b0e9e 0x1f4c012833b0672 0x1dfc2be87d70afe)) (q (w 0x740ab87d8803b 0x1f3c220857d0fae 0x126c5e5401d8efe 0x12e58e86fe804b) (w 0x3062a58439057d 0x1bfa0abc86904b1 0x126c583420b86fe 0xa86143853084ef)))) (q (q (q (w 0xb4e18c83210bc9 0xb9e11e82490a21 0xd6e149828d0bc9 0xebe00e837d0e9d) (w 0x162a105c1790415 0x11062ae842f85b6 0xe3a217c2df085d 0x3ec44a45a59292)) (q (w 0x2e5c1f284f28b57 0xfd45ef44f38b9a 0x176614682e70d42 0x15f43eb84410bca) (w 0x146c298851b03ee 0x17941228b728883 0x1106220877e8bdb 0x17943dc83f50499))) (q (q (w 0xc5c18f841f0b16 0x15a426a85170aa6 0x1f4439984d30cce 0x181c41a87d9003a) (w 0x1f2c22087d510ce 0x135424a45f18602 0x7fc4ea45f7862e 0x6f45d588c48bf3)) (q (w 0x17e42f28b5f0a3e 0x17dc0a7801d0936 0x182c421863f0be2 0x1f5413a88670c06) (w 0x743bf83010882 0x11409644418f96 0x16dc4cb83a901ba 0xe3436f86c10c06))))) (q (q (q (q (w 0xd4c17086ff144e 0x1f3c2ae858b06fe 0x24ca170c01d0efe 0x9a4170849f16c2) (w 0x6c40da8531052e 0x11043ec82530f96 0xebc539851b0f2a 0xb860fd8884852f)) (q (w 0x1d243e585d90bca 0x126c5a94297852e 0x743bf814f0bb3 0x17de27088848be3) (w 0x1d241298b2f0bda 0xa5e1d782970be2 0x153c5098439179d 0x17b600e82af0aba))) (q (q (w 0x1ee406180a31251 0x287c20f845f09aa 0xa640fc87cb0dbe 0x15f43eb85ed0882) (w 0x1f2c3ea877f04ea 0xebc129829b0f2a 0x276417340a3852e 0x1f2c14b87d50146)) (q (w 0x193c0de84ba8147 0x2f3430183ab129e 0xea436f8359071a 0x1f5c2f685e50f9e) (w 0x134c3bf82750afa 0xa663ca87cb075e 0x273a2f6c9d90499 0xeac32783f51242)))) (q (q (q (w 0x107c5e686030f72 0x147c36f8359071a 0x1dfc3e880a30532 0x9d422087d90f96) (w 0xebc3ca82970faa 0x23141fc8a108147 0x14a420f85170f72 0xa66129860911e6)) (q (w 0x134414c82110719 0x1dfc2f281cf0992 0x742ec849b04ea 0x12541aa891e8533) (w 0x177c421863f0c06 0x23140de820504ae 0xa640d7851f16be 0x1c9c3e687a90936))) (q (q (w 0x1f5413a87d90efe 0x1dfc14b80a3029e 0x28e1d787950f96 0x15a42b6843f0aad) (w 0x1f4c2bf877e852f 0x1dfc0518be48533 0xb4c12287488147 0xd4c45e845f0b9a)) (q (w 0xd5628d801d164a 0x19c111823d16dd 0xd5424f89330a1a 0x9a43a443558a36) (w 0x2f94129835507f3 0x1f2c14c8a2d0efe 0x173422f88bc86ab 0x10fc2f682d2887f)))))))) (q (q (q (q (q (q (q (w 0x1f5400e857d0fae 0x9d43e5877f06a6 0x1e5405183550faa 0x10fc3eb4441875e) (w 0x1dfc16982110afa 0x1dfc153801d0f96 0x11041aa87d504ea 0x28e1d787950146)) (q (w 0x2f92108c55f1519 0x74105877f0146 0x294a051c7950f96 0xc2c36b420b8576) (w 0xb4e34382ac854f 0x4fa1aac2731259 0x97209fc5930b66 0x10fe0ae83af90d2))) (q (q (w 0x11061cd839f089d 0x2ee0cc80bb05a5 0xe3a169c4270c29 0x26944e6442784fa) (w 0x17fc1b0459381e6 0x17b620f880a8b67 0x20122f8c0450151 0xeb449145f9883e)) (q (w 0x183e1498b4c8bff 0x15da315c62f1591 0x199e1d4865d89de 0x1a1e3e384210d55) (w 0x12122f5c5eb05d9 0x1bc62ba857307ca 0x1bd241bc2930a65 0x27fc35b483f96ae)))) (q (q (q (w 0x255435d4869923a 0x39c3584895923a 0x2b8a48fc445163a 0x2040ae49218432) (w 0x25560098b8a929f 0x26962af83290ae9 0x275602183310259 0x276614682930d01)) (q (w 0xb2405d49ff8e92 0x284e47387f69423 0x1f1a529c2750fc5 0x2bd252bc7c30af6) (w 0x13ac2964a618fee 0x1ab4185869694db 0x2ae620f880c9553 0x2d9a571c4670e6d))) (q (q (w 0x15ec3f74aeb928e 0x2bd613a8af08fdf 0x12ea58ac46f0e51 0x12942b344bb9042) (w 0x22845d248218952 0x2cbe27183ea9143 0xe3a5a6c35f0b29 0x2c125abc1791142)) (q (w 0xec081808b03ae 0x9461a9825083af 0xed2582c57d0f8d 0x29bc51d43b587aa) (w 0xffe1ff83f287ab 0x2e0251dc63f0929 0xa4c5f34b618526 0x2e2e16380ba96cb))))) (q (q (q (q (w 0x1c322f7c5ef05e1 0x62c3484bab8af6 0x17b43e34bb18306 0x2f1620f878a8bdb) (w 0x2f2e194855b0ae9 0x15b20efc1c303bd 0x1bb25e6c30b08ce 0xc2c3e442a7854e)) (q (w 0xc2c5b44bcf8eca 0x107c3744b6994b2 0x3c00a867297b3 0x2f143be46738026) (w 0x3c00a866297bf 0x60c36e40158026 0x2f961228b6e97c7 0x1c925f3c41f0f8d))) (q (q (w 0x156c2b94bef883e 0x15ce0b786da8ab7 0x25525f9c57d0ef1 0x5bc36c4bf5847a) (w 0x2bdc2bf8b8897ef 0x1e342bf880697f3 0x15ec3e94bfb8456 0xdac5b94bfd8fae)) (q (w 0x30060b786dc97ff 0x300e3be857f0f85 0x1e1c3c58b790f1d 0xdac1b48b7496f3) (w 0x1e3c2bf8808980b 0x1c242bf86f6980f 0x5bc0bb86909813 0x303626e849c9817)))) (q (q (q (w 0x303e3af857f0ee1 0x8363c5820d1009 0x1a4e6058a7f0d25 0x29fe3be80810ded) (w 0x1b82605c16f132d 0xfec0d4416b82d6 0x304e07989b29823 0x305636581890f41)) (q (w 0x305e0bc81730d75 0x30660bc81890d61 0x306e0b9816f0d5d 0x306c358817d0da1) (w 0x306e31d849482fb 0x1ffa00ac7f30029 0x11e43e44c1d875a 0x20a420f8c1f8d7e))) (q (q (w 0x2eae5d587089843 0x308e35c84790f1d 0x27c2610cc210929 0x1a044614c2587ea) (w 0x30a62be8bde984f 0x30ae402857f0f15 0x2ffa46ac3ad11a9 0x146c5b14bff836a)) (q (w 0x235604088d496c7 0x30b63c3857f0ff9 0x4cc0ac88471841 0x20456e4c2f8926) (w 0x1172618c15d02b2 0x21420944c5898a 0x30d6203845a9867 0x26641e187eb0a92)))))) (q (q (q (q (q (w 0x4440d14c378966 0x1fac61a4c398216 0x2f4c42d4c358786 0xf0c3f5840713ce) (w 0x2032203cb5f0966 0x12cc61a47eb902e 0x30d61e1845a97a7 0x2dda61dc2210a29)) (q (w 0x1e2a5bbc013001e 0xf7c2444c3d92fe 0x1f02244c45708ba 0x30a42f64c3f883e) (w 0x21e643c82588bdb 0x1f52339c6e30ce5 0x1f4a614c6cb08d2 0x11a43bf49d793ae))) (q (q (w 0x11e45964c418d72 0x10cc4738b90965b 0xb8e17188e29887 0x2e7a40ac2531029) (w 0xb9448f4b9f895a 0x2ffe18e8bfe923f 0x2dca26cc4a509b1 0x12c40124b73836a)) (q (w 0x2ee60ba8bb8804b 0x2cea4b5c19912d5 0x2d6c4854c45836e 0x31161468c4496b7) (w 0x2552623c43b07f9 0x6e41d44c498486 0x313611e82269897 0x1c1a627c9730f8d)))) (q (q (q (w 0x154c5004b839706 0x314e1d5892698a3 0x3156355857d0d31 0x1b3462bc57d0d71) (w 0x1b242bf86b898b3 0x3176072899698b7 0x1dfa62fc4dd1291 0x11043d441ef83de)) (q (w 0x1f4c23686c88883 0x1dfc233878098c3 0x1f4423686c68eff 0x1a8c0b5870098c7) (w 0x5a4370416b8d26 0x2f4c0fa84068d27 0x1bda203ca35153a 0x15f453047558eaa))) (q (q (w 0x15f43f24a3595ee 0x1bc4934af78f02 0x31962be878a97a7 0x119c3f14c679016) (w 0x1e3a634c80d0faa 0x31b64078c6b8afa 0x31b4233814f0efd 0x2be43c0414f95ee)) (q (w 0x31be20f87e095f3 0x2be657c857f0f86 0x3182638c77f0f1d 0x7be0f78c070afe) (w 0x1e04630c57f0fc1 0x10cc1fd8c2e98e7 0x31d608588be985f 0x1aca63bc3150e65))))) (q (q (q (q (w 0x1be263cc669062a 0x1a6a60ccc171832 0x2bd412e4187830e 0xdfc3854af584ae) (w 0x2143694c7b82f2 0x22ee04288ba98fb 0xc543474c7f94be 0x2ee2640c7330856)) (q (w 0x1b1c3528707062a 0x1fbc3fb46a59902 0x16ae08385aa8fdf 0x1a6a2ebc5d70719) (w 0x2c8263fc42b18fe 0x1a9439983151176 0x22ec60f4b2181ba 0x30fa596cb2d083e))) (q (q (w 0x2cb43528b211176 0xdc41bf811518fe 0x45606e801102c2 0x1a4634c8a1f0d21) (w 0x124c352c42d13a1 0xfec1fb8af89643 0x41c05184671642 0xddc1b880dd022a)) (q (w 0x1e7c63e8a5e822b 0x1de4215869b0afe 0x12544fd80a295f3 0x2fec21683ab12b2) (w 0x21463e8493081e 0x287c36e4b2d87ee 0x1a445968c7f8efa 0x1a4613a842b083e)))) (q (q (q (w 0x1044582cb050ef9 0x2fec1fd892b083e 0x28c22b8433093e 0x584348845f08ce) (w 0x236646c88bc8d23 0xdc408a869115f1 0x15cc37c411586ee 0x1b42348c37f0ae7)) (q (w 0x2cb60c1817906fe 0x61c35d46918d22 0xdc43488114830f 0x1e7c16687a2822b) (w 0x1de452f857f0afa 0x4541bb83710cd2 0x31641668c5a9903 0x2e22166cc790d7e))) (q (q (w 0x6b4590857f07ea 0x1c6439281a90356 0x31e606e80fb0b56 0x320e0d0819d05fd) (w 0x321624f8c2517f5 0x10e42a8894d0939 0x2b2643cc850576 0x7d44d683eb024a)) (q (w 0xf4406b804503ba 0xaec21c83a905fe 0x1a7c2be87c71722 0x321c04f877d0f7e) (w 0x107c1668c791906 0x1ccc2158301062a 0x28d206bc16106fe 0x6ac0d685ab1722))))))) (q (q (q (q (q (q (w 0x31d4359872f0352 0x117c23384790146 0x28a06bc37101ae 0x236422f84670e22) (w 0x1e1c323857d1002 0x4541bb837101ae 0x2cb40b08c8104ea 0x115c05140d79902)) (q (w 0x1e4a08ac45f08ce 0x214420f83ab12e6 0x15442a784970aa6 0x15fc2be879f0f46) (w 0x34406580d3022a 0x1e743bc8af90cd2 0x302449486fc824b 0x107c2088c7e83bb))) (q (q (w 0x49402e806504ea 0x35c1b8816106ee 0x316c4e18c2e83eb 0x41c36286b118b2) (w 0x14545fd42cd81ba 0xb3422b8433093e 0x117c23384790146 0x194031814303ea)) (q (w 0x7d61b8837701ae 0x12742a988d710a1 0x32142a8854f092e 0x52c06880d318fe) (w 0x236413a841f06fe 0x1aca1e8c16104ea 0x19222d5c0cb0b56 0x34c21987190afa)))) (q (q (q (w 0x11e405185ab022a 0x4940fa83d108ce 0x2cb41b8837701ae 0xddc1b880d7024a) (w 0x31f41d687c481af 0x287c31789530892 0x10b424a86e90c76 0x256424980a318d2)) (q (w 0x15f4402880b07f6 0xdc43d081610afe 0x35c3ff83770f16 0x15fc4948804824b) (w 0x260c0ad41f58f16 0x30f454543d18102 0xf4422f8c69059a 0x56c2db86031406))) (q (q (w 0xd640fa87c50102 0x1740a1870b0dd2 0x1e840b081250266 0xddc06b878b06e2) (w 0xeb45c880a2824b 0x204365868b01f6 0xd643858adf144e 0xfd43e286e906fe)) (q (w 0x202c21c849307da 0x1e842bf857d100a 0x198c3c587f306e2 0x170403f815a83eb) (w 0x125450f864314aa 0x154c1ac898f0622 0x5042a7870b0dd2 0x34c08a857d1016))))) (q (q (q (q (w 0x7d409980d10196 0x58409286630162 0x1ecc39c83710f42 0x1ffc1bb878b0fe2) (w 0x35c3d08c7b01ae 0x87c21140d786e2 0x1e7c2bd87a2824b 0x12741058bfa83eb)) (q (w 0x108e2be877c859b 0x35a2d5c41f1609 0x5e436840d786fa 0x15ce2b986478306) (w 0x1b163c981790df9 0x1f242158c7d0d59 0x2542c74711883e 0xddc3888c068e5f))) (q (q (w 0x124c1fa88168e23 0xddc6038c6d0872 0x35c40687110cf2 0x1d761be875c8e23) (w 0x1fae02e86d30fd5 0x1bc04089290f91 0xe3430185b702b6 0xdc43d2875d04ea)) (q (w 0x232438786ed06b2 0xddc3c78c070fd6 0x1e9440687110266 0x1c3a388c37101ae) (w 0x1e94388817906fe 0x208a06bc37101ae 0xc4c213471180ce 0x24cc11f8b72884f)))) (q (q (q (w 0x67c499423f96c6 0x26b43a4475d8346 0xfec35947eb85fe 0x11e408a8493020e) (w 0x117c23380a318ea 0xf7c1f1812c822b 0x205e58587928d67 0x1b32411ca0b0819)) (q (w 0x1ff2428c6c90af6 0x2fea464c8010af6 0x127c06b8377047e 0x277c31e48d786fa) (w 0x260a46cc467092a 0x302462d8c3108f2 0x2e441bf80dd020e 0x160c1fb88d90146))) (q (q (w 0x15442a581a10aa6 0x58424e88e70926 0x300a46cc377059a 0x11241d583ad081a) (w 0x254e24a863b0c5e 0x188c5d1837f1811 0x300c1d684490c66 0x254c1f6816107ee)) (q (w 0x30b421684330146 0x2fe24a9c37106ee 0x119c4a981ab0352 0xb3446c84330146) (w 0x2d4c06b837106ee 0xb361be849d11ae 0x15442a785050e7d 0x1d7431e82bb106a)))))) (q (q (q (q (q (w 0x124c08a83fb092a 0xddc06b82cd06e2 0x10bc1b6411591ae 0x152410d87eb0b16) (w 0x143428880dd0a8a 0x28c1fd84671642 0x45421c84330eba 0xb3428d837706fa)) (q (w 0x45606b837111ae 0x1432166c37717f5 0xb3439fc51b091e 0x235e08a80d7093e) (w 0x236606880d30aa1 0x4cc0a183d11811 0x254e5c9801687a3 0x254c42f83d11805))) (q (q (w 0xddc0b080a308ce 0x30221e8c11506e2 0x125432185c102b2 0x254c23c8c5a92a7) (w 0x239c4af80dd020e 0xf44219837f1312 0x235c24e88d90266 0x22221e8c37d022a)) (q (w 0x4543ae806500c6 0xb9a031c3d101ae 0x1d240fb8b75091e 0x23642a7855d0fd6) (w 0x18c06880cb01a6 0x235c1e8811501ae 0x624347406386fa 0x15f43d140658316)))) (q (q (q (w 0xdc434841158ef2 0x60434d406380c6 0x2e420c0cbb10db6 0x4455a43d18216) (w 0x1a461be89f08d1f 0x1fae43382750e59 0x2a72369c0930da5 0xf0c1ca8a830346)) (q (w 0x235e13a8528872b 0x12a473c3f70d1d 0xac0ec404b923e 0x13341f588eb04c2) (w 0x7248fc4df0a66 0x2a640d1495386f6 0x6a45af4983893a 0x68c54c8989833a))) (q (q (w 0x91c03649ad9532 0x2042053c0a7015a 0x12bc28649c3953e 0xb7406d49df8956) (w 0x1d82501c129025e 0xb422d4895912a 0x1b143dd4a1f8062 0x1f840bc879e8d8b)) (q (w 0x1be255ac7091507 0x2be636d86bb02d2 0x3052585c1710d5d 0x4345434b2d883e) (w 0x2ec620f87809727 0x1a8a542c30f1509 0x19603286c3030a 0x1f9a0c2c37302c1))))) (q (q (q (q (w 0x33417a4c159572 0x259e5dd896685eb 0x2d6a585c16d1615 0xefc4384c2f84d2) (w 0x1b840b6870098eb 0x56263cc5730f2e 0xc442ca4c7b914e 0x320613a838898ff)) (q (w 0x19603281870f2d 0x61e43385a115dd 0x1e822d0cbe30f25 0x21a41c7486b90d6) (w 0x1ac40bd86d095df 0x25b257ccaf91616 0x3744fa496d820a 0xd4c102835093eb))) (q (q (w 0x2ec65d8878a9617 0x225c4f54be38efa 0x1f143b286bf0312 0x27c2641c7bb0f26) (w 0xc2c3a14c85892e 0x1ffc0e187728e87 0x229e453894e990f 0x70c3a14c8981c6)) (q (w 0x16862d087ba9917 0x323637481830fc5 0x6ec25386410cc1 0x19861348be0894f) (w 0x1ff436481c31911 0x7dc27947fd8e12 0x309e5ba8c2689e7 0x32263c988df0df9)))) (q (q (q (w 0xa12647c81b1759 0xdf40b042858a36 0x562649c0811923 0x12c37a4c958b82) (w 0xbcc43f404b963a 0x1bc2098ac490ff 0x325e0e185ee963b 0x113a28ec51d13b9)) (q (w 0xeb422749dd9152 0xc401383ea9933 0x1d9457386fc9937 0x2b9c3b74c9d8f72) (w 0x2b9a64fc7d10e0e 0xdc400e4ca1958a 0x1d9c58f87d09947 0x2f0c3504ca58dfe))) (q (q (w 0x329e20f87e49787 0xcca654c38102c1 0x2eb464842df85be 0x32b640d815a9957) (w 0x261254bc139152e 0xddc3ba49858222 0x32c651b8576995f 0x572659c13902b5)) (q (w 0x794549415782ae 0x96405b80530046 0x17840ae815b04b6 0x2662549c2cb0b82) (w 0x14c2cd4cb5886a 0x96c12c80b70046 0x16dc421894f02b6 0x9244c940238102)))))))))) (q (q (q (q (w 0x7b426c424993d2 0xe3c549838c89b3 0x2cc0ac49938c1a 0x2f32059c0df023e) (w 0x60c37540df89a2 0x2a4c1ba87a29527 0x1c340b786ea9527 0x1c32549c7e51526)) (q (w 0x17040ae4cb786f6 0x32ee1b787a29973 0xc5465ec89710cd 0x33064948bfa997f) (w 0x2f9e5f3808f06f6 0x155e2ab85e90559 0x25cc2f4cca70f8d 0x4e45be85ca9987))) (q (q (w 0x13e4386873d0f6a 0x16062c08728998b 0x127c6128461066e 0xedc1dc8c7d0fae) (w 0x10ac2128cc30d56 0x1fd42db863b092a 0xf4c1298a930f6a 0x21044ab472989f2)) (q (w 0x38407886cd0fae 0x1bc394815b198a 0x107c3e383f50822 0xea43868a9301ba) (w 0x1ca44dd40e18fee 0x38420f87c707ea 0x1fdc1d4870d1526 0x113c230843081c3)))) (q (q (w 0xb141564729889a 0x18dc2fa82f1174a 0xddc3ba81c30e52 0x2c438689970f1a) (w 0x255e16687748e53 0x179c314872901e6 0x1924058807f0012 0xee41fb87d71002)) (q (w 0x10441d583b70776 0x2a4c39e87b50826 0x1dc03786eb01c2 0x1fdc1d4870d00f6) (w 0xe53 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1080962878159519856),(11,1053922586415644778),(14,117660227911766),(17,8377647825138995449960361045000223),(18,1103515515141021862),(27,128106460790951),(37,963870386419859479),(38,136905372541104),(40,747805852612901954708832616486),(44,1094503917570736158),(49,9150620989088540336225),(50,105563317993505),(53,4787228079226556281432398797865098),(63,122406174417886809864421391),(77,113813010899103),(81,117660630597718),(83,720655664502882440),(89,708186330525489717430808944659),(92,103375628089503363965288518),(93,282270278373146871828672757766),(96,73753441132027985081565363),(97,7969822201140747640968),(107,9150666050926625734753),(111,113647623771502378138214455),(112,599234009235711012293845573661),(123,65288783471741156182868104),(138,133053793386560),(139,963870386419859607),(140,6789163015433742393479),(146,129207784300683),(159,163425615864559321056148537350),(167,1117025762857664601),(168,1121529913180356761),(171,14508844018487257410486286),(176,1425454),(181,10604380193),(190,86871619936289),(192,105562780737569),(194,1581102),(195,34231515393912578560979619022712987680),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,194621209395299),(226,2089335797133173826439968242941962),(227,10847144907794660253702),(228,10847144912192706764806),(233,1044962122311065775),(234,1040455772629491847),(235,8523328107792261324935),(236,819750800968704134),(237,1035927981531660455),(238,837756401639604254),(239,108202698242195238399959087),(247,9150639020532969963609),(250,133056612008000),(261,133605830877331),(262,8855491099955487432747),(263,2170465435547780508135207559380998),(264,9187559541273404022956),(265,10994736881380184383498),(273,837765199746654346),(274,1053944579064430763),(275,1053937981860438154),(276,1053944578930204810),(277,15704998003),(281,950361788171845811),(284,3166841945927238811508330526998352991625650202),(287,74962330125735402235445422),(288,9150548930945954291766),(292,136905372786861),(294,129206173802669),(295,1044962121035997319),(296,8707655931444491026493),(315,73450914551752541345202310),(317,123616834470152191827386402),(322,132506923311279),(331,113652751966364216383176756),(332,128657223270486),(333,1080969475564880016),(334,31435871654542306642878486),(336,132506990272657),(339,1116992767508553756),(341,11289920813158069854226),(342,11289920815357093109778),(351,837769598330101906),(352,1089971177462849682),(358,16242262199),(361,123314123386402265906036753),(367,9039769388963176186008),(368,132506923180201),(369,16442941589),(371,129206173704365),(378,102266997989527),(379,833261599850815622),(398,16712081601),(421,1121529913650462902),(426,96718529974000387191210001),(429,8892294512816187121750),(458,8523368657784717525126),(459,963853886832238615),(466,2434166482744992868098160277864488),(471,1292558934397468686),(472,12027664488512367419398),(473,12027736546106405347334),(474,1468229559387742214),(482,118211392708743),(486,8486470663288824971407),(487,1035947225669755014),(488,1094500068206502035),(490,136123914217833424300824916365043906568202),(505,1486246156249423882),(508,16175161393),(510,1053957775351300234),(511,181426532737034),(513,1396207697464320050),(515,9150666051479267893455),(517,7933032281490435760271),(522,1040449725315760270),(529,113262180851790),(531,11806461178465904492561),(535,15839207605),(536,1522279351851835410),(543,14206428078128464511811598),(544,188030850195478),(569,136349643120727),(580,1117010919181975702),(588,16242262243),(590,15705358563),(591,16242229475),(592,4316799350066922192914),(593,3579060201952221806617),(595,4206348599445921824812),(605,31435871654537908059422734),(609,132502963724459),(610,8523418197380820164758),(611,8523413684433464967302),(618,136353804386393),(619,13282160193960348811304),(620,297137347494716231541116469282),(621,98967590600800),(632,1117024664621465768),(633,9187573055373639557289),(634,9150670557827942875336),(635,1117024664621220008),(652,269902968788123804504984715298),(654,132506923385005),(657,131957302050987),(659,1042470036902331519248535846944),(668,931039112868091513011654033446),(671,7626953570371634206016490371997718),(682,13872496542212319518776),(683,35365286459710967164330002),(685,1121529913448792245),(688,74962330121231250302075052),(697,105563720261665),(704,282282369181013649247013716026),(710,14351864145614343323654),(711,13892698251),(712,14499438098204019736582),(713,26296202859679909463449626),(714,14315123789751604543522),(715,2312442300355490579888528234397714),(716,14942159955973048975366),(717,15089733908562725388294),(718,15089887040847405711394),(719,3449143),(720,113262583201825),(721,3514655),(722,11807001702232020680736),(723,14499591230488700059682),(724,127008895680551),(725,1089984372004495457),(726,3449113),(727,3514649),(728,3547417),(729,247606446115881701997610811420),(730,3416349),(731,3383583),(735,1116998272918749241),(736,3547423),(737,14647165183078376472610),(738,14794739135668052885538),(739,217710953578554),(740,219909976834106),(741,224308023345210),(742,136905506881720),(743,3186983),(745,3186987),(747,19647258394225192691089440),(748,1094503917570941109),(750,3481903),(752,3547439),(753,3186995),(754,963869287847886934),(756,133054732320881),(757,1589801458478759958),(758,1090003065044942945),(759,16624574905800796888285198),(760,7416383835288028430476),(762,3547447),(763,132506923622569),(764,1080992560543703119),(765,13872496542762075086873),(767,108202661326189092844003375),(768,80273610948675),(770,1058470171139063982),(774,3547457),(775,136905372278929),(776,282282369181081207639739269186),(777,1121528809910419486),(778,15052993570294320398402),(780,3318087),(783,3383631),(785,3481935),(786,3514703),(789,15237406969485557424159),(791,3383639),(792,3449175),(794,3514711),(796,711649014735487006),(799,3514721),(800,3252579),(802,3285347),(803,86867928686625),(804,1089951383434608754),(807,3383655),(808,2941263),(809,1400676665629884454),(813,2271889873848535090615370251567138),(814,1121515067961442473),(815,3383659),(816,132506654941233),(817,1080944184179867760),(819,1121521666037842089),(820,864771402066083904),(823,222109201236019),(825,98967590600732),(827,207264452116512),(828,1116972981198831736),(831,136353267449976),(832,1026919683100868776),(833,11806208973589243494429),(834,13097638680886774136866),(835,1089984369185931361),(836,1121523865060974745),(837,23879015370781403396653070),(838,127007485706375),(839,1089988771125354635),(840,8670987639222433144970),(841,52778772979737),(842,1121523315305160857),(850,7784962896653636075542),(857,7416487435122425118868),(858,136355079987414),(866,927847086958428193),(873,129206509101195),(874,129208120172751),(888,1121530461996646552),(889,7896134288640320413774),(904,13892935819),(906,819735405792378934),(908,837749804301860922),(910,80273610948704),(912,1053937981860438159),(914,927821796849270862),(916,5801368372191132714958803490430991),(918,1445681871819423758),(919,13892968587),(921,299615645461891771489036132384),(923,72846488039968136470396960),(925,7896044219949998620695),(927,132506923581595),(929,1042418959786412277015595376678),(931,133604220297363),(932,16175161520),(936,1121523315976560841),(937,132506923598041),(938,133053390503966),(939,1085494518957547689),(940,136904835916004),(942,1085496712611577990),(959,963872582959571002),(1013,34154552733070276633559054),(1015,16242262245),(1022,38884584222152624673024945944762114080),(1032,133605160050886),(1033,783705507583754289),(1034,1080969473349263407),(1035,8486466157489234174016),(1036,136355549659256),(1037,2629919),(1038,1445673074652561430),(1039,12684796050),(1040,206716307021912),(1041,1085497266461556937),(1042,1117019159009239136),(1043,3088695),(1044,1117024659184681049),(1045,6420237140058287759494),(1046,129206509232273),(1047,132506923311249),(1048,2941215),(1049,1292568830941724704),(1050,3449209),(1051,132506721788049),(1052,1445722008624889912),(1053,36574286156377732283760672),(1054,118761685901447),(1055,7600878300365559554063),(1056,125358889951385),(1057,3383599),(1058,13872496542763753201752),(1059,2892063),(1060,13893189703),(1061,13893189647),(1062,29319698004843549425926166),(1063,36573843430029008950460454),(1064,133056611680280),(1065,86871083196446),(1066,1080950781651984414),(1067,16309330098),(1068,3481959),(1069,127008023109834),(1070,113812943519879),(1071,13892804747),(1072,1067455927970775194),(1073,11142297321521979711530),(1074,34156139369243293977493518),(1075,11806425149669892284448),(1076,1116992773347090489),(1077,1080969471201878075),(1078,13892698183),(1079,13892116495),(1080,1026938925829267591),(1081,86871082803233),(1082,1094477525801844870),(1083,11437526296992653131814),(1084,14508844018487257410519054),(1085,18438295676613867996438542),(1086,10551974489564368805902),(1087,102266997989522),(1088,16375980203),(1089,2629947),(1090,16175161576),(1091,111607544397852),(1092,132506923385002),(1093,1121523864993988761),(1094,136905506832562),(1095,132506923581642),(1096,19647258394216945615552526),(1097,1094493471136932041),(1098,9150449851754151936057),(1099,176478126538784),(1100,15369502906),(1101,3383607),(1102,36574286156372784414244886),(1103,1445722008624758840),(1104,11843201539279130247199),(1105,19647073926779507122053142),(1106,2810167),(1107,195611453197918226425913270294),(1108,2810143),(1109,1292581477405999126),(1110,2547999),(1111,1292563332980850710),(1112,2810191),(1113,9150548936445525671993),(1114,1117010367546597430),(1115,2892119),(1116,1876156),(1117,7933032281490502852747),(1118,3579064702805016444960),(1119,118761685434515),(1120,7084265876919165763648),(1121,136905506963634),(1122,1094504467595583658),(1123,19647258394225192422604814),(1124,133056612319334),(1125,127008023109774),(1126,118211393167502),(1127,136905507012824),(1128,2744607),(1129,7637843854910089724038),(1130,255042247670909137507758366745),(1131,13577312604388730609711),(1132,133605830647955),(1133,1089973372055986237),(1134,13208413754460270542886),(1135,19647110820264355939139598),(1136,136903694680245),(1137,12080865429),(1138,1466517),(1139,1089988771460898955),(1140,14508844000472858901004302),(1141,16174620839),(1142,1035930179480633371),(1143,16711983288),(1144,132505715417264),(1145,3481969),(1146,16926990841650492131713038),(1147,16174096433),(1148,11806208971939372072977),(1149,118211392684167),(1150,1116998273120780461),(1151,1035929631336022183),(1152,64987400553562886739443847),(1153,8412683686993449918614),(1154,968387732895285383),(1155,133606502006965),(1156,113809588076679),(1157,132506453745840),(1158,2028404384168011861222355525255174),(1159,1693488165703065656),(1160,6862832853051513225232),(1161,13872496542762679066649),(1162,16175169585),(1163,9150639008432972570679),(1164,19647258394225192691040270),(1165,4464580488031405129753),(1166,1116976274834137143),(1167,8892371093802672767158),(1168,1085496717980688557),(1169,13208332681418425950255),(1170,127007486189710),(1171,129206509420686),(1172,15772278926),(1173,129207784038539),(1174,11806461178466844147744),(1175,16107815056),(1176,13872496541113814548536),(1177,132506923581610),(1178,68916704646735860700725384),(1179,131951999713310),(1180,7084261359569871495198),(1181,118211057508499),(1182,118211393175753),(1183,1445686270402904086),(1184,19647258430258388293386262),(1185,133605830910133),(1186,125358755668167),(1187,132506990731465),(1188,16175136817),(1189,116009685147786),(1190,129206710821018),(1191,10551893420373096783894),(1192,1080959577744744497),(1193,117659959287894),(1194,1026919682631098536),(1195,133056611369014),(1196,133605092835482),(1197,3449191),(1198,118211594215559),(1199,125358755692694),(1200,968389382498336903),(1201,532377693136060106355676102720),(1202,15302598855),(1203,9187577558973267247304),(1204,151046518514938761147261861910),(1205,2028404386284037923462673126735878),(1206,1040450275608043655),(1207,136905573728361),(1208,133605160050838),(1209,15772278982),(1210,927841585306451985),(1211,1585320400987095065),(1212,136905573990569),(1213,1400655221998616608),(1214,26599578134303431016529945),(1215,1080982122229792827),(1216,26599578134303431016529942),(1217,8634098657421608239242),(1218,972895730905047175),(1219,13893156879),(1220,74962256293718157952106630),(1221,1099011915513651410),(1222,16926990841650492131688462),(1223,36574286084320138514333728),(1224,12618009843415447429145),(1225,71946493676246668789299004826024402958),(1226,931027632500050764523907579929),(1227,10551803340134145040406),(1228,1040449725517127830),(1229,7637843854910693818512),(1230,127006881923177),(1231,1099011914909311159),(1232,6715326495144419672203),(1233,127008895525063),(1234,136903694655641),(1235,16926990841650492131721238),(1236,26599578134303431016497166),(1237,15638233305),(1238,74962256293707713464123530),(1239,2150183023526277184971203076702218),(1240,118761685434439),(1241,1396214294534086678),(1242,819734304602726454),(1243,1085496717242679497),(1244,13892722827),(1246,127008895525006),(1247,118761685926023),(1248,13893189767),(1249,1094501718346629335),(1250,8597218685024632193230),(1251,927841586380546102),(1252,100063142076470),(1253,131953609793590),(1254,10551929453568162258970),(1255,13208413754460270772294),(1256,3579064714901120614422),(1257,9187523510829668040878),(1258,75263602025642968384438417),(1259,1053959970750283865),(1260,8892357563211104788625),(1261,1121530463808970968),(1262,1292580927314640918),(1263,15772459210),(1264,129206710657163),(1265,11437373169657520209951),(1266,1080963972637253686),(1267,1040450275608510671),(1268,136905372827879),(1269,96718234826095207838384153),(1270,846837432704650965130858979350),(1271,10551929453568162258958),(1272,8670987639222433071242),(1273,13208337187768711700559),(1274,118211593429015),(1275,118211594018951),(1276,3579064702805016444957),(1277,1589819052812550214),(1278,1085497268072374471),(1279,8892389114796842573969),(1280,134156593365165),(1281,7969714099905612628104),(1282,1085494518957547718),(1283,1085494518957662409),(1284,14352192925980401221638),(1285,132506990485703),(1286,74054676273597726984421512),(1287,132506721984657),(1288,289712426013869455805281026054),(1289,15369650290),(1290,1094503917571096746),(1291,132506923622601),(1292,1080977172481187894),(1293,11437508310082001494038),(1294,113812943659143),(1295,118761685377159),(1296,1090003616613032137),(1297,3579064702805016510496),(1298,8892371093253520957623),(1299,544988885588344857),(1300,289712427268365146958739079202),(1301,1445681871819456526),(1302,136905372819687),(1303,123615100291544634567647238),(1304,127008761258150),(1305,8560329705972183711912),(1306,1089973376486047912),(1307,136905372803300),(1308,136904500256983),(1309,235851754438688),(1310,136904500256921),(1311,9187564043226314375342),(1312,136904768413877),(1313,6494028612805793497224),(1314,1062978719843852475),(1315,127008761233513),(1316,132506721919145),(1317,1121523865061089449),(1318,1121523315305275561),(1319,16175161449),(1320,134156727894231),(1321,1080916691489529903),(1322,122105197422654854925770786),(1323,133056612122702),(1324,819754099772031030),(1325,1121529911972421813),(1326,1058472370833637583),(1327,927847083938684992),(1328,1089970077414260850),(1329,1090000317876617386),(1330,113813010899115),(1331,13893157003),(1332,7637771786870221488182),(1333,846849518089030855946956030024),(1334,136905372827817),(1335,117570471175457090184601610),(1336,129207784562827),(1337,1117025214511390934),(1338,1090003616747274442),(1339,127007486197961),(1340,7637771781922016583734),(1341,73450582312183234219262006),(1342,1121529913046163637),(1343,7600896314764337471503),(1344,1103514961828012178),(1345,1053947873034772511),(1346,571996609764109550677863374870),(1347,98416425255046),(1348,8966135548799832473746),(1349,8486470663288824971398),(1350,1099010266178748588),(1351,133605831139506),(1352,133605831139509),(1353,16241279009),(1354,8966135551548611543186),(1355,160950038533970314825782403086),(1356,127007485845639),(1357,1040450824424702118),(1358,1040455773166624934),(1359,127008895590599),(1360,69823804979453883109982342),(1361,129207784562858),(1362,15369437304),(1363,11031603344631304355874),(1364,9150404794861318774800),(1365,128107534688406),(1366,1445686270402904102),(1367,127008760782983),(1368,1053969320827281543),(1369,1040456872678277270),(1370,1053947876525031457),(1371,10671095862),(1372,1117024657037074511),(1373,1035927976296177703),(1374,1040450824827379878),(1375,1049465171377447046),(1376,136905372827849),(1377,113262583488576),(1378,927828394320977935),(1379,105560700215360),(1380,12617969311018801094687),(1381,131955221332032),(1382,105563720646689),(1383,86869002543134),(1384,113260301787166),(1385,125907906732129),(1386,117655328178255),(1387,131955221250102),(1388,1080990361252012111),(1389,131956831207503),(1390,927843788423544859),(1391,1080966175754420251),(1392,160949132097932079029763121166),(1393,596758430023459518457370312736),(1394,131955221053470),(1395,26296202859679909463449614),(1396,1080977170870575134),(1397,614091105973948924137363071015),(1398,7600923311624432263215),(1399,96723215973969593341706272),(1400,7600923336362504347663),(1401,1121529913650503862),(1402,747778050492341194612722188326),(1403,16241868896),(1404,105563720712225),(1405,810742502202261534),(1406,1117025764334076084),(1407,864790096045736000),(1408,105562780590144),(1409,4464634536726706454560),(1410,133054732910670),(1411,8523413693231168536710),(1412,1094503917571063974),(1413,842270997188419627),(1414,1094503917638443174),(1415,1117025764266959021),(1416,1860043827621675046),(1417,129207784399021),(1418,960678044181284148693388820546),(1419,73450730012249808406995078),(1420,1080977173152276544),(1421,65289927304997658451706002),(1422,891799597302013967),(1423,255032272593907155633241767950),(1424,61056435924611024069853206),(1425,9150449805020680085568),(1426,136905507045564),(1427,7600878270131204579382),(1428,55617229250799540561395848),(1429,132506721837201),(1430,8855301930078433828897),(1431,9187518998982025592968),(1432,932325396946477086),(1433,13577348635934797389872),(1434,111225640025577860217970735),(1435,65289410719586457463455889),(1436,136905036882101),(1437,136905372762288),(1438,136905372410025),(1439,711647912471945246),(1440,1121528813937426601),(1441,8892199937224012447774),(1442,1094503917571219657),(1443,134156593750204),(1444,1085495066028654622),(1445,1058472916629209118),(1446,960671696029296936800586317853),(1447,1121514518809747640),(1448,136904567341208),(1449,133605830877365),(1450,133053121257526),(1451,240186664156269352916145717279),(1452,129208120107209),(1453,16175014064),(1454,864744459064320025),(1455,9150666051479267508390),(1456,132506654679185),(1457,8892389113697733558444),(1458,132504641413265),(1459,9150620988537844391975),(1460,74960116241692341310070841),(1461,1053967120931905690),(1462,15772278919),(1463,16174678189),(1464,6715326496793754263686),(1465,1117025764669620397),(1466,124806650757288),(1467,1026919682631073959),(1468,931005871798895159290219675704),(1469,133605160050823),(1470,123615100178952994481725446),(1471,123314603015258981706301506),(1472,132506654736553),(1473,8486430102296889712670),(1474,11437499272096421175318),(1475,1121521114201645228),(1476,1053941280395296874),(1477,282270278483854357868694290438),(1478,927840490828922958),(1479,8486430115490425069607),(1480,133605965357206),(1481,968372336846889098),(1482,837768498281513075),(1483,136905507012792),(1484,1585400116922744864),(1485,1974501),(1486,133606300901577),(1487,16309362903),(1488,12322780866295170981919),(1489,100949106358957323512569887),(1490,11437373169657520111647),(1491,3367548648892260790728930442054176270729756678),(1492,113813010653319),(1493,133056611729438),(1494,11806425149670160719904),(1495,11806208974138932191257),(1496,131953878229050),(1497,968367938397724810),(1498,927794302950825999),(1499,23878056036510077672480790),(1500,2398328957001978265617),(1501,16711983320),(1502,594269253716565678909459382412),(1503,9187406391946964574286),(1504,279794095952431733781381193750),(1505,7895918111459421577231),(1506,1080966171660509242),(1507,127008761258023),(1508,15772278799),(1509,1121529912375025817),(1510,113643491624268673533354039),(1511,9150512902143969075257),(1512,127007485730951),(1513,129206509420559),(1514,1121530463808970936),(1515,963817603619627039),(1516,131947905540124),(1517,117655328178193),(1518,1121529912375124149),(1519,1080977172749623354),(1520,132506654941360),(1521,131955221282874),(1522,16174784685),(1523,8928940283738419241057),(1524,16174784688),(1525,1022632166377712273343293677590),(1526,932347388051546258),(1527,7600716159789227188321),(1528,5050921699085026383583491989643319),(1529,105565599457344),(1530,1026919682966642856),(1531,837722860897443871),(1532,1053944579467083944),(1533,16242262202),(1534,133056612188246),(1535,133057081778349),(1536,927794854787031071),(1537,128656686399566),(1538,124807523311784),(1539,136355146842232),(1540,128655343992862),(1541,10551974491763392094230),(1542,1121528814071783651),(1543,128655344189494),(1544,1058457524204880006),(1545,11437787517865735675935),(1546,136355548954703),(1547,864774697848676383),(1548,864778000075071521),(1549,226505905602592),(1550,8855473044873370263623),(1551,9150512885652569923662),(1552,106394622792125097779666976),(1553,9150422813660022513722),(1554,8670987641971212140682),(1555,9187573048773214306472),(1556,8855401009271242760281),(1557,131957100331120),(1558,128658297012326),(1559,16175013937),(1560,708163969013848060646545154070),(1561,113812742217867),(1562,1040450275608486038),(1563,614091710584567810178229362838),(1564,1022435325195247754),(1565,1058470170803527819),(1566,1080982122230399088),(1567,1035941171577012321),(1568,7896044216647773003834),(1569,16309215382),(1570,136905372311697),(1571,73148646126795141430788234),(1572,1067478468093370536),(1573,1638581),(1574,1053939631262097546),(1575,1090000315728412750),(1576,132503769030773),(1577,129206508961863),(1578,133053390389264),(1579,102264782872600),(1580,133053390454808),(1581,128655343943704),(1582,86441406101644783734988825),(1583,136905372786737),(1584,15704260667),(1585,8486466127797655748697),(1586,131953878524016),(1587,133057014612080),(1588,1117024663345430617),(1589,136351925076083),(1590,136355683713144),(1591,128650444619855),(1592,1117010367815032890),(1593,15704997984),(1594,1026938926030594183),(1595,299615645461891771488432029721),(1596,12886196257),(1597,16926990787607296603275286),(1598,129206508986507),(1599,960678044181140015910979174434),(1600,11806425149670160793647),(1601,594273485621062148359516176431),(1602,8670879544034477555811),(1603,8855473083357954695207),(1604,4178651795082777512440015679045646),(1605,1042418959786412277015595376687),(1606,131948912058401),(1607,10588940040805330313248),(1608,1499182),(1609,100610615795727),(1610,1950076232918056982),(1611,31131869222130632009891854),(1612,12618036865013211848726),(1613,1044953874295808135),(1614,4340945741489597362302450498011150),(1615,4665484102188652763256395961466894),(1616,34230825868731988208249214549339930655),(1617,117660697706582),(1618,38219645765129442846264554911344803854),(1619,133048558297167),(1620,1302574),(1621,11806740428032691372064),(1622,1445673074652561422),(1623,133053457252406),(1624,1121528813668991160),(1625,10551803340134145040398),(1626,1040449725315334291),(1627,133053457252382),(1628,1950076232918024206),(1629,133053457252416),(1630,34155733468816078933450784),(1631,299615645240530842603917410329),(1632,133054800019598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ee2dd859f1749 0x1132661c3df12e5 0x92c0574cc590da 0x22c64588408998f) (w 0x33260a380cf07f9 0x19a2665c62f0899 0x57a666c10d0212 0x9146634ccf93ba)) (q (w 0x3346309870e998f 0x334e198832912a9 0x217266ac3290af1 0x19c3474c9b9936) (w 0x39c3b0468f844e 0x21a444a4cd78d76 0x74e0e9816090d3 0x15c244ac37902c1))) (q (q (w 0x336e4ed8cd9938a 0x28fa2b7c56f07d5 0x27a428d84990702 0x2b062908ac0947f) (w 0x2982112c68f0449 0x2cf42af8b890af6 0x14b42bb85710a42 0x2e6c51b88cf110a)) (q (w 0x1e0434186e08d1f 0x61c3a64a378f2e 0x1b143dd83790a2e 0x2e341b3837b0b16) (w 0x29f418084d103fe 0x300c2e688cf0ab2 0x1f143c9849d14ae 0x122c2894cdd8d1e)))) (q (q (q (w 0x7fc5c6851f1102 0x15642a5834b0632 0x1bf2289c5cd119e 0x167c17780e306f6) (w 0x2e3c13a82570bb6 0x1df4102821d0e9a 0x143c35f87650afa 0x15dc3e38301177e)) (q (w 0x1e4c5c684ef1496 0xea459c868f0f8a 0x1f1c2be877d0f7e 0x143a525ccdd0a26) (w 0x15f43be8a4b0432 0x292e66e85130f8e 0x228e07181711145 0x26945df865d1719))) (q (q (w 0x2e3c13a88a30d7e 0xde43b2874d0752 0x1efc1bd86fd06ee 0x1f1c2be877d0f8a) (w 0x1e4c347851f0a26 0x2c4232eccdd1496 0x14a45c38665171e 0x125c3e085170a3e)) (q (w 0x2e3c19186f29497 0x2e743dd84b9092a 0x182c2d0864f0c7e 0x2c941a983890c06) (w 0x1f043c982751496 0x1344180849f092e 0x1d9460986fc9497 0xdf41c0854f0f72))))) (q (q (q (q (w 0x180c245889b173a 0xd4c5ba8389049a 0xc042ac8b25085e 0x16841c74b1183fe) (w 0x145c294866b0c1a 0x134418087931622 0x304e2348b209623 0xe5c0b887b90f76)) (q (w 0x153c37e8b9d091a 0xb543b283810d7e 0x14145ba8b87177e 0x7fc24f85590a3e) (w 0x153c14f8c9c872f 0x2e74037808d06fa 0x9342d080a90916 0x2c942178b750496))) (q (q (w 0x9a4140869f072e 0xfa4525874d1622 0x156418081ff12ce 0x197424f85cd119e) (w 0x1a3c3e2879319ba 0x93624d85128497 0x1f1c2be83790ef9 0xde46014281849a)) (q (w 0x1d6446742818502 0x144e3df8a57072f 0x19762af87590ae1 0x180c3dc889b13c5) (w 0xc0406688671566 0x15dc3b2829f1502 0x138c362837706a2 0xea4247848b0dfa)))) (q (q (q (w 0x864288858b06f6 0x1efc3c9851f06ce 0xa043a6868f0f8a 0x9343e3857d0efa) (w 0x1eea126c24b0a26 0x1ee435f8c8308d2 0x15dc0f884cd153e 0x2e342728a4d0d2a)) (q (w 0xa043a6865d049a 0x92e3df868f0496 0x1e4a126c5890a21 0xdbc3ca4281979e) (w 0x28c1bd86fe89cb 0x328a289c38517ae 0x144e289879506de 0x149a32ecca30145))) (q (q (w 0x156a293c5bb0b6e 0xb7c2bb4327864e 0x20451542df8ae2 0x10222adc27510ce) (w 0x140430d80ef076a 0x2042ad8023129e 0xed630f85b704ea 0x72362c2751145)) (q (w 0x694156474d86de 0x210c44d805105d6 0x69613a88670c06 0xec625e84290761) (w 0x14dc531442989fe 0x10a43e981a507ea 0x16442ea85e70c2e 0xbbc10280e900fe)))))) (q (q (q (q (q (w 0x210c44d864f04ae 0x1ea439388670c06 0x1dc0e184b30a26 0x9d404087b900f6) (w 0x14dc4948bfc834b 0x193c0dd83b089ff 0x2eb42eb86030412 0x192c0d3861706be)) (q (w 0x1dc040807f0b22 0x12721d8c27500f6 0xa7c46185d59252 0x5642dd859f05e2) (w 0x1f5c1d8813501d2 0x22cc183830309fe 0x1f343ca86df034a 0xcdc28987a90e4e))) (q (q (w 0x1bc3b381c30966 0x254c37f80810f72 0x741b7801d0e9e 0x4dc53743b18f96) (w 0x1bfc652815b09ff 0x1d9c28987a90e4e 0x1b7c1af859506f6 0xc1c18185df0b46)) (q (w 0x9d43f5825b118e 0x1c9c3e6801d0f2a 0x1d9c0e184b30a26 0x741b7864b8e9e) (w 0x23c49443b18762 0xea45e387ea8dbf 0x144c24d8af31166 0xec43e8874f0f9e)))) (q (q (q (w 0x12a3dfc74d0f2a 0x1fac47488b302a2 0x254c37f87cf0a26 0x1d3c3a6879504ea) (w 0x1d9c5f888b292cf 0x2672525c7950f9e 0x13ec1d485290772 0x210c1da82590f72)) (q (w 0x6f452588670c06 0x1f443e7876712ce 0x1f344c9866b0762 0x1c9c3d489530dfe) (w 0x1d3c289879504ea 0xed63df87d30e9a 0x1bc04089bd0f71 0x1d3c3e783b50f7f))) (q (q (w 0x254c37f83b10fa2 0x259e5ac83a8876b 0x1b04025830911bd 0x1b0637f87670a26) (w 0x2ff44b38ad50f71 0xec43e887cf076a 0xed606a82c08763 0x14a24cecbdb0d41)) (q (w 0x1bc268825909f6 0x259c4de83eb0fa6 0x12543dc845f0772 0x1f2c3e78513083e) (w 0x23cc301884304ea 0x219c305863f0c12 0x1d3c1d883010a26 0x192a4cec99d008a))))) (q (q (q (q (w 0x7419b8767034a 0x1d3c1d88301070a 0xec63e787be834b 0x1f443e7899d0751) (w 0x254c37f87cb034a 0x192c1d886c08c97 0x1bfc3e581a50fa2 0x13943a7827512a6)) (q (w 0x6d410841a5803a 0x741bc81a48423 0xec62178afc834b 0x15e2272c1eb0cb5) (w 0x17dc2f2464b947a 0x146c2c5836506ce 0x9a4268883a8bef 0x14b43ec88b30cb7))) (q (q (w 0x154c4f487bf8a62 0x144c1b787950bee 0x126428d801d093e 0x14b22fbc1a50faa) (w 0x1efa32dc5310cb6 0x1e5428985e50abe 0x1f5428d858b0aa6 0x742f28365034a)) (q (w 0x221410c81fb06de 0x6943ea89330e92 0x192a2fbc01d0bee 0x1efe2af8b390a56) (w 0x2df22fbc5f717f9 0x20ee0ad815d01de 0x154c28985850cb5 0x2676289865a92a7)))) (q (q (q (w 0x2e5a2d2c5130b49 0x1f5418088b309d6 0x27a63a685f7034a 0x154c3ec88b31339) (w 0xd9c2908a01164a 0x1e542fb81a50faa 0x2672525c01d0e9a 0x15643ec88b30b06)) (q (w 0x17dc0d287d50aa6 0x2c524cec74d0f2a 0x140c24a8a6f07de 0x16dc32f863f129e) (w 0x1f342d286030c16 0xfbe28987a90e4e 0x2e5c6698c5f0d81 0x17dc0d287d50f9e))) (q (q (w 0x741bd874d0f2a 0x22cc1f745039496 0x1f2c04085030fb2 0x12403384110f72) (w 0xd441028721044e 0xea41e984df091a 0x15342a78497093a 0x1d343ca87cf0ece)) (q (w 0xde43a7837b0dfe 0x1f4c28b85f71496 0x744ce858b0a36 0x1aca033c1a50faa) (w 0x13344728b8103ee 0x70c06e804b0fa2 0x226c17582ed037a 0x1e543b385a50c06))))))) (q (q (q (q (q (q (w 0x6943ea837b0e9a 0x27a414f83790e9e 0x7403382b30bca 0xea21f7ca4b0bee) (w 0x13b41f745038f9e 0x17940d287d50a06 0x17dc00e80670566 0x7dc48540679496)) (q (w 0xfbe2758b97119e 0x10e406d8193024d 0x2f0c5dc86c101ba 0x9a41ad81f90d42) (w 0x1f542a78a490a66 0xdec37f85f7034a 0x27a41a383790e9e 0x292c00e83650bca))) (q (q (w 0x7e63a6879500ce 0x13442708c8b0fa1 0xfbc3ec895303f2 0x17944f4838b0c0e) (w 0x292c033835306ca 0x1d343ca83790e9e 0x1f543e787670a26 0x7600e85f7034a)) (q (w 0x1852033c15d0de9 0x1dba0d2c46108ca 0x26520fcc7771262 0x2e21adc6030cea) (w 0x18b4224843d0a76 0x107620e8b7e8173 0x119621a84330581 0x6c11b82cf1219)))) (q (q (q (w 0xe3c059811f03d2 0x31fa0f4c15d0242 0xe341c5827904fa 0x9f64b2841284f3) (w 0xb3e1b283670029 0xe2a0f4c1e90715 0xc2c3bc4503903a 0xc2c433453b8f1e)) (q (w 0x16963ba87a3101e 0x1c022fbcc170f2d 0x9d412b462d93c6 0x1a863a9868e8cbf) (w 0x1c4412185090451 0x2f9c355422984ce 0x99e40587e50856 0x40436688db144d))) (q (q (w 0x27f41ba87a308b6 0x158c1c0823f093e 0x1b06133851b06f6 0x146c3608ae30fad) (w 0xdfc3ba830b1526 0x2fec13383750f46 0x2fea360c7e506f6 0x146c39b471186f6)) (q (w 0xdfc3ba830b1526 0x117c13383750f46 0x2fea133c7110d82 0x1b061bd87f70ea6) (w 0x24cc5b1823d0e91 0xdec24f8bfb047b 0x203c3608a3f0702 0x329c405426784ce))))) (q (q (q (q (w 0x1fdc4b346c184ce 0x2fec36087c70e23 0xcec43146c186f6 0x1c9e30685e1071a) (w 0x231c3e3806f1981 0x9d43f288db083e 0xdec54982671016 0x20040e183750f46)) (q (w 0x1dd41c081610d82 0x232c3eb426786fe 0x104c01b82288d83 0x24429985310822) (w 0x221201bc37d050e 0x30944b9849f097e 0x1b0201bc9b9006e 0x97c3a4422981e6))) (q (q (w 0x2704132882a84bf 0xfd428880371982 0xde5fd851b04ce 0x1b0643c833d1231) (w 0xd0c3a6ccad0719 0x1d3e04086c10676 0x1aac0398a970dd5 0x2a4c3a7875b050e)) (q (w 0x1f1c3c682670e1a 0x2fec3a48269006e 0x29845108c4a806f 0xdcc18e8bff047e) (w 0x22140fd80370f46 0x1baa01bcbfb0e92 0x15c03640e181c2 0x10c05680af00af)))) (q (q (q (w 0x1d6c070880a8ecf 0x1f941338bfb06e6 0x17a440540e1806e 0x1140c847b9806e) (w 0xea403680ab0152 0x1f2e13a874e8157 0x14545388a6513e1 0x1ee65fd87b907ea)) (q (w 0x2fec3dc8711093d 0x56c19d8c8e8e23 0x17a23dcc2750d82 0xde01b880b0e22) (w 0x4b2070c36f01c1 0xb843a445e98082 0x1c4620f8af685c3 0x4b23e6c7531789))) (q (q (w 0x222c21d80cf0192 0x13bc0238a3d0662 0x1f3e1848ae0808f 0x21da3e8c309195d) (w 0x23d23ecc30b12f6 0xba4463481d82e2 0xc2440e48b39122 0x4ac1f383a8903b)) (q (w 0x28409548db824e 0x10641f940a1825a 0x242e269829c91eb 0x23a2498c9650aed) (w 0x157c325495380e2 0xc24177464b8652 0x23e24cac0e312f7 0x1cb613980710e5a)))))) (q (q (q (q (q (w 0x278c233853d0ad5 0x267621a81a891f3 0x14e632b867d0a71 0x27ba4dcc18f015d) (w 0x12da4eec0f313ba 0x216420d84170c22 0x17de0b885f68c23 0x27a638582750df1)) (q (w 0x1f8a054c9d90151 0x2bb43e249fd9852 0x253c4688ba09443 0x28fe040870691a3) (w 0x1362524c0811129 0x39c22643db87b6 0x1c02525c46909b3 0x204e3f1881311d2))) (q (q (w 0x2fea41cc83910cd 0x2aac00e4a4d86f2 0x70c45380dd01e6 0x7d426f830b1192) (w 0x5845fd836f0a66 0x2a4c1668775149a 0x298e3f783a9101e 0x1aac158808b0341)) (q (w 0xfdc390872d06a2 0x103420981c3091e 0xf8418588c914c2 0x14cc0fa84df09da) (w 0x2fec5318a5706de 0xb343ba8a4d02c2 0x2dcc1d4880f1526 0x2fec65b87ef17d2)))) (q (q (q (w 0x7d2531c7ef1676 0xddc07087750f9e 0x204532ca9317f6 0x2934531826902c2) (w 0x298c1348a64952f 0x23241dc8c4a94cb 0xddc3ba88a30386 0xa4c20981f514c2)) (q (w 0x1c43558295051a 0x2a5c52b8a6500de 0x298c134816117f6 0x70c5ab4a65949a) (w 0xee41db88c917fa 0x5844078c4b0616 0x28f43474a97949a 0xddc3ba8a9715ab))) (q (q (w 0x1f9420981f514c2 0x1aac14a828d0526 0x1bc040807114ae 0x9a40b08bfb0fde) (w 0x29943668a4d14c6 0x2b563f78ad4952f 0x1b32570c4c91191 0xea2532ca6515aa)) (q (w 0x96c0e188c9140e 0x180c0798843003a 0x1264185838f11be 0x9a454981610fde) (w 0x1dd454b8a4d14c6 0x2fec65d8a65101e 0x2e6423387e494c7 0x2fec1bb8a6294cb))))) (q (q (q (q (w 0x1922531cbfb196e 0x6440574a978292 0x23a413a8cba95db 0x1b3463a801c9623) (w 0x2c5617280e301e6 0x132c271836f0b49 0x298c4058bfb0932 0x23241e082e51526)) (q (w 0x16dc0de81c30c06 0x2a4c405815d1622 0x1fbc5fd8a63162a 0x2c5623388448783) (w 0x1bc040885d14ad 0xf065fd88950782 0xec457e8a0d0b15 0x32dc1e089568763))) (q (q (w 0xf063f783a917f6 0x219a4abc147152d 0x22b43944a0d955a 0x3cc0e18b1105e2) (w 0x1d445fe87e51192 0x2a1c1d483fd12be 0x1fbc24c829f01aa 0x255c5498a631016)) (q (w 0xdec5d583c10c92 0x13fc1b0472997f6 0x81443c891902ae 0x170c1a8807f0bfa) (w 0x8b41b381a70b2a 0xd861818307066e 0x22cc2eb807b041d 0xd84113835106a6)))) (q (q (q (w 0x1ed439e83070606 0x255c54988070fea 0x202c13a825317f6 0x2c4166877514c6) (w 0x1f921b0c3c10c92 0x218c5d286170852 0x210c44d864f0b22 0x180c040807700f6)) (q (w 0x70c1b088670fd6 0x2a4c40387b50e7a 0x1dd4531880b04ea 0xf0432480b1059a) (w 0x295c11482ee8853 0x180c03780811136 0x202c1b088670fd6 0xb343ba8a9314c6))) (q (q (w 0x1ca421488c90b52 0x1fbc24c837b1756 0xd865fd82cd0eea 0x131c27183df13a5) (w 0xd9c10b83508853 0x4c2778688842f 0x1b143668481134a 0x70c405837b1756)) (q (w 0xd841d484291192 0x94c5fd87ef14c6 0xb343ba84990782 0x6d4160821689ff) (w 0x255c1b0801109fe 0xd861668bfb0782 0x9d459a84fb10c5 0x2a7c5328bfc89ff)))))))) (q (q (q (q (q (q (q (w 0x131c54988070fde 0x18fc12983c10932 0x23cc27f88c90c16 0x169430188430c12) (w 0xd8440783851526 0x298c40582cd0eea 0x22545fd8cbb100e 0x31bc402436197f6)) (q (w 0x1a9a1e0c3610af6 0xd842bd8421106e 0x2e241e087e109d6 0x17e21e0c3610af6) (w 0xa3435344ff9402 0x201421084e90a6a 0x13fc1d48583083e 0x2fec3f783670fc2))) (q (q (w 0x335227fc3610af6 0x25dc24a86c908be 0x8441d484e90fc2 0x13fc1e083650abe) (w 0xd842bd8bfb0fde 0x119c24a43c18c86 0x13fa2d2c7e109ff 0x190c2d245a98c86)) (q (w 0xd842bd83c11012 0x169604089928783 0xfc01c83bb0751 0x23244de87c28b87) (w 0x5740e1894f00de 0xdec5d5899501c6 0x29340b0889b0fde 0xc241c586030b6e)))) (q (q (q (w 0x5ec1a982cd0ee2 0x2fec373836303ea 0x2b822fec3610af6 0x15b40de81c309a2) (w 0x181c44d883510ee 0x263c1c5853d0c06 0x1b9c1a9849902da 0x15ec16687710616)) (q (w 0x2fec1b181f506c2 0x1ca61bd8baa8d13 0xde45fd81610d12 0x60c3f0468997f6) (w 0x15ec3448808900f 0x2b54364468986c2 0x1a241b0857b0bfa 0x201413a88bc8d13))) (q (q (w 0x60c52681610d12 0x1b9c1b181f506a6 0x1f841b0857b17f6 0xb4a344c3610af6) (w 0xe2c30185b71076 0xb4e185847508de 0xb4a403c8070dcd 0x1cd43f6872900e2)) (q (w 0x29340b086e70f62 0x201c16687710fc2 0xd4c1b0857b0d12 0xb4e5fd836303ea) (w 0x3743e189011485 0x56400b806f0102 0x4cc0a3814902b6 0x7d44038a4d02c2))))) (q (q (q (q (w 0xd9c5c4804306c6 0x17f43648bfb06ca 0x1852394c3610af6 0x295c04084171076) (w 0x1ec439a87ed128a 0x58416687710dce 0xd8c0fa8807149a 0x1fbc1b0857b17f6)) (q (w 0x1f0c45d899c8c2b 0x116c06e8105129e 0x2eac394861508a6 0x16dc16986a706f6) (w 0x11bc1c5801d0c06 0xd4c185846708ea 0x1f840b082cd0ee2 0x1a2422f8807149a))) (q (q (w 0xd9c5c485fd0d92 0x2fec1b181f506ca 0xea20fac3610af6 0x161c2bc42d38fde) (w 0x202419882d309de 0x1b24344845f03ea 0xd941b38b890bfa 0x7d61b0857b17f6)) (q (w 0x1f0a169c7fd02c1 0x52400b841f1752 0x1f842478bfb028e 0x21721b1c3610af6) (w 0xefc1f5446f8116 0x125400e845f08eb 0x5842d286430782 0x1fb4134852b050e)))) (q (q (q (w 0xd842bd87b10e6a 0x77c5fe452b807a 0x117c1f5845509a2 0x16dc4ad863b092a) (w 0x23240ad81610b76 0x1bc0448031005a 0x295c29580ab17c2 0xd8c4028a0108de)) (q (w 0xb343b881f5007a 0x52400b8133070a 0x2eac373816d028e 0x1fbc1d48bfb028a) (w 0xd842bd87e1091a 0xeec20643638b06 0xd8c35384210f86 0x2fec0a38149002e))) (q (q (w 0x1f8424787ef0752 0x240a1b1c3610af6 0x3cc364801d077e 0x14ae3b880dd01c6) (w 0x1041d8856f0259 0x117c2c5845513ae 0x2024185856888ab 0x295c20f880509d2)) (q (w 0xb41f5841309a2 0x154c3b884550052 0x7d41b1858b05c6 0x125422f85bb106a) (w 0x14ac0ac85b70c76 0x52400b83a9091a 0x4cc3f782cd028e 0x5145d586e702da)))))) (q (q (q (q (q (w 0xd842bd87e117f6 0x2ff41e08a5685c7 0x170417183bf0776 0xea4246852b02b2) (w 0x2eac373801702da 0x4cc0a381450292 0xd842bd8bfb0fde 0xeec623416d859a)) (q (w 0xb8e006800b077e 0x1ff21b1c3a908b6 0x21a41bc816106f6 0x281c1b18a391082) (w 0x2fec24c841f100a 0xea41c282cd0ee2 0x1b9c3f081830fde 0x311c52b83610af6))) (q (q (w 0xd8e005816d001a 0x1264503837905a5 0x15ec166877117f6 0x214418485f906c2) (w 0x311c1bd8363020a 0xb343b88bfb14ae 0x60c3f783a902da 0xd842bd86e70fc2)) (q (w 0x104a169c00d0016 0x1b22171c3a905c6 0x1cb43e78301126a 0x64c46481c304e6) (w 0x22c55881610d4e 0x1bc0138099005a 0x1fbc1bd8bab05c6 0xe14166877117f6)))) (q (q (q (w 0x1b9c3f0818302da 0x9e16983610af6 0x1b241a888e511b5 0x2ee43e782050602) (w 0x64c079827302ae 0x22c0b08bab0d4e 0x1bc04c802d012e 0xe140fa8bfb0fde)) (q (w 0x15ec37387e10306 0x9c5fe885d06c2 0x5b4166877105a6 0xd842bd87ef0752) (w 0x13bc49883ea804f 0x69c022822d1712 0x23a4038807f0d4e 0x232407982750386))) (q (q (w 0x1d445d588050422 0x20241bd8a3d0d1e 0xc1c181830b0d92 0x1fb424c83010612) (w 0xb343b887b10e6a 0x60c3f783a903ea 0x2c45fe86e70fc2 0x9c5fd88e7002e)) (q (w 0x2c60b083610af6 0x232447c84291011 0x181c0e1889b106a 0x12641c78b570c06) (w 0x1fbc1d482cd0ee2 0x15ec37387e10306 0xb4e0b0802706c2 0x9d40558b6f1009))))) (q (q (q (q (w 0x2ee435382d304d2 0x1dc43f78bab01e6 0x239c5fe8385059a 0x5841b0857b17f6) (w 0x2fec1bd83790162 0x2ac46683a88157 0x81421f40ab8fde 0x33408483511756)) (q (w 0x2c606e81f517f6 0x70c0588a67002d 0xde40b08aa11192 0xb343b88bfb0932) (w 0x1b9c3f0818302da 0xedc055806f004e 0xd842bd87ef0752 0x299c20580168163))) (q (q (w 0xedc055802702da 0xd842bd87ef0752 0x9d458f40b18162 0x1a3c3a888051192) (w 0x125422f84671012 0x3cc4f785b70c76 0x29340b0837b1756 0x2ac03780b117fa)) (q (w 0xb343b88bfb0932 0x1f840c187ef0752 0x2ae1b0857b0dce 0x201462684c3044d) (w 0xff406a841f06a2 0xde452b87e10022 0x15ec0fa816d0156 0x2022058cbfb06c2)))) (q (q (q (w 0x160c1c785710616 0x14cc296884104d2 0x210c55586c90c06 0x10fc12e80dd01c6) (w 0x201450388c90386 0x8945d5841f0102 0xd4410b837b040a 0x1fbc1d487710932)) (q (w 0x295c37387e10306 0x5b4055837902c2 0x5c5fd81f5059a 0xd842bd80270162) (w 0x1efc3ec880882db 0x1b9c3f0818304d2 0x6d45408a8d05aa 0x126451888c90386))) (q (q (w 0x6c40ec87ef0752 0x207436480b10582 0x2040b6829f0ee2 0x58452b837b1756) (w 0xb3401380ab06f2 0xd842bd8bfb03ea 0x1f641ea898c842f 0x85c02688090616)) (q (w 0x2eac46480810386 0x1fb424c837b1462 0xea43b887b10e6a 0x1b9c3f081830fde) (w 0x5c024816114ae 0x2a0454682c3053e 0xb040d881d9036a 0x2ac1bc80b102da))))))) (q (q (q (q (q (q (w 0x15ec0fa82cd004e 0x1e7a013cbfb06c2 0x15ec5fd802706de 0x12bc624402786c2) (w 0x1de42bf879e809b 0x119c6308c708157 0x1272058c5630146 0x5b65478433098a)) (q (w 0x53438b877b027d 0xcf402781f58036 0x5740598121023e 0x18342e085b10716) (w 0x5c44c0844b0c6e 0x1c5c09f421781ca 0xcf4027801b029a 0x5740598121023e))) (q (q (w 0x19f42e085b102b2 0x1564603856b131e 0x10b41cf854f0aa6 0x5c401380e5042e) (w 0x6e1bb837f1812 0x47c024833d03e9 0x30e40ac815d0242 0x16c4059848901ba)) (q (w 0x15ac4c7867d0b82 0x153c2a98559180e 0x6c0518a8f0866 0x302401380ab02e2) (w 0xc041bb8c5b06fe 0x4fe54f849c8243 0x7d654788110956 0x1d6424e4217804e)))) (q (q (q (w 0x7bc46188cf1776 0xdc4090845f042e 0x26aa090c377004e 0x9c2e68b9711de) (w 0xc5400d42258242 0x316c14c81ef0037 0x8941b880ab180e 0x219c61542cd86ee)) (q (w 0x19f4306837d02c2 0x153c22f85530ad6 0xc541668433042e 0x301c1b880ab02e2) (w 0xdfc6048027044a 0xea2112c37718b6 0x10cc255849d144a 0x9c00d80a3151e))) (q (q (w 0xddc62d8385044a 0x117c10b81ee8037 0xdc405540a386ee 0xddc60380a30036) (w 0x2e5c60688c28037 0x9c09082250036 0x17344778a3c8037 0x28e00d80270646)) (q (w 0x30c2090c4ab0751 0x122c2e0840d18f2 0x3024216844b0c6e 0xb3661988d2844b) (w 0xb346018c79129d 0x154c2b3867d0b82 0xdfc60482250a9e 0x9c1bb80a3180e))))) (q (q (q (q (w 0x58424e84bf09a2 0x3ec32e81a30162 0xdc406e8103020e 0x6c26082ff06fa) (w 0x12741bb80a3180e 0x96c13a820c81f7 0x15fc3c0420d84ba 0x8960558a8302f2)) (q (w 0xb361068a3b0bbd 0xb4e34c857f0d4d 0x1bc04089bd1805 0x231a171c49d0956) (w 0x12521b0c87b0cc2 0x9a44c983638c86 0x1c5c3bd878317c2 0x5b405882cd06c2))) (q (q (w 0x2ac60381bd05fa 0x28c1b882250242 0xdf40b082e318e6 0xdfc6048027093a) (w 0x2c4455416d86ee 0x41c1d5815d0532 0x5b417f84cd01ba 0xdfc604822505c6)) (q (w 0x6c1b880fb180e 0xdf40b080a306ee 0x251c1d440fb893a 0x2c20b6c4ab0a42) (w 0x3ec18d845f042e 0xddc00d80a3180e 0xb4439c84e4842f 0xe3c1c5856d10ce)))) (q (q (q (w 0xdf4306883502c2 0x12a424a86430c7a 0x5b410b822d0966 0x31cc09083d3093a) (w 0xc5c5fc8c09044a 0x6c18d80ab063e 0x28c60380fb0602 0x894581837706fe)) (q (w 0x301c180831b18e6 0x85c1bf8c090146 0x3ee1bb80fb0036 0x1124090c62f1835) (w 0x30b41d68c730162 0xa642a8842d180e 0xdc401380fb151e 0x159a0b6c3770146))) (q (q (w 0x83210bc675148e 0xbfc2f081bd128e 0x2c0c24a83010c86 0x31cc05883a90b06) (w 0x15342588553180e 0x2ac01380fb151e 0x302404080a306e2 0xdf40b0837706fe)) (q (w 0x83606e816d82da 0x1032166c5211855 0x36c58183010d66 0x31cc05883a90916) (w 0x6c06e820d1806 0x2a3c5a9820b180e 0x1534258855306ee 0xdc401380fb0aa2)))))) (q (q (q (q (q (w 0x21740ce420d8146 0xfdc037830105fe 0x2c840ae856b0752 0x18bc09985c10cea) (w 0x2c422589810c6e 0x30240b68c0318e6 0x154c1058c0706fe 0x1544216854d0962)) (q (w 0x9c07d8a8f0532 0x834051837106ee 0x268c4c3815c82db 0x18c22586370b82) (w 0xa646038c730162 0x74a17ec10306e2 0x85c4a783cb07c2 0x112c31b862f0b82))) (q (q (w 0x300c63980b100c6 0xdc414c8c0705fa 0x3024106816d0206 0x2a3c051801b06fe) (w 0x1534258855306ee 0x9c07d8551085a 0x6c1b882248037 0x6e1bb837f1812)) (q (w 0x1b9a051c42d0c55 0x302207dc6d90afe 0x60c055816f06ea 0xa3c195839882db) (w 0x31cc0b680fa83a7 0xdec1b78c78841b 0x15642a54217841a 0x47608e85f6844b)))) (q (q (q (w 0x31720e9c18f03a5 0x44664416982d2 0xbf60b887ce851f 0x13d217fc1750e59) (w 0x129427243179736 0x11e0d980468637 0x61a1b0c1b90c95 0x11e465f4187870a)) (q (w 0x18e2b18062877f 0x1efa1e0c3a718e9 0x6cc1f743cb8652 0x1c4139874c87ab) (w 0x15ac00f8a1087df 0x102e0278ba513c6 0x10a64488b0b02ad 0xb2422180b50aad))) (q (q (w 0xc3c2fd811f05da 0x17d42d8846d01ce 0x110e31786750c6e 0x1e943cb84671641) (w 0x12fe24a8c7288ab 0x36c09684c188be 0x182c31f80ff001a 0x130e13481f7071e)) (q (w 0xe404b84211805 0x120c3b383df05a6 0x7c40d780ff18e6 0x46607f81290232) (w 0xd54305863f097d 0x2c4169838102c2 0x130c06d8119031a 0xc2c0068385042e))))) (q (q (q (q (w 0x46600d8c0f180e 0xb4c035842b0599 0x94c005818d18e6 0x1ae07f800d1652) (w 0x182c096863f0981 0xb361a9838b01b6 0x117c14d8c510ad5 0x36c093812d031a)) (q (w 0x9a41c78607106a 0xb341c0816100d6 0x85c08c833517f2 0x3fc0068385088a) (w 0xdec6078c070616 0x10ac615406b8036 0x2fe40db83a88233 0xdec0358041007e))) (q (q (w 0x1c5c1d6831a80d7 0x1a0c224856d06be 0x18bc41a838b071e 0x190c31d863d0c1a) (w 0x287460180fb097e 0x49e1e982c30a4a 0x31cc44b88671951 0x10b462581271856)) (q (w 0x2c4035855d0a9e 0x85c0138c070616 0xdec00d8c0f088a 0x260c601406b870a) (w 0x49e006800b083e 0x15641d4848113b5 0xb340938c2a859b 0x9c42b88c3093a)))) (q (q (q (w 0x1ae1bd806b18e6 0x49e317863b097d 0x303c62d84691322 0x15642a78c73085a) (w 0xdec0358217004e 0xc2458142cd8036 0xe2c19c82ec86ab 0x18dc221860d0bea)) (q (w 0x154c2a7842d0896 0x301c0f78c7306aa 0x316c0738309059a 0x85c013853700d6) (w 0x6c1bd8c0f088a 0xb3623389d080d7 0x1c641aaca090b29 0xd5400b44bf8e2e))) (q (q (w 0xd5625f857f0e6a 0x3ea25fc26f1951 0x15fc3c144c186ba 0x15fc3bd44c38fda) (w 0x225a272c7b1098b 0x12fc1aa44f588ce 0x13d41c5838f046e 0x288a1aac4e50986)) (q (w 0x3b407a83550982 0x9c2168439059a 0x2c0a1aac4670616 0xd542a784bf8aa6) (w 0x1ac10b802708ce 0xdec6078c070616 0xd561bd8c730036 0x316c073848b1641))))))))) (q (q (q (q (q (q (q (q (w 0x233c22f8a3d18e6 0x68c0a183a909c6 0x215c2a7849d0872 0x1ac1aa88c30ab2) (w 0x6c6078217004e 0xc3c25f406b86f6 0x85c0138c070a9e 0x10b4234801b181e)) (q (w 0xcbc42b815086ab 0xdd405544c1804e 0xb4a035c37b00d6 0x14ae14881198232) (w 0x110c1a085f513c5 0xd54564897d0c6e 0x303c10b80270a6e 0x158c0358c090036))) (q (q (w 0x9c352854e8aaf 0x119c25f8467042e 0x1ac60480f3042e 0xc04639801b181e) (w 0x12342458c12897f 0x1564197854f18b6 0x3cc01384bf180e 0x303c0358c0918e6)) (q (w 0x1bc225fc2170036 0x130601385590982 0x27bc1b982e302c1 0x10b456486370b82) (w 0x119c013854f0a9a 0x302425f84c1180e 0x85c00d8c0f00d6 0x14aa2b7cc73088a)))) (q (q (q (w 0xa2c08c452b83a6 0xe642958bf90512 0x466013855d0b0e 0x46462d830f0aad) (w 0x130460384670ade 0x6c6078c73097e 0x2c0a08cc36f088a 0xdbc25f452b88ce)) (q (w 0x12d403881c6897f 0x1744178856705a6 0x166405d8553031e 0xc14186854f18b6) (w 0x1c5c21683550042 0x113409b81350816 0x27344f789971592 0x17042fa862f106a))) (q (q (w 0x1254321863b0c7a 0x12fc2608c0708ce 0x9c29b8c7301f6 0x139408c8445042e) (w 0x303c0358c0901e6 0x31ca08cc01b06de 0x3cc10b842d059a 0x6c607806b1812)) (q (w 0x111408c80b0838f 0x654163890c8163 0x78c05e804f0042 0xbb4564844d046e) (w 0xe3c4e689ef05de 0x18342e085f50c5e 0x263c2b5867d0cea 0x71c2a785530162))))) (q (q (q (q (w 0x130c10b80270616 0x3cc08c80ab09ca 0x6c607806b1812 0x3cc093844a8163) (w 0x49c22f8396824f 0x215c2a7849d085a 0x2c460388c30ab2 0x6c0138c0f1812)) (q (w 0x2dd2058c06b042e 0xd42093c36706ca 0x49c592848d0a46 0x233c4bc849d09ba) (w 0x2c401388c30ab2 0x2041348428838f 0x1c8420887c917c2 0xde4440852302c2))) (q (q (w 0x123424583a906a2 0xb363fd82170b16 0x9d4214884b0f91 0x251c6344355883e) (w 0x1f9c1bc816106aa 0x1624246848b0752 0x9c2a6849d059a 0x1fec0588445042e)) (q (w 0x1c3c07981190f4a 0x117c0e3877700d6 0x17c1a842cd8036 0x5241fb84110b0e) (w 0x19e424589c086ab 0x71c166843906aa 0xd5601380b108be 0x229c19a80f71239)))) (q (q (q (w 0x6f40e8894b0056 0x200c26784c70016 0x2044ee83ab075a 0x1ddc07987a5085a) (w 0xd543e4402b82c2 0x15742a283790056 0x71c3878439059a 0x85c00d802708be)) (q (w 0xae058811900d6 0xea41fb83bb0cf1 0x253c3e484110826 0x27bc03788950ff6) (w 0x2b2421c86370b82 0x9c387877701e6 0x2c403582170036 0x762015c02b085a))) (q (q (w 0x89c1ea84cd0016 0xde4440852307be 0x2c9424683510752 0x71c3ac85590036) (w 0x2c44618857093a 0x259426640f7804e 0x2e5c07b812703e2 0x71c42b849d0eb2)) (q (w 0x2c4013802b1186 0x1f24037827c8057 0x190c13a841f1326 0x20341bc849502c2) (w 0x85c2c189470fce 0x1fe43a087b70ff6 0x9c2a8849d111a 0x80a07bc3a908be)))))) (q (q (q (q (q (w 0x1fec1d441c7807e 0x89e013802b111a 0x9c015888d1829 0xb342c18946859b) (w 0xac2a8849d0a9e 0x10a2166c227004e 0x104c406806f04ea 0x584206848f128e)) (q (w 0x1f241dc858306f2 0x154424e8227059a 0x4643d280b1042e 0x1c3c00d877701e6) (w 0xac446854f00d6 0x14ac380402b804e 0xb3649c86f4844f 0xe2c1ee82c70635))) (q (q (w 0x20d430185690ad6 0x16dc0ca826b04ea 0x229c46f8ae70b76 0xcd60798081129e) (w 0xc441aac26b0635 0x1c4c3b085a5083e 0x27bc41085670ec6 0x190c31e85c1106a)) (q (w 0xb3423384ff0102 0x1e5a1cbc5630b7e 0x89c2958769066a 0xf4c1bc8161072e) (w 0x154424e84b30752 0x9c2a785530962 0x46403582170036 0x1da21cbc02b0162)))) (q (q (q (w 0x169219ac52b066a 0x13fc3b986430cc2 0x1d8c3898769083e 0xf5625983350952) (w 0x171418d866d052d 0x6fc1358275106a 0x237c2dd81990592 0x3cc4f78ae7114e)) (q (w 0xf4c19a84a907aa 0x1152164c0810966 0x158c164876101e6 0xd741af831a8593) (w 0x20d41c5838f0ada 0x107c321863d0c1a 0x1c04368846709fe 0xf4c16486f90dde))) (q (q (w 0xb2629b88950966 0x277219ac0f31931 0x2043b487df075a 0x5842a982270a56) (w 0xb2424e83790a9a 0x1ac10b801b004e 0x10b401580b10232 0x89e1cb848b091a)) (q (w 0xb261c385a51129 0x9a420f8be10ee5 0xeb43b782c9071a 0x1c4c3b587610892) (w 0x3cc306862f0ec6 0x13fc59086430c76 0x89c2df82cd08ce 0x46403582170036))))) (q (q (q (q (w 0x10b401585630162 0x89e1cb848b091a 0x9c11388570751 0xb2620589ee844f) (w 0xe5e47584e70999 0x11321eac94f1129 0x170431789ef10de 0x13fc23386430c76)) (q (w 0x3cc01582170f2e 0x89c3c9801b0ec2 0x12d41d9440b8232 0x10a405f844e8853) (w 0x10a64e08714817f 0x14bc0de865f0ee5 0x8146268161099a 0xd441bc83b909a2))) (q (q (w 0x161c2c1849d0ace 0x123c2a785510aa6 0x2c4013848b07ee 0x17843b683a90816) (w 0x13fc31e88350c86 0x158c45a82170ed2 0x6c1138765088a 0xd745a644558056)) (q (w 0x4dc213858d04f2 0x56c34b80f101d6 0x1d1c0378a7902ba 0x1dac38987630822) (w 0x190c30685c108aa 0x1d943b486d709fe 0x2c410b801b004e 0x9e620582270056)))) (q (q (q (w 0x1eac2e085f50591 0x2b244c08b210c6e 0x153c216848d0916 0x9c29b856b0aa6) (w 0x3cc0588337042e 0xac20582790616 0x13c0108b8a8593 0x27344f18441089a)) (q (w 0x17d4317838b13de 0x19f433a860d0b82 0x85c01385370592 0x3cc0588337088a) (w 0xac20582790616 0x13c00f80ba8593 0x27345d289e306ba 0x17042fa838b13de))) (q (q (w 0x249424e401f8c1a 0x1bc208848b0aa2 0x9e410b802713de 0xb2423387dd0752) (w 0xc05f44278056 0x19c42f18297055a 0x69c2ce85950c32 0xe3c0f182c706be)) (q (w 0x180c5d289e30716 0x3cc2dd85b70b3e 0x18dc33e84270616 0x1eac39586e1003e) (w 0xb24233846b0fb6 0xcdc10b80270a6e 0x9e418582270162 0x190a001c02b0816))))))) (q (q (q (q (q (q (w 0x1eec36e84ff003e 0x9e418580030f4e 0x85c01385370816 0x89c01580b1066e) (w 0xac10b85a88007 0x12d42508876803f 0xf5c2258a6b01da 0x153c30d80b9085a)) (q (w 0x15ac0f585530b3a 0x18f431788350ada 0x9c1ae84ff0c76 0x1bbc37a80b1066e) (w 0x17d423382270e06 0x18341c5838f046e 0xc16686f9003e 0x6c03581190056))) (q (q (w 0xc3688701042e 0x10cc2a7400380d6 0x19d42b5801f8aa6 0x9c00d8003003a) (w 0x9c24e8a8e8057 0x1ae00d8003003a 0x37403584331565 0x85c01585b702b2)) (q (w 0x6c001801d10ae 0x3745c8402b804e 0x263a058c15900d7 0x7410b8359003e) (w 0x7e013801b0006 0x6c00181f50039 0xac22f80b9804e 0x21a442080b88057)))) (q (q (q (w 0x6c001801d10ae 0x2fe1c28563004e 0x2d408f88410d61 0xbbc17681e30b2e) (w 0x1bbc2fa85b108be 0xdec37a806b0e06 0x2d42cb406b8a6e 0xbb462d81e3023e)) (q (w 0x2e4406e810105de 0x303c2618c090e2e 0x16c42fa838f00d6 0x19f41ae835f0c1a) (w 0x154c00f856b131e 0x10cc05c854f08be 0x7442b82170a6e 0xac013801b0006))) (q (q (w 0xdec07d401f817e 0x170405886d08057 0x117c2a9856b0cfa 0x85c21980b90a9e) (w 0x6c001801d10ae 0x7c01580bf004e 0x21044348b02803f 0x215c10b836f0f2e)) (q (w 0x2e422f801f0ac6 0x74219854f0aa6 0xae013801b0006 0x20d42fd884118b5) (w 0x3024171815b0b76 0xdcc0b0845f06ea 0x154c0158c0f0156 0x10cc54780b90a9e))))) (q (q (q (q (w 0x7442b8217003e 0x7e013801b0006 0x215c1bd80f70e1d 0xdbc3d2854f0172) (w 0x74219888d180e 0xae013801b0006 0x2abc465401f803e 0x23ac266406b9542)) (q (w 0x1e5c0a6838a8163 0x18342d8836f023e 0x19f463986e10d86 0xac10b856b1606) (w 0x21045c880dd08be 0x154c05c801f10ae 0xc00e84330a9e 0x316a00fc0270036))) (q (q (w 0x21a41b78c0f061e 0xac4468841003e 0x7442b84330172 0x6e013801b0006) (w 0x7e0be86930d85 0xae21b82bd0aa1 0x1c3a05ac2c50175 0x14ec3af40b9859a)) (q (w 0x1e84185880c817f 0x46620f80f78ee6 0x1c043dd855b0fc5 0x5361028878823f) (w 0x31da0f1cbb50e01 0x1f1435f87c9183e 0x2043e241eb8f82 0xa4c59f41f58e16)))) (q (q (q (w 0xaf42a742179702 0xeb422442278872 0x9e621d8492846f 0x136286804d0a29) (w 0xa5e0a181410cd1 0x1c1a163cc1d0f89 0xdb2164c76f01e6 0x2d543af42e3865a)) (q (w 0x6cc0db8a3487af 0x1f3457b440b8372 0xdc2be840b004e 0x10ee66183a8884f) (w 0x102c0138427160a 0xf844b985ec884f 0xb6c1d48b4715ee 0x102c01388e10ae2))) (q (q (w 0x2c1216dc55f084e 0x11561f0841f12e6 0x2bdc22a840b0751 0x319a22acc67004e) (w 0xbda250cb050e22 0xee42bb84cd005e 0xfd42088c25093e 0x109c10d82150942)) (q (w 0xb6c51a83a908aa 0x128210ac40b004e 0x147c10a851107ea 0x85601382db146a) (w 0x9c28883f50b55 0xedc620421b95ee 0x18fc1f58b05092a 0x6241c7860b083e)))))) (q (q (q (q (q (w 0x2b216dcc5915ee 0xe0413282f78322 0x15f416d827502c2 0x2bdc2158c55006e) (w 0x15c42c1821b022a 0xc0422a8c67084e 0x7f40fb832d0662 0x15dc20582150752)) (q (w 0x102c350842708aa 0x30bc1c74115804e 0x6244bb86430c1a 0x2ac6398c5b0532) (w 0xc043a9848108f6 0x4545cb831d119e 0x294210ac4e9074e 0xea210dc3a90956))) (q (q (w 0x85610a831d1132 0x22e4552832f06d9 0x86c0dc81b716a2 0x4542ac85630752) (w 0x223416a8b748437 0x9d40b04265844a 0x335c02585290702 0x1994224844f13fa)) (q (w 0x12dc32a864f0c6a 0xd2c24b8adb075a 0x2f7418c83290496 0x19744b9842d184e) (w 0x2e7427183e104ca 0x233c2e6897909a2 0xa661d381150ab2 0x1d9435f80e71641)))) (q (q (q (w 0x125216dc5a10f76 0x5ec51b4319965a 0xc6437087970d86 0x18dc317860d0c76) (w 0x1dbc07386c6863b 0xb6c18e82370896 0x10b424582db891a 0x6c41938a4104ca)) (q (w 0x9961808215022a 0x223424980d110fd 0xc7421682da863b 0xc84196834b0a0a) (w 0x1bc41808265184e 0x11ec1f28cc30cba 0xa6422f8b450902 0x4542ac82150a3e))) (q (q (w 0x99628b821b074e 0x18bc4c882f3181d 0xa6600d89770c76 0xbd414c8b910cb9) (w 0x5b410d801b074e 0x2c941328c7301f6 0x2e743784299822a 0x303a16dc559172e)) (q (w 0x17d417984cd0806 0x25dc467864307be 0x257c24e865d09c6 0xbd414c842d044a) (w 0xe9c62d82db0602 0x5b400d829f0436 0x2c941328c7301f6 0x1274112416d822a))))) (q (q (q (q (w 0x233c15f84e30872 0x5b424081510646 0x854132801b0422 0x454592821b074e) (w 0x4541718c2682db 0x1c02132c589085e 0x1e04370816906fe 0x182c2db863f092a)) (q (w 0x11ec32e845f0c06 0x2ac6618a5e82d3 0x5a41c58a370f42 0x331c03241698602) (w 0x288c361406582ce 0xccc03281690d76 0xf9c13281af06d6 0xe9c10a845f0902))) (q (q (w 0x10bc18083530436 0x92a0b4c16d0b12 0x316c132c973083e 0x129a14cc6cb0d86) (w 0x9d425b85290832 0xdf41258161075a 0x1f8c3ef857f12e6 0x18fc4bb878118e6)) (q (w 0x1824305864f11e6 0x134429b838b0c06 0x2aa16dc115119e 0x9963d0879704ca) (w 0xccc032829905b6 0x138c1808353042a 0xdac11683e907c2 0x10bc2ac8979184e)))) (q (q (q (w 0x19740b683a70b12 0x5a4467821b173a 0xb1c3084065822a 0x107c3f887b30ffe) (w 0xa6627c89730496 0x45400d849d0181 0x125423082988183 0xa644f987de8533)) (q (w 0x1824305864f0c7e 0x14dc132838b0c06 0x125c32e88cf09a2 0x25cc12581150696) (w 0x1e5c0bf86a284cb 0x331c0bfc1810dc2 0xc8c060826502ce 0xd4c10a8b9d00ca))) (q (q (w 0xfa41f084e30602 0x25e4613836b119e 0x1624217855902d2 0x5b408a821b074e) (w 0x306079865c80cb 0x1945cb83e50b99 0x2352032c1150436 0x344446411582e6)) (q (w 0x2c9c16440d381a6 0x2e0c22584491592 0xf6411c41698892 0x6062768b4882db) (w 0x117c2338b7b0cb9 0x2ba404581dc842b 0x1c3c0318853083e 0x30243aa805900ca)))))))) (q (q (q (q (w 0x1bda02cc7010e16 0x9040fc41dd8afa 0x1dc4496880883f3 0xb74094421b8f3e) (w 0x15c0564239825e 0x2b62ac897880af 0x1e4a120c29f0035 0xd6a132c6dd06b2)) (q (w 0x2b4613429988da 0x104c030839485b7 0x125216ec83d10b6 0x18ec1c6838b02da) (w 0x16e42db85b50c06 0x60c3f3416d86b2 0xbd60068b1685c7 0xc7601382b30035))) (q (q (w 0x247a190c49b11b1 0x28940ec4323877a 0x23ac130843312ba 0xef426f88f1099a) (w 0x1aea130c8b90752 0xc9e35786c30306 0x1de20bdc17b0dc1 0x38c2fa8b8506f2)) (q (w 0x1d843d2847906c6 0xca635d811d10d2 0xcb608e84790929 0x244c2aa807f0cdd) (w 0x20d443e80b305da 0x18f42e085b10bea 0xca40b0832d0c86 0x1c6c3c8811d01c6)))) (q (w 0x1d843d286bb08f2 0x210461a411d90d2 0x3f408286688653 0x10e40a0894c865b) (w 0x198c7931182 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15704932439),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1080962878159519856),(11,1053922586415644778),(13,1917106),(14,14362787926),(15,86871619411999),(17,8377647825138995449960361045000223),(18,1103515515141021862),(19,1982698),(21,1094498968694907027),(27,16241868914),(35,9187568535829147361433),(37,963870386419859479),(38,1058470170803470504),(40,747805852612901954708832616486),(43,6494028621052332056712),(44,1080966177432518686),(49,1035928528602734689),(50,2039994),(51,86444911428887246354432014),(53,8523413693780991590574),(63,122406174417886809864421391),(77,113813010899103),(80,65288783350142316842197135),(81,15237960912789815353375),(83,720655664502882440),(84,596756014348905416957197648008),(85,128655746875456),(86,136905506881705),(88,1085495069048881321),(89,708186330525489717430808944659),(90,282270278373169389826809610246),(92,9150449851754554531870),(93,282270278373146871828672757766),(95,9150449853955188408377),(96,963872578529910807),(97,7969822201140747640968),(105,136905506381971),(107,9150666050926625734753),(111,113647623771502378138214455),(112,16241926258),(123,9150666030035837517881),(125,15704997916),(138,255044967790932804961032200217),(139,963870386419859607),(140,74962256118053579940028473),(142,614076294640189571752417296415),(143,4868288383928698420825368641749024),(144,188572754444320),(146,129207784300683),(147,124807254859944),(159,1053967672365736135),(166,51683349887643250088689678),(167,1117025762857664601),(168,1121529913180356761),(171,14508844018487257410486286),(176,1425454),(180,846820507706706249576388157522),(181,10604380193),(182,47688082829924539403196348378600677402),(189,52780920479769),(190,86871619936289),(191,12886081569),(192,8892235969319029424158),(194,1581102),(195,4178456185445957092522482012119072),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,123314123386405015691821122),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,194621209395299),(226,2089335797133173826439968242941962),(227,70124486732194071539032199),(228,10847144912192706764806),(233,869298093518168209),(234,1040455772629491847),(235,8523328107792261324935),(236,819750800968704134),(237,1035927981531660455),(238,102265185525790),(239,108202698242195238399959087),(241,927828391099752463),(244,239478555724302879372056982676053456799775627191435274),(245,41210936217151951820151936521968410656),(247,9150639020532969963609),(250,8855364983772758269967),(252,7626800098753644282063944331755574),(261,133605830877331),(262,15704997921),(263,2170465435547780508135207559380998),(264,1121528264315601077),(265,10994736881380184383498),(266,8965955363578688839769),(267,72846303788738666543308830),(269,792356587177400500631468638240),(273,837765199746654346),(274,136905506963666),(275,134156727574675),(276,599232802117798418224710410263),(277,15704998003),(281,950361788171845811),(283,12618036865563303231567),(284,7969808679346279465096),(286,1085496717980680366),(287,74962330125735402235445422),(288,1916979),(292,136905372786861),(293,1121515068297052238),(294,129206173802666),(295,1044962121035997319),(296,8707655931444491026493),(303,132506923163819),(304,8966203114341195767996),(306,927847081589579835),(307,16241647730),(315,73450914551752541345202310),(316,1089988771125084306),(317,123616834470152191827386402),(318,125358889885838),(320,9150512907648506642489),(322,132506923311279),(327,1053955575052951699),(331,864778550032515136),(332,124528251295933721028591641),(333,1080969475564880016),(334,31435871654542306642878486),(336,132506990272657),(339,1116992767508553756),(341,11289920813158069854226),(342,11289920815357093109778),(351,837769598330101906),(352,1089971177462849682),(355,8855473096552094556231),(356,8486322015906839584791),(358,7084369466306188484638),(359,1080967826968477808),(361,128655343878160),(365,9187573048775630291116),(366,1040450275608486086),(367,75264192533143952200892568),(368,16175161513),(369,1116958682647896093),(371,129206173704365),(378,8966153565948462940307),(379,58034933307068459888263304),(382,2398324453952106733582),(383,2398328957002448101393),(395,1117025214578606280),(396,106394327428017445808046159),(397,277330306866150144393750085666),(398,15705006261),(400,1094503917570711699),(401,8892371093803612315830),(403,105563317084184),(404,8523422700980246093974),(406,7932964726946336424000),(408,73450914376081915079409728),(410,103366957998188231465033759),(421,1121529913650462902),(426,2271889873847502041422045460684834),(429,124528251295934270784405529),(432,136904768397465),(459,1085494517279801513),(466,2434166482744992868098160277864488),(471,1292558934397468686),(472,614091408205471385089817624712),(473,12027736546106405347334),(474,1089987120515678387),(479,36574175444388092030746649),(480,118210990121095),(482,118211392708743),(485,75264524628577725655163033),(486,8486470663288824971407),(487,1035947225669755014),(488,1094500068206502035),(490,10552379826725038841878),(491,133053390700598),(493,36271648864092855810228258),(503,19647258389713345988214801),(505,1486246156249423882),(508,16175161393),(510,1053957775351300234),(511,181426532737034),(515,9150666051479267893455),(517,16242221242),(522,1040449725315760270),(526,15053052125886106165314),(529,113262180851790),(532,7637861873705840361526),(536,1522279351851835410),(541,129207918862543),(543,14206428078128464511811598),(544,188030850195478),(545,849263441162063704976221536281),(562,968389930576674995),(567,113812943544455),(569,136349643120727),(570,8560262145931733958791),(580,1117010919181975702),(588,16242262243),(590,15705358563),(591,16242229475),(593,3579060201952221806617),(605,31435871654537908059422734),(609,15704997989),(610,12483125315),(611,8523413684433464967302),(618,136353804386393),(619,13282160193960348811304),(620,12617969311017995788313),(621,98967590600800),(626,15704997955),(632,1117024664621465768),(633,9187573055373639557289),(634,1445722007349682208),(635,1117024664621220008),(639,1585333595798167584),(641,19647258430245742634549270),(649,14362001441),(652,269902968788123804504984715298),(654,132506923385005),(659,86744892178370621763682336),(661,4464634536726639345696),(668,130568453148416927244681254),(671,7626953570371634206016490371997718),(685,279798327561762288056119066655),(688,74962330121231250302075052),(697,105563720261665),(704,282282369181013649247013716026),(710,14351864145614343323654),(711,13892698251),(712,14499438098204019736582),(713,26296202859679909463449626),(714,14315123789751604543522),(716,14942159955973048975366),(717,15089733908562725388294),(719,3449143),(720,113262583201825),(721,3514655),(722,71946493708433412669367604883407241247),(723,14499591230488700059682),(724,1945621565987807264),(726,3449113),(727,3514649),(728,3547417),(729,247606446115881701997610811420),(731,3383583),(735,1116998272918749241),(736,3547423),(737,564563226061045640988470657159),(739,217710953578554),(740,219909976834106),(741,224308023345210),(742,136905506881720),(743,3186983),(745,3186987),(746,126459072602254),(747,19647258394225192691089440),(748,1094503917570941109),(750,3481903),(752,3547439),(753,3186995),(754,963869287847886934),(756,65289410679054060817121415),(757,1589801458478759958),(759,16624574905800796888285198),(760,7416383835288028430476),(762,3547447),(767,108202661326189092844003375),(768,80273610948675),(770,1058470171139063982),(774,3547457),(775,136905372278929),(777,1121528809910419486),(783,3383631),(785,3481935),(786,3514703),(789,15237406969485557424159),(790,93697580623654449999962162),(791,3383639),(792,3449175),(794,3514711),(796,711649014735487006),(799,3514721),(800,3252579),(802,3285347),(803,86867928686625),(804,1089951383434608754),(807,3383655),(808,2941263),(809,1400676665629884454),(813,72846488039983529633185824),(814,14362820694),(815,11142342363015744405542),(817,1080944184179867760),(819,1121521666037842089),(820,864771402066083904),(823,222109201236019),(825,98967590600732),(827,207264452116512),(831,136353267449976),(832,1026919683100868776),(834,13097638680886774136866),(835,1089984369185931361),(837,23879015370781403396653070),(838,127007485706375),(839,16712081624),(840,8670987639222433144970),(842,1121523315305160857),(848,136905372819684),(858,136355079987414),(864,160950038534037874867708354574),(866,34154552728566677006180377),(873,129206509101195),(874,129208120172751),(879,129206509101201),(888,1121530461996646552),(889,7896134288640320413774),(906,819735405792378934),(908,837749804301860922),(910,80273610948704),(914,927821796849270862),(915,1072087206259336866963938205728),(919,13892968587),(921,299615645461891771489036132384),(923,72846488039968136470396960),(925,7896044219949998620695),(927,132506923581595),(929,1042418959786412277015595376678),(931,133604220297363),(932,16175161520),(935,23878683279857277890461727),(937,132506923598041),(939,1085494518957547689),(942,1085496712611577990),(959,963872582959571002),(988,279794096099992167325771186190),(997,34155069282443334821085215),(1000,8929066367482266591257),(1004,36572404367797585294180384),(1013,34154552733070276633559054),(1032,133605160050886),(1033,39880369404051088863440824376135696398),(1034,1080969473349263407),(1035,8486466157489234174016),(1036,136355549659256),(1037,2629919),(1038,2398324455051618361358),(1039,12684796050),(1041,1085497266461556937),(1042,1117019159009239136),(1043,3088695),(1044,1117024659184681049),(1045,6420237140058287759494),(1046,129206509232273),(1047,132506923311249),(1048,2941215),(1049,1292568830941724704),(1050,3449209),(1052,299616552525263421529146122272),(1055,7600878300365559554063),(1056,125358889951385),(1057,3383599),(1058,13872496542763753201752),(1059,2892063),(1060,13893189703),(1062,29319698004843549425926166),(1063,36573843430029008950460454),(1066,1080950781651984414),(1067,16309330098),(1068,3481959),(1069,127008023109834),(1070,113812943519879),(1071,13892804747),(1072,1067455927970775194),(1073,11142297321521979711530),(1074,34156139369243293977493518),(1075,11806425149669892284448),(1076,1116998272919207993),(1077,1080969471201878075),(1078,13892698183),(1080,1026938925829267591),(1081,86871082803233),(1082,1094477525801844870),(1083,11437526296992653131814),(1084,14508844018487257410519054),(1086,10551974489564368805902),(1089,2629947),(1090,16175161576),(1091,111607544397852),(1092,132506923385002),(1093,1121523864993988761),(1094,136905506832562),(1095,132506923581642),(1096,19647258394216945615552526),(1097,1094493471136932041),(1098,1531950),(1099,176478126538784),(1101,3383607),(1102,36574286156372784414244886),(1103,1445722008624758840),(1104,11843201539279130247199),(1105,2398324453952576544793),(1106,2810167),(1107,195611453197918226425913270294),(1108,2810143),(1110,2547999),(1111,1292563332980850710),(1112,1544778107864006670),(1114,1117010367546597430),(1115,2892119),(1116,1876156),(1118,3579064702805016444960),(1119,118761685434515),(1121,136905506963634),(1122,1094504467595583658),(1123,19647258394225192422604814),(1125,127008023109774),(1127,136905507012824),(1128,23879015370789649801011222),(1131,13577312604388730609711),(1133,8412544047914190815380),(1134,13208413754460270542886),(1135,19647110820264355939139598),(1136,136903694680245),(1137,12080865429),(1138,1466517),(1140,14508844000472858901004302),(1142,1035930179480633371),(1143,16711983288),(1145,3481969),(1146,12175360053685615419402),(1147,16174096433),(1149,118211392684167),(1150,1116998273120780461),(1151,1035929631336022183),(1154,968387732895285383),(1155,133606502006965),(1156,113809588076679),(1157,299615645461810701747874029590),(1159,1693488165703065656),(1160,6862832853051513225232),(1162,16175169585),(1163,9150639008432972570679),(1164,19647258394225192691040270),(1165,4464580488031405129753),(1166,1116976274834137143),(1167,8892371093802672767158),(1168,1085496717980688557),(1169,13208332681418425950255),(1170,127007486189710),(1171,129206509420686),(1172,15772278926),(1173,129207784038539),(1175,16107815056),(1177,132506923581610),(1179,131951999713310),(1181,118211057508499),(1182,118211393175753),(1183,1445686270402904086),(1184,19647258430258388293386262),(1185,133605830910133),(1186,125358755668167),(1187,132506990731465),(1188,16175136817),(1190,129206710821018),(1191,10551893420373096783894),(1192,1080959577744744497),(1193,14508844000472858901004305),(1194,1026919682631098536),(1195,1089973924563828850),(1196,133605092835482),(1197,3449191),(1198,118211594215559),(1199,125358755692694),(1200,968389382498336903),(1201,532377693136060106355676102720),(1203,129208120279247),(1204,151046518514938761147261861910),(1205,2028404386284037923462673126735878),(1206,1040450275608043655),(1207,136905573728361),(1208,133605160050838),(1209,15772278982),(1210,927841585306451985),(1211,1585320400987095065),(1212,136905573990569),(1213,11437274089914821189654),(1215,1080982122229792827),(1216,26599578134303431016529942),(1218,972895730905047175),(1219,13893156879),(1220,74962256293718157952106630),(1221,1099011915513651410),(1222,16926990841650492131688462),(1223,36574286084320138514333728),(1225,71946493676246668789299004826024402958),(1227,10551803340134145040406),(1228,1040449725517127830),(1229,7637843854910693818512),(1231,1099011914909311159),(1232,6715326495144419672203),(1233,127008895525063),(1234,136903694655641),(1235,16926990841650492131721238),(1236,26599578134303431016497166),(1238,74962256293707713464123530),(1239,2150183023526277184971203076702218),(1240,118761685434439),(1241,1396214294534086678),(1242,819734304602726454),(1243,1085496717242679497),(1244,7121235930108675588232),(1245,10588822942266880737311),(1247,118761685926023),(1248,13893189767),(1249,1094501718346629335),(1250,8597218685024632193230),(1251,927841586380546102),(1252,100063142076470),(1253,131953609793590),(1254,10551929453568162258970),(1255,13208413754460270772294),(1258,75263602025642968384438417),(1260,8892357563211104788625),(1262,26297162157928485549760526),(1263,15772459210),(1264,129206710657163),(1265,11437373169657520209951),(1266,1080963972637253686),(1267,1040450275608510671),(1268,8855301933373747224606),(1269,96718234826095207838384153),(1270,846837432704650965130858979350),(1271,10551929453568162258958),(1272,8670987639222433071242),(1274,118211593429015),(1275,118211594018951),(1276,3579064702805016444957),(1277,1589819052812550214),(1278,1080981568514555993),(1279,8892389114796842573969),(1281,7969714099905612628104),(1282,1085494518957547718),(1285,132506990485703),(1286,279794095989347741577211330592),(1287,132506721984657),(1289,15369650290),(1290,1094503917571096746),(1291,132506923622601),(1292,1080977172481187894),(1293,11437508310082001494038),(1295,118761685377159),(1296,8855365002462174257199),(1298,8892371093253520957623),(1299,544988885588344857),(1300,289712427268365146958739079202),(1301,1445681871819456526),(1302,136905372819687),(1303,123615100291544634567647238),(1304,127008761258150),(1305,8560329705972183711912),(1308,136904500256983),(1310,136904500256921),(1311,8486213898727913283599),(1314,1062978719843852475),(1316,102809639051279),(1317,12618009843414642122777),(1319,16175161449),(1320,134156727894231),(1321,1080916691489529903),(1322,122105197422654854925770786),(1324,819754099772031030),(1325,1121529911972421813),(1326,1058472370833637583),(1327,927847083938684992),(1328,1089970077414260850),(1332,7637771786870221488182),(1334,136905372827817),(1335,117570471175457090184601610),(1336,129207784562827),(1337,1117025214511390934),(1338,1090003616747274442),(1339,127007486197961),(1340,7637771781922016583734),(1341,73450582312183234219262006),(1342,1121529913046163637),(1343,7600896314764337471503),(1346,571996609764109550677863374870),(1347,98416425255046),(1348,8966135548799832473746),(1349,8486470663288824971398),(1350,1099010266178748588),(1351,133605831139506),(1352,133605831139509),(1353,16241279009),(1354,8966135551548611543186),(1356,127007485845639),(1357,1040450824424702118),(1358,1040455773166624934),(1359,127008895590599),(1361,129207784562858),(1363,11031603344631304355874),(1364,9150404794861318774800),(1365,128107534688406),(1367,127008760782983),(1370,1053947876525031457),(1371,10671095862),(1372,1117024657037074511),(1373,1035927976296177703),(1374,1040450824827379878),(1375,1049465171377447046),(1376,136905372541101),(1377,113262583488576),(1378,927828394320977935),(1379,105560700215360),(1380,12617969311018801094687),(1381,131955221332032),(1382,105563720646689),(1383,86869002543134),(1384,113260301787166),(1385,125907906732129),(1387,131955221250102),(1388,1080990361252012111),(1390,927843788423544859),(1391,1080966175754420251),(1393,596758430023459518457370312736),(1394,131955221053470),(1395,26296202859679909463449614),(1396,1080977170870575134),(1397,614091105973948924137363071015),(1398,58034933307068459888246920),(1399,96723215973969593341706272),(1400,7600923336362504347663),(1401,1121529913650503862),(1402,747778050492341194612722188326),(1403,16241868896),(1404,105563720712225),(1405,810742502202261534),(1406,1117025764334076084),(1407,864790096045736000),(1408,105562780590144),(1409,4464634536726706454560),(1411,8523413693231168536710),(1412,1094503917571063974),(1414,1094503917638443174),(1415,1117025764266959021),(1417,129207784399021),(1418,113643491678320666228826199),(1420,1080977173152276544),(1421,65289927304997658451706002),(1422,891799597302013967),(1424,61056435924611024069853206),(1425,9150449805020680085568),(1426,136905507045564),(1429,132506721837201),(1431,9187518998982025592968),(1432,932325396946477086),(1433,13577348635934797389872),(1435,65289410719586457463455889),(1436,136905036882101),(1438,136905372410025),(1440,1121528813937426601),(1441,8892199937224012447774),(1442,1094503917571219657),(1443,134156593750204),(1445,1058472916629209118),(1447,1121514518809747640),(1451,240186664156269352916145717279),(1452,129208120107209),(1453,16175014064),(1454,864744459064320025),(1455,9150666051479267508390),(1456,132506654679185),(1458,132504641413265),(1459,9150620988537844391975),(1460,74960116241692341310070841),(1461,1053967120931905690),(1462,15772278919),(1463,16174678189),(1464,6715326496793754263686),(1465,1117025764669620397),(1466,124806650757288),(1467,1026919682631073959),(1468,931005871798895159290219675704),(1469,133605160050823),(1470,123615100178952994481725446),(1472,132506654736553),(1473,8486430102296889712670),(1479,8486430115490425069607),(1480,133605965357206),(1481,968372336846889098),(1482,837768498281513075),(1483,136905507012792),(1486,133606300901577),(1487,16309362903),(1488,12322780866295170981919),(1489,100949106358957323512569887),(1490,11437373169657520111647),(1491,3367548648892260790728930442054176270729756678),(1494,11806425149670160719904),(1495,11806208974138932191257),(1496,131953878229050),(1497,968367938397724810),(1499,23878056036510077672480790),(1500,2398328957001978265617),(1502,594269253716565678909459382412),(1504,279794095952431733781381193750),(1506,1080966171660509242),(1508,15772278799),(1509,1121529912375025817),(1510,113643491624268673533354039),(1511,9150512902143969075257),(1512,127007485730951),(1513,129206509420559),(1514,1121530463808970936),(1516,131947905540124),(1519,1080977172749623354),(1520,132506654941360),(1521,131955221282874),(1522,16174784685),(1525,1022632166377712273343293677590),(1526,932347388051546258),(1527,7600716159789227188321),(1529,105565599457344),(1530,1026919682966642856),(1531,837722860897443871),(1532,1053944579467083944),(1536,927794854787031071),(1537,128656686399566),(1538,124807523311784),(1539,136355146842232),(1540,128655343992862),(1541,10551974491763392094230),(1543,128655344189494),(1544,1058457524204880006),(1546,136355548954703),(1548,864778000075071521),(1552,106394622792125097779666976),(1553,9150422813660022513722),(1557,131957100331120),(1558,128658297012326),(1562,1040450275608486038),(1563,614091710584567810178229362838),(1565,1058470170803527819),(1566,1080982122230399088),(1567,1035941171577012321),(1569,16309215382),(1570,136905372311697),(1573,1638581),(1575,1090000315728412750),(1577,129206508961863),(1579,102264782872600),(1581,128655343943704),(1585,8486466127797655748697),(1586,131953878524016),(1588,1117024663345430617),(1589,136351925076083),(1590,136355683713144),(1592,1117010367815032890),(1593,15704997984),(1596,12886196257),(1597,16926990787607296603275286),(1598,129206508986507),(1600,11806425149670160793647),(1601,594273485621062148359516176431),(1602,8670879544034477555811),(1603,8855473083357954695207),(1604,4178651795082777512440015679045646),(1606,131948912058401),(1608,1499182),(1609,100610615795727),(1610,1950076232918056982),(1611,31131869222130632009891854),(1613,1044953874698936455),(1615,4665484102188652763256395961466894),(1616,34230825868731988208249214549339930655),(1619,133048558297167),(1620,1302574),(1621,11806740428032691372064),(1624,1121528813668991160),(1625,10551803340134145040398),(1626,1040449725315334291),(1628,1950076232918024206),(1630,34155733468816078933450784),(1633,129207180583113),(1634,12618505269611430862870),(1637,1860035030454681622),(1638,7932964730244871307328),(1639,26297162157915291007500302),(1640,1085462078800461854),(1641,9187505471138766872729),(1644,75264635318065312367788238),(1645,75264635367604908268863694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10243d08a17102d 0xb6a1b1c405083e 0x1e940328a5b188a 0x125427f845f1632) (w 0x1a6c1b1861f0c76 0x1014222879b0842 0x107c4ff87a0872b 0x17fa15ac79b056a)) (q (w 0xd8e3ca83630ca2 0x1e741b18ccd1721 0x1d842a884970936 0xfb41d482b506fe) (w 0xa5c0b084390926 0x21c041808d0cd2 0x1e5c037879b1602 0xc44b940838662))) (q (q (w 0xad621989f6811b 0x147447189d5001d 0x1e9422f806514b6 0x1e6c24984ff092a) (w 0xd8e1bb80648663 0x277423387610f4a 0x1aec198842d046e 0x5845d184a307da)) (q (w 0x2c64210869b0112 0x16dc31886230c76 0x1bc0ad85bb0b7a 0x1e5404186f9005a) (w 0xad440b87930f3a 0x23401780311612 0xfcc45882368113 0x4f420b861d034a)))) (q (q (q (w 0x1d841bb8779145e 0x1c6c3c8879913ba 0x5742238494834b 0x189c30f85c10c76) (w 0x10b424983ed0812 0x1bc0448133034a 0x20c37c801909f2 0x205c3c9879d0f2a)) (q (w 0xbc0188b09056a 0x20c63c8797011a 0x1945918796805f 0x32cc2dd86310892) (w 0x27743b083770ef2 0x21456689730756 0x1b6c04186f900de 0xc60308493085a))) (q (q (w 0x31e409c83ff0d15 0x3ac078859b0c3a 0x1c6c3c88139199e 0x2772044c6db0df2) (w 0x1de41bb876118f2 0xc43c988170112 0x1240308493085a 0x20c37c84f900de)) (q (w 0xe52018c4b3088a 0xfb43cb83a90ae6 0x10e44a684930f26 0x1e6c03780310cd2) (w 0x1e92018c083005e 0x18ec032879709fe 0x31e43bc8cb30b6e 0x51c36d86f900de))))) (q (q (q (q (w 0xbc018805d0cd2 0x147c57f40318106 0xb6413181cb118a 0x262c2a88b07013e) (w 0x19a421c8321129a 0xc43ce849b1256 0xc6041802f088a 0x2a3c33480cd1721)) (q (w 0xbc3cd849b1256 0xf32044c0310f2a 0x19a406589710876 0x10cc017879b00ba) (w 0x22604480310f2a 0x1e5c23c8c191605 0x1942a987a510d2 0xde41e886bb0a9e))) (q (q (w 0x27c334832d150e 0x2e444ac894d00c2 0xc43ca84330112 0xbe017879b0106) (w 0x17c04288891029 0x544378403180c2 0x2d141d440838ab2 0xdc44e086688113)) (q (w 0xdc41bb80ab07ea 0x9cc0388992811b 0x72e2338448834b 0x7a2016c02d1211) (w 0xdfc57c426380ee 0x9a4128427386e2 0x31e2128c38f0716 0x264a16cc37106fe)))) (q (q (q (w 0xcf40cb87830ef6 0x56c2f088bd04b2 0xcc624a86430b82 0x1f820c0c45f0302) (w 0xe563c0857f1986 0xe9e1a1833b07dd 0x22c14d81810729 0x2174134816100de)) (q (w 0x1ad4241820306fa 0x340058377011a 0x73416c836306e2 0x26414d408d863e) (w 0xd0c3dc40998116 0x1c043c086c10303 0x60463442038fc6 0x80c42a833118e2))) (q (q (w 0x6060b0806f12a2 0x13fc3c786c10e1d 0xa6e12c85df0c7e 0x1ab43c783a70e1d) (w 0xcc419d86f6872b 0xa6c1ca8467117a 0xe5615a88fa8663 0x2ee4169846f0751)) (q (w 0x9c1ca865d01ca 0x2fe2072cc09062a 0x3941d3c1b3036e 0x316c1be816106fe) (w 0xddc15780ab180e 0xd8c1b880270036 0x1c41988c7281cb 0x9a44ec82d302ea)))))) (q (q (q (q (q (w 0x14841ca865d0a62 0x302400d8027036e 0xea40468c9a82eb 0xdfc0fd803f0366) (w 0x13b41d4403f872a 0x2fe401f81b30a66 0xdf40b0837f02ea 0x39415782b90156)) (q (w 0xdc45b680270036 0x36c2f4403f86c6 0x3408183a907ca 0xae45fc81ff0366) (w 0x236013801b055e 0x5d622f898503dd 0x219c30388350ada 0x23462d831502e2))) (q (q (w 0x2ac268837f1812 0x30ac1b18c0706e2 0x9c00d82b9007e 0xae41b18174811b) (w 0x1cca0bac0270036 0x316c18a817504e6 0xd8c60383710156 0x9c00d82b91856)) (q (w 0xc7c0e34175807e 0x2341278c2d02ea 0x2fe40e6837d02c2 0x9c00d82af0572) (w 0x6cc08185c2811b 0x2661b88099039a 0x30b404c81751921 0x2fe404681fb049e)))) (q (q (q (w 0x6c15c82af007e 0x10ac639408d804e 0xae461581d705a6 0x39401f80270036) (w 0xeec02083ea8133 0x2640d784f10752 0x6dc072803f06c6 0x122c2a54103811a)) (q (w 0x154c33b8b1482eb 0x2104639865d02ea 0xd8c6038c2d1382 0x39416c803f1856) (w 0x6c15c808d036e 0x1274013810308be 0x277a01fcb6d0132 0x2d64031408d87ea))) (q (q (w 0x102c63683a915ee 0xddc032803f004e 0x35c52988788133 0xbc1738b6f00b2) (w 0x31e40b0822300de 0xfc1b8837d1252 0x126c102837700ca 0x50409983f50416)) (q (w 0xaec21c801b129a 0x16601f819f0132 0x1c642bf8aa3002d 0x160c28840178346) (w 0x6c21c83f50a9e 0xddc02c80170576 0x259c24f4099807e 0x9c20583f50a2a))))) (q (q (q (q (w 0x1661bb80590132 0x330c02e8c3504f1 0xea41fb80111252 0x9c2058a71093e) (w 0x18a02ec05906ee 0x301c1d48c7314ee 0xfdc1bb8065007e 0x60414d409980b2)) (q (w 0xc428d88730406 0x24c042806f00ca 0x17c288809502c2 0x2e44018c65d07ee) (w 0xdc404c8929005e 0x17602e805906ee 0x6dc257850d17f1 0x1740dc84ab0366))) (q (q (w 0x16602c837707ee 0x17606780cb1299 0xddc01f81a30d21 0xfe02c805d07ea) (w 0x330c01788930061 0xfd44ef83a91252 0xc601f837706e2 0x127c36a885f04f1)) (q (w 0x17401f8a710062 0x162018c05907ea 0xc6018801b05f6 0xfe1d5806f13b9) (w 0x16626481ff16bd 0x2561f4820109ed 0x26626384511511 0x1f9a072c4eb1681)))) (q (q (q (w 0x40e3b486c31236 0x9a01bc379006d 0x2143244175929a 0x3f40828499124e) (w 0x1f5c20383c3186a 0x606407845f08ce 0xc540c48cbd0eb5 0x71e23c80e10f46)) (q (w 0x7362a98353168d 0x202c0138b03144e 0x62418a8479038e 0x71e07087a30d9a) (w 0x21f20ebc0e3129d 0xdec38680e304c6 0x1ed439e83630eea 0x1940c4875b0fea))) (q (q (w 0x1e8c3e880e10f46 0x17042d8806501c2 0x62424a86430c1a 0x313a0f7c0e10f46) (w 0x70c14e88a70756 0x134426e80e31002 0x1dd416f870d0612 0x1d6c1bb80e504ce)) (q (w 0x39636680e10f46 0x39440584250b01 0x7bc22f847108ee 0x9c03284f9066e) (w 0x1b340c487f50f6a 0x71c40780e10f46 0x71e133870c81cb 0x1f5a072c0e50fc9))))))) (q (q (q (q (q (q (w 0x5d421a842d13ba 0x1bc4ab86490756 0x24a45b6897318fa 0xc43ba80271526) (w 0x302a0f7cca70f8e 0x60403785270452 0x203c24f87b90616 0x1e3403286050272)) (q (w 0x2a4c3f280e50eb6 0x9c29280e10f46 0x329c3e380310eea 0xca20c0c6eb03de) (w 0x29409541ef81fa 0x298418080d9025a 0x29cc28d828d0e6e 0x1e8c549874905c2))) (q (q (w 0x1f94407846701c2 0x2f4432481ef0fae 0x158c3fb80e518fa 0x31f45b6864900ba) (w 0x29d401381811016 0x604405802707ea 0xfa41b283b081b3 0x8fc4998bf5062e)) (q (w 0xb843a9851b110a 0x158c07287f70e92 0x6044058027093e 0x9a4102815681c3) (w 0x1132095c7491266 0x4aa0f7c3ad08ce 0x2a4c24f80e101ba 0x2040c0880b004e)))) (q (q (q (w 0x3663ad80d90f8e 0xa3453089471895 0x3643a482e10a36 0x3660c0880b004e) (w 0xb8414683cb14c1 0x203c03287f70e92 0x604405802701b2 0x20ac44440d981ca)) (q (w 0x1a1c49483f516da 0x54c3f2842b1016 0x36601380d90d56 0x7b41ee85650749) (w 0x36606c81c681c3 0x362072c4010a31 0xc3c1774037806e 0x4ae23684d881b3))) (q (q (w 0x9c01883b51299 0x16ec3188cc48303 0x7b61b78868838f 0x22520fdc3c305b9) (w 0x2c2401b41ff91a2 0x88e1a580368407 0x1f22114ca8f006d 0x40a127c6ad00e6)) (q (w 0x2aec3ef87e309a6 0x39c3b941038fce 0x1c440942638d96 0x1da455d86a301e6) (w 0x2e940f3825a84cf 0x17742dd859f037e 0xdd438441bf8b7a 0x9ce2a8803683cf))))) (q (q (q (q (w 0xa6e21684970a86 0xda15cc3750de9 0x28e433342d9911a 0x28e447042dd91de) (w 0x6c43a802685bf 0xda170c011001a 0x6542f742e785ea 0x1e1a0ccc1970332)) (q (w 0xda17ac78b139e 0x10cc01b431f918a 0xabe15780368653 0xda159c2b3006d) (w 0x153401b43318aba 0xe562a780368697 0xda1d2c49b006d 0x14dc24c43b190ea))) (q (q (w 0xf362a480368797 0xb021ecc545006d 0x156401b42c18a6e 0xfae21c803687cb) (w 0xda1f7c437006d 0xaf401b43f38a8e 0xaee15d8036857b 0x127a1ffc959006d)) (q (w 0x204401b44018a6e 0x101e3a380368807 0xda205c893006d 0x2a4401b4413952a) (w 0x109653e80368833 0x2c3a213ca7b006d 0x230c01b442f8a6e 0x10de5bd80368867)))) (q (q (q (w 0x2dca21cca51006d 0x267c01b44478a6e 0x11c6592803688ab 0x158223bc53715f9) (w 0x2e5c01b447b8a6e 0x126652d80368907 0xda24dca89006d 0x2e4401b449f973e)) (q (w 0x128e4a180368943 0xda253cb9d006d 0x176401b44a98b9a 0x12fe5798036896b) (w 0xda260ca15006d 0x30dc01b4025804a 0x13664c58036899f 0x2bda273cc43006d))) (q (q (w 0x82c01b44eb8a6e 0x8fe29b823e8417 0x53a1e8c3d1006d 0x270c01b414f8a6e) (w 0x14663a1803689ef 0xda279c4f3006d 0x233c01b4225844a 0x5460a880368a3b)) (q (w 0x11a291cb0d006d 0x14dc01340478a6e 0x14ee42b8036804f 0xda13cc53704f1) (w 0xb6c01b40d381a6 0xf5e29b83d685b7 0xda056c0ad006d 0xac01b4215842a)))))) (q (q (q (q (q (w 0x89e11380368057 0xda130c261006d 0xc8401b40838106 0x22604480368643) (w 0xda017c02f006d 0x25c401b40998132 0xed629b83b48a87 0xda0bac53702e9)) (q (w 0x14dc0c042b5856a 0x9de13b80368303 0xda29bc907006d 0x2aa434d40379796) (w 0x151e435878a8a8b 0x57a2a4c32907f9 0xf6c294454b915e 0x1b9c0b7870887b7))) (q (q (w 0x1d4c6618a188a9b 0x1db43b480270752 0x154621d89c68a9f 0x1da22aac1830ed1) (w 0x15543b082b902de 0x21a40f445558dae 0x2f9423845578ec2 0x129c29645598a42)) (q (w 0xa042108544894f 0x16fc32d452d8a56 0x25cc33f852d0f2e 0x745058947093a) (w 0x5fc2c58553094e 0x14c4146828b048a 0x6dc1d4852105ca 0xa7c1bd862c8a5b)))) (q (q (q (w 0x180c0018c731136 0xb943cb85bf04a2 0x96c03886f884a3 0x135c05581c306f6) (w 0x1c6c2d385670cb2 0xc142f088350f32 0x18f4185830d0a8a 0x119c27f852b0c86)) (q (w 0xb940b0822d04a2 0x3cc575895280e3 0x15fc3c7837b0e1e 0x154c03886ad1012) (w 0x5fc0b089330b16 0xa0c5fa8245048e 0x1494134828d0516 0x6dc0d781b505ca))) (q (q (w 0x7429883d30a42 0x6dc1d4852105ca 0x6dc1d484a70a5a 0x13a429a40718a42) (w 0x1c423882450752 0xea2038c521036e 0x111a116c1b71582 0x1c6038822d17ca)) (q (w 0x8b63d282e30dd9 0x9160da836708ed 0x1de436c81830f01 0x9465058a04848f) (w 0x1f74382816f0dc5 0xea402289b88507 0xb8e036828d852a 0x5ac141801f0022))))) (q (q (q (q (w 0x31e41b8855500e2 0x1c04146817c888f 0x1c4141806d088e 0x31e40b583710aaa) (w 0xcac00944478022 0x11402b432b864a 0x1c040be83a9051a 0x59c0b582950506)) (q (w 0x31e41b8855500e2 0x4c100813080af 0x207c1b48b5b0a5e 0xb8c19583990b12) (w 0x15540388057003e 0x5ac1418371052a 0x4e223816718f2 0x131a02bc1050e39))) (q (q (w 0x2a6a100c00b153e 0x54c00f428387be 0x5ee0c4817a803f 0xc9c0bd8b5d0f2d) (w 0xdd40be870082f7 0x5f60bd801f803e 0x6261b7816f09d5 0xdbc0c4857d0db1)) (q (w 0x31e41b781dd0313 0x1e740c186e4851b 0x154c21c42e38fbe 0x1dbc4e78845092e) (w 0x1db420184f70756 0xca44db87730aa2 0x18ec327876d0752 0x155424a863d106a)))) (q (q (q (w 0x33425043278eee 0x2c0a195c4130452 0x28e43bb876903da 0x154c2aa845f1082) (w 0x12743b6832b0872 0x1dcc054869683db 0x1da43b6841f0842 0xf8c3b2806100b6)) (q (w 0x10dc201840b0e2a 0x10641ff83a903da 0x12741958229057a 0x1c544f080a98eda) (w 0xca451c843709ee 0x1db41958229057a 0x170406e815883db 0x1da424a864312be))) (q (q (w 0x109c37a843708be 0xca42aa8149028a 0x2a20a2c76d0656 0xd422f84cb064e) (w 0x128424f843712ba 0xca40f687690eda 0x278410080a883db 0xca40f6871506f2)) (q (w 0x1db41958229057a 0x2a409981448153 0x15544cb86d68153 0x1d841348aee828b) (w 0x51437a837516b6 0x128406e8a391082 0x190c2e0860d0ebe 0x15543b68769092a)))))))) (q (q (q (q (q (q (q (w 0x155a0a2cad708be 0x5740278697141e 0x37435b81590842 0x127c2508a391082) (w 0x18343b187130ed6 0x125432185b10b82 0x117c2aa876d0ed2 0x5141bd86f50eca)) (q (w 0x424033414595ae 0xfdc25081a301ba 0x125432185c10152 0x117c2aa876d0ed2) (w 0x19e15a806f028a 0x56c0d181410de9 0x19c1ff813310be 0x2a413e806f056a))) (q (q (w 0x1da424a86430b82 0x51422f85550eda 0x1274534894c80cf 0x10dc054832913ce) (w 0x272a0a2c0670a86 0xe944e28765110a 0xca403381450152 0x100c09f80a8828b)) (q (w 0x19e0a2876d00ce 0xe9428d82510751 0x1d843a787448153 0x1a5c1348295050e) (w 0x107c3b984210e92 0x4fe3b4875f0aaa 0x1eea0a2c43b004d 0xc2c1c541ed8de6)))) (q (q (q (w 0x94630683888403 0x9f60a081430e31 0x84a15ac4f50401 0x2345694327846a) (w 0x14e2046c7f30fba 0xda626988630bc2 0x1b8c0b0827513f1 0x14741a9845f06f2)) (q (w 0x2bfc25784ad08e2 0x1fcc3ee81b70366 0x2340dc83a7004e 0x1b8c0c182b487bf) (w 0x1db42f287dd06a6 0xe9c22a8aff0ff6 0x9c21c81b907be 0x6dc255808d0962))) (q (q (w 0x2d1a046c8b90366 0x6e45ca8027148a 0x6dc25881b30956 0xd1c29d41b3895e) (w 0xdb404681b31172 0x2360db81b91172 0x6e429d82331425 0xdbc3c283710afa)) (q (w 0xb408d408d811a 0x14520d9c031019e 0x25ca0dbc19f0346 0xca401381b308a2) (w 0x58c20841b38366 0x113c00e41638366 0x10b406e83ab08a2 0xdec00b41b98c6a))))) (q (q (q (q (w 0xb40d980cf033e 0x5c1fb8162802f 0x23451c8b1a802f 0x6ce04683a882c7) (w 0x21c2119c08d1081 0x234007436d811a 0xe9e0468a38801f 0x28f21d4c08d0ea5)) (q (w 0x2344af43df811a 0x106604686808827 0x2552223c08d1345 0x2341e84455811a) (w 0x127e046894487a3 0x13da250c08d13b1 0x23466944a7811a 0x12b60468cb08957))) (q (q (w 0x236a0a8c08d02a1 0x23435044af811a 0x132e0468b768963 0x20a16dc08d05b5) (w 0x2340444083811a 0x10ee046843a8113 0xcaa16fc08d05bd 0x234054432b811a)) (q (w 0x23604681448153 0x278a06cc0e701b1 0x3cc22041458b7e 0xdbc26244d78f52) (w 0x13de1bc84e489eb 0xdec37d452d89f2 0xe3a298cba10a5f 0x96c63c88d105d2)))) (q (q (q (w 0x178430680810f22 0xe6c37d8ba10c4e 0x13841bd8949073a 0x6c18e80710832) (w 0x1e9c296816109ca 0x2c2174c4f509f2 0x1064058c4e1088e 0x139400d831d00e2)) (q (w 0x1ea2174c2e909f2 0xe9c0fd44f58396 0x14ee2c383948a5b 0x1dea2a2c3810df5) (w 0xdcc3c8455186f2 0xc2c1fc838e8aaf 0x15864a381b28abb 0xba43d885658a36))) (q (q (w 0x15be51881b285d3 0x2f244ee4573837a 0x1eaa2c0c39f0736 0x24a4048869d02ee) (w 0x1ea41c086fb0b02 0x1344595869c82ef 0x216420484b700e6 0x3cc22086330c46)) (q (w 0x1ea41d0839d0736 0x1e9c2a282e90f5e 0x32c209407382ee 0xca44a6885f0296) (w 0x110603287b682ef 0x193c22f86750ada 0x5dc44284b7138a 0xe041bc8a4f0652)))))) (q (q (q (q (q (w 0x1ebc1d0839b00e6 0x1ce2a8857d05d2 0x1dec19f83f904ad 0x24a429887a684af) (w 0x14c61ce839b00de 0x150c3d480f30a5d 0xfd428a843b0802 0x102412e87a7040a)) (q (w 0x1954312839d0a62 0xbac12b82ef01ba 0x12f432b85e10bea 0x1d2c0e1839b0742) (w 0x1ce17487af00e6 0x1e4418584b10f6d 0x110212bc07306de 0x1cc2ab84418616))) (q (q (w 0x20bc34e453184ae 0xe741cd840900ea 0x1034505831680eb 0x146c03a87a707ea) (w 0x189422080650f22 0x1d2c0e184bd0caa 0xe6c03982570a62 0x1ce17487af0742)) (q (w 0xc2c3c8407589ee 0x14cc24182910f6e 0x106418081b309da 0xc7414f807105d6) (w 0x12f432b85f50036 0x1d2c26281c30af6 0x1ebc03987b100ea 0x1ce1d0839b05d2)))) (q (q (q (w 0x1e44433837b18f1 0x133c27a40758f66 0xe7c1cd841f0f4e 0x3743d587b70f66) (w 0x1cc44d862f05da 0x180c03a4257853e 0x1e442b1830b04ae 0xf7c199407580e6)) (q (w 0x6bc27184830a3a 0x1edc1f28a8d0366 0xd1c18e82e500ea 0x1d6039801b004e) (w 0xc0429483e512dd 0x21dc17584fb0f6e 0x17842fa866510c6 0x70c25e86570c9e))) (q (q (w 0xe841cd80750f5e 0x1cc3d9879104ea 0x13e400d829f004e 0xe841cd892280eb) (w 0x95e0bc87aa835f 0x7ea174c1fb0f4d 0x1e9c3d78441811a 0x188c42c8ba1035e)) (q (w 0x135c304839d0736 0x95c1c786030c5e 0x133e03987b304ea 0x13d63db830b0a5e) (w 0xe6c5d082e909ad 0x1ebc317861f073a 0x135a174c64f035e 0xba631782e9074e))))) (q (q (q (q (w 0x1eac4b9841f0f4d 0x14be44581b307c2 0x234403789290f4d 0x14bc3d480f313ba) (w 0x133c4f583010d7a 0xe7c1ce839b04ae 0xba430180730f66 0xdec3c886fb0e96)) (q (w 0x1d43d8879109ea 0x139c3d442578e96 0x20446889dd01ba 0xe741cd89290f4e) (w 0xf0c3d442e9873e 0x2abc4ee84c7013e 0x31e4174806f1256 0x1bec172839f0736))) (q (q (w 0x1d2c03a87b1074a 0x26ba12bc37b04ae 0xe3418183070462 0x17844318c79071e) (w 0x1ebc0d786570c1a 0x1c7c3d6837b04ae 0x1e4413a8337000e 0x1d2c03a80730f66)) (q (w 0x107c3d5400786de 0x95e03987b300eb 0x1c174c57d0ef5 0x13d61d28604899f) (w 0x133c0d787b10f5e 0x1e9c003874b098a 0x6be319885904ae 0x72e1cf839b0395)))) (q (q (q (w 0x1ec421586df0d39 0x1c03987b3098a 0xe7e3d582570f4e 0x102e0d98cc30815) (w 0x133c0d787b109ae 0x1e9c1cf86fb098a 0x2fb2003c00704ae 0xca42a1894d00ba)) (q (w 0x6be003837902a6 0x13941cfc379000d 0x13120d7c1af098b 0x1c2a281af0876) (w 0xe061c08006835f 0x273c3db837900c9 0x1bec26b863310b2 0xe841cd81af0702))) (q (q (w 0x1cc3d987af000e 0xba61cf82e8835f 0x95c3d341af835e 0xfac4a641af835e) (w 0x1e9c0ea86010642 0x1ecc1d2812500ea 0xba427b800700e6 0x1dea003c007035e)) (q (w 0xd8c3b1407386ee 0x217c1ff4075800e 0xdf43a541af87ee 0x5e427380dd11a2) (w 0x1e441ce839b0df6 0x1eac003876306e2 0x139a0d7c1af0f4e 0x1c3b181af021e))))))) (q (q (q (q (q (q (w 0x1c1e88762835f 0x180408884e683ab 0x7540d780070ec6 0x75645b84fe835f) (w 0xdfc3b141cb8396 0x72c3d44257800e 0x95c37d8179035e 0x1c3b183710f22)) (q (w 0x1d43db41af8f56 0x15f40394075835e 0x1e03a80070ec6 0x56a039c41f09d5) (w 0x286c2b440759066 0x229a0d7c8350b3e 0x2eba0e5c1710612 0x95e0b881d71036))) (q (q (w 0x17aa174c3c10365 0xd8e58184950a7a 0x5ce18780e302e6 0x2aac442807318c9) (w 0x9c49481b30846 0x104a1c0c06f06f6 0x1054200439b8916 0x58453f83f50c0a)) (q (w 0xe76037857d004e 0xf0462b8c2302e5 0x104c27584350e32 0x194635857d0366) (w 0x1bdc1ce837d07ae 0x6421cfc3810afa 0x1bc56280a706de 0xf4651f8b8e8743)))) (q (q (q (w 0xdb61b68191014d 0x6cc1e0803d0741 0x5841c08905158a 0xe7c037839b06f2) (w 0xe7c1cd893b036e 0x24ec0db439f804e 0x18e45248724836f 0x13160c88bbc8743)) (q (w 0x2c4c036836f136e 0xde407e843500de 0x29a267cac50366 0xef40c8845307ce) (w 0x2b14267840106de 0x3f41bc81b302c2 0x6dc1fa83a1086a 0xdec1cf806f004e))) (q (q (w 0x5ce23c81728323 0xf5c37b8c5709d6 0x42c08480fd0743 0x15f40328c6b0e32) (w 0xdb2085c39f0322 0x584562802906de 0xd4493810d06f2 0x1bc013839f0216)) (q (w 0x1941d08c6a8053 0x44408681050052 0xa62be839f0216 0xd663280730845) (w 0x1444200851b082a 0x1bc1ce821f024a 0x1ce013802907f6 0xc3c2758c2306c5))))) (q (q (q (q (w 0x37462b817d07ae 0x1cc1c0810106fe 0x1ce2be806518d6 0x7d420f8281030d) (w 0x10041de84cd09a2 0x6c416f8c3b03b2 0xb0416a8af103c6 0xddc1a8828d02c2)) (q (w 0x146c2c4837b06f2 0xdbc49481b30a2e 0x1cc11081490a22 0xa4005801107f6) (w 0x2f3a014c02700de 0x125422f824b06ee 0x9d44c98643070a 0x1c39187bd0052))) (q (q (w 0x1cc1b7879280e7 0xddc1b7828080e7 0x1cc3e2410b8962 0x1ce01386fd0216) (w 0x42e1808b4f0231 0x304433481ad16d1 0x30ec0db412587f6 0x143c2c2835082fb)) (q (w 0x67c0d083a70aea 0x2c4c0be83fb024a 0xb7c08c417d8602 0x14442c483510582) (w 0x5f40d183fb0442 0x6cc08584350602 0x1004589410b804e 0xb7c27784e3001e)))) (q (q (q (w 0xf0443483a70aee 0x88428841198602 0x5f412281250346 0xea44db8435095a) (w 0xdbc08c810b0a36 0xde40b0807306ee 0xc0401389290366 0xddc09281b680e7)) (q (w 0x10bc43482e906de 0x42e1b78377004e 0x4645a78491036d 0xc04013810b0366) (w 0xdbc1bb8149028e 0xf417b407380e6 0x2ecc262410b8782 0x1b408581b70736))) (q (q (w 0x6cc10c821d0442 0xedc173410b804e 0x1e8208cc3ef08ba 0xffa092c1cb06de) (w 0x13c05a417d87ea 0x27344f782f1174a 0x2d600385c10bea 0xe94291890f0695)) (q (w 0xbbc14f81bd0036 0x61e2cf883505da 0x11720c8c0890a85 0x1c2a0d6c3c90652) (w 0xcc426c41b786f6 0x3f423f88be83b3 0x98c4fe8b20843b 0x1f8a10fc7e3088a)))))) (q (q (q (q (q (w 0x2b7c281424589fe 0x19440683150a8e 0xddc3d0870b02e2 0x1b2c1b8810f01ba) (w 0x30f42094107820e 0x1442083c10706ee 0x42c1a8410f90c2 0x95c354826906a6)) (q (w 0x10840398acb11be 0xa3404f836f0d96 0x37408480fd0e16 0xe6c0b087e30f8a) (w 0x51c49d837902ea 0x41c3b989e10cc6 0xfec08740738052 0x10d433182210292))) (q (q (w 0xca44f0407380e6 0x198c0a3817c813f 0x492085c073013e 0xde43658161190e) (w 0x37408480fd0e16 0x198c08587c505ce 0xca413983a5013e 0x1ce083877300e6)) (q (w 0x72a04fc3c90405 0xcc04f410b81c6 0xb4418d409f835a 0x524331410f84d6) (w 0x51c6324125828e 0x6b6190801a82e3 0x3403280d70fc5 0x175417341cb828e)))) (q (q (q (w 0x95e06880cb0452 0x19431d82451019 0x95c3ea89cd0b6e 0x1c2c0a3813300de) (w 0x5c40e587730282 0x1f5408c81b28397 0x18ec032880d048a 0x4cc0e5815b0b6e)) (q (w 0x50438581470196 0x5bc3f140cb82e2 0x32c08cc6e90e16 0x319406881ad0282) (w 0x20a458140cb828e 0x2034187880d0fc6 0x154c08c80650d96 0x42407e80cd072a))) (q (q (w 0x13fa066c3eb09ce 0x4644cb80d1908e 0x20343c587e30dd2 0x3343ea870b01e6) (w 0x1e842a382b482e3 0x1f541ba880d0ee6 0x1dcc06687e302e2 0xb943d08c8d00ca)) (q (w 0x1dcc032817106ea 0x35c1d2801a819b 0x82c00682d90fc6 0x3361f580cd0576) (w 0x89c285858706a1 0x33400683b104e6 0x4406583eb0926 0x15aa066c0cd05c2))))) (q (q (q (q (w 0x27f418c4171904e 0x319406641ad8fc6 0x4454384128397 0x332105c0d5001a) (w 0x32c0e582b10302 0x3dc1ef89d48303 0x207457380150d96 0x162c38581f50a3e)) (q (w 0x1084354837b068e 0x1e840c1837902c2 0x1f541b786e90fc6 0x6043e283fd0416) (w 0x72c15b82b10ee6 0xa7c0638a8701aa 0x31e0658011001a 0x20341ef8045165d))) (q (q (w 0xb1c31d8245035a 0x27bc46885b70756 0x1c2c0fa877301e6 0x1084354837b06ee) (w 0x6cc3ea87c50fc6 0xfb41bc81610303 0x33406581750926 0x341b78073035b)) (q (w 0x132063c0c705c2 0x15c402384e30802 0x2c8422f8c69134a 0x122c3f187d5043e) (w 0xddc385877301e6 0x10d43ea81b306f6 0x33417080cb018e 0x31e1bd8118809b)))) (q (q (q (w 0x21244ee404d809a 0x24a401f89728397 0x354216801b007f 0x1f541bd870b0232) (w 0x31941bb8773086a 0x3340658175019a 0xfb408c81808417 0xdec1b784130926)) (q (w 0x340088a870196 0xde40b0820b01aa 0xdec08c81ac8303 0x138c63441ad86de) (w 0x321c1d584cd0366 0x10fc4d489dd037a 0x3cc0d6842d018e 0x8141bb87730faa))) (q (q (w 0xdec385808106a2 0x32c0c0837902c2 0xff2063c20b0f8a 0x604063843500e6) (w 0x82c0658011001a 0x1cc2c3804c80e7 0x592026c0cd18ca 0x642039c18d011e)) (q (w 0x70c06c40c78212 0x80440d89ee8197 0x42607e8456819b 0x220c0c007041d) (w 0x1c2cc4009800e 0x82e003859a835b 0x1642107c0070b19 0x1c0e2421f800e))))))))) (q (q (q (q (q (q (q (q (w 0x95e0038b7c838b 0x1fa131c007174d 0x1c537407f800e 0xade003896a8563) (w 0x264a05dc0070175 0x1c01142d5800e 0x7a600381e88047 0x169217bc0070839)) (q (w 0x1c0b64315800e 0x38600380e082db 0x26ca003c0070349 0x154c32183950bea) (w 0x21f40278158834b 0x18342e085b103d2 0x1b2c24a891d0c86 0x44408281630ee6))) (q (q (w 0x1ce43f884e701ba 0x10dc22f804d0652 0xdbc3d0817902a6 0x7fa0b1c1b70fc6) (w 0x44c11984530756 0x1f141bd870b0232 0x3741f683f706ee 0x49427386630926)) (q (w 0x466026832902c6 0x452070c4a501c1 0x99c380411588d2 0x3cc387412582c2) (w 0x113c2b888b508ce 0x741d58abf0892 0x214049816a82c7 0x29c401341b78b1e)))) (q (q (q (w 0x216c1fb83ff0802 0x72c60441ff87ee 0x163c049806f181e 0xc40ff801d036e) (w 0x72e1fb8493085a 0x11cc59089a90e01 0xf8c28e8a030096 0x1bc2238abf079e)) (q (w 0x2c08d801d036e 0x9e42c780930062 0x124c21681ff0022 0x64c20683f70366) (w 0x163c049808506de 0x58a042c1cb07ee 0xeac25e86550c6a 0x1c0438381c3081a))) (q (q (w 0x13fa08dc1610dea 0x15c43bb88b513f6 0x103401f83ab157e 0xf6421d811b003a) (w 0x17c2608a71092e 0x9e4249842d010a 0x24c0db81ff0022 0xfdc018872f0b1e)) (q (w 0xfc3b441638016 0xf6421d811b02c6 0x21453884c1092e 0x742498279085a) (w 0x17c04981b703fe 0xfdc008800b0b1e 0x4642f872f0062 0x263a02fc2a905e1))))) (q (q (q (q (w 0xc2c29f40858aa6 0x1f2418786be8127 0x58e10785948237 0x126a0dbc3b9123d) (w 0x5e437b41cb874a 0xb1c09541798ef2 0x3f402b412b8d96 0x7fe5fb86f680af)) (q (w 0x28ca107c36f00c9 0x5bc26d4267874a 0x115a154c67315f6 0x3f40c483ef0466) (w 0x1a40574319803e 0x26fc22b81ab0246 0x7c0c482330652 0xc640b382890732))) (q (q (w 0x1a600f81d30552 0x1c1a057c3bd0365 0x129c1d580dd1216 0x8cc2be84030a86) (w 0x1c3c1b885550602 0x5841448399065e 0x59c1b781ff06e6 0x1c0400f81d30552)) (q (w 0x1c4385412380d2 0x74c15480690246 0x1a600f83710aaa 0x10e02182330185) (w 0xaa2091c54d0fc1 0xe440b3801f0086 0x10e034836b00d2 0x4c2034c47f1349)))) (q (q (q (w 0xca4022839505ae 0x4c611983310366 0x7c02183250312 0x774098418982ce) (w 0x10c19281670312 0x150a00fc36f003e 0x7c0b540438466 0x4c60bd801f86ea)) (q (w 0x5e20b5c01f18f1 0x5e655a8c730afe 0x139a07ec0fd05cd 0x91a098c1310202) (w 0x31e400f81310afa 0xb041a8401f803e 0x7c1bd816a8263 0x48e1ba8122803f))) (q (q (w 0x48c3cf81830dcd 0xdc41b7832a8247 0x25820b5c49d004e 0x11f42534183820a) (w 0x5ae0b580270366 0x70c00d829f05e1 0xdcc0b0894f0766 0x185c31484310746)) (q (w 0x8405e821f0012 0x2734225844d009e 0x17042fa862f13de 0x1cd424a86430c76) (w 0x5ac3e980f30246 0xdd438483710ee2 0xcbc2544009804e 0x5ac3e984671012)))))) (q (q (q (q (q (w 0x26004845f004e 0x8624a81a50a55 0xdc43b880e303cd 0x213205ec0090d92) (w 0x11e4187801b053e 0x83c40480bd02d7 0xdc43b880090d92 0x138c0d940098246)) (q (w 0xa6a0c4c51d017b 0x70c2ff82f1053e 0x1e5c08e86f8834b 0x6ae2fa8bea823b) (w 0x18ea090c1211495 0x112a0d5c6430356 0x20d42cf86310126 0x168c30181e88127))) (q (q (w 0x180c2ae41d38b5e 0x7a60d68a5483cf 0x83e0cb819504b9 0x8601080a30c75) (w 0x1d92051c41f0501 0x1f2209fc0f3027e 0x27ba10fc41f09fe 0x82c32642899376)) (q (w 0x64432e429b8376 0x1d92154c0dd01e6 0xb5e3c987c90aba 0xc8a173c30b0b25) (w 0x67454e431984c2 0x181c19e8200833b 0xc6e293818702b2 0x132c102851f063d)))) (q (q (q (w 0x12d40de81cf0cbe 0x15f42b28be2839f 0x2f14191c0a90643 0xcf44e643258f02) (w 0xcbe30385bb0402 0x2b7a198c30b030e 0x3440ad436382a6 0x129c32e808106c6)) (q (w 0xdf40b087cb0112 0xc8c19283211572 0x3dc0d5824486c7 0xe94195865d0ee6) (w 0x197409f8ab9083e 0xe9419183630656 0x5820d5c3250642 0xd8e3f1837d0f96))) (q (q (w 0xaa40c3832f0cb9 0xd8c3b485bf0656 0xc940d587e70646 0x15ba0d5c321074a) (w 0x32ac3018843039e 0xdf40b087c504ca 0x6ac1d2877d0152 0x119c18d41cf8642)) (q (w 0xa0419582a90cba 0x2a43e281cf0eca 0x6ac3be87c90f76 0x6ca0d5c321074a) (w 0x6ac0e7c3f514ee 0xfe216803e8357 0x2a4154c1ab17e5 0xc6e0d587971632))))) (q (q (q (q (w 0xfd4154802f0821 0x181a0d5c1ab0636 0xc6e10082a9830e 0x6ae0d5815318f1) (w 0xc863c784ff0f01 0x87e27f821f1019 0x6ca191c1ab004d 0x301a192c329144a)) (q (w 0x18ec190432f8356 0xdae0ae83638b6e 0x4b40c980a50a65 0x36c25784df0506) (w 0xbcc1b5873b0366 0xabc15d82f905f6 0x58432e80810036 0xc8c0a9837d064a))) (q (q (w 0x1e045e281ab0efa 0x1cd40b640a58efa 0x3ec2bf8cb30272 0xdf40b080810986) (w 0x2940d58c030356 0x54c0bc81ab18e6 0xc640d940a58356 0xabe5f081b2825b)) (q (w 0x1df42108699050e 0x37409c89a6850f 0x6c27380fb053e 0x57215dc0670616) (w 0x3cc19840ef81de 0xaec32e8c0f05e7 0x6ac191832f050e 0x139c32e4287814a)))) (q (q (q (w 0x54c14383828577 0xa1e0d58c73014a 0xcf418d42f997be 0x139c14f80dd134e) (w 0xbee033830b0036 0xbec32e82f315ad 0x294197832305f2 0x6ac63981ab050e)) (q (w 0x2960d5815302f2 0x5e60ca865f0e71 0x6ca143c0310149 0xb454342f990ba) (w 0x6ca17dc01109ce 0x2b9c18cc06f124a 0x6c14f82fb0cba 0xa1c0d5875f017e))) (q (q (w 0x197218dc323014a 0x303c00d82f305f6 0x29419781ab0636 0x13fa052c323050e) (w 0x8607984670042 0x2960a98c790149 0x29605281ab0155 0x19a4143c06f0d19)) (q (w 0x4421683eb1352 0x8fc12f893285e7 0x1bb212fc0a50802 0x97c01342fb8272) (w 0xc6e5e4815a84bf 0x1a62191c25f17bd 0xc8c302842b105a 0x29412f84010f16))))))) (q (q (q (q (q (q (w 0x97e01384eb0afa 0xe1c599823b01c9 0x1272072c3110626 0x8ee033832b0aba) (w 0x2f7a088c11100c5 0xcac24e817d136e 0x139c0d987810222 0x8da191c1330652)) (q (w 0x13e41fe842d03aa 0x4cc36c82570b96 0xc43be87870e2e 0x2c191865d08ce) (w 0x1e3c3c080630032 0x1e020eac0a504be 0x1d7c32e878f0042 0x1e3c19181d5017e))) (q (q (w 0x1b9a010c25f014a 0x85445e82690e92 0xcf409c857f00c6 0x75609c86ed0dc2) (w 0x4e40a98bd915b9 0x75401881390dc2 0x756010825f014a 0x8de06e80f30575)) (q (w 0x75415386d71282 0x8409c8341067a 0x3941c6402184be 0x146430341d58c06) (w 0x26dc18b42a790ce 0xc8e1f083168577 0x2212192c4a10a65 0x140a191c51b0646)))) (q (q (q (w 0x29fc648432f92d2 0xaee28d82ba8663 0x68613982f90341 0x82e105846305ed) (w 0x1e3c20981110f01 0x9a40a642738652 0x53628d87490a22 0x13f443c88f7096d)) (q (w 0x256c0a687890a02 0x56c34585bb07da 0xeb41be81610102 0xc43be82730cba) (w 0x19142e4414d8f0e 0x256c17a84fd0376 0xcc40ad868b0b76 0x9cc32e83ad029a))) (q (q (w 0x54c3c787870efa 0xaec603414d8062 0xbd619482ba84e7 0x31cc03182150929) (w 0x16dc31d827305ea 0x300a139c32902b6 0xca413980810576 0x9ce1be81610062)) (q (w 0xaee360833b0719 0x1d2460384ff18e5 0x180c31d82bb04d2 0xdf40b0815b0b6e) (w 0x85403142bb8cba 0x9a40f18265117a 0x2043e48c030e92 0xdf40b082730576))))) (q (q (q (q (w 0x840a681530062 0x104a132c0a504be 0x1ee40f187c90222 0x41c1be81610f96) (w 0x41e01881530652 0x2034088c7b91921 0x5843e5824484e7 0x41c32e827306fa)) (q (w 0x9ce0ad85b70c76 0xc413981110f89 0x16dc47981d48223 0x220c1a241d58b7a) (w 0xaac1ab8207175a 0x3ac03f85e7034e 0xc4418981d502b2 0x78c06b82150e66))) (q (q (w 0x1c8c1be816104ea 0x1f243e287c10f7a 0x41c32e81111926 0x15fc0a9803105ca) (w 0x840528265029a 0x5b437640d784be 0x3cc19785bf020f 0x840ad82f50cba)) (q (w 0x2943a087f904be 0x35c3bb8c070f1e 0x93c15081608223 0x301c28d81110102) (w 0x7bc3b44111880a 0x10142ae813f0ede 0x8ec32e85bb0c62 0x29412f85b70c06)))) (q (q (q (w 0x31cc07981ee829b 0x19740a68c2d181e 0x16dc31886030476 0x53612f80a50b76) (w 0x4fc0b6c2f50cb9 0x756202825f014a 0x1274607832b0181 0x5340ac81d50183)) (q (w 0x8412f80a50222 0xc8c4b9411181ae 0x75660387c9029b 0xb9a0a6c14d05ad) (w 0x53400d8c0f053e 0x97c0ea823b0cba 0x24a409f414d814a 0x3040eac2f50cba))) (q (q (w 0x16dc0ac815b00de 0x294088814d0c06 0x30606b802104be 0x139c06e832f1761) (w 0x44660a80670616 0x2b620a6c0c11829 0x16fc197420783de 0x53410387810ed2)) (q (w 0x4fc0ac85bb0c62 0x29420281110cba 0x30412f80d70042 0x1d043fc81068223) (w 0x5360378c52820f 0x19744e681070fcd 0x1e3c3bb87c90816 0x150c11986be820f)))))) (q (q (q (q (q (w 0x1df419780dd01c6 0x8ee033840b0616 0x1df4140813f065d 0xb4413d413f8eca) (w 0x172c5bc8201071e 0x1c5c3af80bf0f16 0x180c2dd88350f06 0x13fc3b4424f8b6e)) (q (w 0x5642db863b04cb 0x9cc185832e84e7 0x97c0528159049e 0x170418d424f89f2) (w 0x3cc3b484ff0c86 0x8ec32e813f049e 0x35c0108111020e 0x1972060c0c104be))) (q (q (w 0xcac14f830b0b26 0x1274603801b181e 0x29401080d70182 0x208c0d9402184be) (w 0x2c82060c3f50a36 0x27ba06bc1590266 0x4e436d41079792 0x34432e41118ef2)) (q (w 0x58404082f502b6 0x44405287a506fa 0x34612f80210f26 0x16ec31881ef02d9) (w 0x44406881d502b2 0xbc052879d0f4a 0x843c9879704be 0x29601087971632)))) (q (q (q (w 0x294068c02f1251 0x84055802104be 0x273c0488c848043 0x29620684110756) (w 0x860a98c790041 0x4462f0820f05a9 0x4fe183827f071d 0x1afa03ec07d01dd)) (q (w 0x3cc56b40ef87be 0x756032802082db 0xca41f283a719b5 0x93e1f68ba08477) (w 0xca41f283a719b1 0x9ce2908a5884bf 0x8cc057c0af08b5 0x9c2b28bde84f7))) (q (q (w 0x8dc13fc4eb0afa 0xaae0048c728543 0x15cc12e833f05e1 0x5842bf82ab074a) (w 0xb4c14a82ae8577 0x107c1d2878b0842 0x197214ac3710656 0xaec3c082950642)) (q (w 0x16dc2cf85dd0c76 0x253c04085bb0b7a 0xa8413f837302c2 0x1140ec80c2852b) (w 0x10b4180811b031e 0x2b744c08c7b125e 0x6cc2338a31037a 0x2a4195865d0112))))) (q (q (q (q (w 0x1f243dd8c03074a 0xdc413f82a1052a 0xf5c061c06502a6 0x2a44f2411b86e2) (w 0x46c3b28769181e 0x672054c3710186 0x25cc1e540c38346 0x4465a80c3155e)) (q (w 0x3cc32e83c31196 0x2a2061c0a901ba 0x211c06b411b8882 0x53c1fa84ff01af) (w 0x19742758c6b004e 0x19405480c30236 0x13d2061c37107ae 0x2a41b88c0f06e6))) (q (q (w 0x2f4434b411b8186 0x15fc004414f8856 0x15fc27a82aa8013 0x67606180a9031f) (w 0x6741b1831913dd 0x46c32e80a906e6 0x260048c728237 0x30c1b8832b074a)) (q (w 0x1bc65c419d8236 0x117c24a88cb0c86 0xca44cc80dd03f6 0x7640ce878083b3) (w 0x19406180a90236 0x13fc23380d68153 0x1d5c13340c387ea 0x7fc3c040d789be)))) (q (q (q (w 0x2a42be811b82a6 0x48e09187e0833b 0x63e0ce8373031d 0x5541a083430bdd) (w 0x76600f851301e6 0x152c0af833f075d 0x20460081e282bf 0x28c40de81d902be)) (q (w 0x155407981530366 0x63c054801f0a26 0x67400483a502c2 0x35a0c7c37306e2) (w 0x46c05440d7874a 0x9b415b40a9831e 0x5f461f411b84e2 0x46e08d8862831f))) (q (q (w 0x1ffa0cdc19b0535 0x221a0c7cc97031e 0x13e41ff818f0102 0x1f043188206831f) (w 0x27bc64b85bb1006 0xbc42698652833b 0x1f045c787c90336 0x674040807b03ea)) (q (w 0x30c17d419d82a6 0x1940c7865d033a 0x8dc1a081390266 0x15f409e813b0686) (w 0x24a40f1413989f2 0x1f7c64b813b80de 0xd041a182370272 0x8da09cc57d02a6)))))))) (q (q (q (q (q (q (w 0x107c5c7413d8afa 0x1ef408d418f990e 0x1dc0fa833f0f82 0x57c178808100f6) (w 0x167c0a9818f0237 0x5642de85dd0b76 0x2e3a0c7c57d0816 0x54c08d8b67040e)) (q (w 0x17742dd86310b3e 0x57a08dc1590b7a 0x200c5b384bd029a 0x46c30280c3092e) (w 0x1940b0818f0cba 0x46e0ac85bb12b6 0x1ec03b82a50335 0x20940af82f10972))) (q (q (w 0x15f43ef87e31576 0x16ec2cf895b0236 0xdc409c813d02b2 0xdcc0b0800909f2) (w 0x29208dc0650152 0xfd427f863b0c9e 0x1a5c4e380a58022 0x1ddc033865d0856)) (q (w 0x46c3b787690ee6 0x2a41b8857d00ca 0x325c476411b8012 0x2a40a9837302c2) (w 0x155400f851301e6 0xd0408d815506e2 0x2a437241398686 0x20449486dc827b)))) (q (q (q (w 0x4f40e1815f00de 0x7c28980f302de 0x58409c83710aaa 0x4f6004811b06e6) (w 0x4f455d813b02bd 0x3cc09c837302c2 0x46c00f85130aaa 0x2a40a983710012)) (q (w 0xfe01f894c8237 0x2dd209cc15302ed 0xa441458c050a6e 0x15f428d823d0e92) (w 0x46e08d800906e6 0xbc417782c50175 0x13e02781c300f6 0x1e04200860517bd))) (q (q (w 0x4ee08d80a906e6 0x4ec1b882370ebd 0x1004302413b8236 0x195c0998c94827b) (w 0x125c32e84b902fa 0x5720a6c6050186 0x17042fa8159009e 0x1e0409e814c82ab)) (q (w 0x5840e180650f1e 0x4ec5ef814d8f0e 0x1e3c3c584d30f02 0xdc43af837300ca) (w 0x4ee054811b0f0e 0x3cc0aa86430641 0x1274013832b0cba 0x1e1c1b981610276))))) (q (q (q (q (w 0xdc408d875f0152 0x1e040a981ff00ca 0x4e432e413b8236 0x46c1b8875f01e6) (w 0x4e60548373027a 0x283c34c894912a5 0x70c09c814d09a2 0x2a43c3837302c2)) (q (w 0x4ec08d83710ebe 0x1004142823e8273 0x1ae4021813d80ca 0x37407980e30cba) (w 0x4ec1b8875f0152 0x1415640438236 0x174c2f182f10426 0xc342dd85950b3e))) (q (q (w 0x253c21f822f060a 0x70c53f8bb7114e 0x10c09e837302c2 0x1e0c0a981390efa) (w 0x1d7c05487870e2e 0x46c032878f06e2 0x54c0ff84f90276 0x27b2002c11b0f02)) (q (w 0x5840aa863706c6 0x194638878706e6 0x9c195865d01e6 0x1d7c0548005093a) (w 0x612021c3710236 0x1df40f7863702aa 0x1e3c3c087870086 0xcac32e80f300ca)))) (q (q (q (w 0x2a4002849d004e 0x7fc1b8811b0ebe 0x160a9811b0f02 0x2441f5840113e1) (w 0xfd44a689291662 0x29449b40438022 0x1c1c060865d0e16 0x1c3c0ee8b4b0816)) (q (w 0x1c0403280051812 0x2b92048c00506ea 0xdd40ee40a9800a 0x10d4084411b800a) (w 0x139c0808c208213 0x2d0c1c985368273 0xdd4002851b0e92 0x3022054c3750152))) (q (q (w 0x46c0548375000a 0x26c30240918122 0xafc1a5409b87ea 0x46e269891a8153) (w 0x4ee06584d30d95 0x262209ec1dd1695 0x94c0ed414d8346 0x276129809c82a7)) (q (w 0x266a0acc25311fd 0x94c519415f84a6 0x5be12984c682c3 0x18120bbc253047d) (w 0x94c11e417d84a6 0x1ae129806a831f 0x49204cc2530131 0x94c27a412584a6)))))) (q (q (q (q (w 0x35e12980d68337 0x2cda0cec01f0a25 0x6cc02e80c50876 0x1ac442a80430296) (w 0x440c281c31236 0x1c3c38584d3033a 0x24400287010e0e 0x10e002870115d2)) (q (w 0x19402180130121 0xdd400286f70012 0x146048005027a 0x1415c400986ea) (w 0x13fa002c00906e2 0x2f3433d863f0c8e 0x1c04172840b003a 0x1c1c26980050df2))) (q (q (w 0x84387870b03ba 0x843808ae9000a 0x840ee4009800a 0x191c3804013800a) (w 0x13fc00e40438df2 0x18fc38082f500bb 0x4c021855d0c16 0x1c3c37c82e50012)) (q (w 0x26a004c0050042 0xeac46e40138802 0x4e00980088087 0xd2048c0051595) (w 0x5dc65440138026 0x4e00484010026 0xd620580a50039 0x1de204dcca90011)))) (q (q (q (w 0x1417280bf054e 0x2960e1878f09a6 0x1dfc488886d109d 0x70c052801f0316) (w 0x1de405f84d30136 0x1e043c3878b0f1e 0x4c002802105ca 0x14068401f880a)) (q (w 0x102c02e40c58026 0xb94433860b0c7e 0x25c49440d18616 0x34402680110cc6) (w 0x26c06280090026 0x2aec5e487ea812f 0xc2c17280970fc6 0x213a04bc09b018a))) (q (q (w 0x134c0e1808f18a6 0xc2c00282e302fe 0x23e0ce8467191a 0x12e41ac82510cad) (w 0x9d40be84970dc2 0x1f7c3f18abb104a 0xc2c04d8097011e 0x31400f800905ca)) (w 0x11f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(2,1581242),(3,1072086299564918101250582765585),(4,9150643532928690405431),(7,98967590600839),(8,1695883),(9,9150643532928690053175),(10,1080962878159519856),(11,14161666199),(13,1917106),(14,14362787926),(15,614090803705731150470168657975),(16,136352328269855),(17,1022662088029581465168818470943),(18,1103511116825542770),(19,1917043),(20,14429347855),(21,1017931725836279922),(22,13892771975),(23,1058451475145834560),(24,1695927),(26,319899822453051930635319680836431027904544),(27,1121515066619011186),(31,71032029548008154830471199),(33,13208765039629923311654),(35,9187428918740993122419),(37,963870386419859479),(38,16107331696),(39,51509897286393485911977136659542229007),(40,747805852612901954708832616486),(43,968358042658750560),(44,9150666051479267647654),(46,12987471698275460718624),(47,11437499269896189689875),(49,1035928528602734689),(50,2039994),(51,118209714733110),(52,136903627546777),(53,8523413693780991590447),(56,16174653495),(57,7637668203529170501777),(58,19647110820264355939172366),(62,10551893424771143294983),(63,14942074387581001416719),(65,136903560462450),(66,74051170959814380025741344),(68,129208120189042),(70,14564319347),(71,614090803705731150470169174071),(72,131955221282880),(73,1042382087327481035551121268758),(74,136355549880457),(76,38386042735230309766233806054984925231),(77,9150643532928689561646),(78,5829819724262903169071),(79,1058472920454586482),(80,65288783350142316842197135),(81,74961001739456568764407865),(82,5030498129858783713681421778673696),(83,720655664502882440),(84,73752813762583294704238706),(85,128655746875456),(86,136903694557298),(87,127008090284182),(88,132506654990505),(89,708186330525489717430808944659),(90,71946777681972486200700469567958466566),(92,9150449851754554531870),(93,34456525915544701768908806),(94,16712016103),(95,9150449853955188408377),(96,16175161551),(97,581894384839842749094849404950),(98,74962071821763378552504375),(99,8671010164365583343730),(101,93696215596118192817561625),(102,299607786041985620508739362830),(105,136899600736370),(107,72846451641938078321229871),(108,11437526309087280939033),(111,113647623771502378138214455),(112,4132543599405718667321),(114,61146942257474661218891827075759939618),(119,1121515618051932184),(123,9150666030035837517881),(125,15704997916),(126,8486470661086244921458),(129,614090803521047506708350033967),(131,86446867004453584793501727),(132,118761685459091),(133,23878683261842329021177881),(135,19442231328228242143259605249863049250),(136,1072086299564922611997035716622),(138,31133418915283602346598425),(139,963870386419859607),(140,1080982120619196528),(141,36574175471421784959795225),(142,74960485185573317101117504),(143,4868288383928698420825368641749024),(144,29319698144463384547164185),(145,15704342561),(146,4868347812306426788837842311569440),(147,124807254859944),(149,6937178365188563638535128731017271),(150,8892371093252044406898),(152,465521978768795551508016021619),(156,7140022271288355742504170071793696),(157,6288141234294520544311937390272559),(159,11806425149669825126432),(162,6288161053426657768778425201737759),(166,9150666051473898553478),(167,69823103854520707394052150),(168,136901546942578),(169,1035927981128998959),(170,8782565639842110285384908540207126),(171,14508844018487257410486286),(172,1035929631335964719),(175,7637843851061799026735),(176,8560329705972183662639),(177,247603725516224686323537100806),(180,846820507706706249576388157522),(181,70726624996401047004192790),(182,8855364996965219950615),(183,8523413684433464639535),(184,1400686012351053880),(185,4464630033124864286745),(186,115462613713011),(188,11142914320168420458531),(189,12886147105),(190,1058470171139063855),(192,264949393471234821048244518918),(193,968389382498361479),(195,127247965455200005283831830),(196,136904701575282),(199,1085496717980680239),(200,1058472920454709362),(204,247723820377620494),(205,8671010159969348501551),(206,704545),(207,94018043199622),(208,68312057373062903127687282),(209,124804368777350),(210,7261870192064704909931283600498710),(211,14905419600110310195234),(212,92918531571846),(213,9150643533478849101855),(214,1823976541990764550),(215,127243907144476693860114454),(217,200),(219,8892371093803075444918),(220,1932160251974828183),(221,194621209395299),(223,86743637538542289527496718),(226,255045873156951779398740230154),(227,10589363421503380185110),(228,10847144912192706764806),(229,71032915243979706371031154),(230,132506922688573),(231,15772475599),(233,4784070647042639330752900292227786498428289034),(234,12886425631),(235,86441110935733452277014553),(238,102265185525790),(239,108202698242195238399959087),(241,927828391099752463),(243,124528251809362770246688800),(244,2028401908288117789427740214116358),(245,41210936217151951820151936521968410656),(246,963883580156223566),(247,103367622153040725921095702),(250,8855364983772758269967),(252,7626800098753644282063944331755574),(256,11806461178467179749408),(257,1058472919313989746),(261,20106865596146974883079740194027552774),(262,15704997921),(263,166029410197518),(264,1121528264315601077),(265,10994736881380184383498),(266,6862796847897752903769),(267,72846303788738666543308830),(269,792356587177400500631468638240),(270,136903627317395),(271,106394622792125094088597536),(273,1121525514999611506),(274,136904365981810),(275,134152969150578),(276,124259243802738),(277,15704998003),(278,136352327729185),(281,14564384921),(284,7969808679346279465096),(285,1121528812796493938),(288,1916979),(290,12987588758330063642656),(291,105565598990369),(292,136905372786861),(293,1121515068297052238),(294,129206173802666),(295,12323339315397743992863),(299,15089589791726120427526),(303,1121522765482541170),(304,8892371094353368023154),(305,411077715827796721407849408258558233034758),(306,12987327549549998161952),(313,8892398096707329785910),(315,71032915262005098922950770),(316,963881381267652723),(317,127008022667414),(318,837756952268292154),(320,9150512907648506642489),(321,127008157278374),(323,127007485648911),(324,26296202859673312393682958),(326,10604142625),(327,1053955575052951699),(331,864778550032515136),(332,124528251295933721028591641),(334,31435871654542306642878486),(340,97024819964834275916177430),(343,16175128752),(344,14351814606019314769930),(345,102816485367922),(346,36573585103541737923993632),(350,102816350888050),(352,819754100241612915),(355,8855473096552094556231),(356,8486322015906839584791),(358,7084369466306188484638),(359,1080967826968477808),(361,128655343878160),(362,8782530966035846037480816169443342),(363,6490985164274471613622610211487776),(364,136903291977842),(365,1121515066552057970),(366,136903627571369),(367,136903627571381),(368,15705006227),(369,126456722931745),(372,14429659271),(377,314455969622270158784920216783069462650902),(378,9150670557278186954866),(382,2398324453952106733582),(383,2398328957002448101393),(394,8782530970267713599941270992846879),(395,1117025214578606280),(398,15705006261),(399,1062978720179241074),(400,12987624822859532550176),(401,1117025214511497415),(402,1085495065626173585),(403,10994750418568285085706),(404,14430134386),(405,1017931725769457778),(406,7932964726946336424000),(410,103366957998188231465033759),(421,134155586650226),(426,2271889873847502041422045460684834),(429,124528251295934270784405529),(432,136904768397465),(436,20106906193156853304402915175497547814),(458,134154512908402),(459,1085494517279801513),(466,129208120270962),(467,16711885015),(468,16175161561),(472,842271545871089778),(473,12027736546106405347334),(474,950359589014364275),(479,36574175444388092030746649),(480,118210990121095),(482,118211392708743),(486,124808731189362),(488,569514684466311547505743290383),(490,10552379826725038841878),(491,102266796138550),(493,61146921975065661993044060364001869858),(495,16711884953),(498,16712114290),(501,14161174642),(505,134704335839346),(508,16175161393),(510,1053957775351300234),(511,118211057238130),(512,15436898419),(515,111063224967282),(517,129207046365298),(521,14430126230),(524,98968060395688),(530,1121520564580032626),(531,68311208710241123220471862),(532,7637861873705840361526),(537,136904365719666),(539,118761685311602),(540,134155586953330),(541,15772360911),(543,14206428078128464511811598),(545,849263441162063704976221536281),(547,15503843527),(554,98967590625448),(562,968389930576674995),(567,113812943544455),(568,136905036890226),(570,8560262145931733958791),(571,1117022462577901683),(573,74962256307208068395270259),(577,136904768422002),(580,1117010919181975702),(588,1121511768487010418),(590,15705358563),(591,14430101703),(592,1085466478256726161),(593,124257364779122),(595,127008090284146),(596,136903694680178),(597,1121498023584948377),(605,31435871654537908059422734),(607,1121525515335155826),(613,98967590600871),(618,136353804386393),(620,1099007517198532722),(627,14429634674),(632,1117024664621465768),(633,9187559539073642471538),(639,1585333595798167584),(654,136904768684146),(657,1058473471284396146),(662,136904701567183),(668,130568453148416927244681254),(669,115461405950066),(673,118761685434482),(676,8634044613675988369522),(677,16624574865262352122691598),(679,119309226369078),(682,12214255649),(684,136905372311666),(685,279798327561762288056119066655),(686,96722957958226299228446752),(688,16175169767),(690,16175161575),(697,15503999015),(714,14315123789751604543522),(719,3449143),(720,113262583201825),(721,3514655),(724,1945621565987807264),(726,3449113),(729,247606446115881701997610811420),(731,3383583),(735,1116998272918749241),(736,3547423),(739,217710953578554),(741,224308023345210),(743,3186983),(745,3186987),(747,19647258394225192691089440),(750,3481903),(756,65289410679054060817121415),(760,7416383835288028430476),(762,3547447),(767,108202661326189092844003375),(774,3547457),(775,136905372278929),(777,1121528809910419486),(785,3481935),(786,3514703),(789,15237406969485557424159),(791,3383639),(792,3449175),(794,3514711),(796,711649014735487006),(799,3514721),(800,3252579),(807,3383655),(815,11142342363015744405542),(817,1080944184179867760),(820,864771402066083904),(823,222109201236019),(834,13097638680886774136866),(837,23879015370781403396653070),(839,16712081624),(842,1121523315305160857),(866,34154552728566677006180377),(873,129206509101195),(888,1121530461996646552),(910,80273610948704),(915,1072087206259336866963938205728),(921,299615645461891771489036132384),(923,72846488039968136470396960),(927,132506923581595),(932,16175161520),(942,1085496712611577990),(1004,36572404367797585294180384),(1013,34154552733070276633559054),(1034,1080969473349263407),(1035,8486466157489234174016),(1036,136355549659256),(1038,2398324455051618361358),(1042,1117019159009239136),(1048,2941215),(1050,3449209),(1052,299616552525263421529146122272),(1055,7600878300365559554063),(1057,3383599),(1063,36573843430029008950460454),(1069,127008023109834),(1073,11142297321521979711530),(1074,34156139369243293977493518),(1075,11806425149669892284448),(1076,1116998272919207993),(1077,1080969471201878075),(1083,11437526296992653131814),(1084,14508844018487257410519054),(1090,16175161576),(1095,132506923581642),(1096,19647258394216945615552526),(1098,1531950),(1099,176478126538784),(1101,3383607),(1102,36574286156372784414244886),(1103,1445722008624758840),(1104,11843201539279130247199),(1105,2398324453952576544793),(1106,2810167),(1107,195611453197918226425913270294),(1108,2810143),(1110,2547999),(1111,1292563332980850710),(1114,1117010367546597430),(1115,2892119),(1123,19647258394225192422604814),(1131,13577312604388730609711),(1134,13208413754460270542886),(1135,19647110820264355939139598),(1138,1466517),(1140,14508844000472858901004302),(1145,3481969),(1146,12175360053685615419402),(1150,1116998273120780461),(1162,16175169585),(1163,9150639008432972570679),(1164,19647258394225192691040270),(1166,1116976274834137143),(1168,1085496717980688557),(1169,13208332681418425950255),(1172,15772278926),(1175,16107815056),(1177,132506923581610),(1181,118211057508499),(1182,118211393175753),(1183,1445686270402904086),(1190,129206710821018),(1191,10551893420373096783894),(1197,3449191),(1201,532377693136060106355676102720),(1206,1040450275608043655),(1209,15772278982),(1210,927841585306451985),(1211,1585320400987095065),(1212,136905573990569),(1213,11437274089914821189654),(1215,1080982122229792827),(1219,13893156879),(1222,16926990841650492131688462),(1232,6715326495144419672203),(1234,136903694655641),(1238,74962256293707713464123530),(1240,118761685434439),(1242,819734304602726454),(1243,1085496717242679497),(1250,8597218685024632193230),(1252,100063142076470),(1254,10551929453568162258970),(1262,26297162157928485549760526),(1264,129206710657163),(1265,11437373169657520209951),(1268,8855301933373747224606),(1269,96718234826095207838384153),(1270,846837432704650965130858979350),(1271,10551929453568162258958),(1274,118211593429015),(1275,118211594018951),(1276,3579064702805016444957),(1278,1080981568514555993),(1285,132506990485703),(1286,279794095989347741577211330592),(1292,1080977172481187894),(1295,118761685377159),(1296,8855365002462174257199),(1300,289712427268365146958739079202),(1301,1445681871819456526),(1302,136905372819687),(1304,127008761258150),(1317,12618009843414642122777),(1319,16175161449),(1324,819754099772031030),(1326,1058472370833637583),(1327,927847083938684992),(1334,136905372827817),(1336,129207784562827),(1340,7637771781922016583734),(1346,571996609764109550677863374870),(1347,98416425255046),(1349,8486470663288824971398),(1356,127007485845639),(1361,129207784562858),(1363,11031603344631304355874),(1371,10671095862),(1373,1035927976296177703),(1374,1040450824827379878),(1377,113262583488576),(1378,927828394320977935),(1379,105560700215360),(1380,12617969311018801094687),(1381,131955221332032),(1383,86869002543134),(1384,113260301787166),(1387,131955221250102),(1393,596758430023459518457370312736),(1394,131955221053470),(1395,26296202859679909463449614),(1398,58034933307068459888246920),(1400,7600923336362504347663),(1402,747778050492341194612722188326),(1404,105563720712225),(1405,810742502202261534),(1407,864790096045736000),(1417,129207784399021),(1421,65289927304997658451706002),(1422,891799597302013967),(1424,61056435924611024069853206),(1436,136905036882101),(1438,136905372410025),(1443,134156593750204),(1445,1058472916629209118),(1451,240186664156269352916145717279),(1455,9150666051479267508390),(1456,132506654679185),(1458,132504641413265),(1459,9150620988537844391975),(1461,1053967120931905690),(1462,15772278919),(1463,16174678189),(1464,6715326496793754263686),(1472,132506654736553),(1473,8486430102296889712670),(1479,8486430115490425069607),(1481,968372336846889098),(1488,12322780866295170981919),(1489,100949106358957323512569887),(1490,11437373169657520111647),(1494,11806425149670160719904),(1499,23878056036510077672480790),(1500,2398328957001978265617),(1504,279794095952431733781381193750),(1510,113643491624268673533354039),(1511,9150512902143969075257),(1513,129206509420559),(1514,1121530463808970936),(1519,1080977172749623354),(1527,7600716159789227188321),(1537,128656686399566),(1539,136355146842232),(1540,128655343992862),(1543,128655344189494),(1544,1058457524204880006),(1546,136355548954703),(1553,9150422813660022513722),(1557,131957100331120),(1558,128658297012326),(1567,1035941171577012321),(1581,128655343943704),(1585,8486466127797655748697),(1588,1117024663345430617),(1592,1117010367815032890),(1593,15704997984),(1596,12886196257),(1597,16926990787607296603275286),(1600,11806425149670160793647),(1601,594273485621062148359516176431),(1603,8855473083357954695207),(1604,4178651795082777512440015679045646),(1606,131948912058401),(1608,1499182),(1613,1044953874698936455),(1615,4665484102188652763256395961466894),(1616,34230825868731988208249214549339930655),(1620,1302574),(1637,1860035030454681622),(1640,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd641d58bd3118d 0x195c24b86ed097a 0x203413a872702fa 0x200c04d8b67045a) (w 0x1400f80c5011e 0xcfc506401f85ca 0x9d40e180a510c6 0x23e43386031086)) (q (w 0x26c00f8013187e 0x25fc0868412812f 0x31602686630f16 0x1ffc09d88a50255) (w 0xec0c680a681a3 0x213c497808701a2 0x854062801d075a 0x1ffc026830b0cc6))) (q (q (w 0xee3e282e5190e 0xffc43582b50039 0x1e2c01d814307f6 0xc2c0048005012e) (w 0x26c00f80130122 0x23c3f1403b85ca 0x244185803b0fbe 0xee04d801f0026)) (q (w 0x3204043c33910ed 0xeb430685f50efa 0x70c5e6884f0cfa 0x25e233830b09a6) (w 0x3232053c00505c5 0x67404880a7012e 0x25e00f809b0076 0x3b407a80790415)))) (q (q (q (w 0xeb414e84bb109e 0x2aec3dd882504ea 0x1cac3ed87df0fc6 0x674048830b012e) (w 0x26c00f82e50076 0x13fa00fc01f1032 0x17fc32a803b8c7e 0x3043c982f5003a)) (q (w 0x143ce87a50f2e 0x63c24b801305ca 0x7a03cc01f0136 0x4c17a40918182) (w 0x17fc3dd4097803e 0x25c00e8ae30fbe 0xc2c301864f0122 0x125c28d82e50aba))) (q (q (w 0x1e400f809b031e 0x1c9c32b85fe812f 0x1d2417a8269003a 0x1e3c40180c10f92) (w 0x4c1728079012e 0x7c04d818f092e 0xa5c1f4803880f3 0x2214191831702a6)) (q (w 0xbc3a4829302ca 0x10840f7869b01ba 0x1e4c2ff86550c6a 0x1e743d287970182) (w 0x4c00482e5000a 0x26c0c784970a36 0x1e40ce8167003e 0xe240e6856a8013))))) (q (q (q (q (w 0x195c327860d0cea 0x67413485a10bfe 0x119c05387490616 0x63c24b819d000a) (w 0x17d404383888027 0x1d2432b82690c1a 0x1f7c55d87bb0bfe 0xc2c04880130f02)) (q (w 0x26c0c7849705ca 0x2403c819d003e 0x260028079045a 0x193c17789f51245) (w 0x14e2009c1c31136 0x7e26988670c1a 0x1bda03cc2dd15fd 0x118407040879952))) (q (q (w 0x2603280088123 0x2400281ab03b9 0x216c00e40979952 0x107c3be84ff07ea) (w 0x182c31f878f0f02 0x1de405f878b10ce 0x14004809705ca 0x1412340978afa)) (q (w 0x2204bc57d012e 0x2a1204bc0970aca 0x72c61186b908a2 0x64406380dd0202) (w 0x140d58b4b05ca 0x1e3c0048097074a 0x6ac6548b4a8137 0x29e04b8009000a)))) (q (q (q (w 0x2a6436980d50351 0x154c0b084d90696 0x2f342b5877d09a2 0x746388835083e) (w 0x1e04433809b0c0e 0x2d2c3bc80bf0f16 0x63c17280050356 0x2404b83a5014e)) (q (w 0x64406380988137 0x2b2a04cc3a5013e 0x29c1d2818f0336 0x3160048097000a) (w 0x283419c833f0bad 0xec2f940c784ea 0xce4042834a8077 0x31a401d8877053e))) (q (q (w 0x28c40de80c70fc6 0x741d2818f0366 0x6ac5a580a70132 0xb940048097000a) (w 0x216062830b0136 0x20343c78573018d 0x2404b83a5031e 0x26600287a5014e)) (q (w 0x1f9c04c819b0145 0x63c0028085101a 0x2404b80a7074a 0x7cc0b0408585ca) (w 0x2561d280950a46 0x8e447e81f10995 0x6e42f94099825e 0x3fc17781cb02de)))))) (q (q (q (q (q (w 0x6f404c80dd01f2 0x59c00281ab1696 0xe940c78095010a 0xb940048097014e) (w 0x3e401280a88133 0x2d7c02c81b1025e 0x140d58b4b0132 0x63c04a808502ce)) (q (w 0x2404b80a7074a 0x14185817b05ca 0x25c00480850112 0x214002822d018a) (w 0x961ef89a48013 0x1661ef80bd0aed 0x9e2004c0650011 0x145c1ed400d801a))) (q (q (w 0x201413a821a810b 0x256004822a8113 0x140328021010d 0x4431e8138810f) (w 0x139c06e8b93030e 0x24603801b012a 0x9f4039409780ca 0x10ac62d86991532)) (q (w 0x7406e80e717be 0x1e1c3038097030e 0x2fc05286f710ce 0x2417280210f1e) (w 0x143bc878b010e 0x91c03280950f02 0x23c6544087800a 0x30b4604830b0246)))) (q (q (q (w 0x2ac6038c2b0afe 0x8404a80870012 0x5044d6408f800a 0x10ac62d82d300e6) (w 0x61c00880dd01ce 0x22420f86071806 0x48c04b801d1952 0x30ac2bf8c090616)) (q (w 0x23c0558c0718e6 0x2417280050042 0x1ce0328095010e 0x21e00280090155) (w 0x1401080091811 0x21da047cca90113 0xcac0e1801d0076 0x21c172849d185a))) (q (q (w 0xa7c1158c73011e 0x21a01dc0090036 0x5ac62d408f856a 0x22427380dd0202) (w 0x1ca044c0090456 0x18fc1904073855e 0x1cc134838f0c16 0x74043830b010e)) (q (w 0x31cc01d808905ca 0x7404783590012 0xb9463980fb0112 0x2460380870012) (w 0xec004820c8077 0x82413588628013 0x1ce296823a8077 0x2e940de82830365))))) (q (q (q (q (w 0x137424183010a3a 0x1ce1728073003a 0x1bd2004c0650011 0x1401080091922) (w 0x303a043c0651952 0x241eb40898012 0x1da401a89b4811f 0x23c00487770aaa)) (q (w 0xc400487730ede 0x1bd201ac0310112 0x1401080090062 0x240608c0e8063) (w 0xd6018837f006a 0xd4043808f0335 0xd41bf8030806b 0x194018837f0112))) (q (q (w 0x140ea8ae48063 0x2450c40358062 0x2adc01a837f0062 0x7aa018c0350012) (w 0x2d2c6044035883e 0x2e8c567408783ba 0x25626888d68113 0x1c04031821513f1)) (q (w 0x774604874904d2 0x2437a870f0062 0x1bdc37c86d106b2 0x8404380050042) (w 0x9243094021800a 0x86032802080c7 0x21e010837f011d 0x303c3a4826913f1)))) (q (q (q (w 0x1da40188067116a 0x143b086d706b2 0xdfc04380090ebe 0xcdc002c0650042) (w 0x861b780048013 0x12018c41f0b7d 0xd9400240658566 0x23e10c8004810f)) (q (w 0x1204bc2210009 0x52400240998762 0x28e0a380048137 0x84a052c3510009) (w 0xddc00240a78012 0x2ae44a80048153 0x1205fc37b0009 0xd3c00240c5869a))) (q (q (w 0x3461a38004818f 0x1206ac3490009 0xd9c00240e1857a 0x3b600485c681cf) (w 0x1207ac0090b95 0x109400240f9880e 0x3fe213800481f7 0x12080cb390009)) (q (w 0x24028410d93c2 0x48e24c800480a3 0x16ca095c4a30009 0x2405d412f8012) (w 0x4e614780048177 0x12093c1270009 0x2484002413b9626 0x5060048442827b))))))) (q (q (q (q (q (q (w 0x120a1c31d0009 0x89c002402b8056 0x5261708004828f 0x120a5c009064d) (w 0x2405a41539276 0x5861678004816b 0x1208cc1190009 0x4c4002416587aa)) (q (w 0x13e004804e800b 0x1f22004c00902a9 0x119c3878803066a 0x4c600e8169116a) (w 0x2e9405a807d0501 0x89205ac0f30bea 0x7e43b94155891a 0x1f603e816282cf))) (q (q (w 0x1dcc3d082011019 0x5160a2876882c7 0x26320b4c8a10715 0xc2c144417781ba) (w 0x5f61f5853a82f7 0x13540258b210205 0x67a0bfc153003a 0x5120c2c2790782)) (q (w 0x742cf86310262 0x47401a811e828b 0x67c0c283c510d2 0x25c10280ab02a6) (w 0x1be44ee8760806b 0x9d45158866823b 0x25cc18083ab023a 0x24a421d806f0142)))) (q (q (q (w 0x205c08e40a18156 0x4c208ec01d15e2 0x96441285db0c62 0x4c208fc27510ca) (w 0x47c0f1821f116e 0x33c0bf80a1023a 0xd400e82790192 0x1424249828d085a)) (q (w 0x2ac23b81b30a2e 0xd601080d5040a 0x6143f181730d95 0x203423b81b30a12) (w 0xd43858773009a 0x11ea01ac09701aa 0xd406a84770486 0x27450f800c806b))) (q (q (w 0x24bc0558929011a 0x25c01a84770a12 0xf42006c02701aa 0x9d432f825910c6) (w 0x8cc4d888dc806b 0x176c35d801d12b6 0x2bd406e80e301e6 0x1d8457881c3087e)) (q (w 0x2ac37c879d0f4a 0xa041858c14811b 0x210c3018867013b 0x2862008aa3006a) (w 0x156c48c866b01c9 0x1ddc3b2883f062a 0x284389876b0ede 0x9d42008aa309f2))))) (q (q (q (q (w 0xb340e183688143 0x28438386f50e1e 0x84551808d04ea 0x236200800d0156) (w 0x210c1a9860302c5 0x1340fa825d000a 0x84551808d190e 0x236200800d0156)) (q (w 0x340108aa31585 0x107c3ef40a18802 0xc2c3f58b8f0386 0xed420940c98156) (w 0x3cc1a9801d014a 0x2edc067c8c701ba 0x2a8c0648b670f92 0x47e05582750802))) (q (q (w 0x741408b570f75 0x47c01482550102 0x100400680211546 0x2ac0508275011a) (w 0x10040068aa315ae 0xb340e1801e811b 0x23438386f50e1e 0x7e05580210142)) (q (w 0x7428a82e91821 0x140bd86cb02c2 0x1e843e281f50216 0x1dcc643804d101a) (w 0x1004551801f0e16 0x9c00680210156 0x142006c02118f2 0x1aea00fc231154e)))) (q (q (q (w 0x10fc0d980e3008e 0x2ac0ba892900de 0x12ac16e4051804e 0x3cc35d808d803a) (w 0x144578843f01c6 0x34102808f15fe 0x1e740e186f9004e 0x14605580210ec2)) (q (w 0x6cc073804715fd 0xf7c10e8457000a 0x38c07986bb003a 0x1e2050c76101ba) (w 0x1504052811d01ce 0xc042cf82f1053e 0x2844a788a70b76 0x70c0288aa30f26))) (q (q (w 0x2ac37c879d0ec2 0x9c00680210802 0x92c24086be80a3 0x27bc03780811252) (w 0x6cc18082dd003a 0x210c2d1860310ce 0x70c43186c50bbe 0x1b1a03cc0ab04ea)) (q (w 0x1bc17e81b3008e 0x28601381751252 0xd7c09a813700f9 0x168c48c88790606) (w 0x177c040855b0dca 0x1fa405080350f82 0x11540f080790e62 0x340108205011e)))))) (q (q (q (q (q (w 0x2ac0288275004e 0x2ac06788e880f3 0x204077824a80fb 0x2ac13a86c500fa) (w 0x2e3c20f8aba80fb 0x100403c8aa300fa 0x144013800d0042 0x160c4bc40798156)) (q (w 0x1f601383f50a1a 0x69c00e80f10359 0x4dc05b835f05ba 0x55c36b83010596) (w 0x20fc2ad891910f2 0x29640f0807d0eca 0x342008205011e 0x2ac0288275004e))) (q (q (w 0x1e42a7876b0e26 0xeac47a8ba080fb 0x14c011845b0c3a 0x237c03a860301ba) (w 0xb74180827510ce 0x14e38980ab003a 0x2a8c050c9c90ec9 0x9c200807900fa)) (q (w 0x1bf41f6808880f3 0x11c00e894d0926 0x6cc18086b105ba 0x1894301886713d6) (w 0x218c57d85df1086 0x9c0068205011e 0x1bd4383805104ea 0x52a023c0ab00f2)))) (q (q (q (w 0x2b92028c235154e 0x9c03c80471546 0x3cc04640478802 0x7d4085843f0d96) (w 0x67c00a8b6d0f8a 0x341028097011e 0x1e8464387730e16 0x11c055804d0042)) (q (w 0x16141ef897880f3 0x584085850f0d96 0x1e455180a50f8a 0x34200804d0582) (w 0x2ac64387730e16 0x9c01080470f42 0xa8c18182ea801b 0x8463c800c808f))) (q (q (w 0x1e60108760801b 0x24cc28d80d508ed 0x115203ec0270802 0x4f4499851b14da) (w 0x34200807d004e 0x1b1c2688360801b 0x1344294407d91ae 0x4042af85170af2)) (q (w 0x1dac38980e50eee 0x3a402f40898602 0x236010879c80bf 0x114c0ab82c90039) (w 0x122c3e08a0b0102 0x223c06082050366 0x2ac499851b0752 0x19ac03e40cf8e0e))))) (q (q (q (q (w 0x1e7428b811105fa 0x1fa405580210202 0x2a8c064407d8ffe 0x180c4218259040a) (w 0x843ce830b10ce 0x1ffc055807d1006 0x20449487c080fb 0x1f206ac0ab00de)) (q (w 0x1f638380d5019e 0x1d243ff82750119 0x1f6055807d04d2 0x26dc16b8ba30039) (w 0x177c42186250c06 0xfb424588630042 0x30410281010366 0x2ac499851b111e))) (q (q (w 0x79c37c408d804e 0x81443180211086 0x2ac0468cd11266 0x1e92046c027036a) (w 0x8cc4d2845b0086 0x24f2021c7a10d76 0xc45e740cf87ea 0xc2c16f880d019e)) (q (w 0x6cc021838f0602 0x3cc4ad8603003a 0x176c42180dd01c6 0x70c12d88e90042) (w 0x92a018c0270156 0x1eec5ab828107be 0x1f143c986c50d7e 0x204494801d0042)))) (q (q (q (w 0x9c018806f0052 0x252018c0ab0386 0x1ac408083610a2e 0x1be43f589eb0172) (w 0x210c30186650042 0x1c2c05581c304b6 0x1bc4948ad08087 0x234018870b0086)) (q (w 0x1004006802700fa 0x10e3a480268063 0xfc4b9849f0039 0x1e843cb8a5f011b) (w 0x9436540958042 0x70c04687c50216 0xf140cf408d8156 0x198a067caa314e2))) (q (q (w 0x11f4022804908ea 0x42c45386cb0562 0x740d980cf0f8a 0x13c440680f702f6) (w 0x1fc40268595011a 0x9d4137826b0e72 0x70c0d882c3012a 0x2ac010881500fa)) (q (w 0x2044948a20808b 0x10c010804500de 0x2ac200800d004e 0x27a2021c03104d2) (w 0x9a402180210e92 0xc601380ab0062 0x271441a88b50acd 0x1ddc44285db09a2)))))))) (q (q (q (q (q (q (q (w 0x154c245883f04b2 0x304102810104d2 0x146c3a48b47111e 0x10e04380ab1266) (w 0x2dc09b835f0389 0x21e448c81570dae 0x1163b58aa3040a 0x11446380890fd5)) (q (w 0xb0c088866b15ae 0x20fa022c7730ed6 0x2ac03ec06f1252 0x8402287608113) (w 0x153c2bd80270156 0x23413a8078811b 0x153c02187730112 0x9c018876f0dea))) (q (q (w 0xa34055800d0802 0xc60d2844e801b 0x2a8a021c4010e7d 0x143a03cc401018e) (w 0x324181835f010a 0x219c5d68275040a 0x1ffc3ce86e5006a 0x16f42ee88f30156)) (q (w 0xb1a01ac5b70c06 0x150408e844f04ea 0xd40e1854b04b6 0x8403c80ab0332) (w 0x18c407984010e7e 0x27342de85dd0b76 0x2260068133003a 0x4fc023805f04c5)))) (q (q (q (w 0x1ef43918bad04ea 0x1ec0fa8af1171e 0x177430180890102 0x16ec2de85b70b3e) (w 0x4cc055801d139a 0x3439f802100f2 0xeac5d040478802 0x2ac1d3824b08a6)) (q (w 0x374119845880bf 0x3dc0858c7b0d96 0x2b1a03dc0ab0f42 0x2e841d5807b04ea) (w 0xfb4248805f1442 0x96c12e82050a2a 0x188c10780350386 0xa40ad85bd0bba))) (q (q (w 0x1e409980ab008e 0x1004006873f0042 0x197c00f8bac806b 0x2b4200fc275027e) (w 0x1cfc31c870b16da 0x100401a80a30136 0x2e8c0294035801a 0x14543bb8a5907da)) (q (w 0x2eb43b280e50276 0x19ac10286031546 0x11403a85b70c4e 0x10040ad82d510f2) (w 0x153c3b5871309f2 0x2ac3b982750ede 0x10c010876100fa 0x4cc05580350dea))))) (q (q (q (q (w 0x5e438d400d801a 0x340134035832e 0x37452781ae801b 0x2b8c3804043815e) (w 0x146c1d480430dfe 0x1c4668855d0c0e 0x184c05c80210df2 0x34013802100e2)) (q (w 0x3401381cf15ca 0x1161d480ae8087 0x1442023c3f911bd 0x32029c3fb012e) (w 0x17e013851b0ac2 0x1b0a03cc27b0d95 0x38c03c841f04f6 0xf741aa407981ba))) (q (q (w 0xa8c41a81af0ad6 0x26342dd82750a7a 0x1e40ae819911be 0x9ea03cc0ab0966) (w 0x237c367807b81ba 0x1e4406827505fa 0x1441ed40798156 0x55c44880490462)) (q (w 0x25b408480dd029a 0xb54335823304f6 0x247413a87410ff2 0x3dc18583070606) (w 0x8427c84b300f2 0x1ec35f40498156 0x288414082fd1912 0x17c01080ab0092)))) (q (q (q (w 0x12600680270086 0x15ac2b4846b06a9 0x219c29e82a3101a 0x20d40798ae711be) (w 0x27bc2db86030b76 0x740798199013a 0x3401084b30092 0x126055805f0086)) (q (w 0x84024805f1595 0x24c23387ba8093 0xe3c00e860701e6 0x28843e482810052) (w 0x84024808115e2 0x126055805f0086 0x54331851f00a5 0x134034869512da))) (q (q (w 0xcc05e84cc80a3 0x13402881130792 0x1b0a019c3a7015e 0xc0402c8051883e) (w 0x180c019886713d6 0x2bc06e815d0b6e 0x9c01083a70496 0x34055805f0086)) (q (w 0x123c28840338092 0x54047851f000a 0xf7c012869502c2 0x27f45644005809a) (w 0x14365881d0a82 0x1600e80ab04ea 0x16435f80510d95 0x1417e838f0602)))))) (q (q (q (q (q (w 0x16ec2db86310c06 0x9c019801d13de 0x34024805f0086 0x1602f80211596) (w 0x2f0430185410c55 0xf7c07986bf13d6 0xa4125801d08be 0x140408af103ea)) (q (w 0x84055805f0092 0x73c01340058086 0x16002800d002b 0x9c0508a2d0ee5) (w 0x9c0e7800d000a 0x40534025801a 0x16542e785d30392 0x55c0f283110462))) (q (q (w 0xfe45db88df1122 0x112000c4f90156 0x6259800101ba 0x190c3bb82650039) (w 0x43a4826905aa 0x2ac3b2883f15ae 0x1d843b587130dea 0x1ddc00680270042)) (q (w 0x3400a8005004a 0x11b418781708003 0xd741c5400581b2 0x21c108400d8622) (w 0x9644f838e802b 0x9e4a788a903dd 0x8463c80a90001 0xa628580a48003)))) (q (q (q (w 0xce5c7897b0d7d 0x2018c3ad0061 0x9340524001817e 0x25c08683fb079a) (w 0xf9411181470346 0xc0437840438002 0xf94562881511be 0x40558af915ca)) (q (w 0x34c04d81a2808b 0x10e00082230086 0x141c24983cd0149 0x1261f2858b0a0a) (w 0x49c03684f315d9 0x6cc01e804901ce 0x1ada005c00b0002 0x263464f8769022a))) (q (q (w 0x117c6418081007b 0x1bc41808333015a 0x12c0558ae507ca 0xa7c0918af9003a) (w 0x12fc12f800105b2 0x123400540498002 0x2b2c02280430092 0x12fc111825f0096)) (q (w 0x1234052400b8002 0x162c03281230a0e 0x12a405681270666 0x2a021c22307ca) (w 0x405480430752 0xac0be80288017 0x139c0868113150e 0xa6000832907fe))))) (q (q (q (q (w 0xe940c8802b0225 0xcc0118ace808b 0x139c03380f501ba 0x226c05582750002) (w 0x219c3018843006a 0x2ac014809f1596 0x2be4005886909f2 0x2a2a014c0010232)) (q (w 0x40228b710652 0x8c3e040298052 0x19040dd80130e0e 0xca403380ed01ea) (w 0x210c01a80010156 0x2b2c13a88670c06 0x408c8029013e 0x2be4005886909f2))) (q (q (w 0x20fc0ae40138156 0x113431b85c1016a 0x9dc0b781bd0756 0x405583a51696) (w 0x321c1444023803a 0x107c38581f50ee6 0x21a4565810303d6 0x15b43e4402995f2)) (q (w 0x18bc2e08675129e 0x13441d5844d0c6e 0x3c0e885230406 0x2d2c011812b0276) (w 0x12c26a8029074a 0x40558013003a 0x3e57c800b10d2 0x112009c00105e9)))) (q (q (q (w 0x4e0008013013e 0x1e4c35d81150f39 0x11a014c6f90f2e 0x50452540458102) (w 0x1c0437a8b830e1e 0x1cdc3e440478d62 0x15940148047008a 0x4c00e804b09aa)) (q (w 0x2ac57c800f0a36 0x2a400588690002 0x23cc042831e8017 0x65410282310596) (w 0x2edc0ab88910b7a 0x12cc0008081129e 0x1d92007c0ab04ea 0x16ea009c6bf0612))) (q (q (w 0x1e4c3d28165030e 0xa60008b4b0ec2 0x9d440681870ee5 0x2044a788df0b76) (w 0x219a022c0010156 0x1f143b287c90552 0x2d2c0558029008a 0xc436340298002)) (q (w 0x18c42cf80ab0612 0x4543b7403192b6 0x16ec01887690d6e 0x21a2018c0ab129e) (w 0x11941768b1b074e 0x6c0a18149053e 0x167c071800b008f 0x1d8437c81d70b76))))))) (q (q (q (q (q (q (w 0x12605586bb0f26 0x1e5c02489770039 0x1be40eb85b70c76 0x2ac35d87930ec2) (w 0xbf43b4404995f2 0x46413a841f0d86 0x2ac04080010476 0xa7c0bb8066809b)) (q (w 0x134434801b09ce 0x14600080ab0102 0x1f22029c2411781 0x14c3e2823b02d6) (w 0x1eec35f876501c6 0x146055800100a2 0x1664f188670ee5 0x2e0202fc3e50de1))) (q (q (w 0xc04199805903ee 0x7400080ab00be 0x1adc1ad877680b3 0x21a426a804513c6) (w 0xa7c2cf860300b2 0xc0a185bb0b6e 0x16600e80ab129e 0x1a7c3e284a1055d)) (q (w 0x2ee402980030286 0x16435f87650026 0x2c028801d0096 0x1460248af90156) (w 0x139c2a481391341 0x253c456804680b3 0xca424440478156 0x4005804701ba)))) (q (q (q (w 0x19c57c8049009a 0x4cc02c40478002 0x2e3c00980e318f6 0x402386bf0eca) (w 0x12457c80ab0016 0xa7c01e404780a2 0x2ac04080310006 0x74a018c04b003a)) (q (w 0xa242f9889b00ee 0x2e3c00981ed0066 0x1ef439186bf0eca 0x11c00e804b0062) (w 0x2be400580ab00a2 0x31402c40138092 0xc600580010036 0x1c2c038816b19a1))) (q (q (w 0x1bd4018804b00a6 0x12400986b10e02 0x2a4055800b15f2 0x4205400b817e) (w 0x122401681128027 0x407080a9079a 0xc6009800a805b 0x11a401781c7020d)) (q (w 0x1be435d87610f2e 0x2c054804b003a 0x2974021402f8002 0x2c00080a9097e) (w 0x30c40640338062 0x40c44b88670e16 0x21a426a804b003a 0x2a4055802f0066))))) (q (q (q (q (w 0xbe018800b039e 0x1e743d281c30235 0xc635d87610f42 0x237c059807f0cdd) (w 0x1c1c363844b087a 0x2d9c0e18c63004a 0xd40b382ed05de 0x226c31788350b5a)) (q (w 0x180c30385b71086 0xc4025827510ce 0x1c3a012c01d10d2 0xce28d870115c6) (w 0xbe00580c1005d 0x2ac035802d0035 0x2c01780a90a5a 0x6844fb8098805b))) (q (q (w 0xac00883290452 0x2c000802d093a 0x2af4242402d805e 0x17c19981f1015a) (w 0x400a800b0152 0x1e9201ac02f005a 0x1aec3b0879702d6 0xa1c4c6403d8152)) (q (w 0x4001829f0132 0xefc3bb40438022 0x2ac35b87730ed2 0x1ac4029870a808f) (w 0x7401e80470086 0x21a401780ab0096 0x2c054802d006a 0x22c5908124806b)))) (q (q (q (w 0x7f4056803908be 0x20c24581590666 0x55404c81b30776 0x5421982250022) (w 0x45c025801d0156 0x2a401a802f093a 0x5601680010016 0x2b2421e82d11451)) (q (w 0x504002826b04de 0x321c451816908da 0x1b2c3f88739101a 0xc4012870b0ee6) (w 0x2ac01a801510d2 0x4054802d003a 0x48c59e8418800b 0x2a400e82f305b2))) (q (q (w 0x2c2ac83e517aa 0x18d44f640158002 0x9622f85f30b46 0x1a5c30781430665) (w 0x2f54054802500e6 0x7400a8bb907ca 0x117c00580a90156 0x41f28bd50602)) (q (w 0x12c017868f00c6 0x5600280a9005a 0x1424381b70365 0x2c054802d002a) (w 0x17c59e8332802b 0xb400080a901f6 0xbc00a849d000a 0xeac4c38288804b)))))) (q (q (q (q (q (w 0x1e5c3ce81210386 0x21a437c86bb0ec2 0x2642768c9a8063 0x1c400181430832) (w 0x50c13940038002 0x1ddc34b873716ca 0x2a40558bb90006 0x226c06540038022)) (q (w 0x1bd4383870f0532 0x6cc01880030d62 0x2ac002804b003a 0x2a44348015005e) (w 0xb424384d50016 0xe05f8af9004a 0x103c180806f1319 0xa7c1f9848b0aea))) (q (q (w 0x2d9c0618aba800b 0xe01080028017 0x5600080a9097d 0x8a404f810d0131) (w 0x9600083a50652 0xa04233800f0f49 0xa401180f70b7e 0x5b400e80011696)) (q (w 0x6cc51884cb03a2 0x2d2c0e7813b0256 0x9400e8001074a 0x2ac06b81b2801f) (w 0x2a400a800f0002 0x49c28f8470801f 0x401b80ad05b6 0x411183df0006)))) (q (q (q (w 0x2fbc02b40158006 0x1f8c13a88e88047 0x1c043cb8abb03c6 0x237c0408b8e804b) (w 0x20c4491402996ae 0x7d416387ff13de 0xc0c342402d8e16 0x2edc45381bb045e)) (q (w 0x3cc4f781bf087e 0x1f1464387f1005a 0x1c2c3d081f50e72 0x52016c0ab0002) (w 0x10dc01140158152 0xca408680030a86 0x46407e82330002 0x8e00780030002))) (q (q (w 0xa041858b67176d 0x9452f82750052 0x2b9400e80ab01e6 0x13e4011801d005a) (w 0x8e56b8015001e 0x17743018303003d 0x4cc2de85b718f6 0x1e943fc8741101a)) (q (w 0x2ac061803f020e 0x2ea00fc0f309f2 0x227400c82d100ee 0x5a41448a0d18f6) (w 0x1f9c3f188250e3a 0x2c00f87970b7e 0x3e400880ab01e6 0x4c00e800107ea))))) (q (q (q (q (w 0x1c3c23387328017 0x2e438087070e16 0x2c214401f8df2 0x3e4009801d003e) (w 0x2ac01183f50022 0x2e00a800f0002 0x4343ae810509cd 0xc000832901fa)) (q (w 0x1e94013879c8027 0x43c2b5401f8f26 0x119c0668bcd0052 0x66420d88030616) (w 0x253c2dd88350102 0x244226402381e6 0x70c1d681df114e 0x18c44ad84170046))) (q (q (w 0x3cc055894f0b76 0xfe40144023803a 0x2ac00f80230502 0x4c00e80f30a4a) (w 0x7e00780150016 0x16fc55d88a70f75 0x7405580f3003e 0x3c00a800b0026)) (q (w 0x1be405c8032803f 0x2c009801d003e 0x16a200fc00f002a 0x2ac28d8915062a) (w 0x1ddc3b2876b0e26 0x7c37a87610ed2 0x540078013003a 0x2a400580c10016)))) (q (q (q (w 0x168c02789cc8017 0x2ac2ed85df0b3e 0x2d9a007c0f30002 0x237c47480138616) (w 0x2e63c800a802b 0xc00083df0311 0x3cc273801c803f 0x19ac1ed402381ba)) (q (w 0x444181823109f6 0x3cc573889102ae 0x24fc1c7402584ea 0xb614380248053) (w 0x92c180808115cd 0xc05583df02a2 0x12740008433053e 0x12041dd8004805f))) (q (q (w 0xc00881b30132 0x8c00e802f0002 0xf9421982250872 0x2c00f849d0002) (w 0xe453c8192800b 0xeec02081590252 0x5c07f84810bd2 0x23943b280110366)) (q (w 0x10cc112841f01c2 0x12743b480030156 0xbe3b980010016 0x6cc24084e90a39) (w 0x7c01780030002 0xc045064005800a 0x36c0d984810bd2 0xa7c07080170c72))))))))) (q (q (q (q (q (q (w 0x2b9421982250022 0x127407d86f90006 0x1c1c0e180010016 0x184a00bc70b0156) (w 0x1bd400f801700e2 0x443c94005800a 0x4273832d083e 0x22c34d40178006)) (q (w 0x3cc4e681c70856 0x18ec1d98cca803f 0xf4c12b84ff0c36 0x119c38d81b30db6) (w 0x443348019003e 0x3cc233841f0f26 0x12cc0a48017003a 0x5e3cb87a10f4a))) (q (q (w 0xa404c80110501 0x9d406e8105083e 0x4055811909ce 0x9200fc29f0006) (w 0xa043fc87410102 0x9d401489170616 0x96079801b053e 0x943e280f70089)) (q (w 0x9607980ab0966 0x3dc3fc87410059 0x10c0a689170616 0x7407980250022) (w 0x52405584b3003e 0xa200fc01b053e 0x1f8c2df82750046 0x2ac00d829f003e)))) (q (q (q (w 0x2c00280170002 0x5240a7814c802f 0x2c50c80110ee6 0x5e00b80050ed2) (w 0x4b200fc2750051 0x1332012c00101a2 0x93c5b5402d82be 0x6f426684c90756)) (q (w 0x16f42cf862305e2 0xbe14f894f0b76 0x2d8405882811941 0x8c270801d005e) (w 0xa7c0628419004a 0x2c055801b0286 0x129a017c0710002 0x941ca858704c2))) (q (q (w 0xba012c0010652 0x2962017c017000a 0xc65b084a116de 0x6cc22384df0059) (w 0x50c018869712ea 0x1da400b80ab0036 0x253a00bc00b005e 0x2ac011802d915e)) (q (w 0x258a017c29f0002 0xbc3c98011065a 0xc055879d0386 0x2832017c0010652) (w 0x2ac20f8281171e 0xb4009898c8063 0x160c29a40138102 0x2274134802d89a2))))) (q (q (q (q (w 0xa045c787c90052 0x10e42a980ab0026 0x12740008229053e 0x8e00080230016) (w 0x20943f385bf1071 0x154c01181190062 0x8a4017829f0872 0x1424e80010056)) (q (w 0x8e00b800b0156 0x8c00881830131 0xc00083290452 0x8e0058017093a) (w 0x1e74004c0090b51 0x405587970f4a 0x243dd402b81e6 0xa7c00987c10f92))) (q (q (w 0x3cc00080ab0036 0x4bc09a81808013 0xec32f89cd175a 0x226c00785a30c06) (w 0x5418383030be6 0x2d9c13a8a0d05e2 0x200c3a08809101a 0xa7c07980ab0ff2)) (q (w 0x18fc122400f8036 0x278c01485f304ea 0x3cc055800f0616 0x52007c01b053e) (w 0x11bc2998b1d04d2 0x10640d984ed0776 0x26400c800f00e2 0x2ac000801b0286)))) (q (q (q (w 0xac004801101e6 0x5c0058023003a 0x18f427f4009800a 0x712007c01d028a) (w 0x9ac1f88603001a 0x1d434586d70b6e 0x363b5813302b6 0x124c030805b0be1)) (q (w 0x1284009c3fd0366 0x10b42108697001a 0x1dc43b08003001e 0x3ac56b83ad107e) (w 0x1ddc3b48765004e 0x2ac00b876f000a 0x40048067003a 0x2c00d829f0286))) (q (q (w 0x9ac02a81c4801b 0x1884088815b0812 0x4c40a286370b76 0x7a2007c01d075a) (w 0x56345887907e2 0x128400a81330025 0x3c21684210d2e 0x70400683110302)) (q (w 0x1d843b587130006 0xeb456b883f0ee2 0x1d9401380eb01e2 0x1dbc00287770ed2) (w 0x19c00e80ab002e 0xa7c0a180010012 0xc92001c00b0036 0xbfc427869709a2)))))) (q (q (q (q (w 0xeb445a87770ec2 0x1456b876f0eca 0x2ac0048067003a 0x6c0a18001002e) (w 0x1022006c0030016 0x256c31284bd09fa 0x60412e85db0bbe 0xc00683130622)) (q (w 0x2c3b887610ed6 0x3ac07883ad107e 0x1ddc3b48765004e 0x2ac00b876f000a) (w 0x40048067003a 0x1a5c00385a88007 0x6c04c81b308de 0x1dac389800b0156))) (q (q (w 0x143bb87690ec2 0x40048067003a 0x7a001c0030022 0x94273870b01ba) (w 0x1e37a80010156 0x1c2c038821715f5 0x1332004c6fd083e 0x181c0de883501be)) (q (w 0x2bea006c867141a 0x1c2c03881b3072e 0x4431c83c7001a 0x2ac003801d0012) (w 0x2272003c29f0dea 0x104c2a980dd005a 0x17400083290872 0x17cc134870b0c7e)))) (q (w 0x70c43b87d9141a 0xa7c003849d0e0e 0x2ac00d81430292 0x2e437c800b0dea) (w 0x1400187010e1e 0x8405f8c790152 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h59 h61 h95 h97 h109 h110 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4155,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),(R u40 (R u34 Z1917 34) 40),Z3613⟩,⟨Z320,Z1202,Z2269,Z3866⟩,⟨Z545,Z1394,(R u61 Z2720 61),(R Z3972 u112 112)⟩,⟨Z792,(R u127 (R u95 Z1599 95) 127),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z101 1),Z1069,(R u40 Z2020 40),Z3683⟩,⟨Z384,Z1236,(R Z2539 u97 97),Z3907⟩,⟨Z590,Z1429,(R u126 Z2794 126),Z3991⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),Z3335,Z4075⟩⟩,⟨⟨Z176,(R u82 Z1108 82),(R u34 Z2132 34),Z3763⟩,⟨Z429,Z1285,Z2624,Z3929⟩,⟨(R u109 Z657 109),(R u61 Z1466 61),(R u61 Z2931 61),Z4013⟩,⟨Z924,Z1782,Z3467,Z4108⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1160 95),Z2224,Z3813⟩,⟨Z517,(R u82 Z1331 82),Z2680,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u95 Z764 95),(R Z1525 u62 62),(R Z3015 u106 106),Z4035⟩,⟨Z970,(R u98 Z1828 98),Z3543,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4160,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,(R (R Z1984 u47 47) u55 55),Z3617⟩,⟨Z332,Z1222,(R (R Z2275 u106 106) u112 112),Z3872⟩,⟨Z551,Z1400,Z2736,Z3976⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R u126 (R u110 Z3223 110) 126),Z4060⟩⟩,⟨⟨(R u65 Z116 65),Z1074,(R u40 Z2028 40),Z3703⟩,⟨(R Z402 u104 104),Z1251,(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨Z613,Z1436,(R (R Z2881 u55 55) u64 64),Z3996⟩,⟨(R u82 Z901 82),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3422,Z4081⟩⟩,⟨⟨Z194,(R u82 Z1115 82),(R (R Z2191 u47 47) u59 59),Z3771⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),Z3935⟩,⟨(R u109 Z664 109),(R u95 Z1475 95),Z2958,Z4019⟩,⟨Z941,Z1792,Z3493,Z4112⟩⟩,⟨⟨Z276,Z1182,Z2230,Z3830⟩,⟨Z524,Z1349,Z2690,(R Z3957 u78 78)⟩,⟨Z778,(R u126 Z1539 126),(R (R Z3093 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),Z3561,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1046,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3632⟩,⟨Z336,Z1226,(R u109 Z2320 109),(R Z3896 u78 78)⟩,⟨Z558,Z1407,(R (R Z2750 u119 119) u125 125),Z3982⟩,⟨(R (R Z826 u78 78) u112 112),(R u95 Z1633 95),Z3319,Z4065⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),(R Z2089 u45 45),Z3719⟩,⟨Z406,Z1267,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z617,Z1440,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4005⟩,⟨(R u82 Z907 82),Z1768,Z3439,Z4093⟩⟩,⟨⟨(R u1 Z206 1),Z1126,Z2211,Z3787⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2647,(R Z3940 u78 78)⟩,⟨(R Z695 u46 46),(R Z1498 u125 125),(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨Z953,(R Z1798 u97 97),Z3505,Z4118⟩⟩,⟨⟨Z308,Z1189,Z2236,Z3849⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2695,Z3962⟩,⟨Z783,(R u127 (R u95 Z1586 95) 127),(R (R Z3118 u123 123) u128 128),Z4045⟩,⟨(R u82 Z998 82),Z1868,Z3577,Z4145⟩⟩⟩,⟨⟨⟨Z88,Z1058,(R u40 Z2014 40),Z3649⟩,⟨Z345,Z1230,Z2513,Z3902⟩,⟨Z563,Z1424,(R Z2778 u62 62),Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1658 u128 128),Z3325,Z4071⟩⟩,⟨⟨Z139,(R u18 Z1088 18),(R u109 Z2109 109),Z3756⟩,⟨(R u1 Z421 1),Z1274,(R (R Z2616 u55 55) u59 59),Z3924⟩,⟨Z621,(R u61 Z1454 61),(R u61 Z2917 61),Z4009⟩,⟨(R u82 Z914 82),Z1778,Z3462,Z4103⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1153 u31 31) u55 55),(R Z2220 u123 123),Z3794⟩,⟨Z488,(R u82 Z1323 82),Z2671,(R Z3945 u78 78)⟩,⟨(R (R Z747 u31 31) u47 47),Z1503,(R u126 Z2992 126),Z4030⟩,⟨Z964,(R u40 (R u34 Z1810 34) 40),Z3538,Z4122⟩⟩,⟨⟨Z316,Z1196,Z2242,Z3861⟩,⟨Z539,(R u95 Z1378 95),Z2700,Z3966⟩,⟨Z787,(R u127 (R u95 Z1594 95) 127),(R Z3123 u128 128),Z4050⟩,⟨(R u82 Z1008 82),Z1894,Z3591,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u40 (R u34 Z1918 34) 40),Z3614⟩,⟨Z328,Z1212,(R (R Z2270 u106 106) u112 112),Z3868⟩,⟨Z546,Z1395,(R Z2723 u55 55),Z3973⟩,⟨Z793,(R u95 Z1600 95),(R u126 (R u110 Z3220 110) 126),Z4057⟩⟩,⟨⟨(R u1 Z102 1),Z1070,(R u40 Z2021 40),Z3684⟩,⟨Z387,Z1239,(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112)⟩,⟨Z599,Z1430,(R Z2802 u102 102),Z3993⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1720 34),Z3337,Z4076⟩⟩,⟨⟨Z184,(R u82 Z1109 82),(R u34 Z2137 34),Z3764⟩,⟨(R u65 Z434 65),Z1288,Z2630,(R Z3931 u112 112)⟩,⟨(R u109 Z659 109),(R u61 Z1467 61),Z2932,Z4014⟩,⟨Z935,Z1789,Z3488,Z4109⟩⟩,⟨⟨(R u65 Z237 65),Z1167,Z2226,Z3823⟩,⟨Z518,(R u82 Z1334 82),Z2681,(R Z3954 u78 78)⟩,⟨(R u95 Z767 95),(R u126 Z1530 126),Z3071,Z4036⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),Z3553,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z1997,Z3618⟩,⟨Z333,Z1223,(R u110 (R u109 Z2307 109) 110),Z3875⟩,⟨Z554,Z1401,Z2745,Z3977⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z117 65),Z1075,(R u40 Z2031 40),Z3704⟩,⟨(R Z403 u104 104),Z1259,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z614,Z1437,Z2898,(R Z3999 u112 112)⟩,⟨(R u82 Z902 82),Z1746,Z3428,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1119 82),(R (R Z2193 u47 47) u59 59),Z3773⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),(R Z2644 u123 123),Z3936⟩,⟨(R Z665 u78 78),(R u95 Z1484 95),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨Z950,(R Z1794 u97 97),Z3495,(R Z4115 u112 112)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z1184,Z2231,Z3832⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2691,(R Z3958 u78 78)⟩,⟨Z779,(R u126 Z1541 126),(R (R Z3094 u59 59) u64 64),Z4042⟩,⟨(R u18 Z983 18),(R Z1850 u104 104),Z3572,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1048,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3639⟩,⟨Z341,Z1227,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897⟩,⟨Z559,Z1412,(R Z2751 u125 125),Z3983⟩,⟨(R (R Z827 u78 78) u112 112),(R u95 Z1634 95),Z3321,Z4067⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1082 18),(R u109 Z2102 109),Z3721⟩,⟨(R u1 Z411 1),Z1268,Z2594,Z3921⟩,⟨Z618,Z1441,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4006⟩,⟨(R u82 Z909 82),Z1769,Z3445,Z4095⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R (R Z2217 u111 111) u123 123),Z3789⟩,⟨(R u65 Z450 65),(R u18 Z1308 18),Z2652,(R Z3942 u78 78)⟩,⟨Z724,Z1500,Z2965,Z4027⟩,⟨Z961,Z1799,Z3517,Z4119⟩⟩,⟨⟨Z309,Z1190,Z2239,Z3854⟩,⟨Z531,(R u95 Z1368 95),Z2696,Z3963⟩,⟨Z784,(R u127 (R u95 Z1588 95) 127),(R (R Z3119 u123 123) u128 128),Z4046⟩,⟨(R u82 Z999 82),(R Z1877 u45 45),Z3578,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1059,(R u40 Z2016 40),Z3651⟩,⟨Z346,Z1232,Z2525,Z3903⟩,⟨Z564,Z1426,(R u126 Z2781 126),Z3987⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z3327,Z4072⟩⟩,⟨⟨Z172,(R u18 Z1094 18),(R (R Z2114 u97 97) u106 106),Z3758⟩,⟨(R u1 Z423 1),Z1277,(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨Z630,(R u61 Z1456 61),(R u61 Z2918 61),Z4010⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,Z3463,(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1154 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3799⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R u82 Z1325 82),Z2673,(R Z3946 u78 78)⟩,⟨(R (R Z748 u31 31) u47 47),Z1508,Z2995,Z4031⟩,⟨Z965,(R u40 (R u34 Z1811 34) 40),Z3539,(R Z4133 u112 112)⟩⟩,⟨⟨Z317,Z1197,Z2257,Z3863⟩,⟨Z541,(R u95 Z1379 95),(R u61 Z2709 61),Z3967⟩,⟨Z789,(R u127 (R u95 Z1595 95) 127),(R u63 (R u61 Z3135 61) 63),Z4051⟩,⟨(R u82 Z1009 82),(R u109 Z1898 109),Z3596,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4158,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1023,Z1958,Z3615⟩,⟨Z330,Z1217,(R (R Z2271 u106 106) u112 112),Z3869⟩,⟨Z547,Z1398,Z2732,Z3974⟩,⟨Z794,Z1606,(R u126 Z3221 126),Z4058⟩⟩,⟨⟨(R u1 Z103 1),Z1071,(R u40 Z2025 40),Z3686⟩,⟨Z396,Z1247,(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨Z604,Z1432,Z2859,Z3994⟩,⟨(R u18 Z894 18),(R u34 (R Z1729 u2 2) 34),Z3339,Z4077⟩⟩,⟨⟨Z185,(R u82 Z1113 82),Z2170,Z3765⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),Z2636,Z3933⟩,⟨(R u109 Z660 109),(R Z1468 u31 31),Z2946,Z4017⟩,⟨Z936,Z1790,Z3489,Z4110⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1169 95),Z2228,Z3826⟩,⟨Z519,Z1341,Z2682,(R Z3955 u78 78)⟩,⟨(R Z772 u111 111),(R u126 Z1533 126),Z3091,Z4038⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),Z3559,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3619⟩,⟨Z334,Z1224,(R u110 (R u109 Z2309 109) 110),Z3881⟩,⟨Z556,Z1403,(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨Z808,(R (R Z1630 u31 31) u64 64),Z3317,Z4062⟩⟩,⟨⟨(R u65 Z125 65),Z1076,Z2064,Z3706⟩,⟨(R Z404 u104 104),Z1260,(R u98 (R u82 Z2583 82) 98),Z3916⟩,⟨Z615,Z1438,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4000 u112 112)⟩,⟨(R u82 Z903 82),Z1763,Z3434,Z4087⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1120 82),(R (R Z2195 u47 47) u59 59),Z3774⟩,⟨(R u65 Z446 65),(R u18 Z1302 18),(R (R Z2645 u119 119) u123 123),Z3937⟩,⟨Z677,(R u95 Z1485 95),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨Z951,(R Z1795 u97 97),Z3496,Z4116⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1186,Z2233,Z3847⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),Z2692,(R Z3959 u78 78)⟩,⟨Z780,(R Z1547 u78 78),(R (R Z3096 u59 59) u64 64),Z4043⟩,⟨(R u18 Z985 18),Z1852,Z3574,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1053,(R (R Z2010 u111 111) u119 119),Z3641⟩,⟨Z342,Z1228,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3900⟩,⟨Z560,Z1413,(R (R Z2752 u119 119) u125 125),Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 Z1637 95),Z3323,Z4068⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1083 18),(R u109 Z2103 109),Z3722⟩,⟨(R u1 Z414 1),Z1271,Z2604,Z3922⟩,⟨Z619,Z1442,(R (R Z2911 u104 104) u128 128),Z4007⟩,⟨(R u82 Z910 82),Z1770,Z3452,Z4097⟩⟩,⟨⟨(R u1 Z212 1),Z1141,(R Z2218 u111 111),Z3791⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),Z2665,(R Z3943 u78 78)⟩,⟨Z726,Z1501,Z2968,Z4028⟩,⟨Z962,(R u40 (R u34 Z1800 34) 40),Z3524,Z4120⟩⟩,⟨⟨Z310,Z1191,Z2240,Z3858⟩,⟨Z532,Z1370,Z2697,Z3964⟩,⟨Z785,(R u127 (R u95 Z1589 95) 127),(R (R Z3120 u123 123) u128 128),Z4047⟩,⟨(R u82 Z1000 82),(R u109 Z1892 109),Z3579,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,(R u40 Z2017 40),Z3670⟩,⟨Z347,Z1233,(R Z2537 u97 97),Z3904⟩,⟨Z565,Z1427,Z2783,Z3988⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z3328,Z4073⟩⟩,⟨⟨Z174,(R u82 Z1103 82),(R u34 Z2125 34),Z3760⟩,⟨(R u1 Z424 1),Z1280,(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨Z632,(R u61 Z1457 61),(R u61 Z2919 61),Z4011⟩,⟨Z917,Z1780,Z3464,Z4106⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1155 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3800⟩,⟨Z512,(R u82 Z1328 82),Z2678,(R Z3949 u78 78)⟩,⟨(R (R Z749 u31 31) u47 47),Z1512,(R u126 Z2998 126),Z4032⟩,⟨Z966,(R u34 Z1813 34),Z3540,(R Z4134 u112 112)⟩⟩,⟨⟨Z318,Z1199,Z2258,Z3864⟩,⟨Z542,(R u95 Z1384 95),(R u61 Z2717 61),Z3969⟩,⟨Z790,(R u127 (R u95 Z1597 95) 127),(R u63 (R u61 Z3137 61) 63),Z4053⟩,⟨(R u82 Z1010 82),(R (R Z1901 u97 97) u102 102),Z3601,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4159,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1025,(R u40 Z1965 40),Z3616⟩,⟨Z331,Z1218,(R (R Z2272 u106 106) u112 112),Z3870⟩,⟨Z548,Z1399,Z2733,Z3975⟩,⟨Z795,Z1617,(R u126 (R u110 Z3222 110) 126),Z4059⟩⟩,⟨⟨(R u65 Z115 65),Z1072,(R u40 Z2026 40),Z3688⟩,⟨(R Z401 u104 104),Z1248,(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨Z612,Z1433,(R u40 Z2878 40),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z3403,Z4079⟩⟩,⟨⟨Z187,(R u82 Z1114 82),Z2174,Z3769⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨(R u109 Z663 109),(R u95 Z1474 95),Z2948,Z4018⟩,⟨Z940,Z1791,Z3491,Z4111⟩⟩,⟨⟨(R u65 Z239 65),(R Z1178 u119 119),Z2229,Z3829⟩,⟨Z522,Z1344,Z2683,(R Z3956 u78 78)⟩,⟨Z777,(R u126 Z1535 126),(R (R Z3092 u59 59) u64 64),Z4039⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),Z3560,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R (R Z2006 u104 104) u111 111),Z3620⟩,⟨Z335,Z1225,(R u110 (R u109 Z2311 109) 110),Z3895⟩,⟨Z557,Z1404,(R (R Z2748 u119 119) u125 125),Z3979⟩,⟨Z820,(R (R Z1631 u31 31) u64 64),Z3318,Z4063⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1077 18),(R Z2085 u45 45),Z3716⟩,⟨(R Z405 u104 104),Z1265,(R u98 (R u82 Z2586 82) 98),(R Z3918 u78 78)⟩,⟨Z616,Z1439,(R (R Z2907 u119 119) u128 128),Z4004⟩,⟨(R u82 Z906 82),Z1765,Z3437,Z4091⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R (R Z2196 u47 47) u59 59),Z3784⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),(R (R Z2646 u119 119) u123 123),Z3938⟩,⟨(R Z694 u46 46),(R u95 Z1487 95),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨Z952,(R Z1796 u97 97),Z3498,Z4117⟩⟩,⟨⟨Z300,Z1187,Z2235,Z3848⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),Z2693,Z3961⟩,⟨Z781,(R u127 (R u95 Z1583 95) 127),Z3112,Z4044⟩,⟨(R u82 Z997 82),Z1855,Z3575,Z4144⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1057,(R u40 Z2013 40),Z3644⟩,⟨Z344,Z1229,Z2488,Z3901⟩,⟨Z561,Z1423,Z2753,Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),Z1643,Z3324,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2106,Z3724⟩,⟨(R u1 Z417 1),Z1273,(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z620,Z1447,Z2912,Z4008⟩,⟨(R u82 Z912 82),Z1777,Z3460,Z4099⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3792⟩,⟨Z455,(R u82 Z1322 82),Z2670,(R Z3944 u78 78)⟩,⟨Z735,Z1502,(R Z2990 u62 62),Z4029⟩,⟨Z963,(R u34 Z1802 34),Z3536,Z4121⟩⟩,⟨⟨Z314,Z1192,Z2241,Z3860⟩,⟨Z534,(R u95 Z1372 95),Z2699,Z3965⟩,⟨Z786,(R u127 (R u95 Z1592 95) 127),(R (R Z3122 u123 123) u128 128),Z4048⟩,⟨(R u82 Z1007 82),(R u109 Z1893 109),Z3589,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1065,(R u40 Z2019 40),Z3680⟩,⟨Z352,Z1235,(R Z2538 u97 97),Z3906⟩,⟨Z588,Z1428,(R u126 Z2788 126),Z3989⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),Z3333,Z4074⟩⟩,⟨⟨Z175,(R u82 Z1107 82),(R u34 Z2131 34),Z3762⟩,⟨(R u1 Z426 1),Z1282,Z2623,Z3928⟩,⟨(R Z643 u45 45),(R u61 Z1465 61),Z2922,Z4012⟩,⟨Z922,Z1781,Z3465,Z4107⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1157 95),Z2223,Z3801⟩,⟨Z513,(R u82 Z1329 82),Z2679,(R Z3950 u78 78)⟩,⟨(R (R Z750 u31 31) u47 47),Z1514,(R u126 Z3004 126),Z4034⟩,⟨Z967,(R u98 Z1827 98),Z3542,(R Z4135 u112 112)⟩⟩,⟨⟨Z319,Z1200,Z2259,Z3865⟩,⟨Z543,(R Z1391 u123 123),(R u61 Z2718 61),Z3970⟩,⟨Z791,(R u127 (R u95 Z1598 95) 127),(R u63 (R u61 Z3139 61) 63),Z4054⟩,⟨(R u82 Z1011 82),(R u40 (R u34 Z1906 34) 40),Z3602,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
