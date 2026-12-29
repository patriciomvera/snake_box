import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119857237147676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 130855844044998) (lf 132506789224625)) (node (node (lf 936836693155217544) (lf 16241279030) (lf 936836693155217544) (lf 936836693155217544)) (lf 4094107701) (lf 1761367) (lf 136905573990584)) (node (node (lf 102814874558603) (lf 131955757547606) (lf 102814874558603) (lf 102814874558603)) (lf 68723570860061) (lf 123709890977949) (lf 3309875)) (node (lf 123708011454609) (lf 1745101) (lf 16175145129) (lf 3457393))) (node (node (node (lf 13355786375) (lf 548899) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 114912858284177) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 138550948364346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405351) (lf 123709622509781) (lf 1711436585663037500)) (node (node (lf 121506572230805) (lf 136354475212896) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3178821)) (node (lf 1482921) (lf 7047028807) (lf 138004616011947) (lf 3506557))) (node (node (node (lf 900812294652559497) (lf 16643981347) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524526737) (lf 8855446076609772716176) (lf 139104933028083)) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (lf 106115288604825) (lf 9150593986187843240136) (lf 3162371)) (node (node (lf 10738679958) (lf 136355548954736) (lf 10738679958) (lf 10738679958)) (lf 35738221944865) (lf 123709555343520) (lf 3277139)) (node (lf 7046766631) (lf 120410416455883) (lf 110016824881924623227781164) (lf 15369109520))) (node (node (node (lf 112710479093899) (lf 131953073193006) (lf 112710479093899) (lf 112710479093899)) (lf 8855301943827497320616) (lf 8929206034056095482002) (lf 712759)) (node (node (lf 7969822190145161560200) (lf 16913031292) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 1126020867820175514) (lf 3490077)) (node (lf 10805813393) (lf 581699) (lf 15638225063) (lf 3195235)) (node (lf 58827831877675) (lf 14027432139) (lf 1974511) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 44535523123217) (lf 1085498367650955440)) (node (node (lf 3422773267) (lf 12482797626) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 118211661586583) (lf 16980599019)) (node (node (lf 14698111123) (lf 123159932829786) (lf 14698111123) (lf 14698111123)) (lf 68723839311901) (lf 121510733389981) (lf 3473723)) (node (lf 417827) (lf 1630279) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 891803995751907463) (lf 14362001443) (lf 891803995751907463) (lf 891803995751907463)) (lf 130853629149350) (lf 132506252353741) (lf 1126034063570518226)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 136904298930391) (lf 139105067180253)) (node (node (lf 103914654638229) (lf 16107044965) (lf 103914654638229) (lf 103914654638229)) (lf 106115557073053) (lf 53332287299617) (lf 3342661)) (node (lf 1876149) (lf 14027399367) (lf 9224444023324234498250) (lf 85771570872336))) (node (node (node (lf 2885902347) (lf 11677384750) (lf 2885902347) (lf 2885902347)) (lf 132503030849705) (lf 102158438002440724053245970) (lf 139104664576181)) (node (node (lf 84628054252200188107210760) (lf 15033983072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 864792845361676440) (lf 1794139) (lf 3293443)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 1441187618913386528) (lf 16309379299) (lf 3391835)) (node (lf 11879653543) (lf 120410282221707) (lf 139104127639757) (lf 136349106503696))) (node (node (node (lf 918828891648401546) (lf 12482723894) (lf 918828891648401546) (lf 918828891648401546)) (lf 8855301943827363070096) (lf 6241853525) (lf 8121131097)) (node (node (lf 32437539397643) (lf 13825253454) (lf 32437539397643) (lf 32437539397643)) (lf 1126003273486450858) (lf 53332555817037) (lf 3227941)) (node (lf 12953329817) (lf 1630403) (lf 16040878247) (lf 3211625)) (node (lf 90068884478223274941366282) (lf 14832771277) (lf 16040943823) (lf 133051108442136)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 62128917192781) (lf 7852679219)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 12416622741) (lf 118761685827734) (lf 16846315739)) (node (node (lf 120409073868947) (lf 133055537627226) (lf 120409073868947) (lf 120409073868947)) (lf 95509714830349899516968988) (lf 139103322218701) (lf 3350935)) (node (lf 1466531) (lf 13893181639) (lf 1630362445917470794) (lf 3342711))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446959) (lf 123709085524113) (lf 9224471048769685307570)) (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136281) (lf 136903762043033) (lf 1139548161054703836)) (node (node (lf 8117288054694580748428) (lf 16644874360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 1585320401054597152) (lf 3342663)) (node (lf 30239724199943) (lf 14564335817) (lf 9224435015574619766954) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 13087653934) (lf 13624369291) (lf 13624369291)) (lf 106114751766673) (lf 133605361361107) (lf 9150688575524852891828)) (node (node (lf 119307280507017) (lf 15705071722) (lf 119307280507017) (lf 119307280507017)) (lf 1116998273120665752) (lf 1558295504352788506) (lf 3514795)) (node (lf 35736342732817) (lf 106115557171361) (lf 893029) (lf 3318163)) (node (lf 12416589993) (lf 129207314768011) (lf 132507057627309) (lf 95667712540696))) (node (node (node (lf 5301739527) (lf 13825065014) (lf 5301739527) (lf 5301739527)) (lf 63225878470707) (lf 16443416787) (lf 8120901689)) (node (node (lf 50031738707979) (lf 133054732320846) (lf 50031738707979) (lf 50031738707979)) (lf 1548349) (lf 68725987057749) (lf 3309863)) (node (lf 15101075617) (lf 696393) (lf 127558517047462) (lf 3391851)) (node (lf 129205167038635) (lf 14832738445) (lf 16040714415) (lf 95667980976156)))) (node (node (node (node (lf 319495) (lf 12482723875) (lf 319495) (lf 319495)) (lf 15906349229) (lf 132505178595533) (lf 7718199347)) (node (node (lf 14161207443) (lf 128655343566906) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 53332287348761) (lf 16846119099)) (node (node (lf 85837127663781805736280084) (lf 15369764960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472891) (lf 139103053652125) (lf 3473729)) (node (lf 1384611) (lf 13893165191) (lf 131407546245323) (lf 3375485))) (node (node (node (lf 110512261243017) (lf 16107044899) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 8265082710607389065360) (lf 68727329415221)) (node (node (lf 10268893319) (lf 138551351017536) (lf 10268893319) (lf 10268893319)) (lf 66524816023577) (lf 136904298930377) (lf 9335178535360133824700)) (node (node (lf 8117414157133615890572) (lf 133056611369066) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401632412) (lf 123709890896033) (lf 3457359)) (node (lf 11745419399) (lf 1663051) (lf 62129722712141) (lf 113259361976336))) (node (node (node (lf 9887797121270329483274) (lf 123156980039726) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132504104607913) (lf 133605361344659) (lf 991319)) (node (node (lf 7969714099905612644488) (lf 16241942642) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272303001626) (lf 120410684874907) (lf 3424537)) (node (lf 53328528744465) (lf 106115490054304) (lf 1941733) (lf 3490145)) (node (lf 15637881001) (lf 8634058123378647646346) (lf 8855504637150434525356) (lf 13087473688))) (node (node (node (lf 5436088337) (lf 827446) (lf 5436088337) (lf 5436088337)) (lf 133603213598867) (lf 14564368533) (lf 136905641107641)) (node (node (lf 12550643867) (lf 123159664394326) (lf 12550643867) (lf 12550643867)) (lf 68723839311931) (lf 68725987057693) (lf 3408175)) (node (lf 123705863938193) (lf 1745091) (lf 66528037642281) (lf 3342701)) (node (lf 129205167022219) (lf 5436465227) (lf 1657386792527724592) (lf 10469531676))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 130855776895174) (lf 1085498367919587536)) (node (node (lf 936845489248239752) (lf 16643981366) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852204085) (lf 119311441748167) (lf 1121530463204868280)) (node (node (lf 120407060603019) (lf 133055269191766) (lf 120407060603019) (lf 120407060603019)) (lf 68723839311925) (lf 139103053766869) (lf 3359031)) (node (lf 8265006124671490523280) (lf 1876173) (lf 16712016073) (lf 3482023))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 1071953480082866342) (lf 132506252353743) (lf 134706483585203)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (lf 3691405335) (lf 136903762043093) (lf 1711436585662906428)) (node (node (lf 103914386186381) (lf 138553498501216) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3195205)) (node (lf 1876137) (lf 5973352521) (lf 138004481728715) (lf 3539325))) (node (node (node (lf 1138699) (lf 16644333688) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 1728595) (lf 136905641320661)) (node (node (lf 963853893275631750) (lf 14630469699) (lf 963853893275631750) (lf 963853893275631750)) (lf 136902151184553) (lf 8265118743802991411352) (lf 3195139)) (node (node (lf 1310874) (lf 138554572243056) (lf 1310874) (lf 1310874)) (lf 11806208974138999439392) (lf 1013430876934635680) (lf 3293523)) (node (lf 3825606697) (lf 129206509478091) (lf 139104396091627) (lf 128652524994576))) (node (node (node (lf 112710479126669) (lf 133052584837166) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 5973385299) (lf 1684412238985347126)) (node (node (lf 1269787) (lf 117661569302606) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 1126020317460381850) (lf 3522845)) (node (lf 12953329821) (lf 614467) (lf 16040927431) (lf 3309923)) (node (lf 58827831894059) (lf 14832738507) (lf 16175194319) (lf 15369175064)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 62128917192783) (lf 1990771)) (node (node (lf 5570256915) (lf 13087752250) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 118761685926086) (lf 16980599003)) (node (node (lf 12550627467) (lf 15369715802) (lf 12550627467) (lf 12550627467)) (lf 68723570810909) (lf 139103053766813) (lf 3506491)) (node (lf 811043) (lf 43435608825863) (lf 9150666052578913616040) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 14362632278) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 123709085556881) (lf 1126034063570518194)) (node (node (lf 99516339626131) (lf 119859653066816) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558569) (lf 123709622509721) (lf 139104664527037)) (node (node (lf 121508719763613) (lf 16108003440) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472877) (lf 1585320401323098192) (lf 3162439)) (node (lf 1026919682631073954) (lf 14564270279) (lf 9224444023324234498218) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 102266258800686) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 120410953392339) (lf 139104933028053)) (node (node (lf 119307280507029) (lf 1597541) (lf 119307280507029) (lf 119307280507029)) (lf 1116998273120764072) (lf 1558296054712647754) (lf 3326211)) (node (lf 18143888220177) (lf 1441187618644951072) (lf 8929278099347788546210) (lf 3473755)) (node (lf 12416524455) (lf 129207314800843) (lf 139104127639725) (lf 138548129792016))) (node (node (node (lf 918828892453707914) (lf 12885426230) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 7852433429) (lf 8121131065)) (node (node (lf 50029725442059) (lf 15369617486) (lf 50029725442059) (lf 50029725442059)) (lf 1126003273486450842) (lf 68725987057755) (lf 3260709)) (node (lf 15100813465) (lf 1663171) (lf 15235342503) (lf 3309929)) (node (lf 102816082665643) (lf 15906513101) (lf 16040943791) (lf 136349643374616)))) (node (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 62128917192777) (lf 64329148424243)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 118211594469526) (lf 16846315707)) (node (node (lf 120409073868939) (lf 136354072559706) (lf 120409073868939) (lf 120409073868939)) (lf 106115557187765) (lf 123709890863261) (lf 3375425)) (node (lf 1859747) (lf 14430052551) (lf 1630362445917470762) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 1335397) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688721) (lf 132505178546321) (lf 1126033512673722546)) (node (node (lf 954862087519273109) (lf 131954281152576) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524816023605) (lf 136904298930389) (lf 1139548161054703804)) (node (node (lf 8117414157133615939732) (lf 16912449637) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 12986944727638820388896) (lf 3162443)) (node (lf 10846928731713944436742) (lf 15638077641) (lf 9224444022773874507946) (lf 105562780467216))) (node (node (node (lf 13624500363) (lf 113261375242286) (lf 13624500363) (lf 13624500363)) (lf 132504104607917) (lf 133605361377491) (lf 9298262528114529304756)) (node (node (lf 119307817394325) (lf 16107044931) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 121510733439179) (lf 3547567)) (node (lf 53328528777233) (lf 106115557105825) (lf 958565) (lf 3375457)) (node (lf 11879653513) (lf 8634058124478226456770) (lf 139104127393965) (lf 10200989720))) (node (node (node (lf 5301985297) (lf 14362001462) (lf 5301985297) (lf 5301985297)) (lf 92487031301390908245950482) (lf 14295916693) (lf 66528306077785)) (node (node (lf 10404224881745549475850) (lf 136353267253326) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 35738222026805) (lf 53332555767837) (lf 3244331)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 130857454583974) (lf 3457387)) (node (lf 102816082649227) (lf 15906480269) (lf 1974385) (lf 10469425180)))) (node (node (node (node (lf 581639) (lf 12483584058) (lf 581639) (lf 581639)) (lf 15906218125) (lf 114912858316945) (lf 138005152948451)) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 53332287332377) (lf 9298289549712696230074)) (node (node (lf 85837127663781805736280076) (lf 128657893703776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3506497)) (node (lf 1417379) (lf 14430036103) (lf 131407546245291) (lf 3391869))) (node (node (node (lf 900803498022609030) (lf 16107462768) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695639569) (lf 8855378520966094717072) (lf 68727597867093)) (node (node (lf 14429659287) (lf 13825065027) (lf 14429659287) (lf 14429659287)) (lf 106115288703129) (lf 123709622395033) (lf 1139544861982818492)) (node (node (lf 10805797015) (lf 136355146301546) (lf 10805797015) (lf 10805797015)) (lf 9298010295745849426076) (lf 123709823844560) (lf 3490127)) (node (lf 783718705347707014) (lf 58829979639883) (lf 68726792478797) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 11677769774) (lf 86321394720907) (lf 86321394720907)) (lf 132503030800529) (lf 8043744303020015894674) (lf 991287)) (node (node (lf 7969822190145161576596) (lf 16643981379) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414163272302936090) (lf 1126020867820241098) (lf 3522841)) (node (lf 53330676293657) (lf 106115489988768) (lf 2007269) (lf 3514795)) (node (lf 8560118009301034123400) (lf 1679437) (lf 9298226494919463764140) (lf 113259898847256))) (node (node (node (lf 114910844559497) (lf 1876022) (lf 114910844559497) (lf 114910844559497)) (lf 837768498751226002) (lf 16443482325) (lf 136904835801273)) (node (node (lf 14698127515) (lf 14362124374) (lf 14698127515) (lf 14698127515)) (lf 33539064504349) (lf 123709890978005) (lf 3457327)) (node (lf 123708011454621) (lf 1679561) (lf 13282196222757233557544) (lf 3285391)) (node (lf 6862972516324592599178) (lf 1504246261309063238) (lf 1657386792259289136) (lf 13087506460))))) (node (node (node (node (node (lf 1204359) (lf 15369207836) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 936845490254913676) (lf 16912449590) (lf 936845490254913676) (lf 936845490254913676)) (lf 7852236853) (lf 119311441748119) (lf 136904768684216)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 35738221912093) (lf 121510733455517) (lf 3359035)) (node (lf 319523) (lf 1876181) (lf 16712016041) (lf 3506545))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 130853696299178) (lf 123709085573265) (lf 138005018599635)) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (lf 11437233557518980268054) (lf 119311441764505) (lf 1711436585126035516)) (node (node (lf 121506572230797) (lf 15704342629) (lf 121506572230797) (lf 121506572230797)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3260741)) (node (lf 1482925) (lf 7047094345) (lf 138004481728683) (lf 3383707))) (node (node (node (lf 221195) (lf 16912449571) (lf 221195) (lf 221195)) (lf 106114751783081) (lf 63228026216531) (lf 136905641320629)) (node (node (lf 1253401) (lf 14631329882) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 9150562459341049888920) (lf 3227907)) (node (node (lf 1310870) (lf 136355683172466) (lf 1310870) (lf 1310870)) (lf 1441187618913452080) (lf 1859683) (lf 3342675)) (node (lf 7046832169) (lf 113813212455051) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 112711552966797) (lf 136351119769646) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320592) (lf 7852433491) (lf 2039929)) (node (node (lf 32437539397651) (lf 119860592590926) (lf 32437539397651) (lf 32437539397651)) (lf 138001260044443) (lf 1810525) (lf 3178789)) (node (lf 15100813469) (lf 680003) (lf 15637995687) (lf 3342691)) (node (lf 58827831861259) (lf 15906480331) (lf 16175194287) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 11611234445) (lf 53331750412305) (lf 7852679267)) (node (node (lf 5570453523) (lf 113262180548666) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 972895731106496662) (lf 16980598971)) (node (node (lf 14698111115) (lf 128657491050586) (lf 14698111115) (lf 14698111115)) (lf 68723570745373) (lf 139103322218709) (lf 3522875)) (node (lf 1368227) (lf 12027664485213765386246) (lf 1925227) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 14631067738) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 132505178579089) (lf 1126034063570387122)) (node (node (lf 954848893111279762) (lf 123158187999296) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558553) (lf 136903762043081) (lf 139104664395965)) (node (node (lf 121508719730837) (lf 16241279077) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472861) (lf 1585320401323098144) (lf 3211591)) (node (lf 1368103) (lf 15638012103) (lf 8781713157805590528170) (lf 95667175669776))) (node (node (node (lf 11476770955) (lf 105564793733166) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 133605092925651) (lf 139104933028021)) (node (node (lf 101715631349911) (lf 1876163) (lf 101715631349911) (lf 101715631349911)) (lf 1116998273120764056) (lf 1558296054712647706) (lf 3350935)) (node (lf 35736342732825) (lf 11806208974138999439392) (lf 827491) (lf 3490139)) (node (lf 11342766217) (lf 120410416439435) (lf 139104396091597) (lf 85772107743256))) (node (node (node (lf 918828892453732493) (lf 548918) (lf 918828892453732493) (lf 918828892453732493)) (lf 32439284441139) (lf 14564368595) (lf 8121032793)) (node (node (lf 50031738724379) (lf 128656685744206) (lf 50031738724379) (lf 50031738724379)) (lf 1126003273486385306) (lf 53332555816989) (lf 3309861)) (node (lf 12953329809) (lf 1728707) (lf 130857454813382) (lf 3342697)) (node (lf 96218878664843) (lf 14027432077) (lf 1958095) (lf 138548666662936)))) (node (node (node (node (lf 873787397950750854) (lf 442403) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906250925) (lf 62128917192721) (lf 7718330451)) (node (node (lf 10403111059) (lf 12483076154) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 1777753) (lf 16846250203)) (node (node (lf 8043618171440365453450) (lf 138553095848026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115557187757) (lf 139103322218653) (lf 3408193)) (node (lf 434217) (lf 14430101703) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 1876131) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 132506252353681) (lf 2007157)) (node (node (lf 1237015) (lf 133053792796736) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 123709622493337) (lf 1139548161054572732)) (node (node (lf 8117414157133615939724) (lf 16913309820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298023808194401697964) (lf 123709890961617) (lf 3359055)) (node (lf 11745435815) (lf 14027399305) (lf 1941613) (lf 9664225296))) (node (node (node (lf 909820593553113227) (lf 117659421818926) (lf 909820593553113227) (lf 909820593553113227)) (lf 132503030833297) (lf 120410953375891) (lf 9298276040562678857908)) (node (node (lf 119309428007061) (lf 16107724912) (lf 119309428007061) (lf 119309428007061)) (lf 33539064422427) (lf 121510733439131) (lf 3383707)) (node (lf 53330676293661) (lf 106115288670369) (lf 1876195) (lf 3408225)) (node (lf 15637815465) (lf 8043708269824413548682) (lf 9298240007368016167116) (lf 102264782405656))) (node (node (node (lf 5301985287) (lf 14630469686) (lf 5301985287) (lf 5301985287)) (lf 133603213615283) (lf 14832836821) (lf 136905641238745)) (node (node (lf 10537361555) (lf 138552290541646) (lf 10537361555) (lf 10537361555)) (lf 35738222026797) (lf 68725987057741) (lf 3309867)) (node (lf 106113677893785) (lf 1646787) (lf 130857051930790) (lf 3506539)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 102265050841116)))) (node (node (node (node (lf 10134560903) (lf 12885426211) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 123709085573321) (lf 138005152948435)) (node (node (lf 14161240211) (lf 133053390143546) (lf 14161240211) (lf 14161240211)) (lf 3825655859) (lf 53332287234073) (lf 2072701)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3522881)) (node (lf 1482915) (lf 7896134315035445444742) (lf 138004616012003) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 16241279011) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 8855446076609906966672) (lf 68727597867061)) (node (node (lf 118207768879239) (lf 13826023502) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184565) (lf 136904298930329) (lf 2056431)) (node (node (lf 10738679958) (lf 138554169589866) (lf 10738679958) (lf 10738679958)) (lf 9298023808193998979228) (lf 123709823844512) (lf 3539279)) (node (lf 1384489) (lf 99739700883462732043010058) (lf 68726792478765) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 15369355310) (lf 95117487743115) (lf 95117487743115)) (lf 132504104607889) (lf 8929188018558074372242) (lf 942167)) (node (node (lf 7969822186296669536392) (lf 16644595832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3244315)) (node (lf 53330676293649) (lf 106115221553312) (lf 16040927459) (lf 3539297)) (node (lf 1400875) (lf 7315529805) (lf 9298240007367613317292) (lf 117657945423896))) (node (node (node (lf 114910844690577) (lf 15704342582) (lf 114910844690577) (lf 114910844690577)) (lf 1089970077883973778) (lf 14832803989) (lf 136905574121688)) (node (node (lf 102814874558611) (lf 15369683030) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 123709890977997) (lf 3522863)) (node (lf 123705863905425) (lf 1745097) (lf 16712081641) (lf 3375473)) (node (lf 8633859947400709554314) (lf 1071971074416656582) (lf 132507057856721) (lf 113260167282716))))) (node (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 53331750412365) (lf 1085498367919390896)) (node (node (lf 936845490254913672) (lf 105565599039546) (lf 936845490254913672) (lf 936845490254913672)) (lf 12416622771) (lf 119311441649815) (lf 16980599027)) (node (node (lf 12550627475) (lf 138552827412566) (lf 12550627475) (lf 12550627475)) (lf 68723839311917) (lf 139103053766861) (lf 3391803)) (node (lf 352291) (lf 1026937276964864194) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 130853696299174) (lf 132505178595473) (lf 133605898215603)) (node (node (lf 46731190542357) (lf 113262583201856) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 123709622509769) (lf 139105067245789)) (node (node (lf 121508719730843) (lf 15705350250) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472885) (lf 1843297) (lf 3293509)) (node (lf 1876141) (lf 7047159881) (lf 138004481532075) (lf 83572547584016))) (node (node (node (lf 614411) (lf 16912769148) (lf 614411) (lf 614411)) (lf 97318524493969) (lf 63228026183699) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 15033172035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614182553) (lf 9150593986187708924056) (lf 3260675)) (node (node (lf 1261718) (lf 138554706460786) (lf 1261718) (lf 1261718)) (lf 1441187618913452064) (lf 13060808269526108487714) (lf 3359067)) (node (lf 7046897705) (lf 129207314784459) (lf 132507057873069) (lf 133050571571216))) (node (node (node (lf 774704907479523466) (lf 138550143057966) (lf 774704907479523466) (lf 774704907479523466)) (lf 8855301943827497287824) (lf 5704933397) (lf 8121131113)) (node (node (lf 50029725442067) (lf 123159127523406) (lf 50029725442067) (lf 50029725442067)) (lf 846779546229620890) (lf 53332555817045) (lf 3195173)) (node (lf 10805780625) (lf 811075) (lf 16040878279) (lf 3178857)) (node (lf 90067113590792198824411146) (lf 13758980237) (lf 1958123) (lf 131951596797976)))) (node (node (node (node (lf 1597579) (lf 138548935098396) (lf 1597579) (lf 1597579)) (lf 15906218155) (lf 62127843434513) (lf 7852679251)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (lf 12685090997) (lf 118761685926038) (lf 16846315755)) (node (node (lf 14698373275) (lf 131956025983066) (lf 14698373275) (lf 14698373275)) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3277117)) (node (lf 1400995) (lf 118211393167559) (lf 59930564976683) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622097) (lf 132506252353737) (lf 1099011914909499570)) (node (node (lf 954862087250813074) (lf 15369502784) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 119311441666201) (lf 139104127525053)) (node (node (lf 6936696433977169445004) (lf 16242221170) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 1585320401323032608) (lf 3293511)) (node (lf 30239724216359) (lf 13490512009) (lf 9224444023324234301610) (lf 9664118800))) (node (node (node (lf 11476885643) (lf 11677491246) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 118211795902611) (lf 136905641074869)) (node (node (lf 101715094462601) (lf 15704342595) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424494424216) (lf 1558296054712582170) (lf 3482023)) (node (lf 53328528777241) (lf 106115557171377) (lf 860261) (lf 3539291)) (node (lf 15637749927) (lf 129206509461643) (lf 139104396091565) (lf 10939990040))) (node (node (node (lf 5301739531) (lf 1597494) (lf 5301739531) (lf 5301739531)) (lf 32439284424723) (lf 14832804051) (lf 8121032761)) (node (node (lf 50031738707987) (lf 131955220676686) (lf 50031738707987) (lf 50031738707987)) (lf 1126002723126591642) (lf 68725718605853) (lf 3326245)) (node (lf 15100813457) (lf 1859779) (lf 130857454813350) (lf 3359083)) (node (lf 102815948431499) (lf 15906611405) (lf 1958063) (lf 10940022812)))) (node (node (node (node (lf 1105927) (lf 1335350) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 123709085573325) (lf 7718330419)) (node (node (lf 12013723795) (lf 15369453626) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 66526963769431) (lf 16846250171)) (node (node (lf 1286173) (lf 15033213024) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 139103053717661) (lf 3440961)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 15704809578) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672337) (lf 8855446076609906966728) (lf 68727597867123)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (lf 66524816023593) (lf 136903762026649) (lf 1139548160517701820)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401697948) (lf 123709890961569) (lf 3408207)) (node (lf 11342766215) (lf 15638143177) (lf 68727060930667) (lf 13087408144))) (node (node (node (lf 1155085) (lf 119858445107246) (lf 1155085) (lf 1155085)) (lf 106114751733905) (lf 133605092909203) (lf 991347)) (node (node (lf 119309428072601) (lf 16241279043) (lf 119309428072601) (lf 119309428072601)) (lf 1414163272303001642) (lf 138003407855819) (lf 3326221)) (node (lf 35736342700049) (lf 106115490054320) (lf 1908965) (lf 3473761)) (node (lf 12416524425) (lf 8634004080183119200394) (lf 9298240007368016167084) (lf 105563317338136))) (node (node (node (lf 1187857) (lf 15033172022) (lf 1187857) (lf 1187857)) (lf 133602810945683) (lf 16443449557) (lf 136905641238713)) (node (node (lf 10537361547) (lf 119861129461846) (lf 10537361547) (lf 10537361547)) (lf 35738222026781) (lf 53332555702301) (lf 3359023)) (node (lf 106113677893777) (lf 1679555) (lf 1908841) (lf 3539307)) (node (lf 129204361715851) (lf 1695823) (lf 1657386792527921200) (lf 105563585773596)))) (node (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 3288719403) (lf 132505178595529) (lf 134706483716307)) (node (node (lf 14161436819) (lf 136351925076026) (lf 14161436819) (lf 14161436819)) (lf 3825655847) (lf 66526963769369) (lf 1711436585663037532)) (node (node (lf 121506840682651) (lf 133055940280416) (lf 121506840682651) (lf 121506840682651)) (lf 103916399599773) (lf 9298167940976811344028) (lf 3547567)) (node (lf 1417385) (lf 1646665) (lf 130307900334283) (lf 3473789))) (node (node (node (lf 900812294652502150) (lf 16241680498) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783085) (lf 8855446076609906933904) (lf 112434528969722038816768052)) (node (node (lf 14429642899) (lf 14362001475) (lf 14429642899) (lf 14429642899)) (lf 136901614280857) (lf 136903761928345) (lf 2048238)) (node (node (lf 10738679958) (lf 133057014022256) (lf 10738679958) (lf 10738679958)) (lf 1581121) (lf 123709823778976) (lf 3162451)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 68727060930637) (lf 123154966773776))) (node (node (node (lf 112709673787531) (lf 128654538260526) (lf 112709673787531) (lf 112709673787531)) (lf 7084346957107568115856) (lf 8929206032956583854226) (lf 942135)) (node (node (lf 7969822190145161576584) (lf 16912449603) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648939) (lf 1126020867820241050) (lf 3391773)) (node (lf 10805813401) (lf 1597507) (lf 15638225095) (lf 3162467)) (node (lf 58827026571307) (lf 7315628109) (lf 16175194347) (lf 119856968712216))) (node (node (node (lf 792721505079361672) (lf 16107044918) (lf 792721505079361672) (lf 792721505079361672)) (lf 3825639475) (lf 16443416725) (lf 136905574121656)) (node (node (lf 120407060603027) (lf 128657222615126) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 139103322218715) (lf 3162419)) (node (lf 123708011454617) (lf 1876169) (lf 16175145161) (lf 3408241)) (node (lf 8633913990596238000266) (lf 130855844045002) (lf 132507057660081) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21324a5c4530915 0x1eca4a6c233047a 0x25364a687ad0462 0xe1a4a7c40b07f5) (w 0xea41ff49518762 0x1e9438949538806 0x247424f87e692ab 0x1b4c38e49579282)) (q (w 0x25662a4856c8e3b 0x1bda4adc4af070d 0x1e94382495d8f4a 0x14c24afc7530e0b) (w 0x255437b496182ba 0x258e1e584da8def 0x25961b5836f0b51 0x100a4b3c1cf0b15))) (q (q (w 0xf844a84969872e 0x10024b6c40112d7 0x10841c3496f87c2 0x7d411444218836) (w 0x25ce118834a92e3 0x25d648784ed1011 0x50a4bbc2f71011 0x5124bcc145012a)) (q (w 0x196442a497b8172 0x1984441497d90ca 0x196c439497f8cb2 0x100a4c0c97f120a) (w 0x9e400a496d92da 0x5bc0a249838322 0x1b943ca86fe930b 0xd1237fc19704e6)))) (q (q (q (w 0xa4c32a498785f2 0x18241f586049313 0x7c01f498b8d7a 0x26361218224803f) (w 0x1aca4c7c28704f5 0x1c4a4c8c20b041e 0x5c40a249938e0a 0x265e2e18602932b)) (q (w 0x14f429f846d12d5 0x18b24ccc4e109be 0x12ec2a0499b8c82 0x1e6c3ce8754933b) (w 0x268605d8144933f 0x268e0a080bb10e5 0x2696460882b0029 0x269e25580bb01b1))) (q (q (w 0x1d624d4c6d50f31 0x26b638d89ab8eb6 0x26c61a489af8a5e 0x150239cc7830e71) (w 0x1d6c39d49b3885e 0x1e6c3ce87148e77 0x1d1a4dbc349136b 0x26ee3a989b98f4a)) (q (w 0x1c1a368c6d10e15 0x1b443a649bd8f3a 0x231441680148da3 0x23164dc8798905b) (w 0x26fe42388e10029 0x207e452881f0029 0x20c641888c90029 0x206e445881b0029))))) (q (q (q (q (w 0xcea4e0c0f501ee 0x270e1ac835d0422 0x14344e2c41d070d 0x271e29e85410a22) (w 0x27124e4c39507f9 0x105c29f49c589fa 0x12ec25a83870a22 0x14341c349c7938e)) (q (w 0x8541ad49cb8a22 0x273e19586b7139b 0x1a2c28383c109c1 0x256e252895a93a3) (w 0x26624e9c9ad0691 0x1b3c37d49d589fe 0x269e0b589a68df7 0x15642ad83330d65))) (q (q (w 0xe1a4ebc1a70352 0x20d400a49d9882e 0xdb426d4835870e 0x1e9438149db86d6) (w 0x277613582d88e07 0x277e2ac855b0d61 0x2786479865b10e1 0x278e454866110d5)) (q (w 0x205e43788170029 0x89237ec6d30df9 0x8fc1ad49e583da 0x24124f4c32b13cf) (w 0x24164548873055e 0xe1a4f5c6611109 0x125c44149ed8a0e 0x1e6a24bc87710e6)))) (q (q (q (w 0x12c4340479b8f3a 0x27c60e781aa93df 0x21dc45682af1241 0x27d6085814293e7) (w 0x211c433823f0355 0x91443349f7926a 0x20ac0d549f793ee 0x1c841b9482b91fa)) (q (w 0x15642ad86b293f3 0x24d442381aa93f7 0x12ac25e8980908f 0x65c36686ee93fb) (w 0x1bbe05b81408d9b 0x190434049ff820e 0xba2501c4bd1403 0x281618a83570412))) (q (q (w 0x1a142ad864513e1 0x18aa4f8c18d0d02 0xbaa503c5550ab6 0x41c4164a098632) (w 0x51a505c10f0216 0xdb42494a0d8216 0x196c45b4a0f86d2 0x196c4904a1190d6)) (q (w 0x9341ab492190ee 0x2856320862a9427 0x16aa4d4c9a90e69 0x1a2c35f4a178a92) (w 0x286e08481409433 0x1d4c39ac7a50e69 0x287e21789ca943b 0x10023a4c79d0e91)))))) (q (q (q (q (q (w 0x11142664a21872a 0x219c12689429447 0x221450f887e944b 0x19f250fc86f10f6) (w 0x15f44804a278c82 0x28ae129835a9453 0xa5423e812d0161 0xf3426d412d811e)) (q (w 0xbe417b880e945b 0x202c17b889c945f 0x1fc418488669463 0x204c42880149467) (w 0x22f44138014946b 0x15542ad8628904f 0x28e60f98224946f 0x28ee2ab855b0cfd))) (q (q (w 0x28f61d883b70c11 0x100c1d883e10881 0x1b3c3c04a3f8802 0x248c27789089483) (w 0xfac2ee4a439006 0xe042204a458ab2 0x1e943b74a4786fa 0xc040f182da8f4b)) (q (w 0xb440d082cc9493 0x67c0d282ce859b 0x292e117834a85a3 0x182430283eb0bb5) (w 0x502526c1a303b2 0x1dba527c0bb02be 0xdb4246476f92aa 0x26d41a34a5186d2)))) (q (q (q (w 0x295607a814094a7 0x5252bc28f0675 0x176a52cc0c1017e 0xa3c1754a5b8ab2) (w 0x7ac1124a5d850e 0x2986087814294bf 0x1b02531c99305b1 0x437286c18f2a)) (q (w 0x58c0a14a65832e 0x29a63cd877e94cf 0x20c2535c0250801 0x8240ff4a6d8212) (w 0x1c1c3ce86f894df 0xab415787ea8e0f 0x29ce4c9834694e3 0x21924c9c99305b5))) (q (q (w 0x21a253ac89f03c6 0x43c26f4a77855a 0x29ee20f838694f3 0x1a92369c6d30e19) (w 0xc04400470d8b6a 0x29fe18086a294fb 0x1e62540c0bf028d 0x58c0a24a838e0a)) (q (w 0x2a1e27c869e950b 0x2a2602780510b65 0x1c62545c3cb0805 0x7d411246cf8d9e) (w 0x1b3e3678780951b 0xbb23c0c50313d9 0x44426f49ed89aa 0x2a463c18772951f))))) (q (q (q (q (w 0xa5c3584a938e12 0x8441124a958d6e 0x7241124a978416 0x2a6e0f185949533) (w 0x2a4e2ca8a9305b5 0x17623b8c79d0ee1 0x16d435b45ff8bfe 0xdb42714a9d85e2)) (q (w 0x1e5439f4a9f86d6 0x1e54399473f8e42 0xdcc1de87210e67 0x2a860b88140877b) (w 0x14ea4e2c4fb1389 0xc6435a4aa38846 0x2a9e11585f8954b 0x2aa6430822f0f89))) (q (q (w 0x2aa2555c21d0462 0x16dc3524aa9929a 0xac615888b6955b 0x1eca557c3910801) (w 0x114c2714ab180e6 0x16dc2fc4ab38d22 0x17b41ca8402956b 0x27262f689c8956f)) (q (w 0x1fda55cc4fd070d 0x9c2494abb8602 0x11d41c34abd8046 0x2b062f883fe957f) (w 0x51a561c04f0449 0x6941344ac58212 0x2b2603988a6958f 0xe1a565c477070d)))) (q (q (q (w 0x1afa566c4a1094e 0xe5c2494acf8bc6 0x2b4e25c838695a3 0x19f434282930ca5) (w 0x2b5e27d8ab895ab 0x996133819f04c9 0x15dc133c6350cf9 0xa9c2bb868495b3)) (q (w 0x2b7614382c895b7 0x74456fc1d50d09 0x8a40f6826915c3 0x7dc1144ae3844e) (w 0x276620e89d895cb 0x273652282191399 0xff2522c5f10805 0x16a2573c5e30846))) (q (q (w 0x1f3c00a4ae98d2e 0xa3c1ad47cf8fb2 0x6941318aeb86ba 0x1e643524aed8342) (w 0xfc04046d58daa 0x1c82577c08504ae 0xac1b980010d82 0x32405380a3005e)) (q (w 0xd62015c14b018e 0xbe4c7827b0512 0x9be136826f14c9 0x1ab635682970ca9) (w 0x14f2360c5ef15d9 0x2bc6247872188de 0xb3a0ccc1990029 0x2bce1ad835903a2))))))) (q (q (q (q (q (q (w 0x2b5257ac42f070d 0x50a57bc67d0ab6 0xca409c4af9821a 0x15041f4853c95f7) (w 0xdec1c084c515fb 0x50c04a899495ff 0x2c0e18a82ec9603 0x8441ac4b058d7a)) (q (w 0xec429e4b0786ba 0x11dc3584b098a7e 0x23dc07687fe9617 0x2c3e0b78142961b) (w 0xde0d18037070d 0x14b2588c3ab0739 0xe0429049d393a6 0x1054298451f8a3e))) (q (q (w 0x2c4e3ad87848a43 0x137c58ac47b0c51 0x5ac4ff4b1788a2 0x17a41e583fc9633) (w 0x19f40ec86809637 0x285e2f38a16963b 0x2c7e27183e309bd 0x2c860c0842b0a7d)) (q (w 0x2c8e1d983a90ae5 0xf5a592c4a9091d 0x2c9e26f84db00a2 0x10ea594c309068d) (w 0xdf429d853d02f2 0xfbc2ed4b2b8702 0x2cb608782ea8bb7 0x1b5626586d50e8d)))) (q (q (q (w 0x1642597c2590c09 0xebc01f4b318b6e 0x15f430440218042 0x2cd60ba83589667) (w 0x2cde25d84b5070d 0x2bd2569c4b315a5 0x8542ed4af58852 0x1d2a59cc6090c06)) (q (w 0x132c3b9c7730f06 0x6aa3c1c3bb0b2e 0x6e40da801503da 0x18142e883869677) (w 0x1a4c35f4b3d947a 0x2d0634386b0967f 0x133a5a1c3950925 0x2a641144b4589d6))) (q (q (w 0x13344dd852c9533 0x2d264a6834a968f 0x1d625a5c1670289 0x8e42fb47599626) (w 0x2c4e07c81428473 0x50a11cc5790471 0x2d360b0857981f6 0xfea5a7c1670279)) (q (w 0x2d462988a1d943a 0x1fc25a9c40b0be9 0x21825aac14f01ee 0xcb41ac4b578816) (w 0x1ca6394837296b3 0x1afa5adc0270add 0x2d7e2f48b5d8d1e 0x1a925b0c5e90d7d))))) (q (q (q (q (w 0x56c1a38b63936a 0x108c1ff4b6585f2 0x2da627787f096cf 0x2dae3ae871d1651) (w 0x123a5b6c1490285 0xb625b7c48b004a 0xffc4294b718602 0x17d43ac852a96e7)) (q (w 0x2dde0b6814496eb 0xd5a5bcc17f06b1 0x179c35f4b7b84b2 0x17e25bfc68f16fb) (w 0x12a429d4b818816 0x2e160b287f09707 0x1afa5c3c9bb0a5d 0xfac29d4b898bbe))) (q (q (w 0x72c3424b8b87de 0x1f425c6c5850ade 0x2e3e0a4815b1342 0x2e462fa8a690d3d) (w 0x15b42b780270739 0x15b44b385749727 0x2e56229897c92cf 0xffa5cbc57d0cf9)) (q (w 0x19045a04b99879e 0x2e763a9852e9737 0x204e428881314b1 0x213252cc15d0f59) (w 0x144c5cfc1711466 0x2e7a5d0c53b0a82 0x2e841f4853d02ca 0x150c0bc87ac973f)))) (q (q (q (w 0xdca5d0c405081e 0xa3432a47278e4e 0x2bf25d1c6290c66 0x10641ff4ba582e2) (w 0x2d725d3c5df0786 0x2e9c1c34ba98bbe 0x1cfe39f8372974f 0x138a3a6c75b0e99)) (q (w 0x25543a34bab8226 0x25562818b408e8f 0xf525b5cb6b0a59 0x2eb62d585a900a6) (w 0x2d025d7c0e3028d 0x1ac44334bb18a1a 0x15025d9c4e509d6 0x2d025dac53f08ea))) (q (q (w 0xe542454bb79396 0x2eee54186a29773 0xd2a5dec57d0c05 0x73400f4bbf855a) (w 0x6ee0c681ba803f 0x19420e6c36d08b5 0x156c329445b8ab6 0x152e0c9854a8ca3)) (q (w 0x9f21cec3690739 0xdb422f427d8322 0x7ee0c781fa88bf 0x7f20ffc18f03fd) (w 0xdac1ea41fd831e 0x11761b6845c87ab 0x9ea230c36d08c1 0x156c4c4427b8322)))))) (q (q (q (q (q (w 0x19562ad86548ca7 0x17621ecc36b07b1 0xdac1eb45d98ab2 0xf4e1b583d287af) (w 0x162a4b5c36b12d5 0x15642ee458b8aae 0x17562ac85d48bbb 0x263a2ebc5590bad)) (q (w 0xcfc55449898322 0x29be0c78a6e931f 0x285a554c3691621 0x11ec3564a178d1e) (w 0x7a60c381e88d5b 0xefa1c6c3610719 0x153c2bd43bf86c6 0x18fe2a9863e8af7))) (q (q (w 0x1702139c18904e5 0xd9422445c18aa2 0x79e0c381e68893 0x151a0c2c1850365) (w 0x15642ff41b38316 0xbe0c8802e8a8f 0x1bfa2ffc691162d 0x143c59546ff8312)) (q (w 0x2c5e0c78b3a9623 0x2364c6c90001 0x1b0c00046cb8d96 0x1b1636280008d87) (w 0x65a000c6c70001 0x1b9c0cb46c78dca 0x1b9e37481968dcb 0x65a374c6eb032d)))) (q (q (q (w 0x1c8c1b941978dda 0xdce39283728dd7 0x1b7a331c7910cc5 0x1e4c36c46df8f3a) (w 0x1b863ad86e08db3 0x1b8a36dc71f0db5 0x1e543af46e38e3e 0x1c7e3ca872a8ddb)) (q (w 0x1b0a391c7970ec1 0x1e5c37246c38f2e 0x1bae3cb86ea8dcb 0x1b9a362c78f0d89) (w 0x1dec00046e78f1e 0x1ba63bd86e88003 0x1cba1b9c77b06e5 0x1d443a147258ea2))) (q (q (w 0x1b263a886c88e57 0x1b5a393c7510e4d 0x1c4436546d78e22 0x6360c680148d97) (w 0x520cec19d0029 0x63c00a41938326 0x6460c88014831f 0x520cdc19b0029)) (q (w 0x20cc00a47119046 0x1d0e41f80148e5f 0x523a8c83b0029 0x210c00a475b8fde) (w 0x1d8641b80148ebf 0x6aa00ac7ab0029 0x340d54007800e 0x4600881aa801b))))) (q (q (q (q (w 0x6ca0d5c8250355 0x152a0d9c54d06ce 0x156c356454b8aaa 0x64e1b781928d5b) (w 0x1cba388c35f0e21 0x23340d5472f9196 0x151e1f585468357 0x2d9a3bdc5eb15c9)) (q (w 0x1a544b1478f8bc6 0x1d0e46c87428f23 0x1d6a3a8c8d50ea1 0x23743af475b8ff6) (w 0x1d8646887608ebf 0x1cda00ac7b70029 0x3b45b847938e92 0x1e5e34386be8f2b))) (q (q (w 0x1e7600680070321 0x1c023d5c2f7068d 0x1fbe13984490e56 0x7f2411c04f03f9) (w 0x209617782eb0416 0x1652419c00b013a 0x1b3c2fc483785aa 0x38c0a1483b8692)) (q (w 0x2c52421c4cf107f 0x11c431948cb88de 0x157435f48cd8c56 0x258e240897d0cfa) (w 0x214c572c5ed0d7d 0x2cae2f086be962b 0x159c35f4b3b90c2 0x258c5b3c8550916)))) (q (q (q (w 0x1284569897c92c7 0x2174428896316e3 0x219432c8b6692c7 0xe1c4b184770c86) (w 0x296a4b1c85110ba 0x2d9e3018609042a 0x21945e0c65b1091 0x258c31486431787)) (q (w 0x258e428885d070e 0x2f1635a82190bb1 0x19844244bb19762 0x11345e4c855178f) (w 0x214442e838712c6 0x2f2e07c82ea92c7 0x1014212894d0bf1 0x2f3e18386cc979b))) (q (q (w 0x2f460a1810b0325 0x3b435288c5099d 0x2c425e9c30109de 0x16dc5e987f116e2) (w 0x214c1dd884b10c2 0x1a1c433869110ae 0x21741c389630d26 0x2f565bf885f10a2)) (q (w 0x2f0c5ebc643172d 0x2f6e07b814297b3 0x2f625eec32906b5 0x21741c38bd516e2) (w 0x2ee45e44bd590a2 0x1b3c1a44bd988de 0x25345e68bdf85f2 0x16dc0b88425109a)))))))) (q (q (q (q (q (q (q (w 0x14f4551814910c2 0x219c42f8bd90a76 0xe1c5bf8bd516e2 0x212c343885110ba) (w 0x17e24b1c9630d26 0x1e7c2078aa39482 0x5bc35287ad129a 0x2bf434e8ba5173e)) (q (w 0x2bf40b28b6916e3 0x2e7e1f183fe96d3 0x2cec27285b716e1 0x21842db8b6896e3) (w 0x2da65b8853b0852 0x2dc63d285450b21 0x2dfc42f8b6912c5 0x17b45cf853a96d3))) (q (q (w 0x2d8c1a44bcd882e 0x2da45e6885297ab 0x2e843f84b6992c6 0x2f3604c81cc9743) (w 0x18ca5ecc09f0399 0xa540574be18a8a 0x5040988135011e 0x6cc365876497c7)) (q (w 0x10ac0bc853e97cb 0x103c41d4be78a26 0x1eb44a6830917d3 0x5240b8816f109a) (w 0x2f242548bc297d7 0x29a43504b6996d2 0x2fbe060814497db 0xee45b9c3bb16e5)))) (q (q (q (w 0x440e6862897e3 0x2fd6115834897e7 0x3400880071469 0x2fe6221862c97ef) (w 0x16145f94bfb84d6 0xc9c35f867f0aba 0x214a5f9c64106a2 0x1afc2fc85ed081e)) (q (w 0x25341a487191482 0x2fcc426816f0f5a 0xbc4430853f0292 0x16d42e683eb0ba6) (w 0x25f43208b9b0d6a 0x1444264838110ba 0x25f64b18b6910ce 0xbac17485d31045))) (q (q (w 0x4525fec6b717e7 0x110c5f04bff800a 0xfac5c14be184d6 0x14444be8bc31736) (w 0x25f64b18b6910ce 0x2f225b4cbf110bd 0x258c5e18afd0952 0xeec5e987f102ca)) (q (w 0x105c43088530b6e 0x219c5bf885f0852 0x25f434386931096 0x15f459c4bf192c6) (w 0x16dc5b98bd29803 0x144c3f88c0110c2 0x217c42e853f07c6 0x8ac5ea4b7390ce))))) (q (q (q (q (w 0x15f430186090b6a 0x2f542db886097ab 0x2e1417c84ef17a6 0x5245b48171109a) (w 0x212c5e18bf116e6 0x1af4343869310ce 0x258c5bf885f12fa 0x25f618c86b69097)) (q (w 0x1a441f08b9509b5 0x258c425885709fa 0xe040b584c496d3 0x2da427e853b0a7e) (w 0x2dce4b1884b10ae 0x424249839b1469 0x2c7c26d83c90276 0x1a4429f8b7308a6))) (q (q (w 0x258c425885709fa 0xf8426d4b6996d2 0x13f43488b8308a6 0x215c5b48bc916e7) (w 0x124a425c9631096 0x12cc5eb49638736 0x8ac178835a96d3 0x2e561c483fa970b)) (q (w 0xfea5f8c8c50999 0x16dc1dd869f1352 0x16dc1dd86d49353 0x301632e88549807) (w 0x8ac35285b50c0d 0x3b45f886a2980f 0x26e42664bf18602 0x1e8c38e834c9813)))) (q (q (q (w 0x1e5430984cc869b 0x197c42446138d46 0x30364258c0b90c6 0x1a8a553c5b5154d) (w 0x18dc2778309136e 0x303e19186b4936f 0x17725cacb950915 0x304e2d98c11841e)) (q (w 0x137c04a80511469 0x30562478b6f09b6 0x13641ff4c178896 0x3066202853e89b3) (w 0x2fc260dc16b1341 0x42451a4bf189de 0x1e6c3504c1d821a 0x94c18a835a983f))) (q (q (w 0x308e2db85f49843 0x18643078bbb0f29 0x2f14358460f89de 0x13825e2c64b1777) (w 0x1a02612c3b901c6 0x2e42613c2a70c6a 0x3b43094b918c6a 0x1b3c2fd461389de)) (q (w 0x17ea615c34b1853 0xa5c22d4c2d95b2 0x30c6115835a985f 0x4e409a8091015d) (w 0x1ac461786b69867 0x10b452c8348985f 0x296630286030456 0x1c6c3d689ab12c1)))))) (q (q (q (q (q (w 0x25863018a59085a 0x258252cc85d17ed 0x29642c08603080a 0xbc41968331109a) (w 0x17345d986b70c92 0x13b43f884e50bc2 0x2ece0aa89d292c3 0xe3239fc73f0891)) (q (w 0x26ac2954bf78036 0x30de05d848e986b 0x30e628b8519070d 0x1de25fbcbf707f5) (w 0x11d458547798d9a 0x30ee0ad83469617 0x122a61ec5b70d3d 0x30fe26583890886))) (q (q (w 0x26422f4c41929e 0x15b2621c4910916 0x31161c985e10afe 0xd6a623c0230375) (w 0xe4c2b64c4984ba 0xb0415d8a589897 0x313e0458448989b 0x314630383b30c09)) (q (w 0x1d8a629c0bb0921 0x22c0d984490e56 0x1e945a284cb0b22 0x1cae34f87991372) (w 0x8ac12e834b1099 0x2d1462784ca8ec7 0x181c3b187ac989f 0x2fdc2028529081a)))) (q (q (q (w 0x1d3c3a5871d0e72 0xdcc3968741189e 0x216c39585bb0dd6 0xdce1dd85e1109e) (w 0x1822294c5e712b1 0x22c5f245bb84ba 0x132c2c880450036 0xdc45fb4763899e)) (q (w 0x1b0c3a0872d0892 0x6c4acc08b0002 0xfec26784cb008a 0x14ac3a987351372) (w 0x313e2a485a897cb 0x11343144c558bce 0x296262bc6870c8e 0xd741938c5984ae))) (q (q (w 0x21343d689cf06b2 0x316e0a4815502a6 0x138422a81031469 0x9741ae410389b6) (w 0x11c1df4c5d82ee 0x31343e8404787f6 0x5540a78c5b109a 0x265e2ef8996877f)) (q (w 0x305634884531829 0x1afa3b6c6cd0ed9 0xe4c2454c4d8d2a 0x317e4cf852c98b7) (w 0x1a445954c618d46 0x31964d6852c98c7 0x82c0fd4c67868e 0x31ae1e884e098d3))))) (q (q (q (q (w 0x31b62ba83ad0add 0x31be177832103f9 0x2eca638c31905d9 0xa5c32a4c7385ee) (w 0x313c1f18bac98eb 0xe6c2484bad8a92 0xbb4144827c98ef 0x265a63dc2ef18f3)) (q (w 0xbb263ec3b1076e 0x27422e4c7f8202 0x2bd429f4c8189c2 0x20ce04f88329907) (w 0x321617582091045 0x16cc57481f10bb9 0x37c09680e095d3 0x128429e412d86b2))) (q (q (w 0x3032644cc83190f 0x310a645c53b085e 0x310a646c37d0752 0x316a647c37d0726) (w 0x15fc5b34c9188a6 0x2c2649c37b0bc2 0x23e06f80e1011e 0xe1a06fc6cd0f19)) (q (w 0x3042282c5090a0a 0x14262d485b307de 0x1a8c15386350cfd 0x1d5438e879b068e) (w 0x2f54202852f0eba 0x1b9c37981e88f1b 0x30460608c7697ab 0x27e23c6c57d0f19)))) (q (q (q (w 0x50a023c0470e66 0x267c352473382c2 0x267e27c83010a5e 0x32563f880fb16d9) (w 0x1ac264bc0270375 0x325c2b64c998b9a 0x273c4264c978ade 0x30021dfc3bf02aa)) (q (w 0x102c4308c018bc2 0xd2a64dc85d080a 0x11b44b54c9d854e 0x32862c38386993f) (w 0x328e25684a3070d 0x312a652c5830ad9 0x1a545be4c4b8b06 0x15b41d58b92994f))) (q (q (w 0x327638e8c9c9727 0x12fe25f84b7070d 0x2b52654c2c506b9 0x15f45cb8cab88f6) (w 0x11d41f48950995b 0x32be2e2860292a3 0x2e561dc84d31729 0x136a658c1d114b1)) (q (w 0xb143424c819902 0x32d617c83469967 0x137a65bc76b0af5 0xf2451a845501fe) (w 0xbe41a440ff8206 0x8c0e581ba9973 0x1a1465dc4910ae2 0x1ada65fc393197b))))))) (q (q (q (q (q (q (w 0x1ad2660c5cb0642 0x9f2661c64d063a 0x331617482ed0136 0x331e1be83b315a9) (w 0x17d2664c5770ad9 0x1d5c520869f15b2 0x51256cc7550f36 0xcc435b4ccb8292)) (q (w 0x2df2666c6890b96 0x7443424ccf8d12 0x170c2ef85890c0a 0x334e1be8c0c99a3) (w 0x33561f083e31705 0x17ea66bc6d10999 0x2d244264bdf97be 0x336656c852e9693))) (q (q (w 0x336e197833114b1 0x2e82620c9b91881 0x274a5d0c4e509de 0x1a2435f4cdd85f2) (w 0x32be57a8cae99bf 0x122a670cb7f1815 0x294c3514ce3875a 0x33965c68c9694a7)) (q (w 0x339e1d583b70a51 0x2d5a674c5830cf9 0x20444278be50afa 0x102c2db8b7496af) (w 0x33ae2be886096eb 0x217c5e1857716ea 0x19fa676c4eb092a 0x14b4322875d193a)))) (q (q (q (w 0x95412d815b14b2 0x16ec304884d0456 0x103443087ad0bc2 0x213c5f284050816) (w 0x2f0c605860b1022 0x120425887d10b77 0x125442f83bb1786 0x1e3264ecced09d6)) (q (w 0x32745e44ced85f2 0x327642c8ce110ce 0x13b435a8cdb0fe1 0x2d5c2c28cef89ca) (w 0x33c64d6853096af 0x102c426815b068e 0x1fc443082f1065a 0x139427689610d6a))) (q (q (w 0x2d5c33f85bb054e 0x120465184b10fa2 0xeec305885d10a2 0x2f0c320849510be) (w 0x1ad24b0cc0b0d0e 0x25845e44b578432 0x25866708859193a 0x1df4620c7351881)) (q (w 0xeec20585b70bea 0x217c5e18ceb09d6 0x118c2654c9d8aee 0x14ac3cc872b1372) (w 0x102c2db8ad90d3e 0x118e24084eb0776 0x180c16385d114b1 0x16ec20287d116ce))))) (q (q (q (q (w 0x2f0c408884f17ca 0x217c1dd8c0b0c16 0x16ee2f0886709d6 0x126c39585b506e5) (w 0xeec605860b093a 0x187c61b437389d6 0xdcc3e882c7192e 0x191424085e10b76)) (q (w 0x118c4308685054e 0x219c64e867d0c6a 0x2f0c605860b10be 0x31043a943739792) (w 0xcac0aa884c88c7 0xa3c66d8a590fe2 0x1df45b888ca8b77 0x16d41f785f5070e))) (q (q (w 0x14bc2dd86b50d66 0x2144205858308c6 0x1a0434383bb10ba 0x190433e8577163a) (w 0x217c6758bc31816 0x302c1b986410cfa 0x2c746778bc91786 0x25841b986410d0e)) (q (w 0x338442c8bc31816 0x18fc1b8857a86e7 0x1ba437287890ed2 0xa14231c20506e3) (w 0x17e434f86a5038a 0x1d5c3aa8a410f36 0x102c2db8b750a56 0xf9426d45bb8c16)))) (q (q (q (w 0x16ec59d46e587de 0x217c332881110b6 0x302c3488bc3092a 0x1cae2838b9a8b77) (w 0x328c37285bb10ce 0x2f0c42e885108a6 0x21645e48c0b0d22 0x16ee1b9885719c2)) (q (w 0x1a4422980fb09bd 0x219c27c87f11792 0xdcc42b88591816 0x328a3b4c5bb09ca) (w 0x1b9634884530dca 0x13943b48b9b1792 0x2f0c42e88510b76 0x16ee605837310ae))) (q (q (w 0x218431485b71721 0x15dc64d857d0abe 0x122c272886710be 0x2e5460e8ab28ed3) (w 0x18d434f87990e6a 0x2dbc60a84e50cfa 0x219c2db840b08a6 0x25861f483868f13)) (q (w 0x19f432183931802 0x122c3b4878910c2 0x21744288c1508a6 0x136a3b4c69110be) (w 0x1da45e447898d22 0x1e023b4cbc31816 0x214460a845319c6 0x190433e8bc910ba)))))) (q (q (q (q (q (w 0xdcc42b85bb0ed2 0x21645e18c0b19c2 0x16ee2058c2286e7 0x1da632282750c59) (w 0x1b9665186e50e55 0x180c30485c71961 0xc8c28e45c78bbe 0x1a1c3208b9b0d66)) (q (w 0x18a45ec862a8e57 0xdcc2c1884a9677 0xd5a5b8cbc31816 0x179c6254b75862a) (w 0x1e943b14b918a92 0x26a434f87991372 0x338442f85b70776 0x219c3058811109e))) (q (q (w 0x12e45b8867d0c6a 0x2f0c1b98c0b1096 0x28cc529476390ae 0x1a445be49a9909a) (w 0x12e46488bc89467 0x1d8c5e18c0b1096 0x6044d4476386e6 0x1eb42a0814902f2)) (q (w 0x219c3b18405081e 0x1a14153867d0c6a 0xdcc42584b916e2 0x2d223b1cbc31816) (w 0x324a4d4c14902f6 0x19f434286450b8e 0x1d8c4308af50b0e 0x12e4669885d10a2)))) (q (q (q (w 0x2f0c1b98c0b1096 0x12e41d9853a8b8f 0x2f0c1b98c0b1096 0x14f421889a88ec7) (w 0x253455149a98a76 0x26a4218817b0e32 0x16dc4d4c53b0a7a 0x1a141538ce110be)) (q (w 0x2f0c25c8ba10ec6 0x212c27787f109ca 0x219c42b8c0b06e6 0x12e464547638b8e) (w 0x28cc3b14aa39096 0x171c2728aa310c2 0x1d8e5e183731816 0x16dc4d48beb0fe1))) (q (q (w 0x1a14153876310be 0x14ec29e84050766 0x171c2728aa310c2 0x302c42584b910ce) (w 0x33a22e3cbc306e6 0x212c25c85c70c82 0xdce5e18c0b06e6 0x32522e3c3010c25)) (q (w 0x17141c34613829e 0x17b41ca856c8ec7 0x2d5440981449353 0x1e42409c14916da) (w 0x173425f4a3388da 0x2d2610781fa9547 0x15d25aac64f0d01 0x26a42c28491188e))))) (q (q (q (q (w 0x192c1c34b71872a 0x2e862e586b2972b 0x31325e1cbc5070d 0xa9c3414bc58bd2) (w 0x2f963ac85f897b3 0x30ba5f5c50509c1 0x305634483870b92 0xe3e1be838f1885)) (q (w 0x28ca5ccc5e91731 0x13642704a3388ea 0x13661e585e90f22 0x2c5260ec5ed1441) (w 0x17b42004b1586e6 0x311e31b86a2985f 0x1472645c4430925 0x9fc37f4c9186fa))) (q (q (w 0x15dc11585f684ff 0x118a37fc67f06ae 0xa142fa85f9038a 0x118c2028a2088c7) (w 0x182c408885b0bda 0x1a7c35287571482 0x217c2db87550f36 0x20460bb835888c7)) (q (w 0xdcc42984631791 0x1e2c31f446390ce 0x191452c478b8e4e 0x1a041ac821103aa) (w 0x12c4162835d1966 0x204c5c787d1109a 0x5244328bc710aa 0x216e1628b349027)))) (q (q (q (w 0x338423188130a59 0x118e4308c0b10b2 0x2afa409c6871629 0x204c2314b8f87c6) (w 0x2dc2231cbc11816 0x2f242f68bb90c4a 0x2c541b98853092a 0x37c31f481390ca)) (q (w 0x1134321862881bf 0x118c4098c0a8c7f 0xf9430144639782 0x178c2be89c91027) (w 0x21446518b158832 0x2f241b9885310ba 0xf0c1fe4bc788c6 0x29ee20c8a7a992b))) (q (q (w 0x2e5c5dc861f1351 0x161c5b34c9b8afa 0x32762f18387083e 0x302c2318bc71935) (w 0x123a231c37310a6 0x118c5e44bc788ae 0x2c2c1c3446390ca 0x118a585c5c318fa)) (q (w 0xe0426044639782 0x1440a144c186f6 0x9ea5e4c4031783 0x204c5b34c7d8512) (w 0x326e0b1835a9027 0x14c2597c581165d 0x336e2fa8cb18eb2 0x26a42bb8c1d080a))))))))) (q (q (q (q (q (q (q (q (w 0x122c26b840299c3 0x21641ca8ce1092a 0x301435e837310a6 0x1a5442f88610b6e) (w 0x216423184eb10ae 0x338e2be89a889af 0x214c42a865710ca 0x152c26b8ceb86e6)) (q (w 0x118c27588570d2a 0x219c431885110b2 0x40a26bc8630cba 0x40e2f483cb12d2) (w 0x215c27c87f109ca 0x214c42c846309d6 0x16dc670496986e6 0x21444b4885f0a96))) (q (q (w 0x218442c837310a6 0x8c07f838690bf 0x288424885750766 0x17b41ca89a9182e) (w 0x217c24a81030a96 0x1fc4272885d10a2 0x219c275885709f2 0xdcc429885908c6)) (q (w 0x3fe26b8863180a 0x107c1c3844b1809 0x214426c87910832 0x13ac42b84e510ba) (w 0x214c431885908c6 0x1974675410386e6 0x135c07f81030a96 0x3fe433886310a2)))) (q (q (q (w 0x30ba081c15f0285 0x1a4457244d78732 0xdcc42980ff09b3 0x216443384eb10ae) (w 0x11b422f40ff88c6 0x124404c8bb890bf 0xedc4b34861872a 0xb1c34249698ada)) (q (w 0x17b45454c058b0a 0x17b41c88ca49517 0x30be0e481ba982f 0x17b407f87971815) (w 0x17ea07fc37310a6 0x10542908ca58eb2 0x21542588b7099c3 0x152c32b865d10ca))) (q (q (w 0x1f4443188510d2a 0x13ac42b80ff0c26 0x214c42c846310ce 0x214c2f686bf06e6) (w 0x1a4435f461386e6 0x118c275885710cb 0x17b4433861310b2 0x98a309c37310a6)) (q (w 0xcb459a835b0582 0x5743e8884d139e 0x314a3d6c7ad02b2 0x1e5c309486792b6) (w 0x5241df4b359816 0x1ad41498c58877f 0xcb44e7835906b6 0x3dc4bd8a3496e3))))) (q (q (q (q (w 0x56c3e8873301ea 0x1fc40a48b71109a 0xefc3f887ad077e 0x184c59a86bd0bc6) (w 0x118c27280ff0292 0x3fe1b9885310b2 0x2aba1dfc98305d5 0xdcc4298cd313b2)) (q (w 0x3fc606885110ba 0x118e4ec840081ff 0x3fa309c6d105b5 0x3fe1b988530bda) (w 0x1a021b9c9cb1829 0x11ec1c346d18c9a 0x1fc625c89ca8f5b 0x1ad2426c5410a7e))) (q (q (w 0xfbc30148518c92 0x15f42b64859870e 0x28d620b8ad290bb 0x1a1259ac69115a9) (w 0x8543594b718586 0x303623b86509817 0x2f942904c158cfe 0x7742c94be5882a)) (q (w 0xedc0ea858a98a7 0x334e07684cc98b3 0x33ae01180990319 0x3372677c0c1028d) (w 0x3d440b4cdd89d6 0x2dae27c8b6a99e7 0x33d618484f913a5 0x17e267bc2b91105)))) (q (q (q (w 0x2ec3e94cf9881e 0x33f6039884899f7 0x32e267fc04f031d 0x33ea680c4eb135e) (w 0x149c4418497093e 0x33ee2a485b2892f 0xf62681c3091109 0x1a92682c4030836)) (q (w 0x11b44b64d078602 0x342656883970922 0x32e2679c0f719e5 0x7e41774d0b96c6) (w 0x343e3678ab49a1b 0x344624f82b918cd 0xc0c1a382830d45 0xbe44c98cb88507))) (q (q (w 0x144c28783869a27 0x345e3498b2a9a2b 0x138a639c4ed18e5 0xa241774d19821e) (w 0x3440b4d1b85da 0x1fca68ec87b0022 0x340e28985111a06 0x347268fc4ed168d)) (q (w 0x15146644d1d800e 0x11dc23686289993 0x348e12782249a43 0x732692c5491a41) (w 0x11d455c4d2788da 0x89c53782289573 0x2a3e34c8a8e94df 0x1ada13bc2770c5d)))))) (q (q (q (q (q (w 0x32bc5694d298d1a 0x5940a14d2b8966 0x2f32697c0f91a5b 0xf841ec4bcd88da) (w 0x34ce4dd84ca9a63 0x41c40b4d358a5a 0x21ec68e4d378216 0x34e6212853e9a3b)) (q (w 0xd6269dc2c106b9 0x2f7269ec3250576 0x9e41754bdd84a2 0x350619283589a7f) (w 0x20404281d30041 0xca41928d1c8043 0x351627c87f29a87 0x304e62785491825))) (q (q (w 0x313e13a86450c55 0xd72339c6730d3d 0x1cc4384d4782da 0x352e0da82229a93) (w 0x353618a83131a39 0x353e176809b05d1 0x354615d82c11a39 0x354e4e88391070d)) (q (w 0xab44f984b10fc1 0x29245418aac93e7 0x1e0426f4a838602 0x32ac33e4d558d16) (w 0x355e20f83fc9957 0x12426acc28d04f9 0x8926adc48b19d6 0x1a645d54d5d841e)))) (q (q (q (w 0x11d434a84de9757 0x2b126afc38707ae 0x264c1a44ac5817e 0x358e144833c9ac3) (w 0x20c26b2c85f0921 0x25c0c84d678182 0x138423789609ad3 0xa3413d496189c6)) (q (w 0x10026b5c6330c52 0x35b65228d319a62 0x29ba6b7c3550305 0x12426b8c229009e) (w 0x286a64fc401193e 0x114c3194a1b817e 0x18a414686329ae7 0x9ec3194d7588a6))) (q (q (w 0x31ea6bbc4531aea 0x2c7c6af4d7983e6 0x343c65c4d5f89c6 0x17941124d0f847a) (w 0x63c0c682289af7 0xda41b58a449afb 0x35e06b8d6e9aff 0x20b26b7c5f11441)) (q (w 0x6ea6c0c0c1017e 0x360e2b68575039e 0x1f7a6c2c0f7027d 0x2fc0a24d8782b6) (w 0xbdc0a883489b13 0x27ce4f988769b17 0xe5c568846d0921 0x29b60868a6c872f))))) (q (q (q (q (w 0xbb4177831304f9 0x1c1c16b4d8d8d32 0x16cc5a485a88e0f 0x363e05f81409693) (w 0x36463ee80bf0f9d 0x25826c9c3950ae9 0x258620183ff0752 0x360a6cac393070d)) (q (w 0x1a446bb4d97872a 0x35966b284929aef 0x14ce55a87590a65 0x1ad435983ef0a39) (w 0x366e31582e11b33 0x1ec26cec4f91505 0x2fb42fb4d9f8466 0x1a1434085770c6a))) (q (q (w 0x368651d893097db 0x26a26d1c5e919bd 0x2efa6d2c5550aae 0x327c5a14da78462) (w 0x88264fc395156e 0x153453246f78dee 0xe542b94a6586ce 0x36ae03987be9b53)) (q (w 0x2c7414783510591 0x309c3514dad8d02 0x36be10c85dc984f 0x357a6d8c69905d9) (w 0x283c249848f0726 0x113c23a848e9abf 0x3ec28584e09b67 0x31bc1754db58d16)))) (q (q (q (w 0x117423784e098df 0x2c061445d9756 0x15f42b74bab8006 0x9b417e82d69b6f) (w 0x36e62d183d884db 0x1d8a6ddc09b028d 0x28c08c4763947a 0x161c30140a381ce)) (q (w 0xb7c13d45878bc6 0x1acc1f182890b62 0x16c26dec5c91682 0x2d0435984d305be) (w 0x134e35789ec85bf 0x13822ccc5990d7d 0x134e26986b505c2 0x1664269859b0d7d))) (q (q (w 0x2cec33f898905be 0xdb41c38ca3076e 0x18ac314809f1b7a 0xb22269cd210c82) (w 0xc6459d872b0956 0x368413d86b305be 0x134c0d481a30ab2 0x27c6de86651a42)) (q (w 0xb7e320862b0c52 0x1e742e583210d65 0x19f44c482870aae 0x27c16f8681163a) (w 0x1904315862906da 0x16ac1f285b285bf 0x23bc03987c489a7 0x166e20785fa8b33))))))) (q (q (q (q (q (q (w 0x200a2d8c40b19b5 0x13e429645cb8612 0x21d433088f68d5f 0x27ae4f589068e57) (w 0x134c2d58daf05d9 0x79c36486f493db 0x1f1c12588b483cf 0x25f6346897c8deb)) (q (w 0x24bc00680070e85 0x91411f800699b7 0x34003881a9a43 0x1a641774daf912e) (w 0x4243774dbd821e 0x36fe2f782248ddf 0x1c0c7818d0445 0x36ba6e0c1ab001a))) (q (q (w 0x1a4c13e4daf8022 0xbb26e1c2ed05ce 0x37026e2c1ef0216 0xd345564dc18022) (w 0x371e184815109de 0x8924c6c5e51319 0xfac52d4dc98bd6 0x372e302860914b7)) (q (w 0x373605b8107028d 0x373e083810b103d 0x15d26e8cc6d0739 0x15242b74dd38a92) (w 0x375e14782e89bab 0x13826ecc46f0399 0x72c1134ddb8d32 0xa1c6eb4ddd83a2)))) (q (q (q (w 0x103420a88ee9baf 0x13ac276880e9bbf 0x42c08388309bc3 0x5ac0a24de39126) (w 0x379e2f882249bcb 0x37a6489849f0fbd 0x311a6f5caf50c11 0x1cc446434d869a)) (q (w 0x1b343b281b2988f 0x37b61dd83fa8d9b 0x4e26f7c0f51b1d 0x37c6289853f07da) (w 0xf5a6c7c1071b1d 0x2a026f9c4e3163e 0x2b140c74df5820e 0x43c34c8a9f19de))) (q (q (w 0xb0c0034df783e6 0x43c6d84df9857a 0x37ee2f385729b63 0x1eba6fec0730f5d) (w 0x1a4c69f4dff9a92 0x200427c89149a7f 0x1cc4724de19bc2 0x43c6774e018f7a)) (q (w 0x381603987c29c07 0x3592703c0730f91 0x2bf42914d658d26 0x19043594e098a7a) (w 0xb9c04b8dc29c17 0x383e2f684029c1b 0xd62386c79b0e19 0xb941144e118626))))) (q (q (q (q (w 0xfbc2ec42e58d7e 0x385612281aa9c27 0x4bc09983f100d1 0x25c62f589709c2f) (w 0x25c270cc1f50b65 0x18d45fc49718046 0xdec1be852297f3 0x290e6f08a429c37)) (q (w 0xd7270ece1b1611 0x384c35a4e1f8586 0x15ba710c6b31c27 0x388e34b86930a96) (w 0x38962158431070d 0x1472713c023044d 0x30e41f489cb0f02 0x2b4c3404e2988f6))) (q (q (w 0x10f41bd843e9c57 0x10fe1c08438887b 0x362716c40b0a5d 0xc641ab4e2f806a) (w 0xdd457a8c929c63 0x38a435b4c9386fa 0x17843024e298d66 0x335a71ac57d1c67)) (q (w 0x2bd429d4cd781da 0x38e6147867e9c6f 0x1aea71dc2c30cfd 0x133a71cc64d1c72) (w 0x10cc1c34e3d8776 0x14f423d8e089c7f 0xcbe19786b49c83 0x764721c3b70b15)))) (q (q (q (w 0x6541394e458cf6 0x1b243788701030a 0xb5c16d80190112 0x1c4c4ae87050442) (w 0xb6a0cac1e3068a 0x1c4c139c705008a 0x6560f18345032a 0x164a139c1e304e5)) (q (w 0x16142b7470183c6 0x39262c183869c8f 0xce2725c5e30c11 0x1aea19bc337034a) (w 0x2852198cc390662 0x8fc11243398d0e 0x39361d9858a942b 0x2bf429e83b30f59))) (q (q (w 0xe0421d4e4f8a82 0x2b5429d8e5186fa 0x4340c64e539956 0xf2426e4e558212) (w 0x17ac66f4e5789fa 0x39660fb822499bf 0x372c33f84770ec5 0x73c11347638d0a)) (q (w 0x2fc6be4e5b83aa 0xdec1ec89529cbb 0x397e2c48dca92a7 0x37e400680110ec1) (w 0x398616182bd124e 0x3702705c6871c15 0x1afa731c555036a 0x94c68e4e658bde)))))) (q (q (q (q (q (w 0x102c4384e6784b2 0x95c68e4e6990fe 0x14044cc4e6b84a2 0x14fc25089d89333) (w 0x39be56685409cdb 0x39c657a8e2504c5 0x26c2739c40b0a61 0x2ae24d8c2f702aa)) (q (w 0x2e440b4ab9894e 0xe042614e75816e 0xdbc2a54e7786f6 0x151e10a85468a97) (w 0x2f32675c36d19d5 0x15642ed4bcd890a 0x31563478c548bb7 0x3492661c68d1985))) (q (q (w 0x17845de4d258d1e 0x5d60ba8d3c977b 0x2cba5c7c36b171d 0x1a446b94b2f8bc2) (w 0x255632389549a7b 0x3252660c6891981 0x443ce4c958bd2 0x313e3498c4e8f3b)) (q (w 0x161a16fc68705bd 0x17bc6a5441f883e 0x352e05c8b4a8b0f 0x364a6b9c6bd1c45) (w 0xec46464d938bda 0x388e2568c8e991b 0x29924f9c33f13e5 0x17ac72c4a658316)))) (q (q (q (w 0x2c9e4ed8b269cb3 0x1cfa5d1ca371745 0x1a24585473f86ca 0x1e2e2a9878a9617) (w 0x2ba2695c5df1a55 0x1a3c6094ae98d2e 0x79e0c381e69827 0x354a6cbc5ed1b2d)) (q (w 0x155c7274d5386d2 0x33d60aa8cf49c9f 0x397a198c1a70661 0xc5774e5f833e) (w 0x2cf60d38b3c95df 0x32ba5d6c68f1759 0x246844caf8bbe 0x2ec63438bb09a13))) (q (q (w 0x357a73cc69716f9 0x1a346cd4d5f9686 0x1e362f0878c9b37 0x16a42d5805307a9) (w 0x35d63488d7487ab 0x31c23cec1ab0f39 0x12b41c74c718d1a 0x359634c8d64871f)) (q (w 0x327a59ac68b1669 0x179c6094c9f8bda 0x35e60058d789827 0x183a577c16d15dd) (w 0x179c5d6460f8602 0x34460ad8d10975b 0x17626e3c23d1b8d 0xb445ba4e7b841e))))) (q (q (q (q (w 0x36be44b8dae9cfb 0x39fe46686550c55 0x512740c30914a5 0x3d470b4e838046) (w 0x2ae00583250156 0x14a42a48b5b0739 0x2ffe0018bfe96b7 0xd5a70bc3cb12c1)) (q (w 0x26ac29642d185a2 0x23d420687ca9d0b 0x3a261dd8bd29d0f 0x241a1eac55907a9) (w 0x3a2e3ff88f9133e 0x3a362ab85590c09 0x2ab2747ca970675 0x164a748c7550f36))) (q (q (w 0x53c3fb4e938b6e 0x16962d2854a9d2b 0x3a5e2b78c6d0b15 0xd6a74ccb8f0a7d) (w 0x58c2bc4e9b952e 0x16a402981fa9d3b 0x58c5ac45a98b56 0x1db63b6857a96b3)) (q (w 0x19fa6a0c1631a81 0x103c4734e9f852e 0x5241ac4ea18f7e 0x16ac26985dc9d47) (w 0x340088d7c9d4b 0x9140d58d211d4f 0x443af4ea9847e 0x3aae4988007001a)))) (q (q (q (w 0x2f926e8cdd10ae9 0xeec2cb4ead8b6e 0x180c1f98b669d5f 0x3ace27588b89d63) (w 0x2a3612685e51519 0x3ad618a83131b81 0x64a75bc5131599 0x1554003800d0022)) (q (w 0x3aee008818c9d73 0x194275ec1ab001a 0x13bc489465188e2 0x1ba43874ebf901a) (w 0x3b0e31b88829d83 0x18a26e4c1f51b91 0x3a447164ec588a6 0x29a65348ab49d8f))) (q (q (w 0x17946914ec9955a 0x16be2f385ae9a47 0x2ad2765cad91c59 0x1aca766c52f0eb2) (w 0x1a5c2d54ecf8d1a 0x283c1d58abe8b57 0x166a55fc48f0926 0x384c7674ed18aee)) (q (w 0xec43424e138d1a 0x2fe43514ed38766 0x9142c34bf9899a 0x19fc60686848b0f) (w 0x4b2606c2c30b0a 0x5fc1ae853d03a6 0x3b5e2028ec89dab 0x3b661ae85410456)))))))) (q (q (q (q (q (q (q (w 0xd722c3c1f50b0d 0x1af442e4edb82fe 0x38ec15e8eb890bb 0x14c5594e3b8cfe) (w 0xb243404edd809e 0x12040608d909dbf 0x3400887ce9b23 0x3b863f180070fc6)) (q (w 0x3b8e34988330c59 0x4400680070ec1 0x1c0c74ee5924e 0x1c4134ee78022) (w 0x3ba64758011001a 0x2b2775c073104d 0x15f433f4eed81a6 0x3bc634682e89ddf))) (q (q (w 0x4466d865f1ccd 0x3bbc2ad86410c9a 0x2dee1ab825316f6 0x3ba4779c0730029) (w 0x3bd6008800d000e 0x1e7419c865f19b5 0x19946d080111d72 0x34745bd83270656)) (q (w 0x3bde5bd83270656 0x162433f86ab165d 0x19fa597cef716f6 0x78c5494b7b8c82) (w 0x311e62387b09527 0x3bde47383bb1211 0x205a77cc0730f61 0x197c68e4efb8cbe)))) (q (q (q (w 0x3400880070e86 0x15643ce83391dfb 0xb0c15e85cf1d72 0x178464b4eff965e) (w 0x3bc618c8ef09e03 0x3c02781c3191d9d 0x3c1e10e8f058afa 0x2cbc15e82c31d72)) (q (w 0x17947468dc09e13 0xaf47848a59049a 0x181252ccb2f0586 0x179407f4f098afa) (w 0x1f1c03988f09e17 0x19dc1298e329e1b 0x29641958b2f0d66 0x78c43e4b2f9dfe))) (q (q (w 0x1af47844e3390d2 0x3bfc52c8253165e 0x20c4276882c94b3 0x1c4184b2f8eb6) (w 0x1e9a77fc00d0022 0x1a2784c153029e 0x1a609c81330096 0x4ce4a2865f1105)) (q (w 0x3c3e32b865b1101 0x3400a41338266 0x3bfe48c8efe9e23 0x15ba66dc01119b5) (w 0x15ba789c221035a 0x109c7254f158bc2 0x2c7c55f84de884f 0xedc4a54e4b88a6))))) (q (q (q (q (w 0xec44a543ad875a 0x157c4a54f178752 0xeb41c38b8f1196 0x137c58f8a9f1566) (w 0xd6a1d6c4530d22 0x74477f4f1982da 0x3c766d588e69e37 0xd22329c4770ca5)) (q (w 0x1240f44f1f8462 0x15ea024c2d705b2 0x16145b841c18382 0x197c330890283d3) (w 0x1a0472786849207 0x3c860b584bd1c9f 0x3c8e2ad85570cf9 0x2536555894d1165))) (q (q (w 0x390629e86a71c81 0x9825b1cb63130d 0x2d7c440426183a2 0x92c1ad4f2590fa) (w 0xdb41bc8ba29e4f 0x9441ad4f2986de 0x26760b5899c9e57 0x1eea309c613099d)) (q (w 0x5242028079010a 0x3cb6272813480f3 0x4f2797c1710285 0x1c7461d4f318172) (w 0x2f3e1818bce9e67 0x25ec79ac0f71349 0x3cd679a81429e6f 0x13e447b85790ffd)))) (q (q (q (w 0x1c1c1104f3989d6 0x18dc31e86cc8e0f 0x17d41d385308c6f 0x19cc2954f3b8826) (w 0x3cf607c87328ce7 0x13d4278840b0779 0x2ab455a8f3b09d6 0x1c6c3cd8a411356)) (q (w 0x16dc1a487150e32 0x3cee07e89a4877b 0x14ba79fc5491205 0x1cc41c64f4189d6) (w 0x307c38a47318d96 0x3d0e1e68cea983f 0x294c3d086711d09 0x19a46334f458d46))) (q (q (w 0x165a334cf450cd6 0x1c143d282db184a 0x299e07c8a668cd7 0x1a02612c6811301) (w 0x6d47234c67897a 0x38d41078dca9c8f 0x1afa107c9011452 0x10942a04f458bd6)) (q (w 0x12637980489e8f 0x3892379c90310e5 0x3d262a0853d0a1e 0x3d2e0718d2d1619) (w 0x40e07181031619 0x14bc1dc84051581 0x1c2c3a689ab168a 0x23dc275810305b2)))))) (q (q (q (q (q (w 0x3d363c689008207 0x26922cdc23d0b35 0x38b47a64f4f809e 0xd1c38d89ab1302) (w 0x3d4e05b8a549ea3 0x1e6c3738aad0091 0x1d5411a829d0da6 0x102c7168d010eba)) (q (w 0x20a447d878d1202 0xaa415584eb05f2 0x8947138f4e8093 0x2ab47a642a9812a) (w 0x163c26742ab89d6 0x12f4061458f8d4a 0x5140a1853d012a 0x139427787ff02ca))) (q (q (w 0x77411481b90b1e 0xaac47c8f4b05b6 0x1c144dc879b1302 0xbe41a387130e2a) (w 0xa7408146e791ee 0x3c8447c804911c6 0xa9c48282ad0fba 0x87443988c10dce)) (q (w 0x23dc35e88a905f2 0x1b9e34788ff0d22 0x5443ee8f370ffd 0x5140a1809502ae) (w 0x306455a4e278292 0x13942758a4111f2 0xbe44c38b630e32 0x3dc19b4c198b6e)))) (q (q (q (w 0x32c4bd829b134a 0xab45f686450fba 0x16dc60c82a7120a 0x90412389011056) (w 0x8ac71387bb049e 0x5140a180950552 0x23dc47f86e70292 0x1a7443986910d1e)) (q (w 0x1af444788a905f2 0x40c47140cb9cca 0x21cc06589028207 0x1e6c3a48bf88197) (w 0xaa6194882a848f 0x89a373c5e50d7d 0x32a44c04bf9836a 0xe8c235878a9833))) (q (q (w 0x14bc08c86a307ba 0xe8e27c852d0d4a 0x24043dd84151d91 0xf76115824d0496) (w 0xd6c5758e1f0551 0x2602790c17b0f17 0xc941544f37857a 0xd6c1ae8ddd0553)) (q (w 0x93436086be9e97 0x8fc41581690496 0x2b02360c0cb048a 0x15044ce88e3171e) (w 0x101420788f90a7e 0x23fc2778ec907ba 0x1b04348868f11ee 0x5a40ba87ff0602))))) (q (q (q (q (w 0x2404115888f11fa 0x20ac12587bb049a 0xf760658245047e 0x1914360c2bd0d01) (w 0x2f944c084951e9b 0x8c5374be591f2 0x265407b80c31e9f 0x3d560b880ab1e5e)) (q (w 0x238c56083011dad 0x13bc5e983b90776 0x16dc5f28f550ffe 0x1a4434788f711fe) (w 0x223c1ee8e650d7a 0x20ac12587bb0456 0x9344808245047e 0x10547a043dd8196))) (q (q (w 0x2f9615e8d409583 0x240a76bc0e31e5d 0x3a3a1eec87307ba 0x16dc7454f419e96) (w 0x23fc112820f082a 0x1eec4c089030d1e 0x5c40b6816311f2 0x32c447869d10e6)) (q (w 0x83e73286bd07ba 0x83c1ad8aeb1e81 0x1a741ee8e650d7a 0x5247a5420f8196) (w 0x2e7c47143dd9d1e 0x10142078b370a7e 0x13bc47c8ec91db2 0xaec3ff830102a6)))) (q (q (q (w 0x52446088fd02ea 0x20ac12587bb0456 0x9344808245047e 0x23e25cfc8ff11ee) (w 0x52c0ac87ff1eaa 0x1a443478b9f0fba 0x399435e820f111e 0x8fc415824b0f76)) (q (w 0x21cc48180cb048a 0xd6c57583dc973f 0x52473286bd173e 0x32e34e80cb041e) (w 0xe1a107ce250a81 0x2cda1eec4bf17ae 0x1247a84b9f882e 0x12627582f910e6))) (q (q (w 0x17bc43288f70206 0xbe4135821d1302 0x2d7c47f41039152 0x23dc02482ab11c6) (w 0x1e6c4c085ef10ca 0x1f741568c3b0e2a 0xbe410e88730206 0x2fd46df40499152)) (q (w 0x2694382804f0e26 0x25ec071809b05b2 0x32c135816b0286 0x40e44788a905f2) (w 0x2c34155c6911cc9 0x1c1416c80e31a5a 0x1f7415683470e26 0x21cc02488f90206))))))) (q (q (q (q (q (q (w 0x22a417c80cb04d6 0x3dc6b44049911e 0x40e0a1897b028a 0x5540ad87ff0fba) (w 0x52445480cb1182 0x3cfc2d94e8b8092 0x2ab447f85eb0d1e 0x348c47b890109de)) (q (w 0x1ffc0278051021a 0x23044bd81031ad2 0xb643828799028a 0x40e135814301c6) (w 0x1ffc4c08be71c55 0xa3408187dd029a 0x1eec04d827b1312 0x3a2c47c8e270286))) (q (q (w 0x230447e80490292 0x22a417c80cb10e6 0x1264398903111e 0x91411f82871055) (w 0x36fa081c35b06b2 0xcec11f8e278416 0x4f2715c1030512 0x4f613d80970136)) (q (w 0x32c0b18103064a 0x8fc60c4e8b8092 0x5a408182890676 0xcee02480cb0d3a) (w 0x1e6408c80a50745 0x1c2c38286e11356 0x23dc5868795014b 0x13e432d85ef10ca)))) (q (q (q (w 0x21cc45f817111f2 0xc0402480cb04d6 0x1f74305888f0ffe 0x1a747158e8b0676) (w 0x240c74580490196 0xa2409e433b90e6 0x12419d81490206 0x382c4c040498196)) (q (w 0x40e73182268197 0x241209ec58516f5 0x399219dc2a71406 0x12cc29e43a38d0e) (w 0xe8c48146e19906 0x126024890710e6 0x14f429f84b51c49 0x1a1c32086b4896b))) (q (q (w 0x280e5d58114920b 0x151a5bcc2bb16f1 0x14fc35a86bb0d12 0x320e0b48d3a9833) (w 0x1b0269dc32b1055 0x10145de46c18c9a 0x88415082d69c57 0x1a1423b8b3c9cc7)) (q (w 0x38d477785e10ec6 0x230447e89011452 0x2da42f08dea8ec7 0x230447e89011452) (w 0x21cc5bf89029d17 0x25743828e629d1f 0xa7414f87069cc7 0xbe47318713130e))))) (q (q (q (q (w 0x10cc1ee82c88e0f 0x372c30483eb034a 0x1eec2f08e351cbe 0x8bc3b189011452) (w 0x78c383822b0462 0x26044818e8f11fe 0x21cc44788c111fa 0x22a4483804910aa)) (q (w 0x28f41f7838687bb 0xfc404247638c0e 0x10d42a0853f15a6 0x8bc48087bb02de) (w 0x230447e822b0462 0x33ee3478cfa9d1f 0x109a76cc1e311fd 0xd627a0c9011452))) (q (q (w 0xaa44158f4b857a 0xaa63c5825904a6 0x24046ef82331d91 0x2dfc59585ed11fe) (w 0xc0427c869110ca 0x58c3dd87ff161a 0x2154447883f02da 0x241c47c83dd0092)) (q (w 0x29627c80a48f17 0x2924586cb7f11fd 0x1ffc3ee8301014a 0x22fc0a4816302d2) (w 0x13ac35140a58c16 0x94c71d8f009ea3 0x24045148e3504b2 0x1a9455686350b6a)))) (q (q (q (w 0x23fc79c8f018d46 0xb6c382879916fe 0x3ce40f18b0c9e73 0x2b0447b4b0d90aa) (w 0x2ad43c289ab0af2 0x1eec20a88ff02b2 0x8541288901142e 0x1f7441582530412)) (q (w 0x8ac15e82c50586 0xc041ad83590ffe 0x1e2c0528b0d05e2 0x241c0248855111e) (w 0x260433288f907ba 0x1e2e2da8e34814b 0x29643980a51205 0x276447bcad30a81))) (q (q (w 0x1fa586c50f0a26 0x30c10b87bb003a 0x26545808a570466 0xd6c654835d1d16) (w 0x5c4110822b1e42 0x26045bf88ff03c6 0x215444780a507ba 0x8cc55a401d8092)) (q (w 0x10a421589010f76 0x14f429f8ad3080a 0x29043cc8f0109ca 0x230447e87090e0a) (w 0x3b5c16d4e8b90aa 0x78c0b889071d16 0xf744c08b7f11fe 0x12442a888f014a)))))) (q (q (q (q (q (w 0x15042898ad29d17 0xa8416e4ed78a7e 0x3cbc00e80e30543 0x2ad43c386fd0da6) (w 0xaa44808ed7080a 0xc041ad87ff0456 0x23fc0f18e8b05e2 0x230447e898116fe)) (q (w 0x241c024885510e6 0x2941ee8171111e 0x240200ec8731206 0x16d411582311c6a) (w 0x23fc0f185930442 0xd12052c5450a92 0xe1a154ce630e26 0x38d451e846d0b9a))) (q (q (w 0x8c448085e1172e 0x23fc0f182a90456 0xa7419c862d1e7e 0x1a1c46088fd04d6) (w 0x3cfc16f43dd8c82 0x3d045c94e8b90e6 0x28a43dd85e1172e 0x8ac118822f1202)) (q (w 0x1bec5488221014a 0x23fc0f182d70e12 0x21cc46083dd1d16 0x2a8c3ee40a58c82) (w 0x240461d8b971c6a 0x1c1411582310e26 0x23fc0f182d70552 0x2941ee8e8b053e)))) (q (q (q (w 0x223c46088fd0c82 0x74024885510e6 0x296439890311f2 0x2602154c54905bd) (w 0x1dd2052c8a9014a 0x1f74380815b1d0a 0x152424a84bf11fe 0x160c59d867d0a8a)) (q (w 0x145c61c85190a16 0x382c48285b509ca 0x230447e86870c82 0x1ffc178890311f2) (w 0x22a4052898105ee 0x12442a8873111e 0xc9c69d40a5803a 0xb7c2c28e3a85bf))) (q (q (w 0x1e429543dd8656 0x19f44d584950a5a 0x85410d85830eea 0x16d42ec83870e02) (w 0x382c27283ef08de 0x18b42a283dd0d6a 0x296446088fd0672 0x1e647f86410d0e)) (q (w 0xf7438085b51c15 0x2f0a10dc6410a8a 0x1a1c1be83811196 0x160c3c086b487bb) (w 0x262413d8b7b064e 0x18a41ee809f1676 0xb5c3848a910436 0x296446088fd04d6))))) (q (q (q (q (w 0x23fc0f186410d0e 0x2154447801d0552 0x29415480790092 0x12442a801d11f2) (w 0x21cc4818981111e 0x5b470f82de87bb 0x8ac11987bb1e32 0x1bee52c89010442)) (q (w 0x694514c09f04f5 0x86c2ec83390c52 0x382c48288ff07de 0x223c34382a90c82) (w 0xf74178804910aa 0x2604052801d14b2 0x240c13580788437 0x23fc0f186fa80f3))) (q (q (w 0x86c3bb86fd1d16 0x260400e88731206 0x223c0248855014a 0x3a407286c88df7) (w 0x65c374870f0622 0xbec64d87fe8623 0x1bec0d881af0622 0x80410a807905ba)) (q (w 0x1ddc0f185d90da6 0x241410d88ff07de 0x29644818e8b1c16 0x20a447d88bf1302) (w 0x12442a8873111e 0xcfc47c801d0d3a 0x1e61ee82f1014a 0x2960b784350a7d)))) (q (q (q (w 0x1d8a0d8c1811a71 0x1cc3dd421b88ea 0x241428a87fe85f7 0x1f72188c2f105ee) (w 0x22a443982ad0676 0x3a2c76c8e628677 0xcec43983450e26 0x3a3c00e888f0622)) (q (w 0x2154454898100f2 0x272c29e40498092 0x21cc02489028623 0xcee1628c668093) (w 0x174c4e58ad319d1 0xb7c4158e0b120a 0x230447e82bd0586 0x161416f43dd8c82))) (q (q (w 0x2dec5698511120a 0x230447e83dd1402 0x1244c08079003a 0x37ec2a58570803b) (w 0x7600e86f28093 0x268a03cc3bb0c25 0x163c16d42df82be 0x1c144dc879b07bb)) (q (w 0x9cc1de85948dd3 0x1c4c3d281e30b6e 0x9ce17c82310692 0x181c30485d11941) (w 0x17462168e3e877b 0x78c16b43bd877a 0xb5c044827e8df7 0x2df447f408985b6)))))))))) (q (q (q (q (q (q (w 0x290420585fa84ff 0x17063bc85c08e1f 0x10ce2bf84330c11 0x91a2bfc7710b2d) (w 0x1d14224476389de 0x20a61dd8a9a8ef3 0x14f242ac1e31e25 0x10c44e5488f95a6)) (q (w 0x5f60be84b491f7 0x12d62878af51dad 0x244a54dc4311339 0x372a551c94909d6) (w 0x7cc63f4b3b83d6 0x328632c88b698ff 0xcf2120c24114bd 0x297e17582ef0416))) (q (q (w 0xc3a69cc22701fd 0x1974440430f9d82 0xc243fe4d3b8cc2 0x398e2be887e9c7f) (w 0x3a1610c82111c69 0x1f12745c66110ed 0x377e6ef87b90816 0x1eba747c5850ae5)) (q (w 0x161433f4ec18cc2 0x3c06330887e9db3 0x14c4275840d11c9 0x19843e94f138a5a) (w 0x11d41db84c29e43 0x1f4a79cc6810cfe 0x1f5a67bca7119ee 0x1eca158ca710562)))) (q (q (q (w 0x347734ac99592 0x15647674ee78356 0x173435b4f3f8ab6 0x325a7a0cc39070e) (w 0x1b3c2fb4f558392 0xacc18281969eaf 0x8c44b98349056e 0xace51b892e832f)) (q (w 0x22ca182c92f19b5 0x8c45c04cdb8bf2 0x1c741a48ac89703 0x1d647164f598eba) (w 0x1d645a94f5b9702 0x11fc0584b539c5a 0x329471640918122 0x13ac3de40b18816))) (q (q (w 0xfa421c447f8f96 0x250a652cc510c0e 0x25ca7aec8090612 0x1ff27afce2d135a) (w 0x15dc6704f6180e6 0x3d8e7b087a899c3 0x3d9647280ed0ff9 0x1c2c1a4821f05b5)) (q (w 0x196c406470b8e36 0x15f43424f678fe6 0xdbc1b4856c9ed3 0x3db633088709ed7) (w 0x3d7279dc1011e75 0x3c427b7c34712e6 0x2522788c0070022 0x1a027b8c80d0612))))) (q (q (q (q (w 0x198468e4f738c96 0x3dde53a893a9eeb 0x3ca7bcc4eb0cd1 0x22e04586c50dba) (w 0x201a079c7470995 0x5743d446c58776 0x15fc37c46dd82aa 0x15fe0d682210a8a)) (q (w 0x36237cc6611201 0xbaa7bdc47508fa 0x16dc4774f7d84ea 0x1cc3e54f7f91da) (w 0x23ca7c1c8f51f03 0x1ea2157c871055e 0x443ad4f8580e6 0x3b627c3c00d000e))) (q (q (w 0x3dc5a742c7858e 0x1c00887509f13 0x5543fe4f8b801a 0x24f4275890c9f1b) (w 0x3e46322867e9f1f 0x2ef27c9c4ed0fed 0x8643024f958b9a 0x3e66462869e9f2f)) (q (w 0x36ba7cdc2091dcd 0x94c75c4f9d84ae 0xcac1938eb89f3f 0x354432d8eaa9f43) (w 0x21d2755c2bb0582 0x38827d1c9130cb6 0x24da7d2c1a5064e 0x25227d3c89b03c6)))) (q (q (q (w 0x226a7d4c8850cb6 0x8cc3dc4d9f9b3e 0x1c343034fab91de 0x3eb632d889e8e1b) (w 0x6b40ed4faf90d2 0x3ec63cc8aac83b7 0x1bca7d9c3151e55 0x56c45946f39a76)) (q (w 0x196c4a04fb58fce 0x1c4164fb790fe 0x3e2a7dcc011001a 0x127c4794f8b9256) (w 0x242c7dc4fbb8fb6 0x1f2424f87a69f73 0x14b42978fbb081a 0x3efe1288f189f7b))) (q (q (w 0x1eea7e0cee71de1 0x3c427e1c7dd02b2 0x5643d447c18f82 0x3e1a788cf090f9a) (w 0x3efa7e2cee1029e 0x127c4a44fc78656 0x13e447a449f8fda 0x13ac7434fc98ffa)) (q (w 0x127a7e5c5310a5a 0x3e2a24fcfbd09d6 0x3f2a7e6c25104ba 0x5dc70f449f893e) (w 0x102c4ab4fcb84ae 0x149c296852f1f76 0x2504299893a92af 0x3f3e7bf88f49f77)))))) (q (q (q (q (w 0x3f463ed814f0ff9 0x3f4e3f3814f1011 0x3f14770814f1009 0x23d47bf86a49dc3) (w 0x4d423e80ae9f8b 0x94c6ef412f825e 0x36843ce4fd584a2 0xca41928fb89b43)) (q (w 0x3f663ce83389faf 0x11fc48a8de91e25 0x2127edcfbd093e 0x25a42484fdd82ee) (w 0x3f861f4851a9fbf 0x372a5eec17717b9 0xe0426345818b02 0x3f9654187fc9fc7))) (q (q (w 0x1f1a7f3c6570f91 0x3f7a7f4c8f1081a 0x24f27efc3951b4a 0x27227f5c8a103c6) (w 0x39345dc8c8f1e86 0x36944d4896912ce 0x13824b3ce97072a 0xe246454e9787ca)) (q (w 0x3d0e2ab856c9917 0x3a4627c8e910a59 0xe545dc84711885 0x3fbe1ca84909fdb) (w 0x1e5a2d9c1f90b65 0x1c75d4ff18bc2 0x131a75dc00d0356 0x124c1d5856718ae)))) (q (q (w 0x302c7104ff3891e 0x2e861958ba09817 0x25b27fac1c906ad 0x17b455b896d86d6) (w 0x9642c04ff7872a 0x121c5544ff9833e 0x257c16d4aa9804a 0x25b64b6840292bf)) (w 0x3e1a7fdc6570fd5 0x12644804f87900a 0x2ab44874ffd8fce 0x1fff)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,14362820694),(15,109962371203209),(16,7674741838960152158348),(21,3122240455364105195389349438561857214248787978),(23,869296994677686418),(27,7822338328240803946633),(35,454634856505781752285016908601761049657410),(36,133056477839526),(52,544755279439118145865691332752),(60,264946977058585754074440089626),(68,52174511276858908223245567086349860904),(69,205517995937372217347250667526),(71,534854176828936409132123234440),(72,1103480875222524053),(81,703177750965524787600633831443),(82,132506252443793),(85,58337349292467647912501392),(88,34155991763780352463994912),(101,1139544312226955452),(107,67707852618610472377352336),(111,2434178864865468816020628893401122),(121,1445706064028385354),(127,1425454),(129,8781672595169018765484),(150,66801121396443998319747208),(151,465519862336850895076083253388),(153,2031858),(158,1139547611231355049),(186,106115020071065),(190,8412728728487013326993),(194,1324087979945549830),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,155186539079191546771280519075977541050402),(203,67132504457827065467285634022837059613),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(213,107214464712872),(216,1013430876330533009),(217,23757471843),(221,95668787273862),(224,1621361843598065703),(230,981902380739747986),(237,8560118009301033877543),(243,163425616307353245215308726278),(244,136903694753961),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(263,68917073725761113021481105),(269,596759038434531075377449156784),(284,13577348635934797078569),(288,1071959527396843665),(291,8458383848191200402402953375744026),(304,8855301948225745174700),(306,1080969475564880016),(307,136904768684149),(310,11585118260682304167978),(311,16616688732438838669006218255830958086),(313,20771479611373918284407259527203119136),(315,9003105606938620502163),(317,102266662445202),(318,133052988022930),(319,137453315637334),(321,114859759342597481028821024),(336,11584821020907001929754),(340,139104933011691),(341,16309248175),(343,1117005962520567865),(344,1116998270905163831),(345,137454323122290),(355,136905573605529),(358,136352328261784),(360,9150454358653925695640),(367,707149814160867382),(370,1071959527396786331),(381,963849490866495535),(386,1089970077414260850),(391,2515266397298923014271456770277404),(392,76472970819351583693226144),(407,9335178535359059763357),(408,76473561164692741804105885),(411,1135012671898730652),(412,1139547611231699122),(413,1121530462734917785),(422,2535600816705977672617048215519264),(440,2434178864865653355518960026845218),(441,5132063721132041249219137427275970),(454,1468220762355195910),(455,9187568539678377894089),(459,968391031765778567),(462,963883583378350214),(465,16980533423),(470,8966167083895043580058),(478,5050916750347700426093199841665169),(479,619043469044415206315850285190),(489,1053962173398221003),(490,619041959399958371103059591372),(491,1053955576194228362),(492,1053962173263995018),(494,63145348290970494991996903881989120026),(527,1121528814205788361),(528,8412670175645416308881),(531,1085495067438088337),(537,1085498365570318481),(542,1080987069898670224),(543,8265100726655300206736),(548,12470512451469814947858),(557,1117027414004367540),(558,5071201630088516470234298402881675),(559,1089990970819895442),(560,1089990970954113170),(561,71939498995794525734617282),(575,9298140877039728304144),(587,1116975727226069046),(591,7140032177226189380179673486155808),(602,616566985757479887344309108893),(607,9187505488733100589209),(608,1117015867454570701),(617,9224444022773874532522),(619,13960339591),(620,16309248207),(642,8412710713539151020189),(644,623997346519066714172261376202),(655,1135030266232520860),(656,12987016787981636993041),(660,133606435258566),(665,2535581007247682056356713288040480),(675,130307833077937),(677,16242262243),(700,14698152093),(701,1621361843598065704),(703,68612701957576669935296554),(704,76171219038350531997565097),(707,1058452027854938281),(709,1117024664621220008),(711,7708172341677700124820318760296474),(716,1080977169931173935),(717,13577312602188029632529),(722,138004951490731),(724,619041959436878880846095171756),(725,8781713157805590405290),(727,1126029664986939562),(728,34156139369260888915304480),(729,75566645434563579969233035),(733,111225787599529900205940815),(736,2515296122368525333366585419956258),(739,940939013525403965817992208413),(741,8264843975289668640829),(744,8892357580805304238225),(746,1135039063399416012),(747,1135039063399415980),(748,1080994218401956012),(749,1135037413930541228),(750,1135039063399170220),(767,1094498968963555482),(775,4612203982417885093917),(777,27808651491857247890653210),(795,309521584144376938896866738210),(799,9224493566767822201045),(808,1135041812513841332),(809,1135043461982658745),(810,1135043461982617780),(817,1837534626315943990),(820,37783396411922745173442592),(821,8377254202826782809875593961103402),(825,7708187196958688130282974519984208),(854,136355885326525),(855,12987070831177165439005),(864,1139547609419489461),(865,14499438098204019736582),(866,8633778838071021232156),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,34458075653716626754568226),(871,3023169),(872,1139547609419415733),(873,3547451),(874,37782916774058281973399612),(875,3350797),(876,3449113),(877,3547417),(878,702640713217089569),(879,3416349),(880,75264524628598618993475744),(881,3547421),(882,626472924476817990714052501698),(883,16779190447),(884,8458787380978076171463203540656154),(885,14499591248083033849922),(886,3187043),(887,120407261913235),(889,1982678),(890,8929021365024385925136),(891,1445681871819456550),(892,131955757547575),(893,11585037196439035723823),(894,3547439),(895,911199133549191299056666550380),(896,13355929156955920621615),(897,3383607),(898,3383611),(899,37781330205429361757511722),(901,129357461045743320324898842),(902,1032514839326225955247297888316),(903,15680241426592126591024),(904,80273610948675),(910,3547457),(911,3187015),(912,1013428677710078112),(913,3219811),(914,3318087),(915,14942313105852063088706),(916,15052993570294320398402),(917,14631485530),(919,80273610948709),(920,212947450041573385342862573574),(921,10537353361),(922,3383631),(924,3481935),(925,3514703),(927,282280555275775397087943393298),(929,1089951383434608754),(931,2842945),(932,3416411),(934,3514715),(936,1080944184179867760),(940,3023201),(941,702641815480746012),(943,1116972981198831736),(944,1053922586415644778),(945,8458383848191200402402401539301402),(948,9224493566766748229813),(950,297137347420929252496962289698),(951,2974017),(952,3416427),(953,2974043),(956,15053056621789152174098),(957,129204361674891),(960,9335079443522806939842),(961,32342381650910976496230442),(964,1094495670428647626),(965,136905372336237),(966,616566981956874076480680198176),(967,132506252337354),(968,1058466873409683663),(969,2842959),(970,11585118278274758623261),(971,16980533486),(973,3416445),(974,1026919683100868776),(978,3383659),(981,11806208973589243494429),(982,9039931538342447481026),(992,810742502202146832),(999,684627416971264024),(1015,282276323961615250046836957202),(1016,76473745596118427588305090),(1032,869298094524833937),(1033,76171219038350535755956427),(1035,80273610948662),(1037,837749804301860922),(1039,864771402066083904),(1041,1053937981860438171),(1042,75566497644411818020651146),(1043,927821796849270862),(1044,109411771653779054783848495),(1045,963869287847886934),(1046,981864992377716826),(1048,1008886590141939808),(1049,9224425995178608017555),(1050,64080595611984007657504902),(1051,109411771653769707727052827),(1053,34156139261156903793066016),(1055,1310747),(1057,1558333438175174730),(1059,1135006073687965820),(1061,1094498417932353582),(1062,76473745596118426715701408),(1064,9335178534809304006837),(1066,747787723374943879019815632943),(1068,4888650044064862661540323073261762),(1069,1121502422705086617),(1070,1130540411842740422),(1071,1089990971155439762),(1072,118761685901459),(1074,16309403867),(1075,8412683683694915371161),(1095,75264044999739153810210976),(1122,3121499),(1125,1126033512673812693),(1126,1126033512673747122),(1147,75264044999732556740444320),(1149,76472970819354333076275345),(1153,16242098231),(1154,1139547611231649980),(1168,16644833376),(1189,1094495120471548102),(1190,8855301942176215605295),(1191,12322934001327489499206),(1192,1026942225639678146),(1193,8781704141259211874442),(1194,1139544312226996437),(1195,871584749913088801011032358944),(1196,3724379631204814605355038273727990865663705094),(1197,8412692696941886718105),(1198,3383599),(1199,1589803657770385434),(1200,619041959141658907628417859738),(1201,118211594076295),(1202,1126030764565946563),(1203,5030636817228959234180532902625431),(1204,74962256325244460224684230),(1205,1026940026280878283),(1206,8781677119112027431110),(1207,1071970524526633158),(1208,1058448728514551943),(1209,11806425149669892284448),(1210,8855419025868775497821),(1211,8855139778499468304443),(1212,1310867),(1213,10738671751),(1214,1139540462862344379),(1215,2031703),(1216,2031830),(1217,8965991420966902775942),(1218,15100723345),(1219,11806479192865622130736),(1220,102266997989522),(1221,1130536013192077488),(1222,132502896615594),(1223,1080959577744744497),(1224,1139548161054187691),(1225,1445688469694529562),(1226,15101075606),(1227,1139543212648366288),(1228,619038936716429399463579328666),(1229,9335178538109382574258),(1230,123709018415257),(1231,37782916796570231252451357),(1232,14429716633),(1233,720660613042978870),(1234,963850593868234838),(1235,1013428123927216264),(1236,127558517186767),(1237,3514721),(1238,2892097),(1239,1445708812874547232),(1240,29319845686888028321480733),(1241,1085491219751575712),(1242,3121473),(1243,309521584070549411513952895005),(1244,3383643),(1245,2892123),(1246,3416379),(1247,1134987379708313724),(1248,837755852756664378),(1249,76169447916704787734986908),(1250,68917073748282960456048834),(1251,76472970819346635487969433),(1252,118211460325578),(1253,9335079445721964413122),(1254,9298240007366338158752),(1255,9335178522163108225184),(1256,1139531116141191322),(1257,29319845722916825407553568),(1258,626473226154857061359633563802),(1259,9335178527110843547804),(1260,8412728724089973891266),(1261,137453719216323),(1262,1414228693312036890),(1263,139105000005852),(1264,16644685902),(1265,14362869824),(1266,1071953480082890891),(1267,869298093920985248),(1268,1139516820342284448),(1269,16913186940),(1270,5111786262684194522499162911883418),(1271,1121530462063755417),(1272,9187573042176412975271),(1273,8265118744344961491001),(1274,12550668427),(1275,9298028306845622304814),(1276,14315123807345938333762),(1277,139105000005820),(1278,15101272217),(1279,102815075868819),(1280,1139547611231617208),(1281,539806541522666624701040877714),(1282,9224241334399545000109),(1283,137455262802098),(1284,9335178507319298637978),(1285,102814740168794),(1286,12550586507),(1287,14430003350),(1288,16644571200),(1289,1085473625686343855),(1290,1071962825931727018),(1291,133606502391978),(1292,16980492507),(1293,120410952958099),(1294,1589814654229102662),(1295,8302030243594234626102),(1296,130856313815247),(1297,12765664863547799822362),(1298,9298028305192797995054),(1299,1139547611231748312),(1300,116010960453811),(1301,1085473625686253728),(1302,9224362949183415115915),(1303,1134992872366907451),(1304,8929061886975671803965),(1305,1058466323519676623),(1306,75264044999737504878420162),(1307,137455262802130),(1308,1071959527463968907),(1309,16711983288),(1310,1085498366644265136),(1311,72544330835982463664701584),(1312,3481969),(1313,1135030266030686301),(1314,113813011087535),(1315,1080987070167130256),(1316,94905289007684416478355482),(1317,11806208971939372072977),(1318,623994626362167563072124059817),(1319,118208037339289),(1320,118761685803158),(1321,37783211921949166198521888),(1322,87971467542675),(1323,9298010295746184970396),(1324,139104932995265),(1325,1135037413930442924),(1326,1126002723596443802),(1327,623997344747949569275357003930),(1328,14698373280),(1329,1445688469694595098),(1330,29922832695026112912244742),(1331,12953542813),(1332,14056981996249687916592),(1333,1071971074416238727),(1334,1008926723457204320),(1335,8781704123664878059658),(1336,1116976274834137143),(1337,1418669620776599584),(1338,9150422825756194070571),(1339,837705268711596057),(1340,1126020867820241083),(1341,8892357580805304344770),(1342,8043483046404751335483),(1343,14020088509750529450013),(1344,14429667475),(1345,309519165923766777377276010522),(1346,12953297046),(1347,14020088509751603503133),(1348,9224444022773874122891),(1349,129207314800838),(1350,1085496715766096047),(1351,990912328639144083),(1352,3481963),(1353,32644945066126123295170586),(1354,1139548160517701813),(1355,130854568714413),(1356,130853629149353),(1357,123708548259985),(1358,1139548159443050557),(1359,137453651910810),(1360,123708011397270),(1361,9298276025712023183453),(1362,9335178535359059861691),(1363,1657454966879428688),(1364,119310837670039),(1365,1080943079768596527),(1366,14020088508102268911676),(1367,130855844045001),(1368,864770298594459695),(1369,1094495120404332698),(1370,13577366650333239574576),(1371,14430101706),(1372,68917073748282960992985282),(1373,7084252354570109820987),(1374,118211594215559),(1375,8412710711340798935190),(1376,106390084321065885076029457),(1377,1071953480082743435),(1378,14698602643),(1379,8855301946026721869968),(1380,927847086018789423),(1381,9039931536143424225474),(1382,8412728726839155589314),(1383,16779190479),(1384,968389382498336903),(1385,9187505493132019597506),(1386,76171514204269013838266580),(1387,8412728729038447247554),(1388,874060931337305936670510252112),(1389,136903694032953),(1390,864792845294567576),(1391,1121515066820534441),(1392,136903694622889),(1393,5050914274467179043392442434977931),(1394,2048207),(1395,1085491219147604166),(1396,623994324130717185556325417147),(1397,106115020226720),(1398,8855306449626147848336),(1399,62871522186868501603516555),(1400,8302007728900605739158),(1401,9150454358654194024600),(1402,8892357587952331268290),(1403,9298280542513307254996),(1404,14698152075),(1405,66498041301227763498385548),(1406,123709555318944),(1407,9150598488137598763160),(1408,123708011446419),(1409,9224241334398806737050),(1410,8818412964777196601498),(1411,106115221528736),(1412,123709823721632),(1413,76473450479740094625972418),(1414,616563056637867653262143127709),(1415,15100756113),(1416,8855450584058294812829),(1417,12550668445),(1418,1121528812796502221),(1419,68915929865478613935382674),(1420,123707608735891),(1421,1058466322915647686),(1422,136905573990569),(1423,1126020317460406426),(1424,1013430876196315281),(1425,130855911104678),(1426,1121520016703504534),(1427,75566497793053148128592076),(1428,11806479192865420607517),(1429,2048241),(1430,1126020315983863986),(1431,67707889381477186628796509),(1432,13356005721448725102666),(1433,1121528814340014256),(1434,75869282704327160643649748),(1435,8412728726838417309849),(1436,623994626362167588914137374928),(1437,5111763979158876888362070366871723),(1438,596759038582087010818897346733),(1439,16309403835),(1440,1139544862452711644),(1441,118211594543254),(1442,12765709902292852490266),(1443,29319845736440270149648410),(1444,619041959399944847107890200714),(1445,10268885137),(1446,14698127505),(1447,84672664223889),(1448,29319698112943136233275424),(1449,34156139369260889183739936),(1450,1121515068766748853),(1451,9335178535360200933549),(1452,139101174431901),(1453,73451025250241278253842632),(1454,16309403883),(1455,16309379279),(1456,16779141327),(1457,309517654212968340240143417392),(1458,309517654397557380915957006361),(1459,76171219038350535755956428),(1460,1121529914053107925),(1461,37782510927659966457446429),(1462,1261601),(1463,118761685926023),(1464,1121523865061171369),(1465,9187573047126564462797),(1466,869297544769175725),(1467,12953239697),(1468,1013416031648391321),(1469,1139547611231748280),(1470,2048235),(1471,1990891),(1472,111225344855148633803726895),(1473,1121520017039089872),(1474,106113609998385),(1475,1562802403186180128),(1476,16779190507),(1477,130307229155533),(1478,1121527164267331753),(1479,1026942225639629000),(1480,1121529913650372809),(1481,71939646574253464287297730),(1482,76473745672681269380055234),(1483,136905574195416),(1484,129206576603275),(1485,1139547611231781084),(1486,1855536378965262368),(1487,68917073730263064254103705),(1488,9335178535360066494637),(1489,76171551124784806201295058),(1490,123709555318977),(1491,72846451628433328431497410),(1492,16309428459),(1493,117657945956491),(1494,73450951463258936370118850),(1495,1228827),(1496,5132053817914142915542930924675276),(1497,29319845722916825407553565),(1498,123709354016928),(1499,626471413319579506172942155970),(1500,118761685926095),(1501,76473782561672416254984396),(1502,136905372827856),(1503,11806208971389683367961),(1504,13624410251),(1505,42041906585665561145588307915515166914),(1506,15772377295),(1507,1094493471136465043),(1508,1071970524056518795),(1509,1126003273486450845),(1510,119861331779735),(1511,123617277192009961460531234),(1512,1022419930488914054),(1513,4612172457219889520669),(1514,2150183021712667094620374800023562),(1515,1121529914053034197),(1516,1121530463204868153),(1517,10738704523),(1518,106114483200145),(1519,309519165813032273038830600224),(1520,1126033504149856307),(1521,66498742218954119836795020),(1522,136902151151773),(1523,123708816728209),(1524,279807092790503867725377699857),(1525,619038936494991912686215995546),(1526,616559428347343398083389521968),(1527,14429716615),(1528,4612208486017445355549),(1529,5132068671381004119130669063749806),(1530,1441249191900184608),(1531,100957333602311148436799560),(1532,130853696299177),(1533,1126034063569346611),(1534,5132068670473793245585633315274926),(1535,981886983818403975),(1536,76171514199766513722564816),(1537,309519165923766794971811274812),(1538,136903694557337),(1539,940907276419107786865001332785),(1540,1860037229746470938),(1541,76473782561672416254722225),(1542,9298280542510689714345),(1543,9335178535359059812509),(1544,14497276039),(1545,9298253519816232632522),(1546,76171514204269013099806900),(1547,136904365957321),(1548,76473561115164140616687776),(1549,15101255833),(1550,14430109903),(1551,1445724207648178236),(1552,1085473625619144864),(1553,13577366650333239771216),(1554,134154915856568),(1555,114857140314784724117061689),(1556,1445717609772875824),(1557,34155991687204313848217632),(1558,111230362855936439955882032),(1559,97318457368710),(1560,106115489857585),(1561,544757697290793403921059741836),(1562,1932097572630626384),(1563,118761685926041),(1564,9335079443521531822237),(1565,11806353092076122865689),(1566,14020088509751939129436),(1567,104580053358429769665429575),(1568,8377170021389043374715695199281226),(1569,8929206035155875692742),(1570,132506319511753),(1571,927843787483856943),(1572,1085473625686147217),(1573,1121527164267323593),(1574,15973834971),(1575,1121529913046163637),(1576,1085498367919333552),(1577,1630397080600928354),(1578,133606502392010),(1579,1139544311555875029),(1580,1117024664621359281),(1581,118761685926089),(1582,1085473625417687185),(1583,1715924790516842528),(1584,37783211944482009621430304),(1585,16309428443),(1586,1445708812874612768),(1587,1121530462734844057),(1588,851282595832750218),(1589,9224430503728185032843),(1590,130857051955366),(1591,626473226376046830916977508490),(1592,1139516821147566234),(1593,29319808829428677921341469),(1594,1135043461982617789),(1595,118761685434503),(1596,75566792792317546860855442),(1597,9224462010780346433682),(1598,103916332540050),(1599,9224218816400803995787),(1600,75566792940958327749902538),(1601,106114684625049),(1602,619040748739955635969806680235),(1603,1013430876867567776),(1604,72846193360509896198996128),(1605,118207566995527),(1606,1089990971021205705),(1607,1089990971088363721),(1608,8265136760399987286172),(1609,9298244509317973418185),(1610,1058460275534569670),(1611,1071984269831028904),(1612,9335178535360469369037),(1613,106115489988765),(1614,5111783787106199801156788100366530),(1615,125358755668118),(1616,136352327458880),(1617,9187505488733838868674),(1618,596759038729692493554572984464),(1619,1925339),(1620,1121502421899804825),(1621,76171514204269013838307544),(1622,76171514204273961640632536),(1623,596758131887771846590951170242),(1624,1661881594719895584),(1625,1121523865061171353),(1626,11806479192865622130720),(1627,1819520227202367528),(1628,11806479192865622065184),(1629,70126036438865539151372462),(1630,75264192578193144828969134),(1631,75264192578193144828993710),(1632,1139539913106481325),(1633,1139547609687875765),(1634,9224462011331243311274),(1635,76171514204266814009647305),(1636,130855172120675),(1637,1228833),(1638,1139539913106366621),(1639,2072811),(1640,9335174030111171870889),(1641,12765561280206010277917),(1642,1121520016703463627),(1643,11621863147636018077725),(1644,5050854819189338533401534304747552),(1645,111230030706451772110012464),(1646,309514329630174497402702397472),(1647,16980467887),(1648,70424098393610353373347857),(1649,1121528813534765263),(1650,9187550532977188077742),(1651,133606435135689),(1652,136905573990601),(1653,116009685147786),(1654,5050916750343899878843975983390752),(1655,14429667463),(1656,1445708812606111776),(1657,86322065752118),(1658,4612122915974116933661),(1659,136349642924089),(1660,13577312604387052748817),(1661,1094505567106973866),(1662,95662813659153),(1663,873792346357121158),(1664,309514329630138468605683433504),(1665,8302030241391251529782),(1666,589330188904010248930930598026),(1667,14020088505352482938909),(1668,8781677118012179792007),(1669,309517654212968340240143351840),(1670,9224430485583491711115),(1671,309519165923712737481087778833),(1672,4464548965583463874585),(1673,37781330205425513064038426),(1674,8412728729037172129949),(1675,16309428411),(1676,1126020317460381883),(1677,1126002723327918234),(1678,98967590600758),(1679,29319808829438021958082586),(1680,8412584591307564245127),(1681,132502896590993),(1682,133606435135701),(1683,981904030141407378),(1684,1139540462862303419),(1685,616566986015765833424005963970),(1686,15100780698),(1687,15101026461),(1688,71939720325195463810138250),(1689,1589821252104241226),(1690,29319845736440270149992480),(1691,102814740168758),(1692,130853696225326),(1693,1982551),(1694,1094498968963571890),(1695,1094478076094660755),(1696,106115221594269),(1697,869298643206905910),(1698,702630267856855094),(1699,106115221553297),(1700,113253321924625),(1701,10268844167),(1702,869298644482064438),(1703,1126003273486385299),(1704,869296444452053046),(1705,76472970792327787375550618),(1706,76472970792326687394119834),(1707,8892402614052329169094),(1708,134706416214162),(1709,7969961822627082592394),(1710,1071987015254663341),(1711,619038936495050464976245538954),(1712,19647258443765338347929626),(1713,9298023808193931870364),(1714,9261233907786281304210),(1715,8265109701964690702432),(1716,873796744135131270),(1717,9224466535823135162514),(1718,71939720325195463474405514),(1719,118211460325551),(1720,8781704123664878059675),(1721,1130531062839468198),(1722,1094498968963571893),(1723,8966135553749580988562),(1724,9224462010780681977995),(1725,132502963740842),(1726,8781523973630522900614),(1727,13893132463),(1728,981902926401323098),(1729,1071980969417097350),(1730,87971467542667),(1731,8043465016613079097377),(1732,14429716627),(1733,11806208973588706598929),(1734,73148092629886893682802834),(1735,118210050654355),(1736,968357492902936600),(1737,124259244040358),(1738,8412683688093364576450),(1739,1017931727178678406),(1740,626473226745148367570164220060),(1741,42041784876348427154792627861454028955),(1742,309519165923789295375412863002),(1743,8855274904080005603375),(1744,6789212565475876470904),(1745,16980467919),(1746,15369691343),(1747,96718234826095207838384153),(1748,1071984269093101734),(1749,1008885487811289135),(1750,9187577545776375799960),(1751,837768498281513018),(1752,120409141239978),(1753,995413729444282515),(1754,139102919409821),(1755,1121528814340161702),(1756,9261287961978067312778),(1757,12013715603),(1758,120409074057386),(1759,11812593834),(1760,71939498793112749145948328),(1761,6936818043812565958802),(1762,1126003273486409867),(1763,309519165923762277076787503121),(1764,129205167063215),(1765,76171219038350535755694252),(1766,12550611091),(1767,864793943195304000),(1768,8781668110263102259334),(1769,1094505567106941094),(1770,1094505567107219622),(1771,1126002723596443818),(1772,995415378779332754),(1773,990912328102273178),(1774,130854300278953),(1775,1080977169931051089),(1776,1135026963334570077),(1777,1008891537675518010),(1778,15100747926),(1779,113811266068650),(1780,9150566928848098377817),(1781,596759038582136557562832109744),(1782,12322906976431257542726),(1783,118208238690451),(1784,8301958174457740894356),(1785,75566497788544600430035082),(1786,14429937811),(1787,986406528444915883),(1788,9187505475537685807239),(1789,129208187142310),(1790,79170139242543),(1791,113259361779759),(1792,981897978128842799),(1793,120410953179271),(1794,1053921484756082735),(1795,1116971880478793775),(1796,76170628652458287555674268),(1797,1139547611231781052),(1798,6936818043812565958807),(1799,13893189830),(1800,869297544769216672),(1801,76473561182725831608721580),(1802,7195099482442733838508),(1803,619041959399953863654403227802),(1804,75566645434563579969233071),(1805,1135028616763613340),(1806,9298172442926029996188),(1807,1121502421899878560),(1808,76473782561672416254722220),(1809,1121529362753708233),(1810,8412728724089973784721),(1811,103915661418669),(1812,626473226450018471840713294012),(1813,136905372827729),(1814,12987016787981905813536),(1815,65289410570967669760229521),(1816,1139516821147680944),(1817,1053944571010342955),(1818,136905372827824),(1819,72846193360509896266252482),(1820,9335174027362191507637),(1821,9187577554575019221164),(1822,12765628834750780792858),(1823,7600761188634916823101),(1824,75869135098843875815719068),(1825,1117024664621359272),(1826,131957033476281),(1827,1121527164266995881),(1828,9187528012779088347330),(1829,75566829870475272254603414),(1830,1117024664621293736),(1831,9187491977383791493280),(1832,1080981022584717456),(1833,41875732786451682386022610691887317136),(1834,986394982230483078),(1835,8302021236950171861131),(1836,129204428857483),(1837,130857521504425),(1838,71939019240816676114088070),(1839,76171514199768713148104873),(1840,9187532497135450030186),(1841,136904834940982),(1842,2048175),(1843,1085473625149415478),(1844,1080977166776803382),(1845,869293696008462390),(1846,564568668109031520007813087392),(1847,68917073721255315042222240),(1848,4624946526731039330177480918401192),(1849,12987016787981637378080),(1850,84122774093878),(1851,1008925627905581208),(1852,1925307),(1853,1080994218401956011),(1854,9150454358104169881752),(1855,76171551124784806201032882),(1856,37783211921949165929889821),(1857,11208491143),(1858,136905372442797),(1859,9298086833846011830353),(1860,37782916841612276182507549),(1861,15033172055),(1862,132507124932784),(1863,1121527162387898534),(1864,309519165923789311319203905565),(1865,13356005721448725102634),(1866,7084252339176946802713),(1867,9224439510927440191642),(1868,68917073730262514229903520),(1869,8781519470582597787808),(1870,14698422429),(1871,1121523863249158325),(1872,8265069165717538734161),(1873,106115490054177),(1874,623997346519066714172260974762),(1875,589328374629706489465985630342),(1876,8781677105915740168367),(1877,1116998822876512409),(1878,309519165923789311318398599185),(1879,13355924648408021327914),(1880,76171219038350535755956365),(1881,9298023757610624966720),(1882,589328374592853540312551121064),(1883,68917073748281861346967709),(1884,124806650757288),(1885,1026919682631073959),(1886,8412526040113757872262),(1887,9150566931049000927325),(1888,9664389136),(1889,1116961434917298230),(1890,9224471048769685381335),(1891,309519165923789313519502458912),(1892,37783101309053563100954672),(1893,41376602678799061265625369024492331040),(1894,309519165923789313519569469472),(1895,1139544861982556347),(1896,13577853039091116277777),(1897,136903225057464),(1898,8302007716804031750297),(1899,75264044999732556069077149),(1900,136905573728425),(1901,1013416031379914905),(1902,1094495120404078731),(1903,75264635255001721095913624),(1904,54408008319310178454085665),(1905,73753441168057331587858579),(1906,1053941280395296874),(1907,1026919682631098536),(1908,927840490828922958),(1909,7600716159789226647569),(1910,8006841779632104186002),(1911,136905574195384),(1912,1139516821147631786),(1913,5387097863744825974831),(1914,68916372587334733495664687),(1915,8265123242997524987979),(1916,837748700830187567),(1917,80273610948723),(1918,1089996466230231208),(1919,1008905284121591904),(1920,16107044951),(1921,1139544861982597307),(1922,1121528813534429352),(1923,1121528813534380079),(1924,684626314707345437),(1925,16175194158),(1926,1089984369185931311),(1927,1982585),(1928,702645114417979425),(1929,871575681714698272472981307409),(1930,132506722255014),(1931,1094495120404390089),(1932,106115489988753),(1933,8264974609920868843616),(1934,1008919575893114927),(1935,11806425149670160719904),(1936,10201260056),(1937,16711983320),(1938,113807104753718),(1939,869298093920878737),(1940,1135044561695826115),(1941,869298093786661009),(1942,6936696433977169379421),(1943,15101075610),(1944,87971266240647),(1945,15975317252734481530905),(1946,7895927125809529143382),(1947,117660697698485),(1948,75264635291046463315312792),(1949,7896048723000072126550),(1950,12550643857),(1951,139103590383803),(1952,5132068672589708609348208655040669),(1953,130857253486790),(1954,16779141295),(1955,1013428677307007121),(1956,68917073725751215135105169),(1957,1121502422705283232),(1958,1121529912375124149),(1959,71939720181062680058085511),(1960,14020088509750865256508),(1961,87971467567251),(1962,8781695138455990157479),(1963,1445717610041507888),(1964,874047934499386903120658685984),(1965,279807093454708262015361998880),(1966,9298239962829606625341),(1967,279803768724178326555694850080),(1968,927827288299634705),(1969,927827294809350172),(1970,8043708243427744768027),(1971,16644276252),(1972,136905372663992),(1973,15973810371),(1974,13825138766),(1975,792357796324418850233786949664),(1976,9298275991627162460221),(1977,1139547609419653304),(1978,98967590600791),(1979,9150639005139001606187),(1980,37783396411922195417628704),(1981,8154420235271450837128),(1982,9224466514930870689946),(1983,8855491110951476633678),(1984,1134986279256711215),(1985,1135020365459718191),(1986,702640712008982556),(1987,810742502202245148),(1988,707149264204210315),(1989,1080962878159519856),(1990,7600761173241754034209),(1991,9298212975316300472413),(1992,1121529913448792245),(1993,7084252339178893434944),(1994,1139547611097333965),(1995,8892402627795351896237),(1996,1562817797959811164),(1997,1026919682966642856),(1998,58337533795946528882434106),(1999,8892353066758370107560),(2000,1139535513248047272),(2001,16644784218),(2002,76473782561672416254763189),(2003,8855491099955487432747),(2004,16913465468),(2005,8855364976073895190575),(2006,136351924568119),(2007,16644522042),(2008,15200680128819680215100),(2009,869297544030847121),(2010,8855301930079440609313),(2011,16644964464),(2012,981883686357368922),(2013,337599989571837871767520620225228551094304),(2014,871584748658467005220858331168),(2015,106115489964177),(2016,626466575771405937512113602728),(2017,7895891089862395871265),(2018,940910601039015841510602686524),(2019,139101174341777),(2020,9298086840441269624910),(2021,1121502421430018193),(2022,7121253957702868148336),(2023,9298240005716868702286),(2024,7600761203479598972961),(2025,8855139800492855271457),(2026,7600927850414807457873),(2027,8043649714780571410522),(2028,626472924476817994559859818664),(2029,7140032177226632345236223594078240),(2030,7674714826158816501900),(2031,74962256325243359974776982),(2032,9298167940976811344081),(2033,9150593986187239162008),(2034,34230785256878919311625955396861419546),(2035,136349106462736),(2036,8929151952371149709393),(2037,9298212957725321977899),(2038,9039994587088768655567),(2039,118761685901462),(2040,16980533489),(2041,5132063721434420260055488195133590),(2042,869298094524932263),(2043,1026940026482229455),(2044,9298244511517399064745),(2045,136349643333656),(2046,8855401009271242760281),(2047,940906973449409311594649436220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6a4cfc5b7133d 0x28dc725500182c6 0x400e3488453021a 0x3e5e1298f9706b5) (w 0x1fc04283b5007d 0x28ae1948a2aa00b 0x1f24803c07311e5 0x24614c8090a013)) (q (w 0x253214cc6911d89 0x2ec6c8494d843a 0xeb62ab83ac9b23 0x3aaa67dc5e719f5) (w 0x95c7e64eab858a 0x2e863448ba09d8b 0x324a59acf231669 0x1a4c3b44c9386fe))) (q (q (w 0x10ce2f084328ed3 0x2f6a7e6c15f1ea5 0xe0c657500b82c2 0x35b62f88d6c995f) (w 0x2aa5adc5e716b5 0x68460640ab834a 0x3b561608ed4981b 0x331a5d8c50d1761)) (q (w 0x1a346374cc786fe 0x1db62a7876c98df 0x3b8a31bc18b0c6d 0x15442e04ee384f2) (w 0x2fae54f8bea8b83 0x9ba4f6c69713d9 0x69c1de41898312 0x1524347862884df)))) (q (q (q (w 0x40360b489a0877b 0x2c02807c5f10801 0xddc6574b0182e2 0x2ae0b180aa995f) (w 0x2ec2725c6911c95 0xec46634bb18c8e 0x154e2a98636998f 0x86a31bc2f916c5)) (q (w 0x954137421b9d1a 0x2d8e0aa8b6a84df 0x10fa5b5c5e119d9 0x824582443f86fa) (w 0xc547df4b0596ea 0x3f063ce8fc099db 0x1f5268fc0ed1a3d 0x23b2808c7b102b2))) (q (q (w 0x23ba809c7c300e6 0x8240fe501580e6 0x40662db891aa02f 0x302280dc36d0c51) (w 0x402c4184c0981c6 0x15045da84c4a03b 0x203a262caff0876 0x13bc3fa501f81da)) (q (w 0xc4c18250219122 0x15343664305862a 0x1b360768a828a9b 0x1afc811c5ef01fd) (w 0x35766ae8dc0a04b 0x279a5aec5eb16b9 0x2fec66949e78652 0x2fee38289b905b2))))) (q (q (q (q (w 0x259a626c5eb1899 0x26a46c98fdf039e 0x114c3c449678bda 0x38945668af08f13) (w 0xe1a578c42b141e 0x324c1c34c5b98b6 0x334e34a84fb09fa 0x100a7efc8cb1745)) (q (w 0x18aa813c36906d6 0x1acc75c85590f3a 0xb5a359c6871742 0x9141ae4ba183ba) (w 0x38b44dd8e3ca053 0x3b4815c4ed1377 0x40be0768e3ca05b 0x3caa818cbdd1dfd))) (q (q (w 0x8348024f2b8656 0x5643d9420d844a 0x221c0ad87d4a067 0x40de0b389fea06b) (w 0x40e62758c5f1ea1 0x37b281dd00b0ea1 0x35fc6be503d8816 0x16d435c503f8be2)) (q (w 0x41c07c875a8d73 0x1bde37b8348a083 0x17ea821c71d12e5 0x19bc8214cb19962) (w 0x8c42988cb10eba 0x17ec36789728cdf 0x19c6118866d0ce2 0x18b2819d0330fad)))) (q (q (q (w 0x3e4c4555043889a 0x411614581369f27 0x37b2823c71d1e3d 0x1a1c32947938f26) (w 0x1d7a329c6330c5e 0x19a2824c1070216 0x31ba334c4eb05f2 0x274319504b8322)) (q (w 0x56c3d3504d8136 0x5543ad504f82ba 0x414e465851aa0a3 0x1b743fb81530f65) (w 0x385e34a8e16a0ab 0x2b4282bc1e31a25 0xe5e002839708be 0x20a568c10d028d))) (q (q (w 0x410a130c26103ae 0x279400650438c8e 0x44c22e49e59d52 0x12a4791445d8016) (w 0x416e1e484daa0b3 0x41761b683690915 0x417e1158225131d 0x180a830ccc70875)) (q (w 0x181a831c5570ab2 0x44c27050658bb6 0x1b4c16d43c98792 0x25a67a18968a0cf) (w 0x21846ad81931b25 0x11545474861872a 0x3d0e82d8b26951f 0x136a82dc2310bed)))))) (q (q (q (q (q (w 0x2ee2834cb2707a2 0x6b42b8506b889a 0x11761e6845ca0db 0x129c49888dd070d) (w 0x12a482e506f8952 0x41ce1298ee6a0e3 0x33f64388cfd0f5d 0x21a483ac40f1a1d)) (q (w 0x2214438887d0f5e 0x3bac00a507790fe 0x19e02580669dd7 0x1e9a016c02d0311) (w 0x2ec5a5418982a2 0x5340ab87a8a0f3 0x2f1e05f8bc6a0f7 0x51a0c4c1890f99))) (q (q (w 0x8f4764507d9756 0x31ae0868c6aa0ff 0x3652840c3091559 0x18ba6cac94b20ba) (w 0x190c22686811312 0x2c7456e862aa107 0xb2451d4add8d02 0x21fa842c1a90346)) (q (w 0x166e43887af0b36 0x226444d90811141 0x420448350878fea 0x42263ff88ff1202) (w 0x3c5472fc1c91cbd 0x422e7828f158afa 0x14f2846c76f0b21 0x12a45eb508f82d6)))) (q (q (q (w 0x193c1648684a123 0x17845cb8b8d0afa 0x19046d68904a127 0x11bc23d862ea12b) (w 0x42660b8853ca12f 0x426e083810b0ea1 0x265284ecd150a79 0x1ec284fcb010186)) (q (w 0x2e1455a50a1847a 0x42961568c2aa147 0xc2483f50a7847a 0x24ac46a8386a153) (w 0x42b605c8de4a157 0xdbc1b680131ad5 0x42c617c8ec8a15f 0x21a2859c10b161d))) (q (q (w 0x2f7e442887f17be 0x252444f8f771a25 0x8ac1148d138cb6 0x42d659c86070aca) (w 0x3e8a82fc6bd20bd 0xd2c38989b9099a 0x139415890b520be 0x8a467e505f8d7a)) (q (w 0x1a1c35e8b390aca 0x380285ac4910d1e 0x42de38989b9099a 0x1a3c82f90b520ed) (w 0xe0c22184910d26 0x1a1c247846f0a46 0x3d741a1505f9422 0x22ca1a1d0b712e6))))) (q (q (q (q (w 0x1fdc45888b91506 0x3fc4a68343110e 0x19f4153856515c6 0x2e2c82f8b970d02) (w 0x187408a8523009e 0x1244221845708de 0x5bc0b8813b091e 0x15040a4816502d6)) (q (w 0x1a3c34386bd09ca 0x36ca1a1c0e30d26 0x36ce7048115017e 0xbe44c78ec91f15) (w 0x1d844df842f0862 0x6646be819d0336 0x101406088351036 0x36cc28780f5028a))) (q (q (w 0x417e1f4853909ca 0x21d443487950fe5 0x1c0c38282a5143e 0xa6c135834b0e26) (w 0x2a64114800d035a 0x3dc19b804f131a 0x33f250fc5f3067e 0x10d40718a1f1a26)) (q (w 0x78c17c8612943f 0x1ef43e587b10776 0x3fc11787b90f86 0x622689c22b044a) (w 0x344c50f8189a0f6 0x3dc07184e5086a 0x33dc19f82cd009e 0x42d632d887c943f)))) (q (q (q (w 0x8a407f8f7703c6 0x9ac84b856b216f 0x421c51782d905b6 0x1c4c38a87050f36) (w 0x1a1c35e84e50696 0x3eda85cc6930d1e 0x8ac11280ff0462 0x28bc5318344a177)) (q (w 0x1f540a687f4a17b 0x15ac85b82daa17f 0x9ac38990970e0a 0x42fc51790bd068a) (w 0x33dc50f90bb2172 0x11bc23e80b50916 0x39040a28c1b070a 0x417c07b804f1c12))) (q (q (w 0x1a4c34786870d7a 0x287e1a1853901c6 0x67440f82cf06b1 0x51460d80c10332) (w 0x14e46d980f5024e 0x8941268a10a0bf 0x196c6ff50b7809e 0xc047d450b9a012)) (q (w 0x10d485c50bb9ece 0x22643c98e3ca183 0x3fa3c9c891111a 0x21aa85bd0b72182) (w 0x42e407f50c18562 0x22cc1808ec8a187 0x92c3fb88b11172 0x2032862c2250456))))))) (q (q (q (q (q (q (w 0x24ec4a489411506 0x1fcc541887ea18f 0x2452864c88510fa 0x432e49e88f51c7a) (w 0x3fc863865b2191 0x1e4c85b843b218a 0x3824237848b0712 0x417c07b804f1c36)) (q (w 0x1a1c35e84e5143e 0x101407186930d1e 0x1e4e1a183e90a72 0xea433e861d0915) (w 0x157c8414a1f8766 0x11bc33e800b0916 0x34541c38e411b66 0xfa43c98f23143e))) (q (q (w 0x1a4c34383430a72 0x3fc68990568687 0x207c3b089bf01da 0x206c0c7875b1afa) (w 0x52405f80c11b02 0x1a3c34386bd028e 0x1e4e0b781710d26 0x287e6b48193212d)) (q (w 0x50470480bf0182 0xd0c27287930d0e 0x63459188348f27 0x15040a080bf0182) (w 0x1e4c0b2850f0a26 0x264a3c9c3430d7a 0x154115834b03ba 0x2e2c1f883e30c0e)))) (q (q (q (w 0x264e51785390292 0x9ac1158a630695 0x157c2b29097044e 0x264c291846f0916) (w 0x1af48318b390292 0x1a1c51785390d1e 0x264e3498faf2186 0x2e82531d01f1229)) (q (w 0x2e2e14d805504d6 0x148c05683f107c6 0x1b45c540ad8016 0x2b41c0847d07a6) (w 0x2b672d8243001a 0x1521e9c3e307a5 0x2b412f82130412 0x1a942da860703aa))) (q (q (w 0x1c4c38a87050f36 0x298c52983470c6a 0x2ce41e984e5145e 0x33dc4c98faf20c6) (w 0x14e40a4868f0d7a 0xb343498687066e 0x3fc1098224815b 0x1541f890b900da)) (q (w 0x28bc1e982db03ba 0x3e8c0768f6680db 0xd1c389870500da 0x371c44d406d945e) (w 0x22643d888a10fea 0x2b4036825f9122 0x1a1c35e8a1119ee 0x52458786930d1e))))) (q (q (q (q (w 0x3002036c17102d6 0x3c8c29c86870d1e 0x2b61a1879300da 0x89454c821304d1) (w 0x29cc16d42cd80aa 0x14e67ff890c866f 0x14e426580ed0d89 0x1c4c38a89b90f36)) (q (w 0x298c2458443068e 0x19f419b85651eca 0x27c40e582c90c8a 0x2b8c16681dd03da) (w 0x15c08d42cd945e 0x78c02a880700af 0x1b16517833703ba 0x3b44038aad1011))) (q (q (w 0x1e6c3628a630a72 0x263c1a287150dbe 0x2c3c51782cd1096 0x1f5212fcb0f04be) (w 0x1f6c3f387a720ea 0x97c15687e50fda 0x1af427280ad20ee 0x2c3c34783d30d26)) (q (w 0x5ac0a486871c36 0xd0c3c9806d02e2 0x1b8c02b805480db 0x38f4309874f03ba) (w 0x22e407683010776 0x22ac3fb88b1114e 0x1a1c272806d110e 0xd0c34783d30d26)))) (q (q (q (w 0x50c0b881490f26 0x133429c40578686 0x1b63cd87492196 0x1e4c02b816517b5) (w 0x2b653780fe80af 0x22e412fc5b71d11 0x1fdc45588b1114e 0x1b438a42cd9166)) (q (w 0x1b42668a7c8687 0x324c68a406d8e92 0x1e4e32d89308d8b 0xd1a4c9c65b1275) (w 0x27c617c907714e2 0x23ca538c3931a29 0x1f6c17c8d1116d6 0x15c27288e7114e))) (q (q (w 0x26ac7ed892094e7 0x1c5253eccb90e36 0x29f41a3822b0e1a 0x1c3650882f919ee) (w 0x24ec3f282f91a21 0x1c3253ec91b1162 0x3402386c6870d7a 0x246c45887c3081a)) (q (w 0x418c600870c95c7 0x58434786bd09ca 0x15c28f816302be 0x3f82386c1490d0e) (w 0x5843868b8b887e 0x1c3634380570a3e 0x1c4c0a084431811 0x29cc1a380bb186e)))))) (q (q (q (q (q (w 0x229c0ae82f9055e 0x139447388e50f72 0x210a157c0570e1a 0x301c4c348439372) (w 0xbe435e87130f32 0xeec67b884314e7 0x268453e8a111f46 0x1c3427282af14fb)) (q (w 0x418c60080570d1e 0xabe34786870d7a 0x40245d0c65b0f5d 0x264c43e4c0780e6) (w 0x3fc60090b89327 0x28ac2ed8607049a 0x1c3402b851f055e 0x1a3c34386bd20c6))) (q (q (w 0x36445a587da855f 0x229c47982f91a22 0x1a3c53e8c0991ce 0x9748324a7da016) (w 0x78c3834d139456 0x344c6008a7c9b03 0x1af42729063055e 0x1a1c02b851f0d1e)) (q (w 0x2fc50f42af8e1a 0x10fc237900b091e 0x2fbc15783e90a36 0x1a1c02b851f0e1a) (w 0x26e461f8dec855f 0x14ba386c3bb0e6a 0x5742974a1f8292 0x289253ec9231172)))) (q (q (q (w 0x28ac2ed8ca51f06 0x1c343a98a1f14fa 0x1af427287cb1d0e 0x24f449185f30a3e) (w 0x26fa53ec91511ea 0x30fe8058bef178e 0x1a3c1578a7d02c2 0xabe34380570a3e)) (q (w 0x1e741f490971069 0x1c75c800d18a2 0x372c0ec8d130022 0x5dc7468aeb0bb6) (w 0x1af412e8bdd18ba 0x1f6a0ecc68f0d0e 0x2b0415687b920f2 0x1e8438e89ab068e))) (q (q (w 0x21c417c8fc50f46 0x239c47788e5114e 0x1efc7508d0e94fb 0x2e72628c8ad123a) (w 0x31446ef8b9d8e1a 0x1f0c11e8ae298a3 0x2b8e62888b1126e 0x243c4558ddf1a1d)) (q (w 0x2b8c484890d0f7a 0x38b4386875295c7 0x20c43b08c518816 0x402c5f7882d0ea2) (w 0x29f653e8ae302c2 0x239c453815d0f71 0xbe4750907e95c7 0x22b448e891b0f7e))))) (q (q (q (q (w 0x57455687c498bb 0x2f6c40f4ca585f2 0x32960a48799194a 0x344e3de815d1155) (w 0x5245f7870d1949 0x22c40ae87c2994b 0x31746ef8d13194a 0x1c347d84c5d95c6)) (q (w 0x1d8420582f9194b 0x20b43a8881f1062 0x2fbc62e900b104e 0x13945e38a7d0292) (w 0x1a1c157851f0d1e 0x30fc3e54a7d80ae 0x102c5ce814902ba 0x23d448a89431172))) (q (q (w 0x139453e8923127a 0x1a1c02b851f0d1e 0x2f6c4134a7d855e 0x31765ed8830987f) (w 0x344e205903b1bbd 0x243c2db8ad91f45 0x1d826d9c52f173a 0x31746898db317b6)) (q (w 0x2f1c0b18bef187e 0xc947a54db38d1e 0x147c2728db29c83 0x2fbc61f4db38d0e) (w 0x3f6e0a48bc71e97 0x1f1405d81590fcd 0x1d4407b900b0282 0x2e145564fff8292)))) (q (q (q (w 0x1df43cc85f9170b 0x2f6c416501f8b6e 0x40ee5f7901f0e1a 0x2ec82bc1590fc9) (w 0x3dc80581410f86 0x344c7ff903b0ec2 0x5245e38bef18ba 0x13946d98fdb0d1e)) (q (w 0x26fa689c6870a3e 0x1a1c5e38bef17b6 0x250c2058b9d0292 0x248c49e88f5122a) (w 0x13941578a7d1a26 0x1a1c02b851f0d1e 0x402c5f7881a855f 0x5745ce4a7d82c2))) (q (q (w 0x2f1c53e4d13881a 0x221c68987b10d26 0x2234448851f09ca 0x15c449868f1132) (w 0x29f63498687055e 0x176c6d782590c0d 0x5248088a2b02ea 0x1ec45c5840d173a)) (q (w 0x1af42728a7d03b2 0x226444688910a3e 0xabc02b88930d1e 0x221a2edc6930d0e) (w 0x407c55a8aad0682 0x1c340a4877d0f32 0x176c44d840b173a 0x224444688991142)))))))) (q (q (q (q (q (q (q (w 0x139402b82af1126 0x15e349868f0d0e 0xabe4dc879b0b1d 0xcdc65a87130e2a) (w 0x1f6c68a82b91eca 0x12ac25382f911e6 0x23ac47288a70952 0x139447388ed11ea)) (q (w 0x176e41f8e3c8b1f 0x26e471e470d9372 0x32e47b3871301da 0x8ac5088fa914fb) (w 0x129c831821b1a2a 0x1af427285350952 0x1efa5c5c0570d0e 0x37b4421840902c2))) (q (q (w 0x1cfc3a080010716 0x3c407784650892 0x1e6c71e84cb0d46 0x1c4c38a87351372) (w 0xbe410d822b1972 0x20bc45683db07d2 0x146c4918917118e 0x12041dd8b8b0a3e)) (q (w 0x11d435e860b09ca 0x1a1c34780570b1e 0x24242548fa28003 0x264a000c0570002) (w 0x4347891b0952 0x1c744f8400180ae 0x21441f8e3d0e9e 0xb341f88a7d0456)))) (q (q (q (w 0x32d21c5c4e50a46 0xbe43528409936a 0x22bc3f185b70572 0x144c68a90ab20de) (w 0x14d423a84e50716 0x14dc25384ab0952 0x1d063a38e3c8717 0x28bc15c8a63068e)) (q (w 0x22e44a487ed1a2a 0x12a4272838b126a 0x341a1c5c4a70956 0x16dc15c88010812) (w 0x22ac48987df1a2a 0xe2c4858915121e 0x129c25584a909ca 0x196c05187ee8717))) (q (q (w 0x1c1436f806d05b2 0x18f431d87130e2a 0x201c5298cb501da 0x1f9468a82f90572) (w 0x24f448688b11276 0x12ac253838b124e 0x182c27284810952 0x1a3c02b86930d0e)) (q (w 0x1c744f98cb480db 0x247417c8aad0f46 0x1b4491891b115a 0x1a3c02b858f09ca) (w 0x1ff2000c0010d0e 0x129c68a87db029a 0x239c47588a70956 0x3e8c8178f6680db))))) (q (q (q (q (w 0xe2e7d48a731372 0x1f94204c14d100d 0x34545088cf70716 0x12a425584a720c6) (w 0x1a1c35e84e50a6a 0x24821c5c0570d1e 0x146c48c83e91802 0x11d434786870716)) (q (w 0xe2e02b800100da 0x26e43cc8aad1f6d 0x52441f8e3d0b1f 0x534400463b85f2) (w 0x21ea31dc63b0fbe 0x144c68a906f0cb6 0x11d4272863b0c7b 0x18ee25484a70956))) (q (q (w 0x1fb468a814d101d 0x129c255863b126a 0xb344578d148c77 0x1f9468a84088e8f) (w 0x129c3a3863b124e 0x1c343cc44098956 0x247417c8aad0c77 0x248c484891b115a)) (q (w 0x1a1c272838b0812 0x403681490d1e 0x78c07f400180ae 0x3b4180861280db) (w 0x3e8c204c3bb0717 0x264c0f18f811ece 0x97412680ff13c2 0x129c831821b1a2a)))) (q (q (q (w 0x1af427285350952 0x14d602b868f0d0e 0x35040ba867b098d 0x86c12c8eff0fdf) (w 0x28ac1bd83e91672 0x147c28d891902c6 0x1a3c34386bd0a6a 0x14d6000805708ea)) (q (w 0x3e8a2c7d0bb0b1d 0x264c7d4858f0bb6 0x129c29b863d13c2 0x163e23a84e50952) (w 0x3fc178824b1e31 0x407c4148aad1d42 0x1d2c4dc8a910f32 0x31722edc5b711ce))) (q (q (w 0x38c0a080bf0182 0x24740b185db1c7a 0x248c48488e71236 0x139429a858f0a3e) (w 0x402b868f0d0e 0x1f6c2588c088003 0x3374571815b2016 0x125447a88e5114e)) (q (w 0x14d611586870a4e 0x1c7465c8c011421 0x1254272852d0eba 0x149c28d83e90706) (w 0x5244d0458f88ea 0x18f66c388aa8bb7 0x20be458815b0fc9 0x163c2ed8c01098d)))))) (q (q (q (q (q (w 0x146c1f4838306f6 0x1fb22c7c4750a4e 0xadc15a89490962 0x432c16a85950b82) (w 0x1c744dc87a50696 0x1d743a982f505e6 0x24f424a852d13a6 0x29544df42b7908a)) (q (w 0x1fb48058d4b0176 0x5240ae815b0f96 0x245445c83bb056e 0x8ac29a858f127a) (w 0x1af427285f30436 0xfa41ed851f0d1e 0x15c23a85270a36 0x30fa15bc6870002))) (q (q (w 0x36446a5814101ea 0x2b8c0ad900b0fb6 0x1e844d5852d0292 0x23d445382f91f8a) (w 0x102c29942f38a4e 0x14d666e88b307b7 0x24a423285bd01bd 0x3d4435281c31072)) (q (w 0xbe41418cb5155a 0x2ab42db883681bf 0x132c29a80df1166 0x1d7438e8e3d0776) (w 0x1e6c3a987a51372 0x14e206fc52d0eaa 0x2842141c8ab05f2 0x125406f86650cd2)))) (q (q (q (w 0x1f0c0b0808488cb 0x24dc66e823d0456 0x1e6c14184651162 0x119624a852d0eaa) (w 0x102c295870d0ea5 0x14d60a485db1f6a 0xa0c2058c350f41 0x29543b0458f921e)) (q (w 0x1f948058d4b0176 0x22c40ae815b0f86 0x11940a4858f0a6a 0x8f45df4465892a) (w 0x1fb43e588850a6b 0x1c340a4815f02c2 0x14ac3ae87530e3a 0x24544a188b90816))) (q (q (w 0xadc1798465127a 0x1254347860b09ca 0x146c1f883e90a3e 0x402b84750a4e) (w 0x1fbc77a42b78d0e 0x28ac0ea824d01fe 0x1af40ec8b390436 0xfa41c1837b0d1e)) (q (w 0x147c0b184750a36 0x23ca0ecc6870a4e 0x3f543338ee9057a 0x74411585330bee) (w 0x1a7c178835906b6 0x1d54520879b1f8a 0x23d47bf852d0eae 0x3ba2179c8ed11de))))) (q (q (q (q (w 0x1ee45ee8be51f96 0x278425887db02b2 0x58c24a84e505e6 0xbc4618853288cb) (w 0x1c3448785390816 0x42d47dd45c182c6 0x199e03980fe8bb7 0x18d481c466993ce)) (q (w 0x210e1ac867f05e2 0x39843348bdd0f85 0x2c42bb85db1086 0x176e49b840b02c6) (w 0xca47558e61098d 0x176c115835d06b6 0x1d543cd85c1121a 0x149c24a852d0ea6))) (q (q (w 0x320c7c545c182c6 0x176e5ee81751d8a 0x131c5f28fcb1f15 0x102c6ef8bdd0bb6) (w 0x428c29c45db8a4e 0x58c386890f0cd3 0x2f747e58ee49087 0x1f940ac87c3122f)) (q (w 0x210c4c984b117ca 0x1d5c52087530b82 0x176c29587550f36 0x1c3448a45c1892a) (w 0x14ac3a985c1127a 0x58c0ec84650bb6 0x147c24a868f09ca 0x4293851b06f6)))) (q (q (q (w 0xadc02b84750d0e 0xeec41b8e3c8003 0x2ad20ecc7a51372 0x29043cd82b7970a) (w 0x3eba232c7570eaa 0x176e34985c18952 0x227c263865b05bd 0x210e0608d6885bf)) (q (w 0x133c0718c0105bd 0x120429687531372 0xeec23a849509ca 0x1a1c44c85db1126) (w 0x1a4c44b89510d1e 0x352c07a881a85bf 0x2ec3d881411f12 0x221c0a4903502ba))) (q (q (w 0x14cc0b090a09293 0x1d4c44d870d0816 0xdec4a4852d05be 0x176c28f851b1126) (w 0x15c23a849509ca 0x223434788991122 0x1a1c00088a1110e 0x1fbc28f42df8d26)) (q (w 0x7541298daf0bb6 0x1af459c821b076e 0x254423a868f0d0e 0x407a299c693112e) (w 0x224c0b1840b0e1a 0x14cc44d85c10a3e 0x1a1c450889109ca 0xb7c34786931132))))))) (q (q (q (q (q (q (w 0x1a4c02b8001111a 0x15e32d88168003 0xddc82e851b20de 0x241bc800f0026) (w 0x3002000c6870002 0x2caa16fd09115ea 0x232c29145338002 0x17065d6854907de)) (q (w 0xb7a2edc1e30811 0x15541ea42df9e46 0x91e4ee824687ab 0x146a386c0010d7d) (w 0x132a3f7c37b06fa 0x78c37d859717c2 0x1e944dc87050776 0x27763228b969293))) (q (q (w 0x1efa4f8c15f1341 0x29ce82787e102ae 0x414a53ec2591c3d 0x2e165d6854907de) (w 0x1c4c38a8705048d 0x2e2e2a28fde848f 0x3c8c6008bd71fc1 0x28ac7208efe973b)) (q (w 0x9747ee4be194fa 0x3f12604c3f107d2 0x316a61ac8a705f2 0x29c42454c3f946e) (w 0x2f4c2218f67146e 0x264c1dd85b71806 0x13945088fb705f2 0x3e8c000853313c2)))) (q (q (q (w 0x264c2058ca494e3 0x139462dc9211f6e 0x317650889e105f2 0x1e7c520866d0b75) (w 0xa0c489890d0b1e 0x317448488e5121e 0x29c629984e514e2 0xbc45208c311569)) (q (w 0x101426586d50e96 0x5ec61f85410886 0x2f4c7b3850f0a26 0x3edc2db89e10776) (w 0x14cc00084e51326 0x58c7a546d594e2 0x21043b64a71978e 0x2ad41d381c50ce6))) (q (q (w 0x1df43cc852b0bea 0x102c2db81d90ea6 0x3edc4c982fd05fe 0x1b544f08c5b1242) (w 0x1b567d1853309ca 0x39fa420c4310a81 0x9ea618c1a90aaa 0x2dfc36a4c5b88ae)) (q (w 0x3c8c724867c8dab 0x23b262ec50f0a26 0x1022641c8ef1fca 0xb4c49b88091f4e) (w 0xa9c0a48e4e994b 0x329411883451972 0x91e17c82471906 0x320e55689490f31))))) (q (q (q (q (w 0x3b47b288071012 0x17043a382f9048e 0x32f2123c4e51c36 0x30fc2c183930c3e) (w 0x143c2898c5d1a2a 0x473280ff048e 0x91e36a8f230a66 0x1a142b685ef1975)) (q (w 0x30fc2c183930c3e 0x1d1e2898c5d1a2a 0x1a8c48d870f0f3d 0x2fb431a85770b6e) (w 0xd1415386810d0a 0xa9c5f6470f8462 0x23bc45382310c6e 0x157c31546379efe))) (q (q (w 0x3ed405d89890922 0x1a0433e82a7196a 0x1c4c3cc86a30c6a 0x2f1c48e89371292) (w 0x2fb61698e6501fe 0x246c351840b1859 0x1c644a4879b1482 0x8c438787130e2a)) (q (w 0x1c3e73280ff17da 0x1c3c4598c831161 0x18de73280ff0c6e 0x8b4387c3a70ed9) (w 0x1df455a852b0bea 0x16dc0ec840b0ea6 0x229c45988b1115a 0xbe417e82ff103a)))) (q (q (q (w 0x199473280ff0c6e 0x16ec0e2870e8c6f 0x1d4c3be8ab50a56 0x22b42db81d90816) (w 0x207445388b31162 0x71617c82fd05fe 0x16442dd83891991 0x1cd43d28a411bda)) (q (w 0x16dc20587990f3e 0x18da0ecc3bb155a 0x42728247170a 0x2622123c6d50a66) (w 0x3e6471e42fd812e 0x231471e42ff8b6e 0x157433e4637955a 0x32ea387c47b1196))) (q (q (w 0x160c1c98ed30c3e 0xe1c61f8c5d0f3f 0x3c8c732870f0a46 0x1afc0b88ba50a82) (w 0x207600086d5048e 0x19f4017855d0c55 0xb1482b87c2918b 0x3b947168b0717ba)) (q (w 0x25244d589371236 0x2c1e35187990f42 0x30443b082ff0ea1 0xb1409780e301ee) (w 0x18d458382f106b2 0x29c428d83f1118a 0x39945bf870f01fe 0x2f1c16984e503d2)))))) (q (q (q (q (q (w 0x2f940b180010d7e 0x91c299881d0a3e 0x1e7c2a042478daa 0x5ec68a8c5d187e) (w 0x1e8a387c50f0a26 0x157c314479fa0ce 0xaf462d481d8cfa 0x231634086290c56)) (q (w 0x29c61618adf1c3d 0x1c3e7328f230e1d 0x32e456fc2312049 0x20742454b078292) (w 0x30b6237847b17db 0xa0c3d1871d160d 0x243c27285c11c12 0x461687471156))) (q (q (w 0x91c48586d50a66 0x2ec7c4882c8e8f 0x38b431e8bc71822 0x1e8411e89ab0f7a) (w 0x102c141890d1d92 0x1d1c28f8909170a 0x243c472800109ca 0x91c45582f90a66)) (q (w 0x1d1e5d283868507 0x43878c2d1c36 0x1b5414182471216 0xb1407b812e960f) (w 0xd644168fb90426 0x2f1c6088be506b6 0x38b40a481e91fae 0x2e1448685b715b2)))) (q (q (q (w 0x1b54141800109ca 0x2c1c484840b0a3e 0x14cc123890f11ca 0xd1c0a48e08848f) (w 0x22147d4829d185a 0x1d3c38e86d305b2 0x17045318a2f2196 0xa0e123800109ca)) (q (w 0x1a1465d85ef1895 0x31742c1861f0dab 0x345461f83931f52 0x4141850f0a26) (w 0x2212141c247126a 0x8f438e834b055a 0x287c3f687cb0eba 0x102c0a4815f02c2))) (q (q (w 0x1fb256cc92311ea 0x38b40ad813f0176 0x3dc56c8c410ea6 0xeec5e38c11137e) (w 0x147c4918b85127a 0x23d400084e50506 0x91c4a188b9122a 0x232c3a342838a66)) (q (w 0x1d2c54885970a8a 0x24f48658feb0776 0x139470d85c114c6 0x3fc48a88f5126a) (w 0x3ea23a3c2d31cca 0x91c00087470e1e 0x5643f642838506 0x26fc80587cb13e2))))) (q (q (q (q (w 0x1d4c7168bc71822 0x2e1449e83bb1882 0x1394141851f1246 0x14cc4a189150002) (w 0x264a123c24711ea 0x2cac6528f670d9a 0x27847d18e6501fe 0x91c25484e50b82)) (q (w 0x316c61842838002 0xa0a366c1a9146e 0x425486cd1d6e 0x42c2141c24705a6) (w 0x28444c9840b0462 0x399407f8fb71242 0x2e1427289e10a66 0x317a366c2830002))) (q (q (w 0x229c3ed8c3502b6 0x406448e470f91ce 0x2474641891a8e8f 0x25247d88fb495b3) (w 0x340206fc60b01be 0x102c458823102b6 0x2b6406f89370fca 0x163c48440df838a)) (q (w 0x71406f9024838b 0x19942588c010e1e 0x42728b850d9a 0x146c1f48383092a) (w 0x37e141824708ea 0xd6416190311e39 0x2f844738ad905e2 0x3bfc1228e1e838b)))) (q (q (q (w 0x2f940e280ff13ce 0x71627281631242 0x24222c7c16317c1 0x71628f8001038a) (w 0x11d4366d00d098d 0x91c14180df0fde 0x29f45158ee88e1f 0x3ba256ccbe502c6)) (q (w 0x5643dc8fcb17ba 0x58c3ed8ad905e6 0x1c77942f397ca 0x28ac008800d01fe) (w 0xe0c6048a7d0dce 0x2c1e762808495b3 0x252476282f11e31 0x14b403987530f8a))) (q (q (w 0x56458387c497c3 0x24dc73280ff17c2 0x2c1e5f281630fce 0x245a414c5b71051) (w 0x1e944148e0517ca 0x408c205852b0ea6 0xbcc56c86bf160e 0xfa4272816317ca)) (q (w 0x146c28f849507e2 0x12c400081c508ea 0x29043cd866885e7 0x102c29587570eaa) (w 0x58c5f28ad9121e 0xbcc472890d09ca 0x125400081c50e1e 0x11d4141851b0a3e))))))))) (q (q (q (q (q (q (q (q (w 0x2e1206fc0df048e 0x37e06f80010506 0x2cc20e2c2c12051 0x12a47d442838776) (w 0x131a179c0df048e 0x11d43f7851f13e2 0x3002334c2f3048e 0x119c224470f926a)) (q (w 0x2d43a282ad018e 0x6c24986cb110a 0x1c3c4a1894f0712 0x3c407784cb0886) (w 0x120449e90cb0776 0x23d446f88450c16 0x1cd43ae86db122a 0x56c29687531372))) (q (q (w 0x139424a84b10fda 0x445c8669170a 0x37c49a892312a2 0x432a063c24705e6) (w 0x1d4c0a189b901c6 0x2b644a1840b0a56 0x23d4272816317ca 0x19a45c284950002)) (q (w 0x147c491851b018e 0x91c23a80df05e6 0x78c19b40c78002 0x23b417b814d0572) (w 0x23cc7b287fd0fb6 0x2f1c6b540df914e 0x37e06f9024848f 0x37c7328c0701fd)))) (q (q (q (w 0x37a15cc16f01bf 0x275c15c85411c4a 0xea443340df85a6 0x144406f82b9933a) (w 0x14544eb89cb0a1a 0x37e063800105a6 0x3e8c7b3902f1325 0x5547b342f39372)) (q (w 0x325a19bc9211422 0x11262aa81a30aae 0x2482233c82f1235 0x3edc7b38993205a) (w 0x19be338866e8cd3 0x26c2338c66913c1 0x2424487840b15be 0x278433888ab1002))) (q (q (w 0x37c00084e5066e 0x314449046718a66 0x1394387cfb71326 0x125c32d87ea8e8b) (w 0x253c1c484910176 0x1d2c3a987390a56 0xeec0ad84cb1882 0x28444c989210816)) (q (w 0x110c27287451f6e 0x278428c8517187e 0x14cc06f80011f46 0x10ca06fc0c70ce2) (w 0x179c3cb4433849e 0x37e06f80c7092f 0x15241f78c570a39 0x1d160638671975a))))) (q (q (q (q (w 0x1d12417c37b1921 0x160c4e547458a4e 0x190433e8f23122f 0xa3c05d82c893e3) (w 0x410c2af8d990922 0x19f450089890672 0xb4c5e38641163a 0x406380df13e2)) (q (w 0x26242c18c389313 0x37c320867d1e46 0x40cc45640df818e 0x316c315498994e6) (w 0x272c0d48555146e 0x122c2b3824695b3 0x2484788870e848f 0x2ec5778fa313c2))) (q (q (w 0x18ac2b381930922 0xfa41f8832704f6 0x91c237851d1b32 0x416984e51822) (w 0xb4c56c8797178e 0x406380df0a66 0x1e0e0f18782848f 0x3fc4f08e011326)) (q (w 0x110c31585ef0a8a 0x38941d4848b04f6 0x2f1c0b887970a82 0xdfc1be8fa505a6) (w 0x13942998247105e 0x91e00080df018e 0x91c1968c0b1935 0x406380df0a66)))) (q (q (q (w 0x51405d8af2848f 0x2c1e3348fa295bf 0x272c4f08adf0292 0x91c32486ad0ab6) (w 0x2e1606380df0a66 0x2e14417817115bd 0x91c32486ad01be 0x48406c4adf818e)) (q (w 0x2ec4338141075e 0x30e428c816315e6 0x2b7c32486ad01be 0x91e123855b018e) (w 0x144456c855b070d 0x125c12343af8a1a 0x8c6c14247818e 0x15241c98c6d0922))) (q (q (w 0x60442044978bce 0x68c2ad86b29083 0x11bc24548678352 0xfbc2c1855f070e) (w 0x2c744628fa11c16 0x91c3208f230cfa 0x31c169800101be 0x91e25389ca81bf)) (q (w 0x229a56ccc730ff9 0xbcc3a94adf9f1a 0xbce19b89e10a5a 0x3114115857f0ae5) (w 0x30e410d83b70756 0x78c1dd844912a2 0x3fc4c989e10bc2 0x177c1ea8b0a8437)))))) (q (q (q (q (q (w 0x2e1611583448aff 0x24844ebc9d7048d 0x416980c701be 0x24dc1188c7297c3) (w 0x22ca603c8b1100e 0xbcc5f0497792ee 0x31c4eb849509ca 0x19c406f800105a6)) (q (w 0x416980c713ae 0x145449042f381be 0x165a4ebc0c705e6 0x1c8c36181b3030e) (w 0x6c39680f101de 0x253c5fb8e3d06c2 0x1d4c39a89b90f4a 0x3edc1dd840b0a56))) (q (q (w 0xe7c077c99313c2 0x182c2728481098e 0x34d2078c475092a 0x110c5e683bb1996) (w 0x256c4758a37124e 0x125400084e501e2 0x146428a853301be 0x3c64eb80c705e6)) (q (w 0x1b0e23a8ce7098d 0x1b0c4ad85591759 0x146428a80df01e2 0x3c67d180c705e6) (w 0xeba179ccf70695 0xb4c0008921094e 0x1b321d7c0c701be 0x3c406f8475105e)))) (q (q (q (w 0x86a361c3af0a4e 0x31c36180df0dce 0x182c077421b8002 0x27ec61c839f0436) (w 0x139424086c3065a 0x3c406f84950002 0xeba077c3af018e 0x30e210dc0ef0e8a)) (q (w 0x86c196886719ce 0x3c406f80c701de 0x78c81240ef9f46 0x200c77b80ed0c26) (w 0x2ef2078c4a91236 0x11d428e83ef07d2 0x86e06f80ef0952 0x1b4c4a48f6505b5))) (q (q (w 0xebe0f1875d0ea6 0x2b7c361c40b1f69 0x301a366c52d0a56 0x86c3669025075e) (w 0xbc407884b1092a 0x12a432084751b32 0x406380df01de 0xebc296421b89ca)) (q (w 0x2fea366c8ed1fa2 0x1d4c1d7880701da 0x14ac2058fd2875f 0x40941d786cd0a5a) (w 0x1394078821b14b2 0x366417884b1092a 0x12a4063864108ea 0x3c600080df01de))))) (q (q (q (q (w 0x1c7461d82ad10e9 0x1394455852d0eba 0x11d46cc82f1092a 0x53c00080c70c82) (w 0x242425887df1002 0x37c07784a901e2 0x3ee4161813c8437 0x86c52c8fa50656)) (q (w 0x11d40008d9901e2 0x3bc32080df0952 0x3ccc3a740f1818e 0xbc419684cb115e) (w 0x27ec22182a70776 0x28dc51d89270fc6 0x30e448c890b11d6 0x31c00084e501e2))) (q (q (w 0x3bc25684b10952 0x56c4e940f181be 0x95c70f413d8462 0x31c25486708437) (w 0xebe07880df01de 0xcb407f813d115d 0x27ec85585eb05e2 0x15fc48c83d50fc6)) (q (w 0x3c41d785191872 0x3bc25484b1095a 0x31c06f849508ea 0x146a063c00109ca) (w 0xddc1bc8f2920e2 0xb4c85780c681bf 0x151414140c78002 0x1e6422187a51746)))) (q (q (q (w 0x226c18490871806 0x226445087f5110e 0x42047b340ef911a 0x1e6c7d489931f6e) (w 0x284467b83470e2a 0x340c32d8f7081e3 0x3c627280f11422 0x147c2918e090292)) (q (w 0x14cc0788522827b 0x42cc3d340f18a3e 0xebe0a681510f9e 0x1d6c0858b0f20f5) (w 0x2fbc1d7c3af0f9a 0x14dc0788a111b1e 0x14cc077851f027a 0x3be2728001018e))) (q (q (w 0x147a078ce3f11e9 0x1c32077c0ef1836 0x128409ec48b0ace 0x4077846f1196) (w 0x42e040ef8a3e 0x399442540ef81de 0x1c7428f8e1b1e3e 0x200418485390f46)) (q (w 0x243c27288ab122a 0x53460d87de87ab 0x147c000853307aa 0x170407788ab1002) (w 0x31c7d740ef8002 0x122c2b38fde87ab 0x15fe0b8851e8a6f 0x159c24980c117a1))))))) (q (q (q (q (q (q (w 0x128429b46cd9746 0x363c366470d88de 0x16540ee8dd68d9b 0xbc45488af306b2) (w 0x110c2658c030e96 0x27842db83bb0d9a 0x13947d489931f6e 0x15fc3868e090956)) (q (w 0x14cc28f80010d7e 0x17047d180ef07aa 0x12a416f40ef8002 0x42a216fc51f01de) (w 0x3c4529457f881e 0x3a047c246cd914e 0x1a1415386cd1562 0x2fb424586350ac6))) (q (q (w 0x371a366c6bf0292 0x1f6c43887b9055a 0x229c3fe88ed11de 0x24dc768867c8e1b) (w 0x1a8c1dd86350f86 0x26e43cd8a410996 0xd2438987150e32 0x1c8e4a68ab10612)) (q (w 0xeec15680f312e5 0x1fdc3f988090f9a 0x1c342218723100e 0x5bc7c181490d9a) (w 0x399442584a902d6 0x3bc16f8e1b09ca 0x3c7a079c0010a3e 0x420442586cd936a)))) (q (q (q (w 0x24344878e650612 0x3cc48a88011156 0x147c70d800109ca 0x30b2079c14905be) (w 0x2e9407942df8952 0x416f85231c12 0x170428f80ef0952 0x7ac3ce40ef8002)) (q (w 0x67c2c040f384ea 0x31fc1df42df8bc2 0x2f605e8c76877f 0x38f402280710115) (w 0x14bc3a989b90996 0xbaa045c3bb081a 0x2e72079c2ed01e6 0x1b141ea8c0112a2))) (q (q (w 0x160607780c7112e 0xe322e0c9831049 0x345c2c046c58e3e 0x1c360038ea68b03) (w 0x1502391c0f9149d 0x8e42a947458956 0x2a443cc82830d3e 0xc1c3a589b91482)) (q (w 0x16dc1dd8c030996 0x144c75b8c3e8473 0x19cc2dd43078a1e 0x1e944d5877d0f32) (w 0x154e20585b70eea 0x224c2a98b8b0505 0x227c11c8443060e 0x226445088871136))))) (q (q (q (q (w 0x154e2728897111a 0x3edc3a58a910505 0x3ea44c983bb0996 0x110c272854513c2) (w 0x24ac11c89308ce7 0xc1a11cc927115e 0x50a183c5550ce6 0xecc2b88d5b0202)) (q (w 0xe4c18381650a82 0x3ea411c8eb71a2a 0x2e8c22184e513c2 0x50a11cc50f060e) (w 0x2f2c183c1270256 0x154c35f85370c4e 0x406380ef0b02 0x19ce39184c68a6f))) (q (q (w 0x8e43f7853708ea 0x31c07785810aa6 0x402c3e745378002 0x28443878a7302b6) (w 0x1c8c60889e11242 0x232c5d184570ce6 0x154c11c87ef0a6e 0x3bc063800109ca)) (q (w 0xe4c36a42398b02 0x3c8c30f8d150b06 0x144c2548c5d187e 0xd0455a45378a1e) (w 0x1e944d5877d1c5a 0x164a1a0c40b0eea 0x154e47a88ed1efe 0x19ce2f781b51d1d)))) (q (q (q (w 0x17bc1cd81b90ae9 0x3f40c782e88373 0xefe63f83bf1306 0x399236ac5ef1c8d) (w 0xd04764484b8002 0x3fc14182310816 0x2284443889b1126 0x369a1a0c88d1132)) (q (w 0x21c43ed815b18ca 0x219e47388a711de 0x27cc141876f12e5 0x248c48d88ad123a) (w 0x24dc6d387e48edf 0x1e9475788b110fa 0x14b43ae87530e3a 0x4bc0ee81490ede))) (q (q (w 0x15140c9810105da 0x3f469f4101892a 0x139407f88670202 0x12c424a87690a6e) (w 0x3f62aa8ca307e2 0xe6c080c0c10925 0x15141a0813d01fa 0x3bc11c85371096)) (q (w 0x139406385810002 0x4be3a3892281fb 0xd0407e86271795 0x8e429b884b0a8a) (w 0x31c2c0800101de 0x3f6077830709ca 0x1df481a84b11881 0x102c2db8ab51eb6)))))) (q (q (q (q (q (w 0x224c07f83bb0462 0x226445088871136 0x26bc6d3413d911a 0x5843ed81491bbe) (w 0x23bc07c87230286 0x189e3668aac8683 0x229c473834110e1 0xd0629b84e510a6)) (q (w 0xd2c11082a703b5 0x287c3ae871d0dfa 0x3b9c2c28dab1bbe 0x260c0ee81ef1562) (w 0x524132894d0076 0x50c0b082eb05da 0xee07f80f90e46 0x14dc09e8341189e))) (q (q (w 0x76e608838309ca 0x76a132cf590a5d 0xec43341db860e 0x12c424a8c4f01fe) (w 0xec07c8cee8077 0xc1c1c1853709ca 0x232c28d813d03b6 0x14dc3f7884b01fa)) (q (w 0x31c00084e50472 0x3ca01dc58101de 0xefc1cd867301f2 0x151462940fd9216) (w 0x6d436a87a50446 0x3b247dc87990456 0xbc418d831f0a72 0x24342db85ef01fa)))) (q (q (q (w 0x18f207ec90f0816 0x3f442b8f5b0e46 0x16dc7d185371212 0x2244455890d121e) (w 0x139401d88e5122a 0x160407780c70002 0x31c5338fae8077 0x311a07ec0ef0076)) (q (w 0xd640e88daf17ba 0x4f60b18be51936 0x3b246d78fcb1b3d 0x2f9409e82f10652) (w 0x224c2058e6501fe 0x223444c88a11136 0x3f429b84e514ce 0x3bc06380010076))) (q (q (w 0x7cc0c7403b8b02 0xee5bf803a81df 0x3f60ad82ad1ebd 0x11ec3b48b1d1dbd) (w 0x2b6c058413d88de 0x27c47d641b59ebe 0xec44b824710d2 0xab479941db818e)) (q (w 0x36643ea875d05e2 0x125423a84b10a5a 0x224c3fa815509ca 0x226c7af90248473) (w 0x8e45008b97054e 0x21a427287f502aa 0x8e632088871126 0x30e4183cca319d1))))) (q (q (q (q (w 0x3ebc32082390a32 0x223444b803b0002 0x23120edc0c703b6 0x21211cc67d0aba) (w 0xfc40b68f2b1f3a 0x8e46518951188e 0x225c73280ff0f2e 0x296400086411f4a)) (q (w 0x76c1ea80c70076 0x76e6738496818f 0xec06382a907a9 0x30441d782f2818f) (w 0x132c3a7871d0572 0x25041dd82310473 0x196c489893b116e 0x91c61f844308ae))) (q (q (w 0x144427287931396 0x3fc29989e10a1a 0x401d80c71cca 0x110c22b82388637) (w 0x272c1238231187e 0x21f4435887f0776 0x3fc18d887510f6 0x31c00084e51cca)) (q (w 0x278401d850d0a22 0x5bc2a042398a66 0x345c063431b8862 0x34d405d8c8a863f) (w 0x125423a84c716a2 0xcdc38783bb0816 0x3e8c49089931f6e 0x8e441784e513c2)))) (q (q (q (w 0x39944244239863e 0x39940ed83868653 0x2eb462b85110ab2 0xec00085490ce2) (w 0x247211cc239066f 0x8821a0c80902aa 0x30fc4ae83b720da 0xbcc31186210e26)) (q (w 0x77473d898f1d9e 0x50c17682eb02c2 0xe4c19180f90e46 0x146468b8e6501fe) (w 0xc8c4fd8c390a2e 0x4063803b0472 0xebc66f81da875f 0x31c19189fb1872))) (q (q (w 0x76e01d82390002 0x31c0ed81491625 0x39f20edca110472 0x8e618c8e211816) (w 0x2bcc0a4870f1f45 0x8e43238649098e 0x2cac18c84e513c2 0x27ec4e5900d0002)) (q (w 0xec06381db0632 0x2bb457942398002 0xdec0b882b9075f 0x2b344208e651656) (w 0x20bc18c89fb06f6 0x76c06380010472 0x76c53383370076 0x96483941db818e)))))))) (q (q (q (q (q (q (w 0xae625489f08473 0x4f219bcbcd028d 0x9845bd413d88ea 0xcda130c55d1d72) (w 0x36b413086291b36 0x3664190831d0306 0x377c13243378c82 0x219c6d5894d1e22)) (q (w 0x1574130867d092a 0x502130c0ff0c82 0x18a46cd8add179a 0x1e5c18f833704c2) (w 0xc74178884b09ca 0xfa43208d990642 0x31c09e851d07e2 0x401d81db0572))) (q (q (w 0x98675c8fd8827b 0x2fb42378d990642 0x3c8c5008b1d057e 0x415c813d0962) (w 0xec0ed8641018e 0x177c2c48602827b 0x36642378bec84cb 0x1acc605835b02e2)) (q (w 0x328c5008b1d057a 0xc6478189fb07de 0x31c000813d14b2 0x4f601d81db0c82) (w 0x190419189fb060d 0xc8c4fd8c390a32 0x406381db027a 0x4c02b403b8076)))) (q (q (q (w 0x190446e8009001e 0xdbc1b680df0c52 0x2512000c0010076 0x220a01dc65b0cbe) (w 0x3adc64740578cae 0x159411440c79a2a 0x1cc11280fe81bf 0x76e2c48b70827b)) (q (w 0x76a15cc2bd16a9 0x6842c482c3182a 0xdbc80d41db94b2 0x19042e68387060f) (w 0xc7e34389df1736 0x9ea020c0410051 0xd5c1448da1062a 0xe2e277838a866f))) (q (q (w 0xefe8658a631141 0x37ac56982b91ab9 0x38d47b5860907d6 0x3a3452c857d181a) (w 0xb0c15e8dc087ab 0x1a7c1aa878a892f 0x15f44a386350d0a 0x2ab228bca59172e)) (q (w 0x251c44e89390602 0x399450c86990d2a 0x128c59e451b8bde 0x15f428b824d1b96) (w 0x146c50c8695127e 0x3c3407f85ef1cca 0x1dc01d890311b2 0x10e228bc1631016))))) (q (q (q (q (w 0xf54304898b1e32 0x388c6718305049a 0x29642a5869b1e0a 0x10e2182c57d0bc2) (w 0xf54304898b191a 0x178435f857d049a 0x18d453f880a87ab 0x94c77e8e3b17ca)) (q (w 0x76c497859d1c6a 0x227452c89470afa 0xec2f086bf0d2e 0x338c69183d48a67) (w 0x3c141268e350b42 0xf562f086bf03b6 0x52424a8f13123d 0xd643428af514f6))) (q (q (w 0x38ec15e82970c9e 0x94c4d587c71dfa 0x38d430187a104ba 0xc141ea859d0a66) (w 0x17842be89470d7e 0x23644978a5903b6 0x247a182c9030076 0xf560a481711582)) (q (w 0x15d41f08db90d7d 0x17b41cb80230802 0xe5e0018903072a 0x328c2a58d5b1b25) (w 0x236449783c10796 0xc1cb8533872a 0x3fda1cbc9030076 0xec49785378946)))) (q (q (q (w 0x8ac85245399206 0x50c11287e90292 0x24fc20084050176 0x124401d8fed172e) (w 0xe546c1805100a6 0x152c4d485770bda 0x236429c8861079e 0x21841e68903072e)) (q (w 0xe5c48188d90a72 0x14ce1e685328a73 0x2364497853710c1 0x160615c89e48a6f) (w 0x328c1c38d830daa 0x14dc1e783c50a96 0x14e445a8533071e 0xec46c892f072e))) (q (q (w 0x2adc48183950bda 0x2684481438f9206 0xe3c0b38f0c872f 0xe5c2f783c590c6) (w 0x102c2a0891e8a67 0x40344814537880a 0xf404880dc8a73 0x304405d815f028e)) (q (w 0x24601d89030962 0x13e44888a19128d 0x59c04840dd89da 0x1a142c18681180a) (w 0x24601d89030962 0x8ac51881eb0279 0x1d7438e834b068e 0x247c20680dd0a5e)))))) (q (w 0x202c0b3816b0f8e 0xa9c15f8efd02be 0xe3c478892f0122 0x52429c88b50a66) (w 0xec48184b1180a 0x91878a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,14362820694),(15,109962371203209),(16,7674741838960152158348),(21,3122240455364105195389349438561857214248787978),(22,136123914096138966376498872388426949271558),(23,869296994677686418),(27,7822338328240803946633),(29,16644980791),(32,495235863741076723981301710983),(35,454634856505781752285016908601761049657410),(36,133056477839526),(43,16643940406),(51,774704908217745549),(52,544755279439118145865691332752),(54,95664692748331),(60,264946977058585754074440089626),(68,52174511276858908223245567086349860904),(69,145656971797817566969107077688709546737681),(71,534854176828936409132123234440),(72,1089959630778286135),(81,703177750965524787600633831443),(82,132506252443793),(85,869294244422115472),(86,8781704123664273850414),(88,34155991763780352463994912),(94,118761685459079),(99,599231896087872335462278906013),(101,1139544312226955452),(107,67707852618610472377352336),(110,8929296051065410265117),(111,1071984817774911658),(119,7158178969948368552070),(120,9298086840439994327101),(121,619043470298793803329509327002),(126,279803768724178326555627741209),(127,1425454),(128,118211594469511),(129,8781672595169018765484),(150,66801121396443998319747208),(151,9298240005718076661856),(153,2031858),(186,106115020071065),(190,8412728728487013326993),(194,1324087979945549830),(196,702645114417717281),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,155186539079191546771280519075977541050402),(203,67132504457827065467285634022837059613),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(213,107214464712872),(216,1013430876330533009),(217,23757471843),(218,41376602649083664029120893912661483552),(220,124259243778183),(221,95668787273862),(224,1621361843598065703),(226,869290946692645017),(230,981902380739747986),(236,4827523004835021350212966113992764),(237,1121529364297031849),(243,163425616307353245215308726278),(244,136903694753961),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(262,4827649293459813953038448726253702),(263,68917073725761113021481105),(269,1121502421430042769),(284,8892357570357997478059),(288,1071959527396843665),(291,76472970819354333613318338),(303,37783101309053013278023709),(304,76473745663674068514472104),(306,9187564045975697359017),(307,136904768684149),(310,11585118260682304167978),(311,75264524673627466696597649),(313,20771479611373918284407259527203119136),(315,9003105606938620502163),(317,102266662445202),(318,133052988022930),(319,137453315637334),(321,109412398870107956041179215),(332,1099011914909573335),(336,11584821020907001929754),(340,139104933011691),(341,16309248175),(343,8458787380978076171463203540525082),(344,1116998270905163831),(345,137454323122290),(347,7708226831593123118503808989888592),(348,1121515068766822581),(355,136905573605529),(358,5111761502069282085085689812615227),(360,9150454358653925695640),(367,1135039612953428137),(370,1071959527396786331),(377,11807033183448947097632),(381,963849490866495535),(382,102266997989527),(383,309520072839559989372977274906),(386,73148904399219422363615287),(387,137455330025667),(391,2515266397298923014271456770277404),(392,76472970819351583693226144),(397,123709555286161),(399,76473745663681218024734920),(404,16777658414),(407,9335178535359059763357),(408,76473561164692741804105885),(411,58337460004466084392616056),(412,1139547611231699122),(413,1121530462734917785),(416,8855446047466539458593),(417,53340385092371818682350289003013963802),(422,2535600816705977672617048215519264),(440,2434178864865653355518960026845218),(441,5132063721132041249219137427275970),(453,4612095886679368613917),(454,1468220762355195910),(455,133054799429687),(459,133051645632567),(462,963883583378350214),(465,16980533423),(470,1094502817254269082),(471,614090802156015478950530842768),(478,134156727967954),(479,7018337715373481954060030478090332),(484,9224362949183079407755),(489,1053963823470985419),(490,7140007401801013324292708952137745),(491,1053955576194228362),(492,1053962173263995018),(493,2535581007247682056356713220931616),(494,63145348290970494991996903881989120026),(516,309517351981630540618521722909),(527,1121528814205788361),(528,8412670175645416308881),(531,1085495067438088337),(537,132504641462417),(542,1080987069898670224),(543,1008923428546789520),(548,15973785774),(557,1117027414004367540),(558,75566792936451978873495691),(559,1089990970819895442),(560,1089990970954113170),(561,71939498995794525734617282),(562,874044004309795995606527475792),(563,8634085138375918829601),(575,9298140877039728304144),(587,616566079062971041391935086764),(591,7140032177226189380179673486155808),(602,616566985757479887344309108893),(607,9187505488733100589209),(608,1117015867454570701),(610,5030631860934444735308793803636880),(617,9224444022773874532522),(619,13960339591),(620,16309248207),(642,8412710713539151020189),(644,623997346519066714172261376202),(651,63143238685187591675048499076672184337),(653,940907577949437790887724417053),(655,1135030266232520860),(656,12987016787981636993041),(660,133606435258566),(666,96718234826095206831693841),(667,73147981800763527722049615),(675,130307833077937),(677,16242262243),(678,4206303533759142887458),(681,896344759624742151614636867626),(700,14698152093),(701,1621361843598065704),(703,309519165923766788373600247825),(704,5050909319684707447420258285322379),(707,1058452027854938281),(709,1117024664621220008),(711,9187564039375808602208),(716,1080977169931173935),(717,111230030769521959713120310),(722,138004951490731),(724,619041959436878880846095171756),(725,8781713157805590405290),(727,1126029664986939562),(728,34156139369260888915304480),(729,75566645434563579969233035),(733,111225787599529900205940815),(736,5071204110501328927225617988010118),(739,940939013525403965817992208413),(741,8264843975289668640829),(744,8892357580805304238225),(746,1135039063399416012),(747,1135039063399415980),(748,1080994218401956012),(749,309517351981630540618521763869),(750,1135039063399170220),(767,1094498968963555482),(775,4612203982417885093917),(777,27808651491857247890653210),(787,309519165923766780676683456544),(795,309519165923766794971609792538),(797,14057139618937104457807),(798,8043645190835213647905),(799,9224493566767822201045),(808,1135041812513841332),(809,74962366951659658565591218),(810,1135043461982617780),(817,1837534626315943990),(819,11677589521),(820,5030631863654896539083273448939552),(821,8377254202826782809875593961103402),(823,36574175444396339576037408),(825,136902486646953),(854,136355885326525),(855,12987070831177165439005),(860,9335178535359059820653),(864,1139547609419489461),(865,72542633411202530060918817),(866,1751947538879537158),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(871,3023169),(872,1139547609419415733),(873,3547451),(874,136904365695145),(875,3350797),(876,3449113),(877,3547417),(878,702640713217089569),(879,3416349),(880,75264524628598618993475744),(881,3547421),(882,626472924476817990714052501698),(883,16779190447),(884,8458787380978076171463203540656154),(885,14499591248083033849922),(886,3187043),(887,120407261913235),(889,1982678),(890,8929021365024385925136),(891,19647258394225192691089440),(892,131955757547575),(893,11585037196439035723823),(894,3547439),(895,911199133549191299056666550380),(896,13355929156955920621615),(897,3383607),(898,3383611),(899,37781330205429361757511722),(901,129357461045743320324898842),(902,71939498856165342952390824),(904,80273610948675),(910,3547457),(911,3187015),(912,1013428677710078112),(913,118210050629785),(914,3318087),(915,14942313105852063088706),(916,15052993570294320398402),(917,14631485530),(919,80273610948709),(920,212947450041573385342862573574),(921,10537353361),(922,3383631),(924,3481935),(925,3514703),(927,282280555275775397087943393298),(928,11843291631065303212058),(929,1089951383434608754),(930,1013428127618302105),(932,3416411),(934,3514715),(936,1080944184179867760),(940,3023201),(941,702641815480746012),(943,1116972981198831736),(944,1053922586415644778),(945,8458383848191200402402401539301402),(948,1121529911972421813),(950,36271648728982117673140258),(952,3416427),(953,2974043),(956,15053056621789152174098),(957,129204361674891),(960,9335079443522806939842),(961,264948790484262719457119920175),(964,1094495670428688586),(966,616566981956874076480680198176),(967,132506252337354),(968,1058466873409683663),(970,11585118278274758623261),(971,16980533486),(973,3416445),(974,1026919683100868776),(975,1715904447336759322),(978,3383659),(981,11806208973589243494429),(982,9039931538342447481026),(992,810742502202146832),(999,684627416971264024),(1016,76473745596118427588305090),(1032,869298094524833937),(1033,76171219038350535755956427),(1035,80273610948662),(1037,837749804301860922),(1038,75567051303474945014251719),(1039,864771402066083904),(1041,1053937981860438171),(1042,75566497644411818020651146),(1043,927821796849270862),(1044,896306371543924372040243961903),(1045,963869287847886934),(1046,981864992377716826),(1047,1008927827197239452),(1048,1008886590141939808),(1049,9224425995178608017555),(1050,64080595611984007657504902),(1051,109411771653769707727052827),(1053,34156139261156903793066016),(1055,1310747),(1056,1013428676904624273),(1057,968380584526274698),(1059,1135006073687965820),(1062,76473745596118426715701408),(1064,9335178534809304006837),(1066,747787723374943879019815632943),(1068,4888650044064862661540323073261762),(1069,1121502422705086617),(1070,1130540411842740422),(1071,1089990971155439762),(1072,7969961827574884679814),(1074,16309403867),(1075,4868332964280764696585928882896943),(1095,75264044999739153810210976),(1125,1126033512673812693),(1126,1126033512673747122),(1147,75264044999732556740444320),(1149,76472970819354333076275345),(1153,16242098231),(1154,1139547611231649980),(1163,76473745618638075261067458),(1168,16644833376),(1189,1094495120471548102),(1190,1080969473349263407),(1191,12322934001327489499206),(1192,1026942225639678146),(1193,8781704141259211874442),(1194,1139544312226996437),(1195,871584749913088801011032358944),(1196,3724379631204814605355038273727990865663705094),(1198,3383599),(1199,1589803657770385434),(1200,619041959141658907628417859738),(1201,118211594076295),(1202,1126030764565946563),(1203,9150675063626324959439),(1204,9150666055327558607046),(1205,1026940026280878283),(1206,8781677119112027431110),(1207,1071970524526633158),(1208,1058448728514551943),(1209,11806425149669892284448),(1210,8855419025868775497821),(1211,8855301932278463569979),(1212,1310867),(1213,10738671751),(1214,1139540462862344379),(1215,2031703),(1216,2031830),(1217,8965991420966902775942),(1218,15100723345),(1219,11806479192865622130736),(1220,1008911879848984609),(1221,1130536013192077488),(1222,132502896615594),(1224,1139548161054187691),(1225,16644915306),(1226,15101075606),(1227,1139543212648366288),(1228,619038936716429399463579328666),(1229,9335178538109382574258),(1230,123709018415257),(1231,309519165923789306921090285597),(1232,14429716633),(1233,720660613042978870),(1234,963850593868234838),(1235,1013428123927216264),(1236,127558517186767),(1237,3514721),(1238,2892097),(1240,29319845686888028321480733),(1241,1085491219751575712),(1242,3121473),(1243,309521584070549411513952895005),(1244,3383643),(1245,279806791223253364956077490202),(1246,3416379),(1247,1134987379708313724),(1248,837755852756664378),(1249,76169447916704787734986908),(1250,68917073748282960456048834),(1251,76472970819346635487969433),(1252,118211460325578),(1253,9335079445721964413122),(1254,9298240007366338158752),(1255,9335178522163108225184),(1256,1139531116141191322),(1257,29319845722916825407553568),(1258,626473226154857061359633563802),(1260,8412728724089973891266),(1261,137453719216323),(1262,1121529914053034165),(1264,16644685902),(1265,14362869824),(1266,71939498851661743324987531),(1267,869290946961080477),(1268,1139516820342284448),(1269,16913186940),(1270,623994324130717185555184304282),(1271,1121530462063755417),(1274,12550668427),(1275,9298028306845622304814),(1276,14315123807345938333762),(1278,15101272217),(1279,102815075868819),(1280,1139547611231617208),(1281,539806541522666624701040877714),(1282,9224241334399545000109),(1283,137455262802098),(1284,9335178507319298637978),(1285,102814740168794),(1286,12550586507),(1287,14430003350),(1288,16644571200),(1289,1085473625686343855),(1290,1071962825931727018),(1291,133606502391978),(1292,16980492507),(1293,120410952958099),(1294,1589814654229102662),(1296,130856313815247),(1297,12765664863547799822362),(1298,9298028305192797995054),(1299,1139547611231748312),(1300,116010960453811),(1301,1085473624679514269),(1302,9224362949183415115915),(1303,1134992872366907451),(1305,1058466323519676623),(1306,75264044999737504878420162),(1307,137455262802130),(1308,1071959527463968907),(1310,1085498366644265136),(1311,72544330835982463664701584),(1312,3481969),(1313,1135030266030686301),(1314,113813011087535),(1315,1080987070167130256),(1316,94905289007684416478355482),(1317,11806208971939372072977),(1318,623994626362167563072124059817),(1319,118208037339289),(1320,118761685803158),(1321,37783211921949166198521888),(1322,87971467542675),(1323,9298010295746184970396),(1324,139104932995265),(1325,1135037413930442924),(1326,1126002723596443802),(1327,623997344747949569275357003930),(1328,14698373280),(1330,29922832695026112912244742),(1331,12953542813),(1332,14056981996249687916592),(1333,1071971074416238727),(1334,1008926723457204320),(1335,8781704123664878059658),(1336,1121515067424448672),(1337,1008889889078911009),(1338,9150422825756194070571),(1339,837705268711596057),(1340,1126020867820241083),(1341,8892357580805304344770),(1342,1121528811319795872),(1344,14429667475),(1345,309519165923766777377276010522),(1346,12953297046),(1347,14020088509751603503133),(1348,9224444022773874122891),(1349,129207314800838),(1350,1085496715766096047),(1351,990912328974688403),(1353,32644945066126123295170586),(1354,1139548160517701813),(1355,130854568714413),(1356,130853629149353),(1357,123708548259985),(1358,1139548159443050557),(1359,137453651910810),(1360,123708011397270),(1361,9298276025712023183453),(1362,9335178535359059861691),(1363,1657454966879428688),(1364,119310837670039),(1365,1080943079768596527),(1366,14020088508102268911676),(1367,130855844045001),(1368,864770298594459695),(1369,1094495120404332698),(1370,13577366650333239574576),(1371,14430101706),(1372,68917073748282960992985282),(1373,7084252354570109820987),(1374,118211594215559),(1375,8412710711340798935190),(1376,106390084321065885076029457),(1377,1071953480082743435),(1378,14698602643),(1379,8855301946026721869968),(1380,927847086018789423),(1381,9039931536143424225474),(1382,8412728726839155589314),(1383,16779190479),(1384,14698070155),(1385,9187505493132019597506),(1386,76171514204269013838266580),(1387,8412728729038447247554),(1388,4178562644964309975414727441342512),(1392,136903694622889),(1393,8265069192107898028065),(1394,2048207),(1395,1085491219147604166),(1396,623994324130717185556325417147),(1397,106115020226720),(1399,62871522186868501603516555),(1400,68917073721255861844885649),(1401,9150454358654194024600),(1402,8892357587952331268290),(1403,9298280542513307254996),(1404,14698152075),(1405,66498041301227763498385548),(1406,123709555318944),(1407,9150598488137598763160),(1408,15101075603),(1409,9224241334398806737050),(1410,8818412964777934823578),(1411,5030631863654896818342184473813024),(1412,123709823721632),(1413,76473450479740094625972418),(1414,616563056637867653262143127709),(1415,15100756113),(1416,8855450584058294812829),(1417,12550668445),(1418,1121528812796502221),(1419,68915929865478613935382674),(1420,123707608735891),(1421,1058466322915647686),(1422,136905573990569),(1423,1126020317460406426),(1424,1013430876196315281),(1425,130855911104678),(1426,1121520016703504534),(1427,75566497793053148128592076),(1428,11806479192865420607517),(1429,2048241),(1430,1126020315983863986),(1431,67707889381477186628796509),(1432,13356005721448725102666),(1433,1121528814340014256),(1434,9261387048867457597652),(1435,8412728726838417309849),(1436,623994626362167588914137374928),(1437,5111763979158876888362070366871723),(1439,16309403835),(1440,1139544862452711644),(1441,118211594543254),(1442,12765709902292852490266),(1443,29319845736440270149648410),(1444,619041959399944847107890200714),(1445,10268885137),(1446,14698127505),(1447,84672664223889),(1448,29319698112943136233275424),(1449,34156139369260889183739936),(1451,9335178535360200933549),(1452,139101174431901),(1453,8966176093292985958600),(1454,16309379247),(1455,16309379279),(1456,16779141327),(1457,4612122915974116999197),(1458,309517654397557380915957006361),(1459,76171219038350535755956428),(1460,1121529914053107925),(1461,616566981956874076480680189984),(1462,1261601),(1463,118761685926023),(1465,9187573047126564462797),(1466,869297544769175725),(1467,12953239697),(1468,1013416031648391321),(1469,1139547611231748280),(1470,2048235),(1471,1990891),(1472,111225344855148633803726895),(1473,1121520017039089872),(1474,1441249191900184632),(1475,1562802403186180128),(1476,16779190507),(1478,1121527164267331753),(1479,1026942225639629000),(1480,1121529913650372809),(1481,71939646574253464287297730),(1482,76473745672681269380055234),(1483,136905574195416),(1484,129206576603275),(1485,1139547611231781084),(1487,68917073730263064254103705),(1488,9664667664),(1490,123709555318977),(1491,72846451628433328431497410),(1492,16309428459),(1493,117657945956491),(1494,73450951463258936370118850),(1495,1228827),(1496,76473524289237686672859340),(1497,29319845722916825407553565),(1498,123709354016928),(1499,626471413319579506172942155970),(1500,118761685926095),(1501,76473782561672416254984396),(1502,136905372827856),(1503,11806208971389683367961),(1504,13624410251),(1505,42041906585665561145588307915515166914),(1506,15772377295),(1507,133605160050835),(1508,1071970524056518795),(1509,1126003273486450845),(1510,119861331779735),(1511,123617277192009961460531234),(1513,4612172457219889520669),(1514,2150183021712667094620374800023562),(1515,1121529914053034197),(1516,1121530463204868153),(1517,10738704523),(1518,106114483200145),(1519,5111761487557965824537955056091168),(1521,66498742218954119836795020),(1522,136902151151773),(1523,123708816728209),(1524,279807092790503867725377699857),(1525,75566276427611317466275994),(1527,14429716615),(1528,4612208486017445355549),(1529,5132068671381004119130669063749806),(1530,1441249191900184608),(1531,100957333602311148436799560),(1532,130853696299177),(1534,5132068670473793245585633315274926),(1535,981886983818403975),(1536,76171514199766513722564816),(1537,309519165923766794971811274812),(1538,136903694557337),(1541,76473782561672416254722225),(1542,1135044011536949417),(1543,9335178535359059812509),(1544,14497276039),(1545,9298253519816232632522),(1547,136904365957321),(1548,76473561115164140616687776),(1549,15101255833),(1550,14430109903),(1551,1445724207648178236),(1552,1085473625619144864),(1553,13577366650333239771216),(1554,134154915856568),(1555,114857140314784724117061689),(1556,1445717609772875824),(1557,34155991687204313848217632),(1559,97318457368710),(1561,544757697290793403921059741836),(1563,118761685926041),(1564,9335079443521531822237),(1565,11806353092076122865689),(1566,14020088509751939129436),(1569,8929206035155875692742),(1570,132506319511753),(1572,1085473625686147217),(1573,1121527164267323593),(1574,15772377263),(1575,1121529913046163637),(1578,133606502392010),(1580,1117024664621359281),(1584,37783211944482009621430304),(1585,16309428443),(1587,1121530462734844057),(1588,851282595832750218),(1589,1126029114224631947),(1591,76473192009122789901680778),(1592,1139516821147566234),(1593,29319808829428677921341469),(1594,1135043461982617789),(1595,118761685434503),(1596,75566792792317546860855442),(1597,9224462010780346433682),(1598,103916332540050),(1600,75566792940958327749902538),(1602,619040748739955635969806680235),(1603,1013430876867567776),(1604,72846193360509896198996128),(1606,1089990971021205705),(1607,1089990971088363721),(1609,1135039612953829577),(1610,1058460275534569670),(1611,1071984269831028904),(1612,9335178535360469369037),(1613,106115489988765),(1614,5111783787106199801156788100366530),(1615,125358755668118),(1616,136352327458880),(1617,9187505488733838868674),(1619,1925339),(1620,1121502421899804825),(1621,76171514204269013838307544),(1622,76171514204273961640632536),(1623,8892389116998885998797),(1624,34155991763778153507848224),(1625,1121523865061171353),(1626,11806479192865622130720),(1627,1819520227202367528),(1628,11806479192865622065184),(1631,75264192578193144828993710),(1632,1139539913106481325),(1633,1139547609687875765),(1634,9224462011331243311274),(1635,1135044011537080521),(1637,1228833),(1638,1139539913106366621),(1639,2072811),(1640,9335174030111171870889),(1641,623997648787370064482806751426),(1642,1121520016703463627),(1643,11621863147636018077725),(1644,5050854819189338533401534304747552),(1645,111230030706451772110012464),(1646,309514329630174497402702397472),(1647,16980467887),(1648,70424098393610353373347857),(1650,9187550532977188077742),(1651,133606435135689),(1653,116009685147786),(1654,106115422855313),(1655,14429667463),(1656,1445708812606111776),(1657,86322065752118),(1658,4612122915974116933661),(1659,136349642924089),(1660,13577312604387052748817),(1661,133606435012778),(1662,113261375782966),(1663,873792346357121158),(1664,309514329630138468605683433504),(1666,589330188904010248930930598026),(1667,14020088505352482938909),(1668,8781677118012179792007),(1669,309517654212968340240143351840),(1670,9224430485583491711115),(1671,309519165923712737481087778833),(1672,4464548965583463874585),(1674,8412728729037172129949),(1675,16309428411),(1676,1126020317460381883),(1677,1126002723327918234),(1678,98967590600758),(1679,29319808829438023770046493),(1680,8412584591307564245127),(1681,132502896590993),(1682,133606435135701),(1683,981904030141407378),(1684,1139540462862303419),(1685,616566986015765833424005963970),(1686,15100780698),(1687,15101026461),(1688,71939720325195463810138250),(1689,1589821252104241226),(1690,29319845736440270149992480),(1691,102814740168758),(1692,130853696225326),(1693,1982551),(1694,1094498968963571890),(1695,1094478076094660755),(1696,106115221594269),(1697,869298643206905910),(1698,702630267856855094),(1699,106115221553297),(1700,113253321924625),(1701,10268844167),(1702,869298644482064438),(1703,1126003273486385299),(1704,869296444452053046),(1705,76472970792327787375550618),(1706,76472970792326687394119834),(1707,8892402614052329169094),(1708,134706416214162),(1709,7969961822627082592394),(1711,619038936495050464976245538954),(1712,19647258443765338347929626),(1713,9298023808193931870364),(1714,9261233907786281304210),(1715,8265109701964690702432),(1717,9224466535823135162514),(1718,8634058125027579388042),(1719,118211460325551),(1720,8781704123664878059675),(1721,1130531062839468198),(1722,1094498968963571893),(1723,8966135553749580988562),(1724,9224462010780681977995),(1725,132502963740842),(1726,8781523973630522900614),(1727,13893132463),(1728,37782879758955350617096239),(1729,1071980969417097350),(1730,87971467542667),(1732,14429716627),(1733,11806208973588706598929),(1734,73148092629886893682802834),(1735,118210050654355),(1736,118207634554904),(1737,124259244040358),(1738,73450656243293413999018188),(1739,1017931727178678406),(1740,626473226745148367570164220060),(1742,309519165923789295375412863002),(1745,16980467919),(1746,15369691343),(1747,96718234826095207838384153),(1748,1071984269093101734),(1749,1008885487811289135),(1750,9187577545776375799960),(1751,837768498281513018),(1752,120409141239978),(1754,139102919409821),(1755,1121528814340161702),(1757,12013715603),(1758,120409074057386),(1759,11812593834),(1760,71939498793112749145948328),(1761,6936818043812565958802),(1762,1126003273486409867),(1763,309519165923762277076787503121),(1764,129205167063215),(1765,76171219038350535755694252),(1766,12550611091),(1767,864793943195304000),(1768,8781668110263102259334),(1769,1094505567106941094),(1770,1094505567107219622),(1771,1126002723596443818),(1772,995415378779332754),(1773,990912328102273178),(1774,130854300278953),(1775,1080977169931051089),(1776,1135026963334570077),(1777,1008891537675518010),(1778,15100747926),(1779,113811266068650),(1780,9150566928848098377817),(1781,596759038582136557562832109744),(1782,12322906976431257542726),(1783,118208238690451),(1784,8301958174457740894356),(1785,75566497788544600430035082),(1786,14429937811),(1787,986406528444915883),(1788,9187505475537685807239),(1789,129208187142310),(1790,79170139242543),(1791,113259361779759),(1792,981897978128842799),(1793,120410953179271),(1795,1116971880478793775),(1796,76170628652458287555674268),(1797,1139547611231781052),(1798,6936818043812565958807),(1799,13893189830),(1800,869297544769216672),(1801,76473561182725831608721580),(1802,7195099482442733838508),(1803,71939757263726204841115802),(1804,75566645434563579969233071),(1806,9298172442926029996188),(1807,1121502421899878560),(1808,76473782561672416254722220),(1809,1121529362753708233),(1810,8412728724089973784721),(1811,103915661418669),(1812,626473226450018471840713294012),(1813,136905372827729),(1814,12987016787981905813536),(1815,65289410570967669760229521),(1816,1139516821147680944),(1817,1053944571010342955),(1818,136905372827824),(1819,72846193360509896266252482),(1820,9335174027362191507637),(1821,9187577554575019221164),(1822,12765628834750780792858),(1825,1117024664621359272),(1826,131957033476281),(1829,8966144560948835467414),(1830,1117024664621293736),(1832,1080981022584717456),(1833,41875732786451682386022610691887317136),(1834,986394982230483078),(1835,8302021236950171861131),(1836,129204428857483),(1837,130857521504425),(1838,71939019240816676114088070),(1839,76171514199768713148047527),(1841,136904834940982),(1842,2048175),(1843,1085473625149415478),(1844,1080977166776803382),(1845,869293696008462390),(1846,564568668109031520007813087392),(1847,68917073721255315042222240),(1848,4624946526731039330177480918401192),(1849,12987016787981637378080),(1850,84122774093878),(1851,1008925627905581208),(1852,1925307),(1855,76171551124784806201032882),(1856,37783211921949165929889821),(1857,11208491143),(1858,136905372442797),(1859,9298086833846011830353),(1860,37782916841612276182507549),(1861,15033172055),(1862,132507124932784),(1864,309519165923789311319203905565),(1865,13356005721448725102634),(1866,7084252339176946802713),(1867,9224439510927440191642),(1868,68917073730262514229903520),(1869,8781519470582597787808),(1870,14698422429),(1871,1121523863249158325),(1872,8265069165717538734161),(1873,106115490054177),(1874,623997346519066714172260974762),(1876,8781677105915740168367),(1878,309519165923789311318398599185),(1879,13355924648408021327914),(1880,76171219038350535755956365),(1881,9298023757610624966720),(1882,589328374592853540312551121064),(1883,68917073748281861346967709),(1884,124806650757288),(1885,1026919682631073959),(1886,8412526040113757872262),(1887,9150566931049000927325),(1888,9664389136),(1889,1116961434917298230),(1890,869293696008462448),(1891,309519165923789313519502458912),(1892,37783101309053563100954672),(1893,41376602678799061265625369024492331040),(1894,309519165923789313519569469472),(1895,1139544861982556347),(1897,136903225057464),(1898,1013428676367556761),(1899,75264044999732556069077149),(1900,136905573728425),(1901,1013416031379914905),(1902,1094495120404078731),(1904,54408008319310178454085665),(1905,9003105611335123452051),(1906,1053941280395296874),(1907,1026919682631098536),(1908,927840490828922958),(1909,7600716163088030679087),(1910,8006841779632104186002),(1911,136905574195384),(1912,1139516821147631786),(1915,8265123242997524987979),(1916,837748700830187567),(1917,80273610948723),(1918,1089996466230231208),(1919,1008905284121591904),(1920,16107044951),(1922,1121528813534429352),(1923,1121528813534380079),(1924,684626314707345437),(1925,16175194158),(1926,1089984369185931311),(1927,1982585),(1928,702645114417979425),(1929,871575681714698272472981307409),(1930,76171514199768713148514473),(1931,1094495120404390089),(1932,106115489988753),(1933,8264974609920868843616),(1934,1008919575893114927),(1935,11806425149670160719904),(1936,10201260056),(1937,16711983320),(1938,113807104753718),(1939,869298093920878737),(1940,1135044561695826115),(1942,6936696433977169379421),(1943,15101075610),(1944,87971266240647),(1946,7895927125809529143382),(1947,117660697698485),(1948,75264635291046463315312792),(1949,7896048723000072126550),(1950,12550643857),(1951,139103590383803),(1952,5132068672589708609348208655040669),(1953,75566497793053148128592011),(1954,16779141295),(1955,1013428677307007121),(1956,68917073725751215135105169),(1958,1121529912375124149),(1959,71939720181062680058085511),(1960,14020088509750865256508),(1961,87971467567251),(1962,8781695138455990157479),(1963,1445717610041507888),(1965,279807093454708262015361998880),(1966,9298239962829606625341),(1967,279803768724178326555694850080),(1968,927827288299634705),(1969,927827294809350172),(1970,8043708243427744768027),(1971,16644276252),(1972,136905372663992),(1973,15973810371),(1974,13825138766),(1975,792357796324418850233786949664),(1977,1139547609419653304),(1978,98967590600791),(1979,9150639005139001606187),(1980,37783396411922195417628704),(1981,8154420235271450837128),(1982,9224466514930870689946),(1984,1134986279256711215),(1985,1135020365459718191),(1987,810742502202245148),(1989,1080962878159519856),(1991,9298212975316300472413),(1992,1121529913448792245),(1993,8043645193034236928064),(1994,1139547611097333965),(1995,8892402627795620307104),(1997,1026919682966642856),(1998,58337533795946528882434106),(1999,8892353066758370107560),(2001,16644784218),(2002,76473782561672416254763189),(2003,8855491099955487432747),(2004,16913465468),(2005,8855364976073895190575),(2006,136351924568119),(2007,16644522042),(2009,869297544030847121),(2010,8855301930079440609313),(2011,16644964464),(2012,981883686357368922),(2014,871584748658467005220858331168),(2015,106115489964177),(2016,76472970675220451356410024),(2017,7895891089862395871265),(2018,940910601039015841510602686524),(2019,139101174341777),(2020,9298086840441269624910),(2021,1121502421430018193),(2022,10537345171),(2023,9298240005716868702286),(2024,7600761203479598972961),(2025,8855139800492855271457),(2033,9150593986187239162008),(2035,136349106462736),(2036,8929151952371149709393),(2037,9298212957725321977899),(2039,118761685901462),(2040,16980533489),(2041,5132063721434420260055488195133590),(2042,869298094524932263),(2043,1026940026482229455),(2044,9298244511517399064745),(2045,136349643333656),(2046,8855401009271242760281),(2048,12953297035),(2049,1094495120403906699),(2050,53198934889711963091337350),(2051,1117005965338992657),(2052,1117005966950203439),(2053,10537279627),(2054,14429986969),(2055,114363102445743),(2057,1053955572166901807),(2058,1080977167783157777),(2059,1053939631262097546),(2062,8264848490437457002592),(2063,1020120928945470868044624134224),(2064,8043618171438351753274),(2065,1957934),(2066,2048046),(2067,15973605571),(2069,279806791223248854756226211866),(2070,279806791223248854758038175773),(2074,7084387477404552478753),(2075,102814606057617),(2078,100949475383920686996774982),(2079,932341339932147846),(2080,842258351731556380),(2081,9335178534808968667314),(2082,66497856869826268782346380),(2083,15975389310328519385120),(2084,1116995522328051832),(2085,5132029044302060292531397067882630),(2086,1126033512673271955),(2088,47153494035810483368894497),(2090,864776900026572833),(2092,136904567431383),(2093,13577312604388730609711),(2094,14497276099),(2096,623997044361407779714067169424),(2097,132507124932816),(2100,75565981279710536562999435),(2101,1094493471136981199),(2103,8302012232500166361208),(2106,309519165923708233881460408337),(2108,14429659281),(2109,702640711069343769),(2110,117658080182411),(2112,114852565058373786924490781),(2114,136904567160984),(2116,7707939643711617809718839538794561),(2117,76171514199768713148514478),(2118,1445714861195280458),(2119,123709823844505),(2121,75264524619586471466631320),(2122,76473745663669672883789976),(2124,123709823844545),(2125,1080966725309087856),(2126,68917073725754515951714461),(2127,1013427576855789702),(2131,279805883901577738493769228305),(2134,15100747911),(2135,137455262523578),(2137,123707608670347),(2140,136353267449903),(2141,1135043456008691771),(2142,623968930305139101836910133274),(2143,6862891440529069260833),(2144,1116998270905221177),(2148,5111761502066994175337067939487770),(2149,856730678146176996341057290266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5c7b482930ca1 0xf1627f8c8c827b 0x24bc29e85411396 0x1a34732453391b2) (w 0x1a242a58f048a73 0x3a1471a86b70486 0x192c77e83870ba6 0x23644978b970c9a)) (q (w 0x2441cb45a18076 0x15dc61483448123 0x8c4340867d054e 0x24bc28080c6868b) (w 0x127439440c791b2 0x6f465b43978936 0xb22327c2c90e4e 0x15dc59a46518526))) (q (q (w 0x137427085bb0896 0x2fdc1c683b9008e 0x202c488872d01f6 0x13e427a84eb0dd6) (w 0x125424d849d09ca 0x1d743c385311c5a 0x198401d88d7125a 0x102c48180910fd2)) (q (w 0x1f1a1c6c38f11e2 0x202c11e80f90e66 0x32d4594834b113a 0x16ee04887e9055a) (w 0x51406080bf0e85 0x1de2338c16317b6 0x1a8c08c86cb08d6 0x13341808795011a)))) (q (q (q (w 0x4340858911113a 0x2fc07187430086 0x235c0a281430182 0x10e4818661107a) (w 0xa7436583970055 0x341c3ca80a30b7e 0x1e5415184f90602 0xc2c0738a648057)) (q (w 0xeec2c882370476 0x16dc55a8aad1c7a 0xac44e86971272 0x145c07f89111cca) (w 0x5b43e38f0d00de 0x1e94520879b0086 0x1d4c3ab87551372 0x19c440584f90a5e))) (q (q (w 0x1b8c36985bb116a 0x24b41c6871d0db6 0x2443f4883d11ae 0xe3c478840b1206) (w 0x202c5a689108057 0x3bf2037c4f909d6 0x30340b68aeb041a 0x1c742dd88b50dea)) (q (w 0x17bc037852f0eba 0x1c403a87c701fe 0x24bc34e802b002e 0x23c420580910076) (w 0x36240c64017871e 0x202c2ba81612016 0x24446f6902d0712 0x152c49c868b0372))))) (q (q (q (q (w 0x14e466f8e65113a 0xae20588d90bde 0x2444405902d1139 0x1d0c086900b0216) (w 0x5140a180c1017e 0x38e43278684811b 0x14c42da8495093a 0x29044d585771702)) (q (w 0x30ac27284f309ee 0x8c407e87190e36 0x202c45a82ad1b4e 0x235c496816102da) (w 0x102c04887e90cb6 0x83601d838f11e2 0x236667808d1271 0x240c0158863041a))) (q (q (w 0x22d2015c38f11e2 0x19c42bb82a3a14e 0x40b41c4880b0ada 0x24e434589111bda) (w 0x337c732889d0a96 0x3c3407f85ef0a72 0x5c4a3802b0f8e 0x1fa41c788f10816)) (q (w 0x310a00bc9030122 0x272c1c4853b1ca2 0x24e44888e231bda 0x23644978cdf0d16) (w 0x1502015c4a911e2 0xa8c0b88ba520c2 0x39940158e530aee 0x1dc207807301fe)))) (q (q (q (w 0x1fa41c788f1125e 0x247c25485f30122 0xae481803b002e 0x13c45a89cd0b59) (w 0x22741808143068a 0x24e43bd8ae910c6 0x157c1fd8ded0772 0x1d0c1c485630aca)) (q (w 0x2fc40589110916 0x11ec68a8ad708de 0x251c7128af11956 0x14dc2a08afd0a7a) (w 0x1f1c0b7831b0a66 0x247c2548c110056 0xec46c892f002e 0x17cc481838f11e2))) (q (q (w 0x10c03a8862802f 0x244480284ef0dea 0x2fc3a1810d0096 0x202c0a281430182) (w 0x22d4606867102da 0x23c401d89470b76 0x1c744818091071e 0x1d2439e86d30dc6)) (q (w 0x1f1c00b87370f36 0x247c25485328057 0x408c06e408d811a 0x247c4058e2d041a) (w 0xac046816f02c2 0xe3c47889030076 0x1f1c00b87350ea6 0x23625490988057)))))) (q (q (q (q (q (w 0x40b471e891f09ca 0x24e444e891101da 0x17bc66785391432 0xf54277804281bb) (w 0x1d4c3cd86d30dc6 0x3744a380710e6a 0x14d445a86711016 0x1c74015807301fe)) (q (w 0x1d2404887e90e7a 0xe3c47880170e6e 0x247a021c03b1206 0x146c27284f9011a) (w 0x3744a380431222 0x14d445a86711016 0x1e6c015807301fe 0x1cf439b871d0e92))) (q (q (w 0xe3c478803b002e 0x5e48180910fd2 0x1fa015c4a90a79 0x3bf43a1805d04a2) (w 0x2bc401f82b9017e 0x29c464783870876 0x12a45d285411822 0x2441c788d9125e)) (q (w 0x2b5a021c03b1206 0x1504299853d198e 0x12a4063853c811b 0x56c0a6891f1016) (w 0x23402140c78292 0x17cc46c892f0952 0x5c06388b50292 0xec48180910fd2)))) (q (q (q (w 0x3f2c5ee8efc8087 0x53c3e3880b17ca 0x22d4021891f02b2 0xec4978017018e) (w 0x5e48180910fd2 0x372c21c8e851f7d 0x311412686091316 0x15f42f0854b1e0a)) (q (w 0x13ac182404394b2 0x251c02186951222 0xe3c4818a5903b6 0x149c01d8017127e) (w 0x93c1208dca8087 0x24e4782808b0f8e 0xc2444e86970a96 0x235c275878d16d6))) (q (q (w 0x17841c788f1107a 0xec00b893f0afa 0x1fa402188b502b6 0x1372046c9470122) (w 0x14c41dc8495027a 0x26ac0378fe907f6 0x1394389871b0e6a 0x2dac65a83891caa)) (q (w 0x3c1442e81b90ade 0x329c34c854b113a 0x23644a3808d1222 0xab42be838f11e2) (w 0x1afc02188b502b6 0xec00b893f0bc2 0x1be04887e91206 0x328c5a885cd1c55))))) (q (q (q (q (w 0x1a9c2d0408d892a 0xeec1c4808d172e 0x24e44888c4510ba 0x1bc667868b0a96) (w 0xe3c47888d9125e 0x1afc02188b502b6 0xec00b893f0bc2 0x1be04887e91206)) (q (w 0x2e341dd83890119 0x152c49c891110ba 0x23644978ccf0d16 0x22d40ad838f11e2) (w 0x24fc2f086bf0086 0x1fa4481803b002e 0x35ca046c06f0122 0x15f42f086971cbe))) (q (q (w 0x329c2a58f14818f 0x22745b584eb1222 0x1bc0468947018e 0x1afc02188b502b6) (w 0xec04887e911b2 0x10e00b893f0bc2 0x192c16481d11bd5 0x38d2037c29314b2)) (q (w 0x424c0e8854b0b3a 0x32240b886bf0592 0xa4c0378cad15aa 0x247c2548b971ed2) (w 0x24fc2f0857d0086 0xec4818091002e 0x3e5200bc8d9125e 0x15dc615403b8852)))) (q (q (q (w 0x10e340867d054e 0x1be20384e90a5d 0x2e5a046c5e11665 0x85404640918c96) (w 0x33c452540c7977a 0x76e0b0814081bb 0x2202106c1c70ed9 0x5245ed4017802e)) (q (w 0x49609280808483 0xa8e08586971a19 0x16ba182c4bb1081 0x3dc098434587d6) (w 0x17242d7438d80b6 0xf567128084872f 0x1ae2235cd911695 0x29041a48b8105e2))) (q (q (w 0x14c43ae87570e3a 0x3c7a25dc40b0462 0xf0c1cb44dd8612 0xeac58d43978d12) (w 0x43c6ed43b18762 0x13de27584ca89e7 0x1102172c2e5028d 0x2fc40f451780fa)) (q (w 0xa3c35a451b8182 0x14d61dd893a8a67 0x14de2be8d2b172d 0x2e9a2b1c6970b65) (w 0x375c662441f883e 0x168634386288b3b 0x16b62be85e11ed5 0xfd22d9ccf72181))))))) (q (q (q (q (q (q (w 0x14fa026c04d00a6 0x14f22ddc16f1c4a 0xc422dfc51502f2 0x14f2188c16f0636) (w 0x2302304c51502ca 0x192c33e464fa0ba 0x2ef42ad8af48ce3 0x1a9e10f80fe8d47)) (q (w 0x17845c68cd10a95 0x1a8a2c4c589144e 0x23b2351cb970122 0x1a24446854b10aa) (w 0x14bc27286b70d1a 0x1c4c38d895d1356 0x8ac12188531496 0x10143dc88e715c6))) (q (q (w 0x9bc74286a31c6a 0x229c77485cf018e 0x15f42f08f6b0122 0x2e5c320864d0b12) (w 0x20d2351cf69054e 0x3400385cd182e 0x31c5de8eb90022 0x156c32686a314f6)) (q (w 0x15f42f08f6b0b12 0x38a2008cb970122 0x17e22e1c5c312ca 0x62c2cb46a3847a) (w 0x2de43ee46b3830e 0x54c0a588a911f2 0x34bc3ff46b982a2 0x402c81b89a48d97)))) (q (q (q (w 0x42cc4d246cd9a96 0x1b6e47c8b191a96 0x1bd61898f3706b1 0x23e2387c149003a) (w 0xc5c3ff814f1e5e 0xd7416087dd06b6 0x3ecc387882b04ae 0x1fa399c149003a)) (q (w 0x2bfc399810b00d6 0x1ffc3ee814f11f2 0xd7418b82c103ae 0x20ac12b8e1f06b6) (w 0x52400e8fb30e1e 0x55436d87dc80d7 0x1ac454801d029a 0x1ffc697801c8db7))) (q (q (w 0x1f72399c6db0e1f 0x1ccc47c815b0d9a 0x7445486db0ffe 0x3f3479a406b80d6) (w 0x1eec0a987ff0292 0x1b3603588f91f86 0x1b3236dc3171b85 0x52447c8fc312f6)) (q (w 0x5244bd46cd80d6 0x1f740a5870e8e67 0x1b3403587bb0e66 0x3e470681408e1f) (w 0x1f747cd814b0ffe 0x1eec47e82c5057a 0xd640e8801d00d6 0x370a399c14906b6))))) (q (q (q (q (w 0x5244ff89a50216 0x2bcc7cd801d0e1e 0xd6c1ac81d111fa 0x30a399c7330292) (w 0x1ffc79d81410156 0xd6439982bb0d72 0x1c3c03587bb0292 0x27d44d242bb803a)) (q (w 0x52c3ee89ff0d73 0x7415d83170ffe 0x1c3c03587bb0292 0x22a40a886ca8577) (w 0x1eec36682bb003a 0x13ac296406b80d6 0x23fc330887c8577 0x1b361478e9e8d97))) (q (q (w 0x882387c55f0cf9 0x1c7437e834b053e 0x241c1908e0a853f 0xd2a399c5b50b6e) (w 0x15dc15387331eae 0x2c7433e86811056 0x41f40fe474780d6 0x1eec3998cf88edf)) (q (w 0x5ac48086cb0ede 0x50c68b8b7f02de 0xbb44c08ae511c6 0x7443989030d26) (w 0x16d45cd89068e67 0x38b45c08ab509ca 0x17b436588e30816 0x345c35f8b7f1202)))) (q (q (q (w 0x240c349898100d6 0x1dbe47c801d10e6 0xa7c3ae87870e66 0x1a4c03582ed03ba) (w 0x87400e88731206 0x1c64520876e8e67 0xbc41a4871b1356 0x1394844476f80d6)) (q (w 0x5bc76b853f109a 0x2304202840f0f76 0x289a3bcc90111fa 0x15dc4838b9b0fe2) (w 0x17e42fd8ab50b6a 0x2dfc48086cb0ef2 0x1dbc57288e31a2e 0x1c5438c879b1482))) (q (q (w 0x1ac46082f10692 0x240c349898111fa 0x1d1a3b7c01d10e6 0x14447108ad3034a) (w 0x23f446089050c82 0x189a3a3c9010d26 0x27ac3bcc30909de 0x2dfc48086cb0e8e)) (q (w 0x240c4c0806b1a2e 0x1cac07c87ff10e6 0x743b78733021e 0x1b2c4dd88e28e8f) (w 0x1afc5bf89010bda 0x240c349806b1a2e 0x23e4276801d10e6 0x43c3ff872b0e8e)))))) (q (q (q (q (q (w 0x1dbc39980e301f2 0x240c3499025003a 0x2852399c01d10e6 0xaf47c8474783d6) (w 0x1dee3498e648edf 0x29a21edc4f907b5 0xbc43dd86a1081e 0x5c470f835904ae)) (q (w 0x18d42db83db11f2 0x2dec33f849513d6 0x240403582c303d2 0x238c53387ff1a2e) (w 0x22a44c086bf0bda 0x21cc48186930e66 0x33b417d42c3803a 0x238c161882b05f7))) (q (q (w 0x1dec07f86bf0bda 0x240c34989810ede 0x1ccc454801d10e6 0xc4c18a882a8587) (w 0xbac08e8eec87b7 0xa6c1ac883308da 0x1da432282751e9a 0x3fa08ec693057a)) (q (w 0x1dec08e882b05f6 0x238a08ec58d07b6 0xb0c2c2811d15ca 0x21cc48186931302) (w 0x9fc39988a9003a 0x7443989030d26 0x1eec0b68e1e823b 0x240411882331152)))) (q (q (q (w 0x240c34980ff1656 0x474115801d10e6 0x40c36a427f9302 0x6840cf827f0bde) (w 0x40e08e822b1302 0x9fe33e86510d09 0x74439877b1205 0x22a467687ba8537)) (q (w 0x47400e82310466 0x2402161c29b01fe 0x20ac16182fb9656 0x7443989030d26) (w 0x1a4c17d42c38206 0x194615e835685f7 0xbec11888a907b6 0x40c14d80ff0586))) (q (q (w 0x2604481811d0456 0x3722081c873003a 0x352c35c411d842a 0x271a14dcdcd02ce) (w 0x43c4ea42c382d6 0x13ac71642fb8d1a 0x5f454d89ca87b7 0x854705859c8d73)) (q (w 0x133a399c68d0412 0x1934710476989da 0x17945fc464d834a 0x1e4e1268d7a8f17) (w 0x1e86175882305d1 0x11bc26a809d0399 0x179459d8d7a89ab 0x166e2cd886a8fd3))))) (q (q (q (q (w 0xd6c1ac81d11f35 0x1da607687688fdf 0x2b5a3f8ccf30281 0xeac5c7442f885e) (w 0x1b1a3ffc3ff0802 0x2aba186c30b061a 0xc847c546c78bda 0x17ac2d5480b863a)) (q (w 0x208e1088f8a8b57 0x20ae49e84ef100d 0x36fa41ac5ed07fd 0x26a455b860100a6) (w 0x7e463c483d9ade 0x8c411042a38546 0x214e58580109097 0x2e0220fc5c5083d))) (q (q (w 0x17bc50c48558d9e 0x4444198df290af 0x215478f48338016 0x5ce0b98e2e90ab) (w 0x2c2221bcb11086d 0x29743f7485d82ca 0xc8c176816316b2 0xc8c5e5486381f2)) (q (w 0x49608f812490e7 0x3d42440c5eb1c31 0x2ad244ec349136a 0x5e444748a98462) (w 0xd12447cd1517ce 0x17846db434587c2 0x22d67fe891c915f 0x22e2462c3090c4d)))) (q (q (q (w 0x3dca46bc9430462 0x8c444e48d98966 0x23d447388a711ca 0x172c456489d91de) (w 0x377c750891c8b97 0xc02e900491c7 0x16ae0fa85aa80bb 0x200a478c2f11d45)) (q (w 0x246c49188e70bb6 0x176e52188931212 0x193c107cf23041d 0x8c42db88b091f3) (w 0x235e2fd85f511ae 0x2f5c77784b70591 0x6942f0826f0c86 0x276476b426f833e))) (q (q (w 0x83225bc86f10e2 0xee459843a5874a 0x92c1ae48ff8f4a 0x2352483c1811207) (w 0x2bd426149118b5a 0x3da40468477147a 0x11de2f08e8d1dde 0x1fa675a8e5b0fd1)) (q (w 0x244e47a8fc91d99 0x100a48fcad30d09 0x1904605492d92de 0x94475e49398d0e) (w 0x24b41c3493f84ae 0x251e1298ee8928b 0x35523c5c2490f15 0x24da4a4c37d0896)))))))) (q (q (q (q (q (q (q (w 0x197c1c7495b8e02 0x25961c08cae871f 0x41024b7c4a120dd 0x1a34552498b8216) (w 0x269634c8a78931f 0x422d0c6410b41 0x1074363401194b2 0x26be2f38dd48d8f)) (q (w 0x2202439c68d10e5 0x1a6459648818d2e 0x26ee1c08bb0936b 0x410a4e3c5e11ff1) (w 0x178c6ab49cd8d0e 0xf2634c83c893ab 0xe324c6c1ed1319 0x1a34431438d82c2))) (q (q (w 0x275e82e8d5a90c7 0x41a24efca2d1e85 0x1a4c07949f1945a 0x1026277840881e7) (w 0x19c229bc5ad0a6d 0x41e414d46718966 0x47608e85aa8537 0x252202ec19f00b9)) (q (w 0x418c59c45ab870a 0x27ce7b58b929293 0x334a4fdcf231955 0x6ac38649ff89fe) (w 0x28560c38bd48e1b 0x214a419c6991065 0x844399485394b2 0x9be2d6826e8e67)))) (q (q (q (w 0x3d222e0c6930b81 0xdf421b4a1982c2 0xa8e00582a2886f 0x20d225bc87b096d) (w 0x1a6468c4835884a 0x117634c845c943f 0x170a516c5e12115 0xe0421b45c38d12)) (q (w 0xa8e34b82a2886f 0x296a0ecc4eb03b1 0x9be71a808d04de 0x8ac518cde701fd) (w 0xc8418e8eb89477 0xe6c0c94a3d8d6a 0x400c72584930212 0xe6c4b44a5b88a6))) (q (q (w 0x17c435f4a5d9822 0xc7fb89d694c7 0x29966cb8d93072a 0x14f2534c61f0915) (w 0x3b44014a7982f6 0x24bc0008b4094ff 0x2142497c55b0ab2 0x8fc74d4851864e)) (q (w 0xc6479f8fc09523 0x132c0718f2c954b 0x5c47504aaf89a2 0x8fc70a4ad587ee) (w 0x2b76205899e95b7 0x2b7e039816d0f95 0x224a571c2fd0c59 0x190c40e4ae9a06a))))) (q (q (q (q (w 0x16436b8728903b 0x46c0f081e5014e 0xb7a02cc2db0232 0x1f4a053c1bb0392) (w 0x34043de41198cb6 0x46e3d887b30f96 0x18ca0f0cb570d61 0x1e7216fc45704f2)) (q (w 0xce44828b9b0432 0x1adc55383568daf 0xa60eb802886af 0x86648282191735) (w 0x27844c983bb0b21 0xa7c3bb47299f46 0x2bb627588f4954f 0x14bc3a987a50e51))) (q (q (w 0x1fd418488a08e53 0x19241974aff945e 0x2bb657688e4865f 0x298a585ceb31155) (w 0x102c7e74a638d26 0x342a588c5fb0bee 0x3a647a34b1985f2 0x2c6e70e8425106a)) (q (w 0x2cb60868109103d 0x14ea4afc95f0a5d 0x14dc69586c70f5a 0x14de2be842312ca) (w 0x32042d785c91945 0x136c270846d009e 0x31a42d744db87a2 0x136c1e385c90d6e)))) (q (q (q (w 0xe404744db8a0e 0x23e25f8cb28073 0x1eb623a895110b1 0x1b0e29686c30a55) (w 0x200c45681510f7d 0x102c4534859a0aa 0x171413249659166 0x27404d899a84cb)) (q (w 0x2cce823875c8137 0x223a070c47d01c1 0x1a9259aced70862 0x10d421b46a58f3e) (w 0x2c2456544379c4a 0x10da3cfc5150b7e 0x2f9c7378acd084a 0x2ce633a862e886f))) (q (q (w 0x1af430186a91291 0x2526000869a8d53 0xe545dc846f08c5 0x1eb465644638bda) (w 0x2de259dc57d0bc2 0xe44e54b3d864e 0x6840d182c1166e 0xe6288850d0a2a)) (q (w 0x16843a1865d0c9d 0x241b6800f0026 0xcca3a1c9cb06de 0x1a3413481ab111e) (w 0x1aec358834f051e 0xd3e0ea85570cee 0x39c413485ef1d51 0x7542ab81ab1c4a)))))) (q (q (q (q (q (w 0xd3c36888d90a76 0x160c2be85570e86 0x166c3678d8a8357 0x21ac3f987af10d2) (w 0x9fc2bb80170cbe 0x67c1158609211e 0x116c29e807d1a52 0x69434386bb0702)) (q (w 0x85435b853b082e 0x39321a7cba50422 0x69c0cf83b3172a 0x1a1c33881328cef) (w 0x1adc29d834f0cee 0x19c610882150d76 0x247c1aa816b0591 0x67c0d2867108b6))) (q (q (w 0x19dc29e8687034e 0x1aec35b853b069e 0x325a1a7c211042a 0x67c1a786010486) (w 0x1a1c344854b0d7a 0x84410a86b70a76 0xd3c69d864e869f 0x84410a86b70d0e)) (q (w 0x8547058d3a869f 0x272a300c1030422 0x12043278c430726 0x8540d38e0b0c02) (w 0xd3c27f850d0422 0xcac1ad8af3069f 0xdc043450d834a 0x190458e403784ae)))) (q (q (q (w 0x180632e801c810f 0x2bca338c4bd1ed1 0xab44554677865a 0x24c09846cf8fbe) (w 0x103e20786a28da3 0x2299c2930a65 0x5843e446a39566 0x87c0f34743901a)) (q (w 0x6c07580e70406 0x37b471e8595156a 0x1cd44dc87a51482 0x16dc71687530eae) (w 0xfdc3da87c511c6 0x40b41dd87bf09f2 0x1fba073c7bf0f8a 0x1a4c17582ed04ea))) (q (q (w 0x39c8068f0881d7 0x5c3dd86931656 0x1ebc3df865f0cc2 0x401587c881cf) (w 0xfdc76087bb0cb6 0x1f1c07387af0992 0x79e15e8e108057 0x5c43d7865f0055)) (q (w 0x1e4c3e2402b81ce 0x7740f1863701fe 0x1ec4204830101da 0x1f22015c4ef0056) (w 0x2e1471a40e79742 0x1e5407387af053a 0x1d3c3e2871d0da6 0x2f4c71e86370b6a))))) (q (q (q (q (w 0xc2427783bb01da 0x385a073c02b0f66 0xfac04642038bd2 0xe0420f42eb9c6a) (w 0x70633681c0883f 0x21c791828f04c1 0x4132336c9051402 0x123a3c9c5490d1e)) (q (w 0x30ea252c44d094a 0xac63f588b70562 0x23d40ad8aa71d5d 0x1fb47f58885127a) (w 0x1f1e4e38f9e8f77 0x2ba23ddc7bb1229 0x1f5a447c34b130e 0x23663e687e102aa))) (q (q (w 0xe1a48fc14d1005 0x33fa1d8ca330762 0x50c691897b016e 0x179c6e94a019696) (w 0x2a6e54d8ad69467 0x3c12336c2190cd9 0x2a9e4578e350392 0x1fca574c3131ef9)) (q (w 0x1cc242dc7d310b6 0x6c0228445088e 0x26e41fd8e3d0996 0x291200dc3bb0e6a) (w 0x339c1c34045879e 0x170c4cb44479a4a 0x1a1c58545c38bbe 0xa5409a47318d22)))) (q (q (q (w 0x4d6005805b015e 0x2c2e459894d1569 0x366239846d01b1 0xcca58ec2311961) (w 0x15020f0c6b503c2 0x2cda578cf2315e2 0x2042a0817d07e2 0x2d144ac84ca9657)) (q (w 0x2b1e0d08ac692b3 0x2d364b989ad1ce5 0x14f208ec11d1d49 0x1d7a5aac53f173e) (w 0x35da5abc0c1017e 0x392c52d8109021e 0xa6435682ec96e3 0x114c34884df1ad6))) (q (q (w 0x3f46388a108d5b 0x25bc23a89210a4a 0x159c07f89411296 0x4ac4328e651a2e) (w 0x2ec3f582ed0286 0x23cc26f84e5163e 0x114c34884e3079a 0x2d5c0868edd0d5a)) (q (w 0x196c4988b71017e 0x1984081865f002e 0x165c7328a7496f3 0x24ec1dc87530f4a) (w 0x3b74356854507a2 0x4342718b79017e 0x2dc45ab84530d22 0x40c32f80171262))))))) (q (q (q (q (q (q (w 0x5a5bcc65b0cc2 0x2e1632f886590ca 0x255c4a5896f1241 0x2de45c285e10ace) (w 0x2c7c05d81430292 0x138c1e684df09ca 0x3b7435684530d22 0x2dc405f8b57021a)) (q (w 0x197c00b865b1262 0x14f24abc6610206 0x3ddc03c4b798002 0x51a03cc89f1276) (w 0x1d0a5c2c0bf209a 0x2dfc00b4b8b80e6 0x5a5cac65f1727 0x2e7e32f8b9d9a2e))) (q (q (w 0x4540b2815f098d 0x124c622844d173e 0x14608839b14ba 0x5c33081030006) (w 0x1d7a52ec9570cbe 0xac23afc0f701ea 0x5b40b388b705ee 0x1d4c297840d0f92)) (q (w 0x1da43a789b90e3a 0x24ec1dd814909da 0x255c7d1865b172a 0x3afc3a087aa9743) (w 0x306c7d488b70b66 0x2e84490879702e2 0x412444f875f1ece 0x38c0a2814914ba)))) (q (q (q (w 0x23cc32f8017028e 0x24c43308103193e 0x3e8c32d8b951276 0xa7c3a747ab92ae) (w 0x5bc26888b7129a 0x35ac334844302e2 0x197c00b889f1eee 0x2e5449d83bb0292)) (q (w 0x3fc4ab8fa30cb6 0x22dc4a682f28cd3 0x24840b88c1b02de 0x26e438e87531ce6) (w 0x124c22184d10e9e 0x524608839b092a 0xeec0a380e3028a 0x19840818c9f11e6))) (q (q (w 0x3e8c5ca893b1262 0xbce32d894112ae 0xbcc824875f0cd1 0x17bc2f08b8501fe) (w 0x23cc07187ab0d7a 0x40c0a28c9f028e 0x24c432f80170cc2 0x58480442f38cb6)) (q (w 0x178432d83f70cd2 0x134635e85ef01fe 0x3fc26880ed1715 0x3e8c32d889f0bde) (w 0x26b465a44d192ae 0x1e5c7d4849f0cd3 0x58445b85b31242 0x5c406816302ca))))) (q (q (q (q (w 0x2ec4ab8fa30cbe 0xfdc32d889f0292 0x198408180bf09a2 0x3afc3a08b28893f) (w 0x3cbc7d488b70b66 0x3b45d089210f2e 0x5c268849f022e 0x24ec4ab8fa30cbe)) (q (w 0x40c05f80bb172a 0xbcc09d81490cc2 0x393224fc65b113e 0x365c6b78e5b107a) (w 0x134606085ed1352 0x13444798b3f093d 0x198408182f316ae 0x127e32f80170cb6))) (q (q (w 0x5bc49084ed01f9 0x3e8c32d87c90e86 0x381a3a0c07312ae 0x25043a08a1102da) (w 0x127c2f785e101fe 0x134447980bb0fd6 0x198408182f316ae 0x1af44b4449f8cb6)) (q (w 0x1d0e2428aa91ad6 0x3d9c490814f160d 0x43a1853d0f57 0x197c00b86610206) (w 0x1d0e32d889f11e6 0x348c4b4c7531f79 0x53c3b480791372 0x1e5c4908a432176)))) (q (q (q (w 0x227c3a185e11912 0x3d9c0719049009e 0xeec24f8bdb0286 0x1fac26888f30002) (w 0x30405d80bf16ae 0x5c330810305e6 0x3e8c49888dd0cbe 0x196c5ca893b12ae)) (q (w 0x93442c896885e7 0x2b0c69189b91242 0x403c8e3d1912 0x3afc55b90bb11e6) (w 0x1d7c028804f113e 0x30405d8b572092 0x23740a1814501c6 0x24ec4ab8fa31262))) (q (q (w 0x1e5c7d4865b172a 0x40c32f80170bc2 0x19a47de40798cc2 0x57c0b088b70b66) (w 0x23cc5d0880d02c6 0xac224fc1490cb6 0x165c16a880d02c6 0x26e43d284cf0ed2)) (q (w 0x14bc3ae87530e3a 0x100405d83b9080a 0x127c1ca8c9f156e 0x2e5449d8fa31262) (w 0x5247d482f30a8a 0x17843cb8aa300f2 0x1984081865f002e 0x227a158c65b12ae)))))) (q (q (q (q (q (w 0xac632d82b1173e 0x1c4c38a80ed0dd1 0x345c5948309113e 0x22dc2d98f671d7e) (w 0x24840b88c1b02ca 0x3ea403c81490562 0x198408185e10f2e 0x255c7d1865f002e)) (q (w 0x1e632d8b951276 0x3994479874101fd 0x3ea434382b195ca 0x16cc7b387c91b8e) (w 0x5940b788b70fd6 0x198408181711836 0x255c7d1865f002e 0x1e44a08b951276))) (q (q (w 0x196c15842d58cb6 0x22dc03c89410fd6 0x38c81542b18cb6 0x327c0a38f6711e6) (w 0x198408180bb02be 0x24ec4ab8fa31262 0x196c03c8941172a 0x127e16a89210292)) (q (w 0x39942f6900701fd 0xac40b687c90d7e 0x196c32f80170d0e 0x23fc55b44d1893e) (w 0x105456087290ea6 0x16dc7d186610206 0x227a334c65b1276 0xac42d98b650d26)))) (q (q (q (w 0x19a43e4816d116e 0x13447d48aa30b6e 0xb54490849f0fd6 0x255c32f80170292) (w 0xbcc2a28b951276 0xac632d80791282 0x3abc7d483a314e9 0x197c00b865b1662)) (q (w 0x402407f42d58776 0x1a1c4dd8e650b76 0x1d3471e8ebf1f52 0x43d582d50eea) (w 0x14444f8ab711e6 0x2d5c3af90490fd6 0x51407180c10176 0x1e44a082b10286))) (q (q (w 0x198408182f30a8a 0x24c446e865f002e 0x2e5449d89571f46 0x2e0c47140798cb6) (w 0x279c77f42b1880a 0x1f0c11e88b085ab 0xe8e7a68b1685e7 0x3046c881590029)) (q (w 0x29c591449f817e 0xe1c3368c111752 0x16b421f83eb1946 0x2562224c5e10892) (w 0x134603887351372 0x58477782910271 0x10243fb86cd0c8a 0x78c6c08eb91d62))))) (q (q (q (q (w 0x421407f8a2d0ba2 0x96c12e8255049e 0x12c42f0857d0b5a 0x1324000822b0946) (w 0x5c330810307ee 0x2f943e342558cbe 0x26ac15d8ac91e22 0x78c6c08eaf0eea)) (q (w 0x40c258849507ee 0x151412a822b0cc2 0x1ecc206852a84b7 0x26ac44788ad0e62) (w 0x19a63bb87750e3a 0x228c29584d10ea5 0x198445687310f66 0x322268c65f002e))) (q (q (w 0x6b405a82a5005a 0x1c41c482290926 0x1efc3f088c71bda 0x337438187350db2) (w 0x261c53987130e2e 0x7945de840509a2 0x16d42a885bd03ba 0x19a42c885970d66)) (q (w 0x186c3128eef054e 0x345c2f086e7049a 0x12a424a865f002e 0x8ac33081030962) (w 0x22b2016c5450776 0x360412d85db0b1e 0x5c68b802d01fe 0x40c25483f70cbe)))) (q (q (q (w 0x954264822b0cc2 0x3dc07a818c805b 0x9340a381450306 0x15b451680271552) (w 0x16b412a802d0ade 0x12a41fb85e10afa 0xb633081030962 0x3e0c5128bbf1171)) (q (w 0x564298875d0e3a 0x1c611587cb1d0e 0x3fc51685450f75 0x1c412e824f1172) (w 0x163401687ed1246 0x12a424a85f305a6 0x418f822b0962 0x197c00b83f70992))) (q (q (w 0x198408184ad0946 0x2dfc49e402d80f2 0x1b9c1cd8c2e80e3 0x2d63478529135e) (w 0x246c2338cdd1161 0x1dbc1298ee48193 0xb403880c9138e 0x12542648001063e)) (q (w 0x128c25884ad0952 0x1e42be80b50456 0x1984081865f002e 0x318c486402d87ee) (w 0x26ac78987bc80e3 0x32e407f871b049e 0x8ac455863d1b02 0x1dbc1298fb88193))))))))) (q (q (q (q (q (q (q (q (w 0xc7c48a80c9138e 0x1c463180011212 0x12a424a83f7005a 0x2d425184b1095a) (w 0x197c00b80790afa 0x251a016c6610206 0x1c62be89c70ede 0x1c4453815b19b9)) (q (w 0x1eb4472831f11ea 0x23ac47387db18c6 0x12a424a85ad0bc2 0x8ac25184b1095a) (w 0x328a038c57d016a 0x3262d68b151b4a 0x23ac0d6c2eb1945 0x6b2038c5ad00e2))) (q (q (w 0x324038802d1d1a 0x197c00b86610206 0xb603c85ad0bc2 0x1124622861b0dcd) (w 0x23417585d1070e 0x318c00085ad1c6a 0xea45348c4480e3 0x3262f08b67070e)) (q (w 0x1f1c30f8c3704fd 0x2d451389dd172e 0x6b67b481d10afa 0x15bc51682431d75) (w 0x178405a81d1035a 0x15f451389dd1ed2 0x29ec03840b59e46 0x3c8c05a8deb011a)))) (q (q (q (w 0x15f40168bd7172e 0x198408180790b5a 0xb62f0865f002e 0x289c1c38b910191) (w 0xbac6518bd7172e 0x15f42d685e11d1a 0x3aec75c88ae80e3 0x365c0118d08816b)) (q (w 0x288400040c99b26 0x29ec4a8906a835b 0x7962f08001035a 0x1a0212ac4a90a81) (w 0xbf4317425b95c6 0x96c24742a58d02 0x123a12dc44d0c86 0xbf62268643054a))) (q (q (w 0x31f213bc45704ed 0x1a1c2d0862b08ae 0x17b44b6431f8c82 0x270a224c3951b4a) (w 0x3abc2a9446797b6 0x1346700901303c6 0x14b42a9c7530f4a 0x4ec58f858f9486)) (q (w 0x19e4233816302da 0x1dbc13d862d1336 0x3fc2a2855d0326 0x399435f8d6b1946) (w 0x12142548495215e 0x128c22480bf0182 0xb4c016807916fe 0x1984081865f002e))))) (q (q (q (q (w 0x16f626880fe88cf 0x238c29887530f4a 0x13411445d1892a 0x6943b785d70ac2) (w 0x328c2e8867313ca 0x121c1b785450326 0x252435e80bf0182 0x119c34382d30d22)) (q (w 0x12a4016843d16fe 0x5c03c84a30892 0x174633081030cbe 0xb6a31ecb390ad9) (w 0xbc407f85fb1f4e 0x40141ac82290456 0x15dc2c2867b0ac2 0x24fc02e42db85a6))) (q (q (w 0xb6c3b785731c76 0x1d743ab86d31482 0x38c027852d080a 0x17c0a18a4315de) (w 0x1744651816d2016 0x12541b7861b0326 0x121c25884ad0952 0x1e45bf80bf0182)) (q (w 0x1af43308103005a 0x5c23386910d0e 0x1e5440442db8cbe 0x29045888943121e) (w 0x14c43ae87570da6 0x8ac1258be511c6 0x19ec135833704f6 0x360c31e85770b0a)))) (q (q (q (w 0x1a1c34882db0ada 0xb4c32d84670d7a 0x2dfc2548495005a 0x5c03c84a30892) (w 0x30424384850cbe 0xb6e3308103017e 0x15542ad827b0c5d 0x121405f82db0352)) (q (w 0x197c00b86610206 0x13ac15b42db85a6 0x24d4520879b02c6 0x24bc3ab87551f0e) (w 0x3ee4739840b205a 0x23ac493892b0532 0x6a40d1855b034e 0x18bc6dd827a866f))) (q (q (w 0x119e169865f002e 0x2ffc08a89e51b05 0x1af42b68585028e 0x115c241827b0c56) (w 0xcdc2338b71150a 0x12545bf84a30892 0x40c16982db005a 0x197c00b80790cc2)) (q (w 0x20242db880688cf 0x432c34f8c610602 0x26e43cd814701c6 0x290c29687530eaa) (w 0x119c31a8641150a 0x2dfc19b8b710952 0x112416d802d092a 0x198408180790946)))))) (q (q (q (q (q (w 0xfd2233c65f002e 0x51c033811500a2 0x175c343885080cf 0x5140b6843d00ce) (w 0x6943228be504ee 0x2dc4651800108ce 0x125401682d3066e 0x128c2248b7f0952)) (q (w 0x5c16d8a0f00f2 0x19e33081030cbe 0x157424986250d7d 0x134469c42778abe) (w 0x1e940a2816d01ae 0x1254521852d0ea6 0x124c33f856b150a 0x1af434386250c36))) (q (q (w 0x11245bf84a9005a 0x155452d85450946 0x1e416d806704ee 0x1984081865f002e) (w 0x58c0328afa81af 0x5140b6858e80cb 0x2bc71d821900ca 0x159c24984570c3e)) (q (w 0x35c73286bf01fe 0x328c00082770ede 0x19c2a2855514b6 0x2dfc22482db141e) (w 0x1254016865f002e 0x1e425184b10952 0x1f32032c6610206 0x1b3c15682d901da)))) (q (q (q (w 0x1c743698347053a 0xb342968a2f0eba 0x256a033c02d1486 0x219c3a98b530f4a) (w 0x2b6447240d78a5a 0x25d47c985b10462 0x1b3407f857701ae 0x24140f08e650b6a)) (q (w 0x19c34386411736 0x125401682d30002 0x40c03c84b10952 0x15242a280650cc2) (w 0x3fda06bc65f002e 0x4340c941e18aaa 0x2dc458f80c1017e 0x9de2aa869108a6))) (q (q (w 0xa7613d8c7d2089 0xbc408d80731139 0x4dc07f88e3129a 0x19140578e65071a) (w 0xb44cd862d0c6a 0x121403284b10952 0x64c03080f7053a 0x35c00080bf0182)) (q (w 0xdbc2aa8ca304ee 0x5c03c84a303c2 0xb4c33081030cbe 0xcd454b85bc8237) (w 0x2be16980af026e 0x9a402682250b79 0x2bc0d081a50bae 0x238c29887530f4a))))) (q (q (q (q (w 0x1af4343900b087a 0x64c03080f70236 0x125401680c1017e 0x151403284b10952) (w 0x9dc00080d70a92 0x7841b785551946 0x198408180790946 0x51a026c65f002e)) (q (w 0xe6c0c980af81ee 0x9dc06b86250926 0x7841b785551946 0x198408180790946) (w 0x46e026865f002e 0xb447185530a61 0x9dc05780d684d3 0x7841b785551946))) (q (q (w 0x198408180790946 0x2be026865f002e 0x16140db80290cfd 0x35c10c832f1d72) (w 0x155465182770002 0x1e425181e106de 0xe6c249861f0236 0x40c02680af0326)) (q (w 0xa632f80170cc2 0x3fc13481610289 0x125408d80291cca 0x13406b85450952) (w 0x9dc2a484a303c2 0x1e41b785551946 0x1984081865f002e 0x12540ed82688053)))) (q (q (q (w 0x3d42a485450952 0x1554651827701ae 0x1e425181e106de 0x1984081804d0052) (w 0x336a08dc65f002e 0x1d5c38e8a41068e 0x238c4a685310eba 0x24c153813102c2)) (q (w 0x2dec2da83f305e2 0x1a1c5cd89051336 0x12a424a802d0236 0x35c07a800100ca) (w 0xdbc2aa8ca304ee 0x157c03c84a303c2 0x13401484570926 0x197c00b86610206))) (q (q (w 0x124c2b58567015a 0x134057802908ae 0xb4c32f80170a92 0x1f2a014c6610206) (w 0x32d41a58943047a 0x1f9468787a6809b 0x13415687e70fda 0x3d403340ad805a)) (q (w 0x12a424a8147158a 0x16845bf80650962 0x2fc5a180790052 0x5c330810308ae) (w 0x20dc0ec40af8cbe 0x22ac2db83bb168a 0x22cc45c88b1114e 0x1c744dc87a5015a))))))) (q (q (q (q (q (q (w 0x238c298875d0ea6 0xc7c48240d7805a 0x4c617c81d88237 0x1d84416881f137e) (w 0x35c80588270ea2 0x45bf811b00ce 0x6e40578d770892 0xb4c32f80170bde)) (q (w 0x12c42548495005a 0x198408180790946 0x207a057c02900ca 0x1cbc388876104e6) (w 0x295406bc9bf0ea2 0x402c5f78d831552 0x1b4431941db82c2 0x35c031845701ea))) (q (q (w 0x402c5f790851946 0x5840ed86bd215e 0x197c00b800100ce 0x12a424a802d05a6) (w 0x198408180790962 0x2bc07f802900ca 0x2c05f8d5e80cf 0x114c6bb8109146e)) (q (w 0x369453240d78d22 0x46c5bf806681eb 0x128c05780f50002 0xb4c03c802901ae) (w 0x1984081865f002e 0x22e458588b080cf 0x1c745208b7f015a 0x238c298875d0eae)))) (q (q (q (w 0x3d4000811b00ce 0xa405780ff01ae 0xb4c32f801700ca 0x12c42548495005a) (w 0x198408180790946 0x2f747e58efe8053 0x22b4033cbe500cb 0x1efc3bb871d1b4e)) (q (w 0x248c2ed80731052 0x3d447380010236 0xb448e84a301fe 0x242448d84b10fc2) (w 0x197c00b82d301ae 0x40c03c84a90052 0x39740a240ad8cc2 0xb52057c1612016))) (q (q (w 0x343c4568be502c6 0x200c05788e30f7e 0x46c491812f17a6 0x1b5422480011dee) (w 0x242405685ef0372 0xb4c32f801701ae 0x2324016891d0946 0x40c03c84a91236)) (q (w 0x248a056c0290cc2 0x2a5c64d41b98f2e 0x186c2bb8e3b0456 0x22b47328ab50bea) (w 0x1df447187bf1a1e 0x200c2a28b310f4a 0xb448e85b717a6 0x128c0f08ef71212))))) (q (q (q (q (w 0x328c05682771236 0x17bc0dc88c91232 0x1e4254865f002e 0x76e01486610206) (w 0x76c0b08bef015d 0x6e42db8bd31006 0x3bdc016891d0bde 0x242448d84a303c2)) (q (w 0x246465180ad04ee 0xa432f80171192 0x198408180790952 0x176c03387be83b7) (w 0x239c169879700e6 0x176c03287be80cf 0x239c169869d00e6 0x190410c8e3a80cb))) (q (q (w 0x15743b780651246 0x1c746d388ad00ce 0x3fc0f185970eee 0x9dc0008ef703b6) (w 0x246c056854503c2 0x2474251865f002e 0x328c25887e1005a 0x12a401488c91232)) (q (w 0x2dfc03c86610206 0x1efa014c65f002e 0x290c05788e31a1e 0x242448e88e71806) (w 0xe54496406585f2 0x22b41c3806500cf 0x17bc48c81b91236 0xe546d2894480cb)))) (q (q (q (w 0x200405787bc815b 0x102c0ec8d0f133e 0x40c0148c110c9e 0x76e17c85ef0cc2) (w 0x1cc2134c40b1d95 0x35f41348de12002 0x3044327807903b6 0x197c00b8029178e)) (q (w 0x19840818e650bde 0x291c05641db8b6e 0x378457680af1ade 0x9a629385ef1822) (w 0x1e8c37186d300b1 0x3d943ed83011a0e 0x238c80590790ffa 0x40c6b788e91176))) (q (q (w 0x35f4202802d0cc2 0x33642088413082a 0xb42db81db04d2 0xa45e38c110c9e) (w 0x35c03c85ef1896 0x40c32f801705a6 0x2b202cc5270cc2 0x37a0edcbb9089a)) (q (w 0x2794386827f03da 0x122c1528c370c8a 0x3c8c36a85ef091e 0x7b67a689e481bf) (w 0xa9c38e8cb51166 0x187426586810e9e 0x23bc1dd80df0886 0x243c3a884eb03b6)))))) (q (q (q (q (q (w 0x3044327802d00b2 0x35c2f78c4b178e 0x1b5432f801705a6 0x3c8c33081031cca) (w 0x4da02cc0790052 0x58c6d682c90522 0x3dc5ed8061149e 0x23d4340902d101e)) (q (w 0x37c0ed861d0002 0x1644a18915137e 0x35c5e38c11005a 0xbf41c38e650daa) (w 0x17bc6258f2305a6 0x40c014864f00f2 0x16632f80170cc2 0x89c11283a31161))) (q (q (w 0x2c438e822b196a 0x38b415385770eba 0x187447686810cfa 0x3e3c3b080df03b6) (w 0x2d7402c8937127a 0xb43278c11178e 0xb4c06b85ef1896 0x40c732865f002e)) (q (w 0x1e40148f230cc2 0x1ef407387a880b3 0xbcc3e587b901cf 0x5941668c2b047a) (w 0x2e0c57e85bb080a 0x76c00081ed00ca 0x35c0168c1116ba 0xb4c17e83870daa)))) (q (q (q (w 0x193c2f78c4b1e46 0x1a04153844300b2 0x5c30e867d0aee 0x19840818e650cbe) (w 0x17bc6be802900f2 0xa43278c11178e 0x1984081865f002e 0x3b4277834280cb)) (q (w 0x2adc4048977009a 0x33540b2816f1166 0x24744878afd174a 0x1a0415380651286) (w 0xb45ae84430c3a 0xbf41c38e6501ae 0x17bc6258f2305a6 0x40c014864f00f2))) (q (q (w 0x16432f80170cc2 0x13406f8d7c809b 0x193c6088bc70bde 0x5c16980790052) (w 0x13633081030cbe 0x189430d870f0915 0x2b8c34140599cca 0x1e5c02c804c80cb)) (q (w 0x5c01480790bde 0x13633081030cbe 0x153202cc16d00b9 0x78c749826d0316) (w 0x1e943c386d30cbe 0x2074245405d8efa 0xd3206fcca3070e 0x4520edc88319ee))))) (q (q (q (q (w 0x152434787931512 0x9a64f38dae83db 0x5140a3816317fd 0x58c6f7426d8182) (w 0xa960f58d7a853b 0x164a16ac179086d 0x39ba0c3c1870316 0x4720c5cc89085e)) (q (w 0x47634b81f50bd6 0x50a16dc68d1411 0x2c8456942f382da 0x12f476a42fd8a7a) (w 0xcbe0bf8b54863f 0x1b9a19ac68b15c9 0xe444ea43378d1a 0x7540e48dfa8687))) (q (q (w 0xe4620b8c94869b 0x10041a785470355 0xe544d489670952 0x390a0d5c54b0bde) (w 0x17b46d4434f8952 0xfd65bf8f0e8747 0x12a408cc1190fd5 0x181c38e8bf48823)) (q (w 0x3b426785b50e9e 0x104e17c84ef17a6 0x324a0f2c94b03c9 0x310c56b89ff16fa) (w 0x14ec245846f03ca 0x5c6568ffa83cb 0x7941c98ad7035a 0x10442f087e30a76)))) (q (q (q (w 0x197c3e941ad8fb2 0x2f5c08c41e5802e 0x1f8c0d68af503ca 0x3fc408cc4110fb2) (w 0x2dbc04a87ce835b 0x112c2d589f1091e 0x13fc29d8e370852 0x10443ec87e30d16)) (q (w 0x2447fd442f8232 0x1f8c64789cb1c6e 0x5c20881190fb2 0x5a048c1ad085e) (w 0x6b634981198cbe 0x10de3e9842f9cca 0x1f3a233c0730fb5 0x104408384839822))) (q (q (w 0x2b92268cd91028e 0x119c3e9838f0d26 0x13440858b0f0f4e 0x289a1c7c4370fa2) (w 0x1fb421bc66d122e 0x8c45bf87e51b02 0x13403c80170fa2 0x10443ec87e30cbe)) (q (w 0x1f543eb80910fce 0x3652233c7d3071e 0x118e231800109f6 0x119a268cf1715ad) (w 0x97c3f6446796da 0x7b43cb87db0fca 0x2443f385ef156e 0x97e3e687df0faa)))))))) (q (q (q (q (q (w 0x14f484a8d810fd9 0x2adc67d80010fca 0x97c3e8823100f2 0x13c07b865f002e) (w 0x1f4c233810d00a2 0x1f9c1c787d50fae 0x120a048c4110122 0x2446c8848f013a)) (q (w 0x1fb2048c4670822 0x309c65a409d8cda 0x1344000425f85f2 0x1f643f19099071f) (w 0x10ea233c0910822 0xf161f49061078a 0xfa63e984670231 0x10441f481710a81))) (q (q (w 0x119e60e83e98122 0x27645dc844d0231 0x1f643f183e908ce 0x109a1f4c7d30822) (w 0x28cc00b4411849e 0x139c27489f8884f 0x120e50e852a88cf 0x402c5f78def0f9d)) (q (w 0x4d2274c7dd09cf 0x4d607b838d08f2 0x5243e9866109d1 0xe36539833f11b2) (w 0x5a274cd91027d 0x286c3e7453b9a7a 0x15360a48af917de 0x14ac15b84950139)))) (q (q (q (w 0x1e401687e70816 0x26e452087530f32 0x43f28e3d0e96 0x79455b8cfb0fb6) (w 0x1f843ef84ed0fa6 0x1f5402780e31782 0x2fbc3e781430216 0x1f5c0a487cd1b12)) (q (w 0x263a04ec54d071a 0x22020f2c4d50c46 0xb4226ac36f06d6 0x1a344c882090c82) (w 0x1ccc57942d18632 0x69418c835906b6 0xd6c39989808a9b 0x154e18c817106b2))) (q (q (w 0x14741bb897b1305 0x43c1748ecf0c8e 0x27d407587ef042a 0x5a443189cf06b6) (w 0x69418c8f3f0d1a 0x32a28ec5530de6 0xc643798e31042a 0x159c2b480408197)) (q (w 0x4ec35f882f0326 0x67c6768db10216 0x1684581811f1a9e 0x694167890503ca) (w 0x32c2a98b03033e 0x147416882e90a9a 0x10618c868d0de6 0x1a3432082a91c41))))) (q (q (q (q (w 0x1bcc52c80410632 0x78c43440419302 0x32e08186610d96 0x2ffc4ca80950185) (w 0xe3c59d411f9e5e 0x5a0f2c64f1e46 0x2c80b42d18d26 0x28b43b7854a8a3b)) (q (w 0x18cc00b454d8afa 0xdac57388bc8aa7 0xc643d0456986d2 0x3cfc44b456b8d1a) (w 0x164e3cb80168b1f 0x3bc227fc4ff13b5 0x24e400b45ab990a 0x16ae34685aa8b7b))) (q (q (w 0xbf22e8cf550add 0x175e0c0884d11f6 0x17d634386491f49 0x181e58081151e5d) (w 0x5a30dcbad002d 0x45cd461d9336 0x9143308d4c8c67 0x25c40128d6c8c8f)) (q (w 0x50c84f81450216 0xa1c4da8e1d098a 0x191c1ac8f75057a 0x40c122823f0496) (w 0x13163308102847f 0x191e4388e6b1bf9 0x8fc07f81030cc2 0x31608b86f5018a)))) (q (w 0x6c41c183850a45 0x1dec00b41b19636 0x37cc04f8dbc847f 0x3c47e246698d32) (w 0x19ce1c687d681e3 0x32c3f9840910d1 0x1984365872b13d6 0x197))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(3,1026919682631073927),(6,1026919682631073931),(8,1139547611097399374),(10,657604719695413264),(11,1982578),(13,68623728024447678939348061541171216418),(14,14362820694),(15,109962371203209),(16,7674741838960152158348),(20,119300971487264),(21,477888381105830866381948821520),(22,16173719607),(23,869296994677686418),(27,524949448326766583789735116945),(28,626465670110090427011580559513),(29,1139547611097473229),(32,139102583791803),(33,616567892008618259864667684896),(34,1058459725174530187),(35,454634856505781752285016908601761049657410),(36,133056477839526),(38,96211227303968),(43,16643940406),(44,7121235941104261669003),(46,7484518662913390004592926274191400),(50,5071218968805922884429789984669847),(51,130856313807053),(52,544755279439118145865691332752),(53,14362001441),(54,95664692748331),(55,12986944727088460570656),(56,1121529914053025968),(60,2031671),(67,1139547611231617193),(68,52174511276858908223245567086349860904),(69,145656971797817566969107077688709546737681),(70,136905372598448),(71,75264192587193745604616345),(72,1013428126544494616),(77,9335178538109382123667),(78,8265109704713871564824),(81,703177750965524787600633831443),(82,132506252443793),(83,9298244509314349064326),(85,869294244422115472),(86,8781618569567756943554),(87,71939019240816676516798598),(88,34155991763780352463994912),(90,9187564041573959565480),(94,118761685459079),(98,343044507260251580072509702285121351295001),(99,136905372598445),(100,8781677124060031082670),(101,5111746641952959718019496260788271),(107,1094498968963571898),(108,7859263322892843270280),(110,240186966941167111731060932625),(111,5071218968503137950639428801724610),(112,66801121486515990867157128),(115,539789010548616072404778049552),(117,73450656126184428645122202),(119,7158178969948368552070),(120,7707939643711617773690042519765057),(121,73450656103665879947215002),(122,1017931727514493102),(126,279803768724178326555627741209),(127,1425454),(128,118211594469511),(129,1753174),(140,1982519),(141,76473745663672971687551162),(142,9298240006267967332527),(143,68010121097615464054620312),(146,8154397715624180719752),(150,66801121396443998319747208),(151,9298240005718076661856),(152,4827523004835021350212415552757819),(153,2031858),(154,66498926686394856798036107),(158,9298280542513911234771),(185,65289410557456870878118033),(186,106115020071065),(190,8412728728487013326993),(194,1324087979945549830),(195,199018853261347),(196,702645114417717281),(197,596756016009292566063220277408),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,155186539079191546771280519075977541050402),(203,67132504457827065467285634022837059613),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(213,5132048865247070007844079855345839),(214,16845856823),(216,623989789920897748814076805265),(217,23757471843),(218,41376602649083664029120893912661483552),(220,1094505566368137312),(221,95668787273862),(224,1621353596187115559),(226,869290946692645017),(230,981902380739747986),(236,589297241801150067164601507900),(237,41209151105111916947075124691749699616),(240,1022436426854858959),(242,343046002966292630976478224117902853341270),(243,1121502422638174368),(244,136903694753961),(246,73451025250233579792990363),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(257,8670996655768946098330),(262,36271648728984866989113378),(263,75263934278737916188688529),(268,1139547611231649965),(269,1121502421430042769),(284,8892357570357997478059),(287,12550791282),(288,10537230369),(291,76472970819354333613318338),(298,1121520016703488160),(301,75567051298956501912821946),(303,7708108006276379231926934898696224),(304,76473745663674068514472104),(306,9187564045424129581225),(307,136904768684149),(308,477901076856384955207629643834),(310,981902929220288647),(311,623997044398305785204069236881),(313,20771479611373918284407259527203119136),(315,1094499518719385805),(317,102266662445202),(318,133052988022930),(319,9187523502581048737944),(321,109412398870107956041179215),(332,1099011914909573335),(333,102814606041174),(334,118210453282963),(335,130868618297737561342558240),(336,11584821020907001929754),(337,1090000314990542987),(338,1085470326346080429),(340,139104933011691),(341,16309248175),(343,8458787380978076171463203540525082),(344,75264487699076176057335889),(345,137454323122290),(347,7708226831593123118503808989888592),(348,1121515068766822581),(349,12987070831177367224352),(353,9335079445721024839833),(355,136905573605529),(358,5111761502069282085085689812615227),(360,16845856882),(362,8412728725738234290321),(365,1139516821147631770),(367,9224466535823470715027),(370,1071959527396786326),(373,136905372573872),(377,12953272465),(381,76472970819353232557957280),(382,616563056637863142515623067793),(383,309520072839559989372977274906),(386,1013420430030217361),(387,137455330025667),(390,117270416639030957860732957),(391,2515266397298923014271456770277404),(392,9335079445721628819601),(397,123709555286161),(399,1121520015226773657),(404,16777658414),(407,68917073743772762752163993),(408,76473561164692741804105885),(410,16980336847),(411,139104395681967),(412,1139547611231699122),(413,1121530462734917785),(416,8855446047466539458593),(417,132505044336841),(418,1126029113486319786),(422,129205905268905),(423,8855486617803384610984),(427,7464553207369674281036537576431696),(440,2434178864865653355518960026845218),(441,5132063721132041249219137427275970),(453,4612095886679368613917),(454,1008889883777048600),(455,601707776166443094362407157954),(456,1058469621383405766),(459,1139539912234213546),(462,963883583378350214),(465,127557778923686),(466,36271648769517263635447842),(470,1094502817254269082),(471,614090802156015478950530842768),(472,71032804604064704868483266),(478,134156727967954),(479,7018337715373481954060030478090332),(482,5050919226832131266740565703245968),(484,990912328303599755),(489,1053963823470985419),(490,564568667813780010593399480460),(491,1053955576194228362),(492,1053962173263995018),(493,106390084321065885076414496),(494,63145348290970494991996903881989120026),(500,123709487775768),(506,1925241),(516,37782879876059936313393181),(519,13577312604387052888081),(520,1085495067438080145),(521,40047821101527098401009962182148096029),(527,75264524660125464780185794),(528,8412670175645416308881),(531,129205905178738),(535,12550791223),(537,132504641462417),(539,76473745663674071534731458),(542,1080987069898670224),(543,1008923428546789520),(547,8966176091094164013250),(548,119311441756367),(557,1117027414004367540),(558,8929210537655454359691),(559,1089990970819895442),(560,1089990970954113170),(561,601707776166443094912565608642),(562,874044004309795995606527475792),(563,117269494288334069109948482),(565,968358042256097304),(571,75264524565531179363991704),(575,9298140877039728304144),(577,29319845722925073020043334),(587,616566079062971041391935086764),(591,7932780074412939157537),(594,1094492921246458006),(602,616566985757479887344309108893),(603,75263934260694927893184566),(605,344407298648310674709989966279444238032928),(607,9187505488733100589209),(608,1117015867454570701),(610,1753143),(616,601707776166443096561833091266),(617,9224444022773874532522),(618,129205704024239),(619,13960339591),(620,16309248207),(621,2821384591358175059698057300969100667187052718),(622,96718677764131256539545629),(627,7932820613957350989848),(628,968361891150774296),(633,120960977551547),(635,12765709902292852555850),(639,1139548159779496131),(642,8412710713539151020189),(644,623997346519066714172261376202),(646,76472860098342098593644696),(651,72543814259587258091184289),(653,968379483135492160),(654,1053939631262097555),(655,1135030266232520860),(656,12987016787981636993041),(660,133606435258566),(665,1139548159443673269),(666,9150638968849547518027),(667,75264524660125465988161730),(668,16980074671),(669,1017933926738837618),(675,130307833077937),(677,16242262243),(678,76171514199766511373426862),(681,1126024165750882418),(689,8781708649256550097035),(692,132506252238926),(693,76473192036149335736828076),(700,14698152093),(701,1621361843598065704),(703,309519165923766788373600247825),(704,5050909319684707447420258285322379),(707,1058452027854938281),(708,1139547611097399465),(709,1117024664621220008),(711,139103590383674),(713,16980492402),(716,1080977169931173935),(717,111230030769548350676860982),(718,9224462011331243352234),(720,1139547611231699154),(722,138004951490731),(724,619041959436878880846095171756),(725,626468389160139866903793770670),(726,16712081603),(727,1126029664986939562),(728,34156139369260888915304480),(729,136352327991353),(733,8412728728488221622417),(734,76473745650166568704155762),(735,1139534415279661201),(736,601709588411321238805166506118),(737,76473450479742294387392700),(739,940939013525403965817992208413),(741,8265006121920630620221),(744,1071984269831053486),(746,1135039063399416012),(747,76473745596118425776169105),(748,1080994218401956012),(749,5111746643766496111482519551737903),(750,1135039063399170220),(762,9335147007963584536757),(767,1094498968963555482),(768,14362820723),(771,8302016724003420602506),(772,139103322177693),(775,4612203982417885093917),(777,27808651491857247890653210),(781,71335294322393143039246450),(782,9335178538107167719538),(787,309519165923766780676683456544),(793,76473745663678469111472334),(795,309519165923766794971609792538),(797,14057139618937104457807),(798,616567590589329077534765662386),(799,9224493566767822201045),(803,7600927852064342982703),(806,76473782584190414391574709),(807,14497112150),(808,1121502422705283248),(809,74962366951659658565591218),(810,1135043461982617780),(817,1837534626315943990),(819,11677589521),(820,579422134675082694567583178890),(821,8377254202826782809875593961103402),(822,1139547611231650008),(823,36574175444396339576037408),(824,1121528813467402393),(825,1008911879848075288),(827,76473708544979550105477272),(849,8966113033551817031834),(850,37782916774041237999403034),(851,11677343787),(852,9261351021170822717648),(854,614091710068004932916350238866),(855,12987070831177165439005),(860,9335079445720152088721),(864,1139547609419489461),(865,871582330290318916059782643791),(866,1751947538879537158),(867,15101190345),(868,14942159955973048975366),(869,15705227370),(870,136904768463029),(873,3547451),(874,136904365695145),(875,626472924476817994562544238760),(877,58337570689430827004280978),(878,702640713217089569),(879,3416349),(880,75264524628598618993475744),(882,626472924476817990714052501698),(883,16779190447),(885,14499591248083033849922),(886,3187043),(887,120407261913235),(891,19647258394225192691089440),(892,131955757547575),(893,11585037196439035723823),(894,3547439),(895,911199133549191299056666550380),(896,13355929156955920621615),(898,3383611),(899,37781330205429361757511722),(901,129357461045743320324898842),(904,80273610948675),(910,3547457),(911,3187015),(912,1013428677710078112),(913,118210050629785),(914,3318087),(915,14942313105852063088706),(917,14631485530),(921,9335174000421002158253),(922,3383631),(924,3481935),(925,3514703),(927,282280555275775397087943393298),(930,1013428127618302105),(931,1071962826737049773),(932,3416411),(936,1080944184179867760),(940,3023201),(941,702641815480746012),(944,1053922586415644778),(945,8458383848191200402402401539301402),(948,12765583798203610259485),(950,36271648728982117673140258),(951,1121529913448865973),(952,3416427),(953,2974043),(956,309519165923762277076183547933),(960,9335079443522806939842),(961,264948790484262719457119920175),(964,1094495670428688586),(965,16174669993),(966,616566981956874076480680198176),(967,132506252337354),(968,1058466873409683663),(969,133606434627731),(970,11585118278274758623261),(971,16980533486),(973,3416445),(974,1026919683100868776),(975,5132056289260196125301374752891025),(976,75566497648920365718945964),(978,3383659),(992,810742502202146832),(1012,41875570517269519321915156601131892911),(1015,8412584595705812050080),(1016,720662262109487158),(1023,8781677121311386239183),(1029,9335133469124001595504),(1032,869298094524833937),(1033,76171219038350535755956427),(1035,80273610948662),(1037,837749804301860922),(1039,864771402066083904),(1041,8855288434678083944560),(1042,75566497644411818020651146),(1043,927821796849270862),(1044,896306371543924372040243961903),(1045,9298212941231439978587),(1046,981864992377716826),(1048,1008886590141939808),(1049,8634062628076712738963),(1050,123708951314577),(1053,34156139261156903793066016),(1054,8892348575255182565515),(1055,1310747),(1056,1013428676904624273),(1057,968380584526274698),(1059,1135006073687965820),(1061,11142342363015744405542),(1062,76473745596118426715701408),(1065,626472924403062544563535626318),(1066,279807093454649707523289243680),(1067,16980336815),(1068,1008911880117420065),(1069,9187347846793156329496),(1070,123709823721629),(1071,1089990971155439762),(1072,7969961827574884679814),(1074,15973703794),(1075,4868332964280764696585928882896943),(1081,139100771729565),(1095,6490925728341436600939762757861424),(1108,111225787599529898595065903),(1111,136905372745894),(1114,8855446079355061403737),(1122,309519165923766780675810918429),(1125,1126033512673812693),(1126,1126033512673747122),(1131,7464550728467797665528642026471471),(1132,8265006121922442043416),(1137,1080987069696835665),(1144,106115220611105),(1147,75264044999732556740444320),(1148,75263934278737913906864214),(1153,869295894897623185),(1154,1139547611231649980),(1155,1013416031379906705),(1160,16711704688),(1161,41874860429874650600060139498706960416),(1167,8264843959344669401113),(1168,16644833376),(1174,130855776919750),(1180,76473745663680669208248497),(1189,1094495120471548102),(1190,1080969473349263407),(1191,12322934001327489499206),(1192,1026942225639678146),(1193,8781704141259211874442),(1194,1139544312226996437),(1198,3383599),(1199,240188175866964210011030683674),(1200,619041959141658907628417859738),(1201,118211594076295),(1202,8855365002463449587776),(1205,1026940026280878283),(1206,8781677119112027431110),(1207,1013429227600052344),(1209,11806425149669892284448),(1210,8855419025868775497821),(1212,1310867),(1213,10738671751),(1214,1139540462862344379),(1215,2031703),(1216,2031830),(1217,8965991420966902775942),(1218,15100723345),(1220,1008911879848984609),(1221,102814740168732),(1222,132502896615563),(1223,1139544860908855483),(1225,16644915306),(1226,15101075606),(1227,1139543212648366288),(1228,619038936716429399463579328666),(1230,123709018415257),(1231,309519165923789306921090285597),(1232,14429716633),(1233,720660613042978870),(1234,120960977617083),(1235,1013428123927216264),(1236,127558517186767),(1237,3514721),(1239,133606435258534),(1240,29319845686888028321480733),(1241,1085491219751575712),(1243,309521584070549411513952895005),(1244,3383643),(1245,9335147007963584798933),(1246,3416379),(1247,1134987379708313724),(1248,837755852756664378),(1250,68917073748282960456048834),(1251,1135039612953567401),(1252,118211460325578),(1253,9335079445721964413122),(1254,1139544310817661106),(1255,9335178522163108225184),(1256,1139531116141191322),(1257,29319845722916825407553568),(1259,972895730300936330),(1260,8412728724089973891266),(1262,1121529914053034165),(1263,9224426000128558121099),(1264,16644685902),(1265,14362869824),(1266,71939498851661743324987531),(1267,869290946961080477),(1268,1139516820342284448),(1269,16913186940),(1270,623994324130717185555184304282),(1271,1121530462063755417),(1273,8781695138458674839758),(1274,12550668427),(1275,9298028306845622304814),(1277,9298280542513307295960),(1278,15101272217),(1280,8892204438073719857297),(1281,539806541522666624701040877714),(1282,9224241334399545000109),(1283,137455262802098),(1285,102814740168794),(1286,12550586507),(1288,16644571200),(1289,1085473625686343855),(1290,262473513392659557448776220682),(1291,133606502391978),(1292,8412728726287990104209),(1293,120410952958099),(1295,120410617757883),(1297,12765664863547799822362),(1299,1139547611231748312),(1300,116010960453811),(1301,1085473624679514269),(1302,9298280541963685740718),(1304,113811266027566),(1306,75264044999737504878420162),(1308,1071959527463968907),(1309,113810862383150),(1310,76473782561665268489609384),(1311,72544330835982463664701584),(1312,3481969),(1313,1135030266030686301),(1314,113813011087535),(1316,94905289007684416478355482),(1317,11806208971939372072977),(1318,623994626362167563072124059817),(1319,118208037339289),(1320,118761685803158),(1321,37783211921949166198521888),(1322,87971467542675),(1323,9298010295746184970396),(1324,139104932995265),(1327,623997344747949569275357003930),(1328,14698373280),(1329,133604555841711),(1330,8412733229339070029998),(1331,12953542813),(1333,1071971074416238727),(1334,1008926723457204320),(1335,8781704123664878059658),(1336,1121515067424448672),(1337,1008889889078911009),(1339,837705268711596057),(1340,1013430876934512797),(1341,8892357580805304344770),(1342,1121528811319795872),(1343,8264843959346414444571),(1344,14429667475),(1345,309519165923766777377276010522),(1347,14020088509751603503133),(1349,129207314800838),(1350,1085496715766096047),(1351,990912328974688403),(1352,1071962825931727008),(1353,32644945066126123295170586),(1354,1139548160517701813),(1356,130853629149353),(1357,68917073748282959448973457),(1358,1139548159443050557),(1359,137453651910810),(1360,123708011397270),(1362,9334921798841533825192),(1363,1121528814205943982),(1364,119310837670039),(1365,1080943079768596527),(1366,14020088508102268911676),(1367,856711332602670283501880361034),(1368,864770298594459695),(1369,1094495120404332698),(1370,13577366650333239574576),(1371,14430101706),(1372,68917073748282960992985282),(1373,7084252354570109820987),(1374,118211594215559),(1375,8412710711340798935190),(1376,106390084321065885076029457),(1377,1071953480082743435),(1379,1080969475833340048),(1380,927847086018789423),(1381,9039931536143424225474),(1382,8412728726839155589314),(1383,16779190479),(1384,14698070155),(1385,9187505493132019597506),(1386,58336611296578067346628687),(1387,8412728729038447247554),(1389,878308042290372783),(1390,309519165923789306371334471709),(1391,9298028296396704702511),(1392,136903694622889),(1394,2048207),(1396,9224466517679649759386),(1397,106115020226720),(1399,62871522186868501603516555),(1400,75263934278739563174346897),(1401,9150454358654194024600),(1402,8892357587952331268290),(1403,9298280542513307254996),(1404,14698152075),(1406,123709555318944),(1407,1135009371148263485),(1408,15101075603),(1410,8818412964777934823578),(1412,123709823721632),(1414,616563056637867653262143127709),(1415,15100756113),(1416,7464550728467797728579036809797680),(1417,12550668445),(1418,1121528812796502221),(1420,37782916774043986778521632),(1421,623990696873566424110374027409),(1422,279805884528870633537433624608),(1423,1126020317460406426),(1424,1013430876196315281),(1425,130855911104678),(1426,1121520016703504534),(1427,75566497793053148128592076),(1429,564568667666206049207160283272),(1430,986393881913376832),(1431,67707889381477186628796509),(1432,13356005721448725102666),(1433,13023910258534991126560),(1434,75264044999724857205956753),(1435,8412728726838417309849),(1437,623997044361412293760061604034),(1438,1139534413736353945),(1439,16309403835),(1440,1139544862452711644),(1442,12765709902292852490266),(1443,29319845736440270149648410),(1444,619041959399944847107890200714),(1445,10268885137),(1446,279803768576604373966018437152),(1447,84672664223889),(1448,29319698112943136233275424),(1449,34156139369260889183739936),(1451,1117010915222438008),(1452,139101174431901),(1453,8966176093292985958600),(1454,16309379247),(1455,16309379279),(1456,16779141327),(1457,4612122915974116999197),(1460,1121529914053107925),(1461,616566981956874076480680189984),(1462,1261601),(1464,1094500068475199638),(1465,9187573047126564462797),(1466,869297544769175725),(1467,12953239697),(1468,73450545558325372114288800),(1469,1139547611231748280),(1470,2048235),(1471,1990891),(1472,111225344855148633803726895),(1473,1121520017039089872),(1475,1562802403186180128),(1476,16779190507),(1478,1121527164267331753),(1479,1026942225639629000),(1480,1121529913650372809),(1481,1925234),(1482,1925175),(1483,136905574195416),(1484,129206576603275),(1485,1139547611231781084),(1486,16174768242),(1490,123709555318977),(1492,16309428459),(1493,117657945956491),(1495,1228827),(1497,29319845722916825407553565),(1498,123709354016928),(1499,626471413319579506172942155970),(1500,118761685926095),(1501,76473782561672416254984396),(1502,136905372827856),(1504,13624410251),(1505,42041906585665561145588307915515166914),(1506,15772377295),(1507,133605160050835),(1508,1071970524056518795),(1510,119861331779735),(1511,123617277192009961460531234),(1513,4612172457219889520669),(1516,1121530463204868153),(1517,10738704523),(1518,106114483200145),(1519,5111761487557965824537955056091168),(1521,66498742218954119836795020),(1522,136902151151773),(1523,123708816728209),(1524,279807092790503867725377699857),(1525,75566276427611317466275994),(1527,14429716615),(1528,4612208486017445355549),(1529,5132068671381004119130669063749806),(1531,100957333602311148436799560),(1534,5132068670473793245585633315274926),(1536,76171514199766513722564816),(1538,136903694557337),(1541,76473782561672416254722225),(1542,1135044011536949417),(1543,9335178535359059812509),(1544,14497276039),(1545,9298253519816232632522),(1548,76473561115164140616687776),(1549,15101255833),(1550,14430109903),(1551,1445724207648178236),(1552,1085473625619144864),(1553,13577366650333239771216),(1554,134154915856568),(1557,34155991687204313848217632),(1561,544757697290793403921059741836),(1563,118761685926041),(1564,9335079443521531822237),(1566,14020088509751939129436),(1569,8929206035155875692742),(1572,1085473625686147217),(1573,1121527164267323593),(1574,15772377263),(1575,1121529913046163637),(1578,133606502392010),(1580,1117024664621359281),(1584,37783211944482009621430304),(1585,16309428443),(1587,1121530462734844057),(1589,1126029114224631947),(1591,76473192009122789901680778),(1592,1139516821147566234),(1593,29319808829428677921341469),(1594,1135043461982617789),(1595,118761685434503),(1597,9224462010780346433682),(1598,103916332540050),(1603,1013430876867567776),(1604,72846193360509896198996128),(1606,1089990971021205705),(1610,1058460275534569670),(1611,1071984269831028904),(1612,9335178535360469369037),(1613,106115489988765),(1614,5111783787106199801156788100366530),(1615,125358755668118),(1616,136352327458880),(1617,9187505488733838868674),(1619,1925339),(1620,1121502421899804825),(1624,34155991763778153507848224),(1628,11806479192865622065184),(1631,75264192578193144828993710),(1632,1139539913106481325),(1633,1139547609687875765),(1634,9224462011331243311274),(1635,1135044011537080521),(1637,1228833),(1638,1139539913106366621),(1639,2072811),(1643,11621863147636018077725),(1644,5050854819189338533401534304747552),(1646,309514329630174497402702397472),(1647,16980467887),(1648,70424098393610353373347857),(1650,9187550532977188077742),(1653,116009685147786),(1654,106115422855313),(1655,14429667463),(1657,86322065752118),(1658,4612122915974116933661),(1661,133606435012778),(1662,113261375782966),(1664,309514329630138468605683433504),(1666,589330188904010248930930598026),(1671,309519165923712737481087778833),(1672,4464548965583463874585),(1674,8412728729037172129949),(1677,1126002723327918234),(1678,98967590600758),(1679,29319808829438023770046493),(1680,8412584591307564245127),(1681,132502896590993),(1683,981904030141407378),(1684,1139540462862303419),(1686,15100780698),(1687,15101026461),(1688,71939720325195463810138250),(1689,1589821252104241226),(1690,29319845736440270149992480),(1691,102814740168758),(1693,1982551),(1695,1094478076094660755),(1696,106115221594269),(1697,869298643206905910),(1698,702630267856855094),(1699,106115221553297),(1700,113253321924625),(1701,10268844167),(1702,869298644482064438),(1704,869296444452053046),(1705,76472970792327787375550618),(1708,134706416214162),(1711,619038936495050464976245538954),(1712,19647258443765338347929626),(1713,9298023808193931870364),(1714,9261233907786281304210),(1715,8265109701964690702432),(1717,9224466535823135162514),(1718,8634058125027579388042),(1720,8781704123664878059675),(1722,1094498968963571893),(1723,8966135553749580988562),(1724,9224462010780681977995),(1726,8781523973630522900614),(1727,13893132463),(1728,37782879758955350617096239),(1729,1071980969417097350),(1730,87971467542667),(1732,14429716627),(1733,11806208973588706598929),(1734,73148092629886893682802834),(1735,118210050654355),(1736,118207634554904),(1737,124259244040358),(1738,73450656243293413999018188),(1739,1017931727178678406),(1740,626473226745148367570164220060),(1742,309519165923789295375412863002),(1745,16980467919),(1746,15369691343),(1747,96718234826095207838384153),(1749,1008885487811289135),(1751,837768498281513018),(1752,120409141239978),(1754,139102919409821),(1758,120409074057386),(1759,11812593834),(1760,71939498793112749145948328),(1761,6936818043812565958802),(1762,1126003273486409867),(1767,864793943195304000),(1768,8781668110263102259334),(1772,995415378779332754),(1774,130854300278953),(1775,1080977169931051089),(1776,1135026963334570077),(1777,1008891537675518010),(1778,15100747926),(1779,113811266068650),(1780,9150566928848098377817),(1782,12322906976431257542726),(1783,118208238690451),(1784,8301958174457740894356),(1785,75566497788544600430035082),(1786,14429937811),(1787,986406528444915883),(1788,9187505475537685807239),(1790,79170139242543),(1791,113259361779759),(1792,981897978128842799),(1793,120410953179271),(1796,76170628652458287555674268),(1797,1139547611231781052),(1799,13893189830),(1801,76473561182725831608721580),(1806,9298172442926029996188),(1807,1121502421899878560),(1810,8412728724089973784721),(1811,103915661418669),(1814,12987016787981905813536),(1817,1053944571010342955),(1818,136905372827824),(1821,9187577554575019221164),(1822,12765628834750780792858),(1826,131957033476281),(1829,8966144560948835467414),(1832,1080981022584717456),(1835,8302021236950171861131),(1836,129204428857483),(1841,136904834940982),(1842,2048175),(1843,1085473625149415478),(1844,1080977166776803382),(1845,869293696008462390),(1846,564568668109031520007813087392),(1847,68917073721255315042222240),(1848,4624946526731039330177480918401192),(1849,12987016787981637378080),(1850,84122774093878),(1851,1008925627905581208),(1852,1925307),(1855,76171551124784806201032882),(1856,37783211921949165929889821),(1857,11208491143),(1858,136905372442797),(1860,37782916841612276182507549),(1861,15033172055),(1862,132507124932784),(1864,309519165923789311319203905565),(1865,13356005721448725102634),(1866,7084252339176946802713),(1867,9224439510927440191642),(1870,14698422429),(1878,309519165923789311318398599185),(1879,13355924648408021327914),(1883,68917073748281861346967709),(1884,124806650757288),(1885,1026919682631073959),(1889,1116961434917298230),(1890,869293696008462448),(1891,309519165923789313519502458912),(1892,37783101309053563100954672),(1897,136903225057464),(1899,75264044999732556069077149),(1900,136905573728425),(1901,1013416031379914905),(1902,1094495120404078731),(1904,54408008319310178454085665),(1905,9003105611335123452051),(1906,1053941280395296874),(1907,1026919682631098536),(1908,927840490828922958),(1909,7600716163088030679087),(1911,136905574195384),(1912,1139516821147631786),(1915,8265123242997524987979),(1916,837748700830187567),(1917,80273610948723),(1918,1089996466230231208),(1919,1008905284121591904),(1920,16107044951),(1923,1121528813534380079),(1925,16175194158),(1928,702645114417979425),(1932,106115489988753),(1933,8264974609920868843616),(1934,1008919575893114927),(1935,11806425149670160719904),(1936,10201260056),(1937,16711983320),(1938,113807104753718),(1939,869298093920878737),(1940,1135044561695826115),(1943,15101075610),(1944,87971266240647),(1948,75264635291046463315312792),(1950,12550643857),(1952,5132068672589708609348208655040669),(1954,16779141295),(1958,1121529912375124149),(1959,71939720181062680058085511),(1960,14020088509750865256508),(1961,87971467567251),(1965,279807093454708262015361998880),(1966,9298239962829606625341),(1967,279803768724178326555694850080),(1968,927827288299634705),(1969,927827294809350172),(1971,16644276252),(1972,136905372663992),(1973,15973810371),(1974,13825138766),(1975,792357796324418850233786949664),(1980,37783396411922195417628704),(1981,8154420235271450837128),(1984,1134986279256711215),(1985,1135020365459718191),(1987,810742502202245148),(1989,1080962878159519856),(1991,9298212975316300472413),(1994,1139547611097333965),(1995,8892402627795620307104),(1997,1026919682966642856),(1998,58337533795946528882434106),(2001,16644784218),(2002,76473782561672416254763189),(2003,8855491099955487432747),(2004,16913465468),(2005,8855364976073895190575),(2006,136351924568119),(2007,16644522042),(2010,8855301930079440609313),(2011,16644964464),(2012,981883686357368922),(2015,106115489964177),(2019,139101174341777),(2020,9298086840441269624910),(2021,1121502421430018193),(2022,10537345171),(2024,7600761203479598972961),(2025,8855139800492855271457),(2033,9150593986187239162008),(2035,136349106462736),(2037,9298212957725321977899),(2039,118761685901462),(2041,5132063721434420260055488195133590),(2042,869298094524932263),(2043,1026940026482229455),(2046,8855401009271242760281),(2048,12953297035),(2050,53198934889711963091337350),(2053,10537279627),(2054,14429986969),(2055,114363102445743),(2058,1080977167783157777),(2059,1053939631262097546),(2062,8264848490437457002592),(2063,1020120928945470868044624134224),(2064,8043618171438351753274),(2065,1957934),(2066,2048046),(2067,15973605571),(2070,279806791223248854758038175773),(2078,100949475383920686996774982),(2079,932341339932147846),(2085,5132029044302060292531397067882630),(2086,1126033512673271955),(2088,47153494035810483368894497),(2092,136904567431383),(2093,13577312604388730609711),(2094,14497276099),(2096,623997044361407779714067169424),(2106,309519165923708233881460408337),(2108,14429659281),(2109,702640711069343769),(2112,114852565058373786924490781),(2114,136904567160984),(2118,1445714861195280458),(2119,123709823844505),(2124,123709823844545),(2125,1080966725309087856),(2126,68917073725754515951714461),(2127,1013427576855789702),(2134,15100747911),(2135,137455262523578),(2140,136353267449903),(2142,623968930305139101836910133274),(2143,6862891440529069260833),(2148,5111761502066994175337067939487770),(2149,856730678146176996341057290266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee40f815d0029 0x40a359c2cd110d 0x84461946cf8cba 0x31d41ac42138426) (w 0x3ee41288e008da3 0x1b4c15082208db3 0x38c41487770dfa 0x50c5ed89bf104e)) (q (w 0x198400e8def04da 0x78c1698e9d02c6 0x22341288ef88543 0xd642d581d11b5e) (w 0x95c3d846e3843a 0xcac4468daf00e6 0x41346b546e98632 0x188431181430082))) (q (q (w 0x1ba457986e3201a 0x147413e46218d0e 0x24e403c451d998a 0x191c0858c710472) (w 0x3fca11cc6e90b1e 0x4ec4c789050c46 0x405c6d882ed0002 0x1e5c0b481710472)) (q (w 0x1ba434685ab0a3a 0x1ec211cc041043a 0x1476446807302da 0x36c466280011981) (w 0x1a340208f9b154a 0x1b8e3468b7c8b57 0x16aa11cc51d0472 0x3e7228ec35903a2)))) (q (q (q (w 0x223403987b11f7e 0x188460545ab8dd2 0x16745528c210e66 0x14741ac87ef03a2) (w 0x163c11c85ab0d1a 0x30426242398dd2 0x42c775851d828a 0x46608c80eb020e)) (q (w 0x1e743d086931df9 0x191c10e81191f7e 0x102c29f89188233 0x1d2c5208ab5080a) (w 0x3e1c29184ef099e 0xe0c0d380e301f2 0x50c1dd8935070a 0x1cc36c87c11d8a))) (q (q (w 0x69c475892714c2 0x3bfa08cc22b0232 0x3b24071840b1e5e 0xc5c7c384ef0c6e) (w 0x5b4115811905e2 0x211c7728ee91d8a 0xe1612b86d904a2 0x36bc5e982a11f0d)) (q (w 0x8ac36c83bb070a 0x3b942db8ee90c8e 0x94412b88471d8a 0x29041fc8ab48543) (w 0x292418087091526 0x50c071810f1b5e 0x16dc1508e9d1f0e 0x3b140b6822b1dca))))) (q (q (q (q (w 0x94412b88471dd2 0x1cc3e08b950543 0xb4c11c86471dd2 0xac448988e68473) (w 0x4533814902e2 0x67c1158db10232 0x198408185990412 0x1e432f80171272)) (q (w 0x84412881a50c8e 0x88208cc8ed04a6 0x1e1c02e86fd035e 0x5c4737405d83c6) (w 0x101447184a9174a 0x464446805d156a 0x8ac45e88ed11ea 0x40c2cc8201034e))) (q (q (w 0x197c00b89390cc2 0x9440d2864700f2 0x39ba08cc2530422 0x238c56a84a9174a) (w 0x1ea20d7c4051bbe 0x36c436c8a670056 0x6bc55a805d0f62 0x1cc3db87c30f96)) (q (w 0x40c00b89390232 0x8ac33080790cbe 0x82410081a7033e 0x16640d286470422) (w 0x5a015c25104a6 0x85432f805d942e 0xac0d286470412 0x23d40ac8eac8057)))) (q (q (q (w 0x1ee447387db11da 0x12c44d78b7b0b32 0x96412b84950952 0x7a40ea81c903a2) (w 0xa2c31641198456 0x5dc03183250272 0x1ff4272869108a6 0xaec357852d11ca)) (q (w 0x8065f28fd0835f 0x23d43c289ab035d 0x8045bf85f51622 0x328c13188ef11ce) (w 0x3bbc2bb8495069e 0x19143b78f4d13de 0x40c08c8ee9057a 0x23ac43889e10cc2))) (q (q (w 0xac115821d117a 0x6be5f288008233 0x35d43488277164d 0x13e427581af08a6) (w 0x203a0d7c4e516fe 0x6bc3f6814f17ca 0x6be32282bd13de 0x27ac3308be51a89)) (q (w 0x26ac29581af0206 0x102c5888cb10f0a 0x3d345bf84950aee 0x3f4c01441af8ede) (w 0x40c18989ef1136 0x2f940b6866106b2 0x87413181af10fe 0x68408c802b0456)))))) (q (q (q (q (q (w 0x6be7a68645057a 0x15f40d78b7f0be9 0x367443441af8ede 0x33cc69b8fa90fe6) (w 0x38c2fa89931f6e 0x50c5bf825d17de 0x260403c87af02da 0x6be08c8073035e)) (q (w 0x3ea454184ef1f45 0x3edc3f9886915f2 0x34dc40b85f51326 0x3045bf825d05aa) (w 0x265443787af01c6 0x1e479781711602 0x8060d489811242 0x2fbc1898a6d0bb5))) (q (q (w 0x2f940b6814306b2 0x2dfc2fa82bd069e 0x8263b78f4d0342 0xbf456b83131405) (w 0x3cbc580899518ce 0x5b4437887706b2 0x824081866117ca 0x3d341db857d04c6)) (q (w 0x80415e86450ede 0x8740d081a9035e 0x6be08c80730056 0x35c0b684a916f1) (w 0x95c75c82391dfe 0x12a40f442098056 0xac10487c10f7e 0x40c08c807900e6)))) (q (q (q (w 0x8260d786470cc2 0x1e6c29888f10d41 0x16dc3c2877f1356 0x1f0c31a87cb156a) (w 0x19fc5bd8ddf0b32 0x74412c8b7f092a 0x8ac3e081e903aa 0x46403c80730056)) (q (w 0x46610481af0c8e 0x45bf811b0541 0x95c75c823901ae 0x198403c81030232) (w 0x46601581af0c8e 0x101443b814f1961 0xedc5778495069e 0x1b3402586810aee))) (q (q (w 0x1f4c04a8817052e 0x50c5f7814506b2 0x5b480687f310fe 0xaf43d78d4104ba) (w 0x21c432380730342 0x4cc69d865f0206 0x4661158119002e 0x120425482b911f1)) (q (w 0x114c00b411b8302 0x8263488016835f 0x5a108c275002d 0x18ac00b42218c92) (w 0x96631480168473 0x5a13ac62d002d 0x18bc00b428b8c62 0xae634780168543))))) (q (q (q (q (w 0x116a1a7c549002d 0x260c00b43858c16 0x114e305854a87f3 0x5a22dc625002d) (w 0x182c13e44cf8c3e 0x117e305845e84fb 0x5a2a4c687002d 0x113400b454b8c82)) (q (w 0x11462288016889b 0x5a230c60b08c1 0x115c00b445988b2 0x163e311801688af) (w 0x5a2d5c60b0d35 0x9e400b461f8c86 0x1886559801684f3 0x5a311c60b15ed))) (q (q (w 0x2cfc00b45ff8bfe 0x18a65cd80168c4b 0x5a315cb41002d 0x2dcc00b462d9376) (w 0x18c63058c428c5f 0x5a320cb69002d 0x232c00b45298a52 0x191646680168c87)) (q (w 0x5a324c955002d 0x18fc00b467f976e 0x1a1e5c880168c7f 0x5a347cba9002d) (w 0x252c00b469198aa 0x1a6e37280168d27 0x3232350c60b198d 0x182c1b946d98c16)))) (q (q (q (w 0x1b965af801686e7 0x5a374cd77002d 0x313c00b46f39826 0x1bf63058d8c8deb) (w 0x27ea381c60b1af1 0x34fc00b47098c16 0xce619c80168e1b 0x5a387ce7f002d)) (q (w 0xa6400b471796b6 0x1ca670580168533 0x5a2d2c60b0b49 0x182c606472f9e52) (w 0x1cce5bd80168e63 0x5a3a0cd6b002d 0xeb400b47439dba 0x1d367258016875b))) (q (q (w 0x5a3afcee3002d 0xaa400b477b920a 0x1e1667d80168553 0x5a1dec3bd002d) (w 0x273400b479796ba 0x194e32980168f43 0x11723d3c60b20c1 0x413400b445d8c16)) (q (w 0x4ce30581328f57 0x5a000c001002d 0x3cc00b47898f12 0x1eb64ee801681e7) (w 0x5a3ddcd95002d 0x2f1c00b47c1a15e 0x17062e080168f8f 0x12209ec60b0279))))))) (q (q (q (q (q (q (w 0x182c2ce40498c16 0x16862d080168b3b 0x5a183c307002d 0x3d3400b47cb944e) (w 0x1f3e3058d588f9b 0xa8a3b7c76f002d 0x9bc00b42a38c16 0xaae155801684df)) (q (w 0x31ea3b1c763002d 0x182c42f47d18c16 0x1f7650380168faf 0x5a10cc219002d) (w 0x298c00b409b8136 0x98613080168fc7 0x5a351c6a3002d 0x3ac00b46d78dae))) (q (q (w 0x21e043801681d7 0x136a16fc2df002d 0x182c59d44db8c16 0x1fbe57480168fd7) (w 0x5a06bc0d7002d 0x1e4c00b480196e2 0x111e22380168f27 0x5a0f6c1ed002d)) (q (w 0x318c00b463d8c7a 0x6e60dc8016901f 0x5a06fc0df002d 0x19b400b406580ca) (w 0x96e12d80168cdb 0x5a252c4a5002d 0x9dc00b407180e2 0x1ab6356801684ef)))) (q (q (q (w 0x5a0d5c60b0355 0x118c00b44d989b2 0x1346268801688c7 0x5a21bc437002d) (w 0x182c1e2438f871e 0x17d62fa8016878b 0x5a305c633002d 0x2a6c0be40178402)) (q (w 0x1465188608403 0x224a319c00b0026 0x200a40ec02d173a 0xa45e981491bde) (w 0x6e4168812f1126 0x20742f78e650b26 0x3592414c7c71726 0x1435f82e5004e))) (q (q (w 0x472013c5ef0182 0x6440c9824d1de2 0x17ac083810b044a 0x3ae2172c4d503ea) (w 0x346c2f587470b0e 0x13560fa869705ca 0x31c426a8a8d0239 0x47601381f505ca)) (q (w 0x17941268e8d0fd1 0x67c52641f5823a 0x3a34152849685cb 0x3cc09985e5049a) (w 0x4740fa8a1305ca 0xcdc2f2824d1d1a 0x1bf4381866881e7 0x7d608e8df70d32))))) (q (q (q (q (w 0xe3a152c133047d 0x417429e85410f4e 0x2c3c2548ba51e46 0xe846f642e582e2) (w 0x2d4c39a801b066f 0x221429785b70ea6 0x21c443a887f10fa 0x197c436881510ee)) (q (w 0x52408e81f51486 0x50c0b688e302c6 0x3cc29c82a505ca 0x28fc2c041f5847e) (w 0xe546be8da5015a 0x114c0b68c4b0e62 0x17c40a18f2f017e 0x7d46bf81470fc6))) (q (q (w 0x9c0798539054a 0x197c69b40f3823a 0x6720fac0f3004e 0x64c2fa86f50e5e) (w 0xb8c6df42a585a2 0x64c1b68adb0aa6 0x7d416886e7054a 0x47407981070216)) (q (w 0x13bc17f42a5804e 0x3bc411c89bf0c6a 0x426c15280ef0322 0x209c0fa82d10dce) (w 0x282c0c98761207e 0x38c083810b1316 0x3be013811d01e6 0x3ce013842f1a6d)))) (q (q (q (w 0x2ca08ec1af1be5 0x34c23c8129052a 0x1c3422b848f0142 0x28605f8d8f04f2) (w 0x9c2178a81102d 0x2ab443f402781e6 0x1c540ed879b0f1a 0x221443b834909d6)) (q (w 0x10bc435887d10ea 0x50c0a48a0d0176 0x3bc346869705a2 0x28e4115869901e6) (w 0x2ce0138e650d7a 0x12a45568e6304fd 0x13bc38a88830f36 0x22143f98349136e))) (q (q (w 0x197c435887d10ea 0x283405d80b31a5a 0x1a5c54c81430292 0x1a64077868d05a2) (w 0x1af40798a390456 0x2ce01381f31cca 0x2c3c5638eef0265 0x1f3c35e8a3901de)) (q (w 0x370c1438e6505a2 0x2cc17882e70016 0x34e079802703e6 0x1ebc41e808b10e1) (w 0x13ac3f9900b158e 0x21d444288770612 0x21b440a886b10fa 0x50c0a480ef05a6)))))) (q (q (q (q (q (w 0x1af451c868d0d32 0x3994168869708a6 0x3cc05982f11b86 0x34c01381f30016) (w 0x9e73282d10cbe 0x3b4277830107b9 0x1a5422a8d5e8117 0x335c3ca40b38212)) (q (w 0x3be04888d881a7 0x9c4712838f190d 0x8ac01f90bd0102 0x387458d80e31532) (w 0x50c025804f1586 0x1d6c3fd880315f2 0x41ec156815b100a 0x9c85f80ef029a))) (q (q (w 0x30405d80bf0292 0x3ce32d896e81df 0x2bc094c37720ba 0x55c0ad80151062) (w 0x3040778bdb1b22 0x5140a485ef017e 0x306c04840af8292 0x40fc0298de681df)) (q (w 0x15243a041db956e 0x1f40d5844083e7 0x2f241e783cd0db2 0x403c49681db107a) (w 0xc2f78395156e 0x28b409941ab8016 0x9c655b860083eb 0x3b417b84ed12bd)))) (q (q (q (w 0xa9635e8d82852b 0xb8e2fc83a50bed 0x1a2c43a865f0a91 0xb9e2e9833085cb) (w 0x1fca17fc15b0719 0x4072173cd1d05ce 0x40f4438433197de 0x1fca1d2c87d10fe)) (q (w 0x152404e814f0cbe 0x1524300900d0a4e 0x2fbc40b43dd8d1a 0x5643d78def2016) (w 0x216c099442f8292 0x110619681170a92 0xf74220842f0c01 0x1fc21eec5490d1a))) (q (q (w 0x10be8058d4b1cea 0xbfc0aa87af0fe6 0x5241ee886b02ba 0x7742ce43dd8a4e) (w 0x18d430686ff1d26 0x30f4178886b0883 0x21f42db8aad2102 0x1a645de887f16fa)) (q (w 0xfbc4a8851f110a 0x1e9443d886f1946 0x1e6c3ab8a410ea6 0x1f4c0a7852d0eaa) (w 0x125427287f30962 0x3aba23cc4a910ee 0x185473280b10d4e 0xeec00d8d350742))))) (q (q (q (q (w 0x21b440a887d074a 0x14b43a987a50e6a 0x21fc438840b092a 0x2ef44e486e30037) (w 0x11e4283868d10ea 0xfbc1f18877029e 0x12c465184a90fa6 0x21ec437895109ca)) (q (w 0x1e32058c1330fe6 0x25f21d2c30909f2 0x11e6346831917e6 0x2a3c13e868d17f9) (w 0x21bc6518e791986 0x2724438449790f6 0xf94355887f0976 0x12225dc5cd07d6))) (q (q (w 0x1ac433a839b036e 0x125c1908d1d0976 0x9f440b847910d6 0x125454783c91cf2) (w 0x1a34254887701fe 0x21ec4378ca31986 0x125e175887e88f3 0x21ac4e98f1f0456)) (q (w 0x1d7438e82f10632 0x272400d44bb8a5a 0x17242e683eb07ca 0x21d427684bb1a52) (w 0x2c424a868d08f2 0x21bc651802701fe 0x12a443b814f10f6 0x6e3f984b10fa6)))) (q (q (q (w 0x3d4306828310e1 0x39e443e8453187a 0x16dc2208c3c8163 0x21d434c8ca710fa) (w 0x3fc26e886b0162 0x2c5408c886a8163 0x3fc43f83a505d6 0x21ec4378ca3004e)) (q (w 0x21dc0a7801b110a 0x1fcc25887d30952 0x21ac3988d4c8507 0x1e6c14184dd0162) (w 0x1d5438e87a51482 0x1abc3ae87530eae 0x53c00d888509f2 0x128c25487d310ee))) (q (q (w 0x3fc3f984950962 0x2c84435401b804e 0x2c60a5814d0f5e 0x2a9a00dc01b0265) (w 0x221409984530b9a 0x274473988708507 0x1c6c43a80e31356 0x8c478f8c731ac2)) (q (w 0x12540aa828310fe 0x221443487f305ee 0xa0e07f801b1c66 0x21dc220c4a90265) (w 0xdca141c28308f3 0xdce1c0837b0952 0x21d44d580ed0e15 0x21c41e3887f1ce6)))))))) (q (q (q (q (q (q (q (w 0xe5c2d78345132e 0x1ac4199820b0cea 0xcfc24a8a950d6e 0x1a240aa81330b92) (w 0x82e43487f305ee 0x2ecc1158231092d 0x21dc099820b09ca 0x21ec07f828306e6)) (q (w 0x1fcc17b849510de 0x82e442801b10d2 0x1fcc276885710e9 0x21c481682e48507) (w 0xbac43f84491cca 0x4cc1418bb30456 0x1fcc17b849502aa 0x21f41c0801b10d2))) (q (q (w 0x2214105847919be 0x21ec65181328417 0x3a450a428390de 0xb641188235155a) (w 0x21fc369879b05ae 0x1d743aa86390c22 0x1abc63081c3074a 0x13e45b18cf50266)) (q (w 0xbdc24a887902aa 0x82c00d88690fe6 0x3f8a105c4790506 0x2a74380428386f6) (w 0xcce3d2868b0cd6 0xbc40718e970d6d 0xccc30b82d705ba 0x39cc3ae87530da6)))) (q (q (q (w 0x3fc07a8e3310e2 0x21ec3c088570d16 0x21f4434849510de 0xc0474842d788a6) (w 0x21a424a82d7110a 0x110443b814f0036 0x21ec4378ca30fe6 0x21f409984ad0946)) (q (w 0xbac1268a2c85af 0x3fdc43842eb94b2 0x21fc16b8875205a 0x21a443e845305d6) (w 0x110443b814f0036 0x21ec4378ca30fe6 0x82c43581330946 0x7741dc85ae8417))) (q (q (w 0x1b4c4dc82dd0ed2 0x1864296875d0ea6 0xb5e0768d1f09da 0x337c16b84db10e9) (w 0x21a424a86890b92 0x110443b814f0036 0x21bc0998ca30fe6 0x21d216bc20b10f6)) (q (w 0x26e43cd85c7194e 0x1d743a987550da6 0x82c16b88850d5e 0x21a43f98495029e) (w 0x6e22088770036 0x6c3e984b10265 0x1bbc57c88168037 0x1f4c3d78d4b0417))))) (q (q (q (q (w 0xb7635c87ae85af 0x16ca00dc01b0d9d 0x1b3a175c17102d6 0x2f8a199c1330952) (w 0x34b219fc38707da 0x304367434581f6 0xe5e6a18f1886e7 0xe960ad886b1f96)) (q (w 0x21da220c1491951 0x30e44e587f3029e 0x205a23cc86f10f6 0xa765f7829d2016) (w 0x12ee5f284979302 0x1fcc196835b1cd6 0x5640a7886b0f5e 0x260226ac14902b6))) (q (q (w 0x1ebc2eb831b048e 0x1fcc0a6814b10d6 0x11e426a88770a2a 0x11e6437887b0fa6) (w 0x351c1ac83271cd5 0x212226acfc71aa2 0xcac4f4835b0056 0xe459e802b9a3a)) (q (w 0x1ebc0a988770586 0x524437887b09aa 0xb7443b403988f2 0x21bc43d815502a2) (w 0xb7401c886a85bb 0x31dc679403988f2 0x40c4d180bb095e 0x2d6416288830cb2)))) (q (q (q (w 0x11e40a4815d10d6 0x21dc43d886f1872 0x12be01c87f30a2a 0x36140b980a9102d) (w 0x2a48058e748153 0x2a6437887b1872 0x3cc405c812102e5 0x21ec4378c390152)) (q (w 0x4860928f308153 0x4fc040805b1ce9 0x2a44a8812119e6 0x21ec4378c39006a) (w 0xe43f984af0f5e 0x51201ac14908f2 0x52421740399cea 0xb7426a886a80b7))) (q (q (w 0x16e0a4805b0fe6 0xc445908acd1301 0x53c43588770bae 0x21bc43d87f3029a) (w 0x2a602d87d3006a 0x4e434483f30bb1 0xa4c14886b50d76 0x2d6478c8c491cd6)) (q (w 0x18b2090c32d1f8e 0x1e7c199846d077a 0x2f9c2df85bb014a 0x484435815b10ee) (w 0xd40a4886f10f6 0x16e054805b0fa6 0x19e414980d50ced 0xcb453c8c191be2)))))) (q (q (q (q (q (w 0x273c1c285488153 0x216c0ba8d5105ce 0xcb408b886f0fa6 0x3561c0837b03a2) (w 0x3540ac80a910ed 0x16c3d780350292 0x2a61968c9b16b2 0x2c2453c8acb1831)) (q (w 0xf744e740d5865a 0x21dc0ac87d31aa2 0x2d6464d80a901aa 0x524437887b065a) (w 0x2a602d87af006a 0x21dc3e989fd0c11 0x2a4435815d02ae 0x2122054c05b0f5e))) (q (q (w 0x3b6c0e280d58c8e 0x15244e78d511a3a 0xcbc847801b167a 0x5443e9887710d6) (w 0x2a43f9814b02a6 0x21ec01a805b0f5e 0x1f4a01ac14910de 0x1fcc5d280b113fa)) (q (w 0x1f4c0a4803880b7 0x2a63f98877029e 0x344735865d0f99 0x21404081031302) (w 0x2a402f900d028a 0x53c3e981530f5e 0x5243f9805b10ee 0x19745c980ca8153)))) (q (q (q (w 0x40340a181031a6e 0x82c01a824b1092 0x2602058c1491a96 0x1ebc058844120f2) (w 0x1fcc0a787d302a6 0x1ebc054841b10e2 0x1fcc02d887702a6 0x4cc00d868080b7)) (q (w 0x21a407690c91726 0x21241ac8d4d052e 0x95c735824b1aa2 0x1fcc01a825d04a2) (w 0x5246a5820b10ea 0x110480689808153 0x5f443b84f90152 0xd4442886f10f6))) (q (q (w 0x12844c040a98fe6 0x21dc2dd853d05fa 0x21ec05487d3029e 0x2a63f9814910de) (w 0x1f4c43b8b37211d 0x2a43d7814b02a6 0x16c3f9886f10f6 0x53c0a982d680b7)) (q (w 0xd40a488770a3e 0x2602054c7f300b6 0x11bc23d8c370676 0x21bc1828b37070e) (w 0x27f45d240b190f6 0x2c6054805b0162 0x21a4076861b2191 0x97412580c51092))))) (q (q (q (q (w 0xfbc3e984e510de 0x2e94199800110ea 0xd402d84fd0362 0x1fcc05480b10292) (w 0x21ec1c083f107aa 0x2a402d814910de 0x2b5c02c8606818b 0x387c2188d4d1a3a)) (q (w 0x16c437887b11ee 0x2bac06280b10152 0x2602065cf190292 0x148c5da8657071e) (w 0x16c01a886f10f6 0x32c44180c50152 0x10c401b41218292 0x48201bcad709f6))) (q (q (w 0x32c16780370362 0x21bc43d835d15d6 0x2a402d80350292 0x5a01bc0c50162) (w 0x1dc05485270266 0xdc12588491cd6 0x2b5c0018606802f 0x46c0f38431213e)) (q (w 0xdc735801711ee 0x21bc43d80b1018a 0x5e054805b0292 0x4b41da90ad0079) (w 0xc7c25e82c50a82 0xdc60d8980806f 0x5c3d7814b0fa6 0x5243f9805b0152)))) (q (q (q (w 0x40c32e8b92802f 0x1ec76489a710fa 0x11f420284e50456 0x10d443f817d1c12) (w 0x221418489fd0a82 0x5343e9886f0402 0x5443d78149006a 0x5c435815510ee)) (q (w 0x2c3a01bc87b0fe6 0x3dec73a807f0096 0x8044fe8e0902fa 0x5343e9887b10de) (w 0x5443d78149006a 0x5c435815510ee 0x379201bc0370fe6 0x5343e98037019e))) (q (q (w 0x5c435815510ee 0x2e4c43e40378fe6 0x38c32e8637007b 0x10d4081887f16da) (w 0x11d42378bb5186e 0x21d40be84e50612 0x80458d8871110a 0x21dc0a4803510de)) (q (w 0x5443d7887b02aa 0x5c435814d0fa6 0x3445a5405b8fe6 0x8040a4805b1c12) (w 0x1ebc437815510ee 0x5343e9887b02a2 0xd43f9801710d6 0x25440708e2480b7))))))) (q (q (q (q (q (q (w 0x5f401b805b1656 0x54443b87d30f5e 0x5c4358155029a 0x524437887b0fe6) (w 0x52401c8241002f 0xe61358274806f 0x52402dcb351301 0x5c43d886f05aa)) (q (w 0x21ec75b898080f7 0x33ca054c01710de 0x2604250833f04da 0x387c054885d0a7e) (w 0x52464d8d43062e 0x1ebc1a2815710d6 0x21bc00b80370fa6 0xe8c4c040a990f6))) (q (q (w 0x914424807310e2 0x2bcc62c8d430392 0x2a473380170292 0x1ec3d7815710d6) (w 0x352058c0370fa6 0x34541098d1d048a 0x12e476b84b3146a 0x55c43580a90162)) (q (w 0x21bc43d807b0f5e 0xdc3e980170292 0x2a6350909c80f7 0x150c68a85830e11) (w 0x3e6c437805d0152 0x2b8468e821510f6 0x52401a801700f6 0x30f41d982668163)))) (q (q (q (w 0x1dfc2728d150f36 0x21f42028ab50a7a 0x150411588850162 0x21bc00b8149006a) (w 0x21fa058c07b10f6 0x21ec29e80b1096a 0x1ec00b814910de 0x2bcc0938f2e8163)) (q (w 0x14f43d7815710d6 0x21bc43d80b11432 0xdc3e980170292 0x44c040b180f6) (w 0x3454280841d0cae 0x21bc43d853d0a82 0x1ec44180170292 0x326c70f8d42818b))) (q (q (w 0x28643d7815710d6 0x5c0a4886f10f6 0x2c406280370fa6 0xe9424b407b80f6) (w 0x5240ac87af1cd6 0x1ec43b815b10d6 0x1ee00b80370fa6 0x2862058c3251935)) (q (w 0x56c3d788770666 0x5c437887b02ae 0x15a062c0370fa6 0x5c1928359057a) (w 0x1ec062886b0292 0x21ac25d87ae80af 0x52443b815b02b2 0x1ec01b87d3002e))))) (q (q (q (q (w 0x5c25d807a818b 0xae47a740cb8292 0x1afc40b8d2f132a 0x15c0a485ef17b6) (w 0x9d2067c017018a 0xff46a440d18d52 0x177c14586030b3e 0xeac6ec80d10572)) (q (w 0x39c44d98e6f076e 0x143c0678849075e 0x1ebc05580691a2a 0xa4c1488df10196) (w 0xc945f28d41050e 0x5c0a4886f10f6 0x1ec0d281a1006e 0x16a034c0c500ae))) (q (q (w 0x21ac0ab87af05aa 0x21bc43d80690157 0xdc3e980170292 0x21ec0554069818a) (w 0x1f4c00b814910de 0x1a405880c5006e 0x266201bc07b002e 0xdc034c0fb0412)) (q (w 0x5c0a4886f10f6 0x16a00bc0c500ae 0x21ec43782d502f2 0x5ec7368a78806f) (w 0x144c20e8e6e80af 0x15e0bd80571a2a 0x50c67980c11301 0x202dc165028a)))) (q (q (q (w 0x205a03dc9810266 0x2ae4bd8bdb1f9a 0xd72034c16500d1 0x2f944f38d211bf2) (w 0x343c039886b1092 0x3e4434869110fa 0x2f8c00b887b19e6 0x12dc43f8629110a)) (q (w 0x25ac21483eb07da 0x12f456984b312a2 0x3b5c20280370f5e 0x21ec437816500b6) (w 0x21f431d8c3c806f 0x182444284e50d22 0x143c25b806910ea 0x19f431a84b510fe))) (q (q (w 0x3b5c29e8d150766 0xdc43d816510de 0x2bf437985d500b6 0xdc304853d096a) (w 0x59443d886f00b6 0x2c429483d28163 0x345458683b30752 0x3b5c03480370a7a)) (q (w 0x21ec0b2886f00b6 0xccc30480a8806f 0x59402d8ed7006e 0x166a01bc86f10f6) (w 0x202dc5770afa 0xc5c07540698a02 0x3eba058c1770153 0x17842c940c5805a)))))) (q (q (q (q (q (w 0x1fec0a687d88197 0x29fc48440cf914a 0xd632f803481a3 0x207a06ac66100d5) (w 0x3866f7900b17de 0x9b40a2849f1061 0x2fc6b340eb8292 0x4860ad891e8237)) (q (w 0x19cc0908e951159 0x1fc0eb8d468243 0x2be450d8830824b 0x46c0a2412797de) (w 0x111c43d87ba8237 0x21bc43d85030a0e 0x1eac04b874c825b 0x4e610486e90a76))) (q (q (w 0x21ec09c81af1349 0x2c7c65187ba827f 0x21ec0d7820910de 0x21ec087813882ab) (w 0x2af4012857082e7 0x6bc43d874d075a 0x205c3a186ac82eb 0x14ec13c815502ea)) (q (w 0x824321887b0272 0x258a09cc13f02e6 0x205a09fc0c1035e 0x137c028813f0212) (w 0x4fe0d782090f12 0x318416c86350071 0x221400b88690602 0x1fcc35180e3021e)))) (q (q (q (w 0x8242828781171e 0x1d7436984e5035e 0x4fc55c88771ce6 0x1254438886f10f6) (w 0x65c4244039802e 0x31c43928e6510d6 0x4741dc874317ee 0x1494096810f0c42)) (q (w 0x82440a8879022e 0x1c7420584750902 0x39cc3a987350eba 0x21c44378ab910ee) (w 0x220c1cf8017092a 0x4fc01c837b095a 0x111c43e415590f6 0x221431083b91662))) (q (q (w 0x5543f9850b020a 0x1d4c3d281390a8a 0x21bc55c88771ce6 0xdec00b849510e2) (w 0x41601c887b027e 0x2214598834f10f9 0xca20aac87f0a8a 0x4b443e859703c6)) (q (w 0x4e42a2820902aa 0x21dc73987530f4a 0x1254438886f1572 0x21a443d813f002e) (w 0x205a082c87f020a 0x1a8c04a80c1021a 0xdec55f81050772 0x4fc0d7887f0072))))) (q (q (q (q (w 0x1ffa01cc80f10f6 0x4fc437887b12a2 0xe601c85ed0072 0xe4349856710c9) (w 0x1a740fa40398272 0x40a082c45310fe 0x21bc32e81331946 0xa04187412d90f6)) (q (w 0x3c7c58e8207038e 0x1c742058b8112e6 0x39cc3ab8a410eba 0x4fe19a88848273) (w 0xcb47398b3310d5 0x2ef435b887f05e2 0x146400b83e107ca 0x4fc4388db502ab))) (q (q (w 0xccc43b801b092a 0x22143458849025a 0x3d46a4413f8266 0x21fa0b9c84908a6) (w 0x14c4290840504ca 0x8bc1a4871b1356 0x3474178832d10d6 0x17246668a950d6e)) (q (w 0x5cc28c80170d12 0x5ce44288490702 0x21dc2058f9510fd 0x5d6202812d0666) (w 0xf0c0bbc45301e9 0x21c44e4812d0702 0x1b3c099840502ea 0x32542294175910a)))) (q (q (q (w 0xe0421080f5072a 0x5540fd85ae82f7 0x212434485c9199a 0xbc455741558a32) (w 0x3abc30b86150df6 0x55443e8e330776 0x5ec4388161026a 0x1d4c36989b90f4a)) (q (w 0x18c0ba85310eba 0x4cc25881730f5e 0x1254434813f10ea 0x21dc43d886f002e) (w 0x221428c88490666 0x4d6367812d0036 0x1d5c4358a4106ad 0x21e42058e730272))) (q (q (w 0x1a341698017102a 0x5dc4384139910a 0x21fc60786790272 0xdec43783811e82) (w 0xccc43b884910f6 0x17243678495022e 0x4d4191868d0d6e 0x4b4442801b0a32)) (q (w 0x10b46fe41178266 0x2c542e28871177a 0x2124096887f020a 0x19740818133022e) (w 0x15cc5f781ba820b 0x1f41a68cb10aee 0x5c20585e70456 0x2c742bb804880fb))))))))) (q (q (q (q (q (q (q (q (w 0xa7403f886b003e 0x1fe205801702c2 0x2c744358d431021 0x12542bb8e450b0a) (w 0x1fa09ac5f3002e 0xfb4424837b00fa 0xe6c0b087f080fb 0x6c21e807d1552)) (q (w 0x197408184b1025a 0x21dc1fb85f30266 0x1f624a81050666 0x84040801f0ae5) (w 0xdec031813502c2 0x6c03e8dfd0816 0x2124096833310ee 0x4cc32e81030962))) (q (q (w 0x3fda00fc5e7020a 0x40c096838110f6 0x1cc41cb40218cba 0x8ac119886b0f5e) (w 0x21f45208ab51152 0x102c739801f0eae 0x1254082802110e2 0xccc43b801b002e)) (q (w 0x4cc08b869d1092 0x57c4bd8cf2803f 0x862608283149e 0x33bc07d87d712c5) (w 0x18e00d80050182 0x114c2d285a300a9 0x121c40b856d00c2 0x290402d8147017e)))) (q (q (q (w 0x21c420685310eae 0x125422485ef1cca 0x841c08877002e 0x33cc199812d003e) (w 0x58c0b087af00c6 0x37bc40b401f8036 0x6c031801f17b6 0x130c0af80aa803f)) (q (w 0xdec199801b003e 0x207a00fc12d0702 0xa4c05a4021a0a2 0x9241218f69172e) (w 0x2bfc55d88b880ab 0x18e2778a2280c3 0x3b0c38e879904bd 0x18c5f8874f1372))) (q (q (w 0x1e6c045406389de 0x28a4159407d9372 0x1fe2a481a90fba 0x2ae79184b12109) (w 0x24c2082c4e51c59 0x198432d88fd0156 0x16dc7ad40ab90f6 0x197c03f411789d6)) (q (w 0x69c0d181a9154a 0x120a03fc0ab10f6 0x24ac24a83890816 0x15b447584eb0776) (w 0x242c493802d1e46 0x23f44988da5112e 0x196c16882090572 0x155c2aa865f0cc2))))) (q (q (q (q (w 0x68c03f884710f6 0x4b635e81a9034e 0x12541dd8d330a55 0x3c8c493840b09d6) (w 0xa645c988eb1216 0x23f44988da50886 0x197c330865b0566 0x211c43d855b0aaa)) (q (w 0x6a40d381a300fe 0x10e203fc92b025a 0xdfc3018e8d04ba 0x149c2ac85570706) (w 0xfdc2f080ab00fe 0x4b456740ab80fe 0x1fe05588eb00fe 0xd6a055cbc91ad9))) (q (q (w 0x4164498412d862e 0x21ec330865b11fa 0xe1a03fc07f1232 0x24b42298b2308a2) (w 0x15d41b68a8b14d6 0x258209ac07f0bda 0x221a09cc36d0bda 0x2a2030c06115fe)) (q (w 0x11fc29740a980fe 0x197c00b413f8f7e 0x33ac59180ac82ab 0xdb42f684890802) (w 0x5ce2d38f44815b 0x114c35f81ab0b55 0x12242258d7d008a 0x276404c80c1004e)))) (q (q (q (w 0x11603f85f106da 0x1a64358827d14bd 0x89c5378547158e 0x30c5d582030046) (w 0x423c0b881650276 0x11c421184250a7a 0xdb44ec846f08da 0x26402284610be2)) (q (w 0x5cc6b6404580fe 0x8c0128229148a 0x114484780c31756 0x2642f88045089a) (w 0xdb44ec846f08da 0xf64707404580fe 0x105c0b58bab0dca 0x1134237846d0a7a))) (q (q (w 0x1fc1b689d908a2 0x2764236872082e7 0x5ca0bac07f06da 0x5d40b580c3004a) (w 0xdb44ec844d0132 0x365c061417380fe 0xa920bac4530132 0x12245b084030b46)) (q (w 0x17a410184610182 0x5cc1b680450132 0x5d20bbc07f0276 0x1140b5817706e6) (w 0x12245e4404582e6 0x11bc022853c82e7 0x1fc1b689d908da 0x14fc56b8d26808b)))))) (q (q (q (q (q (w 0x30c0b5899d0a82 0x5d603f809906da 0x5d20bbc0451839 0x116022817709ae) (w 0x22cc443899f1171 0x5d63fb88ad1162 0x30c2308025084d 0xf3c67583cb0132)) (q (w 0x76c28b814282ef 0x5ee4d48d970766 0x2b020bec66f1105 0x34c20cbcab50eb2) (w 0x9401185ed026a 0xe041e081cc826b 0x2eac0bb81348347 0x2b209ac0990186))) (q (q (w 0x5ea056c44b079a 0x4ec496840114f6 0x304022809906da 0x1224318845b0d7a) (w 0x21820bbc07f090a 0xdb435e81771792 0x2b424284890182 0x5ea0bbc13515ca)) (q (w 0x1440998c1d172e 0x11c422683d908a6 0x26405681770702 0x4d424280c1008a) (w 0x2b41e78860815b 0xdb409a80c1090a 0x4d63308816815b 0x40c05c8099079e)))) (q (q (q (w 0x30920bbc0ad0176 0x11c45e68143019a 0x68c1ec8051039a 0x5dc04c80ad0176) (w 0x3341e68134819b 0x2ec08180990172 0x1fc09c80ad815a 0x12245228d968173)) (q (w 0x114c32e81030182 0x2b405c82090d2a 0x3360568e0e8173 0x122401281350205) (w 0x26405c810d019a 0x3360af8bda8173 0x325c2fe85930de5 0x2e642b1827b0342))) (q (q (w 0x1a440c781f70c8a 0xe043c282b9069e 0x101466c41358bda 0x221427585b707fe) (w 0x2e5c336887710fe 0x25fc39586610d96 0x73423885ed026a 0x940818dd908c2)) (q (w 0x11404c836d0912 0x383c05c8bcd015a 0x11345324045815a 0x64c32f866100d6) (w 0x11400b8099207e 0x131400b409980fe 0x26604c80c1008a 0x1140a481731755))))) (q (q (q (q (w 0x2ec26240998132 0x17b402280170132 0x26620a8196808b 0xb52056c45f0001) (w 0x1fc1c340b980fe 0x4e603f89ca826b 0x27620b9c07f0f01 0x1fc566417780fe)) (q (w 0x65e03f8af482f7 0x30020d1c07f12d9 0x1fc00641a780fe 0x1e03f8006801b) (w 0x32720d4c07f0cfd 0x1fc65141ab80fe 0x71603f8bc28363 0x1a6a0e3c07f1911))) (q (q (w 0x1fc4a841c980fe 0x76e03f884c839b 0x28d20fac07f097d 0x1fc61c41f780fe) (w 0x80603f8c9e83f7 0x354a101c07f0f39 0x1fc712420780fe 0x84e03f89c48417)) (q (w 0x370210ac07f171d 0x1fc3a6422780fe 0x90603f8ee6845f 0x2792121c07f17d5) (w 0x1fc123424980fe 0x97e03f87ba848f 0x3452132c07f15ad 0x1fc188426780fe)))) (q (q (q (w 0x9e603f8a1884eb 0x39ba141c07f0b75 0x1fc161428b80fe 0xa5e03f82fa8523) (w 0x214a14cc07f1f35 0x1fc75d42a580fe 0x23e03f808e8567 0x1b5a130c07f04c1)) (q (w 0x1fc58d42c380fe 0xb5603f8536859f 0x107a16bc07f1669 0x1fc3f542d980fe) (w 0xb9e03f880085bb 0x170a064c07f0191 0x1fc06f42fb80fe 0x2d603f80b481bf))) (q (q (w 0x62a182c07f0761 0x1fc17e418b80fe 0xc2603f86e085fb 0x118a187c07f086d) (w 0x1fc47b431180fe 0xc7e03f838e862f 0x12d2192c07f09a1 0x1fc319432980fe)) (q (w 0x2ce03f80b2865b 0x2c202bc07f00ad 0x1fc55c40b180fe 0x15603f8054865f) (w 0x1fe1128a9103fd 0x2f4c41890011005 0x9b448481b91052 0x224c2f7865f10ca))))))) (q (q (q (q (q (q (w 0x21dc3308103004e 0xee455b8ef68373 0x164c40e812f0372 0x19842f7810310ca) (w 0x4be43b891b0cbe 0x22fa0dcc5ed0345 0x1147f742258cc2 0xb444443339772)) (q (w 0xcfe32f8624866b 0xcca19ac5e1066a 0xd5e58a834d8362 0xd761b2836309ed) (w 0x27d46c78bef0e21 0xc0c17143738292 0x1df41a4834b03be 0x1ddc3d2871d053e))) (q (q (w 0xd9c1b18b310b6e 0xcd446982311042 0x164c46f41df8cb6 0x22fc451837303be) (w 0x109a171c65f0cc2 0x63c120839b036e 0x4d426981f903e2 0x1bd4343863f05be)) (q (w 0x196c33088db117e 0x233c34b835f069e 0x6de42782e30cbe 0x10143da816f03b5) (w 0x253c1fd8073118e 0x76e1af836306c2 0x192428381c904bd 0x16442da862b0c16)))) (q (q (q (w 0x152c0ed87370ee2 0x22ec1b3835f06c6 0x231c202825483b7 0x52439d894f07f6) (w 0x237c59881df0eea 0x179c45d88cf03b6 0x198446d88bf0bda 0x228c0db865f0cb6)) (q (w 0x213c1b3836306c2 0x1a0dbc33511a6 0xfc438880810062 0x14fc676810b03ce) (w 0x3cbc5808181062e 0x1cc46384050f6a 0xd8c1b0894f07f6 0x179c467403186be))) (q (q (w 0xd8c39b87711662 0x77e19a88d306ce 0x17b445d803100f1 0xc619a88d303be) (w 0x236c2f381db119d 0x234c1fb865f0cb6 0x17b445d41f1866a 0xc446f804103e2)) (q (w 0xc60db884f067e 0x13ac3fc80b9118d 0x78c3c1838b0f6a 0x237c46788c300e6) (w 0xd8c2c98b9310ca 0x6de1b2836706be 0x231c202816d04a9 0x1cc4a783fb0f6a))))) (q (q (q (q (w 0x233c0ed88df03be 0xd8c1b08b93036e 0x196c46d83f71112 0xcd446980310cbe) (w 0x76c46f41b7909e 0x8c401888891b02 0x76e19a88d3109e 0x1c1c09a81dd09a5)) (q (w 0xae41a788df0c7e 0x233c2f382a90d0e 0x6dc451823103b6 0xd7c32f865b11b6) (w 0x2224427833511a6 0xc611283f70062 0x6c20dbc4a90665 0x76e1998395125a))) (q (q (w 0x19842f688db117e 0xc445d835f0cb6 0x77e1c8817a8063 0xc20f8c5491cc9) (w 0x1dcc1ae42259cca 0x233c46f88c31662 0x89415c85490412 0xcd4469836706c6)) (q (w 0x2e4c46742258cbe 0xfec39b87711662 0xd840008b83080a 0xcd4469836706c6) (w 0xc3c46f83331176 0x197c33088bf0952 0x231c1af865b11b6 0xc432f82ab044a)))) (q (q (q (w 0x89628181c48063 0x65a018c03110d9 0x32640d842e38c82 0xc0e2a585490cda) (w 0x73619981cd1391 0xe5419984a10345 0x149459343178bda 0xc0e0008302866b)) (q (w 0x26fa19fc44b0269 0x1eda1aec0c1017e 0x57646488a502ba 0x1f521afc5850e65) (w 0x1c7466e834b14ee 0x5ea1b0c2bb0eba 0x55c52543639642 0xd9e780890086cb))) (q (q (w 0x236046843f0c45 0x3f4a1b9c4990a61 0x34d42588fb514ce 0xdfe24a84eb1f6e) (w 0x303c7da89751a69 0x243c2a584b1131e 0x3edc1c1c49505a2 0x110c63b837f1286)) (q (w 0xeec1cd80c10926 0x45c98937121e 0x12a47db437f87ee 0x31dc1bf891d070b) (w 0x804477437f8182 0x19a100c0c106fe 0x23540d880678bda 0x202480587c486ff)))))) (q (q (q (q (q (w 0x42321c3cb6300e6 0x16d412c83470a8a 0x182c2a5844305e2 0xe1c4a183830ef6) (w 0x3ed4156909b0b82 0x125416888d51166 0x3fc43f84b10fce 0x243c49b83bb0002)) (q (w 0xbcc3e2438391de 0xe1e07f909b00e6 0x23bc10085e70706 0x2d8c80588088707) (w 0x164c05089430ea2 0x125410083832136 0xe2e43f82ad07ee 0xe2c3e288e301b9))) (q (q (w 0x1f9c7da82ad1f6e 0x3fc43f8495123a 0x3eda06ec8b307ee 0x27b206ec0dd0962) (w 0x179c3c2834f00a2 0x44c3a8438b83f2 0x197c43f41118222 0xd3c19683d6871f)) (q (w 0xe4606b8621163e 0xd241a381c30111 0xcb2044c71d0da6 0x1984480811d163e) (w 0x154c1a7887f1f6e 0x1a641c783f908b2 0x4240058013000a 0xa43e389008387)))) (q (q (q (w 0xe44480432d8cc2 0x116443f8fb70cc2 0x2c0e1838f0412 0x22d436141098212) (w 0x12c43e341c3923a 0x21fc48080790cbe 0x26e2a4809a8723 0xcb21c8cf010721)) (q (w 0xab41b243978cbe 0xcb40a48dee86cb 0x21fc330865f1202 0x3edc22b8b24865b) (w 0x1be405f887f0cbe 0x3f4c1cb439f90fe 0xcb443f839f123a 0x197c050432d8722))) (q (q (w 0x37d444d4391820e 0x14fa196c367065a 0x10ea1cbc28b0a22 0x3b4c30f820b02ee) (w 0xb1419d854115fa 0x18720bfc17f097a 0xc4364433b8a92 0xe8e0188726873f)) (q (w 0x11a1d2c0310dd5 0xc40ca40478062 0x9ce0188272832b 0x3b62018c03108cd) (w 0x1d7438e8347054e 0xc644ba88b30a5a 0x152c17883231016 0x19f42ae85928757))))) (q (q (q (q (w 0xb446cc84750c86 0xeac3bd854b0a4e 0x12b41998000875f 0xebc0fd84c906ce) (w 0x23544a183ab0ef6 0x133c24543ab8992 0x17b42ae83830cfa 0x132416886bf0ace)) (q (w 0xeec34889368707 0x2c445943af8772 0x1bb41868bcf1012 0x9040d981bd0eca) (w 0x24a40ee81ef0b2e 0xb4449b82ed1072 0x7e402e40b18f4a 0xebc03987c50162))) (q (q (w 0x158a02ec0ff0b6a 0xee41dd89370bce 0x2d14071805c8163 0x18d434f8f5105e2) (w 0x2c469a844304b2 0x80407a875111de 0xe0c31f86f505be 0x26e427584c905a2)) (q (w 0xaec3aa879b0ea6 0x112202ec3670756 0x399402e40b18946 0x79c762405d85a2) (w 0x54c45987c51952 0x149c0a48fd30682 0x208c1ac41539012 0x5a41628a711952)))) (q (q (q (w 0x54c02e84950f9a 0x8041c388ee8367 0x3ff435f85ef0bda 0xd6c162814900ba) (w 0x1324168831516ea 0x7e40f48f8a83f3 0x4b40a941f98f9a 0x7e424a805d0292)) (q (w 0x54c07c80a8825b 0x147484d40a98292 0x3e2c14c831505da 0x1f3443f82d114e2) (w 0x4ec2474153892a 0xa6417681b31ffa 0x3e2c502858f06a6 0xb443e6868503aa))) (q (q (w 0x12540a983550d02 0x58c09680a900ba 0x4b4054805d02a6 0x1c748058f6e8153) (w 0x132c039874f0f8a 0xe2c07f89370776 0x115c2218751004e 0x250c275887f055a)) (q (w 0x12541fb80010cda 0x3ed43f384c91ffa 0x3ff410080a91166 0xccc47740a98992) (w 0x2a67fe84950152 0x23ba096c027070d 0xb4435f812d0bda 0x4ee088822e825b)))))))) (q (q (q (q (q (q (w 0x54e096810f0401 0x8ba0d9c2010259 0x4b40a981b30182 0x67c1648682825b) (w 0x1f2c12f8d6308f6 0x4ac68889410362 0x36c468d87e705e2 0x235405d81431b7a)) (q (w 0x2c7c48e812d1166 0x137c272813b075a 0x1d443a182d1035e 0x42670181110212) (w 0x269458f832f0621 0xb4446a80c12136 0x4ea084c109035e 0x4260d7810912c6))) (q (q (w 0x1f1439e871d06c9 0x2e0c202842b07f6 0xeec11f80ff1f6e 0x4d4477800110fe) (w 0x2e4c1c98333126e 0x4b445988d50fce 0x12441c48109121e 0x4461c2848f089a)) (q (w 0xe140848001211d 0x4461c283330222 0x22cc1a087231f69 0x41e4158412b923a) (w 0x132c3a587391bda 0x19b4054894309d6 0x4b4095891d00ba 0x24dc1dd80010712)))) (q (q (q (w 0x110c19988ef1726 0x243c0888491091e 0x3eda054cfb70212 0x243c054849500ba) (w 0x444095891d0212 0xdfc7db40a9825a 0xe1406e41118666 0x4444778109025a)) (q (w 0x5bc2cc40dd847e 0x1cfa09dc0010a7a 0x26ac26580a300de 0x1c5438d89b90dbe) (w 0x20247b78f5d0e26 0xeec03987c52016 0xcb43a8838b126e 0x1f9c156849b093a))) (q (q (w 0x4ac275805d0176 0x250c100813b123a 0x3fc06e8fb70cda 0x1204494887f047e) (w 0x2a4487812d1166 0x424088800111de 0x1be34584fe80bb 0xbfa051c2d10fdd)) (q (w 0x1a5463540a98a4e 0x1be037829681bb 0x28f2056c0ad1bb1 0x179c0f641098d1a) (w 0x4ae52c854c8223 0x2ca096c3290611 0x17cc46b40b38016 0x2b4402284e28277))))) (q (q (q (q (w 0x22620a9c3cd021a 0x221c44d88a10c4e 0x54e10481528367 0x7560a983cd04e1) (w 0xf3434c81cd09c1 0x54c0ea845d0226 0x343c3d74113801e 0x21f44358869110a)) (q (w 0x6bc26f415390fe 0xe8c3b541d58412 0x14f4109854083db 0x27ac057804c83f3) (w 0x42c45088b9110a 0x15845e6863c815f 0x332c114802f0aca 0x17bc3b787cd0292))) (q (q (w 0x27dc7d4804d0cbe 0x13c005821d015e 0x221408588a1021a 0x2bc0278dbe815f) (w 0x15f402a808c809f 0x1e2c5758226811b 0x806741903e815f 0x193a113c34f0e81)) (q (w 0x1954114c6750cc2 0x7fc0d2827b0542 0x7cc35e82b91ed6 0xdb440b81930f82) (w 0x21ba0ffc18f06f2 0x7fe0ff818f0cbe 0x67c0dd858b0ae1 0x8be2f785e103fa)))) (q (q (q (w 0x15d40f581cf0565 0x73e1b48d831ed6 0x73c16882110aa5 0x63c0ff865f06da) (w 0x9620e7c8170326 0x6ec2b88efb0452 0x17bc11781fd033e 0x205c0e786bd0bce)) (q (w 0xda41b683750326 0x2fc05941cf831e 0x7ae00981ce8167 0x39cc14083a70419) (w 0x1c4c3a983490696 0x83632d801683ff 0x2fbc4df84eb1059 0x8466f7847f2016))) (q (q (w 0x512114c079002d 0x128c12d422f893e 0x9c648180fe84b7 0x92c1288eb91b2d) (w 0xa0405887cc8503 0x85c0918a568163 0x2c46a38f19200a 0xbc10d865f0676)) (q (w 0x2ddc0a18045017e 0x8ba058c2d317de 0x48e0a48f112002 0x50c4c589c10fe9) (w 0x5240918bef0162 0x2c6114814f002e 0x1fd467681e71dc1 0x1b6a091c1490436)))))) (q (q (w 0x2f741208daf01f2 0x53c0918be51bde 0x48e0a482290436 0x102c71e89b9203d) (w 0x3e2c4df82110ec2 0x197c01682611726 0x85e6f7882d17ca 0x3ba40a180e301f6)) (w 0x5c5f28bdd2016 0x86c5f780b102b2 0x48e11481230292 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(3,98967590600839),(6,98967590600843),(8,1139547611097399374),(10,657604719695413264),(11,442401),(13,119307481538614),(14,14362820694),(15,14563565622),(16,58034195383254618657792033),(19,14429937839),(20,119300971487264),(21,76472159018477359040036918),(22,16173719607),(23,869296994677686418),(24,14315123814493904920648),(26,16979484705),(27,15100780598),(28,120410952581174),(29,1139547611097473229),(30,7651278902),(32,139102583791803),(33,616567892008618259864667684896),(34,14161666199),(35,55497419007053436558229603100800909382),(36,127556637737075),(38,96211227303968),(39,1135003323767808124),(42,1121528812863365295),(43,8302003220901657059485),(44,7121235941104261669003),(45,111230362932546567190741046),(46,1080982120619196528),(48,1135012671697158205),(49,2408650641734266122626039449051283997895925786),(50,5071218968805516983999274190823538),(51,14430101709),(52,8302030246898272804978),(53,14362001441),(54,95664692748331),(55,1139534415481233568),(56,1121528812796248178),(60,2031671),(61,136354274689230),(62,1032566825940000646801157218333),(63,589330187981569445410049884298),(67,1139547609419292786),(68,71946777714161043026866710741162213408),(69,940939013525403961419945697309),(70,5111783787105830812228817698029683),(71,9187523495984113393817),(72,1013428126544494616),(76,309519165923789312967666040849),(77,1139547605325471858),(78,8265109704713871564824),(80,968376734557823090),(81,869297544567668850),(82,132506252443793),(83,9298244509314349064326),(84,83569393803297),(85,71939720325195463474405536),(86,8154442781860782784658),(87,72846562151251990373826720),(88,64987400625611131370872857),(89,129207314866323),(90,1121528810447405224),(92,1013428126678753425),(94,118761685459079),(98,136355616604215),(99,136905372598445),(100,1071980970558218414),(101,16980516978),(102,10537345163),(103,878307490923741217),(104,8265123215508995792923),(105,37782326473739374294351901),(106,14361747489),(107,1017933926738903154),(108,7859263322892843270280),(110,129207382007947),(111,619045283208006967896151965810),(112,7932964730795029831744),(115,539789010548616072404778049552),(117,4543799558061986686012615038156833),(119,123709488103448),(120,7707939643711617773690042519765057),(121,1013429227600052279),(122,1017931727514493102),(126,279803768724178326555627741209),(127,1425454),(128,118211594469511),(129,1753174),(130,12987503185538090393632),(132,9335151504415446753448),(136,8670951601627307663474),(137,14698537099),(139,2535581007247682051848164851703840),(140,113262651121711),(141,1008924524769525856),(142,619040749883779884720984244338),(143,68010121097615464054620312),(144,1008911880117485601),(145,532372553356472190073565356057),(146,7121235938905775284364),(147,1008926727483949152),(148,123709488128055),(149,9187564044873366937774),(150,9187564039925631549597),(151,1053965471060451424),(152,4827523004835021350212415552757819),(153,2031731),(154,116561924391106),(156,1139534415615557826),(157,911200039874616583717674156079),(158,9298280541962477658227),(159,871585958248666644077842006032),(169,5111761502068322764295470989099040),(170,942113),(174,1008913531800780833),(185,1139532216458084546),(186,41875550224953371713215537228148113440),(187,1013426478418354370),(189,1013429227600052418),(190,614052415218981403631745884192),(191,75264487721582628449755250),(194,1324087979945549830),(195,199018853261347),(196,702645114417717281),(197,72846082653021106660196512),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,18943669318712983088976300106284654626),(203,1085491219483205826),(204,873791246241448070),(205,873793445264703622),(206,873797843311214726),(209,1071976022554566854),(211,9298280541963685699792),(212,76473561164706486102278258),(213,623997044324487271618218393794),(214,16845856823),(215,120410953375858),(216,1121515618656944322),(217,41875550224943700084874300167228350496),(218,41376602649083664029120893912661483552),(219,136904298913999),(220,119311240388806),(221,95668787273862),(224,1621353596187115559),(225,7140002459411986941418864359735375),(226,5132068675008003069525423623307458),(227,8892344074404871291040),(228,76473745555581632492617842),(230,995413729042055362),(231,94018043199622),(234,990912328974418034),(236,589297241801150067164601507900),(237,1121527163529060546),(239,71032693914591963844755650),(240,1022436426854858959),(242,343046002966292630976478224117902853341270),(243,1121502422638174368),(244,136903694753961),(245,107213860454534),(246,1625854446699905096),(248,16979976306),(249,9335070430274023211122),(250,1121515617918664857),(251,9187491977934554128578),(252,8302021240248841289888),(253,1139532215182966941),(254,1053937981860438154),(255,560805281397815643465989601895997036052512),(256,7637740268270503739530),(257,98968060395688),(259,9335038906177552965786),(260,16846119026),(261,1013426478418247825),(262,991265),(263,75263934278737916188688529),(264,623987674189821269792839671824),(265,8302030249097497796802),(266,121510599155912),(267,12505323153901634655624261673898861441750448816403775689539600),(268,1139547609687761010),(269,1121502421430042769),(272,139104664068210),(274,42041906585665561145547771670578135234),(275,9224430498228412235890),(276,2031649),(284,1126034062429274226),(287,12550791282),(288,98967590625448),(289,9224358436237267411098),(291,9335065932723790733506),(292,8781519472781621002379),(298,1121520016703488160),(300,1126034062429536370),(301,9224493551373786759282),(303,8080646800016024371314),(304,9335173996571838972018),(306,1013431426891710658),(307,1013431425616593053),(308,477901076856384955207629643834),(310,981902929220288647),(311,623997044324487260621021257842),(312,869295893890867246),(313,2535581007247792759326507889188896),(314,1139534415279964305),(315,1022437526366429298),(316,1013428676434567313),(317,102266662445202),(318,98968060182643),(319,9187523502581048737944),(321,1013430876666085521),(325,8302003221452083970208),(328,1139534414675984537),(330,240187873635531824351873859613),(333,102814606041174),(334,7932969234394657202230),(335,130868618297737561342558240),(336,1099002567986659442),(337,1058448727105167475),(338,76473745654670719161221198),(340,139104932946034),(341,14698274930),(343,8458787380978076171463203540525082),(344,75264487699076176057335889),(347,7708226831593123118503808989888592),(348,16846250098),(349,12987070831177367224352),(353,76473745587108476802629746),(355,136905573605529),(358,5111761502069282085085689812615227),(359,76170628652453336263655569),(360,16845856882),(362,9187564045425270448322),(363,9187491965286881665169),(364,9187564045424062472386),(365,1139516821147631770),(366,76171514199759365017714803),(369,9187564039926638461042),(370,16980598874),(371,120410952876146),(373,136354542657593),(377,12953272465),(381,9335137998015416565948),(382,75263934296742419026411665),(385,626472924402985976223178965106),(386,8670956122272788218050),(387,137455329632370),(391,9335174021313803599986),(395,15101255887),(397,123709555286161),(399,68010231782592303374811250),(402,68010231800610000620503154),(407,8302030249098034733250),(408,67707778719033190731882592),(409,14497276111),(410,41875753049049409226161079966559207580),(411,100949254013981303954333769),(412,1139547610090455154),(413,1139547609016713330),(415,8080642294216836841666),(417,132505044336841),(418,15101288605),(422,1121514518608445634),(423,15772442738),(427,1121528812796502210),(430,1135025313731919996),(431,1139547607271809138),(432,3772904557833664395641168400351264),(433,68010194898114652940017809),(440,2434178864865653355518960026845218),(441,12986944724889504055321),(454,1008889883777048600),(455,16107069552),(456,118210050547767),(459,9335065929424651698336),(462,963883583378350214),(463,1823976541990764550),(466,1769969634775760968),(470,1049459124130234482),(479,7018337715373481954060030478090332),(482,5050914270538354700687120524247155),(484,990912328303599755),(493,106390084321065885076414496),(500,123709487775768),(506,1925241),(508,7158178972145177116786),(516,37782879876059936313393181),(519,13577312604387052888081),(520,1085495067438080145),(521,40047821101527098401009962182148096029),(537,132504641462417),(552,120410819158130),(553,15705333875),(562,874044004309795995606527475792),(565,968358042256097304),(571,75264524565531179363991704),(591,7932780074412939157537),(594,968391028141899890),(610,1753143),(615,134705409843314),(619,13960339591),(620,14698537074),(627,7932820613957350989848),(628,968361891150774296),(633,120960977551547),(644,623997346519066714172261376202),(646,76472860098342098593644696),(653,968379483135492160),(665,1139548159443673269),(666,9150638968849547518027),(676,16980598898),(677,139104933027954),(681,1126024165750882418),(692,132506252238926),(693,76473192036149335736828076),(700,14698152093),(701,1621361843598065704),(703,309519165923766788373600247825),(708,1139547611097399465),(713,16980492402),(716,1080977169931173935),(720,1139547610090717298),(724,619041959436878880846095171756),(726,16712081603),(728,34156139369260888915304480),(729,136352327991353),(734,76473745650166568704155762),(736,579414578187675272741955616882),(739,940939013525403965817992208413),(741,8265006121920630620221),(744,1071984269831053486),(749,5111746643766496111482519551737903),(750,1135039063399170220),(762,9335133493863415980146),(767,1017933926604423282),(768,14362820723),(771,8302016724003420602506),(773,76473745632143375913828466),(775,4612203982417885093917),(777,27808651491857247890653210),(783,136905641074802),(784,986406529451376754),(785,9298280537014675341427),(786,15973441650),(787,309519165923766780676683456544),(788,1139547610761887858),(790,9335133493865563725938),(791,9187491979034468393074),(795,309519165923766794971609792538),(800,1121528813467639922),(803,7600927852064342982703),(806,76473782584190414391574709),(807,14497112150),(808,1121502422705283248),(809,74961739721824905826025586),(817,1837534626315943990),(819,11677589521),(821,8377254202826782809875593961103402),(822,1139547609688113266),(823,36574175444396339576037408),(824,1121528813467402393),(827,76473708544979550105477272),(829,58033826439365945212018721),(839,16175161458),(841,986407080079966322),(848,1135044009322422387),(850,37782916774041237999403034),(855,12987070831177165439005),(857,5111761502069282085085691826634816),(864,1139547609419489461),(866,1751947538879537158),(867,15101190345),(869,15705227370),(870,136904768463029),(871,1753203),(872,76171477324280667835924640),(873,3547451),(874,136904365695145),(878,702640713217089569),(883,16779190447),(890,1121520564580032626),(891,19647258394225192691089440),(893,11585037196439035723823),(898,3383611),(900,9298280537015010918515),(903,76171551124775457265172594),(907,8671014667418609451122),(910,3547457),(911,3187015),(916,1139547610761625714),(917,14631485530),(920,1135044008248418419),(921,1139547610493157490),(922,3383631),(930,1013428127618302105),(932,3416411),(936,1080944184179867760),(941,702641815480746012),(943,9003065053099081228402),(944,1053922586415644778),(945,8458383828544200429253268336779290),(948,12765583798203610259485),(950,36271648728982117673140258),(951,1121523863517569138),(956,309519165923762277076183547933),(957,1139547609687883890),(967,132506252337354),(968,1058466873409683663),(969,129203019341938),(970,11585118278274758623261),(971,15772016754),(973,3416445),(976,1139528917520367730),(978,3383659),(982,1121528812863398002),(992,137452041224306),(995,118761685409906),(997,1139547610493419634),(998,1121515067424546930),(1000,9224214303453918412915),(1003,981904029939548275),(1031,16175030386),(1033,76171219038350535755956427),(1035,80273610948662),(1037,837749804301860922),(1039,864771402066083904),(1042,75566497644411818020651146),(1043,927821796849270862),(1045,9298212941231439978587),(1046,981864992377716826),(1048,1008886590141939808),(1049,8634062628076712738963),(1050,123708951314577),(1053,34156139261156903793066016),(1055,1310747),(1056,1013428676904624273),(1057,968380584526274698),(1061,11142342363015744405542),(1066,279807093454649707523289243680),(1067,16980336815),(1068,1008911880117420065),(1074,15973703794),(1075,4868332964280764696585928882896943),(1081,139100771729565),(1095,6490925728341436600939762757861424),(1111,136905372745894),(1122,309519165923766780675810918429),(1137,1080987069696835665),(1155,1013416031379906705),(1160,16711704688),(1168,16644833376),(1190,1080969473349263407),(1193,8781704141259211874442),(1198,3383599),(1202,8855365002463449587776),(1207,1013429227600052344),(1209,11806425149669892284448),(1212,1310867),(1213,10738671751),(1216,2031830),(1218,15100723345),(1220,1008911879848984609),(1221,102814740168732),(1222,132502896615563),(1225,16644915306),(1231,309519165923789306921090285597),(1232,14429716633),(1237,3514721),(1240,29319845686888028321480733),(1244,3383643),(1246,3416379),(1247,1134987379708313724),(1248,837755852756664378),(1251,1135039612953567401),(1252,118211460325578),(1255,9335178522163108225184),(1259,972895730300936330),(1263,9224426000128558121099),(1264,16644685902),(1265,14362869824),(1269,16913186940),(1273,8781695138458674839758),(1274,12550668427),(1280,8892204438073719857297),(1285,102814740168794),(1288,16644571200),(1293,120410952958099),(1295,120410617757883),(1300,116010960453811),(1301,1085473624679514269),(1302,9298280541963685740718),(1304,113811266027566),(1309,113810862383150),(1312,3481969),(1313,1135030266030686301),(1319,118208037339289),(1320,118761685803158),(1321,37783211921949166198521888),(1322,87971467542675),(1323,9298010295746184970396),(1324,139104932995265),(1328,14698373280),(1331,12953542813),(1334,1008926723457204320),(1336,1121515067424448672),(1337,1008889889078911009),(1340,1013430876934512797),(1342,1121528811319795872),(1344,14429667475),(1345,309519165923766777377276010522),(1347,14020088509751603503133),(1352,1071962825931727008),(1359,137453651910810),(1360,123708011397270),(1363,1121528814205943982),(1365,1080943079768596527),(1366,14020088508102268911676),(1368,864770298594459695),(1370,13577366650333239574576),(1377,1071953480082743435),(1380,927847086018789423),(1390,309519165923789306371334471709),(1391,9298028296396704702511),(1394,2048207),(1399,62871522186868501603516555),(1400,75263934278739563174346897),(1404,14698152075),(1406,123709555318944),(1410,8818412964777934823578),(1415,15100756113),(1416,7464550728467797728579036809797680),(1417,12550668445),(1420,37782916774043986778521632),(1423,1126020317460406426),(1425,130855911104678),(1430,986393881913376832),(1431,67707889381477186628796509),(1443,29319845736440270149648410),(1444,619041959399944847107890200714),(1446,279803768576604373966018437152),(1447,84672664223889),(1448,29319698112943136233275424),(1451,1117010915222438008),(1452,139101174431901),(1461,616566981956874076480680189984),(1462,1261601),(1472,111225344855148633803726895),(1473,1121520017039089872),(1475,1562802403186180128),(1476,16779190507),(1478,1121527164267331753),(1481,1925234),(1482,1925175),(1483,136905574195416),(1486,16174768242),(1490,123709555318977),(1493,117657945956491),(1495,1228827),(1501,76473782561672416254984396),(1504,13624410251),(1506,15772377295),(1508,1071970524056518795),(1511,123617277192009961460531234),(1513,4612172457219889520669),(1516,1121530463204868153),(1517,10738704523),(1518,106114483200145),(1519,5111761487557965824537955056091168),(1522,136902151151773),(1523,123708816728209),(1524,279807092790503867725377699857),(1527,14429716615),(1528,4612208486017445355549),(1531,100957333602311148436799560),(1538,136903694557337),(1544,14497276039),(1549,15101255833),(1551,1445724207648178236),(1553,13577366650333239771216),(1557,34155991687204313848217632),(1563,118761685926041),(1566,14020088509751939129436),(1572,1085473625686147217),(1573,1121527164267323593),(1574,15772377263),(1591,76473192009122789901680778),(1593,29319808829428677921341469),(1595,118761685434503),(1598,103916332540050),(1611,1071984269831028904),(1616,136352327458880),(1619,1925339),(1620,1121502421899804825),(1628,11806479192865622065184),(1631,75264192578193144828993710),(1637,1228833),(1639,2072811),(1647,16980467887),(1648,70424098393610353373347857),(1650,9187550532977188077742),(1654,106115422855313),(1655,14429667463),(1657,86322065752118),(1662,113261375782966),(1664,309514329630138468605683433504),(1666,589330188904010248930930598026),(1678,98967590600758),(1681,132502896590993),(1683,981904030141407378),(1687,15101026461),(1691,102814740168758),(1700,113253321924625),(1701,10268844167),(1712,19647258443765338347929626),(1720,8781704123664878059675),(1726,8781523973630522900614),(1728,37782879758955350617096239),(1729,1071980969417097350),(1730,87971467542667),(1732,14429716627),(1733,11806208973588706598929),(1735,118210050654355),(1736,118207634554904),(1737,124259244040358),(1739,1017931727178678406),(1740,626473226745148367570164220060),(1745,16980467919),(1747,96718234826095207838384153),(1749,1008885487811289135),(1752,120409141239978),(1758,120409074057386),(1761,6936818043812565958802),(1762,1126003273486409867),(1767,864793943195304000),(1768,8781668110263102259334),(1772,995415378779332754),(1774,130854300278953),(1775,1080977169931051089),(1776,1135026963334570077),(1777,1008891537675518010),(1778,15100747926),(1780,9150566928848098377817),(1783,118208238690451),(1790,79170139242543),(1791,113259361779759),(1799,13893189830),(1801,76473561182725831608721580),(1806,9298172442926029996188),(1807,1121502421899878560),(1811,103915661418669),(1814,12987016787981905813536),(1817,1053944571010342955),(1818,136905372827824),(1821,9187577554575019221164),(1822,12765628834750780792858),(1832,1080981022584717456),(1835,8302021236950171861131),(1836,129204428857483),(1841,136904834940982),(1844,1080977166776803382),(1849,12987016787981637378080),(1851,1008925627905581208),(1852,1925307),(1856,37783211921949165929889821),(1858,136905372442797),(1860,37782916841612276182507549),(1861,15033172055),(1870,14698422429),(1879,13355924648408021327914),(1891,309519165923789313519502458912),(1906,1053941280395296874),(1908,927840490828922958),(1909,7600716163088030679087),(1912,1139516821147631786),(1917,80273610948723),(1919,1008905284121591904),(1920,16107044951),(1923,1121528813534380079),(1925,16175194158),(1928,702645114417979425),(1932,106115489988753),(1933,8264974609920868843616),(1934,1008919575893114927),(1935,11806425149670160719904),(1936,10201260056),(1938,113807104753718),(1939,869298093920878737),(1943,15101075610),(1948,75264635291046463315312792),(1950,12550643857),(1960,14020088509750865256508),(1961,87971467567251),(1965,279807093454708262015361998880),(1967,279803768724178326555694850080),(1968,927827288299634705),(1969,927827294809350172),(1971,16644276252),(1972,136905372663992),(1974,13825138766),(1980,37783396411922195417628704),(1984,1134986279256711215),(1985,1135020365459718191),(1987,810742502202245148),(1991,9298212975316300472413),(1995,8892402627795620307104),(2001,16644784218),(2002,76473782561672416254763189),(2003,8855491099955487432747),(2004,16913465468),(2005,8855364976073895190575),(2006,136351924568119),(2007,16644522042),(2011,16644964464),(2019,139101174341777),(2020,9298086840441269624910),(2021,1121502421430018193),(2035,136349106462736),(2037,9298212957725321977899),(2042,869298094524932263),(2048,12953297035),(2050,53198934889711963091337350),(2053,10537279627),(2054,14429986969),(2058,1080977167783157777),(2064,8043618171438351753274),(2065,1957934),(2066,2048046),(2067,15973605571),(2070,279806791223248854758038175773),(2079,932341339932147846),(2085,5132029044302060292531397067882630),(2093,13577312604388730609711),(2094,14497276099),(2106,309519165923708233881460408337),(2119,123709823844505),(2124,123709823844545),(2125,1080966725309087856),(2140,136353267449903),(2148,5111761502066994175337067939487770),(2149,856730678146176996341057290266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4014125811901fd 0x36243ad81430096 0x5245f7821b0246 0x2c60588229029e) (w 0x5240a28bdb093d 0x2c60588f110247 0x19da04ec5270139 0x53e5ac85490a66)) (q (w 0x2c404e84e70245 0xfa43f0409d8292 0x48e6f783308163 0x3e407d80f701d5) (w 0x2740a481231bde 0x50a075c1490286 0x3de5f782d31bc6 0x197c54181111235))) (q (q (w 0x344484880309de 0x8846cc40d19126 0x248c01a87a10a92 0x312448e801701a2) (w 0x200c0a587bf0292 0xbc07f809d0162 0x5240d090050496 0x2c4401814b0f7e)) (q (w 0x39640974111813a 0x3c6c1ac41598496 0x3444918fc71e32 0x5c624891d0222) (w 0x2c07b812717de 0x3fc0a481430096 0x200c0a587bf02b2 0x44604e80b101d6)))) (q (q (q (w 0x3bfc06883271245 0x97412b8251123a 0x344092900481a3 0x12c0ac80ff0222) (w 0x49c5f780170286 0x200c0a587bf01ee 0x52404e80b101d6 0x34604e81490236)) (q (w 0x3ae13a824706c5 0x286c0c9865f01ad 0x4262088c0170292 0x20d432f806901e6) (w 0x181c05c8be706d6 0x2fbc06880170222 0x2a7c42140f38292 0x43c34c8dbd1542))) (q (q (w 0x1c3c1b682fc8223 0xc4c32f80010aa6 0x3bc416781ad05d2 0x363c0e781110326) (w 0x4465f7814301f2 0xd6412b82870405 0x50c08882e11e32 0x5c0a480f319da)) (q (w 0x197c00040f381a2 0x10ac0bd90990223 0x20d40258e1d15de 0x402c57c8b0f01d6) (w 0x524079800f1782 0x1e2025c0d1002e 0x46e84c80f38952 0x197c08d81cd0001))))) (q (q (q (q (w 0x3c00b810d00a2 0x1460a4814301a2 0x46e3e2814b1011 0xa2c29f83e31391) (w 0x12840fc8606824b 0x3440a4812502ee 0x12c7b1412580a2 0xf147f34159824a)) (q (w 0x52484c8541063e 0x17cc0ac814b01e6 0x2c402580d1002e 0x181a092c125013a) (w 0x62c3034159865e 0x46c0e38159174a 0x2740588149024a 0x46e028804b01a2))) (q (q (w 0x46c3db814b0ff5 0x46e025809d0162 0x194c15081f30da1 0x4174254896f0cae) (w 0xdbc1b6837906ee 0x3440a48def005e 0x123432b8b56824b 0x65c05683a9078a)) (q (w 0x143c13380690a02 0x15c0798a790a82 0x14408d8def024a 0x12c06880170292) (w 0x2b60a489f480a3 0x30400a814b1315 0x5246c78143028a 0x12c04e80b1015a)))) (q (q (q (w 0x52c3e4404b80a2 0x25bc3274051901a 0x5a056c3770902 0x1a208dc0d10252) (w 0x15c07990990cbe 0x1a840f283c480af 0x195c02841258902 0xc7c01a812500a3)) (q (w 0x2c400b811b00ae 0x42640a48541013a 0x5a01ac33301a2 0xd6068803501e6) (w 0x2e40758e2714ad 0xd44838f270496 0x12c07f80270236 0x325a01ac14901a2))) (q (q (w 0x14f2025c5e7069e 0x85c08a405786c6 0x2fbc03b80e31036 0x268401a409d80f2) (w 0x1f5c24940358292 0x30466540b18922 0x1ecc0a587f68173 0xf1402840d18312)) (q (w 0x62c10983250416 0x14f457e854109f6 0xd406783e90292 0x395c0c4881e80a3) (w 0x12840bd832f0506 0x33c50d80b900a2 0x5240a080bb068a 0x11ac0484051806a)))))) (q (q (q (q (q (w 0x1d6c0a8814d002a 0x14408680fb165a 0x52450d80b9006a 0x1440aa81ae80a3) (w 0x207c0ad84e880a3 0x286c05c80351062 0x2be2067c0510292 0x29b2067c0cf0292)) (q (w 0x33c08680fb0042 0xd40a48a1b00a2 0x268409040218172 0x48a028c0350292) (w 0x146a067c0510292 0x332c01a80bb0152 0x2a6028900b019e 0x20404281d3007d))) (q (q (w 0x2e452a8830807f 0xd44c480bb1b0a 0x295433d40818292 0x2e40a48d850102) (w 0x2a401a89890176 0x3441f4405180a2 0x3ba040cc1b006a 0xd440f801502ae)) (q (w 0x2f6c0a48def0172 0x20602880810292 0x36c019819d0595 0x30dc23980d9089e) (w 0x2bc405c80350416 0x2ec2558a510292 0xce0a484ab0a82 0x3fa042c1490a81)))) (q (q (q (w 0x1a429f40a99a46 0x2d5c0a6875b0cae 0xd40a480bf0a36 0x261425483e90172) (w 0xfa034c033010a 0x524253817b07ce 0x20d42a0836b0172 0x1a6019814900d2)) (q (w 0x6640a682791f0d 0xd440f819d0336 0x41740a48d890172 0x8344b7403587d2) (w 0xcc034842b006a 0x3602019c08100a2 0x44429e40358462 0x5ec00b80210292))) (q (q (w 0x204019800f0856 0x17c01f402180a2 0x1d142a084a702f6 0xfe0a4800f0172) (w 0xcc01f84250041 0x89a010c0510102 0x12c433640338572 0x64c81f8d96807f)) (q (w 0x50c06b809c80a3 0x64c03c865f1f96 0x37bc0288827102e 0x2f74805816117de) (w 0x1465f7805080bf 0x66407e82c30421 0x193c3a88001033a 0xa403c802d0cbe))))) (q (q (q (q (w 0x12040a285791b22 0x64c40d80770042 0x17c0708051104e 0x2fbc8058def102e) (w 0x206c02680ff02c2 0x37bc091900b102e 0x3cf40b0802117de 0x2234014887080a3)) (q (w 0x135c1cc8d0480d3 0x8436540778006 0x21680686ca8103 0x27622a80bf091d) (w 0x17bc312804d1131 0x2e643e80810cbe 0x17b436588d103b5 0x37c1be825e819f))) (q (q (w 0x43c58f80d18362 0x21f4468865f035e 0x97a06cc6990d96 0x36e32f802904ee) (w 0x197c06b820904b6 0x20436580d91132 0x2e7444c40d990fa 0x38643e865f005a)) (q (w 0x1cc0a1816d0f85 0x33c47680b901fe 0x1d84221810081df 0x3bc071810b099a) (w 0x26e41c886250ace 0x201c276852f0ea6 0x243443e865f14ce 0x38449b840b0102)))) (q (q (q (w 0x33c47680d90d96 0x110c5d78b4681df 0x204060839b0926 0xbc47fa8ee481e7) (w 0x19d47a88b050ae2 0x96449e86350cf2 0x51c24284870b42 0x1bd407987610216)) (q (w 0x1e6c1c8862501de 0x201c276852f0eaa 0x21f432f82d114ce 0x24dc2058081121a) (w 0x23b406c86cb01c2 0x371206cc495019e 0x1f347728761062a 0xb4406c81e91822))) (q (q (w 0x21f432f86cb0722 0x1cc02c87c281b3 0x3b943b088ed0232 0x7a460887c70f9a) (w 0x197c06c88990052 0x3fc042887d0102 0x264c36580cf0172 0x1f2c2c181728103)) (q (w 0xbd41a440858cda 0xcac2de835a8173 0x3661cf86f0819f 0x1eba070c57d0821) (w 0x2b7443f40ef8132 0x21c443487f310fa 0xbe47bc892081e7 0x40650888831f52))))))) (q (q (q (q (q (q (w 0x72088c18d1b25 0x8406a41198cc2 0x7208dc01701ab 0xe540ef41258666) (w 0xc5c00e41458666 0x102c0ff85fa8297 0x52e32c814a829b 0x54620384f50a5d)) (q (w 0x5320abccdf01fd 0x2e638980b90efa 0xca0a6c79701fd 0xd3c2ff84510f26) (w 0x36606c81848067 0x3fa0acc5ed0b25 0x196c01c41778556 0xe44c041859302))) (q (q (w 0xd1a062c0c50313 0x4d20c5c5b5183e 0x290402d418d8c96 0x666297865f0eae) (w 0x32fa01fc001007d 0x142427041a1895a 0x7360e48084835b 0xdec1be84ad04bd)) (q (w 0x152c0e48b96839f 0x74e1c486928393 0xafc71a85cf1a39 0x16247b4805504fe) (w 0x38d20edc57d003e 0xa9c31a818b8316 0x3da45cb805505f2 0x3fa0efc01f110a)))) (q (q (q (w 0x1c5c13741e590ae 0x7ce2be824f0866 0x60429e884104c9 0x13bc30880d28303) (w 0x22c3fe40d397e2 0x18bc068408b91da 0x442068c209035e 0xccc30041118326)) (q (w 0x80e32f81ff803e 0x5fe162867102fd 0x1e6c3a489bd0115 0xc1409e87908117) (w 0xf2c1a182d905ba 0x16b41ab420b8b5a 0x9940fb853e841b 0x12e413241f783f2))) (q (q (w 0x246a0c0c18105fa 0x22c47a40818102 0x92c03f408b91ca 0xa3c124407f8be2) (w 0x17c403f8f271bba 0x35c203fc0ff04e2 0x17c40a189790402 0x168404f802e8403)) (q (w 0x2fc088402f8672 0x7842368bc90926 0xccc1ca826d1b2e 0x19c1a6409f8bda) (w 0x1e4330801d00cf 0x84612680ae8223 0x2be1268a91015d 0x444109c1ff09b1))))) (q (q (q (q (w 0x1fcc07690c8842f 0xe54055809e8443 0x8ac04c409f8bda 0x80403f8ac30f5e) (w 0x26203fc21d0286 0x1dc67940ab8466 0x88405587af0286 0x2214275807f01fe)) (q (w 0x7fc2c98b931e4a 0x21dc434887f0bda 0x4440ff407790ea 0x15f47cb8d1c80ff) (w 0x27c4e389810256 0x2bc03f85931726 0x44410b80770bc6 0xaf4366835880ef))) (q (q (w 0x29f42be8f97016a 0x2be38f8bf680ff 0x4ae5ac82c1029d 0x152c2ae80cf1c75) (w 0xbe2a486bf005e 0x33e5ca865f00f2 0x35c0d782770669 0x464104825b1d3a)) (q (w 0x33c32f807700f2 0x94402c414f972a 0x403441380ab0f72 0x1f1c60880ff1dd2) (w 0x1a402687cd14e2 0x223447788f511ca 0x31da02cc661003a 0x22841ae89bf0052)))) (q (q (q (w 0x1ec2034c661003a 0x5210bc8910156 0x85c01480731822 0x9a2113c661003a) (w 0x1a411380ff009a 0x85c4504069a002 0x7a4122802901fe 0x17c5f280691c3e)) (q (w 0x1a6330801d1bde 0x226c3e2804d0ccd 0x198400e805f00d2 0x1e6c15b83be80bf) (w 0x1d5c3aa89b91482 0x37842058e2d0ea6 0x134036840880d3 0x226c4a1890f1012))) (q (q (w 0x1e402c805f00d2 0x20432f8077029e 0x46202cc0cf172a 0x48c00e405f824e) (w 0x1efc02f8e8b0bb6 0x4bc47380ff00e6 0x2e5403b80cf00b2 0x17e52c807880b3)) (q (w 0x1fa034c08b1119 0x16403c806d8bc2 0x37bc800881680b3 0x26e43cd85c70fe6) (w 0x1d4c3aa826d0da6 0x1974716801d0eba 0x2214653887509d6 0x21fc4388869199e)))))) (q (q (q (q (q (w 0x2e4c03b805910ee 0x177c03f81328117 0xaa03fc08b0d1e 0x7c09986c103d2) (w 0x66a015c07700b2 0x30446f78d1d2002 0x4cc00e873117ca 0x1fc43b80f30cba)) (q (w 0xac442801f00ee 0x1b4099402b80b2 0x4ac68e402b8056 0x21d44e7902d1ece) (w 0x196400e80390002 0x15242fa802f1106 0x21fc040887110d2 0x1194716408b90ee))) (q (q (w 0x3cc74e887509d6 0x21fc734808b110a 0x22e040887110ee 0x84467e40cf8196) (w 0x275a08cca2b053a 0xaec3028565092a 0x9341088223131a 0x26e42da80ff0ea6)) (q (w 0x1da45e981dd03c6 0x178408c87f30812 0x21c41dd88691302 0x1b443b88750102) (w 0x22c0678885101e 0x1dc02c807f0056 0x1984014864e8057 0x1de015888b00b3)))) (q (q (q (w 0x1fe19c8a290b41 0xfbc33081b10039 0x38ec1a882190e52 0x164c2ae87330f96) (w 0x17d42a587c100fe 0x1e45ca80770a92 0x3d8407f408b8cbe 0x1ea4014804d0666)) (q (w 0x33e330801d0fea 0x8ec11b830b06e1 0x308c55a8a87155a 0x1d5c3aa8a410f36) (w 0x16dc27c84150a5e 0x225440c88a10f62 0x267c56f88f48233 0x13419980ff11c6))) (q (q (w 0x199406781190052 0x5b40b18661003a 0x20403c808b00ee 0x3fa045c65f172a) (w 0xa40268333202a 0x74045889b0f8a 0x22e03b816d0cc2 0x3c7433080290249)) (q (w 0x224c097816d01fe 0x1de03b8b950116 0x94c05a405f80be 0x197c00e876f00e2) (w 0x271c03c857d0cc2 0x17e5ca807700be 0x1de25480012131 0x22e0fc84b903ed))))) (q (q (q (q (w 0x7f208cc21d0375 0x17c407f4123843a 0x49e10e8262824b 0x2d22095c21d19c9) (w 0x35f407f412f843a 0x6ee10e8c6e829f 0x1d7a0f1c21d1b05 0x8742d441f7843a)) (q (w 0x7f610e904a83f3 0x3fa108c21d1459 0x1b5407f42178dce 0x89e10e88248447) (w 0x20ca117c21d0b81 0x8fc07f4237843a 0x3d610e80f48477 0x29a11fcc4d01fd))) (q (q (w 0x87455340a7843a 0x32610e80c8848b 0x3fa026c04d01fd 0x8742e842479402) (w 0x92e10e856a8493 0x3fa02ac05501fd 0x7c407f4027804e 0x13e02780fe83e3)) (q (w 0x3fa046c08d01fd 0x87402540e181c2 0x68610e81a08097 0x3fa100c20101fd) (w 0x76c07f41f383e6 0x3fe0ef80fe83b7 0x77e004800f03d5 0x17a035c02100d5)))) (q (q (q (w 0x634340405f81aa 0x23c0fa818d8b06 0x368c6a4408f858a 0x1cc11f41eb82ae) (w 0x5b43d78bc510e2 0x21f400b886f0056 0x7fc5c9421d80be 0x93e02f887d049b)) (q (w 0x171c13582b90ec5 0x1b4c4dc879b0f2a 0x14bc3ae87530eaa 0xc041278871081a) (w 0x3b427681eb110a 0x21a443e821d10ea 0x1ebc0b187f310ee 0x5c437802b02da))) (q (q (w 0x17c10941eb80be 0x17c0ff81588427 0x12641998102843b 0x1b4c03e424f892a) (w 0x1abc3ae87530eaa 0x22141098875049e 0x1fcc43b8869043a 0xac0b487d302c6)) (q (w 0x7ac02f801710de 0x21c403981e480fb 0xac0b687af00fa 0x79602f801710de) (w 0x6c0998f070119 0x3cc40789c708a6 0x16340b181e5110a 0xac0b6807d03d6)))))))) (q (q (q (q (q (q (q (w 0x17c43b801710de 0x13b45c38e3c811b 0x1034046887501da 0x1ebc0f5807d10e2) (w 0xac0b1816d0fe6 0x21a4437801710ee 0x197c0ac402b80be 0x8045ed811e80bf)) (q (w 0x44203ec02b02e2 0x2302046c5ed204e 0x2b605681118cc2 0x2bf208fc001038d) (w 0x1312047c08f097a 0x1e40b1c65f01a2 0x1dc26241e58056 0x1e404681e50cbe))) (q (q (w 0x1e433280ad0056 0x13bc31b408d8056 0x21d40f2c0ed015b 0x21d4277822083d7) (w 0x2341fa88828403 0x26040758dfc8427 0x21bc0f8815910e2 0xac04688830cae)) (q (w 0x136404f898081d7 0x84c32b817110de 0x27e046802b1106 0x27c438818903d5) (w 0x195c07588850602 0xdc3f9886910fe 0x84c43e88830056 0x47c4c040eb811a)))) (q (q (q (w 0x178432b8865013e 0x5c4437888301d6 0x34a04fc02b011a 0x21d444280d38c1e) (w 0x329c5c980eb999e 0x23401b87f310d2 0x143468e411f8056 0x7a4437808f0d82)) (q (w 0x5660698874811f 0x23c44286a104ca 0x21bc00d90990a82 0x6e0b880370fe6) (w 0x22c0db820100f9 0x21bc0bf80370fe6 0x21a400d802f110a 0x5c408f809f00da))) (q (q (w 0x5da03ec08d0056 0x22e43781811bfa 0x21c40458e8910e9 0xbc44285b700fa) (w 0x21fc08f887d0036 0x1fcc0b8809f00da 0xac0468869006e 0x1b747a9814e8037)) (q (w 0x56c1c6824712f6 0x77451d402b8292 0x77c054815c805f 0x3d4c42c402b8056) (w 0x5244bd82471062 0x2dc6f2406d9192 0x1394178877a80fb 0x2360bc82d68117))))) (q (q (q (q (w 0x182047c0510f65 0x25ec4e0409f82ca 0x90a054c15f149e 0x59c5d540b781f6) (w 0x7d40c68684823f 0x16144f98b8c829f 0x5762758b6a82b7 0x12c405d813d091d)) (q (w 0x5e62ee81f8827b 0x5fe1e8810d0359 0x160c025819f02f1 0x5fc09783c7026a) (w 0xd3c15485e70066 0x892019c2b90f82 0x10ac0bd404b86fa 0x4be0b78275072e))) (q (q (w 0xce403f82890c99 0x1fe32f8549172a 0x3eb418784a90989 0x7c20bcc88b0cbe) (w 0x128c0d1417b8cbe 0x5fe8118333072a 0x1fd40c0c0fb03a9 0x76427284f91122)) (q (w 0x1c7444741899d8e 0x8f420782ad0f0e 0x14405487b10faa 0x5fc446818900c2) (w 0x6c443865f1126 0x226c0bd88a10b6e 0x40c7d78b951132 0x15fa054d0230cc2)))) (q (q (q (w 0x5943d880cf2042 0x2234000853d02de 0x2a40db84a901a2 0x22843308faf0206) (w 0x2264445865f02f6 0x226c00d8887172a 0x33e0f083328153 0x16d44d581050c51)) (q (w 0x41678f88550e36 0x1ca427285b51eb5 0x41608282f10ef6 0x40c12d80cf111a) (w 0x15247d6807f0cc2 0x226c00d88870cbe 0x224203fc8930152 0x78407a417b86c2))) (q (q (w 0x3d61a683330702 0x139427581811121 0x223442a8f5b00c2 0x227c330810301ea) (w 0x1fc450865b0b6e 0x2264445865f1126 0x226c00d8887172a 0x5e60bc807f8152)) (q (w 0x2e0c202809f1075 0x6dc25480010a7a 0x227c330810301a2 0x5e4450865b0b6e) (w 0x197c054823100fe 0x221c5ca88991116 0x1fe06a889b0036 0x40c33680850001)))))) (q (q (q (q (q (w 0x1fc02f86610052 0x1e432f85490f82 0xd4491405f81aa 0x136026807e806b) (w 0x13404fc02113c5 0x23c0ba40a98036 0x3d4453896500e6 0x2e54452807913c6)) (q (w 0x2a400d88ad00be 0x19a047c01b013e 0x7b40e0406791c2 0x25741d384691096) (w 0x2e47398e2d0b72 0x19c47a8b111702 0x3fac14f875d0f0e 0x1fc49e88451266))) (q (q (w 0x2e5403c866500be 0x40c026808f0462 0x234407a40678cc2 0x3e3c0e98046813f) (w 0xa468083a709e2 0x102c7398e2d02a2 0x26ac04f88ed1622 0x1c6c49287351482)) (q (w 0x32e46c087130e32 0x8c4330810300ce 0x1e402f807f0cbe 0x11e5ca804d011e) (w 0x19e46a80f500f1 0x36c2af861f00c9 0x35c0d782e70d26 0x2024204890f0412)))) (q (q (q (w 0x19c477802900a2 0x360455586610206 0x11c4a189371f4e 0x1e402f807f0cbe) (w 0x11e5ca804d011e 0x11c48e80351235 0x17c03f8b95009a 0x243201ac0d5011e)) (q (w 0x3e046c08a531056 0x4ec2bb867d0c6a 0x16641a487191482 0xd24156871500d2) (w 0x5944a68061059a 0x14f420283e902de 0x6dc0008b83211e 0x164081830f01a2))) (q (q (w 0x13433080790052 0x1fc32f8b950036 0x164a014c0d5006a 0xd60148f0b0cbe) (w 0x72c0a781b108ed 0x3c1c12485cd0b12 0x15f42f0856f048a 0x8340e48302808f)) (q (w 0x11c22986610206 0xa45ca888b006a 0xd6014802d00f2 0x7ca026c1650259) (w 0xb4443405981c2 0x224202fc0290036 0x1254258836110ca 0x224c038822b00aa))))) (q (q (q (q (w 0x198401681031142 0xa403c85e1006a 0x1b202ac65f00be 0x29cc42c80cd0056) (w 0x197c02a802100b2 0xa42f080350036 0xb22015c05f00f2 0x1eb40e884cf186e)) (q (w 0x1560388f69172e 0x12c40d8827702f5 0x1c41158055092a 0xb408188a11126) (w 0x17cc488801b0cc2 0xac108845300be 0x2e5403c80350052 0x2e0c262402b81aa))) (q (q (w 0x197c3208197034e 0x17cc4888b95006a 0xa6015802900f2 0x137a015c81307fd) (w 0x40443a402d88a2 0x4cc434859302ee 0xd601481250036 0xd601a817f0c01)) (q (w 0x205a025c3810095 0x6e41cc82070136 0x21bc04281130096 0x10540a940558a92) (w 0xa443f801b0f5e 0x28c40ee808880b3 0x2c643d1822b046a 0xbe42db84eb155a)))) (q (q (q (w 0x164c432888510ea 0x21fc43b8b9310fa 0x6c435886910f2 0x5c01a81250052) (w 0x3b403140358052 0x7c43a8885088a 0x745c98bc51b46 0x21a400d886b028a)) (q (w 0xd401b87f310de 0xbc58c405f8052 0x16dc07684ef0d4a 0x7c40bb888510ea) (w 0xbdc02f887d0406 0x21a443f80370fe6 0xd4014801b10d6 0x32a017c029002e))) (q (q (w 0x6c08040358406 0x104a02fc02910d2 0xdc3c787f30772 0x57402f40638846) (w 0x21d4442806310ee 0x21a410188650b26 0x494014801b10d6 0xbe0148017005e)) (q (w 0x17e43a85930201 0x21a44418203030a 0x52c2f680290036 0xa400b80291106) (w 0x196014824c80c7 0x842033cc7d0c99 0x4600f84530022 0x19b2034c1b70c01))))))) (q (q (q (q (q (q (w 0x8e2036cd271bb2 0x1c618381930322 0x1fe1fb82d90549 0x15f42f184190055) (w 0x19e033827a8113 0x19c19d805500d9 0x18c01780f50a92 0x31ca033c02910de)) (q (w 0x2d3c3f987d3049e 0x39dc5dd408f82c2 0x1fcc0fd815f0cda 0x23c3d78415052a) (w 0x21fc43b886f0282 0xcea047c54b0a92 0x23a022c045012e 0x11443a85ed12a6))) (q (q (w 0x19c005809b00aa 0x9cc44281ff01ea 0x21fc719887d0462 0x21a443c886f10ee) (w 0x18c014801b10d6 0x18a022c02f00ca 0x156014886f00fe 0x1a3c0ae820b10e9)) (q (w 0x21ac0318055110a 0x15601488690036 0x1fcc07d82090059 0x139427c88750356) (w 0x445b5815d0112 0x21dc02a8035110a 0x6c435886910de 0x11401783f70052)))) (q (q (q (w 0x178c015401180c6 0x18c03480108057 0x6fc00c80d8805b 0x1bdc0ca80e501d2) (w 0xbdc719887d1ac2 0xdc3f98b930462 0x21ac434881510fe 0x4401780290036)) (q (w 0xec0154019805a 0xb540168641026a 0x642b484230afa 0x18c1fb80110d8e) (w 0x682008c029002e 0x6c43540198b06 0x1443f9402b8052 0x197406987af003a))) (q (q (w 0x221443a8d01047a 0xa44348157047e 0xc439a80ae805b 0x8f424e81990172) (w 0x293c3d787d304fe 0xeec3f9805119e6 0x21a4332801b205a 0x444388879102a)) (q (w 0xa400f8c110902 0x16402880f2805f 0xc60088029110a 0x1ebc13f823d19c1) (w 0x1fcc0288cf3149e 0xc4172902d005e 0x6c8128c110446 0x21c400f88690266))))) (q (q (q (q (w 0x39a4016887d08a6 0xa4015887f0022 0xa443b402d8c02 0x205a016c02d005f) (w 0x21d438480b301ba 0x22145ef8d010aee 0x30441188869199e 0x44734866f1106)) (q (w 0xb400d886b10fe 0x19aa01ac029003e 0xb9437d84e50c2e 0x40b417b89b110ea) (w 0x1cc3d780510fe6 0xd4719887d0062 0x205443480b90e0a 0x39a4337823110e2))) (q (q (w 0x6c4358011005a 0xbc300802910fe 0x21d40988884805b 0x21f481181770b26) (w 0xa44348871029a 0xbe015802d0022 0xa4018ce6902f9 0xd6017802b0022)) (q (w 0x340443e803310e9 0x39a4082888504e6 0xa4434887910e2 0xac118802d0022) (w 0xa443f8035005e 0x39a016c02910ee 0xac40a9402fa0ea 0x21d40f288848067)))) (q (q (q (w 0x5dc0f882f710fa 0x21c409987f3029a 0x6c4358869006e 0x21fc01680110052) (w 0x3b46b040358052 0x2e4c17b88751c66 0x260411887f30072 0x21ac43480370266)) (q (w 0xd401680290036 0x3aa01ac02910fe 0xf1429e403b847e 0x182022c4a904aa) (w 0x4e400d82f10ef6 0xca02ac01b00c2 0x312c0868265161e 0x2743458453102e))) (q (q (w 0x44014801b047e 0x409481184a91822 0x197400e802d006a 0x1fcc0ac88688067) (w 0x4bc05f8115009e 0xa44c28b0f011a 0x9fa02cc65d003a 0x114c520822300b6)) (q (w 0x8f46c5803b0e32 0x21ac43487af0fe6 0x59400880290036 0xcc02c804502d6) (w 0x197400e84a90022 0x14f2019c02d006a 0xee0b7831b04ca 0x11600880291bfd)))))) (q (q (q (q (q (w 0x15dc435823117bd 0x95429e84050e12 0xa400d816f025e 0xd432e801d0952) (w 0xcc0228033005a 0xf405687f28067 0x13c030887110ea 0x15240718095022a)) (q (w 0x40944c28b0f0412 0x13e00880290036 0x12cc25c82650505 0x8c4021403b8076) (w 0x1504359861f080a 0x4400d830f041e 0x2e4c046804f02de 0xb401980350076))) (q (q (w 0x6cc11088748087 0xa0c02a84e50272 0x2e4c02184b30972 0x6c046804f0076) (w 0xcc01680350052 0x8248128045006b 0xbc44240438066 0x21a401b8871007a)) (q (w 0x44014801b10d6 0x10c02290250a92 0x21fc0168033006a 0xb6014886f0052) (w 0xb2017c029002d 0x76a016c029002e 0xce01680290036 0xb401480ff10d1)))) (q (q (q (w 0x37f2015c0330056 0xbc015403380a2 0xcc00e402b8266 0xbe014801110e2) (w 0x2c8c17d813d0739 0x114c0638e850092 0x301409580b50232 0xa4c2f0857d0022)) (q (w 0xa400f8f69172e 0x19740174033805a 0xac099802d009a 0x7440c58884805f) (w 0x3044019827f0b12 0xa9c31a865d003a 0x1fcc17b8f69172e 0x6c4358869003e))) (q (q (w 0x4cc016857d0052 0xa400b802b005e 0x21a4062805e803b 0x178400e80290036) (w 0x74432402b805a 0x2e4a017c02d0bc2 0x3140164033803a 0xabc2044035803a)) (q (w 0x2214389871509de 0x11417581f1068e 0x1ec4c080a5038e 0xd443a803d01da) (w 0x21c401b87f305ee 0xa400d886b10d2 0xac00e802d0022 0x2212015c029002e))))) (q (q (q (q (w 0xb410b854902ba 0x6c435801d0056 0x21d443b801710d2 0x14b201ac029005e) (w 0x1c744d583470116 0x125475787770eea 0x1ccc3e58545054e 0x15f40ae8885008e)) (q (w 0xd4019887d1c66 0x74016802f10ea 0x21a400d886b0056 0x21dc0088871002e) (w 0x104c44240358052 0x6c4358f0b0b26 0x1343f9801710d2 0x21d4019887d0776))) (q (q (w 0xa40088871005e 0x74015803505c6 0x1394309401d805a 0x740228e33014a) (w 0x3b4019887d0776 0x1fcc17b802f10ea 0x21a44388035009a 0x44014801b10d6)) (q (w 0x1682008c02b005a 0x21bc008401b80da 0x7618980118052 0x42014c31d0021) (w 0xfe4008402b8d2e 0xbe0878010805b 0x42019c10b0021 0x41c008403581f2)))) (q (q (q (w 0x10e1748010807b 0x42022c68d0021 0xbbc00840498646 0x13e34c8010809b) (w 0x4202ac2d10021 0xc5400840598632 0x17e0f7801080b7 0x42030c3210021)) (q (w 0x189400840639416 0x19e69b801080cb 0x42034cd2f0021 0x6ec008406d973a) (w 0x1fe6d8801080f7 0x42044cdcf0021 0x384c008408b9b86 0x23e0fb8010811b))) (q (q (w 0x4204ace790021 0x7f4008409b99da 0x27e1e48010813b 0x42052c98b0021) (w 0x2c4c00840a9a136 0x2be5338010815b 0x42059c2270021 0x13cc00840b5845e)) (q (w 0x31653080108173 0x42037c06f0021 0x8dc00840c78536 0x33615180108197) (w 0x42068ca1f0021 0x1f4400840d38476 0x366439801081af 0x4206dc1090021))))))))) (q (q (q (q (q (q (q (w 0xb6c00840a38146 0x106020801081bb 0x42070c1e70021 0x28400840e58496) (w 0x9e01380108143 0x42073c9f50021 0x3dc008405d80ba 0x3a62768e3c8023)) (q (w 0x50a02dc05b0115 0x9c367408b82d6 0xa347d240d381a6 0x3960d2804501ca) (w 0x32200ec01d0ca1 0x27c19f40c98bda 0x3ae027826513be 0x24a2014c0290c99))) (q (q (w 0x3b62a7855120b6 0x19a079c18f01ad 0x13b40da40f58cbe 0x21ac3f988750462) (w 0x197c00f887110ee 0x2c207bc38f01a6 0x27c09a40f98736 0x32c0258173013a)) (q (w 0x6407b804501a6 0x40c04a80d308a6 0x1413e807a8097 0xa4069804b0006) (w 0x2c2001c045012a 0xf407a839b0182 0xfcc35b404b805e 0x9f40498137038a)))) (q (q (q (w 0xc06c804903f6 0x34c08180190096 0x11404a802908a6 0x2a0407940038cba) (w 0x33bc022c02b019a 0x1ee27c88c48093 0x1fcc442887f10fa 0x12432f887710d6)) (q (w 0xc069810300a2 0x3cc04b81468093 0x462049c0d30166 0x25e35e8dd102b6) (w 0x2760a3811f0285 0x114c06980970125 0x124240809d012a 0x9f40d281228127))) (q (q (w 0x1af404bc0b301ae 0x51c01180250aea 0x114c04e8093000a 0x34c0248481012a) (w 0x51c05f8efa800b 0x26405b88748047 0x21fc3d7887d0032 0x60c32f8877110a)) (q (w 0x14c0a381430176 0x2c229894d01ae 0x21f404c88748017 0x21dc442887f0f5e) (w 0x8c005804f0cbe 0x14069894d0006 0xe3678cef012a 0x209c3a883db1061))))) (q (q (q (q (w 0x40a002c82d137e 0xc005c65d0096 0x40c00f83328007 0x554001865d0cbe) (w 0xf407c40038266 0x11c108401f805e 0x2a04367402581a6 0x1262f081e2808f)) (q (w 0xae0158b890005 0x7a022c0450d9d 0x94099401f8182 0xac2298003004b) (w 0x21d4074887c8007 0x372015c8710fe6 0x902025c0e504fa 0x17c3988127003a))) (q (q (w 0x16e0d2805a8127 0x16c093801d0019 0x8c09987310126 0x114069804b05e6) (w 0x11422980250006 0x1b3c67786cf1502 0x2fba00ec0f50007 0x7c001402382da)) (q (w 0x2c3c001c6cf003a 0x34c32f8dfe803b 0x3aa00fc003025e 0x34c02780970032) (w 0x2e0a00cc00308a6 0x12a438486231ca2 0x22143bc8e62804b 0x21ac3f9887510fa)))) (q (q (q (w 0x34c00c80250cbe 0x29c45740198006 0x34c02284530032 0x1a4099801f003a) (w 0x30c0a340198006 0x34a00cc0470032 0x6402284530192 0x663678cef0d9e)) (q (w 0x6600c808b0005 0x62001cf2f0005 0xe005800316da 0x26fc05484ef0afd) (w 0x2243b08827002a 0xf40198063014a 0x26c10d80068017 0xc5c9400781c2))) (q (q (w 0x6606d82c2802b 0x762a5835f1e72 0x1b200fc0030399 0x1b143b340258006) (w 0x16c41d0857b00ea 0x98424a8b51037a 0x86433683bb0b6a 0x7c00088ab0c16)) (q (w 0x34c45380550052 0x22c433280210902 0x1164b2800300ba 0x139403f82f11d8d) (w 0x18840ea811d00a6 0x11e0108055005e 0x29042ca821f1569 0xf6c3a987570f4a)))))) (q (q (q (q (q (w 0x16dc02388ab0776 0x1744b280451172 0x8406988a70006 0xc03680151162) (w 0x482022c8ad1422 0x278a023c149015a 0x2c3c5644045808a 0x12a40698c110112)) (q (w 0x50a025c04513c6 0x5bc5f7804f8112 0x40a029c0d31562 0x11445380531942) (w 0x74404140458096 0x1614158873303ae 0x9841f983eb1076 0x1ad410c8bbb05e2))) (q (q (w 0x7c30580010b6a 0x8402a854b0052 0x34c001805d0462 0x187c5ec8f5e8097) (w 0x2c7c09a84e5042a 0x18840e781d5075a 0x154069802f035e 0x4fa029c0210006)) (q (w 0x37844d5805100e6 0x844b98f5f0e36 0x2f3c42a40638816 0x21f444286630b6e) (w 0xab415a881510f2 0x174010848101a6 0x45c3ef40698006 0x18c03487ed0fca)))) (q (q (q (w 0x8433280d300a6 0x14e025800300ba 0x1394521802f03a9 0x1efc02885cb0c4e) (w 0x14c48d892300e6 0xc02e802101a6 0x14e02280150096 0x377c0288fc901e1)) (q (w 0x1c643cd8a41156a 0x23d44768da70e2a 0x14c47387db10e2 0x8c401080150096) (w 0x34c022800300ba 0x70c7168e8a80a7 0x139438d88671356 0x39dc1788bbb068e))) (q (q (w 0x67c043808d092a 0xa400e82a70592 0x11402a80d30a96 0x14c02381030006) (w 0x2ad4442401d802a 0x1d5c1568a4110fa 0x8c424c8373169a 0x3a2c7b68f210816)) (q (w 0x40c023801d1e02 0x54069804500a6 0x37a43378534803b 0x1cb45fb83b90172) (w 0xf7c23483a7074a 0x2e047398c2b09ca 0x8c4240840b1ebe 0x1c6c4d587130e6a))))) (q (q (q (q (w 0x25cc38c8a4101da 0x11449089e10042 0x742d9801501a6 0x744c0800300ba) (w 0x860b1801d804a 0x34c438803b1bf9 0x2604010c01d0042 0xec03c80388077)) (q (w 0x1312010c0210006 0x20ac740403b8096 0x2ad431a8807121a 0x29042bb8f830cfa) (w 0x5940b787191856 0x14f41188da7080a 0x402e82ad1706 0xc06980910952))) (q (q (w 0x54022801d0076 0xee06a84c50042 0x16d41788be90f5d 0x4e40d4877b0506) (w 0x152c316830f0972 0x21fc11880170006 0x1de4442404781a6 0x1fcc43f8875008e)) (q (w 0x5c438887d006e 0x34c00a80450076 0xc036801d0042 0x34c09790b8802f) (w 0xee00b801d1302 0x3ea401b87790fe5 0x3edc03c89931f46 0x7402280d30076)))) (q (q (q (w 0x8a400b8021002a 0x19200bc025002e 0x5e00180170bda 0xc3bd801f0001) (w 0x6bc58f80de803b 0x7e0018055039e 0x72008c16d0021 0x15435f85ed00b2)) (q (w 0xbc00f401d8006 0x3402f805a803f 0x34c0f48c11016a 0x3600180a30142) (w 0x8cc3b683370f79 0xa14102822d1f56 0x30f455a8c23030e 0x238c7c185b7155a))) (q (q (w 0x29043cd814302da 0x1d5c3aa87350f4a 0x3424a852d0ea6 0x17b433280d30102) (w 0x290c036805d0d7e 0xc02a80af003e 0x8c6ef400d803a 0x1ef2002c52f000a)) (q (w 0x2ad42218233099a 0x3041cd88e30926 0x30f431a80710046 0x26e4520879b2196) (w 0x143a987570eaa 0x340718033007a 0x1afc2f6808101a6 0x7c521806d00ba))))))) (q (q (q (q (q (w 0x740018055015e 0x239c0088daa800b 0x1afc2f680d3000a 0x254262800300aa) (w 0x5b40034005802e 0x160028078800f 0x154572801f00ed 0x3cbc00b400d8006)) (q (w 0x5c00684c48023 0x20fa002c00500f2 0x26e43d7802b02da 0x21c4297875300e6) (w 0x1b45c985ed1cd2 0x21d427686bf01a6 0x2bc3f988770072 0x1400b800300aa))) (q (q (w 0x8cc78c87ae801b 0x39a42fc82f10456 0x2042f685b7155a 0x1b45c986bf10fe) (w 0x21dc44284f901a6 0xc02a80af0fe6 0x1d5c3aa8a410f36 0x221424c84f90a5a)) (q (w 0x21dc00680410206 0x2bc00287f30fa6 0x15c6fe400d802e 0x5c406980390002) (w 0x3402a8ae510e2 0x7600280170006 0x19c4c080071bf9 0x2b94438801d0022)))) (q (q (q (w 0xc02a800501a6 0x1608d800d002e 0x7d416385070031 0x15401480850a96) (w 0xc3a003c0050006 0x360028003097a 0x1400180bb05cd 0xfbc0fa87ca8023)) (q (w 0x18400d87290aba 0x17b4130803f0432 0x1afc01482c7011e 0x15406980070a96) (w 0x1fca003c003000a 0x198436589eb00f6 0x3a2c062815f002f 0x3c040698103000a))) (q (q (w 0x1c008810313c6 0x352c0274011802a 0x22ac05587b302ce 0x22b445888b31172) (w 0x1200cc00501a6 0x19c0a1401b9342 0x760028d4b0cc2 0x1b2c4f580ef0e55)) (q (w 0x40c745801d0cc2 0x4400c82310036 0x6e0698015000e 0x12c405e800b028d) (w 0x2e00380050176 0x2c08180171d15 0x57c0b3801901a6 0x5400380050036))))) (q (q (q (q (w 0xc02a8ae50022 0x21fc02e84c4800f 0x322003c003000e 0x1c508400b819e) (w 0x1e401889208023 0x2ec02e84a50016 0x1c002800301a6 0x1b400380111302)) (q (w 0x14f2003c11b0006 0x1400184ab0002 0x340b5806f1302 0x600380050522) (w 0x13402180350679 0xb40c7819b033a 0x154000897b01ce 0x1c0b5807d0006))) (q (q (w 0x40340024001800a 0x191c65440078002 0x5a44c0866101c2 0x1c08180d3000a) (w 0xc02a8ae50002 0x2001c36f0003 0xdd400040058012 0x261b68000800f)) (q (w 0x2005c3690001 0x3c000400d86f2 0x460098000801f 0x21ba009c36b0001) (w 0x4a446040158222 0xadc47040178002 0x29043cd85a102da 0x1d5c3aa865f114a)))) (q (q (q (w 0x12545978e7301fa 0x417402887d9098e 0x34403588c1018e 0x2324205809511a2) (w 0x2400180010ea2 0x1c0088005001e 0x22f43308013001a 0x44002800f1dd6)) (q (w 0x198400b40078002 0x1e000886f000e 0x1c004c0270029 0xc00280490002) (w 0x383c00080090016 0x130016 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h59 h79 h91 h95 h111 h115 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3951,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,(R (R Z2009 u71 71) u111 111),Z2904⟩,⟨⟨(R Z401 u71 71),(R Z4047 u91 91),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1299 18),Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,Z1510,Z2359,Z3560⟩,⟨Z823,(R u98 Z1739 98),(R u115 Z2680 115),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z2947⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,(R u59 Z1356 59),Z2250,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z704,Z4139,Z704,Z704⟩,Z1535,Z2379,Z3632⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2735,Z3878⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4013,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1211,Z2063,Z2992⟩,⟨⟨(R u79 Z556 79),Z4082,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1437,Z2270,Z3317⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z4163,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,Z1620,(R (R Z2486 u111 111) u128 128),Z3703⟩,⟨(R u18 Z974 18),Z1880,Z2779,Z3911⟩⟩,⟨⟨⟨Z282,Z4030,Z282,Z282⟩,Z1230,Z2116,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z617,Z4102,Z617,Z617⟩,Z1479,(R Z2326 u111 111),Z3456⟩,⟨(R u79 Z805 79),(R u34 (R u1 Z1663 1) 34),(R u115 Z2624 115),Z3767⟩,⟨Z1032,(R u98 Z1932 98),(R u127 (R u115 Z2837 115) 127),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2018,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4051,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),Z2211,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z657 79),Z4124,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1516,Z2364,Z3594⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2691,Z3847⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3995,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1181 u71 71) u95 95),Z2051,(R Z2959 u123 123)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,Z1395,Z2255,Z3211⟩,⟨⟨Z709,Z4145,Z709,Z709⟩,Z1540,Z2453,Z3641⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2747,Z3896⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4017 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1215,Z2088,Z2998⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,(R Z1441 u91 91),Z2276,Z3325⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R (R Z1630 u31 31) u64 64),(R u115 Z2525 115),Z3735⟩,⟨(R u82 Z997 82),Z1887,Z2787,Z3916⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4034 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1234,(R u34 Z2128 34),(R u59 Z3074 59)⟩,⟨⟨Z626,Z4106,Z626,Z626⟩,(R Z1495 u95 95),Z2331,Z3491⟩,⟨(R u79 Z809 79),(R u98 (R u65 Z1689 65) 98),(R u115 Z2633 115),Z3794⟩,⟨Z1046,(R u98 Z1942 98),(R u127 Z2846 127),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),Z2025,(R u59 Z2916 59)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),(R u127 Z3162 127)⟩,⟨⟨Z663,Z4130,Z663,Z663⟩,Z1526,Z2369,Z3613⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 Z1778 115),(R (R Z2721 u55 55) u61 61),Z3857⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,Z1191,Z2055,Z2963⟩,⟨⟨(R Z510 u66 66),Z4074,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1404,Z2259,(R Z3224 u128 128)⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,Z1546,(R (R Z2460 u47 47) u64 64),Z3651⟩,⟨Z934,(R u98 Z1836 98),Z2751,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4021,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1222,Z2096,Z3015⟩,⟨⟨Z600,Z4094,Z600,Z600⟩,(R Z1445 u91 91),(R (R Z2302 u47 47) u61 61),Z3337⟩,⟨Z791,Z1644,(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨(R u82 Z1007 82),Z1898,Z2795,Z3922⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4038 u91 91),(R u7 Z307 7),(R u7 Z307 7)⟩,Z1248,(R u98 Z2151 98),(R u59 Z3081 59)⟩,⟨⟨Z638,Z4111,Z638,Z638⟩,Z1500,Z2341,Z3505⟩,⟨(R u79 Z813 79),(R u34 Z1720 34),(R (R u115 Z2644 115) u123 123),Z3803⟩,⟨Z1058,(R u98 Z1949 98),(R u127 Z2852 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1120 82),Z2040,(R u59 Z2928 59)⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),Z2230,(R u127 Z3166 127)⟩,⟨⟨Z694,Z4134,Z694,Z694⟩,Z1530,Z2375,Z3617⟩,⟨(R u82 Z901 82),(R u115 Z1791 115),Z2729,Z3873⟩⟩,⟨⟨⟨Z187,Z4009,Z187,Z187⟩,Z1200,Z2059,Z2972⟩,⟨⟨(R u79 Z543 79),Z4078,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1413,Z2266,Z3228⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,Z1550,Z2476,Z3684⟩,⟨(R u115 Z962 115),Z1852,Z2756,Z3906⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4025,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1226,Z2109,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z613,Z4098,Z613,Z613⟩,(R (R Z1470 u31 31) u61 61),Z2320,Z3434⟩,⟨Z795,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3762⟩,⟨(R u82 Z1011 82),Z1903,Z2802,Z3927⟩⟩,⟨⟨⟨(R u7 Z362 7),(R Z4042 u91 91),(R u7 Z362 7),(R u7 Z362 7)⟩,Z1280,(R u98 Z2158 98),Z3113⟩,⟨⟨(R u79 Z647 79),Z4115,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1504,Z2345,Z3538⟩,⟨Z818,(R u98 Z1732 98),Z2665,Z3817⟩,⟨Z1069,(R u7 Z1962 7),(R (R Z2883 u55 55) u64 64),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R (R Z2010 u71 71) u111 111),(R Z2906 u128 128)⟩,⟨⟨(R Z402 u71 71),(R Z4048 u91 91),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1303 18),Z2198,(R Z3121 u123 123)⟩,⟨⟨Z653,Z4121,Z653,Z653⟩,Z1513,Z2361,Z3572⟩,⟨Z829,(R u98 Z1740 98),(R u115 Z2681 115),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1177 u95 95),Z2045,Z2948⟩,⟨⟨Z460,Z4065,Z460,Z460⟩,(R u59 Z1357 59),Z2252,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,Z1536,Z2380,Z3633⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2743,Z3879⟩⟩,⟨⟨⟨Z194,Z4014,Z194,Z194⟩,Z1212,Z2064,Z2994⟩,⟨⟨(R Z562 u91 91),Z4083,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1438,Z2271,Z3319⟩,⟨⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z4164,(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111)⟩,(R Z1627 u31 31),(R Z2487 u128 128),Z3704⟩,⟨(R u18 Z981 18),Z1881,Z2781,Z3913⟩⟩,⟨⟨⟨Z288,Z4031,Z288,Z288⟩,Z1231,(R u34 Z2119 34),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1490,(R Z2328 u111 111),Z3458⟩,⟨(R u79 Z806 79),(R u34 (R u1 Z1666 1) 34),(R u115 Z2626 115),Z3773⟩,⟨Z1038,(R u98 Z1936 98),(R u127 Z2840 127),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z2019,Z2912⟩,⟨⟨(R u1 Z424 1),Z4052,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),(R u127 Z3153 127)⟩,⟨⟨(R u79 Z658 79),Z4126,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1519,Z2365,Z3595⟩,⟨(R u18 (R u1 Z840 1) 18),Z1753,Z2699,Z3848⟩⟩,⟨⟨⟨Z146,Z3996,Z146,Z146⟩,Z1182,Z2052,(R Z2960 u123 123)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,Z1399,Z2256,Z3221⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,Z1541,(R (R Z2456 u47 47) u64 64),Z3642⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2748,Z3899⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,Z2091,Z3003⟩,⟨⟨Z595,Z4089,Z595,Z595⟩,(R Z1442 u91 91),(R (R Z2297 u47 47) u61 61),Z3327⟩,⟨Z788,(R (R Z1631 u31 31) u64 64),Z2539,Z3738⟩,⟨(R u82 Z998 82),Z1892,Z2788,Z3917⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4035 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,(R u34 Z2137 34),(R u59 Z3075 59)⟩,⟨⟨Z627,Z4107,Z627,Z627⟩,(R Z1496 u95 95),Z2332,Z3493⟩,⟨(R u79 Z810 79),(R u98 (R u65 Z1692 65) 98),(R u115 Z2636 115),Z3799⟩,⟨Z1051,(R u98 Z1943 98),(R u127 Z2847 127),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1114 82),Z2028,Z2922⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),(R u127 Z3163 127)⟩,⟨⟨Z664,Z4131,Z664,Z664⟩,Z1527,Z2370,Z3614⟩,⟨(R u82 (R u65 Z866 65) 82),(R u115 Z1780 115),(R (R Z2722 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z184,Z4003,Z184,Z184⟩,Z1192,Z2056,(R Z2964 u123 123)⟩,⟨⟨(R Z511 u66 66),Z4075,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1407,Z2261,(R Z3225 u128 128)⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,Z1547,(R Z2461 u64 64),Z3661⟩,⟨(R Z941 u51 51),(R u98 Z1837 98),Z2752,Z3903⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4022,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1223,Z2102,Z3016⟩,⟨⟨Z604,Z4095,Z604,Z604⟩,Z1447,Z2307,Z3339⟩,⟨Z792,Z1646,(R u34 (R u18 Z2561 18) 34),Z3758⟩,⟨(R u82 Z1008 82),Z1899,Z2799,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4039 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1259,(R u98 Z2152 98),Z3085⟩,⟨⟨(R Z639 u15 15),Z4112,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1501,Z2342,Z3521⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),(R (R u115 Z2645 115) u123 123),Z3806⟩,⟨Z1063,(R u98 Z1950 98),Z2859,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1121 82),Z2041,Z2943⟩,⟨⟨(R u65 Z449 65),Z4061,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,Z2236,Z3175⟩,⟨⟨Z695,Z4136,Z695,Z695⟩,Z1532,Z2376,Z3618⟩,⟨(R u82 Z902 82),(R u115 Z1792 115),Z2730,Z3874⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4010,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1201,Z2060,Z2977⟩,⟨⟨(R u79 Z545 79),Z4079,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1432,Z2267,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z751 79),Z4160,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1551,(R (R Z2482 u111 111) u128 128),Z3686⟩,⟨(R Z964 u91 91),Z1866,Z2761,Z3907⟩⟩,⟨⟨⟨Z275,Z4026,Z275,Z275⟩,Z1227,Z2112,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z614,Z4099,Z614,Z614⟩,(R (R Z1471 u31 31) u61 61),(R Z2323 u111 111),Z3439⟩,⟨Z796,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3763⟩,⟨Z1021,Z1905,Z2804,Z3928⟩⟩,⟨⟨⟨Z398,(R Z4043 u91 91),Z398,Z398⟩,(R Z1282 u91 91),(R u98 Z2160 98),Z3117⟩,⟨⟨(R u79 Z648 79),Z4116,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1506,Z2356,Z3540⟩,⟨Z819,(R u98 Z1735 98),(R Z2671 u51 51),Z3823⟩,⟨Z1070,(R (R Z1979 u47 47) u55 55),(R (R Z2884 u55 55) u64 64),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2011,(R Z2907 u128 128)⟩,⟨⟨(R Z403 u71 71),(R Z4049 u91 91),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1306 18),Z2200,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z654,Z4122,Z654,Z654⟩,Z1514,Z2362,Z3589⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),(R u115 Z2682 115),Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1179 u71 71) u95 95),Z2046,Z2955⟩,⟨⟨Z471,Z4066,Z471,Z471⟩,(R Z1362 u31 31),Z2253,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z706,Z4143,Z706,Z706⟩,Z1538,Z2381,Z3637⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2744,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4015,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1213,Z2076,Z2995⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,Z1439,Z2273,Z3321⟩,⟨⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z4165,(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111)⟩,(R (R Z1628 u31 31) u64 64),Z2488,Z3706⟩,⟨(R u18 Z983 18),Z1882,Z2782,Z3914⟩⟩,⟨⟨⟨Z293,Z4032,Z293,Z293⟩,Z1232,(R u34 Z2125 34),Z3071⟩,⟨⟨Z624,Z4104,Z624,Z624⟩,Z1493,Z2329,Z3488⟩,⟨(R u79 Z807 79),(R u34 (R u1 Z1668 1) 34),(R u115 Z2630 115),Z3774⟩,⟨Z1043,(R u98 Z1937 98),(R u127 Z2841 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1108 82),Z2020,(R u59 Z2914 59)⟩,⟨⟨(R u1 Z426 1),Z4053,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),(R Z2218 u111 111),(R u127 Z3154 127)⟩,⟨⟨(R u79 Z659 79),Z4128,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1520,Z2367,Z3596⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1770 u51 51),Z2700,Z3849⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,Z1189,Z2053,(R Z2961 u123 123)⟩,⟨⟨(R Z507 u66 66),Z4070,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1400,Z2257,Z3222⟩,⟨⟨Z716,Z4147,Z716,Z716⟩,Z1542,(R (R Z2458 u47 47) u64 64),Z3644⟩,⟨Z917,(R u98 Z1828 98),Z2749,Z3900⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4019,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,Z2093,Z3004⟩,⟨⟨Z597,Z4090,Z597,Z597⟩,(R Z1443 u91 91),(R (R Z2299 u47 47) u61 61),Z3328⟩,⟨Z789,(R Z1632 u64 64),(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u82 Z999 82),Z1893,Z2793,Z3918⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4036 u91 91),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1236,(R u98 Z2145 98),(R u59 Z3079 59)⟩,⟨⟨Z628,Z4109,Z628,Z628⟩,(R Z1497 u95 95),Z2333,Z3495⟩,⟨(R u79 Z811 79),(R u98 (R u65 Z1694 65) 98),(R (R u115 Z2641 115) u123 123),Z3800⟩,⟨Z1052,(R u98 Z1944 98),(R u127 (R u115 Z2849 115) 127),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3983 u91 91),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1115 82),Z2031,(R u59 Z2926 59)⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),Z2223,(R u127 Z3164 127)⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,Z1528,Z2371,Z3615⟩,⟨(R u18 Z891 18),(R u115 Z1789 115),(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,Z1197,Z2057,Z2965⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,Z1411,Z2262,(R Z3226 u128 128)⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1548,Z2472,Z3680⟩,⟨(R u115 Z950 115),(R u98 Z1838 98),Z2753,Z3904⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4023,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1224,Z2103,Z3017⟩,⟨⟨Z607,Z4096,Z607,Z607⟩,Z1455,Z2309,Z3341⟩,⟨Z793,Z1649,(R u98 (R u82 Z2577 82) 98),Z3759⟩,⟨(R u82 Z1009 82),Z1900,Z2800,Z3924⟩⟩,⟨⟨⟨(R u7 Z319 7),(R Z4040 u91 91),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1268,(R u98 Z2154 98),Z3111⟩,⟨⟨(R u79 Z645 79),Z4113,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1502,Z2343,Z3524⟩,⟨Z815,(R u98 Z1730 98),(R (R u115 Z2646 115) u123 123),Z3808⟩,⟨Z1064,Z1955,(R (R Z2880 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3987,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2042,Z2944⟩,⟨⟨(R u65 Z450 65),Z4062,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u59 Z1345 59),Z2241,Z3177⟩,⟨⟨Z698,Z4137,Z698,Z698⟩,Z1533,Z2377,Z3619⟩,⟨(R u82 Z903 82),Z1794,Z2731,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4011,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,Z2061,Z2978⟩,⟨⟨Z547,Z4080,Z547,Z547⟩,Z1433,Z2268,(R u127 Z3254 127)⟩,⟨⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z4161,(R (R u79 (R Z771 u71 71) 79) u95 95),(R (R u79 (R Z771 u71 71) 79) u95 95)⟩,Z1552,(R (R Z2484 u111 111) u128 128),Z3688⟩,⟨Z970,Z1874,Z2762,Z3908⟩⟩,⟨⟨⟨Z276,Z4027,Z276,Z276⟩,Z1228,Z2114,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z615,Z4100,Z615,Z615⟩,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3445⟩,⟨Z797,(R (R Z1657 u95 95) u128 128),(R u115 Z2621 115),Z3764⟩,⟨Z1023,(R u34 Z1917 34),Z2805,Z3929⟩⟩,⟨⟨⟨Z399,(R Z4045 u91 91),Z399,Z399⟩,(R Z1285 u91 91),(R u98 Z2161 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z650,Z4117,Z650,Z650⟩,Z1507,Z2357,Z3543⟩,⟨Z821,(R u98 Z1736 98),(R u115 Z2678 115),Z3826⟩,⟨Z1072,(R Z2005 u111 111),Z2897,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2013,(R Z2909 u128 128)⟩,⟨⟨(R Z404 u71 71),Z4050,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1316 82),Z2205,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z656 79),Z4123,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1515,Z2363,Z3591⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R Z1745 u66 66) 98),Z2690,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1180 u71 71) u95 95),Z2047,Z2958⟩,⟨⟨Z472,Z4067,Z472,Z472⟩,Z1394,Z2254,Z3209⟩,⟨⟨Z707,Z4144,Z707,Z707⟩,Z1539,Z2435,Z3639⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2746,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4016,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1214,Z2083,Z2997⟩,⟨⟨Z588,Z4085,Z588,Z588⟩,Z1440,Z2275,Z3323⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z4166,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,(R (R Z1629 u31 31) u64 64),(R Z2512 u51 51),Z3733⟩,⟨(R u18 Z985 18),Z1886,Z2783,Z3915⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4033,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1233,(R u34 Z2126 34),(R u59 Z3073 59)⟩,⟨⟨Z625,Z4105,Z625,Z625⟩,(R Z1494 u95 95),Z2330,Z3489⟩,⟨(R u79 Z808 79),(R u34 (R u1 Z1669 1) 34),(R u115 Z2632 115),Z3793⟩,⟨Z1044,(R u98 Z1938 98),(R u127 (R u115 Z2843 115) 127),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3960,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1109 82),Z2021,(R u59 Z2915 59)⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),(R u127 Z3161 127)⟩,⟨⟨(R u79 Z660 79),Z4129,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1525,Z2368,Z3602⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,Z2710,Z3854⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,Z1190,Z2054,(R Z2962 u123 123)⟩,⟨⟨(R Z509 u66 66),Z4072,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1401,Z2258,Z3223⟩,⟨⟨Z718,Z4148,Z718,Z718⟩,Z1545,(R (R Z2459 u47 47) u64 64),Z3649⟩,⟨Z922,(R u98 Z1829 98),Z2750,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2094,Z3007⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,(R Z1444 u91 91),(R (R Z2300 u47 47) u61 61),Z3335⟩,⟨Z790,Z1643,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R u82 Z1000 82),Z1894,Z2794,Z3921⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4037 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1247,(R u98 Z2148 98),(R u59 Z3080 59)⟩,⟨⟨Z637,Z4110,Z637,Z637⟩,(R Z1499 u95 95),Z2339,Z3496⟩,⟨(R u79 Z812 79),(R u98 (R u65 Z1695 65) 98),(R (R u115 Z2642 115) u123 123),Z3801⟩,⟨Z1057,(R u98 Z1948 98),(R u127 (R u115 Z2850 115) 127),Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3984 u91 91),Z88,Z88⟩,(R u82 Z1119 82),Z2039,(R u59 Z2927 59)⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2229,(R u127 Z3165 127)⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,Z1529,Z2374,Z3616⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,Z1198,Z2058,Z2966⟩,⟨⟨(R u79 Z539 79),Z4077,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1412,Z2265,(R Z3227 u128 128)⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,Z1549,Z2474,Z3682⟩,⟨(R u115 Z953 115),(R u98 Z1839 98),Z2755,Z3905⟩⟩,⟨⟨⟨Z247,Z4024,Z247,Z247⟩,Z1225,Z2106,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z610,Z4097,Z610,Z610⟩,(R (R Z1469 u31 31) u61 61),Z2319,Z3380⟩,⟨Z794,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3761⟩,⟨(R u82 Z1010 82),Z1901,Z2801,Z3925⟩⟩,⟨⟨⟨Z353,(R Z4041 u91 91),Z353,Z353⟩,Z1271,(R u98 Z2157 98),Z3112⟩,⟨⟨(R u79 Z646 79),Z4114,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1503,Z2344,Z3536⟩,⟨Z817,(R u98 Z1731 98),Z2647,Z3809⟩,⟨Z1065,Z1958,(R (R Z2881 u55 55) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u7 Z1132 7),Z2043,Z2946⟩,⟨⟨(R u65 Z452 65),Z4063,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u59 Z1350 59),Z2242,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,Z1534,Z2378,Z3620⟩,⟨(R u82 Z906 82),Z1799,Z2732,Z3877⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4012,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1210,Z2062,Z2989⟩,⟨⟨(R u79 Z551 79),Z4081,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1436,Z2269,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z4162,(R (R u79 (R Z772 u71 71) 79) u111 111),(R (R u79 (R Z772 u71 71) 79) u111 111)⟩,Z1606,(R (R Z2485 u111 111) u128 128),Z3697⟩,⟨(R u18 Z972 18),Z1877,Z2767,Z3909⟩⟩,⟨⟨⟨Z277,Z4029,Z277,Z277⟩,Z1229,Z2115,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z616,Z4101,Z616,Z616⟩,Z1478,(R Z2325 u111 111),Z3452⟩,⟨(R u79 Z804 79),Z1659,(R u115 Z2623 115),Z3765⟩,⟨Z1027,(R u34 Z1922 34),(R u127 Z2834 127),Z3930⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4046 u91 91),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1290 18),(R u98 Z2163 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,Z1509,Z2358,Z3553⟩,⟨Z822,(R u98 Z1737 98),(R u115 Z2679 115),Z3827⟩,⟨Z1074,(R (R Z2008 u71 71) u111 111),Z2901,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
