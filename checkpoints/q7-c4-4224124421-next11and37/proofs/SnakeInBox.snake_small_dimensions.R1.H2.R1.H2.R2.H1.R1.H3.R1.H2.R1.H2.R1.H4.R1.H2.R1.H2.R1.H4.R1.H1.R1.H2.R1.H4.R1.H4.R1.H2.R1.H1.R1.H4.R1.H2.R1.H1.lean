import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218155) (lf 8929206032956583854226) (lf 3391803)) (node (lf 936845490254913676) (lf 16443154611) (lf 139103053766861) (lf 3506557)) (node (lf 120407194820755) (lf 1581121) (lf 129758144512202) (lf 13825761358)) (node (lf 106113677910161) (lf 129206375243915) (lf 8121032793) (lf 128656685744206))) (node (node (lf 13355786375) (lf 35737416622121) (lf 1761367) (lf 3293509)) (node (lf 10182981059645553156114) (lf 66524816023593) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 121506840682651) (lf 1630403) (lf 9298240007368016167084) (lf 1597494)) (node (lf 1859747) (lf 15906480331) (lf 16980353213) (lf 128657893703776))) (node (node (lf 221195) (lf 106114751783057) (lf 123709622509781) (lf 3473761)) (node (lf 10330428900450345582600) (lf 103366643826858) (lf 827491) (lf 86871887822876)) (node (lf 1302559) (lf 118211393167559) (lf 1990771) (lf 123157785346106)) (node (lf 3825606697) (lf 62128917192783) (lf 3326211) (lf 16107110512))) (node (node (lf 774704907479523466) (lf 133602810945683) (lf 120960977551514) (lf 3375473)) (node (lf 50029859676187) (lf 106115557187765) (lf 1908841) (lf 13087522846)) (node (lf 35736342732825) (lf 15638012103) (lf 134706483601589) (lf 138551351017536)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 3359007) (lf 102816082665643)))) (node (node (node (lf 1597575) (lf 12684992653) (lf 5973385237) (lf 3277117)) (node (lf 5570256915) (lf 16443220149) (lf 123709890863261) (lf 85771570872336)) (node (lf 120409073868947) (lf 1441187618913386528) (lf 1941613) (lf 15704809578)) (node (lf 106113677893785) (lf 129207314768011) (lf 66527500640313) (lf 123159664394326))) (node (node (lf 13745036271623) (lf 62126769446957) (lf 14430134471) (lf 3359055)) (node (lf 117108525703317) (lf 106115288604825) (lf 15101305049) (lf 105563317338136)) (node (lf 103914654638221) (lf 11953940565911115726914) (lf 1974385) (lf 15033172022)) (node (lf 1417379) (lf 14027432077) (lf 2072817) (lf 15436914790))) (node (node (lf 11476885643) (lf 132503030833297) (lf 119311441666201) (lf 3162467)) (node (lf 10268876937) (lf 1548349) (lf 1876195) (lf 105563585773596)) (node (lf 1318945) (lf 127008023109831) (lf 133605898215603) (lf 131953878499386)) (node (lf 11879653543) (lf 123709085573325) (lf 3514795) (lf 11879653543))) (node (node (lf 5301854225) (lf 1089973376418857106) (lf 53332555817037) (lf 3506545)) (node (lf 50031738707979) (lf 103916399665309) (lf 108807751456828358694338600) (lf 123155906297886)) (node (lf 53330676293661) (lf 15638143177) (lf 991347) (lf 15033983072)) (node (lf 129205167038635) (lf 1728595) (lf 3490079) (lf 129205167038635)))) (node (node (node (lf 1335443) (lf 1360113478899417126) (lf 16443416787) (lf 3440961)) (node (lf 1466515) (lf 3691405351) (lf 9298167940976811344076) (lf 105562780467216)) (node (lf 8043618172539944263826) (lf 12953559217) (lf 68726792478765) (lf 16912769148)) (node (lf 106113677861009) (lf 8634058123378647646346) (lf 1711436585663037500) (lf 15369715802))) (node (node (lf 92918464454791) (lf 62125695639569) (lf 53332287348761) (lf 3391835)) (node (lf 10671562887) (lf 1414163272303001642) (lf 15101206689) (lf 119856968712216)) (node (lf 121506572181645) (lf 1745097) (lf 1657386792259289136) (lf 15704342582)) (node (lf 1876137) (lf 8707854109071898132620) (lf 1974465) (lf 983141))) (node (node (lf 24740957921293) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3342697)) (node (lf 12416393353) (lf 68723570860085) (lf 1892455) (lf 10469965852)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 133605831098546) (lf 113262583201856)) (node (lf 12416589993) (lf 132505178595529) (lf 3457297) (lf 12416589993))) (node (node (lf 97316510998665) (lf 3825639445) (lf 68725718605853) (lf 3424633)) (node (lf 102815008792731) (lf 139100906021021) (lf 1080992019110461640) (lf 133051511095326)) (node (lf 53330676293649) (lf 50033081294923) (lf 942183) (lf 15705071722)) (node (lf 129205167022219) (lf 120410953392339) (lf 3309861) (lf 129205167022219)))) (node (node (node (lf 73735) (lf 11812593830) (lf 14564368533) (lf 3547567)) (node (lf 14161436819) (lf 66524816023607) (lf 9298154428528259072156) (lf 126453501706256)) (node (lf 51131384569877) (lf 869298094524989600) (lf 139104396091627) (lf 138550143057966)) (node (lf 811043) (lf 5436448781) (lf 16980549853) (lf 14630715482))) (node (node (lf 110512261243017) (lf 132503030849709) (lf 66526963769417) (lf 3318163)) (node (lf 14429708423) (lf 103916399648939) (lf 133606435250403) (lf 128653061865496)) (node (lf 8117414157133615939732) (lf 1026937276964864194) (lf 16175145137) (lf 16912449590)) (node (lf 127005338427527) (lf 13960339658) (lf 3187075) (lf 131956831289446))) (node (node (lf 95118293049483) (lf 63225878470707) (lf 121510733439179) (lf 3506539)) (node (lf 119307280490633) (lf 68723839311917) (lf 127558852821158) (lf 10603642910)) (node (lf 35736342749201) (lf 7047159881) (lf 68727597867061) (lf 15369502784)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 3522841) (lf 8560118009301034123400))) (node (node (lf 114910844690577) (lf 93091568025198314593337364) (lf 123709890977997) (lf 3375485)) (node (lf 102814874558603) (lf 139100905971869) (lf 1630362445917470762) (lf 1335350)) (node (lf 123705863954589) (lf 129206509478091) (lf 712759) (lf 16913031292)) (node (lf 4094042157) (lf 120410953375891) (lf 3408175) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 8929206034056095482002) (lf 3473723)) (node (lf 936845490254913672) (lf 12685090997) (lf 121510733389981) (lf 3539325)) (node (lf 102815008776331) (lf 35738222010417) (lf 129758144512170) (lf 14631067738)) (node (lf 123705863954577) (lf 129207314800843) (lf 8121032761) (lf 131955220676686))) (node (node (lf 1368199) (lf 35737416622097) (lf 119311441748167) (lf 3342661)) (node (lf 86321931657363) (lf 66524816023577) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 103914386186389) (lf 1663171) (lf 8855504637150434525356) (lf 13825065014)) (node (lf 434221) (lf 13758980237) (lf 139104664395965) (lf 131956428636256))) (node (node (lf 10403029131) (lf 132504104607919) (lf 119311441764505) (lf 3490145)) (node (lf 10330573015638421438472) (lf 103366643826842) (lf 860261) (lf 10940022812)) (node (lf 157232310509594) (lf 127007486189767) (lf 64329148424243) (lf 15369453626)) (node (lf 3288670217) (lf 53331750412305) (lf 3350935) (lf 16241328242))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 120410617757850) (lf 3441009)) (node (lf 50031738724379) (lf 106115557187757) (lf 66528037642343) (lf 113260301500446)) (node (lf 53328528777241) (lf 13490512009) (lf 1135041812513980628) (lf 13826023502)) (node (lf 96218878664843) (lf 8855446076609906966672) (lf 3408159) (lf 96218878664843)))) (node (node (node (lf 1204363) (lf 15906349229) (lf 7852433429) (lf 3350935)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 139103322218653) (lf 86871082516496)) (node (lf 120409073868939) (lf 1441187618644951072) (lf 68727060930667) (lf 16107462768)) (node (lf 123705863938201) (lf 8634058124478226456770) (lf 13872496542763149099064) (lf 126458199326806))) (node (node (lf 22541666230281) (lf 62125695672337) (lf 118761685926086) (lf 3457359)) (node (lf 954862087250813074) (lf 105565532881064) (lf 15101305041) (lf 13087473688)) (node (lf 121506840682637) (lf 1646787) (lf 1657386792527921232) (lf 827446)) (node (lf 1482915) (lf 15906611405) (lf 2072801) (lf 15705350250))) (node (node (lf 13624369291) (lf 106114751733905) (lf 123709622493337) (lf 3195235)) (node (lf 12416393365) (lf 35738222026805) (lf 1908965) (lf 13087506460)) (node (lf 18144022470681) (lf 118211393151111) (lf 134156727894226) (lf 12483231802)) (node (lf 12416524455) (lf 132505178595533) (lf 3547567) (lf 12416524455))) (node (node (lf 5301985297) (lf 3825639475) (lf 68725987057755) (lf 3309941)) (node (lf 85231410240267290920763402) (lf 139100906021045) (lf 132506789404873) (lf 15369224222)) (node (lf 35736342700049) (lf 15638012041) (lf 991335) (lf 1876163)) (node (lf 102816082649227) (lf 50033618231379) (lf 3522847) (lf 102816082649227)))) (node (node (node (lf 1597587) (lf 96768768688294) (lf 14295916693) (lf 3473729)) (node (lf 1728659) (lf 35737953558581) (lf 8265136760400524181660) (lf 13087408144)) (node (lf 8043618172539944263818) (lf 12953559201) (lf 68727060930637) (lf 11677384750)) (node (lf 8265006124671624741008) (lf 8634058124478159274122) (lf 1711436585662906428) (lf 126458467762266))) (node (node (lf 110510650499207) (lf 62126769446929) (lf 66526426882073) (lf 3473755)) (node (lf 14429708441) (lf 1414163272303001626) (lf 1013430876934635680) (lf 123155503644696)) (node (lf 121508719730837) (lf 1745101) (lf 16175177961) (lf 16107044918)) (node (lf 1482925) (lf 1695823) (lf 1843393) (lf 1876088))) (node (node (lf 9887797121270329483274) (lf 8855301943827363070096) (lf 1558296054712647706) (lf 3359083)) (node (lf 14563877001) (lf 68723570860077) (lf 128108608643271) (lf 138548935098396)) (node (lf 18144022437905) (lf 8486430125394151096454) (lf 2007157) (lf 117660629778496)) (node (lf 11879653513) (lf 114912858284177) (lf 3522833) (lf 11879653513))) (node (node (lf 114908697043081) (lf 7852204085) (lf 68725987057693) (lf 3449251)) (node (lf 120407194837147) (lf 106115557138589) (lf 1080992018976014504) (lf 10604183582)) (node (lf 88521357631641) (lf 58829979639883) (lf 942135) (lf 16107724912)) (node (lf 6862972516324592599178) (lf 133605092925651) (lf 3326245) (lf 6862972516324592599178)))) (node (node (node (lf 581639) (lf 11745444006) (lf 16443482325) (lf 3178821)) (node (lf 15944596496403) (lf 66524279136281) (lf 9298167940976408625308) (lf 131951059927056)) (node (lf 85837127663781805736280084) (lf 581699) (lf 139104127639725) (lf 12482723894)) (node (lf 1368227) (lf 7315628109) (lf 16980549821) (lf 138553095848026))) (node (node (lf 900812294115631238) (lf 106114751783081) (lf 53332287234073) (lf 3375457)) (node (lf 86871620337798) (lf 103916399648923) (lf 8634112179769926238370) (lf 131951596797976)) (node (lf 8117414157133615939724) (lf 1630279) (lf 132506789224625) (lf 105565599039546)) (node (lf 783718705347707014) (lf 13960339654) (lf 3195139) (lf 15436021862))) (node (node (lf 112710479093899) (lf 92487031301390908245950482) (lf 120960977617098) (lf 3539307)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 53328528793617) (lf 99135754527527676485877768) (lf 112434528969722038816768052) (lf 126456722931776)) (node (lf 1400875) (lf 132506252353737) (lf 3244315) (lf 1400875))) (node (node (lf 792721505079361672) (lf 12416622771) (lf 123709890977949) (lf 3391869)) (node (lf 120407060603019) (lf 139100905906333) (lf 1630362445917274154) (lf 12483584058)) (node (lf 88521357598865) (lf 113813212455051) (lf 8121131113) (lf 119860592590926)) (node (lf 3288702989) (lf 133605092909203) (lf 3162419) (lf 3288702989))))) (node (node (node (node (lf 1204359) (lf 11879686285) (lf 6241853525) (lf 3506491)) (node (lf 1812111379) (lf 16443187381) (lf 139103053766813) (lf 3383707)) (node (lf 120407194820747) (lf 1441187618913452080) (lf 129758144315562) (lf 15033720928)) (node (lf 123708011454623) (lf 120410416439435) (lf 8120901689) (lf 13825409102))) (node (node (lf 1630343) (lf 62126769446959) (lf 14564384979) (lf 3211591)) (node (lf 117108525670547) (lf 66524279021593) (lf 1585320401054597152) (lf 10939990040)) (node (lf 121506572230797) (lf 1728707) (lf 9298226494919463764140) (lf 14362001462)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 139104127525053) (lf 15033368672))) (node (node (lf 11476770955) (lf 132503030849681) (lf 123709622509769) (lf 3514795)) (node (lf 10330573028833030774804) (lf 103366643761306) (lf 893029) (lf 10469425180)) (node (lf 10805829787) (lf 127008023060679) (lf 134706483716307) (lf 126456320278586)) (node (lf 7046832169) (lf 62127843434513) (lf 3449251) (lf 16912449656))) (node (node (lf 5301739527) (lf 837768498751226002) (lf 1810525) (lf 3457393)) (node (lf 50031738740763) (lf 106115557187741) (lf 66528037642313) (lf 117658348077086)) (node (lf 35736342732817) (lf 14564335817) (lf 1103514964915290292) (lf 14362894422)) (node (lf 129204361732267) (lf 8855446076609906933904) (lf 3440927) (lf 129204361732267)))) (node (node (node (lf 1335435) (lf 15906218125) (lf 14564368595) (lf 3375425)) (node (lf 10403094675) (lf 3825655859) (lf 139103053717661) (lf 10939924496)) (node (lf 6862900449933387776138) (lf 11806208974138999439392) (lf 62129722712109) (lf 983075)) (node (lf 106113677893777) (lf 8043708269824413548682) (lf 2072701) (lf 14362280022))) (node (node (lf 40133852274697) (lf 35737416572945) (lf 1777753) (lf 3539279)) (node (lf 10671562899) (lf 1531963) (lf 15101304993) (lf 113259898847256)) (node (lf 121508719763613) (lf 1745091) (lf 1657386792527921200) (lf 1876022)) (node (lf 1417385) (lf 14832738445) (lf 2072769) (lf 16108003440))) (node (node (lf 13624500363) (lf 132503030800529) (lf 123709622395033) (lf 3342691)) (node (lf 14563877013) (lf 35738222026781) (lf 1941733) (lf 119857237147676)) (node (lf 18144022470673) (lf 127007486173319) (lf 134156727894194) (lf 138550948364346)) (node (lf 11342766217) (lf 114912858316945) (lf 3383707) (lf 11342766217))) (node (node (lf 5301985311) (lf 3557187605) (lf 53332555816989) (lf 3342709)) (node (lf 87421711769747) (lf 103916399599773) (lf 132506789404841) (lf 126454441230366)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 991319) (lf 15436636262)) (node (lf 129205167055019) (lf 63228026200147) (lf 3178789) (lf 129205167055019)))) (node (node (node (lf 873787397950750854) (lf 96768768688294) (lf 14832836821) (lf 3506497)) (node (lf 12013756563) (lf 35737953558569) (lf 9298167940976811344028) (lf 113259361976336)) (node (lf 8043618172539877081226) (lf 12953526449) (lf 68727060930605) (lf 126455514972206)) (node (lf 352291) (lf 6241755211) (lf 1711436585126035516) (lf 128657491050586))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 53332287332377) (lf 3490139)) (node (lf 14429659271) (lf 1414163272302936090) (lf 1859683) (lf 15369175064)) (node (lf 6936696433977169445004) (lf 1876173) (lf 16175177905) (lf 16241279030)) (node (lf 1026919682631073954) (lf 1504246261309063238) (lf 138554573062336) (lf 16913309820))) (node (node (lf 9887797121271134789642) (lf 1466419) (lf 1558296054712582170) (lf 3391851)) (node (lf 14564139161) (lf 68723570860061) (lf 127008828350631) (lf 10603487262)) (node (lf 35736342749209) (lf 1646665) (lf 68727597867123) (lf 119859653066816)) (node (lf 15637815465) (lf 123709085573265) (lf 3178773) (lf 15637815465))) (node (node (lf 114910844559501) (lf 4094074901) (lf 68725718491165) (lf 3187075)) (node (lf 102814874558611) (lf 106115557073053) (lf 1925227) (lf 138549069316126)) (node (lf 88521357631633) (lf 50033081278475) (lf 843863) (lf 983107)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 3326251) (lf 8633859947400709554314)))) (node (node (node (lf 1122439) (lf 1450033) (lf 14832803989) (lf 3195205)) (node (lf 29139004497941) (lf 35737953542169) (lf 1843297) (lf 9664659472)) (node (lf 85837127663781805736280076) (lf 614467) (lf 130307900154029) (lf 12885426230)) (node (lf 1400995) (lf 14027432139) (lf 16980484317) (lf 15369764960))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 66526963769369) (lf 3408225)) (node (lf 117658348568710) (lf 103916399583387) (lf 8929260084949279064226) (lf 10201530392)) (node (lf 8117414155484147122316) (lf 56629748359175) (lf 16174948529) (lf 13087752250)) (node (lf 1035920284480454790) (lf 13893189830) (lf 3227907) (lf 138553901154406))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 990912328639266970) (lf 3309933)) (node (lf 1269787) (lf 68723570810909) (lf 127558852591782) (lf 105563719991326)) (node (lf 53330676293663) (lf 14027399367) (lf 139104664576213) (lf 128655746220096)) (node (lf 58827831894059) (lf 123709085524113) (lf 3391773) (lf 58827831894059))) (node (node (lf 936836693155217544) (lf 12685058227) (lf 139103053766869) (lf 3416479)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 1630361895557480490) (lf 12886237248)) (node (lf 106113677910169) (lf 129207314784459) (lf 8121131097) (lf 123159127523406)) (node (lf 11879686315) (lf 133605361344659) (lf 3391797) (lf 11879686315))))) (node (node (node (node (lf 1335431) (lf 15906250925) (lf 7852466261) (lf 3522875)) (node (lf 3422773267) (lf 12685058197) (lf 123709890928797) (lf 83572547584016)) (node (lf 120409073901723) (lf 1441187618913452064) (lf 129207784521898) (lf 15436374118)) (node (lf 88521223381137) (lf 129206509461643) (lf 66528306077785) (lf 138552290541646))) (node (node (lf 13356032135) (lf 62125695688721) (lf 14564384967) (lf 3424585)) (node (lf 99516339658901) (lf 106115288703129) (lf 12986944727638820388896) (lf 10200989720)) (node (lf 121508719730843) (lf 1859779) (lf 9298240007367613317292) (lf 14630469686)) (node (lf 1384611) (lf 15906513101) (lf 1139544861982818492) (lf 138553498501216))) (node (node (lf 13624254603) (lf 106114751766673) (lf 123709622509721) (lf 3539297)) (node (lf 10330573028833030774792) (lf 102816283967642) (lf 958565) (lf 102265050841116)) (node (lf 10738720922) (lf 118210990497927) (lf 134706483585203) (lf 128655343566906)) (node (lf 7046766601) (lf 62128917192721) (lf 3482023) (lf 7046766601))) (node (node (lf 3154370577) (lf 1089970077883973778) (lf 53332555817045) (lf 3482023)) (node (lf 50031738707987) (lf 139101174472891) (lf 66528037642281) (lf 119857371365406)) (node (lf 53328528777233) (lf 15638077641) (lf 1135041811574325428) (lf 14631329882)) (node (lf 102815948431499) (lf 8855446076609772716176) (lf 3473695) (lf 102815948431499)))) (node (node (node (lf 1597579) (lf 1433647) (lf 14832804051) (lf 3408193)) (node (lf 1269907) (lf 3825655847) (lf 139103053652125) (lf 9664118800)) (node (lf 8043492070650799079562) (lf 12953559225) (lf 68726792478797) (lf 1335416)) (node (lf 123705863938193) (lf 8634004080183119200394) (lf 1711436585663037532) (lf 123159932829786))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 66526963769431) (lf 3359067)) (node (lf 14429659283) (lf 33539064422427) (lf 15101272273) (lf 117657945423896)) (node (lf 103914386137229) (lf 1679561) (lf 1657386792527724592) (lf 15435874358)) (node (lf 1482921) (lf 15906480269) (lf 1974497) (lf 16242221170))) (node (node (lf 909820593553113227) (lf 132504104607889) (lf 1008925627771322520) (lf 3211625)) (node (lf 14563942553) (lf 68723839311931) (lf 2007269) (lf 123155772080156)) (node (lf 35736342749213) (lf 127008023044231) (lf 134156727763122) (lf 13087801408)) (node (lf 15637749927) (lf 123709085573321) (lf 3244301) (lf 15637749927))) (node (node (lf 82209907429036952849055752) (lf 7852171315) (lf 68725718605909) (lf 3252619)) (node (lf 87421711769739) (lf 139100906021037) (lf 128108608430249) (lf 128653464518686)) (node (lf 53330676293657) (lf 1663051) (lf 991287) (lf 15704342595)) (node (lf 129204361715851) (lf 50033618214931) (lf 3260709) (lf 129204361715851)))) (node (node (node (lf 1105927) (lf 11812593834) (lf 16443449557) (lf 3522881)) (node (lf 14161240211) (lf 35737953558553) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 1286173) (lf 12953460897) (lf 110016382146554406048989228) (lf 11677925422)) (node (lf 417827) (lf 7315529805) (lf 16980549869) (lf 131956025983066))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 66526426865689) (lf 3539291)) (node (lf 14429708435) (lf 11584825526706189451290) (lf 106994141352965631956762658) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 1876181) (lf 16175145169) (lf 983094)) (node (lf 127005338443943) (lf 114363102478534) (lf 3162371) (lf 128658296356966))) (node (node (lf 86321394720907) (lf 32439150206995) (lf 1558295504352788506) (lf 3457387)) (node (lf 119307817394325) (lf 68723839311925) (lf 127558852821190) (lf 10940039198)) (node (lf 53328528793625) (lf 5973352521) (lf 68727597867093) (lf 123158187999296)) (node (lf 15637749897) (lf 132505178595473) (lf 3424537) (lf 15637749897))) (node (node (lf 114910844559497) (lf 7852171285) (lf 123709890978005) (lf 3219847)) (node (lf 120407060603027) (lf 139101174472861) (lf 1630362445917470794) (lf 442403)) (node (lf 106113677910173) (lf 120410416455883) (lf 843831) (lf 1597560)) (node (lf 4094009387) (lf 133605361377491) (lf 3359023) (lf 4094009387)))) (node (node (node (lf 11208302727) (lf 35737416622125) (lf 9003002018649834406036) (lf 3227973)) (node (lf 46731190542357) (lf 35737953443865) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 85837127663781805736230924) (lf 811075) (lf 9298240007368016167116) (lf 548918)) (node (lf 1466531) (lf 14832738507) (lf 16980484285) (lf 126458870415456))) (node (node (lf 1138699) (lf 132503030849705) (lf 66526426767385) (lf 3440993)) (node (lf 1253401) (lf 102816351084699) (lf 8929278099347788546210) (lf 138548666662936)) (node (lf 8117414157133615890572) (lf 98531217821732469624815622) (lf 1085497268139327664) (lf 113262180548666)) (node (lf 1035923583015338118) (lf 1712209) (lf 3293443) (lf 15704457322))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 120960977617050) (lf 3285391)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 127008761233574) (lf 10603749406)) (node (lf 18143888220177) (lf 14564270279) (lf 139104664576181) (lf 12885884992)) (node (lf 90067113590792198824411146) (lf 132506252353681) (lf 3522845) (lf 90067113590792198824411146))) (node (node (lf 936845489248239752) (lf 12148170901) (lf 121510733455517) (lf 3473789)) (node (lf 102815008776339) (lf 9298023808193998979228) (lf 130307900137643) (lf 1597603)) (node (lf 123705863954585) (lf 120410282221707) (lf 8121131065) (lf 126457662455886)) (node (lf 12684992683) (lf 8043744303020015894674) (lf 3359035) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed23e3c3f70855 0x15ac3dc47c98782 0xd9419c47b98f82 0xef41dd83790f97) (w 0xef41ae83b88f9b 0x1f462ba878c8f9f 0x10ac1fd80b50029 0xe1c1bc83390682)) (q (w 0x1f562bb87368fa7 0x19c34c47d78f76 0x1f5c2b586ed0e2a 0x1f6634285e08e2b) (w 0x1c523edc1430c1a 0x540f783b9079a 0xd2c1a480af0166 0xd0419c83790a0a))) (q (q (w 0x1c562cb84cf0aba 0x18323eec43d0d6d 0x10f435d47df8d0a 0x50a35dc7c10f46) (w 0x1d2c0ae87a381ca 0x1ada3f0c7990de6 0x1e9235bc43d0ad6 0x1f963cf87e38ad6)) (q (w 0xc2c30bc5cb0c2d 0x1f9435b87d68fcf 0x1eec3ee879e8d6f 0xd2438a86b68faf) (w 0x37416146b78b56 0x17342f081430fc2 0xa5c119830b0c1a 0x1bcc35e869d02ba)))) (q (q (q (w 0x1f8c2b587158e6e 0x137c1dd87d707a6 0xce435d80230172 0xe1c1bc87d3002a) (w 0xfec2a385450a02 0x10b435b87c70856 0x165c2d585a9099e 0x113a35bc55d0b36)) (q (w 0xedc2a2842b06ca 0x15742cb85ab0a02 0x1f862b787288fbb 0xeea3f1c4b909ad) (w 0x1f843d247e986ce 0x10aa3f5c5ab0fc3 0x112419c47ed8f9a 0x14041bc87d30fdf))) (q (q (w 0x165c26787ed0a8a 0x1a142fb47d38aba 0x1f3626787cc8bef 0x14c23f8c15d0949) (w 0x1bb434584e30466 0x198e31f86630fe2 0x1a8c27182a30b15 0x3943a2458b8dda)) (q (w 0x374161856b0f26 0x18ec2e685e10286 0x19c42c5815d0fe2 0x1ee438a86630b8a) (w 0x2e41b683bf07a6 0x151c00a87cd003a 0x166c2d4855307f6 0x135c1c187eb0d6e))))) (q (q (q (q (w 0x15741bc83390fd2 0x1f4c3ee8387099e 0x162e2ae84cf0fda 0x1fb22e2c7d90c75) (w 0x1574267858b0a8a 0x1eec2b7872e8a8b 0x178634285fe8b17 0x17c22ffc56b0fa9)) (q (w 0x198e0d286210c72 0x17fc2c546718652 0x1e7a35bc3490b17 0x1adc2a247158ad6) (w 0x6740d085028a8b 0xd0c3f484d68f3f 0x1e342b5878b0f73 0xde419c879f0a8a))) (q (q (w 0x133c2ae85970a02 0x12e42b5878a8f9b 0x1e7c2a2878d0f9a 0xc9c28045458b2e) (w 0x165c2a2879f8646 0x1f3621483bc8a8b 0x1cc23e9c1cf09e5 0x15143eac7bf0ade)) (q (w 0x1f761fb845a8a8b 0xeec3f5c39d0f95 0x1fc61ce83ba8fdb 0xce23f9c6850cc1) (w 0x1efa1e9c3cd07a6 0x17aa3fac5450ada 0x7b410d45eb8b96 0x1fe61df83ba8fef)))) (q (q (q (w 0xce23fdc2250615 0x12e428083790f72 0x1ee62cb855d099e 0x1ee63dc856d0f75) (w 0x1ee23fec08f028d 0x15ac3a545758aea 0x15d42a247458e8a 0x165c3fa879f0fea)) (q (w 0x15142b6875e8a8b 0x15ac3ad45758b5a 0xd043f484d70f3f 0xde419c85750ea6) (w 0x15742cb84cf0a02 0x15143ae875f0e9e 0xf4c1db45758b5a 0x15d425c879e8b2f))) (q (q (w 0x16b42a2875d0ebe 0x15ac2b6878a8a8b 0x15d43e887ba8aeb 0x15b42bc87368aeb) (w 0x1e342b787248adb 0x1fb41de47538ada 0x5740ac86968f17 0x12942c485308f73)) (q (w 0x183431d86610616 0x1eee0dc84dc8b13 0x1f460cf82630029 0x17ea3f6c3d50775) (w 0x69412d85ed0cea 0x17ee167830484b7 0xf2142c2850acd 0x9ec132401f803e)))))) (q (q (q (q (q (w 0x19ec33e863c8feb 0x200617882c28fff 0x1854401c6450c85 0x18aa403c4a3100b) (w 0x1714251462b8cce 0x19ec33e860e9013 0x18ba406c3091017 0x204631d880f8d0a)) (q (w 0x1802409c5c90c09 0x204c31a48158cfa 0x1d9c38180149027 0x205e40786788e07) (w 0x206638887790029 0x1bf63a786fd0029 0x1c1638287690029 0x1bee39e86fb0029))) (q (q (w 0x1fba40dc349076d 0x2c08847ef8886 0xf2419c41118226 0x3c009810c8227) (w 0xc8c192845a8793 0x207e12a82b2903b 0x20863c2856f0e45 0x1b92411c08f0179)) (q (w 0x52372c6d90af2 0x85a37cc7210df2 0x120419c41e383c6 0x1c942178736904b) (w 0x19f433d48278e52 0x17262e485e88cf7 0x1ce22f4c103028d 0x1c440da48298b56)))) (q (q (q (w 0x15bc37947118f6a 0x170c2f947b58db2 0x9c433145c3834a 0x201418442718652) (w 0x40c07f87028be7 0x7b42824663820e 0x1c742b7875e9057 0x20be2b787a4905b)) (q (w 0x18a2418c4b90a05 0x20d631d88338d0a 0xeea41bc67d0c61 0x13b426e48398692) (w 0xe1422d44ed836e 0xb3c16686d29077 0x1d8c3808014907b 0x20fe24181368e03))) (q (q (w 0x210626484cf0a95 0xf9a421c1eb042d 0xeec1de8365073a 0x211e2e38664908b) (w 0x1b3c3d384710f1d 0x7fc10585049093 0x13341d385269097 0xcc419983e6909b)) (q (w 0x1a163428652909f 0x194a428c34d0775 0x214e27c852d0fe6 0x194a42ac34b0775) (w 0x6cc15546538fbe 0x202c18342ab835a 0x2166342867890af 0x16da42dc1e1042d))))) (q (q (q (q (w 0x42f6885d8cea 0x16dc000485f834a 0x5dc0a345b78b72 0x218601283ba8b73) (w 0x17e6300867d0bf1 0x180614b82990d79 0x218e3a581dd0e2d 0xce2432c10708bd)) (q (w 0x172c30343d187a2 0x68426484bc8b97 0x181e2f08678897b 0x219e024804b0a0d) (w 0x140a434c3830779 0x1fcc314486b8a32 0x171e2e386128c53 0x85a3f9c1db0435))) (q (q (w 0x171c332486d83da 0x199623e88248b8f 0x180c412c6670cad 0x7fc10182168c07) (w 0x21c60e4821690df 0x180e27d86030569 0x1ea32ac67d0ca9 0xc9423148738496)) (q (w 0xe0c23148758646 0x21e6285859490ef 0x118a14dc29b0ebd 0x142c297487b87ee) (w 0x21fe1a483bc90fb 0xce2440c4790671 0x12410b4883882a 0x221e2568146910b)))) (q (q (q (w 0xce2444c1b304a5 0xce2445c441088a 0x11dc440488d881e 0x224602583b8911f) (w 0x117a449c1ef0435 0xf3c0894895910e 0x225e19083bc8227 0x1a9635586a50029)) (q (w 0x165244bc323112d 0x186a2e6c5cd0cf2 0x186e194800110ba 0x27c04d802d0052) (w 0x27e0af80c5018e 0x57e2d182890acd 0x168e02c82f50269 0x51a0d3c1a70029))) (q (q (w 0xb8c162485d820a 0x226e0c181469133 0xd4225dc4c90975 0x17cc250489d86be) (w 0x125419984968be7 0x125e1e384a4892b 0x19a244fc04b0779 0x106c2a546698c8a)) (q (w 0x228e12082169143 0x22960a185c50941 0x229e231839f08bd 0x31a454c67d0bc5) (w 0x186a015c02b054a 0x1372152c37106ea 0xe3a1b8c36706ba 0x186e22f845b0096))))))) (q (q (q (q (q (q (w 0x1592455c2db060d 0x14922a3c2810a8e 0x173431745258756 0x109c20f456588a2) (w 0x142c27b441f8852 0x841b1803c8b9b 0x18c64548630915b 0x39422a88a98f46)) (q (w 0x11342258338915f 0xdcc07084548897 0x195c3338632889b 0x195e1b984fd08a2) (w 0x22c614082890581 0x50a2e2c5c50949 0x5d43fe48b381be 0x21c6438821a916b))) (q (q (w 0x22de2d985ab05fd 0x22e622988110941 0x14b2321c6690c85 0x3c40a34669845e) (w 0x19a627386689177 0xed245ec0f3028d 0x50a41ac4a5106a 0x18f425045c58b8a)) (q (w 0x188e3118328917f 0x128a405c80b0b29 0x1ffc2c748c1877e 0x23160f887d09187) (w 0x231e32386171155 0x10aa464c149028d 0x231c25048cb804a 0x14ac321849e918f)))) (q (q (q (w 0x1c5c2b78712919b 0x232c1a9842a8e2f 0x1544140856686a7 0x234625c88cf8a96) (w 0xca2469c3a70771 0x18ec24f461f8c3e 0x135c3e984de91ab 0x235e1c383b88fa7)) (q (w 0xca246cc0e508a9 0x191431a46218c42 0x191608584628c6b 0xd4a317c7df0c5d) (w 0x1341c647df8882 0x10aa46dc5030a02 0xa5c18548dd8692 0x12f619384bc91bf))) (q (q (w 0x12ea00fc1cd003d 0x66c0dd44bb8342 0x6fe0cd81be8377 0xffa2b1c4cf0ac5) (w 0x68425f43ff864a 0xd461908350897f 0x1002133c19f04cd 0x6740f94401864a)) (q (w 0x7d60ce81f483e7 0x100a1c6c3230719 0x66c0de4403864a 0x9a60cf8268837b) (w 0xa12132c19f04c9 0x133c2b34285899e 0xe4619183908acf 0xe3a291c4cd0a45))))) (q (q (q (q (w 0xc8c1c5438f8646 0xe4e19183928717 0x13c23f5c3230fd5 0x132c27944f18996) (w 0x149e266852689e7 0x148228fc4cd0a3d 0x67c3fa4521899a 0x2276190889c8feb)) (q (w 0x57a2a3c4cf0a8d 0xc6c19f415f8836 0x13a626184e8867f 0x145a2adc4c70ab5) (w 0x6540ef4517898a 0x12de0cc84b683bf 0xa920cbc19704b5 0x16fc000425b863a))) (q (q (w 0xc762e08000854b 0x22ddc5bb0001 0x17b40d240018b7a 0x16fe2f781a48b7b) (w 0x9e20d2c5f10349 0x187419442798bfa 0xd6e313835a8653 0x9e22e0c67d0bb9)) (q (w 0x19cc2eb42798cfa 0xd6e339835a8baf 0x174a2e8c6670ba1 0x18642ec45d38c32) (w 0x177630c85de8bb3 0x192a2efc6750c91 0x19dc2dd45ed8cee 0xca633b83288b77)))) (q (q (q (w 0x187a000c66f0001 0x197c2df45ef8cde 0xa9631c82a48b7f 0x17d22f8c6390c41) (w 0x182c18e45f58c16 0x66e0cd8014863b 0x520d5c1ab0029 0x67400a41a18342)) (q (w 0x67e0cf8014833b 0x520d4c1a90029 0x1c1c00a45fd8dae 0x186638580148c17) (w 0x5230ec6c30029 0x1c2400a461f8e1e 0x5634680148c43 0x6d2003c0070369))) (q (q (w 0x440da400d801a 0x6d637f81b48023 0xc7e260831f096d 0x12fa25bc3270975) (w 0x10442a344bf8992 0x57e267815e8a8f 0x6d20d0c3270341 0x1b842fe41b58ed6)) (q (w 0x17f63b6860a899f 0x1872305c7730c31 0x1ddc30f46198d96 0x187e3b886208c3b) (w 0xffa00ac6930029 0x188604c819f069e 0x189e0068007033d 0xb1c16181ff03e9)))))) (q (q (q (q (q (w 0x13ea0fac00b012e 0x103c45041ff855e 0x153420885508c73 0x165440b84548823) (w 0x192616a847101c6 0xc1a325c0ef028d 0x11c4226465f8546 0x19be25a85508ccf)) (q (w 0x153a339c7db060d 0xfa4337467587d2 0x185c183466f84aa 0x142c1b985648cef) (w 0x1a0c30b830c8cfb 0x14ac31483b48d1b 0xb6c40685928c53 0x1a4e0b2855508e2))) (q (q (w 0x141c100c2010a4d 0x1972365c5010d87 0x19c228bc5170be2 0x14aa32ec5150a26) (w 0xe0c36546718a16 0xc2c2e385308d97 0x4ec04680aa8b8f 0x5a42f946d7827e)) (q (w 0xcfe00d833e8dff 0xce2383c803093d 0xc1a384c48d091e 0xfa4215470b82de) (w 0x1f24228870f8676 0x10ac04984008ed7 0xcfe19f83b48ee3 0x152a3b9c4b90a01)))) (q (q (q (w 0x1182406c55d07e6 0x32450c0fb0712 0xe5427b48e185e6 0x170c32843958736) (w 0x19461a2842a8737 0x238e2c987ff0941 0x239618388050941 0x19de16786770c8d)) (q (w 0x239e26f836109b1 0x1bfa474c2e70589 0xa242b346ff859a 0x1dcc1cf88da91d7) (w 0x9f413348db8972 0x50a476c2c7058a 0x97c2a648099012 0x3e4162455f8abe))) (q (q (w 0x207a478c1f111df 0x2640fa48f381ba 0xcc41a287708133 0x23d623f833883eb) (w 0xeac10044838906 0x1652100c5010a0e 0x11cc16a84a30ffe 0x135c01381ba8fff)) (q (w 0xe943e548f789b2 0xb3c18347cb882a 0x23ee07b845e91f3 0x99a47ec2cf0611) (w 0x23fe16082c5012a 0x17ca480c4e109ad 0x215c2c945f3859e 0x240e1fe855090af))))) (q (q (q (q (w 0x1dae419880f0ed5 0xf0433849058c76 0x241e02e807a8ce3 0xef2484c34909ad) (w 0x190c297490b86de 0x243e2aa8592921b 0x170a488c3310925 0x65a117c229045e)) (q (w 0xefc41c426b84d6 0x17c4335855a9227 0x19ae1cf88828be3 0x220e1fe810908c5) (w 0x191a1e5c3cb07a1 0x142429f43d18fce 0xfcc1e547e78b2a 0x99248ac8dd1072))) (q (q (w 0xe7c446491784fa 0x200c3fc84a4911b 0xff61fe88fa8ff3 0x246626b83690fa5) (w 0x171248dc3a70671 0x190c298491d877e 0x24863e882c2923f 0x1f1a409c8130569)) (q (w 0xd0421549238682 0xf1c48684968683 0x11cc0b388e2921b 0x247e48f84a4924b) (w 0x249e1b481d509e5 0x24a62ac85570cb9 0x1f4a031c3a300c5 0x24c0cd492b8972)))) (q (q (q (w 0x6e425d492d8046 0x1cda25dc1ed0432 0x864389492f8ad2 0x1cba498c21d044a) (w 0x14c427084e309ba 0x209c2528641108e 0x1be2499c7290e6e 0x22d645a814701de)) (q (w 0x16a436284730e71 0xf04347873302ea 0x85c38949358786 0x17ca49bc21d044a) (w 0x1adc3a945f388d6 0xa8c1e884a48d6f 0x2cc41c86a7077e 0x24e639b87530b16))) (q (q (w 0x1a3c49dc3d71071 0x88c3a9858b127b 0x24dc10b87330e26 0x1be40268939043a) (w 0x24fe35b83bc9273 0x160c39b49399272 0x1cda4a0c30b0a62 0xb3418389438546)) (q (w 0x5ec38d86c50d4e 0x1a3c0a381eb02ea 0x89411980490e26 0x185c4238941126e) (w 0xf0425286470c82 0x250649c87230df2 0x12942508935028d 0x164a49ac9390e46)))))))) (q (q (q (q (q (q (q (w 0x1ce439b83070afe 0x18f42d486170cf6 0x250425087330c8e 0x11b4081871b059a) (w 0x3bc36281050e4e 0x2cc35349458df2 0x209e39b8827087a 0x9c24a2c49d128a)) (q (w 0x7040fd83990812 0x22d208ec11d0236 0x1b1436c86a70162 0x5a40ae816f0d1e) (w 0x1be20e0c14902e2 0x141439841fb81da 0x1c72138c5090a16 0x89c11187330b62))) (q (q (w 0x16c449987328733 0x231e23988c68813 0x154c4a3c54f0e69 0x7b4163494990ae) (w 0x253603587129297 0x253e235880711f9 0x254636280f30e4d 0x86402480230339)) (q (w 0x8741cc8713042e 0x2cc3a949538e42 0x58c4abc6a712ab 0x256634088030942) (w 0x256e16a82710b29 0x1ccc4ac85ad0e72 0x256637f871d0b62 0x2512413c49d104d)))) (q (q (q (w 0x25624aec71d0382 0x1b14025846d104e 0x1c6c082872701de 0x141a4acc1030092) (w 0x5844ab495f8972 0x1654341861711fa 0x20f4399847104e2 0x16ac2d7871d0e72)) (q (w 0x1c9c4ac87290b66 0x12c082871b0d8a 0x20f608180ef0092 0x1be44abc0b90ea5) (w 0x20f6047883d12b3 0x1c8a4b0c56d0e49 0x258e1b78373077a 0x25961de83cd0721))) (q (q (w 0x11b423888290e51 0x1be4024893692cf 0x1c7439989310046 0x24de04785b30b5e) (w 0x1be24b4c827093d 0x20c040801d0086 0x24c438e496b811e 0x16a42d680230e66)) (q (w 0x11ac3628739116a 0x256c399493188da 0x25742d685b10e72 0x40c024804b0e36) (w 0x255c45a86f90d8a 0x23c4b4863d0cf6 0x24c410e896b077e 0x22d60a289370e52))))) (q (q (q (q (w 0x22d4393810512b1 0x20f6347808f107a 0x1c6a1e8c3d1092d 0x22f408386c50dfe) (w 0x1bfe41e87fd12a6 0xa7c05080510349 0x1bc06380c3053a 0xa942db802d0baa)) (q (w 0x1c8c1e1837504b6 0xfbc1f5836f077a 0x1bfc39388b908aa 0x18ec2e985d9101e) (w 0x1bdc38f84a10c8e 0x20f44a980dd0e56 0x1c942188025002e 0x251405886a70172))) (q (q (w 0xf4200bc1450ffa 0x16a439b87330546 0x20f44a9846b0e72 0x1a9c05c87250862) (w 0x5143fe89450162 0x200c24b4051802e 0xc242d486150e66 0x1c6c23982cd0e72)) (q (w 0x1c9c45e81070d8a 0x1a9c218801700a2 0x251405c80b10e4a 0x20f40a287fd12a6) (w 0x11cc2358950802f 0x1394273865c80a3 0x2844a985308143 0x46c2c9840b04ee)))) (q (q (q (w 0x1c6c36282d50ffe 0x1c7c080810701e6 0x1cdc06e872b0dee 0x190442386470bba) (w 0x144251863d0cf6 0x1ccc1e385ad0e72 0x20f400b871d0b62 0x9b42a1819684b7)) (q (w 0xadc08d85930116 0x9c4b1408b85aa 0x3fc0f686f90e62 0x76c024808b0e36) (w 0x8c43898219042e 0x1cac10e83990456 0x19ec32385cb0bba 0x1c9c22984550c7a))) (q (q (w 0x18ec40780dd04b6 0x16c439983c70946 0x16b439c8051107a 0x282045c0170e3a) (w 0x1dcc16e873507da 0x138c494872f0b26 0x14bc298850909ca 0x1cc439586f70e3e)) (q (w 0x22c29884e710fa 0x19ec32088470e6e 0x114c22a836f0c7a 0x203c06e825b0e4e) (w 0x1ccc1e384a30c76 0x1ce4028883d0b62 0x14600b871d0b5a 0x2e401180251265)))))) (q (q (q (q (q (w 0x3bc07686f912a6 0xf1c24e80510d8a 0x1c7441e85b10e66 0x2e437c4017802e) (w 0x1463a981050202 0x23f2045c0ef03f5 0x12c38d82711016 0x1ccc11981030092)) (q (w 0x1c9c4b3883d0b5e 0x16cc38e82db00a2 0x5c39485ab0e72 0x1a4c15189488237) (w 0x25404b817f0d4e 0xb6c08d86f90ffa 0x1cdc04586c512ce 0x1ccc11985ab0e72))) (q (q (w 0x16cc38e883d0b5e 0x14439380170e52 0x16cc394401792ae 0x5ac0b680518e3a) (w 0x5940b380508237 0x1a9c058808b0d8a 0x5e41e80170236 0x24942a98555128d)) (q (w 0x244161871b05aa 0x16b439c83130126 0x1b140c0868f0e6e 0x1ca4413814702ee) (w 0x1cba028c0170b66 0x26c49582a5067a 0xb41ad80c30676 0x28439881a506aa)))) (q (q (q (w 0x142c28a89290e6a 0x16542ab85550ab2 0x1bdc38f872d124a 0x18f433d863f0e56) (w 0x129c32385d90056 0x11cc2d88733078e 0x16b439c81770d8a 0x604347817d0d4e)) (q (w 0x16cc39488270e6e 0xae00b81470292 0x1cc4389839910f9 0xb616281f103d6) (w 0xb438d82d50055 0xc4c02886f9007e 0xf1c2538641108e 0x60434785b10e66))) (q (q (w 0x1ce40bb86c508e6 0x51c0a488270b5a 0xae2d98729002e 0x86438983990811) (w 0xac05c8023004a 0x1ca4399868f078e 0x16cc2d88181062e 0xae00b81470292)) (q (w 0xb623a85130b29 0x1c6c028c1f1058d 0xa412a831d04ae 0x28404e80c104f2) (w 0x188c29785310b0e 0xb404f843f086e 0x1bdc38f887d0e62 0x175c307867b0e56))))) (q (q (q (q (w 0xc3430988470c22 0x5fc35387370546 0x1a3c2d787330466 0x1ce416d81490306) (w 0x1b14015871d0b56 0x1be401f814702f2 0x255c00b8753016e 0x1c8c35b83ba8053)) (q (w 0x1ccc3478029078a 0x51c2d781830962 0x2dc3a94029802e 0x5244138939005b) (w 0xac38e8017028e 0x26e014872912ae 0x2cc30b865f0d4d 0x15b449a87250c8e))) (q (q (w 0x51c0a48737104e 0x5c01680290e52 0x27e4ab802b0e3a 0x16a441389410e65) (w 0x1c7400b81470292 0xa439489570056 0x7ac4a64029805a 0x1c6c0ba82c50d1e)) (q (w 0x1ce416d82cf0d8a 0x1be404f82c90052 0x255c04d8723005a 0x5c0a3802b0e3a) (w 0xa60368722802f 0xae21e82a311c9 0x32016c06d0e25 0x164a04dc2ed05d2)))) (q (q (q (w 0x27e16b830704e6 0x28610f82210b79 0x30624484870671 0xb14061c27d058d) (w 0x4400686f88237 0x1a436c417d8e5a 0x5f6003817c82ff 0x152a0cbc4b51201)) (q (w 0x5fa0d2c417081a 0x7bc027417f802e 0x87e122821683f7 0xffa110c4b90349) (w 0x14f410b422b881a 0x21c40de821a8463 0x96e00b86d884af 0x1054440426d82b6))) (q (q (w 0x9ce122821884e3 0x51a13bc1b709b1 0xe4213cc0f102f2 0x97c160429d873a) (w 0x40c07f86f8853f 0x140c1d0838c8547 0x1cb40be42a58a0e 0xade13182c282fb)) (q (w 0x1f404081d31159 0xbd4179817c85af 0x4ec046813e85bb 0x1dcc25c86c2811b) (w 0x1be43e88902861b 0x161c2c7431d8e42 0xd6e0db8214867b 0xdd616280950581))))))) (q (q (q (q (q (q (w 0xe6604788910df1 0xf4615382a902f9 0x10aa1f5c2db10ad 0x9f417f43ed925a) (w 0x2440cf43ef8406 0x152c14082648813 0xa741dd440b8aa2 0x154221bc3bd053b)) (q (w 0xa042a8443f87ee 0x1542140c3f70a96 0x11d61fb828104ca 0x85a24bc1eb11d9) (w 0x66c10d44a7843a 0x13412b44b1833a 0x138e1dd83b90692 0x135c26f81cf0375))) (q (q (w 0x139e18a807a89cb 0xb1416382e104cd 0x144e2fc82b084cf 0x145635780b70d49) (w 0xce22a1c34909bd 0xd242724557868a 0x132c48487a88adb 0x89446f45878992)) (q (w 0x16f610585268b6f 0xe8628183a10a0d 0x174e035806d0d15 0x174c37180670d29) (w 0x1b740ad86908ba7 0x174c38b45d58eae 0x140c2de82c48bbb 0x1c37d45bd8742)))) (q (q (q (w 0x8522fcc743001a 0x1c308c19d0336 0x17e231fc1b5001a 0x40c16245f98022) (w 0x18fe008863e8c83 0x1bac003800d099d 0x21e232ec6eb0022 0xb6c0b284710d1a)) (q (w 0x3400886fc8cbf 0xa12346c759000e 0x1bf2142c54d0822 0xb12349c0ff0206) (w 0x12e426f46c390de 0x1c9614182c08dff 0x72e0e881cb0429 0x140a10ac40f07fd))) (q (q (w 0x784361451b8a36 0x9ee13d87248d87 0x1c961e183c70f05 0x1b4e235846d0da5) (w 0x170e2e1864d063d 0xe3a3fec3730769 0x1e6a1c7c463114e 0x11ce36986cd08e6)) (q (w 0x86a369c06b0d39 0x8ec0da479b8372 0xa960f682a49017 0x1fda41ec1ed0a0d) (w 0x154c33a48818046 0xcbc19884988ceb 0x11ce2398848915b 0x862424c8cb0175))))) (q (q (q (q (w 0xf7419c48b58372 0x8c10c43dd87b2 0x22f607d84609173 0x237e281804d0a01) (w 0xf8e1f1832f07c9 0x4321f2c3c10945 0xdcc22a410d8096 0x240607e845e91db)) (q (w 0x240e1b4835f0fc5 0x794492c4f311ed 0x141ff41e5835a 0x10442b3435186a2) (w 0x8d410b49298a9a 0x24ce1b384f29263 0x10be21784330d65 0x10bc35e84310f49))) (q (q (w 0x1e2421e86ae885f 0xd4a217c42f0f1a 0x1972218c42b06c2 0x85a219c2f505e6) (w 0x73c10c465d83de 0x124118478983aa 0x52c0a142319122 0x12dc0db863e8f1b)) (q (w 0x7ac20449358992 0x1ba249bc2c3058a 0x1ee63dc868b02e2 0x24e639983c10e45) (w 0x2506123824b02f9 0x9c24a2c0a701b5 0x2c437c4271888a 0xc9c25f40ad815a)))) (q (q (q (w 0x24b6192892c897f 0x1492031c04700c5 0x1ee42ea4525899a 0x19ae191866a8bab) (w 0x189a3dcc3251119 0xc9431046278022 0x223640e861a8c43 0x17c2467c841119d)) (q (w 0xc27145f1898e 0x140c026838c89c7 0x6d431349478a02 0x125e00584968c4f) (w 0x12ea015c16f0055 0x8cc32f44bb8012 0x17e63a185f88cbf 0x1a7a4a4c8030941))) (q (q (w 0x251a34fc7870786 0x19ec43c494d899a 0x136447384f292a3 0xe6e1cd84e892a7) (w 0x255e28183a10a4d 0x256600680110961 0x1c00680110c39 0xdcc22b495b8f66)) (q (w 0x258e1b984fc92bb 0x43a4b3c24310d9 0x23c05d4969811e 0x25b61b5803c92d7) (w 0xb8e17182e10c7d 0x6824b7c4891115 0x1324003800d0022 0x25ce008819a92e3)))))) (q (q (q (q (q (w 0x25d636884710f31 0x43a2dfc5bf0c11 0xdd61ba82c50096 0x232a304c3f70a95) (w 0x14c08f497787ee 0x12dc1a784dc80a7 0x255c1038502823f 0x1bb42b586f292f3)) (q (w 0x114c33a859292f7 0x25f62b486f28ceb 0x7b44bfc23b06b5 0x9ec0e589709303) (w 0x124026887a8397 0x108405c85149307 0x3400886a48a2b 0x1ad635a80070d6a))) (q (q (w 0x67204cc0990a9d 0x1b324c2c011000e 0x77430146cd81be 0x1b3607286cc8c07) (w 0xb02457c373115d 0x6f410c42e785ce 0x440038704837b 0x55c34b4987801a)) (q (w 0x1e744c3498982a6 0xd841b487c68f3b 0xd741b287c686c3 0x67c1c2843086cb) (w 0x1f1c2a784d30122 0x19ac20d863912ee 0x21d443d83610672 0xda61fb845f114e)))) (q (q (q (w 0x146a218c1ed10e1 0x89418444d383d2 0xa5c0aa83068a37 0x140c29a8978930f) (w 0xebe1d785268a6b 0x262e05780b50339 0x9424c6c00b04c9 0x263e040807d03a6)) (q (w 0xc9c192832d119d 0x264e40984549323 0x265610682070101 0x19b24cbc185028d) (w 0x144c108466d845e 0x15542ac85c28a27 0x13643c489528aab 0xcf619e849e8ab3))) (q (q (w 0x198434287f309f1 0x4d227cc4e10a5a 0x15c0fd45c380ae 0x1fce23584a283f7) (w 0xe0c36588d30a01 0x1a042c289488a03 0x2392365c59310ae 0x15f6365857f0afa)) (q (w 0x10da2bfc0f10b71 0x10441ff4027804e 0x76c25345b98aa2 0x19ec41b8674894f) (w 0x1b2e0db82188ceb 0x50a3f9c3c70fe5 0x37c15986050b92 0x11ac40445c985aa))))) (q (q (q (q (w 0xa34159460581ca 0xa441584857860e 0x8462fb85e10422 0x17ec146828f0a25) (w 0x84616782110c1a 0x207c23580e50ce9 0xdcc46c428d81ca 0x7f41038504851f)) (q (w 0x144e0ee82b08523 0x17c40d1826f0a2e 0x16542c98397080e 0x183c1ab85e10cf6) (w 0xc244a785f30c1a 0x9aa0d1c46b059e 0x21e15a82b1010e 0x1e62135c5830a59))) (q (q (w 0x1d42137c7c508d6 0xbb40be42b180d2 0x101e0db839785d2 0x23ba28bc0690f09) (w 0x8dc42d459583d6 0x17de034877c8be7 0xc2a2fdc2190e2d 0xb7a116c295045a)) (q (w 0x147428242958b7e 0x1476036878085bf 0x1ba20f4c1e905bd 0xf0434d45bf8bee) (w 0x22922fbc7250d2a 0x1b43c2467581c2 0x1c96033869c8d37 0x1a9a014c0290db1)))) (q (q (q (w 0x1aa23c0c6011286 0x261214dc6010536 0x43a300c1b5001a 0x1e72087c011001a) (w 0x189a40fc2ef05d6 0x1efa124c249049a 0x19d2126c7c10a32 0x21043d7451988da)) (q (w 0xf9440287fa8ceb 0x1cfc03686da8f5f 0x1b142b786d090b7 0xc9c19084d691a7) (w 0x14b6423852c91b3 0x452477c05f00f9 0x1f24a1c003000a 0x17c09b4949806e))) (q (q (w 0x26160548136929f 0x218c3df447f88fe 0x205430688569333 0x1c1242bc5e30fb2) (w 0x3aa4cdc0f901ea 0x604480010bb6 0x2260b481710d11 0x36a075c25f0585)) (q (w 0x82409b45db8152 0x1a1427e420985fa 0x267e0a886c8933b 0x163a4d0c46d0899) (w 0x3e437e49a3902e 0x15cc2b8872e934b 0x16fe2df8696934f 0xaa41e8856f12b5))))))))) (q (q (q (q (q (q (q (q (w 0x15bc39343d1854e 0x15bc3e249a98f32 0x54445949ab8e72 0x26be2b7869c935b) (w 0x15bc3a549b18d1e 0x55c35449b38e36 0x5bc35149b582ba 0x15bc3e049b782ba)) (q (w 0x1c0a4ddc7331373 0x26f6008800d000e 0x26fe356843d0f09 0x27063cc80e50e95) (w 0x1a1a3c8c7911379 0x26fc1e1869d087a 0x1f124dec4a10946 0x1a7a21ec6bf087a))) (q (q (w 0x1a7e25284a108d6 0x1a7c4de846b0879 0x26fc1e086ba887b 0x1a7e24e84a10946) (w 0x1aee0ad816d0d45 0x1aec34581570d0d 0x63412383188d77 0xbd417987908d7f)) (q (w 0x21364268504937f 0xeea35fc2f50d7d 0xccc22749c39266 0x271e17a88e0938b) (w 0x1ea24e4c4cb09ad 0x7c428347a98ad6 0x6d400389729397 0xc8c3c54973801a)))) (q (q (q (w 0x27361a4887f0f17 0x22720c6c18d0271 0xc6244ec025084e 0xef24e7c189138e) (w 0x3dc30e478b8f16 0x1e14034869c93a3 0x79c07c889893a7 0xb940c4831883cf)) (q (w 0x275643c87969133 0x26523ffc50b0ffd 0xe9e290851f074e 0x1e1228fc56b0f7d) (w 0x25b24cac69d00d6 0x8341d741d783ae 0xebe0598514841b 0x78a1b4c4cb06d1))) (q (q (w 0x5d432541e3846e 0xe6e261839a92db 0x262261c1990aa9 0x5442e4409984c6) (w 0x6f60d681bc8aab 0x1462261c4c70985 0x5a4463451982a2 0x231e4b687048b93)) (q (w 0x22ca4ebc2f30f39 0x82c4ab49d98296 0x1946328833893b7 0x233a34dc69b0de5) (w 0x204447649dd8c72 0x277e071846d07ca 0x235a4f0c0e311d9 0x85a426c387109a))))) (q (q (q (q (w 0x260c10b48d7809a 0x27960ce895693c7 0x279e4da89b70db9 0x12c20b6c16d0d21) (w 0x61c2e149e9912e 0x1b2407a89a48b87 0x269634986dd02a2 0x27ae08180f90d81)) (q (w 0x27b607f80f10c31 0x191c2c186170ff5 0x160e11284a5123e 0x1b720b6c16d0d51) (w 0x22a4229491f933e 0x57436048a981ca 0x1b8a48fc91f02d2 0x117a4cfc75102ba))) (q (q (w 0x57437649ef890a 0x133a376c56b0eb6 0x269407a89f182ba 0x27c437e49a5923e) (w 0x27ce1e0880893e3 0x27d607f81030c39 0x15f23c9c56b0f25 0x27e623589f7859e)) (q (w 0x27ee0f785350cb9 0x6ac0cf886b1251 0x1ef2435c1a1033a 0x1ef62b5875b13ee) (w 0x25604a80970aa1 0x5c60b8816f0d0d 0x269648f80f91349 0x1a424fec6390921)))) (q (q (q (w 0x22604486c902ce 0x59e375815d0eb1 0xa3640a82cf0519 0x116a4ffc1eb058d) (w 0xc8c1db4a0186fe 0xc8421543b78642 0x26743064a03864a 0x24664e48918933b)) (q (w 0x23724e4ca011119 0xddc4454a0187e6 0x1ee41004a058646 0x2232100c639119e) (w 0x1a22503c33307ea 0x2792504c16102d6 0x69c4a949e58352 0x6844f2419b8336))) (q (q (w 0x282e16d887893cb 0x28363e38a030aad 0x1d1c3a48a0b0e99 0x40c3054a0f8d8e) (w 0x27d40a3460b81fe 0x284e0f582569423 0xc9c19280130815 0x285e081889a942b)) (q (w 0x286646982d51355 0xe2a50dc29b0e39 0x27543ca4a1d873e 0x5640a7868893ab) (w 0x287e07284528d13 0x1dfe3c2856b0efd 0x1ae4510c2cf0055 0x1ae63d0875d0f7e)))))) (q (q (q (q (q (w 0x1aec35989890dd1 0x26264cf877c8d77 0x1d763d0815d0eb9 0x1ac24cfc15d0ea9) (w 0x1e3c3cc87551442 0x267e4cf86e68d63 0x23b23aec75d0ddd 0x21e44dd462f8c5e)) (q (w 0x1b72510c80f0cf2 0x52e36486a90296 0x2752511c1550d41 0x1a024eac755059e) (w 0x1e5c4ea83c10e0e 0xdcc0ff88ec8e0f 0x1d3a0ffc685101e 0x18e424c474f82aa))) (q (q (w 0x289646d84b90756 0x25323edc7db130d 0x1a4348494d8992 0x68a514c6dd144f) (w 0xcc424841a393f2 0x2cc3564a2b865e 0x1d4416787850056 0x28b62d784650efa)) (q (w 0x144c27e866f08a1 0x203c2f0837303ba 0x1dbc0d145138d0a 0x164c26385130f42) (w 0x23f4306860f0cf6 0x187a0d1c2cf0a82 0x10f43d245e18162 0x23e430a88030ade)))) (q (q (q (w 0x2cc337c0170f02 0x28be05c819c8edf 0x12543b7821f12da 0x1a723b7c0b70b5e) (w 0x1e02518c69713f2 0x144c30688f90166 0x178435c4513859e 0x88c518896d0a26)) (q (w 0x11943b787170346 0x16bc05b84950a52 0x2cc35841a3945a 0x68e2d784650346) (w 0x5c4359816b0d2d 0x25b405c84b082e3 0x2dc24a80b302e2 0x144e05981708447))) (q (q (w 0x1efc4cc83731325 0x1786156856f0a53 0x178435880b10e05 0x25b400b88c901ba) (w 0xb3c0d182230a26 0x16bc05b849508ca 0x1ac20d1c82d145a 0x88e23280b30cde)) (q (w 0x17864b680b910d5 0x2dc2d784950446 0x178428942238346 0x2dc2d784950446) (w 0x26ac2d8882d0346 0x1df42be87848347 0x144e4cf878e8447 0x236c25c83ab13f9))))) (q (q (q (q (w 0x1ba44fc86f28bc3 0x1ac645787a08cdf 0x1ac42be88af0f7d 0x88e167866f0446) (w 0x19be3da815d0fc1 0x88e41684650446 0x25ec0728813143d 0x1e7c3af46b9859e)) (q (w 0x14140ed86b90e07 0x103c24883ab073e 0x88c2f0835307d2 0x16bc0d18a2b08ca) (w 0x267c4fb87988447 0x1194111878f0eaa 0x27720d1c1a30b5e 0x16c40d14223896a))) (q (q (w 0x288447641a39356 0x194642086508d73 0x10ac24384890aad 0x19241f488d31082) (w 0x1f541b9850b0cfa 0x119441689bb059e 0x26a42c581a31042 0x20cc19d87fc8aaf)) (q (w 0x21e41f486790856 0x26ec3ea83c10cfa 0xb3c232876f8fc2 0x1f54510828e8f3f) (w 0x1e7c410428f8f6a 0x1604338479f905a 0x1e54383867f108e 0x1dec3cb89d50f32)))) (q (q (q (w 0x11942ab879f0f1e 0xe6a2abc5b30346 0xd640e2833d0e1a 0x19e424f852b10fa) (w 0x142c0ff863b0cc2 0xb4416983c109a2 0x1f842c589bb0faa 0x11942ab88210ede)) (q (w 0x15920e2c9a90346 0x162a168c3e906de 0xb42169c1c5144a 0x236c328830d0a12) (w 0x121c244858b08ca 0x68e0d181c505a6 0x68e0d182cf1059 0x68c168c5e10b15))) (q (q (w 0x71416885b3038a 0xcec0cb41a39352 0x211c3fe84f70ce2 0x19e433f88330d0a) (w 0xdcc43c850b0782 0x142c4d188ec832f 0x21e440b88ec838b 0xd662bb868e85a7)) (q (w 0x288a0d1c1a31355 0x12a40d1439b829e 0x2cc4c4857c8a57 0x1e143a882cf0efa) (w 0x15f435886e88aaf 0x7043f04565859e 0x15bc38e856f0aca 0xa340ae88be8383))))))) (q (q (q (q (q (q (w 0xa363af87a50de6 0x155c21680b30382 0x105422785e108ca 0x7060d1852b1456) (w 0xb3c059899f0af9 0x7043cc87550f1e 0x10545158465089e 0x1e620e0c52b0346)) (q (w 0x2cc22745578f26 0x1bb43de4565882a 0x11942b2828d0e2a 0x68c5158557085a) (w 0x7062d881c10a56 0x142c1e081ff11a9 0x7044dd87d5051e 0x105422780b31042))) (q (q (w 0x10b429587e11456 0xb444d484650346 0xdcc2e641a38a56 0x68e0d189aa8383) (w 0x7fe3bd88a90dc5 0x1a52146c51f0f6d 0xa3e3a886e302b2 0x1f5228fc5ab0345)) (q (w 0x203c4d488d313c2 0x20b40b488d28a57 0x132c47b45578fc2 0x68a0d8c4c90362) (w 0x277c3f044cb8b52 0x16064dd88d30faa 0x1f841b9890507c9 0x119434ac9bb0faa)))) (q (q (q (w 0x1b8e2b786bc8d63 0x18ec24f80b3104e 0xf041b9816f0ed6 0x26ec41687d50fc2) (w 0x26a441084650d62 0x1ba2358c4cb0a3e 0x247c3ab86cf029e 0x1bb42c088208ddb)) (q (w 0x1e5c36689f28e0f 0x1c1c3bd878f0dce 0x147c23284cb0dda 0x2442a846cd8d62) (w 0x11940ff46e78816 0x123432883e90d2a 0x7fe23281a3091e 0x1dfc4bd88af0519))) (q (q (w 0x20b20ffc46503fe 0xa363f087b502ba 0x25ec381815d0fc9 0x147c14681fe891b) (w 0x26a426586cd0d62 0x162c2ce88da83ff 0x124a0ffc1ff0346 0x236c25c83ab101a)) (q (w 0x147e19789108927 0x1d5a358c7a90f65 0x13920b6c17102da 0x1b361a288e70046) (w 0x1fd44a247078972 0x16b40ff471584ca 0x14ac31d41ff8346 0x14ae2ab88210942))))) (q (q (q (q (w 0x14ac0ff84a90fc1 0x7fc254842d08ca 0x14ac249858a8a57 0x14ae0ff81a30952) (w 0x68c295848b0fc1 0xc7c0ca84fc8ea3 0x3a407385ed0b76 0x23b418d801b0c4a)) (q (w 0x203c34287c9067e 0xf0424f863b1066 0x20844dd84d106e6 0x113c1aa858b0faa) (w 0x10b42a084650842 0x108c48c401b882a 0x1fbc26488410d62 0x122c26581ff0036))) (q (q (w 0x1d440d1852b091e 0x113c481858a8037 0x236c35840e7882a 0x6c07387ef099a) (w 0x14ac247848b03fe 0xc2a00dc9a90346 0x16b400d40e78f02 0x16644c8401b8346)) (q (w 0x3a619383250a96 0x16bc24a401b8036 0x233c25a81c0832b 0x19f433c83e90d0a) (w 0x1cec3a482db141e 0x1cfc3a3874d0d8e 0x26ec50588d28347 0x183c33d89ab0faa)))) (q (q (q (w 0x7fe4168781060e 0x5943528a170d0d 0x226c504431b82c2 0xc6c350861913d6) (w 0xc6e05b80b90282 0xcfe35181610d81 0xcfa1aac31b1059 0x20620a5c14b0736)) (q (w 0x17a434989ed05b6 0x2dc05c81ff028e 0x234c16d89aa867f 0x119441681ff0737) (w 0xd540a541ff832a 0x6540d1849503fe 0x12520d1c4650036 0x1ae43ea41ff895a))) (q (q (w 0x234a211c8211356 0xe6c3da842301c2 0x2cc23280e1905a 0x1ed20d1c1950346) (w 0xe6e41688d3029e 0x1d240e088591415 0x1d1c3a686c70e76 0xcfc42444238e7e)) (q (w 0xcfc05980e0867f 0xe6c059835481c3 0x24421181ff01c2 0x18e4220854f096a) (w 0x6540d1840f0836 0x38624a801b08ca 0x1d120cac40f0fbd 0x68e0708a250036)))))) (q (q (q (q (q (w 0x2dc28281f1145d 0xcfe24c83ab073e 0x16bc0f4898f0ba5 0x7fc38b83ad074a) (w 0xeac1cf81a31056 0x125451281950932 0x68c19f80e1115a 0x12540708a25032a)) (q (w 0x12542d989a9115a 0xb1402786fa81c3 0x1d2c2b78016832b 0x6540ce81eb0347) (w 0x20842b786d2832b 0x2e40ca80170e2e 0x10542274195816e 0x5d40ca41e99456))) (q (q (w 0x4840968a1d0036 0x189a095c0e10256 0x21220cac25f03c2 0x262c16241ff8122) (w 0x64e0c989b30b2a 0x26cc19fc5951241 0x6c0c982451172 0x3842d78121025a)) (q (w 0x4ac2ee41938256 0xc2c04f80a086ab 0x203c2ef86170cf2 0x664260831f0c6e) (w 0x1f541b9865708a2 0x20b441083e90f02 0xb1416181db03fe 0x11941aa818710b6)))) (q (q (q (w 0x524268801b0a82 0x1c5c0708121025a 0x27e4d481930256 0x27c2d780cf03d1) (w 0x97c2768710813f 0xb14161834f03c2 0x1b438c40a1867e 0x1e1c3a686f50142)) (q (w 0x4b4090812b013e 0x204fc0e10036 0x1144476804100ca 0xf0c251863b101e) (w 0x6c4d9400186e6 0x1b54000868a80cb 0x26c2000c6ef0dbe 0x16fc410800100d2))) (q (q (w 0xb140ca82c28003 0x45c23280008143 0x16bc04f80651176 0x1842000c01b01c2) (w 0x1e72067c0f901ea 0x1c444ad868d0afa 0xba416484650d96 0x22d4067833f05da)) (q (w 0x1942d78001048a 0x59c3ce400181c2 0xba417686cb0c7e 0x91445a80cf067e) (w 0x19445d80010baa 0x26a407085af013e 0x1c5c0d1885a8003 0x1ed2067c01b0002))))) (q (q (q (q (w 0x4ae38b882100da 0x4067809f1176 0x2562000c58b01c2 0x16c4000409f800e) (w 0x163c33484c28003 0x211c41286790382 0x114416c8633101e 0x33e28583730cfa)) (q (w 0x121c244896f0ca1 0x19e419e867082cf 0x196434288030cc2 0x7020c9c3c10a16) (w 0x59c3a081930446 0x1d243a580cf07d2 0x1cfc3a3874d0e76 0x65626884650e86))) (q (q (w 0x66631988250381 0x1f541b984511376 0x119425a88211356 0x26c2ca41a387d2) (w 0xd1447383ed036e 0x1eca04dc4a90182 0x1eac3ac87ad019e 0x20844d5809b019f)) (q (w 0x12a432883e90346 0x122424384d108ca 0x13240d181668137 0x26c36680c082cf) (w 0x20844d580cf02ce 0x233c1f484d108ca 0x13ca04dc48702ce 0x26c2da40cf8f12)))) (q (q (q (w 0x6c0708001032a 0x59e1a787ba8137 0x6561a781b909bd 0x1f4407a819d0581) (w 0x16da0d1c595067e 0x1ab40a485f7100e 0x3c4059814702ea 0x26c4d440f18f06)) (q (w 0x7062b787b28137 0x17d437d803f03bd 0x233c0ca864d07f6 0x12d418f81f70c72) (w 0x65c0c985cd09f6 0x1d2c3a083730a16 0x1cfc3a3874d0e92 0x83c268854108ca))) (q (q (w 0x6e406784dc8327 0x64c17281a3069e 0x2d422740cf8b66 0x26cc2bf812a8327) (w 0x3842d98a2b019e 0x26a400d80010136 0xaa444c40018b16 0x26e0f5819c8037)) (q (w 0xb0446585490549 0x33e0f681a30b2a 0x15240ff803901b5 0x16f416389710396) (w 0x49c174813305da 0xce425688bb019e 0x12242d7894d1116 0x40f680e1090e)))))))) (q (q (q (q (q (q (q (w 0xeac1cf882a8073 0x3860ae83e4819f 0x1244207841506a5 0xe451585e1019e) (w 0x80201cc0650002 0x162c25c81b10e0e 0xb4400080390b5e 0x38436c40018002)) (q (w 0xe639187330e52 0x2067c5ab0001 0x159434a40e18b52 0x119441089a90aae) (w 0x4ae07080cf0a3e 0x2682099c56f0f31 0x234c3da83e51022 0x4cc3f087d51376))) (q (q (w 0x38409586ed1042 0x96a070c0cf08ca 0xf9431d880f089a 0x1c740b485a90e66) (w 0x1c8c36287290e62 0x423280e10e4e 0x16ac24940cf819e 0x59434540e18002)) (q (w 0x3842c5412b8d82 0x57437940cf819e 0x57436c40e18f4a 0x1f412941338e52) (w 0x86c0fe8121024a 0x13bc1b588b90142 0x68c0dc816706e2 0x15bc3d787c08243)))) (q (q (q (w 0x3c605980f10536 0x20bc078856f0d35 0x70438481210e2e 0x16a424582f108ca) (w 0x10b42c140f18002 0x18ec090876b0e2e 0xe41b987090782 0x1ca439880170e66)) (q (w 0x1c9c39187370e5a 0xbc423288db01e2 0x16a4067848b00ca 0xe62c580010b3a) (w 0x1940a488bb0cdd 0x4067848b0072 0x3a400085ad105a 0xe6344812a8003))) (q (q (w 0x1962b785730f85 0x33e032892f0e69 0x3a6060896f03e9 0x3c61598607121d) (w 0x1c5a090c2170e2d 0x1b4370412580da 0x65e1e488748257 0x206a095c12b0ec5)) (q (w 0x15c09b41b186ee 0x3a623d80e88397 0x50a032c0650e69 0x4fa042c0c5010a) (w 0x40c02841df80ea 0x834105813e80a3 0x3bc09b41e98a4e 0xeec1c641f580ae))))) (q (q (q (q (w 0x9fc06b80aa83ef 0x11409e813b0832 0x3e400582c50586 0x424049838e81af) (w 0x6660cc8666827b 0x7ac43886c30019 0x7fe1f7821683fb 0x23fa100c63108ad)) (q (w 0x1e0450d420d84f6 0x9ee50187648447 0x9fe00780130029 0x253a152c1550fb5) (w 0x11ac25042d18912 0xc7e2c089a885b3 0x24c219ec2e50589 0x81c436433f83c2))) (q (q (w 0xd561e384a286a7 0x11521b5c3c10949 0xd6a1bbc0e308da 0x9d442f43ad843a) (w 0x3140e1801903f2 0x66063830b010a 0x19aa042c3db111d 0x31e1dc83bb06be)) (q (w 0x43622d810d08bd 0x12ca00cc019060d 0x1adc3f641c38896 0x9d64da875683f3) (w 0x242443f853b11ad 0x169429243db89c6 0x8fc1ad44198416 0x8be165822e8847)))) (q (q (q (w 0xb2e1c381ef0a0d 0x4d2226c8031181 0x7c4320445181ea 0x1e603c81de88af) (w 0x77e10e82250bf5 0x1acc374815504e9 0x86c38b427593ce 0xe061c0850488b7)) (q (w 0x122608580f908e5 0x1a42245c1ed0a05 0x8dc38b42b18562 0x1a141b785cc846f) (w 0x12463f883bc891f 0x8fc36544938672 0x12561e983ba847f 0xf741ea83f10c35))) (q (q (w 0x92c15483188933 0x1b740a686908953 0x27b201cc0390d92 0x644254414d8206) (w 0x7d60ba81f48323 0xfb20c7c18f05a1 0x20ec4e442d19406 0x4f6005813c87db)) (q (w 0x27a1a9c3530915 0x40c0fe409f836a 0x122e007891483fb 0x27fa254c15f0a9d) (w 0x7544e144ad8216 0x13061a687bb116a 0xd2400189cd05a1 0xee2261c56d0a86)))))) (q (q (q (q (q (w 0x202a1dcc7cf1236 0x49c40e44cb846a 0x4fa093c19710ea 0x44608a81110086) (w 0x68a104c2090271 0x7541ad44cd85e2 0x17cc38b435b84ee 0x13be072895c89db)) (q (w 0x1a62015c46d0055 0x26340f9435986b2 0x456433811483e7 0x1772070c0e10ebd) (w 0xdcc27b45078476 0x13de4d488210faa 0x191c30b830b1059 0x18ec34284f68617))) (q (q (w 0x194c27b451f8946 0x162c41684b9060e 0x44409c4525896a 0x61c02f813a8223) (w 0x146406e88d30e12 0x5ec508452b8286 0x1e9429587b50162 0x14ae3d987770b56)) (q (w 0xc2431383ad0e2d 0xb2415c82ef0a36 0x210c45a87d0875b 0xc2c3fd821d0e2e) (w 0x162c32386170b5a 0x1fbc224852a8a37 0x17ac3bb851b0f02 0x191c30b858b075a)))) (q (q (q (w 0x1ed21d6c25f0f66 0x143414a85190166 0x39c184890d0526 0x1a74119822d0616) (w 0x16343238617075a 0x16ac3d282ad0b5a 0x8b639b87b10e1a 0x40608281010df9)) (q (w 0x1b3c3ab81650d2d 0x1f2c06340898112 0x5962268614818f 0xda422f84650fcd) (w 0xd5c08e429587ee 0xd5e0ed8962823b 0x185c423826b0609 0x1142135c6830cfe))) (q (q (w 0xbc48343058146 0x1f2c3dc88dc875b 0xd2443f83bb079e 0xf3e37086eb12f6) (w 0x11dc2228a0d12f5 0xf3c000888f08f2 0x1bc437286e10dd6 0x261c35e43cf92fa)) (q (w 0x564347444d8ebe 0x47425044518e3a 0x18ec18483070946 0x178c3ec85c10c1a) (w 0x21ec000411d859a 0x1b440ba869c8a37 0x240c16888e68a57 0x10422abc4b9068a))))) (q (q (q (q (w 0x23922b2c32d0812 0x16b43af822302de 0xcdc3a987ef0d7a 0xb242168333065a) (w 0x8b404882648aff 0x1fbc35e816f0942 0x1d7c3e081b30ea6 0x169c2d685a90a46)) (q (w 0xccc19683370afe 0x1efc20b8415085a 0x234a116c7990442 0x1e6411682f108da) (w 0x103420a82bb08be 0x1a1441c84f6845b 0x1a04401849f077e 0x9bc43c850b0cf2))) (q (q (w 0x117c25a822d0f8a 0x24413282bb034a 0x1efc2068415085a 0x1d4c13e82c90442) (w 0x1c2c40282d8845b 0x16c43af829b02de 0x10b4164822d0f82 0x1d4c3f786bd0e6e)) (q (w 0x8b6199832d066e 0x1af43af829b0e15 0x7760ee821084cb 0x1a8435981690d51) (w 0xa6e3e8894a82d3 0xa7a075c2e101d5 0x114436c429f85c2 0x88448183388577)))) (q (q (q (w 0xa1e143813a8443 0x2ae00580570156 0xb8635e81550de5 0xbc6049808f10ed) (w 0x482196c0031425 0x2222112c21d044a 0x46c0fe4337835e 0x10360f58003029a)) (q (w 0x257c2cf804b0589 0x14e426c44519062 0x156224fc1b90432 0x276c28144f78372) (w 0xd4e1a989568a07 0x183415a84a711f9 0x50c2f187d9102a 0xad616780670e2e))) (q (q (w 0x129e05c80b70c39 0x102c304815f0589 0x14fa0afc3f708be 0x16d43f0830702ca) (w 0x221c3af822307de 0xda405983130b42 0x106416482c708ca 0x51c09681490712)) (q (w 0x117c4c182c508c6 0xfdc2b784a7020a 0x4b62b980650ea6 0x1d7a0b2c9170951) (w 0x278c10e831701ce 0x185c34284fd10c6 0xdbc05986470c76 0x57c25a83890f7e))))))) (q (q (q (q (q (q (w 0x52409680b71306 0xfdc0828463028e 0x1d4c2b98065094e 0x267447c43178ade) (w 0x26ac3af82231332 0x26f42d485b1043e 0x2cc44387e10d3e 0xe141b7845f08ca)) (q (w 0x57c25a83890f7e 0x4b43a580b71306 0x41423181470292 0x15cc03284a707ee) (w 0x4b618b856f0ea6 0x102a18bc5290e95 0xfbe27283898852 0x5243d283c10b8d))) (q (q (w 0x1e14270875f0446 0x51c2d5821d049a 0x237c16587e30b5a 0xfbc43389fb0cba) (w 0x2e405984a70852 0x2dc27a856f0816 0x15cc032858b0972 0x1ac295424d8ea6)) (q (w 0x1c5c17f81170597 0x27ec10583130f0a 0x115c0a3827d070e 0x272c0f888df08a2) (w 0x2e425389f500a2 0x19425c87530ade 0x146126858b0ae6 0x3b607780ed0c39)))) (q (q (q (w 0x5ec3af82cd04c9 0x128c1e1869d0302 0x18dc40786170c76 0xdcc0a4846d06ee) (w 0x26a42b780510f7e 0xe2426b40ef825a 0x1d4c11985c709c2 0x5ee2c5857300ca)) (q (w 0x16a44d586770879 0x1f841e1817b1376 0x5e40ba875f0446 0x26a4368852b02ee) (w 0x1d2c0a480b3025a 0x1d4c05b83b30ade 0x25d431788aa82f7 0x265c4d5875f0446))) (q (q (w 0x38c07787e10b56 0x4b44d4817b022e 0x1d4c05980510f7e 0x15bc3a581450292) (w 0x1e241ed893281c7 0x2e4484856d09c6 0x7f40f580c282f7 0x5e42da40c3926e)) (q (w 0x6bc189859b05fe 0x1fc34e41af835a 0x1d7a105c3bf078a 0x26ac30b85ad0b6e) (w 0x18a41da850b0c5a 0x6bc16280450416 0x13840eb84f303aa 0x1efc1b980b30d7a))))) (q (q (q (q (w 0x52409689a900a2 0x152c1a2833b0e2e 0x51406184e50852 0x38c05c87770f66) (w 0x162c253817b0f0a 0x1f042b980650ea6 0x6044ca41d78ade 0x18b430b85b7105a)) (q (w 0xb14022820b076a 0x13640e481cd035e 0x1af43e081d711ee 0x1443df83730166) (w 0x1c5c0a4812d1352 0x1394214854b0676 0x1ddc3d981450186 0x5ec3c280e30172))) (q (q (w 0x15bc3a9858b094e 0xb2a0d7c57300ca 0x1d7c111826f07d6 0x16a42d887e11356) (w 0x152c2a981af0b5e 0x30c38b84e50852 0x2cc05c87b30eee 0x38c0a28149025a)) (q (w 0x162c253817b0f0a 0x15cc032856f0ea6 0x1f840b1831e81c7 0x142c32441af91a6) (w 0x6bc2d589ab03af 0x1efc3c283730f82 0x15bc3a588d31352 0x93631d89bc8417)))) (q (q (q (w 0xddc18b880f043e 0x1f842398a1902c6 0x1d2c10585af0b52 0x234c06e89f50092) (w 0xdcc071864b028e 0x129c35e817b0f0a 0x162c3a980b90166 0x1443df812d1352)) (q (w 0x22412640e38ade 0x87c40787e10486 0xc5c47685af110a 0x25d443f8a190f0a) (w 0x3b402580490e96 0x2e405984a713ea 0x4b44d4814701ba 0x26ac2b780510f7e))) (q (q (w 0x2263a9858b0b52 0x1d7c11186771379 0x1b440bb817302ea 0x5242b7878501de) (w 0x1b440bb826481df 0x11541bb84fd055e 0x18ec30b880f0d0a 0xdbc1df84a30c8e)) (q (w 0xd2443f83bb0166 0x1443df89a901de 0x5244d580e3096a 0x162c2d4826f0112) (w 0x3be2b7812d0ea6 0x122c162822d058d 0x129c0a2804d0796 0x1ddc1a4887f0776)))))) (q (q (q (q (q (w 0x26ac09689a90f66 0x2243a9858b0b52 0x1942b780ef0e96 0x173c02941638ae6) (w 0x17c42f785c1013a 0x10ec307850f0a22 0x22ac1f58525086a 0x1ac29582db0b92)) (q (w 0x88c01f80c30e2e 0x2cc25381450d7a 0x1ecc3bb87530172 0x1940a487750f62) (w 0x1efc3c2875f0ae6 0x58c096856f00a2 0x9bc077874b0b62 0x26ac071856f025a))) (q (q (w 0x1f82029c0890b52 0x26aa029c0530b5e 0x1a7432f806b8b56 0x60c3af822311a6) (w 0x1d4c0c280b302f2 0x1443df812d1352 0x2262b780530f82 0xc2c34283570449)) (q (w 0x1f043c2869f0c76 0x276111856f0ebe 0xefc112830b0945 0x21fc1dd84a7009a) (w 0x1d4c236809d0692 0x1efc09689a90b16 0x1f0407184b500a2 0x2243f0814900a6)))) (q (q (q (w 0x276111856f0ebe 0x13a402a81c700dd 0x187432785cf007e 0x2dc19485ef0a1a) (w 0x10ec1ca852f0172 0x1a1442385d1080a 0x183430984a506aa 0x8cc2e380e70616)) (q (w 0x88c04e852b078e 0x1ec43a985770d7a 0x12d402887bf0eea 0x52402987c101c6) (w 0x15bc3af80890fc2 0x1564aa85ad007f 0x147c31d848f10fd 0x162c3a983c70fe6))) (q (q (w 0x15bc3df850b1352 0x1a740c0803e80df 0x1544d5826f00de 0x52404487e112aa) (w 0x38c25a8051025a 0xfe2b780530f82 0x1561b985cd00d5 0x18d4476897500d5)) (q (w 0x1e140d780550cb2 0x1af4025874b10fe 0x2cc25380ed13ea 0xfc0a380dd0172) (w 0x38c25a80530f82 0x4b44d4858b0ea6 0xfe2b780510f7e 0x1f82028c56f0de6))))) (q (q (q (w 0x117c44584650942 0x39440189a9114e 0x23f415a861501ba 0x15bc3d987770ea6) (w 0x26aa029c159085a 0x1d7c02980558b52 0x1bcc12282430d3a 0x14e10e803f0ade)) (q (w 0x1be416824f0e49 0x16a44d5808983ba 0x1efc10e803f0de6 0x15cc03284b90e2e) (w 0xad402a409d8ade 0xfdc0ac89a901ca 0x90c029869d0ebe 0x1bcc3a9809d048a))) (q (q (w 0x15bc2b98065007e 0x117c1a288f480a7 0x26a41fb87c7114e 0x37406f80e50da2) (w 0x1a743af8159056a 0x1bcc3a982450486 0x1943d98777007e 0x26ac029856f0ae6)) (q (w 0x22438b40538b52 0x1efc2d489ab00a6 0x1bcc2b980650972 0x14e10e803f0ade) (w 0x1560ed85351331 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393614),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1302582),(12,29233222134314316329596799643072931738253860741130),(13,7121285482350571135129),(15,109962371203209),(19,8634058125025498710151),(20,113260301303855),(21,36573585121556136433262617),(22,95662813659167),(28,864778000343892001),(31,1302583),(40,450590),(41,8892371099848374968375),(42,76170665401809803871715371),(49,111611974123661),(50,1982578),(53,1843324),(55,8892127846637041475615),(60,66498631664601462463430801),(66,72846193360510446223368386),(67,52174511276858908223245567086349860904),(69,716158662817660982),(70,8117414157133615882380),(74,133605830647955),(76,9003105611335123452051),(77,7158178969948368552070),(79,1026919682832433320),(80,73450656103665879947215002),(85,4462655047742850250367179798225035),(86,87421443194934),(96,8412728729037172129949),(97,564559297716255215792646348934),(99,1026942225639661762),(103,242),(107,8117544776917985763467),(112,1008911880251441185),(116,599232802892935526924194168989),(117,1094480824873951386),(120,309521584070553912365539541018),(128,8080538682834816122944),(134,66499000698567076326113426),(135,564566551012904980684949651611),(136,4462669911486872350414054800654482),(137,8412728724089973891266),(138,71032730812567764683939986),(141,102816485294234),(142,390660774542806199975480254115423709274138),(143,8634121186418619629703),(144,11812552750),(146,11677589535),(147,986395533462945950),(149,113262785183791),(153,1008893182312103969),(158,1053962723153895571),(165,864778000343957537),(166,842260551895662620),(175,73450582456316566384623762),(178,8966113030801896980626),(179,1044962121572802695),(180,8265006121922442043416),(182,1008911879848984609),(184,1008889889078911009),(190,98967590600758),(191,5302042641),(198,66498041368780108440174737),(199,8301958157414907936913),(200,869298093518168209),(201,8265118744352747225223),(202,1040455773166362759),(203,986395533261389980),(204,309519165923793816569373777949),(205,72544072590559982507868294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,73449401725068867697614982),(210,133605831155925),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(216,8523382168583667310797),(218,107214464712872),(221,95668787273862),(222,1035924683063926918),(223,126455515504774),(224,1876023),(225,564568668108990981562980106393),(226,309520072839559989372977274906),(229,66496823744058005491163275),(235,37783101309053012942479389),(238,37782879758955350617096239),(239,91267048939569),(241,96218878451851),(242,72544220187048166131343531),(243,869297544030822539),(244,623994324093756131316914692244),(249,6862999541770848927915),(250,8117283551094550700171),(251,8043717277023668322442),(252,15101190289),(253,71031845175181499461410955),(254,8412557569709665673355),(255,76169411036724690083463324),(256,1292583126337929242),(260,5111711971772808855189187672096916),(262,1089974476467544234),(264,37781330205429361757511722),(266,995415378779332754),(271,132502896590993),(272,73450914551760238665105602),(273,12886147129),(274,93466072195121),(277,981904030141407378),(279,1012669107979486760398422941730),(280,1085481321395085451),(283,97318390079534),(287,132506654728361),(292,8892357563211104788625),(299,126455582638214),(301,442398),(307,8929093429219252453522),(308,133053390676114),(309,115154648939325402485588016),(310,53329938096145),(311,1135026960918650973),(312,68917073748282960992985282),(313,132502896558225),(314,1008911880251703329),(315,1044962122311000233),(316,123707608785053),(317,14497112150),(319,107212048482320),(320,1094498968963571893),(322,1135040711928258738),(323,66497598520821549844570252),(326,123158188507169),(327,7600923336367873310753),(328,129206173704365),(330,63143259022070486876057845179031199804),(333,601709890642776143012215996550),(334,8634058125027915120778),(335,1094480824873951402),(337,842260551895662646),(338,2398346975798534291481),(341,12886417581),(344,927847086018789407),(347,1094478076094660755),(349,864777999537848353),(360,972895730300936330),(361,309519165923766794971609792538),(363,7674741838960152158348),(364,12987070831177367224352),(366,869298643206905910),(367,1058458625931321514),(368,711652312061845537),(369,68915893012529460567990440),(371,1139516821147631786),(376,129207314800787),(386,56826413324833400894414988),(390,76171292834334579537576138),(397,557138004341023851702978617377),(398,73450582456301171074187318),(406,126456387985547),(411,1080969475833340048),(414,869297543829495962),(415,106115422871725),(416,972895731106570441),(424,65894353330339971014918343),(425,76171182131347188388061354),(428,15436218384),(429,1040455770481967273),(432,1094502817254269129),(434,1094495120404390089),(436,1094502817254269082),(437,12987016787981637378080),(440,127007620407462),(442,65893947393870761792094364),(448,1062978718434410635),(453,1053962173398221003),(454,981897982156300426),(455,8634062630277010899082),(456,1053962173263995018),(457,1053962173398212746),(459,851283145185796150),(460,936862532349509686),(461,105563720744993),(464,129207784546474),(467,9298240007368015610001),(470,53199119357155449502834823),(471,118208171425816),(475,13960339651),(476,8744783628215493673154),(484,878304192523108507),(485,8892357580805304344770),(487,123709890478110),(488,106115288629401),(489,8412670175645416308881),(494,8412728724089973784721),(497,1080987069898670224),(498,12987016787981905813536),(502,1053963273782313099),(510,1094495670428213395),(511,981902380739747986),(512,1089990970819895442),(513,1089990970954113170),(515,69822439794274045843972150),(516,106664641511558),(518,8412557566959812698140),(520,133605831123122),(527,9003002018100078502036),(529,1085494515534741673),(535,123159664853081),(536,129205167055017),(537,7121294485151041167390),(539,1053962173465280650),(543,1094498968963571890),(549,8412728726838417309849),(550,96721149803507756529279007),(552,76473524266718036718076043),(557,11409866798),(570,8966135553749580988562),(575,66196547657538609962229900),(577,8412710713539151020189),(580,9298167922280885215325),(582,1035951072483721249),(584,13893214406),(585,8412670174545434951874),(586,8412670174545300701329),(587,1089973925906169995),(588,38884543823237938542435237913033195665),(591,1085494518957334663),(598,986391134678147211),(600,873794544776331398),(603,15705358563),(605,8375664079363223412871),(606,16242229475),(607,16242262243),(608,1080990918054895751),(609,69823878815974173909311662),(613,878308042290372783),(614,76473524082046261934661766),(615,711649014735487006),(617,1139539913509134509),(626,1040455772025503878),(627,7121276466353612619912),(630,102815948218414),(631,104576031409769848825667615),(632,131957033582792),(633,131957033337000),(635,1080990919329964167),(636,576932954936423346739658637360),(640,9298240006267967594703),(641,9298240006267967348906),(643,7600927850414539522192),(649,8265123235304366096417),(650,968361341260742680),(651,113257750978577),(652,436899197539835933),(653,8966113033551817031834),(654,1053955569616281631),(656,1135039063399415980),(659,1135039063399170220),(662,1914091971288039472),(673,1040455773166624934),(674,1139545412208287850),(675,16443400371),(682,4612122900030191558685),(683,8966176092743297212554),(684,1080990919329964198),(685,13724918087124272185396),(687,1139544311555645621),(689,138554908754132),(690,1094498968560287878),(691,138554908508340),(694,8523413693780991524998),(698,1884374),(702,37783396411922745173442592),(707,125908511481958),(708,1020099166546597742856454406176),(709,230),(715,68916594069877302637379729),(721,58337054090517623562469515),(732,8966135553199758000274),(734,76171182131347188388020378),(737,56825306493165181198278795),(738,3579064711049474465818),(741,3547451),(742,13356005721448725102666),(745,113260302041135),(746,1008911880251637793),(747,3449113),(748,3547417),(749,65289853400915678606860424),(750,113261375897744),(756,102815075917963),(757,3547423),(764,837768498281513018),(765,11812519982),(766,1035908187906162790),(767,103),(768,1026919682631098536),(769,32644945066126123295170586),(770,37782510941179011878092831),(773,8855279415932480438384),(779,3547457),(780,702641815480746012),(782,80273610948728),(783,1053922586415644778),(784,69823509818040105039192202),(785,15052993570294320398402),(787,1026919683100868776),(789,3481935),(794,3514715),(801,3023201),(802,986403780672577675),(805,87971601817739),(810,3416427),(811,32342381650910976496230442),(817,842260551895662682),(818,9335079443522806939842),(819,104576695564619044209549341),(821,1026942225639629000),(822,112736502093620529255030818),(825,2398346976348357255194),(826,15369650290),(829,3416445),(834,3383659),(838,864790096045736000),(858,810742502202212376),(859,1695943),(861,1008893188151312417),(863,869295894763380881),(865,102816082665626),(875,544757697290793403921059741836),(881,10200997912),(883,133605831098554),(886,1008911880251736097),(892,80273610948662),(894,864771402066083904),(895,1094503917571063974),(896,927821796849270862),(897,15436611648),(898,1008886590141939808),(903,118761684885575),(904,1135006073687965820),(906,534846318626551399663375892616),(907,1425454),(935,878307482668359705),(937,214),(942,8634085138376321482785),(952,8929206035155875692742),(953,1094504467595583690),(964,15637799081),(965,1026940026280861894),(966,1288046537804562457),(968,981883686357368922),(973,127005338452103),(974,1008905284121591904),(977,1288079525166710815),(986,1294366),(989,1044962120431952007),(995,1094495120471548102),(997,1026942225639678146),(998,118211661652170),(1000,8965991420966902775942),(1001,8855477612254001168582),(1002,1917034),(1003,1035951069798907993),(1004,3383583),(1006,1094495670428688586),(1008,1835104),(1009,1094503917638443206),(1012,128106997817542),(1013,1026940026280878283),(1014,123708951281809),(1015,8412692696941886718105),(1017,106390084321065885076029457),(1019,129205167055014),(1020,15828238769223822409760),(1021,11806425149669892284448),(1022,12322906976431257542726),(1023,309519165923789306921090285597),(1024,1139513522008596634),(1028,3579082725447983947802),(1031,3383643),(1034,3416379),(1036,1134987379708313724),(1038,14765744323),(1039,9335061411529963667552),(1040,1687630),(1041,117658348642438),(1043,87417684697142),(1044,15100510262),(1046,1572928),(1048,1094504467595583658),(1050,29319698112943136233275424),(1051,3416411),(1052,127008023118031),(1054,1058470170803527855),(1055,66196252509633430609363084),(1057,102816149790859),(1058,8855446081008020537488),(1060,7969961829221736317074),(1061,129206173802669),(1062,76171182131336742020923531),(1063,1080987070167130256),(1064,127007553347719),(1065,34156139382775536758947882),(1066,118211460325511),(1067,86742825904327642453377050),(1070,120407261962379),(1072,13960339591),(1074,990912328639144095),(1076,129207314800838),(1079,12685009069),(1080,11745444009),(1081,7121204408759574691976),(1082,14698438810),(1083,1058466323049865370),(1084,14020088508102268911676),(1085,1094495120404332698),(1086,13577366650333239574576),(1087,127008023109834),(1088,129205167054983),(1089,1094495119531794579),(1090,96768768565387),(1093,8412728726839155589314),(1094,8634067138824709456076),(1095,8412728729038447247554),(1096,114363102093451),(1097,129204361674891),(1098,1013430326775767194),(1099,1695939),(1100,7121285486749087408281),(1102,14564311239),(1103,113812742299787),(1104,1058466873409249419),(1105,106114617524369),(1106,3579082729846030458906),(1107,120410617782426),(1109,11806479192865420607517),(1112,134702725243050),(1113,1288061931168718877),(1114,127005405601927),(1115,1013413832088191132),(1116,11812593799),(1118,990912328102027403),(1121,1589839395724034140),(1122,73450914385104509913620614),(1123,67705712670180088998838368),(1124,10671570977),(1125,118761685926023),(1126,34156139369260889183813712),(1127,1135040711928479954),(1128,76171292811814382176207058),(1129,1277980),(1132,15571148995),(1134,1040450275608510671),(1135,129758144512139),(1136,68915893012521213693763723),(1137,37783211944482009621430304),(1140,1139516821147566234),(1141,138554908508349),(1143,7674768860558251925640),(1144,1058449279075721355),(1145,1414228699687387195),(1148,11806479192865622130720),(1149,990912328638898323),(1150,11806479192865622065184),(1152,990912328639144093),(1155,6494033124652764766344),(1156,1044962122311327951),(1157,13893156939),(1161,127008023109713),(1163,103916332540050),(1164,1080990919330308294),(1166,7711175920355106873370),(1169,8966104026902922125513),(1170,8855477611152744497320),(1171,131957033476273),(1172,1135040711928217778),(1173,73451099037217024275710150),(1174,14161338506),(1177,131957033410728),(1178,70730536080009972552138919),(1180,1080977166776803382),(1181,1085494518219399313),(1182,8892371093253318426640),(1183,1695946),(1184,869293696008462390),(1185,981886983952621703),(1186,65288783476248604570755208),(1187,8707921672962785788108),(1188,7674750846159474008204),(1189,1058448728716075162),(1192,15385147569556775731260),(1193,1080990919329906854),(1197,98967590600824),(1199,1094503917571096746),(1200,1753142),(1201,13355924648408021327914),(1202,70730204169238078947467402),(1203,1085496715766096047),(1204,981871590655615114),(1205,86871821713542),(1206,87421711687819),(1207,68917073748281861346967709),(1208,124806650757288),(1209,1026919682631073959),(1211,1094495120471548039),(1212,9298240006267967250602),(1213,15436333086),(1215,1040437628540108969),(1216,8671010152272834715817),(1217,1094495120404078731),(1218,66498779112442267255906444),(1220,8265069192108837552161),(1224,16913424579),(1229,8264983604474263158880),(1234,58035339135439730027274273),(1235,1884275),(1236,1785946),(1237,2064508),(1238,1288082823701585949),(1239,9664126992),(1241,1523770),(1243,711652310518341665),(1244,16107044919),(1245,1966192),(1247,8043649714780571410522),(1248,981886981401468955),(1250,1008925627301560472),(1251,8412584596254762442891),(1254,8523422702080295076047),(1255,564558995374124356240726499467),(1256,8080381054647694049400),(1257,113259362320415),(1259,67706967192906584519057504),(1260,1288061931101593625),(1265,8966104026350548803723),(1266,76171182131329593450250374),(1268,932341339932147846),(1271,1139531116342124698),(1272,58034269170230913495998497),(1277,1135036313881665675),(1280,8966158070098450620623),(1281,14497276099),(1282,68917073739274662092333259),(1283,8966171583096624423118),(1286,601708682971479263127449272524),(1290,16309051578),(1299,864770298594459679),(1300,864777999538053184),(1301,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac02a821100dd 0x15bc37982ad0b52 0x1c5c029821d007e 0x242429d83ba80ab) (w 0x1a7428b806f8692 0x1d4c0298055048a 0x14e01f856f0de6 0x1e8c02ac2cf10ad)) (q (w 0x26a407285b10ebe 0x26ac01f856f0de6 0x16bc2d880e08113 0x222071c56f013b) (w 0x38e01f80e30b52 0x39e2a180230ad9 0xfdc23a809508bd 0x15cc032875301c6))) (q (q (w 0x23c22f40e3855a 0x16bc22740ed87ee 0x1aec2e240ef940e 0x16bc1df83d70fc2) (w 0xd8405a80ef10c2 0x25dc01184dd085a 0x374076861d069e 0x1d4c1fb845f07da)) (q (w 0x19425c856f0de6 0x38404440ed8ae6 0x3b42d885af0b52 0x22601f856f01c6) (w 0x2802071c8390001 0x407183cb0f96 0x153c479829481c7 0x18f42a985cb0cf6)))) (q (q (q (w 0xb3c25088e30c8e 0x16a43af87e11356 0x14c21685b10b5e 0x22407183f708ca) (w 0x1d4c2b787770f66 0x26b2029c57300ca 0x1f843af80df023a 0x120c44785b111a6)) (q (w 0x1bcc02987c7068a 0x1c343ba87b1007e 0x1ecc04480e308ca 0x1943a9856f0eee) (w 0x37c40440538ae6 0x21424187e111a6 0x1bcc02983bf06ca 0x2240718465007e))) (q (q (w 0x1d4c2b787770f66 0xfc04e857300ca 0xd62029c58b0ade 0x161c249408580ce) (w 0x22646e83f30692 0x27617982f50021 0x21a071c1ed06a5 0x4c406d40878606)) (q (w 0x21e14c808681db 0x3be1de804d086d 0x4760ea81c909b9 0x1644309857b0a59) (w 0x1af42b786a6825b 0x58e2008848828b 0x4b6184826b0259 0x14520b9c6ff00c9))))) (q (q (q (q (w 0x1a9c2bc86af12da 0x1acc1808169136e 0x17c16b416982e2 0x1920b8c3cd0922) (w 0xc8c41e4175887e 0x56c3d24177864e 0x1920adc6f30d3a 0xd8444741798aa2)) (q (w 0x105c475417b8002 0x60e05787528303 0x104415b859b11d5 0x61613180950a9a) (w 0x234a0d7c2231155 0x5a435441c7829e 0xf74025898482d3 0xf64191838d008e))) (q (q (w 0x81410186d68393 0x1a2c0aa868683ab 0x5ac0ac86a28417 0x5443ff416b8416) (w 0x84641880648417 0x192116c5b30fc1 0x97c032424d87ee 0x986130806484bf)) (q (w 0x192132c56100c9 0x152c032426b8a9a 0xa662a78064852b 0x158a156c4b900c9) (w 0x1f4403242af8a82 0xb2e2a084be856b 0x100216bc54900c9 0x157403242ff8a82)))) (q (q (q (w 0xc2e2a280648607 0x19218bc3f300c9 0x1504201431f87ea 0xd4e1fd80648653) (w 0x192134c54104d1 0x21ec032426384c6 0xd5e2a084bc86ab 0x1921acc8cf00c9)) (q (w 0x23440324365918a 0xe262a0877086ef 0x1921cac7e300c9 0x1dcc03243b38822) (w 0xf163e38064876b 0x1921ebc88300c9 0x69403243db9256 0xfae4918064834b))) (q (q (w 0x1921f7c3fd00c9 0xa0403243f388ea 0xc3618680648503 0x125a133c54104cd) (w 0xc7403243f58a82 0xade15b8064863b 0x192142c28500c9 0x25dc03243f79252)) (q (w 0xff64c8806487f7 0x192200c98300c9 0x157c032436986d2 0x26604c80648807) (w 0x1921b0c36100c9 0x257c03244058b72 0x10464f180648817 0x33a04ac09500c9)))))) (q (q (q (q (q (w 0x403240cf8a82 0x68e0d180648003 0x19220bc6e700c9 0x1f740324419940e) (w 0x2860508064886b 0x19221dca0d00c9 0x1504106443d942a 0x10fe2668064841b)) (q (w 0x19222ac51b00c9 0x155c032445188a2 0x3ae075806488af 0x19214fc29f00c9) (w 0x59403242218442 0x226044806482cb 0x19214dc29b00c9 0x57c03244638aca))) (q (q (w 0x3a62a080e882bf 0x1920b1c54102c5 0x614032417b82f6 0x504028801680cb) (w 0x90c17380e2830b 0x40c10b819f0342 0x90e0bb81ed01fe 0x7f44c083570535)) (q (w 0x5dc19f84c912e2 0x5de0f682430236 0x23a40bb896701c5 0x5de05c81ed0486) (w 0x7f615b809b0589 0x16b405c83fd0626 0xa8a121c147019e 0xa6e12180b90ae6)))) (q (q (q (w 0xade2d683fd0355 0x132c0bc82bf042d 0xa6c15b81a1064a 0x2e412180ff0206) (w 0x154c23881c4856f 0x67c173826b1032 0x16c430582b70136 0x187c4f487010536)) (q (w 0x40c0a686630342 0x5dc12180dd01fe 0x14415140ff8172 0xe3a081c0b90282) (w 0x2dc37c414d849a 0x30a0bbc0b9007e 0x3c05c824d0cea 0x716081817707ea))) (q (q (w 0x1b0c4b8845113f5 0x46c1fa843104ae 0x1bc1c5424383d6 0x21c4264833504a6) (w 0x3fc206884304ae 0x45c05c8243038a 0x4a402782ed12da 0x7ac0818147058a)) (q (w 0xb1c07f81ff02ee 0x40c0bb81eb058a 0x1e4401586b4809f 0x30c3d9881f0d1a) (w 0xbbc45b88d310e2 0x714164804f087e 0x2e41fa82c50236 0x40c0f5800f01fe))))) (q (q (q (q (w 0x231a015c1770166 0x16cc38e404f8172 0x3fe19789c48187 0x1ca2081c15704b5) (w 0x25b4056412984da 0x1f402b80ac82ef 0x7fe058808a838b 0x5c39481510db1)) (q (w 0x96a121c6c50b66 0x1b14121871d029e 0x112c07684b2829f 0x1c4c1dd802881db) (w 0x1c7419c824106be 0x71406d8133082a 0x17c07680830262 0x1c840a4814f00fa))) (q (q (w 0x218401441318e5a 0xb74389818d1046 0x4cc38e824b0482 0x1cb406d87ef015a) (w 0x90e0a781490e42 0x25040e281330e39 0x3b40988243014e 0x1f4041805f00ae)) (q (w 0x53c0a487210e5a 0x1c7405881328107 0x4bc05183190df2 0x2c60a780570292) (w 0x2c406d87ef12c1 0xea40a487210e5a 0x176c1ee407580ea 0x1cb41d480750896)))) (q (q (q (w 0x1d60a781490e42 0x2c61ee84af0bb5 0x2b2076c2f31281 0x3b438e813303ea) (w 0x1cb406d87cb00f2 0x1e60a781490e42 0x1c7409981ff1191 0x2c403c80a71282)) (q (w 0x1cb4041807500f6 0x1d60a781490e42 0x1d4a03cc3dd0965 0x60c37c4083816a) (w 0x20e0a780570106 0x1ea058c0290e25 0x4fc141817d03a2 0x53c0a484870556))) (q (q (w 0x4c610182fc81db 0xc0407681770265 0x1d40658083029e 0xa9c4a0807a81db) (w 0x192c05641778292 0x3b403e83dd0266 0x1c8439681770e3a 0x20c03a814f0292)) (q (w 0x1be444280b080eb 0x52404083d5011e 0x3ec1154083802e 0x9f414c80970df2) (w 0x5f406784470512 0x20c03b82030966 0x3040a48035005e 0x53c3908075006e))))))) (q (q (q (q (q (q (w 0x36403c40838e5a 0x1e601b80c10152 0x30402f80730385 0x20c09b4073806e) (w 0x30403c8073027e 0x53c0a487210e5a 0x51a039c075006e 0xb7438e81330116)) (q (w 0xd4017814f0292 0x2b203cc07300ea 0x53c04580c90b86 0x20e03c8075005e) (w 0x4d438983990051 0xc6403b80710482 0x1c7401780d10192 0x52403980830266))) (q (q (w 0x1c603a814f00f2 0x1c434785b30251 0x1cc00b82ba80e7 0x554061407180e2) (w 0x1c435380170db2 0x1d612a829880e7 0x1a9c03981030e51 0x88c00c407180e2)) (q (w 0x88c47c40198e3a 0x1c4a039c0710e3a 0x33c000407980ce 0x76c11240838ea6) (w 0x1b6403887a28117 0x50a056c71b002e 0x1d4c126845f01ba 0x11ec00b86d900e2)))) (q (q (q (w 0x2b60568727019e 0x1ccc114808b010d 0x23e447e82a10b5e 0x178c3ec88150c1a) (w 0x1c4395871d015a 0x16cc38d8737019e 0xab407140879052 0x1cc4285812c8117)) (q (w 0x13040d182c90116 0x1cdc39c80710e42 0x8cc06780870b56 0x16bc39985b30e3a) (w 0x1cbc03c817f0e46 0x1cdc00b86d90ad6 0x1be41a783da80f3 0xab446f806508ae))) (q (q (w 0x1cb4284850b0e62 0x7e401440ad8e66 0x1e603c868f002e 0x6542ac84070345) (w 0x16bc04380cf0e42 0x4b40db81de8163 0x1ce403882c9072e 0x1cdc39985b30e3a)) (q (w 0x30e04385ab0b5e 0xd3c3dd821d09f1 0x30c0d188b50372 0x1ccc39080b1096a) (w 0x1cc439c8753015a 0x21c2d585af0116 0x1cbc03c8713019e 0x26ca03cc7370ad6))))) (q (q (q (q (w 0x27c43b4405380a6 0x32043c009001e 0x1bf2056c2a70552 0x2c605b896d0172) (w 0x1cb421d856b0e5d 0x366110858a8187 0x1cb423e84810186 0x5d2061c7370e42)) (q (w 0x1fa048c3f30122 0xf0c399868f0492 0xd6203fc72d0782 0x38e0d2824d0b56) (w 0xd84076c4db0b15 0xf1407181a5089e 0x42c18e80b50046 0x40e126809108be))) (q (q (w 0x10b407188a50e51 0x41c18e86d907f6 0x119404880710216 0x8c01280ec8253) (w 0x10040af40ed86d2 0x5d413180ed0df2 0x37409440ed8122 0x1fc41a40ed81da)) (q (w 0xce439187290746 0x10b40d280e30fd6 0xfec1a3834b0042 0xdbc085833b063a) (w 0x3b421a845f0206 0x1c40ba82810122 0x86126872d0e42 0x1c7203fc49d089d)))) (q (q (q (w 0x173439985b1035e 0x1954306882900e2 0x1c40a185e30fb2 0x1cc405a807f0e52) (w 0x12d4197833306fa 0x37421a836f0042 0x240436283fb08be 0x1fe12688650db2)) (q (w 0x2234071c91d10a1 0x3b622f80dd055a 0xe0c440802d0e45 0x8403880ed096e) (w 0x219436c842d086a 0x1fc4458729049a 0xb61fd87210e5a 0x1fe01181730b15))) (q (q (w 0x3fc0764103804a 0x1e43948103096e 0x2d405c86d9021a 0x141fd842d005a) (w 0xb6126802100e2 0x12c016808f0df1 0xb6126843508be 0x238c159855300e9)) (q (w 0x1ce4038871b05aa 0x3b640486d880eb 0x115406e8075020e 0x120c332866b0d8a) (w 0x172c1e08465049a 0x9c4394836b0c8e 0x1c8c390872d005a 0x47a03ac071085a)))))) (q (q (q (q (q (w 0x3fe08581a10046 0x53400180170175 0x126c061813d01fe 0x9c420a8021022e) (w 0xcbc22483610e42 0x30e396802d00ea 0xdbc2e680d90e61 0x121407e873906aa)) (q (w 0x8425a80c30d8a 0x1ca41b5863b0d0a 0x10b4391872104e2 0x1cb4016832f00e2) (w 0xab439840c380ea 0x12d439c85cd0b16 0x276412d40d98e66 0x8406c84850d8a))) (q (q (w 0x18ec34286470bd6 0x1c84138872906d6 0x1a9c038842d0e46 0x1cb401680750892) (w 0x1d639980c30e36 0x1b6405c81050df1 0x115406e808f1012 0x1ccc1e0807506de)) (q (w 0x9c4394846500e2 0x1c8c390872d005a 0x5c0a186d880eb 0x128432385eb01ba) (w 0x1c8439682710e52 0xb4232842d00e2 0x16c403987388187 0x1c445986c5090a)))) (q (q (q (w 0x30c45387ef04b6 0x17ac30b824d0e36 0x9c439484a10c8e 0x10b403887210e5a) (w 0x1ce03a802d08ca 0x50c02085b10031 0x1cac1cf87ef0d4e 0x17ac30b871f0dee)) (q (w 0x1ca425086470bb2 0x1c4390872d04e2 0x1b640168465085a 0x1c4a00cc075002e) (w 0x8c347802904e6 0xf5c32281a100d2 0x1cc00b86d90032 0x84126872300ea))) (q (q (w 0x1c8439680c68033 0x3b200cc019005a 0x1be41cc8105077e 0x1ca443b82f101ba) (w 0xfac46e888f096e 0x934396872100e2 0xfec01684650042 0xab42c540298032)) (q (w 0x209c36c40418042 0x238c34185eb1166 0x1ca423280710b26 0x120c36282d5111e) (w 0x12dc1a286650e72 0x1cb400c83c50042 0x96a039c721005a 0x154c14c82550aaa))))) (q (q (q (q (w 0x1b14126871b00e6 0x1ce444787290906 0x8425b83450cca 0xb43968019078a) (w 0x1c4a016c0410e42 0x1be4200806d0436 0xb400b813d0db2 0x8402084b709aa)) (q (w 0x1c8c00c83c507f6 0x1e2404f40198052 0xa613787a48043 0x1cb2016c20d0631) (w 0x9e418d40418382 0xf2423d881c80e7 0x30e4f8870480eb 0x31e3d180e50401))) (q (q (w 0xb2c1b8831f0671 0xc9443488610922 0x4da06cc04109be 0x62c076c0470096) (w 0x3fe020859681fb 0x15d2081c1870395 0x2f4012802301b2 0x5cc2ba40d98126)) (q (w 0xef419983910046 0xffc05e80250006 0x9606c80930652 0x9aa06cc3250929) (w 0x68420489e50616 0xef41dd83870796 0x10a40498325016a 0x104012831709ea)))) (q (q (q (w 0x2ec214807e820f 0x1fe0128093020e 0x1fa083c189026d 0x15cc038407f819e) (w 0x47e3e68024822f 0x24b4094c543134d 0x934165811f070a 0x10da08fc07f004a)) (q (w 0x31c38d412d8852 0x3bc10b41338e4e 0x1be165856d00de 0x1bc0df80ef04ad) (w 0x3be2b9813280df 0xfd4099c56d037d 0x228c376413d8046 0x40c099813d01de))) (q (q (w 0xef41b7804d0096 0x2ec1dd806f109e 0x1ed41f482d10046 0x104c03f82cb0126) (w 0x10942148389081e 0x1bb2037c11f004a 0x4a2076c14901da 0x1fc01282cb00de)) (q (w 0xcb4042871680df 0x36602080d8810b 0xd9c48482d7058d 0x13441de8089009a) (w 0x21444f83250776 0xc5c3da842501b2 0x216012842900de 0x31a044c11f1351)))))))) (q (q (q (q (q (q (q (w 0xfa404489b31216 0x9421487b5010a 0x11c4a48338810b 0x1041e980ff06f6) (w 0x3662b7815a8113 0x2140a480710112 0x24c19280030176 0x9403783170852)) (q (w 0x47c03f812c80df 0x2792037c02500de 0xc5a03fc5ab0b5e 0xeec0898085819e) (w 0x1bc0128429064a 0x5c01f80258082 0x190c3f94025804a 0x52442e406f90fa))) (q (q (w 0x1be1e3806e8113 0x24e01288dd134d 0x95c0f784b7082e 0x9400188dd065a) (w 0x109c221878a81df 0x3be07780ff8082 0x4d2089c0250681 0x47e0c4810702ca)) (q (w 0x24e00180930179 0xa541ac841b0275 0x23c416284b7008a 0xa62094c2e501f2) (w 0x32405385670e2a 0x4b609d8135083a 0x4ce02c80451099 0x273c1f380d1120d)))) (q (q (q (w 0x21340d6829105be 0x16b40c488910092 0x764006413d8082 0x212c18783110192) (w 0x4f4096811f05e6 0x4a420b84b70266 0x6fc0c485ad09e2 0x44c00180ef11ba)) (q (w 0x3be02085b3004a 0x1c9c38d86050e71 0x47e36c80710e52 0x2ec2d8809301dd) (w 0x105a077c003017a 0x134025833d0126 0x23740778387096e 0x3fc00180bd004a))) (q (q (w 0x24e00180bb017a 0x245c077c8eb0531 0x4a6000811105ee 0xe9412588e10221) (w 0x16c35f807d00f6 0x4b602080f901f6 0xec417b82f50a41 0xb2c48c41338222)) (q (w 0x4f602483ab0702 0x174c38b81b71125 0xbdc17a850312e2 0x4f4088813305e6) (w 0x12c02d81290b16 0xf8c07c804901f6 0x110c2238189025a 0x4a6020800f0fde))))) (q (q (q (q (w 0x62441f8083020d 0x10400787ef00b6 0x33406a80d30252 0x2ec05e889d084a) (w 0x17ea02dc0930006 0x7340e980930ba6 0x20e00180bb006a 0xa2a066c041138d)) (q (w 0xf141348485055e 0x4a617f8000820f 0x28aa083c267020d 0x115408385ad0b66) (w 0xec198836300c6 0x15c0c48139026a 0x4d402c8045001a 0x2f40688083019a))) (q (q (w 0x24c00180bb0312 0x2b2022c04100b6 0x62402280db0b46 0x10402d80030176) (w 0x8d435f85dc808b 0x141a02cc1890632 0xc6402c800d0322 0x29c06580930312)) (q (w 0x10400180bb008a 0x8640db858a80b3 0x33404985dd0476 0x334097887300b2) (w 0x62402280c900b2 0x1772022c0030176 0xd40e681d30426 0x33409180ad01b6)))) (q (q (q (w 0x104024818905ea 0x644283831880b3 0x442031c1890552 0x2514053803b1456) (w 0x2b400685b30b5a 0x6240018217046a 0x16403185dd0082 0x3ec07c80490126)) (q (w 0xc05d805b008a 0xa2c20d82ae8077 0x34088800104d2 0x1f412383150192) (w 0x18c02181890102 0x11407d80f900b2 0x2f405d809300b6 0x20e02085ad0006))) (q (q (w 0x1afc03b89450019 0x2b602081890632 0x20c05680d109cd 0x16403180430312) (w 0x2ec049805b008a 0xee2d8803b0006 0x1fba021c0410671 0x10433240458082)) (q (w 0x16e020888a80b3 0x1e2a031c0410fa5 0x1041bb40838082 0x4602080108127) (w 0x1a006c0410019 0x1043e540078082 0x3360208482815b 0x189a068c04107b5)))))) (q (q (q (q (q (w 0x1041ee40db8082 0x48e02082e2820f 0x1802087c041021d 0x1044e6412d8082) (w 0x4ce0208a04825f 0x10ea050c0410141 0x1044b741358082 0x30602080c08273)) (q (w 0x126204fc041013d 0x1044b9413d8082 0x53e02084c2828f 0x2720adc0410771) (w 0x1040bd409d8082 0x3a602080e882bf 0x9c20b2c0410391 0x10401041758082))) (q (q (w 0x9601288dc8043 0x10645a853d10a1 0x53a0bbc2ad0a01 0x53e1568025034a) (w 0x134c1ad814712a5 0xab404581ed0806 0x5ee15680910117 0x15f20bec56f0ee9)) (q (w 0x5f438f417f88d6 0x94220808282fb 0xffc04940838692 0x246406882d10662) (w 0xc0b982ad0b5e 0xc320c1c5ab000a 0x13cc499832f03ee 0x73c2d785ab13f6)))) (q (q (q (w 0xab42728173072a 0x16ac04941838306 0xd141c6800b07fe 0xe8420580430686) (w 0x61e0c18321055a 0x25e410b81ad1249 0xe8410885af0a4e 0x16ac15681870662)) (q (w 0xd0c1bc8042830f 0xd4c0d541898642 0x18841a883f7069e 0x6244a3832f0126) (w 0x16ac0c18321055a 0x6260c383b5009a 0x7cc096802104ed 0xd9403f826103ca))) (q (q (w 0xecc4a385af069a 0x1340c483310666 0x60c19082ad076a 0x16bc1864021830e) (w 0x13fc2d58333009b 0xd4203fc1870042 0x16ac0c180930852 0xcbc026409380fe)) (q (w 0x61c01084ff0b56 0x1340ad8092809b 0x61c01084ff00fe 0x1b72010c1830642) (w 0x5ac354869102a6 0x1b843a786aa809b 0x21e009808680ff 0x24e23588c305b1))))) (q (q (q (q (w 0x8e011834f02e5 0x24620a9c29d10fd 0x12c2de415b8692 0x5ae0f8840b055a) (w 0x12820b9c17d0c45 0x175c31d80c50232 0xa943c685e50fb2 0xea062c15d052e)) (q (w 0x4a410a403b8016 0x4a60d981d48233 0x162c1c2887f0ea5 0x60e126845e82fb) (w 0x18e195832100c5 0x61e39d815d0db5 0x57637a815d0ec1 0x4fe02e82fb027d))) (q (q (w 0x1c820c4c43d0339 0x6260c4819d0ae6 0x137c0f081cf028d 0x62e19084e511b2) (w 0x62c2b9825f02f1 0x6240ce83250342 0x111c05d41798df2 0x15ac3bb41899406)) (q (w 0x5e60ce81790bfa 0x2f64a284470179 0x65a03ac07510e9 0x1c20c5c81d090a) (w 0x55e0ab819580a2 0x55e0ab86e300e1 0x1c5a0cbc56f00e1 0x2dc027419d8982)))) (q (q (q (w 0x55e0ab87e0809f 0x55a0d2c1490bd1 0x1afc4eb41578b66 0x4c0c441ad8632) (w 0x16b42b883fc835f 0x249c0dd84db0eda 0xbcc18c824f0482 0x241908327036a)) (q (w 0x108413d80d50d7e 0x11ac07280f081ab 0x10f43bc82590ece 0xb2417b873d024e) (w 0x35412581910036 0x6e37087690eee 0x2bc05a803b034d 0x1c40ab85b30036))) (q (q (w 0x32c08840d58292 0x4fc00841278632 0xc6415381270146 0xbd4388401185ee) (w 0x23409340a385e6 0xa9c388808d80ba 0x35400880a30632 0x1e42008c14902ae)) (q (w 0x26fc18c82a7011a 0x1e7417a808c824f 0x49c23581ad054e 0x5240ab85b30022) (w 0x242008c46501aa 0x55c1538971022e 0x49e1d681a8811b 0x6c07b80fb011a))))))) (q (q (q (q (q (q (w 0x4406a80710b66 0x2360ab81490632 0xc6404680cb0319 0x236232814902ae) (w 0xbd44b885730121 0x4404680cb85e6 0x1c2008c0d500e2 0xc62046c0d50196)) (q (w 0x55c0a4808d07a2 0x23401d8126811b 0x1c40ab85b30036 0x2360ab80af0292) (w 0x2d401d81a907a1 0x16cc00d8319015e 0x32e0a4807102ae 0x39412c80f112b5))) (q (q (w 0x28c2fc897107ee 0x10cc04e89bf122e 0xb2417b82f305ea 0x1c4008808d0196) (w 0xb4142401181aa 0xb64b8812d01b6 0x17418281e7024d 0x16b417282a7005a)) (q (w 0x16cc00d80111132 0x3540a4807102ae 0x2bc01d81aa8023 0x25c41fb402d816a) (w 0xb408b85ad01b6 0x1c40ab85b30036 0x4412380d50292 0x2bc02c810c8023)))) (q (q (q (w 0x6e12683c5068a 0x44116815111a5 0x3fc0124011832a 0x4406c8070805b) (w 0x67c1fb40118b66 0x2cc008403b8342 0x2d413a401182ae 0x17605c801100b3)) (q (w 0x11ec046c0b50295 0x17605c801100ba 0x13400488ef00b5 0x12cc223814b013b) (w 0x2e4008814900ba 0x17c143818e80bb 0x16400e805c8147 0x57a00ec0b90022))) (q (q (w 0xcc1b6885502c6 0x12cc24380c1068e 0x440a48275009a 0x7405c8009000a) (w 0x2e4008808d016a 0xce0c38740800b 0x1bb42ea802f11dd 0x440a48447008a)) (q (w 0xbe00280b90012 0x52413a809d0009 0x2e4008802f0296 0xe4c1d383b080bb) (w 0x1c05189430fee 0x7c040812904a2 0x16bc42a805d0062 0x111402d813900be))))) (q (q (q (q (w 0x52c02685ab0882 0x74002802f04ea 0x2400180110292 0x21446540058172) (w 0x4402681070882 0x2d400280b90012 0x1600880b900b2 0x1e1fc80f708b9)) (q (w 0x1400388bd0185 0x382003c0110dda 0x3ec22a801d8ad2 0x1bb400280c302fa) (w 0x9d405780070022 0x2bc13a40078022 0x5743d3401f8022 0x3ec08b8182805f))) (q (q (w 0x7c01780c3090a 0x7e00886ed000a 0x40c09d80a70261 0x1164215402f80ae) (w 0x1f403d835d005e 0x11fc0228043006e 0x9d40a4805706fe 0xc8c00885d50dda)) (q (w 0x2bc061402f8b1a 0x4413a8005005e 0x3ec07b80c2805f 0x1bb4003801f005e) (w 0x4f2003c0050022 0xf641ef807513ca 0x51422385ab0966 0x133c0ac8155002a)))) (q (q (q (w 0x1400881490dfa 0x6f42ee401588f6 0xd7409882fd09ae 0x29c1f0813b06ce) (w 0x3f41ce8047020e 0x16ac1f6846107e2 0x1400884470966 0x16bc07d81830596)) (q (w 0x11ec4508149001e 0x7e003801502fa 0x4dc055841307d9 0x228400f804d00ae) (w 0x52423d801501f6 0xe6a00ac0070022 0x5600a801f8022 0xbe00880af0295))) (q (q (w 0xfe4017847b11f5 0xeba003c007002a 0x3cc080861902c2 0x140088895020a) (w 0x45c1264015816e 0x5bc1d74015802a 0x1400887050dfa 0x2240038015016e)) (q (w 0x74c01e4007800e 0x1c5a00ac07d0102 0xfc038402f843e 0x21242b983168063) (w 0x41c018800b00e2 0xf61ec800f00b6 0x26cc0ee82251371 0x1c401887b50a3a)))))) (q (q (q (q (q (w 0x1dc14180bc808f 0x2c0f1888505fa 0x121c05481030b56 0x20b202cc00f020e) (w 0x16438b89ab008e 0x40c0f480490a0a 0x121c05481650222 0x1c00280110292)) (q (w 0x41c00583df0062 0x3c01e85ab07b2 0xf601880110736 0x82200fc031003d) (w 0xa64052808f04ca 0xc5c23184090342 0x40d781070b56 0x1c00280110292))) (q (q (w 0x45c018803d003e 0xf40ac89ae807b 0xa3c51480310f6a 0x1c40088031007a) (w 0xbec17c800c807b 0x166008828c808f 0x123201ec031007a 0xc5c215405d8022)) (q (w 0x1de139871680eb 0xf3402280250b15 0xc42ea808704ea 0x1c203dc011007a) (w 0x56434c80858aee 0x440268447004a 0x1ec01e83d50062 0x134223802512f6)))) (q (q (q (w 0xf4018801107aa 0x111c012870300f6 0xf403d83d5009a 0x30201ec0310022) (w 0x12cc13d807b8226 0x1342ea8039088e 0xe600881490842 0x304043c1c71059)) (q (w 0x5242598113079e 0x1234018803d0022 0xf41db80110062 0x224223848c8113) (w 0x12ca044c0310022 0x52c0b8805b00f6 0xe4044827500fe 0xf401880110292))) (q (q (w 0x1ee170875e8073 0x111402d805f0029 0x269c00084b3002b 0x52401e8007000a) (w 0x9d403f804d0296 0x16e00880310072 0x17202fc0ab026d 0x32403e405d8062)) (q (w 0x17422384b28113 0xe402d89a70002 0xe601e80070292 0xf3a00ec01d0001) (w 0x12cc00080e9010e 0xc400380110292 0x108413d8025007a 0x9400e405b8072))))) (q (q (q (q (w 0x4402d8039000e 0x107c03a401d8062 0x1d6122871680bb 0xec428483a70c06) (w 0xdcc144805d0086 0x80c3ae8047001a 0x2042058035006e 0x37402482c900fa)) (q (w 0x52409b80ed0222 0xcc210827b007a 0x944c480070a26 0x2bc06180570072) (w 0x16c2ea86ed000a 0x45c00e80110062 0xf40a48088800f 0x1405780c300ae))) (q (q (w 0x16c37680070baa 0x1f2003c0310022 0x1754061805701a6 0x2bc00384470dda) (w 0xc400280110292 0x5402d4007807a 0x9d403f814b009a 0x524018803d000e)) (q (w 0x6aa003c0050022 0x16400280af0312 0x256c2b483f6801b 0x2bc0d481a1033e) (w 0x14210827b0b56 0x360068059088e 0x3413d80af034d 0x16422380050842)))) (q (q (q (w 0x440cb807a801b 0x4e402f400d801a 0x5602b800f0882 0x12cc09b8413020d) (w 0x121c0898118803b 0x212400e80c108f6 0x3e400ac057002a 0x52405f814b009a)) (q (w 0x2c0078059000e 0x41a00ec011001a 0x3c08184b30152 0x12ac4a480c08063) (w 0x52407c80570062 0x111c006800f000e 0x5141cd803180b2 0xa3a019c011003a))) (q (q (w 0x4401986dd144e 0x94042875a8067 0x740a284470066 0x1a7200ec0590022) (w 0x1c42b787b502b2 0xc400a401d803a 0x1c0a480f9003a 0x164006800b001e)) (q (w 0x694006c0110736 0x2cc0064015800e 0x4405b86fd00e6 0x540068007000a) (w 0x13c0b780b0800b 0x7c059816902da 0x16008800d000a 0x2592003c1ab0075))))))))) (q (q (q (q (q (q (q (w 0xe0018851069a 0x1c5a006c2390e2d 0x78438b4011867e 0x763618716802b) (w 0x1c5a00fc4f70e2d 0x5fc3f040318116 0x20b439b89ab059e 0xce02985a91366)) (q (w 0xcc002c0050ea5 0x1292019c5af1352 0xcc4dd40359226 0x4541b781fa806f) (w 0xfa41a980c70c3a 0x5041568023082e 0x13bc38787fc8047 0x18ac46980230f7e))) (q (q (w 0x179c236842d106e 0x1e8c40485c50bc6 0x26cc07287530fc2 0xf044e9806d0e2e) (w 0x5ca011c8210fc2 0x10e42c48673045e 0x1f6423384690b0a 0x3943d188090b8a)) (q (w 0x8c2b7872b0dee 0x1f8441089b30782 0x8e01b80cf1352 0xe639b805500d5) (w 0x1ce201dc0e50f46 0x1e436285ab03ae 0x26cc1b9803b0ade 0x843ea89a91042)))) (q (q (q (w 0x8606780370046 0x2ea011c15b0049 0xc01681530016 0x2c35b88448017) (w 0x9435b81410017 0x246415680830ea6 0xcc3a986b7004a 0x144168021019e)) (q (w 0x8404887528043 0x6c2019c0cf055a 0x1cda01bc045077e 0x10b42e2403b80a6) (w 0xa944d586bd0036 0x1b4406f82cd0ffe 0x1cdc3a587770282 0x232a00dc7530782))) (q (q (w 0xfb430e832f0326 0x93420c83ef111a 0x18f41678950807b 0x119424283e50f8a) (w 0x1d2c3a9801b007a 0x1f043c287bf0f4a 0x38406780210076 0x1af200dc0330282)) (q (w 0x37c06285c5006e 0xce012842d0eee 0x112432386170899 0x1ddc23280cd0942) (w 0xefc4304037885a 0x1cdc01987528077 0x374071861c8067 0x5f424289ef07de))))) (q (q (q (q (w 0xf61268025085a 0x60c06e80550285 0xf43e282cf006e 0x1b4439b8753004a) (w 0x1d2c3d2801b0066 0x84067814101c2 0x1d4c2b780188037 0xde0c583fc8067)) (q (w 0x23c2e2803b0341 0xee012842d01ba 0x8406780330035 0x5d409a401b905a) (w 0x50a01ec47708f2 0xf40c180dd0072 0x6c3a989b30066 0x50401080cf006e))) (q (q (w 0x4cc21a401b905a 0xe600c87528043 0x86012803d0041 0x6a01ec5590e2d) (w 0x13142c8401b800a 0x6c2c54045898e 0x20242d680288037 0x26ec4e087e10782)) (q (w 0x16cc029856f1042 0x47c2d889388053 0x16cc0a085ad0e52 0x27440a640298052) (w 0x82c20888b511a6 0xf044e987d50482 0x1d4c4dd89ab02f6 0x1f842d885ad0066)))) (q (q (q (w 0x4944d985b30052 0xe2019c8210ae6 0xa60148033019e 0xce012842d0069) (w 0x18ec01980830fc1 0x6439387a30fb2 0x1c6c06780290ea6 0x60c20a812e8033)) (q (w 0x1f84012817d0076 0x1d4c04880218042 0x33c0148141006e 0x50424e800a8067) (w 0x8c1568349004a 0x1d4c00c8053045a 0x2e01480cf0066 0x2a00cc32700c5))) (q (q (w 0x1ba005c58b000a 0x2c0284023844e 0x1f5a005c00b04b6 0xa6217842d004a) (w 0x1c5a019c1a10335 0x6e438b403583da 0xe60f58716806f 0x1c5a01dc1b70e2d)) (q (w 0x21bc38b4047847a 0x13643887168093 0x1c5a027c4bb0e2d 0x8c438b40538962) (w 0x15e45c871680ab 0x1c5a02cc1230e2d 0x83c04c405b926a 0x17e0d1871680bb)))))) (q (q (q (q (q (w 0x1c5a031c0a10e2d 0x27c38b406b82ce 0x1c64a5871680df 0x1c5a039c23f0e2d) (w 0x1e6c38b407b8846 0x1fe256871680fb 0x1c5a040c20f01cd 0x26c38b4085893e)) (q (w 0x2260fe8716810f 0x1c5a015c02b0e2d 0x83c0a740418082 0x2364bf87168117) (w 0x17ea048c47105a5 0x26601b806b124e 0x14204dc00b0035 0x96a005c00b0036))) (q (q (w 0x1ed2005c00b0136 0x974005401b82a2 0x26e12f800a80a3 0x2a04ec2eb0015) (w 0xd4005409f85d2 0x28615a800a806b 0x2a051c10b0015 0x3e400540a58212)) (q (w 0x2a6172800a814f 0x2a055c0f50015 0xb0c00540af8582 0x2ce163800a8163) (w 0x2a00ac0150015 0xae400540398072 0x2de15e800a816b 0x2a05cc8b10015)))) (q (q (q (w 0x74005404f809e 0x2ee1ba800a803b 0x2a02cc0590015 0x13b4005405d80ba) (w 0x2fe4cd800a817b 0x2a060c9a50015 0x18c005405f80be 0x1c6038800a80c7)) (q (w 0x2a061c0d70015 0x1fc00540118022 0x316244800a80ff 0x2a063c0eb0015) (w 0x19400540c9853e 0x32e08d800a80cb 0x2a043c0870015 0xac00540898112))) (q (q (w 0xc6018800a8057 0x2a066c16b0015 0x134037400b9002 0x76065801d009b) (w 0x2bc050802708b5 0x1ce43338722804f 0x1c9c03c87310d8a 0x4b401d803c80f3)) (q (w 0x16e02d85fa807b 0x2c403880c70622 0xd4c3a940cb80ca 0x32c2da859b0532) (w 0x110407740cb8162 0x16ac3a9802506a6 0x2c40ce80870196 0x32e00a858b019e))))) (q (q (q (q (w 0xb2c2c5801f010d 0xc4402d83f681a7 0x2c403885ad018e 0x26a4236865680b7) (w 0x1f843ea8821029a 0x9ac1f484b50ea6 0x2c2cd88d30532 0x2c401c80710b6a)) (q (w 0x5406580cf00b6 0x1c34336400b83b6 0x15bc149846f0ab6 0x1e402288790b22) (w 0x18d433c83070612 0x196c32c86850c2e 0x142c4d4837309f6 0x26ac3ea8821029a))) (q (q (w 0x16ac3a9882d1376 0x1c401c87b50016 0x33c02d80b10592 0x140ed80150196) (w 0xd4069400b8166 0x114028803c808b 0xd416580150b16 0x47402b403d8016)) (q (w 0x2840318753069e 0x162c01c80b5007a 0x162005c01d0016 0x4b201ec08d0622) (w 0x60414c404580e6 0x16a43a98353004a 0x10404380890142 0xe4005858b019e)))) (q (q (q (w 0xe40a6875280a3 0x15e067803500a2 0x14dc03083b10085 0x1ac03b84eb0a66) (w 0xd4c18b8087006e 0x162c04f82890532 0x40228039002a 0x2c400a800b0b16)) (q (w 0xd401c8393019e 0x5602880570ea6 0x162c05a807300c5 0x7400580cf002a) (w 0x5604780868017 0x762c5800b033a 0x2c00e80410029 0x2641fd401d8b16))) (q (q (w 0x29404387530083 0x116067858b0016 0x1a1433081df0a61 0x20844d483c112c6) (w 0x138441687e10faa 0xdc00f806b096a 0x2c0ed89bb002a 0x16ac2d6801d006a)) (q (w 0x563a980450b16 0x162c0528041010d 0x214c10e804e806f 0x13844d587d50a16) (w 0x76c00f806b096a 0x6644d4401f806a 0x1064d587d51042 0x25446984b50f6a))))))) (q (q (q (q (q (w 0xdc00f808700be 0xd400580b71376 0x54067801d0b16 0x14e402740158ea6) (w 0x1d4c00ec08500d6 0x5400580a5010e 0x7402f401f8b16 0x33c00a800b016e)) (q (w 0x2c01c89690b16 0x1f8200ac753003e 0xe6c46985b30036 0x2ac05380328037) (w 0x54090401d8b16 0xd606080be803f 0x4401e80db015d 0x462c5808d0192))) (q (q (w 0x27426a87ed0b69 0x26c05c80af04d6 0xde05e845b009a 0x162c05280a30065) (w 0xf6025893e8073 0x9c04b859b0531 0xe401e80a10066 0x33c018801500fa)) (q (w 0x22da019c00b0b16 0xcdc01e80270406 0xe401985b5003e 0x2c03e801d006e) (w 0x33c01880150022 0x1044dd40278b16 0x2bc135809d096a 0x8dc087809b0172)))) (q (q (q (w 0x1ed400e88d3008e 0xe40138015003e 0x162c06780310016 0xd14224842a8067) (w 0x151c181804312d6 0xf8c00083b10b4e 0x81c10285ab0ea6 0x51c02480bb015e)) (q (w 0x7c19b845b0076 0x7401380330022 0x33c005858b0072 0xb6c0484001802a) (w 0x1f5441089a9105a 0x234c00089bb1356 0x2c06e801d0072 0x162c01880150022))) (q (q (w 0x5403e80cf004e 0x23c00340018b16 0x42d4807d00aa 0x2c00a80cf0b16) (w 0x203c22989a8803b 0x31415883090c1a 0xfa404b805300fe 0x1ed405782990592)) (q (w 0x34037809b0172 0x37400f821d00ea 0x16a42d7807b0022 0x54067858b0002) (w 0x162a006c01d0016 0xd400d401d80fa 0x42d7801d001a 0x2c00a80cf0022))))) (q (q (q (q (w 0x401587528003 0x1ed4410806d0003 0x2c00b803f0017 0x1f843fc8614801b) (w 0x44dd882d0ff6 0x88c012842d0692 0x202008c083001a 0x406787530042)) (q (w 0x46008800c802b 0x24f42b7893b0d39 0x1d4c00080670022 0x142c587b5001a) (w 0x1fa4068400d830a 0x1014050834d072a 0xab40bb80cd00ca 0x16c42d680010116))) (q (q (w 0x2a40614011819e 0xc02e88d3000e 0x1a742a98519015a 0x142c01180931072) (w 0x15bc4dd80251352 0x1f843a989ab002a 0xa42d885ad0002 0x16cc00887d509a2)) (q (w 0x1ed400680cf0016 0x15ec1df88cc8007 0x26a423580931072 0x1ca42858753002a) (w 0x1b6439b87390e66 0xa400887d50006 0x13442d685b10b66 0xe2c5800b001a)))) (q (q (w 0x140018017007e 0x1b401688208007 0x162c00080030ea6 0x24000c1850f6a) (w 0x1600780008007 0xc0bc80130001 0x640004005800a 0x1c2ff876c800f)) (q (w 0xbc13f40078002 0x1d8c37080690256 0xc0008005000e 0x225c0004003830a) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h75 h91 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1109 82),Z2115,Z3591⟩,⟨(R Z403 u71 71),(R u82 Z1323 82),Z2363,Z3878⟩,⟨Z657,Z1606,(R (R Z2747 u119 119) u125 125),Z3994⟩,⟨Z811,Z1888,(R u59 Z3079 59),Z4109⟩⟩,⟨⟨(R u65 Z118 65),Z1187,Z2170,Z3639⟩,⟨(R Z484 u2 2),Z1412,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z701,(R u98 (R u65 Z1689 65) 98),Z2801,(R Z4037 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R u128 Z3219 128),Z4136⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1216,Z2250,Z3761⟩,⟨(R Z586 u11 11),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3940⟩,⟨Z724,Z1777,Z2912,Z4056⟩,⟨(R u18 Z981 18),Z2019,Z3327,(R Z4163 u124 124)⟩⟩,⟨⟨(R Z294 u66 66),Z1271,(R (R Z2326 u111 111) u125 125),Z3826⟩,⟨Z622,Z1527,Z2647,Z3968⟩,⟨Z789,(R u98 Z1828 98),Z3001,Z4078⟩,⟨Z1051,Z2060,Z3460,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1119 82),(R u34 Z2132 34),Z3602⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),Z2370,Z3896⟩,⟨Z663,(R (R Z1630 u31 31) u64 64),Z2753,Z4008⟩,⟨Z815,Z1898,Z3091,Z4115⟩⟩,⟨⟨Z146,Z1197,(R u75 Z2211 75),Z3680⟩,⟨Z498,Z1437,(R u128 Z2473 128),Z3925⟩,⟨Z711,(R u34 (R Z1729 u2 2) 34),Z2859,(R Z4041 u91 91)⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),(R u128 (R u127 Z3292 127) 128),Z4142⟩⟩,⟨⟨(R u65 Z237 65),Z1224,Z2258,Z3765⟩,⟨(R u75 Z593 75),Z1500,(R u98 (R u82 Z2577 82) 98),Z3946⟩,⟨Z777,Z1789,Z2958,Z4061⟩,⟨(R u82 Z997 82),Z2039,Z3337,(R u82 Z997 82)⟩⟩,⟨⟨(R u7 Z309 7),(R Z1287 u91 91),Z2331,Z3831⟩,⟨Z638,Z1532,Z2671,Z3972⟩,⟨Z793,(R u98 Z1839 98),(R u63 (R u59 Z3019 59) 63),Z4086⟩,⟨Z1058,Z2064,Z3465,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3616⟩,⟨(R u75 (R u65 Z446 65) 75),(R u59 Z1356 59),Z2376,Z3903⟩,⟨Z667,(R u128 Z1647 128),Z2762,Z4016⟩,⟨Z820,Z1903,(R (R Z3199 u61 61) u64 64),Z4126⟩⟩,⟨⟨Z173,Z1201,Z2230,Z3735⟩,⟨(R u75 Z543 75),(R (R Z1469 u31 31) u61 61),(R u128 Z2481 128),Z3930⟩,⟨Z715,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),(R Z4045 u91 91)⟩,⟨(R u82 Z909 82),Z1955,(R u128 (R u127 Z3299 127) 128),(R Z4149 u124 124)⟩⟩,⟨⟨Z261,Z1230,(R (R Z2297 u47 47) u61 61),Z3800⟩,⟨(R u75 Z599 75),Z1507,Z2594,(R Z3959 u124 124)⟩,⟨Z781,Z1794,(R (R Z2964 u123 123) u125 125),Z4067⟩,⟨(R u82 Z1007 82),Z2043,Z3395,(R u82 Z1007 82)⟩⟩,⟨⟨Z391,(R u18 Z1302 18),Z2339,Z3860⟩,⟨Z647,Z1536,(R Z2694 u124 124),Z3978⟩,⟨Z797,Z1854,(R u63 (R u59 Z3029 59) 63),Z4094⟩,⟨Z1069,Z2091,Z3495,Z1069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2158 98),Z3620⟩,⟨(R u65 Z452 65),Z1401,Z2380,Z3912⟩,⟨Z690,(R Z1653 u95 95),Z2781,Z4033⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),(R u128 Z3215 128),(R Z4131 u124 124)⟩⟩,⟨⟨Z187,Z1212,Z2240,Z3756⟩,⟨(R u75 Z556 75),Z1478,Z2525,Z3935⟩,⟨Z720,(R u98 (R Z1745 u66 66) 98),(R u128 Z2903 128),(R Z4049 u91 91)⟩,⟨Z962,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3318,Z4154⟩⟩,⟨⟨Z281,Z1248,Z2307,Z3808⟩,⟨Z606,Z1515,(R (R Z2642 u119 119) u123 123),(R Z3964 u91 91)⟩,⟨Z785,(R u34 Z1813 34),Z2978,Z4072⟩,⟨Z1021,Z2052,Z3439,Z1021⟩⟩,⟨⟨Z399,Z1311,Z2357,Z3873⟩,⟨Z652,Z1545,(R (R Z2722 u55 55) u61 61),(R Z3984 u91 91)⟩,⟨Z807,Z1881,(R u63 (R u59 Z3037 59) 63),Z4102⟩,⟨(R u18 Z1087 18),Z2103,Z3538,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),Z2116,Z3594⟩,⟨(R Z404 u71 71),(R u82 Z1325 82),Z2364,Z3879⟩,⟨Z658,Z1617,(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨Z812,Z1892,(R u59 Z3080 59),Z4110⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1190,Z2198,Z3641⟩,⟨Z486,Z1413,(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨Z703,(R u98 (R u65 Z1692 65) 98),Z2802,(R Z4038 u91 91)⟩,⟨(R u18 Z894 18),(R u98 Z1938 98),Z3222,Z4137⟩⟩,⟨⟨(R u65 Z225 65),Z1217,Z2253,Z3762⟩,⟨(R Z587 u11 11),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3942⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z1778,Z2922,Z4058⟩,⟨(R u18 Z982 18),Z2020,Z3328,(R Z4165 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),Z1280,(R (R Z2328 u111 111) u125 125),Z3828⟩,⟨Z628,Z1528,Z2652,Z3969⟩,⟨Z790,(R u98 Z1829 98),(R Z3012 u124 124),Z4080⟩,⟨Z1052,Z2061,Z3462,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u34 Z2137 34),Z3613⟩,⟨(R u1 Z426 1),Z1337,Z2371,Z3897⟩,⟨Z664,(R (R Z1631 u31 31) u64 64),Z2755,Z4010⟩,⟨Z816,Z1899,(R Z3097 u64 64),Z4118⟩⟩,⟨⟨Z158,Z1198,(R (R Z2217 u111 111) u123 123),Z3684⟩,⟨(R Z509 u66 66),(R (R Z1442 u91 91) u124 124),(R u128 Z2475 128),Z3927⟩,⟨Z712,(R u98 Z1730 98),(R (R Z2880 u55 55) u64 64),(R Z4042 u91 91)⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),(R u128 (R u127 Z3293 127) 128),Z4144⟩⟩,⟨⟨(R u65 Z238 65),Z1225,Z2262,Z3767⟩,⟨(R u75 Z594 75),Z1501,(R u98 (R u82 Z2583 82) 98),Z3948⟩,⟨Z778,Z1790,(R (R Z2959 u123 123) u125 125),(R Z4063 u124 124)⟩,⟨(R u82 Z998 82),Z2040,Z3339,(R u82 Z998 82)⟩⟩,⟨⟨(R u7 Z310 7),(R u18 Z1290 18),Z2332,Z3848⟩,⟨Z639,Z1533,Z2679,Z3974⟩,⟨Z794,(R u98 Z1841 98),(R u63 (R u59 Z3023 59) 63),Z4090⟩,⟨Z1063,Z2065,Z3467,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1176 u71 71) u95 95),(R u98 Z2152 98),Z3617⟩,⟨(R u75 (R u65 Z447 65) 75),Z1395,Z2377,Z3905⟩,⟨Z668,(R u128 Z1648 128),Z2767,(R Z4017 u91 91)⟩,⟨Z828,Z1904,(R (R Z3200 u61 61) u64 64),Z4127⟩⟩,⟨⟨Z174,Z1202,Z2233,Z3738⟩,⟨(R u75 Z545 75),(R (R Z1470 u31 31) u61 61),(R Z2483 u111 111),Z3931⟩,⟨Z716,(R u98 Z1739 98),(R u128 Z2896 128),(R Z4046 u91 91)⟩,⟨(R u82 Z910 82),Z1958,(R u128 (R u127 Z3300 127) 128),(R Z4150 u124 124)⟩⟩,⟨⟨(R Z270 u2 2),Z1234,(R (R Z2299 u47 47) u61 61),Z3801⟩,⟨(R u75 Z600 75),Z1509,Z2623,Z3960⟩,⟨Z782,Z1795,Z2965,Z4068⟩,⟨(R u82 Z1008 82),Z2044,Z3399,(R u82 Z1008 82)⟩⟩,⟨⟨Z392,(R u18 Z1303 18),Z2345,Z3861⟩,⟨Z648,Z1538,(R Z2699 u124 124),(R Z3979 u124 124)⟩,⟨Z804,Z1866,(R u63 (R u59 Z3031 59) 63),Z4096⟩,⟨Z1070,Z2093,Z3496,Z1070⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2160 98),Z3632⟩,⟨Z460,Z1404,Z2381,Z3914⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),Z2788,(R Z4034 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),(R u128 Z3216 128),Z4132⟩⟩,⟨⟨(R Z190 u66 66),Z1213,Z2241,Z3758⟩,⟨(R (R u75 Z559 75) u91 91),Z1479,Z2537,Z3936⟩,⟨Z721,Z1746,Z2904,Z4050⟩,⟨(R Z964 u91 91),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3319,(R Z4156 u124 124)⟩⟩,⟨⟨Z282,Z1259,(R (R Z2323 u111 111) u125 125),Z3809⟩,⟨Z617,Z1516,(R Z2644 u123 123),Z3965⟩,⟨Z786,Z1824,Z2989,Z4073⟩,⟨Z1023,Z2054,Z3445,Z1023⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1316 82),Z2359,Z3874⟩,⟨Z653,Z1546,(R (R Z2724 u55 55) u61 61),Z3986⟩,⟨Z808,Z1882,(R u59 Z3073 59),Z4104⟩,⟨(R u18 Z1088 18),Z2106,Z3553,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1114 82),(R u34 Z2128 34),Z3595⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),Z2365,Z3881⟩,⟨Z659,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z4000⟩,⟨Z813,Z1893,(R u59 Z3081 59),(R Z4112 u124 124)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1191,(R u75 Z2200 75),Z3644⟩,⟨Z492,Z1414,(R (R Z2460 u47 47) u64 64),Z3921⟩,⟨Z706,(R u98 (R u65 Z1694 65) 98),Z2804,(R Z4039 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3223,(R Z4139 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z1218,Z2254,Z3763⟩,⟨(R Z588 u11 11),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3944 u91 91)⟩,⟨(R u75 Z751 75),Z1780,Z2946,Z4059⟩,⟨(R u18 Z983 18),Z2021,Z3333,(R Z4167 u124 124)⟩⟩,⟨⟨(R u7 Z307 7),(R Z1282 u91 91),Z2329,Z3829⟩,⟨Z634,Z1529,Z2664,Z3970⟩,⟨Z791,(R u98 Z1836 98),(R Z3015 u124 124),Z4082⟩,⟨Z1053,Z2062,Z3463,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1121 82),(R u98 Z2145 98),Z3614⟩,⟨(R u65 Z437 65),(R u59 Z1345 59),Z2374,Z3899⟩,⟨Z665,(R Z1632 u64 64),Z2757,(R Z4013 u124 124)⟩,⟨Z817,Z1900,Z3177,(R Z4122 u124 124)⟩⟩,⟨⟨Z159,Z1199,Z2223,Z3688⟩,⟨(R u75 Z539 75),Z1447,(R u128 Z2477 128),Z3928⟩,⟨Z713,(R u98 Z1732 98),(R (R Z2881 u55 55) u64 64),(R Z4043 u91 91)⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),(R u128 (R u127 Z3294 127) 128),Z4146⟩⟩,⟨⟨(R u65 Z239 65),Z1227,Z2267,Z3774⟩,⟨(R u75 Z595 75),Z1503,(R u98 (R u82 Z2586 82) 98),Z3951⟩,⟨Z779,Z1791,(R (R Z2960 u123 123) u125 125),Z4064⟩,⟨(R u82 Z999 82),Z2041,Z3341,(R u82 Z999 82)⟩⟩,⟨⟨(R u7 Z320 7),(R u18 Z1296 18),Z2333,Z3849⟩,⟨Z645,Z1534,Z2680,Z3975⟩,⟨Z795,Z1850,(R u63 (R u59 Z3024 59) 63),Z4092⟩,⟨Z1064,Z2070,Z3488,Z1064⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3618⟩,⟨(R u65 Z449 65),Z1399,Z2378,Z3906⟩,⟨Z670,(R u128 Z1650 128),Z2768,Z4028⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64),Z4128⟩⟩,⟨⟨Z184,Z1210,Z2236,Z3739⟩,⟨(R u75 Z547 75),(R (R Z1471 u31 31) u61 61),Z2488,Z3933⟩,⟨Z718,(R u98 Z1740 98),(R u128 Z2900 128),(R Z4047 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u47 47) u55 55),(R u128 (R Z3316 u124 124) 128),Z4152⟩⟩,⟨⟨(R Z272 u2 2),Z1235,(R (R Z2300 u47 47) u61 61),Z3803⟩,⟨(R u75 Z601 75),Z1510,Z2636,Z3961⟩,⟨Z783,Z1799,Z2966,Z4069⟩,⟨(R u82 Z1009 82),Z2046,Z3412,(R u82 Z1009 82)⟩⟩,⟨⟨Z395,(R u18 Z1305 18),Z2349,Z3866⟩,⟨Z650,Z1540,Z2700,Z3980⟩,⟨Z805,Z1867,(R u63 (R u59 Z3035 59) 63),(R Z4099 u124 124)⟩,⟨Z1072,Z2096,Z3525,Z1072⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1182,(R u98 Z2161 98),Z3633⟩,⟨Z471,Z1406,Z2435,(R Z3916 u124 124)⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),Z2789,(R Z4035 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R u128 Z3217 128),Z4134⟩⟩,⟨⟨(R Z191 u66 66),Z1214,Z2242,Z3759⟩,⟨(R (R u75 Z564 75) u91 91),Z1481,Z2538,(R Z3938 u124 124)⟩,⟨Z722,Z1756,(R u128 Z2905 128),Z4052⟩,⟨(R Z967 u91 91),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3321,Z4157⟩⟩,⟨⟨Z287,Z1267,(R Z2324 u111 111),Z3816⟩,⟨Z618,Z1519,(R (R Z2645 u119 119) u123 123),Z3966⟩,⟨Z787,(R u98 Z1826 98),Z2997,Z4074⟩,⟨Z1038,Z2055,Z3452,Z1038⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1319 82),Z2361,Z3875⟩,⟨Z654,Z1548,(R (R Z2726 u55 55) u61 61),Z3988⟩,⟨Z809,Z1886,(R u59 Z3074 59),Z4105⟩,⟨(R u82 Z1103 82),Z2109,Z3564,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1115 82),(R u34 Z2131 34),Z3596⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2368,Z3895⟩,⟨Z660,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z4006⟩,⟨Z814,Z1894,Z3085,Z4113⟩⟩,⟨⟨(R u65 Z130 65),Z1192,(R u75 Z2205 75),Z3654⟩,⟨Z497,Z1432,(R Z2461 u64 64),(R Z3923 u91 91)⟩,⟨Z707,(R u98 (R u65 Z1695 65) 98),Z2805,(R Z4040 u91 91)⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),(R Z3228 u125 125),Z4140⟩⟩,⟨⟨(R u65 Z227 65),Z1222,Z2256,Z3764⟩,⟨(R Z590 u11 11),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3945⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1781,Z2948,Z4060⟩,⟨(R u18 Z986 18),Z2031,Z3335,(R u18 Z986 18)⟩⟩,⟨⟨(R u7 Z308 7),(R Z1285 u91 91),Z2330,Z3830⟩,⟨Z637,Z1530,Z2665,Z3971⟩,⟨Z792,(R u98 Z1837 98),(R Z3017 u124 124),Z4084⟩,⟨Z1057,Z2063,Z3464,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1129,(R u98 Z2148 98),Z3615⟩,⟨(R u75 (R u65 Z443 65) 75),(R u59 Z1350 59),Z2375,(R Z3901 u91 91)⟩,⟨Z666,(R u128 Z1645 128),Z2761,(R Z4014 u124 124)⟩,⟨Z818,Z1901,(R (R Z3198 u61 61) u64 64),Z4124⟩⟩,⟨⟨Z172,Z1200,Z2229,Z3733⟩,⟨(R u75 Z542 75),Z1455,(R u128 Z2478 128),Z3929⟩,⟨Z714,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),(R Z4044 u91 91)⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R u128 (R u127 Z3298 127) 128),Z4148⟩⟩,⟨⟨(R Z244 u71 71),Z1228,(R Z2275 u124 124),Z3794⟩,⟨(R u75 Z598 75),Z1504,(R u98 (R u82 Z2587 82) 98),Z3952⟩,⟨Z780,Z1792,(R (R Z2961 u123 123) u125 125),Z4066⟩,⟨(R u82 Z1000 82),Z2042,Z3375,(R u82 Z1000 82)⟩⟩,⟨⟨Z379,(R u18 Z1297 18),Z2335,Z3854⟩,⟨Z646,Z1535,Z2683,Z3976⟩,⟨Z796,Z1852,(R u63 (R u59 Z3025 59) 63),Z4093⟩,⟨Z1065,Z2077,Z3493,Z1065⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3619⟩,⟨(R u65 Z450 65),Z1400,Z2379,Z3909⟩,⟨Z671,(R u128 Z1652 128),Z2776,(R Z4032 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R u128 Z3214 128),Z4129⟩⟩,⟨⟨Z185,Z1211,Z2239,Z3741⟩,⟨(R u75 Z551 75),(R Z1472 u61 61),Z2512,Z3934⟩,⟨Z719,(R u98 Z1742 98),(R u128 Z2902 128),(R (R Z4048 u91 91) u124 124)⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z3317,Z4153⟩⟩,⟨⟨Z275,Z1241,(R (R Z2302 u47 47) u61 61),Z3806⟩,⟨Z604,Z1513,(R (R Z2641 u119 119) u123 123),Z3962⟩,⟨Z784,(R u34 Z1810 34),Z2977,Z4070⟩,⟨(R u82 Z1012 82),Z2047,Z3434,(R u82 Z1012 82)⟩⟩,⟨⟨Z398,(R u18 Z1308 18),Z2356,Z3868⟩,⟨Z651,Z1542,(R (R Z2721 u55 55) u61 61),(R Z3983 u91 91)⟩,⟨Z806,Z1880,(R u63 (R u59 Z3036 59) 63),(R Z4100 u124 124)⟩,⟨(R u18 Z1081 18),Z2102,Z3536,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1184,Z2166,Z3635⟩,⟨Z472,Z1411,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z697,(R u34 (R u1 Z1669 1) 34),Z2800,(R Z4036 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),(R u128 Z3218 128),Z4135⟩⟩,⟨⟨Z194,Z1215,Z2243,Z3760⟩,⟨Z565,Z1490,Z2539,Z3939⟩,⟨Z723,Z1770,(R Z2908 u119 119),Z4053⟩,⟨(R Z969 u91 91),Z2011,Z3325,(R Z4160 u124 124)⟩⟩,⟨⟨Z288,Z1268,(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z621,Z1525,(R (R Z2646 u119 119) u123 123),Z3967⟩,⟨Z788,(R u98 Z1827 98),Z2998,(R Z4077 u124 124)⟩,⟨Z1044,Z2057,Z3458,Z1044⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1322 82),Z2362,Z3877⟩,⟨Z656,Z1552,Z2736,Z3992⟩,⟨Z810,Z1887,(R u59 Z3075 59),Z4108⟩,⟨(R u82 Z1107 82),Z2112,Z3589,(R u82 Z1107 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
