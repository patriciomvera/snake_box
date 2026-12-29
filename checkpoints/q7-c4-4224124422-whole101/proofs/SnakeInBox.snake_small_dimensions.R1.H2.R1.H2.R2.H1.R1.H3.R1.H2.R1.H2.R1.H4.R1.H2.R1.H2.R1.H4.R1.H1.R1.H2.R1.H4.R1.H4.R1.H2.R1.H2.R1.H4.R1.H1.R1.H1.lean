import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15033172014) (lf 548871) (lf 548871)) (lf 15906218155) (lf 16443416725) (lf 139104597409980)) (node (node (lf 114910844559501) (lf 126458467762266) (lf 114910844559501) (lf 114910844559501)) (lf 66524816023577) (lf 121510733389981) (lf 3440961)) (node (lf 1269787) (lf 1035945575462789254) (lf 132506789404873) (lf 3408241)) (node (lf 1368227) (lf 1712209) (lf 7852679251) (lf 10469359644))) (node (node (node (lf 13355786375) (lf 15704342586) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 118211594469526) (lf 3293449)) (node (node (lf 5570453523) (lf 16912449637) (lf 5570453523) (lf 5570453523)) (lf 35738222026797) (lf 53332555800657) (lf 3195211)) (node (lf 85772310036618) (lf 50033081294923) (lf 1630362445917274154) (lf 3187075)) (node (lf 1368103) (lf 132506252353743) (lf 68727329415221) (lf 376862))) (node (node (node (lf 106507) (lf 16912449600) (lf 106507) (lf 106507)) (lf 1482805) (lf 1558296054712647706) (lf 3522847)) (node (lf 954862087519248530) (lf 1441187618913452080) (lf 1859683) (lf 3178841)) (node (lf 2080595991) (lf 129207314768011) (lf 68726792233005) (lf 9664225296)) (node (lf 11879653543) (lf 47834460741651) (lf 991347) (lf 1335342))) (node (node (node (lf 95118293082253) (lf 128656685744206) (lf 95118293082253) (lf 95118293082253)) (lf 1515699) (lf 68725718605909) (lf 3522863)) (node (lf 963853893275631750) (lf 47834058006599) (lf 128108608413863) (lf 3309923)) (node (lf 53328528777233) (lf 14832771277) (lf 1135039063399170220) (lf 10200924184)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 136905641238713) (lf 15704342563)))) (node (node (node (node (lf 1204359) (lf 16107044910) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 5973401671) (lf 3162371)) (node (node (lf 936836693155217544) (lf 136354072559706) (lf 936836693155217544) (lf 936836693155217544)) (lf 12416524441) (lf 139103322218701) (lf 3547567)) (node (lf 32437539397651) (lf 5973352521) (lf 128108608430249) (lf 3539313)) (node (lf 434211) (lf 62128917192783) (lf 7718330419) (lf 113260167282716))) (node (node (node (lf 891803995751907463) (lf 16912449594) (lf 891803995751907463) (lf 891803995751907463)) (lf 132503030800529) (lf 53332287348761) (lf 3211543)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 68723570860077) (lf 1585320401323098192) (lf 3408207)) (node (lf 51131384569883) (lf 99739700883462732043010058) (lf 129758144512202) (lf 3416479)) (node (lf 11342766215) (lf 123709085556881) (lf 139104933028083) (lf 13825064990))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 4094107701) (lf 121510733439131) (lf 3260709)) (node (lf 17044108140551) (lf 581699) (lf 128658297348258) (lf 3473755)) (node (lf 18144022470673) (lf 1053962173263995018) (lf 139104396091627) (lf 123154966773776)) (node (lf 11879653513) (lf 63228026183699) (lf 942167) (lf 1335360))) (node (node (node (lf 5301854225) (lf 138552290541646) (lf 5301854225) (lf 5301854225)) (lf 1515671) (lf 68725987057749) (lf 3326259)) (node (lf 48932092846101) (lf 118211393167559) (lf 1044962122311188646) (lf 3309929)) (node (lf 53330676293657) (lf 14832738445) (lf 1657386792527921200) (lf 113259898847256)) (node (lf 94569476931722) (lf 5973385299) (lf 136905574121656) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 524346) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 5839052823) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614182553) (lf 139103053652125) (lf 3260741)) (node (lf 50029859659795) (lf 14027399367) (lf 1080992019110232232) (lf 3342709)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 92918464454791) (lf 14630469696) (lf 92918464454791) (lf 92918464454791)) (lf 131953274978448) (lf 53332287332377) (lf 3391773)) (node (node (lf 14161436819) (lf 136355146301546) (lf 14161436819) (lf 14161436819)) (lf 68723839311917) (lf 12986944727638820388896) (lf 3162451)) (node (lf 121506840682645) (lf 129206509478091) (lf 1941613) (lf 3383707)) (node (lf 1035920284480454790) (lf 132505178546321) (lf 139104664576181) (lf 827422))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 120960977617050) (lf 3211559)) (node (lf 10256777027746147745798) (lf 630857) (lf 860261) (lf 3375457)) (node (lf 35736342749209) (lf 7315497035) (lf 139104127639725) (lf 131951059927056)) (node (lf 15637749897) (lf 118211795902611) (lf 8121131113) (lf 14362001443))) (node (node (node (lf 3154370567) (lf 126458199326806) (lf 3154370567) (lf 3154370567)) (lf 12013854871) (lf 68725987057693) (lf 3473723)) (node (lf 84122774184073) (lf 118210990497927) (lf 66528037642343) (lf 3457387)) (node (lf 123705863938193) (lf 5436465227) (lf 132506789224625) (lf 126454038577176)) (node (lf 3020251149) (lf 7852466261) (lf 1711436585663037532) (lf 16912449571)))) (node (node (node (node (lf 188423) (lf 14630469690) (lf 188423) (lf 188423)) (lf 62125695688745) (lf 118211594469526) (lf 3482023)) (node (node (lf 3422740499) (lf 15435874405) (lf 3422740499) (lf 3422740499)) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3293511)) (node (lf 50031738707987) (lf 14027399305) (lf 59930565173323) (lf 3309943)) (node (lf 1417385) (lf 114912858316945) (lf 134156727763122) (lf 136349911810076))) (node (node (node (lf 110511187435657) (lf 15704342592) (lf 110511187435657) (lf 110511187435657)) (lf 11289920812058490978322) (lf 103972048106303450790821912) (lf 3408159)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 139100905906333) (lf 15101296800) (lf 3359063)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 68726792478797) (lf 10939924496)) (node (lf 3825606697) (lf 8855378520966094717072) (lf 136905641074869) (lf 16241279006))) (node (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (lf 12416622741) (lf 53332555817045) (lf 3359023)) (node (lf 118207768879239) (lf 1745097) (lf 7047274595) (lf 3490145)) (node (lf 53330676293663) (lf 14027432139) (lf 132507057627309) (lf 85772107743256)) (node (lf 58827026571307) (lf 120410953375891) (lf 8121032761) (lf 15033720928))) (node (node (node (lf 9961593105863934033926) (lf 136353804124246) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 35737953542169) (lf 123709890977949) (lf 3309885)) (node (lf 828750302635278484) (lf 127007486173319) (lf 66528037642281) (lf 3309933)) (node (lf 319523) (lf 114363102478534) (lf 132506722107568) (lf 136349643374616)) (node (lf 7315234829) (lf 14832804051) (lf 139104664527069) (lf 548910))))) (node (node (node (node (node (lf 155659) (lf 827438) (lf 155659) (lf 155659)) (lf 12685025453) (lf 1098999269653364884) (lf 139104597278908)) (node (node (lf 114910844559497) (lf 128657491050586) (lf 114910844559497) (lf 114910844559497)) (lf 11511308765289616048152) (lf 139103053766813) (lf 3473729)) (node (lf 17044376608787) (lf 1646665) (lf 132506789404841) (lf 3457393)) (node (lf 1400995) (lf 53331750412365) (lf 7852679219) (lf 10469457948))) (node (node (node (lf 11208417415) (lf 16107044922) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 53332287348821) (lf 3162383)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 35738222026781) (lf 53332555800609) (lf 3244363)) (node (lf 119857237680274) (lf 58829979623499) (lf 1630361895557480490) (lf 3219847)) (node (lf 56628003282983) (lf 123709085573265) (lf 68727597867093) (lf 475166))) (node (node (node (lf 221195) (lf 13825065027) (lf 221195) (lf 221195)) (lf 3825639475) (lf 1558296054712582170) (lf 3178789)) (node (lf 954862087519273109) (lf 1441187618913452064) (lf 63229100089443) (lf 3277145)) (node (lf 1288047087694594070) (lf 1053962173398221003) (lf 110016382146554406048989228) (lf 113259361976336)) (node (lf 11342766217) (lf 50033483997203) (lf 991335) (lf 475171))) (node (node (node (lf 112710479126669) (lf 131955220676686) (lf 112710479126669) (lf 112710479126669)) (lf 12416606375) (lf 68725718605901) (lf 3162419)) (node (lf 1253401) (lf 56630151028807) (lf 127008828350631) (lf 3342691)) (node (lf 53330676293661) (lf 15906513101) (lf 1974385) (lf 10201022488)) (node (lf 90067113590792198824411146) (lf 1089990970819895442) (lf 16712106216) (lf 15704809578)))) (node (node (node (node (lf 1335431) (lf 16241279022) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 5973401623) (lf 3187075)) (node (node (lf 936845489248239752) (lf 138553095848026) (lf 936845489248239752) (lf 936845489248239752)) (lf 16711622825) (lf 123709890863261) (lf 3178821)) (node (lf 50029725442067) (lf 7047094345) (lf 136905372803273) (lf 3539315)) (node (lf 368681) (lf 53331750412305) (lf 7718199347) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 548928) (lf 1122313) (lf 1122313)) (lf 97318323159184) (lf 48934106505241) (lf 3424537)) (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (lf 68723570860061) (lf 1585320401323098144) (lf 3457359)) (node (lf 85837127663781805736280084) (lf 99740291179273090748661770) (lf 129758144512170) (lf 3473789)) (node (lf 15503532199) (lf 132505178579089) (lf 136905641320661) (lf 14362001438))) (node (node (node (lf 10403029131) (lf 15435874371) (lf 10403029131) (lf 10403029131)) (lf 7852204085) (lf 120410684874907) (lf 3309861)) (node (lf 47830836387863) (lf 614467) (lf 133056343859362) (lf 3490139)) (node (lf 35736342749213) (lf 1679437) (lf 132507057873101) (lf 9664503824)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 843863) (lf 1335363))) (node (node (node (lf 5301985297) (lf 119861129461846) (lf 5301985297) (lf 5301985297)) (lf 12416508055) (lf 53332555767837) (lf 3211577)) (node (lf 84628054144109948558278664) (lf 127007486189767) (lf 127558852591782) (lf 3342697)) (node (lf 53330676293649) (lf 15906480269) (lf 1657386792527724592) (lf 117657945423896)) (node (lf 1417261) (lf 6241820755) (lf 16712007864) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 548922) (lf 89070240874630) (lf 89070240874630)) (lf 1450033) (lf 12617969311018801217558) (lf 3293443)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 33539064422427) (lf 9298167940976811344076) (lf 3293509)) (node (lf 32437673615371) (lf 15638012103) (lf 1117020816129196200) (lf 3162487)) (node (lf 1384611) (lf 62128917192721) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 110510650499207) (lf 15033172032) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 66526963769417) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 138554169589866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723839311901) (lf 123709890896033) (lf 3277139)) (node (lf 121506572181645) (lf 113813212455051) (lf 68727060930667) (lf 83572547584016)) (node (lf 1384489) (lf 132506252353681) (lf 134706483601589) (lf 15435874334))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 120960977551514) (lf 3309863)) (node (lf 10268893331) (lf 696393) (lf 893029) (lf 3408225)) (node (lf 53328528793625) (lf 7315529805) (lf 130307900154029) (lf 133050571571216)) (node (lf 8560118009301034123400) (lf 133605361361107) (lf 8121131097) (lf 14362632278))) (node (node (node (lf 5301854215) (lf 128657222615126) (lf 5301854215) (lf 5301854215)) (lf 1368215) (lf 123709890978005) (lf 3506491)) (node (lf 101715631349911) (lf 127007083520135) (lf 62129454243913) (lf 3506539)) (node (lf 123705863905425) (lf 1504246261309063238) (lf 132506990739664) (lf 128653061865496)) (node (lf 7315234859) (lf 7852499029) (lf 1711436585663037500) (lf 16912769148)))) (node (node (node (node (lf 319495) (lf 15033172026) (lf 319495) (lf 319495)) (lf 35737416622097) (lf 14430126230) (lf 3514795)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3342663)) (node (lf 50031738707979) (lf 15638012041) (lf 59930564976683) (lf 3342711)) (node (lf 1482921) (lf 123709085573321) (lf 133605831098546) (lf 138548935098396))) (node (node (node (lf 900812294115631238) (lf 16107044928) (lf 900812294115631238) (lf 900812294115631238)) (lf 16308936883) (lf 1794139) (lf 3440927)) (node (node (lf 99516339658901) (lf 136355683172466) (lf 99516339658901) (lf 99516339658901)) (lf 103915929829532) (lf 123709823778976) (lf 3424599)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 68726792478765) (lf 9664053264)) (node (lf 3288670217) (lf 8855446076609772716176) (lf 139104664330421) (lf 16643981342))) (node (node (node (lf 95117487743115) (lf 123159127523406) (lf 95117487743115) (lf 95117487743115)) (lf 16443187381) (lf 53332555817037) (lf 3408175)) (node (lf 14429659287) (lf 1745101) (lf 7047274535) (lf 3514795)) (node (lf 18143888220177) (lf 14832738507) (lf 139104127393965) (lf 10200793112)) (node (lf 58827831877675) (lf 133605092909203) (lf 8120901689) (lf 1335397))) (node (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 66524816023605) (lf 139103053766869) (lf 3350935)) (node (lf 828746454143238280) (lf 127008023044231) (lf 62129453998121) (lf 3342701)) (node (lf 352291) (lf 13960339658) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 11879686315) (lf 16443416787) (lf 139104664527037) (lf 13825065006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874350) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686285) (lf 1761367) (lf 139104060407996)) (node (node (lf 114910844690577) (lf 131956025983066) (lf 114910844690577) (lf 114910844690577)) (lf 12416622745) (lf 139103322218709) (lf 3506497)) (node (lf 32437673631771) (lf 5973286983) (lf 136904835915977) (lf 3482023)) (node (lf 1466531) (lf 62127843434573) (lf 64329148424243) (lf 10469507100))) (node (node (node (lf 13355901063) (lf 16241279034) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 53332287348809) (lf 3211535)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 68723839311931) (lf 53332555735073) (lf 3342667)) (node (lf 119857237680266) (lf 58829979639883) (lf 130307900334283) (lf 3375485)) (node (lf 56628003266567) (lf 132505178595473) (lf 68727597867061) (lf 524318))) (node (node (node (lf 352267) (lf 14362001475) (lf 352267) (lf 352267)) (lf 3557187605) (lf 1558295504352788506) (lf 3195173)) (node (lf 1237015) (lf 1441187618913386528) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 1318945) (lf 981897982156300426) (lf 110016824868412175078228012) (lf 117657408552976)) (node (lf 15637749927) (lf 63228026216531) (lf 991319) (lf 1335354))) (node (node (node (lf 112711552868493) (lf 133054732320846) (lf 112711552868493) (lf 112711552868493)) (lf 12416606359) (lf 51133398229021) (lf 3195187)) (node (lf 31337759301653) (lf 98531217785703672605851654) (lf 127558852821190) (lf 3178857)) (node (lf 35736342700049) (lf 14027432077) (lf 62129722499121) (lf 10201071640)) (node (lf 90068884478223274941366282) (lf 1089990970954113170) (lf 136905574121656) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 16643981358) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 5839151175) (lf 3195139)) (node (node (lf 936845490254913676) (lf 126458870415456) (lf 936845490254913676) (lf 936845490254913676)) (lf 16711622809) (lf 139103322218653) (lf 3195205)) (node (lf 50031738724379) (lf 7047159881) (lf 136905372803241) (lf 3277173)) (node (lf 434217) (lf 62127843434513) (lf 13651113095330339110962) (lf 119857237147676))) (node (node (node (lf 9740205152083120300038) (lf 13825065024) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 131953275011240) (lf 66526426882073) (lf 3522841)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 35738221977629) (lf 1585320401323032608) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 99740291233316286277107722) (lf 129758144315562) (lf 3506557)) (node (lf 127004935774343) (lf 132506252353737) (lf 136905641320629) (lf 14630469662))) (node (node (node (lf 11476770955) (lf 15704342595) (lf 11476770955) (lf 11476770955)) (lf 4094074901) (lf 120960977617098) (lf 3326245)) (node (lf 47830836371475) (lf 680003) (lf 133056612294818) (lf 3539291)) (node (lf 53328528793629) (lf 5436448843) (lf 132507057873069) (lf 126453501706256)) (node (lf 12416524425) (lf 120410953392339) (lf 1684412238985478230) (lf 13825064995))) (node (node (node (lf 3154370571) (lf 123159664394326) (lf 3154370571) (lf 3154370571)) (lf 1466535) (lf 68725987057741) (lf 3359035)) (node (lf 84628054252200188107210772) (lf 113812943986823) (lf 127008761233574) (lf 3359083)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 1657386792259289136) (lf 119856968712216)) (node (lf 3288703019) (lf 7852433491) (lf 2072701) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 13825065018) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 118211661586583) (lf 3326211)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3342661)) (node (lf 50029859659787) (lf 13490512009) (lf 1117024664621220008) (lf 3211639)) (node (lf 1417379) (lf 123709085573325) (lf 134156727894226) (lf 131951865233436))) (node (node (node (lf 110511187370119) (lf 827456) (lf 110511187370119) (lf 110511187370119)) (lf 63225878454323) (lf 53332287234073) (lf 3522845)) (node (node (lf 15944596496403) (lf 133057014022256) (lf 15944596496403) (lf 15944596496403)) (lf 95509714816837451367415836) (lf 15101296848) (lf 3293523)) (node (lf 6936696433977169445004) (lf 129207314784459) (lf 62129722712141) (lf 85771570872336)) (node (lf 3825541159) (lf 8855446076609906966728) (lf 139104933028053) (lf 15704342558))) (node (node (node (lf 13624500363) (lf 16912449603) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 120410617757850) (lf 3326247)) (node (lf 118207768879251) (lf 11953940565911115726914) (lf 958565) (lf 3440993)) (node (lf 35736342749201) (lf 5436448781) (lf 139104396091597) (lf 136349106503696)) (node (lf 1400875) (lf 133604958691475) (lf 8121131065) (lf 14630469667))) (node (node (node (lf 5301985311) (lf 131955757547606) (lf 5301985311) (lf 5301985311)) (lf 101167016493206) (lf 123709890977997) (lf 3522875)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 62129454243881) (lf 3539307)) (node (lf 88521156264080) (lf 114912858300615) (lf 132506990739632) (lf 131951596797976)) (node (lf 4094042157) (lf 6241820693) (lf 1711436585662906428) (lf 475182)))) (node (node (node (node (lf 581639) (lf 827450) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 118211594469526) (lf 3547567)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 1548349) (lf 9298167940976408625308) (lf 3408201)) (node (lf 120407060603027) (lf 1044949476249747592) (lf 1630362445917470794) (lf 3424633)) (node (lf 1482925) (lf 132505178595529) (lf 2007157) (lf 286750))) (node (node (node (lf 900812294652502150) (lf 16241279040) (lf 900812294652502150) (lf 900812294652502150)) (lf 16308920467) (lf 51133398278171) (lf 3473695)) (node (node (lf 117108525703317) (lf 138554706460786) (lf 117108525703317) (lf 117108525703317)) (lf 138551150149804) (lf 15101198496) (lf 3473751)) (node (lf 8117414155484147122316) (lf 120410416439435) (lf 68727060930637) (lf 9664151568)) (node (lf 7046832169) (lf 1728595) (lf 1135041812513849524) (lf 16912449566))) (node (node (node (lf 112709673787531) (lf 13825253454) (lf 112709673787531) (lf 112709673787531)) (lf 16443220149) (lf 68725987057755) (lf 3457327)) (node (lf 14429642899) (lf 14228750536) (lf 6913024039) (lf 3539297)) (node (lf 35736342732825) (lf 15906480331) (lf 1080994218401956012) (lf 10200834072)) (node (lf 32438747488267) (lf 133605361344659) (lf 66527500640313) (lf 15435874339))) (node (node (node (lf 3288604689) (lf 123159932829786) (lf 3288604689) (lf 3288604689)) (lf 35737953443865) (lf 121510733455517) (lf 3375425)) (node (lf 828750302635278472) (lf 963883583378350214) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 417827) (lf 13960339654) (lf 1990771) (lf 10469228572)) (node (lf 12684992683) (lf 14295916693) (lf 139104127525053) (lf 14362001454))))) (node (node (node (node (node (lf 1138823) (lf 15704342574) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 5973401683) (lf 1139544861982818492)) (node (node (lf 792721505079361672) (lf 133055537627226) (lf 792721505079361672) (lf 792721505079361672)) (lf 16711622837) (lf 123709890928797) (lf 3522881)) (node (lf 50029859676187) (lf 7047028807) (lf 136904835915945) (lf 3506545)) (node (lf 1859747) (lf 53331750412361) (lf 7718330451) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 16643981370) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 66526963769431) (lf 3244303)) (node (node (lf 10403111059) (lf 133056342933606) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 53332287299617) (lf 3359055)) (node (lf 119857170497674) (lf 58829174300683) (lf 130307900137643) (lf 3391869)) (node (lf 10847144904496058220550) (lf 132506252353741) (lf 112434528969722038816768052) (lf 548894))) (node (node (node (lf 614411) (lf 14630469699) (lf 614411) (lf 614411)) (lf 7852171315) (lf 121510733439179) (lf 3227941)) (node (lf 17044108140563) (lf 1441187618644951072) (lf 133606435250403) (lf 3391835)) (node (lf 18144022470681) (lf 1053955576194228362) (lf 110016824881924623227781164) (lf 119856431841296)) (node (lf 12416589993) (lf 50033618214931) (lf 942183) (lf 524323))) (node (node (node (lf 3154370577) (lf 136353267253326) (lf 3154370577) (lf 3154370577)) (lf 1515687) (lf 68725718605853) (lf 3309875)) (node (lf 48932092846103) (lf 98531217821732469624815622) (lf 127558852821158) (lf 3211625)) (node (lf 53328528744465) (lf 15906611405) (lf 1657386792527921232) (lf 10201096216)) (node (lf 129204227498123) (lf 1744981) (lf 16712106168) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 16912449582) (lf 1335435) (lf 1335435)) (lf 3288719403) (lf 5839151127) (lf 3227907)) (node (node (lf 936845490254913672) (lf 128657893703776) (lf 936845490254913672) (lf 936845490254913672)) (lf 136901614280857) (lf 139103053717661) (lf 3227973)) (node (lf 32437673615379) (lf 99135754527527676485877768) (lf 132506789159081) (lf 3309941)) (node (lf 434221) (lf 62128917192781) (lf 134706483716307) (lf 123155772080156))) (node (node (node (lf 84122371432583) (lf 14362001472) (lf 84122371432583) (lf 84122371432583)) (lf 131953275011216) (lf 66526963769429) (lf 3375389)) (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 68723839311925) (lf 1585320401054597152) (lf 3539279)) (node (lf 103914386186389) (lf 120410416455883) (lf 129207784521898) (lf 3539325)) (node (lf 15503515783) (lf 123709085524113) (lf 139104664576213) (lf 15033171998))) (node (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (lf 7852236853) (lf 990912328639266970) (lf 3162407)) (node (lf 47830836371463) (lf 811075) (lf 827491) (lf 3318163)) (node (lf 18144022437905) (lf 6241755211) (lf 139104127639757) (lf 128652524994576)) (node (lf 15637881001) (lf 133605092925651) (lf 2039929) (lf 13825761358))) (node (node (node (lf 5301854219) (lf 14362124374) (lf 5301854219) (lf 5301854219)) (lf 1466519) (lf 53332555702301) (lf 3391803)) (node (lf 84628054252200188107210760) (lf 127008023060679) (lf 1908841) (lf 3391851)) (node (lf 123705863938201) (lf 1695823) (lf 132507057856721) (lf 123155503644696)) (node (lf 4094009387) (lf 5704933397) (lf 68726792364093) (lf 16644333688)))) (node (node (node (node (lf 73735) (lf 14362001466) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 14430126278) (lf 3350935)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3211591)) (node (lf 50031738740763) (lf 15638077641) (lf 1925227) (lf 3252619)) (node (lf 1482915) (lf 132505178595533) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 92919001391241) (lf 15435874368) (lf 92919001391241) (lf 92919001391241)) (lf 63225878437907) (lf 66526963769369) (lf 3359007)) (node (node (lf 46730922074131) (lf 136355548954736) (lf 46730922074131) (lf 46730922074131)) (lf 139100905971869) (lf 123709823778976) (lf 3342675)) (node (lf 8117288054694580748428) (lf 120410282221707) (lf 62129722712109) (lf 9663922192)) (node (lf 7046766631) (lf 8265082710607389065360) (lf 139104933028021) (lf 16107044894))) (node (node (node (lf 909820593553113227) (lf 117661569302606) (lf 909820593553113227) (lf 909820593553113227)) (lf 12685090997) (lf 1810525) (lf 3244331)) (node (lf 10268893319) (lf 1679561) (lf 1892455) (lf 3473761)) (node (lf 53328528793617) (lf 7315628109) (lf 139104396091565) (lf 138548129792016)) (node (lf 32438747504683) (lf 133605361377491) (lf 8121032793) (lf 14631067738))) (node (node (node (lf 9961593097067841011718) (lf 133055269191766) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 1515577) (lf 139103322218715) (lf 3277117)) (node (lf 720660063086346376) (lf 118211393151111) (lf 66528037642313) (lf 3244397)) (node (lf 123156108116120) (lf 114363102478534) (lf 132506990543024) (lf 133051108442136)) (node (lf 7315365933) (lf 7852433429) (lf 1711436585126035516) (lf 524334)))) (node (node (node (node (lf 11208302727) (lf 15435874362) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 14430027926) (lf 3383707)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 35738222026805) (lf 1843297) (lf 3162443)) (node (lf 120407060603019) (lf 1663051) (lf 1630362445917470762) (lf 3449251)) (node (lf 98967590600866) (lf 114912858284177) (lf 68727597867123) (lf 1335326))) (node (node (node (lf 1138699) (lf 16643981376) (lf 1138699) (lf 1138699)) (lf 1089970077883973778) (lf 1558296054712647754) (lf 3490079)) (node (node (lf 954862087250813074) (lf 138555109113976) (lf 954862087250813074) (lf 954862087250813074)) (lf 35738222010417) (lf 123709823778976) (lf 3539287)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 68727060930605) (lf 9664200720)) (node (lf 7046897705) (lf 50033618231379) (lf 1135043461982617780) (lf 376867))) (node (node (node (lf 95118293049483) (lf 126457662455886) (lf 95118293049483) (lf 95118293049483)) (lf 16443154581) (lf 53332555816989) (lf 3506479)) (node (lf 14429642887) (lf 1630279) (lf 128108608643271) (lf 3195235)) (node (lf 35736342732817) (lf 13758980237) (lf 1135037413930401964) (lf 10939990040)) (node (lf 58827831894059) (lf 981902380739747986) (lf 13872496542763149099064) (lf 15436374118))) (node (node (node (lf 97316510998665) (lf 14630559834) (lf 97316510998665) (lf 97316510998665)) (lf 66524816023593) (lf 139103053766861) (lf 3408193)) (node (lf 828750302635262088) (lf 1035941177416278150) (lf 136905372803303) (lf 3375473)) (node (lf 811043) (lf 13893189830) (lf 7852679267) (lf 10940022812)) (node (lf 11611234445) (lf 16443482325) (lf 139104597410012) (lf 14630469678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1512460c3d7082d 0x8943fb48c389a6 0x87439f48c5843e 0xdca462c8c50e76) (w 0x225443388c78712 0xc441bd48c9916e 0x172c43c48cb86fe 0x233e462856c919b)) (q (w 0x18da468c0670e99 0x235633e88d38e62 0x10dc3b848d78286 0x236e398867c91b3) (w 0x22dc44884370ee9 0x237e08b814291bb 0x22243dd882702b2 0x238e1cc837a91c3))) (q (q (w 0x2232343c61d0d0d 0x1c7246cc8a911b2 0x45c40d471d8e3e 0x239e26384e491cb) (w 0x1962474c31706f9 0x56425748eb8e62 0x220408b881e91db 0x23c646986d091df)) (q (w 0x1b44336c7310cd9 0x22941c9874c91e7 0x1edc1c9873691eb 0x1a4c367864a91ef) (w 0x12ba47cc2d50322 0x23443d948fb82d6 0x196646d865891a3 0x145247ec33b0899)))) (q (q (q (w 0xbdc1bf48ff838a 0x240e1ac837c9203 0xb72482c7310dfd 0xb72483c399073e) (w 0x187432049098666 0x1a3c38b86f68c83 0xdf22a2c2d50a8a 0x874163490b8702)) (q (w 0x243e1518794921b 0x21c2488c2df06f9 0x22a2489c5c30b8a 0x1ff2466c913119a) (w 0x245e40689158b8a 0x233a48cc33d06fd 0x5543a4491b89e2 0x17742b6491d82b2))) (q (q (w 0x1b4437f82c7095e 0xe8c1be45dd8cfa 0x221c2638880923f 0x198a490c5c10b86) (w 0x64411c86430e42 0x248e15282c08cc7 0x15a2492c25b0b7d 0x107a493c21909f2)) (q (w 0xe5c16e49298622 0x1802495c31105fe 0x19f2496c1fd0402 0xb0c14a892f8cda) (w 0x24ce0ac82a51263 0x166249ac5490ae5 0x1ca436949378b52 0xe8425e49398e4e))))) (q (q (q (q (w 0x24f63e980129277 0x1a1449fc6db0db1 0xb144a1c4ad1283 0x1aae38286aa928b) (w 0x1ab24a3c3ad0979 0x23c425646ad8db6 0x1c9c394867e9293 0x4a4a6c2c51297)) (q (w 0x1b124a7c11d023e 0x254e36889518e62 0x19ba4aac61b0ce5 0x255e31c866f8e52) (w 0x4a4aac9550d95 0x254439247d78fae 0x1fce3f9801292b3 0x4a3e4c7c90025))) (q (q (w 0x1f1400947d98fb2 0x256e1cd82dc8f8b 0x12e425e8489090a 0x257e17a837692bb) (w 0xb724adc47512b5 0x114a4b0c489090a 0xb124b1c47f065e 0x186432e49659282)) (q (w 0x49400681228cbb 0x4961ca82dc8247 0x8cc14b4967905a 0x1aee38f86ba92d3) (w 0x22fa35cc7310d71 0x18da4b5c87b0b8a 0x1874330496d920a 0x11fe23f82dc8cc3)))) (q (q (q (w 0x1c9a4b7c6b90da1 0x186c31f49718e52 0x1e944a287ae8c37 0x19ac39186448c7f) (w 0x171444a49738322 0x1f4c0cf497590da 0x25de34582d48fa7 0x25e640b85c5104d)) (q (w 0x25ee3d585c50f75 0x185e0c886170c99 0x106a326c5a90bcd 0x15542b9497d87b2) (w 0x20bc2e4883c92ff 0x260e2d485969303 0x1a9a4c2c4c70a55 0x262636889878e62))) (q (q (w 0x12d24c5c7290d8d 0x142c4b082dd074e 0x26362f385eb0b6a 0xdf24c7c2f506f9) (w 0x16a42f1499185d2 0x21d427f88709327 0x265e2aa8576932b 0x11324ccc50309d5)) (q (w 0xa8c3cd499b867a 0xa8c3c8499d854a 0xa8c412499f903e 0xacc40749a18f2e) (w 0x25cc14149a38f02 0x4a4d2c89f12e7 0x1f3c00949a78f82 0x24ac2ac85728f9f)))))) (q (q (q (q (q (w 0xf4420d49a985ba 0x6c60c081b09357 0x26b62e585c710ed 0x207c3d981050f21) (w 0x26c630c8702935f 0x26ce029852d0999 0x26d63fe84271019 0x1e3c44b846710f9)) (q (w 0x7f4105852c936f 0x26ee39886ec9373 0xa624dec2f906f9 0xb1a4dfc2ab03be) (w 0x13404349c18436 0x15a448286ec9387 0xbdc1be46ed8a3e 0x271e4a582c2938b))) (q (q (w 0xc724e4c9bb0e49 0x1c84304431d839e 0x64400286431397 0x182c3048004939b) (w 0x182e18883008c13 0xdf24e7c9710e01 0x182c1bd49d1804a 0x24bc161460b86fe)) (q (w 0x2756497829893a7 0x275e41381df1019 0xb724ecc32f06fd 0x187433a49db873a) (w 0x19d629885f68c3b 0x1c92265c1870995 0xcfc1bf49dd8cda 0x144029852e93bf)))) (q (q (q (w 0x278e29885f293c3 0x14aa4f2c33b06fd 0x241435349e78a92 0x1c0c30c86828d4f) (w 0x180a381c2c70c33 0x15242ff4905853a 0x11fe23d847e93d3 0x19c3a449eb889a)) (q (w 0x1c1437849ed8f5e 0x17fa4f8c67113df 0x14824f9c60504ba 0x27c414c49f583be) (w 0x1ca437749f18a42 0x27de1fd83e08ddf 0x18124fcc39d06f9 0x14c42b949fb8a62))) (q (q (w 0x1a2c39086b093fb 0x1a7e390869e8d63 0x27fe16a83290d16 0x12d24adc47312b5) (w 0xcec22a4a018742 0x28162da86029407 0x874404821b0ea1 0x282629985f6940f)) (q (w 0xdf2505c4ef0bc5 0x283e1cd8a0d85d6 0x1152508c2e9083d 0x14cc2b54a1387ae) (w 0x285e17a837e942b 0x259e416839b12cd 0xb7250cc2e905b9 0x11cc2264a1b88ea))))) (q (q (q (q (w 0x287e23a844c943b 0xdda510c2ab0f09 0x72c2894a2385d2 0xaea512c5730aee) (w 0xbdc2104a278406 0x28ae18882dc9453 0x28b625a841f06b2 0xb72517c1df1021)) (q (w 0x96c2de4a3187f2 0x286a519c5e30bd6 0x6641174a1b88e6 0x111c1bc422f8462) (w 0x14c1bd4231882e 0x13bc2ce85e2946b 0x28e627785ea946f 0x73c2884a3b84ee))) (q (q (w 0x49251ec5e30bce 0x1d7c00941258736 0x187c39285f68ebf 0x144e5868a8c3f) (w 0xfe425c468b85aa 0x64c00949cb8836 0x28fe1d682dc8327 0x290625e83610971)) (q (w 0x1e2a521c4ef0bc9 0x12aa522c86b021a 0xb6c24c496592ca 0xe4c2574497892e) (w 0x291e029837e8933 0x106a524c6db0e0d 0xffc2ca4a4b87ae 0x293e1e98451149b)))) (q (q (q (w 0x180a528c33b06ed 0x73c2f34a5388ee 0xda404541cf8bc6 0x14942ae4a5586c2) (w 0x17fc2ca835d0416 0x23c42554a578c06 0x40422b8a598286 0x296e1eb8a13089a)) (q (w 0x297622a835b08a1 0x18e252fc0cb0285 0xc442754a618e52 0x131c2ca4a63862e) (w 0x255e4ab829894cb 0xd1a533c10514be 0xd1e228844d00a6 0xee2534c2b30585))) (q (q (w 0xb6425a84b902e2 0xd9c2af4a6b85b6 0x187e30f86c494db 0x10542014a6f887e) (w 0x29ce299851c94e3 0x73401083150079 0x29de27f857894eb 0x237c363ca610d8d)) (q (w 0x1a2a530c1170886 0x28fa53cc3c7077e 0x41c2214a3f874e 0x81c5364a7b864a) (w 0x1b22536c5790ae6 0x10fc378c6f10e0a 0x29f647884ae8e0b 0x139a53fc1050285))))))) (q (q (q (q (q (q (w 0xd12540c5e104ce 0x1d62541c2dd079a 0x1082542c7330292 0x11742214a8785ea) (w 0x2a2e18f837a9513 0x2a3622089530955 0x1a92547c8c5058d 0x1419586150cf6)) (q (w 0x2a4e2a785289523 0x292436c4a958662 0x13cc1c885669493 0x2a661eb87fe952f) (w 0x2626257898906e5 0x50a54dc0690e75 0x140c2734a7d94fa 0x12ba54fc1ab153b))) (q (q (w 0xecc39d4aa1870e 0x2a960a987609547 0x1d8234ac69505a9 0x6b454e4aa781f2) (w 0x106a0d6c19f0ac2 0x16ac2cc8a9d84de 0x2aae2e1880c9553 0x170c4024aad900a)) (q (w 0x2ac606d8760955f 0x12d2559caa91559 0x252c2fb4ab58702 0xa940b482c3156f) (w 0x1b441c084ac9573 0xe841bd4abb86f6 0x2afe2b785e2957b 0x1fdc560c2a50fe9)))) (q (q (q (w 0x2acc180837e9587 0x2b162e588049567 0x12f2563c5cb0ff9 0x105c5634ac982e6) (w 0x2ace4028ab305fe 0x2b2e39d80690f41 0xaac14b89dd0bed 0x1e0408082330fea)) (q (w 0x50a4a7c7c1129e 0x16ac55548f191e2 0x20142928595159b 0xaac3c04ab39566) (w 0x2b461d0837c959f 0x2b2a569c0df0835 0xa342f34ad58766 0x20145698ac695af))) (q (q (w 0xaac14b4ab39566 0x2b6e1bd87fa95b3 0x12a256ecac50ff9 0x2b6a56fc5671492) (w 0x1a9c2b34adb8712 0x2b8e1c488c715c3 0x2acc2638a9d0b35 0x131c2ca85ab122e)) (q (w 0xbfc20b4ab39566 0x2b9e1bd8ae595a6 0x514109808d0e75 0x2b9c563407d80fa) (w 0x2b945634ae9900a 0x2bb614585ea95d7 0xb741b1835d15d1 0xe242b54ae99566))))) (q (q (q (q (w 0xd8c1b384b495df 0x139a579c2dd15e3 0x16fc57ac5070356 0x16542cd8255033e) (w 0x153c2a98ae9098e 0x2ace3e08ab305ba 0x1104574c9530959 0x1fdc57bc11702b2)) (q (w 0x1d8257cc7f50f42 0xe2457c4afb851a 0x11741bd8afd8ff6 0xef42a78363101e) (w 0x28f257fc8091566 0x2acc57f82dd07f6 0x2bfe40088051556 0xb74580c3cf158d))) (q (q (w 0x2acc57f854b1607 0xd745814aff900a 0x2bfe4028ab315fe 0x1ffc581c3d7158d) (w 0x2bfe4028ab315fe 0x2b1c582c3cf15e5 0x2bfe4028ab315fe 0x29ba583c1730ec1)) (q (w 0x5645464b09863e 0x1fd43d087f7022e 0x2c361de845d1617 0x14bc229805103d1) (w 0xb741ae83670aa6 0x179a587c4c707a6 0x2c4e2cb8b1184c2 0x1ffc586880f0b52)))) (q (q (q (w 0x131c55987c1161e 0x257c57e4b0d95fe 0xb741ae836315fb 0x2acc1de87fd079e) (w 0x67a58ac45d15fe 0xfec2d682dd0aa6 0x2c5e2638af50bce 0x2c542148761051a)) (q (w 0x2c5657f8ab30f82 0x2bfc55987c1161d 0x165c128819e961f 0x15442d48af5162e) (w 0x1f045868b15101e 0x202457f84c71566 0x14ba586cb0f0ffe 0xd742a9800d03d2))) (q (q (w 0x165a58ac2dd07be 0xfec58b8b1984c2 0x2c344008b05162a 0x131c55987c1161e) (w 0x8ec2cb4b0d95fe 0x10a457d4b0f8b5a 0x1a3e34782d495f7 0x1ca43698adb0951)) (q (w 0x11742ce85f10e4e 0x17442f84727901e 0x12a436c86db0e5a 0x257c3fd838915be) (w 0x1c9c2cb80b107be 0x1174263843b101a 0x273c2f846d9901e 0x175c2e987278ace)))))) (q (q (q (q (q (w 0x1b6457e89b495b7 0x153c1b1880f08ba 0xef429882dd06ba 0x2c344048aff1566) (w 0x139c01382fc8db3 0x245a58ac4e515fb 0x2c3455986d9079e 0x139447f84ec8db3)) (q (w 0x2c5e277856691ff 0x1b643ff83d7122d 0x2aca36ccb0d1566 0x1b644008917160a) (w 0x13fc2f146d9961a 0x2c3619f837a960b 0xf3c1fd8b05122d 0x2acc36c854b05ba))) (q (q (w 0xe0454546d995fe 0x2bfe08b87a09567 0x16a42ff4b1b8536 0x2c7e06e841a963b) (w 0x1174590c6d10959 0x2c7431b880f0e62 0x54c1c0836111be 0x1e843b087f506f6)) (q (w 0x18de062833101b6 0x354552caa50f41 0x1fda591c7c10026 0x18dc20d4b2582d6) (w 0xc7c29646378db2 0x26e415d4b2783aa 0xb7431b8ae49653 0x2cae53487f68c6f)))) (q (q (q (w 0xcd4226836115cd 0x18de16e86370ffe 0x494573c33106f5 0x18dc4008ae5165b) (w 0x45c14d463785ba 0x2cc60b5873a965f 0x287a596cb2d05b9 0x18dc5634a1f866a)) (q (w 0x8ec2cc4637900a 0x16742f84b338b5a 0x2cde08b8442966b 0x2ab2349c69305a9) (w 0x9542df46378c6e 0xb0a59cc5950b36 0xb1259dc28102ba 0xe5c1bd4b3d8c32))) (q (q (w 0x1fda5a0c331167f 0x45c3fa4b4382d2 0x1ac635882d4968b 0x1fd25a3c1590fed) (w 0x2c6e11981d51636 0x2b1a5a4c6db0d95 0x16ac2cc8805153a 0x236c36246378c6e)) (q (w 0x18dc55548db8586 0x4343fa4637900a 0x2d3605e84029697 0xa5a5a7c47b0bfd) (w 0x56408b84ab11e6 0x14a402a834491e7 0xa045584b518a56 0x12142ff4b538fee))))) (q (q (q (q (w 0x203a5abc5af16ab 0x2d6622b845d0bfe 0x17fa5adc2330529 0x145458a4b5d92c2) (w 0x4c0f48ad30332 0x1541a28451015a 0xbe411e801296bf 0xffc2d588ff16be)) (q (w 0x1542cd859505b6 0x2d860fe81e896bf 0x28043fd8ad50969 0x1f041ff8b5f16c7) (w 0xd6425a4b5f8b2a 0xb745b3c35b16cb 0x2614263852916be 0x245a5afc6d90c6e))) (q (q (w 0x293c056801315a6 0x16542d5859b0f82 0x2da616d8055068a 0x1b6c3658aff1511) (w 0x1b2e58d87f50ce6 0x1ffa57fc2f5082d 0x203c5b4833b0d96 0x16542cd89850b5e)) (q (w 0x1b642638529063e 0x2c6e5af88010c6e 0x17d2365c6cb101d 0x18143654b6993ba) (w 0xb7419a835b0ffe 0xc7c5af88011636 0x166c294805516c2 0x1b6431b8985098e)))) (q (q (q (w 0x13fc2b946378f82 0x17d44d187f68d97 0x110436287310e4a 0x1b164078781020e) (w 0x8fa264c1870991 0x61c266423f830a 0x7a60c181e8899b 0xb9a0f2c17b03c9)) (q (w 0xb2c19642e78592 0xcae165832a865b 0x13f2194c2cb0651 0x13542d344fd89a2) (w 0x8e60be82388b4f 0x150a2a3c4d30a8d 0xb341e5454389a6 0x78e0bd81e28797))) (q (q (w 0xb920d3c179034d 0x5fc26242e58592 0x131606a89aa82ff 0x26920bec17d0cc5) (w 0x121c53546638fda 0x1f061658a908e63 0x29e24d2c1871365 0x2c0d649b3859a)) (q (w 0x29ae0a788de835b 0x12309c6130009 0x183400246158c2a 0x183e30780048c1b) (w 0x642002c6110009 0x19140c846118c86 0x191632381908c87 0x642323c6490321)))))))) (q (q (q (q (q (q (q (w 0x1a3416a41918c96 0xb5634882d48c93 0x1732187c69d061d 0x1c642e6464b8e2a) (w 0x1a4638d85cc8d1b 0x18c22e6c7130b99 0x1c7c31546318e52 0x18ce36d86328c57)) (q (w 0x18d2316c6890c59 0x1c8431146358d12 0x193e390864e8c47 0x1b7a2e6c7210b99) (w 0x1c8c33246898e46 0x1a7639186a08ccb 0x190a306c7230c19 0x1c8c32446438e46))) (q (q (w 0x183e38b860e8c93 0x1a3a322c7170c89 0x1bf4002468f8e2e 0x191e37e8646800b) (w 0x188216ac6fd05a9 0x1b3c34c46218d9e 0x1a8636786b48d33 0x1a4a309c6cf0c25)) (q (w 0x19ec32a46938d9e 0x19a633d86688cab 0x4a30ac67b0c29 0x65c00941818302) (w 0x61e0c38012832f 0x4a0c1c1830025 0x6540094185830a 0x19ee3e58012832b)))) (q (q (q (w 0x4a35ac7db0025 0x1f7c00946cf8f3e 0x1b7e3f580128db7 0x4a37ec7e70025) (w 0x1fbc00947138efe 0x1c5e3f180128e2b 0x67a009c7390025 0x3c0cf400b8016)) (q (w 0x46008819e801f 0x5fe26782cf02fd 0x26920cfc3cd1439 0x51c53344cf80a2) (w 0xb7458088048e33 0x2caa38fc6370e37 0x170c40685e704ee 0x51422086cd0d0e))) (q (q (w 0xd843c084bd1696 0x2aaa390c4570916 0x1c8425a83a7147a 0x1b645ae880f100a) (w 0x1c8e31b871f077a 0x1b642c78b670a51 0x1ffc39186370e3e 0x1c7c1eb8adc8e3f)) (q (w 0x6bc276471f8c6e 0x60c394c2f90e47 0xb741e983d5068a 0xbec391473980aa) (w 0x26145b387388e47 0x1b6426385290c6e 0x262c354471f8e3e 0x66428985788e73))))) (q (q (q (q (w 0x2b62289c55f040e 0x13242ca477f821a 0x2b343e5c71f0f3f 0x1c6e38d82dd100a) (w 0x6123edc01f0361 0xdea3efc00f0016 0xd6c1bd47e38666 0xe543f5c4b50fcf)) (q (w 0xa8c16147ef8ff6 0x11040868780934b 0x12d250ec4570916 0x203c1de83a70e42) (w 0x28f41d384b512c2 0x165a390c71b100a 0x1f2a533c3df0162 0x1c863ff8aad0e42))) (q (q (w 0x1fea3e5c3670aed 0x29e63d0873b00d2 0x2892548c281058d 0x1dfc3fa4aab8aaa) (w 0x203c3ff872f0c3a 0x13242cd82330b52 0x2b3638f8721155a 0x17d456cc2b30fed)) (q (w 0x115c2458781159a 0x2ab42d4880f0b3a 0x2baa566c71b0e42 0x201456684b5072a) (w 0x2b3c2fa4acd8e36 0xb12567c4570916 0x254450e4aeb8d0e 0x1ffc3fa8acf0e4a)))) (q (q (q (w 0x148250ec80f077a 0x18642b54acf8526 0x23141528b01858a 0x202429987f50fee) (w 0x12d41c083a9074e 0x2ab42d4880f143a 0x201c38d8a41028a 0x1c84566859d0e3e)) (q (w 0x8e430986668e43 0x2ab61528296943b 0x2c0c23a8b650899 0x1c6e40287210e36) (w 0xa8c390c105052d 0x2c0e197837a959b 0x166a526c3f91499 0x245a58dc59707f6))) (q (q (w 0x1ff2595c4051622 0x2cae2cc8b2b153a 0x20225aec3f907fe 0x1e8453980691546) (w 0xb7c1b986a90dde 0xe042e287fd082e 0x16ac25a880f101a 0x1ffc1928b2b0b5e)) (q (w 0x2d74403836f068e 0x2a8e260871f05ba 0x15cc2bc82070abd 0x2d8657f891696bf) (w 0x2a8c3fd8b2b0b56 0x1e82551c71b05ba 0x1abc32087f511be 0x106c16f80c506e6)))))) (q (q (q (q (q (w 0xc942e287fd082e 0x20343fd83470ffe 0x51425a83810b56 0x2a8c2ca8b5d0972) (w 0x2d8438f880705ba 0xb7455185950b56 0x1b1c2224aa38e36 0x1fd40658a7f1657)) (q (w 0x1e043b087a11696 0x2c142f38731051a 0xef43fd8325122e 0x1ffc1e787fd07f6) (w 0x12e40a2880707a6 0x1c6c16e8b5d1546 0x82c2ae471b8e3e 0x2d545b5c60316c3))) (q (q (w 0x2314381856696ab 0x179c27782770fee 0x203c29989170bc6 0x28041d1880916aa) (w 0xf3c1fd88070e36 0x12e40a284b50702 0x1c7c16e8b5d1546 0xe8c462856a8e37)) (q (w 0xac430b4aa38702 0x23144d182c496bb 0x17dc4ac844296db 0x2dbe1558467021a) (w 0x2cf25b8c5ab1609 0x23145518b3d854a 0x2bfa551c3a30fee 0xa041614b73879e)))) (q (q (q (w 0x26c42b54b75854a 0x1c9456c85f696ef 0x14cc3d08a7b12a2 0x2b66245878108ae) (w 0x110c4d18aeb0d99 0x15dc1098b4b0fee 0xd843c08ad91012 0x17b422b83670916)) (q (w 0x2bae5208145064a 0x2d2e25a83a91595 0x187c53d4aeb95d6 0x17b43c089a308ce) (w 0x201c575871a8c3f 0x2adc162471f8e3e 0x1c6c38f87ee94f7 0x1e040b88a9a8e3f))) (q (q (w 0x2bae260859a8fdf 0x2de60bf86150dc5 0x1fda5bdc1710975 0x1ada30fc7a10c3e) (w 0x2dfe1e58b7d8c2a 0x3c008800b134d 0x2e0e1de85989703 0xe5453c4b858466)) (q (w 0x2baa5c3c71b0752 0x12d2575c233077a 0x1c7c4078489170e 0xea454d471f8e36) (w 0x2e2627f8a6c9537 0x15e4298821314f5 0x147253dc4ff0ae6 0x80c1154b8b8dde))))) (q (q (q (q (w 0x15cc2bb86050a06 0x37c4d34b8d8aaa 0xbec4d34b8f81ba 0x1ffc23a84b49723) (w 0x1c6e5c3871b0e3e 0x113238fcac10585 0x11d425a83d706b2 0x2e4e17d8420970f)) (q (w 0xdca5cac9710be9 0x14c42f84b9785be 0x1a1c1614b998e4a 0x2e764ac84409737) (w 0x20325cfc94b0be9 0x2e8e4058ba18b82 0x2e2c3544ba58e36 0x14cc1928a6e9717))) (q (q (w 0x2e9e134841a94df 0xfe42f385c90ffa 0x1c6c40582dd07fe 0x1b1c2204ba9974a) (w 0x2e765ce85f49757 0xdf25d6c2ab021a 0x2ec60038baf8602 0x17d43bf85850881)) (q (w 0x2ed646a82c29767 0x1a9e2b386a706e5 0x2536159894d0be9 0x105a5dbc1430f41) (w 0x8042b04bb9972e 0x14a45dec52f1777 0x2bfc1ba84cb177f 0xa045534bc1882e)))) (q (q (q (w 0x2a9e3fb827716a6 0x107a5e1cba90971 0x1a4c37c4bc5818a 0x29c4d345438a86) (w 0x14c5e3c41b15a6 0xf345e4c44d08a2 0x112e225837a9797 0x2eb25e6c1711595)) (q (w 0x14f447c4bad88ce 0x25c42f94bcf8a7e 0x2f4e299856697a3 0x162c2c08b690efd) (w 0x18743bf458188ce 0x1b1422085830d9a 0x119c08387f50b02 0x1e043d087f70566))) (q (q (w 0xb7438d880b0e62 0xecc53c46c58bda 0x2ea425a87ff0d8a 0x154412b8b808d8b) (w 0x73c2f385ff0c06 0x1b144074a798b6a 0xb745d28ba914f2 0x1cc4299861e8d8b)) (q (w 0x2b5416e87fb1012 0x187e5d484b50ff6 0x17fc3018abf16c1 0x12d430f880f0b6a) (w 0x201c16e8ba51752 0x179a30fc7ff0d8a 0xfec20f86c584d2 0x1ff44028bc105ea))))))) (q (q (q (q (q (q (w 0x202c53c85c90b8e 0x1fd256ac4b51402 0x20240a285331546 0x2f0c56a8807096a) (w 0x2ea430f8a010e36 0x17fa551c2dd174a 0x2f062da8b6b96d6 0x1c6c56a8aa3101e)) (q (w 0x2e945d4861f1402 0x404228461f85ba 0xc7c08084529547 0x2e962da85fe95ab) (w 0x2f2c5e1c5c90ff9 0x2ea430f871b1016 0xcec5df461f85ba 0x2efe1de841a9753))) (q (q (w 0x2f5613b859d0bcd 0x1c9a5ebc26b0835 0x4345d94bd98b3a 0x18642b64bb388ce) (w 0x119c2204bdb858e 0x2a443b04bdd820e 0x5140b787f7118a 0x2f7e12e86049523)) (q (w 0x2d82548c1711521 0x115c5ac86030db2 0x2df25b0c2dd0b5e 0x78404f83cb003a) (w 0xdcc3fa843f0886 0x201c26083250a46 0x17141e786370b2a 0x261c4a889bb122e)))) (q (q (q (w 0x16bc5b084a90da2 0x1efc3fc82dd07ce 0x20241c4880b101a 0x36c552898883c3) (w 0xe2420b841b05be 0x23b44a9844496fb 0x1fd43fb87a1022e 0xe245be83bd17c3)) (q (w 0x2df63ff83251012 0x1adc17382d30795 0x10c04f86150d36 0x231c21f8443003a) (w 0x23fc19c8b9097c7 0x18dc26383db0a52 0x245c5be88070db2 0x784405880d155e))) (q (q (w 0x105a0f0c7fb0ffe 0x2df621f82df077a 0x2f964a88b91918e 0xd6c2944be7930e) (w 0xeac59882c497d3 0x2cc62ba85730426 0x14aa5f5c29d0fee 0x1e042c782b903d2)) (q (w 0x115c22f8b590c0a 0x14740f9854697db 0x2fac3024bef8a46 0x23ea5f5c4570aaa) (w 0xeac342873b127e 0x15cc1c085731662 0xae43fb8b810a06 0x2d6430285b1053a))))) (q (q (q (q (w 0x117c3c084570aaa 0x5a41408b9a91f7 0x14743fb87610dea 0x14c414e84c1017a) (w 0x2d6430185950806 0x23ec16e85af079e 0x2cc622b845f0f02 0x1fdc5f8c16312c9)) (q (w 0xa742bb87810426 0x17fc30083610922 0x2df41b94bf38aaa 0x12a4368898712a2) (w 0x140c1018b8096fb 0x2df41c085730aee 0x259415187f496fb 0x1e0410987f702c6))) (q (q (w 0x18141b084910aee 0x15545f985b116fa 0x2df43004bf5864a 0x1ac635883ca97ef) (w 0x12a404f83870706 0x2d2449f843f0886 0x2fdc298851d0de6 0x16542cc84c10476)) (q (w 0xb741f385af079e 0x170c4028b3117ea 0x202c3fc8803064a 0xce42944bf5880a) (w 0x2fb65ac8bed0b1e 0x163c512836113d1 0x16c45be4bf7898e 0xd6c51289e90c0a)))) (q (q (q (w 0x2fdc294831f06b2 0x18dc1e782dd17da 0x20345fa88070db2 0xc9421f4b7d9016) (w 0x7845be891697eb 0x78640787ff0ff6 0x231c173c01d05cd 0x2fde49f84a896fb)) (q (w 0x7864008ba103c1 0x10c00e86150d35 0x110c4638b7d0792 0x124416e43c9887e) (w 0x2fee3028bf9891e 0xa74553825f0c01 0x2e043fb82c5058e 0x1cec1098229044e))) (q (q (w 0x12b41c0838b0aee 0x110c5a287a0954f 0x10741de843e97fb 0x36c37f82df12a2) (w 0xc942eb85670d4e 0x1d8429886d9100e 0x10fa20ec389086e 0x131c1de8529063e)) (q (w 0xc945fe4bff8c6e 0x1e825fecbff100e 0x300e2568c01968e 0x20145fe898b0da6) (w 0x1ffc1c4841d0b86 0x2d245a28442980b 0x13043d0851d0de6 0xc942d783cf0b2a)))))) (q (q (q (q (q (w 0x1b642aa880705ba 0x30045534b458a62 0x1b344c586870da6 0x2d142e1880517fa) (w 0x1ffc3fd8c051012 0x2e84405880d136a 0x2b845be4aa7901e 0x201c19285c30bae)) (q (w 0x109c21985310db2 0x2d165f6863695c3 0x1aba5b0c80b16c2 0x176c5be82c30d0e) (w 0x2d8440383250b86 0x2b84302829d0fee 0x115c40584271012 0x192434b84a10946))) (q (q (w 0x10bc3fc880308b6 0xf3c5a64ae18866 0x15545a24b4d8b5e 0x2d4c0e880fc968b) (w 0xa74161827717d6 0xae45ac85b11702 0x115c2aa86050fee 0xb9a5b0c45f0f02)) (q (w 0x19f44c383730b86 0x2d14403832516c2 0x1a5c5708b4d05ba 0x128422f86490f02) (w 0x2a9c22b845b0946 0x10dc3b08ba11016 0x26d42198427085e 0x20043fc880303c2)))) (q (q (q (w 0x203c3ff87fb101a 0x1a6c04f861483c3 0x110c251c049003a 0x14845be88c7087e) (w 0x2b7c40384f7064a 0x1efc3fc85310db2 0x5fc5c5469b8712 0x1a4c34b86e116fa)) (q (w 0xef45854aa78c92 0x2d861138b80968b 0x19241b9869705cd 0x2be25bec4330942) (w 0x202c31b8b8b877a 0x117440688070b82 0x17c25f5c8090712 0x2ac1f14bed8a66))) (q (q (w 0xbbc602c41f082e 0xbbc28084e4980f 0x301e16c8c069813 0x1392605c3bd0881) (w 0x36c20f4c0d85de 0x2014608c2ef181f 0x10dc3b0841d0b86 0x2ff40a28ae8883b)) (q (w 0x10ec24f836f03c2 0x107a609cba11016 0x36c6098c1585de 0x26d420e85c3100a) (w 0x10dc3b08ba11016 0x10764048389101a 0x2fac60bc2d716a1 0x14c42998807098e))))) (q (q (q (q (w 0x10742e18adb100a 0x202c21d880d06de 0x107640483891742 0xf2a5f5c4c71811) (w 0xc442b94c19813e 0xc5c2ba4c1b8626 0x2fac36c4c1d8aee 0x30861e7841a983f)) (q (w 0x308e06d855505ba 0x5fc1e586a10dc1 0x2a2421f851d013e 0x17c439289511376) (w 0x203c60a8c228d43 0x307c40383250d42 0x36c402880b0a62 0xf6c39189a69847))) (q (q (w 0x14a45a886370672 0x1fda391c4c717d6 0x1a1c612c213058e 0xe0425386cd0aee) (w 0x176c4058c1317fa 0x170c2e98c23100a 0x10bc21b8761083a 0x2e844da880d084e)) (q (w 0x2a2460c843e97fb 0xb9e17383729827 0xe042538c250aed 0x1b2434386ab05ce) (w 0x1a5c3598c130d9a 0x1a8429c864905aa 0x1a8619287f91006 0x1a845fe8c1b083d)))) (q (q (q (w 0x36c6118723100e 0x170c2ed85d3100a 0x109c219843b06de 0x2e8440589b5085e) (w 0x107440684370ec2 0x231c25182e6883b 0xc94290843f0886 0xbbc27788e7100e)) (q (w 0x14c434d8adf0606 0x20141c487bf0ff2 0x131c60b8bfe8947 0xc945f1469b8876) (w 0x26ec251869b100e 0x1b44402898712a2 0x12a42e189170b8a 0xdbc3df87f90712))) (q (q (w 0x10745d0880b101a 0x17c42aa880e8947 0x14c41f383ed05ba 0x1a862638b388d37) (w 0x2de2391cc1f0e45 0x1474021801d013e 0x26ec1b98443087e 0x12a4368898712a2)) (q (w 0x130459c4b79864a 0x1c942aa89bb0a3a 0x1ac41f3869b05ba 0x110c21f809f077a) (w 0x14c440587f91006 0x1a4c2d185f08d37 0x5fc0a286e103c2 0x1b4c392851d0956))))))))) (q (q (q (q (q (q (q (q (w 0x1b244c5895113de 0x20343fc88030d36 0x20143918807093e 0x1a6e298843b1016) (w 0x24fc5f1cc010955 0x3024260851d0de6 0x2de41c383830d36 0x10743df87f90a62)) (q (w 0x1c8c40383250b8a 0x245c40685c3100a 0x2e8440584a31012 0xb9a34dc36f0876) (w 0x1acc34b83cb05a6 0x7404f80050c1a 0xdcc221843f0086 0x12a4368898712a2))) (q (q (w 0x9d42708416803b 0x2e0413b8b530476 0x13bc28182270bbe 0x177e40685730aee) (w 0xfb45f186d50e3a 0x10fc04f83bd0d62 0xc943fc88030886 0x10ec4058723100e)) (q (w 0x12ac368895106de 0xe0c1c5873b1802 0x1a6c00e8381070e 0x20143918807064a) (w 0x20242e189170b8a 0x1efc3fc841d0946 0x202c21d880d06de 0x131c294401d9742)))) (q (q (q (w 0x1174570880e883b 0x2fba251c805182a 0xc945be86a90dde 0x128c2b18723100e) (w 0x170c402817f01b6 0x1a4c3b086f70dc2 0x10cc21384370d1e 0xdbc3fc8803136a)) (q (w 0x2e84405843b101a 0x7422c845d08b6 0x1a6e1e785948947 0x14742608c091661) (w 0x14c460f8807064a 0x13aa570c45d101e 0x2df61778b798356 0x3f234dc5af0d35))) (q (q (w 0xa043b0816d0072 0xb1c13b87f716a6 0x14042bc82130fee 0xe2c252873b1662) (w 0x203c22f87810702 0x1c8c403832508ba 0x1bd4343836f0876 0x245c2e1880515c2)) (q (w 0x2e84405801d0946 0x303c3b044a5901a 0x12bc1b98b4305be 0x1bcc356893f094a) (w 0xc9400e84a315c2 0x170c4028723100e 0x2e84405880d122e 0x2df2252c36f0876))))) (q (q (q (q (w 0x16bc5c082dd0a06 0x18145ac82b9056e 0x1e0422b88fb094a 0x7422e880f08be) (w 0x245c2518ba11016 0x129640685c3100a 0x261c47386ff162d 0x202c55382e7100e)) (q (w 0x192434b8389100a 0x165a356c7f91006 0x2e04391c23b0b62 0x131c47385510a12) (w 0xbbc3568325100e 0x14c4402880b0606 0x12bc0a281e08d5b 0x13dc2b38707127e))) (q (q (w 0x1b644038325154e 0x1fe440185310d5a 0x202c21d849f06de 0x203c22c845b1742) (w 0x170c251801d08ba 0xe2440685c5122e 0x13aa356c4a51012 0xadc5c081ab0a12)) (q (w 0x181440282ef0572 0xa040b687608a13 0x1a1c16282c3118a 0xa7425787f70dba) (w 0x20340f08605028a 0x203c22b843b093e 0x142422f878108ba 0x129440483890d5a)))) (q (q (q (w 0x1e0425185c3122e 0x115c22e845f101e 0x76406836f003a 0x114a0f0c1630fed) (w 0x18da251c11f0682 0x2e02252c2dd07a6 0x2fac31b4509856e 0x47c4d346ad87ae)) (q (w 0x23ee226845307b2 0xcb61b980470659 0x2a9e59180d91549 0x2f22570c0df1725) (w 0x17044058b1787ae 0x1ffc48b8457101a 0xf644d34b23803a 0x2d6630b86ea9663))) (q (q (w 0x12725bec3350949 0x105a5c9ca13023e 0x24e42554bc985de 0x1e8415281590bea) (w 0x12aa5f7c7f70fea 0x5645fec2c31282 0x304e3fb87a1054a 0x1fd260bcb9b0db9)) (q (w 0x2c8c5f785d51826 0x15542ef4bef901a 0x106c13984ea8bbf 0x177a609c2ef0a02) (w 0x2fcc1ac8b8d0b3a 0x304c23f8347089a 0x56425586d50e3a 0xf5c35687f70f42)))))) (q (q (q (q (q (w 0x1ab65e486368bbf 0x1b56226831f1771 0x261c36a8bc908fd 0x20241c484a90da2) (w 0xf5c5f7880f0bbe 0x170c2e088051016 0x1ffc406836f122e 0x2e4a2efcb23003a)) (q (w 0x18dc1a082d705b2 0x7f40f446d587ae 0x2c8e08f8a128e3b 0x170440580db1495) (w 0x177c4da84370ec2 0x76406801d0ffe 0x15822efc03703a5 0x14bc36c820105ae))) (q (q (w 0x13b25c9c4c7083a 0x16742cb4bef85e6 0x114c028852e9827 0x6bc5f74c198682) (w 0x131c11e8bef934e 0x13b418984e6983f 0x2fc61518bf09847 0x2d42613c25d0b7d)) (q (w 0x30a6263841d06b6 0x107a615c2fb083d 0x306c20b4c2d85e2 0x25264a48142985f) (w 0x2ca617c549185d 0x2bc1f04c318172 0x9fc4914c3388a6 0x341ef4c358446)))) (q (q (q (w 0x2f3424d4c37868a 0x2db65b687f6979b 0x2cee3c089a31675 0x1e043fb815f16d9) (w 0x2cec5834b6d8e76 0x201a583c7f716da 0x20142b588e70a66 0xc5c188891b118a)) (q (w 0x246e38d8381075e 0x2f3c13f82230581 0x17dc2fa85a50b46 0x2a465488b069677) (w 0x301229ec53d0acd 0x2ac2583c2d90622 0x2d4c34382c702ca 0x24a4384873b118a))) (q (q (w 0x1c6c3fb891b075e 0x1e845ee87ee9237 0x20141778417077a 0x2a4433e89510b86) (w 0x1ffc404891b096e 0x203c4068b1716c6 0x200448b8ba30e36 0x246c25e47ef803a)) (q (w 0x203c40689471012 0x200448b8ba30e36 0xbbc557491b803a 0x1c6c40683d7082e) (w 0x7440089171746 0xb5c2808b5e9523 0x2d4e0628bbe9563 0xb6416b8a911799))))) (q (q (q (q (w 0x1fbc48d8ba30e36 0x2b2a3f7c01d1002 0x1c6c25e891b875e 0x2a4600e88011746) (w 0x12d2565c4c11825 0x20045d1871b1236 0x17144064b6d803a 0x2d4e5a984409827)) (q (w 0x41c5d5cbab0285 0x107c1de80c50f42 0x170c40282ef082e 0x1c6c4068c130ffa) (w 0x2a4422b81451746 0x11dc3ff848d0f02 0x1fbc00e880116da 0x1fbe30b8710803b))) (q (q (w 0x31c064806f1399 0x50c0fa82ad0446 0x1a1c32082c3058e 0xab613b82c280df) (w 0x1206240847d05b9 0x1204548c5051465 0x2eea5b6c78108fa 0x2e8e294852f06ce)) (q (w 0x17925ddc5c91015 0xb0c2fa82770b3a 0x1b74369868712e2 0x29ee53d8381095a) (w 0x796322865703c9 0x29ea609c5c71009 0x24e42fb4a7b89fe 0x30e623882ab095a)))) (q (q (q (w 0xe041c48b891011 0x30e424087809877 0xc9c27e81e30606 0x29cc28f86eb0cae) (w 0x16842bf86170c8a 0x17c42fb81bd03ea 0x200c29985670ad6 0x26c436889bb0f7e)) (q (w 0x12b436989710dae 0xfec51941e388ae 0x17aa193c4ff160a 0xeda2bfc4e704ce) (w 0x15d42b981c716c2 0x195e2a585288b43 0x7a25b0c50b05b9 0x14a4297855300a2))) (q (q (w 0x133c4b889e29873 0x179c4d386390b3a 0x31413480df0286 0x40461c84df083e) (w 0xcd4226845307b2 0x2f2c519850505ba 0x1fdc40787f5054a 0x1ff440287f702b2)) (q (w 0x202c00e85c90b8e 0x278e3ff87a11002 0x303261cc50509c9 0x37c6154c0d8a0a) (w 0xf6402889a6987b 0xcd422684530a5e 0x105a61fcc0d05ba 0xb744d382ef07b2))))))) (q (q (q (q (q (q (w 0x28ca620c3350682 0x13fc5828c4387fe 0xb642858a32988b 0x31262a58572988f) (w 0x742e38c451009 0x5345b64c4b9016 0x17d45ea82c296db 0x1fdc3fa8bd5854a)) (q (w 0xc7c2238bb8989b 0x1a1c4b88c4c9773 0x313625686dd0da6 0xe2422b880f16da) (w 0x200400e8c4b1012 0x1e844f1880b1826 0x71c5c049e38ffe 0x16dc2f582031897))) (q (q (w 0x27a427f86050aea 0x30cc2264c4f8a92 0x141401184ea9867 0x310416e8c2b05f6) (w 0x26e43024c41866a 0x107a629c55118a3 0xbbc2f58c5584d2 0x133c2a782dd0a0a)) (q (w 0x30fc47d83d90242 0x310461e844d08a6 0x202c53c85c90ffa 0x153c16e44cf803a) (w 0x202c2678c1294f3 0x3072267c9e30ffe 0x3152612c277184a 0x17ac2e487fd05de)))) (q (q (q (w 0x304c00e847f0a0a 0x1ffc40589e3099e 0x139c1e68bd6899f 0x311c5198b150bd6) (w 0x2cc420b49e389fe 0x2b8c16e82df066e 0x28cc18f84ef0a0a 0xb0a598cbcb11f6)) (q (w 0x2cc43c04c3f854a 0x1ff461e84ad08e2 0x7440783890b92 0x2f2c5194b319016) (w 0x1b5c4d8856709de 0x17243fe8b471662 0xdbc4f188090712 0x1142598c80b003a))) (q (q (w 0x269c1ec8c41823a 0x2cc262ac8fb066e 0xdbc4f188090a66 0xb12598c01d101e) (w 0x13345984c57854a 0x1ffc4058c13100e 0x2cc626787a11002 0x2f1a62cc4ff0afd)) (q (w 0x2f1e2268451066e 0x1cc62dc2371399 0x187416182970486 0x8d462d4c5d8d0e) (w 0x231c28c80730b1a 0xf404342358a6e 0xb7c20f80db02ee 0x3174357870b046a))))) (q (q (q (q (w 0x23143fa8223020a 0xa745c082090fee 0x17fc302859d0b6e 0x15b429885370426) (w 0x1efc3fc88030ace 0x1e044008389003a 0x9dc1198274846b 0x1fdc15182c3052e)) (q (w 0x29fc062841f09c2 0x1fd434386410c3a 0x114c11a81010e12 0xf644d3803f066e) (w 0x31543c08bc7077a 0x13bc282850705ba 0x20045a38c3d1796 0x3164404857f003a))) (q (q (w 0x17242e387fd100a 0x133440387a11016 0x1ffc598801d099e 0x16dc14385e4846b) (w 0x163630986528a33 0x278c5b681e31011 0x173c1b784d71876 0x201c266880b003a)) (q (w 0x78e4058c13101e 0x171c3fe8c0d1009 0x8d40f1847f0b92 0x202c00e84cf099a) (w 0x78e3d088010ffe 0x28ca11ac3351525 0x187a267c2d9062e 0x1e8425a84cf1536)))) (q (q (q (w 0x202a267c01d03c6 0x187c54888050b8e 0x1ffc267847308ea 0x2d2a267c01d03c6) (w 0x78c3ff84cf08ee 0x1c2c48d861e8e17 0x1ffc2678477096a 0xe2462641e383c6)) (q (w 0x1fdc1528a7b1012 0x171c4028b470fea 0x1174405801d0f42 0x133e40081e3101e) (w 0x159a385cb530285 0x1b5c4d885f1146e 0x179a4f1c6d312e2 0x2a4e2dc8a37850e))) (q (q (w 0x1b4432089510e15 0x1812385c4ad0dba 0x2cc62a88a9b8572 0x5ac25689411849) (w 0x16841d8873b0fee 0x17ac2db838106c2 0x13fc582857308ae 0x20041b78549189e)) (q (w 0x73c28445a1803a 0x141c57645098c06 0x14242db8b811697 0x115c22f87811662) (w 0x2d1c08b870a8a13 0xe2428487a10fea 0x2eec3fe85a11012 0x133c00e880103c6)))))) (q (q (q (q (q (w 0x15d40e385ea8a13 0x3f22d0c5490a1a 0x1424609470b806e 0xb6c30f45099016) (w 0x132c2944b4785b2 0x2d8c27f854b06b6 0x15b25a9c3130c3e 0x137c2944b3d967a)) (q (w 0x187c5788b6716db 0x78c21d8c050626 0x2eec3fe8b471466 0x16f25e3c509003a) (w 0x309651e85110336 0x30141898b53178e 0x10ec5dd87fd1466 0x14245a3801d03c6))) (q (q (w 0x171c5b6880496a7 0xc4c30f854f16ce 0x10ec6028b531016 0x1ff42848b4703c6) (w 0x2a3c3fb4b6d9776 0x28b42a78c50951f 0x9a430f89611702 0x171c4028c071696)) (q (w 0x2db42f185eb0b6e 0x2d1c5a98bbb0ffa 0x10ec405801d0a12 0xae45c0450983c6) (w 0x17c2ae4a2d856e 0xf4416d89a7027a 0x105c6028c3d07fa 0x14742c384450202)))) (q (q (q (w 0xb7c37f89511376 0x10ec2988ae30ace 0x17243fe8807064a 0xe2440585c7100a) (w 0x1e0451686051012 0x13fc277845708be 0x202c2e388050a0e 0x261c4a883c880bf)) (q (w 0x159c56f86ff060a 0xf261c4832515c6 0x161e35586d71805 0x1a5c32483e71809) (w 0x1b4c254830505ce 0x231c16f8b911316 0x17c1e485350b0e 0x201427f88090712))) (q (q (w 0x13bc2e485c70ffa 0x10ec3df87f91006 0x142440383251016 0x74267880103c6) (w 0x13941c08b9680bf 0x156c30242e78ae6 0x28b45c08c0705ba 0x20142da85b71696)) (q (w 0x17242e385e30ffa 0x202c22b845f0f02 0x133c40081e30876 0x161a1e4c05f003a) (w 0x156c2b982e70702 0xb742db8b4b1702 0x1b42173c5e30b6a 0xe24256858717ca))))) (q (q (q (q (w 0x1fdc0b482e71012 0x1ff4603828d0ec2 0x202c21d85eb0b92 0x14244038325099a) (w 0x74267880103c6 0x202c60983c900be 0xb7c1c086a680bf 0x1ff456c8c05096a)) (q (w 0x13fc40485330b92 0x2a44519861f09de 0x201c192843b1016 0x2d1c00e81e30a12) (w 0x202c609880f00be 0x261c37f88ce85cf 0xe041d482df06e6 0x17243fe84b5180a))) (q (q (w 0x1414404861f12c2 0x10ec40584ef09fe 0x78c2848807064a 0x74173805f168e) (w 0x7428484cd0afe 0x2eda02fc80b1826 0xa944b241e3818a 0xf260a2808885cf)) (q (w 0x117c3c08a2d0c05 0x2cc43c044cf88ae 0x3122284c45708be 0x1f42564587947e) (w 0xd644d886d30ada 0x2d44364898b06be 0x2e4c36c8bff0712 0x131c27f85051012)))) (q (q (q (w 0x203c22e843b06de 0xc4c20b407d89de 0xef4467c6370d2f 0x2b661c48a9195f2) (w 0x1cea56fc5ad146d 0xe041c58577044e 0x14345c08a9115c7 0x2d4e56f8ad91012)) (q (w 0x1b642858ad91011 0x17c407845d16a6 0x1f44028ac7003a 0x17d203ec05f003a) (w 0x5a456089c7938e 0x9dc14687f70ec2 0x2b062f185eb0b3a 0x203c00e845d00fa))) (q (q (w 0x2b661eb88ce80fb 0x13fc2828b7d1725 0x2b643fe85cb100a 0x1b545c7841a96db) (w 0x166a36acb1707ae 0x131c2bf4b7d87ba 0x2e462e588050aff 0x1ffc5b686d50ffa)) (q (w 0x17c400801d00fa 0x15442848b5280fb 0x73c2f18adf1702 0x2c72284c5a91002) (w 0x2d4e28286d91852 0x20142e585090ff9 0xdbc21d85e316a6 0x11fc58e45098b52)))))))) (q (q (q (q (q (q (q (w 0x141456e4b538db2 0x1ffc5a985e315b2 0x17c03e85a90a12 0xa9446d407d803a) (w 0x1fdc21f87f502d2 0x15ee113857a8a13 0xa9453d48db8ab2 0x231c206843e94f7)) (q (w 0x12a4368898712a2 0x20242678b6d8712 0x172c40284ff0a0e 0x2ede1058602972f) (w 0xa341de85090ec1 0x17c2f3859504ee 0x1bfa284c45d003a 0xe24299856717ce))) (q (q (w 0x2b925ddc45d064a 0x11745718b8b06de 0x14242d582dd0ab2 0x142c2648adf1702) (w 0x2eec40484ff0a1a 0x201c192801d00be 0x236c39d450989de 0x236e1c0838b16be)) (q (w 0x2b8e22e8ac10039 0x1a9a284c80f0a12 0xe242998b6d0812 0xc9427784ff1012) (w 0x2b8c2e5880508ba 0x7440785090ffa 0x14c43004409900e 0x26c41618567053a)))) (q (q (q (w 0x12b436e86d70d0e 0xa343b087f702d2 0x7843c0450984ee 0x1422353ca2d03c3) (w 0x178c27785e70712 0x142600e805f0b52 0x1b345a1829d1735 0x10fc3b087f70c02)) (q (w 0xb741de828d0aaa 0x142c264869b0b2a 0xc94284880909fe 0x179c13b85e3100e) (w 0x7402f84090b52 0x1ff457d8b968a13 0x179c0e784cf0a12 0xc9420485a90bc6))) (q (q (w 0x201c400801d00be 0xb4c27e440980fa 0x9842cc42d38b4e 0xd9c1ae844c8a13) (w 0x2b8e49f86f2945b 0x2f625b6c169095d 0x137c40485950a66 0xc4c5728c3b09fe)) (q (w 0x203c403836f09de 0x7825c5c41708ae 0x261c5dc8a13023e 0x12b42f88aa70e4a) (w 0x115c2f189e30b3a 0xe241eb841b162e 0xb720f0c80f0a66 0xbbc5c489e386c2))))) (q (q (q (q (w 0x2e5e132859a954f 0x17ac2d58aa70992 0x2e2c0f088090bc6 0x2c5c1eb841b082e) (w 0x10a45b641e1900e 0x2a9e14687610fee 0x179c2ce8ac30be5 0x24fc553870112e2)) (q (w 0x13bc29985670e0e 0x7427f88090712 0x1a1c38f4b6d900a 0x1d843fb86dd02d2) (w 0x7413b828d154e 0x2db41c485eb0e3f 0x17c0f087fd0b96 0x2a9e403880f003a))) (q (q (w 0x2b7c38f88db1701 0x2a9c40485eb1696 0x1ff42e5880516da 0x7402f880f03c2) (w 0x1a5c23f41e1900e 0x2c7234bcb1707ae 0x14145c0847f176e 0x1ff42e5880515be)) (q (w 0x16a42f181cf0d2e 0x1f420487ff03c2 0x1f6400801d00be 0x27f20f0c38917a5) (w 0xa3c55244098702 0xef457246979702 0x236e03080868e3f 0x15cc2bc854d1895)))) (q (q (q (w 0x2a962ab860093fb 0x11fc16e85551639 0x2f3425e4aa787a6 0x16525b6cb47096a) (w 0x10ec5b64a6794ce 0x1f438d831705ae 0x23045634b8b80be 0x20141898b8b0ffe)) (q (w 0x17c03e871b0a0a 0x131c6064b8b803a 0xb5c48d8b6c9777 0x246e03e805f0e36) (w 0x268e3fb89a3138d 0x11e418884bd028a 0x16744078b171182 0x1c6c2f582770bc6))) (q (q (w 0x20142638a8096db 0x178c5b687fd0b96 0x253c2cd4b6d8bd6 0x2b4c17784550992) (w 0xf5c58b88c11772 0x2ee60a289c6929f 0xebc32184bd055e 0x2e043fb88c503d6)) (q (w 0x201427e86e71696 0x6f44a787fd0b96 0x1cac4c389b10ad6 0x14cc39385f10e4a) (w 0x1efc4018b6d100e 0x167440783030b9e 0x17ac13b85e30b5a 0x7402f871b1716)))))) (q (q (q (q (q (w 0x268a393c07d1236 0x1cec25e814502e2 0x203c3938381071a 0x17ac13b85e30b3a) (w 0x1c9e00e807d1716 0x2d7a4a7c145151d 0x178c2f585ad13fa 0x1c9c4048a3f0a16)) (q (w 0x17c38d82d7168e 0x253a393c01d00fa 0x253e25a84b9075e 0xebc34188c516ed) (w 0x201c29984b5129e 0x12d418b8b90929f 0x115c48d8b170ffa 0x1f402f871b0e4e))) (q (q (w 0x17ac13b894f003a 0x202425a8381062e 0x203c393845716c6 0x7403e805f0e36) (w 0x110403786cc8e4f 0x200c3fb87a1020e 0x202413b87bf0ff2 0x12343c081450a16)) (q (w 0x1d8425a84770ffe 0x12f4189841f01e6 0x16a42f385e3062e 0x17c03e871b0e4e) (w 0x178c46783bd003a 0x1c9c00e805f0b52 0x178c2828805158e 0x7402f871b0b52)))) (q (q (q (w 0x2c62037c72700fa 0x179c03780f38992 0x1c9c2d485e30a0a 0x7402f807d0e36) (w 0x178c18b84b508ae 0x1f438d87270b52 0x2eca00ec01d00be 0xcec1bd405f8556)) (q (w 0x1f658182dc80df 0x1392393c54b05b9 0xc7c1bb48cf85ea 0x253e1978c329237) (w 0x9ac27689df0999 0x107c1fd8b8f0bce 0x201457f82f5180a 0x202c2e485c70ffa))) (q (q (w 0x2a3e10081e89347 0x2d8e16c85b51479 0xb725b6c31f06fd 0x2db421f4b7787f6) (w 0xcaa5c8c3bd1717 0x202234fc9770d3e 0x2ece27784ff17a6 0x1a5c35385510c01)) (q (w 0x1fec21d89a2978f 0x24644d34bcd803a 0x2bfc17a8c3d07b2 0x17242e387fd100a) (w 0x1fea5ecc01d0ff6 0x23f25f2c01d13ca 0x17aa5f3c3ff07f6 0x2f0416e4c03851a))))) (q (q (q (q (w 0x253e16d894e9783 0x2e9623f8ba505b9 0x202c5e68bd90ffd 0x2f6613b85e8979b) (w 0x301261dc48108a5 0x2f92624c2d905d2 0x2f9600e87fb05ea 0x2e82625c2eb06ed)) (q (w 0x195a5d0c80b179a 0x27144d346578662 0xb6424a4bcd961a 0x2eec36c8bfe989b) (w 0x313e121817c97ff 0x23cc16182230136 0xa944b2822111be 0x2c2c3fa87f70f42))) (q (q (w 0x1904343857d1006 0x200436a87ff0dba 0x2a62479cba1101e 0x106a356c6ad17fe) (w 0x1d845a2c0db168a 0x1b5447987ff1686 0x23ce5d088091002 0xef431b8c1f0b35)) (q (w 0xcec19f87ff087e 0x20142638b93063e 0x23cc3fe8bff8b96 0x25445d0801d0ff6) (w 0x2d143ff48f38da2 0x18da5a2c8010daa 0x2d143b04c1f85d2 0x23cc2558ba11686)))) (q (q (q (w 0xbac31b4b459002 0x1ffc585837d077a 0x172c4028b930676 0x316e1ea82dc98a3) (w 0xbe417589a70c6e 0x317e189837c98bb 0xe045a28c510ff9 0x2e8440088f30952)) (q (w 0xb4a479c01d0ff6 0x7d430b86eb0e22 0x93c2b3856b037a 0xb4c1c0898e85a7) (w 0x15f43df880309ae 0x17c42fb86d71362 0x1bae29986d312e2 0x1b4c4b88ac30bed))) (q (q (w 0x2d16403880f0a66 0x1c3e349870f0b4d 0x20044798b4517c5 0xcc420e48f39012) (w 0x2eec34d86d905ba 0x2d4c3ff4b45898e 0x165c1368b0b1846 0x16a453283bd098e)) (q (w 0xef40f1841a96a7 0x1fd46008b0b022e 0x2b642f14c518f42 0x31443ff4ad98b52) (w 0x2d4c4028ac715b2 0x2f1a56cc6dd0c82 0x2b6425585e7039e 0x25445c54ad98b52))))))) (q (q (q (q (q (w 0xef454c82f50da2 0x2dcc16e4a9995fe 0x263c39d8399073e 0x2c2c3ff4b25964a) (w 0x13242ca83bd07ae 0x16a400e87fb1532 0x2e8440688f315b2 0x8340444ad99002)) (q (w 0x1a5c353831b0c02 0x179c2f181cf147a 0xe041c9898f0e76 0x2b6425584a9028a) (w 0x16a4404801d0ff6 0x20045d0880d11e6 0x2c2c20788de8d2f 0x1132353c7a10fea))) (q (q (w 0x1794282847f14ae 0x1cee2d4859904c2 0xbac27582670bc9 0xd8c2254a578a0a) (w 0xb7458e896315b3 0x1cec1e98a5708fe 0x19042d486a70ffe 0x300400e87fb0dba)) (q (w 0x1a5c3fe8be3158a 0x2e84400880d11e6 0x1e845a18a5a8d2f 0x36c5c78761067a) (w 0x2a1c062801d0ff6 0x2e4a353c7ff07ae 0x237c3fa48f38676 0x36c3b087a11686)))) (q (q (q (w 0x2e444008a87018a 0x1b74368864112a2 0x2f8c00e87fb05ea 0x2e8440086a71002) (w 0xdda353c01d0ff6 0x129417588e7062e 0x1296263833b046a 0x245a52dc0ad08a1)) (q (w 0x2abc34b85cf0d4e 0x1ab440346978d2e 0x1b444a8880d0dd6 0x93c1c7870e8d4f) (w 0x14cc2fb85f105a6 0x1fe44018bff100e 0x15f400e87fb0f7e 0x1b444a8880f1012))) (q (q (w 0x1b4c4b886d71362 0x1a9c3fe84250846 0x1fec40784d71012 0x2c9425642d3803a) (w 0x269a353c98f0702 0x18dc16e83d5035e 0x317447384ed0a0a 0x131c5c98331067e)) (q (w 0x2a2c3828a728d5b 0xe3c34986e102fe 0x1fe44018af90702 0x141403e46eb8afa) (w 0x1fec2f385eb0b56 0x30042568381003a 0x101c14686eb0ffe 0x1d84211842509ae))))) (q (q (w 0x1fec35387fd0852 0x1ab4403880f003a 0x1fec40682d31012 0x2a44560407d803a) (w 0x1ab63f785a685a7 0x172c3fe82d3101d 0x1ab2169c80d100a 0x93c1f884f503ea)) (q (w 0x17dc2f885670ad6 0x200c16988070a66 0x2014407857d0f7e 0x1b4c4b886d71362) (w 0x1fdc2b28c5685a7 0x1a1c56187f50bee 0xb4c36989710dba 0x169c80f1802)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,647214),(47,940939013525403965817992208413),(55,129207314809039),(62,5111768931523385754773400366817326),(121,1099011915446534329),(145,14631010459),(146,123709286916303),(190,34458075442046894512341010),(191,194621209362531),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(207,1013430327111753930),(211,1324114368224616454),(214,623993417178057513059625566343),(216,126455112851590),(231,16712106153),(240,111225787599529900205940815),(241,1288112509643128858),(242,2150183021712667094620374800023562),(244,11544125578),(279,16107577488),(280,8154447287109476278470),(282,1139539913509396685),(284,1378164161628233746),(287,133052988022930),(342,1441253589946695712),(361,480520577703427357637652593060972302377006),(362,14794739153262386675778),(370,12027736546106405347334),(371,309514329667067985550121500704),(391,125732122559049518329413640),(398,7674750867052342616200),(403,9298280542513911357651),(404,12175256455500821782538),(405,12175328513094859710474),(406,827043686533867342118183862342),(419,8634067138824709456076),(484,936828446482432033),(485,12470512451469814947858),(516,132506721296465),(526,1094504467595583690),(549,986404330831208603),(575,139103053766856),(576,121510733349021),(587,1135030266232520860),(588,12987016787981636993041),(593,1058466873409249419),(594,76473524266718038865862702),(610,118211795427475),(612,15705358563),(613,16242229475),(614,16242262243),(615,76473560858391335515414574),(638,13282196222757367775272),(644,134156727763129),(649,5111781311226231937892173995409608),(652,139104932921525),(670,13577366650333038248013),(673,2271899778577775247328590166507564),(674,2515288693821595292415957181939756),(675,13429788193594314162220),(701,8892393620597372199057),(703,1121529913650512103),(704,37783175023967314756722717),(707,8892389116998885998797),(710,10883876259756947619846),(720,1139547611097555113),(723,13724918087124272185396),(742,1751966233396035670),(750,1020099166546597742856454406176),(751,70124486732194071539032209),(772,14351864145614343323654),(773,1035945575932575878),(774,14499438098204019736582),(775,14647012050793696149510),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3023169),(781,3514655),(782,3547451),(783,123708749971502),(784,3318025),(785,3186959),(789,3449113),(790,3547417),(792,3416349),(793,3514653),(794,3547421),(795,1094503916161794094),(799,67703240459649755101003806),(800,3547423),(801,14499591230488700059682),(802,14647165183078376472610),(803,14794739135668052885538),(804,14499591248083033849922),(805,1765477032278147158),(806,139104933011640),(807,3186983),(810,3350823),(811,1085496717980852429),(812,2629935),(814,3481903),(816,3547439),(817,74957828291418468139728920),(818,3219763),(820,3350835),(822,3383611),(823,3416379),(826,1711498158918041660),(829,80273610948675),(835,3547457),(836,3219811),(837,2028448957264014187361744988487686),(838,1819520227806593110),(839,14647165200672710262850),(840,1837534626316075094),(841,14942313105852063088706),(842,15052993570294320398402),(843,1080987062045966382),(844,3318087),(845,1139544311555875029),(846,3219787),(847,2150183031385254387290908018622474),(848,76171477315286115515269330),(851,871583238423813452031008145454),(853,3481935),(854,2434178864865468816020628893401122),(856,2312442308819152052944432278290450),(858,80273610948709),(860,3383639),(861,3449175),(866,16712106135),(867,2842911),(869,1121528814205984976),(871,80273610948638),(874,76171292811810533281554478),(876,1094505017351143470),(877,1035908187906162790),(879,1089951383434608754),(886,34156139382775536758947882),(887,3416427),(888,2974043),(894,1080944184179867760),(897,1661864000386105376),(901,6789163015433339715729),(903,2434178864865468816033824912195636),(905,702641815480746012),(906,1116972981198831736),(907,1053922586415644778),(908,26296350451642499535708185),(909,133605763907630),(910,12684976266),(911,1035946125621264467),(912,11584825526706189361181),(913,139104530219189),(915,1085497818096500936),(916,127008761307271),(920,1080987619922919581),(924,2842959),(925,76473745663680669007175890),(943,684627416971264024),(959,11585118278274758623261),(975,1099011915446534354),(992,262466865186225991416331452422),(994,80273610948666),(996,80273610948672),(997,1085489020191482032),(999,927821796849270862),(1001,963869287847886934),(1003,981864992377716826),(1004,1008886590141939808),(1005,126455112851593),(1007,810746350761476242),(1009,114363102503051),(1011,121509995208909),(1013,123709018464461),(1017,1134987379708313724),(1120,133605361377478),(1121,13429788191944845393964),(1122,9664602161),(1123,12322934001327489499206),(1124,827018908498896205596313862214),(1125,13893189833),(1126,16644882646),(1127,1044962122311327951),(1128,126453501706287),(1129,3383583),(1130,2629919),(1131,1445673074652561430),(1132,9150621011629736509529),(1133,6494033124652764766344),(1134,9150666047626010296409),(1135,10551947470165694996502),(1136,86447346669357241903620118),(1137,113813212446865),(1138,1008859099196284955),(1139,1094503917638443206),(1140,128106997817542),(1141,3383599),(1142,12986944725439260139551),(1143,1035947767907999771),(1144,1589788262728417302),(1145,623995230898868875572830396462),(1146,8855473062466563088465),(1147,1080943081916342302),(1148,2028448957264014187371642338213922),(1149,66499000721093870488698926),(1150,1058466873409683663),(1151,9150666051479267770566),(1152,118211393175687),(1153,113813212455110),(1154,139104597278781),(1155,116562259992721),(1156,954876934080757899),(1157,13893156945),(1158,11806425149669892284448),(1159,8855139778499468304443),(1160,13960339527),(1161,15436791929),(1162,14362288174),(1163,16644751406),(1164,120410416398475),(1165,114363102445643),(1166,1008885485730537503),(1167,123708951281809),(1168,1058470721632542810),(1169,11806479192865622130736),(1170,1135043461982617785),(1171,13577348635934796931113),(1172,118211527385238),(1173,8892366588004559020166),(1174,139104596893867),(1175,2629947),(1176,19647258443769736931393568),(1177,309514328670813196232205615135),(1178,1139543212648366288),(1179,1139547611231568050),(1180,3121505),(1181,132506252337312),(1182,963850593868234838),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,29319845686888028388589600),(1187,132506252288160),(1188,29319845686869884500394006),(1189,3121473),(1190,37783211921949165393018909),(1191,8929215044004330725581),(1192,3383643),(1193,2892123),(1194,2842939),(1195,1292566082363932698),(1196,3121499),(1197,1013431426891784399),(1198,139103322103968),(1199,1040449725382910154),(1200,139103322218696),(1201,1139531116141191322),(1202,29319845722916825407553568),(1203,1013426478417297472),(1204,1414228693312036890),(1205,138555109851260),(1206,3023135),(1207,2892119),(1208,3416445),(1209,297135834677144667480610062360),(1210,136354475982944),(1211,14315123807345938333762),(1212,16644751418),(1213,16644751390),(1214,120410952876179),(1215,1139543212446843085),(1216,16242098240),(1217,1139547611231699122),(1218,1094504467595583658),(1219,3383631),(1220,29319698112943136233275424),(1221,3416411),(1222,1139547611097473208),(1223,127008023118031),(1224,118211460325577),(1225,139104933011688),(1226,9187528005075795230806),(1227,1139543210836205744),(1228,1085494517078237350),(1229,990912328639307915),(1230,1134992872366907451),(1231,1035913683047817277),(1232,1089956879381569597),(1233,1121529362753642542),(1234,11806208973589243494429),(1235,80273610948654),(1236,596757225119548087985425981574),(1237,118211795402899),(1238,16242098279),(1239,126454307012635),(1240,3481969),(1241,2028466291749516060052333485178886),(1242,1117010361842343982),(1243,9298167939323382202461),(1244,129206173802669),(1245,3383659),(1246,127007553347719),(1247,94905289007684416478355482),(1248,11806208971939372072977),(1249,6494024117452704669832),(1250,118211460325511),(1251,37783211921949166198521888),(1252,3121515),(1253,1013428127953846422),(1254,2028404384168011861222355525255174),(1255,3121521),(1256,114363102060679),(1257,1418669620776599584),(1258,1445688469694529562),(1259,136347495784491),(1260,120410416455878),(1261,1085484072456282316),(1262,3121467),(1263,129206509420683),(1264,129207784136843),(1265,121510263660744),(1266,129207314800838),(1267,1139543212648317098),(1268,1139544862318485724),(1269,1139531116342493384),(1270,123154966773807),(1271,3481963),(1272,32644945066126123295129626),(1273,139104060407989),(1274,13355929156954310008879),(1275,1103514963975757970),(1276,132505044328646),(1277,139102986403949),(1278,72846451646445526441164846),(1279,2028463814962558657141726528421898),(1280,132506252443855),(1281,1058466323049865370),(1282,1139547609688088764),(1283,1080943079768596527),(1284,14020088508102268911676),(1285,16712106089),(1286,127007553347785),(1287,127008694198473),(1288,118211393167510),(1289,1094495120404332698),(1290,13577366650333239574576),(1291,127008023109834),(1292,968390482010407111),(1293,123709890977992),(1294,282270278151781429998077952006),(1295,1058469622188753101),(1296,702630265642000443),(1297,968388282987135177),(1298,9150670557827942711496),(1299,103915929870492),(1300,968389382498336903),(1301,116562259968199),(1302,130306826453197),(1303,58828167438379),(1304,121510196510920),(1305,1135044011537268948),(1306,114363102093451),(1307,16712106165),(1308,16711614569),(1309,16710967353),(1310,1121530463741853896),(1311,132506252378321),(1312,15101173920),(1313,136905573728361),(1314,8043744272225300602907),(1315,113812742299787),(1316,3023201),(1317,133605361377430),(1318,133605831188693),(1319,1094498968963555482),(1320,1058466322915647686),(1321,1139544861244612796),(1322,995408229403074696),(1323,1121530463137685705),(1324,29319845722898681519357974),(1325,990912328639078547),(1326,120410617782426),(1327,10551929440923711389721),(1328,27808651491856696322809878),(1329,127007620407462),(1330,1099011915513651410),(1331,9003105606939157643476),(1332,11806479192865420607517),(1333,86441553675596823252877329),(1334,9298244509318241820880),(1335,309519165923766794971811274812),(1336,73752592532275843088703636),(1337,13356005721448725102666),(1338,109413823348873),(1339,1121528813870252208),(1340,1139541013624946888),(1341,5050916748228279694518374927654944),(1342,29319698112917294823981078),(1343,10551803340134145040406),(1344,1121531012893655225),(1345,64987548258139110620332170),(1346,5756068777307792465944),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,13960339531),(1350,29319845736440270149648410),(1351,15906201738),(1353,16711852213),(1354,1139539913509298381),(1355,13577312604388663763017),(1356,106696669739060572824764462),(1357,1139540462862180509),(1358,14430126259),(1359,132506655146153),(1360,12986944725439193096224),(1361,120960977616923),(1362,1139544862318100653),(1363,76473745663681217957617864),(1364,1121529912308179154),(1365,76473708761179823231574216),(1366,11585118263981107462170),(1367,15436029998),(1368,9298244509318174605513),(1369,13892198475),(1370,15101296721),(1371,1445724207111176252),(1372,309517654397557380915957006361),(1373,15201049472916720943136),(1374,132506252337354),(1375,1121530463809020113),(1376,9187523452546893709358),(1378,15435751470),(1379,14362140718),(1380,123709018022033),(1381,133602609111139),(1382,11584848044704326213661),(1383,109411771653769707727052827),(1384,132506252337350),(1385,14430126215),(1386,120960976511003),(1387,16712106137),(1388,8744743095269091549339),(1389,37783396483989137116569680),(1390,15436791854),(1391,16712097973),(1392,127008023134343),(1393,2974049),(1394,1035946125889749192),(1395,129206576603341),(1396,1562802403186180128),(1397,133597307232307),(1398,16712007849),(1399,13577312604388260962352),(1400,15906644173),(1401,130307229122760),(1402,136904701657257),(1403,240188176272891670370858786847),(1405,9187311767970707595310),(1406,70126220951341723301773511),(1407,127008023134415),(1408,34156139261156903793066016),(1409,120410483581133),(1410,136905574195431),(1411,1089990971021205705),(1412,61357597517900201402712124),(1414,129206576603275),(1415,136905506963637),(1416,16712106163),(1417,136905574211810),(1418,8560329705974331457736),(1419,1094495670428688430),(1420,134156727894201),(1421,133605831123122),(1422,1139547611231781084),(1423,14430126227),(1424,1855536378965262368),(1425,8966104026352293486731),(1427,129758143275051),(1428,1058456975791521948),(1429,1292583126337929242),(1430,1058469621718966472),(1431,11584965138294637936671),(1432,1139539913106366621),(1433,136905506832565),(1434,1711502556964683868),(1435,12765561280205473407007),(1436,9298276039463033012434),(1437,4237577169922119083631047376055497164277121058),(1438,309519165813032273038830600224),(1439,132505044361418),(1440,132506923425997),(1442,626472924476849522508379578414),(1443,15101239342),(1444,3514715),(1445,16711999657),(1446,76473524199155247959220377),(1447,1139544861982810325),(1448,8707921672962785788108),(1450,626471413208890032881827225804),(1451,1139544312227045589),(1452,13318999609771288756258),(1453,1414228693312036906),(1454,1012672734756945604285477224482),(1455,9298244509318241714380),(1456,1121528814004502732),(1457,1139547611030405333),(1458,123709823754443),(1459,15101173963),(1460,1418702609883824188),(1461,9335151511563212128460),(1462,13893156939),(1463,4612172457219889520669),(1464,1121529914053157077),(1465,1094501717474189519),(1466,96718677800160054363815961),(1467,134704336044232),(1468,127558852591785),(1469,1013430876397346961),(1470,1094498968963268755),(1471,2312407645893552182416986062536710),(1472,98967590600750),(1473,134156727500883),(1474,134156726722611),(1475,1094498419207758029),(1476,76171514199766513923891408),(1478,76473450461721297466007696),(1482,1878069771875614780),(1483,1094498968359346327),(1484,1855613346994094172),(1485,1950094376806318112),(1486,37783211921963461326110746),(1487,1445724207648047164),(1488,1982510),(1489,9298240006267967611082),(1490,9335174027361318961352),(1491,14430126265),(1492,76171182131347190535807180),(1493,27808651527870649867649046),(1494,4612208486017445355549),(1495,8486466158589753491590),(1496,8486466158589753491595),(1497,911199133143534031581112565806),(1498,1292568831210225696),(1499,1139544862049927341),(1500,48663876447975390342250552),(1501,9187573052624927908041),(1502,76171182140359338062610634),(1503,14429634643),(1504,76473745650166570851860680),(1505,14362239022),(1506,14430027799),(1508,127008023134409),(1509,990912328974901294),(1510,8670938102926475935790),(1511,20771479616325677961960456857401491490),(1512,1878069771875745852),(1513,13577366650333239771216),(1514,940931153109499728499986358304),(1515,118211594363047),(1516,136905574121529),(1517,34155991687204313848217632),(1518,12765709898993713274909),(1519,1139545411738632373),(1520,29319808829438025179676718),(1522,1058472920723677230),(1523,1103511116020621519),(1524,1062978719844114637),(1525,8966203116541158547657),(1526,14020088509751939129436),(1527,8523413686080316194862),(1528,29319845722916825340444701),(1529,626471413245652846262717448238),(1530,12765628834750780817487),(1531,1932097572630626384),(1532,139103053611165),(1533,1139540461520126109),(1534,29319845722916825407619104),(1536,6509936673),(1537,16712007833),(1538,1089990971021230278),(1539,1089998118048161993),(1540,1085494518957662409),(1541,1558361475721682970),(1542,1121523315976626377),(1543,14430027929),(1544,127008023060633),(1545,15435980846),(1546,127008023060630),(1547,1589806406616678432),(1548,1058470172011749515),(1549,132506990485703),(1550,132506990485680),(1551,73450914479692748351397934),(1552,133605092925590),(1553,127008761258150),(1554,623997044361407792909817381064),(1555,1135043461982617789),(1556,73450951463264434129682638),(1557,127008022642823),(1558,118210990096519),(1559,9335137998014275797193),(1560,63475173277808086433841299),(1561,8929215044004330766538),(1562,96718677800186443045756969),(1563,65894353330339971014951115),(1564,1121523315976511686),(1565,986399382491603098),(1566,15503908999),(1567,11806479192865622130720),(1568,990912328638898323),(1569,9298280544163245916381),(1570,9298280542513911357661),(1571,1135044011537342665),(1572,1089990971021189321),(1573,1040445877025063113),(1574,8265136760399987286172),(1575,34458075464564892649193490),(1577,1139539913106604205),(1578,66499000721095519756140590),(1579,11806479192865622065184),(1580,136905372786914),(1581,1094490721619607699),(1583,128107064975561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93e12783f10e1d 0x13242ca85331669 0x1ffc36a83d7100e 0x20242e587fd05a6) (w 0x1a5c03e8805101e 0x1b4c4b888011742 0x15961ed8b1e85a7 0x300425683811799)) (q (w 0x1bae2d585948dab 0xccc50c4705879e 0x27144d3837b06fa 0x1efe60084ad0702) (w 0x93e2fb824f0be1 0x1b5426487050f7d 0x20342e587fd0aca 0x307c20b46d5900a))) (q (q (w 0x1fbe1cc82dc8f7f 0x1fec03e82d30da9 0x1a5c5d08801003a 0x299c1fc8b1c80fb) (w 0x2d142528a650db2 0xb4e2d48505098e 0xb4c51e831311d1 0x16a42f1801d0ff6)) (q (w 0xb4e4068ba100fa 0x743fd8a990d4d 0x107a353cba11002 0x1324189859704ca) (w 0x1ff43538a3d0dab 0x178c2f3880115f6 0x1a5c5d0807d0b52 0x303a03ec2d3101a)))) (q (q (q (w 0x170c40282d385ea 0x1b6619888e28d4f 0x10dc4da86a70ec1 0x1a5c03e85cf0d4f) (w 0x1f6400801d0ff6 0xdea34bc35d0ae5 0xcc41bb47f586ba 0x238e1cb89da9007)) (q (w 0x163c46749db86f6 0x2a4627f8b0515fe 0xb741ce850b16bd 0xf3c59f82dc9533) (w 0xe745114ac38f7e 0x201427f8ac09447 0x15fa560c80f0b96 0x16b44fe457f89fe))) (q (q (w 0x16524fec5e30bd6 0x2b043fe4af987a6 0x142c19f8ac29583 0xf6c4e289fd134e) (w 0x1efc1e788e30f7e 0x269c3f18a988f7f 0x2a4426485650e0a 0x1fec4e2880d0f7e)) (q (w 0x1c1454c49fd803a 0x1efc26489fd072e 0x203400e87fb1522 0x20345d088011582) (w 0x71c2bc470580fa 0x1fec3df80f293fb 0x16a458285e7003a 0x27a41fc863681e7))))) (q (q (q (q (w 0xd2455385948c6f 0xb745d886370992 0x2a462d48bf306f6 0x2c7431b84c91499) (w 0x2c141cb8abf05ba 0x18de2d485e30a16 0x142c58280f31521 0x1fec31b85a90bc6)) (q (w 0x80c30040f3803a 0x15545c08a918aee 0x1a6c2cb82dd04a2 0x73c2f387bf0992) (w 0x16a42f1850b160a 0x155c54847bf8c6e 0x10a43b0828f1702 0x18dc07987bf0ffa))) (q (q (w 0x1c142d485e7039e 0x1f45d08801101a 0x2aba079c01d0ff6 0xf3c4714637931e) (w 0x1fec5578aff131e 0xd742894705803a 0x1a5e34b8b5e8a27 0x2452289c5131449)) (q (w 0xc4c5af47058e0a 0x1c145d047bf86fa 0xdf203ec0f300fa 0xd6c51840f3874a) (w 0x24561cb8b028e0b 0x12ba548c2330b2d 0xca428e4aa79492 0xcec48088fa955f)))) (q (q (q (w 0x8c62a82dc91f7 0x263c20f84ed062e 0x201417a88cf1796 0x115c47d84cd0b8e) (w 0x11743ff84710f02 0x1fec400807d101e 0x202c5e1880b003a 0x240622b8b1691f7)) (q (w 0x203c22e87ff11f6 0x2b12560c80100fa 0x23ec00e87fb11e6 0x1f4407845d0ffe) (w 0x23ce56087fd1002 0xcbc1ee8bef05b9 0x114c2288a4f067a 0x47439489a69587))) (q (q (w 0x13aa561cac3023e 0x269c28282ed035e 0xcbc1e983dd05ba 0x2bee2298451067a) (w 0x24fc585c90b095d 0x2c5e00e87fb0de6 0xbe458b8b6d14e5 0x2bec08f811d134e)) (q (w 0x172c4028ac30982 0x11c43c08457122e 0x1f4407845d0ffe 0x23ec00e87fb1002) (w 0x201c4048ac10ffa 0xf74620480991e6 0x6bc17c84ea91e7 0x2bec08f89a7162f)))))) (q (q (q (q (q (w 0x2b0448b880909fe 0x1ffc238878111e6 0x115c400880f08ba 0x23ec00e87fb00fa) (w 0xb7417c89f89013 0xcf419783d3134e 0x2b1258fc45308a2 0x202656087fd1012)) (q (w 0x13ac31e89b11765 0x1e8417c81af0286 0x40408f8807134e 0x20145618afb098e) (w 0x1fec47985cb0816 0x202425089b5003a 0x1e0447d8ac10ffa 0x203c22e84710ffe))) (q (q (w 0x1e0603e84571002 0x202c2e089a31019 0x20263688b0a900f 0x7a2407c2f513bd) (w 0x9ac2f348fb867e 0x7440387fa9347 0x2f2c4ec82dc900f 0x1334467898f062e)) (q (w 0x1f422b82f517ca 0x2f0c00e87fb100e 0xbac61c49b59016 0x277e151829893b3) (w 0x304a560c36305b9 0x2a1a4dac80b136a 0x234c40441e383c6 0x1f41de843d03c6)))) (q (q (q (w 0x743fd82f51002 0x1ffc18f8be083c7 0xbd44c7837f0702 0x200400e87fb03c6) (w 0xa2c2f241e38ffe 0x16a4267843d8a0e 0x1f440081e3122e 0x78e3ff8781136a)) (q (w 0x133a404c9690b31 0x2034267c5a9039e 0x26d40f188050b86 0x1ffc400807d0f02) (w 0x133c353880c83c7 0x26d43c0801d0ff6 0x78c400807d0ffe 0x26d4480807c83c7))) (q (q (w 0x2b645e044cf83c6 0x2c7457d8a570e76 0x129625289170b52 0xcbc4b1844b0899) (w 0x1a9c50682dc8d4f 0x1f422b84a48d4f 0x78c4da8781099e 0x2662252c01d0ff6)) (q (w 0x2e0439dc2f9035e 0x16640568253134e 0x112a3ffc99b08a2 0xf7416e8b1f073a) (w 0x155c2aa87ff07a6 0x1a9a225c5ff0c06 0x112c2d788e30b5e 0x1e0403e8457094a))))) (q (q (q (q (w 0x26d400e87fb03c6 0x78e176837c80fb 0x1f440284cf158d 0x112e524856c80fb) (w 0x1f64008c0100f9 0x2d1c252c1250969 0x133e00e87fb00fa 0xdf417582e915b9)) (q (w 0x743fd8b47024a 0x133c245807d0c3e 0x4941be44cf80fa 0x1e063f3849a8d4f) (w 0x12d23ffc9550531 0x1fec5a381250f02 0x133e267807d003a 0x1fec5a381251321))) (q (q (w 0x1f423a861f003a 0x49425a8bc30c3f 0x133c00e87fb168e 0x187c267478180fa) (w 0x1fec5a38125096a 0x13aa267c07d003a 0xbac2f5861f84ce 0x172c48b88050a0a)) (q (w 0x202c38d84cf0ffa 0x743fd807d0f02 0x1e06092837a899f 0xf5c400c2e9082d) (w 0x16a462f85e2900b 0x2d1c09288070e36 0x133c03e801d0ff6 0x203431b89168e37)))) (q (q (q (w 0x1f45a381250e36 0x12d231bc01d0ff6 0x494267863708ee 0x743fd807d168e) (w 0x1f61ff82dc803b 0x1102267c7e705b9 0x2ac0c04637821a 0xbdc20f40238046)) (q (w 0xb9e22e82e685ef 0x1c6e159847112c9 0x201e22e894318ad 0x17da480c4c70a5d) (w 0x2adc62b49178556 0x269e30c8a149333 0x26d621b828117f9 0x295e08781130c29))) (q (q (w 0xabc161824b0be9 0x85410b8610956f 0xa944ea8c569587 0x44408a8612958b) (w 0x122c24382dc958f 0x2fc256ec4b515b3 0x9e41614afb88be 0x123c5024b0b853e)) (q (w 0x265e1d58996963f 0x2c9610a82170321 0x201a59ac27f0c2d 0x14b259fc16b0436) (w 0x2bc2264b4386c6 0xadc3014b4588a6 0x2db622b84aa96a7 0x4fa25dc3a30975))))))) (q (q (q (q (q (q (w 0x1812051c13b0146 0x2ef25c0c203040e 0x15da5c5c41d098e 0xbac16e4b8f8406) (w 0x26fc4ee8a089723 0x11fc22849bf8556 0x2e8662185e29727 0xdea519cc251465)) (q (w 0xba41bf4bb186c2 0x2ef64ea82c49767 0x278a5e1c0a90309 0x278e22a845307f2) (w 0x27325e3c3d70b35 0x269c62b4bcb83de 0x57c16249a7844a 0x2e407c4bcd8546))) (q (q (w 0x2f364ea8bcc97c3 0x2f8e2978a8f0a51 0x278a5f2c2f509d9 0x278e1bf837b0622) (w 0x27325f7c2ef05b9 0x12c20d2c1a50346 0x1252258ca151492 0x2fc6301860106ce)) (q (w 0x14b25f9c471137d 0xe045864bff8a62 0x304e4e7856c9803 0x8421ddc3610775) (w 0xbd420f4c1f8cc2 0x196632c8210984b 0x107a61cc31f0a45 0x86c62b4c418626)))) (q (q (q (w 0x15ac0ea8bfe9887 0x31461fc83e097ff 0x1efa62ac2ed13f1 0x13fc27347bf873a) (w 0x12f4243812498bb 0xc02631c4b918c3 0x2d40954c658626 0x142c2b940b58216)) (q (w 0x14ac1ae852e8217 0x1ac03a873698cf 0x1ea4033874298d3 0x22c636cc6918d7) (w 0xe361c6856c98df 0x1cfa638c0750f5d 0x31ce41987a502ae 0x20543d481050f11))) (q (q (w 0x1edc082879498eb 0x15342954c779046 0x1c0e10e870298f3 0x1e9263dcc6d0039) (w 0x31fe4168c7d80ea 0x3206007800b0dbd 0x44007800b0f89 0x11241fc83e29907)) (q (w 0x2c00786ce990b 0x443e44c878022 0x157a644c00b001e 0x322e2ba857906c6) (w 0x13b2646c2f90051 0x131c2734c8f898e 0x324e1fc83de9923 0x17fa64ac03501ed))))) (q (q (q (q (w 0x117c3cd4bb7976e 0x10dc3ac4c9788ba 0x28fc2bc4c998f32 0x32762a485749937) (w 0x327e30b86e302fd 0x106a1b9c32506e5 0xf4416e4ca187b6 0x1e34238888a87a3)) (q (w 0x1ac42c4c97992e 0x290424d4ca38e8e 0x16a43004ca58972 0x32a62d58124994f) (w 0x19d2655c64f0dc9 0xd9c2ae4cad92e2 0x32be27784e68abb 0x126a5c1c59d1705))) (q (q (w 0x26da658c2d705b2 0x32c425c49b7992e 0x32ce29987b4992f 0x1576300855d0c05) (w 0x32d60b584b90f5d 0x32de1d483af05b9 0x125265cc201190d 0x2fe41b0896108fe)) (q (w 0x47c2294cbb87fe 0x5141c084bc997b 0x1a1c4d882c50ada 0x8742fa872f0e56) (w 0x1e8265fc7a10f4a 0xb6c1db4cc198da 0x3316146897a9987 0x12d2663c3890959)))) (q (q (q (w 0x8a46434cc9949a 0xe407b4ccb844e 0xb6451f8ab0999b 0x15245ef89e89563) (w 0x180465d860497bf 0x333e27f85749977 0x4825c7c557171d 0x14344fe4cd180a6)) (q (w 0x334e51f84b493fb 0x73a66ac50d15d9 0x16dc51b4cd78b6a 0x335466ccc87146f) (w 0x33762e587aa99b7 0x110a66fc3250f59 0xec416e4ce1864a 0x301400482fe99c7))) (q (q (w 0x14945894ce587c6 0x2c662638b188a4b 0x199c0d3818d0471 0x6c04e86130ca6) (w 0x19b410882950532 0x77c160867d11d6 0x19b402182988ca7 0xb04329867d19cf)) (q (w 0x77c673465383be 0x33a60ef851e99cf 0x33ae2cb84c71479 0x12ac0b58a550e6d) (w 0x32fc39687af127e 0x1e9415284570bea 0x32d439b4a558f46 0xe0459e81451386)))))) (q (q (q (q (q (w 0x72c0f4804d06da 0x14b4288819903a2 0x1e8410e87a3083a 0x270e27787b70f4a) (w 0x11741c48c130be9 0x1ea43d684b50f5e 0x270c198833506b2 0x13bc3db87a1043a)) (q (w 0x270e3d187a5054a 0x15b452a84a718ad 0x1a1c4d881d10396 0x1cbc39587af0a22) (w 0xd6c2fa8cbf083a 0xb7415289c308ae 0x16742d485ab0f7a 0x8743d184ef19d6))) (q (q (w 0x129e3db87a50f42 0x321a52ac45d0f59 0x131c2ca85ad0356 0x32d657a8c869827) (w 0x32d265fc4c70b5a 0x131c65f85970476 0x1b3c1988c5a997f 0x32fc10081e7083a)) (q (w 0x1b3a62dc2eb05f2 0x319c19f82dd07aa 0xbe42638c5b0a5e 0x141c2734c5b85d6) (w 0x154c609cc13190e 0x16b416e8331083a 0x131c62d85950b56 0x2a7c643455385d6)))) (q (q (q (w 0x10742978b8b0402 0x4f43be4c5b898e 0x15845b7820d0416 0x25ea65fc7bd0a62) (w 0x25ea2a9c2f50aa6 0x15411e86cf05f6 0xbf400483de99d7 0xbec1ed86ce99db)) (q (w 0xb7419a8cec99df 0x2d441ee86ce99db 0x33bc67682d705e6 0x154675859b1636) (w 0x33ae2a984c70a4e 0x30dc1ee83410d9d 0x33c60458c68986f 0x296c3674cf3809e))) (q (q (w 0x7043d08cf3068a 0x9542a885f9190e 0x30dc2ca859b1672 0xbbc17983151846) (w 0x154c3d482d90622 0x131c6758c670a56 0x2a420d82fc94b7 0x31e428a4cf38012)) (q (w 0xbec0d68b150332 0x16cc2d78cf30d9e 0x154c1a083d30b2a 0x296c16e8b1b0a56) (w 0x6b62638ceb18ce 0x321c63c8cbf0f45 0x319c16e8a4d0a56 0x2a7c2b04cf3898e))))) (q (q (q (q (w 0x16cc2008cf30332 0xbf41e7869b0b2a 0x1eb41a2800700a6 0x319c52d82dd035a) (w 0x131c18f8ceb0a56 0x16cc62d41ad8aa6 0xb6c1e7869b0b2a 0x58c31f45b3898e)) (q (w 0x1e941558389043a 0x2bc43be87af136e 0x165c12e825f027a 0x1ef41b387a10476) (w 0x744678463f8f6e 0x321c0d584e70396 0x152c1b1854f0c7e 0x1e843d185b305ba))) (q (q (w 0x1c028804d05fa 0x107410085530f52 0x18fe26381ad0a5e 0x33bc2d98a791671) (w 0x16ce0d6841d098e 0x16ca31fc63f12f6 0x18fc4bd8a1300a2 0x6b626381ad0a5e)) (q (w 0x6b60d682ef12f5 0x107429782011969 0x131c16b82f3186e 0x6b42d685ab0aa6) (w 0x10742838cb88b67 0xb746768b1518ce 0x154c2638cef0b66 0x16ce0d685ad0b56)))) (q (q (q (w 0x131c20e82011825 0x8f4367463f835a 0x270c273802714b7 0xd641ad835d0d96) (w 0x167416e8c670c7e 0x166c0d685ad0b56 0xbcc52d463f898e 0x131c2d9859b0c7e)) (q (w 0x131c58942f38f7a 0x2612179c1ad05e6 0x2bd46438551125a 0x131c2d485970476) (w 0x14ac292852e8b67 0x6b42d982f303ce 0x98c2f54525898e 0x16ac16e85051846))) (q (q (w 0x321c0f38c670a4a 0x16cc179823b15ea 0x30da292c4c7035a 0x14bc63382dd05de) (w 0x16cc17980070aa6 0x149458d859b035a 0x79c65a4553898e 0x14942cb85ad0aa6)) (q (w 0x131c0d685b305e6 0x152c28082dc835b 0x145416b8b8a85e7 0x2c6c2d685b105e6) (w 0x1074643823b0b2e 0x13b40e2805503ce 0x14960d688e7098e 0x6740f44553951e)))))))) (q (q (q (q (q (q (q (w 0x129a31fc5250b67 0x164c2df850509fe 0x239c31f855307f6 0x6bc36744a7835a) (w 0x165a31fc0b10aa7 0x17b4292863f094e 0x129e0d684c709da 0x18fe276823d0aa5)) (q (w 0x25ea4e1c4570c09 0x129c3de85a907b6 0x149431f859b0b2e 0x14942a981ad098e) (w 0x129e0d684c709da 0x7142a88723190d 0x14ac0d688e709da 0x31ba292c4c7094e))) (q (q (w 0x14bc0d6863f067e 0x165c3d084c7094e 0xb6418b831b0b7e 0x239c27681c50a2a) (w 0x834103819d035a 0x14ac2928c670ac2 0x32fa2a9c4c7094e 0x1eb43d1863f00a6)) (q (w 0x2c6c2ca83d307fa 0x141416e85ab149a 0x14ac0d688e70aa6 0x129c297831f18ce) (w 0x2c6a292c525098e 0x31e41798c870476 0x239c27681c50a4a 0x131c253852b035a)))) (q (q (q (w 0x129e28282dc835b 0x107a292c053024d 0xae4303455384e6 0xc5c28a463f97f2) (w 0x109c216876e8f43 0x1de42148894885b 0x10dc3b5442d885a 0x10dc3ad4a5b90da)) (q (w 0x2c6058823e94f3 0xee22c9c2550b26 0x166a547c2d905b6 0x296c43c4b13877a) (w 0x10a442b442d885a 0xc4c5724a5b8ed2 0x10a44494c13882e 0xecc6364c378eee))) (q (q (w 0xf3c54e4c5b8742 0x1ee265ccb1b196b 0x17043d98cbf835a 0xb5c3df4ceb8b86) (w 0xb5c1a488ca8f7f 0x322e2868c8a99db 0x33be20b83130bd5 0x193c3248001034d)) (q (w 0x6dc27e86e50dce 0xc5401d400189a2 0x1cdc0b587ae8077 0x153c302491d923a) (w 0x2d0e1ac8b4299e3 0xb7207fc0bb01fd 0x58c4a245bb8b76 0x2bc64249458546))))) (q (q (q (q (w 0x247648e8c72990b 0x1f7a5a7c5af169d 0xe7408547df8022 0x1ac616686b098e7) (w 0x1a7a387c4d50e1d 0x58c38d469f8596 0x322e0cc8c8a8e37 0x6925e7c4d3179d)) (q (w 0x123c5a641a582f2 0x16061558580969b 0x165a4dac1691369 0x482679cb1b0b7e) (w 0x207a090c0070012 0xacc4e34cf58b96 0x239c2638afc99ef 0x33e619d89e295fb))) (q (q (w 0x2dba67dc93f0955 0xbfc20f4cfd864a 0x139c611851499ff 0x340e030808c9a03) (w 0x14ac294805503d1 0x1540fd81e89a0b 0x13f2683c985083a 0xcec4654b5996b2)) (q (w 0x14ac63385609a13 0x343615d86029a17 0x2c00780110e29 0x1c19f860a9a1f) (w 0x344e19284449a23 0x17d268ac3250a45 0x34665ee8d1792b2 0x148a68dc31b0079)))) (q (q (q (w 0x111c20b46f18de2 0x3c0088186888f 0x440c04d1d8016 0x22e42cf88b49a3f) (w 0x348e32386769a43 0x2b4a692c3ff1465 0x273c50a4d2787ae 0xbec27549cf9412)) (q (w 0x34ae18b85ea9a53 0x1d6a696c5310ad1 0x2e0c2fa4d2f81b6 0x6b43da4b838882) (w 0x3472699c7b91a63 0x2b4a69ac2870516 0x284a69bc5bd07f6 0x60a69cc05100aa))) (q (q (w 0x1f3a69dc0110016 0x34f6008800f0016 0x179269fc1050f19 0x77c4f84d418b52) (w 0x216c192887c93e3 0x34fe08b8d3e9a87 0x21926a2c32514c1 0x106a6a3c75300d6)) (q (w 0x2c3ec4d49818a 0x1df26a5c00f0022 0x1e0a6a6c10d022e 0x32c40b4d4f820e) (w 0x1d226a8c7630f46 0x1b6a6a9c14f02a6 0x355600780110016 0x1ed2640c0111901)))))) (q (q (q (q (q (w 0xc7c2904d5780ce 0x1d3e6ab874e9ab3 0x19c3dc4d5783be 0x19c3dd4d5b8ea6) (w 0x357e1d285789abb 0x23026b0c3131181 0xcf46094d638622 0x166426f80a9030a)) (q (w 0xffc5268d271182 0x292c5098d6105ba 0x2a61eb845114ba 0x297610880451795) (w 0x216a5e5cbc30835 0x31c442d4d6580ea 0x359e10e82c498e3 0x13f21b5c36b0ac1))) (q (q (w 0x124a6b4c4db036e 0x35ae09c813500c6 0x1c426b6c9d905b9 0x91c11c85a70cd2) (w 0x281c462883a8cd3 0x35be2998ce8918b 0x23404481c90459 0x1dc40a887b28393)) (q (w 0xacc2338d18845b 0x35c63ff84429a33 0x170c14f827b0ca5 0x6846804d738b82) (w 0x7540f482110332 0x131c20e898500aa 0x35de22b813a9aeb 0x1a1c5fc8c5710f5)))) (q (q (q (w 0x12b44a286dd0f16 0x19c3d54d7988ae 0x35f623486929af7 0x14f25aec2af16b9) (w 0x11a434a453d871e 0x16745484d7f88da 0x2a862198aa09523 0x327a6bec46d1af9)) (q (w 0x167e2f9859f0b4a 0x69a64fc1bf16b1 0x12ba6c0c2110036 0x360e1c88567061a) (w 0x2cd26c2c1f31185 0xb1448682a1053e 0x1d43d54b35843a 0x11a41c489fe9b0f))) (q (q (w 0x28546c1845d08da 0x25c44d8893f1412 0xb1433f86830d0a 0x308c16e49ff8a66) (w 0x18443278d809b13 0x1be46c28d808c9f 0xd5c34a86930caa 0x12b427c84f7085e)) (q (w 0x24fc2b6856b095e 0x13de34186851362 0x151227cc33d13c5 0x23cc3c5454586ae) (w 0x115c22e847110d6 0x362e22e84ac9b0b 0xb726c6c33b1689 0xf4c4ed4c5598aa))))) (q (q (q (q (w 0x2f465e8867e9b1f 0x1ba6c8c33d0045 0x176c67d4d93874a 0x33ee2fa89c70e5a) (w 0x33ec2ea85d317f9 0xa6456a852297fb 0xdea56ac66d1376 0x44c3044cfb867a)) (q (w 0x365e19d8abc9b2b 0x15da6ccc4ff0bc9 0x2a226cdc7450766 0xc7c19d886b022e) (w 0x16646c7886a9b3b 0x17cc2fb859d08ba 0x25c46ce852d0a62 0xb0c33e867f12a2))) (q (q (w 0x248a6c7c2a502b2 0xc4434385790426 0xbcc2f988e70e5e 0x165c58d859d05ba) (w 0x261426385310a96 0xcc429642f3854a 0x152c19a852c9247 0x36861d184bc9b3f)) (q (w 0x12f425c8487196d 0x36963a2878b1b47 0xdec365835d16bd 0x238a6d3c4ff0bda) (w 0x369e6d38da996e2 0x36ae4de833d1279 0x21b26d6c1450979 0x5640aa814b1b4a)))) (q (q (q (w 0x35e447e4da5828a 0xe36112838c9af3 0x36be2cd8b1b07bd 0x2e761de859d1739) (w 0x2e0a6d8cb71147d 0x362a5c1c9711316 0x32dc25e4d8b8726 0x64184868a9b67)) (q (w 0xd5402083f7012a 0x50c25584ad0bea 0x24fc392812d0256 0x19cc33686330c36) (w 0xaac0828471052e 0x45c22e89488083 0xadc15c87d2812b 0x18ce2818c9c86ab))) (q (q (w 0x155c3028c1d17f1 0x12b429889c29b6b 0x1a144d8893f0ad6 0x10bc34a4db78d06) (w 0xfbe1f786b0885f 0x18da6dccc1d08fd 0x9543014dbb88be 0x16a43014dbd84a6)) (q (w 0x232c1dd837a9b7f 0x37064ca85ea8777 0x14c42f9859d1609 0x370e4388875199e) (w 0x326a6e2c07510ad 0x21c443a899516e2 0x372603387449b8f 0x1d442b8d9d13c5))))))) (q (q (q (q (q (q (w 0x367608b886b0202 0x2b2e6748acb0be5 0x36526e5cc3913c5 0x37363088d95821e) (w 0x12a26e7c3a31b91 0x16d447144338866 0x2fe428285e29ba3 0x374e43885a91b7e)) (q (w 0x24044f1805117c5 0x1ff403a88570676 0x29345e04dd5898e 0x180a6ebc2d905b6) (w 0x1b43094dd988fe 0x16bc3014ddb80e2 0x13f26efc2dd1bbb 0x7dc2b585690616))) (q (q (w 0x15242bb4de183ea 0x21d43a283b31bc7 0x3796109821d0436 0x362626385af1b11) (w 0xa8c6df848d0f15 0x45c5c14de7853a 0x37544664de988ba 0x33cc120817c9bd7)) (q (w 0x854119810f0982 0x24cc14c8ad5042e 0x37ac43981df0ca6 0x2ff422b845d10d6) (w 0x1f4443788450b86 0x19b43fe857d10f2 0xa940ac82c30cfa 0x37b6436881710f6)))) (q (q (q (w 0x1eaa6f7c3251ae1 0x170443b4ded9bda 0x37b643c8ded1be3 0x37ce297805113c5) (w 0x1d141d28dab06f5 0x21ac10e821b10ea 0x193a6c2cd8508ba 0x17cc439853b03be)) (q (w 0x19fc47589711bd6 0x361416285d50cfa 0x1f4443788cd09ae 0x21ac3fe827b04fe) (w 0x1eac0ac8bfd08ba 0x21b440b82a510f2 0x1ff46e2887b1bda 0x170443c4d858f56))) (q (q (w 0x36166c28dab90ee 0x37a608b89691bd1 0x37b633e867f0cda 0x1f4a6fac325166d) (w 0x2cca6fbc2870516 0x142c16e87d307a6 0x15e42a6854b0a1a 0x254459b4df98aee)) (q (w 0xdec2fb831f0e4a 0x1d141d285770a62 0x37b462b8c430426 0x21b40ac82a508ba) (w 0x37dc0fd8d8e9bf7 0x17aa6c7c81704c2 0x363a2b8c06f0ae2 0x372a2b8c57104ee))))) (q (q (q (q (w 0x2b14108810109ba 0x21cc6d381df10e2 0x19f447589bb0ae2 0x5641528213058a) (w 0x1ff46fd886b10da 0x205c43d8d850f56 0xf4c10d8d788ae3 0xe94471839d0e8a)) (q (w 0x21b440b8df90702 0x15dc52788e29af3 0x369c29881010992 0x26ec4b88acb0532) (w 0x19f433f82330cda 0x56415282c31266 0x77c6fd886b10da 0x85c108493390e6))) (q (q (w 0x44c087817d034a 0x19b414a82990486 0x43e0ef82a511d6 0xb74089c5ab15f1) (w 0xe946af8b030a16 0x43c33e8c430e8a 0x132458787d303d6 0x24cc13b8dc109ae)) (q (w 0x15c46bc88731916 0x21142b18dfb10d6 0x361443d881710de 0x21b43d581590afa) (w 0x81c296410f8ffa 0x27fc290457183f6 0x26ec0ef853319ce 0xa9410e82c50cfa)))) (q (q (q (w 0x2b141c08bfe9267 0x19f44a88d9d00de 0x87416286831362 0x27fe19d8159054a) (w 0x37b4435893310e6 0x43c43a821d058a 0x21ec152886f108a 0x21b43d58159102e)) (q (w 0x15645b0410f8ffa 0x338a2acc5770af2 0x15662ac8a4f8756 0x1eac3fe810f1b89) (w 0x2b2e0ef8294821f 0x1c3c0c782470a86 0x17dc2fa835307e2 0x19fc184866d12e2))) (q (q (w 0xb1440382e70cfa 0x1f4a184c45d054a 0x1ac3a28229044e 0xa5404e8c4e86a7) (w 0x171c6e14af98532 0x2ffe152867f12e2 0x3722627c0c511bd 0x36146fb8ce3844e)) (q (w 0x35e641787ab0ffa 0x36146bc85c71b81 0x21d4417810f10ee 0x333c2e388709af3) (w 0x21dc6c28df70a9a 0x26b46e04d8f821e 0x21d46bc8d8f1b3b 0x35e6417810f1b0a)))))) (q (q (q (q (q (w 0x1b404c838f0f81 0x2cdc663829700e2 0x117408b88df100e 0x19f44a8866d11a6) (w 0x8741628685127e 0xcec6e24d8f854a 0x363c4ff886a9b4f 0x205c436887b0a2e)) (q (w 0x1ff46bc8dc50fa2 0x2ffa4ffc7ab105e 0x9dc6fb82c319c6 0x361440b887b054a) (w 0x367443a810f10ee 0x24cc3fe810f1b0a 0x21143d589ff10e6 0x21ec436881710de))) (q (q (w 0x1eaa087c82f0ffa 0x20bc08789ff82b2 0x34c49e410f90da 0x89c6bd8744927b) (w 0x338e263872297ff 0x254414c8b270885 0xb1433e866d164f 0x21ac522878b0546)) (q (w 0x35e622b847f17f2 0x35ee0878ce31be1 0x30743e981fd1975 0x341c4c28de30c66) (w 0x23346bd8df10a92 0x1072319c10f10f2 0x14c442b898511f6 0x26c427b85690712)))) (q (q (q (w 0x211433e868311d6 0x13de26b851710de 0x1814301854f1b11 0xa74151878b17f2) (w 0x308c27784f7058a 0x205c3e981ab09ce 0x338c263821d0bda 0xe3c1c8842e89ef)) (q (w 0x19f42ee84ab166a 0x197c4758457127e 0x7540fe82110c0a 0x154468089850342) (w 0x211426384f70332 0x21e440b87d110de 0x23346f88875043a 0x43c417886d0c66))) (q (q (w 0xca2217c8790ffa 0x19441a683710d3a 0x36042578afb0a46 0x23ac4dd8ce7127e) (w 0x19f4342827f0bb6 0xd5416286530f16 0x77c3e88845053a 0x176c2554371902e)) (q (w 0x1bcc343893f058e 0x14c422b8ce90dea 0x13041b886010c06 0x205c0cd85b10e46) (w 0x102467443718afa 0x176c4dd893f095e 0xb14329867d0d0a 0x148c1a885468813))))) (q (q (q (q (w 0x196c377835199d2 0x190c37d86511b02 0x130420482a10c2e 0x6cc28181ab09ce) (w 0x21146b983710fa6 0x17b443687d110de 0x135c40b81df10f2 0x2be21b8c57d0ac6)) (q (w 0x194c33e827f0cda 0x36d2204c1df058a 0xa74151878b17fe 0x15f41b881eb0812) (w 0x21e43e8886f108a 0x21e46f884d7102e 0xa64084817c86e3 0x27bc1a84109852a))) (q (q (w 0x1e2c37d81090ce2 0x1c8c15b86170982 0x17b43e8886f0482 0x4262be881703be) (w 0x1bd40e986870559 0xbf42608ce90062 0x139c275853114c6 0x6ac2ba85791abe)) (q (w 0xec42bc40318a06 0x155451841d38a02 0x4242cc86010c06 0xc43e9823b0b62) (w 0x4260e98563102e 0x180c2aa85af05b9 0xa8c3c58bf90c0a 0x115c6f742ad853a)))) (q (q (q (w 0x2d3c2ff886b148a 0xae442b82dd0b5e 0x15dc65d83a50756 0x77c15681090aae) (w 0x1eaa084c1d3102e 0xab640b878b020a 0x8543a281091be1 0xdc4109821b042e)) (q (w 0xd46466887310f2 0x14dc1b8c5d90ad1 0x17044d884090ca6 0x13de10e82c50d06) (w 0x14c42ed8b6d0c09 0x24fc33e8ce9058e 0x196c32f88eb0dde 0x1b8c328817f1b02))) (q (q (w 0x15f40ef86170c86 0x148c175891a8a8f 0x340430284c117f2 0x249c42b81a10a62) (w 0x26c41c083890422 0x1a0c6db88eb1376 0x6cc13f82c70cfa 0xa7410e81df0a8e)) (q (w 0xa8c3c5829f0542 0x21e443a84d709ee 0x211443787d1102e 0x21cc46683511be2) (w 0x21b44178879085e 0x378a1a8c7fd021e 0x12b46fb83810406 0xb14342893f0c9a))))))))) (q (q (q (q (q (q (q (q (w 0x329c58e829d08ae 0x10be43889ad0a92 0x179c2568277182d 0x21ac2da878b08be) (w 0x2e9416e8355053a 0xe041d5850d1976 0x378c64e8c1d0e8a 0x152421782130436)) (q (w 0x19b45ad89828757 0x10be162867d135a 0x16a43268aa51bed 0x24c22a3c29d135a) (w 0x260c326823304ee 0x205c0ef89ad102e 0x21cc26485470aeb 0x215a1d5c8710756))) (q (q (w 0x178c2da88e306a6 0x13fc28c8935193a 0x15f434843538756 0x2742738615099a) (w 0xa6414a81a10036 0x23ac3368ce70422 0x77c26b82c50cfa 0x155c01887d28a8f)) (q (w 0x84c10d8ccf0e8a 0x205c3e888450a8e 0x21cc27f85190b9e 0x2c546e8863e8063) (w 0x1f4c2ab86cb1836 0x374c2668af509ca 0xc414e82a30f16 0x135c27f851906a6)))) (q (q (q (w 0xd4e43688170756 0x215c19d8b630929 0x2c741ad8457198e 0x37dc1aa85511372) (w 0x171c43b864d0516 0x1a1449f887510e2 0xeae436829d058a 0x37dc2a881fd1309)) (q (w 0x35e42ff45dd8c9a 0x1f4c28c85b70a0a 0x21d410e83ab1696 0x20bc08787fd06a6) (w 0x15a2319c351102e 0x18cc29885fb1486 0xb1434189b11bee 0xd4c43a821d053a))) (q (q (w 0x20bc3fe810f06a2 0x21ac6d387aa8c67 0xab414b858b1b76 0x18cc15c89b90f16) (w 0x25441d585dd10ee 0xa74162867d0cda 0x21d410e886d102e 0x1ff4417835106a6)) (q (w 0x193443b42ad821e 0xeae4388df70b8e 0xeac2a88ca71359 0x2d2c3e943ab90e2) (w 0x15a22eec6010b6e 0x177429886339472 0x19466fb86831362 0x2812371cdf70bd5))))) (q (q (q (q (w 0x141447dc2dd17f2 0x1e2c2ee854f0dc6 0x205c32882c50546 0x215c175861e8ca3) (w 0xb146db83890bd6 0x110a30fc505043a 0x8440ee82930d3e 0x10c417584eb0342)) (q (w 0xe241c784ab10ae 0x36dc4758951127e 0xb1c3b5867d0d0a 0x205c4378277051a) (w 0x17ac2828303043a 0xa8c3c5848310d6 0x115c6bc85050c3e 0xeac32885510c0a))) (q (q (w 0x21b440b8517055a 0xd441a98875043a 0xab63fe882f021e 0xeae43884c9085d) (w 0xe243c5810d0651 0x15b41aa85230a6a 0x13bc28385890ad2 0xeac26b85470d1a)) (q (w 0x274309860f0d46 0x84414c82950036 0x19b44dd8ce71362 0xb1433e868311d6) (w 0x173c3e88845053a 0x205c43981df043a 0x36fc2418a66885f 0x1e2c4d685a91bae)))) (q (q (q (w 0x21c426483ab0546 0x21cc0ef8875043a 0x15a429885dc8757 0x151c34184ef1362) (w 0x173c3e88845058a 0x10bc40b8873043a 0x15762db855c8bbb 0x374c2668af50fa6)) (q (w 0x135c2ee82a30f16 0xd4c43a842f0756 0xca22eec81710da 0x162403b8523022e) (w 0x183c34686270d46 0x14d41c483930c26 0x15a42b6801b013a 0x26c41088299052a))) (q (q (w 0x23ac33689bb19ce 0x151c33e868309de 0x135c0ef821d058a 0xb1c13b85ea8653) (w 0x68410888eb0cfa 0xd4c43a821d09ce 0xe4c2828bfa8727 0x15a46c18c9e8727)) (q (w 0x24fc33e86ff058e 0x23ea307c65f11d6 0x183c10881a11846 0x13341c985310ab6) (w 0xa8c14f878b1ba6 0x135c2ee81eb0652 0x21cc0ef842f0756 0xd4c43a821d055a)))))) (q (q (q (q (q (w 0x21143fe83510b9e 0x21b440b87d110de 0x17aa087c10f105e 0x43a156c28d0a0a) (w 0x43e417886d13fe 0x199c179827b0471 0x2646ed81d50466 0x45c46f8299052e)) (q (w 0x19b4469857d054a 0xbcc6ea886a85e7 0x20bc40b87d1108a 0x1c9c2bb42f38f56) (w 0x1d141d981d31992 0x19f462b8c430426 0x43c417881705e6 0x17442b441d3898e))) (q (q (w 0x35d429885f305e7 0x1a0c47589711362 0x87462b867d0cfe 0x205c15281d310ea) (w 0x74e4668879105e 0x1024109821b1b35 0x21bc42285310a76 0x205c152810f0fa2)) (q (w 0x167c6744329905e 0x85c10a89ef0e4a 0xa6456286710cda 0x334a1a8c1df054a) (w 0x1e2c240845107a6 0x1eac08b810510d6 0x2ac419483510202 0x74c43984f710ea)))) (q (q (q (w 0x1f4443788450afa 0x20bc40b82a5021e 0x1ff446684d710f2 0x74e43c8df110f6) (w 0x12f2194c47916f5 0x215c1a8c3a302e2 0xd4e03380750e8a 0x1b34343820f18ad)) (q (w 0x21ac08b8b371ae2 0x280418f833b08ae 0x1ff21c9c2a5157a 0x205c1c988571b0e) (w 0x1ff443d810f105e 0x119c5c143938f56 0xd4c14b878b0466 0x119c31b43ab822e))) (q (q (w 0xa5c3c588770b16 0xeae08b83530756 0x10266e28dcf00dd 0x19b44a883ab10d6) (w 0x87462b867d0cfe 0x43c3d5839310ea 0x20bc40b887b054a 0x26c5bf43938ffa)) (q (w 0x15dc23386748757 0x1d141a983b30f16 0x87410d872510ea 0xa64562866d0426) (w 0x77c3d582a5022e 0x20bc40b886b0ffa 0xe4c439887b021e 0x12e40b88dc8885f))))) (q (q (q (q (w 0xa64082878b08f2 0x1f4a27bc1df0cda 0x13245878cc90ab2 0x21d41d984d71916) (w 0x84c10e87451b8e 0x13dc33e8c571886 0x205c43d82a5021e 0xe4c43981d3105e)) (q (w 0x333c10985468b3f 0x35bc2988875132a 0x21c42c185890be6 0x26ec2e38971052a) (w 0x211433e867f0cda 0x77c2e782a50fa2 0x36722a3c873102e 0x315c161821d04ee))) (q (q (w 0x21ec15288770a8e 0xe4c0e9882f102e 0x74c2cf87aa83a7 0x12e20e9c42f0ffa) (w 0x1dac246839382de 0xb1c15182810f16 0x17041e5442f858a 0xfac04d86150d6e)) (q (w 0xdec18f8445166e 0x1c43a288570746 0x237c033806d00ea 0x234c3e88845022e) (w 0x10bc33e87ab12a2 0x21e40e9810f1bca 0x10be40b87fd105e 0x1c414f80991439)))) (q (q (q (w 0x237c14c829b00da 0x19b42e087ab022e 0x77c3e8884511a6 0x5c44ae4547902e) (w 0x1d1415188570f16 0x167e03382c500ea 0x33243e9850f05b9 0x4242ab84c90e46)) (q (w 0xecc2bb8579132e 0x85c10a88750e8a 0x167c109821d0436 0x205c08785c110ee) (w 0x10bc43985470cfa 0x20bc0e988790ffa 0x8f45be41098f56 0x17046f58876885f))) (q (q (w 0x143e084886b10f2 0xc7c03a878110ad 0x18142d785310a42 0x21dc27b829d14a6) (w 0x143c43981df0b82 0x11dc3fe8879102e 0x74c087810910d6 0x143e3d5867d1376)) (q (w 0xa043c583930ed5 0xe4e16282c70546 0x21d43a283b30969 0x143c1c9821d0436) (w 0x1ff4084886b08ee 0x43c417881710f2 0x115c59b410983a6 0xe8c1bd831f096a))))))) (q (q (q (q (q (q (w 0x1d403388570e8a 0x254440b87ab0ffa 0x1eaa1c9c10f10d6 0x13da204c7fd0812) (w 0x356461944f79bce 0x294c30285b50a62 0x2bd41aa450f88ee 0x414261878b10e2)) (q (w 0x143c14e829915aa 0x77c27b8877099a 0x1eac3fe840910e6 0x19b44dd839308ee) (w 0x74c087882f102e 0x34ac25a43558212 0x123458f8cf105ba 0xa7415182770f16))) (q (q (w 0x1ff46f282c5058e 0x74c087882f102e 0x15d401888708727 0x21cc162821d10ea) (w 0x1e2c1a987aa8063 0x20bc26680310546 0x205c3fe81d3021e 0x4241aa867d0726)) (q (w 0x13246cc887486a7 0xb0c018821d04ee 0xd4c2d48de7058a 0x74c087882f102e) (w 0x4241aa867d0726 0xc944fa40318ffa 0x43e26c85688213 0x1eaa0e9c1730971)))) (q (q (q (w 0xc641780311b4a 0x22ea1a9c31901ed 0x22221aac5c50b92 0x20b21c9c8bf08ba) (w 0x19c3de440980d2 0x13662818d5e8987 0x21a227bc38f0e1d 0x1a442d450f80ea)) (q (w 0x12ac20788f08a8f 0x102c5d54575951a 0xad22bac575080e 0x13409e459f9a46) (w 0x177622e85f48ba3 0x333a307c34b05b9 0x1df230fc20b0406 0x31fc00e462780ea))) (q (q (w 0x151e2a387ae8ca3 0x1d5a35bc0670ea1 0x19c39a46e380ce 0x1dae0838a588e4f) (w 0x21923c0c071158d 0x1d443347d180ea 0x21be03387548ffb 0xe9428682290af1)) (q (w 0x1da403a875a90f3 0x23ee03a886291e3 0x34ea48dc27d0321 0x19c3a94927801e) (w 0x265614785e69263 0x19c39f49f58b6e 0x299a502c7a513ff 0x153c4914a318b52))))) (q (q (q (q (w 0xdc14880fa9247 0x290e30c85688523 0x2916068860d0c51 0x294e11382290fbd) (w 0x1eda3b5c45f0ed5 0x8745774a5980ea 0x2bbc5248cc695df 0x2c7e10e8c7e9493)) (q (w 0x2cd63ab845d0e8d 0x22e252aca550f79 0x22125a7c7950566 0x1a525adc795020e) (w 0x1d1a235c46f08d6 0x45c2ba446f80ce 0x2db603a87a28aeb 0x19c39e4b7b902a))) (q (q (w 0x2dfe03a881496fb 0x1e225b6cb6d0039 0x25ca5fdc859021a 0x72c11549738486) (w 0x83e10782988457 0x2ffe3428673058a 0x340a60bc4ff0bd5 0xcfc02b4c1d844e)) (q (w 0x35c0d78c8c9917 0x18409d4c8d805e 0x327e12a87de993b 0x339e0038009024d) (w 0x65260ec3a51839 0x18c09b4ce980ae 0x340e2da85e699e3 0x149264ec2b91939)))) (q (q (q (w 0x4da683c36d0146 0x34ee23e8d23817a 0x1f3a6acc0bb01e9 0x22c26bac11f023a) (w 0x140c2bc4d7993ae 0x36162e088649af7 0x342385c2890e15 0xae465340d18c52)) (q (w 0x8a426c46298aa2 0x361e02c808889b3 0x1cd2683cd070275 0x36aa6c4c16302d6) (w 0x34c3674d8f86aa 0x13240d781869b37 0x10ce1c384329b3b 0x369614785ad0bcd))) (q (q (w 0x218a6d3c45d1155 0x22da6d5c8610a66 0x443894db5998e 0x229a389c00f0016) (w 0x36de4d688710b92 0x1eec6e0c5c30f65 0x371605e80f89b87 0x1f6a6e3c4590d29)) (q (w 0x117444141c38386 0x82409b47db9166 0x5343c24209857a 0x2cbe0ef8b2e9b93) (w 0x305a6e5c45f0f09 0x1bc459b4dcf851a 0x25642f84dd383be 0x375e0fd89269bab)))))) (q (q (q (q (q (w 0x1d43da4de58396 0x37ae03a87b29bcf 0x1d226f6c0750f59 0x446d745478a8e) (w 0x37b442c4def8fbe 0x296652c88629be3 0xdb26fbc7df1b5d 0x205203fc08300fe)) (q (w 0x77c456408396da 0x171c4514b6d9046 0x37ee0a68a7e9bf3 0x1ef2656ccad0aed) (w 0x219a6fec75700d2 0x130c3ab4dff8b8a 0x1ade35b87b68987 0x38060ac81530ec9))) (q (q (w 0x5a60ac81690eb5 0x37de0088d1d1bed 0x44007800b0fad 0x171406587789c07) (w 0x1da421b88669c0b 0x2404100841c9c0f 0x1da463a8a5e9c13 0x383623887989c17)) (q (w 0x383e3c4847110d1 0x21ee3bd842910f5 0x22a706ce0d117d 0x17143e94e11841a) (w 0x384e03a88588fa7 0x237270ac02d01d5 0x12ac2568e070712 0x59c3ad48dd893e)))) (q (q (q (w 0x54c399415782ae 0x215a0a9c1570e6e 0x172c44041579bfe 0x10a43b8416790d6) (w 0x22242e2886a90af 0x1e642e2878a90d7 0x21d42e288b69bff 0x21a46d585f69c0f)) (q (w 0x386619d8be29c2f 0x260a70dca350e29 0x1d442f4e1d8fbe 0x34162a48d049c3f) (w 0x31d2710c3811379 0x37c2711c14300ea 0x10826f8cb7b11be 0x45c4454e2589c6))) (q (q (w 0xe944c74e279052 0x38ae1b084929c53 0x38b640f85c3104d 0x19c3a381170e79) (w 0x37c0c34e2f8286 0x170c4534e3181ba 0x171c45d4e338b82 0x38de08f844e9c6b)) (q (w 0x1d4c71cc5c10ea9 0x22fc02087989c77 0x209c42987ed113e 0x20a40ef88b29c7b) (w 0x383425188889c7f 0x383645f845708ba 0x2bfc6038d9112bd 0xbd446788ff0f42))))) (q (q (q (q (w 0x38d445448ff9a02 0x203c718495f9c66 0x36166c288669b23 0x219271ac5c71149) (w 0x347a720c85f0b8e 0x2f1268fc00f0016 0x9c0d84bc585de 0x391603a81569c87)) (q (w 0x391e53f88df0f19 0x72e0d581cb09cd 0x1eaa724c1830a5d 0x172c4394e4b8b92) (w 0x10a443a48739146 0x28244424e4d8eea 0x22942e588749c9f 0x1e442e5878a9ca3))) (q (q (w 0x1d8c21488168f17 0x22042e18888902f 0x39562e188b09ca7 0x21c04683190079) (w 0x346e0e88d1a9caf 0x2d521b5c20d06d5 0x13445ac4b55890a 0x150e269854296b3)) (q (w 0x368a269c4d30a89 0x6246b9454582da 0x1060a680408313 0x2d526b9c18b1bc1) (w 0x89c2ac4b558b5e 0x5360a6876a8ab3 0x249a3b5c2d91985 0x17143aa4cc38402)))) (q (q (q (w 0x1f4c68747458e8a 0x343e299888e8fa7 0x25ec6f0c0670e89 0x396e0658a7e9cb3) (w 0x39763d585c90f71 0x1cd272fc10d0f35 0x2a143ad4e61829e 0x1edc0a38794950b)) (q (w 0x39960a38a7e9cc7 0x398654281471cc1 0x1e52733c0690ead 0x39a63ba87b71cb6) (w 0x1dc43c88e5b0f65 0x208a438c871103e 0x1dd2734c8751cd2 0x87c3a64e639cc6))) (q (q (w 0x1a4431421f914a 0x13d427988f89cd7 0x38f671e889491f3 0x18da736c0690ea1) (w 0x19b44a88297170a 0x30940e288fe970b 0x1132467c8cf17ca 0xaac39048ff87ae)) (q (w 0x272e4e58cb68e43 0x2fba5e4cbc905b9 0x2032737c41f1482 0x39ce4338e7180ea) (w 0x2b4273ac7fd0f75 0x19046274ad185ea 0x1df40ad8736989f 0x1ea20adce61150a)))))))) (q (q (q (q (q (q (q (w 0x170c44a4a859c16 0x254c6704e0b911a 0x3986086845f198e 0x39de6a68d3f0f59) (w 0x39e63d98a7f0f21 0x25f2685c1831a15 0x170c36d497d81ba 0x38040b487a49cf7)) (q (w 0x22c02c817682d3 0x2c7c1084e7d811e 0xf5c08f8450963f 0x1c6c22b88810f22) (w 0xa9410e89b505ce 0x22ac41b88a50ee2 0x166238dce2d0b86 0x12741378e7f87fe))) (q (q (w 0x1c6c73d4e818836 0x257c00e856502d2 0x170c46c471b919a 0x1c6e24f871b1cf7) (w 0x20da741c05506f5 0x292c4404e858b86 0x170c06d88ab05ce 0x3a1410e89131c5a)) (q (w 0x37060ac8dc09d0f 0x257c00e8e851d0e 0x47c61d4e878e36 0x3a2e2e188a49d13) (w 0x11744e34e879d0e 0x176c2e982a51102 0x22aa2e9ce2d0b86 0x37042e98e8d8b86)))) (q (q (q (w 0x36c20d83d71d0a 0x257c74384270062 0xe7c1bc45d38e36 0x114c20a847f0e37) (w 0x2342743c33d08aa 0x258c16e4e8f8b86 0x36c49e496385d2 0x196632c82c4927b)) (q (w 0xa0446f88d51219 0x170c6e187711102 0x3a1c70f4e919c5a 0x3a4474785c30f66) (w 0x742e980e11d0a 0x2332747c0c5001a 0x2432747ce8f01b6 0xe446e34e938d0e))) (q (q (w 0x31c25784ab0c2a 0x24fc476838f086e 0xa04064890d0d0a 0x23643b887b31102) (w 0x170c3ee884b1132 0xfc00e849f1d22 0x2a9e553856c8193 0x72401c8bf91939)) (q (w 0x5b402c8dc78112 0x3a4a748c38111ea 0x12bc55386dd0bb2 0x1e447488e93843a) (w 0x3a5600e821d15f6 0x267c74bcb4917fd 0x207c2508e910882 0x176c381856c9d23))))) (q (q (q (q (w 0x3a44381c21d0bae 0x109c018841b077a 0x1ecc44081171d2a 0x3a1406485c3103e) (w 0x3a462e98e8f003a 0x115c241899f12c9 0x114c19e8e1e9d2b 0x1c0a74cc21d1d2a)) (q (w 0xf344b1885f0712 0x109c018841b083e 0x3a142e187b31d32 0x742e98e8f1d22) (w 0x2fe469182dc92c7 0x1646e3839f0732 0x37066e08e849a47 0x5b407a496392c6))) (q (q (w 0x159471940f58172 0x258c2e186db1226 0x4e415b801092c7 0xdc01c8bf9193a) (w 0x106c0184dc78172 0x37243d24427884e 0xb74103807e9b93 0x23404481c917f2)) (q (w 0x217c0b6837905d2 0x2d341c0838911ea 0x3244898e331d26 0x8744408afb0f22) (w 0x170c40f804b00a6 0x174c00e89631d0a 0x244c1eb8e328193 0x8740648e95089a)))) (q (q (q (w 0x258c74285c300a6 0x217a064c5d3003a 0x1c0c1c08389146a 0x3a1400e85c30192) (w 0x106c48940c992c6 0x170c36d80a7015e 0x370a064c0c912c6 0x3a1406481c982b2)) (q (w 0x11041f6869e8193 0x5b469145d38886 0x3260648e8a8d3f 0x23d608b8bbf1519) (w 0x120c3b8899f1369 0x292c22880db08ae 0x188c308496387ae 0x88414f801900f2))) (q (q (w 0x237c66382250446 0x190436882c70586 0x110436689510d0e 0x17642b64079822e) (w 0xf3c2cc45d9858e 0x2d366e588308c47 0x348e0b181590ef9 0x5643d44dc99b92)) (q (w 0x120c2284dcb905a 0x20dc0ac87b29d1f 0x1f240ac86ce9d23 0x3a6615189b49d2b) (w 0x331c2568c0110cd 0x1a14458893f1c1a 0x214c45f8c571266 0xa62600c21d113e)))))) (q (q (q (q (q (w 0x19b45868e0d9af2 0xe041c4867d10ce 0x117c0868945058a 0x209c406821d0546) (w 0x137460f86cc9d37 0xde418f8dd30886 0x115c5fc82e9073e 0x16434f80bf027a)) (q (w 0x1a6c39180670eaa 0x22a426488b11af2 0x20fc45b880d043a 0x45c4af88cd001a) (w 0x2fe46ef40bf904e 0xcfc43788cb0db2 0x3a6c3cc895f017e 0x209c600807510ce))) (q (q (w 0x2fe45b880d107e 0x7546bc80591915 0x19b403382990eaa 0x2fc14e82c50cfa) (w 0x1eec08b807510ce 0x8744448e9b0f32 0x20fc45b880d104e 0xcf473a40bf8192)) (q (w 0x23344af80bf1426 0x257a05fc0c9101a 0x1c5434fc8cd0aca 0x2aea05fc0c9017e) (w 0x110416e89510666 0x107c1de83cf05d2 0x2acc4a4486f8836 0x45c43780c514c2)))) (q (q (q (w 0x21be44488270f76 0x15b4150829f11f1 0x106a47cc9b1058a 0x1b4406289511816) (w 0x2aee1c48cc71292 0x234c33e88f90c79 0x21bc55d886691f3 0x2334444895f0f76)) (q (w 0x32445b80bf0202 0x28d446587ee9577 0x19c03a875510ce 0x1a6c3dd8053101a) (w 0x117445f895f0992 0x2fc46688891576 0x1ce41b947ef8192 0xf3c6a488e08e73))) (q (q (w 0x153c1c082dd11f2 0x1fb42968a351196 0x144029889f10a6 0x1eec10e87fd104e) (w 0x22fc4af87ef101a 0x2aec22c845b08ba 0x2fc46688a91112 0x1fbe06488b7107e)) (q (w 0xf5c4698d491bf5 0x874162895f0cfa 0x20343cc82a3116e 0x23343f7811f0f76) (w 0x2fc064883f104e 0x29c057841a8fdf 0x1c5447cc8cd1153 0x2fe05f80c90fde))))) (q (q (q (q (w 0x2fc3f7c1590f75 0x33fa05fc0c9107e 0x32620d83e305b2 0x2ff2555caab05b9) (w 0x300622e8abb854a 0x302e47189911555 0x1a6c6e1807510be 0x170c41b8c011156)) (q (w 0x744668c1f9c5a 0x322e264895f017e 0x12ac47a8c4f0db9 0x24ae4958aaa989f) (w 0x34142c78c2f082e 0x27a43c885af1662 0x24aa67fc45708be 0x109c20f83cf1836))) (q (q (w 0x33fc62788d901b6 0x300445585491b86 0x38b448985c3106e 0x2fc645895f093e) (w 0x6144f38cf2884f 0x23660c38183032e 0x109c495c5c31101 0x279c0fe8d04884f)) (q (w 0x17f62fe8db8989f 0x3ea645c8e306f9 0xf5c4664315862a 0x33fe213895f08a2) (w 0x170c41b8abb1155 0x33fc22b8d059c5a 0x170c4b1883699ff 0x109c4af8cff1226)))) (q (q (q (w 0x33fe0468c6c92c7 0xc026dcc8e306ed 0x95c15d4315862a 0x2b4057859a9ba7) (w 0x132460f80be9bbf 0x257c495801d119a 0x34146d38880983f 0x50c6e14d058b86)) (q (w 0x39ec25586dd0c82 0x115c20d80c501b6 0x2f1c0c28053089a 0x40424f88cd07ae) (w 0x257c2648c1f1bbe 0x3a042264c1f92c6 0x15242a588cd07ae 0x14c028811f0a5a))) (q (q (w 0x2fc4b1849f11b2 0x23e4213895f183e 0xe94586442792c6 0x109e6e0842691f3) (w 0x124a4b1c33d06ed 0x58439f4c1f949a 0x33ea0b0cd890f0a 0x8cc5894da7874a)) (q (w 0xb7434d88be9627 0x132419982e908ba 0x23e41bd837d10de 0x5646ae8755074a) (w 0x37a2437c8890f76 0x1ff26aec66f054a 0x1eec05f88cd10de 0x109c4068715107e))))))) (q (q (q (q (q (w 0x13e43fe486f92be 0x1c543dd886f101a 0x292a34fc69f084e 0x2edc68647fd81ba) (w 0x21be0ef8bcc901b 0x188a5dbc1510ed1 0x16ac51e46238b5e 0x34366108124979b)) (q (w 0x370611e83db0b35 0xf4650883d10835 0x3da73ac3370899 0x1c141bd4e7b87fa) (w 0x1fae3f582dc9d03 0x3a6e19e8a3508a5 0x15a273ace75068d 0x1c8440a4e9d843a))) (q (q (w 0x13aa390c7a90f12 0x3a861778e9f8aa6 0xd042264ea38a02 0x203c2664ea5868e) (w 0x3a9e0ea852c901f 0x492754c22517b5 0xe84755c39516aa 0x3abe40282dc9d5b)) (q (w 0x293459c87051745 0x34966928a3c9d63 0x26fe44189bf1031 0x3ace16d83d3068d) (w 0x1062685c1951a15 0x61c685441985e2 0x3ad65f788c09a17 0x28f2619c33b1865)))) (q (q (q (w 0x3ade1fc83ff15fe 0x105a75cc34906fd 0x286c7594ebb8622 0x3f412c80c09d7b) (w 0x15245a840c181ee 0x1ce639c8ce09d7f 0x22cc4348ce11115 0x397e72f888a9d83)) (q (w 0xa621a1c35b0685 0x393c44149d393a6 0x262c76084411c9f 0x6e43234ec192e2) (w 0x2adc0f684d50d66 0x17d41f683cb18ae 0x14cc67e43cb8586 0x20e441688410d67))) (q (q (w 0x33f641d87851062 0x1ed43be86b30f6d 0xf2a359c7ad0f52 0x52c39a4ec38142) (w 0x1a43a3473582aa 0x3b1e08b84409d8b 0x399a764c1711ccd 0x399e76484bd196e)) (q (w 0x3b2643385c310bd 0x1b1e46f86c71d8d 0x3141de8dc31ca6 0x31042858501082e) (w 0x12cc5368ad90626 0x28fc25e8457028a 0x1dac7154ecb890e 0x38ae76287ac8ed7))))) (q (q (q (w 0x54c3b78d530f5d 0x354e6e5885a82a7 0x372e44781591071 0x1ce2762c1591061) (w 0x5ac3a14739822e 0x5f20b5c85b105a 0x8841218ecd8132 0xb0c46f82970372)) (q (w 0x1a1c320861d18ae 0x45c1528e170e5e 0x21744318859105a 0x25645044ecf8f52) (w 0x350c3d782a5166e 0x20cc448887d111e 0x3b1676287ac92b3 0x72768cdcb0f69))) (w 0x2b6467e4ed380ea 0xc946a68d7099fb 0x1dab 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700828045351),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,46),(17,116009685147786),(24,1753174),(29,896308694488260742),(32,2535548817783202240660741470543901),(47,940939013525403965817992208413),(55,129207314809039),(60,84565774196361418540225061021830925669907941208350730),(62,134705007132872),(63,71334740848004539675189385),(65,1687610),(74,309514329630138465305336471574),(81,8117414157133615882380),(84,1094502817254269082),(88,133055068405939),(90,703177750965524787600633831443),(95,1117024664419352673),(96,64078972100324597892792456),(100,599232500292500697545736077446),(104,14462634676551925514246),(121,132505044304017),(122,55616380669045303061651592),(127,6789217058629136621704),(132,109411771653779054783848495),(133,1121528814205796553),(135,13577312604388663779376),(137,1121529913046425813),(144,10470252679),(145,14631010459),(146,123709286916303),(166,3579078226246335963158),(169,123155504037921),(171,136353804828750),(173,85772108693537),(176,85771571437601),(179,126458468679770),(180,10201341985),(181,1008919575892967457),(190,34458075442046894512341010),(191,194621209362531),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,299613830707999702000601530415),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(207,1013430327111753930),(210,2089335797133173826439968242941962),(211,1324114368224616454),(214,133606435250206),(216,126455112851590),(225,15436406921),(228,1117019157935169569),(229,127008761061545),(231,16712106153),(233,123709823328401),(240,111225787599529900205940815),(241,114363102470279),(242,2150183021712667094620374800023562),(244,11544125578),(260,623988277693590458920372224148),(263,11584825526706122383386),(271,8855473062466562695215),(277,128104984314000),(278,1035911484024561697),(279,16107577488),(280,8154447287109476278470),(282,1139539913509396685),(284,1378164161628233746),(287,133052988022930),(295,517249969341432039186687935647780430217282),(328,9187239741167089385617),(342,136904701452441),(361,127008023109785),(362,14794739153262386675778),(370,12027736546106405347334),(371,309514329630174497402702397472),(377,13577348638134156230704),(379,118211392749703),(388,11419319741546961422224856298497859665496098856992),(391,125732122559049518329413640),(394,569517102945257196904988704902),(398,7674750867052342616200),(403,9298280542513911357651),(404,1013430326641533073),(405,12175328513094859710474),(406,827043686533867342118183862342),(417,1053963823470985419),(419,8634067138824709456076),(424,123708950945937),(425,7711644334306893152404),(426,16644980823),(437,138554573168781),(440,13577348635934797013040),(441,12322906976431257542726),(454,13577312602188029632529),(457,9298276025712023183453),(469,2312407645893552182416986398081030),(477,8855446083207043825808),(484,936828446482432033),(485,284378989985798848779419333305396402693291713761640466),(488,968387733029568659),(503,282280555275770889639756472338),(516,113253992882193),(524,968389382095683719),(526,1094504467595583690),(531,1117019160418656353),(534,1117015867252736089),(535,133605831172243),(537,12987052816778924777545),(542,136905574113449),(547,995415928602190022),(549,1589832797848731696),(565,123314123386407213708361757),(567,981863889644150815),(575,139103053766856),(576,121510733349021),(587,1135030266232520860),(588,12987016787981636993041),(593,1058466873409249419),(594,123709823811791),(595,1121524415823773900),(600,2535581007247682056356713288040480),(605,1013430876330262673),(609,138548129792047),(610,118211795427475),(612,15705358563),(613,16242229475),(614,16242262243),(615,995412079841763528),(617,307042076882487431396084695084),(620,1085494517682217105),(635,19940793260981850029514220887196844084),(636,120410416038027),(638,13282196222757367775272),(644,134156727763129),(647,1135020364116910111),(649,623996742093032377856596467912),(652,139104932921525),(658,119860391796882),(670,13577366650333038387277),(673,277331515939597768003812868140),(674,123705595469969),(675,123159127916640),(681,14430027943),(684,1121528812594897041),(686,76473745650166568704188588),(690,16309215379),(696,129206173704365),(698,29319845736439718850330655),(701,8892393620597372199057),(703,1121529914053189863),(704,4612203982417885093917),(707,8892389116998885998797),(710,10883876259756947619846),(713,16443400371),(719,2515266397298923014271456770277404),(720,1139547611097555113),(723,13724918087124272185396),(729,12148105354),(733,1139545409590984885),(742,1751966233396035670),(744,66497856824778177679360139),(745,470970237928200221631537325737655631298570),(748,911220587444230069240163860512),(750,14020088509750865256508),(751,70124486732194071539032209),(766,9335137990317962666160),(772,14351864145614343323654),(773,1035945575932575878),(774,14499438098204019736582),(775,14228717645),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3023169),(781,3514655),(782,3547451),(783,1121528813870096557),(784,3318025),(785,1139544310817661106),(787,85767208951836),(788,9335174031210683146397),(789,3449113),(790,3547417),(792,3416349),(793,13577925135720099184688),(794,3547421),(795,12765561280206010277917),(799,9335151509361906786461),(800,3547423),(801,14499591230488700059682),(802,14647165183078376472610),(803,14794739135668052885538),(804,14499591248083033849922),(805,1765477032278147158),(806,139104933011640),(807,50180425894263872336332128754988285986),(808,1687616),(809,155186539809360769894013406616960666820642),(810,3350823),(811,1085496717980852429),(812,19647258394225192691089440),(814,3481903),(816,3547439),(817,74957828291418468139728920),(818,3219763),(820,4427745561524495081490),(822,3383611),(823,3416379),(826,1711498158918041660),(829,80273610948675),(835,3547457),(836,3219811),(837,2028448957264014187361744988487686),(838,1819520227806593110),(839,14647165200672710262850),(840,1837534626316075094),(841,14942313105852063088706),(842,15052993570294320398402),(843,9298244509318241714379),(844,3318087),(845,1139544311555875029),(846,3219787),(847,1117019161760940129),(848,76171477315286115515269330),(851,123709286899910),(853,3481935),(854,2434178864865468816020628893401122),(856,282280555275775397087943393298),(857,594281949061138231189198823454),(858,80273610948709),(859,131951059927087),(860,3383639),(861,3449175),(866,16712106135),(867,27808651527885493341773846),(869,1121528814205984976),(871,80273610948638),(874,604188190048932854540650750137),(876,129206509478033),(877,1035908187906162790),(879,1089951383434608754),(881,1134986279256449055),(885,1121529913046376658),(886,34156139382775536758947882),(887,3416427),(888,1562807901146923050),(894,1080944184179867760),(897,36574175408367542557073440),(898,121510196502728),(901,761196308224721041),(903,297140974714950986839901093940),(905,810742502202245148),(906,1116972981198831736),(907,1053922586415644778),(908,26296350451642499535708185),(909,932356187030601873),(910,12684976266),(911,1035946125621264467),(912,11585483105583132950578),(913,139104530219189),(915,702640709861367836),(916,127008761307271),(920,1080987619922919581),(922,702640711069343775),(924,264946977058590268120166260767),(925,1085494517682217095),(930,136353804320784),(935,128652524994607),(943,684627416971264024),(949,76170591772482038329360528),(959,11585118278274758623261),(960,122407096840666035289055259),(965,126458199769116),(975,1099011915446534354),(976,1117024664621293736),(991,1135039612953682121),(992,262466865186225991416331452422),(994,80273610948666),(996,80273610948672),(997,1085489020191482032),(999,927821796849270862),(1000,1089984367172116511),(1001,1117010367413059752),(1003,981864992377716826),(1004,1008886590141939808),(1005,9298212975316300472413),(1007,98968060395688),(1009,114363102503051),(1011,121509995208909),(1013,1013426478351245512),(1015,1116958684795641889),(1017,1134987379708313724),(1018,130306088231117),(1022,133605361377427),(1023,1562782060006162458),(1024,118211594543305),(1025,1058460275534569670),(1026,1094495120404373705),(1027,309514329630138468605683433504),(1028,94909679945346522674585626),(1030,1139544860908748956),(1031,8929264587998345420939),(1035,963853889651286074),(1067,8486186877131357364311),(1077,136354073329754),(1079,2170378777931900061016850704842769),(1080,86446682568575984750870560),(1081,128658297241706),(1084,1121528812259319953),(1085,9298122867041077305433),(1108,14429675667),(1120,133605361377478),(1121,13429788191944845393964),(1122,131951059410991),(1123,12322934001327489499206),(1124,827018908498896205596313862214),(1125,13893189833),(1126,16644882646),(1127,74962330121229603585056975),(1128,126453501706287),(1129,3383583),(1130,2629919),(1131,1445673074652561430),(1132,74962367019223544285446278),(1133,6494033124652764766344),(1134,871584749913088801011032358944),(1135,10551947470165694996502),(1136,86447346669357241903620118),(1137,132505379938511),(1138,1008859099196284955),(1139,1094503917638443206),(1140,128106997817542),(1141,3383599),(1142,12986944725439260139551),(1143,1035947767907999771),(1144,113259898593304),(1145,1094495670428213395),(1146,4361089476116740491671397369905183),(1147,1080943081916342302),(1148,1085496716705276043),(1149,1080977167783157791),(1150,1058466873409683663),(1151,1094495670428688586),(1152,1094503917571096746),(1153,113813212455110),(1154,139104597278781),(1155,116562259992721),(1156,954876934080757899),(1157,13893156945),(1158,11806425149669892284448),(1159,8855139778499468304443),(1160,13960339527),(1161,15436791929),(1162,132505849684173),(1163,14020088505352482938909),(1164,120410416398475),(1165,1000285777286411091199117246489),(1166,15033565217),(1167,123708951281809),(1168,1058470721632542810),(1169,1139539912234213546),(1170,1135043461982617785),(1171,98967590625448),(1172,118211527385238),(1173,126458467917914),(1174,139104596893867),(1175,2629947),(1176,1089950282311655455),(1177,20771479611373918284407259527203119136),(1178,1139543212648366288),(1179,1139547611231568050),(1180,3121505),(1181,132506252337312),(1182,689133765377704022),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,29319845686888028321480733),(1187,132506252288160),(1188,29319845686869884500394006),(1189,3121473),(1190,37783211921949165393018909),(1191,8929215044004330725581),(1192,3383643),(1193,2892123),(1194,2842939),(1195,1292566082363932698),(1196,4868357728522676066361613405093947),(1197,1013431426891784399),(1198,139103322103968),(1199,16644980966),(1200,139103322218696),(1201,986402681496584331),(1202,29319845722916825407553568),(1203,1013426478417297472),(1204,1414228693312036890),(1205,138555109851260),(1206,3023135),(1207,2892119),(1208,3416445),(1209,297135834677140163880982691864),(1210,136354475982944),(1211,14315123807345938333762),(1212,16644751418),(1213,16644751390),(1214,14698602643),(1215,1139543212446843085),(1216,16242098240),(1217,1139547611231699122),(1218,1094504467595583658),(1219,3383631),(1220,29319698112943136233275424),(1221,3416411),(1222,1139547611097473208),(1223,127008023118031),(1224,118211460325577),(1225,139104933011688),(1226,136905573703833),(1227,1139543210634641553),(1228,309517654212968340240143351840),(1229,990912328639307915),(1230,1134992872366907451),(1231,1035913683047817277),(1232,1089956879381569597),(1233,136905573589143),(1234,11806208973589243494429),(1235,309519165923712737481087778833),(1236,596757225119548087985425981574),(1237,118211795402899),(1238,16242098279),(1239,126454307012635),(1240,3481969),(1241,2028466291749516060052333485178886),(1242,4464548965583463874585),(1243,1135030266030686301),(1244,129206173802669),(1245,3383659),(1246,127007553347719),(1247,4746623626894720546501979783012378),(1248,11806208971939372072977),(1249,139104060145757),(1250,118211460325511),(1251,37783211921949166198521888),(1252,3121515),(1253,8302003221998886633617),(1254,2028404384168011861222355525255174),(1255,37783101309053563100954672),(1256,114363102060679),(1257,19647258443769736394440730),(1258,1445688469694529562),(1259,136347495784491),(1260,1121523315976560841),(1261,132505379922122),(1262,3121467),(1263,11584848044703789326362),(1264,129207784136843),(1265,120410416431258),(1266,129207314800838),(1267,1139543212648317098),(1268,1139544862318485724),(1269,1139531116342493384),(1270,123154966773807),(1271,3481963),(1272,32644945066126123295170586),(1273,139104060407989),(1274,139104932503705),(1275,1103514963975757970),(1276,132505044328646),(1277,139102986403949),(1278,1121528812326559913),(1279,79169132552223),(1280,132506252443855),(1281,1058466323049865370),(1282,9664200751),(1283,1080943079768596527),(1284,14020088508102268911676),(1285,16712106089),(1286,127007553347785),(1287,127008694198473),(1288,118211393167510),(1289,1094495120404332698),(1290,13577366650333239574576),(1291,127008023109834),(1292,968390482010407111),(1293,123709890977992),(1294,282270278151781429998077952006),(1295,1058469622188753101),(1296,702630265642000443),(1297,1085485721589465289),(1298,9150670557827942711496),(1299,103915929870492),(1300,968389382498336903),(1301,116562259968199),(1302,130306826453197),(1303,58828167438379),(1304,76473745663672971553325268),(1305,76171514204273412018962632),(1306,114363102093451),(1307,16980582581),(1308,16711614569),(1309,16710967353),(1310,1121530463741853896),(1311,132506252378321),(1312,15101173920),(1313,1445717610041507888),(1314,212945635287595744712930181126),(1315,113812742299787),(1316,279807093454708262015361998880),(1317,133605361377430),(1318,133605831188693),(1319,132505379938449),(1320,1058466322915647686),(1321,1085466478256726161),(1322,1135026959375114270),(1323,123615100291544634567647238),(1324,131955220676655),(1325,7896134288640320413774),(1326,3367548648892260790728930442054176270729756678),(1327,10551929440923711389721),(1328,27808651491856696322809878),(1329,127007620407462),(1330,1099011915513651410),(1331,9003105606939157643476),(1332,11806479192865420607517),(1333,86441553675596823252877329),(1334,9298244509318241820880),(1335,309519165923766794971811274812),(1336,73752592532275843088703636),(1337,13356005721448725102666),(1338,109413823348873),(1339,1121528813870252208),(1340,684613670324084766),(1341,5050916748228279694518374927654944),(1342,29319698112917294823981078),(1343,10551803340134145040406),(1344,1121531012893655225),(1345,64987548258139110620332170),(1346,86445796863649464919375904),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,13960339531),(1350,29319845736440270149648410),(1351,1080981022584717456),(1352,133605830336563),(1353,16711852213),(1354,1139539913509298381),(1355,13577312604388663763017),(1356,76171514199766512648708300),(1357,1139540462862180509),(1358,14430126259),(1359,132506655146153),(1360,12987052816778052313120),(1361,120960977616923),(1362,1139544862318100653),(1363,34155991763778153507848224),(1364,1121529912308179154),(1365,76473708761179823500034248),(1366,11585118263981107462170),(1367,7343049349592778218679346689310730),(1368,9298244509318174744777),(1369,13892198475),(1370,15101296721),(1371,114859759342597481028821024),(1372,309517654397557380915957006361),(1373,37783396411922745173434400),(1374,132506252337354),(1375,1121530463809020113),(1376,130306356682952),(1377,117269494144196338226946082),(1378,37781330205425513064038426),(1379,122407096840658888262115334),(1380,123709018022033),(1381,11585037196439035723823),(1382,11584848044704326213661),(1383,109411771653769707727052827),(1384,1085494518890553551),(1385,14430126215),(1386,1022604971449958754996294475818),(1387,16712106137),(1388,123709890822301),(1389,37783396483989137116569680),(1390,123709018407069),(1391,16712097973),(1392,127008023134343),(1393,2974049),(1394,1035946125889749192),(1395,129206576603341),(1396,1562802403186180128),(1397,133597307232307),(1398,16712007849),(1399,111225344855148633803726895),(1400,15906644173),(1401,130307229122760),(1402,136904701657257),(1403,240188176272891670370858786847),(1404,6368958896100940945220405467365416),(1405,29319808829428677921341469),(1406,73450914556265487358607560),(1407,127008023134415),(1408,34156139261156903793066016),(1409,120410483581133),(1410,136905574195431),(1411,1089990971021205705),(1412,61357597517900201402712124),(1413,11806208973589042167833),(1414,129206576603275),(1415,136905506963637),(1416,16712106163),(1417,133605830058035),(1418,8560329705974331457736),(1419,127558852665479),(1420,1099011915513651385),(1421,133605831123122),(1422,1139547611231781084),(1423,11142761224169368928294),(1424,1855536378965262368),(1425,8966104026352293486731),(1426,122105197422654854925770786),(1427,8377412663988104845261813752225818),(1428,1058456975791521948),(1429,1292583126337929242),(1430,1058469621718966472),(1431,94904624852840169098043423),(1432,1139539913106366621),(1433,136905506832565),(1434,9298140877039728304144),(1435,12765561280205473407007),(1436,9298276039463033012434),(1437,4237577169922119083631047376055497164277121058),(1438,309519165813032273038830600224),(1439,309514329630138468605683425297),(1440,132506923425997),(1441,129206643695786),(1442,120960977551507),(1443,15101239342),(1444,3514715),(1445,16711999657),(1446,981870487184056384),(1447,9298239962829606625341),(1448,8707921672962785788108),(1449,1139544860908757149),(1450,76473524289237686672859340),(1451,1139544312227045589),(1452,297137347494716228791800496162),(1453,8855419025868774957083),(1454,123617277192009961460531234),(1455,9298244509318241714380),(1456,1121528814004502732),(1457,1139547611030405333),(1458,123709823754443),(1459,15101173963),(1460,1418702609883824188),(1461,9335151511563212128460),(1462,1080992560945946667),(1463,4612172457219889520669),(1464,1121529914053157077),(1465,1094501717474189519),(1466,96718677800160054363815961),(1467,134704336044232),(1468,127558852591785),(1469,13824901167),(1470,79168729899039),(1471,113253590360095),(1472,139102986313901),(1473,1032515441575152628765896966170),(1474,8377239354492949303023205873852442),(1475,1094498419207758029),(1476,76171514199766513923891408),(1477,76171292834334579537576138),(1478,76473450461721297466007696),(1479,1139543210836074669),(1480,1040448076048335047),(1481,1139531116342476954),(1482,1878069771875614780),(1483,1094498968359346327),(1484,1855613346994094172),(1485,1950094376806318112),(1486,74054491540395679445123098),(1487,1445724207648047164),(1488,1135044011537268957),(1489,9298240006267967611082),(1490,9335174027361318961352),(1491,14430126265),(1492,76171182131347190535807180),(1493,27808651527870649867649046),(1494,4612208486017445355549),(1495,8486466158589753491590),(1496,121509928083658),(1497,118211393175753),(1498,1292568831210225696),(1499,7600743148397011410975),(1500,48663876447975390342250552),(1501,9187573052624927908041),(1502,19647258443765338347929626),(1503,14429634643),(1504,76473745650166570851860680),(1505,98416425255046),(1506,127008023060503),(1507,1094498968963571890),(1508,1040449725651370188),(1509,968389380619190406),(1510,9187573055373639852232),(1511,2535581007851665260734022372622370),(1512,1445724207648178236),(1513,13577366650333239771216),(1514,940931153109499728499986358304),(1515,118211594363047),(1516,136905574121529),(1517,34155991687204313848217632),(1518,12765709898993713274909),(1519,1139543212648267957),(1520,6789122481387425939603),(1521,129207784521866),(1522,1040455773166624934),(1523,1103511116020621519),(1524,1062978719844114637),(1525,8966203116541158547657),(1526,14020088509751939129436),(1527,1040449725651321031),(1528,76473561110659443088392348),(1529,309519165923789295375412863002),(1530,12765628834750780817487),(1531,1932097572630626384),(1532,139103053611165),(1533,8043708243427744768027),(1534,37783396411922745173442592),(1535,129357461045743320324898842),(1536,37783396411922195417620512),(1537,16712007833),(1538,1089990971021230278),(1539,1089998118048161993),(1540,1085494518957662409),(1541,76473708761179823701393615),(1542,1121523315976626377),(1543,14430027929),(1544,127008023060633),(1545,1049465171444646094),(1546,127008023060630),(1547,136905372786872),(1548,1058470172011749515),(1549,132506990485703),(1550,8892262983769364078737),(1551,76171292771278136769462476),(1552,133605092925590),(1553,127008761258150),(1554,127008023109782),(1555,1135043461982617789),(1556,73450951463264434129682638),(1557,127008022642823),(1558,118210990096519),(1559,9335137998014275797193),(1560,63475173277808086433841299),(1561,73148683047312037466767567),(1562,96718677800186443045756969),(1563,8929233021562488823895),(1564,1630414672719790122),(1565,986399382491603098),(1566,15503908999),(1567,11806479192865622130720),(1568,128107534688406),(1569,96718677547955175890878481),(1570,9298280542513911357661),(1571,1135044011537342665),(1572,1089990971021189321),(1573,1040445877025063113),(1574,8265136760399987286172),(1575,1139543212648317117),(1576,1089992620221554834),(1577,1139539913106604205),(1578,1085484072322039943),(1579,11806479192865622065184),(1580,136905372786914),(1581,132506252353583),(1582,1121528813870399654),(1583,128107064975561),(1584,1013431426086076573),(1585,123708950970525),(1586,1049465171377447046),(1587,129207784546474),(1588,9664323631),(1589,113259361976367),(1590,13825605679),(1591,7674773372952831393839),(1592,123159127523375),(1593,1121528814205788361),(1594,113260167282715),(1595,131951865233435),(1596,1085496717980573866),(1597,1687696),(1598,5302124591),(1599,13824950319),(1600,1089970077414260850),(1601,98967590600762),(1602,133055739748507),(1603,98967590600734),(1604,98967590600768),(1605,132505379922118),(1606,1040445323644903559),(1607,1094503917571063974),(1608,1094503917638443174),(1609,995415378779332754),(1610,7416311777694326096007),(1611,9298172442926029996188),(1612,9150287705671201398812),(1613,1085495068646342832),(1614,76472675437228434505547921),(1615,134702188298408),(1616,133605092409491),(1617,981897978128842799),(1618,9298172442926768193692),(1619,1139547611231781052),(1620,9187582064221826457807),(1621,2957607),(1622,126039408962314107372666940),(1623,127008760971369),(1624,1135028616763613340),(1625,1053911039865626654),(1626,133605092925619),(1627,123709286916241),(1628,133605831139541),(1629,1139540462124204220),(1630,990912328102027403),(1631,129208119345182),(1632,13825605662),(1633,130304208887976),(1634,117660160565278),(1635,12987016787981905813536),(1636,1094498969366208720),(1637,1085466478122246174),(1638,7416311777694326096017),(1639,1121528814205984944),(1640,111610900471954),(1641,132506252443860),(1642,16712081577),(1643,139104932765865),(1644,1139547606466494494),(1645,1139547611097038878),(1646,14362140702),(1647,981843547941068830),(1648,12765628834750780792858),(1649,1139544312159985845),(1650,599232500292500700848365093064),(1651,14631002247),(1652,61057137229684885674885254),(1653,15771574302),(1654,1053962173465305226),(1655,1121514518809747640),(1656,66498483964537087903039633),(1657,9298276039463032750258),(1658,15435751482),(1659,37783211921949165929889821),(1660,129207314800794),(1661,120410483581067),(1662,41875550224953675014725739844515397691),(1663,7674773372954173603887),(1664,9150666051479267508390),(1665,139104932765880),(1666,76171477256729967127699488),(1667,4787193425973211725245748555784332),(1668,129207314800841),(1669,9298240006262598221958),(1670,8966131047950527881366),(1671,8634085101539662078048),(1672,1058472370632253579),(1673,12765628834200420999194),(1674,13355924648408021327914),(1675,1562817797959680060),(1676,37783211917454912755327005),(1677,128103306305670),(1678,124806650757288),(1679,98967590600871),(1680,9298249016208954138736),(1681,85768417058849),(1682,76171514204273412019036360),(1683,133605361377415),(1684,1044962121572728967),(1685,136903225057464),(1686,1657454962584387632),(1687,118207633670168),(1688,133606165790750),(1689,127001244287006),(1690,136904432885932),(1691,9298262528113656627335),(1692,1094495120404078731),(1693,66196547657538609962229900),(1694,927840490828922958),(1695,981870484633411611),(1696,1139547611231748280),(1697,8265123242997524987979),(1698,264946977058585753522872246294),(1699,1089984369185931311),(1700,14430126103),(1701,1008905284121591904),(1702,85768014356507),(1703,702611573541429275),(1704,117657945194519),(1705,123159127375905),(1706,1035926881885814886),(1707,1053921481601703979),(1708,55617266144289887205113992),(1709,133050571571247),(1710,1032515439619671655611617468447),(1711,1085495067438088337),(1712,1094502817254269129),(1713,1094495120404390089),(1714,1008919572671488031),(1715,11806425149670160719904),(1716,1621361843598065703),(1717,41875225666782005104206695762565955729),(1718,9187519004480322003148),(1719,109412398870107956040917039),(1720,27808651491857247890653210),(1721,111234457600773039487164461),(1722,8080601732130087682126),(1723,6936696433977169379421),(1724,136355146301483),(1725,1085494517749383337),(1726,122408351372412926619615298),(1727,123315045737123898500644930),(1728,91284746525813397331984424),(1729,111234162421339913628229664),(1730,136355683876942),(1731,7674566196924947456136),(1732,702640713217089569),(1733,106390084321065885076029457),(1734,1058466873409659027),(1735,16644980950),(1736,8671010170966411698327),(1737,1085496717511090321),(1738,117570471193471488694116358),(1739,1085496717913841871),(1740,1121530463808970936),(1741,689133765377703966),(1742,1053967118582825098),(1743,1085496717511073962),(1744,123708950970513),(1745,123705796829329),(1746,136905506594969),(1747,1085487920612253835),(1748,9187573055923462742223),(1749,8855491110951476633678),(1750,15101198369),(1751,8966135553199758000274),(1752,9187573055923462873297),(1753,123709286514833),(1754,871584749912701461206173081632),(1755,16242229462),(1756,1085484072322023622),(1757,12765583798204147130397),(1758,139102986346675),(1759,1139547611231649980),(1760,133605831139475),(1761,16644882462),(1762,7859141725703172726934),(1763,626446022704158281875865084041),(1764,10469777441),(1765,1053965465220816927),(1766,16616688732437931716369072554770653190),(1767,136905372786841),(1768,9335174032310597722319),(1769,103916265373852),(1770,1562817797959811164),(1771,98967926169768),(1772,1139544860841803964),(1773,14942159963120948469778),(1774,1139544311153205436),(1775,133605830647955),(1776,1117010364996116511),(1777,1139543212648169648),(1778,128105185681579),(1779,128649974636591),(1780,8458542304514273450104985848602655),(1781,126450682945583),(1782,119852807872559),(1783,73450582451812417672675496),(1784,86446239810629487265308694),(1785,8670987648569691422859),(1786,104576031414278396255363103),(1787,8966099522201434030248),(1788,128658296430698),(1789,10551974491763392094230),(1790,138548129792079),(1791,136353804419100),(1792,83569393541151),(1793,981883686357368922),(1794,1116976276310319127),(1795,136355549724784),(1796,1094503917571096749),(1797,136354878718048),(1798,94909827478717237681414170),(1799,9298086840441269624910),(1800,8744693536429454794888),(1801,981897974504611871),(1802,381160117260342301880228378392609048100870),(1803,940910601039015841510602686524),(1804,1058470171944542346),(1805,74961075593972016821092472),(1806,76473745663672969002844328),(1807,1035941170838364191),(1808,127007485648977),(1809,86445796863591736867545110),(1810,8523418197380820164758),(1811,1135026961186545691),(1812,1085494518219399313),(1813,119856431841359),(1814,16644882490),(1815,86446239531406310368337942),(1816,124808999395466),(1817,16242229369),(1818,131956831314032),(1819,8117553796212875042955),(1820,136349106462736),(1821,136355683368976),(1822,623996741465491738095792685087),(1823,1135035757279698987),(1824,133056343687246),(1825,126457193234599),(1826,1117010369156866079),(1827,86446239585456102966550550),(1828,8670987639219748421766),(1829,14362239006),(1830,8855401009271242760281),(1831,940906974040123966614305194044),(1832,131956832125040),(1833,136354878668890),(1834,136355146186855),(1835,53198934889711963091337350),(1836,136353804320815),(1837,86441406101644783734988825),(1838,16242098206),(1839,9298140883638609731611),(1840,279806791223248854758038175773),(1841,1080949682677350433),(1842,10551803339584254976022),(1843,76170628625404248292188191),(1844,86447051503457458941984800),(1845,1080977167783026705),(1846,1080943082922958879),(1847,8523409190181699584150),(1848,136347495555103),(1849,136353267253279),(1850,8634067138824709456011),(1851,119857236893723),(1852,86446682307337513307734038),(1853,7859263322892843270280),(1854,67707520536671003989860488),(1855,1094496219781808306),(1856,995411530085949640),(1857,114363102224523),(1858,15436030016),(1859,626463856500058601536774873227),(1860,986399382491603083),(1861,131956831363184),(1862,138553901154425),(1863,1139531116342124698),(1864,126450683093025),(1865,299615645240530850851462701088),(1866,657601420891791393),(1867,104876713198547079537098778),(1868,36573585126059735993524249),(1869,990912328505090187),(1870,13577312604388730609711),(1871,127558852731078),(1872,127558852731081),(1873,132506655056073),(1874,8117553796213143863435),(1875,129758144315435),(1876,34155991687204313848086545),(1877,76473524289237686672826575),(1878,9335147004664445804751),(1879,8966104026352964985036),(1880,623996742166846378499186073800),(1881,8966171583096624423118),(1882,8966158071747718054092),(1883,75264487703579776154984648),(1884,8634058125027982229642),(1885,118211594559689),(1886,73450877631245545411035336),(1887,76473450479738995181469900),(1888,69291121041790809157195973726378098714),(1889,284378989985798848779419333305396402693296112412147744),(1890,119853277724705),(1891,12765561280206010277919),(1892,136354878570574),(1893,5111763977949618977831563566489659),(1894,34458075442046894512341015),(1895,343044507442803170023179933139313761935392),(1896,128657893703713),(1897,647199),(1898,386269634417324117662334672938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e143b281470f49 0x3b5e0ef801c828f 0x5443ac4ed99ae2 0x4341558d709db7) (w 0x20ec1c484b09dbb 0x14ec3564edf85ce 0x6e43f2889b07da 0x30fc50485dd0bee)) (q (w 0x2b3a1f6c2a5156e 0xfb441d8a090a66 0x3384192843f1dbe 0x26ec4a886dd0d0e) (w 0x12ac36989710da2 0x20c41528e4e87db 0x2fde5fb872c9c9f 0x3b7e4428e4f0712))) (q (q (w 0x3b3e4348d531d9d 0xfb459b8c010f49 0x12ac3688951064a 0xa6404d83ca9dc3) (w 0x45c46f8ec7054a 0x3b843da87e11072 0x190430e895112e2 0x1b7436886d30d0e)) (q (w 0x2fdc50443cb8956 0xa940ac87b70712 0x2cdc4a984a897ef 0x2fdc41d87a50712) (w 0x3b7c1e58ed1064a 0x37d43db43cb893e 0x2b3c6704953910a 0x2b3e4dd8951064a)))) (q (q (q (w 0x131c1b38a4d0935 0x16745c24bf79852 0xaac61f89c70cfa 0xef42ea8d189beb) (w 0xa043b480db0836 0x1c7c68c4ee190ce 0x179c2f5859d09fe 0x52c6fa82771dc2)) (q (w 0x1ea43c48bfb105a 0x3b5238fc86910b2 0xa946f38df583be 0x32c438f8ed5803a) (w 0x37d400e4ee188ae 0x20e43c282ab1beb 0x115c658871f1dc2 0x3b8476987ac9dc3))) (q (q (w 0x3b8622b8cb10e3e 0x115c459899d1be9 0x1c7c770888b1082 0x347238fccb108ae) (w 0x163c0fd85e7050e 0x14a429685770a1a 0x2bc41ad8587144a 0xfe4652849b0966)) (q (w 0x32c438f8bf715ca 0x5c4635801c8937 0x42a38fcad9128e 0x19fc6e189710cea) (w 0x19d615287371886 0x19d24b4c9691705 0x745f58c7d00ea 0x5142438a3f08ae))))) (q (q (q (q (w 0x37f456c894702e2 0x2b644a381710e3e 0xc2224dc49b1d96 0xb6424946759802) (w 0x2bac21f471f85ae 0xc940ef8acb0a46 0x2bae4dd89510cda 0x2bac447884d0ce9)) (q (w 0x19fc4b885f509aa 0xa942be8c570cfa 0x2bc62d68b048ceb 0x15dc2b981fb0455) (w 0x1c1424983670a5a 0x219a0fdc71f07f2 0x1eea115c85b17fa 0x8aa5f5c7af1802))) (q (q (w 0x741528beb00ea 0x2e2622b8b890457 0xd842498b710455 0x8ae24d84571712) (w 0x2b7c00e86751a79 0x28941098229044e 0x124c1b083670aee 0x115c11584c9149a)) (q (w 0x31ec24d871f0ac6 0x45c74b8ec68457 0x2e2676988588ceb 0x19441158c018f5a) (w 0x1a4c59286528457 0x10cc2ea85a30b4a 0x167429c8b050f76 0x1b4439285f50bee)))) (q (q (q (w 0x1e743da801d15d6 0x115c3d787b10f4e 0x126c1158d530afa 0x3b62219c4d7054a) (w 0x115c6e58117064a 0x28945878cca8b47 0x124c1b083670aee 0x168c21984c9149a)) (q (w 0x8ac6a98c7b0e3e 0xbfa219c2a50936 0x8620f80fd0042 0x21f2219c4330ca1) (w 0x8ac21985a39d8a 0xd9c60f422b8936 0x1b4a219cc29098e 0x201c2568213195a))) (q (q (w 0x1ebc3d487370716 0x1874404438b854a 0x124c39783f907fe 0x115c29883670bee) (w 0x19fc33689688b4b 0x84c62b88098cfa 0xe2c08b85a50aee 0xe2e15284570ed6)) (q (w 0x15dc286854d190d 0x9dc61f49698af2 0x1b741ff86870bce 0xe041b084ad0926) (w 0x2fac56f8ccb12d2 0xe2e1c584570f5e 0x124c575c3f915c9 0x2fae7698ec8964b)))))) (q (q (q (q (q (w 0x216c42e88430611 0x158c1098ed3003a 0xa5c4978c3e8613 0x16642f3823304ee) (w 0xd8424983f907fe 0x2fac2e783090aee 0x15f41c581170b4a 0xa9424d822b0866)) (q (w 0xe2e56f8cca8613 0x2b7c249836112d1 0x370c1c58ae507f2 0x247411584330e3e) (w 0x821c5c49b0612 0x170c44a828d01b6 0x5640a8888d0ede 0x1c7c18481450716))) (q (q (w 0x8624d822b0866 0x1942184ced31059 0x7ec57240218042 0x8ac219871f0ed6) (w 0x89c70141fb8936 0xd843e5438b8452 0x2b7c1c58b250b4b 0xa945fe888903f6)) (q (w 0x8443e88311d8a 0x8ac219871f08ae 0x1ffc76340218936 0x15c42d241fb822e) (w 0x3b4c3de422b86b6 0x385a010c02110d2 0x2f221c5c82d054a 0x122c1528a6f077a)))) (q (q (q (w 0x1edc3d287b5090e 0x8422b87a90d66 0xffc12085be8937 0x2841de859902fa) (w 0xa5c76381db0466 0x18744a88c350532 0xa9439787250d0e 0x218441688670716)) (q (w 0x15f422b885d10c6 0x8424d8ed3022e 0xa5c54885f48483 0x16fe742883e8937) (w 0x1874392849b054a 0x45c76386cd12a2 0x293459c83bd1b86 0x90622b82410992))) (q (q (w 0x34fc3c689bf0039 0x1db40a88b748ed7 0x2b64177841f01b6 0x170c44087ad0ed6) (w 0x393c444872f0d0e 0x115c12088851062 0x15f476742418042 0x261c16f83728ed7)) (q (w 0x28241de8725082e 0x2b6a3e5c38914de 0x1edc3dd85330712 0x1b4c6da47ff8f6a) (w 0x1ffc6ae815917fa 0xa943b589590796 0x1dae22b857d080a 0xe242998adb0795))))) (q (q (q (q (w 0x20cc41d883f1072 0x115c202876b105a 0x175c0f0476b8afa 0x220c76f872b1362) (w 0x21644428e4f1112 0x115c120876b10fa 0xef458442418042 0x1dae1d784bc8baf)) (q (w 0x52c68c85d5187d 0x18dc3668ceb0d0e 0x2b943c88837077a 0x170c22b8cb117ee) (w 0x14c42eb45d58482 0x30a435085d79716 0x115c41d88a5054a 0x30a42eb8bc88fff))) (q (q (w 0x8b446f45d788ae 0xef420d80c501b6 0x1c9432089510882 0x212c44c8b3b0e5e) (w 0x202441b81170fba 0x2b641818ceb022e 0x122c3ff84570bae 0x9042e185d5090e)) (q (w 0x9c4679422d8042 0x1584611841f033a 0x2b6461484c705de 0x122c11682a5106e) (w 0x8412085c30baa 0x6e40728662845b 0x4ac62b8ab70a7e 0x52c48b8e47187e)))) (q (q (q (w 0x1eec32086350e4a 0x202431b86cd12a2 0x1e64572810d077a 0x90422b8cb117ee) (w 0x20fc1528021116e 0x186c46f40e5845a 0x1de414b81510ce6 0x166406280db0466)) (q (w 0x3b322eac1170836 0x30fc62b88df0372 0x1d542a287788baf 0x91c2eb815502a2) (w 0x1b34320861d052e 0x16742ea83bd1d8e 0x45c404889f0afa 0x2c9a2eac457054a))) (q (q (w 0x17d439787250c3a 0x115c298853f0baa 0x1de229fc117054a 0x31406d88df02a2) (w 0x254422083bd0836 0x17dc39787250c82 0x3943dd81170a7e 0x8b445b883f054a)) (q (w 0x396120802108ae 0x170c4468e911a09 0x5643698cc6845b 0x22dc41f87bb1aba) (w 0x10cc116889510ce 0x904010845701ca 0x81c0458ca281cb 0x239c18d8317003a))))))) (q (q (q (q (q (q (w 0xd9c1b582ef0ac2 0x170c4408c291d62 0x90407288891242 0x129c2f140e58042) (w 0x30fa116c4870916 0x90613b83171b5a 0x175a1b5c58f1745 0x1c8414c824503e2)) (q (w 0x18d430e812b025a 0x1e24397814b0c82 0x3534359885d0716 0xa944048ed5054a) (w 0x32c45fb8d4d19fa 0x7c6010857d08ae 0x1414177858f09c9 0x122c1168ad91792))) (q (q (w 0x3940f88487045b 0x9161868b5883e3 0x3b0414c8ec3052d 0x331c36e86d30c3a) (w 0x1ac2253ccc71272 0x10fc256853f870e 0x19f43428951127e 0x2adc0dc86ac8bab)) (q (w 0xfc42ea8c3f18ae 0x14e429d832507da 0x14fa29cc5f70bea 0x10fc25683e90706) (w 0x1c943968951127e 0xfb619283ed0a72 0x12a40f081bd0489 0xe2436886ff142a)))) (q (q (q (w 0x20e44198533159e 0xaa43e3882d1076 0xa5a0dec2a5054e 0x237c1f6861d0132) (w 0x35740ac86cd0c72 0x226c3db8953022e 0x1f2c41d857d0fca 0x20242534245880a)) (q (w 0x20e43da811702b2 0x9142be87e1115a 0x6f44ac8ecf048b 0x101426b81f10866) (w 0x173c010857d08ae 0xc7c1b541bd81ca 0x345c76341f1887e 0x2b9451e83bd0b3a))) (q (q (w 0xfb622b8cb10d66 0x254414b8b131d8d 0x1cbc39281170c3a 0x126a1c5c38b0f52) (w 0x1b344a8861d0e4a 0x1edc4a981170937 0x106c5cb8cee894f 0x129e53784a68953)) (q (w 0x1ed408b849b1d8d 0xe2c25483bd094e 0x115c26483ed15b2 0xe2e07281bd0042) (w 0x28f41de859d1a31 0xfb6658878915ca 0x9062f382410bc5 0x3141888dad11bd))))) (q (q (q (q (w 0x3b1c1de841b082e 0x1cbc392864112a2 0x90424dc59d0bea 0x45c40483ed15b2) (w 0x8422b882d0f52 0x28f21f6c0e5037a 0x32c46a68ae5173a 0xe3439b44a788ae)) (q (w 0x26c408b81710f6e 0xc5c3418809097a 0x9062f1824109de 0xc4413b8bb90979) (w 0x7c21c6c41719de 0x1c944a8838d077a 0x115c120859d0bea 0x51436341f195b2))) (q (q (w 0x3141de8241897a 0xe366208c13062e 0x1e941c6849b0bc5 0xfb42538ad903e2) (w 0x6f401084570716 0x375467041f181ca 0xc44120438b8a66 0x90620d8417018a)) (q (w 0x1e94120858f16a1 0x9044a88b988483 0x20e45d383bd0882 0x178c2f5859d0716) (w 0x45c2458ad9071a 0x20b441d87a50f0a 0x115c0f882a50556 0x7c60de80e50042)))) (q (q (q (w 0x5b407c81330119 0x39c3a183810ed2 0x12b413b8213018a 0x315c46f84ab1b16) (w 0x202431c86d3187e 0x354c15281171aba 0x216c431882d0f52 0x9144ac40e788ae)) (q (w 0x2b92120c5cf080a 0xffc249835b06d6 0x39c12082458e3e 0x3940de81f1092e) (w 0x39451e84570042 0x840f8871f037a 0xb8c1a5870e8483 0x1ce41c583f10926))) (q (q (w 0x132441c83cb149a 0x20dc415857d08ae 0x45c419883b0712 0x8412242e38f4a) (w 0xa9415382e3147a 0x125c38f80e70482 0x8420281bd03e2 0x37a2073c0e50b9e)) (q (w 0x137c2ca41bd8cde 0x32cc3db41f18bc6 0x91610e801c8483 0x105a171c14518ae) (w 0xfe41ff836b83e2 0x1cbc34382e28717 0x2fdc6528e4f05c7 0x8b4418888508ae)))))) (q (q (q (q (q (w 0x39c07280210716 0x220c12289ce845b 0x8b443e84330712 0x84442885908ae) (w 0x8b60738831054a 0x167465282e30be9 0x115c6588a3d179a 0x20c41528021110a)) (q (w 0xb8e07280e7045a 0xb021c5c1711c55 0x9dc112859d173e 0xc5c69587470bc6) (w 0x2b641c584bd196e 0x39422b82e3090e 0xa94010888510b2 0x2be2072c0e71062))) (q (q (w 0x393c11182211d4e 0x18744b88c57187e 0x12b436e86d30d0e 0x20c4152888510fe) (w 0x1c1424983671d8a 0x15f422b8ae507f2 0x21f41c4871f045a 0x39c442885901ca)) (q (w 0x38fc00e40e58042 0x267445983251ae2 0x222c22b8bf71cbe 0x1b1a073c0e510d2) (w 0x36c3bd87bd02a2 0xbbc1de841f018a 0x121c2458ad91792 0x394445845701ce)))) (q (q (q (w 0x5645748b3681cf 0xe2445983250f7a 0x115c07388970866 0x22e4420888b10d2) (w 0x72073c02101ca 0x1ef40a2822d8cea 0x2b941de83f9194a 0x222c22b8cb1133a)) (q (w 0xb8e07280e71082 0xb8c2438e670f79 0x1ef2171c0e510d2 0x2b941c483bd15ee) (w 0x115c171871f112e 0x22e442088691116 0x86073802101ca 0x2242072c14b1db5))) (q (q (w 0x170c44640e79a1e 0xe2e5fa87b485c7 0x22121c6c5330211 0x29ca1e5c8590712) (w 0x77c4e943ed864a 0x2184151815d0502 0x219c5fd87890ed2 0x170c3cc43f1905a)) (q (w 0x72219c99f0546 0x3b4c6e143f187e2 0x2584751848b9d92 0x1b1c3d444978042) (w 0xa8c6b3449b90b2 0x1df43d287b70d0e 0x353422086c70d9a 0x31424d801d1bda))))) (q (q (q (q (w 0x2f2417783bd083e 0x12a672a88a2894f 0x56a253c4a70915 0x129e25381450ed6) (w 0x122a1d7c3af1591 0x115c24b84a71822 0x12344b084850912 0xa8c6b8448b8042)) (q (w 0x1e3c6a181df021a 0x398441d4497911e 0x19d2253c8390f0a 0x36c00e841b077a) (w 0x1ea46a982a307e2 0x721f8c82d0f12 0x4aa24bc833092e 0xa8c16188f101d2))) (q (q (w 0x1b3464c86870c6a 0x3a66a68441151a 0x137c2fc83610ae5 0x188c2cd8599092a) (w 0x9be20d841704de 0x9bc1de80e918f9 0x115c1f88497003a 0x33043918cca81d3)) (q (w 0x16942b9807509be 0xfe424a836106ce 0x36c137801d083e 0x372422b83f101d2) (w 0x3a66008457092e 0x125416b83611555 0x8407484c90d36 0x176c03c40e98916)))) (q (q (q (w 0xfc1de88f50cea 0x159406d87cf0836 0x26d47648769187a 0x1ea46a988630546) (w 0x1f3441688670f12 0x1dca03cc85b10ba 0x33843c988b11d32 0x9be46e86d112a2)) (q (w 0x22dc15185db0585 0x1a1c3688cc70f2a 0x110454686cd12a2 0x9bc06d841b077a) (w 0x9be6a68497094e 0x20cc3c7814b0f5d 0x9bc03c43f19b92 0x9144a2407987e2))) (q (q (w 0x1e3443e88850712 0x3a403c88591062 0x3b2203cc48b08ae 0x2fe2074cbf91d46) (w 0x3b4c3d7426f9d46 0x9bc03a8dc2892f 0x8403c80e9003a 0x2fe45e28d4481d3)) (q (w 0x115c42d888f0f5e 0x126c5e28bf884df 0x3b1c1c5449b88ae 0x129e60a82dc8717) (w 0x254436888dd01b6 0xef4137849b0716 0x84248848f1792 0x231c452426f88ae)))))))) (q (q (q (q (q (q (q (w 0xb7c46485c3111a 0x314364841f0d56 0x45c1928d4519c2 0x9bc7648dc30952) (w 0x303c3b7426f88ae 0x1ebc5fc815105de 0x30445fc438b9066 0x382a1c5c38b02d2)) (q (w 0x12466e185bf02b2 0x122c010826f0716 0x176203cc0e900f2 0x1b5c34389b1048a) (w 0x3b141c48cc70dba 0x2224418887d110a 0x122c074807910b2 0x3a2c45b407988ae))) (q (q (w 0x2e406a80f681d3 0x107c06286c684df 0x2f24177838b877a 0xd9c34d82dd035a) (w 0x8422b8c29098e 0x2d419083ee8917 0x18c422084430256 0xb0c33e867f12a2)) (q (w 0x1e444cf87710502 0xfba24dc5c31132 0xc84318812b016a 0x3147238a610c72) (w 0xa8c11683bd0836 0x126c44f87790f32 0x36c181857d080a 0x8b41de841b15ca)))) (q (q (q (w 0x370c2df8ec90866 0x1e422b8d4d0916 0x225424582e2816b 0x1e401080b5091a) (w 0xd9c34d8494816b 0x352a190cc29098e 0x308c47381c50e46 0x30a426382ef0aa2)) (q (w 0x154c61143ef8042 0x24ac263848b85de 0x2d4444887d12c2 0x313205ac0790042) (w 0x10cc116449b85ae 0xef472985bf1b86 0x115c190849b15ca 0x2d424f80790042))) (q (q (w 0x131c2458bf8845b 0x306c1c5448b8042 0x30b21c5c549185e 0xe2c444453981be) (w 0x2fe429c80bf084e 0x115c116848b1b86 0x2d605a80790042 0x258418b831111cd)) (q (w 0x382a116c321097a 0x36c0ad432192c2 0x126c25e8cb71252 0x84116832105b2) (w 0x56e05a814500f2 0x22545fc83ef05c5 0x1e4010815b091a 0x56c6e480b482b7))))) (q (q (q (q (w 0x1f7c01c80fe845b 0x5a447381c504c6 0x15442fc8597123a 0x30a426382ef09da) (w 0xb0207fc49f028a 0x7242df4321843a 0x56c1168bf901fe 0x1e60108079016a)) (q (w 0x258405ac5050da9 0x3fe2d485e30c9a 0x24b41b48c3d19d1 0x12545f882570576) (w 0xd0c1b583db07f2 0x3fc09185a90c9a 0x33fa0adc02100f2 0xaec0bb801d0406))) (q (q (w 0x9441b08369051a 0x1a6c2cb849517e2 0x16a4326815b0992 0x3fe010807901fe) (w 0x193407f80b517f1 0x8403c85a90bc6 0x3fe2d48b18816b 0x1e9436682a31735)) (q (w 0x353436384410efa 0xa8c5da8a7e82b7 0x56c418878d0f5a 0x310425e80c5028a) (w 0x178c22b8961062e 0x56e32682770b52 0x2fc438282571651 0x19342d4815b0936)))) (q (q (q (w 0x31020adc3f9077a 0x304c0ad8bf904d2 0x178c32680b501fe 0x8601080790b52) (w 0x216a03cc90f1075 0x4345c240b5892e 0x1d6c0ae877c81ff 0x2102072c14701ca)) (q (w 0x359a0a3c79b0296 0xfe473f415b9296 0x8b64e48a088393 0x21a44308dab0a3d) (w 0x39e073889684a3 0x1a020adc15b1411 0x57c39b43438c56 0x1fbc44a43698efa))) (q (q (w 0xe2e66f87b486d7 0x20a1f7cd1d1c39 0x1cd41b440218042 0x2b945758ce486d3) (w 0x301c56c448b8042 0x126e71e87ba892f 0x320229cc0671015 0x73c2f3860304ae)) (q (w 0x15542ab82dd0b6a 0x14fe50d848a8a77 0x21dc25a8c47188a 0x175e6a3880a8bab) (w 0x14ee2da853b0bfd 0x202a2eccabf0bfd 0xb6429d461d80ea 0x18c62338edc8a77)))))) (q (q (q (q (q (w 0x15da31ac69706f5 0x1cfa2b8c54d0ae2 0x4346b84663829e 0x19d650d84b4821b) (w 0x207c3d987190f21 0xe9c2b78b508d03 0x1a0634087708d57 0x353a31bc9550c6d)) (q (w 0x72359c14311be 0x7dc5ac46c980ce 0x17d236ac56d0ad6 0xfe4737471f8566) (w 0x1cd602c81368e5b 0x12f44b08477160d 0x11e424b47398972 0x10c421a8694892f))) (q (q (w 0x139c5eb8b148ed7 0x333c11385d689cf 0x280427384cd0a9a 0x311c622825b1902) (w 0x17ac5828cd5064e 0x155c36544e789fe 0x33542da8c81147e 0x13fc2738519160a)) (q (w 0x12d4085896089cf 0x26341438c810aae 0x12cc29d410b99aa 0x36dc39c810b147e) (w 0xecc2eb410b89ce 0x2a2c221453b8742 0x3140a186391316 0x1ee40838e810836)))) (q (q (q (w 0x286c0a28797110e 0x12d425e8add08ae 0x42c623853b0baa 0x139c4538db70b96) (w 0x36c1d181748217 0x110e17a8c2506fa 0xfec20d80db02e9 0x42c1cd8125147a)) (q (w 0x258469244e78886 0xba41188c488a77 0x139a118c4b50a76 0x42c22182310746) (w 0x110e33e8c568463 0x13d42798279179d 0x19f42b6856b058e 0x139e31e88d31362))) (q (q (w 0x221c2738a6b1049 0x3741ba86df1c6e 0x34dc20d8417018a 0x2d8c2dc83fb117a) (w 0x4942598a3d07ce 0x1fa442883810736 0x8940b78777028a 0x22d40b88753107a)) (q (w 0x3122259c8a70216 0x139e25a8add08f2 0x178c13b84ef17b5 0x12cc57f83fb0bce) (w 0x8942738381024a 0x8c40b8883d0ea6 0x1ee408588b5028a 0xe6c75b81248463))))) (q (q (q (q (w 0x42c11884b9097a 0x20f413b8ea88463 0x1e5c2f384ef0292 0x1d4c24383ff1742) (w 0xe8c09284b912ba 0x12f408588b50702 0x12ce72d8824890f 0x12cc3bb81731ab5)) (q (w 0x514405867d11a6 0x1ee41188877090e 0x359c00e42318f2e 0x20f44d082310967) (w 0x121c0a2810b116a 0x1b243a9410b8f72 0x121c08581710463 0x743dc87d10f72))) (q (q (w 0x121e30e88648217 0x1ee408585391c75 0x12e4396841a89cf 0xbd43e8453981b6) (w 0x175661288648a77 0x175e03a891f10c9 0x1d42eb82f510c9 0x14e60b985388baf)) (q (w 0x1ee427385d71015 0x42e085895f1b1e 0x139e03a898f10c9 0xa3453a8e111901) (w 0x107c1fd85e7050e 0x3744d545d78836 0x1ce610e883c8e5b 0x22e045806102ed)))) (q (q (q (w 0xfa61f484070d61 0x18f44d88a390ad9 0xcf436f44078286 0x266a358c37b137a) (w 0xb742f389f707fe 0x36dc3588399073e 0x1ce425084068ee7 0x202c0ac8575022e)) (q (w 0x102c449883d104a 0x30dc1468c17116a 0xd542028db70216 0x323436f8773110e) (w 0x30dc1188db7051a 0x1ee4202810b06aa 0x15aa118c7b9090e 0x1b4437f84ad06ae))) (q (q (w 0x5b45f04357871e 0xd5c4698a7f0f2e 0x1c4036860912ee 0x24c3f48851113a) (w 0x305c45a8739104a 0x34c405883d02b2 0x24c40858893051a 0x102c6db82311016)) (q (w 0x10941aa8c370846 0x1ee40858893080a 0x17a414885108463 0xba416e83fb07fa) (w 0x19c03a875310ca 0x173416a84d70696 0x106c20f86c10d86 0x38c14680db0872))))))) (q (q (q (q (q (q (w 0x8c443b8851113a 0xa462e785630f72 0x50a17bc0df05ed 0x25dc3048d95018e) (w 0x28f41fd82dd0696 0x309420f82e9104a 0x1fa4428889d0836 0x42c449883d02b2)) (q (w 0x219403680710eee 0xd5646987b900ea 0x2cf4250ce871179 0x15c0ea821109b6) (w 0x1a4402c833d071e 0x295c3cb888712ee 0x227473288df1b2a 0x1d4c03887e910a2))) (q (q (w 0x21dc03a886500ce 0x56406281430202 0x20940858893107a 0x23ac1aa80dd0dbe) (w 0x1ddc2e7856311a6 0x1ee403a886505ee 0x7dc319435590ee 0x9dc13c827d0322)) (q (w 0xd5c4868d670d26 0x214444e867d0dfe 0x42c449883d0fd2 0x8c4148877706aa) (w 0x224c3dc883d02b2 0xb4c43242918216 0x1c0c21b83890eee 0x21dc148895f1176)))) (q (q (q (w 0x1ee441e81590462 0x107a148c10b1126 0x10dc3bb80db0a76 0x8c443b895f1176) (w 0xb4e08588930f72 0x1b0c1fd860f05a9 0x10e42f3841b0a16 0x38c14680db0bd6)) (q (w 0x142c5bb42d58b9e 0x12b221cc5eb0bce 0xd3622d843f069a 0xf3416e82e90fa1) (w 0x254449f834d110e 0x9dc163867d0d0a 0x20f40ac834b0872 0xef420f810b1126))) (q (q (w 0x369c498434d8836 0x22d4443897d0dbe 0x21dc17b87b90522 0x3b1c412453b8462) (w 0x9d42db80b08c1f 0x17844d440b18bce 0x155c15c860707f6 0x22f405882871902)) (q (w 0x115c22f845d0f2e 0x6c4174853b0c1e 0x254403a886505ee 0xef466a810b1126) (w 0x1a3426b841f0836 0xa4445a834d0d26 0x214444e87b910ee 0x2c616985cf0462))))) (q (q (q (q (w 0x22f42db81eb1901 0x9f45ae85e70c2e 0xb1c162827704f2 0x9d229dc7e9113a) (w 0x19f22c9c5e70b26 0xd3434a853b0162 0x224c3dc883d02b2 0xb4c16a877719aa)) (q (w 0x8c443b8291116a 0x2c644e88510216 0x89c16e85b91901 0xe941bd8e7d0666) (w 0xd363dc807510ca 0x142c2f38cd50216 0x17ac68d89310bd6 0x37c06e86df04d2))) (q (q (w 0xb4c16a87b90162 0x8c443b8291116a 0x1b7a058c89d10a2 0x117c4a2429181ba) (w 0xa4606f829085a7 0x144216ac0971c29 0x31c30a453b9882 0xd54279856c8bc3)) (q (w 0x172c49f86d10e0e 0x2c21aac80b0e72 0xd561aa84af086a 0x181e003800d01c1) (w 0x224c307c1590f71 0x1f42319c83d0216 0x1a463dc880b1abe 0x3204360c287182d)))) (q (q (q (w 0x13fc34882270452 0x104a348cd8f1b6e 0x6441838ddb013e 0x15ac0df81f70daa) (w 0x104a183c249154e 0x1a4c6ed82e50782 0x104a172c0710d32 0x1ac416f88871366)) (q (w 0x9f43bb80d306fa 0xb943748d730322 0x1b41838391071e 0xb140a1824900e2) (w 0x190435c89b1058e 0x1b7436886d70d0e 0x20f43f48851113a 0x1d443287390b8a))) (q (q (w 0x31431987b90462 0xf0608588931016 0x27e1f5809f0d15 0x221a1f5c91110c9) (w 0x44604981110d62 0xa4c34cc1b50421 0x35fc6b982b50322 0x18546ed86770dce)) (q (w 0x4a408880050c1a 0x26c416382c50492 0x1afc35e86870cc2 0x1b404f83eb0826) (w 0x214444e814300e2 0x1ce42e2883d0fd2 0x202c062807510ca 0x12bc1c783910956)))))) (q (q (q (q (q (w 0x18cc3dc82310782 0xad2002c10b1126 0x1ac40ef8887029a 0x84406985ef1186) (w 0x6fc0da87770ad2 0x1be46b9819104fa 0x227417286790dd2 0x21942e287e910a2)) (q (w 0xe4425580c500ea 0x8c41e084af071e 0x1aec08588930f72 0x18f432e89b10c76) (w 0x19f416282c70492 0x202c39c800511a6 0xb12002c83d0c66 0x1ae44d882c7060e))) (q (q (w 0x1b7436886d70d0e 0x141c084af14fa 0x8c434888b50e72 0x21dc4d68db70b8a) (w 0x224c3f48851113a 0x314405883d0216 0x101a002c7b90c66 0x173c135868d158e)) (q (w 0x221c26688cf17ca 0x135c50b833d067e 0x18cc06287e910a2 0x21940388291080a) (w 0x22d439c87b900ea 0xd544af409f9016 0x1ce41f3809f114e 0xe7c1cc88b505ba)))) (q (q (q (w 0x42c4498381074a 0x1406d87770c66 0x1ee4405807510ca 0x10d421880b0813f) (w 0x2c6405810b1126 0x7bc14981030b3d 0x84450a824914ba 0x19844d882c7058a)) (q (w 0x1b5c26d84f50d0e 0x12bc53e8aa70dba 0x188416a8dda8207 0xa84412411180e2) (w 0x9f408881910253 0xb1c16281430492 0x227434386410c5a 0x202c41e87e910a2))) (q (q (w 0x2c403d8633018a 0x1ee400280db0eee 0x14dc087851e8223 0x1284443410f83b2) (w 0x214444e8ac71afa 0x1a2a0a6c1010fd2 0x3b20ecc3f5012e 0x246a0f7c90d0686)) (q (w 0x5340ec81ef04f2 0x20f43f48851113a 0x1c4148803f018a 0x1b74255807510ca) (w 0x202c39c80b10222 0x1ee400280db0eee 0x536319810b1126 0x1a4c01680b701d5))))) (q (q (q (q (w 0x9f40c886211bb6 0x18ac33e82c704f2 0x5340a1863b11a6 0x44437a8709021e) (w 0x2c40818391071e 0x1fa4428889d0e72 0x31441e810b1126 0x36c3bb807b0c66)) (q (w 0x27c58688af00e2 0x1d443280050522 0x1b12016c7b91016 0x21e4624803d069a) (w 0x257c01688b51b4e 0x37c148810b114e 0x202c03a886501b6 0x27c27380050f72))) (q (q (w 0x24c400287b91016 0x38ca002c80b0f72 0x31c43b8283184a 0x190c304866b019a) (w 0x1fa4428889d0c22 0x4a441e402d800a 0x279c6e784ca807b 0x315c0ef88bd115e)) (q (w 0x20940ea880b107a 0x9fc3bb82111176 0x1984405827d036a 0x27e41e8687058e) (w 0x29f405bcd951049 0xf404f802d0c22 0x1c403a806d10ca 0x227416382c50492)))) (q (q (q (w 0x202c41e87e910a2 0x224c25786dd0d0e 0x13fc6af40eb8216 0xb72081cc251b1e) (w 0x15dc174835d0bae 0x257c43c837b06fa 0x84c00281031b6e 0x202c10d8753074a)) (q (w 0xf645434103907a 0x3ac08187d0821f 0x2a4c16e40eb9016 0x142c2ab85551902) (w 0x2dc0a141118a1a 0x1b404f802d0c22 0xb1c124803d00e2 0x1a1c320810312ca))) (q (q (w 0x214444e84ab0dba 0x20f408588930fd2 0x305a016c4871016 0xf641e82c704ee) (w 0xe0401e898f1b1d 0xf63dc848701d6 0x257c30281110bd5 0x22f462b8824813f)) (q (w 0x9dc14e803d013e 0x115c41e82c7058a 0x84201ec7b9005a 0x22bc0ef8ad509ba) (w 0x23ac4058e9b1c32 0xa9441288a70996 0x224c22e8887104a 0x2de22b883d0216))))))))) (q (q (q (q (q (q (q (q (w 0xdec18f83ab0889 0x237c08b807100da 0x4a64a888d308b2 0xa1c14585571901) (w 0x27e4af809f0c0a 0x15cc28689f31901 0x17ec2f1414d971e 0x27c0a68111036b)) (q (w 0x115c4af80b7117a 0x133457a8c80813f 0x13fc2a485570a32 0x139c40540b78d96) (w 0xa1c1458c808223 0xa942f9859d1b32 0x14c410388bd104a 0x363c3658a77016e))) (q (q (w 0x19fc4b8809f0222 0xe0441e803d0cfa 0x1ee4016848701d6 0xb63dc84870206) (w 0xa343bb81030161 0x257c66a81b10b26 0xbdc20f841b05ea 0xb41188877000a)) (q (w 0xf6045808e805b 0x6ac28182890bbd 0x23e30e87b88117 0x1f4204fc5b51609) (w 0xb640587b9005a 0x2de365820714ed 0x230a075c54d199d 0x3a4a081c1df18ae)))) (q (q (q (w 0x40c41241118e06 0x1b5430b82d10df6 0x9240df81f70c9e 0x26c416382c50ad6) (w 0x1b7436b86870cc2 0x1fa444e8aa7095e 0x1ce441e810b1126 0x536405802d116a)) (q (w 0x15a20dfc1bf16b1 0xb1c0df81d993f6 0x20f43f488eb0cfa 0x202c01688b50e72) (w 0x6cc5ac41ef89ae 0x16dc2988c810ad2 0x1ce43f486030c0a 0xa2645d84d71016))) (q (q (w 0x193c10881b703b1 0xa2459888af03be 0x202c39c87e9113a 0x7bc0ecc82509ae) (w 0x224c26b814d0722 0xa7401688b50216 0x22f414f82a11342 0x115c41e8825054a)) (q (w 0xa2634c864e83df 0x180c2db8b4b1901 0xa240ef88af1662 0x1c243438661058e) (w 0x1fa444e845703de 0x22d426b880b0e72 0xa844d0829d005a 0x209415288bd053e))))) (q (q (q (q (w 0x19120f7c8bb107a 0xab437b877704fa 0x7642b48bf90206 0x26c416381bf0512) (w 0x1b7436b86870cc2 0xa7c45e81ef0956 0x20944d082a50542 0x20f43f4889d053a)) (q (w 0xe4445d880b0e72 0x224c26b814d071e 0x40e01688b50216 0x14b422c833b110d) (w 0x22bc42885ed09a6 0xcec29641d98a62 0x76445e82e7110e 0x20f408588930a62))) (q (q (w 0x75401688b50e72 0x76640581df115e 0x1e5c28c8b311901 0x221c1738afb117a) (w 0x13bc5ac81b300de 0x77c45781d90ad2 0x202c39c883d0fd2 0x21941c883811176)) (q (w 0x42c449814d0712 0x7be22b802d116a 0x10c04e801b1439 0x7bc14c82950cb2) (w 0x224c4b287e910a2 0x19f433687390216 0x20f46b386831362 0x7be405802d116a)))) (q (q (q (w 0x10c04e801b0b19 0xa6414a86591b02 0x116461988868087 0x1734324840507ce) (w 0x15a427e86e50dce 0x10c0ef81d9115e 0x214444e81ef031a 0x21941c783910fd2)) (q (w 0x259422b814d0712 0x23ac39c810b1126 0x1a0c4d8867d0cda 0xb445a883d1ace) (w 0x75c021414d9016 0x1fa4428814d0316 0x19f433688eb0e72 0xb445a883d1ace))) (q (q (w 0x135c08188251016 0x363c1c485d48087 0x224c02185cf1d26 0x22d4002883d0216) (w 0x21da021c80b005a 0x23c4328c250462 0x14ea021c0050086 0x106c2f58593038a)) (q (w 0xa3405887768207 0x22d439c80050206 0x36dc4af880b005a 0xcbc1b640b18086) (w 0xb74443855b00ca 0x1ee41fd85bd0252 0x115c3a98a3d104a 0x12bc25584990702)))))) (q (q (q (q (q (w 0x320433e8685127e 0x9dc143828b121a 0x107c20d82e90206 0x42c44987e910a2) (w 0x22d4002880b107a 0x229c2e5895f005a 0x1605880431b6e 0x31c07680970285)) (q (w 0x10e1468102805b 0x183c002808f10c9 0x160858893107a 0x12e2032c081027d) (w 0xacc6b34081891a 0x25e21b84aa811f 0x10fa058ca0d12c1 0x53c3b2410388ba))) (q (q (w 0x4a61d080b68217 0x17aa0a6c1171021 0x3a0c02b418b93fa 0x63619e8a3500af) (w 0xa620ebc9f10039 0x12e20ecc1f703e6 0x7ce24681ef82e2 0x2c140fbcc130bc5)) (q (w 0xa4651f86ca8463 0x2afa149c4ff1629 0x155c54d42b58b6a 0x2bd42d084cc85a3) (w 0xa4216ac50d1326 0x270c2564291813e 0x1fec4e08685127e 0xe043a1885b02d6)))) (q (q (q (w 0x2dc2ac861f0522 0x27c4168d3d0aae 0x9dc58285b705aa 0x15546b6416b982e) (w 0x238c05b86cb1a3a 0x27c16a85b702d6 0x171c6aa416b960a 0x155c4fe85b71902)) (q (w 0x264c2b985eb0bc6 0x260c2e38c8085ab 0xb9668e87df1aaa 0xb9e16a850d0aae) (w 0xb9616a850d05c9 0x180430285b5099d 0xb945c782d50a16 0xb560b58a3705ce))) (q (q (w 0x1b445c285c71079 0x20cc0a684ad1022 0x1e9441b88310f0a 0x224a172c29d123a) (w 0x1e3c40d80ff0b8e 0x24fc256887d111a 0xb94161867d0d0a 0x2e942da829d123a)) (q (w 0xe5c1ce838111c6 0x5ac16a83a50742 0x6d62b781b481ff 0x32246a589430585) (w 0xa741c080ff0572 0xe841d2891d036a 0x340c47140ff85aa 0x3fe16a80ff04ee))))) (q (q (q (q (w 0xe7465d82b511c5 0x238a07fc2d501fe 0x3fe16a80ff19ae 0x6d672386b31031) (w 0x176207fca3701fd 0xb5407f84571ba2 0xad62a48cba81ff 0xb96294835916a1)) (q (w 0x178c2ff850b08fd 0x24fc2558a5b0916 0x258442d82c30d0a 0x2a942ff829d08ae) (w 0x18fc3b4878902ba 0x179c2858277051a 0x28dc69e85570bc6 0x16a4720415d99aa))) (q (q (w 0x3fc0b5882d02ba 0x5ae10e8bda82bb 0xb9e58a831109c9 0x1e22183c15114bd) (w 0x103c0a143438296 0xd5601783c8869b 0x251c1cfcad90971 0xf0622e84aa8757)) (q (w 0x2e421e4c0b9026d 0x241c1bd837d065e 0xfae1d7896087cf 0xe2425743f583a6) (w 0x10de0ce855c880f 0x12e2243c16f0755 0x109434a44999436 0x9344e644a18846)))) (q (q (q (w 0x3b40dd801703ea 0x5e07782c7005a 0xb62268cd108a1 0x2692076c53f0969) (w 0x5c16140ef8296 0x37406f86fc802f 0x20fc0a587988377 0x221408b882283eb)) (q (w 0x133e7008832849b 0x12269c21d0421 0x186457744e78b8e 0x18140fe852a89fb) (w 0x15761e683468a6f 0x359a2b7c33b1be5 0xd407d44fd89fa 0x16360b68ccc806b))) (q (q (w 0x24f21c2c3850d25 0x214032459f81ae 0x2164838a0c80cb 0x133a019c0330111) (w 0x5a43b787af02a2 0xb144a585dc82d3 0x168610e8a14899f 0x7ba2dbc5c90009)) (q (w 0x2d8c09241ef95b2 0x22440738e9c8b7b 0x393444845cd9066 0x7860f085cc8bab) (w 0x31ba2ebc3fb07c5 0x2d3c16245d983a2 0x87442045df9076 0x175c2f345ef9172))))))) (q (q (q (q (q (q (w 0x180652a87ae8bf7 0x20b442c821d099d 0x183e431886910b6 0x395a30cc80f17c9) (w 0x36ca02dc00700b6 0xb640f7461d82e2 0x14cc41c461d8c3a 0x15b42b385ef043a)) (q (w 0x41c1a68bdc8acf 0x9021a6c95111a6 0x25c42fb834d035a 0x119c2db867d0cfe) (w 0x1c7c159859d160a 0x25c43dd87a50f66 0x172c33e867f069a 0x1eda0d6c4670b8a))) (q (q (w 0x1f922f7c4b3182e 0x366438686470966 0xfdc26a859d0b4e 0x1c7c55b85f703f2) (w 0x18bc392812d0256 0x17242f78107069a 0x6e413b84670b8a 0x17be53482b3058a)) (q (w 0x8541fbc3f70d59 0x74095871f156e 0x41c1a6862f0e4a 0x17bc3dd889f0fda) (w 0x6e423385c50b92 0x17be53482b3058a 0x2adc2fb81f907ed 0x1c94096812b0e3e)))) (q (q (q (w 0x2264083834d0c5e 0x6e42f787dd0f66 0x17241598a69058a 0x4ae23385c50b96) (w 0x75418f86311021 0x20ea096c985083a 0x4b441c8533160a 0x17dc2fa85310b3a)) (q (w 0x2042096c83f08ce 0xd34392812d0556 0x6b409587a5106e 0x4ae2e285cb0b6e) (w 0x293c47184090e7d 0x14cc41d86cb16e2 0x149409e412d8a62 0x299c1fe83d507f2))) (q (q (w 0x1c120d6c4c714ca 0x29463f813d13b2 0x7e621d83df015e 0x2d240a1840f0889) (w 0xa6c339861b0557 0x16ac0fc859b0466 0x744088117035a 0x37bc0fcc1ff03fa)) (q (w 0x75418f8af5161e 0x20e44c2841d098e 0x16dc2028531025a 0x1e142e2883f0876) (w 0x172c41b87a50256 0x1e940ea81f8825b 0x10146f78e09063e 0x20fc2638b0f15ea))))) (q (q (q (q (w 0x172c41b843b0b8a 0x276418441f98b6e 0x82c0d685ab05ba 0x7e42958c67041a) (w 0x2bd45878def1c12 0x10ec2db8405098e 0x20dc3d285c5107e 0x190415541f98b96)) (q (w 0x83629086f50de6 0x1cfa155c45d0ae9 0xc7c03388cb03de 0x1d40ef882d041a) (w 0xaac41987f7022e 0x4b40fc88111072 0x4b609587850f4a 0x2da0a0c1411519))) (q (q (w 0xc2c0df41ef9b62 0x2b7c5a58df683f3 0xdf4483873c841b 0x137c2d58b7b00ce) (w 0x16dc00e85eb0bce 0x209c3d185cb103e 0x11428f434d8b8a 0x190431689bb002e)) (q (w 0x12ac36e86d10d0e 0x204c3e1845d102e 0x2df21fbc763103a 0xfdc40d801d0c3a) (w 0xa346a882770a66 0x16dc2638821069a 0x1e8c2e288270982 0x172c40f812b0f06)))) (q (q (q (w 0x5a1fbc405025a 0x45434386410c5a 0x205c25689490dba 0x7bc1c0881b08ba) (w 0x204c3e18405016e 0x208a00bc763103a 0xa346a8801707ee 0x1e8c096834d04ee)) (q (w 0x207c2e28827041a 0x10142db843b0b96 0x2b7c05b8c82802f 0x45654f84ff05ce) (w 0x2bc46418da9016d 0x14aa08aca9f022a 0x12c42b588210a62 0x83625586d71362))) (q (q (w 0xe444d981410825 0x1b40ea820d071e 0x1ae4163828900e2 0x1b4415786870cc2) (w 0x117425589650dba 0x139416f881d0f86 0x454411801d043a 0x172c40f85c5104e)) (q (w 0x2b720a0c4050b6e 0x205a106c5e31952 0x83440d81411806 0x276420285b70f46) (w 0x172c40f85c5104e 0x2bd40f58c828283 0x207c00e8b7b0282 0x17144138b0f0b96)))))) (q (q (q (q (q (w 0x109427b41418b6e 0xf0425685f10846 0x1cf41a8881b08ba 0x25c42598067055e) (w 0x1c1c3808687127e 0x17142e485690e12 0x836411821d1026 0x7f416e85ab0359)) (q (w 0x3824295833103fe 0x6b629885331042 0x1e8c0d6820d0039 0x13bc20281151046) (w 0x5042838c830a0a 0x209c58785cb103e 0x20c2db843b0b8a 0x4b40958783002e))) (q (q (w 0x104c170832a802f 0x1a542f9842b0a36 0x111423084630b4e 0x1c4400183c71d8e) (w 0x7b430b817d0d4a 0x30fc62b8b0b0372 0x262c4b886bb0cfa 0x297c31c863b11a6)) (q (w 0x45c2e285c90196 0x6e44b94115854a 0x17cc61f8c5703b2 0x18e446989710cfa) (w 0x172c44c87dd0b8a 0x70c07e412d854a 0x4b446f80c504ea 0x1dc414685e70b3a)))) (q (q (q (w 0x10144668299022a 0x45c44c884b0fba 0x8cc2e58837054a 0x8e4332866a825b) (w 0x3340dc82430506 0x237c52f8c3f18ae 0x19cc336861b0cfa 0x45c2e285c9025a)) (q (w 0x1a52096c5cb106e 0x18540158381061e 0x11c27780fd097e 0x300c22b846108c6) (w 0x1dc413b8ec7088a 0x33420580cf081e 0x297c61f80c50822 0x186c5a4867d11be))) (q (q (w 0xa5c339866d0cde 0x226442587dd025a 0x2334155888d022e 0x172c41b82a5080a) (w 0xa6408a82968057 0x1dc452f86390cde 0xa943c5802b02de 0xaac44688370256)) (q (w 0x212c3ee8405022e 0xae2e588990f66 0x11e09281e31659 0x172c0b3802b1155) (w 0x33e481837e8057 0xb7208ac6c90ea9 0x390c1be412d819e 0x6b62c285dc8283))))) (q (q (q (q (w 0xbd41ed80dd0841 0x70e5db87a88373 0xdf201ac28d0069 0x16d46ec41d9920e) (w 0xf345c941e385b2 0xea42ae41ed85b2 0xf741eb80e083ff 0xf5c71284c8841b)) (q (w 0x3a3c1f84283978e 0x1e940a4873e85c3 0x161a0a4c3690f0a 0x35c6cd42e785b6) (w 0xcae2d48594861f 0x22a1a6c2db16a9 0x266c73a408b8452 0xfde4cd8ea4878f))) (q (q (w 0xb52204c2d91d6d 0x5cc6d042d586de 0x16e0cc805a881f 0x39a2208c57d1359) (w 0xb645e644219cc6 0x10ae16c8aea8847 0x2120f2c17b03c9 0x13542e9408585b2)) (q (w 0x109e2e7842688c7 0xd2258c3a10d55 0x36c021403581ae 0x180c1b38ca68087) (w 0x280475584b489cb 0x232c560837a89ef 0x147e2c784168a37 0x111421f81011aed)))) (q (q (q (w 0x157666e87b28a57 0x16162e5802b103d 0x1db22c3c2650b31 0x12b4214887b08ba) (w 0x7c22d3c405095e 0x25c3dd41f18b56 0x37942b940978f5e 0x319c2a582e50aee)) (q (w 0x48c025813e8ae7 0x82409c45d3824e 0x177603a860e8413 0x1e8c3de88070f49) (w 0x45c40a45ef8f5a 0x344a2f8c7a910b2 0x4ec1f8460f822e 0xdac41f4621828a))) (q (q (w 0x15ce2b98ebe86d7 0x82e6df820b1639 0x1e8c69881df1a29 0x1cda315c7a90f5a) (w 0x8963d287b7044a 0x117443445ef8bde 0x18be06a80b28c5b 0x26743c182b31051)) (q (w 0x18ee2d88b528c67 0x21622e9c5d30271 0xd843f3462d8c5a 0x114c62884548c7f) (w 0x191615289988c87 0x14a62948cc30a5d 0x12d2297c33d1d11 0xb9c5828a0f00fa)))))))) (q (q (q (q (q (w 0x14b203ec4ff0742 0x57c3a442e78e3a 0x57e0b0878f1066 0x329a0b0c3411645) (w 0x208a323c5511372 0x61c2cd464f8712 0x106c2288bc3014e 0x23fc1eb8ad30682)) (q (w 0x19ae58785288ccb 0x12ac25783871afd 0x5f400181e4870f 0x1d6c14087ba8007) (w 0x19de1748c8a83cb 0x1a1c4d883710581 0xa62160c72f0e56 0x1eea1b8c5f713ba))) (q (q (w 0x166a33ccceb051a 0x8f41ed81b90992 0x1df454586308d17 0x258456c87ad0f7a) (w 0x1e8c3da81df1436 0x5c4086877c8c63 0xde43d684bd063e 0xb5c16c82e91d5e)) (q (w 0x1e8c3da81df0c62 0x43600e83a308ae 0x2c344e285650d9d 0x1a9a086c3a3021a) (w 0xde617a8aff07f2 0xdec1be835b1431 0x10262048631824a 0x102620483791b85)))) (q (q (q (w 0x514346ccf70f49 0x178c25e82770b3a 0x3ad43be8dc30bd6 0x11e43de8d631ac2) (w 0x11dc50d847508e6 0x102622b84090042 0x1e943be80e514d1 0x1b841c283728d23)) (q (w 0x10fc0bf840d077e 0x11e43d6832507da 0x261c4a889bb0d22 0x2fb439787250d0e) (w 0x178c3de82770b3a 0xab428289930bd6 0x15f43d887a70606 0xc0e69885cb08ae))) (q (q (w 0xc942998b6f0f45 0x2b643d687bd0efa 0x34c41818a1b12c2 0x5146d083688607) (w 0x1ef43be812b070b 0x286c4b08ad90f5a 0x1e9418187a9141e 0x10243d5855d12f6)) (q (w 0x2bb464343038f6e 0xc0c57884ff03de 0x106c2708592877f 0xfb606d828d083e) (w 0x25444b8805f0f45 0x12cc33e867f0cda 0x2e8472e83ed01ca 0xefc3dc8c450f6e))))) (q (q (q (q (w 0x1e941598a1b0f5a 0x25843de8ad90efa 0xefe2e087ba80bf 0x1ee44bd83790041) (w 0x17e50d805f077e 0x102602f84e70f65 0x5d2206c93b0a7d 0x157433c8021021a)) (q (w 0x1ef450d87a50566 0x17c56c877d12c2 0x8ac643410d8812 0x16ac2d6850d05ba) (w 0x102408685e70bd6 0x84c4a687a4821b 0x179c2ce84570b4a 0x258456c877d0f7a))) (q (q (w 0x132452682dd028a 0x8ae086840900be 0x138613b859d0d19 0x138453386310041) (w 0x4342648a4d0456 0x1ef450d8457028a 0x17c56c877d12c2 0x10342ae410d8812)) (q (w 0x17c6e1805f021a 0x31ea02fc4090606 0x96407b410d92ba 0x35343c1422b81fa) (w 0x96669f8819020e 0x73a204c50512c1 0xa8c41641cf8b52 0x77c430440d8f12)))) (q (q (w 0x14fe0e783ee89c3 0x16963db814b0f29 0x8161028089045d 0x820e1c1c31059) (w 0x15f4623422f9426 0x14de2a885368b5b 0x18c6667836314ed 0x16ac1e98b110b31)) (q (w 0xfba346c8e30cf3 0x36fc32681cf04ae 0x1a662638dde8d23 0xbe4352ced302ad) (w 0x1c540d784ed12f6 0x363c34c84c713c2 0x6ab919a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648864107700828045351),(1,2312457168329683110406533138440232),(2,1982578),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,562999987039322144),(14,46),(16,1094496220117393614),(17,116009685147786),(21,76170813119897916750127136),(22,990912328638890130),(24,1753174),(25,7674750846158937096327),(26,1121506818402713735),(29,896308694488260742),(30,67707520536682549331763336),(32,2535548817783202240660741470543901),(33,1121528264047386777),(35,1058469621718966407),(43,7674777890847049482379),(45,6494033124652429222027),(47,123709890822174),(50,66498631664601462463430801),(55,129207314809039),(60,1080949679992578107),(62,9187564045425673248975),(63,71334740848004539675189385),(64,139103321718941),(65,1687610),(66,127007486189713),(69,1085494515131949201),(71,96718677764131256539545629),(74,309514329630138465305336471574),(75,106394622720004823525343257),(79,1139547611097522389),(81,8117414157133615882380),(84,1094502817254269082),(88,9335092956520846590159),(90,15034073184),(91,1121528813870252205),(95,1117024664419352673),(96,64078972100324597892792456),(100,599232500292500697545736077446),(103,13893214406),(104,14462634676551925514246),(114,10470228001),(115,9298240005718076661856),(116,136355549855856),(117,9187564045425672847533),(118,8486515702034012422344),(119,11806208973589243486237),(121,132505044304017),(122,55616380669045303061651592),(127,1139547611097325646),(129,12765709902292852555850),(132,109411771653779054783848495),(133,684582329947250705),(134,139103321718928),(135,8523382168583599734931),(136,36574175444396339576037408),(137,1121529913046425813),(138,136349106503711),(144,10470252679),(145,14631010459),(146,123709286916303),(148,9187564043226247192749),(149,562999987039109149),(150,116562125717702),(160,1035942277397414055),(163,1134992876326101023),(164,10470162465),(166,50032074285083),(169,123155504037921),(171,136353804828750),(173,309519165923766780676683456544),(174,139104932995150),(175,123155772473377),(176,8966176086146227085451),(179,126458468679770),(180,15033630753),(181,34155991687204313848209440),(190,34458075442046894512341010),(191,194621209362531),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,299613830707999702000601530415),(197,1121528813937361065),(198,986402681496109195),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(207,1013430327111753930),(210,2089335797133173826439968242941962),(211,1324114368224616454),(214,940872213031940002235445379123),(216,126455112851590),(218,10552519480644684996630),(220,1094501717474140307),(221,1080982118203474032),(222,1032515439619671655611281924127),(223,297137347494716231541116469282),(225,113259898847265),(228,133605495578802),(229,127008761061545),(231,139104933011625),(233,123709823328401),(235,3984978645767349035034),(236,116562125701265),(240,500937519657846371587328445181204653269039),(241,1139547609620979900),(242,1116976274834137118),(244,11544125578),(246,1139531116678127770),(247,9187573055923462873261),(248,9187573050424696651975),(249,139103321694353),(250,1116978477548183583),(251,9187577553474702426318),(252,297137347494756763937762803746),(253,27808651527886044909617183),(255,4746640986771170021427282699731089),(258,8855374001421468041352),(260,76170444013849974603464852),(261,1139547611231649965),(262,8966104024149914738822),(263,11584825526706122383386),(271,8855473062466562695215),(274,131951059410974),(277,815239503753166984),(278,13392899209596144156732),(279,8966113033551817031834),(280,9187577559522016379086),(282,1139539913509396685),(284,1378164161628233746),(287,133052988022930),(288,1080992561818869790),(290,7583834161),(294,1080983764852793371),(295,517249969341432039186687935647780430217282),(296,896344759624742151614636867626),(300,119857236664347),(311,7932820613957418115208),(321,73450877604221746274427030),(324,50180425894265383641185104880162127906),(328,9335174030111239102689),(329,75264524642109967228846280),(341,37782510941182860168790047),(342,136904701452441),(346,9335137998013873062076),(352,115154648939325402485588016),(360,1139543211641249949),(361,29319808793399880902377501),(362,1139547611097333967),(368,9335061428024181473313),(369,126458870571104),(370,8707921672962785812686),(371,1062978718233239690),(377,13577348638134156230704),(379,14430101639),(385,1094506665947668510),(387,10551929459065653248025),(388,13824950303),(391,84122774093854),(394,569517102945257196904988704902),(398,7674750867052342616200),(400,11806425149670160793647),(403,9298280542513911357651),(404,1013430326641533073),(405,1139547611231699154),(406,827043686533867342118183862342),(417,7600761162795520892959),(419,8634067138824709456076),(422,9335147007963584798933),(424,123708950945937),(425,7711644334306893152404),(426,7674534665130150518817),(427,15200626076826045120544),(436,85771571175457),(437,136354475212833),(440,37782916774041237999403034),(441,12322906976431257542726),(444,1040455223813529807),(450,1013423726081351713),(451,8276094665860160089353458796740640),(453,1053962164874338334),(454,896306371543924372040243961903),(457,9298276025712023183453),(463,123708481208477),(469,132506251952285),(471,123708548259985),(477,8855446083207043825808),(479,16643940382),(480,12987070831177367224352),(483,1053963273782313099),(484,66496823744058005826723980),(485,8855419053355559501905),(488,968387733029568659),(499,1040451924674601105),(500,34458075608697675058839570),(501,1139534415615172753),(502,1121524415823798425),(503,9335174031206992150696),(504,15033663521),(506,139103321661585),(507,990912328639283339),(515,12987016787981637378080),(516,9335174025712856998109),(518,927827290380279867),(519,123708950913169),(520,14362239079),(524,968389382095683719),(526,1094504467595583690),(528,10552618591730646843504),(529,1121529913986040021),(531,126452830773345),(533,1035949424760234190),(534,1117015867252736089),(535,133605831172243),(537,9150620974240502358075),(539,9335174029561348718773),(540,1121528812528042168),(542,136905574113449),(545,15200680102428179562528),(547,995415928602190022),(549,1589832797848731696),(561,57491484122092335728539755907505143818),(565,123314123386407213708361757),(567,981863889644150815),(575,139103053766856),(576,121510733349021),(579,132506251927705),(581,8486497689285240144072),(584,136354878717985),(587,8929264586899236511901),(588,123709756604576),(589,76171477229674284435521568),(592,123314123386405015691821122),(593,1058466873409249419),(594,123709823811791),(595,1040449725651320982),(596,136355147202666),(600,72846451650959024357851345),(601,1441214007528095776),(605,1013430876330262673),(609,138548129792047),(610,118211795427475),(612,15705358563),(613,16242229475),(614,16242262243),(615,309520072249192106574746091552),(617,11142342363015744405542),(620,1085494517682217105),(624,8634004010904221769771),(626,9335174031760976093372),(627,1982567),(635,9335147004664445894863),(636,120410416038027),(638,279807093454649707523289243680),(644,134156727763129),(647,1135020364116910111),(649,623996742093032377856596467912),(652,139104932921525),(653,130306356666570),(655,1103515514604019910),(658,119860391796882),(660,1058470170803470504),(661,856711332602670283501880361034),(663,986402131270672523),(667,1139539913509404845),(668,1040455223410368657),(669,8855486620552029077654),(670,13577366650333038387277),(671,1139547611231322284),(673,277331515939597768003812868140),(674,123705595469969),(675,123159127916640),(681,14430027943),(684,1121528812594897041),(686,15436791838),(690,16309215379),(691,911200040096166663786538336303),(695,1058470171944542347),(696,1085496716772851885),(697,76473450479738995181469876),(698,29319845736439718850330655),(701,8892393620597372199057),(703,1121529914053189863),(704,4612203982417885093917),(706,9298194960925038665760),(707,1099011913835552919),(710,7416298266895443984529),(713,1121512318041374870),(719,84122774093910),(720,111225787599529898595065903),(721,123159932780577),(722,1080949679992610849),(723,871585958027008451779867836448),(726,1135044011469906035),(729,12148105354),(731,1982551),(733,1139545409590984885),(734,76473745650164372164190415),(735,16644882496),(742,911200040096166724809433808943),(744,66497856824778177679360139),(745,66498963705985443386523794),(746,8855446079355061403737),(747,1103514964244193426),(748,70427603765925104204218415),(750,41875550200192758054972039097582092319),(751,96723363809133163582980128),(752,1012654900665982928595003195398),(759,623994323392437524115029753886),(760,119860592492571),(765,9187568539678109270162),(766,9335137990317962666160),(768,1135030266030170142),(771,117657945956491),(772,14351864145614343323654),(773,1035945575932575878),(774,14499438098204019736582),(775,104576031409769848825667615),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,8929264581400738447499),(781,3514655),(782,15100780689),(783,1121528813870096557),(784,8265132240304329556001),(785,1139544310817661106),(787,85767208951836),(788,9335174031210683146397),(789,896342039209534567778183667742),(790,9298140911124588765262),(791,64987511238522682488291475),(792,1121528813870227632),(793,138548934615101),(794,9298244509318241714383),(795,11621863147636018077725),(797,1139544311152943261),(799,14832754893),(800,3547423),(801,8929210537655118545042),(802,37782916774043986778521632),(803,9335174031210683383981),(804,14499591248083033849922),(805,1765477032278147158),(806,139104933011640),(807,1080917242319331386),(808,1687616),(809,155186539809360769894013406616960666820642),(810,3350823),(811,1085496717980852429),(812,19647258394225192691089440),(814,3481903),(816,3547439),(817,648553532928286745),(818,1094503916833038551),(820,4427745561524495081490),(821,9187573052624592257192),(822,3383611),(823,3416379),(826,123709756670152),(827,1085485721925050569),(828,136905506906325),(829,80273610948675),(832,69518990696595399218004010),(835,3547457),(836,3219811),(837,1094503366741581971),(838,9187573055922657435855),(839,14647165200672710262850),(840,1139547611231649964),(841,14942313105852063088706),(842,15052993570294320398402),(843,9298244509318241714379),(844,1094503917570711699),(845,1139544311555875029),(846,3219787),(847,1117019161760940129),(848,76171477315286115515269330),(850,136353804828703),(851,123709286899910),(853,1117021914566713464),(858,80273610948709),(859,131951059927087),(864,136905372786869),(867,27808651527885493341773846),(868,253969),(869,1121528814205984976),(871,80273610948638),(876,129206509478033),(877,1035908187906162790),(881,1134986279256449055),(885,1121529913046376658),(886,34156139382775536758947882),(887,3416427),(888,1562807901146923050),(894,1080944184179867760),(898,121510196502728),(901,761196308224721041),(903,297140974714950986839901093940),(905,810742502202245148),(906,1116972981198831736),(907,1053922586415644778),(908,26296350451642499535708185),(909,932356187030601873),(911,14020088509750529499165),(912,11585483105583132950578),(913,139104530219189),(915,702640709861367836),(916,127008761307271),(918,14430150803),(920,1080987619922919581),(922,66496823744058005491163275),(925,1085494517682217095),(930,136353804320784),(935,128652524994607),(943,684627416971264024),(949,123314123386405014953541657),(959,11585118278274758623261),(960,122407096840666035289055259),(965,126458199769116),(975,1099011915446534354),(976,1117024664621293736),(991,1135039612953682121),(992,262466865186225991416331452422),(994,80273610948666),(996,80273610948672),(999,927821796849270862),(1001,1117010367413059752),(1003,981864992377716826),(1004,1008886590141939808),(1005,9298212975316300472413),(1009,114363102503051),(1013,1013426478351245512),(1017,1134987379708313724),(1018,130306088231117),(1022,133605361377427),(1024,118211594543305),(1025,1058460275534569670),(1026,1094495120404373705),(1027,309514329630138468605683433504),(1030,1139544860908748956),(1067,8486186877131357364311),(1077,136354073329754),(1079,2170378777931900061016850704842769),(1080,86446682568575984750870560),(1081,128658297241706),(1084,1121528812259319953),(1085,9298122867041077305433),(1108,14429675667),(1120,133605361377478),(1122,131951059410991),(1123,12322934001327489499206),(1125,13893189833),(1126,16644882646),(1127,74962330121229603585056975),(1128,126453501706287),(1129,3383583),(1130,2629919),(1131,1445673074652561430),(1132,74962367019223544285446278),(1133,6494033124652764766344),(1135,10551947470165694996502),(1136,86447346669357241903620118),(1137,132505379938511),(1138,1008859099196284955),(1139,1094503917638443206),(1140,128106997817542),(1141,3383599),(1142,12986944725439260139551),(1143,1035947767907999771),(1145,1094495670428213395),(1147,1080943081916342302),(1148,1085496716705276043),(1149,1080977167783157791),(1150,1058466873409683663),(1151,1094495670428688586),(1152,1094503917571096746),(1154,139104597278781),(1155,116562259992721),(1156,954876934080757899),(1157,13893156945),(1158,11806425149669892284448),(1161,15436791929),(1162,132505849684173),(1163,14020088505352482938909),(1164,120410416398475),(1166,15033565217),(1169,1139539912234213546),(1170,1135043461982617785),(1171,98967590625448),(1172,118211527385238),(1173,126458467917914),(1177,20771479611373918284407259527203119136),(1178,1139543212648366288),(1179,1139547611231568050),(1181,132506252337312),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,29319845686888028321480733),(1187,132506252288160),(1188,29319845686869884500394006),(1191,8929215044004330725581),(1192,3383643),(1194,2842939),(1195,1292566082363932698),(1197,1013431426891784399),(1198,139103322103968),(1199,16644980966),(1200,139103322218696),(1201,986402681496584331),(1202,29319845722916825407553568),(1203,1013426478417297472),(1205,138555109851260),(1206,3023135),(1207,2892119),(1208,3416445),(1210,136354475982944),(1211,14315123807345938333762),(1212,16644751418),(1213,16644751390),(1214,14698602643),(1215,1139543212446843085),(1216,16242098240),(1217,1139547611231699122),(1218,1094504467595583658),(1219,3383631),(1220,29319698112943136233275424),(1221,3416411),(1223,127008023118031),(1224,118211460325577),(1225,139104933011688),(1226,136905573703833),(1227,1139543210634641553),(1229,990912328639307915),(1231,1035913683047817277),(1233,136905573589143),(1234,11806208973589243494429),(1235,309519165923712737481087778833),(1239,126454307012635),(1240,3481969),(1243,1135030266030686301),(1245,3383659),(1246,127007553347719),(1250,118211460325511),(1251,37783211921949166198521888),(1253,8302003221998886633617),(1256,114363102060679),(1258,1445688469694529562),(1259,136347495784491),(1260,1121523315976560841),(1261,132505379922122),(1263,11584848044703789326362),(1264,129207784136843),(1265,120410416431258),(1266,129207314800838),(1267,1139543212648317098),(1268,1139544862318485724),(1269,1139531116342493384),(1270,123154966773807),(1271,3481963),(1272,32644945066126123295170586),(1274,139104932503705),(1276,132505044328646),(1279,79169132552223),(1280,132506252443855),(1281,1058466323049865370),(1282,9664200751),(1283,1080943079768596527),(1284,14020088508102268911676),(1285,16712106089),(1286,127007553347785),(1287,127008694198473),(1288,118211393167510),(1289,1094495120404332698),(1290,13577366650333239574576),(1291,127008023109834),(1292,968390482010407111),(1293,123709890977992),(1295,1058469622188753101),(1296,702630265642000443),(1297,1085485721589465289),(1298,9150670557827942711496),(1299,103915929870492),(1300,968389382498336903),(1301,116562259968199),(1302,130306826453197),(1303,58828167438379),(1304,76473745663672971553325268),(1305,76171514204273412018962632),(1306,114363102093451),(1307,16980582581),(1309,16710967353),(1310,1121530463741853896),(1311,132506252378321),(1312,15101173920),(1313,1445717610041507888),(1314,212945635287595744712930181126),(1315,113812742299787),(1316,279807093454708262015361998880),(1317,133605361377430),(1318,133605831188693),(1319,132505379938449),(1320,1058466322915647686),(1321,1085466478256726161),(1322,1135026959375114270),(1324,131955220676655),(1327,10551929440923711389721),(1328,27808651491856696322809878),(1329,127007620407462),(1330,1099011915513651410),(1331,9003105606939157643476),(1332,11806479192865420607517),(1334,9298244509318241820880),(1336,73752592532275843088703636),(1337,13356005721448725102666),(1339,1121528813870252208),(1340,684613670324084766),(1341,5050916748228279694518374927654944),(1343,10551803340134145040406),(1344,1121531012893655225),(1345,64987548258139110620332170),(1346,86445796863649464919375904),(1347,1040449725517127830),(1348,12765709902292852490266),(1350,29319845736440270149648410),(1351,1080981022584717456),(1354,1139539913509298381),(1355,13577312604388663763017),(1356,76171514199766512648708300),(1358,14430126259),(1359,132506655146153),(1360,12987052816778052313120),(1361,120960977616923),(1363,34155991763778153507848224),(1364,1121529912308179154),(1366,11585118263981107462170),(1367,7343049349592778218679346689310730),(1368,9298244509318174744777),(1369,13892198475),(1370,15101296721),(1372,309517654397557380915957006361),(1373,37783396411922745173434400),(1374,132506252337354),(1377,117269494144196338226946082),(1378,37781330205425513064038426),(1379,122407096840658888262115334),(1381,11585037196439035723823),(1382,11584848044704326213661),(1384,1085494518890553551),(1385,14430126215),(1386,1022604971449958754996294475818),(1387,16712106137),(1388,123709890822301),(1390,123709018407069),(1391,16712097973),(1392,127008023134343),(1393,2974049),(1394,1035946125889749192),(1395,129206576603341),(1396,1562802403186180128),(1400,1121529914053157045),(1401,130307229122760),(1402,136904701657257),(1404,6368958896100940945220405467365416),(1406,73450914556265487358607560),(1407,127008023134415),(1408,34156139261156903793066016),(1409,120410483581133),(1410,136905574195431),(1411,1089990971021205705),(1413,11806208973589042167833),(1414,129206576603275),(1415,136905506963637),(1419,127558852665479),(1420,1099011915513651385),(1421,133605831123122),(1422,1139547611231781084),(1423,11142761224169368928294),(1424,1855536378965262368),(1429,1292583126337929242),(1430,1058469621718966472),(1431,94904624852840169098043423),(1432,1139539913106366621),(1433,136905506832565),(1434,9298140877039728304144),(1436,9298276039463033012434),(1438,309519165813032273038830600224),(1439,309514329630138468605683425297),(1440,132506923425997),(1441,129206643695786),(1442,120960977551507),(1443,15101239342),(1444,3514715),(1445,16711999657),(1446,981870487184056384),(1447,9298239962829606625341),(1448,8707921672962785788108),(1451,1139544312227045589),(1453,8855419025868774957083),(1455,9298244509318241714380),(1456,1121528814004502732),(1457,1139547611030405333),(1458,123709823754443),(1459,15101173963),(1460,1418702609883824188),(1461,9335151511563212128460),(1462,1080992560945946667),(1464,1121529914053157077),(1465,1094501717474189519),(1468,127558852591785),(1469,13824901167),(1470,79168729899039),(1471,113253590360095),(1472,139102986313901),(1473,1032515441575152628765896966170),(1475,1094498419207758029),(1476,119860592590879),(1477,76171292834334579537576138),(1478,76473450461721297466007696),(1480,1040448076048335047),(1482,1878069771875614780),(1488,1135044011537268957),(1490,9335174027361318961352),(1492,76171182131347190535807180),(1493,27808651527870649867649046),(1494,4612208486017445355549),(1495,8486466158589753491590),(1496,121509928083658),(1497,118211393175753),(1498,1292568831210225696),(1501,9187573052624927908041),(1502,19647258443765338347929626),(1503,14429634643),(1504,76473745650166570851860680),(1505,98416425255046),(1507,1094498968963571890),(1509,968389380619190406),(1512,1445724207648178236),(1513,13577366650333239771216),(1514,940931153109499728499986358304),(1516,136905574121529),(1517,34155991687204313848217632),(1519,1139543212648267957),(1521,129207784521866),(1522,1040455773166624934),(1523,1103511116020621519),(1524,1062978719844114637),(1525,136354878570527),(1526,14020088509751939129436),(1527,1040449725651321031),(1529,309519165923789295375412863002),(1532,139103053611165),(1533,8043708243427744768027),(1534,37783396411922745173442592),(1535,129357461045743320324898842),(1537,16712007833),(1538,1089990971021230278),(1539,1089998118048161993),(1540,1085494518957662409),(1541,76473708761179823701393615),(1542,1121523315976626377),(1543,14430027929),(1544,127008023060633),(1546,127008023060630),(1547,136905372786872),(1548,1058470172011749515),(1550,8892262983769364078737),(1552,133605092925590),(1553,127008761258150),(1554,127008023109782),(1555,1135043461982617789),(1556,73450951463264434129682638),(1557,127008022642823),(1559,9335137998014275797193),(1560,63475173277808086433841299),(1564,1630414672719790122),(1565,986399382491603098),(1566,15503908999),(1567,11806479192865622130720),(1569,96718677547955175890878481),(1570,9298280542513911357661),(1572,1089990971021189321),(1573,1040445877025063113),(1575,1139543212648317117),(1577,1139539913106604205),(1578,1085484072322039943),(1579,11806479192865622065184),(1580,136905372786914),(1581,132506252353583),(1582,1121528813870399654),(1583,128107064975561),(1584,1013431426086076573),(1585,123708950970525),(1586,1049465171377447046),(1587,129207784546474),(1588,9664323631),(1589,113259361976367),(1590,13825605679),(1592,123159127523375),(1593,1121528814205788361),(1594,113260167282715),(1595,131951865233435),(1596,1085496717980573866),(1597,1687696),(1599,13824950319),(1602,133055739748507),(1603,98967590600734),(1604,98967590600768),(1606,1040445323644903559),(1607,1094503917571063974),(1608,1094503917638443174),(1609,995415378779332754),(1610,7416311777694326096007),(1611,9298172442926029996188),(1613,1085495068646342832),(1614,76472675437228434505547921),(1615,134702188298408),(1616,133605092409491),(1618,9298172442926768193692),(1619,1139547611231781052),(1621,2957607),(1623,127008760971369),(1626,133605092925619),(1627,123709286916241),(1628,133605831139541),(1629,1139540462124204220),(1630,990912328102027403),(1631,129208119345182),(1633,130304208887976),(1634,117660160565278),(1635,12987016787981905813536),(1636,1094498969366208720),(1637,1085466478122246174),(1641,132506252443860),(1642,16712081577),(1644,1139547606466494494),(1645,1139547611097038878),(1649,1139544312159985845),(1651,14631002247),(1653,15771574302),(1654,1053962173465305226),(1655,1121514518809747640),(1656,66498483964537087903039633),(1657,9298276039463032750258),(1658,15435751482),(1660,129207314800794),(1661,120410483581067),(1664,9150666051479267508390),(1665,139104932765880),(1667,4787193425973211725245748555784332),(1668,129207314800841),(1669,9298240006262598221958),(1670,8966131047950527881366),(1672,1058472370632253579),(1676,37783211917454912755327005),(1677,128103306305670),(1678,124806650757288),(1679,98967590600871),(1680,9298249016208954138736),(1681,85768417058849),(1682,76171514204273412019036360),(1683,133605361377415),(1684,1044962121572728967),(1685,136903225057464),(1686,1657454962584387632),(1687,118207633670168),(1689,127001244287006),(1690,136904432885932),(1692,1094495120404078731),(1693,66196547657538609962229900),(1694,927840490828922958),(1696,1139547611231748280),(1700,14430126103),(1705,123159127375905),(1706,1035926881885814886),(1707,1053921481601703979),(1708,55617266144289887205113992),(1712,1094502817254269129),(1714,1008919572671488031),(1715,11806425149670160719904),(1716,1621361843598065703),(1717,41875225666782005104206695762565955729),(1719,109412398870107956040917039),(1720,27808651491857247890653210),(1722,8080601732130087682126),(1724,136355146301483),(1725,1085494517749383337),(1726,122408351372412926619615298),(1727,123315045737123898500644930),(1728,91284746525813397331984424),(1729,111234162421339913628229664),(1730,136355683876942),(1731,7674566196924947456136),(1732,702640713217089569),(1734,1058466873409659027),(1735,16644980950),(1736,8671010170966411698327),(1737,1085496717511090321),(1738,117570471193471488694116358),(1739,1085496717913841871),(1742,1053967118582825098),(1743,1085496717511073962),(1744,123708950970513),(1745,123705796829329),(1746,136905506594969),(1747,1085487920612253835),(1749,8855491110951476633678),(1750,15101198369),(1751,8966135553199758000274),(1753,123709286514833),(1755,16242229462),(1756,1085484072322023622),(1757,12765583798204147130397),(1758,139102986346675),(1759,1139547611231649980),(1760,133605831139475),(1761,16644882462),(1762,7859141725703172726934),(1763,626446022704158281875865084041),(1766,16616688732437931716369072554770653190),(1769,103916265373852),(1771,98967926169768),(1773,14942159963120948469778),(1774,1139544311153205436),(1775,133605830647955),(1776,1117010364996116511),(1777,1139543212648169648),(1779,128649974636591),(1781,126450682945583),(1784,86446239810629487265308694),(1787,8966099522201434030248),(1788,128658296430698),(1789,10551974491763392094230),(1791,136353804419100),(1794,1116976276310319127),(1795,136355549724784),(1796,1094503917571096749),(1798,94909827478717237681414170),(1799,9298086840441269624910),(1801,981897974504611871),(1803,940910601039015841510602686524),(1804,1058470171944542346),(1805,74961075593972016821092472),(1807,1035941170838364191),(1808,127007485648977),(1809,86445796863591736867545110),(1811,1135026961186545691),(1812,1085494518219399313),(1814,16644882490),(1815,86446239531406310368337942),(1816,124808999395466),(1818,131956831314032),(1819,8117553796212875042955),(1820,136349106462736),(1823,1135035757279698987),(1824,133056343687246),(1825,126457193234599),(1826,1117010369156866079),(1828,8670987639219748421766),(1829,14362239006),(1832,131956832125040),(1836,136353804320815),(1841,1080949682677350433),(1845,1080977167783026705),(1846,1080943082922958879),(1848,136347495555103),(1849,136353267253279),(1851,119857236893723),(1852,86446682307337513307734038),(1853,7859263322892843270280),(1857,114363102224523),(1862,138553901154425),(1863,1139531116342124698),(1864,126450683093025),(1866,657601420891791393),(1869,990912328505090187),(1871,127558852731078),(1872,127558852731081),(1878,9335147004664445804751),(1879,8966104026352964985036),(1881,8966171583096624423118),(1882,8966158071747718054092),(1884,8634058125027982229642),(1885,118211594559689),(1886,73450877631245545411035336),(1887,76473450479738995181469900),(1891,12765561280206010277919),(1892,136354878570574),(1896,128657893703713),(1897,647199),(1899,7181131819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be15189d501dd 0x1ab61e78bcb1635 0x82247c48f1bb9 0x2da414c46b1931e) (w 0x1ae61d78a1a8d67 0x3afa348c20b0d21 0x231235dc54917d2 0x229235ec3a30742)) (q (w 0x1bc45187bf02b6 0x49425e81451156 0xacc50d847308ae 0x11e43c884771156) (w 0xacc6f5885e8567 0x1d440aa87b68567 0x121c08546bf9076 0x121c399410b8e7e))) (q (q (w 0x42e085815102aa 0x12ba361c6c90e7d 0x5a4291842915c6 0xe8c18f81df1066) (w 0xdfc408801d0702 0x6bc27684c1137a 0x1b0c646876505f2 0xbe464788390f4a)) (q (w 0x26042e58837035e 0x23f2361c7c9105e 0x33e41e981210902 0x45c222412185b2) (w 0xbb617688e88d8b 0x1b563bc81510f75 0x8fa272c5a909c9 0x1b5e00489f50c9a)))) (q (q (q (w 0x2f8a36fc5850061 0x188436f46e58662 0x14440cc82bd0dcf 0x294c48e86de8dd3) (w 0xd7c67386e90aee 0xb5c197835d06b2 0xe6448e858486bb 0x1ca41ae837b089a)) (q (w 0x17ac2f385930b22 0x9d436b80310476 0x1b9a1aec28d01ae 0x14441cb837b06be) (w 0x339c16b84cd0e52 0xcc45a1837a86bf 0x94c0f485e506be 0x253c0cd819d04aa))) (q (q (w 0x1c004835d047e 0xa3406b82750dae 0x16ac17682dc8337 0x17ac2f38255047e) (w 0x35c13a80090336 0x4c407e419b851a 0xb7424e831b006a 0x179c1ff828d01ae)) (q (w 0x1b5c0cd863f0bd6 0xd614680d704ea 0x34ac2f3840105b9 0x35c0a080cf01f6) (w 0x9c0d481af051a 0x22aa00fc035003e 0x2264446881f1266 0x21cc2e580359096))))) (q (q (q (q (w 0x297a07dc0311ca2 0x373452f41319b2a 0x1f9441187b71616 0x5063ba884f1136) (w 0x2b0a0cdc4ff162d 0x1ef43bd88550262 0x30fc14f88a10fe2 0x3fe1b780fe8263)) (q (w 0x66c07f813119e9 0xb0c10b82150282 0x1b0c00a890d058e 0x7401880070012) (w 0x38845534015803e 0x1b0c10e8b1709de 0x4c600e80070012 0x13bc2ff89b11a59))) (q (q (w 0x16a46a084570c7a 0x59c015857511be 0x241c46841418b6e 0x193407d806f0242) (w 0x158c10e81310282 0x16dc00380090d86 0x10a424f801d0b96 0x33a098c0310196)) (q (w 0xbe40038eb905f2 0x16dc0d782f9191e 0x19e416e41418062 0xbe458b8505019e) (w 0x66c4f284cc8337 0x30aa0cdc72905f2 0x50439480071c62 0x11c1a441418336)))) (q (q (q (w 0x49400384b506b6 0x66e2d5812506f6 0x66c0a080470f3d 0x1422023c00907be) (w 0x179c55e8a010e0a 0x50402382d9147a 0x235446f40478336 0x5046db419b987e)) (q (w 0x11e17b8047033b 0x74c1a8899f0d01 0x77c15980670e9a 0x1574439881f003a) (w 0x1bc0d4c0310b96 0xbdc36180470282 0x2cb211fc0070012 0xe6c2db81a90242))) (q (q (w 0x243618141047e 0xbdc0238031000e 0x6a65818c54808f 0x6a426481130339) (w 0x44e0a0837b0676 0x5a408980ff0dbd 0xbdc0238141003e 0x6762e5888c8227)) (q (w 0x1b7434386410029 0x11c17b801f02d2 0x10a42e58770802b 0x5040ce8015095e) (w 0x5a401881130702 0x5602382f7003e 0x16dc0cec5ab0bcd 0xc4471801504ee)))))) (q (q (q (q (q (w 0x215a00ac11305ee 0x50417b8031003e 0xbdc6db4113808e 0x1bc0b341a98282) (w 0x82c45580fb0782 0x12bc255838108ae 0x1a146aa8113127e 0x3944018890d0b96)) (q (w 0xa1c0a08015008e 0xbdc13b81a90516 0x207c09887b281f7 0x394401885cb0ee2) (w 0x11c0a082f7003e 0x21b200ac0fb002a 0x5444682f70b96 0x560a0801d008e))) (q (q (w 0x1c00a82f70d85 0xbdc00f40158012 0x56023801502d2 0x2a9a00fc2851ab1) (w 0x37c5144047843a 0xcfc741852c81f7 0x2ac0538a028227 0x506721841e8263)) (q (w 0x5240a289cb0979 0x39406d81a987e2 0xfc42078148847f 0x17402b425581ca) (w 0x126202bca350666 0x10146ff405d875e 0x74c65283ff15ae 0xda407283f5028a)))) (q (q (q (w 0x74428a428587e2 0x269c3d241d18636 0x250461f42878f6e 0xc4428f8c088517) (w 0xb745dd8b5f05ba 0x18c45b88b051326 0x347462e42ed89fe 0x2dcc471431b9a3e)) (q (w 0x1f8a1a4c0210d62 0xf3c554435b872e 0x62a1afc2dd06bb 0xf3c572418b8a1a) (w 0xe6e51f83ad06d3 0x2b921b4c2d906d1 0x24cc3e443ad9d76 0x1bf435a867b0e2e))) (q (q (w 0xbd409644298fe6 0x17a2096caff079e 0x7c420b44998b0e 0x8ec6d7449f85ba) (w 0x112e22584ac8a13 0x147e25c89471435 0x1daa296c56f1c31 0x187c15e45858bc2)) (q (w 0x1dc42e187788b0f 0x16de034875a8b23 0x1cca2f0c0750ec1 0xb6433b45e58c3a) (w 0x334c1e783ac8bff 0x1da230fca01096a 0x18fe3ad85e18bc2 0x1d6c534810711ad))))) (q (q (q (q (w 0x9dc06281450eca 0xfe41ff841b0bce 0x1d643f5893b1402 0x17fc33a8ad90eda) (w 0x164431f8a010742 0x23041a441078ef6 0x286c2808e9e8b23 0x105c1fc8591180a)) (q (w 0x17043bc4591896a 0x1ac40028c450c7f 0x12d42c882ef1436 0x16dc3b44591820e) (w 0xecc399810715a2 0x11dc1a441078b22 0x334c65a86228693 0x19dc01043498692))) (q (q (w 0x187c4b08477090a 0x1dc21a4c1070692 0x1d7a242c34909ce 0xfdc20d8ad3014e) (w 0x334c1d383cd03da 0xe9e0838477096a 0x2584669809f0c7d 0x142428107180e)) (q (w 0x264a083c349074e 0x3ad21a4c6910812 0xde61bc802108e6 0x1d642b6848d1569) (w 0x41c3ba82a3057e 0x1b2439942bf8eca 0x125c25c43a78c3a 0x2912204c14501ca)))) (q (q (q (w 0xa6400c8045046e 0xe9e1d3875a890b 0x19b453f8485052d 0x414259867d11a6) (w 0x10241d387590546 0x1d9c3ae85c70ee2 0x1d940838775080a 0xe9e3b180050eb6)) (q (w 0x1d9407281550bc9 0x131c34d44098eb6 0x12241bc4485869a 0x32dc634876886f3) (w 0x12141bc84b5094a 0xde60838761074e 0x31410688df0ed9 0x1d43b48c2515fe))) (q (q (w 0x1dec62b867d11a6 0x30f43b0821d06f2 0x10243b1875b0eca 0x8360838775074e) (w 0xef425a84571d8d 0x1ccc06283a30836 0x1d6c3b6806711be 0x254446984090ec6)) (q (w 0x286c551814286f3 0xf5c5258805018a 0xe9c3ad88d306f2 0x13c43bc43798812) (w 0x1dec13b864d057e 0x1bfc62b8d67058e 0x1d9410e83790cfa 0x1dd41d384090ec6))))))) (q (q (q (q (q (q (w 0x741068771020e 0x83613285ea820f 0x41e3ad81070bc1 0x1a0c2f989b105e5) (w 0x1215fc2c50582 0x116c4bb42c1991e 0x139400242f388b2 0x241c4c882dc86f3)) (q (w 0x10265e38004874f 0x11420dec1bd0009 0x166c002448588ee 0x125e75e80048913) (w 0x13960108d611435 0x12273cc290009 0x328400244f1926e 0x15f411f89808b23))) (q (q (w 0x2b5c2d58db28b37 0x8fc01885c503ea 0x3940a487a5028a 0x840e941f587e2) (w 0x122dbcda100ba 0x25ea0fac59b03ea 0x67465b459b847e 0x166c2db84bf198a)) (q (w 0xc20cec1450606 0x52c07285b7050a 0x1740a283f10292 0x3940a48145033a) (w 0x2bc418d405d87e2 0xecc6d6414b816e 0x7d20cec14907e2 0x20b202ec19d00ba)))) (q (q (q (w 0x17c0e9419d8686 0xa1a1a1c947050b 0x1ef439b87a302ca 0x1cca143c75b0f4a) (w 0x1d6a1d9c73702a2 0x5961d9816502aa 0xece26384b115f9 0x38da25fc1171559)) (q (w 0x1022cdc33d0902 0x132c2cc87b30466 0x2fcc4518ba917ce 0x229444c884b0fba) (w 0x27ac455881f05b6 0x10619e82d9079a 0xcf4020819f1119 0xcf4003860b1b4e))) (q (q (w 0x241c1bd4041803a 0xcf43c88041033f 0x2614002404190be 0x17862638b0e8b6f) (w 0x122f2ca790f75 0x8ec00243d787ae 0x16c62d880048477 0x122cbc5970009)) (q (w 0x166400245958b2a 0x131e26380048b33 0x12266c57d0999 0x15f41f1458f8b1e) (w 0x16a62d4800487c7 0x122d7c5af0009 0xf4c00243cf879e 0xf561ea800487a7))))) (q (q (q (q (w 0xf921f0c57d07c1 0xf7400243e58afa 0xf6e1ed800487bb 0x122d5c5ab0009) (w 0x15f44c0423d847a 0x19e650980048c7f 0x12265c57d0995 0x2c7400246819672)) (q (w 0x1ad659980048d63 0x1236bcb570009 0x2e1c002434d869a 0x1a8635080048dcf) (w 0x12374c57d1809 0x1a6c00246f396e2 0x1bde47380048d37 0x1237cca4d0009))) (q (q (w 0x15f462246fb9636 0x15fe2bf80048e07 0x301a20ec41d0009 0x230400247098afa) (w 0x1c462be8b068e1b 0x1238eca670009 0x2b7c00245658aca 0x1cce2be8c488e57)) (q (w 0x1239cc8f30009 0x15f451947539716 0x1d762be8ba08eb3 0x123b0c57d1909) (w 0x332400247639632 0x1db64c180048ecf 0x123b7ccf30009 0x349c002477395fa)))) (q (q (q (w 0x1de62be8d208eef 0x123c1cca70009 0x34e4002478f9972 0x2a605480048f2f) (w 0x123cdca4b0009 0x1934002479f9b7e 0x1eae67180048c9b 0x12391c7230009)) (q (w 0x36bc00247b9961e 0x1f2e5c180048f7f 0x363a3e8c9010009 0x15f46db47df8afa) (w 0x1f9e70480048fc3 0x233a3f4c57d12bd 0x15f472047eb8afa 0x1fde2be8d848fdf))) (q (q (w 0x123fdca650009 0x370400244238846 0x10be21780048fff 0x12311c6230009) (w 0x236400248059d5e 0x202e68680049013 0x12064c57d0191 0x377c00247fd8ffa)) (q (w 0x860108004901f 0x1240bceb30009 0x18a4002482591fe 0x20be75a80048c53) (w 0xc9a41ec57d1a49 0x37dc00243278afa 0x215e518800490a3 0x12195c32b0009)))))) (q (q (q (q (q (w 0x324400248659326 0x21ce578800490db 0x17ea27bc4f70009 0x7bc00245fb8afa) (w 0xa0e141800483df 0x175a30cc57d0c31 0x6e400245d78afa 0x7c60f880048373)) (q (w 0x190a375c6eb0009 0xc0c002457d8afa 0x82e10580048607 0x12315c62b0009) (w 0xfbc00246438c8e 0x14fe29f800487df 0x12323c6650009 0x18ec002422f845e))) (q (q (w 0x73e0e780048c77 0x120b0c1610009 0x1a2c00246658d1a 0x19ae33580048d17) (w 0x12247c48f0009 0x1a6400245098a12 0x127e24f80048d1b 0x121cdc39b0009)) (q (w 0x4b400244998932 0x1a463488004825b 0x121aec35d0009 0x308400246998d5a) (w 0xbb617680048d5b 0x1243bcead0009 0x484002436986d2 0x187e30f80048243)))) (q (q (q (w 0x120e4c1c90009 0xd7c00243498692 0x1396272800486bf 0x120a5c14b0009) (w 0x17400248879b4a 0xece1d9800480bb 0x74a002c5e10009 0x1e441145e18d72)) (q (w 0x2044597883880f3 0x17aa35cc8310f4a 0xa34021889387da 0x18de31b877e913b) (w 0x16ea2e8c0510ba1 0x155630286030aaa 0x16ee43984c90f71 0x28e05181270275))) (q (q (w 0x49e44a8dbb0f31 0x7e62b581f90ad1 0xf5c1ac8647068d 0x2b42cc4359904a) (w 0xaf610182bc8ad7 0x17f23bfc4790041 0x155c10587830406 0x142c1d8857a8bfb)) (q (w 0x39424681688763 0x57c0a2810c8af7 0x4341f5857a821b 0x1214170410d87e2) (w 0x359c10e8a4285c3 0xe4e1c9889487d7 0x12163198a211081 0x1a1c2bdc72517a9))))) (q (q (q (q (w 0x229e22b8cc6904b 0x25ea457ce950fb1 0x2ac1ef83fb15ae 0x38400a897a916b) (w 0x246418748bb8156 0x2ef245ec8bb116a 0x1cdc10d89e30202 0x34cc00e81df067a)) (q (w 0x1df415187af1a46 0x157445e82eb0a5e 0x1e8c3d288b51c96 0xf4c1f388bb061e) (w 0x392c45d855d116a 0xc3e2d584a48437 0x86c60b8ad70606 0x22ec725897b198a))) (q (q (w 0x17fc181421b8aba 0x86c09284b500be 0x22d44b186e8916b 0xbdc3678415024a) (w 0x792374c0ab0436 0x1eea45ac2770bce 0x22d42e08bdb1416 0xe041d18165044a)) (q (w 0xfe450087b706fa 0x1e9437483cf07f6 0x89610d80db082a 0x1ecc3dd89a30c31) (w 0xf3c1fd85c70b82 0x86c05582f70d9e 0x17fc4848db88dd3 0x1934132876c916b)))) (q (q (q (w 0x1eea45dc0bf0992 0xc5c00e88650222 0x23dc14388bb131e 0xb741f187b503b2) (w 0x1e94199833d067e 0x36c11281690f5e 0x1b3c37488b50f6e 0x86c20a80ab05ee)) (q (w 0x86e10d841506fe 0x207c29681df1bf1 0x2caa112c4cb0b8e 0x1cf47178287822e) (w 0x4c19e83178e8e 0x1ba61de8067063e 0x24740b28663020d 0x1864531812c8cc7))) (q (q (w 0xdfc33186e8825b 0x2ac10d82f701b6 0xa1c46f4619818a 0x186630c801c850f) (w 0x1fa2331c5c7103d 0xf3c13985fb025a 0x9a4055837d120e 0x4b61bf833d0c32)) (q (w 0xa1c3eb83cd03b1 0x1f243af81510f8a 0xdfc18f8619025a 0xef406282f701b6) (w 0x2332096c21b0156 0x4b405580e1002a 0x167c2e586da83b3 0x76605581d901ae)))))))) (q (q (q (q (q (q (q (w 0xf9416d82c11d71 0xf4c16e459f87be 0x274406784cd14c6 0x61c2cf84ed13ca) (w 0x4b405581d909da 0x291c09b41d98046 0x1740a2891d00b2 0x13c029813689db)) (q (w 0x51425c84ec809f 0x324c1ef83e507fa 0x77c4ef44ed9232 0x20c444188190f1a) (w 0x18e4337898b088a 0xc5a2cfc1b504b2 0x167c027816d00ce 0x31418f833f003a))) (q (q (w 0x86c30384ed077a 0x7641ef83fd1926 0x25e2096c0ab025a 0xdfa093c889024e) (w 0x4b60ec8919025a 0x23420ecc44909f1 0x23c41c43178082 0x177c39384c3142a)) (q (w 0xe0447186b1118a 0x1f4474d851b1bc2 0x19f42e5831707ce 0x50c31e88d31362) (w 0x14408f801d00ba 0xf4c0ec84530202 0x1724018833d06de 0x105410d80c50062)))) (q (q (q (w 0x5b439a408f825a 0x50c08081b503b3 0xc5e7068978836b 0x221441182ab1171) (w 0x17a427785670b9a 0xa7418b828d0c9a 0x5b41c083a50ba6 0x48c51a801d0fa2)) (q (w 0x1714080805300a2 0x8cc319829680a7 0x11043df88311032 0x19342f489b709be) (w 0x76412c8127051a 0x12da029c5c500a6 0x14a093c3a302e6 0x14e09381b512da))) (q (q (w 0x1ae414b81591035 0x137c00e87bf0466 0x17a43a9829d0202 0x764146864d0872) (w 0x9541b5804f0ba6 0xef42e28053028a 0xb6c01883fb07fa 0xf941ef82d90602)) (q (w 0xdaa029cc93024e 0x1b3432081b515ae 0x49c2e283fb00a6 0x324c1ef803107fa) (w 0x114e0ac883a80a7 0xe0400e85670b9a 0x17a41bd875309de 0x13c146864d0872))))) (q (q (q (q (w 0x6d40a2805d06d6 0x19c433989b10c36 0xc409385c500a6 0xfec1fe82db1926) (w 0xf7c16c830107ca 0x49e2e2883e80a7 0x14c56b86c90e89 0x31404783df07f6)) (q (w 0x2ac01280e10436 0x2142029c12d082a 0x65420a819307ca 0x4b40128053032e) (w 0x64c3e9408f8156 0xf820dac197032a 0x64c21483ef1a06 0x2d7a180c197032a))) (q (q (w 0xe946328b0305aa 0x19c009830118ba 0xa343e28e19003a 0x1b0c3ec8159036a) (w 0x286c2524013830e 0x2b5c632850507f6 0x8c04780131806 0x105401280e100a6)) (q (w 0x1f4c055821b025a 0x14c0c98195032e 0x2ac0968415004a 0x121431988108027) (w 0x96470883e8047 0x14e3a48b350959 0x13e0a2804f07e1 0x104a047c5a91479)))) (q (q (q (w 0x2ae16f84af12de 0x82070c0131001 0x14342f5412d87c6 0x6561cb86348327) (w 0x65e57f80131849 0x210a0dac0750f4d 0xb2c362421b80ea 0xb2c08142d5859a)) (q (w 0x3144a44103859a 0x368c42443018836 0x1740aa81590e82 0xf860a2882b0f4e) (w 0x27aa1f2c4c70a59 0x104e1eb833b1a12 0xe240b189871641 0x120c4248787118e))) (q (q (w 0xb2c164845708ee 0x105610d87a682c7 0x19ec50d8647078d 0x2b84386897d05de) (w 0x1714429443987ae 0x308c16e85ab090b 0x287c1fb867b035e 0x10bc21c88450ff6)) (q (w 0xcd45f143f7898e 0x19ec0d78c2305ba 0x3064276c4c7085e 0xfde26383f707a6) (w 0xd0429487b90909 0x11cc61184ed0356 0x211426383f71436 0x8b453943f78872)))))) (q (q (q (q (q (w 0x2ac442a8633109e 0x115c50d847708f2 0x213441582cf0596 0x21540a28c56845b) (w 0x214c34383490972 0x77c29185c50dea 0x1fe441582cf0596 0x2114415821d1026)) (q (w 0xfdc42687f90872 0x280416c84968873 0xfdc21c884f19a6 0x121635888548873) (w 0x8b61fb822d0871 0x212a132c26519dd 0x201420a43f78b86 0x172c42284230dce))) (q (q (w 0x1fe42b183f710a6 0x86a20ac22d1096 0x213c3d387f91b2e 0x9941af421b882a) (w 0x170c42986e70836 0x132442583d70812 0x211210dc22d0436 0x212c10d82658b96)) (q (w 0x15bc0c1421b845a 0x131c19d87d1085e 0x1a1c1f084b2845b 0xb2c1528a730dea) (w 0x1056427882b059e 0xb6c21cc47b1781 0x19c3a083e7010a 0x105442a87a70ff2)))) (q (q (q (w 0x54409822d109a 0x212c2e288531086 0x1ac2042c8450b96 0x147442a853102c6) (w 0x20ac167822d94e6 0x212446386a90dde 0x105616482cb0436 0xb7423dc3d30dd5)) (q (w 0xd0433d81af1846 0x2bd43dc8529066a 0x105442684c7085e 0x172c429884b010a) (w 0x21642788450b8a 0x2bd433d83410a51 0x1ad457084c7085e 0x37ec3c3441587ae))) (q (q (w 0x3140b087a71026 0x86c424841b0cf6 0x21224bc97d07ae 0xcac42a44ed8eee) (w 0x125c42684c914e6 0x190404283d7059e 0x231c35486ef0d5e 0x213c165821b1092)) (q (w 0x213224bc4ed0592 0xb3c24b8415045a 0x1aa437780851056 0xb2c10d8849118e) (w 0x19ea116c2c9109e 0x58c1e384158aca 0x20ac4268a7310aa 0x212c57086a90dde))))) (q (q (q (q (w 0x231c11688530b86 0xb24165821b1092 0x2141eb82cf109e 0x1e5c1a087d082c7) (w 0x58c263842f0cf6 0x214c2e1884b15c2 0x58e04283d7045a 0x8b622b83810601)) (q (w 0x4043d3815900de 0x212441588fd1406 0x210c04283d70436 0x8b40c642c982c6) (w 0x12c08f87a707e2 0xcf41e386790202 0xb2434580fb0cf6 0x2141eb81631086))) (q (q (w 0x1e9a025c21b1092 0x36240808a35045a 0xcf44cd852f0cf2 0x212441585ff1b4e) (w 0x2161eb804b0436 0x1e9c0b1c0750ff1 0x216042818d9086 0x19ea10dc5c310a5)) (q (w 0x2162b280850eee 0x214116c5c51089 0x33543958d1c8593 0x238c0a543018ae2) (w 0x1d442186f319aa 0x214c3fc85cb1096 0x21442287a70592 0x1174574404b8096)))) (q (q (q (w 0xe0442481530206 0xc6c0a581ef0ab2 0x305c66a8855051a 0x13fc43986f310ca) (w 0x8b2042c04b108e 0x11745fe41ef832e 0x279c6eb8de2845b 0xb262638a9f0f56)) (q (w 0x21442981ef0319 0x6360d782c0810b 0x1e9c0ef86f105a9 0xb3c165881303df) (w 0x212a16ac04b108e 0x82132c08504ca 0x170c429869101fe 0x994042884b0096))) (q (q (w 0x5645ea8812892f 0x1b34343845d1056 0x211c08189510e4a 0xfdc42987a70096) (w 0x2124042849710aa 0x25440a288248207 0x8421f893b0d9a 0xb34165861f08ae)) (q (w 0x21402588471056 0x125c42a810304ca 0x204c042884b0436 0xb7411e86fa810b) (w 0x14a419f83310cf6 0x131c3dc89d915ea 0x212c3fc82d5109a 0x171442980150b96))))))) (q (q (q (q (q (q (w 0x1212081c843108a 0x21243a083bb167e 0x146c1c08125120e 0x12c423882b06f6) (w 0x2164218813010a 0x1e9c1f080c5050d 0xb3416583cf0836 0x86e02588471026)) (q (w 0x54042833f0829 0x216081821b1086 0xb2c04281ef1099 0x12c4238813059e) (w 0x65c425404b8ff2 0x40c02588530b86 0x12e3d381631086 0x21602585c71095))) (q (q (w 0x40e19a8a8308a1 0x2112025c5c90095 0x6d4421804b032e 0x1baa025c0850ff2) (w 0x12c43d0808587aa 0x6041a2837d024a 0x9b42444163838a 0x1bea0dac2c1098e)) (q (w 0x7be16084c704da 0x6d40f7855307bd 0x2f8a0dac00d0582 0x131c28a82d702c6) (w 0xb040c686f7038a 0x1c145b24163836a 0x19ac136848905ba 0x7160e284c70a0a)))) (q (q (q (w 0x9b416485b30edd 0x131c0e281630962 0x58e0da86f70582 0x71637d823d0301) (w 0x1f4463386a70689 0x6340da81c502c6 0x1a820b1c4c70582 0x98c64f85eb0aa2)) (q (w 0xb7461185b70356 0x12d20dac4c718ce 0xf7c0da41c58bf2 0xd1438e800d0f7e) (w 0xb74175831305de 0x58c2638c670fa2 0x16ac3b185e6836b 0xcfc3b941ef836a))) (q (q (w 0x340428a80270302 0x9e26385610332 0x28041a2800705f9 0x16dc1ea83cf004e) (w 0xb640b18c670fa2 0x7bc26381b50df2 0x31e454f8c9e8437 0x131c2ca81b50df6)) (q (w 0x9c468042638436 0x158401381990836 0x319c3e885b704c6 0x6d437d82d902c6) (w 0x9e10d81ef098e 0x341a283750ecd 0x58c63387d1004e 0xaea013c4c7036a))))) (q (q (q (q (w 0x36f425a83750e62 0x279c2a885af0c06 0x6d437d86f9004e 0x58c26385b70fa2) (w 0x7cc2d7880c804f 0x36f418883b905ba 0x8438e4199896a 0x6660cc86f90bf2)) (q (w 0x19f414a82c51021 0x6d631c88d30cde 0x1af40da8e051c5d 0xaec0b78b47197e) (w 0x36f430183a3053a 0xc40a285af0ece 0xbd44ae82dd12c2 0x131c119819905d6))) (q (q (w 0x1524013820103aa 0x6660b1854f0692 0x165c37d8a2b0389 0x58c263854f0332) (w 0x6d609282e48333 0x6d40e2c4e70969 0x7be26381990dae 0x86e175833105b9)) (q (w 0x66436b841d03de 0x86c0e2419982c6 0x10740b184c7036a 0x2d441ba84b4836b) (w 0x10740da82db0df2 0x1d9a0dac163098e 0x1e3c1d941c5898e 0x1be43a98a01038a)))) (q (q (q (w 0x66426382d905b6 0x71601381b50a4e 0x21b411d81ab0a51 0x2bcc0da41ab898e) (w 0x340f441ef838a 0x1c740e08c9f0f7e 0xc4c17787531936 0x58c26382d71846)) (q (w 0x6d410085270332 0x9e0f781c5004e 0x12d20b1c5c7106d 0x843484199996e) (w 0x7065278576836b 0x32da0e2cbb50285 0x27120f4c02d079a 0x25c3ad41ef874a))) (q (q (w 0x124c1fc841a812f 0x86e4ab81428403 0x1d9439f814f0f49 0x23dc2f7414f82ca) (w 0x98e08b821a82cb 0x632087c0dd021d 0x1ffc0c1418d85f6 0x153c20e833904cb)) (q (w 0x131c34d84a718ce 0x1a64350426d831a 0xa1e263800d07b6 0x1762165c6ad094d) (w 0x1dbc00781ab0396 0x17720d5c01d098e 0x97c31085d10046 0x8ec2cb859d184e)))))) (q (q (q (q (q (w 0x742a58cbf0356 0xd8c586804d045e 0x14402a81e7083a 0xb6c0c682870306) (w 0x9c26382cb18ce 0x2bd43dc800e809b 0xb2c63381e7098e 0x994136804d098e)) (q (w 0x131c1658c67031a 0x1e040a1404d8f36 0x1aec5ef40558096 0x6ae16f89888307) (w 0x6120c1c1830ae5 0x171c01884090ffe 0x73407c41cb8b96 0x73605c816f04de))) (q (q (w 0x1a3211dca590039 0x22a443a8e510b92 0x9965b6852284bf 0x138c18f837f14b1) (w 0x9dc4f782750a46 0x130414c80ef0ce2 0x1a3440788ad16da 0x1edc05680a70202)) (q (w 0x20ec03c87951046 0x21d2056c01d023a 0x2bc05385c90836 0x97c26440a7815a) (w 0x29c45285c7085e 0x1acc5b6801c814f 0x16742d488b9054a 0x166470384c708ae)))) (q (q (q (w 0x8f43fe842f08a2 0x20ec41180a707ba 0xf640dd841a815b 0x2b412fc5c910ea) (w 0x38d43fe40ad801a 0x99400e426d9ca2 0xc7c2fa87251376 0x130439c845508ae)) (q (w 0x10bc26388ad0b3a 0x16a445c82a504da 0x381c1ee823d0b32 0x208c41d80a70ffa) (w 0x340568c7704be 0x3b4c43140a784da 0x11744a18c3e815b 0x99606a859084bf))) (q (q (w 0x368c736426d90ea 0xa1e3db8c6310c6 0x5c43a886c90f6d 0x5bc6314287850e) (w 0x2db42c081fa82df 0x221400e882308ce 0x2d3c45c87950f6e 0xf441ca8ae71076)) (q (w 0xa1c00681bb014e 0x2b5c45b41bb8476 0x32c2ce87790eea 0x21d41e28bab1a32) (w 0x221445c84670376 0x29c3db8b5b0f2a 0x6ee143883b0b4a 0x29c4b087091c69))))) (q (q (q (q (w 0x6ee0dd85c910ea 0x172443a872d0332 0x5d40dd84b883f7 0x39aa165c1fb050e) (w 0xb2c26281bb094a 0x172443a81fb0ea2 0xd2445c41bb8f6e 0x1747038e510256)) (q (w 0xa1c3ca80a7110a 0x7ee0dd826d080a 0x9b60dd85651ca1 0x9f413c817d1599) (w 0x18e40e281db0cde 0x21d421080cb0e32 0x22b40dc882300f2 0x20ec11d826d004e))) (q (q (w 0x24c0fd87751cc6 0xa1c5ad87951136 0x1e60dd80a70f6e 0x381c3db81b911f5) (w 0x224400480bf003a 0x56415541bb80f2 0x76c2b2887483b7 0xa34411864d1172)) (q (w 0x22443db80a7110a 0x6ee0dd883b00f2 0x1db40fdcd350c99 0x115c45c8e070416) (w 0x234c36884ab0782 0x159443a85d5060e 0x20ec0ac81bb0eea 0x1edc0538885047a)))) (q (q (q (w 0x184a03cc0791122 0x12c30a41bb8096 0xa1e025868e84db 0x25da165c04b0d25) (w 0x12c34a42cd8096 0xb560258648859f 0x1832172c04b0c11 0x12c12742fb8096)) (q (w 0xc1e025870e849f 0x692189c04b158d 0x12c32941a58096 0xd1602585428673) (w 0x6221b1c04b1af9 0x12c6bf41898096 0xe56025893286eb 0x36521d9c04b1bb5))) (q (q (w 0x12c23543b98096 0xf16025876a8777 0xe1a1f0c04b0941 0x12c17943878096) (w 0x12e025858485e7 0xc2096c12d1925 0xe842de402b8056 0xe6e1d0839a87ef)) (q (w 0x1be407784df17b1 0xf9c1bf8b6d07fe 0x394470387510fa2 0x14408f879500ce) (w 0xcf422684550202 0xfe63db88231076 0x19c3a889071469 0x228a20ac01d0f6e))))))))) (q (q (q (q (q (q (q (q (w 0x87c4cf874d10de 0x20dc3c880411a22 0x47c080836f103e 0x9042614041803a) (w 0x39c257840b0286 0x19b449f83170d62 0x2c0433e868511a6 0xc42e2801d1ace)) (q (w 0xa74302863281cf 0x4944628a0501ce 0xdec28d83e70702 0xcf42e580410fa2) (w 0x112402881010062 0xf4c08f805d082a 0xcf44ed83d7003a 0xcf4465404187a6))) (q (q (w 0x20a40ad882081cf 0x28d210fc8111046 0x104006802d06c2 0x344220ac4f9023e) (w 0x1be40e484c9153a 0xb4073841505ba 0x13e4020800d023e 0x12b425988328393)) (q (w 0x19cc336893f0cfa 0x4041fc821f052e 0x8c50d845700ba 0x7450b87d113d6) (w 0x1664119838100a2 0xdec1b082dd07fe 0xb4073833d0392 0x13e4020800d023e)))) (q (q (q (w 0x2c142e2849a87f3 0xffc2cc823307f2 0xdec018836105ba 0x27ac50d81c9142e) (w 0x104016805d01ce 0xcf400684f9023e 0x39e17a89188083 0x39c0e4c5c90061)) (q (w 0x101430540e78082 0x5221fcc33d000e 0x14ba085c91d0216 0x39e220ac33d1446) (w 0x57c25686dd0c82 0xf34238841b018a 0xe041d088e3111a 0x22ac20a879119f6))) (q (q (w 0xfe401885c7103e 0x39e0738da70082 0x2ef47258a170449 0x10419e87a50f46) (w 0x285c018415f8202 0x1cf45de82250b92 0x404020833d00ce 0x2b120afc8c502be)) (q (w 0x89440f88ab043a 0x171c0188a171c6a 0x104080833d0b92 0x20da073c01d01ce) (w 0x39c2e3863f142e 0x39e12a8041067a 0x182a112c1970061 0x13e2003c33d000e))))) (q (q (q (q (w 0x2ecc2cd40e781ce 0x24a41bb43f9867a 0xfe4009852f05d2 0x15f2003c007067a) (w 0x47c020833d001a 0x39c0038a1701ce 0x200423f4007867a 0x57c50240e78ec2)) (q (w 0x238c4838cbb053a 0x6a451a88cb0a36 0x39c2268013079a 0x740038041067a) (w 0x1040e484f9023e 0x1c6c68e48800f 0x1065a28007030e 0x2102073c3d708a1))) (q (q (w 0x57e3de889702b2 0x51c0ac861d112d 0x21020a3c7bd1082 0x1ef40a3875702aa) (w 0xcf6287801c828f 0x12614a8049052d 0x54444885450ee9 0x1edc2d286bf02b2)) (q (w 0x73c29d41519076 0x28bc41c41cf90ca 0xfe622987b686ef 0x105640881590f45) (w 0x1b6a20ecd1d0a51 0xc340df44218b8e 0xb1416384070492 0x15520dfc67d0da2)))) (q (q (q (w 0xbca124c2b717f2 0x8a46bd44078722 0x5360a688308453 0x8aa068c2fb01a1) (w 0x1dfa115c0d9005e 0x106a224cad90e22 0x3252060c0c11cf6 0xcdc61d444d81b2)) (q (w 0x11561ed856a88a7 0xc72235c4c90d01 0x18416e800b05e2 0x12f448e400b80c6) (w 0x2b62030c14506aa 0x5a40a784b70066 0x5a2019c14500c2 0x1132030c145097a))) (q (q (w 0x4ce25b8ad90266 0x3f407b80bd0015 0x4cc48e802f0456 0x514019806101b2) (w 0x2c25e83f08017 0x3a44446400b828a 0x18620a881a8067 0x4ce072861d029d)) (q (w 0x51448e839f0291 0x392115c00b0632 0x8ac01781690c3a 0x2b6409684188457) (w 0x2f409284b908f2 0x36407b800b0012 0x30411581450266 0x240a2813301b2)))))) (q (q (q (q (q (w 0xa341b540098456 0x30ac01981690b86 0x5a411580d901fa 0x113a004c009028a) (w 0x22ba005c3d9023a 0xfc4004800b197a 0x171c60880328017 0x1204003811f045e)) (q (w 0xfc40b48009115e 0x163424040c18016 0x2c06080d50172 0x2e48e83f102d2) (w 0xf6408e82e1028d 0x36c07e40c187e2 0x3c01c8087038e 0x2ec05e8c9d05ba))) (q (q (w 0x164027811f066e 0x3040af88af0906 0xfc40b48009028a 0xaf2060c00b123a) (w 0x1640ec813b0176 0x21c188844701b3 0x34ec16e80390112 0x5a40a28059066e)) (q (w 0x21e2f6891d07e2 0x3de240803904dd 0x3dc09c82530411 0x22bc05c83d90c5e) (w 0x5a40048145010e 0x21e2f6891d07e2 0x21c08f811d115d 0x241f8800b0182)))) (q (q (q (w 0x11e40a284b88017 0x17840a440878016 0x2e005808701ca 0x21e63184490971) (w 0x30611f81451b45 0x5240058145010d 0x180421f40878182 0xc94354898b0c1e)) (q (w 0xf241f140c186e6 0x3de16d836106ca 0x1cb405e81d9115d 0x51407b82dd0402) (w 0x36c48e83f10012 0x17041b540f782d2 0xb6c1da8327025b 0x13407b80af07c6))) (q (q (w 0xe042f680c11da2 0x354c00585a300c2 0xc4400482ff05be 0xef4043816901b6) (w 0xb6c4f483b48183 0x371a07bc3e30bae 0x132099c26f015e 0xadc00740f781ee)) (q (w 0x262c29581398572 0x3b441b983250d52 0x4cc457805901ee 0x1c2c060815f17f2) (w 0xfc41c08145077a 0x354c00585a3123a 0xc4400482ff05be 0x106c043816901b6))))) (q (q (q (q (w 0x306043816901b6 0x105a07bc3f91121 0x3046074133879e 0x1ab2043c08702d2) (w 0x24740b4890701b6 0x65c01985c7010e 0x16ac2cc40c1810e 0x5220a3c3cf0277)) (q (w 0x3041d1814f02de 0x3845084087810e 0x3860438dac8183 0x1b5441f41498922) (w 0x3c6078808883b3 0x3c60e85111805 0x5146c380370072 0x80648e83f102d2))) (q (q (w 0x221c1008265115d 0x12f40b480090042 0xa3c0084209828a 0x2e426280f90ab2) (w 0x16e44ca422b81aa 0x2c3410080571532 0x20f443c822b115e 0xfc4004873317f2)) (q (w 0x51425e8169123a 0x36c06442018412 0x804245803904de 0x24741f880090412) (w 0x3260a284bd02d2 0x106c16e80af19e1 0x80606a80b9098a 0x51425e85c70065)))) (q (q (q (w 0x1fc16e4209810e 0x4fc2928207017a 0xe415e80d9001e 0x1646c3808d006e) (w 0xfc40b48145115e 0xaf4046407f923a 0x4fe02c85d301b3 0x1a44443826500fd)) (q (w 0x2c00480c90412 0x51404384bd02d2 0x95c06c407f8292 0x106c07c80af026a) (w 0x2e406a8087028a 0x13145fc82dd00c6 0xdb429881d6815f 0x163405782008193))) (q (q (w 0x2be05c80d5028a 0x73420f803b04dd 0x240a280af123a 0xee06a81a901aa) (w 0x2fe409683ed0eb9 0x2c0cb80210e12 0x2be07083f100fe 0x4fa06ac28d1125)) (q (w 0x3e42e982570272 0x1c2c20d83e3017a 0x21c005814501b6 0x384457891d07e2) (w 0x4b605780090076 0xb72099ca710265 0x95c07c81330192 0x3b44007832504ba))))))) (q (q (q (q (q (q (w 0x1f4401b80390406 0x14414e8089011a 0x4dc02785d30202 0x168c0308087028a) (w 0x1fc0cb8d530016 0x2401d88af00b2 0x2bc070891d07e2 0x514078404f825a)) (q (w 0xec4578059010e 0xfc4027891d0012 0x71c07e405181c2 0x36203fc0370122) (w 0x514028807f0272 0xec4578059010e 0x13c05d891d0012 0x341a028c0e107e2))) (q (q (w 0xe400782dd040e 0x144044808d006e 0x2bc02780bb017a 0xfc448e88af00b2) (w 0x2c004814501c2 0x5a2004c03b010e 0x22c2004c00901c2 0xb64417400b8b8a)) (q (w 0x141423f400f893e 0xb1201bc69110ca 0xa2c1e0403b8542 0x1462638182809f) (w 0x11a03fc2ab002d 0x1bcc2ac408789de 0x236472887c8113 0x2360468ac5112d)))) (q (q (q (w 0x15d2048c0a70df9 0x15d2053c8830fb6 0x209c444879908be 0x2be01885c512ea) (w 0x8f4069811d1861 0x115c3e540bb87ba 0x28e0fe80a2817b 0x1fda064c9610969)) (q (w 0x171401840d99da6 0x19c7148e3881c3 0x3c606c801d0fbe 0x3e61e78a9d0c45) (w 0x3142c7890504c5 0xb72096c41f082e 0x4b417784df12fe 0xb741138996825b))) (q (q (w 0x1c8c54f8c091a7a 0x4b607c8a4f025a 0x4ce168863b1a39 0x1d0c0ef80210259) (w 0x218440a801d00ce 0x55c76980f100a2 0x140c5bc40519da6 0x4d60cb8050825b)) (q (w 0x25e209bcc4f0569 0xe7409b4135826a 0x2ba09bc2c9098e 0x2c41be82eb17f2) (w 0x4fe2078e048273 0x35e415182631cb2 0xc400e85c51bfe 0x4d40cb8137015e))))) (q (q (q (q (w 0x2ef20a4c0f100a2 0xb74247829d1aae 0x13646bd8b8d0426 0x52412482d110a2) (w 0x45c09c837d05d6 0x4dc09a8197003a 0x378209ac0f100a2 0x65c00e8135074a)) (q (w 0x65c018812700a2 0x18b45fe405180a2 0xa04077413590d2 0x21843c4810703be) (w 0x216c013861d0a72 0x740338743026a 0x21a4152886702ae 0x3b4c40a85f1105a))) (q (q (w 0x1072077c05101e2 0x3419f85090fce 0x140437b4107898e 0x8f437d82dd05d6) (w 0x195c0cb81071012 0x4d62638a9f0e52 0xbd400e80f316f9 0x3ba079c97901de)) (q (w 0x4fc4ba4137832e 0x25ac15281db04c6 0x49c0ef80670e8a 0x4dc018801d0016) (w 0x144077813501e6 0x8c0e2400b81e2 0x38a43a3405184b2 0x2164435801d00ce)))) (q (q (q (w 0x672005c00b1da6 0x3be0e18d53090e 0x56425e800912e9 0x3bc08583a5028a) (w 0xc40938ed30016 0x72005c00b0012 0x3c61c480ef8222 0x2052079ced310b5)) (q (w 0x364461241359da6 0x1f7c3f584cd026f 0x1faa09cc0d90016 0x11943e04137826e) (w 0x5262a281d8827f 0x206a0c1c00b0159 0x3c640a882701e2 0x6761c481bf0ad9))) (q (q (w 0x12ac0c884590595 0xe3c1c885db04fe 0xa7c00e8111121a 0x19f436884b30542) (w 0x199a0d4c7cd10ba 0x62404c82390376 0x7410e806d165e 0x64062804d10c2)) (q (w 0x6a4469866d11be 0xc476987cd10b6 0x3c60788e730b8a 0x222443e83cb01dd) (w 0x60c09c800b01e2 0x7cc364874281df 0x3c6152840d10d2 0x19f43368ed70531)))))) (q (q (q (q (q (w 0x17c443080f10966 0x9c0c18ed3102a 0x381a077c13901de 0x242c08840f1832e) (w 0x206c4bc82f5003a 0x14c42db4183904e 0xa7c14481f903aa 0x19f4259890d0542)) (q (w 0x18f446989b10cba 0x1f4a0c4c21d09ae 0x5b43d58c9d0e16 0x15d470288bf08ae) (w 0xc405786ab00fe 0x19c0628755009a 0x225400e8189004a 0x3c40c1889f0fda))) (q (q (w 0x2be005813901de 0x2bc0c4c5c50449 0xa2448640af81de 0x746bc821d0353) (w 0x19f425982a1053e 0x135c31e88d30cba 0x11a0ddc7ed113e 0x18440dfc39109f6)) (q (w 0xb94150829f05e6 0x33410e806d177a 0x746bc840b0aea 0x31400c8c250062) (w 0x1fb444a81bb004a 0x3c40c18117113e 0x624057800b01de 0x65c4bc402581de)))) (q (q (q (w 0x1e640f98114815f 0x33615282a3117e 0x12cc33e866d1c19 0x62408b80cd0307) (w 0x9401380f1015e 0x2e07781390016 0x3bc005819710d5 0x20fa012c3090017)) (q (w 0x2e012800b0312 0x17144ba81490e89 0x56402e80090062 0x49c005813902aa) (w 0x2e00580090062 0x961c1846d0959 0x9e430b83c5070d 0x40c61d40af804a))) (q (q (w 0x1bfc0ce40cd8946 0x2a201dc67d0076 0x9c45e1886d13c2 0x131c026818d0812) (w 0x364769800b02ae 0x17046c98114809b 0x1f7a077c04d0016 0xf94077804d026e)) (q (w 0x312a026c00b009a 0x2d2077ca1b12b6 0xbac38d40f182b2 0x4560578c3e8207) (w 0x209c08282a30305 0x1c5408787de826f 0x2c00384cd0e52 0x43c0c04139809a))))) (q (q (q (q (w 0x43e394800717ca 0x4e606c85c10271 0xf5c0878e31150d 0x27bc61c410f800e) (w 0x396433883a506f6 0x1e6408282a3062e 0x35e400e88b1104e 0x4cc39d87148293)) (q (w 0x1c0a484830e72 0x27e2099c4c1021e 0xe944de415785d6 0x1c5433e8c430e8a) (w 0x55c240873915aa 0x4cc45f82a50292 0x43c00388b1104e 0x2c00e8d790982))) (q (q (w 0x1ca438a4157809a 0x11a0acc007085e 0xa41c080d7085a 0x2c5c27782f9137a) (w 0x1c546ce8b1703a2 0xe5445f84830e72 0x22dc09b8799003a 0x1c087815902ae)) (q (w 0x227c09c800b1ce6 0x22c444a882706d6 0x3b5c10d4029809a 0x3b4c4308c75081a) (w 0x1e6a09bc135009a 0x2c09b8157818a 0x61c34041378272 0x60e40b8739078e)))) (q (q (q (w 0x3a3c22b8abb10d1 0x7403a8d7501ce 0x2b8409a8029026e 0x3cc09c800b07ae) (w 0x102209bc02901c2 0x1ce41e38185030e 0x4da0c4c3d70906 0x134c3f240f181e2)) (q (w 0x43c070413782f2 0x2c09c80f101c3 0x2ec45740298052 0x38401486508177) (w 0xa441f800b0272 0x11dc1ac84b48053 0xa400e8e4501c3 0x20ba078c00b01b2))) (q (q (w 0x9d20bcc47308ea 0x8f422a8283124a 0x60c340802d1c62 0x5e440b80e7078e) (w 0x1a940bcc3d715c2 0x364014804d01e2 0x178463640d98016 0x386070817881e3)) (q (w 0xc42e2813302b1 0x36409c804d021e 0x310c3a241338016 0x2b540a4867d0652) (w 0x5646bc82a50982 0x17144b589791162 0x741d0810f0062 0x1340998ab11436)))))))) (q (q (q (q (q (q (w 0x364014800b0272 0x3640878031024e 0x13da099c00b0272 0x364014804d08ee) (w 0x286a0a4c00b0272 0x364014895b141a 0x35e456a41798016 0xa9425984c10cfa)) (q (w 0x25e470388b102b2 0x43c01885c512d6 0x36409c813302f2 0x49c0a4800b009a) (w 0x4e406c810f0062 0xe8c4de404d8016 0xc42e287450e2a 0x1c23c8739021e))) (q (q (w 0x11e439c86c302aa 0x4e4087804d04aa 0xa400580d9000e 0x5bc25d814e8017) (w 0xbdc2134029828a 0x36622d82ce809b 0x25c425f81ad1d8d 0x19f433f866d12a2)) (q (w 0x2f44161410f854a 0x2c3f441278a62 0x4e60608ad88267 0x24aa0a4c00b1c59) (w 0x55608b8889022e 0x23320acc00b0292 0x22fc3cc848301ce 0x26ba0b7c1050202)))) (q (q (q (w 0x170c1eb88ab1d1e 0x5240b781011226 0x566099800b02b2 0x5be3cd80df084d) (w 0x27a4302858f189d 0x293c3aa41798a92 0x30bc2d78a2500ce 0x742a4817913d2)) (q (w 0x20244718a3482f3 0x159417b80f90d3e 0x132434d8c0a831b 0x22540608960833b) (w 0x39cc0ce8179031a 0xbdc05f4179919a 0x16642d880c2817f 0xf6c06e86230166))) (q (q (w 0x2c340918715047a 0xfd41d1861d138a 0x2fc44a86c90eaa 0x1e62059c1791ce6) (w 0x12f43aa82a302e2 0x35e443b8067177a 0x225400e821d0166 0x5e445b8e73017e)) (q (w 0x4cc00588bf119a 0xb72059c14902b2 0x6745a080f90bfe 0x1dc41fa874c817f) (w 0x2fc46640c3911a 0x2fe099800b17d6 0x244a06ec00b17d5 0x3141e840f9809a))))) (q (q (q (q (w 0x2c340e286db0db2 0x18741d18433138a 0x1b24061874d0502 0x30e2e1888d1226) (w 0x1d345de81710865 0x21dc03381df097a 0x7410e80c30952 0x170c07480f9111a)) (q (w 0x2cc05f81330016 0x3a3406e81590292 0x1022059c00b0166 0x1c1eb80fb030a) (w 0x38c42c840bf885e 0x1c07d80bf030e 0x2c46683d717d6 0x191a059c0b30266))) (q (q (w 0xa05fccc708ae 0x359c12182210446 0x19bc33e84bf18ae 0x237c10d863911a6) (w 0xe08b82a50336 0x225411980bd1401 0x18e433781bd097e 0x2f608b82a511be)) (q (w 0x12b41c085651c35 0xe4c0de869f0da6 0x30e44485ed112a 0x280455e87050835) (w 0xbdc20f82e90186 0x222415280bd018a 0xf4468540bd904e 0x3761bd833f0662)))) (q (q (q (w 0x31417b80c31016 0x219c05e88b70006 0x227c09985171ce2 0x17b441382a51112) (w 0x209c015800b0166 0x2f605985ed0016 0xb8a061c8d51acd 0x216207cc2a5045a)) (q (w 0x13607c887d009a 0x7bc47c85651011 0x19c2e18ec90e9a 0xbdc06e40fb803a) (w 0x226400180c51016 0x145c07485c31d92 0x3ec026892b0bda 0x2cc0058ed31c5a))) (q (q (w 0x2c4668133017a 0x1362898abc8007 0x28d4026869f1129 0xe940f787151422) (w 0x3a403a88670d16 0x19c10e80c50eaa 0x275c00e8ac50436 0x2f625482a50bda)) (q (w 0xe841be82e90099 0x14cc12282be809b 0x3b4c764804d01d2 0x2f42e1888101f2) (w 0x55415285ed0952 0xc059800b0292 0xe00588cd0266 0x1c5423e834108d5)))))) (q (q (q (q (q (w 0x4e43bf404d8f32 0x5bc2e189af111a 0x19e407380df009a 0x4041eb87fd0f36) (w 0x17b40058105119a 0x2cc0a480030266 0x191c22b85f4809b 0x10242cc84c90b3a)) (q (w 0x19bc4b882970466 0x55c0a140bd87ae 0x233415280bd0c72 0x4cc0058149009a) (w 0x2862001c0030166 0x19fa026c41f0d5a 0x10ac24e40b3837a 0x1e5c0b0802d1b3e))) (q (q (w 0x2982016c3d7001a 0x25622e80951566 0x2f9c30584550f91 0x33e419d80070242) (w 0x1be1b7806f12ce 0xe00580030b7d 0xc004800b1199 0x178c2da8a4e8007)) (q (w 0x1b0418d400b926a 0xc6a05ec0b70452 0x161c66a806501d6 0x9dc12d840100a2) (w 0x106c60b8b05018a 0x2f45278703064e 0x13fc00585c90062 0xc6a005cc7b0006)))) (q (q (q (w 0x13fc05b82290a32 0x14404f8a4e80a3 0x2c2668c5880a3 0x9cc20d400b8006) (w 0x13fc4324065864e 0x2f60c5814a813f 0x1a402940dd8006 0x74342893f18d6)) (q (w 0x9dc1768213058e 0x24fc2d34053982e 0x84c1638685051a 0x298a034cc1704ee) (w 0x1a431883b704ce 0x27c60b80530062 0x2c06e83810a8e 0x21cc18d40538006))) (q (q (w 0xc00580b70452 0x1bcc527406980a6 0x2c0298069013f 0x2fe40bb400b8006) (w 0x34f401e8b81040a 0x141c28283810712 0x2c47d80030016 0x30f468d801d18f6)) (q (w 0x3cc0018a3701aa 0xbcc255403d8392 0x237c063804b05ca 0x1b403888d3127e) (w 0x1f343b4867d0d0a 0xe44486885d102a 0xf2c00e88fb0712 0x2c05a800301aa))))) (q (q (q (w 0xb741a585eb04ee 0xf42f185b50e12 0x36201ec1c90006 0x9f413c844b0c2e) (w 0x8740f584350862 0x1da469e804702d6 0x216442e88630f9a 0x35451b8b4b00ea)) (q (w 0x37c402588ec80a7 0x1b403888d3127e 0x1da4486867d0d0a 0xd2c03a88630f9a) (w 0x178c13b85b505ba 0x14c26884ef0bd6 0x7463880d50e12 0xc005803d0392))) (q (q (w 0xa9408784b2807b 0x218c40a88690c5a 0xf40798ed310b2 0x193c40a403d8016) (w 0x1e2431d83ee80a7 0x15d422b845f0416 0x384c2d4843d1da6 0x35945bf81b50062)) (w 0x2cc2594069803a 0x2b41c48869054a 0x29c3cb00a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648864107700828045351),(1,2031647),(2,1121525515335147634),(3,14698537099),(4,1761313),(5,596756922666759280330923048991),(7,75264155653179249926963314),(8,98967590600851),(9,14161666199),(10,16711803015),(11,562999987039322144),(14,46),(15,6678442016945168629896),(16,995415378846400626),(17,16912711741),(18,12987070831176561827872),(19,1058472921126355058),(20,1013430876330237985),(21,9298194960925038436384),(22,41875570509840670012926415618123587698),(24,1753174),(25,126458870415393),(26,5111736740242307566282292647551008),(27,1139547610426335346),(29,560805281397808215825753889620395223695392),(30,571996006039452327124062699551),(32,8670960626971927199878),(33,1121528264047386777),(35,279805884528870633537433624608),(36,1414163272303001611),(37,16617317561419300461217300369379508230),(38,968387733029568626),(39,309514329630174497402702463008),(40,1139547611097522321),(41,41875550185333847411802165501870997535),(42,1002817873374779577945752330262),(43,936862535705043083),(45,6494033124652429222027),(46,10469916705),(47,123709890822174),(48,15032860705),(50,76171514199764863582265459),(52,5132066193687167942623387172732959),(55,71032878418063696981803072),(60,1080944732324888602),(62,9187564045425673248975),(63,4612122917624860639263),(64,139103321718941),(65,1687610),(66,1121520566324584562),(67,576914214040456032428866527264),(68,9187564043222757023858),(69,1085494515131949201),(70,41875225666746941717083905890684502047),(71,9335174029561080381554),(72,1080984316354281584),(74,512544958775088601273431482390),(75,106394622720037812900724766),(79,9187564043225172942962),(81,544759510126079971256888819850),(83,5111746641948974820441273131073567),(84,1049459124130234482),(85,492729455333725819393146093590),(86,131955220676639),(87,3925101312742167678799194081404364583195639833),(88,9335092956520846590159),(93,554663332081441029865205547041),(94,1121528813870252146),(95,7139990078500473355283763900833824),(96,14430101705),(97,10588940040805330313248),(100,139103322112200),(102,581898317464849825274986209434),(103,13893214406),(104,25993159608410576154345478),(112,614088990169405264537610469490),(114,10470228001),(115,990912328974418034),(118,8486515702034012422344),(119,8523409193480704614602),(120,1013430326507282479),(121,123159127523359),(122,55616380669045303061651592),(123,131956428636193),(127,139104932995279),(129,1040445326933696657),(131,581901641973955774305778360434),(132,109411771653779054783848495),(133,132500815093791),(134,139103053250593),(135,6510963002542203947807878729392159),(136,36574175444396339576037408),(137,1062978718636040331),(138,32156604310669429878189600942421055399524454105113),(146,123709286916303),(147,71633467020638500919115808),(148,9187564043226247192749),(149,562999987039109149),(150,132506654916777),(152,1058466322848080019),(154,13824901151),(155,11142914320168420458531),(156,1013431426623332509),(157,1121513419297931378),(159,17614157433571938891911315331521527814),(160,1035946123070857366),(163,1121514519010885746),(166,119851062648859),(167,10201727009),(168,16107044897),(169,123155504037921),(173,309519165923766780676683456544),(174,139104932995150),(175,138553498501153),(176,8670956121169920614514),(177,15435980864),(178,76171182054740908705054750),(179,126458468679770),(180,15033630753),(181,34155991687204313848209440),(190,34458075442046894512341010),(191,194621209362531),(192,91819019944070),(193,41875712484228992996991608041315025010),(194,98416089710726),(195,124804368777350),(196,76473192153258317801635954),(200,14905419600110310195234),(201,136905372401833),(202,9298244509318241706189),(203,15503909071),(204,123709823811729),(207,116562125734033),(210,255045873156951779398740230154),(211,1324114368224616454),(212,29233400312967616021780419998690572339975823835168),(213,60147638590538854070566944),(216,126455112851590),(218,9335174017465445892210),(220,1040449725315309682),(222,1032479775902164654429017956383),(223,279803768576577352367650185248),(224,1085497266796888209),(228,1753203),(229,1017933921571094631),(231,76473745650164371492618354),(233,123709823328401),(237,37782510941182860571664415),(240,500937519657846371587328445181204653269039),(241,1139547609620979900),(242,1116976274834137118),(244,557139516679142221423318286481),(246,1139531116678127770),(248,9187518997333362139250),(250,10469507105),(251,9187577553474702426318),(253,1139547610157514866),(255,4746640986771170021427282699731089),(261,1139547609687761010),(262,136904768381079),(263,11584825526706122383386),(271,623994323982499126950670753824),(274,15503843414),(276,1085494517749325969),(280,9187577559522016379086),(282,1139539913509396685),(285,16107815024),(286,12013690994),(288,1080992561818869790),(290,7583834161),(294,1080983764852793371),(295,63140865398124028221031242144504447048),(296,896344759624742151614636867626),(298,13892812833),(300,119857236664347),(303,309514329630138468605683499040),(310,1841990940500246534),(322,1013419877589983262),(323,1787984033285242952),(324,50180425894265383641185104880162127906),(328,9335174030111239102689),(329,75264524642109967228846280),(341,37782510941182860168790047),(342,136904701452441),(345,69521536658090267861590063),(352,1058472919313989746),(358,1747451636638908488),(359,1837523629186318408),(360,1139543211641249949),(361,29319808793399880902377501),(362,1769969634775760968),(370,1751918947952836614),(371,1062978718233239690),(381,1769933346462318598),(384,75264524660124915091456114),(385,1080987620459036702),(387,36272091640008665385730100),(391,9187582054325886247026),(393,14942272545964605792262),(394,569517102945257196904988704902),(397,9187564043223227007144),(400,11806425149670160793647),(403,9298280541963484291187),(405,1139547610090717298),(406,827043686533867342118183862342),(412,18943669410322057190275958781101072418),(414,138552290541599),(417,8892344041415361306654),(418,33853944816845430664527916),(419,8634067138824709456076),(420,1139547610426384498),(422,9335133493865563725938),(424,123708950945937),(425,7711644334306893152404),(427,15200626076826045120544),(429,132505044361355),(430,136903627808882),(431,1121514518407086194),(433,14942425704640249831496),(436,1035946126091075698),(440,37782916774041237999403034),(441,12322906976431257542726),(442,15053106169082507141192),(443,128647155802155),(444,1139547608681250930),(450,1013423726081351713),(453,1053962164874338334),(454,896306371543924372040243961903),(458,2535581007247792759326507889188896),(461,8892366595151787335794),(467,968390482010407057),(469,132506251952285),(470,1035946125889773774),(471,123708548259985),(472,9187564045973415370897),(473,1823983689890258962),(476,14351832620417824284678),(477,15052993577442286829597),(479,16643940382),(482,15052993577442018426905),(487,118211795902578),(488,968387733029568659),(489,120410819158130),(490,117112149532786),(491,120410953375858),(494,120410684416114),(496,15052993577442018517068),(498,1058472920723611762),(499,1040451924674601105),(500,34458075608697675058839570),(501,34156139369243294849949728),(504,15033663521),(507,9335174024063186772175),(515,117269973917192983598030929),(516,1017933926738837618),(518,927827290380279867),(520,14362239079),(521,9335110967620418527346),(526,1058456975187476648),(528,1035908187906162803),(529,1121528264047370354),(532,41875550224929795667250472380984057888),(535,124259511984242),(539,9335174029561348718773),(540,626472924366164547869290889416),(542,136905574113449),(545,15200680102428179562528),(549,34155991763780352531103776),(553,8080597252170094690443),(561,57491484122092335728539755907505143818),(567,981863889644150815),(573,1121520566727778418),(575,139103053766856),(576,121510733349021),(579,132506251927705),(580,124258908258418),(588,9187577554573878026354),(593,1058466873409249419),(594,123709823811791),(601,1441214007528095776),(611,129208120270962),(612,15705358563),(613,15436898419),(614,15705333875),(615,309520072249192106574746091552),(617,11142342363015744405542),(624,8634004010904221769771),(626,8597196169775274377330),(627,71335294367430789385797746),(632,1139547609016713330),(638,279807093454649707523289243680),(652,139104932921525),(655,132506252435616),(658,119860391796882),(660,1058470170803470504),(662,129207784661199),(667,1139539913509404845),(670,13577366650333038387277),(671,1139547607003398258),(684,1121528812594897041),(686,15436791838),(690,14429610098),(698,29319845736439718850330655),(701,1020159315623764066093530308640),(703,1121528814138876018),(704,4612203982417885093917),(711,134705409843314),(713,1121512318041374870),(715,134155586650226),(716,134154512908402),(720,111225787599529898595065903),(721,123159932780577),(724,139104933027954),(725,136905641074802),(726,1135044011469906035),(733,1121528814071357554),(742,911200040096166724809433808943),(745,66498963705985443386523794),(754,1116976276981882910),(766,9335174030110097776754),(768,1135030266030170142),(779,15089887040847405711394),(781,3514655),(782,15100780689),(783,8892366595152122929266),(787,85767208951836),(788,9335174026808475754610),(789,896338411952406284201147883550),(792,1121528813870227632),(795,37782326473739374294351901),(797,1139531664151781490),(799,14362239040),(801,9335174026810422042738),(802,37782916774043986778521632),(805,1765477032278147158),(806,139104932528242),(808,1687616),(810,3350823),(812,19647258394225192691089440),(814,3481903),(816,3547439),(817,15435980858),(818,9187564036628103684210),(820,4427745561524495081490),(822,3383611),(823,3416379),(826,123709756670152),(827,1085485721925050569),(835,3547457),(836,3219811),(837,1053960524197421170),(840,139104932823154),(843,9298244509318241714379),(846,3219787),(854,118211795402866),(856,1139547610761887858),(859,131951059927087),(860,11585609240453465915439),(867,27808651527885493341773846),(869,1121528814205984976),(871,80273610948638),(876,129206509478033),(877,1035908187906162790),(879,1135033564566044704),(881,1134986279256449055),(882,1058470171139219594),(883,1013430327111688306),(886,34156139382775536758947882),(889,1121528813870293106),(894,1080944184179867760),(897,9298280541963484373107),(900,1040451375120064627),(905,810742502202245148),(907,1053922586415644778),(908,26296350451642499535708185),(910,9003029041347177382002),(911,14020088509750529499165),(912,11585483105583132950578),(917,16711590002),(921,981902930159935603),(924,990912325082046578),(935,128652524994607),(940,76171514195260713998024819),(942,1135044010866090099),(950,1139547610090455154),(955,120410952753266),(959,8302030246898272804978),(961,1139547610761625714),(965,126458199769116),(973,120410952876146),(975,1139547609687883890),(988,136904365744242),(991,8338910223695174844530),(994,80273610948666),(996,80273610948672),(999,927821796849270862),(1003,981864992377716826),(1004,1008886590141939808),(1005,9298212975316300472413),(1008,15436791923),(1009,114363102503051),(1015,126457662562382),(1017,1134987379708313724),(1018,130306088231117),(1025,1058460275534569670),(1027,309514329630138468605683433504),(1031,124255217016946),(1035,8634067138824910782578),(1054,76171514195260714602004595),(1064,8043744285425212391538),(1067,76473745587107379573063794),(1074,139104932921458),(1080,86446682568575984750870560),(1081,1121528813870030962),(1083,9335106467318923386994),(1084,1121528812259319953),(1085,9298122867041077305433),(1102,136905305546905),(1107,12987503185538090393632),(1111,1008886590141939745),(1125,13893189833),(1129,3383583),(1130,2629919),(1133,6494033124652764766344),(1135,10551947470165694996502),(1137,132505379938511),(1141,3383599),(1142,12986944725439260139551),(1143,1035947767907999771),(1155,116562259992721),(1158,11806425149669892284448),(1162,132505849684173),(1163,14020088505352482938909),(1166,15033565217),(1169,1139539912234213546),(1171,98967590625448),(1183,3514721),(1186,29319845686888028321480733),(1192,3383643),(1194,2842939),(1200,139103322218696),(1202,29319845722916825407553568),(1208,3416445),(1213,16644751390),(1214,14698602643),(1219,3383631),(1221,3416411),(1234,11806208973589243494429),(1240,3481969),(1245,3383659),(1251,37783211921949166198521888),(1260,1121523315976560841),(1269,1139531116342493384),(1270,123154966773807),(1272,32644945066126123295170586),(1279,79169132552223),(1281,1058466323049865370),(1283,1080943079768596527),(1284,14020088508102268911676),(1287,127008694198473),(1288,118211393167510),(1290,13577366650333239574576),(1292,968390482010407111),(1293,123709890977992),(1299,103915929870492),(1302,130306826453197),(1306,114363102093451),(1307,16980582581),(1309,16710967353),(1310,1121530463741853896),(1311,132506252378321),(1312,15101173920),(1316,279807093454708262015361998880),(1319,132505379938449),(1320,1058466322915647686),(1322,1135026959375114270),(1324,131955220676655),(1334,9298244509318241820880),(1339,1121528813870252208),(1341,5050916748228279694518374927654944),(1344,1121531012893655225),(1346,86445796863649464919375904),(1348,12765709902292852490266),(1350,29319845736440270149648410),(1351,1080981022584717456),(1354,1139539913509298381),(1355,13577312604388663763017),(1356,76171514199766512648708300),(1360,12987052816778052313120),(1363,34155991763778153507848224),(1367,7343049349592778218679346689310730),(1370,15101296721),(1372,309517654397557380915957006361),(1374,132506252337354),(1378,37781330205425513064038426),(1381,11585037196439035723823),(1386,1022604971449958754996294475818),(1387,16712106137),(1390,123709018407069),(1392,127008023134343),(1402,136904701657257),(1404,6368958896100940945220405467365416),(1408,34156139261156903793066016),(1410,136905574195431),(1423,11142761224169368928294),(1431,94904624852840169098043423),(1432,1139539913106366621),(1438,309519165813032273038830600224),(1440,132506923425997),(1444,3514715),(1445,16711999657),(1446,981870487184056384),(1456,1121528814004502732),(1457,1139547611030405333),(1459,15101173963),(1461,9335151511563212128460),(1462,1080992560945946667),(1469,13824901167),(1470,79168729899039),(1471,113253590360095),(1476,119860592590879),(1480,1040448076048335047),(1482,1878069771875614780),(1490,9335174027361318961352),(1494,4612208486017445355549),(1495,8486466158589753491590),(1496,121509928083658),(1498,1292568831210225696),(1502,19647258443765338347929626),(1503,14429634643),(1504,76473745650166570851860680),(1505,98416425255046),(1513,13577366650333239771216),(1526,14020088509751939129436),(1527,1040449725651321031),(1532,139103053611165),(1533,8043708243427744768027),(1534,37783396411922745173442592),(1535,129357461045743320324898842),(1542,1121523315976626377),(1546,127008023060630),(1547,136905372786872),(1553,127008761258150),(1566,15503908999),(1569,96718677547955175890878481),(1577,1139539913106604205),(1579,11806479192865622065184),(1580,136905372786914),(1581,132506252353583),(1582,1121528813870399654),(1583,128107064975561),(1584,1013431426086076573),(1587,129207784546474),(1590,13825605679),(1593,1121528814205788361),(1594,113260167282715),(1599,13824950319),(1603,98967590600734),(1604,98967590600768),(1609,995415378779332754),(1611,9298172442926029996188),(1621,2957607),(1623,127008760971369),(1627,123709286916241),(1631,129208119345182),(1633,130304208887976),(1635,12987016787981905813536),(1637,1085466478122246174),(1642,16712081577),(1644,1139547606466494494),(1645,1139547611097038878),(1653,15771574302),(1654,1053962173465305226),(1669,9298240006262598221958),(1672,1058472370632253579),(1678,124806650757288),(1684,1044962121572728967),(1685,136903225057464),(1687,118207633670168),(1689,127001244287006),(1690,136904432885932),(1694,927840490828922958),(1700,14430126103),(1705,123159127375905),(1715,11806425149670160719904),(1716,1621361843598065703),(1717,41875225666782005104206695762565955729),(1719,109412398870107956040917039),(1720,27808651491857247890653210),(1722,8080601732130087682126),(1728,91284746525813397331984424),(1729,111234162421339913628229664),(1734,1058466873409659027),(1745,123705796829329),(1749,8855491110951476633678),(1753,123709286514833),(1761,16644882462),(1762,7859141725703172726934),(1769,103916265373852),(1779,128649974636591),(1781,126450682945583),(1788,128658296430698),(1799,9298086840441269624910),(1803,940910601039015841510602686524),(1807,1035941170838364191),(1809,86445796863591736867545110),(1811,1135026961186545691),(1815,86446239531406310368337942),(1818,131956831314032),(1823,1135035757279698987),(1829,14362239006),(1832,131956832125040),(1851,119857236893723),(1857,114363102224523),(1872,127558852731081),(1891,12765561280206010277919),(1896,128657893703713),(1897,647199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2b419e8245100d 0x2f4c19640838106 0x1a7416a8305061a 0xb341dc8142815b) (w 0x192c212840b00e6 0x12b40128469015a 0x261c4d8893f11da 0x19f4341868511a6)) (q (w 0x222c44282a50966 0x20643ea887f10b2 0x173c07980530106 0x2c01e806909ae) (w 0x3b4c3f7400b8006 0x15d422b8690804b 0x6d40188b7f007b 0x3b1a029c33d003a))) (q (q (w 0x237c5a480c5177e 0x6f400e863917fe 0xc422e82a5022e 0x9409a80530556) (w 0x2e5c480030016 0x15e42a5850b06bd 0x2c07940538aee 0x1c0c19384508017)) (q (w 0x1ce0d78d2880d3 0x16a42fe843d0635 0x163c582408390e6 0x1a40398d74815b) (w 0x19462e406989fe 0x1a47074065899a 0x7240ae886914f6 0x4d4001800b1da6)))) (q (q (q (w 0x34741a08c5280d3 0x30f44be8a37030e 0x2ce282850708fe 0x11fc29b8a371a79) (w 0x2d628285070166 0xd046298d350bd5 0x2dc57a8528816f 0x14644be87cf0682)) (q (w 0x11fa05bc0b500e6 0x2d605a80b71d42 0x2de2fa85830e41 0x31d206ac4570902) (w 0x11a066c101019a 0x17d400e83750722 0x8dc13680d10096 0xa5c02280190b06))) (q (q (w 0x35406682990286 0x217427785050a7a 0x19b446984050f9a 0x26c433f89710cfa) (w 0x21a415284b30d06 0x9ac2f44019816a 0xbbc60a859d09d6 0x21a422b80d50bea)) (q (w 0x383c05b4045816a 0x1144be8d0b0946 0x19b44b8801900e6 0xa94259867d0cfe) (w 0x6643180b510d2 0x10dc302855b1a79 0x2b542c48aca808b 0xa74259867d0cda))))) (q (q (q (q (w 0x218c23f8bc1008a 0x21840ef84cd15ea 0x116266801d181a 0x11443483950039) (w 0x218c42e801910c2 0xc0348ed30392 0x7c200cc1350016 0xb0461182dd07a6)) (q (w 0xdc2bf8d0b035e 0x1ee429483350682 0x1162638af5085e 0x35d2034c11f08a5) (w 0x2d61eb80e715c2 0x18c456a82130885 0xa9414982dd0982 0xd1c0568c58816f))) (q (q (w 0x205c05a80b705ae 0x29ec0ef84571c1e 0x21840418869003a 0x12455740ad808a) (w 0x1b84351824702fe 0x11a41b18287060e 0x385c2f98d8308da 0x26ec4b889b1127e)) (q (w 0x19fc34186850cda 0xa946d584b30cfa 0x2b4431803710d2 0x114769886110ba) (w 0x173c26b81350032 0x66005843b0006 0x2a41064025804a 0x16a411840378f36)))) (q (q (q (w 0xb4264404987ae 0xdc06f84090f9e 0x2a602485650f36 0x77c109805310c1) (w 0x19bc33e8299058a 0x14e40a863911a6 0x14c056cd490285 0x4040338743149e)) (q (w 0x7443482a50152 0xf5c1b488150092 0xf5c2d481f680a7 0xe540b088608153) (w 0x1e6c06f801d0f9e 0x159440a885d18ea 0x2b205ac0a910d2 0x2d400e8bff0c36))) (q (q (w 0x218c0548869054a 0x205400183d700a6 0x2b62e5803080a7 0x94769885f00a6) (w 0x2e079800b0032 0x15442f3812f1ba5 0x78c0f683cd0806 0x11fc16e8ba50b6a)) (q (w 0x18da00cc235181a 0x965d684670b06 0x3e1eb86e7001d 0x106c20f83cd17dd) (w 0x2d62d585e680a7 0x2de0098bc30911 0x29440a980a506a5 0x47417581031406)))))) (q (q (q (q (q (w 0x4c419d81450902 0x33652082dc814b 0x1de03b82fb0c49 0x346183818f0689) (w 0x2daa06ac471122d 0x14cc06a40d988ae 0x147c64b805e81ab 0x29b206ec3ab0972)) (q (w 0xe8433a84b50a16 0x3a6004803081bf 0x12e2012c5810049 0x2060a28081021a) (w 0x3ae3998b6305b9 0xa60a28c610051 0x3ce1ae867706bd 0x3e6336867d0af5))) (q (q (w 0x3ee05a8b610bd5 0x3632077c0ef0081 0x2c3d140a5814a 0x41603081039022) (w 0x29ea086c4e306f9 0xa40fa411f88ba 0x21437282dc8243 0xb6421c4085801a)) (q (w 0x48c50c84168247 0xb5c19789ea8247 0x5ec09b41238246 0x24fc45386b0825f) (w 0x359c27e86850a62 0x115c2988a488267 0x4cc14e879f0f06 0x82c31d8c888267)))) (q (q (q (w 0x1edc09987a8826b 0x36ca099c7a50f5e 0x1240da4137816a 0x52648a8a988093) (w 0x5220a5c7f50aed 0x60462e414988f6 0x1a5c55e4153830e 0x55e0878c5682ab)) (q (w 0x5e41480171031 0x32639983f70191 0x370a0acc3d50275 0x65c4bd41618006) (w 0x25ea0b7c00302c2 0x172407441798012 0x2a5407587e08317 0x636265852d02de))) (q (q (w 0x2204455845d02ad 0x14b471a85c7043a 0x1eca0abc01d0996 0x171c446418f8b8e) (w 0x58c0c6818f02ae 0x18a429f41578cc6 0xb9a0c6c691092a 0xd842a783791d06)) (q (w 0xd740c689230662 0xc4209818d8d22 0x207c0b78a370b96 0x1c4be87c48337) (w 0x12620cec16f002a 0xf3c225841b09de 0xdec16e83810b56 0x2df20d6c16f1196))))) (q (q (q (q (w 0xcfc1bd81ad0732 0x744088823043a 0x6b6414881908ba 0x6740d685650f89) (w 0x206c0cd85cb0062 0x5bc00a881f0f46 0x190c0fd419b82ae 0x6760b7852d0676)) (q (w 0x22320c6c18d02dd 0x15740b385cb007a 0x28dc0ce818d0062 0xf60cd815702de) (w 0x280c08e8bb10939 0x342c11e83dd02b2 0x54003833b0082 0x1ab41d3411d82de))) (q (q (w 0x314033873f0db2 0x2104418802b012a 0x25600e87a51066 0xcfc0b788cb06bd) (w 0x5bc00a85651a16 0xf40cd811d0056 0x1b64371415982ae 0x1b6423741678f7a)) (q (w 0x315c33f82a5037a 0x1b640b2418d843a 0x59600e8167031a 0x2540b286d913d9) (w 0x66c01e811d003a 0x1ada01ec15902ae 0x740ac803d0db2 0x2560cb81c8807b)))) (q (q (q (w 0x6143df411d807a 0x214294833f032e 0xf9457a89d90f72 0x5401e811d098e) (w 0x3243f0403d82de 0x14b40b7803d0193 0xd443c2411d8996 0xe8c3a641578e7e)) (q (w 0x1ccc41e84b500ce 0x4740b787e10b8e 0xf400e84cb0a5a 0x317c047411d831e) (w 0x5bc01e83f710ca 0xf44056408f823a 0x61c23a82b30262 0x1c19d806f0082))) (q (q (w 0x5bc00a801d0a5a 0x55a020c11d007a 0xd9c089406f80ce 0x4943e280ad86be) (w 0x108c2b280c1094a 0x5bc01e80150dbe 0x44e020808f023a 0x129409280ad1a15)) (q (w 0xac21185650182 0x47404780410226 0x1060b7803d002a 0x5bc00a833b01dd) (w 0x9c04a8040811f 0xf601e8041011e 0xc54483880305b9 0x3d405c8dc50072))))))) (q (q (q (q (q (q (w 0x5468888af01a6 0x24741f88009028a 0x61a01cc169051a 0x542968007014a) (w 0x1060b7803907e2 0x22ba047c18b0079 0x2bd44ec8085020e 0xe4020808f098e)) (q (w 0xf4004816f002a 0x21601483848083 0xf4020808f8242 0x48c1ec86da807b) (w 0x1c00a87e10b8e 0x22aa020c16f007a 0x171c01a40a5872a 0x58c02080359bf2))) (q (q (w 0x54048803d003a 0x12ba056c00702de 0x162c1728a8d080e 0x237c59780c70096) (w 0x1a14469866d127e 0x8dc597404b8cfa 0x64432d83b30cde 0x12c486827d0512)) (q (w 0x1c4036829f0542 0x23bc3b8834b177a 0x1f7444c888d1102 0x8740ef804301d6) (w 0x38d46fc87e10b8e 0x198c00e803d02de 0x10e0c780ad02c6 0x740b180351c69)))) (q (q (q (w 0x1b6a01ac043007a 0x54003842f0396 0xf4264804382de 0x4c0e7404b806a) (w 0x1324075c32b015b 0x5bc01e803501df 0xecc10c819081eb 0x1ae2083c1a50422)) (q (w 0x26c04c8ec712aa 0x1ae2089c8311022 0x1b1c31c80a10cde 0x53440881130286) (w 0xc8c1f440a19062 0x110454484ab152e 0x23ac4c5893f0dfe 0x284083865b0cbe))) (q (q (w 0x11741b882a9054e 0xfc07a88410a66 0x172c018868b0f92 0xddc419814d1062) (w 0x20d441d88371072 0x5bc00a88110f8e 0xf401a804b003a 0x172c07780308143)) (q (w 0x1bb2077c16f103e 0x87426984db09ba 0x44e12784aa81eb 0xe441c7893f12e2) (w 0x15a422587070e02 0x15404d8440823b 0xc4c1d988d312a2 0xd5c089405580e2))))) (q (q (q (q (w 0x64402a86d10e4a 0xabc08e84f509e6 0x14cc22e821f0562 0x206410e80ef1052) (w 0x2084411881f1036 0x5bc2e787c3103a 0x2b442b4055803a 0x13240b7832b16c6)) (q (w 0x26e01e80350096 0xe441c7895108c5 0xfc08b867d099e 0x220c62b82a5100e) (w 0x223c45987170fb6 0x134199819e815b 0x3b1a026c0db0d5a 0xb3c4c584590786))) (q (q (w 0x2a9c0a183910c72 0x1343bd83c5018e 0x14d426d81a30c2e 0xfc07a84d3020e) (w 0x8740ef88a10fe2 0x6c201fc0670eae 0x9dc13a817d0366 0x243411980c50132)) (q (w 0x186c33e829b11be 0x196c32f88eb0cde 0x2ef414f82a1007e 0x5471388a11116) (w 0x740ef821d02de 0x1354267887e807f 0x10a401f8395054a 0x7410e816f002a)))) (q (q (q (w 0x2264052403f8d16 0x2b40ef808d007e 0x87404d86df0d16 0x5bc00a801d06de) (w 0xd402580a100aa 0x3e414c403f807a 0x22e4026c2a508ba 0x22141268e5101d6)) (q (w 0x15401f889116da 0x5bc00e804b0142 0xfe01a803d0992 0x61400381cf10ad) (w 0x1db45b18013047a 0x1ed41ca87bd0656 0x1ec43d287b70f5e 0x132401a803f0f46))) (q (q (w 0x7401e816f002a 0xfe0cb863e806b 0x2fb43c284570e71 0x35bc4dd872501aa) (w 0x13c42cc88410b3a 0x8f421783dd0982 0x12e00a80070f92 0x21042d4843d0269)) (q (w 0x15d403f8457169a 0x12c41881970062 0x20ec41c8833007e 0x7401e816f1022) (w 0x25401a403f806a 0x19c1f3873c8097 0x8f41ee85990b56 0x5bc00a80070f8a)))))) (q (q (q (q (q (w 0x137c4324055803a 0x1db467682dd019e 0x8f4278807f87aa 0x5bc00a87c50133) (w 0x26e01a803d0096 0x1932050cc930d21 0x284052c4f104c2 0x65c04d800d018f)) (q (w 0x26e025803502de 0x15404d80170449 0x13c202ac04b006a 0x165a04dc23d07ba) (w 0x26c067c187030a 0x26e2d48015000e 0x26c01a8197018d 0x262063c16f0096))) (q (q (w 0x5bc04d80c7001a 0x2660258035007a 0x1e4a063c4290fb1 0x17d422b84710e72) (w 0xa9462b867f12e2 0x1d2206ac88f1166 0xf9c3a58757072a 0x16742d580d500ce)) (q (w 0x31c11e83dd0b32 0x8740b78015000e 0x21fc1ca40d5803a 0x2aa075c1171c4e) (w 0x1dec1bf83810196 0x5b42928a3510f6 0xf7c1fe85d3027a 0x16602c8031077a)))) (q (q (q (w 0x241c1be80571721 0x32e0b7813b0157 0x19b432e867d0351 0x32c119829b0ce2) (w 0x15d43ab845700b2 0xa74011829f0542 0x2284445803100ce 0x2b140cb8bbd0fe2)) (q (w 0x31c0ef808d01d6 0x5bc00a836f015a 0x35400e821d09ae 0xfc02580550132) (w 0x223a02cc03d006a 0x6fc16740a7814e 0x64422d845907c2 0xa7c150857504da))) (q (q (w 0x222c038806d0766 0x2b145de87f11142 0x29c0ef808d01d6 0x16404981b90062) (w 0x87402a809901aa 0xfc01a801d007a 0x3642ba40558096 0x65c055803105b6)) (q (w 0x1e403386fd0ea2 0x16a404d824d110a 0x208c00e816f002a 0x76c0184059807a) (w 0x208c0038885032e 0x244126807880db 0x16445c806d0dfa 0xfc02580551122))))) (q (q (q (q (w 0xfe01a816f002a 0x1fa025c1971c95 0x294050800d047a 0x1ef402581970136) (w 0x1edc3d787b5072a 0xfc3d187b10f4a 0x7401e816f006a 0x1d3c1a88792801b)) (q (w 0xd6006803d003a 0x340b780410191 0x89471a403f812a 0x25f43f040418b92) (w 0x5bc00a80070842 0x171c62b88aa80ab 0x38ba02cc8d30cfa 0xfec1d1841b018a))) (q (q (w 0x20f43ac8a3d096a 0x1f840b7801d0e66 0x1540b1821d00b2 0xfc006801d0cc6) (w 0x28f201fc0950082 0xcac38e80131422 0x4e2d4834d0992 0x2c442b820b03f5)) (q (w 0x26c43b8013032e 0xfc0214013869a 0xdc2020c03d0992 0x129422b81390046) (w 0x53429986df0846 0x20ec41c83771082 0xfc009801d1022 0x1040b7803d001a)))) (q (q (q (w 0x19fc5ca8e3e8087 0x96410f8d67177a 0x115c09c859d0046 0x108c06084a5147a) (w 0x1b7c00e821d02de 0xf4006803f0026 0x166021804102de 0x1e54392859d0e3d)) (q (w 0x18743368a3d08ae 0x1d4414c80c1094a 0x394403382a50846 0x208c5b6824d1172) (w 0x74020804300b2 0xf4006803f0026 0xc3c2cc404182de 0x10e0b7823d07ba))) (q (q (w 0x60405b8a8104e9 0x10c0c380cf030a 0x283c00a80071436 0x4c00b404382de) (w 0x5bc0cb8031007a 0x3401f80410086 0x20c4095806e802f 0xf4009801d1082)) (q (w 0x10c0b781970062 0x166006803f0082 0x19c01183510ead 0x747138e3f177a) (w 0x220c095803480db 0x10c0cb8031007a 0xd6006803f0082 0x90c18583f3060d)))))))) (q (q (q (q (q (q (q (w 0xfac29085f3069e 0x56c56585a10672 0x4bc01a81df0a66 0x19b44dd89711362) (w 0x19f433f868311d6 0x173c03682a518ae 0x135c0b7803d0026 0x3401f80410086)) (q (w 0x7402c821d002e 0x281c1a88794806b 0x221445c8ac50256 0x16401a8b6d049a) (w 0x65c0188043002e 0x5bc01f80130082 0x5e006801d007a 0xd600b804b031d))) (q (q (w 0x136c0d38cab1ad1 0x19640db830b0036 0x90415283eb1602 0x77c01a80130f7a) (w 0x1e943db87b5043a 0x173c00680170f46 0x3600e803d02de 0x172c01940138316)) (q (w 0x193201ac0e9002f 0x1c05d403f851a 0x434407404182d2 0x371413a8d6b120e) (w 0x22bc11e80d30172 0xfc146891d028a 0x54006804102d2 0x2d4055404382de)))) (q (q (q (w 0x5a4146891d0086 0xc1a021c16f001a 0x17cc2d0824b0616 0xd3c41985cd0642) (w 0xdc44f8845d08c2 0x19f433889b10a66 0x77c14c866d0e4a 0x10c14e80f700b3)) (q (w 0x57c02085a3022e 0x3b440098035007e 0x173c00e816900c2 0x95401e816f002a) (w 0x3412a8029001a 0x1b6004855c8053 0x1984269801b00ed 0x164397811b0232))) (q (q (w 0x57c300829d1412 0x168c036803f0086 0x247403d80130082 0x173c1b7816907e2) (w 0x1e74006816f002a 0x1ed40ef87a50f6e 0xa43d1801d007a 0x3401487a5010a)) (q (w 0x3fc2e388aa801b 0x315a009c16f001a 0x117408780f9041e 0x171c477888d1102) (w 0x198c0098163054a 0x132c0b7801d0a5a 0x5bc07f800c8027 0x22040ef804c8037))))) (q (q (q (q (w 0x207c45588ef111a 0x1540b185c71bf2 0x5bc00e80130036 0xcec1804013812a) (w 0x340b786650a5a 0x5bc079800c8053 0xa400d86df007b 0x4c00680419682)) (q (w 0x13626481488087 0x106a02ac35d1531 0xd6c02a40598b26 0x5436f868b0f8a) (w 0x10c009801b009a 0x1d5a036c00d02de 0x19e3f9806700ae 0xe5c3e4805713fd))) (q (q (w 0x1b4015868b00aa 0x4c00d8043009a 0x740b78015001a 0x1f5c02b846e80df) (w 0x15c3a74077872e 0x84c0a540798e2e 0xe5c03c81df158a 0x1e408b807680f3)) (q (w 0x1541cb806700de 0x134036802b0d16 0x5bc00a801b0086 0x10e009800d003a) (w 0x2a644718a2d0d95 0x8f41ee85990b56 0x5400381530106 0x3fc3798a98800f)))) (q (q (q (w 0x340b780130afe 0x13fc0ca40678086 0x15fc07f806700db 0x5bc00680130086) (w 0x104021c18f0027 0x1f8c3674041801a 0x51c345805511c6 0x3e456582330aba)) (q (w 0x1ef40268601054a 0x1043da80430036 0x5bc006801d002a 0x10600987a50f46) (w 0x3fc3d6811f0f79 0x1040258cbf000e 0x4c3d187a50f5e 0x16b2003c00d02de))) (q (q (w 0xe841b7867502ba 0x1f407f81548027 0x2b743c8404189fe 0x220445585ad004a) (w 0xe8407f86630b8e 0x5bc00680070026 0x1c1d0816f0082 0x31cc5d74013801a)) (q (w 0x335439588510a9a 0x545a08029007a 0xa600683a102de 0x1543e2805716f9) (w 0xe8400a86df0d16 0x1c0b7802901be 0x3400e80130036 0x1545b38abc807b)))))) (q (q (q (q (q (w 0xa406f803d0056 0x34003816f0036 0x5bc00980bd0026 0x4e00680070742) (w 0x157425a80c100bd 0x1c00683a10026 0x336c036855e8037 0x6c094807d0d96)) (q (w 0x5bc00383a10026 0x444574007801a 0x2d42dd80570ab2 0xcc01c841101f6) (w 0x5a41468009002a 0x305c48e8879074a 0x5bc0068169051a 0x1e003808f000e))) (q (q (w 0x1942006cbf91661 0x128c3674011800e 0x56241897d0027 0x1b3c513805b0575) (w 0x115c298897d0c0a 0x5dc151894509fa 0x146463680150efa 0x392c00c80b300e6)) (q (w 0x1ea41c485c70f66 0x2c082821d0f5e 0x2cc466c4015800e 0x66282850717f2) (w 0x2d2c384800d190d 0x1df2006c0190a32 0x543d6800d05a6 0x171c72587b3113a)))) (q (q (q (w 0xe2408887bb043a 0x4143db87af0f52 0x1c00e80110016 0x25f4009877c801b) (w 0x1cc663845708e2 0x1a143d684ef127e 0x315c4038b3d0f66 0x343de85c71c96)) (q (w 0x1edc3d78389043a 0x414008800b0f52 0x2fa006c007003a 0x201c34287ad127e) (w 0x4cc3de855d18ae 0x32fc1c4821d02c2 0x1e8c3d487b70f5e 0x7400680110016))) (q (q (w 0x9f46c0400d800e 0xf14000865502d6 0x610e8431086a 0xd2c0008caf008d) (w 0x444266847f1782 0x21a009c1a10712 0xb7c29a84e90002 0x4c3d683730212)) (q (w 0x26ec3ad8b1f0342 0x227460688eb130e 0x171c72587b30076 0x8741ca87bb0f7a) (w 0xe2400e81df0222 0x1ea43db87af0f6a 0x44005879d0f62 0x1c00684cd0206))))) (q (q (q (q (w 0x1c0058c7e8003 0x4cc3dd400b803a 0xe241ca81110f7a 0x1ea43db87af0f6a) (w 0x2c3d187b10f4a 0x1c0068001003a 0x1c27088148003 0x342068bbc801b)) (q (w 0x46003881517f6 0x4e21180210331 0x2dea00ac3af0509 0x18746364019800e) (w 0xa60038c7e8037 0x1fba015c2a30c4d 0x7400385c71bd6 0xe600c801c8067))) (q (q (w 0xee1eb83ad0969 0x4003801b0039 0x359c46a8e228037 0x2a43cd8023018a) (w 0x30c438403d800e 0xc43c585cb0546 0x296201ec161007a 0xf2020c01d000e)) (q (w 0xcc014804101e2 0x6c0008007003a 0xec2ae401b8072 0x1c019801b0606) (w 0x1c636401b8002 0x1c03a87ee8067 0x387a01dc01d0073 0x4c018803d8b96)))) (q (q (q (w 0xec00e8001000e 0x1c636801b02c2 0x4c636403b803a 0xec3d9855d0b8e) (w 0x1c000801b02c2 0xa8c19c4013803a 0x5430e81e50efa 0x8746998c6d0f3a)) (q (w 0x1edc3d187a50b82 0x135c00080070f76 0x5600e80030026 0x14c50d83a90969) (w 0x7a425a401b982a 0x9a42f585051436 0x6e30e897d0036 0x1e24763813f0889))) (q (q (w 0x1c03a807110b2 0x28dc629841c8077 0x9422287bd063e 0xec3d6877d00be) (w 0x254414b82370b16 0x19f40bd81dd0cda 0x145c10e8d67177a 0x154430240259cee)) (q (w 0x8c51b89610e26 0x64012829d0546 0xc45a5801b0e12 0x6e014861d0b92) (w 0x286c25a81ff196d 0x379a012c001000e 0xac10e8bbd03be 0x9400880191cee))))))) (q (q (q (q (q (q (w 0x87400d84cd181a 0x74009861d0052 0x400a85c90062 0x243451d856c8023) (w 0x31b200cc67d0dfe 0x4600e80070022 0x18ac03a800d04a1 0x8741c080191376)) (q (w 0x1a2463f84b502fe 0x192c1a480270042 0x135c0038405001e 0x7400a85cf0026) (w 0x9a006c0110002 0x1c643c2400f808a 0x20443d2876506ee 0x1ef455a8a148033))) (q (q (w 0x2a1403a87b50606 0x19f434188d31362 0x8c00c821d1ace 0x3401880070692) (w 0x5400e8011001e 0x4da006c0010026 0x1874006828d02e6 0x31b40088001002a)) (q (w 0x1c11d8007003a 0x3600181790003 0x36ca007c0350001 0x39456b81d307fe) (w 0x51400780119b46 0x332007c001001a 0x12f41468a8f1a56 0x514003891d029e)))) (q (q (q (w 0x2009c001001a 0x79c05140158316 0x2bd4661892709ce 0x114263800518ce) (w 0x782002c145000e 0x2c7c0d084eb09de 0x1bd44dd86610dfe 0x77c0af80071aa6)) (q (w 0x6600080611da2 0x168c2178069115d 0x646b7838d0982 0x1c6a9800905fa) (w 0x3b440af806107e2 0xbc07e40098002 0x18c002800901ae 0xfc15680b505ba))) (q (q (w 0xfc4146801d002a 0x544007814502d2 0x440098001001a 0x400681450026) (w 0x1600183be8003 0x115c30083d70305 0x1ef4152897b17fa 0x1ebc3d287a30f76)) (q (w 0x321a004c0070006 0x624010863b05a2 0x1465f800912f6 0x5840458487000e) (w 0x321a002c0010006 0xbc00f8ccb11b6 0x584045800501ae 0x6aa002c0030002))))) (q (q (q (q (w 0x321c114812d0702 0x841c5863b05a2 0x33ac004c0090312 0x1ebc2f287bb0b82) (w 0x1c3d4897b0756 0x14001800102c2 0xc0b0897b187a 0x33ac004897a800b)) (q (w 0x400387a90b82 0x1ebc2f281610f76 0xc002816d02e2 0xc0b0897b187a) (w 0x14019801c800b 0x260b98342800b 0xeea006c79b1ced 0x176c13d84ab0c2e))) (q (q (w 0x24fc33e8aa10586 0x19cc3368215042e 0x1ebc0068299177a 0x77c03587370012) (w 0x17044bd8d3301b6 0x1ec43ce87bb0002 0x1df415180070f52 0x2600187a30f4a)) (q (w 0x39c0708457012d 0x77c14c81011cee 0x33ac336893f1a66 0x19f434285c112f6) (w 0x58400481e5134a 0x143be82a3003a 0xc3d287a30f76 0xe0018179000e)))) (q (q (q (w 0xa340c9814100b1 0x1234285875c800b 0x1c25a80ed0efe 0x2ed471140098002) (w 0x17ac062802904ee 0x8427280230f36 0x1241cd861f0012 0x7400080030072)) (q (w 0xf2006c00b000e 0x34018801d000e 0x1d6c6978004801b 0xb43bb86ce800b) (w 0x159400180010092 0x85c08a400f800e 0x2b1449f867d042a 0xa5408086730cda))) (q (q (w 0x10240ef8233006e 0x1e7400784c90f6a 0x7400287a90f62 0x171c02487bd054a) (w 0x400387b30f5e 0x343d287a30006 0x10c41c180d0801f 0x97c55c89c7086a)) (q (w 0xc1a008c2a5009e 0x133c21a84310a82 0xa9410a89650c8a 0x84c29881c08027) (w 0x310c62b85f70e6e 0x1b74369868712e2 0x9f413c8013015e 0x1e742b185170022)))))) (q (q (q (q (w 0x19a2008c2a50f62 0xa9402789c70862 0x9e40098af8802b 0x35c404e801504fa) (w 0x1ed41c581df1596 0x1eb452a80f90022 0xda43de82a5001e 0x173c3d785c70092)) (q (w 0x1ea43d287b10f46 0x7400287b3000e 0x3e0008003001a 0xec413b859d024d) (w 0xa940ba85eb0bc6 0x3b400484e5190e 0x187c39580dd0f7a 0x33540c780490736))) (q (q (w 0x1c00280e3001e 0x343d287a30002 0x16006855d0006 0x26000805118d9) (w 0x335414885570635 0x12d2006c4ff0a32 0x74381800f98b6 0xc002800b001a)) (q (w 0x28fc05e400d8002 0xc005800d0de6 0x22005c001000a 0x128c0a94009800e) (w 0x1df427f807312fa 0x1ebc53d84710c02 0x194381800f0f7a 0x400e80091c96)))) (q (q (w 0x1e943d18003000a 0x27c53b40098016 0x7403587371996 0x2c3d4800910e6) (w 0xc0008007000a 0x372003c18b000b 0x448e810b0102 0x22c18d4009828a)) (q (w 0x5a400b88730112 0x24003805d0756 0xc002814501d2 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h59 h91 h95 h97 h108 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4025 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1109 82),(R u98 Z2163 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z395,Z4127,Z395,Z395⟩,Z1413,Z2364,Z3616⟩,⟨Z618,(R Z1796 u97 97),Z2679,Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R u59 Z2915 59),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4060 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,(R (R Z2222 u111 111) u123 123),Z3357⟩,⟨⟨(R u1 Z426 1),Z4151,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1502,Z2446,Z3663⟩,⟨(R (R Z665 u79 79) u93 93),Z1854,(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨Z917,Z2045,Z2972,(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4078 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨(R Z510 u66 66),(R (R Z1628 u31 31) u64 64),Z2488,Z3725⟩,⟨(R u7 Z735 7),Z1898,Z2773,Z3904⟩,⟨(R u82 Z997 82),Z2068,(R u63 (R u59 Z3019 59) 63),(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,(R u95 (R u91 Z1368 91) 95),Z2335,Z3543⟩,⟨(R Z560 u79 79),Z1751,Z2630,Z3773⟩,⟨Z792,(R u98 Z1942 98),(R Z2805 u114 114),(R Z3922 u87 87)⟩,⟨Z1043,(R Z2114 u97 97),Z3112,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),(R u59 Z2178 59),Z3317⟩,⟨⟨(R Z401 u71 71),Z4131,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u91 Z1428 91),Z2369,Z3620⟩,⟨Z624,(R u34 Z1810 34),Z2683,Z3832⟩,⟨(R u18 Z887 18),Z2019,(R u59 Z2927 59),Z3949⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4064 u93 93),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1227,Z2230,Z3424⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1509,(R (R Z2456 u47 47) u64 64),Z3682⟩,⟨Z681,Z1874,(R (R Z2747 u119 119) u125 125),Z3875⟩,⟨(R u91 Z951 91),Z2052,Z2992,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1299 18),Z2309,Z3493⟩,⟨Z517,(R u34 (R u1 Z1663 1) 34),(R (R Z2537 u97 97) u114 114),Z3738⟩,⟨Z779,(R Z1903 u97 97),Z2781,Z3909⟩,⟨(R u82 Z1008 82),Z2083,(R u63 (R u59 Z3030 59) 63),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4113,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u95 (R u91 Z1373 91) 95),Z2341,Z3561⟩,⟨Z581,Z1777,(R Z2644 u123 123),Z3799⟩,⟨Z796,(R u98 Z1949 98),(R (R Z2881 u55 55) u64 64),Z3928⟩,⟨(R (R Z1070 u87 87) u93 93),(R u34 Z2119 34),(R (R Z3121 u108 108) u123 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u93 93) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),(R u59 Z2190 59),Z3323⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,Z1440,Z2375,Z3637⟩,⟨Z631,(R u98 Z1826 98),(R Z2696 u114 114),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,Z2947,Z3955⟩⟩,⟨⟨⟨Z173,(R Z4069 u96 96),Z173,Z173⟩,(R (R Z1233 u87 87) u96 96),Z2236,Z3452⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1515,(R Z2461 u64 64),Z3697⟩,⟨Z710,Z1881,Z2753,Z3881⟩,⟨(R Z966 u87 87),Z2056,Z2998,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3500⟩,⟨(R Z536 u27 27),(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨Z783,(R u34 Z1911 34),Z2788,Z3914⟩,⟨(R u82 Z1012 82),Z2094,(R u59 Z3073 59),Z3995⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4118,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u91 Z1381 91),Z2345,Z3594⟩,⟨Z593,Z1781,Z2652,Z3806⟩,⟨Z818,(R u7 Z1962 7),Z2904,Z3934⟩,⟨(R u18 Z1082 18),(R u34 Z2131 34),(R (R Z3198 u61 61) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4055 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1189,(R (R Z2218 u108 108) u111 111),Z3335⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1471 u31 31) u61 61),Z2379,Z3649⟩,⟨Z637,(R u98 Z1838 98),Z2706,Z3856⟩,⟨(R u82 Z906 82),Z2041,(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z185,(R Z4074 u96 96),Z185,Z185⟩,(R Z1259 u27 27),Z2247,Z3462⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,Z1546,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3716⟩,⟨Z720,Z1888,Z2761,Z3899⟩,⟨(R u18 Z981 18),Z2060,Z3007,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z275,Z4104,Z275,Z275⟩,(R u82 Z1328 82),Z2330,Z3536⟩,⟨Z547,(R u98 Z1736 98),(R u59 Z2596 59),Z3762⟩,⟨Z787,(R u98 Z1932 98),Z2795,Z3918⟩,⟨Z1027,Z2103,(R u59 Z3080 59),Z4000⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4122,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1406,Z2359,Z3603⟩,⟨(R Z614 u108 108),Z1791,Z2665,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2006 u71 71) u111 111),(R (R Z2910 u119 119) u128 128),Z3938⟩,⟨(R u18 Z1095 18),(R u98 Z2148 98),Z3220,(R Z4020 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1113 82),(R Z2166 u108 108),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z398,Z4128,Z398,Z398⟩,(R Z1418 u27 27),Z2365,Z3617⟩,⟨Z619,Z1799,Z2680,Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),Z2013,(R u59 Z2916 59),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4061 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,Z2224,Z3382⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1503,Z2448,Z3665⟩,⟨(R (R Z667 u79 79) u93 93),Z1860,(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨Z924,Z2046,Z2977,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4079,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨(R Z511 u66 66),(R (R Z1629 u31 31) u64 64),Z2499,Z3729⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1899 u97 97),Z2776,Z3906⟩,⟨(R u82 Z999 82),Z2071,(R u63 (R u59 Z3023 59) 63),(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,(R u91 Z1369 91),Z2337,Z3553⟩,⟨Z565,Z1752,Z2636,Z3774⟩,⟨Z793,(R u98 Z1943 98),Z2859,(R Z3924 u93 93)⟩,⟨Z1044,(R Z2115 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),(R u59 Z2180 59),Z3318⟩,⟨⟨(R Z402 u71 71),Z4132,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u91 Z1429 91),Z2370,Z3632⟩,⟨Z625,(R u34 Z1811 34),Z2690,Z3841⟩,⟨(R u18 Z890 18),Z2020,(R u59 Z2928 59),Z3950⟩⟩,⟨⟨⟨Z141,(R Z4065 u96 96),Z141,Z141⟩,(R (R Z1229 u87 87) u96 96),Z2232,Z3434⟩,⟨⟨(R u65 Z447 65),Z4157,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1510,(R (R Z2458 u47 47) u64 64),Z3684⟩,⟨Z694,Z1875,(R (R Z2748 u119 119) u125 125),Z3877⟩,⟨(R u91 Z952 91),Z2053,Z2994,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4091,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1303 18),Z2320,Z3495⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),(R (R Z2538 u97 97) u114 114),Z3739⟩,⟨Z780,Z1905,Z2782,Z3910⟩,⟨(R u82 Z1009 82),Z2088,(R u63 (R u59 Z3035 59) 63),Z3991⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4114,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u91 Z1375 91),Z2342,Z3582⟩,⟨Z587,Z1778,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨Z797,(R u98 Z1950 98),(R (R Z2883 u55 55) u64 64),Z3929⟩,⟨Z1076,(R u34 Z2122 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4051 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1182,(R Z2192 u47 47),Z3325⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1455,Z2376,Z3639⟩,⟨Z632,(R u98 Z1828 98),(R Z2697 u114 114),Z3850⟩,⟨(R u82 Z901 82),Z2031,Z2948,Z3956⟩⟩,⟨⟨⟨Z174,(R Z4070 u96 96),Z174,Z174⟩,Z1235,Z2240,Z3456⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1516,Z2476,Z3703⟩,⟨Z715,Z1882,Z2755,Z3895⟩,⟨Z970,Z2057,Z3001,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3505⟩,⟨(R u91 Z541 91),(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨Z784,(R u34 Z1917 34),Z2789,Z3915⟩,⟨Z1021,Z2096,(R u59 Z3074 59),Z3996⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4119,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u95 (R u91 Z1384 91) 95),Z2356,Z3595⟩,⟨Z597,Z1782,Z2653,Z3808⟩,⟨Z821,(R (R Z1979 u47 47) u55 55),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4056 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1190,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3337⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1473 u31 31) u61 61),Z2380,Z3651⟩,⟨Z638,(R u98 Z1841 98),Z2710,Z3857⟩,⟨(R u82 Z907 82),Z2042,(R (R Z2964 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4075 u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u91 Z1265 91),Z2276,Z3463⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,(R (R Z1547 u93 93) u96 96),(R (R Z2485 u111 111) u128 128),Z3719⟩,⟨Z721,Z1892,Z2762,(R Z3900 u87 87)⟩,⟨(R u18 Z982 18),Z2063,Z3010,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z276,Z4105,Z276,Z276⟩,(R u82 Z1329 82),Z2331,Z3538⟩,⟨(R u91 Z548 91),(R u98 Z1739 98),(R u59 Z2603 59),Z3763⟩,⟨Z788,(R u98 Z1936 98),Z2799,(R Z3919 u79 79)⟩,⟨Z1032,Z2106,(R u59 Z3081 59),Z4003⟩⟩,⟨⟨⟨Z353,Z4123,Z353,Z353⟩,Z1407,Z2361,Z3613⟩,⟨(R Z615 u108 108),Z1792,Z2666,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2911 u128 128),Z3939⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3221,(R Z4022 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4028 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1114 82),Z2170,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z399,Z4129,Z399,Z399⟩,(R u91 Z1423 91),Z2367,Z3618⟩,⟨Z621,(R u34 Z1801 34),Z2681,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),Z2014,Z2922,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,Z2228,Z3384⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1504,Z2450,Z3670⟩,⟨(R (R Z668 u79 79) u93 93),Z1866,Z2732,Z3873⟩,⟨Z936,Z2047,Z2978,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4081,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1296 18),(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨Z512,(R (R Z1630 u31 31) u64 64),Z2512,Z3733⟩,⟨Z777,(R Z1900 u97 97),Z2778,Z3907⟩,⟨(R u82 Z1000 82),Z2076,(R u63 (R u59 Z3024 59) 63),(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z289,Z4111,Z289,Z289⟩,(R u91 Z1370 91),Z2338,Z3555⟩,⟨Z568,Z1769,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨Z794,(R u98 Z1944 98),Z2875,(R Z3925 u96 96)⟩,⟨Z1046,(R Z2116 u97 97),(R (R Z3119 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),(R u59 Z2184 59),Z3319⟩,⟨⟨(R Z403 u71 71),Z4135,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u91 Z1430 91),Z2371,Z3633⟩,⟨Z628,(R u34 Z1813 34),Z2691,Z3847⟩,⟨(R u18 Z891 18),Z2021,(R Z2937 u61 61),Z3951⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4067 u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1230 u87 87) u96 96),Z2233,Z3439⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1512,(R (R Z2459 u47 47) u64 64),Z3686⟩,⟨Z695,Z1877,(R (R Z2750 u119 119) u125 125),Z3878⟩,⟨Z953,Z2054,Z2995,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4093,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨Z525,(R u34 (R u1 Z1668 1) 34),(R (R Z2539 u97 97) u114 114),Z3741⟩,⟨Z781,(R u34 Z1906 34),Z2783,Z3912⟩,⟨(R u82 Z1010 82),Z2091,(R u59 (R Z3042 u27 27) 59),Z3993⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4115,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u95 (R u91 Z1378 91) 95),Z2343,Z3589⟩,⟨Z588,Z1779,(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨Z814,Z1955,(R (R Z2884 u55 55) u64 64),Z3930⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3177,Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4053 u93 93),Z88,Z88⟩,Z1184,Z2211,Z3327⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1469 u31 31) u61 61),Z2377,Z3641⟩,⟨Z633,(R u98 Z1829 98),(R Z2699 u114 114),Z3852⟩,⟨(R u82 Z902 82),Z2039,(R (R Z2959 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨Z176,(R Z4071 u96 96),Z176,Z176⟩,Z1242,Z2241,Z3458⟩,⟨⟨Z460,Z4162,Z460,Z460⟩,Z1525,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3704⟩,⟨Z718,Z1886,Z2756,Z3896⟩,⟨(R u18 Z972 18),Z2058,Z3003,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4101,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨Z542,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨Z785,(R u34 Z1918 34),Z2793,Z3916⟩,⟨Z1023,Z2100,(R u59 Z3075 59),Z3997⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4120,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R u91 Z1391 91) u123 123),Z2357,Z3596⟩,⟨Z612,Z1789,Z2654,Z3809⟩,⟨(R (R Z824 u79 79) u96 96),Z1985,(R (R Z2907 u119 119) u128 128),Z3936⟩,⟨(R u18 Z1087 18),(R u34 Z2135 34),(R (R Z3200 u61 61) u64 64),(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4057 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,(R (R Z2220 u108 108) u123 123),Z3339⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1500,Z2381,Z3653⟩,⟨Z651,(R Z1850 u108 108),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u82 Z910 82),Z2043,Z2965,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4076 u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u91 Z1277 91),Z2283,Z3464⟩,⟨⟨Z498,Z4166,Z498,Z498⟩,(R (R Z1548 u93 93) u96 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3721⟩,⟨Z722,Z1893,Z2767,(R Z3902 u93 93)⟩,⟨(R u18 Z983 18),Z2064,(R Z3016 u114 114),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z277,Z4106,Z277,Z277⟩,(R u82 Z1332 82),Z2332,Z3540⟩,⟨(R u91 Z554 91),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u59 Z2609 59),Z3764⟩,⟨Z789,(R u98 Z1937 98),(R Z2802 u114 114),Z3920⟩,⟨Z1037,Z2109,Z3091,Z4005⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4124,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1411,Z2362,Z3614⟩,⟨(R Z616 u108 108),(R Z1794 u97 97),Z2671,Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2912,(R Z3940 u79 79)⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3223,(R Z4023 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4029 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R u59 Z2173 59),(R Z3229 u128 128)⟩,⟨⟨(R Z400 u71 71),Z4130,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u91 Z1424 91),Z2368,Z3619⟩,⟨Z622,(R u34 Z1802 34),Z2682,Z3831⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,(R u59 Z2926 59),Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4063 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,Z2229,Z3385⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1507,Z2453,Z3680⟩,⟨(R (R Z670 u79 79) u93 93),Z1868,Z2736,Z3874⟩,⟨(R Z941 u27 27),Z2051,Z2989,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4083,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1297 18),Z2307,Z3491⟩,⟨Z513,(R (R Z1631 u31 31) u64 64),Z2525,Z3735⟩,⟨Z778,(R Z1901 u97 97),Z2779,Z3908⟩,⟨(R u82 Z1007 82),Z2077,(R u63 (R u59 Z3029 59) 63),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4112,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u95 (R u91 Z1372 91) 95),Z2339,Z3560⟩,⟨Z575,Z1770,(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨Z795,(R u98 Z1948 98),(R (R Z2880 u55 55) u64 64),Z3926⟩,⟨Z1059,Z2117,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4033 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1132 7),(R u59 Z2186 59),Z3321⟩,⟨⟨(R Z404 u71 71),Z4136,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1436,Z2374,Z3635⟩,⟨Z630,Z1824,Z2692,Z3848⟩,⟨(R u18 Z894 18),Z2025,Z2946,Z3952⟩⟩,⟨⟨⟨Z172,(R Z4068 u96 96),Z172,Z172⟩,(R (R Z1232 u87 87) u96 96),Z2235,Z3451⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1513,(R (R Z2460 u47 47) u64 64),Z3688⟩,⟨Z703,Z1880,(R (R Z2752 u119 119) u125 125),Z3879⟩,⟨(R u91 Z963 91),Z2055,Z2997,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4095,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1306 18),(R Z2324 u111 111),Z3498⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨Z782,(R u34 Z1910 34),Z2787,Z3913⟩,⟨(R u82 Z1011 82),Z2093,Z3071,Z3994⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u95 (R u91 Z1379 91) 95),Z2344,Z3591⟩,⟨Z590,Z1780,Z2647,Z3803⟩,⟨Z816,Z1958,Z2897,Z3931⟩,⟨(R u18 Z1081 18),(R u34 Z2126 34),Z3197,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4054 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3328⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1470 u31 31) u61 61),Z2378,Z3644⟩,⟨Z634,(R u98 Z1837 98),Z2700,Z3854⟩,⟨(R u82 Z903 82),Z2040,(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z184,(R Z4073 u96 96),Z184,Z184⟩,Z1254,Z2242,Z3460⟩,⟨⟨Z463,Z4163,Z463,Z463⟩,Z1545,(R (R Z2483 u108 108) u111 111),Z3706⟩,⟨Z719,Z1887,Z2757,(R Z3897 u79 79)⟩,⟨(R u18 Z974 18),Z2059,Z3004,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4103,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1325 82),Z2329,Z3521⟩,⟨(R u91 Z546 91),(R u98 Z1735 98),Z2594,Z3761⟩,⟨Z786,(R u34 Z1922 34),Z2794,Z3917⟩,⟨Z1025,Z2102,(R u59 Z3079 59),Z3998⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4121,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1394,Z2358,Z3602⟩,⟨(R Z613 u108 108),Z1790,Z2664,Z3813⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3937⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),(R (R Z3201 u61 61) u64 64),(R (R Z4019 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4059 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3341⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1501,Z2435,Z3661⟩,⟨Z653,Z1852,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2044,Z2966,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4077 u96 96),Z194,Z194⟩,(R Z1286 u93 93),(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨⟨(R Z509 u66 66),Z4167,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1617,(R (R Z2487 u108 108) u128 128),Z3724⟩,⟨Z723,Z1894,Z2768,(R Z3903 u96 96)⟩,⟨(R u18 Z985 18),Z2065,(R Z3017 u114 114),(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z281,Z4108,Z281,Z281⟩,(R u82 Z1334 82),Z2333,Z3542⟩,⟨(R u91 Z558 91),Z1746,Z2623,Z3767⟩,⟨Z791,(R u98 Z1938 98),(R Z2804 u114 114),Z3921⟩,⟨Z1038,(R Z2112 u97 97),(R Z3097 u64 64),Z4006⟩⟩,⟨⟨⟨Z391,Z4125,Z391,Z391⟩,Z1412,Z2363,Z3615⟩,⟨(R Z617 u108 108),(R Z1795 u97 97),Z2678,Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u59 Z2914 59),Z3942⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128),(R Z4024 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
