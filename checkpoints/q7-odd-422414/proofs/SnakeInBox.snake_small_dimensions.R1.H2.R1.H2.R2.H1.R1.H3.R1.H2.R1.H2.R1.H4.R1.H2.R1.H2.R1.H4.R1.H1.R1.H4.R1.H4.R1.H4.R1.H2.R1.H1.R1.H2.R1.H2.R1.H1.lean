import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (lf 155655) (lf 32438747504683) (lf 68725718605853) (lf 131951865233436)) (node (lf 96217938911371) (lf 7852171285) (lf 1099011914909499570) (lf 117660227125306)) (node (lf 6789122479188201341064) (lf 106115557171377) (lf 3326245) (lf 133055537627226)) (node (lf 53330676293657) (lf 6510207053) (lf 3424633) (lf 53330676293657))) (node (node (lf 13355786375) (lf 15906349229) (lf 15101296856) (lf 133051511095326)) (node (lf 792721505079361672) (lf 101167352037526) (lf 8121131097) (lf 128655746220096)) (node (lf 102815008776331) (lf 1745091) (lf 3506491) (lf 16108003440)) (node (lf 123705863938193) (lf 5973385299) (lf 100065222246416) (lf 123705863938193))) (node (node (lf 2885787659) (lf 62125695688721) (lf 2007269) (lf 835619)) (node (lf 7748434236364146507923) (lf 864792845495894168) (lf 1711436585663037532) (lf 15705071722)) (node (lf 8117414157133615890572) (lf 1646665) (lf 3293523) (lf 16241328242)) (node (lf 434221) (lf 5839151127) (lf 86871619387416) (lf 434221))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 110016382146554406048989228) (lf 102266795671606)) (node (lf 118208171548823) (lf 68723570860061) (lf 3244301) (lf 138552290541646)) (node (lf 35736342749213) (lf 1679437) (lf 3359083) (lf 35736342749213)) (node (lf 100617059360903) (lf 119311441764505) (lf 131951596797976) (lf 100617059360903)))) (node (node (node (lf 1335431) (lf 96218878664843) (lf 123709890977997) (lf 10940039198)) (node (lf 113810124955783) (lf 12685090997) (lf 112434528969722038816768052) (lf 12483084346)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 3359023) (lf 15369764960)) (node (lf 106113677910173) (lf 6510206993) (lf 3375485) (lf 106113677910173))) (node (node (lf 11208417415) (lf 1360113478899417102) (lf 15101264032) (lf 12215148598)) (node (lf 3422740499) (lf 66524816023607) (lf 8120901689) (lf 13825065027)) (node (lf 8043618172539877081226) (lf 1745101) (lf 3408193) (lf 16913309820)) (node (lf 123708011454617) (lf 7852433429) (lf 113259361976336) (lf 123708011454617))) (node (node (lf 10403045515) (lf 106114751783085) (lf 66528037642313) (lf 16107044899)) (node (lf 117108525703317) (lf 1414163272303001642) (lf 16980484285) (lf 1597560)) (node (lf 1288047087694594062) (lf 13490512009) (lf 3473755) (lf 1288047087694594062)) (node (lf 1482915) (lf 118761685926086) (lf 102264782405656) (lf 1482915))) (node (node (lf 43432789811215) (lf 1466419) (lf 9298226494919463764140) (lf 117659958689846)) (node (lf 118208171532435) (lf 139101174472885) (lf 3391773) (lf 15369683030)) (node (lf 53328528793625) (lf 7315496973) (lf 3260781) (lf 53328528793625)) (node (lf 3825606697) (lf 1008925627905638600) (lf 86871887822876) (lf 3825606697)))) (node (node (node (lf 1597579) (lf 4094042157) (lf 9298167940976811344076) (lf 13087522846)) (node (lf 7600770206283894702214) (lf 9002857885867424759956) (lf 991319) (lf 12483231802)) (node (lf 50029725442067) (lf 811075) (lf 3522863) (lf 133055940280416)) (node (lf 123705863954585) (lf 7584096273) (lf 3506557) (lf 123705863954585))) (node (node (lf 40133852274697) (lf 96768768688270) (lf 1089996469384528034) (lf 13825064995)) (node (lf 10134659219) (lf 106115288719541) (lf 2072795) (lf 14631329882)) (node (lf 121506572230805) (lf 1630279) (lf 3547567) (lf 983142)) (node (lf 319523) (lf 14832836821) (lf 15369109520) (lf 319523))) (node (node (lf 13624500363) (lf 106114751783057) (lf 1630362445917470762) (lf 1335416)) (node (lf 1237015) (lf 12685107379) (lf 3293443) (lf 123159127523406)) (node (lf 720663361889681550) (lf 1044953874296258696) (lf 3375457) (lf 720663361889681550)) (node (lf 1482925) (lf 1777753) (lf 113259898847256) (lf 1482925))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 16175169768) (lf 12214648886)) (node (lf 118209782210711) (lf 9298023808194401632412) (lf 3408159) (lf 133055269191766)) (node (lf 18143888220177) (lf 15906611405) (lf 3375473) (lf 18143888220177)) (node (lf 15637749927) (lf 1558296054712647706) (lf 105563585773596) (lf 15637749927)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 1843297) (lf 15369224222)) (node (lf 720655664502898824) (lf 101717107859607) (lf 843863) (lf 119859653066816)) (node (lf 50031738707979) (lf 1859779) (lf 3326259) (lf 1876070)) (node (lf 88521223381137) (lf 133605092925651) (lf 85771570872336) (lf 88521223381137))) (node (node (lf 900812294115631238) (lf 35737416622121) (lf 958565) (lf 14631067738)) (node (lf 12013723795) (lf 106115288703129) (lf 1990843) (lf 1876163)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 3359055) (lf 15704457322)) (node (lf 1368227) (lf 16443416725) (lf 133050571571216) (lf 1368227))) (node (node (lf 95117487743115) (lf 132504104607917) (lf 68727060930667) (lf 13087653934)) (node (lf 84023517546404981246148614) (lf 35738222026781) (lf 3482023) (lf 128656685744206)) (node (lf 87421510402190) (lf 113813212455051) (lf 3514795) (lf 87421510402190)) (node (lf 56628003282983) (lf 53332287332377) (lf 10201374744) (lf 56628003282983))) (node (node (lf 113809185431687) (lf 3825639475) (lf 132506990739632) (lf 138550679928886)) (node (lf 48932092846103) (lf 1441187618913452064) (lf 3178789) (lf 15369715802)) (node (lf 53328528777233) (lf 13893189830) (lf 3539313) (lf 53328528777233)) (node (lf 12416524425) (lf 68725987057755) (lf 119857237147676) (lf 12416524425))))) (node (node (node (node (lf 9518817198302440800262) (lf 58827831877675) (lf 68725987057749) (lf 133051376877596)) (node (lf 113810124955787) (lf 12416622771) (lf 2007157) (lf 119859250413626)) (node (lf 7969714099905612644488) (lf 106115288670369) (lf 3162407) (lf 14630715482)) (node (lf 53330676293649) (lf 6510207049) (lf 3449251) (lf 53330676293649))) (node (node (lf 10134610055) (lf 15906218125) (lf 123709823844512) (lf 10604183582)) (node (lf 1543675923) (lf 100617260679318) (lf 8121131065) (lf 131954281152576)) (node (lf 8043618172539944263826) (lf 1679561) (lf 3522875) (lf 16242221170)) (node (lf 123708011454621) (lf 7852433491) (lf 102264245534736) (lf 123708011454621))) (node (node (lf 1812062219) (lf 62126769446957) (lf 7047274595) (lf 1335398)) (node (lf 15944596496403) (lf 864792845361676440) (lf 1711436585663037500) (lf 16107724912)) (node (lf 1302559) (lf 729161) (lf 3342675) (lf 16912449656)) (node (lf 10773348927599370633250) (lf 119311441748167) (lf 10200834072) (lf 10773348927599370633250))) (node (node (lf 918828892453732493) (lf 132504104607889) (lf 110016824881924623227781164) (lf 105565330604086)) (node (lf 118207768879239) (lf 68723839311925) (lf 3391763) (lf 119861129461846)) (node (lf 53328528793629) (lf 630859) (lf 3391851) (lf 53328528793629)) (node (lf 783718705347707014) (lf 123709622509769) (lf 133051108442136) (lf 783718705347707014)))) (node (node (node (lf 1597575) (lf 8633913991695816810658) (lf 121510733389981) (lf 100066161770526)) (node (lf 113811198697607) (lf 12416622741) (lf 1135041811574325428) (lf 128655343566906)) (node (lf 1269787) (lf 106115489988768) (lf 3408175) (lf 15033221216)) (node (lf 123705863954589) (lf 7583948817) (lf 3391869) (lf 123705863954589))) (node (node (lf 13355901063) (lf 1360113478899384334) (lf 123709823844512) (lf 12483584058)) (node (lf 5570224147) (lf 35737953542169) (lf 13872496542763149099064) (lf 13826023502)) (node (lf 85837127663781805736280084) (lf 1876173) (lf 3473729) (lf 15704342630)) (node (lf 123708011454609) (lf 14564368595) (lf 117657408552976) (lf 123708011454609))) (node (node (lf 11476787339) (lf 132503030849709) (lf 66528037642281) (lf 16107462768)) (node (lf 954848893111279762) (lf 1414163272303001626) (lf 3162371) (lf 16913031292)) (node (lf 1288047087694561294) (lf 15638143177) (lf 3490139) (lf 1288047087694561294)) (node (lf 1417385) (lf 118761685926038) (lf 105563317338136) (lf 1417385))) (node (node (lf 43433863553039) (lf 63225878437907) (lf 1974385) (lf 119858981978166)) (node (lf 118209782145171) (lf 106115557073053) (lf 3490077) (lf 14362132566)) (node (lf 35736342749201) (lf 14832738507) (lf 3309933) (lf 35736342749201)) (node (lf 11879653543) (lf 1008925627771322520) (lf 10940022812) (lf 11879653543)))) (node (node (node (lf 1335443) (lf 7315234829) (lf 9298167940976811344028) (lf 113260301500446)) (node (lf 7600842271574581174410) (lf 1499191) (lf 991287) (lf 138550948364346)) (node (lf 50031738724379) (lf 1630403) (lf 3162419) (lf 15033368672)) (node (lf 106113677910161) (lf 1728595) (lf 3539325) (lf 106113677910161))) (node (node (lf 84122371432583) (lf 96768768655502) (lf 1876069) (lf 13825761358)) (node (lf 10403094675) (lf 101717107974297) (lf 2072763) (lf 15033172035)) (node (lf 103914654638221) (lf 56630151028807) (lf 3178821) (lf 16912449638)) (node (lf 352291) (lf 16443449557) (lf 9664512016) (lf 352291))) (node (node (lf 7453250302387237781643) (lf 132504104607919) (lf 1630362445917274154) (lf 16912449571)) (node (lf 17044108140563) (lf 1548349) (lf 3326211) (lf 13825253454)) (node (lf 87971601793174) (lf 1663051) (lf 3408225) (lf 87971601793174)) (node (lf 1876149) (lf 66526963769431) (lf 117657945423896) (lf 1876149))) (node (node (lf 113809185431691) (lf 133602945163411) (lf 132506990739632) (lf 128655075131446)) (node (lf 118209782145159) (lf 9298010295745849426076) (lf 3473695) (lf 14362280022)) (node (lf 35736342732825) (lf 14832738445) (lf 3441009) (lf 35736342732825)) (node (lf 12416589993) (lf 1558296054712582170) (lf 13087506460) (lf 12416589993)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 6510288929) (lf 10604036126)) (node (lf 792713258540826760) (lf 828762948696850582) (lf 843831) (lf 123158187999296)) (node (lf 87421711769747) (lf 11953940565911115726914) (lf 3359035) (lf 15704342629)) (node (lf 106113677893785) (lf 133605361377491) (lf 86871082516496) (lf 106113677893785))) (node (node (lf 900812294652502150) (lf 62125695688745) (lf 1876195) (lf 15033172003)) (node (lf 14161207443) (lf 106115288604825) (lf 1925339) (lf 835651)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 3457359) (lf 138554169589866)) (node (lf 1400995) (lf 1761367) (lf 9664659472) (lf 1400995))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 68726792478765) (lf 11677777966)) (node (lf 100615582834835) (lf 68723839311931) (lf 3514795) (lf 131955220676686)) (node (lf 1318945) (lf 129206509461643) (lf 3539297) (lf 1318945)) (node (lf 56628003266567) (lf 53332287234073) (lf 15369175064) (lf 56628003266567))) (node (node (lf 96217938927759) (lf 4094074931) (lf 1990771) (lf 105565599039546)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 3195173) (lf 14630568026)) (node (lf 53330676293661) (lf 113813011087502) (lf 3309941) (lf 53330676293661)) (node (lf 15637881001) (lf 53332555816989) (lf 123155772080156) (lf 15637881001))))) (node (node (node (node (lf 1138823) (lf 32438747488267) (lf 68725987057741) (lf 10469965852)) (node (lf 113811198697611) (lf 12685058227) (lf 68727597867093) (lf 123157785346106)) (node (lf 7969822190145161576596) (lf 869298094524989600) (lf 3211559) (lf 138553095848026)) (node (lf 88521357631641) (lf 5302198289) (lf 3187075) (lf 88521357631641))) (node (node (lf 11208351879) (lf 1433647) (lf 123709823844512) (lf 138549069316126)) (node (lf 3422724115) (lf 1515577) (lf 8121032793) (lf 12885884992)) (node (lf 8043618172539944263818) (lf 1745097) (lf 3350935) (lf 983141)) (node (lf 106113677861009) (lf 5704933397) (lf 105562780467216) (lf 106113677861009))) (node (node (lf 5033287691) (lf 62126769446953) (lf 66528037642343) (lf 15704342563)) (node (lf 46731190542357) (lf 1531963) (lf 1711436585662906428) (lf 16241942642)) (node (lf 17044242358287) (lf 14564270279) (lf 3359067) (lf 17044242358287)) (node (lf 1384611) (lf 119311441649815) (lf 10939990040) (lf 1384611))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 139104396091627) (lf 13087719478)) (node (lf 118209782161559) (lf 68723839311901) (lf 3277079) (lf 123159664394326)) (node (lf 18144022437905) (lf 893005) (lf 3457387) (lf 18144022437905)) (node (lf 819747502366670982) (lf 123709622509721) (lf 10201530392) (lf 819747502366670982)))) (node (node (node (lf 1204363) (lf 8633913990596238000266) (lf 123709890928797) (lf 102265185058846)) (node (lf 113811198828687) (lf 16443187381) (lf 991347) (lf 131953878499386)) (node (lf 32437673631771) (lf 106115221553312) (lf 3457327) (lf 128657893703776)) (node (lf 88521357598865) (lf 7583932433) (lf 3416479) (lf 88521357598865))) (node (node (lf 13356032135) (lf 1360112928808026126) (lf 106994141352965631956762658) (lf 12886237248)) (node (lf 5570453523) (lf 66524816023593) (lf 2072819) (lf 14362001475)) (node (lf 85837127663781805736280076) (lf 1876181) (lf 3506497) (lf 16107044966)) (node (lf 8264866511433774596240) (lf 14832804051) (lf 119856431841296) (lf 8264866511433774596240))) (node (node (lf 13624270987) (lf 106114751783081) (lf 128108407095464) (lf 16241680498)) (node (lf 954862087250813074) (lf 1414163272302936090) (lf 3227907) (lf 117661569302606)) (node (lf 88521357615255) (lf 14564270217) (lf 3539291) (lf 88521357615255)) (node (lf 1482921) (lf 118761685827734) (lf 10201096216) (lf 1482921))) (node (node (lf 43433863667727) (lf 92487031301390908245950482) (lf 1657386792527921200) (lf 123157516910646)) (node (lf 100615985488007) (lf 139101174472861) (lf 3522845) (lf 128657222615126)) (node (lf 53328528793617) (lf 15906480331) (lf 3342701) (lf 53328528793617)) (node (lf 12416524455) (lf 51133398212635) (lf 100066027552796) (lf 12416524455)))) (node (node (node (lf 1597587) (lf 11879686315) (lf 9298167940976811278492) (lf 119857371365406)) (node (lf 7600842271574581174406) (lf 3825655831) (lf 942183) (lf 13087801408)) (node (lf 50031738740763) (lf 1663171) (lf 3277107) (lf 138553498501216)) (node (lf 123705863954577) (lf 63228026183699) (lf 3383707) (lf 123705863954577))) (node (node (lf 110511187370119) (lf 96218677297294) (lf 827491) (lf 14362001443)) (node (lf 12013707411) (lf 106115288719529) (lf 1990891) (lf 15033983072)) (node (lf 121506572181645) (lf 43435608825863) (lf 3293509) (lf 131957099724906)) (node (lf 417827) (lf 16443482325) (lf 128652524994576) (lf 417827))) (node (node (lf 9887797121270329483274) (lf 132503030849681) (lf 1062978719843958954) (lf 16912769148)) (node (lf 17044108140551) (lf 35738222026805) (lf 3350935) (lf 15369617486)) (node (lf 87971601793166) (lf 58829979639883) (lf 3473761) (lf 87971601793166)) (node (lf 1026919682631073954) (lf 53332287348761) (lf 119856968712216) (lf 1026919682631073954))) (node (node (lf 87420906365063) (lf 8929061900174174208146) (lf 16175169712) (lf 131953610063926)) (node (lf 6715326495144419672198) (lf 1581121) (lf 3490079) (lf 138552827412566)) (node (lf 53328528777241) (lf 1695823) (lf 3457393) (lf 53328528777241)) (node (lf 11879653513) (lf 1558295504352788506) (lf 113260167282716) (lf 11879653513)))) (node (node (node (lf 9597689991) (lf 11879686285) (lf 1585320401323098144) (lf 128653464518686)) (node (lf 792721505079378060) (lf 101167352135846) (lf 712759) (lf 15369502784)) (node (lf 87421711769739) (lf 1646787) (lf 3391803) (lf 15705350250)) (node (lf 123705863938201) (lf 133605092909203) (lf 10939924496) (lf 123705863938201))) (node (node (lf 1138699) (lf 35737416622097) (lf 1908965) (lf 15033720928)) (node (lf 12013756563) (lf 864792845495992488) (lf 2072701) (lf 1597542)) (node (lf 8117414157133615939724) (lf 927851487757353094) (lf 3162451) (lf 16107110512)) (node (lf 1466531) (lf 5973401683) (lf 138548129792016) (lf 1466531))) (node (node (lf 112710479093899) (lf 106114751733905) (lf 68727060930637) (lf 131953073193006)) (node (lf 87421443301511) (lf 68723570860085) (lf 3547567) (lf 133054732320846)) (node (lf 18144022470681) (lf 8634058124478226456770) (lf 3309923) (lf 18144022470681)) (node (lf 88859811120682653817520134) (lf 66526963769369) (lf 10201382936) (lf 88859811120682653817520134))) (node (node (lf 113810124972175) (lf 7852171315) (lf 64329148424243) (lf 13087752250)) (node (lf 84628054252200188107210760) (lf 1441187618644951072) (lf 3260709) (lf 128657491050586)) (node (lf 35736342700049) (lf 13893189774) (lf 3342709) (lf 35736342700049)) (node (lf 15637749897) (lf 68725718605909) (lf 10469818396) (lf 15637749897))))) (node (node (node (node (lf 1204359) (lf 58827831894059) (lf 68725987057693) (lf 138548935098396)) (node (lf 96217938911367) (lf 12148170901) (lf 68727597867061) (lf 15369453626)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 3326247) (lf 15033213024)) (node (lf 88521357631633) (lf 7584096335) (lf 3219847) (lf 88521357631633))) (node (node (lf 13355835527) (lf 1360113478899417126) (lf 15101296800) (lf 11678277678)) (node (lf 5570207763) (lf 35737953558553) (lf 8121032761) (lf 138551351017536)) (node (lf 8043618171440365453450) (lf 1876169) (lf 3375425) (lf 1876088)) (node (lf 123705863905425) (lf 7852466261) (lf 13087408144) (lf 123705863905425))) (node (node (lf 9597722763) (lf 62126769446929) (lf 62129454243881) (lf 15704809578)) (node (lf 99516339658901) (lf 33539064422427) (lf 1711436585126035516) (lf 983107)) (node (lf 1288047087694594070) (lf 15638012103) (lf 3391835) (lf 1288047087694594070)) (node (lf 1417379) (lf 118211661586583) (lf 100065759117336) (lf 1417379))) (node (node (lf 25840603766799) (lf 8855301943827497320616) (lf 139104396091565) (lf 113261912113206)) (node (lf 100615985488019) (lf 106115557138589) (lf 3522841) (lf 14362124374)) (node (lf 35736342749209) (lf 630797) (lf 3539307) (lf 35736342749209)) (node (lf 3288670247) (lf 119311441666201) (lf 138548666662936) (lf 3288670247)))) (node (node (node (lf 1335435) (lf 3288703019) (lf 123709890863261) (lf 105563719991326)) (node (lf 6420178585566483398790) (lf 12685058197) (lf 991335) (lf 133053390143546)) (node (lf 50029859676187) (lf 680003) (lf 3506479) (lf 131956428636256)) (node (lf 106113677910169) (lf 7584096329) (lf 3473789) (lf 106113677910169))) (node (node (lf 13745036271623) (lf 96768768688294) (lf 1053967672365564066) (lf 1597603)) (node (lf 82814444134824463330082835) (lf 66524816023577) (lf 2072811) (lf 14362894422)) (node (lf 103914654638235) (lf 1026937276964864194) (lf 3522881) (lf 16241279078)) (node (lf 8265006124671624741008) (lf 14295916693) (lf 123154966773776) (lf 8265006124671624741008))) (node (node (lf 13624369291) (lf 132503030849705) (lf 59930564976683) (lf 983075)) (node (lf 954862087519248530) (lf 1414162721943142426) (lf 3260675) (lf 119860592590926)) (node (lf 88521357582479) (lf 15638012041) (lf 3318163) (lf 88521357582479)) (node (lf 1876137) (lf 118211594469526) (lf 13087473688) (lf 1876137))) (node (node (lf 87420906365067) (lf 133602945179827) (lf 132507057856689) (lf 15369420854)) (node (lf 118208171532423) (lf 9298023808194401697948) (lf 3359007) (lf 131955757547606)) (node (lf 53330676293663) (lf 13758980237) (lf 3285391) (lf 53330676293663)) (node (lf 11342766217) (lf 1558296054712647754) (lf 102265050841116) (lf 11342766217)))) (node (node (node (lf 873787397950750854) (lf 12684992683) (lf 9298154428528259072156) (lf 123155906297886)) (node (lf 1187857) (lf 101717107957911) (lf 942167) (lf 113262583201856)) (node (lf 50031738707987) (lf 1728707) (lf 3309875) (lf 835685)) (node (lf 123708011454623) (lf 102158438002440724053245970) (lf 83572547584016) (lf 123708011454623))) (node (node (lf 92919001391241) (lf 1450033) (lf 893029) (lf 14362632278)) (node (lf 10403111059) (lf 106115288719513) (lf 1990875) (lf 1597541)) (node (lf 121508719730837) (lf 118211393167559) (lf 3162443) (lf 133056611369066)) (node (lf 811043) (lf 14832803989) (lf 131951059927056) (lf 811043))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 1941613) (lf 105564793733166)) (node (lf 30238650343447) (lf 35738222026797) (lf 3416479) (lf 13825261646)) (node (lf 87971601760398) (lf 99739700883462732043010058) (lf 3490145) (lf 87971601760398)) (node (lf 1368103) (lf 66526426882073) (lf 123155503644696) (lf 1368103))) (node (node (lf 96216999387271) (lf 1482805) (lf 16175136944) (lf 12214796342)) (node (lf 1253401) (lf 1441187618913452080) (lf 3522847) (lf 123159932829786)) (node (lf 35736342732817) (lf 1504245711217672206) (lf 3482023) (lf 35736342732817)) (node (lf 15637815465) (lf 1810525) (lf 117658213859356) (lf 15637815465)))) (node (node (node (lf 11208302727) (lf 15906250925) (lf 123709890961569) (lf 131951999451166)) (node (lf 792721505079378056) (lf 101167352135830) (lf 8121131113) (lf 12885737536)) (node (lf 120407194837147) (lf 1679555) (lf 3473723) (lf 16107044965)) (node (lf 106113677893777) (lf 1744981) (lf 95667175669776) (lf 106113677893777))) (node (node (lf 1006739467) (lf 62126769446959) (lf 1941733) (lf 1335397)) (node (lf 14161240211) (lf 864792845495992472) (lf 68727329235005) (lf 15704342595)) (node (lf 8117414155484147122316) (lf 963880284776317062) (lf 3277139) (lf 138554572243056)) (node (lf 1859747) (lf 5973401623) (lf 85772107743256) (lf 1859747))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 68727060930605) (lf 11677925422)) (node (lf 100615985504407) (lf 68723570860077) (lf 3383707) (lf 13825409102)) (node (lf 18144022470673) (lf 8634058123378647646346) (lf 3342691) (lf 18144022470673)) (node (lf 100617059377319) (lf 123709622509781) (lf 128653061865496) (lf 100617059377319))) (node (node (lf 113811198713999) (lf 7852204085) (lf 16309182643) (lf 113262180548666)) (node (lf 119309428007061) (lf 11806208974138999439392) (lf 3309861) (lf 131956025983066)) (node (lf 53328528744465) (lf 13893157006) (lf 3252619) (lf 53328528744465)) (node (lf 1400875) (lf 68725718605901) (lf 128653330300956) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195e12082470cad 0x195c2cf823f0b49 0x195e1c386de8b3f 0x13ba198c3310791) (w 0x1d1629384ef8b2a 0x149a3a3c3dd0bb9 0x1d1417d47498b2a 0x1c3c1ee85e08e97)) (q (w 0x4540a3474d8e7a 0x188c348816f0e9f 0x1fc1be47518e06 0x14be26e852e8ea7) (w 0x1d1e39887470e15 0xcba2c0c5830b01 0x1654284458387ce 0x1d5e27785508eab))) (q (q (w 0x165428d47598296 0x1cb41c885b28a37 0x1d761c8859a8eb7 0x70c29a854f09fd) (w 0x7b414f475f8636 0x14263a485088ec3 0xdf23b1c2a5053d 0x137427b47658092)) (q (w 0x1d9e03c837e89ef 0x1c4c3b4c3910b75 0x15dc279476b8e7a 0x34414f476d8a1a) (w 0x123c24886ea8edf 0x1cc424c86f28ee3 0x4540a447718ee2 0x123c24986708ee7)))) (q (q (q (w 0x19dc24d87308ce3 0x8a2338c6710eeb 0x5ac2d74777840e 0x6540ab477982de) (w 0x1df624786fa8ef7 0x9b427c85850a25 0x3c40ac45138386 0x1e061a3844c8eff)) (q (w 0x122a3c1c2db05ed 0xb74261428d851a 0x112c23642dd890e 0x1db40a4423b8476) (w 0x1e1628d85268917 0x154a3c3c19702ad 0x19a23c4c58b0b1a 0x19a60a980df01c2))) (q (q (w 0x1abe3578637002d 0x14b42abc5590aad 0x14ee2bb853a8f17 0x14a23c6c25f0619) (w 0x15123c7c58b0b1a 0x1e4e2a887918b2a 0x14723cac4db0a41 0x1e6627887978b1a)) (q (w 0x5a3cac7950a95 0x162231cc6b10c72 0x1b2c00b46b18f22 0x18b400b46cb8caa) (w 0x1ad400b462d8d2a 0x18ac00b463d8c7a 0x86c179462b8cfa 0xf861f085828d6b))))) (q (q (q (q (w 0x8ac286c4d90a19 0x3409145838a56 0x12443a14123824a 0x199a3cdc6f5024b) (w 0x5a3cec6df0926 0x1442314c6650c52 0x16342c5451189ba 0x199626d84f48b17)) (q (w 0x19b434d82a90e25 0x8ac26d850e8f3f 0x18dc0ea422b89ea 0x19540ea44db8dd2) (w 0x124434844f58e52 0x124c31146378d02 0x1354280460b8c16 0x2040aa44d58386))) (q (q (w 0x19563c582fa8a03 0x1e860dc81bd0545 0xf3a3d1c08102b1 0x5623d2c313062e) (w 0x124c352408d811a 0x124c38946638cc6 0x94c18347a78cda 0x160e2c182fa8f53)) (q (w 0x151a29cc5950a71 0x14ec27947ab8b1a 0x1eb612c830a8a77 0xa3c1db8137019d) (w 0xde4026808e826f 0xc4c19f408f86fe 0x4de0588136867f 0xdac204812300a5)))) (q (q (q (w 0x1c9c24886e88813 0xd661ac837c8f5f 0x1ec616d82d90c0d 0x1ece34482d90bf9) (w 0x189e3138659002d 0x19663d287a1002d 0x2cc1db8131019d 0x1aac31980168167)) (q (w 0x33e14380ce8263 0x1bc20f1c1b903c5 0x17f2319c499092a 0x1aae344861b021a) (w 0x15d2378c34b08ed 0x100437b44d989b2 0x15822bac5fb0e2a 0x81c16645618b2a))) (q (q (w 0x73415f459585c2 0x115c23a42bf8582 0x1e860fd84768583 0xbe23dac33b06fd) (w 0x46c0a947b78f1e 0x7ee0fd83508f73 0x1bba1a8c28905e5 0x10fc23447bb8722)) (q (w 0xbe43c282ca8f7b 0x132e2c284ca8f7f 0x1f060e1800309f2 0xe23e1c23708e9) (w 0x142417d47c5869a 0x85410645098452 0x1f262c6850a8f8f 0xaa42f247cb8a3a)))))) (q (q (q (q (q (w 0x1e1417c47cd854e 0x1e163c282cc8f9f 0x97c3e8c2f3060d 0x1f560e581cd0fa7) (w 0x1f5e34882070cbd 0x17e226ec4dd0a45 0x10ec218452385c2 0x146c2c44431837e)) (q (w 0x1f6e04481568fb3 0x16aa3eec3910db5 0xe442d547bb8f76 0x15962bb85648fbf) (w 0x85e10b821b0461 0x114a2bbc1eb0461 0x16342b147e1840e 0xb4c28e82cc8fc7))) (q (q (w 0x1f242b144d789ae 0x14cc2c2853c8a3b 0x14cc2c285368a7b 0x2821abc31b06ae) (w 0x8f42db4537869a 0x131a2b1c59f0cba 0x1d840f1459f88b2 0xdec1e184208cbb)) (q (w 0x1d8617085f08787 0x1f26014802d079d 0x11c423a81f70899 0xf7c1f1832e8fcb) (w 0x1fa619d83ce8fcf 0xa8a3e1c4570f85 0x7b40f147eb84d2 0x197632e82a28fdb)))) (q (q (q (w 0x1fbe0738153017a 0x17162e785c5002d 0x137e26f8589098d 0xc6c00184cb0a65) (w 0x30c018802f0997 0x5c407d80fd018a 0xc60e28016805f 0x1bfa062c06f02a9)) (q (w 0xc2207dc5ad0716 0x55207ec30d0436 0x10ba0e2c06f032a 0x195420e442f8876) (w 0x104c19484148877 0x9c613882a28827 0x107220ac2510461 0x19560a385338eae))) (q (q (w 0xbe23f8c58d09e1 0xdc423447f385ca 0xfbc26f854488d3 0x841a4803a89bf) (w 0xc221a4c1f90043 0x1fc42a347f58336 0x4541f9874f0a8f 0xd5408783f28fe3)) (q (w 0x11c410f84688fef 0x4340a347f988ee 0x165c0af85be8ff7 0x27400e803a8ffb) (w 0x15dc11a47ff8142 0xdfc012808e8aef 0x13e02787649003 0x1d961f887930839))))) (q (q (q (q (w 0x542401c18d02ad 0x196a0a8c06f031a 0x1072402c65f091e 0xbb4184480787ba) (w 0x202e01981009013 0x131a406c08302b1 0x1d5c0a3480f8f1e 0x1fce29787f28eaf)) (q (w 0x20461e4802b0795 0xf22409c2e10595 0x78a40ac811067a 0x205e14e829f0052) (w 0xa7240cc3710841 0x2b41f8481b856a 0x207e08a82ce903b 0xfaa410c11507e5))) (q (q (w 0x208e1e483cf01ca 0xc6a29ac5350635 0x15642a5431b8a7a 0x15163a485448a7b) (w 0x5222a5c10b07e1 0xc64218474980d2 0x2d605a80ce8863 0x9d2067c1bf085d)) (q (w 0x6ec10541bf837a 0x8360dd820c8417 0x1e020f2c1b903c9 0xc4c19e4275887a) (w 0xa36220828c867b 0xd721afc31506bd 0x10f4226435d862a 0x113617a8562885f)))) (q (q (q (w 0x12222b1c1bb0f8d 0x6d413644898872 0x118e21b846284db 0xe5a230c43708c1) (w 0x6c40ee4397861e 0x6de0db842c83bb 0x1022216c1b50a25 0x13440014409881e)) (q (w 0x134e269800289a3 0xa266c4cd0005 0x138c0574003899e 0x133e27c81c2815f) (w 0x70a271c4fb0385 0x13fc0e144f989fa 0x13a62c684e88387 0x13aa057c58d015d))) (q (q (w 0x14c427344eb8ab2 0x13b629884ec89cf 0x138a27dc5850a05 0x15fc26644e38b0e) (w 0x13f62b78568899b 0x13e2001c56f0005 0x153c2a044f98ade 0x13462a784d089ff)) (q (w 0x141a281c54f0a69 0x149428c45078a4a 0x134e29284d28a27 0x5a0dcc1b9002d) (w 0x6ec00b41c98392 0x6f60de80168377 0x5a0e3c1c7002d 0x182400b45198c7e))))))) (q (q (q (q (q (q (w 0x14c632180168a4b 0x5a29ac64d002d 0x17ac00b45418c96 0x156632880168a9f) (w 0x5a2b4c647002d 0x240ea40178b3a 0x3e00781d48013 0x752009c01303a9)) (q (w 0xc440db41d58c5e 0xc6406741b7886a 0x9d60f88274819f 0x752188c6b70a31) (w 0x184429241d58d72 0x146635e85308633 0x1502292c6c50a69 0x17cc2a745318d86))) (q (q (w 0x150636485588a6b 0x5a2a7c6c10ad1 0xdcc20440178b4e 0x72c21784768813) (w 0x1f942acc7bd043e 0x15be08988128ad3 0x15fe00780090379 0x145a2c2c37108e9)) (q (w 0x13fe136839709fe 0x114a28bc7ed0545 0x14ec0a44587858e 0x42c0aa453b86ee) (w 0xd7a2c6c3f300ca 0x1361bf8379009a 0x11c423b821f0f79 0xdfe2a383f4843f)))) (q (q (q (w 0xfca2cec35306f9 0x100408984c70d62 0xbac18545eb85c2 0x182620087f68be7) (w 0x4f4058828f0199 0x109a058c1530276 0xbea09dc40f0342 0x1c093462f846e)) (q (w 0x9cc073829e8c7f 0x191e13487628c87 0xfc2325c2d30615 0xb04263464d8a8e) (w 0xfc2328c2370583 0x14bc17f46b78f22 0x11f41f842ff8b26 0x1dba23ec4c50ade))) (q (q (w 0x140c2b546b984d2 0x1d40ab456b88c2 0x117c22e875e8d83 0x1004089847c88bb) (w 0x43c20083f088bf 0x1b1601383ce88fb 0xf2a18dc31b072d 0x13542b6475f81c2)) (q (w 0x1d8e1c983f08adb 0x11da3b7c2630615 0x67c185478184c6 0xbe43c5841c8f8f) (w 0x1fb605e829e8f17 0xbda211c3d10845 0x121422e82ad048a 0x91626384c5090e))))) (q (q (q (q (w 0xc2408381370211 0x4de1f184288213 0x51a22ec3e30841 0x13542be464d8c9a) (w 0x20963c484c69027 0xa8c1508283037d 0x209e16d82f88507 0x10ea414c2db05f5)) (q (w 0x1edc262482b85b6 0x20b606b81468f6f 0x2052417c21d0281 0x5141f84815868e) (w 0x117e170845e9063 0x189e03c80730c4d 0x15ee281857b0911 0xdf2409c8130911))) (q (q (w 0x3ac1e5483386b6 0xdb42384835873a 0x20e6194821e906f 0x13241dc39d0795) (w 0x156241ec323066e 0x20dc10f455986da 0x15662ac87e4906f 0x12d40268347043d)) (q (w 0x54a10fc323096e 0x1e54166483f81ce 0x2106134829c8f2b 0x1072421c0d70fe1) (w 0x44c1f84825904a 0xa405d81b8908b 0x2ee1fc882a8053 0x1312415c3870ccd)))) (q (q (q (w 0x18a2423c2f90946 0xe2c2d048498236 0xabc33b484b8cce 0x213616c82fa8cef) (w 0x8c2427c2e1098d 0x20ac33a485183fe 0x212608e88489057 0x1e2a429c80f1051)) (q (w 0x131242ac3dd055e 0x9fe17182f904fe 0xb8e16d87851051 0x1e16207840d065d) (w 0xaac17c48578842 0x3c31442ab85aa 0x2166004866f0026 0x10b242dc24b0461))) (q (q (w 0x158c11a485d815a 0x1e4c1f745638466 0x19bc42c4793883a 0x217e15d830c90b3) (w 0x218617382b90611 0xc222f9c2570be5 0xd3c3ff486385ce 0x7920fec0a103fa)) (q (w 0x9c1e641e583e2 0xdc43f2434f82ae 0x219e089859490cb 0x216615c82bb10b1) (w 0x17a2434c10f0291 0x1f642cf486b82f2 0x1d9a3ecc2e10b2a 0xa41e647678676)))))) (q (q (q (q (q (w 0x92c23a40298792 0x21be05c81bc90db 0xf2c438c3450679 0xe2c2d74873879e) (w 0x6ec0dc823490eb 0x3bc074863890ef 0x1fa41d583cc90f3 0xd6419743ab8676)) (q (w 0x147628e845290f7 0x171243ec0e902a5 0xa7a43fc5d301d2 0x78c0e681ed037e) (w 0x7643e041ed8506 0xcdc43d41d983b6 0xd2c1a383cc83b7 0x133427080548f83))) (q (q (w 0x864111805280ab 0xf2c01388708447 0x9414144cd879e 0x39c35741ed83da) (w 0x13860ac828381da 0x89c16481d71081 0x21ba420c51109ba 0x21be150829d01da)) (q (w 0x1f423e1c7c305f5 0x78c0e681cb03d6 0x1f4614f829d01da 0xcfa3f5c1d70fd5) (w 0x30c095433f868a 0xe1c34b41118222 0x1cb243dc69b10e3 0x166a440c6ef0932)))) (q (q (q (w 0x16a2441c06b00da 0x220e441861300ce 0x1b42442c49b0dad 0x126c396488790ea) (w 0xe1c35148898cea 0x21ee43d86a29117 0x1a6c307816d0b49 0x184c1c38616911b)) (q (w 0x2246203841c911f 0x1492447c88f0c3d 0x1c8e391800f0012 0x224e12682490011) (w 0x1a1c00780090c55 0x225e1c485a2912b 0x19fa44ac0131129 0xe2c3094899870e))) (q (q (w 0x2400783189137 0x227630c80130c32 0x5dc20082ff0b3d 0x4c31642ff85ca) (w 0x227e34e8009001e 0x228604080870c59 0x40a0c6c18d0d81 0x2f41514035806a)) (q (w 0x1f761c487dc9147 0x22961fc83fb0c0d 0x229e34683910b45 0x16fa454c3870dfd) (w 0x1752455c60507ba 0x10ba456c70307ba 0x157c0db48af8f82 0x46c43e44d589aa))))) (q (q (q (q (w 0x22c63f3842890fb 0x5a459c39d10e5 0x22d6043807b0102 0x16da438c8710d45) (w 0x21c0ac48b7870e 0x3c432c48b981de 0x22f60f082a29177 0x3c403780750cb1)) (q (w 0x23060138158917f 0x3bc46048c3879a 0x23161c485b49183 0x1c12463c3890b75) (w 0x229645285f9080e 0x1cf2464c3890d9d 0x21d438748cb8ed2 0x22dc2d448cd8da2))) (q (q (w 0x22de46687dd8fba 0xc961918325082d 0x16c22bac8a50ae9 0x108a452c6d50716) (w 0x204407a442387ee 0x12d421848cf8796 0x56c214443188aa 0x1116222846c88ab)) (q (w 0x234612d82611139 0xfca23cc42f08f1 0x10c16648d386aa 0x81c3aa851b0452) (w 0x114610384508087 0xbbe17781d105e1 0xa210bc07f042d 0x88423a42f1805a)))) (q (q (q (w 0xf4c1eb85d691ab 0x17941ea871287a7 0xf742e943d387a6 0xad418643d58dca) (w 0x39c451883e87af 0xf4c1ea86f28dcb 0xf561c8871287a7 0x187a451c6590d5d)) (q (w 0x20541e4489b9136 0x12e025822e902b 0x6fa46bc3870c3d 0x2e6150829d0172) (w 0x8ca3aec1a50eb9 0x96444e404b8096 0x123c30d489d84be 0x2e4168829c91b3))) (q (q (w 0x7dc0f8823285a3 0xc8c1af837c91b7 0x20b60ae882c86bf 0x1de42cd81830c2d) (w 0x11a621f84688ef3 0xa0a313c07f0c4d 0xadc42c428381e2 0x1de63bc888c90b3)) (q (w 0x15fa430c19b10c1 0x3740c6457f8026 0x63607988bc81bb 0x13823cfc2f50f3d) (w 0xc3c18d44e18efe 0x15ee21c857a8637 0x762446c0230999 0x1404a41b18362)))))))) (q (q (q (q (q (q (q (w 0x7542bf40938126 0x7660c08854812b 0x1d7217fc24705fd 0x1a1c44a457f831e) (w 0x1b1601186c48ebb 0x18fa42ac6650291 0xb40f2463f800a 0x22562ab841c83cb)) (q (w 0x22f637083890b79 0x8bc02582190419 0x1ef619187bc8433 0x16ca46ec3550bd5) (w 0xa1414f48df8712 0x6fc00381e291c3 0x11ca168c28505a2 0xf32471c43d087e))) (q (q (w 0x8c15048e5867a 0x1ef63de842e91cf 0x17c2474c11b107d 0x226c2cd48eb82ea) (w 0x23b61c585ba9137 0x23be2d983910e15 0x1fb607387ed107d 0x2022478c0df02a5)) (q (w 0xf401748098312 0x23ce0c48862805f 0x21be43781e10371 0x14623bdc07b0ef5) (w 0x924449800f0026 0x4c2a04893849a 0x1c9c47ac009001e 0x92447cc2b111ef)))) (q (q (q (w 0xa0c3d248fb83e6 0x33a357c00b0d5e 0xd541fa48fd896a 0x2406234847491ff) (w 0x1f9a481c0e5053d 0x10043814905881e 0x95411849078c0a 0x239e01288e69213)) (q (w 0x11da2bfc57f0c2d 0x3ac14f47bd8f7a 0x24360c584289217 0x243e1dd80ef10fd) (w 0x176c00780130b89 0x153a488c5db0012 0x1c74009800f0012 0x3c00481309227))) (q (q (w 0x1bea48ac6d50026 0x4342fc4917892a 0x246e0a487731233 0x1254344422b8456) (w 0x81c28e8776923b 0x10f421f84708a3b 0x1b441aa86f6923f 0x248e08a89189243)) (q (w 0x1462492c3550fe1 0xac43ba49278936 0x1234391477591ea 0x1dd433882b10026) (w 0x4c004863c8e47 0x5d42cb4775801e 0x7cc39148f582f2 0x2c178443f887e))))) (q (q (q (q (w 0x4542f442f1800a 0x10fc23b47238226 0x10fe256847108ce 0x16ba233c4c908e5) (w 0x1dca494c16502d2 0x5a3b6c2290eda 0x1c243ba492b801e 0x4c00485188eeb)) (q (w 0xc1a496c719001e 0x1c42233c43f08ce 0x11c2388c713091a 0x13260cb83090992) (w 0x34c1358395015d 0x80410281b10186 0x21a43b6822b09e2 0x187439185ff00ce))) (q (q (w 0x6a40cb81a30bbe 0x9dc174830902b6 0x1afc39b872b0b6a 0x114a057c9130e36) (w 0x11c41be845706a6 0x15943bb80651106 0x1c8c167851f0a1a 0x12b425780af040e)) (q (w 0x201412c8263046e 0x10fc233825f04a6 0x247434740af8962 0x65c0d180af0187) (w 0x205c13482d10612 0x119c12f8253095a 0x1322057c4b3087e 0x246416641b1887e)))) (q (q (q (w 0x246a102c2d305da 0x814184815b0346 0x142c28787970cca 0x6c430a80670eee) (w 0x1bf434185ad040e 0x12c42598805015e 0x98c11b843f095e 0x1db2057c46704a6)) (q (w 0x2bc38841b180ce 0x1b32057c4ad0ce2 0x3c41be86dd092e 0x75c1a983550542) (w 0x1ddc11383f300ca 0x147c290850d0a7a 0x22542874205840e 0x75c0ad83d3044e))) (q (q (w 0xa7418480df01e2 0xb3413482d3053e 0x81c20c8205059e 0x1814246860283af) (w 0x75e0eb83fb040b 0x19c40eb81130409 0x1cdc246873883af 0x8dc25684af03ae)) (q (w 0x119c12980af100a 0x12b4061843f1012 0x245c38041d78966 0x12b425881d7040b) (w 0x81c0b681b083af 0x1cdc2dc86210457 0x16ec115862284d7 0x8dc135848d0e72)))))) (q (q (q (q (q (w 0x75c10280c304c6 0x119c12980af100a 0x12bc25984b1095a 0x30e086882c815f) (w 0xa320ebc1930615 0x8fc17d42058766 0x1224289857c84d7 0x1e0a168c27d04da)) (q (w 0x116422842e9901e 0xe563ca83f285db 0x10fe08a80670291 0x140a0d8c2070361) (w 0x772233c4050806 0x11c611382290036 0x1014201838706ad 0x162c2cf838f07f2))) (q (q (w 0x11c21abc2fb0a52 0x51a1c7c4cf09f6 0x1ec0aa440381a2 0x122608e80c4880b) (w 0x1edc2c884a91129 0x12843c544af898a 0x131a251c4af0946 0x8dc3c144af8f86)) (q (w 0xbe42a288208963 0x131c22783f28993 0x10560ff8414889f 0x524166806510a1) (w 0x13ee27b84dd099f 0x28c00c83430995 0x13141b3803f0752 0x4ac0a48147083a)))) (q (q (q (w 0x19942ab8589025a 0xb2c290851b09d6 0xfe170810d080e 0x1f12051c21d0271) (w 0xa3c0828101003e 0xfec422428f8512 0xea608682ca86cf 0x1d22265c18f10bd)) (q (w 0xdc4197450389ee 0x1312287c4750de2 0xec4287451387f2 0x147e0c286688a1f) (w 0x1bb22bec44f0599 0xd5441045b9896a 0x10c1ab84528c07 0x149c2b0820708b2))) (q (q (w 0x10e16d823f05f6 0x15ac1abc2070591 0xe9c2bd81c104fa 0x162c26384c506ca) (w 0x149c29483430a36 0xfe416d82fb0176 0x14a42c582c08383 0xb0635c82ca84fb)) (q (w 0x836025820d045d 0x11b2117c56d08c5 0x127c2364343894e 0xe9e036877286cb) (w 0x11b2231c3550fc1 0x1f2c166456b8886 0xa6a2b6c2070eee 0xa1614281cd051e))))) (q (q (q (q (w 0xa3e1fc8533087d 0xda4020821300a9 0xb3426380d301aa 0x13742c587fb025a) (w 0x156c2a984f709da 0x1d02020c10d05c2 0x1c0a02ac491092e 0x1492069c74307f2)) (q (w 0xe4439f40d5892e 0xa6e24a87308427 0x1d9420e83c10ead 0xef41df864c8783) (w 0x2142bb43bf8782 0x125e1c387348783 0x2322292c10f0ca9 0x1b822bbc41d07f2))) (q (q (w 0x171a2bdc73f070e 0x52a310c7cd0cee 0xfec292464d80da 0x8f4035850887f7) (w 0x16ec15485a08a13 0xa760dc829c8a4b 0x1bfa29dc3550a75 0x16b232ac73f07f2)) (q (w 0x1812332c5bd07f2 0x123c38546698926 0xefa347c7130cef 0x126437d43bf822a) (w 0x1b3c08985f48d7f 0x1c0624d86888dbb 0x188a334c6690bd9 0x123c34f471191b2)))) (q (q (q (w 0x18cc02a86ea8e6f 0x18ce1c4801680ab 0x1bae00480131255 0x1d5e00280070251) (w 0x4021dfc3f9077d 0x7c405c4101818e 0xa760de829c8173 0x1d0a0f7c1ef0541)) (q (w 0x12441dfc703077e 0x1f5c39c478b8c6e 0x19ac24d86fa8f2b 0x19ae002833c8937) (w 0x1b5a14dc29b0e81 0xfe425146d7891e 0x1234247872e8f87 0xacc1378902891b))) (q (q (w 0x1f1624986608e5f 0x1f2e0bd81830b31 0xc623f0c3870d19 0x116436d40db81b6) (w 0xaa436f48098db2 0x4740a842a98cce 0x24009853082a3 0xfe437e480f801e)) (q (w 0x12b402a48518e76 0x23261c3813090bf 0x41a48bc11909a1 0x45c48b41ef83de) (w 0x246639b86a4922f 0x207a48ec1630be1 0x884239481f840e 0x187421f85b488e7))))))) (q (q (q (q (q (q (w 0x58c48d492b8d16 0x1b3c30a85f900da 0x124c47b492f8d06 0xae615c82bb10b2) (w 0x21660b1816d0b31 0x1d0c30288670e05 0x1652498c6910e72 0x1d0c3028623021a)) (q (w 0x21a449749338d22 0x1a4c3b98624926b 0x3c3198914926f 0x1d0a319c0130012) (w 0x166a49cc6790926 0x1832435c85910d6 0x1fea49dc67f00da 0x24d42f7493d82c6))) (q (q (w 0x16f249fc91b126b 0x1c0433049418716 0x24ae49586fc9287 0xb42147c16d051d) (w 0x117c26280a5074a 0x162c095856f08fa 0x13c427487970f56 0xb84033815f10d2)) (q (w 0x17840c086a2814b 0x5bc0b485ca82bf 0x5bc0c085c085a3 0x17241d385c0874b) (w 0x23e222fc5d10baa 0xc2c184825704ba 0x3c004863888fb 0xfec30240138026)))) (q (q (q (w 0x58c2df43fb8e06 0x1c84407416382d2 0x17441ee86de901f 0x23e63a6838710d3) (w 0x1f7236bc6d70dbd 0x1be40094945833e 0x251e1ee86908027 0x22b4434845f074e)) (q (w 0x16ec1ee859688bf 0x252620e88690712 0x23d42df817f0b31 0x1e2e1dd878a91eb) (w 0x252e2f383dd0e85 0x24d6306893b1269 0x181249dc9470b91 0xfe445e4407880e))) (q (q (w 0x1afc3714947883a 0x1b8431880408d7f 0x156c27b83a70bea 0x19941c886548c63) (w 0x25241fc894a8cab 0x95c131880e929b 0x101e2038742929f 0xc324a3c94d128d)) (q (w 0x23e420e494d833e 0x5fc2e048f98832 0x5a42cb495182da 0x1e324a8c9510b36) (w 0x219c376478d856a 0x18dc49884910bee 0x131a31bc6bf0f36 0x234a35fc6e11012))))) (q (q (q (q (w 0x3323cdc1490a8e 0x4e609c813d076e 0x14ce1fc85330e9d 0x254e1dd84b700a9) (w 0x255612b82590fb9 0x3f23e3c2eb0f8d 0x254c3c540fd833e 0x14cc367478b82d2)) (q (w 0x12f43c545338cfe 0x1e2c42f81248f17 0x12e402a41258776 0x9c2092c3bb024a) (w 0xbac2fb478b8046 0x1a0412c803f060e 0x1bd431a86ad0dce 0xb4439495389b6))) (q (q (w 0x6b2016c2a1079e 0xbcc184830704ba 0x16e20d6c1cb039a 0xe9c27887ab11a6) (w 0x1a04366811507f2 0x24ba2dcc6e30dea 0x156c27b89350e9e 0x1d741fc87f08d9b)) (q (w 0x23e24abc01309ea 0x1b3620c85750d9a 0x1e4449f8831125d 0x23e42ad855109ee) (w 0x1b3620c85750d9a 0x2454489835512ad 0x123c38c48318026 0x255e04a88f7127f)))) (q (q (q (w 0x199438288ad0aed 0x24c22bbc949128e 0x13bc3cb8551100e 0x199620c857509e2) (w 0x24d449781150ec9 0x10642ba866508be 0x1d9222fc16901ee 0x23dc1fc811507ba)) (q (w 0x5a400984f50eba 0x22b649b8704900f 0x28e17583030145 0x1d6644187590aed) (w 0x14ce37088690a65 0x11ce12c8473060d 0x1b40a587c70cc9 0x1d64299883104ae))) (q (q (w 0xb2299c16901ee 0x9bc23f853301a2 0x12dc2dc8225102e 0x1f1e25a8169024a) (w 0x28c37889450615 0x201c06683eb05d6 0x1f241c9839908be 0x197400382f10eae)) (q (w 0x3dc20c82250546 0x3440b481250b72 0x12d43e382b10a66 0xc3c31840a3896e) (w 0x199447c8935125e 0x27c0cf85750d9a 0x15a43ee809704ae 0xfac1968329012a)))))) (q (q (q (q (q (w 0x21cc26680210672 0x28c23f83cf0796 0x1f1c158853301a2 0x16e407b8419096a) (w 0x860b48125096e 0x25e12e894d0359 0x34414f847f0059 0x8415a80970eb2)) (q (w 0x5a407b84190b72 0xc6a010c4b7024a 0x107405683d907b6 0x1eac2a8881f07e2) (w 0x13c427783630f2e 0xfe40b4874f0fe2 0x3f43ef409f822a 0xfc4a985f70dde))) (q (q (w 0xa7c134826f012a 0x12d4376809f01a2 0x1ab437386e90d02 0x5a437186f50c6a) (w 0x195420e40a388f6 0x168c40f85b486c7 0x13740a580670b5a 0xf661b1855b09ee)) (q (w 0xf6e1ee87690e99 0x5a407b841907b2 0xf76219809e87b3 0x4c48984f50eba) (w 0x24f44554433812a 0x123c1fd445f9276 0x19940a386ab08be 0x117e21980fd07f7)))) (q (q (q (w 0x11ca266c225102d 0x10cc1ec821f085e 0x11ec266826904de 0x12dc0108125096a) (w 0x9bc22f443381a2 0x3dc25a8433099a 0x49425b847b02d2 0x123c39e443381a2)) (q (w 0xf6a22fc3910eb6 0xf6e1b180f70832 0x1fa202cc0590135 0xa7c15081e308fe) (w 0x49411280a30866 0x1bb204dc021096e 0x1bd43738681013e 0x89404740a38dc6))) (q (q (w 0x1d74188809e811f 0x3c27a80131226 0x5a407b83fa8867 0xbac02d813e87f7) (w 0xed421981c7009e 0x1204220828d0772 0x28c0478313078e 0x17ca02dc47b01a2)) (q (w 0xf74219408f833e 0x13d400989130eba 0x33c1fd805b011e 0xa5c05180f301d6) (w 0x12dc23d812501a2 0x8425a809b0562 0x10404785f680b7 0xfe4147841d0b56))))) (q (q (q (q (w 0x1ab434084db07a6 0x106437186f50c6a 0x2002020c16901ee 0x4fe151865d0676) (w 0x11fc1e5883907d5 0x87c4578781027e 0x12d407b8419044a 0xac4020805b0042)) (q (w 0x71e09284b70136 0x8a437f82410b59 0x13741678145022a 0x1a420a2c2070a22) (w 0x514120c689091e 0xf6c2ad84f71256 0x5a409f826907b2 0x4fe1128021096e))) (q (q (w 0x1e4178835f07d5 0xa8c32e80050756 0x1aac3ec85fc828b 0x1cb434487330e56) (w 0x156c26e8931091e 0x2540478575083a 0xf2c1e883eb065a 0x12d420c883d08fe)) (q (w 0xd241a683cc852f 0x1cc02c43498076 0x51202cc6590692 0x1040e3813f052e) (w 0x106411284b500b6 0x12dc092816901ee 0x10604d82b10042 0x18ac365809f0c71)))) (q (q (q (w 0x1a0a02dc3110a9e 0x21441ab869307f2 0x1074263894a8137 0x154423a84570136) (w 0x13c427787970b16 0x156402980650296 0x4bc0f8881b04d2 0xc1c23b82d30266)) (q (w 0x73c12f821f061a 0x82c20c82b5035a 0x26e11281cb096a 0x19c2d681150b45) (w 0x156c27b814b028e 0x3ac02d809b07b6 0x5a406880a301e6 0x12d425b847b024a))) (q (q (w 0x10415a80970042 0xa3a010c41901ee 0x1bd434085ab07a6 0x4fa02dc4190dc6) (w 0x7c40f5805b08ee 0x12d404b80210542 0x12dc09280f70832 0x8625c8041056a)) (q (w 0x16ea020c9330e71 0x16e22f875b091e 0x181204dc8af08ed 0x193c3928743007e) (w 0x232a04fc6910d8e 0x123414d40a3891a 0xb32010c021024b 0x1a443ca8605021a))))))))) (q (q (q (q (q (q (q (q (w 0x4ce2568124825f 0xd141f540218042 0x148209fc3cb079e 0x843884145912a) (w 0x16c443086ea8043 0xc120a5c16d10b2 0x218c48841ad85e6 0x13c426b8306838f)) (q (w 0x5b40d8843f046e 0x292147c115040e 0x16ec3028703021a 0x1652052c7430d22) (w 0x2d214bc4f10f2e 0x240c1e58105075e 0x12542f140b581ca 0x179424785dc8537))) (q (q (w 0xc4625a8124860b 0x16fc01f86b91279 0x17342e185d902c6 0x3f404b81c682c7) (w 0x9740d64097833e 0x17520d6c1cd0396 0x17242cb828f096e 0x25c01083110bbe)) (q (w 0xa5a04bc0210832 0x58e2df8163021a 0x17740b180970535 0x842e485e70bbe) (w 0xbac4ab40978622 0x205c13781638fea 0x12643dd41c7844a 0x7ac3ad82a101ca)))) (q (q (q (w 0x66c18681eb84be 0x58c40b41c7838e 0x894430830d04ba 0x9bc4ab41638336) (w 0x71a147c225102e 0x17f20b1c09702c6 0x190435d8717007e 0x27a01fc6890e66)) (q (w 0x205c134803f091e 0xfe0b1886b044a 0x72c17981eb060d 0x58c04b803f039a) (w 0xc3410d828e807f 0x6940d681a50612 0x49404b8163007e 0xadc182403f8e22))) (q (q (w 0x862568021007e 0xfe3fd874f0bf1 0x49425c80210249 0x25e24582288043) (w 0x15d431b83d30289 0xcb409f41458832 0xa7c137847f012a 0x255c40b409581e2)) (q (w 0xc2418682eb04be 0x58e112818911e6 0x14473812709c1 0xb4150839b03c6) (w 0x1dc432183bb01e2 0x5142398094805b 0xb410f84b7085e 0x58c47a8419044a))))) (q (q (q (q (w 0x1f4a016c021096a 0x1f44137802d0396 0x494010822502c6 0x2562cf86fe805b) (w 0x1cca0a2c2130b79 0xb402d4163891e 0x474473829c805b 0x1e9402dc15302ae)) (q (w 0xa720d6c8e901e2 0x16e321805b01da 0xc34479825d03a9 0x64c07e848900b6) (w 0xbcc13787d080b7 0x894184830d04ae 0x84016805b0326 0x71e07686c081fb))) (q (q (w 0xb40c981ad0ee1 0x3c402a41cb8042 0xc3412b82f311c2 0x3f40e581930612) (w 0x55a016c021005a 0xe202ac8bf01e2 0xc841f4810703de 0x239c14e8659063a)) (q (w 0x54c0ab80490c86 0x41201cc18f01be 0xa1c18e832107d2 0x239c14e81ad037e) (w 0x54c0ab8049053e 0x3f60c788e901be 0xc2418682850d69 0x37c0c7803901fa)))) (q (q (q (w 0x16c25b81268073 0x354451405b8c86 0x54c0ab80490fda 0x12401c80dd00b6) (w 0x63c06f815302ae 0xb60108419005a 0xe62a084910505 0x150401c84911145)) (q (w 0xe6010818911d2 0xbac00788e30fb9 0x20c02381390602 0xadc158811d02aa) (w 0x11e0c488e9056a 0x2417589550615 0x1f6c15a82b10f5e 0x624023803901da))) (q (q (w 0xc2a02dc02d0042 0x104400482eb105e 0xfac0668323064e 0x16c1e686c50732) (w 0xad415b82b10832 0x9c0a9811f11d2 0xe40c480ed02ae 0xe6010802d008e)) (q (w 0x11e37d848f0e05 0x16e01080f10ee1 0xa8c13986590ee1 0xb415a822503c6) (w 0x9cc32e40cd80b6 0x22bc181847681ab 0xb43b8805b056a 0x41623f887281fb)))))) (q (q (q (q (q (w 0xb2c24782e10bf9 0xd8c2ad84dd1262 0x123c39c411f828a 0x252c455874d0fb2) (w 0x1dfc085811f0e8e 0x15d425a81050106 0x9a44538771096e 0x33407e81e30546)) (q (w 0x8420c822500b6 0xadc01c88f5056a 0x11fc151405b805a 0x23040ac83cf004a) (w 0x3b43b884b7024e 0x8402d8005000e 0x78c372405b8072 0x1240934083800e))) (q (q (w 0x3b61cd86c4819b 0x55c02481270cb2 0x20c3b880f102a6 0x84112803900b6) (w 0x1dc201cc02d056a 0xe40c9808300aa 0xb415a8021044a 0x16e17587ac8073)) (q (w 0x49207ec11d02a5 0x7b40ab40398072 0x1b7a082c0f10106 0x243a08fc5bb00d6) (w 0x9744a7413981c2 0x6b600886ae828b 0x12220dfc7191125 0x10dc11741cb830e)))) (q (q (q (w 0x6b600a81ac83ab 0x143a0f1c2db05d1 0x12e409241eb91c6 0x1cb201cc03903df) (w 0x87e39e8213891e 0xf5a114c85f0071 0x64c051422f84ba 0x28e01c84ad0042)) (q (w 0x95e2dd848f0b65 0x22bc0e682b50171 0x28c25684b3015e 0xe4114802101e2) (w 0x7b415a87ec8147 0x12cc0788157020a 0x1fb44738658815f 0x3c40a981570092))) (q (q (w 0x28c25680ae8173 0x89401080390452 0xe622c870c8043 0x181a051c10b0d6d) (w 0x5942cc40af8226 0x7b63fe85c0820b 0x8a6312815d0c0d 0xa0e30f815d0c01)) (q (w 0x23da142c15d0ff5 0x574082428785ce 0x1164222410583da 0xb7421a84d4851f) (w 0xa5e22c82ed0476 0xa6e21485370ffd 0xba62fe81130df5 0x24b2147c28f037d))))) (q (q (q (q (w 0x1ef423a4301891e 0x1d0c2038824864f 0x63c2bf432d8e26 0xfe420e418f8352) (w 0xd26128864a868b 0x924173828f1225 0xc341848237049a 0x9341248286851f)) (q (w 0xc9a124c30d0612 0x94c3d487d511aa 0xc9c0f8820c849b 0x93417581f188ee) (w 0x12e440282530f52 0xa0c2f0420d896a 0x8a611485e6849b 0xa0e18983211045))) (q (q (w 0xa1e2dd81a307a9 0xd36142810d0581 0x17f423381a30e15 0xb7c17083090386) (w 0x112426184c105a6 0x1aec320849f0896 0x70e16e848f0e2e 0x10041abc4b70df5)) (q (w 0x68c477435f909e 0x81c4204363833e 0x6fc1d7c8050757 0xd8c18482d305ce) (w 0x11b42bc835f0bfa 0x116424786890386 0x34401741c3846e 0x242c2ee838d0a32)))) (q (q (q (w 0x1cbc2d9818d053e 0x20140df825104de 0x1aec32082e10756 0xbe27382370e2e) (w 0xc2414782d3075d 0x129c01785fd06c6 0x163c26c846d094a 0x1a2411b81c30b26)) (q (w 0xbe247872b08b2 0x12dc38583f90df5 0xd7c2cf85fd0346 0xb0414241c388b2) (w 0x65c2ee861b0d56 0xa162fe86890352 0x22443ad81a50e8d 0x56c2fe82850e16))) (q (q (w 0x13dc26e855706c6 0xb4c0e185930b22 0x1cac017830d060e 0x1dc424787330d12) (w 0xbe109812503de 0x164c26e886706ad 0x207416741a586be 0x12fc25b86fb122e)) (q (w 0x12aa0e1c6bb0c82 0x13440e184c10846 0x114c0db80450aba 0x1e442b0858108a2) (w 0x8ec22585710ae6 0x1ddc113801b071e 0x190423d851109ba 0xb7410387170d76))))))) (q (q (q (q (q (q (w 0xa5a00dc2df08b2 0xb7c00d85670af2 0x114a00dc64108f6 0x13742b082cd07da) (w 0x11b437d85790ae2 0x167c261849f096e 0x81c22c848f0036 0x11c4283855e8037)) (q (w 0x1364228823b036e 0x16242c785110ac2 0x81c385801b0b26 0x6fc22c88050042) (w 0x123c39986890e56 0x7bc14982370606 0xac4152812508f6 0x1e24448401b805e))) (q (q (w 0xd8c2fe404586be 0x123c3858747008a 0x13ec32d41b782b6 0xb841af81a50b26) (w 0x65c2fe861b0d56 0x1a240ad81b70346 0x1120d2c459091e 0x1774385874702ea)) (q (w 0xa341d98428808b 0x211413483930902 0x1bec20081b78ade 0x13743c88045096e) (w 0x17f41af85930b12 0x694185892d05d6 0x1ccc344872b08b2 0x7bc067801b091e)))) (q (q (q (w 0xad415b82b1024a 0x241a00dc213005e 0xbe302884f096e 0x1160d1819f0ed5) (w 0xad447b808f050d 0x7fc16641a58562 0x1fc38187230462 0x16ec25b82510326)) (q (w 0x101c32f88f90722 0x1814170873d005a 0xb60ad86910e86 0x1c4c0cb834d0c45) (w 0x181417085e5005a 0x1c4a016c6910e86 0x6a40c78269013e 0x1dc40ad802d1206))) (q (q (w 0x5c4088402d8e7a 0x10b448387030bca 0x12dc39782030b76 0xb2c128844704ee) (w 0x4bc23682f3059a 0x188c11b821b021a 0xb405c8309061a 0xb84392847b0526)) (q (w 0x137427684f70c0a 0x155c2c784d90b26 0x1ce422c802f0b22 0x1dc43a186910e7a) (w 0x8cc14c8058805b 0x16ec41a807f0ece 0xe441e8865f11f2 0x1c4c1968021080e))))) (q (q (q (q (w 0x1d0c30282e10e7a 0xac415a88f7056e 0x4ba02cc30302b6 0x65c311810d099e) (w 0x11640ad830300b2 0x1814170873d0e72 0x11f202cc6910e86 0x197c47c85bb042e)) (q (w 0x8420381750722 0x1fe2f286050e7a 0x11b4402844305d9 0x27e22c823711f6) (w 0x12dc48381b70e05 0x23dc02c807f0e26 0xb415882b7056a 0x13dc26e87910aae))) (q (q (w 0xbc2c985890b22 0x116434887710c0a 0xb63a1873d0e72 0x159c2bc856b05d9) (w 0xb4c11b88050756 0x114184830d0492 0x1d0c39e84590d22 0x1160d2873c805f)) (q (w 0x19c31180f10f0d 0x15c404f405980ca 0x1ddc28587550fc6 0x2014010871300b2) (w 0x114185823711f6 0x23dc175808f0b76 0xb401782b1056a 0x1cf439886910e72)))) (q (q (q (w 0x33c092801b0e86 0x6e18881ef0ee2 0xea2016c1a30ced 0xf9405a402f85c2) (w 0xac44314045856e 0x2014010867680ff 0x16543cc843e813f 0x17f435585b30df6)) (q (w 0x123c399872b0d12 0x65c0ad88d9016b 0x12d404f84b70356 0xb409284b9100a) (w 0x2152016c8050042 0x16ec086852100b2 0x6ac30280410c46 0x1a4438981a3032e))) (q (q (w 0x1dc425a815b005a 0x49425c88050042 0x20c25b80cc805b 0x106078815302ae) (w 0x16646c81050169 0xc3423c822106a1 0x164041c76f04c6 0x201404f8137008a)) (q (w 0xb43c68041096e 0x49400d84b9096a 0x20c05240458ee2 0x1c4c3118907026e) (w 0x10425b80450e86 0x201401087710526 0xb43c681250972 0xc0447b40218036)))))) (q (q (q (q (q (w 0x1e34010805b00fe 0x772010c01b005a 0x138c21685050002 0x10dc2284001836a) (w 0x9ec0f38001086a 0x207c166822d0422 0x1452000c2070eee 0xa04136846109fa)) (q (w 0x131c262820106d2 0xb34096812b0222 0x177c170802f0802 0x2016c73b0bfe) (w 0x13cc3cb87e30a1a 0x26a000c11509e2 0xad443682190532 0x12d425c820d03e2))) (q (q (w 0x94c1128771024a 0x18f200dc01b0042 0x6a010c5311192 0x5c42cd401b8266) (w 0xbe08281ed0bd2 0x234a020c1ff0591 0xc5c14140458226 0x77c0254059863a)) (q (w 0x26e139890a8107 0x183a04fc05f0141 0x1692052c2d1074a 0x60c45a40b582fe) (w 0x6042e240cd9142 0x19ec0c085c8820b 0x4b61fc8356821b 0x1a7c2ee82db03b2)))) (q (q (q (w 0x6c120848f0e66 0x55a097c1ef024a 0x4de0ad80df019a 0x200a0c7c0e51145) (w 0x12ec37d419380f6 0x1ccc02180bb0e56 0x90424786bb0e2e 0x69600d8737047e)) (q (w 0x186c3f781cb0a31 0x5bc24785fd0b66 0x6940ad817b0306 0x696402801b0e6e) (w 0x6920dbc0731065 0x4b425141a583de 0x4b612082db091e 0x16cc30d80df0325))) (q (q (w 0x6fe0c1816f091e 0x1cdc0df812d02c5 0x4bc0f78125034a 0x72c298412d8036) (w 0x4b60968212834b 0xb6c37d83f90f6d 0x90424784a90942 0xe6c39b841b02c6)) (q (w 0xf443b880e50796 0x4bc0f78125025a 0x37c06d412d8036 0x2d605a85ca81b7) (w 0x4be0ad88f1018a 0x4b609684ad0919 0x171418c80db02a5 0x37c0ba85ca81b7))))) (q (q (q (q (w 0x56c08e81570be2 0x247430741758092 0x47406f85be837f 0x7763bf87708387) (w 0x3dc09f41e78102 0x13941cb80d9073e 0x2ac26980030a86 0x13dc3a787730032)) (q (w 0x10743b2855b0726 0x171209fc1150832 0x3dc161418f831e 0x63c14e80310392) (w 0x17a202cc3bb00b2 0x63e0df817b02de 0x6fe34b816f0c25 0x123c34f816f0c35))) (q (q (w 0x36e0c080da83db 0x41631681370209 0x1b7c1c881b70b75 0x1d0c0218739070e) (w 0x1a4409987250d8e 0x1cf432f801b0d4a 0x35209bc12d03de 0x3563b8812501d6)) (q (w 0x4de09681370a82 0x6de36f807b118d 0x3442ad84f70ea1 0x1b1c327813f083a) (w 0x4fe31187030d22 0xf2c1e6839903b5 0x3442ce87f083b7 0x1c9c09f83d103b6)))) (q (q (q (w 0x1a44311803d0d92 0x12b43a1413f8e06 0x7c609f83f903b7 0x1a9414980850efe) (w 0x1dc40f781370036 0x1cc424a8499024a 0x1dfa100c12d0e06 0x80432b42038102)) (q (w 0x49425b812d0e7a 0x236073808c8403 0x77c14580ff0585 0x26c41a82a30182) (w 0x26e0758273073a 0x8042a08771024a 0x306096801b026e 0x30439e804f0cad))) (q (q (w 0x12dc09240eb825a 0x1204256820481ff 0x242c09288fd026f 0x2dc05e87710796) (w 0x3040758541017e 0x72c2a040bd825a 0x18142dd862311d2 0x56c0bd818302de)) (q (w 0x6c09686a5017a 0x2fe0c288f0817b 0x1cca038c0711211 0xb6c25140c1895a) (w 0x304096c3f901d7 0x6c120848f0d3e 0x20a060c12503de 0xdb43f24083849e)))))))) (q (q (q (q (q (q (q (w 0x1341bc83230656 0x80604d8058809b 0x30607f80c10ef9 0x165a09bc1371215) (w 0x314102c1830302 0x3160ad812f01be 0x54c06280db0c59 0x3160ad8143107e)) (q (w 0x1de4468816f113d 0x6040e140db8832 0x1240ba815702f6 0x3140f6404982b6) (w 0x1dc2097c0c10036 0x6c02487ef00b2 0x10c202cc15b0832 0x7b4060417588ca))) (q (q (w 0x30409780590036 0x17c40bc85a480b3 0x55c03d81798f96 0x12408280b70236) (w 0x6c09781ed02b6 0x76a024c0590182 0x11ec25c86910382 0x11ac2dd823d024a)) (q (w 0x31439286c7017a 0x124352865f0e06 0x1bc0ee40598036 0x79c024854100b2) (w 0x190a02cc0490a82 0x39c09282730a2e 0x2340db40b780b2 0x1640738159016e)))) (q (q (q (w 0x5d202cc0ff0092 0x1ce40ff874306b6 0x8f40d880970382 0x1c94363846b00ce) (w 0x19e311811502de 0x19c2dd807303e1 0x1c0c23d862302de 0x9ec42e40678d22)) (q (w 0x207c1fa82110472 0x1e541aa8777059a 0x1a4408a87250e72 0x143425a865f00da) (w 0x13c427987970f56 0x1a4403386df074e 0x1c0c3b884990972 0x5bc39880bd0526))) (q (q (w 0x6c35280590c46 0x11ec024865f0a82 0x19e09284b7024a 0x188c0b78085027d) (w 0x1c42dd407388f6 0xe5427b81ff0e92 0x45446983550a9a 0x1c425a873880e3)) (q (w 0xefc3b880730dbe 0x5bc149870307f2 0x12b43a182db0c46 0x12400d86a50d22) (w 0x49425c84b7017a 0x164024854100ce 0xb2a038c0d500cf 0x14b429082f90c8e))))) (q (q (q (q (w 0x1a441df86f280e7 0x49425c8201095a 0x164311816f0832 0x3400d80490d4a) (w 0xb8a024c07100ce 0x62c0ab4059840e 0x784045856280cf 0xc5c18983c880e3)) (q (w 0xa8c06f82c2811b 0xc40dc81bd053a 0x10f441b40318392 0x1b2419740978ab2) (w 0x19d205bc3e30e4e 0x5dc2cb40bd9096 0x31607786c08183 0x166206ac0e10325))) (q (q (w 0x20ea06fc17302fa 0x3042df40e781d2 0x16dc0be85e08183 0x4be172859e820b) (w 0x1a4a09fc17d002d 0x17bc345868d025e 0x5d6077834e825f 0x64e39086c3065d)) (q (w 0xf341ce866b024d 0x62c0a683250796 0x53625c84ad0852 0xd5410382db0729) (w 0x16d42d685bd0b46 0x8c4402823d0b52 0x37c06041b1846e 0x37e24986728183)))) (q (q (q (w 0x20140dbc23f1111 0x17ba0dec2370462 0x15b20e0c5c902e6 0x15b20e1c739023e) (w 0x199c33985a100d6 0x24e20e1c1c30926 0x18120e4c66905c2 0x1ce43a1873d0fb2)) (q (w 0x17b43ec867483bb 0x1c120f3c6790ce6 0x7b639d86e111a6 0x44c40281b100b1) (w 0x21dc316854f0d96 0x21e431581bb0a6a 0x56c0a780e901de 0x9c493862880b3))) (q (q (w 0xf2c1e68159073a 0x12e425a84ad00b2 0x20d4461865880b3 0x65c02c415981e2) (w 0xfdc2148159032a 0x10ba02cc90d029a 0x247c3fc832511b6 0x82a0acc4ad096a)) (q (w 0x6c423a80510446 0x56440281c3046e 0x12d425683f70f62 0x6ee25c89430972) (w 0x102057c0af0e09 0x106148805304d2 0x105c065837306d6 0x18c02040cb801a)))))) (q (q (q (q (q (w 0x32c19483b706ba 0x3e46d824b001e 0x14a020c36b06b9 0x3c132821d042a) (w 0x131c22b847503ee 0x149c294851b0b16 0x2bc3db82f90906 0x1fe402083f70f62)) (q (w 0x18840dd8943123e 0x12b4177815b096a 0x8c2007c2bf0972 0x70c0318805043a) (w 0x7fc02981b106e6 0x1ec402083f7059a 0x126c08986688083 0xbe4293851b0082))) (q (q (w 0xbfc34640418f62 0x1a2c2d186930bde 0x188400780410d06 0x12b4078814f0cc6) (w 0x56c0e284b9096a 0x1447281970322 0xb32007c4ad064a 0x25437e40418f9e)) (q (w 0x534007805880a7 0xfc4029400f8852 0x162c3d581ed00b3 0x3e486800e80c7) (w 0xeb420b88190fc9 0x12b419283c9012b 0xac19e40cb923e 0x32e25680cb064a)))) (q (q (q (w 0x12b419280950795 0xcf204ac0cb123e 0x12d42b1802905e2 0xa625c84ad064a) (w 0x248c0f3849303b9 0xfdc01488050c16 0x25400784b5095a 0x14fc0f484f88053)) (q (w 0x20a413f820f0872 0xbe426283a3072e 0x2b40da81ed0197 0x18c29382cb059a) (w 0x13bc3cb87ab0b16 0x182c491891b09e2 0x12e44a1847b0f62 0xf320a6c4ad096a))) (q (q (w 0x244011c0270046 0x1940a686630356 0xfdc1dd89430052 0x2540ad800f0972) (w 0x1bf41d386d8804f 0xb8c293820709de 0x116446e402985f6 0x1a8434b86a70123)) (q (w 0x25635185f10d32 0x17d42fc88d30bfd 0x1e5c3d582cd05c2 0x53e491803f09e2) (w 0x18742f480910c3d 0x32a0c8c6150c26 0x18c16581b3015a 0x162c3cb87b1059a))))) (q (q (q (q (w 0x65e27884ef0a4e 0x6ce0c889231236 0x2bc0f685471159 0x13dc41685c8836b) (w 0x6ee2d1854d034e 0xb3441481ff0361 0x13c427787970a4e 0x220c0ac88048363)) (q (w 0x12d41fb81b11236 0x1ec430589230972 0x105a0acc15b095a 0xeb40e1c1ff0812) (w 0x69c31088cf0082 0x1ec4305892302b2 0x3425c815b095a 0x854129820a82b3))) (q (q (w 0x105c40c840908ea 0x340d488cf075a 0x198c0ac8938838b 0x12e425a84ad038a) (w 0x162c29384ae82b3 0x182c48d84f109de 0x12a0e2c4ad0f62 0x24c1e6825303ca)) (q (w 0x140d481ab01ea 0x7140da404b801a 0x564032804b0cc6 0x1fe40ad84b907ee) (w 0x250c25a84ad123e 0x12e01384b9001e 0xbe415480690a49 0xf2c1c980630a52)))) (q (q (q (w 0x248c0d8803f01a2 0x18c29440938f62 0x188446782f90726 0x1ec40a68093034e) (w 0x12e40ad84ad0776 0x24e25a81911246 0x1eac03183f10a45 0x14f42c4805880c7)) (q (w 0x16616685210a36 0xb842fa80690b31 0x18c278891b00b2 0xeb420b840903fe) (w 0x6a40d588cf0726 0x12b41fb80930cc6 0x248c006815b0972 0x233a049c4b50322))) (q (q (w 0x13c40d480630726 0x1940a6891b0cc6 0xeec0c889230126 0x56c25a84ad07ee) (w 0x362568939001a 0xe4c1d681c300b1 0x182408781ba80b3 0x1a4c2f7868d0716)) (q (w 0x1984341867f0d16 0x9c025800d0c1a 0x3c25c84b5095a 0x11fc13a82a2801b) (w 0x18e2013c3cb079a 0xc642a78131124a 0xa8a025c0d101e6 0xf2c451847f05e2))))))) (q (q (q (q (q (q (w 0x20d425a83bb0096 0x1624423860e8127 0x15343c8801b0a5e 0x188c39188d305c2) (w 0x1854309861d0bd2 0x1ec425740f5896a 0x13bc29384f10b16 0x81c01686fc829b)) (q (w 0x10ba016c923100a 0x1e5c2c5802d0106 0xfc0a784f109d2 0x9c06880e501ea) (w 0xa4c25a84ad08f6 0xb6235815b0126 0x1cec37089250e09 0x9c01680d10c4a))) (q (q (w 0xc9425a891f0ff2 0x3c0ad800d095a 0x1641e5402d87ee 0x1940cb803f01a2) (w 0xfdc1dd87b10366 0x248c25c84ad08f6 0x25202cc4b50322 0x12d425680590036)) (q (w 0x1661fb815b0126 0xd543f880d111c9 0x189439d86e10e0a 0x24c002802d00b2) (w 0xc9400784b507ee 0xb6006815b095a 0x12e43068403004d 0x56c25a84ad0ff2)))) (q (q (q (w 0x19ea02cc4b90d0e 0x162402c812f0036 0x1fdc2a6879109ee 0x19fc34585ef021e) (w 0x34016860d0d06 0x3c25c84b507ee 0x2442ea400d895a 0x57412685df0ba2)) (q (w 0x34214402d8322 0x1b54492871c801b 0x124c39c40598df2 0x19bc06b85da8107) (w 0x2f43e682f88123 0x4541f8409385b6 0x10a40d08940817b 0x2f207ac6e10e7e))) (q (q (w 0x11c087c74f0a8e 0xf2406883930e22 0x1fe43c283470f82 0x10a41fb815b123e) (w 0x215c4528192829f 0x91c15781e282b3 0x16a436f86970ba2 0x9120d3c8090db6)) (q (w 0x1a8439c873505b6 0x162c29386450e36 0x13c4277830f06aa 0x6a63a7810f0fe2) (w 0x16dc2d282db0b3d 0x13dc2c487490b6a 0xe4c05e854d0f22 0x4540d480d10796))))) (q (q (q (q (w 0x5641a081a701f6 0x68c0ce81a11136 0x103c20683f702b6 0x12d4007800d029e) (w 0x53c07a8429095a 0x3400784b5095a 0x1b7a006c4b90482 0x1a5c2e882db03b2)) (q (w 0x3e00683f70da2 0x14b42ab85770f4d 0x8dc13e40f59052 0xb6c31080f505f2) (w 0xb6c0ec40f58cc6 0x1a8439c85df01f7 0x3c4013414f8e1a 0x3d625680f502b3))) (q (q (w 0x153429788290cc5 0x1c320cec35507de 0x126c0ce81a3918a 0x247c07a87f8834f) (w 0x6140c384b507ee 0x12b400684130312 0xe4c05140f582b6 0x3843af852702a6)) (q (w 0xb6c154800f05f2 0x1b3c2d486970306 0x3407a83f70da2 0x47449388488147) (w 0x55c0a9839d0046 0x11d20c2c0e10ebe 0x153422b852f0962 0x6a616d83ef09be)))) (q (q (q (w 0x14e43c8858d06ed 0x162432887828357 0x6aa0d8c2db0a4e 0x6a40d883930662) (w 0x198c24d83550c42 0x28c0c2c185029e 0x3d420983f702b2 0x12b425a891f0ff2)) (q (w 0x124c2d040a3801a 0x14443bb806b023e 0x126c1aa83ef0a9a 0x20541c9879d0346) (w 0x3425a83f702b2 0x11d411b8253100a 0x104c051805b08d2 0x247c3fc80f5001a))) (q (q (w 0x1e72051c4b5095a 0x240208fc4b5030a 0x47a0c2c05b04c6 0x1fe4051818502b2) (w 0x104c25a83f7123e 0x28e07a84ad001a 0x1b2a07ac8bd0e29 0x61c0e5817501ce)) (q (w 0x3420980a301ea 0x39401340a3895a 0x11d411b81a6823f 0xe4c1d6841106e2) (w 0x47c0acc79d102a 0x12d41fb891f0ff2 0x28c0d784ad02b6 0xe4c40a41a3801a)))))) (q (q (q (q (w 0x1b3c1fb810f034f 0x35c00d8666821f 0x28c30985d1021e 0x12d4256891f0ff2) (w 0x24844218616821f 0x6a6336870d0bae 0x6be1aa88210c15 0x18742da81150e91)) (q (w 0x154427b8791035e 0x126c0d489490ab6 0x66c087801b0353 0x104c1fb815b0346) (w 0x12d4256800d0146 0x1fe41fb8158821f 0x17020acc779123e 0x185c307862301f6))) (q (q (w 0x1c0c07586988337 0x3440cd89250dee 0x1de425a814f004e 0x56408f800f023e) (w 0x247c3fc80a307ee 0x3ae25a84ad001a 0x1b64367822b0b51 0x1db20acc6d10c26)) (q (w 0x22744898013040e 0x6a2009c25f046e 0x220c02d801310c2 0x8dc129880502b2) (w 0x175c494861682b3 0x52c3ba41a392a2 0x97c0d18861113a 0x4c03f81588297)))) (q (q (w 0x94c40288830296 0x3ac02d846908ea 0x28c20983f7021e 0x3d425a84ad001a) (w 0x19ca075c00d095a 0x67424d40838106 0xdc423a82370106 0x20541c983ad0822)) (q (w 0x1fe4006879d07ee 0x20e25a84ad123e 0x198a07ac1bf0da1 0x43e30587a702de) (w 0x20e00680a30106 0x1fe408f83f70335 0x56625a84ad123e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,14794586003383372562438),(4,1026919682631073927),(6,601706869324490920552126070978),(7,2709841387459673239288121421345207513147621435),(9,2687558336943755922861233536153656749277315086),(11,657604719695413264),(13,1581239),(16,8855446074956612452486),(17,118761685377159),(19,8966167077297705115798),(20,2609483948682194319512200457959218501728329754),(22,326709956585053006364697732129486480351261),(23,711654513233231905),(24,58639986625279972223303814),(26,65289410570967669760229511),(28,8634085101539662078048),(31,86446239585456102966550550),(32,19647258443769736394440730),(33,20771479611373918284407259527203119136),(34,104576031414278396255363101),(35,1785946),(36,981885334416572513),(37,2609483950179218982131597948852956820717133856),(38,1085496167688167622),(39,13892804747),(41,940906974040123966614305194044),(42,7932924198398517723281),(44,4746650889686541225288822415417366),(45,1085473624679514269),(49,4650048418401077728180221583527994853920563226),(51,1013397337870090382),(56,70729798237272470224715911),(57,1059731987518848873676346228762),(63,869295345544462493),(65,2709868610547527980082349851389358024495702075),(70,14497276099),(71,106114483200145),(72,1031424380426772503),(73,53173988119787819235881954115295076384),(74,5111761502069282085085689812615227),(75,1135039612953649352),(77,73450176506332162984984723),(79,6494033124652764766344),(81,40380188979916691483294216564138827835),(82,864778000075071521),(87,9298140883638609731611),(88,544757696257681158551681302668),(89,121508115734677),(90,7084234350619175419937),(91,8302012232500166361208),(92,968375087236645023),(93,309514329630174497402702397472),(94,12765561280206010277919),(95,824246153520562329),(96,702645114417717281),(97,10551803352778528759833),(98,968361891486376071),(101,284378989985798848779419333305396402693291713761640466),(102,58034896418080613427060769),(103,1917155),(105,1135026960918650973),(106,968370137823649937),(109,4888536137863330962968760355135521),(110,87421443252359),(111,128655075254378),(115,1094493471136538771),(117,40380188979916691483294216564138704955),(118,1094495120403849351),(122,8265069192108837552161),(125,37783396411922745173434393),(126,720663362091008139),(127,219),(128,55617266144289887205113992),(130,8855121781696299016225),(132,66801121396443998319747208),(134,7084387477404552478753),(135,1008911881862365217),(136,703177750965524787600633831443),(143,8966167077297705115801),(145,981886983952629915),(146,242),(150,37783396411922195417620512),(151,7707939643711617683618049972248634),(152,927821796849270862),(153,253),(155,601707171408358357520178626707),(156,968361341193633816),(157,123708816728209),(159,44131105699797613446176793),(162,869293696008462448),(165,4888615369954854141048401092018209),(166,5821675550871365822264350752596000),(167,579423645315690728060992847931),(168,5866771764703841624203),(172,2709868611046049325730503742181165158562750494),(175,8855301930079440609313),(177,16912449657),(186,972895727750733959),(188,864776900026572833),(194,623994626214535068084264476817),(198,968374537145409671),(199,864778000343506977),(200,4868357726708844398926162876129310),(201,1080980472493310064),(203,1759493471626429435725727295678462859329094941042547097626),(210,72541415948638605697663088),(211,8597155634079489081427),(213,1022586835348987688872101625926),(214,107214665932886),(217,1544935115890903698185823448946537525285407379537719984142),(219,1080963970489524271),(220,873790146729820294),(222,8855256903980784558129),(224,6862891440529069260833),(227,824246703410520199),(228,1135007172124975163),(229,87421711687819),(234,307042983687456028022492430370),(235,869298093987979409),(237,16308469880),(245,1085489020795371696),(246,856730678146176996341057290266),(247,187),(253,7969898772231695442056),(254,8596975459854200217740),(257,7932924206644854997131),(258,684626314707607585),(271,1966192),(276,9297870667662847082529),(279,869295344739156113),(288,1523770),(299,1179664),(309,11806425149670160719904),(310,11289920813158069854226),(312,1094477526070509718),(314,15637995687),(319,114859759342597481028821024),(333,68008571363929545369591948),(341,11806208973589042167833),(348,106115288629401),(360,864774697848676383),(372,981870487519322139),(376,118761685573767),(386,1245208),(392,235),(397,282280555275775397087943393298),(403,9298244509314483323048),(415,119311374540934),(417,13577348635934797013040),(418,12987070831177367224352),(420,869290946088542269),(428,113813211955339),(434,13577348638134156230704),(435,12765583798204147130397),(447,1292583126337929242),(458,27808651491857247890653210),(459,12470512451469814947858),(466,711652310518341665),(467,86441553765684210439553055),(480,932341341543014539),(481,68010194889105255534510222),(496,8412692696941886718105),(514,788217906391629969),(516,557139818393957665187208216715),(521,1135030266232520860),(522,869290945081884715),(534,282280554095039643588122443794),(535,15638003880),(541,29319845722916825407553568),(550,1080959577744744497),(551,7708172341677700124820318760296474),(554,15101263905),(558,123709823836361),(561,109411771653779054783848495),(587,1080992560543703119),(589,14631223386),(612,1866207010990629628061817726304287),(613,869291496448450713),(620,3481969),(622,3547451),(628,3416349),(629,3514653),(631,3383583),(635,3547423),(639,282276323961615250046836957202),(640,788217906391629963),(641,15975236169797300600849),(644,23878683284360327426474001),(649,14020088509750865256508),(652,80273610948710),(653,3383611),(654,32644945066125572801159182),(655,5866771765253798281270),(663,3547457),(664,1080944184179867760),(666,702641815480746012),(669,264946674384368444856428871694),(670,3514715),(672,80273610948728),(674,2842945),(677,1558330689396105298),(679,1053922586415644778),(683,3514721),(688,3383659),(689,8633913992245169733770),(690,3481963),(694,32340979549718945017839630),(698,1135030266030686301),(701,1135039061318140001),(702,63145348290970494991996903881989120026),(705,19647258394225192422604814),(706,132505983885488),(707,109411771653769707727052827),(709,3416445),(719,14020088508102268911676),(738,684627416971264024),(757,4612172457219889520669),(769,104576031414278396255363103),(772,104576695564619044209549341),(787,932325396946477102),(788,819735405792378934),(789,837749804301860922),(790,864771402066083904),(791,1441249191900184608),(793,68916372587334733495664737),(798,1008886590141939808),(799,981886983818403975),(806,10551893420373096783894),(812,7932924192900087103622),(817,12886392896),(820,12215091228),(824,182),(827,15033376864),(839,1835104),(856,3121499),(863,940910601039015841510602686524),(866,118211594018951),(869,1134987379708313724),(875,1687630),(878,8043708243427744768027),(896,12482723895),(904,1294366),(913,711654509138894875),(919,1094492919233421465),(930,2629919),(932,10551893412126692425745),(933,1292568831210160160),(935,10551947470165694996502),(937,113813010899089),(943,972895731106177177),(944,7084252354570109820987),(945,1558361475721682970),(952,214),(953,10551947470165694996494),(954,1008905284121591904),(955,11142315338119512449038),(956,1008911880251637793),(957,1013406134097330321),(959,968374535870169230),(962,8412728729037172129949),(965,8965959893569615552647),(967,3121473),(968,3383643),(969,29319845736440270149992480),(971,3416379),(973,264946977058585738679398121486),(974,13825917006),(975,1008906378532102201),(976,132503567728809),(977,788217356300238987),(978,14430003350),(981,3416411),(984,1134992872366907451),(985,837755299443515453),(986,118211392684167),(987,37783211921949166198521888),(988,720663362091008147),(991,19647258443769736931311642),(993,37783396411922195417628704),(994,102266796187706),(1003,837765196256469035),(1005,932333094467453063),(1006,131955220938849),(1008,1080966171660509242),(1010,132506990706888),(1011,8412728726839155589314),(1013,100615380688935),(1016,27808651491856696322809878),(1017,15975443353523779272733),(1020,9298244509318241878237),(1026,1425454),(1028,8855491110951476633678),(1029,55616491349509745386070151),(1030,932332544376094859),(1031,1080962878159519856),(1032,118761685926023),(1033,2434178864865468816020628893401122),(1034,8597155634079757615298),(1040,12765561280205473407007),(1041,67707778953249512037597367),(1043,11806479192865622130720),(1044,11806479192865622065184),(1045,1080977172481187894),(1050,1094493471136735379),(1062,11806208973588706623517),(1063,14020088505352482938909),(1065,309517654212968340240143351840),(1069,1085463729074946190),(1072,106115020071065),(1074,1085492869354594504),(1075,94905289007702009469853725),(1079,58639691477383589835980938),(1080,1080977173152276544),(1081,968389382431228038),(1082,1008885488952279119),(1083,7158124910807975280774),(1085,1080987069697228864),(1086,968361891486474387),(1087,48060409819999336426815512),(1088,16107880560),(1089,927828394320977935),(1090,13825065015),(1091,1008919575893254240),(1092,16107618416),(1093,1080969470195392576),(1094,968389382431170695),(1095,1080987069696950302),(1099,837748702038319162),(1100,927843785403801658),(1105,6752183951195412414550),(1108,1080983763846643791),(1112,8412728725738905682080),(1113,8966086007002491936902),(1115,131956429406352),(1116,968370137823658119),(1117,7932924197847889428614),(1119,7932924197847889485967),(1123,79172891058255),(1126,1080987069696835680),(1129,12765628834750780792858),(1131,1080950778497720350),(1135,79171683098703),(1139,101167351849095),(1140,824246703410618515),(1141,7084252339176946802713),(1142,79172891189327),(1151,12765628834200420999194),(1154,68917073748281861346967709),(1155,981870489063325789),(1162,927840490828922958),(1164,1572928),(1167,1974501),(1168,8265123242997524987979),(1169,981870484633411611),(1170,264946977058585753522872246294),(1180,16912924796),(1181,837753100084912186),(1183,1876089),(1186,8855365003017500991585),(1195,98968060395688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0c34c80fb0ba9 0x53c06889250dee 0x3c08f84b5004e 0x247c3fc811f07ee) (w 0x20c0ac84b5095a 0x175a007c00d0146 0x3c052869b02ce 0x247c3fc811f02b2)) (q (w 0x28c00684b5095a 0x67c0c2400f8106 0x1612013c4b5095a 0xeb4402841104aa) (w 0x34427b83cb074e 0x5bc41087f10a9a 0x1b8438286a706aa 0x3c38a86250e76))) (q (q (w 0xfdc05180eb004e 0x12b40068413096a 0x16a406a85d0801f 0x14bc17c8391054e) (w 0x1afc0218593100a 0x1b6c34b866705b6 0x1b4436986a90db2 0x14c41c3863c8087)) (q (w 0x22dc0c381cb02ea 0x60c2d440438086 0x82041c6d10d2e 0x860ba88b70396) (w 0x72c45b40a382b6 0x11fc15182f10372 0x28c02180f10796 0x104c25a83f701ce)))) (q (q (q (w 0x10e00684ad001e 0x9e414a80a90859 0x1d3c16581e90486 0x13dc26e882905f2) (w 0xb6c35f85930a5e 0x1b6c3678697022a 0x167a051c6130da6 0x185c16d88210d62)) (q (w 0x1c3c37b870d1242 0x209c35140d58d36 0x20842a682950a5e 0xe1c30f8675124a) (w 0x1ca075c8a906aa 0xb6c06880fb8a7a 0x1a8c08a89251042 0x22a41aa83870c3e))) (q (q (w 0x11ec051849701d6 0x3ae25a80d5095a 0x53e445816f11ad 0x10c06a80eb01ea) (w 0x3400784b507ee 0x3ae1c3873e8087 0x10c0acc57b0e29 0x10e00784ad001a)) (q (w 0x1b4409881cb0fb9 0x18f40e588748263 0x6943ee41858e1e 0x820cdc185070e) (w 0x2452010c0e70312 0x2214333807f045e 0x1b443ee808f033e 0x19420a880480ff))))) (q (q (q (q (w 0x16bc3b983a708a6 0x15241c584f70aca 0x185c22c88210a9a 0x1c3c37b870d1242) (w 0xdcc128809c833b 0xe9c2088065100a 0xf2c27b83ad0ee6 0x249441080d10a9a)) (q (w 0xe1c3ee861f033e 0x22a420983f706aa 0x8403f819d092e 0x12b420984b507ee) (w 0x39c0ba81308043 0xdc15d810880ff 0x16a4430808f122a 0x184c0b4816d0ba2))) (q (q (w 0x1fe0ad86d100fe 0x16dc070817f0bc1 0x14c408e81cb02a6 0x5d40cd410982b6) (w 0x20120bfc15b01ce 0x118c2cf88870692 0x15243c885650b12 0x248430b84591042)) (q (w 0x66e38786f70e1a 0x23c0a282b90619 0x5b42f085b710c2 0xe1c0ad861f02d2) (w 0x1fc0bf819b0347 0x12d41fb802102b6 0x10c0ac84ad0826 0x3e256800d001e)))) (q (q (q (w 0x61c0e581750c55 0xfba010c4b901ce 0x1a2c3fc8355034e 0x1a1c1fb86830cfe) (w 0x12e400784b5095a 0x154449d841c8087 0x18340b780430f22 0xe242d181990042)) (q (w 0x12e41fb86850cfe 0x12b40068413001e 0xe4c49d879280ff 0x19fc34583551022) (w 0x39e25c84b507ee 0x1a1c3fc839d1029 0x56625a84ad0972 0x3c25c807f0cf5))) (q (q (w 0x193407c841c80ff 0x14bc27b855105fa 0x9542a68791100a 0x17240fe8043046e) (w 0x18340b786870ff2 0x168c02b807f0042 0x19fc25a867b0712 0x3c25c83f70d0a)) (q (w 0x18ac256800d0826 0x1c04330811f01ce 0x18340b787f902b2 0x19ec1c485a30042) (w 0x19fc34186870826 0x3c0068685096a 0x225a010c4b9095a 0x19fc2098021004e)))))) (q (q (q (q (q (w 0x12b4007800d0d0a 0x1a1433f87e10972 0x3625c800d001e 0x14a43c8858b089d) (w 0x1b7402088270a4e 0x1b7c2e88785055e 0x1a5c1f283e305b6 0x1b6437086d50d9e)) (q (w 0x234a007c3f70da2 0x19a429381130f22 0x11bc3f240219052 0xf8c48f87f903d6) (w 0x10e00684b5095a 0x6ac1c281870b5d 0xc6c29f8003066a 0x46408b83a3072e))) (q (q (w 0x162c46983ef098a 0x20a429385290f22 0xd8416d81eb046e 0x1c1c359863b0d36) (w 0x10c20984110e2a 0x11ec1fb83bb06aa 0x12d4006800f0762 0x21943f34057895a)) (q (w 0x1bdc37c807f87c6 0x1fa02bc00d00ae 0x15c25a870d0e3a 0x9542d24057801a) (w 0x183c4338749100a 0x1c8c11b88290be2 0x181c42686a681cf 0x14bc27b84dd01ce)))) (q (q (q (w 0x8dc39188d30a9a 0x201412a85ac81cf 0xb6c0a680290e92 0x185438286991246) (w 0x9542da40f9846e 0x5340148749100a 0x187439d86a105b6 0x8dc07c872301ce)) (q (w 0xf8c48f81eb0f0a 0x14bc414402987ee 0x20840f5854d046e 0x1c3434d89210c2e) (w 0x15c01487150dee 0x12d4006800f07ee 0x42c4694029895a 0x149c078879102a6))) (q (q (w 0x14d202bc8290042 0x54c28080e901de 0x1ca073c10b0226 0x14f4297809301e2) (w 0x113407388d30a9a 0x6da049c05705b6 0x1ec0fc88050172 0x24c14d809d0142)) (q (w 0x2541b98057046e 0x209a02bc3f7082e 0xb6c26380938f1e 0x1a742ed8459055e) (w 0x103c3c28193016e 0xf941d883f700ae 0x234a02bc41f07c6 0xabc05782f90a8a))))) (q (q (q (q (w 0x1d0c2f387850f62 0xfdc02b87290d4e 0x213a02bc3e307ca 0x116415785f90126) (w 0x1a6438185d50f0a 0x24e37c87050dfe 0xf8c1f283f700ae 0x124c08884fe80af)) (q (w 0x146c27480630596 0x121c24285270a52 0x17fc3db88270226 0x177c3c282db055e) (w 0x1cec37e86a10e72 0xf941f180570e3a 0x12b423d83f70776 0x1e7a02bc4b5001a))) (q (q (w 0x14bc41382a50172 0x61c16d859f0b26 0x1c34466869b0e1e 0xfdc02b84130e2a) (w 0x12b425a800d001e 0x6f401040578052 0x34429e81ff00e6 0x2494410839500ca)) (q (w 0x64439182db0366 0x3ea010c355012a 0x2084068809105b6 0x186402c869d022a) (w 0xd541fb80210f0a 0x1ec415784c88043 0x1d0c2f386250f0a 0xd5401087290d4e)))) (q (q (q (w 0x861fb809307ee 0x102404d801f0cb1 0x34433982350132 0x30c40285b503fe) (w 0x1b40348041007e 0x48c2ff819700ca 0xb6c0d982af06e6 0x177c3f387851246)) (q (w 0x187439d86a10e72 0xf8c20f80210e3a 0x11ec1fb83bb07ca 0x3425c84b5095a) (w 0x8606a8714803f 0x3c0148057003e 0x3425a84ad07ee 0x17440b985f4801f))) (q (q (w 0x1a5c1f283e30f0a 0x19a200fc6d10daa 0x17fa014c49b008a 0x1c243f2403f82e6) (w 0x10c208832306e2 0x10600683b1095a 0x1e442c4859f1111 0x116411f851c8087)) (q (w 0x554300880500ca 0x116085811301ce 0x20142cf877b0209 0x10c103858901e2) (w 0x11446983950f22 0x11616d815b06aa 0x1142ea81730bf1 0x15e249866e808b))))))) (q (q (q (q (q (q (w 0x74c0e782c30172 0x1142078785016e 0xf940ad83b107ee 0x5cc303404587c6) (w 0x11439485e70f0a 0x1e12022c3e307ca 0xfa031c0950d3a 0x11438e85df0f0a)) (q (w 0xfe1f283e300c6 0x118c08584051009 0x16243c8856111a6 0x233416d84590b3e) (w 0x1bdc386869b0e1e 0xfdc020803f0e2a 0x7c0ad84b5095a 0xe5201fc00d001e))) (q (q (w 0x17e2020c3550e46 0x1ec4020861502c2 0x172c0ae860e8083 0x81c02040458be2) (w 0x18740b085fe8083 0x95440280450082 0x247c0f58785005e 0x1061fb83e507c6)) (q (w 0xe5412a82071009 0x1de416d811503d6 0x1c3434d89210c2e 0xfdc02087150dee) (w 0x59c2df401f803e 0x8a401681910083 0x18640b385da8127 0xf8c03180930f0a)))) (q (q (q (w 0xfc00f802107ca 0x12d425683f7001e 0x97c217400f801a 0xf8c48f87f903d6) (w 0x7e00684b5095a 0x1dd4010c86107d5 0x16c19181eb04be 0x7c20984110312)) (q (w 0x3c00683b1095a 0x18e00d879c807f 0xa4021c1c90085 0x6c49c40298036) (w 0x6c06f40298052 0x18c01480938e72 0x2dc00d80568053 0xa402bc40f0f0a))) (q (q (w 0xa61d883f707c6 0x2014169825103ad 0x1624231859f110e 0x1b442a487910aca) (w 0x3bc0c2409588b2 0x234c085815301d2 0x1c343878189012a 0x104c38a86f70da2)) (q (w 0x12b41fb803f0052 0xa6007800d096a 0x153200fc01f001d 0x208408a85af0a06) (w 0x1c344908617004e 0x7c20986f70da2 0x3c25a84ad07ee 0x234c24d401f8052))))) (q (q (q (q (w 0x64400d89230086 0x35c00d8678807f 0x1c142f38625124a 0x10e0318093007e) (w 0x186402c801b0121 0xf941f180430f0a 0x674368404387ee 0xfdc00f80430e2a)) (q (w 0x3c00684b5095a 0x98c017401f8052 0xf8c48f81eb0f0a 0x52c0f5402f87ca) (w 0xbc209802700b6 0x17fa017c15b095a 0x18c114803f005a 0xfdc1f283e300ae))) (q (q (w 0x66c368402d8762 0x56c017802d0e2a 0xfdc0078029003e 0x3e00684b5095a) (w 0x174448a872f0f39 0x2ec041818104b6 0xf4437086cf0d2e 0x7e11b84ad0832)) (q (w 0xa61f580bf0cc5 0x1a6435088d30216 0x154429787911052 0xf441fb841d0ab6) (w 0x106420883230826 0x234c34c402d8762 0x15b428582db0f56 0x3742da403f8eee)))) (q (q (q (w 0xfc350854f0306 0x47408d80cd100a 0x55c0a980650216 0xfac01fc15b01c2) (w 0xc8c20983f7005a 0xb61d884190822 0x114c0ea82ad0e85 0x158417e81ed058e)) (q (w 0xb5c16a852f0f22 0x107421d855b0aa2 0x10e329873b07a2 0x37407087b90d95) (w 0x6042de85e70396 0xd54021815b0306 0xb439d87050d4e 0x7ac11b81f7003e))) (q (q (w 0x12d41fb846b0ff2 0x10441b0832b0826 0x3c00683b10832 0x46c098401f895a) (w 0x174409c80dd02a6 0x56c04181810396 0x1afc2c88557083a 0x1064370869705b6)) (q (w 0x15e05d888a805b 0x1c7c1d1845b1025 0x144c26381e90c92 0xb6c13f88270b3e) (w 0x167c22c858680b3 0xfbc02b80590d46 0x156c29788d306aa 0x162c2a885610f22)))))) (q (q (q (q (q (w 0x14a02bc41d0aa6 0xa2029c69905b6 0x234c02b810b025a 0x10742a887910832) (w 0x61c04e402987a2 0x8dc40285b500f6 0x1cd405d823f048e 0x162c02980290d42)) (q (w 0xa61e8841d0aa6 0x33435180dd0899 0x54c08d83870212 0x56c070803f02ae) (w 0xfc1c3815e807f 0x7c01680eb0052 0xf4425a847b07ee 0x10441b983230826))) (q (q (w 0x3c00683b10832 0x3d405d401f895a 0x106437086cf0d2e 0x1a84301860e8053) (w 0x14bc3c888290d32 0xb620e855b0aa2 0x96c06d872f021d 0x12d40168779014a)) (q (w 0x8dc01481f70832 0x10a016c4ad07a2 0x1a9c312835502de 0xa4016873b0e0a) (w 0x11ac3fc81eb046e 0xcac1e884b507ee 0xec420c841106c2 0x7c256800f001a)))) (q (q (q (w 0x1b8407a80a28053 0x2084096860e805b 0x15443c8835500ae 0x2ac065403f883a) (w 0x1d3c05e82db059a 0x187432286a1022a 0x13743c8858b007e 0x15442a9852f09ee)) (q (w 0x22a40a7841d0ab6 0x7c014802d01d6 0x12b423d83f70776 0x106400683d1096a) (w 0x84319401f801e 0x1fe40f5805b03ee 0xcac19184b5004e 0x104c0c483b10822))) (q (q (w 0x1b7a014c4ad0832 0xc2c11b846d093e 0x162c35f84c105a6 0x10742aa855309b2) (w 0xb636d86e11012 0x46c09880dd0fb9 0x10641f580e102a6 0x203a01fc3b10312)) (q (w 0x23c43081450996 0x10641c387dd07d6 0xc8c2098029007e 0x12b400784190822) (w 0xa600f800d0762 0x201444180210025 0x9c0f5825904a6 0xc8c20984b5005e))))) (q (q (q (q (w 0x12b400784190822 0xa400f800d0762 0xfdc4a2802c8027 0x8620c841307a2) (w 0x245401b825d0141 0x16a42e8808f10c2 0x840ad816d02d2 0x10441b984130c26)) (q (w 0x187a010c3b10832 0x1e441c386ff0c06 0xfdc1e8841d0aa2 0x9440cf809c804f) (w 0x1d2440280650b6a 0x1bf408a83a70ee6 0x156c27b80270c3a 0x68c1e883f7083a))) (q (q (w 0x7c01480130042 0x1064209841106e6 0xec425a84ad001e 0x1a1c03f400f801a) (w 0x1fcc2c940138972 0x17bc1578013025e 0x1e1434885c90382 0x12d41fb83e507c6)) (q (w 0x12e425686930d0e 0xfac249851e8027 0x1e441f9810b0d22 0xfdc1dd841d0aa2) (w 0x1a141aa83b107a2 0x12e425a868b0026 0x37408d862a803f 0x3842d1815302a2)))) (q (q (q (w 0x19ec0ad810d0306 0x10443428323003e 0x341d880130826 0x3c33d867f0d06) (w 0xbf2009c4b9095a 0x17bc15786090a8a 0x1e1434885c90382 0xa8200fc68707ca)) (q (w 0xfac41180e504ea 0x198417e82a50696 0x156c1c987010a5e 0x1a140b7841d0f26) (w 0x7ac1a58237003e 0xec41e883f70ff2 0x1a0c1aa800d0d0e 0x19ec33f84b50d16))) (q (q (w 0x3c30684ad0d26 0x182200fc4b90026 0x1a2c2f7812f0d62 0xe1c34240218d26) (w 0x7c3468021120a 0xfdc33d80130c1a 0x1a0c2568687001a 0x12e4007867f096a)) (q (w 0x1a4400d87c4801b 0x3625c800f001a 0x12c007c1670d29 0x44078801b0c22) (w 0x124c3144013802a 0x2dc1f285cf0026 0x2343d2867d0822 0xc840088015063e)))))))) (q (q (q (q (q (q (q (w 0x12d425c800d0016 0x1caa006c3f7095a 0x1422009c739091e 0x5f42d7401f840e) (w 0x1b3a010c2050bae 0x6344024027870e 0xb60b080408053 0x1c3a017c93f0e4d)) (q (w 0x23a402a40378072 0xb6424786048073 0xd9c2fa403f8f66 0x58430b40418d9e) (w 0x10e0c7869b0bf6 0x1c4448c816f0d1d 0xfe162803e8097 0x14e01080b50d35))) (q (q (w 0xb42e081730bd1 0xf94214402d808a 0x15e0e585c4808b 0x188a01bc0370e29) (w 0x209a02cc71302de 0xc6a02dc7730e8a 0x216a031c3a1077a 0x2cc081407b8102)) (q (w 0xdfc3b9407f884a 0x744133408d822a 0xb4434d408f839a 0x91c3a587488123) (w 0x185c0b380908127 0x152048c0a50bae 0x40a44055832a 0xf1419f4001822a)))) (q (q (q (w 0x96012878a812b 0x1f9203dc20900f5 0x254214409b923e 0xdec0ca81570056) (w 0x123c3a1402b80fa 0x28e08a88fe812b 0x4a052c3550119 0x2ae08a86d70a76)) (q (w 0x19c202cc0590d49 0xb9434940af8036 0x214a059c7b10bde 0x117404d40b585b6) (w 0x1a6c0bb85ae8137 0xbda05bc1790bf6 0x163c29784d90686 0x4ec45840b98b26))) (q (q (w 0xe7406781368177 0x40a05fc83504e6 0x24a061c1070516 0x60c2dd409382d6) (w 0x1c45940cb8e26 0x175c0bd85ca819b 0x5cc2fd40cf8b7e 0x35e027880c81ab)) (q (w 0x40204bc09706f9 0x1403840db8566 0x3761f2845480e3 0xb2a06fc2930ce1) (w 0xff43cb831b015a 0x234278833307fe 0x56c3b980ab0f36 0xdd41aa800d084e))))) (q (q (q (q (w 0x1502046c1150776 0x1e6a055c0bf010a 0x188c389805901a6 0x68405d40598e06) (w 0xb6c0468058815b 0x1a443a18703022a 0x188c25c84ad096e 0x1cc400d86a50e4a)) (q (w 0x2ac36f80650e72 0x3342a040598e82 0x2ac02c808101e2 0x5ac05240598e82) (w 0x1a4436f83930e06 0x223407686230b76 0x21c03b80250116 0x6c352806500b2))) (q (q (w 0x158a02cc7390e82 0x140f080f304e2 0x8dc02c82308103 0xb3417d81ff0fae) (w 0x13c427787970a4e 0xb1400d86a50e72 0xe6c051870280b3 0x1cc439853d0726)) (q (w 0x1b7c03688050102 0x1ce400d86230d4a 0xd643f3406d80ca 0x1b2402780490e26) (w 0x3441e580650e4e 0xf04161829e8103 0x146c16681ff0fae 0x3dc13b82ab0a4e)))) (q (q (q (w 0x139428a80d904da 0x193c13480a90006 0x1a9414983bb0d8e 0xf406882c50036) (w 0xd4c1fb83c28007 0xe4c38983f5017a 0x12dc38180810092 0xb2c290853d009e)) (q (w 0x11ec31185410006 0x2fc3da801900ca 0x51c03280d100da 0x188c23d80590292) (w 0x1c0a001c1250e72 0x76a00cc115096e 0xc00d86a505b6 0x16a001c6230032))) (q (q (w 0x14bc317401980d2 0xfcc22b854d08ea 0xb6c20085eb0226 0x130c26c8364807b) (w 0x12617d80b90a56 0x1712027c49d0ba5 0x1660e580c510fa 0x15e0e388e900ad)) (q (w 0x15c2e38059009d 0xbd406783a502b6 0x492010c0210bae 0x842e5404f819a) (w 0x166c0b385968043 0x5f40b585c080af 0x9bc092405780ae 0x16e23f812480b3)))))) (q (q (q (q (q (w 0x492034c47b0249 0x94092400d801a 0x1b605f8124804b 0x18a2001c0030249) (w 0xb842be40819176 0x1e8a043c1130802 0xa2415e408b823a 0x28e06586a4811b)) (q (w 0x29630281130e05 0x35204fc25b013d 0x23ac34d40a98302 0x18b2010c0210152) (w 0x5e00b863d0306 0x2a605987610d4d 0x1de2055c3e50ebd 0x10a404840b98852))) (q (q (w 0x2a4059867a8177 0x2b601780ac8153 0xcba059c40b0019 0xbc1f040bd805e) (w 0x32e01787e6817f 0x2412004c02f0011 0xbc3c240cd805e 0xbe01788b0819f)) (q (w 0x1b2068c7a1064d 0x56c01740d38622 0xe60c38038805f 0x172c2d281650c1d) (w 0x3c2e7405780ae 0x56c43e400f8c22 0x2204069888881ab 0x396066842681b3)))) (q (q (q (w 0x158a00dc01b0061 0x78402d80050d8a 0xc61888939031a 0x2a202dc0950e65) (w 0x1b2204ac121023a 0x30a073c519091e 0x109a074c0e30066 0x33405840eb801a)) (q (w 0x38c40540b187be 0xf9c0718034819b 0x1fe1f2807e806b 0x19dc076c48f11bd) (w 0x1d404480830146 0x7403f8075815e 0x1fe0ad80ef02a6 0x1fc06183e500e9))) (q (q (w 0x55c00e80ef02b6 0x14a00ec0ef02b6 0x56c06287db01d6 0x7600e80ef015e) (w 0x3042d281710be1 0x7607f801c80eb 0x4f40f9821b0011 0xce40fd407f8142)) (q (w 0x18402f80bd0012 0x8c04c405f8016 0x56c05c815b0066 0x56c05d801d015e) (w 0x2ea041c01d015e 0x28e00e80af02b6 0x10ac06781350069 0x32402f40358016))))) (q (q (q (q (w 0xcc07481070206 0x28c07180350ef2 0x74057815b0106 0xd42148042806b) (w 0xd600e80af02b6 0x36c066808d0281 0x27c1308009018e 0x56c01980a101c6)) (q (w 0x10c00580bf00c2 0x7401a83e50ef2 0x1fc4734009815e 0x1c00280250252) (w 0x26403b80a1011e 0x1de4021806102b6 0x3fc05980090ce2 0x56c019809900f2))) (q (q (w 0x10c00580bf00c2 0xd41f280af0ef2 0x2b402b4007803a 0x2bc0038091005a) (w 0x13a003c01d0016 0x8407080b700fa 0x55c07f80af024e 0x2bc01080e102b6)) (q (w 0x84070815b02a6 0x1bc0ab4009815e 0x8405b80e10012 0xea004c0af02b6) (w 0x7604c809d03ea 0x24010c0390ce1 0x1c06a8016804b 0x3840ad80fd015e)))) (q (q (q (w 0x2401280af00a6 0x2ac0be887e8013 0x4434a85a70f4a 0x1c05783bb062e) (w 0x9603a8304802f 0xf9408e805d0161 0xcc09f862c8067 0x21f421583e5060a)) (q (w 0x1c057815b081e 0x2bc1f280248067 0xba012c15b0852 0x2400b80250066) (w 0x960ad80ea802f 0xf8c065836f0039 0x10a418a800702b6 0x56c012807d0056))) (q (q (w 0x5c00480ff01ba 0x15c0228778800f 0x12a004c0af02b6 0x5e057800708aa) (w 0x2bc00b83e50095 0x2b40164017800e 0x2400b8091001e 0x1e0f78007015e)) (q (w 0x11a000c0011009 0x4cc3a14009822a 0x3c0998162801f 0xe0a18002801f) (w 0x5e16d87c30ced 0xabc05680190b65 0xf9401e83050bfa 0x17f200cc6bd0842))))))) (q (q (q (q (q (w 0x24c2f585b3015a 0x3400c821f08b2 0x1af416d837506aa 0x200cc48f0df6) (w 0x25c28c8065010a 0x1bec02683370676 0x8c402888768003 0x201431380710ea6)) (q (w 0x8dc123823f0b66 0x410f84590092 0x5c00c86d700da 0xc24786bd0df6) (w 0xb6c14984bd0026 0xc4400782410012 0x3fc338877100d2 0x1640ef89568003))) (q (q (w 0x2462001c29f0542 0x1c3b840018002 0x1bea000c001000f 0x21bc4024009810e) (w 0x5e3bd8804801f 0x201200cc2031009 0x22e4402401d80f6 0xae0458804804b)) (q (w 0x2012016c0311009 0x2bc43d40038006 0xc60578870805f 0xce05780010e21) (w 0x34c07880d70101 0xcc33880df0ee2 0x2243da8770806b 0xbc01ac033006a)))) (q (q (q (w 0x2bc000888e805f 0xd40184001806a 0xd406f882a8063 0xe4c020867e8077) (w 0xf443c883cb070e 0x2a4135843b0a4e 0x8fc01a80af0aea 0x10601c88b6807b)) (q (w 0x152c00c403d807a 0xeec43988a30726 0xd444c404381e2 0x14f40218026808b) (w 0x254085857500e6 0x2bc45180190056 0x9e07883bb006a 0x9a416d82a50f7d))) (q (q (w 0xa4016800f0216 0x1140138005004a 0xc406980ff0266 0x401d83bb035a) (w 0x4cc01e40058ee2 0xec078802f01fe 0x1dc401a80050002 0x3e01a88b6800b)) (q (w 0x1cc439853d0ec5 0x18043bf81130c7e 0xfe40078039117e 0xb6c07880d90dfe) (w 0x19d400081330e7e 0x1a8c346803501be 0x220407f80af000a 0x1042fd4005800a))))) (q (q (q (q (w 0x1c3401b89210bd6 0x1bdc09987150622 0xd4342877101fe 0x37c002866d0002) (w 0x6c09380248003 0x95a002c3bb035a 0x87c07880170716 0xd433886d70ee2)) (q (w 0x39a007c0330002 0x2e0058011002a 0x47400d80e50045 0x40c5806702a6) (w 0x19c43b880d301e2 0x123c47640118066 0xb2c3f58582802b 0x542d982e900d6))) (q (q (w 0xfc13585270a36 0x3fc11f80550022 0x87c12080f101a6 0x2bc3b886d71232) (w 0xcc00780350002 0x6003800b0ce2 0xd436b80ed118d 0x1ccc09686fa8017)) (q (w 0x84005400f891e 0x18a005c0330ee2 0xe041a280a70706 0x14f42ab812b06ce) (w 0x1c0c052807309d6 0x3c39287430c0a 0x2c01f81330aea 0x9043b880f10d1e)))) (q (q (q (w 0x2bc07f86d71232 0xcc3388069006a 0x123c00485fc8017 0x14a4483851b0b16) (w 0x209c05a853d0a4e 0x42c152823700e6 0x6422b800301a2 0x4c002809b003a)) (q (w 0x90401f80f101a6 0x4cc02d80af1232 0xd400680eb0316 0x1dc407f80330622) (w 0x7c33880010016 0x3ac0c5803f04ae 0x1dc4069805501fe 0x4c36b89190482))) (q (w 0x2bc338800b0622 0x7bc0038033006a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1025,Z2339,Z3957⟩,⟨Z340,(R u18 Z1308 18),(R Z2962 u123 123),Z4054⟩,⟨Z612,Z1643,Z3496,Z4130⟩,⟨Z796,(R u40 Z2013 40),Z3860,Z796⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1120 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3978⟩,⟨(R Z405 u104 104),(R (R Z1392 u95 95) u123 123),(R u59 Z3074 59),Z4074⟩,⟨Z658,(R u98 Z1732 98),Z3595,Z4146⟩,⟨Z818,(R u34 Z2119 34),Z3901,Z818⟩⟩,⟨⟨(R u1 Z200 1),Z1192,(R u98 (R u82 Z2587 82) 98),(R Z4005 u115 115)⟩,⟨Z455,(R Z1445 u124 124),(R (R Z3198 u61 61) u64 64),Z4094⟩,⟨Z723,Z1799,Z3704,(R Z4165 u124 124)⟩,⟨(R u18 Z894 18),(R u59 Z2186 59),Z3919,(R u18 Z894 18)⟩⟩,⟨⟨Z288,Z1227,Z2776,Z4034⟩,⟨Z545,Z1510,Z3375,Z4113⟩,⟨Z780,Z1905,Z3801,Z780⟩,⟨Z960,Z2253,Z3936,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1052,Z2357,Z3962⟩,⟨Z344,(R u82 Z1325 82),Z2989,(R Z4059 u115 115)⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),Z3536,Z4134⟩,⟨Z806,(R u40 Z2020 40),Z3873,Z806⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1153 u31 31) u55 55),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3984⟩,⟨(R u1 Z420 1),Z1401,(R u59 Z3081 59),Z4079⟩,⟨Z670,(R u98 Z1739 98),Z3615,Z4152⟩,⟨Z822,(R u34 Z2137 34),Z3906,Z822⟩⟩,⟨⟨(R u65 Z231 65),Z1210,Z2664,Z4009⟩,⟨Z498,(R (R Z1469 u31 31) u61 61),(R u125 Z3212 125),(R Z4100 u124 124)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1829 98),Z3738,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z903 82),(R (R Z2217 u111 111) u123 123),Z3924,(R u82 Z903 82)⟩⟩,⟨⟨Z309,Z1235,Z2804,Z4039⟩,⟨Z551,Z1539,Z3452,Z4117⟩,⟨Z784,(R u34 Z1924 34),Z3814,Z784⟩,⟨(R u18 Z981 18),(R Z2270 u124 124),Z3940,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1087 18),Z2376,Z3968⟩,⟨Z348,Z1337,(R u63 (R u59 Z3024 59) 63),(R Z4063 u124 124)⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),Z3543,Z4138⟩,⟨Z810,(R u40 Z2031 40),Z3878,Z810⟩⟩,⟨⟨Z159,(R (R Z1179 u95 95) u119 119),(R Z2538 u115 115),Z3993⟩,⟨(R u65 Z434 65),Z1421,(R u127 (R u125 Z3153 125) 127),Z4084⟩,⟨Z704,Z1746,Z3620,(R (R Z4156 u115 115) u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3911,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1216,(R (R Z2722 u55 55) u61 61),(R Z4014 u124 124)⟩,⟨Z512,(R u125 Z1480 125),Z3325,Z4105⟩,⟨(R Z771 u95 95),(R Z1850 u104 104),Z3758,(R Z771 u95 95)⟩,⟨(R u82 Z910 82),Z2223,Z3928,(R u82 Z910 82)⟩⟩,⟨⟨Z329,Z1274,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4044 u115 115)⟩,⟨Z557,Z1550,Z3462,Z4121⟩,⟨Z788,(R u98 Z1948 98),Z3826,Z788⟩,⟨(R u82 Z1000 82),(R (R Z2299 u47 47) u61 61),Z3946,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),Z2435,Z3974⟩,⟨(R Z401 u104 104),Z1375,(R u63 (R u59 Z3035 59) 63),Z4069⟩,⟨Z638,(R u98 (R u65 Z1695 65) 98),Z3561,(R Z4142 u115 115)⟩,⟨Z814,Z2093,Z3896,Z814⟩⟩,⟨⟨(R Z190 u66 66),Z1187,(R u34 (R u18 Z2561 18) 34),Z3998⟩,⟨(R u65 Z446 65),Z1432,(R u127 (R u125 Z3163 125) 127),Z4090⟩,⟨Z718,Z1781,Z3680,(R Z4160 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2163 98),Z3915,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z276,Z1223,Z2755,Z4021⟩,⟨Z536,Z1503,Z3335,Z4109⟩,⟨(R (R Z776 u95 95) u111 111),Z1882,Z3763,(R (R Z776 u95 95) u111 111)⟩,⟨Z924,Z2236,Z3932,Z924⟩⟩,⟨⟨Z333,(R u18 Z1290 18),(R (R Z2911 u104 104) u128 128),Z4049⟩,⟨Z575,(R (R Z1629 u31 31) u64 64),Z3488,Z4126⟩,⟨Z792,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3832,Z792⟩,⟨(R u82 Z1010 82),Z2332,Z3951,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1032,Z2341,Z3958⟩,⟨Z341,(R u82 Z1316 82),Z2965,Z4055⟩,⟨Z613,Z1649,Z3498,(R Z4131 u124 124)⟩,⟨Z797,(R u40 Z2016 40),Z3861,Z797⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1121 82),(R (R Z2483 u104 104) u111 111),(R Z3979 u124 124)⟩,⟨(R u1 Z408 1),(R (R Z1393 u95 95) u123 123),(R u59 Z3075 59),Z4075⟩,⟨Z667,(R u98 Z1735 98),Z3596,Z4148⟩,⟨Z819,(R u34 Z2125 34),Z3902,Z819⟩⟩,⟨⟨(R u1 Z205 1),Z1197,(R u59 Z2596 59),(R Z4006 u115 115)⟩,⟨Z460,(R Z1446 u124 124),(R (R Z3199 u61 61) u64 64),Z4096⟩,⟨Z724,(R u40 (R u34 Z1810 34) 40),Z3706,(R Z4167 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2198,Z3920,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1228,Z2779,Z4035⟩,⟨Z547,Z1513,Z3403,Z4114⟩,⟨Z781,(R u40 (R u34 Z1906 34) 40),Z3803,Z781⟩,⟨(R Z966 u115 115),Z2254,Z3937,(R Z966 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1071,Z2364,Z3964⟩,⟨Z345,(R u82 Z1328 82),(R Z3017 u124 124),Z4060⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),Z3538,(R Z4135 u115 115)⟩,⟨Z807,(R u40 Z2021 40),Z3874,Z807⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1154 u31 31) u55 55),(R (R Z2487 u104 104) u128 128),Z3986⟩,⟨(R u1 Z421 1),Z1406,(R Z3097 u64 64),Z4080⟩,⟨Z694,(R u98 Z1740 98),Z3617,(R Z4153 u115 115)⟩,⟨Z823,(R u98 Z2145 98),Z3907,Z823⟩⟩,⟨⟨(R u65 Z232 65),Z1212,Z2665,Z4010⟩,⟨(R Z507 u66 66),(R (R Z1470 u31 31) u61 61),Z3317,Z4102⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1839 98),Z3739,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z906 82),(R (R Z2219 u111 111) u123 123),Z3925,(R u82 Z906 82)⟩⟩,⟨⟨Z310,Z1254,Z2859,Z4040⟩,⟨Z554,Z1540,Z3456,(R Z4118 u115 115)⟩,⟨Z785,(R u98 Z1936 98),Z3816,Z785⟩,⟨(R u82 Z997 82),(R Z2275 u124 124),Z3942,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1095 18),Z2378,Z3969⟩,⟨Z350,Z1341,(R u63 (R u59 Z3025 59) 63),Z4064⟩,⟨Z628,(R u98 (R u65 Z1689 65) 98),Z3553,(R Z4139 u124 124)⟩,⟨Z811,Z2064,Z3879,Z811⟩⟩,⟨⟨Z172,(R (R Z1180 u95 95) u119 119),Z2541,Z3994⟩,⟨(R u65 Z437 65),Z1423,(R u127 (R u125 Z3154 125) 127),Z4085⟩,⟨Z711,Z1752,Z3632,(R Z4157 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),(R Z3912 u115 115),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z244,Z1217,(R (R Z2724 u55 55) u61 61),Z4015⟩,⟨Z513,Z1500,Z3327,Z4106⟩,⟨(R (R Z773 u95 95) u111 111),Z1852,Z3759,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z914 82),Z2229,Z3929,(R u82 Z914 82)⟩⟩,⟨⟨Z330,Z1277,(R (R Z2907 u119 119) u128 128),Z4045⟩,⟨Z558,Z1551,Z3464,(R Z4122 u124 124)⟩,⟨Z789,(R u98 Z1949 98),Z3828,Z789⟩,⟨(R u82 Z1007 82),(R (R Z2300 u47 47) u61 61),Z3948,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R u40 Z2453 40),(R Z3975 u115 115)⟩,⟨(R Z402 u104 104),(R Z1388 u95 95),(R u63 (R u59 Z3036 59) 63),Z4070⟩,⟨Z645,(R u34 (R Z1729 u2 2) 34),Z3589,Z4143⟩,⟨Z815,Z2102,Z3897,Z815⟩⟩,⟨⟨(R Z191 u66 66),Z1189,(R u98 (R u82 Z2577 82) 98),Z3999⟩,⟨(R u65 Z447 65),Z1437,(R u127 (R u125 Z3164 125) 127),(R Z4091 u115 115)⟩,⟨Z719,Z1790,Z3684,Z4161⟩,⟨(R u82 (R u65 Z862 65) 82),Z2170,(R Z3916 u124 124),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z281,Z1224,Z2762,(R Z4028 u115 115)⟩,⟨Z541,Z1504,Z3337,Z4110⟩,⟨Z777,Z1894,Z3764,Z777⟩,⟨Z936,Z2241,Z3933,Z936⟩⟩,⟨⟨Z334,(R u18 Z1293 18),Z2912,Z4050⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),Z3489,(R Z4127 u115 115)⟩,⟨Z793,(R (R Z2006 u104 104) u111 111),Z3848,Z793⟩,⟨(R u82 Z1011 82),Z2333,Z3952,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1037,Z2343,(R Z3959 u124 124)⟩,⟨Z342,(R u82 Z1319 82),Z2977,Z4056⟩,⟨Z614,(R Z1653 u95 95),Z3500,Z4132⟩,⟨Z804,(R u40 Z2018 40),Z3866,Z804⟩⟩,⟨⟨(R u65 Z126 65),Z1129,(R (R Z2484 u111 111) u128 128),Z3980⟩,⟨(R u1 Z414 1),Z1394,(R u59 Z3079 59),(R Z4077 u124 124)⟩,⟨Z668,(R u98 Z1736 98),Z3613,(R Z4149 u124 124)⟩,⟨Z820,(R u34 Z2126 34),Z3903,Z820⟩⟩,⟨⟨(R u1 Z207 1),Z1200,Z2652,Z4007⟩,⟨Z472,Z1447,(R (R Z3200 u61 61) u64 64),Z4098⟩,⟨Z735,(R u98 Z1827 98),Z3733,Z735⟩,⟨(R u82 Z901 82),Z2205,Z3921,(R u82 Z901 82)⟩⟩,⟨⟨Z300,Z1229,Z2781,Z4037⟩,⟨Z548,Z1516,Z3427,Z4115⟩,⟨Z782,(R u40 (R u34 Z1917 34) 40),Z3806,Z782⟩,⟨(R Z967 u115 115),Z2256,(R Z3938 u124 124),(R Z967 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1074,Z2368,Z3965⟩,⟨Z346,(R u82 Z1329 82),(R u63 (R u59 Z3019 59) 63),Z4061⟩,⟨Z621,(R (R Z1657 u95 95) u128 128),Z3540,Z4136⟩,⟨Z808,(R u40 Z2027 40),Z3875,Z808⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1155 u31 31) u55 55),Z2512,Z3988⟩,⟨(R u1 Z426 1),Z1412,(R u127 (R u125 Z3151 125) 127),Z4081⟩,⟨Z695,(R u98 Z1742 98),Z3618,(R Z4154 u115 115)⟩,⟨Z825,(R u98 Z2148 98),Z3908,Z825⟩⟩,⟨⟨(R u65 Z233 65),Z1213,(R (R Z2697 u115 115) u124 124),Z4012⟩,⟨(R Z509 u66 66),(R (R Z1471 u31 31) u61 61),Z3321,Z4103⟩,⟨Z751,(R u98 Z1840 98),Z3741,Z751⟩,⟨(R u82 Z907 82),(R (R Z2221 u111 111) u123 123),Z3926,(R u82 Z907 82)⟩⟩,⟨⟨Z320,Z1259,(R (R Z2881 u55 55) u64 64),Z4041⟩,⟨Z555,Z1542,Z3458,Z4119⟩,⟨Z786,(R u98 Z1937 98),Z3817,Z786⟩,⟨(R u82 Z998 82),Z2285,Z3944,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1103 82),Z2379,Z3971⟩,⟨Z351,(R u59 Z1351 59),(R u63 (R u59 Z3029 59) 63),Z4066⟩,⟨Z634,(R u98 (R u65 Z1692 65) 98),Z3559,Z4140⟩,⟨Z812,Z2083,Z3881,Z812⟩⟩,⟨⟨Z176,(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3995⟩,⟨(R u65 Z440 65),Z1425,(R u127 (R u125 Z3161 125) 127),Z4086⟩,⟨Z715,Z1753,Z3639,Z4158⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3913,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R Z270 u2 2),Z1218,(R Z2749 u119 119),Z4016⟩,⟨Z517,Z1501,Z3328,Z4107⟩,⟨(R (R Z774 u95 95) u111 111),Z1866,Z3761,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2230,Z3930,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z331,Z1286,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4046⟩,⟨Z559,Z1606,Z3465,Z4123⟩,⟨Z790,Z1958,Z3829,Z790⟩,⟨(R u82 Z1008 82),(R (R Z2302 u47 47) u61 61),Z3949,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1114 82),(R (R Z2458 u47 47) u64 64),Z3976⟩,⟨(R Z403 u104 104),(R (R Z1389 u95 95) u123 123),(R u63 (R u59 Z3037 59) 63),Z4072⟩,⟨Z646,(R u98 Z1730 98),Z3591,Z4144⟩,⟨Z816,Z2106,Z3899,Z816⟩⟩,⟨⟨Z194,Z1190,(R u98 (R u82 Z2583 82) 98),Z4000⟩,⟨(R u65 Z449 65),(R Z1442 u124 124),Z3177,(R Z4092 u115 115)⟩,⟨Z721,(R Z1795 u115 115),Z3697,(R Z4163 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u59 Z2173 59),Z3917,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z282,Z1225,Z2767,Z4030⟩,⟨Z543,Z1507,Z3339,Z4111⟩,⟨Z778,Z1899,Z3773,Z778⟩,⟨Z941,Z2242,(R Z3934 u115 115),Z941⟩⟩,⟨⟨Z335,(R u18 Z1297 18),Z2922,Z4052⟩,⟨Z590,(R (R Z1631 u31 31) u64 64),Z3493,Z4128⟩,⟨Z794,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3849,Z794⟩,⟨(R u82 Z1012 82),Z2335,(R Z3955 u115 115),(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1038,Z2345,Z3960⟩,⟨Z343,(R u82 Z1322 82),Z2978,Z4058⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),Z3506,Z4133⟩,⟨Z805,(R u40 Z2019 40),Z3868,Z805⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1151 u31 31) u55 55),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3982⟩,⟨(R u1 Z415 1),Z1400,(R u59 Z3080 59),Z4078⟩,⟨Z669,(R u98 Z1737 98),Z3614,(R Z4150 u124 124)⟩,⟨Z821,(R u34 Z2131 34),Z3905,Z821⟩⟩,⟨⟨(R u65 Z221 65),Z1202,Z2654,Z4008⟩,⟨Z497,Z1455,(R (R Z3201 u61 61) u64 64),(R Z4099 u124 124)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z3735,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z902 82),Z2211,Z3923,(R u82 Z902 82)⟩⟩,⟨⟨Z308,Z1230,Z2794,Z4038⟩,⟨Z550,Z1538,Z3439,Z4116⟩,⟨Z783,(R u40 (R u34 Z1918 34) 40),Z3809,Z783⟩,⟨(R u18 Z971 18),Z2258,Z3939,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1077 18),Z2370,Z3966⟩,⟨Z347,(R u82 Z1331 82),(R u63 (R u59 Z3023 59) 63),Z4062⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),Z3542,Z4137⟩,⟨Z809,(R u40 Z2028 40),Z3877,Z809⟩⟩,⟨⟨Z146,(R (R Z1177 u95 95) u119 119),(R Z2537 u115 115),Z3992⟩,⟨Z429,Z1413,(R u127 (R u125 Z3152 125) 127),Z4082⟩,⟨Z700,(R u98 (R Z1745 u66 66) 98),Z3619,(R Z4155 u115 115)⟩,⟨Z828,(R u98 Z2152 98),Z3909,Z828⟩⟩,⟨⟨(R u65 Z238 65),Z1215,Z2710,(R Z4013 u124 124)⟩,⟨(R Z510 u66 66),(R (R Z1473 u31 31) u61 61),Z3323,Z4104⟩,⟨Z755,(R u98 Z1841 98),Z3756,Z755⟩,⟨(R u82 Z909 82),(R (R Z2222 u111 111) u123 123),Z3927,(R u82 Z909 82)⟩⟩,⟨⟨Z328,Z1265,Z2898,Z4043⟩,⟨Z556,Z1549,Z3460,Z4120⟩,⟨Z787,(R u98 Z1938 98),Z3823,Z787⟩,⟨(R u82 Z999 82),(R (R Z2297 u47 47) u61 61),Z3945,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1107 82),Z2380,Z3972⟩,⟨Z353,Z1370,(R u63 (R u59 Z3030 59) 63),Z4067⟩,⟨Z637,(R u98 (R u65 Z1694 65) 98),Z3560,(R Z4141 u115 115)⟩,⟨Z813,Z2088,Z3895,Z813⟩⟩,⟨⟨Z184,Z1182,(R u34 (R u18 Z2560 18) 34),Z3996⟩,⟨(R u65 Z443 65),Z1426,(R u127 (R u125 Z3162 125) 127),Z4089⟩,⟨Z716,Z1777,Z3661,Z4159⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3914,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z275,Z1222,Z2753,Z4019⟩,⟨Z518,Z1502,Z3331,(R Z4108 u115 115)⟩,⟨(R (R Z775 u95 95) u111 111),Z1874,Z3762,(R (R Z775 u95 95) u111 111)⟩,⟨Z917,Z2233,Z3931,Z917⟩⟩,⟨⟨Z332,Z1288,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4048 u124 124)⟩,⟨Z565,(R (R Z1628 u31 31) u64 64),Z3467,Z4124⟩,⟨Z791,(R (R Z1984 u47 47) u55 55),Z3830,Z791⟩,⟨(R u82 Z1009 82),Z2329,Z3950,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1115 82),Z2474,Z3977⟩,⟨(R Z404 u104 104),(R (R Z1390 u95 95) u123 123),(R u59 Z3073 59),(R Z4073 u115 115)⟩,⟨Z648,(R u98 Z1731 98),Z3594,Z4145⟩,⟨Z817,Z2117,Z3900,Z817⟩⟩,⟨⟨(R u1 Z195 1),Z1191,(R u98 (R u82 Z2586 82) 98),Z4003⟩,⟨(R u65 Z450 65),(R Z1443 u124 124),Z3196,Z4093⟩,⟨Z722,(R Z1796 u115 115),Z3703,Z4164⟩,⟨(R u82 (R u65 Z866 65) 82),(R u59 Z2180 59),Z3918,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z287,Z1226,Z2768,(R Z4032 u124 124)⟩,⟨Z544,Z1509,Z3341,(R Z4112 u124 124)⟩,⟨Z779,Z1903,Z3774,Z779⟩,⟨Z948,Z2250,Z3935,Z948⟩⟩,⟨⟨Z336,(R u18 Z1303 18),(R u125 Z2957 125),Z4053⟩,⟨Z607,(R Z1632 u64 64),Z3495,Z4129⟩,⟨Z795,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3854,Z795⟩,⟨Z1023,Z2337,Z3956,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
