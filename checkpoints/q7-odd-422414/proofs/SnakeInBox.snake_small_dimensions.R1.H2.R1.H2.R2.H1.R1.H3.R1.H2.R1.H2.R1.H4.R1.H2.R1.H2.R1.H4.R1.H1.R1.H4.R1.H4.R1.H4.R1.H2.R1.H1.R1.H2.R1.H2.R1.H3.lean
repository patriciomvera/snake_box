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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 119859250413626) (lf 548871) (lf 548871)) (lf 123705863938201) (lf 129206509478091) (lf 1711436585663037532)) (node (node (lf 43433863553039) (lf 131956025983066) (lf 43433863553039) (lf 43433863553039)) (lf 8633913991695816810658) (lf 14832836821) (lf 3522881)) (node (lf 17044108140551) (lf 133602945179827) (lf 123709890978005) (lf 102264245534736)) (node (lf 8043618172539944263818) (lf 106115557187741) (lf 110016824881924623227781164) (lf 131951999451166))) (node (node (node (lf 9597689991) (lf 15369502784) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 15906480331) (lf 3326211)) (node (node (lf 96217938911371) (lf 16242221170) (lf 96217938911371) (lf 96217938911371)) (lf 15906218125) (lf 118211594469526) (lf 3342675)) (node (lf 118209782145171) (lf 1482901) (lf 9298154428528259072156) (lf 95667712540696)) (node (lf 8117414157133615939732) (lf 12953460897) (lf 16175136944) (lf 15033172003))) (node (node (node (lf 900812294652559497) (lf 1876163) (lf 900812294652559497) (lf 900812294652559497)) (lf 56628003282983) (lf 6510206993) (lf 3359007)) (node (lf 792713258540826760) (lf 1450033) (lf 123709622493337) (lf 3359083)) (node (lf 14563877013) (lf 1499289) (lf 958565) (lf 10940022812)) (node (lf 1318945) (lf 1876169) (lf 13724904574675183108148) (lf 13087653934))) (node (node (node (lf 7453250302387237781643) (lf 133054732320846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1908905) (lf 133605361377491) (lf 3506479)) (node (lf 10403111059) (lf 132504104607919) (lf 14832853195) (lf 3252619)) (node (lf 50031738707979) (lf 12550824091) (lf 16175145129) (lf 10603487262)) (node (lf 53330676293661) (lf 860233) (lf 2007257) (lf 113261912113206)))) (node (node (node (node (lf 1335431) (lf 12483084346) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 120410416439435) (lf 14020088509751603462204)) (node (node (lf 43432789794823) (lf 15369764960) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 1761367) (lf 3227973)) (node (lf 84023517546404981246148614) (lf 133602945163411) (lf 121510733455517) (lf 117657408552976)) (node (lf 51131384569883) (lf 106115557073053) (lf 139104396091597) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 434221) (lf 1695823) (lf 3547567)) (node (node (lf 113810124955783) (lf 16107044966) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417126) (lf 53332287234073) (lf 3473755)) (node (lf 118209782145159) (lf 3691405351) (lf 123709890961569) (lf 13087473688)) (node (lf 1302559) (lf 614467) (lf 7852679251) (lf 835619))) (node (node (node (lf 2885902347) (lf 16107724912) (lf 2885902347) (lf 2885902347)) (lf 88859811120682653817520134) (lf 7584096329) (lf 3490079)) (node (lf 1204243) (lf 26941189333009) (lf 15101272217) (lf 3539307)) (node (lf 17044376608787) (lf 12953395353) (lf 2007269) (lf 105563585773596)) (node (lf 53328528793629) (lf 1026937276964864194) (lf 134706483601589) (lf 123156980039726))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 58827026571307) (lf 8929206032956583854226) (lf 3326259)) (node (lf 14161240211) (lf 132503030833297) (lf 53332555817045) (lf 3375485)) (node (lf 102815008792731) (lf 35738222026805) (lf 59930564976683) (lf 102265185058846)) (node (lf 53330676293649) (lf 13490512009) (lf 2072811) (lf 12214640694)))) (node (node (node (node (lf 1597579) (lf 138550948364346) (lf 1597579) (lf 1597579)) (lf 7084274890716363292816) (lf 8634058124478159274122) (lf 139104664527037)) (node (node (lf 96216999387275) (lf 133055940280416) (lf 96216999387275) (lf 96216999387275)) (lf 12684992683) (lf 119311441748167) (lf 3211591)) (node (lf 87421443301511) (lf 1482805) (lf 139103322218701) (lf 9664512016)) (node (lf 86322065875085) (lf 9298023808194401697964) (lf 9298240007368016167084) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 113813011087502) (lf 3244303)) (node (node (lf 7600770206283894702214) (lf 133056611369066) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524510351) (lf 119311441764505) (lf 3375457)) (node (lf 10330573015638421454868) (lf 12282290327) (lf 15101296800) (lf 123155503644696)) (node (lf 88521357615255) (lf 1728707) (lf 7718330419) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 16913031292) (lf 10403029131) (lf 10403029131)) (lf 819747502366670982) (lf 12396716463577138528272) (lf 3309861)) (node (lf 1812127763) (lf 62125695688721) (lf 1558296054712647754) (lf 3375473)) (node (lf 50029725442067) (lf 1531963) (lf 6913024039) (lf 119857237147676)) (node (lf 35736342749201) (lf 98530627489893313900199942) (lf 942183) (lf 128654538260526))) (node (node (node (lf 112711552835723) (lf 131955757547606) (lf 112711552835723) (lf 112711552835723)) (lf 58827026554891) (lf 5704933397) (lf 3522875)) (node (lf 46731190542357) (lf 132504104607889) (lf 68725718605909) (lf 3539325)) (node (lf 102814874558603) (lf 68723570860085) (lf 1630361895557480490) (lf 113260301500446)) (node (lf 123705863954589) (lf 1044953874296258696) (lf 1990875) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 319523) (lf 761933) (lf 3195139)) (node (node (lf 113809185431687) (lf 15704342629) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 118761685926086) (lf 3211601)) (node (lf 118207768879239) (lf 7852236853) (lf 139103053652125) (lf 138548129792016)) (node (lf 103914654638221) (lf 175926223011872) (lf 132507057856689) (lf 13825761358))) (node (node (node (lf 110511187370119) (lf 15033172035) (lf 110511187370119) (lf 110511187370119)) (lf 1876141) (lf 6510207053) (lf 3277083)) (node (node (lf 88520417992845) (lf 138554706460786) (lf 88520417992845) (lf 88520417992845)) (lf 96768768688294) (lf 14564384969) (lf 3539297)) (node (lf 10268893333) (lf 1499317) (lf 1089996469384528034) (lf 131951596797976)) (node (lf 87971601793174) (lf 1679555) (lf 16309182643) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 15369617486) (lf 13624270987) (lf 13624270987)) (lf 11342766217) (lf 120410953392339) (lf 3326247)) (node (lf 5570453523) (lf 132503030849709) (lf 1558295504352788506) (lf 3506545)) (node (lf 32437673615371) (lf 1414163272302936090) (lf 62129454243913) (lf 128653330300956)) (node (lf 35736342732825) (lf 118211393151111) (lf 843831) (lf 102266795671606))) (node (node (node (lf 112711552966797) (lf 14630559834) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 14564368595) (lf 3408193)) (node (lf 117108525703317) (lf 32439284441139) (lf 68725987057741) (lf 86871082516496)) (node (lf 102815008776331) (lf 68723839311917) (lf 68727060930667) (lf 10604027934)) (node (lf 106113677910161) (lf 58829979607051) (lf 1794235) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677893777) (lf 113813212455051) (lf 1711436585663037500)) (node (node (lf 25840603750411) (lf 133055537627226) (lf 25840603750411) (lf 25840603750411)) (lf 8633859947400709554314) (lf 16443449557) (lf 3547567)) (node (lf 30238650343447) (lf 133602810945683) (lf 123709890977997) (lf 105562780467216)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 139104396091627) (lf 133051511095326))) (node (node (node (lf 11208302727) (lf 12885737536) (lf 11208302727) (lf 11208302727)) (lf 1466531) (lf 15906611405) (lf 3350935)) (node (node (lf 113810124955787) (lf 16912449637) (lf 113810124955787) (lf 113810124955787)) (lf 8707709976289488486540) (lf 1777753) (lf 3277145)) (node (lf 100615985488007) (lf 2007221) (lf 1843297) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 132506990739632) (lf 15033720928))) (node (node (node (lf 1138699) (lf 835651) (lf 1138699) (lf 1138699)) (lf 30239724199943) (lf 7583948817) (lf 3408159)) (node (lf 792721505079378060) (lf 35737416622125) (lf 14564368537) (lf 3391851)) (node (lf 14563877001) (lf 12953493657) (lf 1876195) (lf 95667980976156)) (node (lf 18144022470681) (lf 1745101) (lf 16980549875) (lf 113261375242286))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (lf 15637749897) (lf 120410953375891) (lf 3522863)) (node (lf 12013723795) (lf 132503030849681) (lf 14698569883) (lf 3449251)) (node (lf 85232590957988797898440714) (lf 12550758555) (lf 1080992018976014504) (lf 10940039198)) (node (lf 35736342700049) (lf 598025) (lf 1908953) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 128655343566906) (lf 1597575) (lf 1597575)) (lf 123705863905425) (lf 129206509461643) (lf 16980549853)) (node (node (lf 43433863667727) (lf 15033221216) (lf 43433863667727) (lf 43433863667727)) (lf 4094042157) (lf 5973401683) (lf 3260741)) (node (lf 87421443301523) (lf 6863008549520194945170) (lf 121510733389981) (lf 119856431841296)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 139104396091565) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 1504245711217672206) (lf 3383707)) (node (node (lf 113811198697607) (lf 16241279078) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899417102) (lf 12691760790363645214744) (lf 3490139)) (node (lf 6715326495144419672198) (lf 3691405335) (lf 15101296856) (lf 113259898847256)) (node (lf 1288047087694594070) (lf 680003) (lf 7852679219) (lf 1335398))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 100617059377319) (lf 6510157841) (lf 3522847)) (node (lf 1543675923) (lf 62125695688745) (lf 14564270233) (lf 3244397)) (node (lf 17044376608779) (lf 1581225) (lf 7047274595) (lf 13087506460)) (node (lf 18144022437905) (lf 1630279) (lf 16980549845) (lf 11677769774))) (node (node (node (lf 112709673787531) (lf 15369683030) (lf 112709673787531) (lf 112709673787531)) (lf 58827831877675) (lf 8929206034056095482002) (lf 3359035)) (node (lf 14161436819) (lf 106114751733905) (lf 53332555817037) (lf 3391869)) (node (lf 120407194837147) (lf 35738222026797) (lf 1630362445917470794) (lf 105563719991326)) (node (lf 88521357631641) (lf 15638143177) (lf 2072795) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 8265006124671624773784) (lf 1679437) (lf 1139544861982818492)) (node (node (lf 113809185431691) (lf 138553498501216) (lf 113809185431691) (lf 113809185431691)) (lf 11611234445) (lf 119311441748119) (lf 3162443)) (node (lf 100615985504407) (lf 3557187605) (lf 123709890863261) (lf 128652524994576)) (node (lf 103914386186389) (lf 1581121) (lf 9298226494919463764140) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482921) (lf 13893189774) (lf 3211543)) (node (node (lf 7600842263877932630150) (lf 138554169589866) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524477583) (lf 123709622509769) (lf 3408225)) (node (lf 10330573015638421454856) (lf 100617327796375) (lf 15101264032) (lf 15369175064)) (node (lf 88521357582479) (lf 1859779) (lf 7718199347) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 119860592590926) (lf 13624254603) (lf 13624254603)) (lf 7046766631) (lf 1728595) (lf 3326245)) (node (lf 3422740499) (lf 62126769446929) (lf 1558296054712647706) (lf 3408241)) (node (lf 50031738724379) (lf 33539064422427) (lf 6912794663) (lf 123155772080156)) (node (lf 53328528793617) (lf 118211393167559) (lf 942167) (lf 131953073193006))) (node (node (node (lf 95118293082253) (lf 133055269191766) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861259) (lf 7852466261) (lf 3277117)) (node (lf 46732801155093) (lf 7084346957107568115856) (lf 68725718605853) (lf 3383707)) (node (lf 120407060603019) (lf 68723570860077) (lf 15906726059) (lf 117658348077086)) (node (lf 88521357598865) (lf 1663051) (lf 1990843) (lf 133053121708086)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 352291) (lf 893005) (lf 3227907)) (node (node (lf 96217938927759) (lf 15705350250) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 118761685926038) (lf 3162451)) (node (lf 118209782161559) (lf 1482931) (lf 9298167940976811344076) (lf 85772107743256)) (node (lf 121506572181645) (lf 1441187618913386528) (lf 16175169768) (lf 14362632278))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 1876149) (lf 6510207049) (lf 3391773)) (node (lf 97317584773263) (lf 96768768688270) (lf 119311441666201) (lf 3359079)) (node (lf 10805780631) (lf 12953510041) (lf 1876069) (lf 133051108442136)) (node (lf 87971601793166) (lf 1745091) (lf 1099011914909499570) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 13825261646) (lf 11476885643) (lf 11476885643)) (lf 15637749927) (lf 133605092925651) (lf 3359023)) (node (lf 10403094675) (lf 97318524493969) (lf 121510733439179) (lf 3539313)) (node (lf 50029859659787) (lf 1414162721943142426) (lf 62129454243881) (lf 131951865233436)) (node (lf 53328528777241) (lf 927851487757353094) (lf 712759) (lf 105565330604086))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 14832804051) (lf 3440961)) (node (lf 954862087250813074) (lf 32439284424723) (lf 53332555702301) (lf 10939924496)) (node (lf 120407194820747) (lf 68723839311901) (lf 62129722712141) (lf 15369224222)) (node (lf 123705863954577) (lf 99739700883462732043010058) (lf 1135040162709586106) (lf 13087752250))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 123705863938193) (lf 120410282221707) (lf 1711436585662906428)) (node (node (lf 43432789794827) (lf 138553095848026) (lf 43432789794827) (lf 43432789794827)) (lf 8633913990596238000266) (lf 16443482325) (lf 3178821)) (node (lf 47830836387863) (lf 102816619585683) (lf 139103322218715) (lf 13087408144)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 132507057873101) (lf 138549069316126))) (node (node (node (lf 13355786375) (lf 128655746220096) (lf 13355786375) (lf 13355786375)) (lf 1859747) (lf 14832738445) (lf 3482023)) (node (node (lf 113811198697611) (lf 16913309820) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 53332287348761) (lf 3359067)) (node (lf 118208171532423) (lf 1499191) (lf 6510321753) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 1597507) (lf 1990771) (lf 1335397))) (node (node (node (lf 1006739467) (lf 1597542) (lf 1006739467) (lf 1006739467)) (lf 56628540203047) (lf 7584096333) (lf 3440927)) (node (lf 792721505079378056) (lf 26941189365777) (lf 15101272265) (lf 3457387)) (node (lf 7969714099905612644488) (lf 1581237) (lf 1908965) (lf 100066027552796)) (node (lf 18144022470673) (lf 1876173) (lf 16443662549) (lf 117659421818926))) (node (node (node (lf 9887797121270329483274) (lf 119861129461846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1400875) (lf 133605092909203) (lf 3277107)) (node (lf 14161207443) (lf 106114751766673) (lf 990912328639266970) (lf 3187075)) (node (lf 87421711769747) (lf 846779546229620890) (lf 1925227) (lf 95668115193886)) (node (lf 53328528744465) (lf 14564270279) (lf 16376463576) (lf 119858981978166)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 123708011454617) (lf 8634058124478226456770) (lf 16980549821)) (node (node (lf 81605370723237347941498886) (lf 128657893703776) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 5973401623) (lf 3293509)) (node (lf 100615582834835) (lf 8929043885775664726162) (lf 139103322218709) (lf 123154966773776)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 132507057627309) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 13825065027) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 113813078204559) (lf 3211529)) (node (node (lf 113811198828687) (lf 16912449638) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899384334) (lf 123709622509781) (lf 3539291)) (node (lf 7895918115861830975622) (lf 12282388647) (lf 123709823844512) (lf 117657945423896)) (node (lf 1288047087694594062) (lf 1630403) (lf 64329148424243) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 100617059360903) (lf 7583899665) (lf 3178789)) (node (lf 1812111379) (lf 35737416622097) (lf 8265118743802991411352) (lf 3309933)) (node (lf 32437673631771) (lf 1581209) (lf 7047274535) (lf 113260167282716)) (node (lf 35736342749209) (lf 43435608825863) (lf 16980549813) (lf 15369355310))) (node (node (node (lf 95118293049483) (lf 14362132566) (lf 95118293049483) (lf 95118293049483)) (lf 32438747488267) (lf 5973385299) (lf 3391803)) (node (lf 7748434236364146507923) (lf 132504104607913) (lf 68725987057755) (lf 3416479)) (node (lf 102814874558611) (lf 35738222026781) (lf 1630362445917470762) (lf 10603749406)) (node (lf 88521357631633) (lf 14564270217) (lf 2072763) (lf 12214648886)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 8265006124671624741008) (lf 630859) (lf 3162371)) (node (node (lf 87420906365063) (lf 835685) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 119311441649815) (lf 3359055)) (node (lf 118208171548823) (lf 7852171315) (lf 139103322218653) (lf 131951059927056)) (node (lf 121506572230805) (lf 1441187618913386528) (lf 1974385) (lf 1335363))) (node (node (node (lf 9740205152083120300038) (lf 14630469699) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876137) (lf 13893157006) (lf 3424537)) (node (node (lf 1187857) (lf 133057014022256) (lf 1187857) (lf 1187857)) (lf 96218744414351) (lf 15101272279) (lf 3490145)) (node (lf 10330573015638421438472) (lf 100617260679318) (lf 123709823844512) (lf 10201382936)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 16443662547) (lf 16912449571))) (node (node (node (lf 10403045515) (lf 123159127523406) (lf 10403045515) (lf 10403045515)) (lf 11879653543) (lf 50033483997203) (lf 3162407)) (node (lf 5570224147) (lf 106114751783085) (lf 1558296054712582170) (lf 3457393)) (node (lf 32437673615379) (lf 1414163272303001642) (lf 13208337187768711561254) (lf 15369207836)) (node (lf 53330676293663) (lf 113812943986823) (lf 942135) (lf 133052584837166))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 6241820693) (lf 3350935)) (node (lf 86321931657363) (lf 8855301943827363070096) (lf 68725987057749) (lf 83572547584016)) (node (lf 102815008776339) (lf 68723570860061) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 106113677910169) (lf 58829979623499) (lf 1925339) (lf 138550679928886)))) (node (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 630797) (lf 3260675)) (node (node (lf 113810124972175) (lf 16108003440) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 972895731106496662) (lf 3277139)) (node (lf 100615985488019) (lf 12685058227) (lf 9298167940976811344028) (lf 86871619387416)) (node (lf 6936696433977169445004) (lf 175926222913568) (lf 132506990739632) (lf 14630469667))) (node (node (node (lf 110511187435657) (lf 1876035) (lf 110511187435657) (lf 110511187435657)) (lf 1026919682631073954) (lf 5302198289) (lf 3490077)) (node (lf 6493974569610265067656) (lf 96768768655502) (lf 14564384921) (lf 3178857)) (node (lf 14563877015) (lf 1581239) (lf 860261) (lf 138548666662936)) (node (lf 87971601760398) (lf 1679561) (lf 2007157) (lf 105564793733166))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 1450153) (lf 118211795902611) (lf 3408175)) (node (lf 12013707411) (lf 132503030849705) (lf 14832853203) (lf 3309941)) (node (lf 50031738740763) (lf 12685107379) (lf 13282128667113555558440) (lf 133051376877596)) (node (lf 35736342732817) (lf 963880284776317062) (lf 16443580633) (lf 12214362166))) (node (node (node (lf 25840603766799) (lf 14630568026) (lf 25840603766799) (lf 25840603766799)) (lf 102816082649227) (lf 16443416787) (lf 3473729)) (node (lf 1237015) (lf 92487031301390908245950482) (lf 68725987057693) (lf 95667175669776)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 62129722712109) (lf 10604036126)) (node (lf 123708011454623) (lf 99740291179273090748661770) (lf 2072701) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 129207314800843) (lf 1711436585126035516)) (node (node (lf 25840603750407) (lf 15033213024) (lf 25840603750407) (lf 25840603750407)) (lf 1417261) (lf 14832803989) (lf 3195205)) (node (lf 47830836371463) (lf 133603213631667) (lf 123709890977949) (lf 113259361976336)) (node (lf 1286173) (lf 106115557138589) (lf 132507057873069) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 434217) (lf 1062970472097464460) (lf 3514795)) (node (node (lf 96217938911367) (lf 15704342630) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349391) (lf 53332287332377) (lf 3391835)) (node (lf 118209782210711) (lf 30239992635415) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 581699) (lf 7852679267) (lf 1876131))) (node (node (node (lf 1812062219) (lf 15705071722) (lf 1812062219) (lf 1812062219)) (lf 56628003266567) (lf 6510190609) (lf 3473695)) (node (lf 792721505079361672) (lf 35737416622121) (lf 123709622395033) (lf 3506539)) (node (lf 1269787) (lf 1482905) (lf 1941733) (lf 102265050841116)) (node (lf 35736342749213) (lf 1876181) (lf 16443662517) (lf 119858445107246))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 32438747504683) (lf 8043744303020015894674) (lf 3309875)) (node (lf 12013756563) (lf 132504104607917) (lf 1810525) (lf 3219847)) (node (lf 87421711769739) (lf 1548349) (lf 59930565173291) (lf 100066161770526)) (node (lf 53330676293657) (lf 15638012103) (lf 2072819) (lf 123157516910646)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 123708011454609) (lf 8634058123378647646346) (lf 16980484317)) (node (node (lf 87420906365067) (lf 131956428636256) (lf 87420906365067) (lf 87420906365067)) (lf 11879686315) (lf 5839151127) (lf 3342661)) (node (lf 118207768879251) (lf 8929061900174174208146) (lf 123709890928797) (lf 15369109520)) (node (lf 121506840682651) (lf 139100905906333) (lf 139104127393965) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 13826023502) (lf 13355901063) (lf 13355901063)) (lf 1482915) (lf 13893189830) (lf 3326221)) (node (node (lf 6420178585566483398790) (lf 131957099724906) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360112928808026126) (lf 14564384981) (lf 3318163)) (node (lf 1253401) (lf 12282388631) (lf 123709823844512) (lf 119856968712216)) (node (lf 1288047087694561294) (lf 1663171) (lf 7718330451) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (lf 783718705347707014) (lf 7584096273) (lf 3260709)) (node (lf 3422724115) (lf 62126769446959) (lf 1794139) (lf 3285391)) (node (lf 50029859676187) (lf 864791196094234776) (lf 6913024071) (lf 117658213859356)) (node (lf 53328528793625) (lf 56630151012359) (lf 9298262528114529304756) (lf 11677777966))) (node (node (node (lf 112710479093899) (lf 128657222615126) (lf 112710479093899) (lf 112710479093899)) (lf 58827831894059) (lf 7852433491) (lf 3506491)) (node (lf 15944596496403) (lf 132503030800529) (lf 53332555816989) (lf 3506557)) (node (lf 120407060603027) (lf 68723839311931) (lf 1630362445917274154) (lf 13087522846)) (node (lf 106113677910173) (lf 15638012041) (lf 1990891) (lf 128655075131446)))) (node (node (node (node (lf 873787397950750854) (lf 113262583201856) (lf 873787397950750854) (lf 873787397950750854)) (lf 8265006124671490523280) (lf 7315497035) (lf 3187075)) (node (node (lf 96216999387271) (lf 1876070) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 118211661586583) (lf 3457359)) (node (lf 100615582834823) (lf 4094074901) (lf 139103053717661) (lf 133050571571216)) (node (lf 121506572230797) (lf 175926223011888) (lf 1657386792527921200) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 14631329882) (lf 84122371432583) (lf 84122371432583)) (lf 1482925) (lf 113813011087502) (lf 3244315)) (node (node (lf 3288473613) (lf 138554572243056) (lf 3288473613) (lf 3288473613)) (lf 792729753094504590) (lf 123709622509721) (lf 3514795)) (node (lf 84122774184073) (lf 12282405017) (lf 1053967672365564066) (lf 128653061865496)) (node (lf 720663361889681550) (lf 1646787) (lf 134706483585203) (lf 16912769148))) (node (node (node (lf 11476787339) (lf 13825253454) (lf 11476787339) (lf 11476787339)) (lf 1384615) (lf 102158438002440724053245970) (lf 3309863)) (node (lf 3422773267) (lf 97318524526737) (lf 12765561280206010400794) (lf 3482023)) (node (lf 50029859659795) (lf 1414163272303001626) (lf 1908841) (lf 10469818396)) (node (lf 18143888220177) (lf 118210990497927) (lf 843863) (lf 138550143057966))) (node (node (node (lf 112711552868493) (lf 123159932829786) (lf 112711552868493) (lf 112711552868493)) (lf 96218878664843) (lf 7852433429) (lf 3375425)) (node (lf 99516339658901) (lf 1466419) (lf 53332555767837) (lf 85771570872336)) (node (lf 120407194820755) (lf 68723839311925) (lf 1941613) (lf 123155906297886)) (node (lf 123705863954585) (lf 58829979639883) (lf 1925307) (lf 105565599039546)))) (node (node (node (node (lf 2617434119) (lf 12885729344) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 14832738507) (lf 3293443)) (node (node (lf 113811198713999) (lf 16241279077) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 118761685827734) (lf 3293523)) (node (lf 118208171532435) (lf 1548469) (lf 9298167940976811278492) (lf 10939990040)) (node (lf 8117288054694580748428) (lf 1441187618913386528) (lf 16175169712) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 1597541) (lf 900812294652502150) (lf 900812294652502150)) (lf 30239724216359) (lf 7584096335) (lf 3522845)) (node (lf 720655664502898824) (lf 96218677297294) (lf 15101272277) (lf 3211625)) (node (lf 10268876937) (lf 1499305) (lf 893029) (lf 86871887822876)) (node (lf 87421510402190) (lf 1745097) (lf 68727329415253) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 1384585) (lf 133604958691475) (lf 3457327)) (node (lf 14161191059) (lf 106114751783057) (lf 121510733439131) (lf 3342709)) (node (lf 50031738707987) (lf 12550824107) (lf 16175145161) (lf 138548935098396)) (node (lf 53328528777233) (lf 729161) (lf 2007273) (lf 13087719478))) (node (node (node (lf 43432789811215) (lf 128657491050586) (lf 43432789811215) (lf 43432789811215)) (lf 129205167055019) (lf 14295916693) (lf 3506497)) (node (lf 17044108140563) (lf 102816619602099) (lf 68725718556701) (lf 100065222246416)) (node (lf 8043618172539944263826) (lf 106115557187757) (lf 110016382146554406048989228) (lf 128653464518686)) (node (lf 88521223381137) (lf 120410416455883) (lf 68726792364093) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef245dc4610931 0x1c0a45ec2d105a6 0x22f645e86fd059e 0x190235dc6f30d75) (w 0x230633b88bf8de6 0x19da461c0570865 0x23041cd48c58de6 0x23260ae81aa918f)) (q (w 0x10ca465c057015d 0x18a434048cd813e 0xe74313867e8d03 0x9c21a48cf8c92) (w 0x234e0ae880291a3 0x196a46ac4bb0791 0x57440448d78de6 0x22fc35848d990fa))) (q (q (w 0x19ae379866a91b7 0x22a446ec44f0e21 0x1e0422786f891bf 0x196e462865a91c3) (w 0x10d2368c6f30da1 0x100c1e448e380b2 0x239e02a843291cb 0x192a474c4010865)) (q (w 0x26421a464b8c52 0x9fe13f82be91d7 0xe72476c0290869 0x1b5c32348ef859e) (w 0x113c38148f18cbe 0x23d60ae81ac91e7 0x9bc15548f783aa 0x7540e8870c91f3)))) (q (q (q (w 0x23f60fd81bc91f7 0x10ba47fc127037d 0xdbc1cb49018806 0x8e011803e9207) (w 0x6b2482c031049d 0x40c0d7490791e2 0xc6c1854909839e 0x242e33586768617)) (q (w 0x7541b7839906aa 0x243e2c1859a921b 0x24461cd88c1035d 0x14ca489c4c70a65) (w 0x4540de49158992 0x246608a81b8922f 0x6ea48dc7650f8a 0x1e6c00b491d815a))) (q (q (w 0x18ac374491f9066 0x1ad635b86b49243 0x1b5c34b49238cfe 0x190649086408d2f) (w 0x248637586ed0cf1 0x1ac4492c6f30d49 0x24a6313866e924f 0x190c495c6ed0cd9)) (q (w 0x24a649486aa925b 0x1e7e41b879f002d 0x5a41bc9250dd1 0x5a497c7b710a2) (w 0x5a3c9c8150f26 0x5a3d1c7a31076 0x59c3c7c7fb0f1e 0x14341e4493182ca))))) (q (q (q (q (w 0x12c446a49338a22 0x235628285308963 0xab432fc6250cbd 0x340bf49358cfa) (w 0x1e9c00b417f8302 0x1e2c00b41818792 0x18a4331478b8fbe 0x1bae37686ea8cc7)) (q (w 0x6ea313c6270c91 0x1e6c11e46498146 0x1a141da479b90d6 0x22943db823c8f4f) (w 0x8ac31186528f6f 0x194e05081ba8c47 0x5d4452c10b0371 0x24e6491839a926f))) (q (q (w 0x1e4a49dc4630935 0x88c19a493d8146 0x2840df493f843e 0x205a4a1c1791283) (w 0xec4250493d927a 0x2b40df4945875a 0x25260bb81b8928f 0x1ac434ac6f30d29)) (q (w 0x253637686a69297 0x191a4a7c5c30bc9 0x16242cf49518d2e 0x255617383a292a7) (w 0x16405749578716 0xf724acc435085e 0x5fc030495b875a 0x10ca0bfc41f0a06)))) (q (q (q (w 0xf7421a495d8806 0xdb43af495f814a 0xdb43ab496186de 0xdb440749639012) (w 0xdec3eb49658eba 0x233c0d749678e86 0x1e1c3e0801692d3 0x251449f801692d7)) (q (w 0x20bc3cc8016927f 0x25b613e82ba8f33 0x25be15688f1035d 0x25c628c838f0349) (w 0x93a4b9c45d0935 0x1744439424f843e 0x5343ab49758bae 0x16824bbc8090efa))) (q (q (w 0x189436a497987d6 0x224c279887692f7 0x1bcc360497d8ea6 0xdd413783588de7) (w 0x165c36886c092ff 0x15dc2cf46d18ada 0x260e13085a09303 0x6e24c2c3d90869)) (q (w 0x262608a898783d6 0xbca360c8c50d81 0x113c385498b84ba 0xeb41d7842e931b) (w 0x26464908398931f 0x5a1f8c26107e1 0x164a4c9c125023e 0xbc21a49958a8e)))))) (q (q (q (q (q (w 0xe644858356932f 0x266e37286149333 0x267611580030c9a 0x167a4cfc26904e2) (w 0x9bc15749a18582 0xaac32d839a9347 0x185c30a8002934b 0x185e20484328c2b)) (q (w 0x1e8a4d3c0310869 0x242c1cd49a982ee 0x26b614782849357 0x19b633686ed0cb9) (w 0xd624d7c90b0731 0x18a4338490b9216 0x19c62bb86068c53 0x14e611285430a71))) (q (q (w 0x6f24d8c66b0dd1 0x113c42f49b38152 0x1b54312867c936b 0x1b5622787808c4b) (w 0x1b124dbc3d3085d 0x95415d49b98dae 0x26ee137856e84ab 0x1a6a361c6ed0d85)) (q (w 0x1a4a34dc6850dca 0xfec34286938dca 0xfb406343fb876a 0x1f4c1668714937b) (w 0x270615282cf137f 0x181a4dfc8bd137d 0x12b41e449c38af2 0x2716250849b07a6)))) (q (q (q (w 0x271e25983d3093d 0x272623c847b0a55 0x272e4e389c50792 0xf224e6c257049d) (w 0x140c1e449cf87a6 0x274e1ba874893a3 0x275601680310941 0x10ca4ebc4810791)) (q (w 0x2a449e49d9815a 0x8dc17a493d902e 0x12b425983c893b7 0x277e1ec84a093bb) (w 0x26824f0c4c50791 0x9bc3fb49e38aee 0x279e23d83c893cb 0xc8e2f283230b9d))) (q (q (w 0x158a4f4c50113a1 0xbd24f5c5e504c2 0xaf415f827704ba 0x27b6051843485eb) (w 0xcd24f7c0ad086d 0x6e407389f1939a 0x1c7c00b49f3823a 0x12d4299471f8e52)) (q (w 0x27de18f83a293eb 0x18ae31586e90c0d 0xed4001899b0d09 0xbe417d899c8d0b) (w 0x17942a4832285f3 0x266e04781ba85f7 0x27e638584431101 0x27ee43281530e9d))))) (q (q (q (q (w 0x27f604781fb0375 0x149a29bc5430a6d 0xf0c28f45439272 0xc1c19a451d8a3a) (w 0x147e230849a860f 0x179249cc1f7126d 0xf9424d426184c2 0x1f437f49ff8942)) (q (w 0xb7c15d4a018f72 0x281646d85269407 0x190a503c1050355 0x24b40d64a098dda) (w 0x24b649683589417 0x126a506c14d140e 0xdec1cc4a0f896a 0x164e21185929423))) (q (q (w 0x18ae268862b0d49 0x97c01283e9007d 0x1a9e50486a687d3 0x28260ae84d51192) (w 0x130626384c10791 0x135225fc4bf13c1 0x164a4f0c3f7029e 0x284e2d0859b0536)) (q (w 0x1b1636286d70d51 0x25e42ce858d0791 0x28560a681aa8daf 0x285e37a81c50e35) (w 0x31c0618021007d 0x286627684d48043 0x239a12ac255057d 0x249c29348e780ba)))) (q (q (q (w 0x6f250ec4d31437 0x7cc0da4a1f83e6 0x59c3a141b5811e 0x28860e781db0eca) (w 0x1f12511c5d90f71 0x73c3904a258bae 0x1a3e34783b4944f 0x181a514c0a3037d)) (q (w 0x28b61cc8a2b9242 0x10ca517c36f03ce 0x12142954a318126 0x82c29944838906) (w 0x236e46d81aa9467 0x28d635c86811421 0x28de24c802f0935 0x28e63e285d70f9d))) (q (q (w 0x28ee219802b085d 0x14c251ec37506ad 0xf6c24c4a3f8382 0x28ec1ee4a41946e) (w 0x12d44f543dd885e 0x291625a852a9487 0xed2523c4230a55 0x11141da46898d12)) (q (w 0x1d92345c6cf0d16 0x264c0878a27944e 0x1e1e3e08787002e 0xf724c9c15d06b5) (w 0x1352524c3c90802 0x1a341da4a4b82ba 0x293625a8a408d1b 0x1aaa34dc69b0769))))))) (q (q (q (q (q (q (w 0x231435246ab8d6e 0x231651a85268d4b 0x181251ac14709a5 0x1fc0d64a4f9362) (w 0x14e61d9853894a3 0x14da011c2590045 0x88c1874225844a 0xc3e1d8846684b3)) (q (w 0xc32233c5490b9d 0xec4234430d8446 0xa06110828088d3 0xa0a142c2210509) (w 0xec423542838442 0x94610f825088d7 0x103a1edc3ad07b5 0xebc206440f875e))) (q (q (w 0x10461d78410881b 0x164229bc5450ac5 0x88c18545638a8e 0x16461c989be8617) (w 0x24122e7c2211359 0xea41fe4905843e 0x157629e855c87fb 0xbf22e0c5410b81)) (q (w 0x14fc2c042fd843a 0x15fe29f857e8b03 0x92222bc3ab08ad 0xe9c1e842498432) (w 0x25c603c897087a3 0x257a0bfc51302fd 0x25144e2495f8022 0x86e10d899e935b)))) (q (q (q (w 0xbd24cfc9451395 0x187c00142f58142 0x188631080028c3f 0xa30cc6190005) (w 0x1874001461b8c36 0x1876326822a8007 0x8aa326c64f0455 0x1a1c1da422b8ca2)) (q (w 0x18ee376863a876b 0x18f231ac6e30c69 0x1a0c31f463d8d6e 0x193e37286548c7f) (w 0xed230cc6e70c31 0x1b8430d43b58dce 0x194637086888c37 0x1932001c6cf0005))) (q (q (w 0x1abc34f464d8d9e 0x187e357861e8cab 0x18ba341c6af0d19 0x19d432c462f8cea) (w 0x19a633a86688cb3 0x5a310c6750c41 0x8bc00b421f843e 0x8861108016845f)) (q (w 0x5a111c223002d 0x1e5400b422d845a 0x1a1e3d280168ceb 0x5a344c763002d) (w 0x1ecc00b468d8f56 0x1abe3d780168d3f 0x5a35bc741002d 0x1bec00b46cf8f5a))))) (q (q (q (q (w 0x26004823c802f 0x8f2007c00f0479 0x1e5c11e40138026 0xece1d98224847b) (w 0x1a1a1d2c3a50ce9 0x210411e4675907e 0x1a1e3b78688847b 0x1a7a344c8450d19)) (q (w 0x2124357468d909a 0x1abe3a586b68d3f 0x5a35bc8470d9d 0x10940bf40178e0a) (w 0x1b3e002895e82ff 0x28f2370c1c31419 0xcbc18546e382a6 0x12b424d830b81c6))) (q (q (w 0x16ec3e683c91472 0x17bc3e082250be6 0x1f043e683c90906 0x1f043e683c91392) (w 0x12b64d886028907 0xcd2372c02b07b5 0x2411146e78052 0xdb41cc46ed801e)) (q (w 0x134c0a987428df7 0x1ef23a0c4e70a26 0xe8437183751356 0x144c2cf87430582) (w 0x27ac0e0852b0846 0x28923b1c7cd0a66 0x1eec3b18795896a 0x179c2f982f70fae)))) (q (q (q (w 0x1f0411287cf0b76 0x1d8e2f787c70906 0xd6426b85690c0d 0x19e433589250dd6) (w 0x54c3de839b0cee 0x1eec16083a106ea 0x1d0c3eb85f30b3e 0x139c21185131266)) (q (w 0x14cc4f581c10a56 0x1f4424187c10f9a 0x1d8c3ca84530bde 0x167a26bc7c70f9e) (w 0x1e5e1d087638846 0xbf422b86550ccd 0x1d042ec85d708e2 0x1b8c18980cf124a))) (q (q (w 0x1ba431f86290316 0x54c1ba86050de2 0x1f1c27385130e86 0x1694299852b0382) (w 0x1f5c2de84830f9e 0x17cc3dd84d70b86 0x27c2067c7cf0f2a 0x15ba189c00701ca)) (q (w 0x15a4304447186a6 0x2534375835909aa 0x1a9c0d644d79256 0x1f3c5228a248c13) (w 0x120c06785030cab 0x10ac4a881ac819f 0x1ec0a381ba8907 0x164207474189aa)))))) (q (q (q (q (q (w 0x26523cac435085e 0x1e962cd85a10536 0x188a3d5c6a709b1 0xfcc21947ad86f2) (w 0x181c41b84d48f5f 0x1ece1ba84f302a6 0x278241fc3890745 0x394187484789e6)) (q (w 0x144c102853092bf 0x26fe160839a9357 0x25aa4e2ca0b06b1 0x272e00780130012) (w 0x25aa505c0070305 0x283625081210252 0x181251ec3670745 0x20dc2694a538dd6))) (q (q (w 0x295e35384d294ab 0xb0452cc9810c0d 0x29762e887ce94b7 0x29860678a5f8faa) (w 0xdd40a98a550c09 0x298e34b842a94ab 0xe7e3788681073d 0x164002895b0869)) (q (w 0xf74533c40f14cb 0x29ae460839894d3 0x6ac3b24a6d8356 0x15fc34186cc94df) (w 0x29ce04a81bc94e3 0x180a52ac4f314a9 0x293c3714a758dd6 0x293e27985b30b52)))) (q (q (q (w 0x134a53bc4530935 0xc4a53cc14f09e6 0x29ee234831381d6 0x69c0d180db01f5) (w 0x29f601584a081b7 0x15ae2b582890b01 0x115a2c0c7cd1395 0x45424d469b8d36)) (q (w 0x145c28c83c89397 0x127c37281bc8a2f 0x1b960f383988a33 0x11a253fc5790c01) (w 0x2a0624f849901ca 0xe8a541c45309a5 0x80c1d14a8585e2 0x49408c8a26950f))) (q (q (w 0x248c29347878f0e 0x243e1f5890e944f 0xf2252bca570355 0x1bf2544c50b0a12) (w 0x1e1c390808f03ca 0x1d940dc891b0376 0x96248dc1c10f8a 0xf22545c3350636)) (q (w 0x12bc1e44a8d8abe 0x130c1e44a8f8972 0x121419144c38996 0xefc2af83228997) (w 0x2a4e1b783989523 0x168254ac36f0735 0x161c2c08a9784ba 0xc1419a45878b36))))) (q (q (q (q (w 0x2a6e14782f29533 0x14aa54ec3bf14c1 0x107c5224a9f89ce 0x14dc11984669543) (w 0x3f40938a6e9547 0x2a961b7854294df 0x1bf2553c5ef14bd 0x2aa6220859f05d2)) (q (w 0x2aa2555c9910c09 0x79c5524aa98b1a 0x2abe19e87bc955b 0x16843dd82c1155a) (w 0x17643dc8a5f0be6 0x13b425e87210f9e 0x2ab621f87d30946 0x2ab2558c2e90b45))) (q (q (w 0x1f243eb8a390bc6 0x2ace2f38a5e955b 0x2aa41e44aad955a 0x1f343e08a4108b6) (w 0x1ee419c85810852 0x15842af87cf0bb2 0x160652f843f0fa6 0x2aac1b785f30f75)) (q (w 0xcf439087bd03ce 0x1f3c2ec87b90682 0x13b452f85e50b7a 0x179c51c87d70b02) (w 0x16063e48a5f155a 0x297a554c1030355 0x1604556c7c70be2 0x2ad61f38a408b03)))) (q (q (q (w 0x291429982050a41 0x1f1c45d8a24956f 0x1bf455b8a249573 0xef454e84cf0886) (w 0x160406787cf098a 0xf9c2628ab914be 0x297c2c080cf0f9e 0x1ef44b38aaa944b)) (q (w 0x14cc0e08205041e 0x16f43eb84430dfa 0x33c2628a250bca 0x1e924b3ca5f0b02) (w 0x157c2f285c70b0e 0x13141de89670fa6 0x2a7c2c08a5f019e 0x160452f80cf098a))) (q (q (w 0x10ba2c0ca5f0bce 0x7b40dd45878802 0x1d943a18967813a 0x1d0e0a3815d02a6) (w 0x6f2512c3f3085d 0x1bf4510809d0f0e 0x73c0f287651236 0xf941ee47878382)) (q (w 0x12243c3491b885e 0xf64468849e8f0f 0xefc2e589ea91a3 0x264049896a9443) (w 0x1e9c34983fc956f 0xefc1e98a8087fb 0x176419e87b88d27 0x1eec1b787bd0f9e)))))))) (q (q (q (q (q (q (q (w 0x1acc37586070be6 0x2aba3dec7d10af2 0x2abe2f987bb06de 0x17023dec7bd0fad) (w 0x1c8236ec6830dba 0x288c55cc7870682 0x28e42c087c30f9e 0x1f2455387bd0a4e)) (q (w 0x297c2f387d314be 0x2a9e20f89d68f7b 0x134a55dc64b1191 0x24945378abd94ee) (w 0x181c37886e90c96 0x113c37e8aaf0e86 0x175c3dc87c51572 0x1eec2c087c30bb2))) (q (q (w 0x15e42f887c70be6 0x128c3e985ef0fa2 0x1b723a1c7cf0fae 0x10ca18cc31908e6) (w 0x48424d440b8816 0x1802537c4650fa7 0x1f2218cc6070632 0x179c3de8a5f0e86)) (q (w 0x10842cd474394be 0x24064808a0c8f7b 0x1ec05188f50ec9 0x16ea506c4030866) (w 0x25ac557c3090bc2 0x1f34547890107b2 0x289426849018f82 0x283448084530922)))) (q (q (q (w 0x17c42f787c7044a 0x1eec3e087cd151e 0x1f3c2ec87b90be6 0x1ae4358864b124a) (w 0x12f439087870a4e 0x1f2451c85810f86 0xcbc2dd472194be 0x1e1e22d85c50936)) (q (w 0x24061e4855f0f49 0x1d940e98a0511e9 0x1ec04980a30dfa 0x100c2f884330f8e) (w 0x1e1c48088d112d6 0x17cc3dd85ef044a 0x1f042ec87b914de 0x1c843e787c90f9a))) (q (q (w 0x16043e18a5f0e86 0x2836232849a8e43 0xd6a390c7211471 0x1a6c18c80d90ad2) (w 0x134c26a846d07be 0x190c495894d0dd6 0x1d940e9815d11ea 0x1ec04980a30dfa)) (q (w 0x104c2f884330f8e 0x25ac3dd89010806 0x1f3453785f30f0e 0x12242d287bf0f96) (w 0x17bc3e887c1044a 0x1f0c25188d10fae 0x28e43e78a230b02 0x1d0c52f87c90e42))))) (q (q (q (q (w 0x1e52112ca5f0bce 0x6ea37ec3bd07a6 0x1ef43d2472191ce 0x1d960f783a28e87) (w 0x17bc3ca83e70f49 0x279a3c3c3bd0be2 0x10b427247bb883e 0x13b455647bd8942)) (q (w 0x8963e482250fae 0x8923dfc47908d1 0xf5421a42259566 0x14cc4d584be87ab) (w 0x89410287c10f9a 0xf4c23284988f8f 0x174c25a87c48f93 0x195411247cb844a))) (q (q (w 0x1f4608e81b88f9f 0x1f343ebc4bf0a65 0x8943e785130f82 0x174c34987c492d7) (w 0x23444ac49e78b4a 0x14a40f88a3907a6 0x8943e78a6112d6 0x14a63e385810f86)) (q (w 0x14aa3e3c92906b1 0x14a454e8521098a 0x29743ea80cf077a 0x29743ea85f1044a) (w 0x1f2e3e587d48a53 0xef41f2890f0f29 0x14ac4f389328f9f 0x16043e187d50f96)))) (q (q (q (w 0x89429487c10f9a 0x19522c0c5290bce 0x89429485810a0a 0x14c42628932844b) (w 0x108c2cd45298a66 0x44c0de45818792 0x1f0604e81bc8cab 0x87a3e1c15309a5)) (q (w 0x6fa3e5c02d01ca 0x11043f047cd824a 0x25ae1ec849e921f 0x1bfa4f3c44f0fcd) (w 0x13b45524a23889e 0x297621f87e09473 0x1bfa52fc1650f15 0x1f9a530c7e10886))) (q (q (w 0x113c3f84a9d8882 0x1fc421f87e6954b 0x231627e88c4955b 0xe6a559c4410dfd) (w 0x99415d4ab986da 0x297652e87f0957f 0x2a5252fc16714bd 0x288c3f84ac19456)) (q (w 0x2b160f68ab29587 0x2b1e0aa81590c41 0x1872564c3770731 0x2a5230ec2c3058e) (w 0x187a565c36f1216 0xf22566c15702b6 0x14ac567c5130a1e 0xb0c163822a95a3)))))) (q (q (q (q (q (w 0x4c007878a95a7 0x27c5114ad58fd6 0x13bc50e47b98f72 0x2b560048ad495af) (w 0xc3a56cc2d90575 0x94415f4adb88f2 0x14c43f3425584aa 0x274624089d095bb)) (q (w 0x173e15e85cf057d 0x6ea56fc3030b75 0x2a7437f4ae183e2 0x257e23c895e953b) (w 0x249e293892709a1 0x2b8e0bc81750f15 0x20fa56ac7eb15a9 0xe1c56a483f85ca))) (q (q (w 0xfbc01043878712 0x942572c0c704c6 0xac24f425b84b6 0x7f44f34ae7837a) (w 0x25fa4f3c1f90dfe 0xd2456a4ae982a6 0x53c0d64aeb8686 0x50c12f804095db)) (q (w 0x25fc4d889c28083 0x264218414386ea 0xf64475497f87b2 0x132e26585e491d7) (w 0xc8e1918aa313d5 0x1b5637c86d50eed 0x26c624c87cb093d 0x1792551c2d90b3d)))) (q (q (q (w 0x242c1cd4aef951e 0x2bce3df849e95e3 0x173a071c0e30445 0x252257ac2bf00b6) (w 0xf941ed4949823e 0x2be6250849b15ef 0x110c3864afb88c6 0x88410f82be95fb)) (q (w 0xeb41d789ee95ff 0x2c06056898493df 0x2c0e092811f0f3d 0xe6a582c1250379) (w 0x127a583c36d03ba 0x2c261ec89df08f2 0x6e24d4c17b1351 0x47c38f4b0b823e))) (q (q (w 0x5ec0dd4b0d8e5a 0x27364e68a8a961f 0x2672588caf30941 0x50a4cec2470482) (w 0x196c1544b1389fa 0xfac1f3849e8cb7 0x126c0158af6962b 0xa45454af78942)) (q (w 0x120424d4b17939a 0xb3454a4b1988ba 0x48c08e891e9637 0x1e941f38434963b) (w 0x278e4f1839a8f4b 0x256a58fc41f081d 0x59c0dd4b2187ca 0x544077818a9647))))) (q (q (q (q (w 0x5462af859a81df 0x205a592c4430e01 0x2ca640e8b27887e 0x2cae43885d71151) (w 0x2cb6040808b0df1 0x2cb43b8807d0e0d 0x2cbe2ec885a965b 0x17644454b318fc2)) (q (w 0x2bf442a4b338fce 0x1fc42ec88a8966b 0x2ce621f8826966f 0x208c59dc5d90fb5) (w 0x2cfe54e87e0967b 0x209a5a0c5d70fd9 0x74c3814b299652 0x1dda5a1c81d0ed6))) (q (q (w 0x225a5a2c771087e 0x2d263f58b478bb2 0x149a556caad0fc1 0x2d143c04b4b89fa) (w 0x1d9c2ec877c968b 0x2d3e2eb8866969b 0x2d4640b808b0ed5 0x228400780090d19)) (q (w 0x3c004878e96a7 0x29c0de4b55900e 0x87c15c4b578222 0x8f400780090442) (w 0x2d6e220870096b3 0xc325aac01316a9 0x1ff2186c3650be6 0x4c5ac4b5d887e)))) (q (q (q (w 0x2d7e221877096b3 0x137e26f847b08d1 0x1dec004800f0d0d 0x270a5b0c77b0026) (w 0xdec0ee84f3073e 0x3c0098792873f 0x1e4a5b1c8210012 0x110440e4b65814e)) (q (w 0x29c1174b678e06 0xa542cf4b698142 0x2d960508b6496d7 0x2db60ba81790f25) (w 0xc3a5b7c1f314e5 0xe40a24b7188f6 0xafc13c85ce8073 0x2dd62c58aa296e7))) (q (q (w 0x26d25bbc4411005 0x13bc3af49b58882 0x5d43d14b7989da 0x1c025bdc80302f2) (w 0x10fc4404b7d889e 0x1025c0c85316ff 0xce24f80330972 0x10640184ef0e8d)) (q (w 0x29c12bc25704a1 0x2c2a5c1c2bb0572 0x27742994b8582ca 0x2e262328af8970f) (w 0x5a585c1751615 0x2e2e053809b0142 0x1c52593cb27104d 0x29c0df4b8d887e))))))) (q (q (q (q (q (q (w 0x298c3544b8f824a 0x24fa531c4d10796 0x93419a4b91824e 0x2e5622e83c89727) (w 0x49c0478095127d 0x2e664e48468972f 0x2e6e24f802b037d 0x1c4a059c0b3037d)) (q (w 0x13f44424b9d8882 0x1c5a5bccb790ea2 0x2c425cfc8b5089e 0x193c35e4b118be6) (w 0xd8e1b182be9743 0x223a5d1c4430e55 0x1c1a5d2c85515fa 0x26d64da8b8d971a))) (q (q (w 0xefc2904ba7974a 0x2de44be4ba9877a 0x2de65d4853092fb 0x2eae42c84430e1d) (w 0x14e25d6c5790efd 0x14ca29cc5750bde 0x26434345758382 0xbbc5b04baf8126)) (q (w 0xf40a24bb185d2 0x2ed610785329767 0x1df25dbc2dd0b41 0x2eee3c18bb98ba2) (w 0x13525dec3f70ee9 0x175c3be4bbf87ee 0x1c1ed4bc18ee6 0xbf25e1c4691502)))) (q (q (q (w 0x195c3338249044e 0xd6400e80d70c3e 0x19ac15482ab06aa 0x9bc1cb867711ae) (w 0xaac0238358844f 0x19dc023c8d70cd6 0x89e1378397044e 0x1dd2023c26f008d)) (q (w 0x198c356465789da 0x256c20f87948ccf 0xe3c3094bc587ba 0xc44d84bc78a2e) (w 0x2f2e1fb88b29793 0x1e025e6c93f123d 0x10142724b5f96be 0x2ad424c4bcf8a06))) (q (q (w 0x2f4602b82b8956b 0xaf25e9c43f0f01 0x13042994bd197a2 0xbb41738b6097ab) (w 0xd2c1a28b6097af 0x5e40ba8bcc97b3 0x1e925edc12711fe 0x103c21947a5877a)) (q (w 0x70c5544bdd877a 0x151426685e49553 0x2f7e1e08549078e 0x193c1da80010491) (w 0x94c2ae86bd0d7e 0x7a43bb40018a7a 0x2b5229ec8fb0df2 0x2b0a35ec2ed05ce))))) (q (q (q (q (w 0x1afe35e8ad505ca 0x1fc435f82eb1445 0xbac56a46bf8d7a 0x141c29848fb85ca) (w 0x2b0e2898bd49447 0x27425f0c08b0fc1 0x4443c549d18966 0x7ec298410b8216)) (q (w 0xef41e184cc97c7 0x1f2e1d887ca899b 0x137a4afc49312bd 0x151c2c944df81d2) (w 0x2ade04f8ab68b27 0x2baa58ec1271639 0x14f45a14aeb8676 0x2a9e1d78aa68a7b))) (q (q (w 0x2eba3ddc3b10f75 0x44c0854b43813a 0x1bb600986ec8217 0x2b625b7c11116dd) (w 0x4a45c94baf84f2 0x2a461e08a909727 0x288234dc3ab0d35 0x150436e4a21878e)) (q (w 0xff61d483fc8dbb 0x1b5a5e3c239178d 0x8644ce46d78472 0x1bb611e86ec8433) (w 0x2c42349c4b90d25 0xdd4527499d8bf2 0x2c460568434949f 0x2321cfc2d3073d)))) (q (q (q (w 0x1d7a046c61b0c62 0x2d52318c8930392 0x9c53e4b55900e 0x2f961268a8a94fb) (w 0x2f9e3ff85d71011 0x6f25f4c37b1555 0x14505402d805a 0x101e20384329417)) (q (w 0x1c625f5c03104b5 0x1eca5f6c8630882 0x151c2ce4bef87ee 0xf6c24f4bf18a8a) (w 0x2fd60b287d097e7 0x2c445fbcbdd12b5 0x2fe602f84329623 0x1be25fdc1db0e91))) (q (q (w 0x10fc4454b5f96be 0x2ffe553853097fb 0x300615d82930185 0x2bfa601c1130371) (w 0x23f2602c11d0246 0x29434348fd8136 0x4c57f4c078156 0x247c58e89449813)) (q (w 0x17bc1d94c0b8016 0x303e1fb84d8981b 0x16ea2b8c3f70ae1 0x162c2cf45c98b92) (w 0x304e2c9859e9823 0x3021f7c3ef007d 0x144c4ee4c15813e 0x1c5c2218860982f)))))) (q (q (q (q (q (w 0x306e27987569833 0x87a60ec2ff0dd9 0x11f42334c1f8026 0x1936326867288cf) (w 0x10ba339c4850645 0x10ca48dc91b075a 0x52431042b18562 0x40431041498296)) (q (w 0x308e17182ba9843 0x275a612c16d06c9 0x126c250894507ca 0x309e08d871c93af) (w 0x2c32614c1f10a65 0x1c7a586c489024a 0x1c7a615c11d0246 0x24399800f0026))) (q (q (w 0x2435b4c2d8e66 0x30be44d8013001e 0x30c600980090441 0x4c00780090f31) (w 0x17443444c3390b2 0x1fb261bc68d186b 0x174443e4c398ba2 0x30f60a687509877)) (q (w 0x202261fc1ad11ea 0x151c2cd4c418ba2 0xfdc43b4c438a8a 0x57461e4c4590aa) (w 0xcf42ea8ad4987b 0x3c00980090d1a 0xd142c585470bce 0xfdc5044c478696)))) (q (q (q (w 0x312e2ec86889893 0xd141a5833d15aa 0xcf42ec8ad4989b 0x225c1a2834b189f) (w 0xd2c1a28c4d0012 0x31345a3800e989b 0xd141a5833d15aa 0x4c627889695ab)) (q (w 0x2b561a2834b15aa 0x1fba5a3c5d91155 0x167a626c7d904de 0x2b566238ad505ce) (w 0x3c00980090f45 0x77c0ed86f4988f 0x140058bc8989f 0x54c0ae873e9793))) (q (q (w 0x314e0a7874698a3 0x31560e581cf0e19 0x315e15588f111e9 0x311a62cc00f002d) (w 0x243444c479112 0x316e44b800f0026 0x315a5a9c01316a5 0xfac45d4c5d80fa)) (q (w 0x22c21543eb87ce 0x317e0fc83a29177 0x1572630c2cf0735 0x25a22aec54d04a6) (w 0x1b7a631c2cd00fa 0xc5417e85c10cd2 0x19a60fb89148b83 0x15162a485450bc9))))) (q (q (q (q (w 0x15264e088bd104d 0x23e43f78245114d 0x240c4124245855a 0x28ac48146df9166) (w 0x1fbc2f787f2917b 0x1cd40e6877c9383 0x319604d8c229457 0x1352489c1f71225)) (q (w 0x1f40d64c678f8e 0x3172635c15d18d3 0x2c740dc4c5d84de 0x1eb61bb87ac98db) (w 0x31be27c84f50d1d 0x13e427a843f07f5 0x1bac4e1844909da 0x6721fdc39b0cf2))) (q (q (w 0x59445244f980ce 0x31ce2ec886c98e3 0x6ea518c4091461 0x2444b64c758136) (w 0x31de05282ba92db 0xaf253aca750cf1 0x266a63cc0ab049a 0x31cc3f14c7b82ce)) (q (w 0x31ce0ac86148fc7 0x1e6a4f1c9e30c0d 0x240a63ec2dd05b2 0x26ac5ea4c7f8582) (w 0x219c384874f1903 0x7040ea81d1038e 0x734396883310d6 0x51c57089fa9907)))) (q (q (q (w 0x32160a381be95c3 0x321e303856909a9 0x322623683df0d35 0x2afa501c2651405) (w 0x2afe0d6835900f6 0x32c00d83df0d09 0x181420e804508ee 0x62c0d681ab0a4e)) (q (w 0x189c35a86e9031a 0xd5c337866b0c7a 0x1161ba814d09fa 0x2afa065c2df150d) (w 0x14ba20ec8bf0cd6 0x1a9c4f044778982 0x96e014825a8983 0x2a1e15c802904a1))) (q (q (w 0x168255fc4ef0f85 0x192c5284c8b8abe 0xaa41948354991b 0x240a194c8d70cd6) (w 0xca61b783290cee 0x167c4bc84230791 0x109457285a292f3 0x14c425f84c90846)) (q (w 0x21c438481fb0a66 0x21ac16082cf059a 0x5546394c8f9066 0x31ce276860482ab) (w 0x324629885030fad 0x14c4649c5130fad 0x167a64bc74f192b 0x20c30f45838b06))))))))) (q (q (q (q (q (q (q (q (w 0x12044bc4c99810e 0x326e0f88c9492f3 0x83c2944c9d8e9e 0x23c647882aa993f) (w 0x1bac643cc8706b1 0x19dc33c866b124a 0x328e2f7886e9943 0x167a652c3f71495)) (q (w 0xcfc3cd4ca785c6 0xfec2b7479b8672 0x1bcc1378579008e 0xdbc167839b0cee) (w 0x16842c68a8c808f 0x260451743fb8b3e 0xd043cd872d05b2 0x1ffc43a88670fc6))) (q (q (w 0x219c2f8886509da 0x9bc1aa479b90ea 0x8a418a8a71151b 0x181420d84730dba) (w 0xf7c33586eb0c0e 0xe6c51c86770cf2 0x296220dc4ed06de 0xb041cc86790dd6)) (q (w 0x13b43cd87c50836 0x21a441885f110ca 0x1ffc43a836f10ce 0x1cb2239c5950b4a) (w 0x11cc3cdc1e70682 0x328a239c7e310ce 0xe6433c86eb1386 0x11cc43887ff06de)))) (q (q (q (w 0x219c2f8886509da 0x1f8c433879b10ea 0x21cc2e8886c88e7 0x30a239c4730f37) (w 0x11cc40c486980e6 0x2f4414282b888e7 0x21b42f3897494b3 0x247a239c4731947)) (q (w 0x27f4384410d821a 0x6e44d28b1d059a 0x1dcc57081f100f6 0x17c443289fb02ba) (w 0x1ffc1b784730fc6 0x1e6a654c1471032 0x22c47a4cab8bde 0x32be1028c94995b))) (q (q (w 0x20cc4358c6b0e12 0x31f42bc88709963 0x34c2e083390c06 0x1bac27888c906ae) (w 0x328445f866b083a 0xdbc19286770cf2 0xe643ff815d0fc6 0x20643ff887506de)) (q (w 0x10762d28cab10de 0x2b840f880a118d9 0x1f8c3ff814713f6 0x32842798c9c93f7) (w 0xe641b7883310d6 0x17ec20e877313f6 0x1ffc43a836f08e6 0x2194655886f1032))))) (q (q (q (q (w 0x167c2798670883b 0x1ba44388cb10e9e 0x19ac16082cf0c4e 0x5741ac8acb0cde) (w 0x32a42fd467186de 0x19c43b98c8f1596 0x219420e87c504de 0x21d423988190ffe)) (q (w 0x1e6a20eccab10de 0x1076651841d0be2 0x165a338c3f71375 0x22c62b454b8a96) (w 0x1f1610585308f37 0x9bc47c866d06b1 0x1cb40ec8c968cdb 0x704419886b0cd2))) (q (q (w 0x11cc40c8c830ee6 0x2814635441d883a 0x18dc0b1447389da 0x174218461b8c36) (w 0x18de15e822480bb 0x236a334c2cd1349 0x123e50e8527091e 0x123c245848d14ad)) (q (w 0x123e2ed8b40891b 0x22aa1bec64d06f9 0x22ba326c5d70ba6 0xbbc4c147ff887e) (w 0x236e05582be90e3 0x26ee43084410e2d 0xaea4fdc0871599 0x295e13a8a0585ae)))) (q (q (q (w 0x2b8645b843f10c5 0x6ba5a0cbe10ecd 0x31b60828be18116 0x31f616d824b0579) (w 0x30c611e800f1861 0x1bb2312c6250b2d 0x1a12376c2e905de 0x5461b4c83888a)) (q (w 0x2d4a61bc00b0022 0x2044d24b539142 0x15842cd4081859a 0x289e2738a26991f) (w 0x224464bc5d11115 0x195e32b8784993b 0x32863ad837b116d 0x328e37f85d90e21))) (q (q (w 0x13045764ca98882 0x13ec27b868e8983 0x13ee3258aec89ef 0x22b2246c15d0919) (w 0x175c43e4cab8bae 0x32ce2eb88229963 0xd6265ac5d91011 0x193443642a7854e)) (q (w 0xba4434497592ea 0x32de22287a690d3 0x328265cc48f0fc5 0x31a650c39911de) (w 0x4c62c413f827e 0x1c0c24c598012 0x5743ec4185800a 0x1236276848c9977)))))) (q (q (q (q (q (w 0x142628480f9033d 0x1a2265ec2cd18b9 0x176443e4cbf8bae 0x141ed4cc18fca) (w 0x42631981089987 0x120a319c43b18dd 0x1bda1d3c3a70752 0x2032662c1e103d2)) (q (w 0xd1c0044cc7887e 0x21742bc885e9993 0x2400986ae9997 0x331c3fe4ccd801e) (w 0x6d60b381b4999f 0x3c00480130d3d 0x22cc276887e99a3 0xe4414e819e99a7))) (q (q (w 0x335e14b8c1099ab 0x218266cc5e712e9 0x10fc3cc4cdb887e 0x208c2e8882899bb) (w 0x33860e4874899bf 0x1e4a4c9c26f1325 0x175461c4ce382e2 0x33945a387f299cb)) (q (w 0x339e045885c968f 0x2172674c14d0359 0x1e12675c7fd11f2 0x9bc45746318c62) (w 0x23d43c24ced901a 0x22c3b44cef9022 0x17444534cf18ffa 0x33d6221871899e7)))) (q (q (q (w 0x11ca67bc863116e 0x79c413447383a6 0x73c3934cf98e72 0x79c38e4cfb83aa) (w 0x176439a4cfd83aa 0x2062680c72319ff 0x243cf4d039966 0x1c6a682c013001e)) (q (w 0x1cfa683c1cf0392 0x341e683871d03b6 0x2182668c89d19a1 0x342e42d8d098ba2) (w 0x26d2686c43f19a1 0x21ec6824d0f8406 0x34461728c5e9a0b 0x344e39681e50e11))) (q (q (w 0x1bda68ac70f18b1 0x313e627871b03ca 0x345e61681db1999 0x21921c5c38b1a21) (w 0xa8406048659962 0x74c0f2871c9963 0x1be40e786f49a33 0x32ac43a4d1b9a32)) (q (w 0x129625287349957 0x165c21f8ccb10c5 0x1cac0ed874c9a3b 0x1ce40ed875a9a3f) (w 0x76c3aa4d21887e 0x181a616cd17185a 0x2efa68bc8631996 0x3ea691c1ad0d4e))))) (q (q (q (q (w 0x121e0ce81a3090e 0x1224692c5f112e9 0xb9417389b49a4f 0x2a161018a849a53) (w 0x2212695c5f312e9 0x5744424cef99de 0x10842cf4d2d9022 0x34c604984349a5f)) (q (w 0x2562699c0690181 0x80c41f4d35854a 0xfa41f6849e907f 0x5cc27243ed807e) (w 0x204413788b29a6f 0x2c5c4d389cc9a73 0xc44e64d3b9516 0x127c69ec3131516))) (q (q (w 0xc4c24d4d3f8936 0x17444544d41939a 0x22b26a2c8b51a87 0x2460f4d478ba2) (w 0x214a60fc00f047a 0x6ac0458cf102ba 0x1044004d49835e 0x352e22787188083)) (q (w 0x74c387834318b1 0x1d1c0a7880098b3 0x1cd26a6c1ad187e 0x216a6a7c73b0ba2) (w 0x23243a84d51887e 0x241c1554d53942a 0x33363aa8ccc920f 0x21be45385d710dd)))) (q (q (q (w 0x19226aac9c31101 0x175c3a74d5782ce 0x23c5874d598eae 0x356e0918a72961f) (w 0x35765cb81270379 0x6e24aac38912a9 0x174c58e4d5f82ce 0x98e13183ee9ac3)) (q (w 0x301a1f7c5e70f0d 0xa942a44787815a 0x2c3608a8b0c8a93 0x302a603c1131855) (w 0x12245ed4c0b8022 0x30ae0f68c7a97b7 0x320229fc53f14e1 0x7446314a7183fe))) (q (q (w 0x1160e4804498c7 0xfea10ec21d05f1 0x7d448b42f98472 0x245e00a8c0a87f7) (w 0x25e245ec36f1179 0xba417c497997e2 0x23160f088c497e3 0x3442605c44f002d)) (q (w 0xc144f8437f86fe 0x29f40158af298f7 0x320614a8c3095e7 0x223256bc15315ad) (w 0xb443894d638af2 0x1e8a168c26f19da 0x48c4d94d659856 0x35a60a9875e9acf))))))) (q (q (q (q (q (q (w 0x2bb26b5c1cb0ded 0x220c3ae807d038a 0x1c72576c7830e2e 0x70c3af4a17942e) (w 0x70c3ad4d6d8f0a 0x140c5ea4d6f8f02 0x70c6b54d718f8a 0x2e8c37a4d6b942e)) (q (w 0x35d60a981429ae7 0x8629989bd0041 0x26f63ab815310f9 0x102a6bbc3050445) (w 0x13b4293440b814a 0x28f616f8a3c9af3 0x1cf26b7cd6f0e71 0x110c3884d7b9ada))) (q (q (w 0xac615885389afb 0x1cfc3ba84f31ae9 0x241a6bac7690efe 0x35d43c04d7f80fa) (w 0x29de2518a769aeb 0x337634f8cdd0f45 0x1be2038c071084d 0x35ac50b873f03ae)) (q (w 0x1df450a8756942f 0x36065b48b229ad7 0x24ea6c1c24b17a1 0x33f43b5493b8242) (w 0x19c1094d8599f6 0x1c0a6c3c0c50182 0x6640604d8983ca 0x7a45c54199818a)))) (q (q (q (w 0x79c3924b6596ca 0x7b43e84b8b8fee 0xc1409089f09b17 0x7ce0f989369b1b) (w 0x2a2a49bc09b143d 0x1a7a075c33501d6 0x27bc57f4a1f9856 0x364604d82169b1f)) (q (w 0x338a27cc1ff09f1 0x1dac0e4874902da 0x46c0864b6d96da 0x5d40b486ae821b) (w 0x196e32d839a99c7 0x1daa6c4cd890e4d 0x2c7449f4ce199c2 0x44c38d4b1d82ee))) (q (q (w 0x11bc1fe4d9382ce 0x6726cac4d509a6 0x75439f4d9783fe 0x1dc2670cce103c2) (w 0x1df26ccc81703aa 0x1a1a6cdc82303aa 0x2db40b68d9d83aa 0x36743c9416d99c2)) (q (w 0x367e01e80be9b3b 0x28226d0c2f713e1 0x28447f47af8f5e 0x300e0f58c029b47) (w 0x11a41df847917e5 0x36960ff80c288f3 0x308a461c05f1185 0xb640074c238122))))) (q (q (q (q (w 0x11e623c8af89b4f 0x27326c1c2dd1b05 0x5ec58e4da98626 0x79c37a4b1d8912) (w 0x7846714dab83d2 0x5b25b6cb6d02f2 0x1aba0b6cce102e2 0x77c381417183c2)) (q (w 0x2082662ccc50e92 0xe626d6c77b03aa 0x7c40c14daf8cfe 0x36ce1378aca9b63) (w 0x2c1a6dac3ff097d 0x173a485c26f1216 0x277a6dbc24d0156 0x36e60038b0908d2))) (q (q (w 0x363a579c00715e5 0xc042e44d8f815a 0x17262e28a428603 0x23fa6ddc0fb0349) (w 0x26b26dec0a311ce 0x2e564e38015172a 0x12626dfc4b50a89 0x185a6e0c3b1075a)) (q (w 0xba46994dc38146 0x2bee0908afa9a67 0x24d26e2c62906b1 0x36d249ac8ef059e) (w 0xb3c2cb4db5875e 0x4ae09d812a9b8f 0x370209dc5670551 0x136c2184567896a)))) (q (q (q (w 0x19ce33989ea89b7 0x1bd2530ca610fe1 0x4945394dc983ba 0x372e08a893694e7) (w 0x37360ec81e30ded 0x1c6a506c11f1419 0x142074dc99b92 0x374608889b29b9f)) (q (w 0x2aaa6e9c37b1385 0x12626eac5e50b7a 0x310c48044db89b6 0x20346e988109baf) (w 0x29326e9c7471016 0x12142dd4a4d88b6 0x12145214dd988f6 0x2b9a242c4b50a8a))) (q (q (w 0x21241e44ae7824a 0x5e44fe4ddb913a 0x119466181829bbb 0x6c45d4849b093e) (w 0x17cc2f3853303e2 0x377e1b78c669987 0x1c6438083f704de 0xb3438387130e16)) (q (w 0x378616082bb044a 0x1fc26e4cdcd1b91 0x1fd43f787450286 0x218c5df88848287) (w 0x37846d94dcd9166 0x1adc4978153044a 0x8843578aff0f26 0x47c0928b030f1e)))))) (q (q (q (q (q (w 0x24fa581c1c10366 0x24fe0938a6f1736 0xac130822f069d 0x127c0df84650b6a) (w 0x7ec0fe8b030936 0x179c273853303ee 0x330c49f85f30bde 0x35a444241f79852)) (q (w 0x98620f840c845f 0x20443a3839f1019 0xe7e400880b0e02 0x17643f287c30e89) (w 0x19ac4928359137a 0xe564b083950cee 0xe54206ccb50fb1 0x167c03082c104ca))) (q (q (w 0x14842298a47084a 0x9842738a4d1482 0x7042f38ba90bde 0x24fe2f98cc303ee) (w 0x21fa4d7c9af06b1 0x95c17a4b039aaa 0x18c0c64257800a 0x9bc030875900c7)) (q (w 0xbd64b089af04ca 0x54c3ac89c30eb5 0x1bac17a822f1606 0x16441cb86790c76) (w 0x27f44b08257019e 0x139c49f89fd073e 0x2ea42f782610be6 0x7dc0fe81c10bce)))) (q (q (q (w 0x18c03040cf9986 0x319c35682650c7e 0x54c1ba83f7177e 0x1d2441288171056) (w 0x139c06787f71036 0x17bc13085f30bce 0x7f40e081f71986 0x18c0d98bf280c7)) (q (w 0x7dc2f38ba9000a 0x18c0938bf280c7 0x179c5d481f7000a 0x134c58140638a66) (w 0x18e6148062819f 0x1daa0d9cbeb1361 0x189c33b8c3f1206 0x7de122866111ae))) (q (q (w 0xe541378ce71699 0x1e6a0fbc1f716a2 0x1e1443188851a72 0x2c20fbc40d03ee) (w 0xb6417182111992 0xe840fb82250b9e 0x291c229859f0582 0x29342b085211482)) (q (w 0x139c6218a130366 0x2ea403185f30bde 0x127a0fbc1c10bce 0x217212bc02b004e) (w 0x9bc45f887f195a 0x9861cd8acb0cee 0x9841678ced135d 0x173c1128d75187a))))) (q (q (q (q (w 0x25840e08dd50366 0xbd634083988367 0x8bc6e683958d5a 0x6ce0e089610366) (w 0x20ac1cbc57917dd 0x1d2440d8825102e 0x2efc3ac4627904e 0xd641ba874d0ea2)) (q (w 0x354c321892b129a 0xe5c3c0463b987a 0x1dd43b8877f0e7e 0x3f4132863a8f37) (w 0x11941d0849b0576 0x17bc2e78bc9043e 0x1b8a1d0c1c10be6 0x226443f8759043a))) (q (q (w 0x8fc133826d074e 0x241c67588f90486 0x190c4958c3d055a 0x8fe61f86470cbe) (w 0xabc31d832706b5 0x24ac32f823f05a2 0x50c61f86430c8e 0x30f41d08225165a)) (q (w 0x7042f785e70f36 0x189c1078cf70be6 0x17cc2f785e70366 0x19dc4b083988367) (w 0x1e6c61f823f917e 0x37343538cee84cf 0x83c3138267045e 0x6cc03d82570162)))) (q (q (q (w 0x17cc0e085ef0bce 0x192c55487248163 0x278438086ad0416 0x1d1c406814f0886) (w 0x1f6440087fd1016 0x139c0fb80b10ed2 0x2c62f980630bde 0x6ce132817f0a41)) (q (w 0x4ae1ed812b093d 0x1403185e71752 0x33a058c0b1001a 0x19bc33586ab0dd2) (w 0x114c23d81b306b2 0x1e64624879e819f 0x3f409486870d6e 0x7de5e483348367))) (q (q (w 0x6cc24d8bcd0b72 0x6ce53785ef0912 0x190c375896113c5 0x842168c8bf0cee) (w 0x127c5f8833d0236 0xce42b083db001e 0x310c5098005149a 0x2ea4193c5ef0bce)) (q (w 0x70405881b30bce 0x126a1d0c4e700c6 0x8fc6a980fd019e 0x139c4b0826700f6) (w 0x1e6c61e85f30bce 0xcf431340cf8bde 0x6cc2f785e7019e 0x2fca067c4e70382)))))))) (q (q (q (q (q (q (q (w 0x22141fb8a0901fa 0x33c3c288b310c6 0x139c0d980050742 0x179c5d480630bde) (w 0x7da067c0b10382 0x29043c785b90252 0x7de2f98a6f064e 0x7dc6e9833d0fed)) (q (w 0x1d1c4f089250dd2 0x1da440087fd1016 0x17bc27380b1019e 0x179c5d480630be6) (w 0x7440e386f68163 0x1cac1cb872e819f 0x1e6c0e18d6f0e6e 0x2c6058853283ef))) (q (q (w 0x8fe509855f159d 0x3f450442679886 0xe5e0ae84d2864f 0x22dc299820519e9) (w 0x1a9c1cb43a190c6 0x2eac6ed43a79192 0xb4c45e463b95a2 0x332c42f8707102e)) (q (w 0x1c4c16986de8d4f 0xfdc33b8825115e 0x3f44648a09117e 0x3f458a46df8936) (w 0x114c2da83a70bca 0x27e42f785e70dbe 0x8145af863b0d4e 0x143c27381c1040e)))) (q (q (q (w 0x18c05882670a26 0xe8429985e70bde 0x2c42f785e704ce 0x8fe403823e80c7) (w 0x203429982051649 0x2c403187fd047e 0x18e2f985ef0bce 0xb6436e83111865)) (q (w 0x28e411284a9094e 0x167c55582c10836 0x11ec28d84130846 0xdbc6ea8561156a) (w 0x20b442988170e56 0x1694273885510ae 0x2c62ca80630bce 0x1ab43408a951679))) (q (q (w 0x223211fc3f709a2 0x95c1ed4267973a 0xe8609388ff093e 0x99e660823f04cd) (w 0x108c2cf82c10742 0x2904229847b0a36 0x139c6218a130abe 0x2c40f6818f0bde)) (q (w 0x18c28e81ef03d6 0x167a058c1c10bce 0x1ab42bb868118fe 0x143e1b784d10c56) (w 0x1a5449287410855 0x1ba452d89028c57 0x173a31dc36f0cee 0x2da46c081bd0f96))))) (q (q (q (q (w 0x87a353c23705e6 0xe8419a81671792 0x45428c46df824e 0x167c35386df069e) (w 0x11ec2dc851b0846 0x15842af8ab508ca 0x2c4031851d0be6 0x17bc2f38c431426)) (q (w 0x316c2ec86bc8a33 0x11942dc86df068a 0x167c176855f156a 0x147428c89550b26) (w 0x310c50980b100c6 0x304a28cc5ef0bce 0xca2353c95505e2 0x205c3f0832984de))) (q (q (w 0xfdc28746df90ba 0x1b7c3c986b70f3e 0x167c63282c1044a 0x146c5f88423050a) (w 0x114c232847b1aba 0x146461586a7156a 0x17bc2738c431426 0x179c031851d0be6)) (q (w 0x224a058c0b115ce 0x2834497450f97da 0x143c0f68c2b15ce 0x179c031851d0162) (w 0x167c16082668163 0x114c23d851b0846 0xd04133cb31156a 0x17bc2738c431426)))) (q (q (q (w 0x2c410a85e70382 0x114c55a451980c6 0x11ec3cb851a8dbf 0x310c5098063156a) (w 0x146628c85ef0bce 0x310c50984e704cd 0x106c3b542678a7a 0xe9c3bb87790eda)) (q (w 0x1dd44b4881a8837 0xb041128b2d0836 0x127c17c82d901fa 0xf6c007845308f6) (w 0x15842af8339156a 0x14f413381b3000a 0x2c42ca85a509ce 0x179c0318c431426))) (q (q (w 0x9bc62b42678bde 0xb045eb8c2f1a0a 0x2cb44aa834505da 0x1dda20dc2e1044a) (w 0x1cde68d873118aa 0xd0c5eb8c59188d 0x106c176c2ed0e6e 0x99c4aa85930b3e)) (q (w 0x18c058851d0a32 0x179c28785ef0bce 0x1764453426780c6 0x8fc660441b8fde) (w 0x108c2cf82c10836 0x2ad4229847b0a36 0x284c0318b3109ce 0x8fe2f785e71886)))))) (q (q (q (q (q (w 0x206a287cd9910a9 0x235c4a6863b072e 0x2d3404582450cba 0x167c16082e3044a) (w 0x114c23d851b0846 0x139c6218a13156a 0x143c2f382670bde 0x8fe03180b1047e)) (q (w 0x2d8428cc47b17e1 0x284c2b08339156a 0x164e2f785e71886 0xce455a8519001d) (w 0x284c27381b30ac2 0x8fc2f785e71886 0x1cc20d9c0b104ce 0x6cc6c2881d039a))) (q (q (w 0x2c403183410b26 0x1a9a0d9c23f04ce 0x8fe2f785e70406 0x89428d82e30ec5) (w 0x192c24d8cad08f6 0x292c50486ad01fa 0x221441583f703aa 0x224c3c288b310c6)) (q (w 0x2c4133823f0366 0x18c28e85ef09ce 0x264468b40b18bce 0x1e8a0d9c81706de) (w 0x30ac573869f087e 0x99e0d98ba703da 0x215440b81e90e0d 0x2e9c6158cdc8a33)))) (q (q (q (w 0x99c0e0859395ce 0x14742f784e7141a 0x99e03185e70162 0xdbc52588371385) (w 0x21dc4468c450eee 0x209a31dc81d111e 0x292c35686811526 0x2dfc1fb843f0f02)) (q (w 0x1d061b783948d4f 0x179c0d986a70ffd 0x2f4a353c5ef0c76 0x143c3cbcb3903aa) (w 0x139c133863b0d4e 0x99e03180b10bde 0x224a353c43f116d 0x18c133882d95c2))) (q (q (w 0x26d2133c0b10bce 0x1e6642a87991856 0x223c3d18c2b15f9 0x10fc50f89b490af) (w 0x7bc2c9489990ae 0xcf43f04593941a 0x280c11248bd965e 0x23d4656856f00f6)) (q (w 0x110c32589b90e1a 0x15e452586ad0d52 0x21dc4468c450eee 0xb7c0614903911e) (w 0x146c03d8225084a 0x192c23d88f5195a 0x292c07e86ad0936 0x26d43c082031892))))) (q (q (q (q (w 0x147427383f7087e 0x22f448187ff16fe 0x14742f784e70b26 0x2b9c3cc45938bce) (w 0xd2461947ff941a 0x1cac3838343107e 0x1ffc3b881cf03a6 0x1ce23ffc1c110aa)) (q (w 0x6e438a811503ca 0x70434f81671856 0x28345738898917b 0x28f411248998382) (w 0x1ba433889c3166a 0x292c35489251372 0x223462287770af2 0x1ce249fc88f10ee))) (q (q (w 0x10fc3c081cf069a 0x1ffc44c893f1323 0x17bc27385930382 0x99c41685e70a3a) (w 0x2c62f380630162 0x7b46158ae70f1d 0x1342133c5f3141a 0x202c50983f70dbe)) (q (w 0x201c27388010ffa 0x17cc05885ef0bce 0xce45f88b548b27 0x157c55a812b08f6) (w 0x201c1338a130ac2 0x1ff42f784410e02 0x147405885f31006 0x1f62095c5e700c6)))) (q (q (q (w 0x192c48480090672 0x1ab4678856117e2 0x11ec2e784d1044a 0x28dc5e4825708a6) (w 0x284c3b483f7000a 0x201c27387fd1016 0x17cc39285ef0bce 0x284c2328ab48dbf)) (q (w 0x17bc2f385f3100e 0x7fc36f812a8fff 0x110438082670ffe 0x200c40087fd0a3a) (w 0x2c42f985e700c6 0x20b6340839c8257 0x2b942c982c10d5a 0x1da40ea88071426))) (q (q (w 0x1c04033812b04ce 0x1ff42f787f70882 0x147405885f31006 0x1b7c3c785e700c6) (w 0x1ffc65a87d90682 0x1474220870104ce 0x18c40187fd1002 0x4ae2f985e70162)) (q (w 0x1474095823f16b5 0x2c403188030ffa 0x1ff466385f30bce 0x17cc03180b11006) (w 0x2c625a885480c7 0x18a095c925177d 0x7b43864267896a 0xc1e6862b087a))))))) (q (q (q (q (q (q (w 0x11bc22b869b0d3a 0x1344302816102be 0x19e449286eb177e 0x25e41608a950cee) (w 0x1e8440e841306de 0x146c44988871072 0x12241fb82670a3a 0x2c424085a509ce)) (q (w 0x21da0afc5e700c6 0x57e031815f096a 0x57c2f784b51119 0xb8c381415f80c6) (w 0x1dac5748a51044a 0x31441608a950e92 0x1d7c55c882a82c3 0x1a04325862902c2))) (q (q (w 0xb046288bbf0d5a 0x894171870a82c3 0xdbc168826114a2 0x1dd4442881b187a) (w 0xb8c38943cd8582 0xb441308a51044a 0x1dfc459882506de 0xb041e68c5102c2)) (q (w 0x12cc6218979159e 0x1a0454a416189ce 0x292c4bc86ad0582 0x223440e8c450eee) (w 0x57c0b0889310ee 0x17bc03180b109ce 0x1a0454940b18bce 0x5864e186f102bf)))) (q (q (q (w 0x2074447826186de 0x139c1338893111a 0x2c605885e70bde 0x1d32168c63b1125) (w 0x12cc567872b03b2 0x215442c8817096e 0x10f62f18a12879b 0x17bc2f382671112)) (q (w 0x2084567446f80c6 0x31d411245938c4e 0x1bcc5df8671028e 0x15e44e186e9124a) (w 0x20744478ba506de 0x12d44498877111a 0x17bc2f384e708de 0x18c05883cd0382))) (q (q (w 0xfdc6288c668c57 0x1dd40e387508c77 0x1daa31dc9610c76 0x70e3a487270386) (w 0x1d6231dc26f0c75 0x70c31d877f038e 0x2b3c50b82e3044a 0x12dc2598c4312f2)) (q (w 0x9bc112463b89ce 0x5744bc8c6705c6 0x31143bb853d06de 0x224c43b888d103a) (w 0xf361e684e70c76 0x1e6c31dc1cd0e35 0x1cca0fbcd7b03ee 0x7dc567877b039a))))) (q (q (q (q (w 0xb4425b84b30b26 0x139c058862b079a 0x2c603185ef0bce 0x7de0a9837518cd) (w 0xb7c62f42d187ee 0x270c59a822506ce 0x24944dc86e90ce2 0xf362bc88550d52)) (q (w 0x6e408f812510ad 0x7bc1e68bbf028e 0x21dc42a888d111e 0x11bc25a851d1126) (w 0x18c2f785e709ce 0x323435643cd8162 0x8fc525815d0e1a 0x21544468c450eee))) (q (q (w 0x139c133851d10ee 0xf3405885ef0bce 0x224c481885484cf 0x179c2738267096a) (w 0xf3405880630bde 0x2b3c1788a1684cf 0x12dc2598c4312f2 0x2554176897888df)) (q (w 0x179c237851d047e 0x24fc42a423f8382 0x70411f84b51126 0x139c05883cd04ce) (w 0x2c603185ef0bce 0x148c28d83c50879 0x2efc40d423f8902 0x19b432e836f129a)))) (q (q (q (w 0x2dbc389426791f2 0x99c41286b703d2 0x59c0b28b65044a 0x6f40dc807b028e) (w 0x2cf2133c1c1022a 0x1ae2176cd0103ce 0x10f629383cd905a 0x17bc11f446f8946)) (q (w 0x179c0588063047f 0x6e40b287988b27 0x30ac3958b0d16de 0x149c0e0851903ce) (w 0xdbc68b86ef0d6a 0x14662918863102e 0x209c4e1857908e1 0x1a045df83f71526))) (q (q (w 0x1ac437989250d72 0x11c629386b30dd6 0x18ae40d836f1605 0x30a338c4a308e1) (w 0x894389809b03da 0x28e416782d30582 0x18ac3388825115e 0x128c29386b30dd6)) (q (w 0x209c5b785908c57 0x59421f88bd16ca 0x45413381bd0372 0x10fc67c42678382) (w 0x1464353862b04ce 0x128c2f784e70b26 0x148c28d84250a3a 0x179c05880630902)))))) (q (q (q (q (q (w 0x205c2878a3884cf 0x1466291886310a6 0x206c4128ca50ed5 0x1ac43408925152a) (w 0x3612315c5270d72 0x14642f7862b097a 0x14662f384a30582 0x20ac3c281d508dd)) (q (w 0x139c4bc82c10a32 0x99c2f380b100c6 0x218c28781b288df 0x11c454988248367) (w 0x1e5c29386b90d02 0x11bc0d986a716fe 0x17bc2f384e704ce 0x2c429180630946))) (q (q (w 0x8fe2f3823e8367 0x97469483451865 0x1bac68b83670746 0x30ca133c5270d66) (w 0x1c1c41f83450696 0x99c25e872b03ca 0x11be0f784a309ce 0x20fc1a2834b19a1)) (q (w 0x8fc237843f136a 0x2c4291851d0bde 0x8fe0d980630bce 0x128c2738d0f04cd) (w 0x31a133c5230a3a 0xd0c619803b05d6 0x73c383872b107e 0x1dc413381c103a6)))) (q (q (q (w 0x148c28d84250a3a 0x32943c042678902 0x249421f82eb9102 0x139c25185270d62) (w 0xb7c10180c288df 0x2944112807b0e26 0x21fc0ae8cad11ea 0x1ae4325846f0efe)) (q (w 0x264425184e70a4e 0x6cc11f859304ce 0x148c28e851b084a 0x12042f785e70162) (w 0x49407140b180c6 0x1c040f68c2b0372 0x17741d985bb0882 0x114c49284d5028e))) (q (q (w 0x139c29389270d62 0x12d440183f70946 0x17bc2f38a131016 0x1e3a0d9c5f3100e) (w 0x6e40da8b6f02ca 0x2e2c0f481150e02 0x331a11fc7f70382 0x1474401823f0366)) (q (w 0x1ff44008063096a 0x6ce2f985e70162 0x10f211fc2d90449 0xb0425a880303aa) (w 0x18c25184e712f2 0x6cc05887690fee 0x20dc42342678be6 0x204440587471ba6))))) (q (q (q (q (w 0x11be21f880285bf 0x99c40682df182e 0x139c3fb81b30ed2 0x20042f3880700c6) (w 0x17cc05887fd0bde 0x203425a846e8367 0x1c0425a8b7684cf 0x1ff40d9897905e2)) (q (w 0x99c05885f300c6 0x17cc03180b10ffa 0x2c60e6881480c7 0xee46e084b50a35) (w 0x18e2f380630776 0x2020d9c26f05a1 0x1c32133c26f06de 0xb7e6d5873103c6))) (q (q (w 0xeee3fa85d91159 0x11be0ae87c7072d 0x11c61c38a850dfd 0x1c4462d82f113ed) (w 0x255419e84710bb2 0x15144f544718696 0x270c41b8bbe8a1f 0x164e6e286f08a33)) (q (w 0x3252315cbad0f01 0x10fc4294207840e 0x1a765c982248ce3 0x1b7e1a483430f6d) (w 0x223a31dc1c70c75 0x2fd46ae46ef9ac6 0x1d6621f8b368ea3 0xd141a5883f18b5)))) (q (q (q (w 0xbac45747978e22 0x21dc656877685d7 0x1d663ac8b308f33 0x1e6e0ea8a1b1495) (w 0x1f1e0a9836d18cd 0x1ffe4298abf0e99 0x20743a981c70eed 0xb8c15e483799c2)) (q (w 0x3d40878144908f 0xb7c6c4881c90af 0x2266259893290b3 0x18ec38e81d90e7d) (w 0x12dc29941c38386 0x22f64908c608c77 0x2d52481cac90c39 0x298a484c2e905de))) (q (q (w 0x24fe24d849f08a6 0x26224c8c215090d 0x30ac38f49af82d2 0x1bbe3778892936b) (w 0x1f3245ec8bd1385 0x9f411047cd82d2 0x11ec2408a4093c3 0x27ae0fd853293c7)) (q (w 0x1be24fcc6350cf5 0x1d9a501c73f03ba 0x1dfa50dc7e703aa 0x36440df4a1f977a) (w 0x33c5014a3d8372 0x29044f18bc2819f 0x4841104a0380c6 0x299a523c3351726)))))))))) (q (q (q (q (q (w 0x29362cf83dd0842 0x2a44501c9e91405 0x228443984b5148a 0xaec1124a5b909a) (w 0x246c6218db494c7 0x13cc0fb4a67896a 0x2a161fb826f03ef 0x1c0a554c2e705f1)) (q (w 0x1458f4ab98396 0x319a570cbc507ba 0x24c1084ae582a6 0x1d5c1ba880895cf) (w 0x202c260874695fb 0x14aa260c8010ffa 0x1f0a581ca6713d2 0xd145ac4b1f9252))) (q (q (w 0x96c15d4b258696 0x2324629425b8572 0x1d8c2904b2d8356 0xc945a345218a56) (w 0x2bce0138af2965f 0x2cd644185eb1171 0x181259cc4ef09fa 0xcac4cc4b3d86f6)) (q (w 0x2d7e2f688b896a3 0x1a3a5b4c067033d 0x24ca5bbc4a70952 0x162c4508a4502a2) (w 0xcfc426833916a6 0x2dfe59787f312ea 0x23d45c5c8c11525 0x11ec4ec8a7a9737)))) (q (q (q (w 0x2766093849b0f76 0x10cc356807b09f5 0x13ee22987bb14f2 0xfcc219833d15cd) (w 0x1a34321894d09aa 0x3f4090811b0356 0x1e0c0a784fb0936 0x7043ae888313b2)) (q (w 0x2b4446884e713d2 0x2a4452d8a450a66 0x175c25a8b7f1172 0x213445088ab12ea) (w 0x84227dcb2f0fe6 0x144419149d98682 0x4845ca8b190d26 0x24c3468a451276))) (q (q (w 0x13ec59787f31142 0x291252dc4b504ae 0xcf44ec4a798a0a 0x296e59787f314b6) (w 0x213445089330ce5 0xf4c26d869294f7 0x296c25a8a4514f6 0x141c34944db89f6)) (q (w 0x21344508a4515a2 0x12d429984db096a 0x13448344db92ea 0x52431083cb0906) (w 0x3f408080ff093e 0x2a02026c08b12d2 0x213455a83e709ba 0x12d453d83bf09b6))))) (q (q (q (w 0x132a0a4c4fb12ea 0x22840a485e50c16 0x25d45228975096a 0x7ec4e38c188293) (w 0x49c522853314f6 0x13ec45a8975096a 0x5260a48b2f0fe6 0xe645088b5f12c9)) (q (w 0x32c45a944db8eba 0x127c19c834107d2 0x361a26ecb2f0fe6 0x484131868d067a) (w 0x1374093811b0252 0x1fcc42688a1151e 0x15842cf8149165e 0xce45a944fb8b42))) (w 0x1fcc27d858d14b7 0x16842b0859f165e 0x9f7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,68008571363929545369591948),(17,109962371203209),(22,752189109372567687),(25,64987068462619518303322247),(28,65289410570967669760229511),(32,8265123232005697019962),(34,2535548817783202240660741470543901),(35,20771479611373918284407259527203119136),(38,37362044377408610171146414571591848073754214375449),(46,932353984919879819),(49,1094496220117393614),(56,8707854107422429126795),(64,23878683284360327426474001),(70,1582191371073917348503010435743750),(88,878307482668359705),(89,510083890325488161882828259462),(101,869298093920854161),(103,711654512695713825),(109,544757697290793403921059741836),(113,873796744135131270),(117,8929174493463661822102),(119,703177750965524787600633831443),(132,118477903405421912725274630),(133,716156463526002742),(134,6752197464743073595478),(149,15237492540627860709402),(157,91277921253052160548397094),(159,6493974574008781381772),(161,41875550224940676663520618621694238746),(164,16242188402),(168,16175169737),(170,117570471193471488694116358),(175,1950127362490720288),(176,309519165923766780676683554848),(182,58035339135439730027274273),(184,47153494035810483368894497),(191,557139818393957665187208216715),(192,64080595611984007657504902),(194,981886983952621703),(204,6973661979718022447240),(217,309517351981630540618521763869),(218,5866771764703841624203),(225,864778000343957537),(249,842260551761551505),(251,4612095886679368613917),(259,1026944423119298717),(268,2089335797133173826439968242941962),(269,2170465435547780508135207559380998),(270,2028404386284037923462673126735878),(271,873790146729820294),(272,873792345753075846),(273,873796743799586950),(274,1425454),(275,155186539809360769894013406615861155192866),(277,14905419600110310195234),(278,873793445264703622),(279,9298140883638609731611),(286,107214464712872),(287,132503030833198),(290,91282533276818569756532750),(292,10847144912192706764806),(295,95668787273862),(296,100066833784966),(298,819751350858530950),(299,118761685377159),(300,1089973376486105234),(301,1049438780548047018),(304,37783101309053562094313504),(305,128103306305670),(307,309517351501898090115840081937),(319,1058448728514674830),(320,1053944579064430763),(321,1053937981860438154),(322,1053944578930204810),(339,94902890714776554564698127),(344,8707921662516351344815),(360,309517351981630540618521722909),(367,1008889889078911009),(373,7018308004812538888719964559761467),(374,864791194214604833),(378,238048629981216),(380,1085484071449395373),(381,1135040162575352020),(382,11289920813158069854226),(384,8966135550450710536373),(387,1094477526070509718),(389,12483715223),(390,56826413423925238221193362),(391,981902380739747986),(393,116010759078035),(396,63140865383266934065693321275441217602),(401,76171255940842582821208264),(403,45640344301230065883283487),(404,37782879758955350617096239),(433,842269348727054478),(446,2515266397298923014271456770277404),(447,869297544030838929),(451,7121294492848293650486),(453,1139516820207952017),(458,190769629986848),(459,12765561280206010277919),(463,5111761502069281994993905250607162),(464,65289927286993157224652954),(466,80273610948675),(467,27808651527885493341773846),(473,1917155),(474,14499591248083033849922),(477,16912924796),(486,194068164771872),(488,12027664488512367419398),(490,113812943519879),(493,113263121064070),(494,963884133268390082),(500,13355909257),(501,1094502817254269129),(502,7932856640005456601222),(503,133606837706953),(504,972888033719558280),(509,968380033428299918),(510,262473514573395310948597170186),(515,129207314800782),(517,129206509232267),(518,12483739706),(519,1053962173263995018),(520,1053962173398212746),(525,15704965226),(526,117660630597718),(542,3579082729848245190688),(555,12470512451469814947858),(563,1135041812513841332),(564,1089990970819895442),(565,1089990970954113170),(567,27808651527886044909617183),(568,1085473623807074320),(569,309514329630174494103362068497),(571,68917073743771113484451993),(572,73148055835488382084071558),(577,23879015370781403396653070),(578,8855450586807208157384),(579,465519862336850895076083253388),(582,37782510941182860168790047),(583,1491031),(594,684603224963620951),(598,1418702609883955260),(600,8412692696941886718105),(607,1026944424662892738),(608,38884340952089902338576044580126580750),(609,1026940025743884441),(613,9298249011818089128152),(614,1008925627905581208),(619,8458074324795364698291946002014234),(621,11807006164053494603808),(622,40213954338424853829329805302861774962),(623,133055739748507),(635,123314123386407213708361757),(636,56825306493165181198278795),(637,73148904385699279713452146),(644,66196547657538609962229900),(647,134156526485704),(651,9335079443521531822237),(652,309519165923766794971609792538),(654,1135030266232520860),(655,1094495120471548054),(656,623994625882480176606483972252),(660,1139536065151385760),(667,131957033337000),(668,129758144315562),(670,1008911880251637793),(671,277331515939597768003812868140),(673,29319845722916825407553568),(674,1876184),(676,1080969473349263407),(677,13577312604388663779376),(686,197919140020263),(689,1135039063399415980),(691,15101255875),(693,7383693401798483610300883088785451),(696,13355924648408021327914),(698,15101263905),(703,13429734148749316948012),(704,72846340947973834312057026),(705,139104396075184),(707,129206509478086),(712,1080959577744744497),(713,1715904447336759322),(736,4317051569788667977746),(740,73451099005688527476924616),(743,8633913992245169733770),(772,1562766664964194318),(778,14351864145614343323654),(779,120410415939723),(780,14499438098204019736582),(781,1825580289944514897476308764278790),(782,117269494144196338226946082),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,1445717610041507888),(787,5111761502069282085085689812615227),(788,3547451),(789,8855491084563197567006),(791,3350797),(792,9298167906338033598497),(793,123315045737123898500702274),(794,3449113),(795,96768164479022),(797,123709487841433),(798,3514653),(799,3547421),(800,3121439),(804,932333094467485835),(805,3547423),(806,1982551),(807,3186983),(808,14647165200672710262850),(809,788217906391629963),(810,824246703410585742),(811,9298140884736309698590),(812,3350823),(813,19647258394225192691089440),(815,3481903),(817,3547439),(819,2842927),(820,19647258389718843613388814),(821,3383611),(822,32340979549718945017839630),(824,981897976048525402),(825,76171255940842583156785352),(826,80273610948709),(832,3547457),(833,14942313105852063088706),(834,2028448957264014187361744988487686),(835,711649014735487006),(836,80273610948710),(837,121198982830940527811690562),(838,1089951383434608754),(839,15052993570294320398402),(841,1089990971021189321),(842,3383631),(843,3481935),(845,282280555275775397087943393298),(846,968374537145081902),(847,1080944184179867760),(850,2842945),(851,1135039055814991951),(853,3514715),(855,702641815480746012),(858,3514721),(859,1053922586415644778),(861,3383655),(862,8892199938323725557814),(863,7121262966551993917494),(864,2974017),(865,3416427),(866,2974043),(871,963884133133967499),(872,34156139382775536758947882),(874,1080987066475610142),(875,72846340898429289400500397),(878,35365286459720864111280180),(879,1135013220513423484),(880,26296350451642499535708185),(881,11585118278274758623261),(882,1441205211435073561),(883,824256598411174023),(885,3416445),(886,8892357563211104788625),(887,9298240005718076661856),(889,3383659),(893,1441187618846146589),(894,1053962174002225353),(911,684627416971264024),(912,932333094467387531),(923,1008893188151312417),(928,1562817794536857632),(929,1135039612953886923),(936,7932924198398517813393),(940,131955221250145),(945,132505983885488),(946,869298093987979421),(963,932341339932188702),(965,819735405792378934),(967,837749804301860922),(969,864771402066083904),(970,1053962173465329862),(971,106113409007632),(972,5801323809674264364125649811922976),(973,240188176272918688670088126495),(975,981864992377716826),(977,1008886590141939808),(978,9298244509316563935374),(979,14315123807345938333762),(981,1292583126337929242),(982,123617277192009961460531234),(983,512550096525354522710328467478),(985,4612172457219889520669),(987,1135006073687965820),(988,62568626423976765698785326),(989,1026942225236975816),(990,544759813907237043329574289551),(991,1089990971155439762),(992,932333094467453073),(993,12765561280206010277917),(994,123709823328401),(995,27808651491859996669722653),(996,8966090515553747280019),(997,116009685147786),(998,7932942212247137140871),(999,9335137988668561154249),(1000,824246703410593939),(1001,972895731106373779),(1003,1026944423790395552),(1009,14362787926),(1023,856720401243413320762238025787),(1046,238048629882912),(1051,1008911880251736097),(1055,106114483200145),(1059,1085463728604979342),(1067,65289927079803932852248712),(1068,1008911879848984609),(1074,14631485530),(1076,8892109854235006476430),(1079,15705227370),(1080,16174620817),(1100,76472970819354333613318338),(1106,720663361889706131),(1117,12322780866295170981919),(1118,309519165923766780676683456544),(1119,3383583),(1120,2629919),(1121,13892935819),(1122,563003285641371677),(1123,1292568831210160160),(1124,10551947470165694996502),(1125,6420237140058287759494),(1126,113813010899089),(1127,157784281055264),(1128,118761685901447),(1129,8264979067335235330075),(1130,139103322202272),(1131,3383599),(1132,981886980193509403),(1133,932341341542989959),(1134,79172421337185),(1135,131951059845217),(1136,1080950781651984414),(1137,113813078196363),(1138,68916594069877852527411339),(1139,13892804747),(1140,129206509478030),(1141,118211392708743),(1142,113812742398087),(1143,1441214007527989280),(1144,1292559484488859662),(1145,864770300876431424),(1146,10551947470165694996494),(1147,86441775180659589822799886),(1148,11142315338119512449038),(1149,7121262966551994310710),(1150,1013406134097330321),(1151,968374535870169230),(1152,76171219020332837369381058),(1153,7870367245624612272400289526726688),(1154,109413085282471),(1155,14508844018487257410519054),(1156,8892168412026620747834),(1157,2170378777931900061016850704842769),(1158,37782510824073876090470431),(1159,927841585306451985),(1160,19647258394216945615552526),(1161,123708548309145),(1162,15100805273),(1163,107214665932886),(1164,968361891486449817),(1165,119311374606538),(1166,932341340871843994),(1167,963850593868234838),(1168,3121473),(1169,2892097),(1170,3383643),(1171,29319845736440270149992480),(1172,2842939),(1173,3416379),(1174,1292566082363932698),(1175,1134987379708313724),(1176,6862904954082770862138),(1177,9335079445721964413122),(1178,4169256920475211399182),(1179,788217356233130129),(1180,1013412731167121555),(1181,986407080079843475),(1182,7084265876919165763648),(1183,534855082268526168386226962446),(1184,788217356300238987),(1185,842269348257251467),(1186,14430003350),(1187,932341340804694166),(1188,986406526632845459),(1189,2892111),(1190,3416411),(1191,139104530268376),(1192,2744607),(1193,139104395829424),(1194,1085473624679514269),(1195,1139543209829310624),(1196,7637843854910089724038),(1197,117661167575174),(1198,113813211955339),(1199,119861331779735),(1200,1134992872366907451),(1201,837755299443515453),(1202,8929061886975671803965),(1203,932332544577454225),(1204,2398292919958622093326),(1205,972895730904776839),(1206,842269899086766219),(1207,14508844000472858901004302),(1208,9334975834338937225364),(1209,972895731307430035),(1210,1982678),(1211,837756402579324955),(1212,1085489020795371696),(1213,3481969),(1214,1135030266030686301),(1215,968387732895309959),(1216,16174678125),(1217,16174678185),(1218,118211392684167),(1219,716158662750707862),(1220,968361341596418201),(1221,864788446912544912),(1222,981863891188064346),(1223,1695939),(1224,304924906046598412903152962284270470168716),(1225,94904624852840169098043423),(1226,1135037413930401964),(1227,113809588076679),(1228,2398346977998832664602),(1229,720663361889640587),(1230,968382784086392978),(1231,8412728725739107090582),(1232,16175169585),(1233,11142315338119445266446),(1234,19647258394225192691040270),(1235,113810661818503),(1236,8265127720761850642528),(1237,123708816728209),(1238,68917073721256414755258518),(1239,968376734893449369),(1240,7969961822627082592394),(1241,932333094467453063),(1242,48060594291948071934803992),(1243,118211393175753),(1244,3481963),(1245,1089984369185931361),(1246,981870487519322139),(1247,1441249191900184608),(1248,100063209406518),(1249,14020088508102268911676),(1250,18136064199188913963876366),(1251,1013428127551529110),(1252,15101239507),(1253,972895731106177177),(1254,73146875099734884410867846),(1255,68916704772862492213305538),(1256,68917073748282960992985282),(1257,7084252354570109820987),(1258,118211594215559),(1259,8412710711340798935190),(1260,7084373971557567135888),(1261,8855301946026721869968),(1262,8412728726839155589314),(1263,968389382498336903),(1264,7158178969948368552070),(1265,8154429271611320893634),(1266,7084387452663326171179),(1267,7121262956105425625142),(1268,8412728729038447247554),(1269,123709554942097),(1270,113812742332555),(1271,113812541137055),(1272,824256600021844102),(1273,6752292045284460093574),(1274,15101255840),(1275,106115020226720),(1276,2629913),(1277,1002758937318736161087940681743),(1278,1013397337668722827),(1279,118211594494102),(1280,6715398548333900587023),(1281,564568668145920504555537760450),(1282,788225053955334286),(1283,10551929440923711389721),(1284,27808651491856696322809878),(1285,981886983818403975),(1286,1094493471136538771),(1287,123709488251030),(1288,1441220604597633053),(1289,9298244509318241878237),(1290,10551803340134145040406),(1291,711654513233231905),(1292,12765709902292852490266),(1293,8264961087019841667105),(1294,29319845736440270149648410),(1295,8634058098081557733406),(1296,139104328810709),(1297,123709756276893),(1298,13893156939),(1299,1445776982931079200),(1300,932332544376094859),(1301,711652310853885985),(1302,4612172457769041362976),(1303,37782916796576828725092377),(1304,120410415964299),(1305,123709554892945),(1306,1558330689396105298),(1307,118761685926023),(1308,309514329630174497402702397472),(1309,13893189767),(1310,554655172496268449266531500182),(1311,15101296673),(1312,7969961829224957935810),(1313,9003092097240256929992),(1314,15101296855),(1315,532372856547274895651708911754),(1316,71032804581543957952528578),(1317,12765561280205473407007),(1318,596757829139745048578596815024),(1319,4612203982417885093917),(1320,10551893412126692425745),(1321,1878069771875614780),(1322,4612208486017445355549),(1323,842269349196734606),(1324,8633913992795529773222),(1325,1089971726681702514),(1326,1080977172481187894),(1327,6715331001493094449206),(1328,1080977172481572918),(1329,96768432914478),(1330,963884133335498891),(1331,1085491219953033423),(1332,70730204191756077487423682),(1333,157784281153568),(1334,2398346963154150572054),(1335,1094493471136735379),(1336,8412728714190879137937),(1337,968361891486376071),(1338,1445724207648178236),(1339,118207567044691),(1340,139103322202327),(1342,118211594018951),(1343,14020088509751939129436),(1344,8929206035155875692742),(1345,1558361475721682970),(1346,37782879876059936313434141),(1347,6715407572583371309199),(1348,8412710713539151020189),(1349,8929061901822569136274),(1350,11585037196439035723823),(1351,1026940026482163906),(1352,1135040163179331785),(1353,1441220604597854240),(1354,11806479192865622065184),(1355,16175136937),(1356,842273746773524627),(1357,7084346957107501006992),(1358,1008906381753442358),(1359,15101263965),(1360,123709488210123),(1361,132506990272685),(1362,1080963972637048849),(1363,1026942225639629000),(1364,1085484071449534637),(1365,4612208486566060326944),(1366,1080987069697146934),(1367,8966135552649733791891),(1368,1085497268139040913),(1369,819734303528837174),(1370,8597155634079757615298),(1371,932325396946477102),(1372,7084198277837396107289),(1373,15975290227836303171606),(1374,104580053358461655569883162),(1375,12765583798204147130397),(1376,309517654212968340240143351840),(1377,68917073748269213271957657),(1378,55012065360216020849647670),(1379,123615100291544634567647238),(1380,1441220604597805088),(1381,37781330205425513064038426),(1382,122407096840658888262115334),(1383,8412728729037172129949),(1384,8412728726288393060509),(1385,122105197422654854925770786),(1386,16980517057),(1387,29319808829438023770046493),(1388,1085463729074946190),(1389,981904030141407378),(1390,990891984317841462),(1391,9003105606938620502163),(1392,70730314890238766746239170),(1393,6899902026121131114550),(1394,27808651491857247890653213),(1396,94905289007702009469853725),(1397,106114416058422),(1398,708174850526816272957429399599),(1399,9003056068442566787266),(1400,19647258443765338347929626),(1401,1089990971020664967),(1402,8633913992245169840270),(1403,968389382431228047),(1404,968389382431228038),(1405,8080642291466648051846),(1406,837755300987322429),(1407,7158124910807975280774),(1408,968387731083485319),(1409,72846193360509345906360514),(1410,968361891486351495),(1411,11806208973588706598929),(1412,968391031765778567),(1413,968376734960574611),(1414,968361341193633816),(1415,986376289995858059),(1416,4746623653796788394650044915073158),(1417,309519165923789295375412863002),(1418,128107534688406),(1419,73146875099734884410867855),(1421,96718677547955175890878481),(1422,8080642278820653785222),(1423,11621863147636018077725),(1424,119311374540934),(1425,720663362090942603),(1426,1026926829725147308),(1427,1080977173152276544),(1428,1080987069697228864),(1429,16107880560),(1430,86445058993852977741291542),(1431,1982519),(1432,13825917006),(1433,15033876576),(1434,133049229394010),(1435,16107618416),(1436,1089933788496764957),(1437,105565330923584),(1438,14020088509750529499165),(1439,1008919578443644982),(1440,7600878300365559554063),(1441,932325396946477086),(1442,1080987069696950302),(1443,1982646),(1444,1876150),(1445,12987070831177165439005),(1446,12215107614),(1447,123159664451680),(1448,19647258443769185967489047),(1449,1089970077414260850),(1450,837768498281513018),(1451,788217906391621767),(1452,8412526042313250930856),(1453,837748702038319162),(1454,927843785403801658),(1455,133053457334386),(1456,810742502202261534),(1457,864790096045736000),(1458,58034896418080613427060769),(1459,1008911879311581248),(1460,66496823744058005491163275),(1461,132502963724459),(1462,58035339139943329654644769),(1463,87421443252359),(1464,995415378779332754),(1465,6862977020473640075402),(1466,139104395583661),(1467,123314123386405014953541657),(1468,9298172442926029996188),(1469,8264857502583775559738),(1470,837748703112208442),(1472,1080983771161567322),(1473,819751900950118559),(1474,968361891486474387),(1475,8412728725738905682080),(1476,8966086007002491936902),(1477,1292601816894627872),(1478,1080977169931051024),(1479,968370137823658119),(1480,7932924197847889428614),(1481,968374537145409671),(1483,7932924197847889485967),(1484,1089994819513245842),(1485,37782289463144990367801358),(1486,1053921484756230223),(1487,1090003060883603553),(1488,2957607),(1489,927825093705531409),(1491,131956429406352),(1495,1085496714558021774),(1496,8892141388778314014750),(1497,65289410570967669760229521),(1498,123709555220625),(1499,132506721837225),(1500,10604142622),(1501,16241639454),(1503,12765628834750780792858),(1504,14362591262),(1506,579422739580835977185191280774),(1507,76473561164692741804105885),(1509,9298212923638247186507),(1510,6752183951195412414550),(1511,8302021236950171861131),(1512,96768768655499),(1514,8412728719690920362137),(1516,106114416099358),(1517,7932942225441410891910),(1518,8634058125027780444298),(1519,125909115519128),(1520,10551893420373096783894),(1521,123709823377553),(1522,73146875099735434166681735),(1523,14362820666),(1524,4612208486566060097565),(1525,128106460790951),(1526,1135020365459718241),(1528,1085484071449370769),(1530,824246703410618515),(1531,579421832738865784024302960774),(1532,113810930253963),(1533,7084252339176946802713),(1534,123152886448207),(1535,8412728726838350250144),(1536,6494042138999046414478),(1537,824246153520562329),(1538,58639654547857848767987850),(1539,824246153117777944),(1540,4624869764775942602002249773301894),(1541,5387097863744826253409),(1542,1990883),(1543,12765628834200420999194),(1544,139104395591853),(1546,7637744776267170939016),(1547,68917073748281861346967709),(1549,702630268192399451),(1550,8412557571359201657000),(1551,1026919682631073959),(1552,1012654900665982928595003260938),(1553,1085463728873414795),(1554,6936818042713054355603),(1555,7932924197298468274200),(1557,87421711687819),(1558,54408008319310178454085665),(1560,1026919682631098536),(1561,927840490828922958),(1562,80273610948723),(1563,1982659),(1564,12214755382),(1565,14630674522),(1566,981870484633411611),(1568,12483190842),(1569,1974501),(1570,8265123242997524987979),(1571,1008905284121591904),(1572,264946977058585753522872246294),(1573,80273610948663),(1574,8633913996085943459883),(1575,702645114417979425),(1576,711654509138894875),(1579,225322920576877649162462814222),(1581,98967590600806),(1582,264946673646399610962649014289),(1583,869298093987979409),(1584,11806425149670160719904),(1585,292759816382890001),(1586,1085463728873529489),(1587,27808651491857247890653210),(1588,10551749296938616569873),(1589,86441553675605619815735313),(1590,86441406191725022686732313),(1591,123315045737123898500644930),(1592,720663362091032723),(1593,14020088509750865256508),(1594,788217906391629969),(1595,932341891634380939),(1596,932345739992227975),(1597,6899906537966760255622),(1598,824254950418817166),(1600,1067478468093370536),(1601,18777373921608059592012752877174996998),(1602,87421241901083),(1603,63145348290970494991996903881989120026),(1604,34458075608699324796076050),(1605,16174882992),(1607,16175169705),(1608,1026944424797028512),(1609,8412728729036769198237),(1610,1026944423119028381),(1611,15033327712),(1612,122406174417886809864421391),(1613,1026944423119020189),(1614,16242180192),(1615,9335079445720152416401),(1616,96723363809133160428855328),(1617,12214992912),(1619,132506990272657),(1620,100065222598735),(1621,16913186940),(1622,86441553765684210439553055),(1623,1026944423119003793),(1625,12885614656),(1627,117269973917192982993895490),(1628,1753270),(1629,6863008500583537827867),(1630,264946673867810079443064709137),(1631,80273610948695),(1632,14631223386),(1634,864776900026572833),(1638,810742502202245148),(1639,1080977172749623354),(1641,9298212975316300472413),(1642,41875144472763757057525538908229812372),(1643,139104395698349),(1644,2072790),(1645,1089984367172657249),(1647,16241918016),(1649,6899798441129537486876),(1650,1491059),(1652,10551803340134145040398),(1654,8855491099955487432747),(1656,7600896314764337471503),(1657,15704416362),(1661,864774697848676383),(1662,711652310518341665),(1663,10200997912),(1664,12215058456),(1665,14362869824),(1666,981883686357368922),(1667,711654513232846881),(1668,133054732230734),(1669,16242032718),(1670,8855247897882786537551),(1672,869298093786652817),(1673,7895891089862395871265),(1674,810742502202146832),(1676,711652310518079505),(1678,7464550728467797728579036809797680),(1679,7600761203479598972961),(1680,8855139800491848491041),(1681,264946977058585738679398121486),(1682,1794262),(1683,1794135),(1685,1753275),(1686,9298140900131283918875),(1687,132504910127280),(1688,113812742217867),(1689,8892109845987662585992),(1690,7637843846113057095727),(1691,8117553796212875042955),(1692,9298212957725321977899),(1693,73147649876501728507117714),(1694,73147797509002763210965142),(1695,73147982048501094344409238),(1696,599228268941320964869400477830),(1697,16107069552),(1698,16242311280),(1699,16912449651),(1700,5801308950768048777592174132060182),(1701,1134986279256989793),(1702,86446239720617418101612558),(1703,16241590296),(1704,113257281798241),(1705,86446239585456102966550550),(1707,932333094467510411),(1708,14362574876),(1709,824246703410520199),(1710,7932924198398517723281),(1711,720663362091008139),(1712,824246153117778035),(1714,67705712670180088998838368),(1715,932345738918355079),(1717,86444025976190899132301334),(1718,9297870667660967288857),(1720,68917073739262014017183889),(1721,927825095786635288),(1723,7158178974346951868550),(1724,12987070831177367224352),(1726,79172421337167),(1727,14508844018487257410519057),(1729,1085468127255666827),(1730,864778000075071521),(1731,4543735173391625679787588941078664),(1733,6752224489640446550161),(1734,7932942225442417565830),(1735,7637740263871517638790),(1737,55314223010125689078906904),(1738,470970237928200221631537325737655631298570),(1739,56825306493165181198278796),(1741,864777996719628321),(1742,58034269170230913495998497),(1743,7416311777693990502540),(1744,824254399387844659),(1745,7932924206644854997131),(1746,6493961063209630810252),(1747,72846193157824270782759051),(1748,73147797450454318183530630),(1750,1031429878388105249),(1751,235299850911776),(1752,557138910998504083376164716682),(1754,8412728727938801459403),(1755,70729798237272470224715911),(1756,8929206034605582499975),(1757,4462655056206179551408873255616652),(1758,968387731620356235),(1759,15369773271),(1760,14497276099),(1761,120410416078987),(1763,13577312604388730609711),(1764,702645114417717281),(1765,968370137823649937),(1767,1053962173263995015),(1768,932333094467477639),(1771,9298244509316899504322),(1772,1094498969097773234),(1774,1013412731167056011),(1775,309512818472836928721450778650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168253dc1a50425 0x4844b94ae78bc6 0x11fc1a08a7a92e7 0x24c02a89e3156a) (w 0xcf44b98b970d1a 0xce45a982f9053e 0x13ec05c8ae704ae 0x167c2d0855f0ac2)) (q (w 0x52459787f3109a 0xcf416788288173 0x336a4f1cb2f0fe6 0x5244488a7b813e) (w 0x2d4c14980c095cf 0x26c419c834107d2 0x2c6659787f3109a 0xaf458c827714b5))) (q (q (w 0x1fcc5738c7d0576 0x2b9e05c88b5165e 0x8c060807714b5 0x12e453d8c7d057a) (w 0x89457384bd151e 0x228405c88b513c6 0x224459787f3109a 0x1cc10940b98292)) (q (w 0x122c34d4a7b8182 0x49c24d4ae788da 0x1fcc229848b10e6 0x1a32245c4a3165e) (w 0x2cbc3f988d11b7a 0x22444dd89751633 0x1a8a5bfc4a30292 0x227c09784ab0d16)))) (q (q (q (w 0x524448864d1096 0x1a2e094896a8957 0x1a8e2f684670a1d 0x1a2c15289f105fe) (w 0xf4c24d8b2f0fe6 0x1e0c0458861093e 0x1a2c152849b1b52 0x1fcc3c1808b10c2)) (q (w 0x55465b42ff965e 0x21c3d8884b113e 0x20a40ea80fd0356 0x224459787f3067a) (w 0x1114448496b8292 0x17e44414b958292 0x2e543d3861502ae 0x3f40d5896b101e))) (q (q (w 0x212c44f88bf05fe 0xcf441481d50f62 0x21c2ca81491122 0x1fcc43987830106) (w 0x19dc47742ff965e 0x1fcc19e882912d7 0x1246414b95965e 0x6b415580ff0202)) (q (w 0x22fc46b82ff035e 0x227c255873b172a 0x193425187b11096 0x1fcc19e882903aa) (w 0x5244488783165e 0x13ac20a84d085ff 0xf4c21c8860882b 0x105444184590792))))) (q (q (q (q (w 0x104c1ce8677124a 0x20a40ea884d1142 0x224459787f3067a 0x126c229849f0292) (w 0x1c62c68070882b 0x177c233858b0b35 0x2d42f58aec88cf 0x2f1c3ae804d08a2)) (q (w 0x1ec4425884d0b16 0x7541ce8677117e 0x1fcc19e88290f06 0x157c0a48891165e) (w 0x1852026c8b50bca 0xaac07f810104e2 0xaaa255c07d18c6 0x1144045842b0ad2))) (q (q (w 0x22e418c857f0956 0x2d4c1438467009a 0x1a5437585250672 0xe7433b867911ae) (w 0xed434786cd0d32 0xf2c20a86830f4e 0x7543d8849b093e 0x22443c1833d1052)) (q (w 0xd0439d84a3067e 0x193443982ff116a 0x212c59787f30292 0xba427d404d913e) (w 0x25a45a9871700f6 0x20a40ea833918c6 0x224459787f3067a 0x134143c0fd0292)))) (q (q (q (w 0xbfc45a833f0f06 0x2cbc3f9864d10e6 0x1fcc19e8828809b 0x17e423c42ff965e) (w 0xf2e05289ba876b 0xf2a20ac1210d19 0x52444880918122 0x52466d88908797)) (q (w 0x113c60a871688a3 0x1052233c1491122 0x12ae4ba84158252 0x21344508a8f0935) (w 0x1fcc197832d01d6 0x1e0a075c975165e 0x19ac1ab814d147a 0x1d744b286e50cee))) (q (q (w 0x39c06e80eb12e2 0x224417b832f04b2 0x2d4c17f83930292 0xd0439d833f0672) (w 0x3ae4078b2f0fe6 0x2cbc3f984ab0669 0x12ae58a8536865b 0x1d744b28395157d)) (q (w 0x213445083c912e2 0x79c19f833916a6 0x52444883410e76 0x2cbc3f9880f05fe) (w 0x14dc1e98cda8a6f 0x126c22980e901be 0x524448849f1442 0x2dd42f58883116a)))))) (q (q (q (q (q (w 0xcc44ba833916a6 0x37e59787f3067e 0x2f1c3098a2709b5 0x37c25184b90bc2) (w 0xcfc19c8b53109a 0x22441a0873b03ce 0x1fcc4ba82ff0292 0x2a3c06f44db965e)) (q (w 0x2d4c4ba84db0b1e 0x2cbc3f9833f0672 0x93410f88a1109a 0x1fcc42680eb065a) (w 0x167c25540df965e 0x149c30684a30bca 0xa7c14b81e71672 0xce45a9838f0eba))) (q (q (w 0x1b9433f86b5067e 0x1fcc1a0873b06ce 0xbfc0a48891165e 0x1fcc06f833112ea) (w 0xa5c14882b9165e 0xcfc19c8b5301be 0x37e2f68b2f0fe6 0x2e7a075c2d71375)) (q (w 0x136e15d82d905ae 0x1fcc19f833916a6 0x14de0a48891165e 0x2d4c06f82770796) (w 0x2cbc3f9833f0672 0x52426d889081bf 0xcfc19c8b5304ee 0x22440488b2f0fe6)))) (q (q (q (w 0x3fc31040918292 0x2ac04b89ba8797 0x25ca04bc1491122 0x22d416c82f9095e) (w 0x6bc0828873089e 0xce45a9884d0f06 0xd0439d81e7067e 0x5244488b2f0fe6)) (q (w 0x19dc45f807b05fe 0xc6226dc7170d1a 0x10fc21c88b51302 0x212c44f84a90a4a) (w 0x2cbc3f983410e76 0x37c45c81491122 0x13b457d88828a4b 0x25d443085250a4e))) (q (q (w 0xce45a9809f05ae 0x52444881e7067e 0x1ad433c86eb05fe 0x22e404b868d0cfe) (w 0x1fcc1a0873b01be 0x26ea292c091165e 0x25c29284db015a 0x25e04881491122)) (q (w 0xae226dc3051849 0x9d426d868d0052 0xb043ae880f06ce 0xe745088a930732) (w 0xcfc19c8b53012e 0x1fcc1a0873b03ce 0xbfc0a48891165e 0xa604880df1172))))) (q (q (q (q (w 0x9d415d88db01d5 0x224419f833916a6 0x1fcc12680290292 0x9641964097965e) (w 0x1fcc346824d0672 0x2443468097165e 0x3ae0148536812f 0x178c23386d71169)) (q (w 0x2bec49d83ed095e 0x23fc3c1815d1106 0x51c196833112ea 0x19ac1aa835905ee) (w 0x203c1b78a930cee 0x99414782750526 0xa404b800701d6 0x213406f88b90122))) (q (q (w 0x79c19f833916a6 0x2cbc3f983410e76 0xa617f81491122 0x46c3c18d8512d1) (w 0x2cbc3f980fd024e 0xbfc1c981491122 0x25e47881ae8123 0xa417f83931315)) (q (w 0x49c4ba40df851e 0x96659787f301d7 0xa3c5978a5b0fe5 0x17c2198450851f) (w 0x2cbc3f98975082a 0x37c14782ef116a 0x37c03d809681bf 0x1f5416082590f06)))) (q (q (q (w 0x25e13280fd0052 0x1fcc45083391901 0x22d44c1859f165e 0x191c32f82ab13c6) (w 0x3f401487d5035e 0x105204bc09704ca 0x2cbc3f989751186 0xa43ea808b10c2)) (q (w 0x3ac3c180970f06 0x1cea04bcb2f0fe6 0x7540f387830226 0x5244488b2f0fe6) (w 0x25e04b80df85fe 0x2cbc3f980eb0f05 0x12a4253804c81d7 0xa43ea81491122))) (q (q (w 0x9665af880e809b 0xa3e06f882d05fd 0x9a42be854b0ad9 0x11d4066868484d3) (w 0x23bc4fc81308527 0x1ec4425889f0526 0x105402180fd05fe 0xa3c35c8527010e)) (q (w 0xa43ea89e3009a 0x1fcc4ba811b0e76 0x224407581a9165e 0xe72147c0df0292) (w 0x233c0d542938cee 0x278c2248445051e 0x3f417f81491122 0x3ac01487d501be))))))) (q (q (q (q (q (q (w 0x361c1608286851f 0x28c44388693007e 0xe4c0a4828f116a 0x4a420a81a905fe) (w 0x1ec59787f30236 0xa43ea808b10c2 0x2b4a143c97501d6 0x2cd2147c131062e)) (q (w 0x1ac429384e909ea 0x3f414381af117e 0x37c0a4889101d6 0x244147839885df) (w 0x1f5417f87b1113e 0x25d408d873b0052 0x191431a8b2f0fe6 0xa1c0d788bf0cee))) (q (q (w 0x24607580df01fa 0x24434183e30265 0x227c293841905de 0x1cec0a488911096) (w 0x2cbc3f989750236 0x22fc35886450c6a 0x37c07e8287035e 0x98c6c3409181d6)) (q (w 0x10e443080930b42 0xbfc1c981491122 0x22d41608129082a 0x1cec048804d13c6) (w 0x2cbc3f989750236 0xa43ea80eb0352 0x162c03482a28267 0x1eb418888b916a6)))) (q (q (q (w 0xd9c0998b770c46 0xb0c45a833f0732 0x13416089e3058e 0x6bc45f86770122) (w 0x105408d873b050e 0x1ec4425889f12ea 0x5244488b2f0fe6 0x3f401487d505fe)) (q (w 0x3ac0d4809701be 0x1c5c63182fe8123 0x3f401487d50122 0x17a4458409181d6) (w 0x1a3404984fa812f 0xb044ba88eb1b1a 0xa43ea82cd0e2e 0x37e59787f305fe))) (q (q (w 0x108413184c309b9 0x2e42d0859f018a 0x25d447588710866 0xb04048884d1142) (w 0xa43ea82cd0e2e 0x25e43de40eb85fe 0x220c4ba84631276 0x6b447b868d028e)) (q (w 0x3ac03d80990126 0x1fcc42680df101e 0x2440a48891165e 0x1f5416687170582) (w 0x962099c2ff0052 0x96617f836906ee 0x154c293894b0855 0xabc1be824918de))))) (q (q (q (q (w 0x187c024814b0096 0x344331808b02aa 0x193c311864b17c2 0xd9418283b48097) (w 0xabc1328353101e 0x64083801f10e6 0x964569861d0096 0x212c44f839906ce)) (q (w 0x24459787f30f62 0x524448843b0116 0x51c17f82c3058e 0x1f543258be10cc6) (w 0x30200cc8610052 0x127c1ed80250056 0xce42f18b5300e6 0x15841cc81890eba))) (q (q (w 0xbfc59787f30abe 0x168416089750122 0x6435c85270582 0x660a488911376) (w 0x2e4150829f0345 0xb044ba856116a6 0x1d7418889a10b42 0x227c6378b4b0c46)) (q (w 0xb0c16387b11096 0x139c17f80290faa 0xb040a488910a4e 0x2e62c58a5a8097) (w 0x22e42d085610b3e 0x6433f86b50096 0x26ec59787f3028e 0x52444888610876)))) (q (q (q (w 0x2e43f940198582 0xe62025c561165e 0x41e63780b98f5a 0x212c44f804b1172) (w 0xbfc0a488910f62 0xa43ea82c70b3e 0x524448852705fe 0xcfc5a9414b8582)) (q (w 0x41c45c81558b16 0x149c0a585a30672 0x6b445f86770d62 0x227c16082c70032) (w 0x2cbc3f987b11096 0xa43ea808b05fe 0x52444888610876 0x41e1ce82fe8033))) (q (q (w 0x1a3c27b84e902c5 0x52e00186210c72 0x34400f80490c41 0x2f840d682ad0556) (w 0x58e04588bf11ae 0x22e430d88f9012d 0x34400f804909d2 0xaac34784f718de)) (q (w 0x58c5f081ad055a 0x41c33b88bf11ae 0x22c3d8884b113e 0x10e421d80290faa) (w 0x640a4889110c2 0x5244488019087a 0x4cc1ce401985fe 0x149c35c86810c96)))))) (q (q (q (q (q (w 0x6417f81491122 0x17b44688d40803f 0x1262cd86130bba 0x22c40038da11519) (w 0x203c1b785f51a76 0x1fcc27688830bf2 0xbfc0a48891165e 0x19ac04880290faa)) (q (w 0x12419c8154812f 0x2440148b2f0fe6 0xc7c5a9404992ea 0x4ce66b859b0ac2) (w 0x12c2c4861115dd 0x25c45c80490266 0x139c42688a112ea 0x6408386770093))) (q (q (w 0x350200fc783003e 0x25d406f85a10bc6 0xb3407587170132 0x1fcc00c801f0582) (w 0xa43ea82ff165e 0x34f200cc7830122 0xd0439d804d01be 0x2cbc3f9849f0936)) (q (w 0x21cc25180910052 0x31200fc0190c9a 0x322c1ed404b94f6 0x2d4c1f4804b04ae) (w 0x52424f83390682 0x1fcc19f80910726 0xb3438b82c1165e 0x21cc17f80290faa)))) (q (q (q (w 0x64251801f0c9a 0x1341a0873a8097 0x6459787f30096 0x134c3528a108033) (w 0x6fc0f681470eba 0x24417f8b971aba 0x22442768b2f0fe6 0x2c641d0404b8292)) (q (w 0x220c0258b7e812f 0x25d424d897308b2 0x128c0488b2f0fe6 0x11a2025c0190916) (w 0x126c69e83130bf2 0xa40258975093e 0x128c59787f30122 0x126c2f68d3c8097))) (q (q (w 0x2440148975093e 0x22e4062cb2f0fe6 0x25a025c4a30096 0xc4c462875d02d2) (w 0x2a4424f849b1a7a 0x224406288b912ea 0x24401482ff0292 0x12c59787f30032)) (q (w 0xc4c4ce8d3a812f 0x12429340c58922 0x2a4c33b867f0d6a 0x224402582ff101e) (w 0x28c34640498292 0x2cbc3f98c7b17b6 0x37e4ba80910052 0xa406289df0092))))) (q (q (q (q (w 0x6459787f30122 0x2be2024c09712ea 0x1d72062c0070626 0x36bc0b586b51696) (w 0x2a2c0df89d508d2 0x203c1b789cd162e 0x12c17f81491122 0x1240628097095e)) (q (w 0xa4048801912ea 0x26ea075cb2f0fe6 0x640a48891172e 0x1d72099cb2f0fe6) (w 0x224409987cd118a 0x6402582ff0292 0x641ed899c8033 0xa402480c501d6))) (q (q (w 0x12e459787f30122 0x166a00cc975012e 0x12e2c480498bc6 0x25d454780191172) (w 0x6604b884d1142 0x25e0b481ed0371 0x34f2075c5ff16bd 0xd0439d804d01be)) (q (w 0x128c345849f0936 0x278c0488b2f0fe6 0xa43ea8019116a 0x1a8c69e404d92ea) (w 0x127c1e983390936 0x2cbc3f9809112ea 0x41a06fc0190052 0x1f5400c88b513c6)))) (q (q (q (w 0x3cc09a41078052 0x8ac316868f006a 0x21c64c86190c42 0x3340d540358106) (w 0x165a066c0ff0262 0x9041e885550276 0x186401a86910ab6 0x25ec1348449019a)) (q (w 0x235c35d86f30c6a 0x19dc33d867d117e 0x20c47488b1020e 0x212c44f844f010e) (w 0x278c0a488910f62 0xa43ea8019116a 0x13421488ab0bae 0x37c54784130e76))) (q (q (w 0x1ec42689751142 0x2c741ff897e806b 0x7b43ae84ef1106 0x1fcc293844f0e2e) (w 0x22d40a48891165e 0x33602689750032 0x1e0c47f81bd079a 0x2cbc3f9807b006a)) (q (w 0x22d44f1809105fe 0x2a3c01487d50032 0x21344ba88a101be 0x23fc06681bc806b) (w 0x228406f8a8f013a 0x113c38b884d12ea 0x2444f1882d0d72 0x1fcc17f80290faa)))))))) (q (q (q (q (q (q (q (w 0x224400c88b5165e 0x15342cb40cd8292 0x203c156839b01d6 0x22fc137865f0cee) (w 0xbfc0d689070c8e 0x1f5400c88b513c6 0x52a075c8ab0052 0x23e408080ff04e2)) (q (w 0x22fc46b81af0556 0x22c407581070cee 0x1ec4425889f11d2 0x37c54784130e76) (w 0x1b6c42689751142 0x20b435c84490a4e 0xa43ea89e3006a 0x6445a804d05fe))) (q (q (w 0x3343c181491122 0x1a6c1fe84d881e7 0x315c27480eb04da 0x1ef4407888302ba) (w 0x3241898c7b01ce 0x24c04c89f10d1a 0x1c5c066878301e6 0x149c227844909ce)) (q (w 0x20b435686b90db6 0x37c5478413006a 0x1fcc44f884d1142 0xbfc0a48891165e) (w 0x6445a89e30122 0x175c4ba80290faa 0xd0402684291156 0x22d466d8b2f0fe6)))) (q (q (q (w 0x660a488910032 0x300c0b28b6f0d19 0x1cec3ae8717036a 0x79c0f081e90f06) (w 0xbfc048801903aa 0x2cbc3f981491122 0xa60cb80be8033 0x14c201ac0a115b1)) (q (w 0x90c10e404d9586 0x24ac32f8993055e 0x190c32382c50592 0x9bc03e8c6b18ba) (w 0x3260fa81b88123 0x27c2066c4ed09a1 0xa7406340df8dce 0x3ce0e5872681d7))) (q (q (w 0x3aa083c363037d 0x2460440eb852e 0x4ce5d78131801e 0x1c344468c5d0eed) (w 0xa140528bf8826b 0x158454b413b8502 0x16242af8a688293 0x263c2c1859f0b42)) (q (w 0x184c2f48ae08297 0x263c2af85990bbe 0x1ec33641558296 0x230c05280608313) (w 0x246a0cbc40911ce 0x1e545478b211b9e 0xa241ac41b5931e 0x734636421d851a))))) (q (q (q (q (w 0x9666e088328487 0x5a131cab50bc9 0x23d2134c011002a 0x348a136c15d0f56) (w 0x174462d4287953e 0x162c0a485cd16a6 0xa264a7859b0bca 0x316c2f385d116a5)) (q (w 0xa242b0858b051b 0xa242b0828c851f 0xd3c23d89ca851b 0x23fc1e485cb0c26) (w 0x239c2198a650806 0x179c5a3429d8146 0x100c3058426853f 0x31a2150c5cb0792))) (q (q (w 0x1df43888977117e 0x7c1ce85d10cee 0x2f1c2f68341142e 0xba4160829f0542) (w 0x179c16c82250532 0x335c116829d0b3e 0x157c2b0828f051a 0x179c66f8c430512)) (q (w 0xc4c3e98154803f 0x91420641558bd6 0x7c0aa8b46845b 0x335c2f382d90512) (w 0x7e147859f051a 0x179c00f88d112e9 0x7c19c8b46803f 0x200200fc98f0bce)))) (q (q (q (w 0x2a2a0aacd53165a 0x3422122c0070246 0xa2600f885b0bce 0x1f8a146c2791409) (w 0x7cc48f428f8676 0x247a0f9cb6f1856 0x1dcc49c8b6f1bba 0x20cc64a429d90ce)) (q (w 0x1dca150c1c110d6 0x79c0ea872d03e6 0x1f8a0f9c2a110ce 0xa7439642a1867a) (w 0x10740ec81e1038e 0x1d3a14ec2a11032 0x107440c829d03e6 0xe0418641f38542))) (q (q (w 0x344c1478818853b 0x7cc384886703d2 0x1cb4026874e851f 0xa8440c81e303ba) (w 0x7040f98709051e 0x13020f9c86b1066 0x2a1c15d40418082 0xa8e2638a32851f)) (q (w 0x1352155c7c51266 0x80402642c389de 0xe141c18b58809b 0xbbe20f842e8403) (w 0x14c2161c1530585 0x6e217fc53312f2 0x42c0dc430d94be 0xc5e0538b048627)))))) (q (q (q (q (q (w 0x10cc21a83e5154d 0x291425a8a02865b 0xd4e0e386fa8677 0x14ca1b1c5f31a89) (w 0x574406437d865a 0x33ec40e43819102 0xe1616782a88707 0x2eca1d0c5d10031)) (q (w 0x45c08643b583fe 0xa60c78028821b 0x1cd20c7c209018d 0x8263be888b039e) (w 0x1cc43bb81cd0705 0x248463943839b0a 0x254445d43cd8736 0x36b444443d197c2))) (q (q (w 0x1a603480c287c7 0x1d4a1f2c34117bd 0x223444988550366 0x6ce4be880310ee) (w 0x35721f4c98f105d 0xb5c11243fd83f6 0x122419e8cb8882b 0x10f633b8a928857)) (q (w 0x11460ae8b8b140d 0x1144233c3410e69 0x10ac41184891972 0x19ac21e442b8bae) (w 0x175c215877c887b 0x247407081bc8857 0x2fac2d04475815a 0xf561ea8a488917)))) (q (q (q (w 0x2b44f7840b1809 0x130659084348923 0x296224ac4951641 0x22b2263cb590496) (w 0x10ae2eb88650856 0xeb61d683af086d 0x93e127890511d9 0x24ca21bc14d1afd)) (q (w 0x14cc46a85310f9e 0x16b463944d99886 0x1bac1ab84db872e 0x574321892b129a) (w 0x26ca26ec4ed11ea 0x1c0c29e81e5180e 0xc1a27bc1c1000a 0x2eda183c031005e))) (q (q (w 0xffc21844fb8ac2 0x14de05481be8a4b 0x5f40538123037d 0x1556547801e8a97) (w 0x25622bec5471901 0xb3c676457f9a62 0x1dac0e287028b07 0x338a2c4c0cf0e92)) (q (w 0x2b54144458b82f2 0x168e0038d8c8b1f 0x301a2d6c1651b15 0x1c57d45cb9b26) (w 0xd613b80348b9b 0x26c22efc1eb18e1 0x13cc16845ff9b82 0x12161df848485a3))))) (q (q (q (q (w 0x284a105c20b1229 0x3704520460d9886 0xf764c783dc8c23 0x1514265461394ca) (w 0x186e6e08ab48997 0x352212fc25f07d9 0xefc2e443ed8352 0x187e00389f28b93)) (q (w 0x15fa098c23d0261 0x2b4588423d800a 0xc8e2a283228aff 0x280a2a2c5450ce5) (w 0x2c1ea462d9b82 0x18d62a08d9487ab 0x6f401784950a65 0x125604e843103f6))) (q (q (w 0x3122e4c3c70b91 0xb5c60040c58242 0xb3446381ac8c73 0x1084207464580fa) (w 0x198e0b589868c9b 0x2912336c5ef1939 0x2022339c4b50c5a 0x1a3a33dc5d70856)) (q (w 0x9cc07880650c5e 0xd640c5818d04d6 0x3c630484d280cb 0x8920c5ccd50341) (w 0x574607426b94ae 0x22cc1fb826c8c13 0x218c3c288851022 0x1a0e16c82f88c5f)))) (q (q (q (w 0x1e2a342cbcb1109 0x2cca346c6890bb2 0x1a4659b8ca3089e 0x1a5632186c30ae1) (w 0x1b2234cc3df15cd 0x12c442b469b9576 0x1aee27688628d47 0x2042076c10f01d9)) (q (w 0x1b364b0874706f6 0x369a35dc6bb10a5 0xccc0718bd11b06 0x7b46ad40e38252) (w 0x1b9e1b78ac08daf 0x2fd449e8b230f25 0x2ffc29946fb8852 0x1bea384cb79092a))) (q (q (w 0x1d2429e81c109ee 0x13de40e870303be 0x160214dc29b0b35 0xa8420e44818902) (w 0x20740ee870c8543 0x323a20eccc50ea6 0x18cc29345818b0a 0x1bee0938c268c67)) (q (w 0x1c5e1e988e3136d 0x14cc3e282a3154d 0x164c303473b919a 0x1d3e4d58b868b27) (w 0x2b442998bb113b1 0x1dbc3bd85e30672 0x2d342cf859b067a 0x1dce5228bc08ebb))))))) (q (q (q (q (q (q (w 0x275a2ccc5990c1a 0xbe423d8dd90616 0x29345b08a450b1a 0xce43ae85991306) (w 0x2ee43c185f30bce 0xecc3b7877b1606 0x183c2954599969a 0xefc0a884c51202)) (q (w 0x1dbc3bd8599077a 0x166c307860c8b33 0x157c19d8bc08b37 0x1dec2cc87730b36) (w 0x18c2fd45998ede 0x1d765578a6e8c1f 0x1be429e826f0cd1 0x1ec3c38b43044a))) (q (q (w 0xecc3ae46698ed6 0x2b3c296475d88ca 0x1c7437d84b7138e 0x26940e080cf03c6) (w 0x1be413782cd0cd2 0x1ec3c38b43044a 0x14b61c9876f0ef6 0x78c56786fb138d)) (q (w 0x1be43b7877b019e 0x18142f38784819f 0xc33282fd062a 0x1bac1aa835901ae) (w 0x19dc33c801d0cd6 0xb341cd89a50cb6 0x16943b0876d04de 0x38c31540038efe)))) (q (q (q (w 0x1b9c1808dd9135a 0xf241d987bb0582 0x100c1e982bb0f0a 0x10cc21a88c30bce) (w 0x1be40678003044a 0x14b4192876f0ef6 0x139c021877f0eba 0xf2436684230a72)) (q (w 0x8f41e98933159e 0x17cc3b4833d0ed6 0x1e1c465876f0ef6 0x1a2c34380591686) (w 0x107c4e7400394de 0x1dbc3bd8433086a 0x12d42428002819f 0x12140674003969a))) (q (q (w 0x2fa43b540038006 0x2e1c2de833d0382 0x1df42ec85e50ece 0x1e1425983eb0e7e) (w 0x14144f485030a0e 0x1dbc3bd800300c6 0x70a001cbc109ce 0x38e0e080cf922a)) (q (w 0xc2cc85ef1775 0x174442240039776 0xf9c5408cd88577 0x143411c8c371266) (w 0xbf629585050bce 0x14ac17e860b0bc9 0xc56190814485fb 0x20040a78c510e8d))))) (q (q (q (q (w 0x174c1504321987a 0x1216137885c8847 0x892259c5d70541 0x74437f450d98fa) (w 0x32ec3f2452d8fb6 0x18162518d788b33 0x18a305c36d14d5 0x1c5c446658be2)) (q (w 0x1bee2d28a908cd3 0x1bd239fc33d1945 0x1c0c17a81d90682 0x54c5df86ad1946) (w 0x1cfc381837b09e6 0x704298853c8e7f 0x1db664583c88ec3 0x1c9a3b9c1d10c89))) (q (q (w 0x1e0e38d873103c2 0x9523d6c1d90ea5 0x1ec605682bf134e 0x337a3e6c8e71451) (w 0x289413647cf8be6 0xa8e15189e884db 0x140428285f51bad 0x17d445345018a06)) (q (w 0x140445488bd0fa7 0x12fc27385330382 0xdec44b88450a06 0x141c3ab8505115a) (w 0x140612e8c5a86f7 0x3ca281c52d0ecd 0x208440a8703009a 0x1c14387804c81e7)))) (q (q (q (w 0x3cc0e681d10dea 0x6da079c5890a7a 0x340a088c0950222 0x359c1c1452d867a) (w 0x14da387c33d0382 0x5743b585378246 0x103a3eac33d028e 0x1451d859f0b1a)) (q (w 0x203e01389968fe7 0x34ac5b983e50011 0x974055824d000a 0xce4055824d057a) (w 0x107e20f8a3a87cb 0xa8209ac1351005 0x3ac1c848198cf6 0x1bb429e867a9053))) (q (q (w 0x22b2419c2a10b3e 0x22544458809008e 0x21bc2eb884b9086 0x19ea426c2a11656) (w 0x2f7457048578382 0x14c2430c00b000a 0xf542f3886110ae 0x1d8433d43d58542)) (q (w 0x131452485e715c2 0x26400582a1067a 0x145433d476187aa 0x14cc29581c10422) (w 0xcf41ea80990ec2 0x103a1eac2a10682 0xf541e18a3b0bde 0x230446443d5800a)))))) (q (q (q (q (q (w 0x734228467b9526 0x1dec2f3887b0f6e 0x8d411c88070e66 0x14b41a083d50476) (w 0x1c5f243d58542 0xf561ea897488a3 0x14da3b0c4b50d15 0x141ea8d671b62)) (q (w 0xa821eac761000e 0x34ac1ea88579a4e 0xdbc11343d58ec2 0x202442187a9115a) (w 0x1fcc16085d710de 0x16942f385ef0012 0xc41228339067e 0x310c19280a9086a))) (q (q (w 0x89469582a10a5a 0x91669283d507ca 0x179c2f7864d1065 0xcfc1278a8b066a) (w 0x1c621833d0672 0xf541f28d2b000a 0x203c51d82451a4a 0x2a3c2108048848b)) (q (w 0x310c122868b1476 0xd0425240498016 0x916251868b0542 0x10d2326c04911bd) (w 0x62a3b0c3d90152 0xcc03d8d4d0bce 0x1ad429384e7049e 0x3ec33b867f117e)))) (q (q (q (w 0x1c19c833f073a 0x2c241ec80490b22 0x1a2c25e82150946 0x1d840c283d5067a) (w 0x17cc09489df08c2 0x17cc150876111c2 0xa9402485d70742 0x149454740338c9a)) (q (w 0xf646dc83a1112e 0x264005868b0252 0x21920c2c9750066 0x22b44268d79080e) (w 0x19fc12286b50bce 0x2cac15088ef0bae 0x26402483d51a56 0xcc47581850066))) (q (q (w 0x2ac4c283e48067 0x1b042b7418587aa 0x224c377826f1526 0x1efc2f985e71006) (w 0x25fc44683f307fe 0x124003809911d2 0x1a2c547812913be 0x61411280331112)) (q (w 0x4d204cc00b07aa 0x1efc43b85f30ec2 0xcc44782cf000e 0x614112804907aa) (w 0x26409489df0d16 0x2a3c1d084610b0e 0x1a2c09483d913be 0xcc44588890016))))) (q (q (q (q (w 0x2d3c0c2822507aa 0x8941ea80331116 0x179c4154033830a 0x206c3ea8a1d09da) (w 0xe842f984610fee 0xcf441183d5103a 0x277c229868b0946 0xce019852d0252)) (q (w 0xf5401983410e1d 0x1260028db68067 0x93413a82d90571 0x1dec0e387548133) (w 0x82c2c441359042 0xcf40c2c1c3106e 0x71e0e386ae848b 0x100c03588c300c1))) (q (q (w 0x1e4a035c09311ce 0x79c2e541c7838e 0x8ce11989da849f 0x9d629988990a61) (w 0xa841cec98504a9 0x1f8403d8265091e 0x19ac52881ad06b2 0x8941a88677117e)) (q (w 0xdbc1cc836f0c8a 0xa3e4c1828e87ab 0xf545358b510355 0x17c400c43d586de) (w 0x59c04781b687cb 0x123e4918a92880f 0x5a292ca45174d 0x47c0928b0d03ca)))) (q (q (q (w 0x161e25e89ca8a5b 0x7240ed877d1a02 0xc942ed87e30bb2 0x16444fa888a8b23) (w 0x176c3f185d90382 0x17541f24591864a 0x89419488228b97 0xb042ec82d905ce)) (q (w 0x1b0618585ba8c9b 0xf2462d864d0ec5 0x158436085c50b8e 0x17bc20d83b30c1a) (w 0x126c2c783d3115a 0x172c03184290932 0xd442ec8897108a 0x176c3f185d50032))) (q (q (w 0x11cc651470f864a 0x28c04982250efa 0x316c1818223014a 0x179c2dd88ad0c9a) (w 0x128c660841b0766 0x12d44458979065a 0x17742b08a8f083e 0x172c03188450902)) (q (w 0x176444b85d50032 0x1c3c2ed87e30972 0x175400c85ef064a 0x107c54788d08447) (w 0xe5c333822c8607 0x28c052877d044a 0x1d8c21982c100f6 0x1c5c1e485ef0f76))))))))) (q (q (q (q (q (q (q (q (w 0x119422d83030d12 0x3304031822308a6 0x176c3f184e70b96 0x225c1a885d50032) (w 0x88e19285d9108a 0x1df411281d30121 0x330405180a50836 0x10cc651888b0bde)) (q (w 0x100c0358a450be2 0x175400c85db0fc6 0x176444a8843064a 0x126a048c0430446) (w 0x240422d85c50d82 0x163c2f7822d8766 0x176c3f18091151e 0x225c1a885d50032))) (q (q (w 0x10a419285d9108a 0x2a3c2c7822c8123 0x211444b85ef0852 0x3464136877c845b) (w 0x328c03d80a908a6 0x23ac1ec898513be 0x1f8c25e85d9101e 0x2b7a136c3250bb6)) (q (w 0x9b4468430388ca 0x9b619285db0fc6 0xc0c196c14918b5 0x211432682f88607) (w 0x106c1e185e7115a 0xd442ec822d0bde 0x175400c85db0fc6 0x171c196422d864a)))) (q (q (q (w 0x9b4344822d0606 0x17bc1d985f11982 0x17640488a451116 0x175400c85db0fc6) (w 0x1402048c223064a 0x186c13185a10b8e 0x12a436e422d908a 0x19fc35a8527094e)) (q (w 0xbb437284131556 0xd1c1b783c91a02 0xd142f288230abe 0x52462d83110b8e) (w 0x118422d8cc109da 0x21144218897045a 0x1f8c522888b0122 0x642f388ad0bb6))) (q (q (w 0x176419282230baa 0x1df41048c488293 0x216c33480fd023e 0x1d5c6158ca8845b) (w 0x49449286890586 0x3124293877d0d62 0x179c45684ed0946 0x176c3f185d50032)) (q (w 0x24442d83f7064a 0x1d5a131c0fd0bb2 0x9b60f282ed0f2e 0x34042ec888b0b22) (w 0x32143be42c3864a 0x2bdc4928a4b177e 0x8b429382630d62 0x106c66084ed07ee))))) (q (q (q (q (w 0x24442d85ef0be2 0x22b425e84a31116 0x1f8c2ea80190bce 0xb0c2ec83250bb6) (w 0x176c3f18a45097a 0x106a116c3250446 0x249c1fb82638bde 0x114c251809110b6)) (q (w 0x8b42308cc109da 0x175400c85e7115a 0x1f8c522888b0292 0x176419282230bb6) (w 0x76c2388756845b 0x704181c1e505da 0x52425e8d01045a 0x176c3f18a451116))) (q (q (w 0x5262ec83250446 0x12f42578aa905d9 0x1f8c522888b108a 0x176419282230bb6) (w 0xc0c680422d8292 0xbb60e083250bb2 0x21a420382570d11 0x7a40f087110eae)) (q (w 0xbb408a834d1046 0x176c3f185d9141a 0x70419285d50032 0xc0e1a68d9a85db) (w 0x222c11682ed0412 0x88c2ed87e3148a 0x8260a485d9064a 0x1145c5832b1ad5)))) (q (q (q (w 0x1ea444a88430eae 0x3692022c5d90efa 0x1c4403d82e900e6 0x216c5c58a51035a) (w 0xd3441180450efa 0x179c45682090122 0x222c2ea80190292 0x88c2ed87e3148a)) (q (w 0x3302022c5d9064a 0x1df4022815d0be2 0x175400c83250bb2 0x51c4c489bc808b) (w 0x8b43a084d2845b 0x147c2298cc109da 0x208c02281151396 0x291444584bd069a))) (q (q (w 0x179c45685db0fc6 0x175400c83250446 0xd3a022c2090bb2 0x52411882370726) (w 0x192116c325008a 0x11043cb875715fa 0x1ac429384390952 0x1ab4492863f0c52)) (q (w 0x208c2f7841b177e 0x210c1a884ed045a 0x222c048885b112a 0x22b42ed87e3148a) (w 0x175400c82230bce 0x11468082090bb2 0xe243b24065864a 0x208c1738065137a)))))) (q (q (q (q (q (w 0xc942e58cc1045a 0x98a032c1490bb2 0x1943be81031892 0x34042e58cc109da) (w 0x179c4568209008a 0x176c3f18a451116 0x88c19285d50032 0x1162ec809110b6)) (q (w 0xefc257845b0c21 0x172c0318a4480cb 0x175400c85db0fc6 0x11459b8bfd064a) (w 0x24619285d910b6 0x12d444581db04d9 0x1f8c25e8d010bb2 0x62081c3250bb6))) (q (q (w 0x8262ea81498bce 0x208c57e844f0f2d 0x1a043758a931386 0x13b429386b90d66) (w 0x128c25a81031116 0x33041a885db0fc6 0x642f7841b0b96 0x176410488ad0baa)) (q (w 0x88e1928045166e 0x17bc11186fd0a1d 0x175400c85db0fc6 0x2442e58325008a) (w 0x1a24051895c8447 0x13b4445422d941a 0x232418182c2846f 0x13b453f86f10c96)))) (q (q (q (w 0x33040228b371116 0x82445683250b96 0x17643be82230b7a 0x29fc3208a1484db) (w 0x14cc27387570382 0x1df4136852b15a2 0x3f41e983c9045a 0x106c24d8499146e)) (q (w 0x176c3f185ef0b6a 0x211444b8045166e 0x176410488ad0122 0xc9411185c50b7a) (w 0x98a048c5d50032 0x149c35986eb14fe 0x12d4081888b09da 0x88c2de80910946))) (q (q (w 0x172c6608209115a 0x176c3f185d9166e 0x1142ea8019064a 0x1adc02387928123) (w 0x24bc34f8675074a 0x8260f78b228207 0x88e385873f0ded 0x1a604781f900d1)) (q (w 0x31d20fcc4a51115 0x7bc505422d83f6 0x98e09281bd037e 0x96a136c1ef1709) (w 0x8143a742c396d6 0x2a6054826285cf 0x194a131c16b1311 0x122c21a42e982ce))))) (q (q (q (q (w 0x17c5ee42ed857a 0x2dda181c95b0866 0x1a9450c43118796 0x8345ea432b952a) (w 0xcb619e87ce841b 0x1bd21a3c33d0e45 0x1a044df434f85ce 0x13542bb86ad0b3e)) (q (w 0xdbc27987b302a6 0x1f2438b871e874b 0x18b43328a908797 0x101e25a8733148a) (w 0xd1a232c3cb1521 0xd1e05182110bb2 0x283410882e1015d 0x10cc05d83470e3e))) (q (q (w 0x1cd41e485211542 0x2c0c2958acf0a66 0x1ca425a88d108ca 0x37621a3c733080e) (w 0x17cc1854407981a 0xd1c23d8a0f080e 0x1cd41d084b50a56 0x18c46883ca8617)) (q (w 0xc2c29589330a0a 0x353c25a87290e66 0x152c1838b988617 0x12d424d849f0e3e) (w 0xd1e39181271286 0x1cd41a38a6f0741 0xd1e67f84b50e46 0x127a1e5c3d91745)))) (q (q (q (w 0x1cd41d08d01060e 0x2c3425a81750e3e 0x95c2d18bcc860f 0x283459743a18912) (w 0xc1c0df83a10e46 0xd1e25a8347161a 0xd1c1d0c2570e3d 0x2c3425a8307037e)) (q (w 0xd1e0518ba2860f 0x1bd41a38bdb1a01 0xc1c002817913fa 0x1f0a183c30b0e72) (w 0x2c1c33b8925153e 0x114c397871b05a6 0x126c0bd81670dea 0x340409388ff07fa))) (q (q (w 0x3418387250e4e 0xd1e25a830b0e72 0xd1c04780a31ae5 0x1c8a1a3c30b0e72) (w 0x12d400c85d51a7e 0xa941a38b0d060e 0xe8650683a0860f 0x89411689471ae5)) (q (w 0x1ce425a83a1060e 0x6fc1a38b0d0616 0x27aa183c347161a 0xf2c38f43a1896a) (w 0x1ce424f849b01d2 0xd1c25a8b0d0616 0xc1e1d086f5060e 0x1ccc0e181d1069d))))))) (q (q (q (q (q (q (w 0xc1c38e87270e52 0x291427383968617 0x232407e849b08a6 0x1c94183871d0e5e) (w 0x249445f84b50616 0x1cf2183cd4f0be2 0x1c9c33b8a930bce 0xc1c1858d4f0e4a)) (q (w 0x3402183cd4f0be6 0xd1e183830b867a 0x377a1a7c5db0e59 0x13ac3d343a189da) (w 0x2e1438f43cb89d2 0x26d21eccc2b14e6 0xd3a1fecd5b17ea 0x7041fe872307b2))) (q (q (w 0x1cc41c9878319fa 0xc2c39342df85be 0x1fc3f0430b85be 0x17cc00c407f8dfe) (w 0xe4e57b81be869f 0x821ecc1c5086d 0x33a2010c5330992 0x1f40a681c5125a)) (q (w 0x101e25a861087fb 0x27a221bc3b1076e 0x621f5c06307d6 0x7046b844658cd2) (w 0x4d60e18589026a 0x1fda238c2df0e4d 0x73437a447b8c4e 0x74438e44818df2)))) (q (q (q (w 0xd5a240c48103c6 0x34da245c15d06de 0x62252c4091512 0x16ec00c446188c2) (w 0x13ae2f7801889ab 0x62234c5a508d1 0x116c00c45018b86 0x117e22f801888b7)) (q (w 0x62235c5a508d5 0x16e400c45058b6e 0x152e2d285fa8a43 0x622b0c5c50031) (w 0x169417d43098612 0x16462d28a8085f7 0x1a4a2daca6f0031 0xfbc00c45b78b4a))) (q (q (w 0x16e62d289cc87df 0xc8a2ddc5a51515 0x169458b43238b4a 0x132e2d284ca8b87) (w 0x25d226fc5a509bd 0x169468545c58b4a 0x17262e480188b8f 0x2bca2eec5a51b51)) (q (w 0x169423c45e78b4a 0xc06180801888f3 0x62031c0630031 0x16942a245ef941a) (w 0x17c62d287be8a8b 0x622f9c6650031 0x169422845fb8eba 0x147e28f801888a3))))) (q (q (q (q (w 0x62032c0650031 0xa8c3e2401987d6 0x1fdc4c988248547 0x10721f5c81b0ed6) (w 0x6f40dc809d02ca 0xc44ce45a58382 0x41e0928007020e 0x291230dc6c50add)) (q (w 0x2724234462780c6 0x41e053810688d3 0x5e45c88c4b15c5 0xd3a316c10702ea) (w 0x2e443c546418baa 0x1936672834e8c97 0xfdc1008c1b09a1 0x21f444b88ad124a))) (q (q (w 0x174467985c70cee 0xd942f683670732 0xe4c15982b508a6 0xd3c2fb824b0b9a) (w 0x193419683051532 0x2c2c0df89470382 0x41c320864b023e 0x368c12a42018c5a)) (q (w 0x28413e81070c5a 0xdd464341078402 0x3a100c15309e6 0x1b8a125c2db05ae) (w 0x59c4a0427d963e 0x25144a0821e8567 0x1a6c2b7421f971e 0x20243be83f71456)))) (q (q (q (w 0xb6e2e8887d1046 0x16c42d384ad06a9 0xd542d58602860b 0x1b2437986290dd2) (w 0x22b41b783050ada 0x208c2fc85eb1012 0xc162e88ce5067a 0x368c16d80fd08f1)) (q (w 0xd04002800d00b6 0x9942e382850502 0x16a430042db867a 0xcec44584ed09a2) (w 0x17b44ca88ad077a 0x1bcc35586e905b6 0x21f41fb856f0d8e 0x17442e28845060a))) (q (q (w 0x171c14a854719ca 0x33cc2bb82650ae6 0xb443a442db8ae6 0x2a72182c825102e) (w 0x94465c833b108e 0x142a380450fc2 0xef414280570022 0xa0427d857d0672)) (q (w 0x5242b18995069e 0x10342b982db052a 0xa0427d857d0672 0xa540a48563069e) (w 0x339202bc57305b6 0x10bc1de895b148e 0xd3c1dc8a3b056a 0x1084219828506be)))))) (q (q (q (q (q (w 0x15c4ca88c30506 0x4ea140c2950ae6 0xa542b982810bda 0xd04672405780ae) (w 0x522141c1490503 0xa562f5887d0ba2 0x339215ac1e705bd 0xad462342db867a)) (q (w 0x29cc6b242df96c6 0x76c2ea8744865b 0xcf429181490616 0x3a425e849a8677) (w 0x45406480550306 0xcec2f585ed07f6 0x1d140e487670846 0x1e2a064c5ed0292))) (q (q (w 0x1bfc5c28c2b14e6 0x7040e781e50ece 0x1c8c1a186be8677 0xd5419d842286ab) (w 0x17b4064838d0746 0xc32064c1c10292 0x1d146158b6f0216 0xad40f08a1b0dfe)) (q (w 0x70406487db03d2 0xaac37f40c98a46 0xcee2e987e2861b 0x317a1aac1f11445) (w 0x1d9c3ed834b070e 0x1e2a1afc1cf03ce 0xd96539826d1856 0xe8c1c9c34511f5)))) (q (q (q (w 0x1f6c37f8745071a 0x7040f381e503b6 0x1f6c64f86fe871b 0x14543a281d903ae) (w 0x1fac391838d0fce 0xe2c575438d8fbe 0x1f9c288820c8717 0x1fac1c586ff03be)) (q (w 0x1f9a0efc38d0fbe 0x7840ee830d861a 0xc320eec7df0fd6 0x1f7c3f581c9038a) (w 0x7140ef8766838b 0x7161c681dd0fb6 0x1f6c57589571549 0x1f9c1c681c103d2))) (q (q (w 0x7260e287450a2a 0xa608880950051 0x6dc05f80670215 0x774047831283bb) (w 0x145c01e802914be 0x63a014c7eb0fbe 0xd0c57588fb00e6 0xf40148a1b0fb6)) (q (w 0x145c28a81c90dfe 0x1fac1c681c50e8a 0x1f9a014c1c10fbe 0xa40e085310192) (w 0x1f6c0f48adc8053 0x76c1a687228193 0x28fc0c7c7e70e8a 0xe4c1a58020838b))))) (q (q (q (q (w 0x63c0e281c1084a 0x7043ef87eb0fae 0x24543914021831e 0x8437f81d7038b) (w 0x860e08745031e 0x712063c8fb018d 0x7843f381c103b2 0x863a280210fb6)) (q (w 0x1e2a0c7c34311f5 0x1e2a0e2c08f012a 0x38602a80e1004e 0x31a0e4ca711435) (w 0x20a20eec1c10686 0x25c0b28d97063e 0x1fac0e48141027a 0x8401481c10fbe))) (q (q (w 0x1fac64a40298fb6 0x4f601081c10fbe 0x4f450d81c5017d 0xa63ed81c10052) (w 0x1fac01480750985 0x772014c0210fbe 0x840148aeb00e6 0x644088878a8053)) (q (w 0x704085814501ea 0x72401080670052 0x1fac0398aeb0fb6 0xe42088c0210fbe) (w 0x3840ce4191852e 0xd2447d8387017a 0x4e401081c10686 0x67664a8a1a81c3)))) (q (q (q (w 0x7043ef87eb0216 0x44407087db0042 0x724047819c8393 0x840e087df0fd6) (w 0x2fc08880e10fb6 0x2fa070c1110382 0x6720e4c1c10222 0x1f7c3f581c9038a)) (q (w 0x704070814501ea 0x1f6a0cec0210052 0x38418a819d018e 0xa60e080290222) (w 0x286c0e28a5f1149 0x840e0834d0fb6 0x1fac5388029006e 0x29c2063c0210fbe))) (q (q (w 0x3863f580210fbe 0x1f6c50d8a5f0375 0xdc01081c1070e 0x38406380290076) (w 0x4dc27c810a8077 0x840e08a5f036e 0xec0638029006e 0x31c0c780c28053)) (q (w 0xa450d87db0382 0x1cc575403b81c2 0x286c3ed80210076 0x1f9a014c0e10052) (w 0x1d943b381d308ee 0xe240d3829900f2 0x7043ef87eb15d6 0x32401486ff0042)))))))) (q (q (q (q (q (q (w 0xee01486ff0382 0x7a43f38913159d 0x1f7c3f587db0a06 0xec01486ff0042) (w 0x31e289820c8187 0x374452f86490f15 0x1d9c2ef81c101c3 0xec06387e703a6)) (q (w 0xa437f87eb0fbe 0x1f9c48780c30042 0x8401d80c3018e 0xa437f87eb0fbe) (w 0x1af429a8ba68077 0x3dc01487650282 0x6e401d81950326 0x324010810b0382))) (q (q (w 0x70408581b9032a 0x8401d80290dfe 0x13602687e68187 0x30c0b381390371) (w 0x30e01d80210382 0x30c3b381d30099 0x1bfc3f587df0042 0x2b0c51f404d8052)) (q (w 0x840e087df0fd6 0x74c07087668187 0x3d402680c30fce 0x70401486ff0076) (w 0x23ec1af40298042 0x79c3ed81e50dfe 0xa4391813d0fce 0x79c3ed83450042)))) (q (q (q (w 0x4f43f380290e46 0xa61718c8a8043 0xee3ef87eb195d 0x1363ef87eb1935) (w 0x30e16085770dcd 0x15e454a836f14e9 0x842de85010fea 0x5741f287e4818f)) (q (w 0x38628380628193 0x1fd2085c4b50a56 0x1f6c0a480c907aa 0x1fac01d86ff040e) (w 0x1343b380210fbe 0x14d201dc7d919ca 0x12d465c404d896e 0xee326803a8193))) (q (q (w 0x20543a581d90e51 0x4de2af8ab08223 0x20ea09cc27718ed 0x4f600580111b3a) (w 0x1a8a0a0c5d303e5 0x176c0f9418f802a 0x30ac53987928327 0x79c3d64195970a)) (q (w 0x6745fd881c833b 0xb3c312419d88e2 0x2d943d141a798c2 0x34820e2c0a1014e) (w 0x1e4a0e4c9f705e2 0x7a43c9417182e2 0x20aa0eec0170f46 0x6020efc6cd13a6))))) (q (q (q (q (w 0x36fc43541819856 0x8d411d8c5b0bae 0x174444b42078472 0x52214bc34f041b) (w 0x4a42284299841a 0xb7c6e58d14861b 0x8d45b181e907c6 0x81c44482390476)) (q (w 0xc4e10684ea85bf 0x21ec27682df02c1 0x316c2eb886b07ca 0x310c44e82071112) (w 0x2d8c14c87b706de 0x201c11c823b046a 0x58610683131136 0x34545fa8d5b0301))) (q (q (w 0x7a41f187eb0eaa 0x11c19481c103c2 0x226c0b08225059e 0x201c14c87b70626) (w 0x14ec1e383c50782 0x8d45b18841107a 0x81c44482390476 0x58614b8c43113a)) (q (w 0x5860b0833d1691 0x24c0c0cd9d0f45 0x17e423541e18a7a 0xc52241e9869e) (w 0x2f045dc845a840f 0x1c5c472842e841b 0x1a2c343820d02c2 0x2f0424b80e50926)))) (q (q (q (w 0x9bc679420d8762 0x8d62e888090bea 0x25a211cc5330a79 0x5743d5423b8582) (w 0x120455c8346852f 0xa5c46442998a7a 0x2bc11d82b8852f 0x1643e582210f26)) (q (w 0x3f414c843500f6 0x83419e80e50762 0x10bc08d84930d16 0x116c210876c815f) (w 0xb3c34f85d10b3e 0x1ec55b89690582 0x10d40b086890762 0x3f43c9871f039a))) (q (q (w 0x1a2c106833d01ca 0x2bc217811b0926 0x83629983828237 0x2be08d8d31015d) (w 0x39408b8cbf0219 0x434019812c821b 0x10c2086c0af01ca 0x10241228a2303c2)) (q (w 0x45e0e08005067a 0x14f4033805d033d 0x6140e0800503c2 0x11fc0e08535067a) (w 0x45c56d8b71061e 0x45e0a4881880bb 0x43402e846b03d2 0x174c1f280e5015e)))))) (q (q (q (w 0x2bc07281e90542 0x3940f4885680bb 0x2da2057c05d092e 0xefc4ad410d83fe) (w 0x39401780af061e 0x1fda017c05d092e 0x32e202ec1df0d9a 0x29421a40af805e)) (q (w 0x4b6048840c8237 0x203c346419f8f16 0x8f2017c02f01ca 0x46c057802f092e) (w 0xbe0578497005e 0x49c07281e90541 0x11f428740af805e 0x3944af830f077e))) (w 0x48c65f80ae8237 0x57c0e5005e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,123709890478110),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,576948975380735488864223248498),(15,1139543211373093056),(16,12214255649),(17,109962371203209),(20,132504641462417),(22,752189109372567687),(23,116012369559703),(25,13893034119),(26,1085463729074856075),(28,65289410570967669760229511),(29,123707273224246),(32,38884462676264130927638662805811617806),(34,16173719607),(35,20771479611373918284407259527203119136),(36,8634008573885799587975),(37,139104395927757),(38,1013430876867133593),(43,1941675),(46,1135012671697158205),(49,995415378846400626),(50,118211795861618),(52,7121235941104731431051),(53,113813211979915),(56,8892321548159524642955),(63,7600878292668978028559),(64,23878683284360327426474001),(70,1582191371073917348503010435743750),(72,483383),(75,842260552030011537),(76,8892172917275381571719),(84,65894390201300223350005895),(87,950373333110808714),(88,878307482668359705),(89,510083890325488161882828259462),(92,1012731670813146649328397598752),(97,71635385522569407101362208),(98,968387181864665235),(99,4969640997527514437385627900493872),(100,15101272246),(101,869298093920854161),(102,12765709902292852555850),(103,8301899612269288063009),(109,544757697290793403921059741836),(111,824256600021844111),(112,8302030246898272804978),(113,1013415479879106593),(117,851275448067432584),(118,64987511238522682488291475),(119,703177750965524787600633831443),(120,27808651527870649867649038),(121,864777999537676319),(129,343044507442738779007729504566237886537760),(131,118210050777247),(132,118477903405421912725274630),(133,1013428127484059762),(134,66496713050082214595928203),(136,878307490923741217),(139,8043744288722807308320),(141,1080983771699372183),(149,15237492540627860709402),(150,12483739703),(152,8412526041763293757582),(153,596758131740044746872449204366),(154,68010157901031067291451425),(155,1085497266058666129),(156,932341891634405515),(157,1053956124741828779),(158,8265019652512937033761),(159,6493974574008781381772),(160,14362239009),(161,41875550224940676663520618621694238746),(164,2072690),(165,9335137988668359827632),(168,16175169737),(170,86446239720617418101612566),(175,1950127362490720288),(176,229),(177,8377647825138995449960361045000223),(182,58035339135439730027274273),(184,58034195383254618657792033),(191,557139818393957665187208216715),(192,67706930159792552986853409),(194,105563720744993),(196,43223045924703183296651290),(197,5111711971772808855189187672096916),(199,564565645203929936007949082760),(200,9298023808194401697969),(201,14361747489),(202,64986847074673984699244608),(203,986402129592811659),(204,6973661979718022447240),(206,1008911880117485601),(207,837769596048064646),(211,34156139369243294849949728),(217,5111746643766496111482519551737903),(218,8634103167072442376396),(225,864778000343957537),(226,67706930236360894014677025),(227,58034195383254618657267743),(228,3914953236161782552844361813057569),(238,67706930105748257946779681),(249,14362001441),(251,4612095886679368613917),(252,1008889886260535383),(256,940939013525403961419945697309),(259,123709487824926),(260,869282149794168971),(261,15100747921),(262,7969858218942516101153),(268,2089335797133173826439968242941962),(269,2170465435547780508135207559380998),(270,1414190210337841178),(271,64986219916900675764797586),(273,539789010548616072404778049552),(274,1425454),(275,155186539809360769894013406615861155192866),(277,14905419600110310195234),(278,1013406134097363089),(279,9298140883638609731611),(281,1080969475833340048),(282,986390580693426219),(283,1008875042853593179),(284,7969858218942516035617),(287,132503030833198),(289,86441406191734919298015257),(290,100615918420001),(292,10847144912192706764806),(293,8412526042863006523531),(295,453134114898949621847144275996),(296,100066833784966),(298,819751350858530950),(299,118761685377159),(300,14497112150),(301,1049438780548047018),(303,968357492835819654),(304,37783101309053562094313504),(305,986406526565720217),(307,309517351501898090115840081937),(308,107212048482320),(309,842268247806033966),(310,968380033428332691),(314,9335079445721561710752),(318,37782326473739374294351901),(319,1058448728514674830),(320,1253491),(321,2072729),(322,1053944578930204810),(323,4564076983260720467581598351704078),(324,1139543211372970062),(326,1058442131310518414),(327,1085467577567010986),(329,226503757791264),(330,2072666),(331,27506087995559712257204246),(333,132506721853613),(334,477901379161649354257208656018),(335,2072758),(336,14362820694),(337,8412728727937257513105),(339,94902890714776554564698127),(341,9335079445720152088721),(344,8707921662516351344815),(345,788217356501565579),(346,1008889885924794401),(349,1597555),(353,8892380082308551925933),(360,37782879876059936313393181),(365,1581171),(371,8412728725738234290321),(372,788217906391654539),(373,7018308004812538888719964559761467),(374,8892262988718240293006),(375,121509928083654),(378,238048629981216),(380,1085484071449395373),(381,1135034663943438451),(382,139103322177709),(383,1085491218274975904),(384,8338887703498350567538),(385,579421832738865784026249150598),(386,4746593936584871744530098501935146),(387,1013428126544494616),(388,100617327632498),(389,123155503128600),(390,7932937721842857205875),(391,981902380739747986),(392,136129065463146919049809389030130734678022),(394,7969808679346279465096),(395,968370137890807943),(396,63140865383266934065693321275441217602),(400,8043618172539943247899),(401,9298239995821667450995),(403,45640344301230065883283487),(405,2535541388329872973888874172645402),(406,554662123266328911722218397792),(413,14362787955),(419,123709487775768),(423,1532018),(425,1441187618846138397),(426,123709756268701),(433,16107659376),(434,532372554278845430256670744630),(445,8302030249090315984943),(446,8412728729037641613454),(447,869297544030838929),(448,8855419042361449373723),(449,1008911880251703329),(450,11142342363015744405542),(451,7121294492848293650486),(458,190769629986848),(459,12765561280206010277919),(462,7933032296885276459150),(463,5111761502069281994993905250607162),(464,309514329630111447007919161370),(466,596724881225056973188738842653),(467,27808651527885493341773846),(470,13893132430),(473,1917155),(474,65289410557456870878118033),(477,16912924796),(485,117269494288334069109948482),(486,309520072249192106574746091552),(488,23879015370789649801011222),(490,450647955630083836779513987089),(492,17833426938439130755080209),(493,113263121064070),(494,117661637361864),(498,1794162),(500,1597518),(501,6369256037378551627566080588136495),(502,708167596529302768272017711126),(503,132505044328562),(504,972888033719558280),(510,18136064221712409658892305),(515,1013428127752896712),(517,129206509232267),(518,12483739706),(519,1053962173263995018),(520,1053962173398212746),(522,97318390079534),(525,15704965226),(526,1008911880117420065),(527,121509928083591),(529,14362820723),(533,76170370379994962885828640),(539,123709488218307),(542,1418702606461001760),(552,6863013050369096867955),(555,12470512451469814947858),(557,118211795902578),(559,117112149532786),(560,120410953375858),(562,968387179649851506),(563,12281757720),(564,1013429777086955635),(567,27808651527886044909617183),(568,1008911879848075288),(569,309514329630174494103362068497),(570,932341340871843987),(572,65894390196772981538078835),(573,5111761502069282085085691826634816),(576,711652313672458273),(577,23879015370781403396653070),(578,8634004010904221769771),(579,465519862336850895076083253388),(581,94905288935630121780789279),(582,37782510941182860168790047),(583,1589839392301080608),(584,8670902060383414247575),(586,1013423729169129617),(594,564566854351322172346376364171),(597,1080992018103337110),(600,8412692696941886718105),(601,14362820711),(607,1026944424662892738),(608,977398780776267910),(611,579424854020289055635369484460),(613,1135034664279015539),(614,1008925627905581208),(618,1099002567986659442),(619,8458074324795364698291946002014234),(620,9335137992516180656288),(621,517286689366230118061172669833153459150879),(622,2535585955985303143781221217329166),(623,121510196109427),(629,1925234),(635,67707483715257492971192353),(637,16174669993),(642,134704335839346),(644,66196547657538609962229900),(646,824251650273296430),(647,134156526485704),(651,9335079443521531822237),(652,309519165923766794971609792538),(654,1135030266232520860),(655,986407080079573106),(656,14161436786),(658,1080984871278067856),(660,1139536065151385760),(662,64985629549024475609833505),(667,932345738851205255),(668,129758144315562),(670,1008911880251637793),(671,277331515939597768003812868140),(673,29319845722916825407553568),(674,9298239998570714955891),(676,1080969473349263407),(677,1135035763589070963),(682,626470506071717885851318370496),(686,197919140020263),(688,16443416690),(691,15101255875),(693,7383693401798483610300883088785451),(696,13355924648408021327914),(698,15101263905),(703,579421832738865770831304278150),(704,132506923409577),(705,72544183090809514660061227),(707,118211594150041),(708,864778000343892001),(709,842260551895662620),(711,139104395919438),(712,8043753311868605218931),(713,37782916774041237999403034),(716,8043618185727237677083),(717,132506856521949),(721,968376736504201363),(722,67707483715244299234992161),(726,824246153520504977),(730,972895729294139506),(731,981902930159935603),(732,56221802904120042653270131),(733,6863013045421294633075),(736,4317051569788667977746),(737,56221802904120042653343859),(738,1753203),(739,13825368142),(740,1080987620057194610),(741,1794103),(742,986406529720049811),(743,8633913992245169733770),(750,63777699997721508306796659),(755,981902925864427635),(759,972895727683526770),(760,981904029939548275),(761,121510464962674),(765,1053960522586808434),(767,972895730300936330),(770,12987485177736650776608),(772,104576031409769848825667615),(773,1292568831142920221),(774,1135039612953886941),(775,76170960707363512923046074),(776,972895731106562248),(777,117661637345419),(778,14351864145614343323654),(779,120410415939723),(780,14499438098204019736582),(781,1562808451506716714),(782,117269494144196338226946082),(783,824254400059138195),(784,15089733908562725388294),(785,15089887040847405711394),(787,1013429777355882610),(788,3547451),(789,8855491084563197567006),(791,41875428490876228158385511650449162254),(792,9298167906338033598497),(793,8276094665860160089353458796740640),(794,57491484122092335728539755907505143818),(795,96768164479022),(796,788225053284245646),(797,123709487841433),(798,3514653),(799,3547421),(802,19647258389713345988214801),(805,7932816104309470052406),(807,3186983),(808,14647165200672710262850),(809,788217906391629963),(810,824246703410585742),(811,9298140884736309698590),(812,3350823),(813,19647258394225192691089440),(815,3481903),(817,986375740105891990),(821,3383611),(822,15772418144),(824,981897976048525402),(825,1026944424528691400),(829,37782289463144990367801366),(832,3547457),(833,1085484071449387181),(834,9298212975317508284491),(835,711649014735487006),(836,80273610948710),(838,100065357152390),(839,15052993570294320398402),(840,131956429209744),(842,10588913037351588585514),(843,3481935),(844,4206308057702352912402),(846,968374537145081902),(847,1080944184179867760),(851,1135039055814991951),(853,3514715),(855,702641815480746012),(858,3514721),(859,1053922586415644778),(861,9298140911124588765262),(865,3416427),(871,963884133133967499),(872,34156139382775536758947882),(874,1080987066475610142),(875,824246153520488583),(878,35365286459720864111280180),(879,1135013220513423484),(880,26296350451642499535708185),(883,37782916774043986778521632),(885,3416445),(886,8892357563211104788625),(887,9298240005718076661856),(893,1135039611745673331),(900,5111731788788256146312184233951377),(911,684627416971264024),(912,932333094467387531),(923,1008893188151312417),(925,68917073685208373128274065),(928,1562817794536857632),(929,1135039612953886923),(936,7932924198398517813393),(940,131955221250145),(944,118211392823431),(945,132505983885488),(953,2398346971400487780369),(963,932341339932188702),(965,819735405792378934),(967,837749804301860922),(969,864771402066083904),(970,1053962173465329862),(972,5801323809674264364125649811922976),(973,240188176272918688670088126495),(975,981864992377716826),(977,1008886590141939808),(978,9298244509316563935374),(983,512550096525354522710328467478),(984,932345190169264287),(985,4612172457219889520669),(987,1135006073687965820),(988,62568626423976765698785326),(990,544759813907237043329574289551),(992,932333094467453073),(995,27808651491859996669722653),(998,113810125013131),(1000,824246703410593939),(1001,14697709670),(1003,1026944423790395552),(1023,856720401243413320762238025787),(1036,9298140915528608497696),(1046,238048629882912),(1051,1008911880251736097),(1055,106114483200145),(1061,5111721873477040855380016698351648),(1068,1008911879848984609),(1074,14631485530),(1079,15705227370),(1117,12322780866295170981919),(1118,309519165923766780676683456544),(1119,3383583),(1121,13892935819),(1124,10551947470165694996502),(1126,113813010899089),(1127,157784281055264),(1129,8264979067335235330075),(1131,3383599),(1132,981886980193509403),(1134,79172421337185),(1135,131951059845217),(1139,13892804747),(1143,1441214007527989280),(1145,864770300876431424),(1146,10551947470165694996494),(1149,7121262966551994310710),(1150,1013406134097330321),(1151,968374535870169230),(1153,7870367245624612272400289526726688),(1156,8892168412026620747834),(1157,2170378777931900061016850704842769),(1158,37782510824073876090470431),(1160,19647258394216945615552526),(1162,15100805273),(1163,107214665932886),(1164,968361891486449817),(1165,119311374606538),(1166,932341340871843994),(1167,963850593868234838),(1170,3383643),(1171,29319845736440270149992480),(1172,2842939),(1173,3416379),(1174,1292566082363932698),(1175,1134987379708313724),(1176,6862904954082770862138),(1177,9335079445721964413122),(1178,4169256920475211399182),(1179,788217356233130129),(1181,986407080079843475),(1183,534855082268526168386226962446),(1186,14430003350),(1187,932341340804694166),(1188,986406526632845459),(1190,3416411),(1193,139104395829424),(1194,1085473624679514269),(1197,117661167575174),(1198,113813211955339),(1201,837755299443515453),(1203,932332544577454225),(1205,1855545173246074912),(1206,842269899086766219),(1207,14508844000472858901004302),(1208,9334975834338937225364),(1209,972895731307700371),(1211,837756402579324955),(1213,3481969),(1214,1135030266030686301),(1217,16174678185),(1222,981863891188064346),(1223,1695939),(1224,304924906046598412903152962284270470168716),(1225,94904624852840169098043423),(1228,2398346977998832664602),(1229,720663361889640587),(1231,8412728725739107090582),(1233,11142315338119445266446),(1234,19647258394225192691040270),(1236,8265127720761850642528),(1239,968376734893449369),(1241,932333094467453063),(1243,118211393175753),(1244,3481963),(1246,981870487519322139),(1248,100063209406518),(1249,14020088508102268911676),(1250,18136064199188913963876366),(1251,1013428127551529110),(1256,68917073748282960992985282),(1258,118211594215559),(1260,7084373971557567135888),(1262,8412728726839155589314),(1264,7158178969948368552070),(1266,7084387452663326171179),(1267,7121262956105425625142),(1268,8412728729038447247554),(1269,123709554942097),(1270,113812742332555),(1271,113812541137055),(1272,824256600021844102),(1274,15101255840),(1275,106115020226720),(1277,1002758937318736161087940681743),(1279,118211594494102),(1280,6715398548333900587023),(1284,27808651491856696322809878),(1285,981886983818403975),(1287,123709488251030),(1292,12765709902292852490266),(1294,29319845736440270149648410),(1295,8634058098081557733406),(1296,139104328810709),(1300,932332544376094859),(1302,4612172457769041362976),(1303,37782916796576828725092377),(1304,120410415964299),(1306,1558330689396105298),(1308,309514329630174497402702397472),(1310,554655172496268449266531500182),(1311,15101296673),(1313,9003092097240256929992),(1314,15101296855),(1317,12765561280205473407007),(1319,4612203982417885093917),(1320,10551893412126692425745),(1321,1878069771875614780),(1322,4612208486017445355549),(1326,1080977172481187894),(1327,6715331001493094449206),(1328,1080977172481572918),(1329,96768432914478),(1331,1085491219953033423),(1334,2398346963154150572054),(1337,968361891486376071),(1338,1445724207648178236),(1339,118207567044691),(1340,139103322202327),(1342,118211594018951),(1343,14020088509751939129436),(1345,1558361475721682970),(1346,37782879876059936313434141),(1348,8412710713539151020189),(1350,11585037196439035723823),(1351,1026940026482163906),(1353,1441220604597854240),(1354,11806479192865622065184),(1357,7084346957107501006992),(1360,123709488210123),(1361,132506990272685),(1365,4612208486566060326944),(1366,1080987069697146934),(1369,819734303528837174),(1374,104580053358461655569883162),(1375,12765583798204147130397),(1378,55012065360216020849647670),(1379,123615100291544634567647238),(1380,1441220604597805088),(1381,37781330205425513064038426),(1382,122407096840658888262115334),(1383,8412728729037172129949),(1384,8412728726288393060509),(1386,16980517057),(1387,29319808829438023770046493),(1388,1085463729074946190),(1394,27808651491857247890653213),(1395,34458075608697675058839570),(1396,94905289007702009469853725),(1400,19647258443765338347929626),(1402,8633913992245169840270),(1403,968389382431228047),(1404,968389382431228038),(1407,7158124910807975280774),(1408,968387731083485319),(1409,72846193360509345906360514),(1413,968376734960574611),(1414,968361341193633816),(1415,986376289995858059),(1417,309519165923789295375412863002),(1421,96718677547955175890878481),(1422,8080642278820653785222),(1424,119311374540934),(1426,1026926829725147308),(1427,1080977173152276544),(1428,1080987069697228864),(1429,16107880560),(1432,13825917006),(1433,15033876576),(1435,16107618416),(1437,105565330923584),(1438,14020088509750529499165),(1439,1008919578443644982),(1440,7600878300365559554063),(1442,1080987069696950302),(1445,12987070831177165439005),(1450,837768498281513018),(1451,788217906391621767),(1452,8412526042313250930856),(1453,837748702038319162),(1454,927843785403801658),(1456,810742502202261534),(1459,1008911879311581248),(1462,58035339139943329654644769),(1465,6862977020473640075402),(1467,123314123386405014953541657),(1468,9298172442926029996188),(1469,8264857502583775559738),(1470,837748703112208442),(1472,1080983771161567322),(1473,819751900950118559),(1474,968361891486474387),(1477,1292601816894627872),(1478,1080977169931051024),(1479,968370137823658119),(1480,7932924197847889428614),(1481,968374537145409671),(1483,7932924197847889485967),(1485,37782289463144990367801358),(1486,1053921484756230223),(1488,2957607),(1491,131956429406352),(1498,123709555220625),(1500,10604142622),(1503,12765628834750780792858),(1504,14362591262),(1506,579422739580835977185191280774),(1510,6752183951195412414550),(1511,8302021236950171861131),(1516,106114416099358),(1520,10551893420373096783894),(1521,123709823377553),(1523,14362820666),(1526,1135020365459718241),(1528,1085484071449370769),(1530,824246703410618515),(1531,579421832738865784024302960774),(1534,123152886448207),(1538,58639654547857848767987850),(1541,5387097863744826253409),(1544,139104395591853),(1546,7637744776267170939016),(1547,68917073748281861346967709),(1550,8412557571359201657000),(1551,1026919682631073959),(1552,1012654900665982928595003260938),(1553,1085463728873414795),(1557,87421711687819),(1558,54408008319310178454085665),(1560,1026919682631098536),(1561,927840490828922958),(1562,80273610948723),(1564,12214755382),(1565,14630674522),(1568,12483190842),(1570,8265123242997524987979),(1573,80273610948663),(1574,8633913996085943459883),(1575,702645114417979425),(1579,225322920576877649162462814222),(1581,98967590600806),(1582,264946673646399610962649014289),(1584,11806425149670160719904),(1585,292759816382890001),(1586,1085463728873529489),(1587,27808651491857247890653210),(1592,720663362091032723),(1594,788217906391629969),(1596,932345739992227975),(1598,824254950418817166),(1604,34458075608699324796076050),(1608,1026944424797028512),(1609,8412728729036769198237),(1610,1026944423119028381),(1611,15033327712),(1612,122406174417886809864421391),(1616,96723363809133160428855328),(1619,132506990272657),(1621,16913186940),(1622,86441553765684210439553055),(1625,12885614656),(1628,1753270),(1630,264946673867810079443064709137),(1631,80273610948695),(1632,14631223386),(1638,810742502202245148),(1639,1080977172749623354),(1641,9298212975316300472413),(1650,1491059),(1654,8855491099955487432747),(1656,7600896314764337471503),(1657,15704416362),(1665,14362869824),(1666,981883686357368922),(1667,711654513232846881),(1670,8855247897882786537551),(1672,869298093786652817),(1674,810742502202146832),(1678,7464550728467797728579036809797680),(1679,7600761203479598972961),(1681,264946977058585738679398121486),(1686,9298140900131283918875),(1687,132504910127280),(1689,8892109845987662585992),(1690,7637843846113057095727),(1692,9298212957725321977899),(1697,16107069552),(1699,16912449651),(1701,1134986279256989793),(1704,113257281798241),(1707,932333094467510411),(1708,14362574876),(1709,824246703410520199),(1710,7932924198398517723281),(1711,720663362091008139),(1712,824246153117778035),(1715,932345738918355079),(1718,9297870667660967288857),(1720,68917073739262014017183889),(1723,7158178974346951868550),(1724,12987070831177367224352),(1726,79172421337167),(1729,1085468127255666827),(1735,7637740263871517638790),(1741,864777996719628321),(1743,7416311777693990502540),(1745,7932924206644854997131),(1751,235299850911776),(1754,8412728727938801459403),(1757,4462655056206179551408873255616652),(1761,120410416078987),(1763,13577312604388730609711),(1764,702645114417717281),(1771,9298244509316899504322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x370c18783bf0c25 0xbc057812701ca 0x2bc072868c815f 0x125c4f6802f024a) (w 0x2bc65c402f805e 0x7ac174402f805e 0x3960518720815f 0x13520efc0a30411)) (q (w 0x2b420f0c4eb0766 0x33941f241e982c2 0xb9a104c33d03ff 0x5841e4422182c2) (w 0x8f60b089328477 0x267a14cc1610961 0x5844ee42df82c2 0xba60b08a4285cf))) (q (q (w 0x4a187c161097d 0x584007401382c2 0x260b08008801f 0x2a22189c161151d) (w 0x584294431f82c2 0xd0e0b085168653 0x30721a4c16116b1 0x584649435f82c2)) (q (w 0xe2e0b08c948713 0x36d21c6c1611861 0x584376439182c2 0xee60b089e88727) (w 0x2b3a1e0c161182d 0x58409943c582c2 0x4c60b081308267 0x6d21e3c1611649)))) (q (q (q (w 0x58415541b582c2 0xf260b084c68557 0x19ca1f1c161183d 0x5842aa43fb82c2) (w 0x10960b08b028843 0x1cea218c1610e11 0x5841be446b82c2 0x11de0b08c9086fb)) (q (w 0xa8a13ac16104e9 0x58400c42a382c2 0x11f60b08d708033 0x129223fc1610fad) (w 0x584125449382c2 0x63e0b0818e8497 0x2cca0b0c16113a1 0xea40664497867a))) (q (q (w 0x176442140cd8756 0x4b6192812c894b 0x12b641885d71085 0xd043fc82b51525) (w 0x3343568681069e 0xcf44098149109e 0xf9441a84a50fba 0x7040af40cd9072)) (q (w 0x139c26885330d5a 0xeac1d484b50a56 0x12943ee833d1026 0x33425683e5106a) (w 0xd3c3fc8149109e 0x57e27585fa819b 0x33606685d11085 0x208a15ac0630a55))))) (q (q (q (q (w 0x56c0d643a98ba2 0x3fc6104085810a 0x153c2b843ab819a 0x1aa434b89b91176) (w 0x42c40e44a587ee 0x1dac0ae83051432 0x12b40a4882a895b 0x1294681856504de)) (q (w 0xea441184290ed6 0x1e4a256c3f704de 0x522258c6d71856 0x12c45b344bf8752) (w 0x175c15080c50216 0x42e41182a50852 0xc12258c5ad0961 0xd4425f882b0216))) (q (q (w 0x9bc1d485650852 0x42e4118b3b095a 0x6b2182c5d90041 0x2540df44ad919e) (w 0x130e0f68750897f 0x6aa148c2910719 0x72c3b544c7925a 0x120624087270e06)) (q (w 0x2c63b780b10e51 0x131a09ec0150279 0x20fc36f44c782ba 0x1c2d680b289a3) (w 0x2ce08e8165001a 0x72c44982210e31 0x21443c28d6d039e 0x1b5c615892e8397)))) (q (q (q (w 0x27ec0d544d58b5a 0x21b20d7c0cd035e 0xa944f841f983f2 0x14062e883e489f3) (w 0x7b463a45039152 0x1ad4302849a8a23 0x145e0e08b848a27 0x2cac6a1815f166d)) (q (w 0xfdc2b585708a53 0x6ac04283aa8a77 0x2cac25a85b48a8f 0x86a2aacd43166e) (w 0x334310421b819a 0x15ae06686508ac7 0x18522b6c0cd0d1d 0x33430c456f819a))) (q (q (w 0xc6606683188ae3 0x2b322b9c0cd0db9 0x334563457d819a 0x86606682188b4f) (w 0x14fa113c0cd044d 0x334023453f819a 0x16a60668c98808f 0x58a2d8c0cd16ed)) (q (w 0x3340464163819a 0x17560668632811b 0xc421e5c0cd0795 0x29434f40cd819a) (w 0x17661a882a08623 0x23ea1c3c33d070d 0x6a419045db867a 0x177e19e89e68643)))))) (q (q (q (q (q (w 0x912144c33d0511 0x2db40b642458352 0x12c619e84b082db 0x1762210cad50841) (w 0x22f4405442b8856 0x17663fb880d1022 0x1dfc38986451049 0x256c1f3859a8c07)) (q (w 0x16e401784e5085e 0x12244738433014a 0xf94204800d000a 0x17740378196885f) (w 0x124c01784590476 0x26dc1f28011000a 0x1dcc112406f8812 0x10cc3be8977014a))) (q (q (w 0xdbc03784091b86 0x20244118711115a 0xcf421782a10ba2 0x17d42fc8a3107ca) (w 0x65e02a861680df 0x20dc2c4847d0385 0x70419e81bb0382 0x24c0518588885f)) (q (w 0x10be19e8011085e 0x11f61f282351349 0x1c0c3a4823507b1 0xf9419e847d0fee) (w 0x29411285491772 0xf9403d80930146 0x1740cb842f00de 0x10ca037c617067a)))) (q (q (q (w 0x124a0cbc409014a 0x8d62048011136e 0x1411a802f0bb9 0x65c1f285c507ca) (w 0x1be2f585f900de 0x70a0cbc23104a1 0x70441b858908d6 0x1be03781fe8463)) (q (w 0x7040e5863b0e79 0x754268882a8397 0x1c640e7873d0c62 0x1e140e5889303a6) (w 0x10ac2e880628397 0x29f42e741d38352 0x2e4c1268521000a 0x18ba11ac4eb0776))) (q (q (w 0x120a128c45308c2 0x2fb21ecc6851a5a 0x13ac128440989aa 0x1d7c20487850116) (w 0x1cf444281e715ae 0x114c23082251126 0x8d425184b5097a 0xd3c24f84a11022)) (q (w 0x218c19e882b0252 0x1eda128ccab0066 0xce419f85a10536 0x178c290849a8537) (w 0x4a4018829b066a 0x2a8c3db425184a2 0xbe214dc339067e 0x1634189849b08b6))))) (q (q (q (q (w 0x214415c829b0662 0x22b42eb88750776 0x178c2da429b85b2 0x15c13b859d125e) (w 0xcfc3db82d90536 0x22b42eb887504a2 0x9461dd83390776 0x9de0bc816700b9)) (q (w 0x22b40e98a450855 0xd4c3af41d38f0a 0x22fc21586770442 0xd3c6968811035a) (w 0x2144105873d039a 0xa6e19e882b0f0a 0x2a84273832705bd 0x22143c2842b148a))) (q (q (w 0xa6c03d843307e6 0x1cf40e6834f1022 0xcf441587850416 0x74c2738a3e8417) (w 0x218c34284a51496 0x22cc45688851022 0x13ac12882251a72 0x1c620e9c34f0f0a)) (q (w 0x74c10580f3197a 0x204419e882b0f0a 0x13ac4598885069e 0x242a079c251044a) (w 0x20443af805d045e 0xe2a0e9c82b059a 0x21440e981f183e2 0x2b941fb886283a7)))) (q (q (q (w 0x139c3af805d0862 0x1c645f181fb09aa 0x89469c80f303a6 0xcf427588b304a2) (w 0x3ce442834f1022 0x13ac01385f708a1 0xaf412e8130804f 0x74c18d833483a7)) (q (w 0x9fc126800516e6 0x108a105c24d004e 0x9c13f820b0252 0x181a013c4eb049a) (w 0x2092094c373043a 0xb46c7420b93ca 0x1e140ea882a805b 0x8762e9891e83ab))) (q (q (w 0xedc2eb8407123d 0x173a117c6890762 0xf2a0cbc285032e 0x5743fb427f8892) (w 0x15c408442859036 0xb5c16a853c8213 0x46401b83148537 0x5c29689b28573)) (q (w 0x1cdc41f8bd8857b 0x73c29182d59a0e 0x2e140ef82bc85af 0x1d1a0efc1c1189e) (w 0x2440dd858b1262 0xb5c0ef809d14e6 0x79419e80210382 0xd14616409183b6))))))) (q (q (q (q (q (q (w 0x6ee1a5874706fe 0xe345aa81690539 0x6ec1a28b85107e 0x7041a581db067a) (w 0xd140228d0c82d3 0x841a2883f1866 0x5a41a58091067a 0x47c12f80ea808b)) (q (w 0x344417280690d5e 0xd2c53981c9199a 0x76c0e080911a3e 0xd2c68a4045808a) (w 0x2441a28b8d12aa 0x7040f28045189e 0x11629181cf05aa 0x11602285230615))) (q (q (w 0xcb2034c3470e61 0x266c3d14091970a 0x29cc1a88b0b16f6 0x116022849681d7) (w 0x14c208fc5cb0041 0x27d4022416980c6 0x7044fa40458382 0x1161a680448377)) (q (w 0xe20e4c12d0041 0x95a01cc4bb0232 0x17c425041cf897a 0x73c0de41db893e) (w 0x21620e7c1250382 0x70453989b302d2 0x5a60e78125008a 0x127429784df0371)))) (q (q (q (w 0xac42c84b5024a 0x73c02281c1012a 0x1c0c0eb8748812b 0x2540de41cf9b92) (w 0x5a404ac1250382 0xfc204ac09507ca 0x1cc11d800907ae 0x2fa004c00b00ea)) (q (w 0x8e40e0803704ae 0x83404a80450382 0x1ce04a80450382 0x25402281c10419) (w 0xf140cd8038817f 0x2201cc00b0a6a 0xdc15c814501f2 0x2fc08c80390a7a))) (q (q (w 0x25402281c100e6 0x2429988368013 0x2604a80450382 0x2201bcd9b1115) (w 0x8842404009897a 0x241c181c30073 0x2604a800b008a 0x1ce231816f09c9)) (q (w 0x68c07b8191027d 0x6040338173021a 0xe0c00481c100e6 0x17f4022853d106e) (w 0x17cc2e88036812b 0x114004818100de 0xa641da40bf812a 0x5408780f5063e))))) (q (q (q (q (w 0xe0c04a850b017e 0x256022853d106e 0x224a05fc5eb0395 0x11404a85eb03aa) (w 0x14246cf823a812b 0x7040338059080a 0x11429e88370706 0xf40c74059875e)) (q (w 0x62a01ec50b063e 0x3b401e81a1063a 0x1640c080f508c6 0x20dc1c180090382) (w 0x17f41d780450a7a 0x5cc0b78180807b 0x20dc04a80bf007a 0xc1a01ec009008a))) (q (q (w 0x1e4c34381cd009a 0x141c00480450382 0x141c0e0804c80b3 0x1640088039007a) (w 0xa8a01cc03d008a 0x1140e185890022 0x1340e38686809b 0xf400480450072)) (q (w 0x5402281348073 0x14bc25b8480809b 0x5402685070442 0x1140e0803d0072) (w 0x2f3c6e487928073 0x15d4173816117c6 0xd5408889490012 0x1140e081b9022a)))) (q (q (q (w 0xf458e811e807b 0x137c298403d8012 0xf601e84610382 0x1abc0ec8b0d0371) (w 0x1360e089490012 0x13448c8b0f1b91 0x2c3c381404d8382 0x1e4c48c834703ae)) (q (w 0x24022804d0e92 0xf41aa81c11292 0x11c45868662807b 0x1143d1879303ce) (w 0xf40e089490012 0x2c3c42c404d8072 0x11402682630382 0x1e8a026c039007a))) (q (q (w 0x4540db808f02e2 0x114026819d083a 0xf40e089490012 0x5c44d4404d8072) (w 0xf4026817b02d6 0x1140e080391292 0x3a42c340398012 0x1140ce80390306)) (q (w 0xf608588248073 0x4540e080390371 0x6f201cc045033a 0x107408a8039011e) (w 0xe602281c1033a 0x1364a289ff0475 0x16601c84c30391 0x114004851703b9)))))) (q (q (q (q (q (w 0x216408a81c11abe 0x6ec01c8059008a 0x16663282248073 0x1a1c00b81d10f25) (w 0x19e15b8224802f 0x116c047c56103c1 0xf4c0178498812b 0x27c11240bf938e)) (q (w 0x3d6311856c81db 0xdc1c183410609 0x1140e089f501ef 0x89201cc03901f3) (w 0x5b40dc410d85c6 0x67420e811501d6 0x3e400480450382 0x652004c1bb0072))) (q (q (w 0x11c442c809103ce 0x3e40dd8009135e 0x260e080450072 0x130c3c58b0b1895) (w 0x25c09281ed1616 0x130c0cf40399856 0x30ac0f68a73170a 0xcf420d40398072)) (q (w 0x24602b859e808b 0x168412d82c30275 0x26604c8224812f 0x892075c48f1af1) (w 0x13ec11240f995b2 0x4464698876821f 0x4560888acb1125 0x205a01bc5d7006d)))) (q (q (q (w 0xab208cc81b195a 0x1e5208fc2af0b06 0x2ac188413585de 0x4ee2d885d48157) (w 0x89209fc0cd0ba9 0x13bc3e3414588a2 0x1bac26d848a82c3 0x19dc33c866b124a)) (q (w 0x29d41cc416986de 0xf0405f416d8aee 0xaac388416f878a 0x1a820b8c88b0e6a) (w 0x8920b9c4570ac6 0x31e411240498092 0x134c53b8d7882f7 0x190c45f894d0d62))) (q (q (w 0x182c0d6418b89da 0x65627687ae831f 0xf620a0c0090281 0x14ea0cdc8630116) (w 0x16bc361856b0d96 0x282414b864309d2 0xf6a0cfc3f71192 0x89424f8029061a)) (q (w 0x348c3cd808b0946 0x14ea014c3f702ba 0x253436186090b5e 0x190c2a384668343) (w 0x15ac2b686cb0342 0x67c07e802909d2 0x33cc44a87a90e22 0x5742ca85d10b8a))))) (q (q (q (q (w 0x171c21c843b0882 0xa62fe85e91882 0x351c27681691525 0x2d52014c0291882) (w 0xd220cfc33f0672 0x240a0d0c4fb17e2 0xf3c33b896f0ade 0xfb41e888bf0aa6)) (q (w 0x128401281988347 0x114c0d28af915ee 0xc4c49380fb00ea 0x119449f84a3097a) (w 0x56c0ab81a301fa 0x33c40208d23028e 0x24241fb81a1044a 0x1c0427583391016))) (q (q (w 0x1e3440287fb0882 0x204427687fd1012 0x52440c806500c6 0x153c34a40258352) (w 0x89469c819b195a 0x22b443188b304a2 0x1d60a484eb0083 0x13ec68a87050d05)) (q (w 0x16842f1825881f7 0xce407d82e30342 0x8940458b9a81f7 0x30ca0abc44101f6) (w 0x56e41784fb0d06 0x19bc22980fd0a25 0x9bc1ac846f098e 0x55c42e815b044a)))) (q (q (q (w 0xce4276836f02ba 0xa8403282a109d6 0xa40128075091a 0x3ea014cc3b004b) (w 0x48423240758882 0x56e244807482af 0x91c08485a7027d 0x6b44d180d302b2)) (q (w 0x19dc45f88d707da 0x1ae421c8a93121a 0x894045826f05ea 0xc94244806502b6) (w 0x214c43c879d10fa 0x20040a4888506de 0x9401484eb10fe 0x6a401481491032))) (q (q (w 0xa621f8d42804b 0x4fe01281098b8e 0xe54175415989d6 0xdbc276843f0352) (w 0x56e66781490d4e 0x217c43186bb04c1 0x333c0ad814910ba 0x4fe09f802502b2)) (q (w 0x5661468c7d0261 0x96012813f1701 0x294407d413f8cda 0x122408888031716) (w 0x8945c5879881f7 0x1940a4889301f6 0x12cc42a88030352 0x3540b940fb9116)))))))) (q (q (q (q (q (q (q (w 0x21435580890c12 0x19ec5c58daf11ea 0x224c1b7851909e2 0x215424487a10292) (w 0x3ec44784b310ee 0x44409f888d192e 0x9601288031116 0x226275808599ca)) (q (w 0x1041fb87411431 0x10340ae841b1662 0x2143ac8cc10292 0x9459980250112) (w 0x1d5c4bb818e804b 0xb8c04840418352 0x174438886891846 0x12bc30840858882))) (q (q (w 0x12e437d408988b2 0x173418680848123 0xce462d4085804a 0x1c441608bf11306) (w 0x9bc1b78081134a 0x17d42e88cf3115a 0x89404580910112 0x942f58c41010a)) (q (w 0xaec2e380290b8a 0x54406185a08053 0x216273831f0abe 0xa6012802907c9) (w 0x30e01283e5192e 0x9606181ff0049 0x295427985ab04f9 0x4fe31382a081f7)))) (q (q (q (w 0x64a065c3870195 0xe8a0a8c0210012 0xd9c10183450bb6 0x50c22785930dfe) (w 0x9bc3fa84ed0af2 0x1f943f38225008a 0xcf43f882090b32 0x56e09682db0292)) (q (w 0xd2c3a280cb0d21 0xcf40ad87f506ea 0x9941ce8b308197 0x1ec0658593087e) (w 0x32e42cc818b11ea 0x1f940ad849709da 0x1143fa85790412 0x35e2065c33d0fe2))) (q (q (w 0x111437586b10632 0x6ac32188bf0892 0x13b42bc80cb01fa 0x1fa424b80450fea) (w 0x8242cc87e50fe2 0x52419e87ed0ba2 0x4b419e87ed0ba2 0x1662065c33d02a2)) (q (w 0xb6c275415b87ca 0x25a065c0cb02e7 0x1f8404bc33d05c2 0xcf409686ff0882) (w 0x27c176418b8196 0x1945f883c6813f 0xcf4170809f1972 0x62c16d812d0fbe))))) (q (q (q (q (w 0x16620c5c0cb067a 0x63e096833d03fe 0xdc4223844b01e9 0x271416282c908da) (w 0x280462e847301e2 0x1fa4112826f0dfe 0x286207ac4ed0f12 0x10cc2bb83f30c36)) (q (w 0x64e03d8b410b3e 0x268c06c83f90431 0x253432f835b1432 0x191c14583711256) (w 0x315c07889c50c86 0x3d4178819311ea 0x2b543f287f509da 0x1fb43f4818f03fe))) (q (q (w 0x62c112826f025a 0x32c0d4833d008a 0x54419e8b3302e6 0xcf420640cb867a) (w 0x189c65c40cb8196 0x25e0b9809681eb 0x32c19e812d0075 0xcf406485328317)) (q (w 0x3f455e418f8196 0x1ba4321892502aa 0x13cc1ba8a7f09ae 0xba43a283bb0b7a) (w 0x32466080bf0292 0x2cdc65c840d0836 0x32c19e8ce5025a 0x8240c5832102e6)))) (q (q (q (w 0x2ed20a8c33d02a2 0x556065833d0192 0xcf40aa812d14c1 0x10b448d415182a2) (w 0x14cc298813506fa 0x324143413593ea 0x1fbc3f287e100fe 0xdd41dd407f825a)) (q (w 0x1bfc62683fd15aa 0x89409687d90e8a 0x54419e8173012e 0x32c0c7820f0316) (w 0x63c0e0820f00fe 0xcf4104818b0642 0x2bd203fc1730196 0x24740568475005a))) (q (q (w 0x15cc114853e805b 0x2474473802c812f 0x1ec402d802c8197 0x54c0a14151923a) (w 0x17bc32541438e8a 0xcf403f87670152 0x1ae43148ae882ab 0x128c1368d790e8a)) (q (w 0x1f943ec81550c96 0xcf403f87670152 0x32e40a487f501ca 0x1140a8822505b6) (w 0x1fc3b387e702e6 0x2a60968209067a 0x39619e82e11705 0x3944fb82910745)))))) (q (q (q (q (q (w 0xcf455640e585c2 0x1d120c5cad502ab 0x2cfc626836505a2 0xd2c0728cb9044a) (w 0x62c3fa81ff0fca 0x1f840b9804502aa 0x2a409687670fb2 0xa3a022c07f067a)) (q (w 0x9bc11282e1067a 0x2efc45340a984ca 0x4d2072c87d137a 0xc298413588ee) (w 0x14ac2af860c8007 0x8920aaca67084a 0x934112418b84f2 0x29e0538224831f))) (q (q (w 0xbca0c9c2dd0449 0xafc1124199854a 0x28605082248337 0x89204dc09b0449) (w 0x2b411240a5814a 0x6863678224815b 0x16e20d1c2550449 0x2c0411241a5854a)) (q (w 0x6de57f82248353 0x8920ddc2a50b85 0x2d5c11241c393de 0x7265b98224838f) (w 0x8920e5c8cd0449 0x251c11241cd8f0e 0x756602822483a3 0x8920ebcc150449)))) (q (q (q (w 0x15fc11241d991fa 0x796158822483bf 0x1772101c2a50b45 0xa9430f420d854a) (w 0x8a62058224841f 0x89211cc6530449 0x368c11242478c72 0x9466c18224849b)) (q (w 0x2a6a12aca3d0449 0x4cc1124259854a 0x37e15280de8267 0x892062c2a50189) (w 0xd411241318262 0x96e1e48224806b 0x892130c9370449 0x25b411242638922))) (q (q (w 0x9e63d8822484db 0x892116c22d0449 0x2784112427d971e 0x2be05782248517) (w 0x89210fc21f0449 0x4e4112424b8496 0xa366c782248273 0x892083c1070449)) (q (w 0x714112428f8566 0xa4657a8224838b 0x892059c2a50165 0x8c411242978a22) (w 0x8d611a82248463 0x8920e9c1d30449 0xa6c1124197832e 0x9e01382248533))))) (q (q (q (q (w 0x89214dc3170449 0x27c112407580ea 0x2ae0558224813f 0x8920acc1590449) (w 0xb411240cb8196 0x5460a88224805b 0x89214ec30d0449 0x240f94225994e)) (q (w 0xa8e67284ea83e7 0xa96096833d0fde 0x2d2a155c33d053d 0x1ad40778abf0d32) (w 0xfd4337863d0d56 0x339405481f706b2 0xdd40fa87230fd2 0x7bc3a2815309fa))) (q (q (w 0xa943fa85df0fe2 0x1d9c3f38021008a 0x4b419e87d900fe 0x4b415582090fca) (w 0x1f7c1944045867a 0x11403f876703fa 0x1462077c12d067a 0xf943f2815309e6)) (q (w 0x1f641ba85d10fc2 0x3bc3fa803b0e8a 0x1fb40b987ef0fe2 0x7be022833d025a) (w 0x5443f284f30285 0x3bc3fa81ef08ee 0xec3a287df0fb2 0x1fc096876703fa)))) (q (q (q (w 0x3be0b98045067a 0x1fd405482d10fc9 0x4d456a84770fc2 0x1f640b987ef01de) (w 0x7f401d87450fbe 0xcf403f812d0ece 0x293c07d4045808a 0x2a60228b2880ff)) (q (w 0x8ea077cc710839 0x3ee2db83131442 0x291209ac2050715 0x50e25a85b70a8a) (w 0x5ce0e08389147d 0x161420081e50b3d 0x7be29f831883cb 0x8ea04fc10d013d))) (q (q (w 0x22618986fb0112 0x7ac0e38c710d11 0x7ae04883fa838f 0x7420fac23d0a55) (w 0x5cc118417782ee 0xebc0e5801683ef 0x7dc0058011002a 0x7de0228b26802f)) (q (w 0x21620fec4cf0529 0x26c0e081c501de 0x2be05781c68137 0x14aa077c23f05f1) (w 0x43417f41c58ec6 0x8161ff8432838f 0x5ec0e4823303a5 0x7b40b2828d031e))))))) (q (q (q (q (q (q (w 0x74405681bd008a 0xb045314165851e 0x4c03d8a950316 0x13b419c84dd02d2) (w 0x1df443e868906de 0x17444048823115a 0xcc2f4833f008a 0x325c67282290bea)) (q (w 0xce40ac821682f7 0x98c0de81650682 0x1140bd80ad19ca 0x65e0cb81a28317) (w 0x36c10a841503ad 0xfc1e1834300f2 0x1142db80fb0682 0x17ac19c833f0066))) (q (q (w 0x91c46e4079871e 0x1e4109804100f6 0x2114445877d18b6 0x174414188091046) (w 0x11419c8d430b8a 0xc4a03ccce5067e 0x1bc0db893b040a 0x36e2a588450066)) (q (w 0x222c06d80ed11bd 0x62c03c85c50ba2 0x1dc0eb407999ca 0x59401f8217082a) (w 0x3ec1a085b7037a 0x70c0198045024e 0xcfc05683390262 0x6da06dc4230bd6)))) (q (q (q (w 0x2b403781d502ee 0x36c2a581658386 0x62c672803300f2 0x13aa06dc14900f3) (w 0x3641cb417780f2 0x18a4492808d0916 0x1bc437482730036 0x2e2c4e1859311ea)) (q (w 0x16640ca84ed07aa 0x1fbc0ff85790fca 0x1fc43c4842902ee 0x1fd41b787670fce) (w 0x1143ed87d901b6 0x1fc43f387b9025a 0x92c5be401b825a 0x36e09c825a811b))) (q (q (w 0x236406808d1005 0x270c20b83df0c69 0xcac51c83cd0dce 0x1bac4c684ed02ba) (w 0xdbc33b8679124a 0x1146a588f3152a 0x4e636a80430852 0xcac56585690dcd)) (q (w 0x220445b838109da 0x11409c8827115e 0xeac03441398daa 0x1064278856d14da) (w 0xdbc373844d0682 0x1bbc44981110e1a 0x223c3d0888710ee 0x1b540468139103a))))) (q (q (q (q (w 0x10c06d82c10496 0x52402285fb036e 0xcc1f28339075a 0x206400d807902ee) (w 0x1a603c814907ca 0x2062046cc0b0f45 0x23405541118bf6 0x5dc08880a501da)) (q (w 0xcc0a4806907ca 0x28b200dc0790036 0x1fd41b7857909da 0xf943f281491382) (w 0x1f6c3ec87f10fce 0x1a603c812d008a 0x57c47f88e70519 0x2ae019808d815a))) (q (q (w 0x85c2b0851b1b75 0xbc089833303c2 0x7440c8824b0336 0x36c02f80530806) (w 0x77c00688e70472 0x13ac19c80ab0866 0x1a4019814902ca 0x11403c801b015a)) (q (w 0x6e0b48a94801b 0xe0c076833702b1 0x98c0de40538a7a 0x70402280530136) (w 0x14e096800d0042 0x10d2034c1c10195 0x4c414c8a630606 0x14340a083e50672)))) (q (q (q (w 0x14c034853d01da 0x840198009008a 0xc8a006c12d001a 0x171425a85b712e6) (w 0x17a42fa8229186a 0x13ac00682a3004e 0x1bfc1f981ca804f 0xf540ff8cc10f66)) (q (w 0x5340a487f50af2 0x1fbc672803b0e8a 0x1143ed87d90fe2 0x14e096800d004e) (w 0x13cc16985790dcd 0x5243f286ff0fea 0x1d9c0a883e503f6 0x1fbc3a28ce500a6))) (q (q (w 0x1f6c3ec87f10076 0x9c006812d008a 0x1e618782fc80a7 0x1e41de8aa112b5) (w 0xce409884350866 0xeb40138049001a 0x4842318a0e80f3 0xe44270852a8137)) (q (w 0x9c03c854b0866 0x7d203cc00d067e 0x2ae2b384b50b6e 0x4462f580cb8b8a) (w 0x29461a4121801a 0x26e04d85c48273 0x1e4090854b0272 0x9c0298049001a)))))) (q (q (q (q (q (w 0x8ec461817e80f3 0x172405f81b70a56 0x9c02484b50bf6 0xeb4006805300f2) (w 0x4e65fb84348243 0xf940a481211031 0x2e6c3c9412180f2 0x1e7c0e6878f125e)) (q (w 0x52402480450bf6 0x536052807b07ca 0x9c1f281211032 0x48602980790292) (w 0x17c0e883310335 0x23421981df11ce 0x1e409080ad02ca 0x14e01380530092))) (q (q (w 0x9c0298069002d 0xf52006c00d008a 0x33940a487f502b6 0x1f6c006809f0dfe) (w 0x9e09687d9008a 0x32e40d488c3032d 0x9c3b38279015a 0xe92013c2a3025a)) (q (w 0xec219874507e6 0xc4c4b9823a8077 0xce409940538122 0x7a44ec405f875a) (w 0xc3c23f86fb00d3 0x17c076817b07d2 0x1142f481e5067e 0x1e6013800d0852)))) (q (q (q (w 0x4c2046c0490981 0x23425780ef0672 0x17ac0da408d801a 0x1e40068045003e) (w 0x34022801f0096 0x1bc0248c34813f 0x9c03c809f0a96 0x48602985c480f3)) (q (w 0xf0c07783390025 0x27c19f80790242 0x10a41f48027001a 0x152c046858e80f3) (w 0xcc19f816500be 0x10a403c80ad0386 0x36a02fc027001a 0x34128800f047e))) (q (q (w 0x4e42fd81b680f3 0x117c047408d875a 0x3bc0878012811f 0xce400a8309011e) (w 0x1e3c0a6842a811f 0xce403c808d011e 0x52401984eb07ca 0x27e013800d00be)) (q (w 0xfbc01783010475 0x239c21981d10806 0xecc0b2808d00f2 0x2b400684eb0092) (w 0x9c02f809f0386 0x602017c141004f 0x1e40168017011e 0xbc01984eb0672))))) (q (q (q (q (w 0x3401381c10042 0x282a006c12d008a 0x5e09184bf0dae 0x23fc27c80e70349) (w 0xc2427c4027824e 0x114105402d823a 0x1e8c6158752805f 0x1f34325404990b2)) (q (w 0x169202fc15f024e 0x7046b387a3023a 0x12c432a819c80f3 0x2360e084f7013a) (w 0x10740ce81130f81 0x10f41ac408f8382 0xf941b78599013f 0x1f6c61c81490fea))) (q (q (w 0x313401087d9008a 0x1d9c09682a3001a 0x1141d440ad825a 0x43e106849a81b7) (w 0x21f445684ed0035 0x17d46a185d1059e 0x17a45dc8c97001a 0x6e2758c4101b6)) (q (w 0x1712065c5f50196 0x17d406581218286 0xe0a00dc4eb0036 0x32e05680450682) (w 0xfa40b941318036 0x11400d813101c6 0x11c456401b8852 0x33cc2e8884a8263)))) (q (q (q (w 0x3406d81fd0267 0x287209cc5030036 0x3342d9856f04fe 0x19ac464899301fe) (w 0x20c4778677117e 0x315c39a8413010e 0x2254445887d11b2 0x9bc1a080fb0f52)) (q (w 0x33cc2e285d1059e 0x3400d80ad1a86 0x2ee409c80db1882 0x36c0998d428107) (w 0x20a066c01b001a 0xf94041c0cd0576 0x3ee0418148819b 0xaa42d482cb0455))) (q (q (w 0xfaa099c2191346 0x35406983971252 0x34e022881b0fee 0x190c06c892b07d5) (w 0x1fdc06981ab074e 0x34e022881b050a 0x149c22483f515cd 0x253435a84d31432)) (q (w 0x34c099865d0cc2 0x13b42c9837306e2 0x10c07d882b0af2 0x175c15085fb0f26) (w 0xbc40e82851036 0x207c4138823104a 0xcc02287f70f22 0x6c04180cd001a))))))))) (q (q (q (q (q (q (q (q (w 0x154436840d9815a 0x4e616783850a9a 0x1bac0a6c3190a4d 0x1b4c22484450d6a) (w 0x134a0a8c5970db2 0x22fc49281af01aa 0x21e043857d0b52 0x1ac437484450299)) (q (w 0x235c043811e81ab 0x156c2ac822b01aa 0xde41bb81510a9a 0x20442bc84ed0bb2) (w 0x200c40082cf0292 0x2014405880d1012 0x21e00680450f1a 0x112422289250c69))) (q (q (w 0x10c0ae8677079a 0x334c43f8a9506de 0x35644688b30d6e 0x25342748455072d) (w 0x6ac22486430ada 0x188c1a0873d01fe 0xe14099857b0482 0x228c3da80430272)) (q (w 0x235c4b5404384de 0x2bc41b4836b0086 0x9bc1678d2d110a 0xf3443c4043801a) (w 0x10c023836f0a82 0xb3c01980450206 0x4c2021c5fb001a 0x9bc08a8043112a)))) (q (q (q (w 0x3ec40c85fb01aa 0xcc0068429059e 0x20c06680d9010e 0x27a021c0ad0036) (w 0x52445b809f86de 0x21c0218ced0702 0x6c00680cd01b2 0x5243c240438106)) (q (w 0x1e043bb877f008e 0x10c3b487790ed6 0x3400d80450106 0x20e08187a28087) (w 0x30d2043c1110085 0x2b4019806f0136 0x21c02181210086 0x164a04dc3e5010f))) (q (q (w 0x14ac273816f00ba 0xa142bc8819096a 0x209c412802f1056 0x3402287f7102a) (w 0x6c02180870292 0x294c69c402f8136 0x17646308af10cf2 0x5bc2de805d0642)) (q (w 0x2fc295850f09ce 0xb3c02284b50ace 0x21c0a48819001a 0xbc04d801b0086) (w 0x1ba42de8b3c819b 0x19ac28784e70eb6 0xd6405f852b0442 0x32f41b784b50e2a))))) (q (q (q (q (w 0xe0444088b71656 0x21244068ced115e 0x3404d802f019a 0x6c02180870292) (w 0x9245d0855c805f 0x94c1f0801d0a9a 0xdbc0d389a50cb6 0x21c0a487850c56)) (q (w 0x1e043bf82cf04de 0x11401787690ed6 0x6e006801b025a 0x6c00ec04501ed) (w 0x5cc48a80b0805f 0x2b40228245005e 0x38a021c01b0382 0x1dbc017808782e6))) (q (q (w 0x6e022801b0086 0x2a52017c5e91a8d 0x13740b4843d054e 0x2364445887d09da) (w 0xbc06d836f0ba2 0xbe00685f51882 0x7c2e2804b0841 0x10e00d898f008a)) (q (w 0x1ec020808500e5 0x1a2402983ff0866 0x171440488ad1046 0xcc022806f0ba2) (w 0x10c00d898f015a 0x2364137809e8083 0x17446798809115a 0xbc021804101b6)))) (q (q (q (w 0x106275802f801a 0x25422d832f0935 0x2642021cdd70626 0x1c40c8851d0682) (w 0x10cc027819f05f2 0xf0c035840311ce 0x20642fd878f0086 0xf9419c8033008a)) (q (w 0x104017898f0292 0x1c62025c0ad0036 0x24bc4598cbd00d6 0x3c2038c82b110a) (w 0x1c0c03e84731912 0x1e4c276806b01a6 0x207c40e82851036 0x10c03884130912))) (q (q (w 0xf94025842b0bf6 0xbc0a48041131e 0x3405680330036 0x1f44d24073808a) (w 0x1ac17c870b0582 0x21fc3cf8d0504de 0x1ac30140858786 0x34bc219409b8d6e)) (q (w 0x2714565807b0582 0x27e1b7809b04de 0x27c0ae833f0109 0x10c038807306de) (w 0xce4025842b0bf6 0x1140a4804107ca 0x344c780ad0066 0x2ee4017c02f0036)))))) (q (q (q (q (q (w 0x2692025c4eb0083 0x1be421982cd00f6 0x10c343806b0806 0x1e141b78bc10bf6) (w 0x1dfc13780410292 0x263c05680330096 0x1dac3b4801b001a 0x1bea017c02f008a)) (q (w 0x10a453384250512 0x34d2025c98f0083 0x52c59084350176 0x263c00f84d90156) (w 0x1fc0f48756803f 0x21f445684b50122 0x7c62085d10b8a 0xbc025898f0066))) (q (q (w 0x11400680ad0036 0x1ac3b98700803f 0x7a43c7805d0642 0x12d42fd8043017e) (w 0xcc02287f71032 0xbc2758155015a 0x344c7801f0292 0x62404d404b8036)) (q (w 0x17419084330582 0x2fc0f48aa10ec6 0x12d42fd8a450086 0x13ac0aa804b0856) (w 0x2b401980450292 0x6c017800d131e 0x81c5e0401b803e 0x32c00dc02f0036)))) (q (q (q (w 0x1144c7801b010e 0x9c04e88de8037 0x342e885c51116 0x7e67280330036) (w 0x5243fa402f89d6 0x1f9c3f887ef008e 0x1143ed87d90fd2 0xbc00f800d025a)) (q (w 0x51c58987488087 0x192c3818a290962 0xa84227815f024e 0x2074411882b0bae) (w 0x1143fb8827104a 0xcc00d800d025a 0x7c01780430292 0x9dc27685d8808f))) (q (q (w 0x1bc15088ff1002 0x20443c785d70146 0x3402288091006 0x10c0a480330036) (w 0x3282025c01f005e 0xbdc1ab866b0cee 0x13e40a3816704ee 0x28c023812711fe)) (q (w 0x52402580830036 0x10c019802f003e 0x22f2035c045001a 0x21942eb836f046e) (w 0xa84595886f1956 0x12c041806f00d6 0x524019800d008a 0x11c00f802f0086))))) (q (q (q (q (w 0x7c0218033005a 0x375a00fc01b001a 0x2a3417b809512ba 0x1f7c051843d19ca) (w 0xbe3fa836f0fde 0xf9425180eb0fc9 0xbc3c58ce50bde 0xa7c65c87f50ec2)) (q (w 0x1f6c3ec87e70546 0x6c006812d008a 0x96429c402f803e 0x10042c285810b3e) (w 0x9c0d2809d00a6 0x1142448127122e 0x13ac2f48033001a 0x7c27584230036))) (q (q (w 0x9740cc4043805e 0x39c4a9821712e2 0x13404e820f01ba 0x9c0d284f9041a) (w 0x1140938341095e 0x10a42c78033001a 0x1332023c01b0292 0x10c02381b50682)) (q (w 0xbc2f584290b1e 0x142c10b4047803e 0x2743e880530f7a 0x2c745c88917041a) (w 0x12240938341004e 0x6c019800d008a 0xbc2a585c500de 0x9e0218047003e)))) (q (q (q (w 0x1a22021c03300bd 0xfbc01985d70c26 0xbc01380430542 0xb4096801b003e) (w 0xbc019801b001a 0x49c087401f804e 0x339401985c5096a 0x9e00f801b001a)) (q (w 0x2fc174402d89d6 0xb3c0638cb90192 0x1f6c3ec87f10fde 0x7c006812d008a) (w 0xba2017c02d004e 0x2fc50784f90a0a 0x11e01984b5024e 0xf8420c84ff0001))) (q (q (w 0x69c373865b0eae 0xdbc13781f1059e 0x202442288230af2 0x21bc59585d71956) (w 0xbc0a480470542 0x4b40228027005a 0x3600f801b001a 0x1e2c3fa80a30075)) (q (w 0x1d842f7858f0fca 0x1f6465c80c907ca 0x10a409680450fb6 0x9c006801f0036) (w 0x1d0c2f1852a805b 0xfbc02183dd178a 0xcc0a484eb07ca 0x341f48027005a))))))) (q (q (q (q (q (q (w 0x7c00d8429025a 0x1f041278966801b 0x2fd46ab81dd00f2 0x359c047808d030e) (w 0x24546e4401f8382 0x9e0e081f10862 0x7ca016c1410019 0xbe022800d1966)) (q (w 0x1c7a013c3e5004d 0x125413481e30682 0x9c0088015075e 0x359c0168149005e) (w 0x4b4010801f0382 0x3600680450036 0x1143ed80250ecd 0x2a200dc00d025a))) (q (q (w 0x30c5a2401f801a 0x6e00f801b001a 0x2972013c00d03ed 0x171a016c00d025a) (w 0x87a017c00d087e 0xee09385cd163a 0x11e2021c11304c1 0xa7409385bb0076)) (q (w 0x12143fe403b801a 0x1ffc3fe4047801a 0x249424d843f08a6 0x31842a186770946) (w 0x34022897d00ba 0x130c5d3404b859e 0x350a025c04b009b 0x932017cc97005e)))) (q (q (q (w 0x2be45e68453146a 0x2d7202fc1270912 0x17c338406b801a 0x9dc4be8daf0d56) (w 0x1145e6824d051e 0x17e0938489001a 0x51c17b836f1331 0x17c13e869d046a)) (q (w 0x57c1f2814900d6 0x6c017802d004e 0xa842eb8d50804f 0x9e013805f801a) (w 0x7c1f281490095 0xbc00d802d024e 0x7e02f800d004e 0x2a0a013c00d174d))) (q (q (w 0x282c6d78af90d56 0x2e5c3ad88ff02a6 0x220427680270986 0x22dc1b781270a52) (w 0x4b43f8801b0292 0x209c406800d005e 0xbc1f28045003e 0x222a00fc01f1656)) (q (w 0x1d4a013c01f0966 0x1bbc62287b3009a 0x52444984eb111a 0x200c01383e510ee) (w 0x7c3f3801b001a 0x89a00dc02f025a 0x29e417d401f859e 0x12d450784ab08b2))))) (q (q (q (q (w 0x25dc4b18a6c804f 0x208c3be84370442 0x35f400d800d008a 0x3f42e8885b005b) (w 0x34672833f004e 0x258c1ca40278036 0x29142738515072e 0x11e4229845d05f6)) (q (w 0x12d40068a0f0956 0x202402288230036 0x3f4016402f90fa 0x17443be885b005e) (w 0x339419f829d004e 0x9e6a185c5001a 0x35f2016c1230289 0x216c2e2812703b2))) (q (q (w 0x6c09685d10fda 0x9e6a18027001a 0x34313402f87ca 0x12e01780270036) (w 0x524215404d8966 0x134404804b00bf 0x88a025c027005e 0x3d400d404d8886)) (q (w 0x1ae0178027001a 0x2de405e802300cd 0x7ec021805100b6 0x11ea011c0a1045a) (w 0x10e022800d073e 0x32aa02dc27d1721 0x21944378d590402 0x2494375804300b6)))) (q (q (q (w 0xe6433b86790cd6 0x11ec02e8183045a 0x12c01781f10292 0x1ac2758045001a) (w 0x4fa021c01b004e 0x3440480678bae 0x8e125802280e3 0x175c42d804d1655)) (q (w 0x189c150886f1956 0x52403883390046 0x13ac02581f1001a 0x6c013802f00d6) (w 0x175c026885a8047 0xa844378cab03b2 0x10c0ab811d0aaa 0x7c40a480710046))) (q (q (w 0x13ac017804b001a 0x8e00d802700d6 0x2c0088015045d 0x6c0068023004f) (w 0x4b428087ec8047 0x4b43f685d101ea 0x2912017c00d0036 0x1714021c82306f6)) (q (w 0x8c00d80450ba2 0x4643b5404b87ca 0x13600680450fee 0x11441185d100cd) (w 0x19e025800d0036 0x2364167808b0959 0x342e88d430b8e 0x1c400d406b8046)))))) (q (q (q (q (q (w 0x22c48840718096 0x5c41b6885b020a 0x10ac6ac85d7059e 0x189c09a82a11656) (w 0x6c291800d016a 0x19c03580710046 0x18c29240738096 0x12c033806b001a)) (q (w 0x1ac038805f00e6 0x189a02fc0670096 0x17c3be8bc10ba2 0x9c006801b0096) (w 0x16ea025c01b001a 0x3140ed84790062 0x229a02fc00d024e 0x1ea44b1801f09d6))) (q (q (w 0x2cac2eb88231012 0x83c6ae82a10b8a 0x4b402281fb026a 0x6c017804b0046) (w 0x49c28f8626803f 0x17442eb82a1096a 0x17c2e24023801a 0x216c00f8d7c80bf)) (q (w 0x6c017804b0046 0x6c01188a9001a 0x34013804b005e 0x52402e401b8036) (w 0xee45f1401f808a 0x6a017c9eb098a 0x7400d404b8282 0x741c580ce803b)))) (q (q (q (w 0x7600d81c1008a 0x16b425881e70091 0xd04238819d030e 0x2162024c1c11ab6) (w 0x8402280490682 0x17842994049825a 0x46c19781e080c7 0x154107818280cf)) (q (w 0x19c0ec81b9037a 0xbc004804b00c6 0x1241c5812d0042 0x2600d81c1003a) (w 0x70400e838b0091 0x73c393402f8036 0x2448a802f1b92 0x704022801d0092))) (q (q (w 0x9c41d40098036 0x341a0872903ce 0x11440a812d0042 0x1f6a004c0090036) (w 0x6e09680450682 0x6c00ec00d0049 0x961f282b48037 0x4b43f685d11972)) (q (w 0xf9440c402f801a 0x13241a0802e8097 0x19403a401b8036 0x1744032c2a100c7) (w 0x1f6c40e88230bae 0x340968045102e 0xbc033c01d0012 0x14542af84ca805f))))) (q (q (q (q (w 0x3452283fb01c2 0x712035c4b50012 0x17ac1088089021a 0x24006804508ee) (w 0x3042038c06b096a 0xce41088c5b021a 0x1d5c03f88ad04ea 0x2024038887d00d6)) (q (w 0xcfc00d80450ba2 0x2403384b5005e 0x19c00684b5004a 0x17140a4804a805f) (w 0x1404411402f805e 0x7ba025c01d008a 0x4a421c843b094e 0x24ac37586b10a4e))) (q (q (w 0x190c45f810b09da 0x12c02682851036 0x16542e881491056 0x205c40f87f70012) (w 0x208c00d8727103a 0x114006802f003a 0x10e0228042803b 0xa1c45385e903d5)) (q (w 0x22c021887d11b2 0x2400685c70ba2 0xbc25a8025096a 0x1714012c01d001a) (w 0x1c4458d8caa8087 0x202402181350292 0x1cd412188bf0cee 0x742eb882310b6)))) (q (q (q (w 0xa8400d802f001a 0x1f4a00ec045004a 0x356400f86e104de 0x1cd44048043003a) (w 0x94150802f0bae 0x9402181170036 0x1dc42e880628037 0x24244877d001a)) (q (w 0x7600d812d0ece 0xf940a4860f0a55 0x7e25a800d09d6 0x1df400e87770ba2) (w 0xd0438e401d8036 0x6c280877c804b 0x129c21c8096805f 0x3ac5178aab0952))) (q (q (w 0x10e2ca856506de 0x2aac025c4a70b81 0x319c06b836f01d6 0x1dfc50f826f151a) (w 0x1dd432b843d0086 0x5243c2836f005e 0x1dac3b487770ba2 0x1df40068771008a)) (q (w 0x4b43b3801d004a 0x5b200ec0090036 0x8442f281370b7a 0x1ac00c8b6106de) (w 0xce4001878507f6 0xcfc5dc81490a56 0x94097801d096a 0x1dac3b48009001a)))))))) (q (q (q (q (q (q (w 0x4b400d8767008a 0x4ea001c01b1782 0xe2c01b40198872 0xc0e081f3030a) (w 0xe45594003808a 0x297c14b8ab28037 0x76096800d0fc2 0x74562829b0845)) (q (w 0x3409687e70fc2 0x960778012803b 0xec57c833908ba 0xb419f800d024e) (w 0xc00481f1003a 0x49c0d2401d8b8a 0x3394211800d0166 0x17a017c01d0006))) (q (q (w 0x48c0dd81bf02d6 0x7467280b3005e 0x95200ec003001a 0x49c01d8af901d2) (w 0x1714016800d008a 0xa04001801d19ca 0xce44b98024803b 0xcfc004803b096a)) (q (w 0x742e2800319ca 0x275427188fe803b 0x3140d285bb0376 0x342e2805f024e) (w 0x760018ce5003a 0x740a4402587ca 0x1c34133888c805b 0x582017c8551126)))) (q (q (q (w 0x1d7c44286851a72 0x205c01e881a806f 0xee00680450fee 0x1f84001801b1971) (w 0x6e09687e7001a 0x1bfa01ec01d09d5 0x1641cd818d016e 0x99462686810c7e)) (q (w 0xfdc5df81610d5a 0x13bc0a9803d0fde 0x1d141b680250fca 0xc00487e70036) (w 0x843ec80450fb6 0x6e096800d0fc2 0x6c00e800d01e9 0x175c032401b804a))) (q (q (w 0x6c00688171046 0x860228009003a 0x207401080250075 0x8600e84eb008a) (w 0xee36b8c2b197d 0x16c053818f0521 0xc275812d0c96 0x55c01ec01d0036)) (q (w 0x740068127051e 0x2d6a021c0030036 0x1ff440180030072 0x3aa026cbe7001a) (w 0x32ac44580af03f2 0xa842eb880910ca 0x8402480430292 0x10e00e8003004a))))) (q (q (q (q (w 0x28e41e680d70095 0x10f41668a8d06b2 0x217402387070e56 0xdbc024812d10a6) (w 0x94021802d17da 0x3400e800309d6 0x23fa023c021009a 0x2a340a382f701be)) (q (w 0x1c2c1fb843d0742 0xdbc09380810e26 0x12c1378b9c8097 0x13ac5f680470097) (w 0x1340108049003a 0xe4012800d005a 0x10c00d80030682 0x742758039005e))) (q (q (w 0xb402680210092 0xbe001800d0086 0x216c040803b0e21 0x32ac2eb826f06de) (w 0x13ac01782a110de 0x1340108049003a 0x3402180b3005a 0x3a017c01b0006)) (q (w 0xf2007c03504a2 0xd600d801d02be 0x216c404839501c9 0x3401a82a10bae) (w 0x1744be80210092 0x3c022802f005a 0x7427580250672 0x3e00480030036)))) (q (q (q (w 0x14401ac25f0181 0x2e5c4848bcd11fe 0xce43fe8b5b002e 0xbc012802d0366) (w 0x57c006848909d6 0xc0938341003a 0xe6004800f0036 0x214c42e843d15d1)) (q (w 0xd201dc74d10c6 0x13e447f80510726 0x12c00b8b97179a 0xd0401c803b006e) (w 0x124244812702be 0x3c0d983390042 0xbc012802d001a 0x7400d800309d6))) (q (q (w 0x2a1440440178012 0x32ac6ac85d710b6 0x5c150886510de 0xb400e84eb001a) (w 0x3e0078025005e 0xc00780231011 0x8c41140178036 0xc007801b008a)) (q (w 0x26f4279812a8043 0x21bc6ac867710b6 0x1741cc802310ca 0x34275804503e2) (w 0x3c0a480f3003e 0x6c1f28021002e 0x7e0018009003a 0x7c0e081c71b91)))))) (q (q (q (q (w 0xd0400781f10042 0x7e00d80030012 0x21f44538a850ead 0x3cc00b802310b6) (w 0x7c00d84eb001a 0x7c4012802d003a 0xe0048003001e 0x3409e80290edd)) (q (w 0x11440a812d0fbe 0xa82004c0031076 0x4400a8b91197e 0xc09687df0016) (w 0x9c00140098012 0x17b4001c009001a 0x2e2fb80028013 0xa006c3610005))) (q (q (w 0x5e4001400f82fa 0x560ba80028023 0xa00bc5f90005 0xd74001401b869e) (w 0x7e13d8002803b 0xa010c35f0005 0x80c001402384d6 0x9e1b18002804b)) (q (w 0xa014c26d0005 0xa2c001402d8132 0xd60838002805f 0x2752001cd770005) (w 0x18dc01885ff0be2 0x143a01bc0070bce 0x6a01cc4a30b7a 0x64c010403b99ca)))) (q (w 0xb4002869d006e 0x23740768022800b 0xcfc2e8833918b6 0x15c5314021804e) (w 0x8e08680ed044a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,873798945037435014),(2,72845824380572079399788590),(4,253),(5,235),(6,1466523),(7,14698143899),(8,10671579275),(9,98967590600851),(10,10671579283),(11,219),(12,1010265462141132823406800273433),(13,114),(14,1548467),(15,11611234443),(16,8855369501116482723886),(17,132505043869742),(18,118209782112303),(20,96766755168302),(23,873792345753042990),(25,13893034119),(26,14429708334),(28,131954818064473),(29,182),(32,72846082653016707942506611),(41,623994625513482232640935452787),(52,4564077011372046311890690577252496),(55,14698537099),(82,113809051181102),(92,1012731670813146649328397598752),(119,1085484071449370670),(124,1085462629361762350),(132,131955220701281),(134,132503030603822),(160,942113),(161,76171182086306795947155571),(177,1022662088029581465168818470943),(205,93469629595694),(208,963884133133672494),(237,8043748798918967836787),(244,1013428676837523613),(245,9298244504369298522227),(269,264949393471234821048244518918),(270,963850593868234867),(292,10847144912192706764806),(299,118761685377159),(329,226503757791264),(367,1013428127551553686),(413,14362787955),(468,12885844032),(469,15089589791725851959306),(494,117661637361864),(497,98967590600871),(509,123709488218312),(519,1053962173263995018),(520,1053962173398212746),(527,121509928083591),(564,1013429777086955635),(572,65894390196772981538078835),(579,465519862336850895076083253388),(598,2398292919958622126094),(613,1135034664279015539),(636,824256598411100207),(667,932345738851205255),(712,8043753311868605218931),(731,981902930159935603),(738,1753203),(739,13825368142),(777,117661637345419),(782,117269494144196338226946082),(805,7932816104309470052406),(807,3186983),(812,3350823),(832,3547457),(836,80273610948710),(858,3514721),(885,3416445),(893,1135039611745673331),(929,1135039612953886923),(945,132505983885488),(978,9298244509316563935374),(1046,238048629882912),(1119,3383583),(1131,3383599),(1143,1441214007527989280),(1165,119311374606538),(1178,4169256920475211399182),(1213,3481969),(1274,15101255840),(1287,123709488251030),(1300,932332544376094859),(1314,15101296855),(1343,14020088509751939129436),(1380,1441220604597805088),(1428,1080987069697228864),(1480,7932924197847889428614),(1500,10604142622),(1506,579422739580835977185191280774),(1520,10551893420373096783894),(1534,123152886448207),(1562,80273610948723),(1581,98967590600806),(1585,292759816382890001),(1611,15033327712),(1650,1491059),(1657,15704416362),(1678,7464550728467797728579036809797680),(1689,8892109845987662585992),(1697,16107069552),(1712,824246153117778035),(1724,12987070831177367224352),(1763,13577312604388730609711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xf8a013c3c301dd 0xcfc0cd80f90672 0x1e94309402d814a 0xbc0168688806f) (w 0x14c0138c5a805b 0xcc01640278672 0x842e285d1004e 0x325c01d8009067e)) (q (w 0x109a013c1090043 0x4c2c680770ec6 0x1044344833900a6 0x1104388810d0052) (w 0x17142e885c7000a 0xcfc00b80270012 0x325c010803b0016 0x171400d40058036))) (q (q (w 0x1642010c0350027 0x29141df84cb07ce 0x103a013c4b507f6 0x14ac5e283dd083e) (w 0x100c16f40298df6 0x240a1801a805b 0x4e00b80050026 0x12d42db806913e9)) (q (w 0x140208023067a 0x1d0a011c03b0036 0x24014891b0bc6 0xec00d80050082) (w 0x2943d281a08053 0x4c00480230052 0x9c2e240138016 0x6c011c0170012)))) (q (q (q (w 0x160108013000a 0x2ff2009c21b055d 0x866a185c70ba2 0x1802013c33d0751) (w 0x111400085bf09ea 0x1bc468e8449126a 0x222c2bc882d0db6 0x22c67985d1115a)) (q (w 0x2ca42e382cf064a 0x2c0028ce5067a 0x2912000cd430012 0x12d46e385570996) (w 0x2ee401180008053 0x6416380b88003 0xaba011c6770d62 0x19641d5824904e2))) (q (q (w 0x924009402f8202 0x2b24163861d0c9e 0xbc00c86b90d02 0x2f840688101058e) (w 0x22c01188bf035a 0xa4a009c02311ae 0x20b435c801902c6 0x222c1a087350026)) (q (w 0x17443d48895115a 0x171c005832519e6 0x7ac2e24013804e 0x339400280090026) (w 0x29fa000cbb90002 0x222c2768d790072 0x1bac4bd86b50052 0x15e433c867d0cfe))))) (q (q (q (q (w 0x22a447788a9115a 0x2c67980270012 0x1a2403785b710fa 0xcc2e88005004a) (w 0x4e2e2800119ca 0x121c030802d0429 0x13e43ab801d00da 0x12b407e8147029e)) (q (w 0x34cc38882cd18c6 0x7c037887d067a 0x6601980250d12 0x121c10a84b503d1) (w 0x53c27c8757003a 0xb3463184ad01fa 0x15402780930e22 0xd0462d803f0032))) (q (q (w 0x21f419e833f0672 0x14012868900de 0x34cc38840198066 0x316c01f807b00fa) (w 0xcfc19c83410032 0x1a2403785b70026 0x174401385c5004a 0x33940008033000a)) (q (w 0x2e42000c1411772 0x140938a29004a 0x33942e280330027 0x87200cc0010042) (w 0x6400880151722 0x40108ce50066 0x7609384788033 0x6fc01581db0b89)))) (q (q (q (w 0x9400e401f8246 0x339400b8001000a 0x1c00f401d8b8a 0x46728017003a) (w 0x5e6b08000800f 0x5c0518009006d 0x2c00c8001024e 0x13e2004cce5000e)) (q (w 0x140048a290006 0x14dc0038ce50002 0xe000800719ca 0x76c018800d0669) (w 0xc94008864b001e 0xc0008127002a 0x2001c5c519ca 0x7467285c50026))) (q (q (w 0x1e25a8256800b 0xc0008125037e 0x1712004c33b000a 0x48c0df8007800e) (w 0xc00080050012 0x540088c34800b 0x6f2004c001000a 0x246728123000e)) (q (w 0x1712003c0030002 0x1c0d88469141e 0x1400780150006 0x6a000c01b0002) (w 0x88450ba2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h40 h59 h92 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,Z816,Z1881,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z310,Z4129,Z310,Z310⟩,Z1071,(R u98 Z2154 98),Z3619⟩,⟨Z517,Z1265,Z2356,Z3902⟩,⟨Z668,Z1529,Z2779,Z3977⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3327⟩,⟨⟨Z340,Z4148,Z340,Z340⟩,(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z554,(R u92 (R u82 Z1328 82) 92),Z2380,Z3922⟩,⟨Z720,(R u92 Z1649 92),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4090,(R Z193 u66 66),(R Z193 u66 66)⟩,Z924,(R u40 Z2020 40),Z3460⟩,⟨(R Z402 u104 104),Z1182,Z2262,Z3801⟩,⟨(R u92 Z607 92),(R u124 (R u92 Z1430 92) 124),(R u34 (R u18 Z2561 18) 34),Z3942⟩,⟨Z777,(R u98 Z1737 98),(R Z2989 u60 60),Z4021⟩⟩,⟨⟨⟨Z244,Z4111,Z244,Z244⟩,(R u92 (R u82 Z1011 82) 92),Z2102,Z3542⟩,⟨(R u65 Z443 65),Z1217,(R u125 Z2310 125),Z3854⟩,⟨Z638,(R u125 Z1492 125),(R u124 Z2691 124),Z3961⟩,⟨Z793,(R u40 (R u34 Z1811 34) 40),(R u124 (R u92 Z3113 92) 124),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,Z1893,(R Z3202 u61 61)⟩,⟨⟨Z318,Z4134,Z318,Z318⟩,(R u18 Z1083 18),Z2170,Z3635⟩,⟨Z536,Z1277,Z2362,Z3907⟩,⟨Z681,Z1540,Z2793,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z894 18),Z1958,Z3339⟩,⟨⟨Z344,(R Z4154 u115 115),Z344,Z344⟩,(R (R Z1151 u31 31) u55 55),Z2241,Z3738⟩,⟨Z558,(R u59 Z1356 59),Z2474,Z3927⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),(R u59 Z2915 59),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4096,(R u1 Z211 1),(R u1 Z211 1)⟩,Z941,(R u40 Z2028 40),Z3465⟩,⟨Z406,Z1188,(R u124 Z2268 124),Z3809⟩,⟨Z619,(R u92 Z1437 92),(R u98 (R u82 Z2587 82) 98),Z3946⟩,⟨Z781,(R u98 (R Z1745 u66 66) 98),Z3001,Z4025⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,Z1027,Z2115,Z3561⟩,⟨(R u65 Z450 65),Z1224,Z2330,Z3873⟩,⟨Z647,Z1501,Z2710,Z3965⟩,⟨Z797,(R u98 Z1829 98),(R u127 (R u125 Z3152 125) 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,Z824,Z1904,Z3221⟩,⟨⟨Z329,Z4138,Z329,Z329⟩,(R u82 Z1107 82),Z2198,Z3644⟩,⟨Z543,Z1288,Z2369,(R Z3912 u115 115)⟩,⟨Z702,Z1548,Z2801,Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),(R (R Z2006 u104 104) u111 111),Z3385⟩,⟨⟨Z348,Z4159,Z348,Z348⟩,Z1158,Z2253,Z3758⟩,⟨(R Z588 u28 28),(R u92 Z1375 92),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3931⟩,⟨Z751,(R u98 (R u65 Z1694 65) 98),(R u59 Z2927 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4102,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z967 u115 115),(R u40 Z2034 40),Z3495⟩,⟨(R u1 Z417 1),Z1192,(R (R Z2297 u47 47) u61 61),Z3826⟩,⟨Z625,Z1447,(R u59 Z2609 59),Z3951⟩,⟨Z785,Z1768,(R u63 (R u59 Z3029 59) 63),Z4029⟩⟩,⟨⟨⟨Z283,Z4120,Z283,Z283⟩,Z1039,(R u34 Z2126 34),Z3596⟩,⟨Z472,Z1228,Z2335,Z3879⟩,⟨Z652,Z1507,(R (R Z2726 u55 55) u61 61),Z3969⟩,⟨Z807,(R Z1850 u104 104),(R u127 (R u125 Z3162 125) 127),Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1916 34) 40),Z3319⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,(R u82 Z1114 82),(R (R Z2217 u111 111) u123 123),Z3690⟩,⟨Z547,(R u18 Z1306 18),Z2375,Z3917⟩,⟨Z711,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2898,Z3994⟩⟩,⟨⟨⟨Z176,Z4085,Z176,Z176⟩,(R u82 Z912 82),(R u40 Z2013 40),Z3446⟩,⟨⟨Z381,Z4166,Z381,Z381⟩,(R (R Z1177 u95 95) u119 119),(R u124 Z2257 124),Z3764⟩,⟨(R u92 Z594 92),(R u124 (R u92 Z1424 92) 124),(R Z2538 u115 115),Z3936⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1731 98),(R u125 Z2957 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4107,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z999 82),Z2091,Z3506⟩,⟨(R u1 Z426 1),Z1212,(R (R Z2302 u47 47) u61 61),Z3831⟩,⟨Z632,(R (R Z1471 u31 31) u61 61),Z2653,Z3956⟩,⟨Z789,Z1790,(R u63 (R u59 Z3036 59) 63),Z4034⟩⟩,⟨⟨⟨Z293,Z4125,Z293,Z293⟩,Z1053,(R u98 Z2145 98),Z3615⟩,⟨Z498,Z1236,Z2343,Z3897⟩,⟨Z658,Z1515,Z2755,Z3973⟩,⟨Z811,Z1872,(R u127 (R u125 Z3166 125) 127),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z817,Z1882,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z314,Z4130,Z314,Z314⟩,Z1072,(R u98 Z2157 98),Z3620⟩,⟨Z518,Z1271,Z2357,Z3903⟩,⟨Z669,Z1532,Z2781,Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4073 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),Z3328⟩,⟨⟨Z341,Z4151,Z341,Z341⟩,Z1126,Z2223,Z3729⟩,⟨Z555,(R u92 (R u82 Z1329 82) 92),Z2435,Z3923⟩,⟨Z721,(R (R Z1656 u95 95) u128 128),(R (R Z2911 u104 104) u128 128),Z4000⟩⟩,⟨⟨⟨Z194,(R Z4091 u115 115),Z194,Z194⟩,Z934,(R u40 Z2021 40),Z3462⟩,⟨(R Z403 u104 104),Z1184,(R u124 Z2265 124),Z3803⟩,⟨(R u92 Z611 92),(R u92 Z1432 92),(R u98 (R u82 Z2577 82) 98),Z3943⟩,⟨Z778,(R u98 Z1739 98),(R u124 Z2992 124),Z4022⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,(R u82 Z1012 82),Z2103,Z3543⟩,⟨(R u65 Z446 65),Z1218,(R u125 Z2321 125),Z3861⟩,⟨Z643,(R u125 Z1493 125),(R Z2696 u115 115),Z3962⟩,⟨Z794,(R u40 (R u34 Z1812 34) 40),(R u124 (R u92 Z3117 92) 124),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,Z821,Z1894,(R u125 Z3209 125)⟩,⟨⟨Z320,(R Z4135 u115 115),Z320,Z320⟩,(R u18 Z1087 18),(R u59 Z2173 59),Z3637⟩,⟨Z539,Z1282,Z2364,Z3908⟩,⟨Z694,Z1541,Z2794,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z3341⟩,⟨⟨Z345,(R Z4155 u115 115),Z345,Z345⟩,(R (R Z1153 u31 31) u55 55),(R Z2247 u60 60),Z3739⟩,⟨Z559,(R u59 Z1357 59),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3928⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u59 Z2916 59),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,Z948,(R u40 Z2029 40),Z3467⟩,⟨(R u1 Z408 1),Z1189,(R u124 Z2269 124),Z3813⟩,⟨Z620,(R u124 (R u92 Z1438 92) 124),(R u59 Z2596 59),Z3948⟩,⟨Z782,Z1746,(R u124 Z3003 124),Z4026⟩⟩,⟨⟨⟨Z277,Z4117,Z277,Z277⟩,Z1032,Z2116,Z3589⟩,⟨(R u65 Z452 65),Z1225,Z2331,Z3874⟩,⟨Z648,Z1502,(R (R Z2721 u55 55) u61 61),Z3966⟩,⟨Z804,(R u98 Z1839 98),(R u127 (R u125 Z3153 125) 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z826,Z1905,(R Z3229 u128 128)⟩,⟨⟨Z330,Z4140,Z330,Z330⟩,(R u82 Z1108 82),Z2200,Z3661⟩,⟨Z544,(R u18 Z1296 18),Z2370,Z3913⟩,⟨Z703,Z1606,Z2804,Z3988⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u82 Z907 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3424⟩,⟨⟨Z349,Z4161,Z349,Z349⟩,Z1161,Z2254,Z3759⟩,⟨(R Z590 u28 28),Z1381,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3933⟩,⟨Z755,(R u98 (R u65 Z1695 65) 98),(R u59 Z2928 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z974 18),Z2064,Z3496⟩,⟨(R u1 Z420 1),Z1202,(R (R Z2299 u47 47) u61 61),Z3827⟩,⟨Z628,Z1455,(R u59 Z2614 59),Z3952⟩,⟨Z786,Z1777,(R u63 (R u59 Z3030 59) 63),Z4030⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z1043,(R u34 Z2131 34),Z3602⟩,⟨Z475,Z1229,Z2339,Z3881⟩,⟨Z653,Z1509,(R u125 Z2735 125),Z3970⟩,⟨Z808,Z1852,(R u127 (R u125 Z3163 125) 127),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1917 34) 40),Z3321⟩,⟨⟨Z334,Z4144,Z334,Z334⟩,(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨Z548,(R u92 (R u82 Z1316 82) 92),Z2376,Z3918⟩,⟨Z715,(R (R Z1630 u31 31) u64 64),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R u82 Z914 82),(R u40 Z2016 40),Z3452⟩,⟨Z387,(R (R Z1179 u95 95) u119 119),Z2258,Z3784⟩,⟨(R u92 Z597 92),(R u92 Z1426 92),Z2541,Z3937⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1732 98),(R Z2962 u123 123),Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4108 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1000 82),Z2093,Z3536⟩,⟨(R u65 Z437 65),Z1214,Z2307,Z3832⟩,⟨Z633,(R (R Z1473 u31 31) u61 61),Z2654,Z3957⟩,⟨Z790,(R Z1795 u115 115),(R u63 (R u59 Z3037 59) 63),Z4035⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,Z1057,(R u98 Z2148 98),Z3616⟩,⟨(R Z509 u66 66),Z1247,Z2344,Z3899⟩,⟨Z659,Z1516,Z2756,Z3974⟩,⟨Z812,Z1874,(R u125 Z3175 125),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,Z818,Z1887,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z315,Z4132,Z315,Z315⟩,Z1074,(R u98 Z2160 98),Z3632⟩,⟨Z519,Z1273,Z2358,Z3905⟩,⟨Z670,Z1534,Z2782,Z3980⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4074,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),Z3335⟩,⟨⟨Z342,Z4152,Z342,Z342⟩,Z1129,Z2230,Z3733⟩,⟨Z556,Z1341,(R u40 Z2446 40),Z3924⟩,⟨Z722,Z1659,Z2912,Z4003⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4092 u115 115),(R u1 Z195 1),(R u1 Z195 1)⟩,Z935,(R u40 Z2025 40),Z3463⟩,⟨(R Z404 u104 104),Z1185,(R u124 Z2266 124),Z3806⟩,⟨Z613,(R u124 (R u92 Z1433 92) 124),(R u98 (R u82 Z2583 82) 98),Z3944⟩,⟨Z779,(R u98 Z1740 98),(R u124 Z2994 124),Z4023⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4114,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1023,Z2106,Z3559⟩,⟨(R u65 Z447 65),Z1222,(R Z2324 u111 111),Z3866⟩,⟨Z645,(R Z1494 u95 95),Z2700,Z3963⟩,⟨Z795,(R u98 Z1827 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z822,Z1899,(R u125 Z3210 125)⟩,⟨⟨Z323,Z4136,Z323,Z323⟩,(R u18 Z1094 18),(R u59 Z2180 59),Z3639⟩,⟨Z541,Z1285,Z2367,Z3909⟩,⟨Z695,Z1542,Z2795,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z902 82),Z1997,Z3352⟩,⟨⟨Z346,(R Z4157 u115 115),Z346,Z346⟩,(R (R Z1154 u31 31) u55 55),Z2250,Z3741⟩,⟨Z560,(R u92 Z1369 92),(R (R Z2483 u104 104) u111 111),Z3929⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2922,Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,Z960,(R u40 Z2030 40),Z3488⟩,⟨(R u1 Z411 1),Z1190,Z2271,Z3816⟩,⟨Z621,(R u124 (R u92 Z1439 92) 124),(R u59 Z2603 59),Z3949⟩,⟨Z783,Z1753,(R u124 Z3004 124),Z4027⟩⟩,⟨⟨⟨Z281,(R Z4118 u115 115),Z281,Z281⟩,Z1037,(R u34 Z2119 34),Z3591⟩,⟨Z455,Z1226,Z2332,Z3875⟩,⟨Z650,Z1503,(R (R Z2722 u55 55) u61 61),Z3967⟩,⟨Z805,(R u98 Z1840 98),(R u127 (R u125 Z3154 125) 127),(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,Z828,(R u40 (R u34 Z1906 34) 40),Z3317⟩,⟨⟨Z331,(R Z4141 u115 115),Z331,Z331⟩,(R u82 Z1109 82),Z2205,Z3680⟩,⟨Z545,(R u18 Z1297 18),Z2371,Z3914⟩,⟨Z704,(R (R Z1627 u28 28) u31 31),Z2859,Z3991⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4083,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z909 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3434⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,Z1167,(R u124 Z2255 124),Z3762⟩,⟨(R Z591 u28 28),(R (R Z1393 u95 95) u123 123),(R (R Z2487 u104 104) u128 128),(R Z3934 u115 115)⟩,⟨(R Z771 u95 95),(R u34 (R Z1729 u2 2) 34),(R u125 Z2944 125),Z4015⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4105,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z997 82),Z2071,Z3498⟩,⟨(R u1 Z421 1),Z1210,(R (R Z2300 u47 47) u61 61),Z3829⟩,⟨Z630,(R (R Z1469 u31 31) u61 61),(R Z2617 u55 55),Z3954⟩,⟨Z787,Z1779,(R u63 (R u59 Z3031 59) 63),Z4031⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,Z1051,(R u34 Z2135 34),Z3613⟩,⟨Z486,Z1234,Z2341,Z3895⟩,⟨Z656,Z1510,(R Z2749 u119 119),Z3971⟩,⟨Z809,Z1860,(R u127 (R u125 Z3164 125) 127),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4070,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1918 34) 40),Z3323⟩,⟨⟨Z335,Z4146,Z335,Z335⟩,(R u82 Z1119 82),(R Z2220 u123 123),Z3703⟩,⟨Z550,(R u82 Z1319 82),Z2378,Z3919⟩,⟨Z718,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3997⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,(R u82 (R Z916 u66 66) 82),(R u40 Z2018 40),Z3456⟩,⟨Z400,(R (R Z1180 u95 95) u119 119),(R u124 Z2259 124),Z3793⟩,⟨(R u92 Z601 92),(R u124 (R u92 Z1427 92) 124),(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),Z2965,Z4019⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u92 (R u82 Z1007 82) 92),Z2094,Z3538⟩,⟨(R u65 Z440 65),Z1215,(R u125 Z2308 125),Z3848⟩,⟨Z634,(R u125 Z1480 125),(R Z2671 u60 60),Z3958⟩,⟨Z791,(R Z1796 u115 115),(R u124 Z3111 124),Z4036⟩⟩,⟨⟨⟨Z308,(R Z4127 u115 115),Z308,Z308⟩,Z1063,(R u98 Z2151 98),Z3617⟩,⟨Z512,Z1259,Z2345,Z3900⟩,⟨Z660,Z1525,Z2757,(R Z3975 u115 115)⟩,⟨Z813,Z1875,Z3177,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,Z1892,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z317,Z4133,Z317,Z317⟩,Z1076,(R u98 Z2161 98),Z3633⟩,⟨Z530,Z1274,Z2359,Z3906⟩,⟨Z671,Z1538,Z2783,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z891 18),(R Z1955 u104 104),Z3337⟩,⟨⟨Z343,(R Z4153 u115 115),Z343,Z343⟩,Z1132,Z2236,Z3735⟩,⟨Z557,Z1355,(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),(R u59 Z2914 59),Z4004⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4094,(R u1 Z205 1),(R u1 Z205 1)⟩,Z936,(R u40 Z2026 40),Z3464⟩,⟨(R Z405 u104 104),Z1187,Z2267,Z3808⟩,⟨Z618,(R u124 (R u92 Z1436 92) 124),(R u98 (R u82 Z2586 82) 98),Z3945⟩,⟨Z780,(R u98 Z1742 98),(R u124 Z2995 124),Z4024⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,Z1025,Z2112,Z3560⟩,⟨(R u65 Z449 65),Z1223,Z2329,Z3868⟩,⟨Z646,Z1500,Z2707,Z3964⟩,⟨Z796,(R u98 Z1828 98),(R u127 (R u125 Z3151 125) 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,Z823,Z1903,(R u125 Z3211 125)⟩,⟨⟨Z328,Z4137,Z328,Z328⟩,(R u82 Z1103 82),(R u59 Z2186 59),Z3641⟩,⟨Z542,Z1286,Z2368,Z3911⟩,⟨Z701,Z1546,Z2799,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z903 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3380⟩,⟨⟨Z347,Z4158,Z347,Z347⟩,(R (R Z1155 u31 31) u55 55),(R u124 Z2252 124),Z3756⟩,⟨Z565,(R u92 Z1370 92),(R (R Z2484 u111 111) u128 128),Z3930⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),(R u59 Z2926 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4101,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z966 u115 115),(R u40 Z2031 40),Z3493⟩,⟨(R u1 Z414 1),Z1191,Z2276,Z3823⟩,⟨Z622,(R u92 Z1441 92),(R u59 Z2608 59),Z3950⟩,⟨Z784,Z1765,Z3016,(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z282,Z4119,Z282,Z282⟩,Z1038,(R u34 Z2125 34),Z3595⟩,⟨Z460,Z1227,Z2333,Z3878⟩,⟨Z651,Z1504,(R (R Z2724 u55 55) u61 61),Z3968⟩,⟨Z806,(R u98 Z1841 98),(R u127 (R u125 Z3161 125) 127),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4067,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z829,(R u34 Z1911 34),Z3318⟩,⟨⟨Z332,(R Z4142 u115 115),Z332,Z332⟩,(R u82 Z1113 82),Z2211,Z3684⟩,⟨Z546,(R u18 Z1305 18),Z2374,Z3915⟩,⟨Z706,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3992⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3445⟩,⟨⟨(R u40 Z369 40),Z4164,(R u40 Z369 40),(R u40 Z369 40)⟩,(R Z1176 u95 95),Z2256,Z3763⟩,⟨Z593,(R u92 Z1423 92),(R Z2537 u115 115),Z3935⟩,⟨(R Z772 u111 111),(R u98 Z1730 98),Z2948,Z4016⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4106,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u92 (R u82 Z998 82) 92),Z2088,Z3505⟩,⟨(R u1 Z423 1),Z1211,(R Z2301 u61 61),Z3830⟩,⟨Z631,(R (R Z1470 u31 31) u61 61),Z2647,(R Z3955 u115 115)⟩,⟨Z788,Z1781,(R u63 (R u59 Z3035 59) 63),Z4033⟩⟩,⟨⟨⟨Z289,Z4124,Z289,Z289⟩,Z1052,(R u34 Z2137 34),Z3614⟩,⟨Z497,Z1235,Z2342,Z3896⟩,⟨Z657,Z1513,Z2753,Z3972⟩,⟨Z810,Z1866,(R u127 (R u125 Z3165 125) 127),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z3325⟩,⟨⟨Z336,Z4147,Z336,Z336⟩,(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3704⟩,⟨Z551,(R u92 (R u82 Z1325 82) 92),Z2379,Z3921⟩,⟨Z719,(R (R Z1632 u28 28) u64 64),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4089,(R Z191 u66 66),(R Z191 u66 66)⟩,Z922,(R u40 Z2019 40),Z3458⟩,⟨(R Z401 u104 104),(R (R Z1181 u95 95) u119 119),(R u124 Z2261 124),Z3794⟩,⟨(R u92 Z605 92),(R u124 (R u92 Z1429 92) 124),(R u34 (R u18 Z2560 18) 34),Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),Z2971,Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u92 (R u82 Z1010 82) 92),Z2100,Z3540⟩,⟨(R u65 Z441 65),Z1216,Z2309,Z3849⟩,⟨Z637,(R u125 Z1491 125),(R u124 Z2690 124),Z3960⟩,⟨Z792,(R u40 (R u34 Z1810 34) 40),(R u124 (R u92 Z3112 92) 124),Z4037⟩⟩,⟨⟨⟨Z309,Z4128,Z309,Z309⟩,Z1064,(R u98 Z2152 98),Z3618⟩,⟨Z513,Z1262,Z2348,Z3901⟩,⟨Z667,Z1528,Z2776,Z3976⟩,⟨Z814,Z1880,Z3197,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
