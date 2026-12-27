import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 90119) (lf 32439284441139) (lf 123709622509769) (lf 3490127)) (node (lf 46731190542357) (lf 136901614297241) (lf 1876195) (lf 15369175064)) (node (lf 103914654638235) (lf 21475369016) (lf 132507057856689) (lf 123156980039726)) (node (lf 8486285992611741450374) (lf 1695823) (lf 3293443) (lf 131955757547606))) (node (node (lf 11208351879) (lf 1482805) (lf 9150562459341049888920) (lf 3539297)) (node (lf 100615582834835) (lf 3959775259) (lf 1044962122311188646) (lf 128653330300956)) (node (lf 10805829787) (lf 1745101) (lf 133605898215603) (lf 131953610063926)) (node (lf 58827026554891) (lf 12470512451469814947906) (lf 3473695) (lf 16643981413))) (node (node (lf 95118293049483) (lf 31339772796951) (lf 15101305045) (lf 3285391)) (node (lf 101715094462613) (lf 33539064438813) (lf 132506789159081) (lf 128653464518686)) (node (lf 417827) (lf 118211393151111) (lf 16712114357) (lf 113262583201856)) (node (lf 7315365933) (lf 14832804051) (lf 3506479) (lf 7315365933))) (node (node (lf 3422724115) (lf 35737953558569) (lf 193520556802136) (lf 3244411)) (node (lf 102814874558603) (lf 1581243) (lf 129758144315562) (lf 15033720928)) (node (lf 1026919682631073954) (lf 13758980235) (lf 942187) (lf 16107044931)) (node (lf 166029410254886) (lf 119311441748119) (lf 3440961) (lf 166029410254886)))) (node (node (node (lf 1138823) (lf 133602945179827) (lf 119311441666201) (lf 3293523)) (node (lf 1237015) (lf 106115288604825) (lf 1892455) (lf 133051108442136)) (node (lf 121506840682645) (lf 12953460897) (lf 16175136944) (lf 133052584837166)) (node (lf 11879653543) (lf 13893189774) (lf 3482023) (lf 126458870415456))) (node (node (lf 13356032135) (lf 7852171285) (lf 14832787611) (lf 3342691)) (node (lf 100615582834823) (lf 12685107355) (lf 66528037642343) (lf 10940039198)) (node (lf 88521357631641) (lf 1630279) (lf 1099011914909499570) (lf 12482797626)) (node (lf 129205167038635) (lf 16309199059) (lf 3195173) (lf 133056342933606))) (node (node (lf 113810124955787) (lf 1396146674501828630) (lf 1810645) (lf 3539313)) (node (lf 972865490711134356) (lf 12953559227) (lf 9150634525732254580904) (lf 11678277678)) (node (lf 1466531) (lf 1035941177416278150) (lf 66527500640313) (lf 15369502784)) (node (lf 11611234445) (lf 16443449557) (lf 3359031) (lf 11611234445))) (node (node (lf 82814444134824463330082835) (lf 66524279136281) (lf 15101296800) (lf 3383707)) (node (lf 10671579283) (lf 1532087) (lf 13429720636300764741676) (lf 15704809578)) (node (lf 30239724199943) (lf 129206509461643) (lf 16443613405) (lf 123159127523406)) (node (lf 96218744414351) (lf 118761685827734) (lf 3547567) (lf 96218744414351)))) (node (node (node (lf 1335435) (lf 133603213631667) (lf 136903762026649) (lf 3490135)) (node (lf 30238650327059) (lf 7084382990303170461848) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 1302559) (lf 581699) (lf 7852679251) (lf 12214362166)) (node (lf 15637815465) (lf 7583948877) (lf 3391763) (lf 136354475212896))) (node (node (lf 13624254603) (lf 16443154611) (lf 14765670554) (lf 3506535)) (node (lf 118209782145171) (lf 12550824107) (lf 136905372803303) (lf 105563719991326)) (node (lf 106113677893785) (lf 12027736550504384708614) (lf 66528305913909) (lf 12483076154)) (node (lf 129205167022219) (lf 133605092909203) (lf 3326245) (lf 136355146301546))) (node (node (lf 113811198828687) (lf 12416639143) (lf 1810589) (lf 3252619)) (node (lf 1269787) (lf 106115557138589) (lf 7181262891) (lf 12483584058)) (node (lf 1384611) (lf 15638143177) (lf 1693419987324829752) (lf 133053792796736)) (node (lf 15906250925) (lf 16443416725) (lf 3506487) (lf 15906250925))) (node (node (lf 14161191059) (lf 66524816023593) (lf 133606435250403) (lf 95667712540696)) (node (lf 12550627475) (lf 1499295) (lf 15906726093) (lf 16643981347)) (node (lf 96218610196615) (lf 761933) (lf 16376496348) (lf 131955220676686)) (node (lf 132504104607919) (lf 66526963769431) (lf 3293509) (lf 132504104607919)))) (node (node (node (lf 319495) (lf 8929061901273753084066) (lf 136903761928345) (lf 3375457)) (node (lf 47830836371463) (lf 4094124075) (lf 128108608643239) (lf 113260167282716)) (node (lf 19193389082) (lf 1459221260487196738) (lf 63228563054643) (lf 12214640694)) (node (lf 32438747504683) (lf 7584096333) (lf 3522841) (lf 15705350250))) (node (node (lf 11476885643) (lf 12685058197) (lf 1810525) (lf 3342697)) (node (lf 6715326495144419672198) (lf 846779546229620890) (lf 136904835915945) (lf 123155906297886)) (node (lf 864779649745649816) (lf 127008023060679) (lf 136905641320629) (lf 131953878499386)) (node (lf 8633913991695749628042) (lf 7852499029) (lf 3359023) (lf 8633913991695749628042))) (node (node (lf 927837191354310790) (lf 828762948696850582) (lf 123709890863261) (lf 3506553)) (node (lf 32437673615379) (lf 12953559197) (lf 130307900137643) (lf 1335363)) (node (lf 1876137) (lf 12175328511995280900106) (lf 136905574121656) (lf 15033172035)) (node (lf 1433647) (lf 1540279456911474710) (lf 3277117) (lf 1433647))) (node (node (lf 12013756563) (lf 106115288719513) (lf 827491) (lf 10201096216)) (node (lf 33537051025429) (lf 175926223011896) (lf 15906480301) (lf 105564793733166)) (node (lf 127004935774343) (lf 13758980237) (lf 134156258083004) (lf 14362124374)) (node (lf 1080969475564880044) (lf 66526963769369) (lf 3342667) (lf 1080969475564880044))))) (node (node (node (node (lf 155655) (lf 32439284424723) (lf 136904298930391) (lf 3539279)) (node (lf 99516339658901) (lf 106115288703129) (lf 1908965) (lf 126454038577176)) (node (lf 103914386186389) (lf 12953559225) (lf 16175169768) (lf 15369355310)) (node (lf 1384489) (lf 183623744045126) (lf 3326211) (lf 133055269191766))) (node (node (lf 13355835527) (lf 7852171315) (lf 9150593986187843141784) (lf 3228003)) (node (lf 118207768879251) (lf 11584825526706189451290) (lf 127558852591782) (lf 131951865233436)) (node (lf 10671579279) (lf 1876173) (lf 134156727894226) (lf 133053121708086)) (node (lf 90068884532266470469812234) (lf 12470512450370236071954) (lf 3490079) (lf 16644874360))) (node (node (lf 112710479093899) (lf 31339772698647) (lf 15101305037) (lf 3375473)) (node (lf 119307817394327) (lf 35738221977629) (lf 136904835670185) (lf 131951999451166)) (node (lf 811043) (lf 127007486173319) (lf 16443416757) (lf 117660629778496)) (node (lf 1351139265865949226) (lf 16443416787) (lf 3522863) (lf 1351139265865949226))) (node (node (lf 1812127763) (lf 35737953558553) (lf 123709890961569) (lf 3277179)) (node (lf 10537361547) (lf 1581239) (lf 1062978719843958954) (lf 15435874339)) (node (lf 1368103) (lf 129206375243915) (lf 942139) (lf 16241279043)) (node (lf 11879702699) (lf 118211661586583) (lf 3473729) (lf 11879702699)))) (node (node (node (lf 1204359) (lf 102816485367955) (lf 136903762043033) (lf 3359063)) (node (lf 30238650343447) (lf 136902151184553) (lf 57731273482311) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 106115557171377) (lf 132506990739632) (lf 136351119769646)) (node (lf 12416524455) (lf 13893157006) (lf 3514795) (lf 128657893703776))) (node (node (lf 891803995751956615) (lf 12416622771) (lf 14832722075) (lf 3359079)) (node (lf 118207768879239) (lf 103916399648939) (lf 13282160193960349040680) (lf 95668115193886)) (node (lf 123705863954589) (lf 56630687948871) (lf 133605831098546) (lf 113262180548666)) (node (lf 129204227498123) (lf 14295916691) (lf 3227941) (lf 136354877866086))) (node (node (lf 113811198697611) (lf 1396146674501730326) (lf 14832803997) (lf 3277173)) (node (lf 972878684850667668) (lf 12685107381) (lf 9150666052578913616040) (lf 12214255651)) (node (lf 1859747) (lf 1035945575462789254) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 15906218155) (lf 14564368533) (lf 3408183) (lf 15906218155))) (node (node (lf 10134659219) (lf 35737953542169) (lf 15101264032) (lf 85772107743256)) (node (lf 102815008776331) (lf 1532079) (lf 16175177963) (lf 16107462768)) (node (lf 56628540203047) (lf 15772246155) (lf 16443613373) (lf 15369617486)) (node (lf 11745452175) (lf 118211594469526) (lf 3178821) (lf 11745452175)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 136904298930377) (lf 3539287)) (node (lf 47830836371475) (lf 9150449853405433594024) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 157232243359766) (lf 614467) (lf 7852679219) (lf 113261912113206)) (node (lf 15637881001) (lf 7584096335) (lf 3293463) (lf 15435874405))) (node (node (lf 10403045515) (lf 12685090997) (lf 14765605018) (lf 3539303)) (node (lf 118208171532423) (lf 12550824091) (lf 132506789404873) (lf 10603749406)) (node (lf 123705863938201) (lf 118211393167559) (lf 13724904574675183108148) (lf 15369453626)) (node (lf 6862972516324592599178) (lf 16309182611) (lf 3162407) (lf 133057014022256))) (node (node (lf 783713206178758790) (lf 12282388647) (lf 15101305045) (lf 3375481)) (node (lf 17044376608787) (lf 12953559221) (lf 13355929156955920744490) (lf 12885426211)) (node (lf 1417379) (lf 127557845983430) (lf 136905641238745) (lf 136352327729216)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3522871) (lf 15906349229))) (node (node (lf 10403111059) (lf 66524816023577) (lf 1053968771944571042) (lf 100065759117336)) (node (lf 12550627467) (lf 1433759) (lf 15906726061) (lf 16644333688)) (node (lf 127005338443943) (lf 893005) (lf 16376496316) (lf 133054732320846)) (node (lf 132504104607917) (lf 53332287348761) (lf 3342661) (lf 132504104607917)))) (node (node (node (lf 2617434119) (lf 8929043885775664726162) (lf 9150593986187843240136) (lf 3440993)) (node (lf 47832447049751) (lf 4094124059) (lf 127008828350631) (lf 117658213859356)) (node (lf 19193389078) (lf 1679561) (lf 134706483716307) (lf 15369420854)) (node (lf 58827026571307) (lf 794701) (lf 3391773) (lf 16108003440))) (node (node (lf 13624369291) (lf 16443220149) (lf 53332555767837) (lf 3359083)) (node (lf 7896026202252887867526) (lf 1548349) (lf 128108608430249) (lf 10604027934)) (node (lf 1008911880453079196) (lf 118210990497927) (lf 16443662549) (lf 133053390143546)) (node (lf 1417261) (lf 6241820693) (lf 3408175) (lf 1417261))) (node (node (lf 7600842271574514024582) (lf 1515577) (lf 15101304989) (lf 3539321)) (node (lf 32437673615371) (lf 12685058205) (lf 129207851638955) (lf 13825761358)) (node (lf 1482925) (lf 13893214411) (lf 136905573990584) (lf 827459)) (node (lf 166029410254886) (lf 1540279456911376406) (lf 3350935) (lf 166029410254886))) (node (node (lf 14161240211) (lf 136902151184567) (lf 860261) (lf 113259898847256)) (node (lf 51131384569877) (lf 175926223011896) (lf 8855504637150434525356) (lf 11677491246)) (node (lf 127005338427527) (lf 15906611405) (lf 134156258083004) (lf 15369683030)) (node (lf 1080969475564880040) (lf 123709622509781) (lf 3359055) (lf 1080969475564880040))))) (node (node (node (node (lf 548875) (lf 63225878470707) (lf 123709622509721) (lf 3162451)) (node (lf 954862087250813074) (lf 136902151184565) (lf 1941733) (lf 128653061865496)) (node (lf 103914386186381) (lf 12953559217) (lf 132506990739632) (lf 128654538260526)) (node (lf 3825541159) (lf 113813078204559) (lf 3350935) (lf 136353804124246))) (node (node (lf 11208417415) (lf 4094107701) (lf 9150593986187708924056) (lf 3260771)) (node (lf 87421443301511) (lf 12685107379) (lf 127008761233574) (lf 133051376877596)) (node (lf 10671546511) (lf 1876181) (lf 134156727894194) (lf 136351656640566)) (node (lf 129204361732267) (lf 14430150867) (lf 3522847) (lf 128658296356966))) (node (node (lf 112160656171146) (lf 30239992635415) (lf 1843421) (lf 3457393)) (node (lf 119309428072601) (lf 35738221912093) (lf 9150666052579048063144) (lf 133051511095326)) (node (lf 1368227) (lf 127008023044231) (lf 9150688575524852891828) (lf 123158187999296)) (node (lf 11879686315) (lf 14295916693) (lf 3277107) (lf 11879686315))) (node (node (lf 5570224147) (lf 66524816023607) (lf 15101296856) (lf 3342715)) (node (lf 12550643867) (lf 1581231) (lf 129207784521898) (lf 15436374118)) (node (lf 30239724216359) (lf 15772278987) (lf 876603) (lf 16643981379)) (node (lf 97318524510351) (lf 118761685926086) (lf 3506497) (lf 97318524510351)))) (node (node (node (lf 1335431) (lf 133603213615283) (lf 136904298930389) (lf 3424599)) (node (lf 47830836387863) (lf 136902151184537) (lf 57731273252903) (lf 86871887822876)) (node (lf 8117414157133615939724) (lf 106115557171361) (lf 1990771) (lf 102266795671606)) (node (lf 15637749927) (lf 113813011087502) (lf 3547567) (lf 131956428636256))) (node (node (lf 1138699) (lf 12685058227) (lf 14161633435) (lf 3424615)) (node (lf 118209782161559) (lf 103916399648923) (lf 13282196222757368004648) (lf 100066161770526)) (node (lf 123705863954585) (lf 56630151012359) (lf 2007157) (lf 117660227125306)) (node (lf 129205167055019) (lf 16309215443) (lf 3260709) (lf 131957099724906))) (node (node (lf 113810124955783) (lf 1396146124410372118) (lf 1810637) (lf 3309941)) (node (lf 972878685320454294) (lf 12685107373) (lf 1925227) (lf 12215148598)) (node (lf 434211) (lf 14564270279) (lf 1693419988130267192) (lf 128655746220096)) (node (lf 12685025453) (lf 16443482325) (lf 3424567) (lf 12685025453))) (node (node (lf 10403094675) (lf 66524816023605) (lf 1859683) (lf 86871619387416)) (node (lf 10671579275) (lf 1532063) (lf 132507057873101) (lf 16241279011)) (node (lf 56628003266567) (lf 1053955576194228362) (lf 16443482301) (lf 126457662455886)) (node (lf 132503030849709) (lf 1777753) (lf 3227973) (lf 132503030849709)))) (node (node (node (lf 89070240874630) (lf 133603213598867) (lf 123709622395033) (lf 3244381)) (node (lf 47832446984211) (lf 1531963) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 157232243359766) (lf 680003) (lf 64329148424243) (lf 117659958689846)) (node (lf 1044936280432255142) (lf 794703) (lf 3424537) (lf 15436914790))) (node (node (lf 11476787339) (lf 12416622741) (lf 120960373571738) (lf 3211625)) (node (lf 118209782210711) (lf 12550758555) (lf 132506789404841) (lf 113260301500446)) (node (lf 123708011454621) (lf 127007486189767) (lf 16712114419) (lf 126456320278586)) (node (lf 8633913991695816810658) (lf 1089988771796639890) (lf 3162411) (lf 136355548954736))) (node (node (lf 927828394254614662) (lf 12282388631) (lf 123709890928797) (lf 3424633)) (node (lf 17044376608779) (lf 106115557073053) (lf 130307900334283) (lf 12886237248)) (node (lf 1417385) (lf 1663051) (lf 136905641238713) (lf 13825065027)) (node (lf 15906218125) (lf 1761367) (lf 3391803) (lf 15906218125))) (node (node (lf 12013723795) (lf 101717107974297) (lf 1089997568963535010) (lf 102264782405656)) (node (lf 6862900449933387776138) (lf 864793395251757214) (lf 16175177933) (lf 100067235512366)) (node (lf 100616656707719) (lf 14832738507) (lf 16376365244) (lf 136353267253326)) (node (lf 132504104607913) (lf 66526426882073) (lf 3162439) (lf 132504104607913)))) (node (node (node (lf 4764917767) (lf 8929061900174174208146) (lf 8265118743802991411352) (lf 3490145)) (node (lf 47832446984199) (lf 3959840811) (lf 127558852821190) (lf 123155772080156)) (node (lf 157232243359766) (lf 1745097) (lf 134706483716275) (lf 126456051843126)) (node (lf 32438747488267) (lf 925793) (lf 3359007) (lf 16241279077))) (node (node (lf 13624500363) (lf 16443154581) (lf 53332555702301) (lf 3539307)) (node (lf 7896026205551422750854) (lf 35738222026805) (lf 136905372803273) (lf 15369224222)) (node (lf 319523) (lf 127007083520135) (lf 16443662517) (lf 136351925076026)) (node (lf 4094009387) (lf 7852433429) (lf 3440943) (lf 4094009387))) (node (node (lf 1204243) (lf 35737953558581) (lf 14832803997) (lf 3187075)) (node (lf 10671595675) (lf 12684992669) (lf 129758144512202) (lf 14362001443)) (node (lf 1876141) (lf 129206509478091) (lf 136904768684216) (lf 15435874371)) (node (lf 20267261994) (lf 1540278906820018198) (lf 3375425) (lf 20267261994))) (node (node (lf 14161436819) (lf 101717107875993) (lf 893029) (lf 117657945423896)) (node (lf 1279072875734867994) (lf 175926223011896) (lf 1974385) (lf 113261375242286)) (node (lf 127005875298439) (lf 15906480269) (lf 3162371) (lf 126458199326806)) (node (lf 1080969475564863656) (lf 136903762043093) (lf 3440975) (lf 1080969475564863656))))) (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3277139)) (node (lf 954862087519248530) (lf 136901614280857) (lf 2007269) (lf 131951596797976)) (node (lf 103914654638229) (lf 12953526449) (lf 16175169712) (lf 131953073193006)) (node (lf 7046897705) (lf 13893189830) (lf 3449251) (lf 15369764960))) (node (node (lf 13355901063) (lf 7852236853) (lf 14832787659) (lf 3309923)) (node (lf 118208171548823) (lf 12685107371) (lf 1908841) (lf 136349911810076)) (node (lf 720663361889681550) (lf 125358554317000) (lf 134156727763122) (lf 105565599039546)) (node (lf 102815948431499) (lf 133605092925651) (lf 3178789) (lf 131956831289446))) (node (node (lf 112161729912970) (lf 1396146674501828646) (lf 15101304989) (lf 3482023)) (node (lf 828750302635278484) (lf 11658617006051033448476) (lf 8855486620552901755048) (lf 136350046027806)) (node (lf 1400995) (lf 963883583378350214) (lf 2039929) (lf 12885729344)) (node (lf 12684992683) (lf 14832836821) (lf 3326259) (lf 12684992683))) (node (node (lf 5570453523) (lf 66524279136297) (lf 123709823844512) (lf 3416479)) (node (lf 102815008776339) (lf 1581215) (lf 1941613) (lf 15704342563)) (node (lf 56628003282983) (lf 13893197963) (lf 207815348928570) (lf 117661569302606)) (node (lf 11879702695) (lf 118761685926038) (lf 3522881) (lf 11879702695)))) (node (node (node (lf 1204363) (lf 133602810945683) (lf 123709622493337) (lf 3473751)) (node (lf 47832447000599) (lf 136901614182553) (lf 1612345848116297798) (lf 95667980976156)) (node (lf 8117414155484147122316) (lf 869298094524989600) (lf 7852679267) (lf 105565330604086)) (node (lf 12416589993) (lf 6510207053) (lf 3383707) (lf 133055940280416))) (node (node (lf 2885902347) (lf 12148170901) (lf 14765670602) (lf 3457383)) (node (lf 118208171532435) (lf 103916399583387) (lf 13282196226605860028456) (lf 102265185058846)) (node (lf 123708011454623) (lf 12027736546106338197510) (lf 66528306159701) (lf 123157785346106)) (node (lf 129204361715851) (lf 14430134419) (lf 3309861) (lf 133056611369066))) (node (node (lf 113811198697607) (lf 12416639155) (lf 14832738461) (lf 3342709)) (node (lf 972878685320454292) (lf 12685107357) (lf 7315742763) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 11879686285) (lf 14832803989) (lf 3473719) (lf 11879686285))) (node (node (lf 12013707411) (lf 35737953443865) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 12550660251) (lf 1499311) (lf 132507057873069) (lf 16241680498)) (node (lf 88859811120682653817520134) (lf 630859) (lf 15906611389) (lf 128656685744206)) (node (lf 132503030849705) (lf 53332287348821) (lf 3260741) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 6863008549520194945170) (lf 136904298930329) (lf 3318163)) (node (lf 30238650327047) (lf 4094124083) (lf 128108608643271) (lf 10469531676)) (node (lf 157232243359766) (lf 811075) (lf 7718199347) (lf 123157516910646)) (node (lf 1400875) (lf 925775) (lf 3490073) (lf 15704342629))) (node (node (lf 13624270987) (lf 16443187381) (lf 14094516378) (lf 3309929)) (node (lf 118209782145159) (lf 102816351084699) (lf 136904835915977) (lf 117658348077086)) (node (lf 123708011454617) (lf 113812943986823) (lf 136905641320661) (lf 128655343566906)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 3375405) (lf 136355683172466))) (node (node (lf 927837191354310794) (lf 12282290327) (lf 15101305037) (lf 3449251)) (node (lf 32437673631771) (lf 12953559213) (lf 130307900334251) (lf 548899)) (node (lf 1482921) (lf 58829174317131) (lf 136905574121688) (lf 14362001475)) (node (lf 8707709976289488486540) (lf 1540279456911474758) (lf 3244349) (lf 8707709976289488486540))) (node (node (lf 14161207443) (lf 136901614297269) (lf 1089999767986790562) (lf 105563317338136)) (node (lf 1286173) (lf 1581121) (lf 16175177901) (lf 102266258800686)) (node (lf 127005875314855) (lf 15906480331) (lf 15839494332) (lf 123159664394326)) (node (lf 864788446912544936) (lf 66526963769429) (lf 3342663) (lf 864788446912544936)))) (node (node (node (lf 10134610055) (lf 8929061901273685835922) (lf 9150593986187843240088) (lf 3514795)) (node (lf 84023517438318590189256710) (lf 3959840795) (lf 127558852821158) (lf 126454307012636)) (node (lf 88521357615247) (lf 1876169) (lf 134706483585203) (lf 128655075131446)) (node (lf 58827831894059) (lf 1728595) (lf 3440927) (lf 16242221170))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 1567303803253391388) (lf 3244397)) (node (lf 10330573028832560988180) (lf 35738222026781) (lf 136905372803241) (lf 126454441230366)) (node (lf 352291) (lf 127008023109831) (lf 16712114389) (lf 12885450816)) (node (lf 7315234859) (lf 14564368595) (lf 3457327) (lf 7315234859))) (node (node (lf 1812111379) (lf 66524279136309) (lf 1843297) (lf 3219847)) (node (lf 10537361555) (lf 7084401006900703232156) (lf 129758144512170) (lf 14362632278)) (node (lf 1876149) (lf 15772262603) (lf 1121530463204868280) (lf 15704342595)) (node (lf 20267261990) (lf 119311441748167) (lf 3408193) (lf 20267261990))) (node (node (lf 29139004497941) (lf 136901614297257) (lf 958565) (lf 123155503644696)) (node (lf 88521223397525) (lf 21475369020) (lf 202317723697256) (lf 117659421818926)) (node (lf 6715398561535624495238) (lf 1062970472097464460) (lf 3187075) (lf 128657222615126)) (node (lf 1466419) (lf 119311441764505) (lf 3457359) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a23dcc3ad07c9 0x19a4315447d88fa 0x1676334859c8c57 0x1ef608b87bb8bba) (w 0x18b43dfc6570b79 0xe223e1c1db0f83 0x7241bf47c5806a 0x1f2633485dc8f8f)) (q (w 0x14a3e5c7bb05fd 0x16342f347cd806a 0x17923e7c3010bcf 0x1f462d183010b16) (w 0x17843e9c6570ca9 0x1f5e180854d0fab 0x12723ecc01f0715 0x102419347db88e2))) (q (q (w 0x1f7e33485b88fbb 0x46c3f0c59d0ca5 0x195432b861a8fc7 0x1f9e254854a8fcb) (w 0x194a3f4c59d0c31 0x19542a747eb8cd2 0x18ac32947ed8b0e 0x1fbe25487e7091e)) (q (w 0xc023f8c39d0d85 0x153c32a85870bc2 0x18be2c4862e8cab 0xc043f9c7c90b71) (w 0x1fac2e447f583c2 0x1fde1b2842e8fd7 0xe1a3fcc329070d 0x63426547fb867e)))) (q (q (q (w 0x1ffe1ce87ac8ffb 0x10cc400c0330711 0x16342d2480386ce 0x16ac328863e8b4b) (w 0x5ac0ed44e989d2 0x1ed41ce8790900b 0x202628d84dc900f 0x772405c0210715)) (q (w 0x16822dcc58f0b72 0x45c406c5bf0c8e 0x204615f86a2901f 0x1ce2409c3290715) (w 0x205e3978815873a 0xfa240cc16b03bd 0x85400a481b8156 0x994123481d8292))) (q (q (w 0x20864068118903f 0x208e14c829b03c2 0x85a412c08b0235 0x72c2b948278456) (w 0x11143a24829838e 0x20b627585029057 0x20be222813708d1 0x149a418c40b0ab9)) (q (w 0x13ac26e48338a6a 0x1eee3dd811a906b 0xb3c393483785fe 0xb94355483985b2) (w 0x187c30e483b85ce 0x17fa41ec5e50c3b 0x187c30045ff8c8e 0x1732323c5c10c03))))) (q (q (q (q (w 0x38c00a45878b0e 0x199c2ea483f81be 0x394368883e8bab 0x1b5636a8014907f) (w 0x52370c6e10029 0x115c23446d18da2 0x11ac20a840f064e 0x210e22983269083)) (q (w 0xd6c219484588ae 0xffc3ee4847889a 0x212622284688fbb 0x77c2dfc5890b7d) (w 0xb7c2b9484b8bc6 0x5740af8485090e 0x213e33485c8909b 0x1772428c7d50a9d))) (q (q (w 0x21561258853909e 0x92c42bc58b0ba1 0x121c2b848598b46 0x195c306485b890a) (w 0xf6c42ec59f0c1b 0x2186334860a90bf 0x161c2cf48638ca6 0x1b36366801490cb)) (q (w 0x77c2c6c58d0b85 0x1c5413287848b87 0x113419348678e86 0x1c541f8872490d3) (w 0x218430c486b8e2e 0x21be2c585a290db 0x182a438c40b0ab5 0x9943c8460b8f92)))) (q (q (q (w 0x4523e4c7170e8a 0x162c2e0411590be 0x5822c5c5a303be 0xc622d1c77b0dbe) (w 0x121c2b946df8bd6 0x16142d84873890a 0xd9c2194585829e 0x21d629a855a8b63)) (q (w 0x21de24084870a49 0xf9a43cc83d05fd 0x12436a487b875e 0x13a40a7487d8e82) (w 0x21fe2a4849289d3 0x137a440c5350a49 0x212c17f488388e2 0x17ee33485fa910b))) (q (q (w 0xe2a443c8650225 0xccc1c54889867e 0x44e2d281129117 0x1682446c5350aad) (w 0x13d4283488f8bfe 0x224e25a84a29123 0x12c1c5489582e6 0x17363df85cc912f)) (q (w 0xe2c1c3803700a5 0x226642f811a8f7f 0x1a7a44dc367085d 0x1cea44ec735057e) (w 0x124a44fc6a5057e 0x1f4408d48a18952 0x229636480149147 0x21a36dc6db0029)))))) (q (q (q (q (q (w 0x121c29148a7845e 0x203408d48a98902 0x5140c048ab83be 0x6240c685088303) (w 0x1afc06b869e915b 0x121c2ac48af8e6a 0xd4428448b18906 0x22d62c486449167)) (q (w 0x22de01d84e108ed 0x22e637f83f10e15 0x138245dc4b306a5 0x18ea45ec1c703a6) (w 0xd0c1c5463b8cd2 0x22fe42583008cd3 0x163c460c5dd0601 0x23161a0838a9187))) (q (q (w 0x1e02463c3a5064d 0x9c1c548c9873a 0x23362ee82fc9197 0x15f22e6c5cd03c1) (w 0x1c2d388cf8cba 0x66c0d088d1829e 0x686253854c8337 0x153a297c52f0a9d)) (q (w 0x67c0f048d387f2 0xf2e1e5808691ab 0x235e3d882650e99 0x23660ee87f305fd) (w 0x15f62bf857d000d 0x15422bfc3670711 0x23323f5c24b0fd6 0x17222c7c5c90b1e)))) (q (q (q (w 0xaec17e45c99186 0x98c132868a9187 0x1bd413286f8919b 0x2376077843091b7) (w 0x234a46fc2690a9d 0x5ac24a48d384d2 0x52c240847491c3 0xe401d84e488eb)) (q (w 0x23961b2838c91c7 0x1392473c3970f19 0xc02474c035006e 0xe743b848eb84ca) (w 0x23be254855091db 0x178a478c4eb09bd 0x3322c4c6450b12 0xaec2ba46458fba))) (q (q (w 0x13ac2b848f38a5a 0x23de13286b091eb 0x10bc434c44910d1 0x23ee476876891f3) (w 0x92247ec333070d 0x23fe17e885390a6 0x22c480c8870491 0x3c4218490384d2)) (q (w 0x241e1998868920b 0x24262bb823b0ae1 0x15da485c3c30769 0x12cc281490d89ce) (w 0x24461ce87b2921f 0x1812489c3cd0aed 0x24562f586058cba 0x245e02680511149))))) (q (q (q (q (w 0x119248cc365086d 0x9a43a9491b877e 0x100419983e8923b 0xefc1e08464923f) (w 0x1d3a491c3271243 0xeb421b4925872e 0x18b632b862c924f 0x10ba494c443064d)) (q (w 0xa41f5492b8886 0xf1c193492d804a 0x24c60288388925f 0x21f63a0804d10f9) (w 0x1322499c34d07cd 0x132628185070322 0x24d61fd8401064d 0x11a249bc34107d5))) (q (q (w 0xf1c21849398256 0x104c193493b864e 0x24fe1ba8430927b 0x153a4a0c22d05bd) (w 0x5540fc494387ea 0x63c14841f983f6 0x2516427864283f7 0x155c2ad8193098d)) (q (w 0x25262df81dc928f 0x922337c66f0029 0x233c2f5494b8b0e 0x23422f5c319000e) (w 0x52467c2010406 0x11b4292415182a2 0x253e2538558929b 0x15c24a8c2bb0aed)))) (q (q (q (w 0x173412649538792 0x11ce240847292ab 0xf9a43cc87908c1 0xe5c3834957875a) (w 0x11341af843292b3 0x206e3ee881a92b7 0x10c44aec3cd0a45 0xd941c3495f8752)) (q (w 0x11824b1c6fd12c3 0x11142ba496587e6 0x130c203855692cf 0x155c0c9855a92d3) (w 0x24ce49983ea92d7 0x25b62b183ad0f65 0x25be08b885d07b1 0x45c4b8c7e908c1))) (q (q (w 0x249c21780d10872 0x24fc21b4973875a 0x1e415680f4927f 0x25de046811692eb) (w 0x148a4bcc2110a55 0x74c2b8497b88e2 0xdb24bec44512ce 0x25fe218842f0076)) (q (w 0x9244c0c8650235 0x8c428f85449307 0x214642882fc930b 0x261e253852d0a95) (w 0xc9a4c4c4b10a11 0xc024c5c415081e 0x103449e498d84e6 0x263e06b8116927b))))))) (q (q (q (q (q (q (w 0x25dc04683f310bd 0x264e19f83ea9323 0x26561c580210f7d 0x1372400c03b1001) (w 0x7fc293499789e2 0x92442b86109333 0x924296899890af 0xe5438049998a9e)) (q (w 0x267643282489337 0x267e1ec885d0235 0xc6208ac09b0229 0x6240c045f38be6) (w 0x268e21c84609343 0x21024d2c4650e01 0x187c30849a7826e 0xf241e684648c23))) (q (q (w 0x174e2f485d29353 0xf9a4d5c98d0df1 0x11924d6c3e5004e 0x8c1c349af8792) (w 0x26c35549b18712 0x26d6224842e9367 0x13544dbc53b0a45 0xfb423249b5936a)) (q (w 0x26b41a483e49373 0xe1c4d8834a9377 0x26fe3f48118937b 0x1bf24e0c40308c9) (w 0x13c419349c3872e 0x26d638189b5138b 0x271e383839d0e01 0x19324e4c09b022d)))) (q (q (q (w 0xc6429985f10c2e 0x2736254848e9397 0x273e30d860d07b1 0x12e424f818b0ab9) (w 0x12e40bb849e93a3 0x17b62f6831882ef 0x127424f8029068d 0x27561a184a493a7)) (q (w 0x1ff624e87fd0949 0x26d438183a91389 0x27162588556936b 0x275e1a1880b0949) (w 0x236c13481370ce1 0x14d42b849d98dea 0x24ae1af892a93b7 0xc624eec08d0ce1))) (q (q (w 0x24ac4e345f18be2 0xbf24efc703064e 0x71428349e191b6 0xad401c81b313c7) (w 0xd7c27086c9127e 0xe8c48a831893cb 0xc9c4f289de922b 0x10da4efc9b50e06)) (q (w 0x11244ed49e581e6 0x13824f3c9df136a 0x26c12449e393c6 0xe4c264870693d3) (w 0x43a4f6c6fd13d7 0xd944f649ef808e 0x279c4da8703085e 0xf244d289df079a))))) (q (q (q (q (w 0x1be24d2c9df079a 0xf1c2b849e193c2 0x27b64d289df136a 0x3fc09082b301e9) (w 0x119c218806f06d6 0x27c622083d3085e 0x27c4380870313d5 0xbc40ad821693d7)) (q (w 0xe403c80f50366 0x112c27084370562 0x15c24f8c7f706ca 0x27ac37e49f38892) (w 0x26d436489ed13e2 0x269429389e713be 0x269622985708d93 0x26c37a49df8a76))) (q (q (w 0x27ae422857093cf 0x26da4f6c33f07c9 0xc9a4f8c6c908e2 0x1c0c4f889f586be) (w 0x26d4364847109ba 0x27c625885028d93 0x11a24fbc27310a1 0x98c18049f9825e)) (q (w 0x27f6221846493f7 0x248e36487031245 0x11ca453c06f114d 0x52410e44738296) (w 0x5fe0a2817e843b 0x11da2a2c4870a89 0x52410d44778296 0x6ce0a381b28437)))) (q (q (q (w 0x6da0dac1470369 0x52410f41b7828e 0x8660a48218843f 0x6e210bc149042d) (w 0x121427d41b9828e 0x131624184c489f7 0x132a263c483098d 0x52441344cb8906)) (q (w 0x245e0248916904f 0x12aa4c2c4871309 0x11fc29944ab88f6 0xcc618883308a67) (w 0x68a1acc31306b1 0x11ec25641a3827e 0x12be23d84ae895b 0xe8a103c141040d))) (q (q (w 0xc541d043a3862a 0x5be09e816e8743 0x11ba197c311065d 0xcd445d41438286) (w 0x27fe22a846488df 0x66a45bc14b116d 0x1604003419b827e 0x1e2c180068b03)) (q (w 0x53a034c59100d1 0x16a40a745838b4e 0x169e2d5814e8b23 0x53a2d4c5ad029d) (w 0x16dc0e1414f8b5e 0xc662f783188387 0x159a2d5c6610acd 0x19942b345ad8cc6)))))) (q (q (q (q (q (w 0x166e333859a8acf 0x1652034c66700d1 0x187c2cb45958cae 0x16662f485988b2f) (w 0x16ca2d7c65d0be9 0x19742da45b38cba 0x164632f85908b6b 0x169a2dbc6510c45)) (q (w 0x19442f645a78ca2 0x17b632086248bd3 0xc622d4c6410b51 0x185c2c943198c82) (w 0x17be30b86088b27 0x17c22c0c6170b01 0x176c2e345f18c2e 0x1e2ed80068b8f))) (q (q (w 0x520a2c1450029 0x51c00a414b8296 0x5260a48014828f 0x520a9c1530029) (w 0x1aa400a45db8db2 0x182637280148beb 0x5230bc6ef0029 0x1bcc00a461f8dd6)) (q (w 0x5637480148c47 0x582006c00d02c1 0x4c0b040118022 0x11e418b81428027) (w 0x58624084768287 0x22da23bc3c31309 0x1f1c0d944798072 0x110c2198039056a)))) (q (q (q (w 0x248c4da835f09c2 0x19060be82168c4b 0x26a431284730a45 0x13fa328c703064e) (w 0x24843284657916a 0x522328c703064e 0xbf232ec011001a 0xdec283465f857e)) (q (w 0x198e04589828cc3 0x19c2332c4f50991 0x4bc09686f913ee 0xaec156810101ea) (w 0x14ac03c870b0aee 0xfb429a85230a5a 0xd841bb846908ca 0x11cc49f8523085e))) (q (q (w 0xd8421946678886 0x26c42b83d88d53 0xfb4210812d0d56 0x1bd4234846513b2) (w 0x110c19081ff0422 0xeb437f839f0ca2 0x218c1ec46d98e16 0x276404d86e58a9e)) (q (w 0x4b435582e90dea 0x11a423283ed0842 0x11cc36c85250a5a 0x1bfc1cf84430642) (w 0x18943288667075a 0xd6c4de46d98e16 0x1bae2b286f68dd3 0x1b6631287050db2))))) (q (q (q (q (w 0x98c37c82c912cd 0xf6430985d30492 0x7fc10886f5011e 0x1bdc29a85250ddf) (w 0xfb420b86710aca 0xeb437f86d913fa 0x11cc3828667073e 0x1aaa328c6510c4a)) (q (w 0xf044ae46678236 0x14941e1852a8db3 0x1f1e04d89828de7 0x215e1c1888f0231) (w 0x25fa45bc1190d55 0x1c0c19384410702 0x40407a49218c4a 0x8b410b846905e2))) (q (q (w 0x226c15980790aea 0xc9c22085270862 0x26bc49086fd0e06 0x248638183270882) (w 0x248e2ba81d309f5 0x246c490495d934a 0x246e38183270882 0x46c04c8093000d)) (q (w 0x261600386289243 0x4624d2c035036d 0x15424d4c5dd0b3a 0x129c4fbc3010faa) (w 0xc2428349fd8a06 0x4c00688a49403 0x261c2814a038022 0x25360ff894c930f)))) (q (q (q (w 0x279a502c2c90aed 0x1c1a4f3c83b05c6 0xddc37e83971402 0x10841d6842f06b6) (w 0x11942348321026e 0xddc2bb4a018886 0x12d40e681f6940f 0x13d428185070aee)) (q (w 0x26c407980529413 0x270c1ad88470712 0x282438385650dee 0x18943828421025a) (w 0x119423483210ca2 0x189648d8a010886 0x1c1e05880b71149 0x15dc29682bb10a1))) (q (q (w 0x10bc139837713d6 0x189420283ad0ce2 0x11941f68a010df2 0x1c2c48d84430e06) (w 0x270e18485088c4b 0x156407a84b90021 0xb4c164830d025e 0x2344b74a018202)) (q (w 0x283608881389417 0x280450681210d55 0x119408083b3082e 0x15d4217843308d2) (w 0x276c29a837709f2 0x194438184430c4a 0xecc48b46259236 0x210e38188428ca3)))))))) (q (q (q (q (q (q (q (w 0x1192372c08f0dc9 0x182c180491b9086 0xf0c2ba4a0187b2 0x283e04783d8941b) (w 0x18da372c2690dc9 0x2344cf4a118be2 0x153a50ac3f51427 0x194c50bc2fd11e6)) (q (w 0x184c43085e71433 0x167c28887ec9437 0x2292288c9771416 0x10bc21880730076) (w 0x229250ec3e7135a 0x287e21688011362 0x145612485150a9d 0x1bda510c6f513b2))) (q (q (w 0x144435580ef0ac6 0x1c12288c0d104e6 0x28841ec4a238ac2 0x161c30687d305c6) (w 0x1aac04689770b3e 0x17744c64a21825e 0x288428886f8944b 0x10c433880d108d2)) (q (w 0xfec1df840f0dfe 0x1c0c193891b07da 0x1894384870b1086 0x210e06b81188a23) (w 0x1c0c193840d1235 0x8cc50145118a22 0x156c2b8857509e6 0x246e381853f12d6)))) (q (q (q (w 0x14fc491c9230ae1 0x289e06884329443 0x14fc2b84a2986aa 0xe7c1aa842e9457) (w 0x28be11d8576945b 0xfaa518c23b0a89 0x28c42bb4a338046 0x1c0c5014a318ae2)) (q (w 0x28d643c86f89407 0x12d40e68a0305a6 0x15cc15d85030a0e 0x29c1f34a3789ea) (w 0x254e1e389529473 0x12cc24e4a3b9462 0x11c451fc339147b 0x290e1a785029483))) (q (q (w 0x148a522c47109b9 0x1492523c53b074e 0x1941d14a498a7a 0xdb2032c3d707b6) (w 0x185421f4a4b86ee 0xd7c26e443f8bd2 0xb4400845e989da 0xd1405583ea85a3)) (q (w 0x28761d68a1c8c2b 0x118231cc5850c71 0x293e17e8a4d907a 0x12cc49982570945) (w 0x71c0d94a518672 0x2956071892694a7 0x3cc52bc36b0865 0x12941a7849e94b3))))) (q (q (q (q (w 0x2976154857694b7 0x118252fc09b0235 0xf40db49cf939e 0x21e2531c1cb14c3) (w 0x202447a4a65857e 0xb244f0480989d6 0xd141f449e18576 0x29a652183e494cf)) (q (w 0x922535c3511059 0x29ac5344a6d8a26 0x28c4524a6989d6 0x1ec1da4a6f8156) (w 0xd7c4958a718866 0x11a2539c3210886 0xce41a94a75826a 0x10042354a778966))) (q (q (w 0x29ee200846494f3 0x288a53ec3550865 0xc843848a3109e2 0x2a0627a8a3094ff) (w 0xe543808a7f0a21 0x29fe1b684328a23 0x25fc1da800f00f6 0x2a0c27589589507)) (q (w 0xc7418d83811462 0x1c042888a7b0a22 0x12cc23a4511872a 0x1c042228510950b) (w 0x27741ec4511872a 0x27da4eec3ed082a 0x21a543c4a904e6 0x1ae06680cf00d6)))) (q (q (q (w 0xbf2544c2cd1405 0x147c37748f391e6 0xb244d546ef873e 0x179c1b6803d0572) (w 0x277406886130866 0x1bbc17686ab1416 0x159437b897f073e 0x29ac37f86710e0a)) (q (w 0x11941f68401082a 0x189418d870b0702 0x25641ca87010a22 0x14461ca8701088a) (w 0x112e227844b064d 0x5fa227c4eb13e1 0x13d42b846ef8052 0x127c377849c92b3))) (q (q (w 0x27442ae82510ddf 0xcac1c149ab893e 0x101c1fe832693bb 0x2a2e25b849c87fb) (w 0x274a546c0b714cd 0xc9a4e9c49d069a 0x140a547c4190822 0x29c42174a9189da)) (q (w 0x2a4e06f843094e3 0x15da54ac4b11355 0x9dc2ac4a9785b2 0xd7c4cb4a998a82) (w 0x13cc1668576932f 0x150416585749537 0x256c2788a5c953b 0x2a862228464953f)))))) (q (q (q (q (q (w 0x29cc5114aa39336 0x266c551893d0806 0x2a8e38485110e06 0x15da552c18f0a11) (w 0x2aa62798aa785ba 0x12e4555c27f0ab9 0x2abe1ba89c0955b 0x2ac616d82dd1405)) (q (w 0x276a559c3b30a55 0x74c2ba4ab590d2 0x2ae63e78620956f 0x10ba55dc08b022d) (w 0x276a55ec37b06ee 0x2ae42304abf889a 0x2b0e04483ea9583 0x2b161d68abd07f9))) (q (q (w 0x149a563c439144d 0x2afa564c539041a 0x15ca55fc3fd158a 0x8cc5444ac589ee) (w 0xc9c27a89da9513 0x2b361d488691597 0x2a82567c0090171 0x2a8c4cd86250826)) (q (w 0xd741c345118a22 0x34409188b69337 0x21841eb839f086e 0x118431086190b4a) (w 0x1bf41c383890652 0x1bfc1f68aa38a22 0x2b4e19f849c95a3 0x2b561c3834d1379)))) (q (q (q (w 0x2b5256bc3bf0fed 0x245c45b4ad986ca 0x18842d2838b116f 0x3441d783df08c2) (w 0x11341ad8847085e 0x144437e870307fa 0xd945684adb87da 0x29c2568c5110dfa)) (q (w 0x2b445114add86b6 0x2b463808adb0e12 0xfa256dc1cb0365 0x251a56fc3410fb2) (w 0xc9a570c31d0a7e 0xd9c1c34ae38786 0x258e288896295cb 0x1c2437f833f1446))) (q (q (w 0x29c2573c5110dfa 0xcd438188691236 0x283a48dc365070e 0x9440bf4a0f87e6) (w 0x144448d86fc84a3 0x246e5688ae707aa 0x288a510ca21064d 0x10da48dc7091236)) (q (w 0x22940d983af056a 0x72c56f8389006a 0x288c1b284dd09ca 0x1c2428886fd0dfe) (w 0x2ba62b4855695cf 0xe1c18e834f14e2 0x11d41b284dd137a 0x21a45158326937b))))) (q (q (q (q (w 0x2bae51187089457 0x11d457383d5137a 0x2b4448d85110dfa 0x46406a89209237) (w 0xf5c00e832e9243 0x49433349bd87b2 0x13c451846678112 0x1f142724ad1864e)) (q (w 0x2b5a573c3690f8b 0xcd41c34ad7878e 0x22e455186fe95db 0x2a8e28886fd06ca) (w 0x1bf4577c3650ff5 0x11d441a4af18a22 0x144437e836515e2 0x246c3808aa3138e))) (q (q (w 0xfa453786709237 0x287a537c3ed07f2 0x1fdc2198a1f80f6 0x246c5754aa386ca) (w 0x1f963f284609237 0x1aaa578c375125d 0x1c1c05a836712e6 0x1c1e04485110dfa)) (q (w 0x1bdc17088db1331 0x186c2e987d30aca 0x1bd44d986f50c42 0x1bf440e8211009a) (w 0x129c25149738a22 0x26ce46d83009333 0xe22579c0790861 0x2c41f34af586d2)))) (q (q (q (w 0x14dc2914af78762 0xecc07884368a6f 0x1ee44838a1c95f3 0xc1451a49078e06) (w 0x13d428385730576 0x28d61f6870307fa 0x28de18d8a370dd1 0x13ac5358953064d)) (q (w 0x259455c86f895f7 0x1564338825b060e 0xc1e25e88b30832 0x12c457ecaa50ab1) (w 0x13dc11684731406 0x254c2ba85270a46 0x2bec19383c7077e 0x28d41f68703146e))) (q (q (w 0x28d437f83070a6a 0xc1e28886fd0a6a 0x28d628889070df9 0x1b2647a83c10d91) (w 0x1b242398acd0a45 0x14d43818a37064e 0x155c25e89c5146a 0x144437e83070a6a)) (q (w 0x141c0e685728d93 0x19c41438a0309ee 0x1b2448386ff07e6 0x14d4183855b12d6) (w 0x271c48d87010e16 0x106a183c5110dfa 0x26ca364c31b0642 0x106a483c6f905d2))))))) (q (q (q (q (q (q (w 0x279c08d49b386a2 0xeb41f5483b9076 0x118431085a50cce 0xe2c1c3803714de) (w 0xc9a4f3c5110dfa 0x26d427a8473148e 0x1c0c4f3833f0992 0x26d62a385110dfa)) (q (w 0x1bf427a8987146d 0x261e2a388b90a22 0xaec347845d0ae9 0x241c37b82ff14ca) (w 0x1be44c383270a76 0x179c37f87031076 0x186c3e986210b4a 0x151c4da88b908c2))) (q (q (w 0x199c1d689328d1f 0x29bc23086210b4a 0xccc1c58387006e 0x199e28886fd0d1e) (w 0x229429e820f0a4d 0x13dc45680211406 0x241e25985030946 0x11cc29589730dd5)) (q (w 0xe2c1c38037120e 0x25ce38285110dfa 0x1bd44c3c2e90dd5 0xf6448b86ab0136) (w 0x1c144b9839f0766 0x1864430838b12c6 0x151c45c868f08c2 0x144437e86670dfe)))) (q (q (q (w 0xc044c388da922f 0x245c1a7882d0e0a 0x179c2d2883b0df2 0x1bfc45c84610c42) (w 0xc1c34785470cce 0xc1e48d8701138e 0x15d429482ad0861 0x2a8a294c53b0752)) (q (w 0x144437e83070872 0x1a3e0be89d48ccf 0x128a37cc3b31525 0x128a41dc17d0686) (w 0xc9c1a184b31016 0xd9c1ad83a9114a 0x245e38184330862 0xcfc1f4807713d9))) (q (q (w 0x258e0c484a29237 0x25ce03d80731325 0x26d624e83510ff9 0x15724f3c3211501) (w 0x28de25c8a35851e 0x288a537c3351515 0x127a511c7090cce 0x3a43554a81915a)) (q (w 0x22de06888b70232 0x15323fec51b0ff9 0x1f644524227844e 0x1f6619f899312e6) (w 0x1bd408b87e111a5 0x2cc04487070d56 0x1e419988a507d6 0x148c29584250a5a))))) (q (q (q (q (w 0x19c43ec8473148e 0x1c2c1ad80d10fba 0x10bc44d84310fee 0x28741d683ed157e) (w 0xc1c21c87010e06 0x1c1e28886fd1446 0xd6c4238a1f085d 0xd0c0be88928fb3)) (q (w 0x8b445282171406 0x10c429382a900f2 0x287c48b47e19136 0x15d427b87e10766) (w 0x146c48347e18ae2 0xe1c1c5849d06ce 0x1f6419383350966 0x271c3f0853b0e06))) (q (q (w 0x144437e83070872 0xa9437547039446 0x10e42ba87050a4a 0x288c3338473060e) (w 0x26c3f147038e06 0x199c4c387048fb3 0x224e3ec854e8fc3 0xb8417688db0d56)) (q (w 0x1f8437a85650dee 0x1c1c37f86670e0a 0x1c0c29a870b0a5a 0xcdc1c546679446) (w 0x2a240e982de8def 0x15d45588287051a 0x276c4b5855b0ce2 0xfb445c83f30a6a)))) (q (q (q (w 0x288c38386670dfe 0xc1e18384390e02 0x199e19983b107c9 0xf92380c44315b9) (w 0x2b42381c3ad0666 0x2a8c5754707908a 0x144437e8307088a 0x278429689668fc3)) (q (w 0x16743e985dd0a9e 0x194435548a58b3e 0x229445b811b0862 0xba437a89d9011e) (w 0x1bfc385846907da 0x105433884130802 0x1f84312834d0716 0x1bf4183844508ca))) (q (q (w 0x2a8c38286eb0a22 0x144437e8307088a 0x14462a0855a860f 0x15ca312c53d0ae9) (w 0x154c28146518a7a 0x1492375c4f50ae2 0x10241da470588e2 0x11a042c327010a)) (q (w 0x1dc0a2437986f2 0xe54389470b804a 0xfa2452c7170fc3 0xe7438b48b78682) (w 0x160c2da81a29173 0x241e1ce872091b7 0x1c4a48bc1af09c1 0xe5c38949878726)))))) (q (q (q (q (q (w 0x27661ca8716938f 0x1c824f0c8b90e41 0xe1421b4a1d8726 0x1c921c2c3af07d6) (w 0xafc17f4a1f84e6 0x2a2623884e49447 0x2a2e1fc8273149d 0x462549c7f303b9)) (q (w 0xaec17f4aa38f96 0x116422a83269563 0x1b32568c46508ab 0x3438d80130022) (w 0x2bae4c5813895bb 0x2bfe1e483bf0a45 0x2bfa580c9610e25 0x4ec0634b0388e2))) (q (q (w 0x2c1e24b8502960b 0x24a2584c1eb0711 0x1ec2174929878e 0xb6c2ba4b0b8866) (w 0x2c3e0468898961b 0x108a588c5fb0705 0x2b7220fc41f063a 0x12a44fb44238e36)) (q (w 0x7340e8857695bb 0x2c561a883269627 0x2c5e366881d1565 0x2c6610685390a49) (w 0x2c6e03988010d99 0x2c764238335064d 0x1ae20f8c1f10a0d 0x10c258fc6c3073a)))) (q (q (q (w 0x15bc15c4b2190d2 0x2c96118821a9647 0x2c9e1f2870b07d1 0x129425381630fd5) (w 0x7b42834b29893a 0x170e2e186329657 0x2cbe0b58b2d892a 0xc02598c26311fd)) (q (w 0x1d40a4485590aa 0x148c11882169667 0x98c42a4b358a56 0xd261a6834890ab) (w 0xebc59bc3eb07ce 0x2cee1d6852a9673 0xeb429182310a55 0x2cfe0de88d0967b))) (q (q (w 0xeb459e82170a55 0x24ee49f893a967b 0x1274252818d02fd 0x2d0e02686689683) (w 0x2b6e2728adb09b9 0x24ea5a2c3510945 0x19ba5a3c3e71266 0x12925a4c67d015e)) (q (w 0x11440864b4b867e 0x2d3e19c8326969b 0x13925a8c33f1681 0x59c4684b5386ca) (w 0x22c43d1416782da 0x2d562da858282db 0x12042418ad30f29 0x1fce3f981da96af))))) (q (q (q (q (w 0x2d661a8834f07d1 0x2d6e2ee884f048d 0x25ac119830d0521 0x8c1a44b5d8ab6) (w 0x12921a4c3eb07ce 0x5825afc0210046 0x8c5af83eb075a 0xf9c19c893a96c3)) (q (w 0x1144219493b87d6 0xf042194b6381ba 0x23425b2c9e5076a 0xed2468c199033a) (w 0x5ac3c44b678782 0xc9c1d48b2096d3 0x11245068b2096d7 0xcd45a24a0d863a))) (q (q (w 0x2dbe1a7834a96db 0x11aa1a5c34d0695 0x12f42814b719316 0x137c279865c96e7) (w 0x209c11584830562 0x2dd62ad896b0aae 0xa9427284270ae9 0x14d429185250562)) (q (w 0x57c58a85588563 0x2dd41588217104e 0x14d4292852300fa 0x138c15582168563) (w 0x15c42b98375045a 0xb342b942ab89e2 0x8ac241865d09e6 0x156c4b58557104e)))) (q (q (q (w 0x2c5457f82b0962b 0x1494291807d0556 0xddc27242ab8a6a 0xe5c39542b189be) (w 0x2dd61c98740962b 0xe543c64b778e8a 0x1d125bdc77116f3 0xe4c3a74b7d8726)) (q (w 0x2da65b4871696ff 0xf625c0c08b1145 0xe4c38b4b838136 0x1c4c5c3c721170b) (w 0x2e2e1c987a69713 0x35c34c4b8d8f12 0x1a8a34cc72b0d6a 0x2e3e39c86c301ae))) (q (q (w 0x1ae25c8c4ef09bd 0x1b0c35a8b938726 0x2dde5bb874e972b 0x2e5e3a7839d0e89) (w 0x2e6636183930d69 0x1e7c008800d0c2d 0x4400686d09737 0xe5c39c4b9d8e66)) (q (w 0x2e8650e8712973f 0x2e725d1c3950e55 0xe4c3954b9d8026 0x2e9e1cb86b4974b) (w 0x1af400680110be9 0x15125d4c6bd0026 0x1b0a5d5c573079a 0x4c36a4bad974e))))))))) (q (q (q (q (q (q (q (q (w 0x2ebe3a4800d0022 0x1d025d8c3950e89 0x1f942a74bb3872a 0x2ed652d83468fcb) (w 0x1d0a5dbc4710949 0x127a5dcc74b0656 0x2eac54d4bbb88e2 0x12425d5c2cd09e6)) (q (w 0x244c2a24bbd8c56 0x2ade55b85709227 0x1e6a5dfcba30e5d 0xe543b94bc1873a) (w 0x2f161cb87b49787 0x1cba5e3c4f309bd 0xdf40234bc9872a 0x23b61ca88ec86fb))) (q (q (w 0x141258acb150e71 0xec459b4bcb89d6 0x10dc49f836c979b 0x2f461ca878a979f) (w 0x2f4e142828b0019 0x239e47d88ed11cd 0x1dd22aac5550a15 0xe743da48fb872a)) (q (w 0x2f5e29a857297ab 0x31a5ecc037124d 0x2941e5c0cd0796 0x2f761bd84fa97b7) (w 0x15d25efc3950ecd 0x2e25eec57317ba 0xbea5f0c3e7135a 0x7b45d44be396b6)))) (q (q (q (w 0x38c2194be583de 0x12a427f4be786d6 0x2a062608a8097d3 0x28be2758a2f11e9) (w 0x15ca5f5c03b01e9 0x21a25f6c5410596 0x2a7435e8509097a 0xa1456086b097df)) (q (w 0x155c2ac83ed04b6 0x155a5f8c4390a82 0x2fc435c88450826 0x2a745f68bef0a02) (w 0x2a925f7c6bd0a82 0xe5435a4bf1897e 0x2bf625f8afc97e7 0x1b1427585610d81))) (q (q (w 0x12fc57e85350a06 0x1bae375893c95fb 0x2ea25facaa50ab9 0x1b1257ecbef15fa) (w 0x1abc29a8bef8ac6 0x155a5fbc96b15fa 0x21a42ba4bf98a82 0x1af45fec23317f7)) (q (w 0x15ca5ffc4bd0a82 0x2ffc2ad4c0189d6 0x2fdc5d4854117f2 0x2fe62b286c097ef) (w 0x12f4434855311ea 0x2fdc57e86af0d7a 0x1abc4168bf88aa7 0x154e2a98afd17ef))))) (q (q (q (q (w 0x10c257ecab912c9 0x11342b84bf981ca 0x300e1a884ca97ff 0x1f6a2dcc19f0b71) (w 0x2912602c351069a 0x1fda603c35d09e2 0x301c19386d90752 0x301e23886bd066a)) (q (w 0x296c604c93b068d 0x1af45d481b302e6 0x302e01e8c0708e2 0x694377834f1811) (w 0x1e403a8c0b02aa 0x2c03e820f0426 0x83e60384710d7a 0xc9c604c3a9136d))) (q (q (w 0x17d419e835f1817 0xf423886bd041e 0xd7c4af8326841f 0xadc19e84710d7a) (w 0x83e01e820f103a 0x27d419e83b30be9 0xf4107852b0de6 0x17d2107c4710d7a)) (q (w 0x77a15bc3b306d6 0x1aac1aa83830c8e 0x8c42798ba902e6 0x58c15b85230a56) (w 0x1ad4194833d14b6 0x11c410784df180e 0x1af410782b11816 0xe5c361420f88e2)))) (q (q (q (w 0x302419385e90563 0x11c460386b50d7a 0xe5c28486c28c8f 0x30361048a4893eb) (w 0x27d40c48ba90dde 0x29140e586b5035e 0x301c1a7820f09ca 0x27d6238864714b6)) (q (w 0x14ac03c85690869 0x1b9221ac3b30a46 0x10d42fa46e587ea 0x2914323833d13ea) (w 0x220a107c471041e 0x5dc5d484f31052 0x14d415585250412 0xdac272417788e2))) (q (q (w 0x13b42598326886b 0x2d046068ba88c8f 0x63400481af0356 0x83c3ed8471094a) (w 0x17d40bd81b293eb 0x148c292807d041a 0x72c5d48a458a7a 0x1f6c23884a5031a)) (q (w 0x2912603c9f5041e 0x83c23884a502b6 0x19042fa4a4593ea 0x2c1098b408c83) (w 0x2acc320c4a50c82 0x2ea40d489f5034a 0x11c4252818d148a 0x1ae2607c20f0fb6)))))) (q (q (q (q (q (w 0xe7433686b1134e 0x1f4c2a6826904ca 0x5f435681db0b7a 0x141c3618c0f0bea) (w 0x149429685350d8e 0x6940d486ab0c82 0x301c5228ba9038a 0x129c35e819713ea)) (q (w 0x11c4252818d02c6 0x173a320c20f0fb6 0x19b413482470cae 0x7645a080250196) (w 0x195e35684a502c6 0x195c355817b056d 0x7fc104822b045e 0x2ea429e85230a4a))) (q (q (w 0x13cc36386c3136a 0x129c35e817709d6 0x83c3ed84a5031a 0x190426f84e709ca) (w 0x95c1f4417788e2 0x1cf41fa8674841f 0x1c941fa867284af 0xfc41fa867e856f)) (q (w 0x1a2c1f987908c83 0xfe433e46418c82 0x1f410e46578eee 0x1e1210ec2310a3e) (w 0x1e4232bc6410cae 0xfcc3b346ab91f6 0xd3c4dd47db8cf6 0xfc43a948fb87ca)))) (q (q (q (w 0x5de0bb86c4934f 0x524fac4bf0a11 0x1e645e980110026 0x155a522c28b050a) (w 0x121c1928483083a 0x13c42bb4bd3863e 0x10e44b8811a980f 0x303e223846892e3)) (q (w 0x33a608c93508d5 0xcd44b04c138106 0x305e2b18722982b 0x2d322a1c543064d) (w 0x10044944b4d81ba 0xc6c190841c9253 0xde601883789833 0x19724f9c53b13e5))) (q (q (w 0x120423c465d8026 0x2eae0ad8baa88f3 0x2b82323c4850c8d 0xc945064ae1864a) (w 0x2f6e0ab8bda941b 0x14a2374c31b0dd1 0x4f40b345298892 0x2d8600f8b6082cf)) (q (w 0x15e02b800900b1 0x2a7a02cc00b17b5 0x72c27d4a9f889a 0x2e763998b9c97b7) (w 0x3d2519c01f1465 0x128a60dc0090016 0x10e42184c1d804e 0x30861b28388983f))))) (q (q (q (q (w 0x141a611c32b0925 0x12142824c258396 0x296c2654c278906 0xe5c3b64c29893e) (w 0x30b61cb87749857 0x1aa65b588690d51 0x137c26e803d0365 0x30c61858572985f)) (q (w 0x1bda256c6390959 0x8ec2ac4639809a 0x30ce16f85748477 0x10da5dacbb50949) (w 0x26c261ac1610a42 0x13dc2834c3786ca 0x30ee03980b89873 0x281261ecbf30d71))) (q (q (w 0x13ac2834c3f89d6 0x13dc4898ac49883 0x311622285769887 0x75a623c4591269) (w 0xe5c3b94045808a 0x52a624c7b303af 0x120400680110026 0x313600981449897)) (q (w 0x11922ecc5a90bb1 0xadc38a4c4f927a 0x7960f28388856f 0x148a628c4a90a99) (w 0xeb44d64c53875a 0x354069800698ab 0x3166072843298af 0x1ae24f2c36b13c9)))) (q (q (q (w 0x244c2b94c5b872a 0xfac1a6892e9227 0xf1c2ad492f87ce 0x1cc2fa4c5d8a7e) (w 0x307e1cf8c1e98bf 0x1422431c8630fcd 0xcac35a4c6183ea 0xfd404787ea98c7)) (q (w 0xa2c2ac47eb84d2 0x31941428c4a98cb 0x9fc6254c658ab2 0x4ac2354c6784ee) (w 0xf540598b4898d3 0x4400680149693 0x51a635c7990026 0x1b6a636c013001a))) (q (q (w 0x1dac0098011001a 0x1db40b5871298df 0x31ce0fa89f498e3 0x224629f8891064d) (w 0xc9a63ac5650da1 0x15cc2ba84f518ba 0x5b428484bd1122 0x14042ac48918a8e)) (q (w 0x1f042484c5d8ae6 0x11843c747c183be 0x31744484c778ac2 0x31e625886ee98bb) (w 0x51c478856118d5 0x4c008800d1736 0x121c29a85411896 0x22440f98c7318ba))))))) (q (q (q (q (q (q (w 0x280e1728a029123 0x2e6c16485631739 0x4c625865d1102 0xb4c16b854702da) (w 0x12142814c5d9122 0x15ac2854c738906 0x7d444884bf0ab2 0x14d42ac489198ba)) (q (w 0x12be50884ae98bb 0x31ac2b282e11739 0xa2c14284eb09ee 0x16fc46a4a119122) (w 0x5ac10282470b9e 0x23544788a4491ab 0x2e6c1708b9d18f7 0x5240a386091102))) (q (q (w 0x312c13d842304b6 0x31f644882850516 0x6cc4408c7b1735 0x108c12d8295104e) (w 0xa141458c4b04f6 0x15ca63dc1d91122 0x31ec3998c7f8592 0x31f400684870f2a)) (q (w 0x2844448828b050a 0x29146188bca98f7 0x209c4408b9b11aa 0x120c3ca8c7f173a) (w 0x96c63d8011090e 0x312c13d84231422 0x1e5644882850516 0x4c241830b0a09)))) (q (q (q (w 0xa141458a110f2a 0x4c24385731122 0xa2c1428a110f2a 0x9ec0ec8c791122) (w 0x2244142828b1896 0x224414582851406 0x1160dc804484f7 0x6e62b185610e6d)) (q (w 0xc2e04d808b0cf9 0x7cc44885550ae5 0x9ee508827b05ae 0x19d4357808d0e59) (w 0x19cc04687148aab 0x4c5cd47958616 0x23560b588aa9123 0x280e392816b0f55))) (q (q (w 0x1ee2508c3ad168d 0x23ea522c34f06a2 0x125c03a814906ce 0x1b6462a87b90a4e) (w 0x29141938af1079a 0x10c449f8a11124e 0x116c2324497875a 0x30c604d824a9737)) (q (w 0xbea63dc0d71575 0x143c2484c7d8fe6 0x14b44a6450f8a9a 0x18b42a6881f0922) (w 0x29224a6c7d30b0e 0x6a45e34c7f841a 0x320613182fc978f 0x80e03182030499))))) (q (q (q (q (w 0x193a4a4c9490b41 0x11442ba45c78b8e 0x155a641c69b0c9f 0x31ba642c4870906) (w 0x27ea643c287051e 0xf9a429c26310a6 0xf242104c8980ea 0x32361ce87769917)) (q (w 0x2752647c16314b5 0x32343c0417b82f6 0x99c12f858493ab 0x324e585814a9923) (w 0x32560b780010345 0x2c2a64bc3b31209 0xd9c3854c9986ca 0x327606d857c9937))) (q (q (w 0x156a64fc4b10ab1 0x4cc2344ca1882e 0x13b41ae84e09947 0x329e1af84e0994b) (w 0x210c34d4ca989da 0x32b62238a749957 0x1c02657c0d70d36 0xa142ad47018642)) (q (w 0x1e545984cb18a72 0x15f2598c7150cfa 0xb742d14cb3812e 0xbfc3a14cb585b6) (w 0x32d40f788c8996f 0x168c29e864e9973 0x2324327c1ed03de 0x14b40d04cb99972)))) (q (q (q (w 0x14143c288670343 0x1dfa65dc9db0ae2 0x15dc2758cbd8aca 0xe744208776997f) (w 0x7bc660c7810ef6 0x32e43bb4cc3996a 0x330c3278cc09973 0x12a4382877c8c9f)) (q (w 0x33064c584648e0b 0x14f43bd857109ea 0x166c06b80fc9987 0xafc17f80fd8bbe) (w 0x177e15f8aa28b37 0xbe2662c56f0a0d 0xa7c08b42f98f7a 0xa5c4a54cc78b3a))) (q (q (w 0xa6c4a5c1170b3e 0x193c0998cb89993 0x32e660383268c9f 0x32f2665c45b1945) (w 0x289c08c4ccd89aa 0xbf42ee859d199a 0x289e29285710576 0x5cc24f84711979)) (q (w 0x1e0425384a90efa 0x17843e98cbb0a9a 0x14d42b5878505fa 0x1adc3a18a270a5a) (w 0x11ca513ccb50576 0x276c25c8a8f09e2 0x14d44408c5d0ab6 0x1dec513825b10ce)))))) (q (q (q (q (q (w 0x1e02513c451196a 0x275265ecc8d197e 0x33362b2877f09d6 0x3334667c1331081) (w 0x289c228877b0aee 0x168a327c72d0c9e 0x153a312ccb50c4a 0x331c2ee4a279372)) (q (w 0x1e546648b311902 0x1adc38a867d04c6 0x193e3a1864f0e5a 0x15943bf8a2f1191) (w 0x1cb43bb8cbd05be 0x55c66181fc9193 0x21420fecb1305be 0x1e144338b319372))) (q (q (w 0x15d465ac52d0a6a 0xafc58988c903fa 0x1d0c396864f0d36 0x15c40e988c883fb) (w 0x32ea464c72d197a 0x219c3c082fd0faa 0x232429a8c8d0ad6 0x1a6c3a182bf197a)) (q (w 0x32ac35b47d58e5a 0x3d2464c59d0e5a 0x23242ee4cab9002 0x1a6c15f886705fa) (w 0x328432787430e5a 0x15c40e982df0466 0x193c0fe87d50aea 0xafc0fe87d5196a)))) (q (q (q (w 0x1cb4327869b0e86 0x1adc2cd874283fb 0x193c34d81fd0872 0xafc17c41fd8e5a) (w 0x1a6c33e826301ae 0x7f43ca87430d6e 0x1adc38a872d0c9e 0x166e2b1878283fb)) (q (w 0x7f60fe864f8e5a 0x15d23eac41708c9 0x85a116c22d0462 0x2aa431281570df2) (w 0x193c39685650efe 0x26a417e462583fa 0x232606b874310ce 0x276c2ba81d31281))) (q (q (w 0x1a6c2cd88c90a6a 0x1cb40fe86b70c4a 0x43c1be857a8c4b 0x1e4037815b0462) (w 0x86610f8219001e 0x1bc08781d506f9 0x87459a800f00f2 0x8642ba85770a3a)) (q (w 0x189415d82bf0d36 0x1be3a1872d03fa 0x114434d80fd196d 0x1a6a07ec4390d6e) (w 0x1d0c07e82bf08a2 0x15d2037c72d00de 0xbcc03740fd8a6a 0x22cc574850680df))))) (q (q (q (q (w 0xb5c2d141fd897a 0x1e0c2798bd68433 0x8762b285630efe 0x2b6a037c2e500dd) (w 0xc9a10fc3650f8a 0xdf628388b306f6 0x18961338165048d 0x9160f082450239)) (q (w 0x32ca06cc0d91939 0x50c24847c58122 0x5a40b288ce9193 0x11aa0b4c199033a) (w 0x11662348459127a 0x207a467c16b0fe5 0x1774467884f053a 0x1d0c3c2886705fa))) (q (q (w 0x3172467c71502d6 0x124417e84a704b6 0x16f43ef862d0bba 0x1c540b5829d03b6) (w 0x15943bf82ab08da 0x1d0c46785630f06 0x2506396806f0dfe 0x106454784f11569)) (q (w 0x96c13188750cfa 0x1dfc3c1894117c6 0x5ac46785650ac6 0x1bfc38a872d0ef6) (w 0x31f2467c74300de 0x219c03786ff053a 0x1c5440f872d0e86 0x1e1417e85dd109e)))) (q (q (q (w 0x302a4a0c74310ce 0x25045f1c16314b6 0x1dfc3c18471132e 0x1cb43bd85650ac6) (w 0xc9a4a0c8cf0efa 0x11c41554c0b89ea 0x158c3bf878318fb 0x233c3be89410aca)) (q (w 0x251440f48cf8e5a 0x207a4a0c16b17d2 0x11c452d81630b9a 0x1e0419389410efa) (w 0x14ec27384eb09e2 0x1e0c22885750aee 0x158c14b82990efe 0x1c543bd87850aca))) (q (q (w 0x1a6c15d806f0dfe 0x1d0c39688cf057e 0x320c29a87828b9b 0xaec15f85cd0ac6) (w 0x17363968743119e 0x1ada10cc2d30431 0x13fc3c048cf85ce 0x1e040fa8bca9283)) (q (w 0x26124a2c4a70952 0x12442498143003a 0x168c2758650930b 0x12a44a287810432) (w 0x192e3258532928b 0x15440a183f70bda 0x2f2a2f6c4910a9a 0x12a44a2878103e6)))))))) (q (q (q (q (q (q (q (w 0x18b42f64945894e 0x16f44024c838fa6 0x8040b587851906 0xcb410f87668403) (w 0xcb639685650efe 0x1704437811d119d 0x90414f816b03c2 0x1e0c4a2829d0402)) (q (w 0x17342b285630efe 0x1cb403786ff0eee 0x149208ec7150f0a 0x1d5c4c2805d042e) (w 0x124423687830dba 0x1bc37f871502d6 0xcb4034858080bb 0x7840ce82a100ba))) (q (q (w 0x8a431385ef0742 0x50c29683f70442 0x15342a885ed08da 0x18bc32984910926) (w 0x173c2e5884f0b7e 0x1ddc36e8757048e 0x1bc37f871502d6 0x1dfc2b18783128a)) (q (w 0x17343c2872d0aca 0x164c04f405d823a 0x50c4c2862701b6 0x12442498203003a) (w 0x161c31682a3049a 0x20142dd85bd0baa 0x9a40b586dd0eae 0x18a40a187c0803b)))) (q (q (q (w 0x17400e81991922 0x1de40b58945023a 0x1bc37f87150dba 0x15943bf87850b9a) (w 0x7639685630f06 0x21a02ec1e10dfd 0xa2406680cb0262 0x129c33e80890dde)) (q (w 0x161c2a688d30496 0x1c5402e85bd0fa6 0xc9c60281ff1492 0x1df43bd8471132e) (w 0x203c037805c80d3 0x14b41d980690482 0xa74292852b0de6 0x1bc38a81ff053e))) (q (q (w 0xb9c35b84710eee 0x1e0c2b2877f0efa 0x1762e6872d0ac6 0x11442bb84e70385) (w 0x36434d858305b2 0x1de43ab82a301ae 0x25c04888d10dba 0x1894123824d04be)) (q (w 0x16f43ef85d50b0e 0x1d5c02e81df0b76 0x1bfc38a86dd0ef2 0x173417386b70f0a) (w 0x2f8c037872d003a 0x743be8471132e 0x15942b1877f0f06 0x319200ec72d0ef6))))) (q (q (q (q (w 0x12dc5fd405d8972 0x86410e85a280d3 0x1d9a048c2850516 0x13c41c9832715ae) (w 0x21d462e8351156a 0x158c3bf87830122 0x7413d87810aca 0x17343bb872d0ef6)) (q (w 0x27e0cc81da803b 0x143426689451191 0xc9c29d857481b3 0x32fc4a0411d90d2) (w 0x1a6c3ef84510c86 0xaec0e082c1013e 0x194c11385ec813f 0x91c2e7884f0c5e))) (q (q (w 0x18a43e180d88333 0x251404f81991922 0x1c5436e877902d6 0x47204fc7830efe) (w 0x1adc411816314b6 0x1df423882e7132e 0x1bc37f877b013e 0xa5c15d85cd0eee)) (q (w 0x15943bf801d0532 0x27e39685630f06 0x21d462e835110d1 0x27c3c2809101fa) (w 0x7415d85630f06 0x76396877b0b9a 0x168a04fc7950d6d 0x7cc0fa82190ca2)))) (q (q (q (w 0xdf206cc4eb1882 0x240c33e411d878e 0x148c1d982168333 0x1a6c4a48c7a833b) (w 0x70e09b81350cfa 0x153c2a8852d0e09 0x169412242018f06 0xfb4100865b0b1a)) (q (w 0x7fc14e81c308ce 0x111403786ff0e2a 0x158c3c180d90f02 0x32bc3c285650efe) (w 0x1be396801d0b9a 0x1bc23481370331 0x32bc3c284450e2a 0x1be396801d0b9a))) (q (q (w 0x9a403789f90d6d 0x19f422287150f0a 0x1be00e85cd105e 0x276c43a84f11279) (w 0x11142e6806f0122 0x15942b1877f0f06 0x76396877b003a 0xbc435b406f85de)) (q (w 0x9dc13f85a28123 0x7140e884e081b3 0x7417786fe8333 0x8dc11985728387) (w 0x80e1b28bde8403 0x56c10cc1f70a0d 0x70c27581d902ae 0x8760c8882c8387)))))) (q (q (q (q (q (w 0x80c0cc42278b46 0x70c6208777044e 0x80e2388c0c8387 0x2752113c4b51059) (w 0x159439641c38386 0x70e0e182418efe 0x2aca122c4c1064d 0xa840ee42a38426)) (q (w 0x1f7c2ce872d0232 0x1be03786ff0bba 0x242160c5b90efd 0x19f2037c01d00de) (w 0xafc139869b1946 0x111403782ff0602 0x70c3a1872d0f0a 0x36449e887480df))) (q (q (w 0x14d44ed897d09e2 0x313a048c4450ef6 0x11143bd809114e6 0xbbc37f82c1003a) (w 0x7403781c30e5a 0x116c6038c4e8123 0xbfc15d82bf0d36 0x70c3a1872d0ef6)) (q (w 0x1bc04885dd0482 0x2465bf874080df 0x297a06cc2650d21 0x20340f041c38b4a) (w 0x2722196c11b0583 0xf721bec0d10fa2 0x17ca1d0c311062a 0x98418044938736)))) (q (q (q (w 0x16e61f680ca8b27 0x16ee04d899d1391 0x23822e5c5d9058d 0x130c2ae45cd8656) (w 0x18822eac3270b9f 0xfc43da41c38386 0x128a2ecc461073a 0x23c47f45ed8972)) (q (w 0xd4420e45ef84c6 0x18962ad8559078e 0x19ca313c3930f59 0x19da314c8cd143e) (w 0x19b2379c8cd123a 0x1c161ea8795011e 0x31b23e0c1a91721 0xa1c2ad47c38022))) (q (q (w 0x217452f480d8a82 0x1dbc2b08772901f 0x22463cf88909047 0x6da464c4bf0a05) (w 0xe4c3da48cf89b2 0xf426c8a4a91a3 0x1e662b0879891a7 0x21a481c9250e81)) (q (w 0x172a036c06d07a2 0xf4611281bd030a 0x247621e843b0be5 0x152a4a0c3f70dbd) (w 0x14124a2c47f08f6 0xafc3e5497d8312 0x26761628582930b 0x14224eac5630ee5))))) (q (q (q (q (w 0xe4c3d949f9896a 0x13cc16e8bd6943f 0x292e4a481189493 0x1dca559c5610d89) (w 0xe4c39c4b7f943e 0x11cc0be814a9723 0xa1c29c855a97bf 0x308e0b58c2297c7)) (q (w 0x319613283f10aa1 0x1dd206cc0d90d4d 0x1caa636c71304ca 0x12e42ac4c7b9722) (w 0xb6c5ce4c83851e 0x4c30f4c9185ba 0x30e264ec011001a 0x32ce16f8caf839a))) (q (q (w 0x15622eacae10ba9 0x158c39345398a72 0x32d60e287c28ab3 0x32de5ce856518d5) (w 0x6e439d85650f5d 0x1e0c2b0877e9977 0x32fe16b8c42997b 0x330e39585650edd)) (q (w 0x314439e4cc7872a 0x2e42628c7350e72 0x189e66186270aca 0x332616b82d31895) (w 0x333616b82d3196d 0x334639e85650f61 0x334e36085650d5d 0x33560ad82d317b9)))) (q (q (q (w 0x1c7a66bc4b108e5 0x54266cc70d0aca 0x18942ba4cdb86d6 0x32763cd8c9c99bb) (w 0x1dd266fc32b0f4d 0x1b02670c67b07f2 0xfe439e4ab39566 0x2344c74ce38cea)) (q (w 0xe00183a299cb 0x2202673c36515b5 0xb4c6648ce98cba 0xb4e29a80fd156e) (w 0x21d457f84c30839 0x158c63d4ceb98ba 0x1eb42b2873899db 0x33c61958b0e99df))) (q (q (w 0x30ba65fc15b197d 0x15943d24cf389d6 0x26d41f44cf58e6a 0xcfc5ab852119ef) (w 0x109267cc4891326 0xb541684cfb8642 0xcfc5ab8cf685a3 0x27b464d87fa85ab)) (q (w 0x122419f8b57136a 0x122416a49b59852 0x2d5e1bb843285ab 0x313264dc33f07d1) (w 0x1ce2626c011001a 0xd34212496d92da 0xc3a67bc3e707d6 0x60267ec13105a2))))))) (q (q (q (q (q (q (w 0xe4c3b640298052 0x2dfe6768b7e99ff 0x1e02676c14709c9 0x23b2680c68707e6) (w 0x8f403648ed8716 0x2d260538b4880db 0x1c12241c483092d 0xb3c6484497847e)) (q (w 0x32461648ccc8e0b 0x257265fc27b197d 0x11ec256445388a6 0x25760ad8c42895b) (w 0x114a0b4c14102d1 0x309c08e44538a76 0xf041908a7e823b 0x1f0a53fcbcf076a))) (q (q (w 0xf0c2b841cb8396 0x15d44f38542984f 0x1dc22a1c15f10d2 0x7140db4c43872a) (w 0x318e63186be999b 0x2392681c52d1589 0x158c33a4d058652 0x19d2684c6891a0f)) (q (w 0x1cb2685c6850aca 0x28ec233425784ae 0xe843ab4d0d888a 0x1dfc1fa86848743) (w 0x1cb41f8872e9a1f 0x7960f284e08e5b 0xeb449589351375 0xb540c689b49a23)))) (q (q (q (w 0x10ba0c6cad31696 0xe4c36d42d5875a 0x26d661587a68db7 0x2242569cbef0d5d) (w 0x1cd25cecb9d0ac6 0x158c3c74bef8ac6 0x158c39c4c2b8e5e 0x1e3268ac7b31a27)) (q (w 0x345e3da878107e2 0x1edc68cc5630e79 0xfc42cd872c9a37 0x1cf22cdcc2b1a36) (w 0x1594687472d8e5a 0x1e2a687c25719a2 0x347e3978d1d8aca 0x21ea690c36b124d))) (q (q (w 0xe4c4114d238162 0x1e663cc879e9a4b 0x273a3f9c7f305fd 0x10cc4e7c39f0872) (w 0x27543954d27886e 0xfc41f3806e93ab 0x29943514d2987da 0x10cc68b843908a2)) (q (w 0x1eb43d9836b124e 0x1d3c22f85650ac6 0xe74174873905c6 0x1b0c2ef86a29a57) (w 0x34ac06880ed01c6 0xe7439c82e30e9e 0x28440374d2b85d2 0x1a1c42b80a10656))))) (q (q (q (q (w 0xafc3618b8f1516 0x11443b886a305e2 0x10c41aa83650872 0x1eb43d983b3086e) (w 0xb8c3a785650ac6 0x1e6e30f87390f36 0x10e421784d50aed 0x6040aa82df14ca)) (q (w 0xafc428825b04b2 0x149c351852d0a7a 0x1eb43d980df0a56 0x1ec69485650ac6) (w 0x187c3cd807900e6 0x1ce4171874f1a56 0x1e6e1ce87a705d2 0x149a0d7c1af0869))) (q (q (w 0xe4c66143a7874e 0x1d342b0875094cb 0x11cc1518cba9a57 0x34be2b1872a9a5b) (w 0x1e6a698c4510861 0x15fa3cdcbd505de 0x11443534bd58096 0x34d621c88789a67)) (q (w 0xc0269bc13b0191 0x19941934d3984e2 0x23c40e3895c8ccb 0x51c4784d3b99e6) (w 0x26845e54d3d8296 0x152c12d84a704b2 0x118430d87d30a9e 0x15cc2bb852d0872)))) (q (q (q (w 0x26846204bcb89d6 0x71c67949a184b2 0xaec69a4d3f91e2 0x2b41b5866e9a6b) (w 0x348c1fc8d29086e 0x19be1f683f100de 0x1d026a0c34d0195 0x290c1c34d439772)) (q (w 0x1a142b086889a8b 0x1d046a18b109a8f 0x10e42308d350c32 0x1ea42b087a49623) (w 0xba469d8cba8f4b 0x34d617784750f36 0x5246a4c367198d 0x34b423984370a56))) (q (q (w 0xe1c6614d4b85d2 0x21841eb83290656 0x10cc21c84610c32 0xe7c1d6806f1a92) (w 0x352617182e919ea 0x54e0a98151196d 0xeb403783f11a92 0xb8c1748d2d1a96)) (q (w 0x34b62398d35181a 0x2f2c044811b17e5 0x188458882130b4a 0xdac2308a691a7a) (w 0x246421c886906aa 0x10c445484370cde 0xbbc17882e905c6 0x19be3cd8d2d1a6a)))))) (q (q (q (q (q (w 0x26842b9820105bd 0x22428d85210356 0x349c26e84e108a2 0x1bc1b583f11012) (w 0x19bc1d983ad1a7a 0x34b427582e905de 0x19be3cd82e31a6a 0xb7a404c2e91975)) (q (w 0x51c517857701be 0x238c26e8b2b0856 0x202427588f11a76 0x1e6c171847505d2) (w 0x1ec29548e38cde 0x10e42174b1180f2 0xf5c2308b2b873e 0x167c2ce860d0c32))) (q (q (w 0xec0768cd30232 0x31d400a4bcb81a2 0x330c1958bca98eb 0xfc463a8cf51002) (w 0x19bc17182e900de 0x169408b8cd29797 0x342a63ac4610c42 0x2240568c7507f2)) (q (w 0x10bc21c844d125e 0x25e445481490076 0x2f2c1d68b3b05e2 0x238c2398b1101a2) (w 0x13ac27048a98cde 0x34f401d803912f3 0x2f2e454879b0cde 0x312c589842b0331)))) (q (q (q (w 0x14f44d08c41031e 0x1cc03d8b110a4e 0x19bc3cd8bcb00f2 0x19be17788e31152) (w 0x30ca454c0b11421 0x14d422288e3956e 0x2b6c1a184749343 0x2396004836511ca)) (q (w 0x27aa486c90d17d1 0xe9a5e5c31b09e2 0x3cc5b243a78a76 0xbbc56d4b65801e) (w 0x31d61b0842e9867 0x29c2696c0ed0b61 0x2ce269ac32106ee 0x3cc2194b398162))) (q (q (w 0x12457a4d4986c2 0x2c9c0a58b4a9a97 0x241248dc33f1236 0x31d44bf4905875e) (w 0xce410784a298eb 0xdac217420f8966 0x353e04482489a9b 0x2d926a8c35b1269)) (q (w 0xddc51d4d5386ce 0x355e20087069aab 0x27a6accd5108c9 0x271c390409f892e) (w 0x24d41d6892a9ab7 0x35761fd885b0e0e 0x357e19083a912fd 0x726b0c3f50cf5))))) (q (q (q (q (w 0x2d0c0a54d6385da 0x5446144d6588e6 0xe5c3d34d67828a 0x295e0768a569ad3) (w 0x22c26b5cb4f0f71 0x35b60af81590522 0x12c424f818913e9 0x2d7407e418998f2)) (q (w 0x3ac30f49f58a6a 0x121426e40e781ce 0x8d404340eb8902 0x1c3a11ac0c9019a) (w 0x7c1f44b5d8de6 0x98c4514c798046 0x19d46b8c08b1adf 0x35ce09a81330e4e))) (q (q (w 0x2ca26bac3930e5d 0x22c3de4b2984d2 0xdec26447bd9902 0xdd40cc86609aef) (w 0xdd646887908333 0x1e42468cc85128d 0xcec40d49478726 0x35e631483009037)) (q (w 0x13226bdc859022d 0x162427f4d7d89d6 0xc2462045898602 0x2046408874e8613) (w 0x299a644cc8917c1 0x10142354a678156 0x35d66ba87389aff 0x5cc2f64d818e56)))) (q (q (q (w 0x19ec52689fa8bdb 0x29363b487410e26 0x11aa6c1c18b0945 0x4cc22c4d85988e) (w 0x2536132894c9b0f 0x36263d3816b0e41 0x2e426c5c08b10a9 0x212c4754d8d84f6)) (q (w 0x216408d484b82d6 0x363e13288a290b3 0x21626c8c5950bc1 0x5ac4a64d938116) (w 0x11f42db863e929b 0x5ac6c9447d8286 0x35f64398d7c8c7f 0x1ad2674cc4b19d1))) (q (q (w 0x7c26c9c7411146 0x27043c741f189d6 0x2b2e42d8aca9b2b 0x27e3ca809f0d59) (w 0xe0a6cbc24f104d 0x25526ccc60f0bfe 0x13bc4f14d9b82d6 0x278e2d2811a89df)) (q (w 0xd4a6cec85d07b9 0x1f1c38e43538046 0x726cfc77d0d7e 0x23543be4da185c6) (w 0xa426d1c6b70e2a 0x22408d4237846e 0x369e06b85de9b4b 0x1e3a6d4c377064d)))))))))) (q (q (q (q (q (w 0x2dc45b4dab873a 0x156c25e8ae2916f 0xbbc1834ae38aba 0x36be1c9878e9b5b) (w 0x17aa4a4c9490235 0x2fa02fc3bb00be 0x2cfa1ddc3011b22 0x18c017801b030a)) (q (w 0x46c08c81df03ba 0x17ae11285a50b1a 0x1a59fc3af1325 0x774031801b005e) (w 0x1f7c08d811903be 0x7444c4401b8b3a 0x61c25641d193e2 0xc042f582fe895b))) (q (q (w 0x129c63245eb8bce 0x23d41b28c489313 0x1e7c47c8bf91976 0x36461df83c9063a) (w 0x2126d8c9351b5d 0x36c2042c79f00e2 0x24e46d74db18f3e 0xd7c3b98afb0f66)) (q (w 0xbb465d8b6306ca 0x2bec50f4db38f3e 0x32ec1b2835f0ee6 0x233c2bb4a1f8f3e) (w 0xae408782eb0392 0x3941da807d00e2 0x364450f82cf17f2 0x26c45541c98f1e)))) (q (q (q (w 0x1eda50fc16b119f 0x75c3d9898d0dd6 0x1e7c08d859d0bba 0x23cc4a146eb811a) (w 0x167c2ce87d30bba 0xe7c69848f384e6 0x286c4bb83d901a2 0x24f43db827311e6)) (q (w 0x1a2404686eb0e02 0x11a409a81330ea2 0x1b141f687830392 0x35520e4c79f1b66) (w 0x1bae3cf89350806 0x16743e985dd142d 0x177450c498d8b3e 0xdc41dc843e942f))) (q (q (w 0x1f4c30e854f08c2 0x9cc18085e10bca 0xfb407b87630f3a 0x1a243db86eb0f1e) (w 0x1e7c51d83770fba 0x169441246eb8392 0x14b4134854f0cb6 0xb6417185750e46)) (q (w 0x1f7434486eb0ea2 0x1e7c3db8a3b06ee 0x7246d986c507da 0xb3c1af8cba8dd7) (w 0x1bac1fe83770aee 0x1dca0e4c1c90f3e 0xb843a846eb9b62 0xc041e882fe9433))))) (q (q (q (q (w 0x16742df85dd03be 0xf4608c8a4b0b42 0x1baa6aac1c918b1 0x1e7c57d87b312c2) (w 0x301c082837e8dd7 0x10cc1ef86eb09e2 0x355465d842f14e2 0x212082cd910392)) (q (w 0xf408782b9045e 0x2fe462c83bf0062 0x32ec07082cf1a92 0x272a018c10517ce) (w 0x11841dc82290732 0x17943e9861d0a9e 0x9cc18083bb0bc2 0xe4c232878e810b))) (q (q (w 0x1e7c2018d5681c3 0xe040eb410587f6 0x14cc2e382068393 0x248c56b81d68453) (w 0xf241e3832109fa 0x32ec1548b2086ff 0x15d447a83bf063a 0xf241e3837f0f66)) (q (w 0x182c17e437f8f3e 0x167c2c38c308733 0x171e1a689608777 0xf6a305c86107b1) (w 0x1dc5e746eb9026 0x19bc3a9481381e2 0x2cc05786d4980f 0x35566ce81169863)))) (q (q (w 0xc8454884b50cc9 0x9144164d578636 0x36461138474848b 0x1f0a6cec80f07b9) (w 0x2ba26d8c28f050e 0xc1a574cb73097a 0x2ba44344db39032 0xd4c37b4ae9990a)) (q (w 0x36d604f811686a7 0x2d926dbc2f3060d 0x2d725b2c1b7007a 0xd444e94b5d8c52) (w 0xb7a4e9c327126a 0xdb98202 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1522279351851835399),(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(13,15238852613418722279455),(14,117660227911766),(20,1035937327380496551),(24,1089992070666625138),(34,39216972464638635146480076288618102922),(43,113261375897743),(44,55616823422433217888854151),(46,75264635322574957832405161),(47,2028471240184499819158772492877830),(50,103375628089503363965288518),(52,9187577555125043757244),(53,65289816507438526505386137),(54,134700644655253),(55,117660630597718),(66,20106885910746344471149422985064161302),(72,1080977173152276544),(79,963870386419859479),(108,9150404801458388541468),(112,8929215042348351627343),(115,8855279415932480438384),(117,15772459210),(126,136905506914492),(130,8929282601297477558386),(137,238046348001302),(138,3247018808627060531226),(142,132505983983792),(161,194621209395299),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,8633913994992606593158),(176,16242262243),(179,2089335797133173826439968242941962),(180,247607957310063223079140941863),(182,15369437304),(183,10847144912192706764806),(187,1058472916629209118),(189,1040455772629491847),(191,819750800968704134),(192,1035923583082487942),(196,9187564043226314096814),(198,9150666051479267893455),(204,1085496717645291693),(205,2170465435547780508135207559380998),(206,73753441132027985081565363),(208,1693488165703065656),(209,10994736881380184383498),(215,129207784300683),(217,837765199746654346),(218,1053944579064430763),(219,1053937981860438154),(220,15704998003),(225,194069641224223),(228,133048558297167),(229,1067478468093370536),(232,136905372786861),(235,133054732320881),(242,8707921662516351344815),(248,132506923311279),(252,131954281685166),(253,7084382990303170535576),(254,1121528813199106224),(256,15839207605),(257,1094503917570941109),(259,11289920815357093109778),(263,8892371093803612315831),(267,837769598330101906),(268,8892393598604857933992),(269,1089971177462849682),(270,132506923180201),(271,1058470171139063982),(275,132506923622569),(276,35365286459710967164330002),(278,14765433011),(282,65289816399338940839149714),(283,9039769388963176186008),(285,1121523863249158325),(288,128657223270486),(290,8892389114798990262441),(296,833261599850815622),(299,9150548933144977547322),(317,16712081601),(337,133605830877331),(341,1121529913650462902),(344,131951999180830),(347,9150548930945954291766),(352,157783073046566),(360,8412584596254762442891),(361,9187573048775898833064),(362,133605428486346),(380,2398346976348290105366),(387,1425454),(388,132506923311265),(389,963853886832238615),(396,1805998431794724930),(406,211692274780987414),(407,1468229558850871302),(408,1468229559387742214),(420,8486470663288824971407),(421,1035947225669755014),(425,1044953874698936455),(428,1486246156249423882),(442,1117024664016584783),(444,13624508557),(446,5718882511755428683807),(447,133055471329394),(450,7933032281490435760271),(460,188570606731320),(464,188030850195478),(465,1522279351851835410),(467,133605092925618),(477,10588822942266880737311),(485,55617229250801190030196882),(488,247607655041678793130486497306),(510,1121521666105204940),(527,1117015867454570648),(529,819754099772031030),(538,129207784259723),(543,3689767695691844960284),(549,125359158263965),(551,136905372819687),(553,8966198612391372693708),(554,1026944424931295389),(556,1121521666641625245),(567,1085494518286508233),(569,15705358563),(570,16242229475),(571,136355885244595),(572,1090000867430719627),(574,4206348599445921824812),(577,133606300901530),(585,1837523630058799170),(587,711652309847171095),(597,1621357445551800360),(598,36271648864092855810228258),(599,297139463225707137219013656616),(610,1117024664621465768),(611,1080992019110232232),(612,9150670557827942875336),(613,1117024664621220008),(628,269902968788123804504984715298),(631,132506923385005),(637,1080994218401956012),(647,931039112868091513011654033446),(648,136903694680245),(650,7626953570371634206016490371997718),(660,133605831123131),(663,13872496542212319518776),(665,1675403390463148084),(667,1121529913046376658),(668,1121529913448792245),(673,9150675064174335721653),(674,1117027414004367540),(681,1121528809910419486),(682,7896044219949998620695),(684,105565599457344),(691,224308023345210),(702,14351864145614343323654),(703,13892698251),(704,14942159955973048975366),(705,14315123789751604543522),(706,15089887040847405711394),(707,3449143),(708,508966138500620344),(709,19260629030),(710,3547439),(711,170978420686904),(712,14499591230488700059682),(713,175926222970921),(714,3449113),(715,3514649),(716,3547417),(717,9150675054829426393177),(718,3383583),(721,963869287847886934),(722,3547423),(723,14647165183078376472610),(724,14794739135668052885538),(725,217710953578554),(726,219909976834106),(727,3187015),(728,120960171851915),(729,3186983),(730,3186987),(731,3252579),(732,828746454143238233),(733,3209985700644520189978),(735,3481903),(737,24092467238),(739,129207180583113),(740,20871389240),(741,247606446115881701997610811420),(742,108202661326189092844003375),(743,1121515067961442473),(745,3547447),(746,616566683599825468032627966121),(748,12987624852547017867351),(749,80273610948675),(751,292766413452714010),(755,3547457),(756,132506923581645),(757,130869909619371662761017375),(758,1121523314097250473),(759,3210026235790281293849),(760,1824012830304206914),(761,1837523629186318402),(762,711649014735487006),(765,3383631),(767,3481935),(768,3514703),(770,3187027),(772,1035908187906162790),(773,1860035030454779926),(774,3449175),(776,3514711),(778,1040449725516685447),(779,1089951383434608754),(782,3514721),(783,1080944184179867760),(785,1116972981198831736),(786,75264635291046463315312792),(787,1080992567255318625),(788,1116992773347090489),(789,3383655),(790,3449191),(791,3481959),(796,113812943659143),(797,3383659),(799,3800281511003024515097),(800,1117015863091470423),(802,68916704736821047857455254),(803,8892398125847945208020),(805,1801504180029521972),(807,133055269781590),(808,133606502006965),(810,544999332492353592),(811,1117015867252736089),(814,1026919683100868776),(815,1441187618846343197),(816,132505983885488),(817,252231819058208793),(818,9150670554529273643208),(819,8966090515553747280019),(820,127007485706375),(823,9150620989088540336225),(839,1040455772629557383),(844,7600896314770914394139),(852,1094500067199631499),(853,136354475917432),(868,1117015867454570701),(870,819735405792378934),(872,837749804301860922),(874,864771402066083904),(876,133605831188693),(877,7600716159789227188321),(879,1747451636638908482),(880,1008886590141939808),(882,4464634531228745654297),(884,126458200187085),(885,12618505269611430862870),(887,8560329705972183711912),(889,1116998270905163831),(891,113812943519879),(892,133605428011155),(896,1089994819244777677),(897,1094493471136932041),(898,103915124400186),(899,74962330098709956113629384),(901,116009685147786),(918,9150593984536695742522),(970,963870386016215063),(972,16242262245),(973,9150666050926625734753),(978,133056612319334),(988,133605160050886),(989,21542199318),(990,2398346975798534291481),(991,932353986195079302),(992,1085496717980688557),(993,1026919682631098536),(994,117570471175457090184601610),(995,391843957598208031),(996,9150593972441799458873),(997,19260776508),(998,783720354011013254),(999,29058670648),(1000,19260776504),(1001,3449209),(1002,136904298954905),(1003,544999333566095416),(1004,207263780757535),(1005,7896134288640320413774),(1006,1026940026482163865),(1007,3383599),(1008,113261912268854),(1009,25300295702),(1010,4464634536726975152184),(1011,13872496542763753201752),(1012,2892063),(1013,4464580488031405129753),(1014,1896081971361808440),(1015,36574286196931022469922886),(1016,131951999328286),(1017,292766964282376230),(1018,292764765259120678),(1019,129207381934287),(1020,13893189703),(1021,127008023109834),(1022,5030644245775963120674594247737542),(1023,131957099675745),(1024,13892804747),(1025,14765645963),(1026,1360143716006092842),(1027,136355549806712),(1028,16242262199),(1029,113812742398087),(1030,136903694655641),(1031,188572083085343),(1032,8855301932278463569979),(1033,8634004070833780318346),(1034,131953878376506),(1035,131956429242426),(1036,166033168457775),(1037,8412683683695116361863),(1038,1094477525801844870),(1039,11437526296992653131814),(1040,20334239770),(1041,133056612122702),(1042,157233854013465),(1043,837771247731761298),(1044,16375980203),(1045,121508920557632),(1046,16175161576),(1047,15101075609),(1048,1121523864993988761),(1049,136905506832562),(1050,132506923581642),(1051,35738154688534),(1052,103914385440826),(1053,1044962121035997319),(1054,2892097),(1055,86322065752122),(1056,125359426371737),(1057,157234122448925),(1058,125359426871496),(1059,13893214362),(1060,1843360),(1061,544992184123187247),(1062,125906967806108),(1063,3383607),(1064,4464634531777360658488),(1065,292764215704494102),(1066,292764214899187734),(1067,355825057190371354),(1068,252231818252902422),(1069,1876188),(1070,2810143),(1071,1292581477405999126),(1072,3383639),(1073,12655011433898922795096),(1074,2547999),(1075,9150548936445525671993),(1076,15302631624),(1077,9150593984536427307062),(1078,2892119),(1079,3514655),(1080,1121530462063755417),(1081,1876156),(1082,136905506881720),(1083,16309330098),(1084,436899747295928380),(1085,118761685434515),(1086,7084265876919165763648),(1087,108203325431494843432378406),(1088,136905506963634),(1089,1094504467595583658),(1090,35738154819622),(1091,170976138706966),(1092,127008023109774),(1093,118211393167502),(1094,136905507012824),(1095,2744607),(1096,1089970077414260850),(1097,36574286084332232873795615),(1098,1085494517078286505),(1099,113812742463627),(1100,396364600662286358),(1101,120960373612683),(1102,8486340029205837258813),(1103,8929061886975671803965),(1104,13208413754460270542886),(1105,35737886253078),(1106,123159128227894),(1107,116560246309013),(1108,8966144558747664728211),(1109,25841073643542),(1110,16174620839),(1111,8486340030308973068315),(1112,16711983288),(1113,132505715417264),(1114,3481969),(1115,972895730905047175),(1116,123157517049910),(1117,1085494518286459078),(1118,129206173802669),(1119,35737886384166),(1120,27649384504),(1121,175934544551992),(1122,118211392684167),(1123,1026938926702100680),(1124,136905372827817),(1125,113809588076679),(1126,1116976274834137143),(1127,391843407305424927),(1128,9187577558973267247304),(1129,130305953980587),(1130,463901001343295510),(1131,9150639008432972570679),(1132,35738154819626),(1133,2150183023526277184971203076702218),(1134,120960373448863),(1135,13872496542762075086873),(1136,13208332681418425950255),(1137,9003002005453882687644),(1138,73148682988747097684164743),(1139,16107962574),(1140,129207784038539),(1141,175929981149239),(1142,131954684051553),(1143,13872496541113814548536),(1144,132506923581610),(1145,10589421956753596620825),(1146,134156593750236),(1147,7084261359569871495198),(1148,125358420082888),(1149,8597218685024632193230),(1150,118211393175753),(1151,2398346976349900914710),(1152,2066283061724846440470),(1153,131955221332032),(1154,120960708993171),(1155,131953609941046),(1156,15839494325),(1157,1103514963975757970),(1158,13577794533530465607783),(1159,132506990731465),(1160,133057014022241),(1161,1117025764334076084),(1162,34458075586179676921937938),(1163,1062978718233125003),(1164,129206710821018),(1165,8523368657784717525126),(1166,15052993577442286780445),(1167,1013428127551529110),(1168,123623216985055448724135965),(1169,1099010266179010764),(1170,131954280882240),(1171,133605092835482),(1172,1026944424931434711),(1173,129207717478605),(1174,118211594215559),(1175,8412710711340798935190),(1176,113813010899103),(1177,118211594494102),(1178,1026944424662982860),(1179,968389382498336903),(1180,123709823377565),(1181,8523422700980447428758),(1182,1121521666642092236),(1183,14094540954),(1184,117270269065098162682298434),(1185,13872496542762007986201),(1186,206716307021912),(1187,1117015860944183375),(1188,25841342078998),(1189,18438295717155610424459286),(1190,1042418959786412277015595376687),(1191,136905573728361),(1192,15839494205),(1193,15839469781),(1194,2029367053930761338902),(1195,133605160050838),(1196,134156593627341),(1197,15772262554),(1198,1117025764669620397),(1199,133605831123098),(1200,15772278982),(1201,1044962120431968425),(1202,1585320401323089945),(1203,16376406204),(1204,1121530462063894697),(1205,136905573990569),(1206,1080982122230399088),(1207,3247018815222519644182),(1208,995348849868660758),(1209,1040449725315375251),(1210,6973675491067398676618),(1211,1288077324264357913),(1212,132506923385002),(1213,1099011915513651410),(1214,1085497268139008167),(1215,1053963273178300620),(1216,20871110678),(1217,252231819058208790),(1218,157784281145373),(1219,927841586380546102),(1220,113647623771502378138214455),(1221,1026944424662892697),(1222,10589421956753663729720),(1223,1288061931101593622),(1224,3579060201952221806617),(1225,1040449725517127830),(1226,932353986195153054),(1227,15772434637),(1228,127006881923177),(1229,129206509478086),(1230,960671696029296936800586317853),(1231,396364601467592726),(1232,75264598402045970725896348),(1233,193528878342232),(1234,1053937981860438159),(1235,9150449805020680085568),(1236,21542199322),(1237,9187523510829668040878),(1238,118761685926023),(1239,134705275699413),(1240,13893189767),(1241,9150634522432981614804),(1242,131956832059494),(1243,133605831123154),(1244,15101296729),(1245,8486475169637500305608),(1246,103375185313602399407587406),(1247,23689682970),(1248,136904298954967),(1249,132506721984673),(1250,1121530463808970968),(1251,113261912399926),(1252,1288077325875011610),(1253,35365286531782856464154676),(1254,13208413754460270772294),(1255,8154411193433217228822),(1256,1121523315976634537),(1257,571997215260505471410469716172),(1258,133054732910670),(1259,127008761307271),(1260,123157516771382),(1261,136905507045596),(1262,1504258906229694538),(1263,133606502310101),(1264,131956429209654),(1265,29058392086),(1266,129206710657163),(1267,1117025764669882573),(1268,11437373169657520209951),(1269,1099008066753142984),(1270,1040450275608510671),(1271,544755279439118144216222564490),(1272,136905372827879),(1273,16309387477),(1274,75264598379541166459986072),(1275,544992735422586936),(1276,132506654736553),(1277,175926222970905),(1278,8892393559566422908984),(1279,123709555384477),(1280,3247018815224801591318),(1281,9150620988537844391975),(1282,129757137608891),(1283,120960038035644),(1284,8892371096001964409006),(1285,3247018815222519644185),(1286,14295728282),(1287,12618009843415447429145),(1288,1094500068206264470),(1289,396364601467592729),(1290,544983389170819097),(1291,15201107975181051633720),(1292,133053457252416),(1293,12655457293009133510712),(1294,1080963972637253686),(1295,463918594066341919),(1296,75264487762133718606119112),(1297,175926223003677),(1298,226507516026905),(1299,13872964974300141355064),(1300,14764564507),(1301,1121526064889823432),(1302,14764630091),(1303,132506923532469),(1304,1117025764334338260),(1305,118211594018951),(1306,1121523865060974745),(1307,1121523315305160857),(1308,972895731106177177),(1309,1117025764334338265),(1310,1085494518957547718),(1311,1085494518957662409),(1312,8966203116541158547657),(1313,132506990485703),(1314,133606300901577),(1315,133605831139541),(1316,1121529913650028701),(1317,25841342079002),(1318,554659404363929979563012718670),(1319,3579082729848245289016),(1320,8892371093253520957623),(1321,851282595832750218),(1322,1094492920508293259),(1323,129207381516427),(1324,129207381745803),(1325,127008761258150),(1326,129757137559707),(1327,157236001693727),(1328,1053953924913266859),(1329,1067481768171782315),(1330,1053955574985531489),(1331,1040450275608043655),(1332,1085496717242679497),(1333,132506923507913),(1334,11437508310082001494038),(1335,1121523315976560841),(1336,1089992070465749194),(1337,1090000317541171405),(1338,123709823656093),(1339,1085494518286573769),(1340,123709488177312),(1341,123709823836361),(1342,14765211723),(1343,73148646126795141430788234),(1344,1085494518957547689),(1345,73148646153821141134328012),(1346,1090003616613032137),(1347,4464621029226359300121),(1348,1094503917571096746),(1349,4464548965583463874585),(1350,1040450275608289415),(1351,1121521666105114777),(1352,132506923630797),(1353,21542330410),(1354,9187564043226314375342),(1355,129757137608861),(1356,136904768413877),(1357,129207381745837),(1358,136903963140277),(1359,15772262587),(1360,1843416),(1361,35738154688538),(1362,132506721919145),(1363,129757137445021),(1364,129207381631133),(1365,1121523865061089449),(1366,1121523315305275561),(1367,1121520016703463627),(1368,21476384833),(1369,133056611729438),(1370,1121529913717588168),(1371,16376365229),(1372,23689961528),(1373,1288059732078313497),(1374,15906521293),(1375,1121529913180627159),(1376,436899747295928376),(1377,118211594469399),(1378,134156593365165),(1379,13556752411),(1380,1121529911972421813),(1381,9187573055922724569288),(1382,9187573055923261432008),(1383,6715326495144419672203),(1384,1026944424595751069),(1385,133053390503966),(1386,1035947225669820618),(1387,129207180632271),(1388,1058472370833637583),(1389,8670987639222433071242),(1390,4464621029226359300152),(1391,118761685901447),(1392,1121528264047395029),(1393,75264524628593670587252920),(1394,13893157003),(1395,129207784562827),(1396,136905372704984),(1397,564568667998292496122928939164),(1398,127007486197961),(1399,129208120172751),(1400,1026942225639629000),(1401,120960373383315),(1402,129206508961931),(1403,1094493471136735379),(1404,133604220297363),(1405,1085496718115152076),(1406,3579082729298489442329),(1407,133605831155925),(1408,1058454776297668662),(1409,1094503917571219669),(1410,554655172828305338993608933524),(1411,1085497268072374471),(1412,113813010899115),(1413,14765605011),(1414,134155184021661),(1415,396364600662286361),(1416,133605830647955),(1417,14765400237),(1418,131955221282874),(1419,73450582312183234219262006),(1420,1121529913046163637),(1421,7637771786870221488182),(1422,8523422699330979029146),(1423,131956429013022),(1424,125358420066458),(1425,8744752089272260313242),(1426,1103514961828012178),(1427,972895730300936330),(1428,571996609764109550677863374870),(1429,13556752467),(1430,463924642386927654),(1431,463924642386993199),(1432,68010194465714654228742200),(1433,98416425255046),(1434,8966135548799832473746),(1435,8486470663288824971398),(1436,8486470661088258187398),(1437,133605831139506),(1438,8966135551548611543186),(1439,1040449725315334291),(1440,8523413684433464967302),(1441,127007485845639),(1442,1040450824424702118),(1443,1026938926634582166),(1444,968361341193633816),(1445,1040455773166624934),(1446,846764701547470988),(1447,8523422700980582056135),(1448,69823804979453883109982342),(1449,129207784562858),(1450,11031603344631304355874),(1451,130306893521050),(1452,128107534688406),(1453,1445686270402904102),(1454,1116998272919207993),(1455,127008760782983),(1456,1053969320827281543),(1457,13557293213),(1458,73148646126784697412714667),(1459,1089992620221554834),(1460,8486511180284925698087),(1461,1094500067468443802),(1462,1040450824827379878),(1463,1049465171377447046),(1464,1026944423790117017),(1465,136905372827849),(1466,927847083938684992),(1467,1080987069697228864),(1468,131956428636239),(1469,131956429406320),(1470,1008911877231206464),(1471,1090003065044942945),(1472,292764765795901465),(1473,12617969311018801094687),(1474,1008906379673067574),(1475,1080987068085690422),(1476,1080987069697146934),(1477,1080990361252012111),(1478,1080990369439334479),(1479,8855274911783164182555),(1480,1080966171660509242),(1481,1008893185533534238),(1482,1080987069696950302),(1483,131956429291584),(1484,1080977170870575134),(1485,15101264029),(1486,1089973376486047912),(1487,131953878229050),(1488,1080977172481187894),(1489,113262180704314),(1490,927843785403801658),(1491,113260301787166),(1492,810742502202261534),(1493,1117025764266959021),(1494,131955221053470),(1495,864790096045736000),(1496,123158187860032),(1497,113262583357504),(1498,8523413693231168536710),(1499,1094503917571063974),(1500,8486466149785069477952),(1501,1094503917638443174),(1502,1860043827621675046),(1503,123159128260666),(1504,16108003425),(1505,133054732320865),(1506,136355548954703),(1507,129207784399021),(1508,123157785206842),(1509,1099007516997329101),(1510,73450730012249808406995078),(1511,1053957775351300234),(1512,128657893703759),(1513,1121522216330772632),(1514,13892968587),(1515,136905507045564),(1516,1094492917286953099),(1517,1080994218401956011),(1518,1099010266178748588),(1519,8634098644228005576842),(1520,65289927304997658451706002),(1521,1121529912375025817),(1522,8892141388779454971934),(1523,129207381500043),(1524,1657391190910009447),(1525,7490215850328657715346),(1526,136905036882101),(1527,126456320385126),(1528,136905372410025),(1529,113260301656094),(1530,1121528813937426601),(1531,1085495066028654622),(1532,120960373448861),(1533,134155721048252),(1534,1099003666827255989),(1535,16376496333),(1536,134156593750204),(1537,1117024664621359272),(1538,1094503917571219657),(1539,74961887183172657987985472),(1540,16309305557),(1541,1085497817626738888),(1542,133605830877365),(1543,15100805277),(1544,1026944424528674976),(1545,7969822201690503487641),(1546,129208120107209),(1547,133053121257526),(1548,1008925627905581208),(1549,837756402579759239),(1550,1044962118284271751),(1551,10335526995),(1552,15772278926),(1553,108202698242195238399959087),(1554,132502963724459),(1555,129757137772755),(1556,9150666051479267508390),(1557,133055940870240),(1558,136353267253361),(1559,8707921672960638042284),(1560,7932964730244871307328),(1561,8670987639222433144970),(1562,1053967120931905690),(1563,15772278919),(1564,16174678189),(1565,6715326496793754263686),(1566,123159128031262),(1567,1085496717578084539),(1568,16175161520),(1569,131955220676705),(1570,15839535292),(1571,8412728729038313152669),(1572,133057014775922),(1573,124806650757288),(1574,1026919682631073959),(1575,1121521666642116812),(1576,931005871798895159290219675704),(1577,134156727894231),(1578,133605160050823),(1579,123615100178952994481725446),(1580,120959836577949),(1581,123155906158622),(1582,136905507012792),(1583,5829869268256850755614),(1584,132506721984681),(1585,8486430102296889712670),(1586,113643491624268673533354039),(1587,1121521114201645228),(1588,123709554942109),(1589,1053941280395296874),(1590,9150512902143969075257),(1591,927840490828922958),(1592,8486430115490425069607),(1593,1974501),(1594,1053963273178300555),(1595,12987597822153831710808),(1596,118761685377159),(1597,1080977172749623354),(1598,1121529913650503862),(1599,133605830910133),(1600,1441187618913443865),(1601,1121530463137374361),(1602,16711983320),(1603,9187406391946964574286),(1604,65289927304997659861041304),(1605,9150688561780017922200),(1606,123159664533590),(1607,127008761258023),(1608,128655814009000),(1609,1022438075249279110),(1610,49519706133885707933737775932218081319),(1611,133605428256915),(1612,129207381909651),(1613,1040450275608486038),(1614,1080962878159519856),(1615,1121530463808970936),(1616,1121530462734844057),(1617,123709823361177),(1618,1085496716705767594),(1619,129758144340138),(1620,132506923409578),(1621,7637789802918334128274),(1622,15101075613),(1623,16174784685),(1624,1121529912375124149),(1625,8892195438572791562396),(1626,1026919682966642856),(1627,1053944579467083944),(1628,8670996656319037505724),(1629,16242262202),(1630,133056612188246),(1631,133057081778349),(1632,1026944424864219289),(1633,128656686399566),(1634,132505983754416),(1635,128656686399585),(1636,124807523311784),(1637,15100780697),(1638,1053939631262097546),(1639,125359426347161),(1640,136355146842232),(1641,128655343992862),(1642,1099010266178789557),(1643,1121528814071783651),(1644,128655344189494),(1645,1058457524204880006),(1646,75264635291042613279785112),(1647,8855473044873370263623),(1648,9150512885652569923662),(1649,9150422813660022513722),(1650,10551929455767118389273),(1651,8670987641971212140682),(1652,9187573048773214306472),(1653,616567590146598210915469172888),(1654,8670987639219748421766),(1655,131957100331120),(1656,3800425643785433899033),(1657,8892389113697733558444),(1658,128658297012326),(1659,74961665925842512922214550),(1660,614091710584567810178229362838),(1661,9150593986187239162008),(1662,564558995374124356240726499467),(1663,1035941171577012321),(1664,8855401009271242760281),(1665,132503769030773),(1666,129206508961863),(1667,102264782872600),(1668,133053390454808),(1669,128655343943704),(1670,1117025764334379168),(1671,9150639020532969963609),(1672,601709891971126391395910795464),(1673,131953878524016),(1674,133057014612080),(1675,9150666047630171045977),(1676,136351925076083),(1677,136355683713144),(1678,128657893621819),(1679,128657894359136),(1680,1094503916496961675),(1681,118761685704851),(1682,1089999766509461601),(1683,7453178213453494149142),(1684,63475689917244338323857497),(1685,133056612008000),(1686,120960171892875),(1687,113262180851790),(1688,14094147738),(1689,136354273886236),(1690,1090001416717254861),(1691,554662426678370931948009996436),(1692,175929981149225),(1693,74962330125735402235445422),(1694,1085496712611577990),(1695,8892389113697934983342),(1696,7416487435122425118868),(1697,8486466157489234174016),(1698,1085497266461556937),(1699,133056611680280),(1700,120960037904523),(1701,129206509101195),(1702,129207381934219),(1703,1396198901371297842),(1704,8412728726839155613899),(1705,1089988771460898955),(1706,3210102802479893921814),(1707,9150670557278052655273),(1708,8412728728488423055563),(1709,131955221250102),(1710,74962071799252529322844360),(1711,1094503367077175502),(1712,7600743172038122463310),(1713,117659959287894),(1714,8634098657421608239242),(1715,74962256293718157952106630),(1716,131956831207503),(1717,73450766964290252902662348),(1718,1121522214183026840),(1719,292764214429425686),(1720,35737819144217),(1721,68008940267284166592618527),(1722,1080987068354125882),(1723,74962293182703810289180872),(1724,1441288232415461441),(1725,2066283055127776673814),(1726,9150670557278186832060),(1727,123709487841433),(1728,1080987069697179706),(1729,1044962120432033961),(1730,8412728729038178484381),(1731,1121521666641600665),(1732,8855473083357954695207),(1733,292764214899236889),(1734,9187347845696530800698),(1735,544971292730974230),(1736,1090003616747249833),(1737,7600923336363443945494),(1738,9187568540777888759904),(1739,102266997989522),(1740,188571546370118),(1741,3800277004654618165270),(1742,3210102802481504575510),(1743,69521130654046725679284274),(1744,117660697706582),(1745,69521130654046724605468694),(1746,19194372127),(1747,35738087579677),(1748,1067478470241116360),(1749,133055940280433),(1750,1499182),(1751,1089994262777307215),(1752,9187505471138766872729),(1753,166037933580343),(1754,86446092128651537480409114),(1755,1302574),(1756,58035413048530560877863067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc1cf80d112dd 0x259a6ddc377157a 0x155a6dec5410466 0x37064e28dbf91f6) (w 0x13ac0b082f31529 0x116c09c4dc393e2 0x2d965b281b49b8b 0xe0a6e3c4f716e5)) (q (w 0x18342ff83dd145a 0x297c04d859f0b42 0xd540688856945b 0x4626e4c42f1642) (w 0x13dc5534dcb81a2 0x46c4478382954f 0x37362b08890911f 0x13dc5f8854118d6))) (q (q (w 0x20b4281855d0aae 0x22046e64dcf911a 0x312c32e8c6b1b9b 0x12fc63984f709d6) (w 0x373400a4dd19b9e 0x3432e87c311e2 0x31cc62580130022 0x2c4a009cdcf097e)) (q (w 0x3744009850715d2 0x15045fe855a8027 0x31cc6e784bd0026 0x1cbc32f869c8027) (w 0x71c2bb4ae98e8a 0x66627b88f10332 0x15cc2c4c4e70b11 0x129c0c98c6f059a)))) (q (q (q (w 0x223429a8b1904b6 0x11cc4118cc310ea 0x2ff600987710e82 0x20a455b842709c5) (w 0x9dc0c98c6f09e6 0x223429a85230556 0x31c43fa44e390ea 0x1cac0cb81ad0dfa)) (q (w 0x1dcc12d84df0ac6 0x31bc2618aab0aba 0x1dac5158bed0e82 0x1dcc2b1872b132e) (w 0x137a0d6cbfd09c6 0x158c39581ad0352 0x6b65fe84e30ee6 0x203464385cf18dd))) (q (q (w 0xc9c6388d8b0cf6 0xbac57087130dfa 0x1dac17686b505d2 0x1dcc2b1872b132e) (w 0x1d0400984f309c6 0x2ef20d6cbfd035a 0x13fc633864318e2 0x11b43b684e709e6)) (q (w 0x31c414087da8b9f 0x29143b4849108c2 0x17944d0862b0c3a 0xbec1668a490bba) (w 0x80415d84391896 0x1d042e78bd713b6 0x96c23a846d0eda 0x27a22e7c193094e))))) (q (q (q (q (w 0x1d9c38986b503fe 0x291417782f30a4e 0x22f42ee8427109e 0x80415d8c4b05f6) (w 0x96c29a8bd713b6 0x96c3a085890326 0xfcc6934589894e 0x173c2c486fc8fb7)) (q (w 0x21d4446853511a2 0x1dc45fe81ad08ea 0x11c427141ad8026 0x2adc54e8c6e89c7) (w 0x14d425c84b710d2 0x1dac4118cc3111a 0xb2c03485568b13 0x213c4f440698a82))) (q (q (w 0xc0449d85dd0ece 0x7fc592825b00ea 0xba415c855d0e26 0x10ac21386b5096e) (w 0x13842b982ed10d2 0x13cc16681a91536 0x158c395876b0e82 0x6b42c484e30ee6)) (q (w 0x29341f987688b9f 0x1bf633d8439088a 0x1fd62bb84d514e1 0x2184429851707b9) (w 0x1fd415d82fb0bba 0x1d043b3808f0dfa 0x1bf633d87130ee6 0x1bf419c8a9f064d)))) (q (q (q (w 0x96c0c584a30652 0x28dc4b5855d0a7e 0x31bc25c8aad13a2 0x158c39580690b9e) (w 0x6b42c484e30ee6 0x31b43a040698ed6 0xfd404683d8835b 0x1626443824c89c7)) (q (w 0x1ada2e7c2eb060d 0x368403746fd8232 0x1f463e881188ed7 0x8ea1e7c3cf010d) (w 0x27c6b7423b8466 0xa1429c47f58cfa 0x155c11b855c850b 0x14e616685a2846f))) (q (q (w 0xe0a443ca930601 0x13442fb80970662 0x1674443801b0236 0xc042ee83318bf6) (w 0x22f654788748bef 0x22fa468c0d50f89 0x164c162814f04ba 0x1b743bc8743110a)) (q (w 0xb840ef87df0bba 0x1b7400e80d50b02 0x21bc37e80630eae 0x25c0b581df0b82) (w 0x1c5424486ff1b46 0x361c3bb493b8d6e 0x1d0c45f8867073a 0x27c49d869b05c2)))))) (q (q (q (q (q (w 0x12243bd801d1b46 0xbb437f871502d6 0xb8400e469b803a 0xc9c64788be9277) (w 0x31f44cb852910ce 0x1bfc3bd801d08e2 0x24ec3a1869b0efa 0x219c45e809e9343)) (q (w 0x1adc3bd88bf1156 0x1bfc49d87431ac6 0x98c45e867c93a3 0x1d0c3bd871510ce) (w 0x13fc19a89988cfb 0x1d9c06884cf16d6 0x1f7c198811903ba 0x19f418085dd0b3a))) (q (q (w 0x1dec38a89d102c6 0x17ac324869b0efa 0x1d5c6b186b70ef2 0x24ec37f87430dba) (w 0x211a33ec9a10efe 0xcc408c876701a2 0x1b7418085dd0b3a 0x12e429c43318eae)) (q (w 0x219c62e80fd153a 0x1dfc33e844d0662 0x1df438a801d1342 0x1d0c6b186b70d36) (w 0x1c52198c93b0dfe 0x86a29cc6b70fea 0x11143bb467d80fa 0x29cc660469b873a)))) (q (q (q (w 0x14e43bd8331197a 0x1a6c49d87431ac6 0x3142324331991a 0x1ddc222877b1082) (w 0xbb41988539073a 0xb843a140c5803a 0x1bf2062c01d018a 0x15045ee433181de)) (q (w 0x1ba4491469b82b6 0x248c1568b568dfb 0x1fd629a80fd13b6 0x31600e82eb0189) (w 0x10724ccca8f0abd 0x89c2d143c7878e 0x13ac2b982cb059a 0x1f5e25387d6844f))) (q (q (w 0x2686281878510ce 0x1d0c113852d13e2 0x13ac00e847505c2 0x89e062878102c2) (w 0x26823ebc7d70a05 0x14b43a185a30a82 0x3143c084eb0ae6 0x29266c8816093a3)) (q (w 0x742d182cb13a1 0xcc6068833093a3 0x6a40c882e113a1 0x1e044788c41105a) (w 0x89e00e8227018a 0x2fb41bd85011331 0x32f2280ca9d0a82 0x25c62b4227844e))))) (q (q (q (q (w 0x1f5a4e8c1190236 0x3172526c52d0ad6 0x1e0412d8867097e 0x2a4e49d8227018a) (w 0x2b145eb852d1341 0x3143c082cd09ee 0x7449d8743044e 0x147c15984309343)) (q (w 0xae45308432955b 0x1674556833114c3 0x13ac2b488eb0bba 0x14d43c288670fae) (w 0x3143c087150a5a 0xbac49d8743044e 0x2502198c9a1003a 0x134c23087c506ae))) (q (q (w 0x167431d861d0236 0x1de447585dd0bca 0x14e21abc7570dba 0x89c3bd8c5d1b62) (w 0x74176893b0e86 0xd5c3c2463b9342 0x11143b387770c76 0x6dc016803d0712)) (q (w 0x10a415c8197134a 0x11cc1e083270966 0x1c54292852708da 0x1adc49d87430ef6) (w 0x10e44d082eb05da 0x139c113857506f6 0xcc42b984eb0efe 0xf60628781003a)))) (q (q (q (w 0x229c4fc818f1a81 0x27c3be84510946 0x9240b1816b0112 0x23ac2ee884f048e) (w 0x24ec3a18715063a 0x1e04198857505da 0x7fc17586ff018a 0xf410685a31526)) (q (w 0xd5e4d08227003a 0xd5a31dc77b10d1 0xcc42ba863b0982 0x8342d180c50f02) (w 0x2684113801d007a 0x22340c7811c86af 0xd5c3c284bf18ba 0x15d401e820d0b46))) (q (q (w 0x89c06287810662 0x302a01ec9a1003a 0x63c1df85051166 0x12fc62e888d0a4e) (w 0x25644c5411d8a6a 0x32c063813b088a 0x2241d983a9010e 0x149c55288a30a72)) (q (w 0x89c06287810ef6 0xb3c15282ed0d6e 0x7416585a31526 0x24ec3a1803d1342) (w 0x12d44a6877c8663 0x1e145268331094e 0x2a4c17e85e1023a 0xaec16582a50b46))))))) (q (q (q (q (q (q (w 0xbac37f89a1007a 0x1dec38a893b0e86 0x7411380c50f02 0xf6176809e803b) (w 0x1c72062c11b0d59 0x86a113c72511de 0x1b7a198c3af075a 0xd3457843578736)) (q (w 0x3572282c3890716 0x2fac21845398802 0xb3464e45a3885e 0x2dc30f463b8596) (w 0xaec41b40b18162 0x1cf413287268dbb 0x1d4447587b68dff 0x27a435c47158e46))) (q (q (w 0x163e2c7881e8ecf 0x34d426a836513a5 0x11140828a3b14e2 0x2b743d4839d0f1e) (w 0x9943cf83ed06fe 0xbb439187511976 0x416173854705e2 0x1ecc0828aa11b55)) (q (w 0x1e0c51c8688820b 0xf0c42883f107f2 0x15dc518852d0576 0x1c8c132854711ea) (w 0x13ac173875105e2 0x227c545437f820a 0xfa405384510d12 0x2c1c21c82e70ea2)))) (q (q (q (w 0xbcc69d837f08ea 0x41427582ed0a8e 0x1dde1f889fc86ff 0x994275837f0f06) (w 0xb9c3a882f10e46 0xdfe1768cbb020a 0xdfe1bf8aa10f1d 0x27f23bcc2ed1975)) (q (w 0xbc4391826509d6 0xfb408282e70ea2 0x1de2082c77906fe 0x4143db84b1105a) (w 0x2bec0cc8cf286ff 0x11d465d82ed05e6 0x666176879f06fe 0x23c467981c51881))) (q (q (w 0xbb423a8cbb038b 0x1edc0cc8dc305e6 0x24f46d74199820a 0x4143db879f09e2) (w 0x3122082c1990f66 0x137a1bfc3810332 0x339a3bcc577038e 0x1dee17682f31a5a)) (q (w 0x2c2c09188e50c2d 0xbcc1b28d2d0866 0x48e1bf877305da 0x1e7c3becc1510d1) (w 0xdfc3b981230f07 0x7560ea85768247 0x48e17681231975 0x163417f82991009))))) (q (q (q (q (w 0xc4070437f8bce 0x1dec3b9889f0063 0x1ecc0918cbb08ea 0xbb417387510332) (w 0x137c08280e08f0b 0x1dcc3c287f3032e 0x5ac65d84750ef6 0xbc439181230f52)) (q (w 0xb9c0cc87b30ea2 0x38617682f3060e 0xbb4228889f1109 0x1ea40b582e70ea2) (w 0x1c8c17983070246 0x227a070c0e105e2 0x78c620410588a2 0x99457187b68247))) (q (q (w 0x23620ccc79f04b6 0x2a8a3bdca4b0536 0x1dec3c2c2990542 0x242422886a48f53) (w 0x1c240f688911b4e 0x1cec07086c50f52 0x20b4620819109d6 0x2a142a147c59976)) (q (w 0x32fc1828d3b1122 0x1f143a882e504f6 0x32ec620882d0322 0x75e1b281d68a87) (w 0xcc0e48c210ee5 0x75c2198b0b01ea 0x24443c78445195a 0x150c65d80e10f66)))) (q (q (q (w 0x75e2a18c488393 0x13945738b0915b5 0x75e65d81d706ca 0x13c3c1804b1925) (w 0xd940eb84750712 0xa643e547c59976 0x3443e5c77b0232 0x1f1438487830866)) (q (w 0x384569873b06ca 0x11d40e487511976 0x1354219470983ae 0x32ec15d81050aee) (w 0x75e0eb81c90ea2 0x2a8c44f81050061 0x1ecc384877301a2 0x2b4c0e487510a86))) (q (q (w 0x1144018410581c2 0x75c55180d70d4a 0x1ecc3848773020a 0x2b4c0e487510a86) (w 0x722018c73b01c2 0x23cc4bb410585c2 0x75e10e8c408393 0x32ec10ec4eb1029)) (q (w 0x11442bb80310ac6 0x30ac4d789668a87 0x32e22a1c4510a86 0x32ec2a1873308a2) (w 0x30aa2a1c0310ac6 0xefc4ff8365174a 0x1ce42288d310866 0x3422352ccbb09d6)))))) (q (q (q (q (q (w 0x262c3278d1b0392 0x2e8c6158935127a 0x32ec1b2842d07a6 0x344190873308a2) (w 0x72635280dd15a6 0x25bc68480890191 0x25ac327859b1416 0xe7c1df83a508ce)) (q (w 0x40456981c9085e 0x1a9406880dd0206 0x1c1441c84510ad6 0x32ec3fb8ba28393) (w 0xf4c6868c2a87a7 0x7245158101184e 0x726190873308a2 0xd9447a8c7b1855))) (q (q (w 0x10cc1df83c313fe 0x114465d81c91a62 0x72601885630a86 0x34240c980ab018d) (w 0x11d43de83450946 0xbbc0b889970e1a 0x29c42708ad30366 0x20fc06e81030202)) (q (w 0x13c44ad835f01a2 0x20e438281c9064e 0x32ec2a182bb05ba 0xc42b1873308a2) (w 0x6cc21684e082e3 0x1c3405b82ef07d6 0x206c19d8d090f7a 0x34418d87331976)))) (q (q (q (w 0x1b3c39883d08393 0x7ac62088ec8787 0x17b423a84df03c6 0x32ec51883c3060e) (w 0x2b4c2348c2b063a 0x26440648d0883d7 0x7ac1948027069a 0x2b4c06881c90c9e)) (q (w 0x40c08084691856 0x2aa407b883f01ba 0xaec2288cbb02e2 0xc42b187051072) (w 0x1dc03880ca8203 0x2a3c1478831076a 0x40e261831d0636 0x726640808b0f75))) (q (q (w 0x104c5358b911855 0x7243868aab03d7 0x28c426181031a12 0xc742b187331976) (w 0xf461c98c2a8787 0x20e415d83c302e1 0xd943958d310e0a 0x32ec22881010866)) (q (w 0x28c21e1c0310ac6 0xf4e18e87330206 0x2c9c63c80b30055 0x1b441da833b07fa) (w 0x150e18e831b0e66 0x1c3412d8399141d 0x31a4555855d1856 0x130c6848cbb03d6))))) (q (q (q (q (w 0x28c42a183af0c9e 0xe7c41c82bb063a 0x32ec21983650e56 0x34c41e18ad307a6) (w 0x158c0b887050202 0x27ba080c4510062 0x4042bb41eb81ba 0x30dc395410188a2)) (q (w 0x32ec4f7883f0726 0x2aa46518c2b0636 0x32ec275873908a2 0x4042b580310ac6) (w 0x5c418e8545047a 0xf4e06887d08787 0x40401885630439 0x9cc1e9421d9976))) (q (q (w 0x4d40238727021e 0x342410e8c2b08d2 0x8f40f58ad30786 0x2aa418d8d1b0a8a) (w 0x32ec2288171063a 0x4042b580310ac6 0x2b4c6b9870c808f 0x11a449e812b1556)) (q (w 0x130c18d873308a2 0x20fc1fe8c78821f 0xd942198a710712 0x30ac5d2831d0636) (w 0x11c2a08b9d021e 0x11440b88aa90e66 0x32ec08084eb0e72 0x206a023c0310ac6)))) (q (q (q (w 0xd945d2410f8636 0x20fc0878a7103d7 0x30ac18e87331976 0x10ca10ec4511946) (w 0x328c615821d03d6 0x13ac39c817108a2 0xc42b18cbb0202 0x14bc1b8843e83d7)) (q (w 0x1ca43988ce31516 0xbf42f087d30ac6 0x8766848d1b04e6 0x25a410e8a7b1855) (w 0x155441b421d81ee 0xaec41c8705043a 0xc42b1817108a2 0x15d40f58111008e))) (q (q (w 0xf42023c04708a2 0x2d8c1b2872b1272 0x13ac39c804715a6 0x114401885630202) (w 0x17ac31040479976 0x9942e4881e8203 0x7ae17686c482e3 0x87641b82431109)) (q (w 0xd6211ec2630cc5 0x1c1a1e1c3830722 0x1b92207c40f082a 0x2662297c5130a2e) (w 0xa1c5f6854109e2 0x15562e185cc8a87 0x27722e1c2630495 0xd5456345ed86aa)))))))) (q (q (q (q (q (q (q (w 0x18cc32d850e8c9f 0x1a9604d8d9c8a1f 0xcb2382cd010f19 0x23c1ed4709832e) (w 0x22ac35c473387e6 0x604014880a8e77 0x19dc50587428053 0x23445141818d62)) (q (w 0x1e0e2228c4e8ee7 0x27223ddc98d1575 0xbac65d47c5931a 0x20fe116821a9073) (w 0x1f1613283f10f89 0x4143918d711a55 0x1e92433ccbb05d2 0x5ac25f889f893e))) (q (q (w 0xb34442889102c6 0x11345f685770576 0xc1c65d816109ea 0x224613d8d2b1072) (w 0x17741f381990601 0x22404d87df003a 0x1e940b588ab03be 0x34ac4488a8f152a)) (q (w 0xc1c3cc816104f6 0x1c8c43386891072 0x28fc46383e68333 0x77c3ee816b0f4a) (w 0x22404d87df003a 0x99418088a30bba 0x20e4183879902c2 0x1edc39188670d12)))) (q (q (q (w 0x219e65d8a190332 0x219c448c44d13cd 0xfc43c741998332 0x219e21c844518ee) (w 0x7ac65d82e90331 0x3cc30b41999976 0x1a2440d801c91cb 0x8fc18d808b0136)) (q (w 0x23b617087149037 0x32ec0b084a1096e 0x17743d2833d047e 0x22ac2ce816302d6) (w 0x173c3cc881b0236 0x2024391433d9976 0x7ae65d81eb067a 0x2acc04d8951106d))) (q (q (w 0xed450288dd1a56 0x2c65d83211a6a 0x32f43cc81eb10d2 0x2c844858922867b) (w 0x23b21dac8690016 0x3444e4859d0bba 0x28841768ab3076a 0x66465d8cbd067a)) (q (w 0x1c8c3cc81eb10d2 0xe4c6ca8714867b 0x26c42ce88230bba 0x2acc19e83770232) (w 0x7ac4348a5d05da 0x32ec06882e10f32 0x26b21dac1990f66 0xed419383a50792))))) (q (q (q (q (w 0x21a465d82a90aea 0xed619e879903d6 0x2ffc2a28aaf1b5d 0x211c1bb88231212) (w 0x2c8421983a5064e 0x21a40cc87b3076a 0xba419e879903d6 0x3c447241eb9976)) (q (w 0xed65ad8300867b 0x32f440dca1f0f49 0x2c845e78b4714de 0x1e640b0807d1666) (w 0x2acc0f58617067a 0xb1a472ccbb05da 0x292c46c894911a2 0x169c15c85d7032e))) (q (q (w 0xa540dd82cd0b06 0x872163c25d04c2 0xb1c0db82b90576 0xcf43ce87630dda) (w 0x202439181d91976 0x5ac10ec8bf03d6 0xd1a163c8090e46 0x21a45108905108e)) (q (w 0x2d0410e816314b6 0x2acc47282c70f4a 0x1e640b0861705da 0x202439181d90332) (w 0x87665d81eb067a 0xb1e4348d491441 0x2d0425b834d1355 0xb340d382b88b4f)))) (q (q (q (w 0x442618a34834f 0x362c3448419101a 0x1e940b582ed1566 0x66410e82c70b4e) (w 0x7ac0ec8cbb0f32 0xb1e404872302c2 0xb1c0ad821b034d 0x7ac19e821d001e)) (q (w 0x201210ec8091976 0x354a163cbe9099e 0x3524463418d831a 0x130e19c88691642) (w 0x219c18d831d1505 0x1e642618cbd068e 0x32ec0f5833d0f5e 0x7ac0b0818d1682))) (q (q (w 0x179430e81d91976 0x178c45a82c70f4a 0xbdc38a85dd0fbe 0x2024391821d0f6e) (w 0x6363d781990f66 0x2c7419a83ab1641 0x17dc1cf86a48987 0x2acc2618823179e)) (q (w 0x185c5a0832905da 0x22d416387a5031a 0x9942ee85e30fbe 0x1c8c10e87b70e2a) (w 0x1e640b082f71012 0x1ecc3d787630dda 0x32ec0f5833d0332 0x173c65d8a1903b2)))))) (q (q (q (q (q (w 0x34d43c1418d9976 0x2fea0ccc4450aee 0x11820f5c31d0a7e 0xe94590421d87e2) (w 0x2e0455942c7863a 0x202438f826305da 0x158465d82c91a56 0x129c44f433d831a)) (q (w 0x207c2a8816302d6 0x17742f0884f0fa6 0x58442882fd0a26 0x202438f82650576) (w 0xb24695818d0ac2 0xbb455944c39976 0xbac26183068b4f 0x6342b087b11976))) (q (q (w 0x2acc04d88368987 0xb2469582bb05da 0x20c465e88090e3e 0xb34635828f097e) (w 0xcf43428cbb0596 0x24722ebc18d0ac2 0x16741768ab313a2 0x1e5c17f88790bba)) (q (w 0x34ac15d875f0dce 0x32ec16786a10592 0x6342b088090e3e 0x1e2c22287d48bef) (w 0xcf434284c30bee 0x28b2261c18d0ac2 0x274424945f78656 0xfdc17e85dd0b3a)))) (q (q (q (w 0xfb455043f784ca 0xfdc2d344938986 0x1a843af86e70f2e 0x202438f84930f16) (w 0x6342b082cf0986 0x32ec1648d2b0576 0x1ac176813a87ef 0xb2424985d715c2)) (q (w 0x1ec451b828f059e 0xb2c1668c6b07ee 0x158419e86851976 0x1ae26183ed031a) (w 0xcf62cf87d31285 0xfde05f80fb05f9 0x351c5ae87bb0f61 0x1c7c1f684050806))) (q (q (w 0x158406882f71012 0x32ec0778ab3031a 0x994460449388ca 0x27243d884c38b3a) (w 0x1e642498cbd0332 0x158406888090e3e 0x32ec0778ab3031a 0xbac6d9419980d6)) (q (w 0x6342b0871f1976 0x16fc1938a6f0f4a 0x25fc3d885a103d6 0x242c69a87c51392) (w 0x1c7c3cc8161197a 0x2acc07880d11012 0x15d465d857701de 0x15840cc878b00d6))))) (q (q (q (q (w 0xff40094493831a 0x3bc1e98ab28b4f 0x202438f82651976 0x169c3d8818d0ac2) (w 0x124c0c685610f32 0x15840cc878b0ffe 0x26c469243d3831a 0x1e2c07880f3002a)) (q (w 0x13d43d683770332 0x1ac65d857707a6 0xe1a0ccc18d0ac2 0x541ca876f066e) (w 0x21a465d80f101e6 0x11143c5842b0f32 0x6660c685610332 0x2419d833714fd))) (q (q (w 0x11145e843378016 0xf4e411818d0ac2 0xcde43483370715 0x35c412d86450d09) (w 0x4ec3d2816b117e 0x13c00f8b61060e 0x1e641768ab3066e 0xbdc404871f1976)) (q (w 0x1144222844d0332 0xcde1e9818d0ac2 0x1a1415c88a7018d 0x228c6b8819704b6) (w 0x2acc09d809b1292 0x13c00f804d060e 0x111417b806b1976 0x1bdc0c6856108a2)))) (q (q (q (w 0x1c7c1e98337197a 0x1ac0cc8a0d1012 0x6342b0879910d2 0x29bc40d8ab2866f) (w 0x58413287b105da 0x1e6443488090e3e 0x6342b08cbb197a 0x26c45143d3860e)) (q (w 0x202438f8ab30927 0xf4c0c68561197a 0xf4e65d82ed05d6 0x1e641e9888b10d1) (w 0xae43848ab287a7 0x1ac65d8075015e 0x22ac55945a78112 0x5ac2d380150092))) (q (q (w 0xbac1838b510f4a 0x1c7c65d81610112 0xf4c19b81991012 0x522d3c18d0ac2) (w 0xcdc0cc8ae5070a 0x1e64434833307a6 0xe162d3818d0ac2 0x1ec453788d50f49)) (q (w 0x167430c846107e2 0xbb4559809b14be 0xe1465e8839060e 0x202438f8cbb02c2) (w 0x1e2c3cc88690872 0xe160c68561088a 0x1eb46668c25036d 0x2f3c03e83930572))))))) (q (q (q (q (q (q (w 0x208c222878b001e 0x1ac0cc838505d6 0xf4e65d818d0ac2 0xc042ab82650f61) (w 0x177428187dd0ad2 0x22c3ef8b590d0a 0x5ac19681e10112 0xe4c3d68a3f0f4a)) (q (w 0xbb40cb8b651566 0x1c7c0b082b9034e 0x1e2c3cc8869089a 0xbac1838823088a) (w 0x1ac4048199070a 0xcdc1e980151976 0x1ec21c2c18d0ac2 0x8ac28085a782e2))) (q (q (w 0x5ac0ad8b2517ba 0x21a40b08a5b0f4a 0x86c0ab817f0f32 0x1c7c11e868507a6) (w 0xbb4559838503fe 0x202419b82eb060e 0x6342b08cbb00d6 0x8f40fe85a6847b)) (q (w 0x58452d87a502d6 0xc1c3cc88690e3e 0x56c5928bdd03fe 0xe1410d815702fe) (w 0x202419b82eb07a6 0x32ec0c6856100d6 0xae41758a6283fb 0x8f403e883e847b)))) (q (q (q (w 0x7f42bb84310866 0x20240358cbb0332 0x1ac170874c80d7 0x1ae0c685611976) (w 0x1d320c6c4850395 0x1cb20ccc7270aca 0x111423341cb9a3a 0xfc40e541fd825a)) (q (w 0x19520e5c54700de 0x1f8c2a743378a5a 0x149c296853519a2 0x1ac0468a13073e) (w 0xe1617482f119a6 0x111449a8a0711f1 0x369467b83e71266 0x214432d82bb0b4a))) (q (q (w 0x14b429a8cd10a9e 0xeb41d384810a4e 0x6641c2806f1676 0x342c1788cd300d6) (w 0x31d21e9c25b05d2 0x52c19f833910d2 0x31543dc848108e6 0x1ac59d83ad15ee)) (q (w 0x2adc25b886888cf 0x319c4468c8508e6 0x119c68788810a6a 0x1ac17183d307da) (w 0x2346dd43d385d2 0x12e4169892300de 0x11cc4348ab5157e 0x14d445883ed06a2))))) (q (q (q (q (w 0x1ac43a8c5d1102 0xba468582f119a6 0x9cc1c2408d87a6 0x342c1208d0f070b) (w 0x234171819919a2 0xfb419b450185d2 0xeb423383378a4e 0xb8c0cc82730a02)) (q (w 0x342c035808d19a2 0xaec503408d85d2 0x214443488f9064e 0x11cc293852d14a2) (w 0x2cec1d683a70902 0x234035838500de 0xba4685827305ee 0xfb42338d0e80df))) (q (q (w 0xb8c0cc438585d2 0xba4668838500de 0x317466b888080df 0x1ac1e9808d00de) (w 0x9640448dba80df 0x21a455a83270932 0x104420c84730482 0x14d4458887107da)) (q (w 0xa0443a8c5d1102 0xba41788cd300d6 0xea4293408d80de 0xe7c4cf43858a76) (w 0x152a280ccd307a7 0x1404293852d0fc6 0x23466882f119a6 0x1406253806b05d2)))) (q (q (q (w 0x72a2d3c41508c9 0x14042ebc3ed1542 0xb8c04480ad0ed6 0x3344037849904b2) (w 0x126623982e9011a 0x58c280c885060d 0xaec40183470946 0xb54217851b0aea)) (q (w 0x11cc035800906c2 0xd1e0cc848110d2 0x2f7c0a58c1d04b1 0xaec280461788e6) (w 0x96455e81630aee 0xd1c30b80a10766 0x21a424c806f05de 0x1ac1c28481064e))) (q (q (w 0x28617482e30332 0x126c1ca89951985 0xbc423982ef1a3e 0x72c42f434785d2) (w 0x2b4194811b0482 0xd1c12c84a30112 0x126466882f119a6 0x234174806f05c6)) (q (w 0x11142d3434788e6 0x1bc05083470933 0xaec2968b308143 0xc9c27c857713d6) (w 0xd1e24c84450902 0x21a424dcb130a0d 0x140624084f7121e 0x168c42880731a51)))))) (q (q (q (q (q (w 0x146c15d82dd1642 0x13e42b885770a5a 0x13e62408869064e 0xd1c1f684670395) (w 0x66413e8275196e 0xe14050825b04f2 0x1bc0468cd100d6 0x10e4560446785d2)) (q (w 0x1404233852d1246 0x347c27c831b08e6 0x9f413a8cb7068e 0x96c03782790332) (w 0x23466883850142 0x169e03582e905e2 0x263428d8dcb0861 0x169c3f284391246))) (q (q (w 0xd1c68f84f90636 0x334412d82790332 0x119c1788cd3011a 0x9f413a8cb70a02) (w 0xe1423980a100de 0x3142050c06b05d2 0x17843e98b131872 0x96c13e8cb70602)) (q (w 0x14942968c0d00de 0xb8c0cc806b0142 0xf5a13ac2e9011a 0x184c31988bf10fe) (w 0x1b3c12c85eb02c6 0x1ea4394873104ea 0x33441788cd3088a 0xb8c0cc852b073e)))) (q (q (q (w 0xcac1778307011a 0x28459d824119ea 0x118213ac2e900d6 0x186408c83830c9e) (w 0x183c43085a50bfe 0x347c0e583d70c26 0x334467a832b04ea 0x2cec120852b073e)) (q (w 0x234171806b0142 0x9d617482f119a6 0x17fc08c8a290705 0xf5c309860f0b4a) (w 0x1f9412d8b0484f3 0xf3e21c8451079e 0x119e17483951a3d 0x152c19484a70939))) (q (q (w 0x17ac32d89b904f2 0x1ea436787290e62 0x334c13a8467088a 0x14942968cd105e2) (w 0x2cec120852b073e 0xb8c0cc806b0142 0xbbc18382e9011a 0x211a233c08904eb)) (q (w 0x332c232898b1956 0x13dc677449d888a 0x140612d865489f3 0x5140be81750051) (w 0x330c17782591006 0x284151808908ce 0x14b428082e900d6 0x330c24e81cb0332))))) (q (q (q (q (w 0xa8c292848708ce 0x2cec66882f100de 0x234171806b0142 0x347c0e583cf05d2) (w 0x2242338cc3093a 0xa8c668806f05e2 0x14b41748b3b181a 0x1ac0508525090e)) (q (w 0x267a014c08d05c6 0x330c24e817d8396 0x1bc1788cd304ea 0x149424382a319a2) (w 0x2cec120852b073e 0xb8c174806b0142 0x212212cc029011a 0x30e22284650186))) (q (q (w 0xb8c1208cd102fa 0xbc4669802904b2 0xba459d808d00de 0x1ac050852b073e) (w 0x1be1c2806a8053 0x23634985650d41 0x11442bb823d0865 0x148a050c2cf01ca)) (q (w 0xc84229417d8a6a 0x9d60058b3884b3 0x2f2a0f5c32503d5 0xdec69a43cf8646) (w 0x119e44d8c7488a7 0xb1a24ec00f1025 0x31cc26442c7864a 0x140618d8d76864b)))) (q (q (q (w 0x355a122c1590489 0x56408145a78646 0x150e0af85428207 0x1efa207c417081d) (w 0x1c6c22c46178012 0x193e1bd8dba8c8b 0x19ba042c3f90109 0xc7c087466f8a8e)) (q (w 0xc8e1918500821f 0x472280c4030a71 0x101462a411d82b2 0x1bb646a83068a73) (w 0x12342558393065d 0x16bc1d18067049a 0xc6436f86370c0e 0x118421e83b70be2))) (q (q (w 0xe8e4a48306865f 0xaec15c81971291 0xcac3524607906e 0xef403082288c6f) (w 0x237c05f82490446 0x16641fa808f04d2 0x218432986130ba6 0x20ac1f88d268453)) (q (w 0x12e423943bd8ea6 0x15d44d18d1e8e13 0x153c296871592ce 0x2d8c1bc810c8e9b) (w 0x43606e84510252 0x11a40268cc71a3d 0x3742288129024e 0x55405282f705be))))))))) (q (q (q (q (q (q (q (q (w 0x4360aa810c86f3 0xd34015804d198d 0x2944248d1f0836 0x29406480590316) (w 0x18743a6402b80de 0x23ac2f085e50fa6 0x21c015812d0396 0x2c17b8379021a)) (q (w 0x3364668826500de 0xe7427c402b8052 0x21c06586c9008a 0x2409681291a3e) (w 0x1160ec80a50016 0x21c22881d51699 0x2940058045018e 0x118421c8570808b))) (q (q (w 0xfb42a78d1f0a5a 0x32c3e9861d025a 0x21c2f085e5018e 0xaec16e81d305fa) (w 0x7e4681854e809b 0x2d3202cc0cb07da 0x1f4c02c80870252 0x1140e783010bc2)) (q (w 0x32dc02682f3060e 0xbdc1ea802b0526 0x99403780a50016 0xa41768cd919a2) (w 0x1161ce8cee8057 0x1361f681fd0395 0x330a02cc12d1091 0x2b741c98cf51686)))) (q (q (q (w 0x256467780591a3e 0x33641328869064e 0x1ac29e815f0052 0x8e409080c68193) (w 0x14f42ba84330466 0x2ae438a410d80d6 0x18e41b6810d0ade 0xbdc02680a50012)) (q (w 0xc6c035853d07aa 0x11145608d1e821b 0x1ac29e85710872 0x13401580c9021a) (w 0xf54668806f04ca 0xbdc176802919b2 0xe4c6b28cc28057 0x2712026c00b0012))) (q (q (w 0x32629a8acd0832 0x11cc064804d19dd 0x21dc29a85271102 0x105c0fe40c980d6) (w 0x4340648d1e821b 0x7ea015c2ed0056 0x271445987150466 0x33bc30c8acd193e)) (q (w 0xfcc507804d10c2 0x35b429a8cd91a16 0x1ac239839f05ee 0x17741f6860a809b) (w 0x111415d82fd08ca 0xe7c0268d1f12ce 0x1ac44085350a4e 0xac6858263011e))))) (q (q (q (q (w 0x13601482ed19b2 0x179c2e285930b51 0xafc32d8731040e 0x250c42882c3058a) (w 0x19c06e852d011a 0x9242188527027a 0xf64427839f0496 0x14342228a1b142e)) (q (w 0x342c131808f00d6 0x343c668802919b2 0xf5401582ed009a 0xfdc06e808c80cf) (w 0x10e42f385990862 0x1b943f2865b073e 0x326131808f1286 0x174c17e82970491))) (q (q (w 0xf6430982290bce 0x3242968527073e 0x334468780671a3e 0x342c0478263009a) (w 0xf54035850d0056 0xae01482ed19b2 0x4a45b18037024d 0xb0c368808d01c6)) (q (w 0x1594398404d857a 0x99450040678f2e 0x159439440c987e2 0x272a090c75f021b) (w 0x153c23083710772 0x17842f287d30c3a 0x1ac286830107e2 0x52a093c12100ce)))) (q (q (q (w 0x17cc2508007005a 0xca4253837119ea 0x15442308163091a 0x1f4c30e824707ae) (w 0x14c4111884f10c2 0x21442ee85e10bca 0x49c0a6804d05fa 0x23c04a809d1a16)) (q (w 0xe7c1d980c90112 0x994090806700d6 0xafc368404d87e2 0x10c406e80e9011a) (w 0x21443f2843908ce 0xfc402685270a5a 0x3344132802b00d6 0x13601482ed19b2))) (q (q (w 0x119c29e80e902a5 0x111403585270862 0x27650d83d8812b 0x1646858d0f011e) (w 0x347c2228095073e 0xf546688265009a 0xac176802919b2 0x179c46180fc809b)) (q (w 0x283c6938613084e 0x96c68f8d0b011e 0x31741f68413151e 0x1aa418d84b7111a) (w 0xe7c1d9814b01da 0x14d443b852708e6 0x1ac015804d1102 0xae176802919b2)))))) (q (q (q (q (q (w 0xb4c2398ab700b9 0x216c03588810a6a 0x9240308914809b 0x196c2cc85d3017e) (w 0x1f942a78371076e 0x334429382690a5a 0x484033806b0a1a 0xfcc0148cd9011e)) (q (w 0x113445e405d873e 0x1ac146804d10ee 0x2560fa804480c3 0xbb401582e70331) (w 0xa7c2e989e88057 0x2e0c50586130452 0x3364035850d00ba 0x151c0158cd30052))) (q (q (w 0x149c4e7857480bb 0x224a06ec3f100d6 0x26c1f880dd0a5a 0xa466c802b19a6) (w 0xc0c12d88491a3e 0x10a421387da824f 0x134094c5271a16 0x49c6688535051a)) (q (w 0x212468f809b00d6 0xa466c802b19a6 0x1340308624824f 0x2e0a030c06b0a6a) (w 0x149c1cf814d901e 0x18466883f100d6 0x33640158cd3024e 0x212468f83d50052)))) (q (q (q (w 0x146c4eb815082a7 0x1cc06341cf8766 0x1b621885a300da 0x73c5c1886319e9) (w 0x330c401806d073e 0xc142838cef0726 0x324416c856d0ad6 0x334c1f8852d00d6)) (q (w 0x32dc0f9804480db 0x14f4036830f012a 0x9a402e406d80d6 0x54c0368d0b00bb) (w 0x49c0308cd107e2 0xa466c88491a3e 0x1b6170802b07aa 0x37204ac3f10fc9))) (q (q (w 0x26c66880950a5a 0xa466c802b19a6 0xb842228d1f0872 0x31e036830d04b6) (w 0x31c29a828d0251 0xac669809b00d6 0x111468f802919b2 0x70c23040c785c2)) (q (w 0x3344093c3f101bb 0x111468f80c700c2 0xac66983d50872 0x18601482e119b2) (w 0x153c0c38003065d 0x118421d83570c0a 0x18642a58b8307b6 0x16743e985870c1a))))) (q (q (q (q (w 0x4c40468a5f0b3e 0x484033806b0a1a 0x3362001c3f10136 0x33441f8802900ba) (w 0x1761708061009a 0xa063c80f07b1 0x5341cf85270a5a 0x1ac1f8805d1a16)) (q (w 0x334c0148cd900da 0x1840268cd10056 0x14b419e400385c2 0x334c035852714be) (w 0x4dc68582690056 0x334403680031a3e 0xb8466c8061009a 0x35c114405d8052))) (q (q (w 0x1741cf896f07b2 0x4d46858d0f011a 0x33440018d1f026e 0x334c04d8061009a) (w 0xa403682e119b2 0xac1ea806b0a1a 0x11144dc809c8007 0x26c1cf80c91a3e)) (q (w 0x3364132802b19a6 0x13600181990052 0x19541ea80030bad 0x99402685270a5a) (w 0x3364001819900d6 0x211c532404d8052 0x327c45e8d1f19de 0x320412d8d0b1942)))) (q (q (q (w 0x186438a82bb05fa 0x34430988610bce 0x14d404d896f07b2 0x74c65b405d80d6) (w 0x12dc5fd8ab50466 0xfb443a888d12d6 0x149c239839f00ba 0x3344440853510ee)) (q (w 0x33646698199009a 0xc015802900d6 0xb341658c4a809b 0xdec5ed82b880bb) (w 0x1742ba8bd70852 0x22344b584730962 0x13403588810a6a 0xbac0cb83a280c3))) (q (q (w 0x1b742ba84290572 0x26c0018753009a 0x184392802b0d8e 0xae2036c02907da) (w 0x10cc1c4856d006a 0x34da064c0f306ce 0xc9c32b86f7003e 0x26c4213835b08ca)) (q (w 0x28404380c90c46 0xea41d987a307aa 0xac001806d0a7a 0x1ac02683ed00c2) (w 0xae407f80868193 0x65c16680cb019a 0xcb46268293119a 0x58c0bc870b10b2))))))) (q (q (q (q (q (q (w 0x1eac2528b410012 0xe7c35283290656 0x1c9404d87530f46 0x3243ba40ff860e) (w 0x14f428d82eb01fe 0x1b1c1d983a900da 0xa403583ed00c2 0x1b602680030056)) (q (w 0xa4363814d0e49 0x326036839f0056 0xa3c07fc05d17f5 0x259c35c41298832) (w 0xbf41fb89650576 0x21842f385990c32 0x27c33683d90c26 0x4a61ea825b0252))) (q (q (w 0x317425c84b701fd 0x1ac4050868d0252 0x134001802b0052 0x18429a806d073e) (w 0x324440847310ee 0xdec5eb40ff80d6 0x17419381298aea 0x54e29a84b9096e)) (q (w 0x474251800902fd 0x20a45ed834d036e 0xdec15c832705d6 0xa42ba8bd70852) (w 0x1841df81530a6a 0x134440887708e6 0x2d5c4f5411d80d6 0xc9c20e80d108ae)))) (q (q (q (w 0x128c04f834d12de 0x47402e818b051e 0xefc07f815318ba 0x14d4030887708e6) (w 0xe7c03680c91102 0xac1ea802900d6 0x1b743a94061809a 0xa4392809b0006)) (q (w 0x184419802b0d8e 0x202c0a2406d80d6 0xc6c2338c9712fe 0x14ac23984a3069a) (w 0x3261a6835100d6 0xbac2308101060d 0x32421c84450f22 0x20cc3d086f10eca))) (q (q (w 0x15da07fc3ed00d6 0x3fc1938869157a 0x1b1c3d1804d00da 0x14ec00187530056) (w 0x1ac03088330a4e 0x1774558857680db 0x2af406889c90b3a 0x1c9401586c70862)) (q (w 0xc9c00187530052 0x1e8c43485270a76 0x47603580611066 0x1ed44bf8445128d) (w 0xc6c03580611066 0x243a0a9c381023a 0xe0418d897f0ad2 0x14ac239852702a6))))) (q (q (q (q (w 0x54e08e806b00c2 0x20cc23288bb100d 0x1ac2958473066a 0xe1c2158606836f) (w 0xcd40db82eb060e 0x1b408e81530eea 0x1d4c026852b08e6 0xa4392809b0006)) (q (w 0x184419802b0d8e 0x280c455406180d6 0x111404a86b880db 0x2af452e411d8872) (w 0x121c29d8327127e 0x54e035804d0a4e 0x25fa0dbc8f70d59 0x54e1c081530636))) (q (q (w 0x1c4436585eb0e1d 0x16943e98a5f128a 0xfc410e86210c36 0x73e2a387c9036e) (w 0x1c5c0eac4930e89 0xc1c0e7811d012a 0x54c21c844505d6 0xa403585270a5a)) (q (w 0x18402680030056 0x2542498716823b 0x1c5c080821c82a7 0x54c23f87110d96) (w 0x26c1de41018926 0x10e42a381010e1e 0x2ae410e4101888a 0x10e408086b10d72)))) (q (q (q (w 0x872080c5cf088a 0xa40804153907a 0x18402680030056 0x40608e84270852) (w 0x1c6438785eb0b9d 0x188404d87110d96 0x6dc1f8821d1a4e 0xac01481010f92)) (q (w 0x1842a3804d0006 0x109c22284290872 0x11943a24101823a 0x26c06383ed07e2) (w 0xe7c03080030926 0x21aa063c101023a 0xf540e7c3ed08ca 0x7ec50d83d683f7))) (q (q (w 0x27f43fe42078a8e 0x34421983770ae2 0x1c740e7898d0232 0xc9c10383290656) (w 0xa4063871b0e1e 0x1842a3800307aa 0x1ac08e83a9073e 0x12ec25140c78202)) (q (w 0x146c02e8923115a 0x240d38b4114c2 0x464068843306da 0xc6c1c0802905d6) (w 0xca4195871d00d6 0x1344c68a1b07ae 0x40408e839f00c2 0xc014870f018e)))))) (q (q (q (q (q (w 0x151c1ea8029039e 0x752063c10100c2 0xc1f6846507e2 0x534063810100c2) (w 0x31e08e839f018e 0x11941758a091315 0x73e02e8574834f 0x318c15881a718b5)) (q (w 0x125c50b886107ae 0x1af41cf8381013a 0x119435c41d58d62 0x1ab40ea83ed07e2) (w 0xc0158029018e 0x40408e8061009a 0x151c13281fa818f 0xe5c0d3872083ab))) (q (q (w 0x9e4195871d0e36 0x2d740ea83950e2e 0xe7c02682650a8e 0x31c0db8101023a) (w 0xa4015800300c2 0xfc423287c8834f 0x167c3068b8307da 0x69c387809b0236)) (q (w 0xe7c08080c7036e 0xc0158029023a 0x262a063c0610a8e 0x8a40688677108e) (w 0x26c3a48b8312de 0x2bac424410187da 0x4041cf842f06b6 0x143422280a108ca)))) (q (q (q (w 0x13414a802b00d6 0x1d24014870f00c2 0x40600180c70e82 0x153c2a58267065d) (w 0x16743e985870c32 0x272408a80170b3e 0x14b434a80d10daa 0x149c5fc843108ce)) (q (w 0x1d1c39f850d073e 0xfc4014870f0136 0xc0268c9700c2 0xa4387814d00d6) (w 0xc080874507e2 0x10e4093411d80c2 0x1840808745023a 0x40600180290e1e))) (q (q (w 0x151c0148a5f10d5 0x15da08ec3d500c2 0x177417e82bb047a 0x404219811d0b3a) (w 0xfb423287c9009a 0x151c01483f10006 0x21ac3e4837d00c2 0xc1ea802908ca)) (q (w 0xfc41f681010a8e 0x263452f411d80c2 0x1c4c636812780c2 0x31c03085470052) (w 0x2a8a0a6c11d0202 0x24742c28c57058a 0x26c436641a7802e 0x211c06887c503ab))))) (q (q (q (q (w 0x325c6a480610202 0xd6c014806b009a 0x9c40d341fb829a 0x2484551898d044a) (w 0x188410e891d18ae 0x1bdc02783070bd6 0x1c4440186cd002e 0xa434887190d96)) (q (w 0x325c08e810100c2 0xc9c02680a100d6 0x53442d806f03f6 0x49e132812680df) (w 0x474080806100de 0x404093806080df 0x262c6da4127823a 0x10bc218835b01a2))) (q (q (w 0x262c6e58846834f 0x69c1cf83d90f2a 0x69e1ea8a1b131a 0x262c1ad8d4903a9) (w 0x1c5c23281a716ba 0x325c037885b024e 0xa4035811d029a 0x151c02680030056)) (q (w 0x2672037c10100c2 0x34e42be82ff0586 0x46404c809301aa 0x1c6436587110236) (w 0x87431085e70b4a 0x18401487170d22 0x114422284390202 0x130c52f806f80de)))) (q (q (q (w 0x1be030810100de 0xb0c111848d0b1d 0xe7c0328533137a 0x149c2d786050c9a) (w 0x14b436f85f1087e 0x15442a783710772 0x184c310865b043a 0x1ab4063806b0a1a)) (q (w 0x6dc35d86b30d62 0xa4015800300de 0x1ac43e7806107e2 0xc030806f036e) (w 0x2baa032c0290056 0x200c2fa89b106b6 0x119464b88490d7a 0x28403286b9088a))) (q (q (w 0x1ac063806f0d6a 0xe02680030056 0x23e41b080730295 0x11cc19c8d6b1642) (w 0x2cec62a87b907ce 0x7443b83a7075a 0xae03580290006 0x352448286150295)) (q (w 0x11cc20487dd10d2 0x33641d68b3b0056 0x7443b8b5d04ca 0x151c03580290006) (w 0xcdc015404d85ee 0xa4001801d075a 0x292a026c04d00d6 0x15b42184065832e)))))))) (q (q (q (w 0x15da050c2a900df 0xe9c16a80c91b52 0x741d6802b10ee 0x31e03580290006) (w 0x20ac3ee8b5d0fc9 0x2840638439089a 0x1342a3887705c2 0x149c296802b07da)) (q (w 0xa4001801d075a 0x142431340c980d6 0x23e42bb835b060a 0x10242268abd1a3e) (w 0x342c25387dd080a 0x167c3e988df0a96 0xeb41738cd30232 0x1f92080c06b07da))) (q (w 0x4040cc411d84d2 0x149c29680c919b2 0x21dc02683ad0056 0x1ac0148003003a) (w 0x9b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15704932439),(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,16712081624),(10,1053922586415644778),(13,15238852613418722279455),(14,14362787926),(20,15704973490),(21,15705243826),(24,16241868914),(30,963873136809541655),(34,131957100331105),(35,133053390495882),(38,128654806818842),(43,113261375897743),(44,15100797081),(46,124807254859944),(47,2028471240184499819158772492877830),(48,128654806810711),(50,94011398545434),(51,15704997989),(52,1121515068297052238),(53,1982698),(54,74961887138102021258993686),(55,134704268812442),(66,2454453846526653377813762602639382),(70,128655343976476),(72,1080977173152276544),(74,4464634536726975143992),(78,544730190538629478712951111702),(79,963870386419859479),(80,134704268812475),(88,8855405529915917942896),(97,15100747927),(98,1288129559589732374),(99,1053963271701749938),(108,9150404801458388541468),(110,3579082729849721643039),(112,16241647730),(115,8855279415932480438384),(117,15772459210),(126,136905506914492),(127,4746621176707562697399620839415839),(129,9187568535829147361433),(130,16241926258),(134,12483125315),(135,118210990121095),(137,238046348001302),(138,3247018808627060531226),(142,36574286124867380446683161),(144,15704997955),(145,132506923163819),(148,1121530463942975676),(161,194621209395299),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,1445722007349723223),(176,16242262243),(179,2089335797133173826439968242941962),(180,247607957310063223079140941863),(182,15369437304),(183,10847144912192706764806),(184,544971292731129894),(187,1058472916629209118),(189,1040455772629491847),(190,136905506963666),(191,819750800968704134),(192,529896371083339982676804763674),(196,9187564043226314096814),(198,130304208887976),(204,128655746875456),(205,2170465435547780508135207559380998),(206,73753441132027985081565363),(208,1693488165703065656),(209,10994736881380184383498),(214,9150512907648506642489),(215,129207784300683),(217,837765199746654346),(218,1053944579064430763),(219,7084369466306188484638),(220,15704998003),(225,194069641224223),(226,1085496717980680366),(228,292766964819157017),(229,70730425552676714456227929),(231,1099003118413635752),(232,136905372786861),(234,7637861873705840361526),(235,16175161513),(242,8707921662516351344815),(245,16711852220),(248,132506923311279),(252,131954281685166),(254,123709554942105),(256,15839207605),(257,1094503917570941109),(263,8892371093803612315831),(267,837769598330101906),(268,8892393598604857933992),(269,1089971177462849682),(270,1585333595798208599),(271,1058470171139063982),(275,931005871429744064899861381174),(276,103669853657478479611355161),(278,14765433011),(282,65289816399338940839149714),(283,75264192533143952200892568),(285,136904768463029),(288,128657223270486),(290,1085496717041303721),(296,833261599850815622),(299,9150548933144977547322),(300,1094506666551681237),(314,1035946125621125267),(316,66494167097619830350069791),(317,16712081601),(322,1121529913448865973),(337,133605830877331),(341,1121529913650462902),(344,131951999180830),(347,9150548930945954291766),(352,157783073046566),(355,14430150810),(360,8412584596254762442891),(362,133605428486346),(380,2398346976348290105366),(387,1425454),(388,132506923311265),(389,963853886832238615),(396,1805998431794724930),(401,1117025214175879373),(402,1117025214578606280),(406,211692274780987414),(408,968389930576674995),(419,562092787735114661804424831032),(420,8486470663288824971407),(421,1035947225669755014),(425,1044953874698936455),(428,1486246156249423882),(442,1117024664016584783),(447,15975344274332178636847),(450,16309199026),(460,188570606731320),(464,188030850195478),(474,292764765796057126),(477,10588822942266880737311),(481,100957481297875221703344138),(483,8265136759850902552728),(485,55617229250801190030196882),(487,134156191015117),(488,1089994267609145423),(489,950307905725521942),(510,1121521666105204940),(519,8929282602947281887385),(527,1117015867454570648),(529,819754099772031030),(538,129207784259723),(543,3689767695691844960284),(549,125359158263965),(551,136905372819687),(553,133056813514957),(554,1026944424931295389),(556,1121521666641625245),(563,128657626120331),(567,1085494518286508233),(569,15705358563),(570,16242229475),(571,136355885244595),(572,1090000867430719627),(574,4206348599445921824812),(577,133606300901530),(585,391848905467682847),(588,15101141145),(589,132506990641325),(590,1053955575052951699),(597,1621357445551800360),(598,36271648864092855810228258),(599,297139463225707137219013656616),(610,1117024664621465768),(611,1080992019110232232),(612,9150670557827942875336),(613,1117024664621220008),(625,12618117929806504124441),(628,269902968788123804504984715298),(631,132506923385005),(637,1080994218401956012),(640,1058469622255919319),(642,1026942225639661710),(647,130568453148416927244681254),(648,136903694680245),(650,7626953570371634206016490371997718),(660,133605831123131),(663,4464630027627306311705),(667,1121529913046376658),(668,1094498418938814599),(673,9187537022175688433817),(674,1117027414004367540),(681,1121528809910419486),(682,31133455808771750302703654),(684,105565599457344),(691,224308023345210),(702,14351864145614343323654),(703,13892698251),(704,14942159955973048975366),(705,14315123789751604543522),(707,3449143),(708,2029367048982220718102),(709,19260629030),(710,3547439),(712,14499591230488700059682),(714,3449113),(715,3514649),(716,3547417),(717,9150675054829426393177),(718,3383583),(721,8117513250619136376978),(722,3547423),(723,1117025214511292585),(724,14794739135668052885538),(725,217710953578554),(726,219909976834106),(728,120960171851915),(729,3186983),(730,3186987),(731,3252579),(732,828746454143238233),(733,3209985700644520189978),(735,3481903),(737,11437274089914821189654),(739,129207180583113),(740,20871389240),(741,247606446115881701997610811420),(742,108202661326189092844003375),(743,1531950),(745,3547447),(746,616566683599825468032627966121),(748,12987624852547017867351),(749,80273610948675),(751,292766413452714010),(755,3547457),(756,132506923581645),(757,130869909619371662761017375),(758,1504313882884890703),(759,3210026235790281293849),(760,1824012830304206914),(761,1837523629186318402),(762,711649014735487006),(763,8117031311027879731231),(765,3383631),(767,3481935),(768,3514703),(772,1035908187906162790),(774,3449175),(776,3514711),(779,932353986195079307),(782,3514721),(783,1080944184179867760),(786,75264635291046463315312792),(788,1116992773347090489),(789,3383655),(790,3449191),(791,3481959),(795,3800421137437027655711),(797,1080967826968477808),(799,3800281511003024515097),(800,1117015863091470423),(802,9187491958689811898422),(803,8892398125847945208020),(805,1801504180029521972),(807,8744679977246288764950),(808,133606502006965),(811,1117015867252736089),(814,1026919683100868776),(815,1441187618846343197),(816,132505983885488),(817,252231819058208793),(818,9150670554529273643208),(819,8966090515553747280019),(820,127007485706375),(823,1035928528602734689),(830,1089987120515678387),(839,1040455772629557383),(844,7600896314770914394139),(845,1121528264315601077),(850,391858252256043039),(853,136354475917432),(870,819735405792378934),(872,837749804301860922),(874,864771402066083904),(876,133605831188693),(877,7600716159789227188321),(880,1008886590141939808),(884,126458200187085),(885,12618505269611430862870),(886,783682963702538262),(887,8560329705972183711912),(889,1116998270905163831),(891,113812943519879),(892,133605428011155),(894,73753330487616531649446095),(895,9150449853946866901047),(896,1089994819244777677),(897,1094493471136932041),(898,8855446079355061403737),(899,74962330098709956113629384),(900,1121524965713928361),(918,9150593984536695742522),(921,12618009843414642122777),(925,8264852966542716223510),(947,767590530032437710360200798258),(949,14362820694),(953,391848905467486233),(955,72846488039973085749190712),(956,1062978719844106413),(957,292766414526562335),(958,1058472921327706319),(962,35738087677983),(970,963870386016215063),(973,9150666050926625734753),(980,35738087710751),(988,133605160050886),(990,2398346975798534291481),(992,1085496717980688557),(993,1026919682631098536),(995,391843957598208031),(996,9150593972441799458873),(997,292766414526472218),(998,783720354011013254),(1000,35737886253082),(1001,3449209),(1003,8892393559568301957176),(1004,207263780757535),(1006,1026940026482163865),(1007,3383599),(1008,113261912268854),(1010,4464634536726975152184),(1011,13872496542763753201752),(1012,2892063),(1013,4464580488031405129753),(1014,1896081971361808440),(1015,36574286196931022469922886),(1016,131951999328286),(1017,292766964282376230),(1018,75264598469623057162395827),(1019,129207381934287),(1020,13893189703),(1021,127008023109834),(1024,13892804747),(1025,14765645963),(1026,1360143716006092842),(1030,136903694655641),(1032,8855301932278463569979),(1034,131953878376506),(1035,131956429242426),(1036,166033168457775),(1038,1094477525801844870),(1039,11437526296992653131814),(1040,20334239770),(1042,157233854013465),(1043,837771247731761298),(1045,121508920557632),(1046,16175161576),(1047,15101075609),(1048,1121523864993988761),(1049,136905506832562),(1050,132506923581642),(1051,35738154688534),(1053,1044962121035997319),(1056,125359426371737),(1057,157234122448925),(1058,125359426871496),(1059,13893214362),(1060,1843360),(1061,544992184123187247),(1062,125906967806108),(1063,3383607),(1064,4464634531777360658488),(1065,292764215704494102),(1066,292764214899187734),(1067,355825057190371354),(1068,252231818252902422),(1069,1876188),(1070,2810143),(1072,3383639),(1074,2547999),(1076,15302631624),(1077,9150593984536427307062),(1078,2892119),(1079,3514655),(1081,1876156),(1082,136905506881720),(1083,16309330098),(1084,436899747295928380),(1085,118761685434515),(1086,7084265876919165763648),(1088,136905506963634),(1089,1094504467595583658),(1090,35738154819622),(1091,35737886384170),(1092,127008023109774),(1094,136905507012824),(1095,355825057190371350),(1096,136355684163789),(1098,1085494517078286505),(1099,113812742463627),(1100,396364600662286358),(1102,8486340029205837258813),(1104,13208413754460270542886),(1105,35737886253078),(1106,123159128227894),(1107,116560246309013),(1108,8966144558747664728211),(1109,25841073643542),(1110,16174620839),(1111,8486340030308973068315),(1112,16711983288),(1113,132505715417264),(1114,3481969),(1115,972895730905047175),(1116,123157517049910),(1118,9187573048774825017497),(1119,35737886384166),(1120,27649384504),(1121,175934544551992),(1122,118211392684167),(1123,1026938926702100680),(1124,136905372827817),(1125,113809588076679),(1126,1116976274834137143),(1127,391843407305424927),(1129,130305953980587),(1131,9150639008432972570679),(1132,35738154819626),(1133,2150183023526277184971203076702218),(1134,120960373448863),(1135,13872496542762075086873),(1136,13208332681418425950255),(1137,9003002005453882687644),(1139,16107962574),(1140,129207784038539),(1141,175929981149239),(1143,13872496541113814548536),(1144,132506923581610),(1145,10589421956753596620825),(1146,134156593750236),(1148,125358420082888),(1149,8597218685024632193230),(1150,118211393175753),(1151,2398346976349900914710),(1152,2066283061724846440470),(1153,131955221332032),(1154,120960708993171),(1155,131953609941046),(1156,15839494325),(1158,13577794533530465607783),(1159,132506990731465),(1161,1117025764334076084),(1163,1062978718233125003),(1164,129206710821018),(1165,8523368657784717525126),(1167,1013428127551529110),(1169,1099010266179010764),(1170,131954280882240),(1171,133605092835482),(1172,1026944424931434711),(1173,129207717478605),(1174,118211594215559),(1175,8412710711340798935190),(1176,113813010899103),(1177,118211594494102),(1178,1026944424662982860),(1179,968389382498336903),(1180,123709823377565),(1182,1121521666642092236),(1183,14094540954),(1188,25841342078998),(1189,18438295717155610424459286),(1191,136905573728361),(1193,15839469781),(1194,2029367053930761338902),(1195,133605160050838),(1196,134156593627341),(1197,15772262554),(1198,1117025764669620397),(1199,133605831123098),(1200,15772278982),(1201,1044962120431968425),(1202,1585320401323089945),(1203,16376406204),(1205,136905573990569),(1206,1080982122230399088),(1208,995348849868660758),(1209,1040449725315375251),(1210,6973675491067398676618),(1212,132506923385002),(1213,1099011915513651410),(1214,1085497268139008167),(1215,1053963273178300620),(1216,20871110678),(1217,252231819058208790),(1218,157784281145373),(1219,927841586380546102),(1220,113647623771502378138214455),(1221,1026944424662892697),(1223,1288061931101593622),(1225,1040449725517127830),(1226,932353986195153054),(1227,15772434637),(1229,129206509478086),(1231,396364601467592726),(1235,9150449805020680085568),(1236,21542199322),(1238,118761685926023),(1240,13893189767),(1241,9150634522432981614804),(1242,131956832059494),(1243,133605831123154),(1245,8486475169637500305608),(1247,23689682970),(1248,136904298954967),(1249,132506721984673),(1250,1121530463808970968),(1251,113261912399926),(1252,1288077325875011610),(1254,13208413754460270772294),(1258,133054732910670),(1260,123157516771382),(1261,136905507045596),(1262,1504258906229694538),(1263,133606502310101),(1264,131956429209654),(1265,29058392086),(1266,129206710657163),(1267,1117025764669882573),(1270,1040450275608510671),(1272,136905372827879),(1273,16309387477),(1274,75264598379541166459986072),(1275,544992735422586936),(1276,132506654736553),(1277,175926222970905),(1281,9150620988537844391975),(1282,129757137608891),(1283,120960038035644),(1284,8892371096001964409006),(1286,14295728282),(1288,1094500068206264470),(1290,544983389170819097),(1291,15201107975181051633720),(1294,1080963972637253686),(1295,463918594066341919),(1296,75264487762133718606119112),(1297,175926223003677),(1298,226507516026905),(1299,13872964974300141355064),(1301,1121526064889823432),(1303,132506923532469),(1304,1117025764334338260),(1305,118211594018951),(1307,1121523315305160857),(1309,1117025764334338265),(1310,1085494518957547718),(1311,1085494518957662409),(1312,8966203116541158547657),(1313,132506990485703),(1314,133606300901577),(1315,133605831139541),(1316,133057082056873),(1317,25841342079002),(1319,3579082729848245289016),(1320,8892371093253520957623),(1321,851282595832750218),(1322,1094492920508293259),(1323,129207381516427),(1324,129207381745803),(1325,127008761258150),(1326,129757137559707),(1327,157236001693727),(1331,1040450275608043655),(1332,1085496717242679497),(1333,132506923507913),(1334,11437508310082001494038),(1336,1089992070465749194),(1337,1090000317541171405),(1338,123709823656093),(1339,1085494518286573769),(1340,123709488177312),(1341,123709823836361),(1342,14765211723),(1344,1085494518957547689),(1347,4464621029226359300121),(1348,1094503917571096746),(1350,1040450275608289415),(1351,1121521666105114777),(1352,132506923630797),(1355,129757137608861),(1356,136904768413877),(1357,129207381745837),(1358,136903963140277),(1359,15772262587),(1360,1843416),(1363,132505916514461),(1366,1103515514134028467),(1370,1121529913717588168),(1371,16376365229),(1373,1288059732078313497),(1374,15906521293),(1375,1121529913180627159),(1377,118211594469399),(1380,1121529911972421813),(1381,9187573055922724569288),(1382,9187573055923261432008),(1383,6715326495144419672203),(1384,1026944424595751069),(1386,1035947225669820618),(1387,129207180632271),(1388,1058472370833637583),(1389,8670987639222433071242),(1390,4464621029226359300152),(1391,118761685901447),(1395,129207784562827),(1396,96722330575308749361905720),(1398,127007486197961),(1399,129208120172751),(1401,120960373383315),(1402,129206508961931),(1404,133604220297363),(1405,1085496718115152076),(1406,3579082729298489442329),(1407,133605831155925),(1408,1058454776297668662),(1409,1094503917571219669),(1410,554655172828305338993608933524),(1413,14765605011),(1414,134155184021661),(1415,396364600662286361),(1416,133605830647955),(1417,14765400237),(1418,131955221282874),(1419,73450582312183234219262006),(1420,1121529913046163637),(1421,7637771786870221488182),(1422,8523422699330979029146),(1423,131956429013022),(1424,125358420066458),(1425,8744752089272260313242),(1428,571996609764109550677863374870),(1429,13556752467),(1430,463924642386927654),(1431,463924642386993199),(1433,98416425255046),(1434,8966135548799832473746),(1435,8486470663288824971398),(1437,133605831139506),(1438,8966135551548611543186),(1439,1040449725315334291),(1440,8523413684433464967302),(1441,127007485845639),(1442,1040450824424702118),(1443,1026938926634582166),(1444,968361341193633816),(1445,1040455773166624934),(1447,8523422700980582056135),(1448,69823804979453883109982342),(1449,129207784562858),(1450,11031603344631304355874),(1454,1116998272919207993),(1455,127008760782983),(1457,13557293213),(1459,1089992620221554834),(1460,8486511180284925698087),(1461,1094500067468443802),(1462,1040450824827379878),(1463,1049465171377447046),(1464,1026944423790117017),(1465,136905372827849),(1466,927847083938684992),(1467,1080987069697228864),(1468,131956428636239),(1469,131956429406320),(1470,1008911877231206464),(1471,1090003065044942945),(1472,292764765795901465),(1473,12617969311018801094687),(1474,1008906379673067574),(1475,1080987068085690422),(1476,1080987069697146934),(1477,1080990361252012111),(1478,1080990369439334479),(1479,8855274911783164182555),(1480,1080966171660509242),(1481,1008893185533534238),(1482,1080987069696950302),(1483,131956429291584),(1484,1080977170870575134),(1485,15101264029),(1486,1089973376486047912),(1487,131953878229050),(1488,1080977172481187894),(1489,113262180704314),(1491,113260301787166),(1492,810742502202261534),(1493,1117025764266959021),(1494,131955221053470),(1495,864790096045736000),(1496,123158187860032),(1497,113262583357504),(1498,8523413693231168536710),(1499,1094503917571063974),(1500,8486466149785069477952),(1501,1094503917638443174),(1503,123159128260666),(1504,16108003425),(1505,133054732320865),(1506,136355548954703),(1507,129207784399021),(1508,123157785206842),(1510,73450730012249808406995078),(1511,1053957775351300234),(1513,1121522216330772632),(1514,13892968587),(1515,136905507045564),(1516,1094492917286953099),(1518,1099010266178748588),(1520,65289927304997658451706002),(1521,1121529912375025817),(1522,8892141388779454971934),(1523,129207381500043),(1524,1657391190910009447),(1526,136905036882101),(1527,126456320385126),(1528,136905372410025),(1529,113260301656094),(1530,1121528813937426601),(1531,1085495066028654622),(1532,120960373448861),(1533,134155721048252),(1536,134156593750204),(1537,1117024664621359272),(1538,1094503917571219657),(1539,74961887183172657987985472),(1540,16309305557),(1542,133605830877365),(1543,15100805277),(1544,1026944424528674976),(1545,7969822201690503487641),(1546,129208120107209),(1547,133053121257526),(1548,1008925627905581208),(1549,837756402579759239),(1551,10335526995),(1552,15772278926),(1553,108202698242195238399959087),(1556,9150666051479267508390),(1557,133055940870240),(1558,136353267253361),(1559,8707921672960638042284),(1560,7932964730244871307328),(1561,8670987639222433144970),(1562,1053967120931905690),(1563,15772278919),(1565,6715326496793754263686),(1566,123159128031262),(1567,1085496717578084539),(1568,16175161520),(1569,131955220676705),(1570,15839535292),(1571,8412728729038313152669),(1573,124806650757288),(1574,1026919682631073959),(1577,134156727894231),(1578,133605160050823),(1579,123615100178952994481725446),(1580,120959836577949),(1582,136905507012792),(1583,5829869268256850755614),(1584,132506721984681),(1585,8486430102296889712670),(1586,113643491624268673533354039),(1588,123709554942109),(1590,9150512902143969075257),(1592,8486430115490425069607),(1593,1974501),(1596,118761685377159),(1597,1080977172749623354),(1598,1121529913650503862),(1599,133605830910133),(1601,1121530463137374361),(1602,16711983320),(1604,65289927304997659861041304),(1605,9150688561780017922200),(1610,49519706133885707933737775932218081319),(1611,133605428256915),(1612,129207381909651),(1613,1040450275608486038),(1614,1080962878159519856),(1615,1121530463808970936),(1618,1085496716705767594),(1619,129758144340138),(1620,132506923409578),(1621,7637789802918334128274),(1622,15101075613),(1623,16174784685),(1624,1121529912375124149),(1625,8892195438572791562396),(1626,1026919682966642856),(1627,1053944579467083944),(1633,128656686399566),(1634,132505983754416),(1635,128656686399585),(1636,124807523311784),(1637,15100780697),(1639,125359426347161),(1640,136355146842232),(1641,128655343992862),(1642,1099010266178789557),(1644,128655344189494),(1645,1058457524204880006),(1646,75264635291042613279785112),(1647,8855473044873370263623),(1648,9150512885652569923662),(1649,9150422813660022513722),(1650,10551929455767118389273),(1651,8670987641971212140682),(1652,9187573048773214306472),(1653,616567590146598210915469172888),(1654,8670987639219748421766),(1655,131957100331120),(1656,3800425643785433899033),(1657,8892389113697733558444),(1658,128658297012326),(1659,74961665925842512922214550),(1660,614091710584567810178229362838),(1661,9150593986187239162008),(1662,564558995374124356240726499467),(1663,1035941171577012321),(1666,129206508961863),(1667,102264782872600),(1668,133053390454808),(1669,128655343943704),(1671,9150639020532969963609),(1672,601709891971126391395910795464),(1673,131953878524016),(1674,133057014612080),(1675,9150666047630171045977),(1676,136351925076083),(1677,136355683713144),(1679,128657894359136),(1680,1094503916496961675),(1681,118761685704851),(1683,7453178213453494149142),(1687,113262180851790),(1688,14094147738),(1689,136354273886236),(1691,554662426678370931948009996436),(1693,74962330125735402235445422),(1694,1085496712611577990),(1695,8892389113697934983342),(1696,7416487435122425118868),(1697,8486466157489234174016),(1698,1085497266461556937),(1700,120960037904523),(1701,129206509101195),(1702,129207381934219),(1703,1396198901371297842),(1704,8412728726839155613899),(1706,3210102802479893921814),(1708,8412728728488423055563),(1709,131955221250102),(1711,1094503367077175502),(1712,7600743172038122463310),(1715,74962256293718157952106630),(1716,131956831207503),(1717,73450766964290252902662348),(1720,35737819144217),(1722,1080987068354125882),(1724,1441288232415461441),(1725,2066283055127776673814),(1726,9150670557278186832060),(1727,123709487841433),(1728,1080987069697179706),(1729,1044962120432033961),(1730,8412728729038178484381),(1732,8855473083357954695207),(1733,292764214899236889),(1734,9187347845696530800698),(1735,544971292730974230),(1737,7600923336363443945494),(1739,102266997989522),(1740,188571546370118),(1741,3800277004654618165270),(1743,69521130654046725679284274),(1747,35738087579677),(1750,1499182),(1752,9187505471138766872729),(1755,1302574),(1756,58035413048530560877863067),(1758,136904298668213),(1759,75264635318065312367788238),(1760,75264635367604908268863694),(1762,8302030234250869194904),(1763,136905372541101),(1764,68916889231292173373718559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c07f8869018d 0x1d4c015887705da 0xeb44198cd105c2 0x1ac0148003003a) (w 0x20cc2938cd10142 0xa4001801d075a 0x13602680a180d6 0x31e5a88b5f1111)) (q (w 0x12d4064c8ad0945 0x1d1407c82fc81ff 0x179c2cc82e1017e 0x196c68f869d0cfe) (w 0x34c4050854f0fca 0x10e4508808907da 0x21dc3ee8431088a 0xac02680d1127e))) (q (q (w 0x741d685270a5a 0x3e603580290006 0xb8466c82691a15 0x20cc3ee80f916ba) (w 0xeb401580a1127e 0x7443b804d01a2 0xa603580290006 0xae25a897d093d)) (q (w 0x14aa026c82103bd 0x1972050c3b1042a 0x220407e89db03a6 0x4060db86c681f3) (w 0x1ed2093c6ff0e19 0x536390874f04ca 0x69e07e81d313b5 0x74e28381910a05)))) (q (q (q (w 0x19ec3ba8ce1150d 0xf2a0fdc76d0ee2 0x14f458642078276 0x8e619583d68447) (w 0x207c132884f142d 0x10cc5b38436847b 0x13740c684e48527 0xaa653d8324831b)) (q (w 0xaf607680e90da9 0x1afa169ccdf0ee1 0xb7a16cc71d0136 0xbde1198b9d0516) (w 0x2e72181cc170e19 0xc160af815902ba 0xe40e3804705bd 0x256c27085771212))) (q (q (w 0x1ac1af84f1089a 0x30ac57d8b90861b 0xc14035830d127a 0x11a187c0310ac6) (w 0x11e035845117ce 0x29c427084f107f9 0x10bc21983bf0072 0x294c270432f86d6)) (q (w 0xd7c2788577066f 0x158c6c6830e867b 0xcbc19e43578062 0xd5c615432f889a) (w 0xc3c172832f127a 0xcba187c30500d6 0x171c193830d05ca 0x1ac18789d515ae))))) (q (q (q (q (w 0xb9419e430f860a 0x11344ad830d0072 0x1ac1af84f109c2 0xd3c4b08b7e8073) (w 0x36f45fd8c011856 0x1ac28885570466 0xc362a0830f060a 0xd3c1c9896113a9)) (q (w 0xcf61878aa0865f 0x7ac27982f70ab5 0x1ac1938a2b0a7e 0x11c01c830f060a) (w 0x1ac19e8c2b065e 0x11141e8432f9a2a 0x15dc4ea833d9a2a 0xc345ce84f3038e))) (q (q (w 0x8412841c780d6 0x11d419a855d0946 0x71c1b2838919ce 0xcbc18781ab034a) (w 0xc345ce84f31456 0x696182803900d6 0xc3c19e846507a1 0x13841b289d51a2a)) (q (w 0xc345ce84f3034a 0xe7461541a580d6 0x30aa0d5c577088a 0xc3c68a839d08ca) (w 0x155c2b481aa838f 0xbdc1978d15061e 0x71c02381a502aa 0x696187832f0aba)))) (q (q (q (w 0x6942758b731455 0x69603583050072 0x347c6858afd0481 0x2bec20c84070332) (w 0x9ec222888d04b6 0xc6c21c81a518ba 0x314a0d5c4bd063e 0x21a20e3c8690902)) (q (w 0x6ac13d8451109a 0x5b414682de8357 0x57c0ae8bd310e6 0x11142288869038e) (w 0x31f20b6c5350a8e 0x55c11d84c70406 0x5b60b681a4838f 0x5f4419822b1895))) (q (q (w 0xf5c27f87048407 0x18c431586110c86 0x11b45c6832b091e 0x9dc14380690556) (w 0x25841cf8ce91962 0x12dc1a782030ed6 0x21d44b584a7148a 0xc7c0d28535111a)) (q (w 0x19ec0478d268457 0x2ba2120c7690e26 0x21842f3861908c2 0x23c34142518c26) (w 0x94411c83d90e3a 0x109c120c4290482 0xa1454c8203073e 0x111421c81a502ae)))))) (q (q (q (q (q (w 0x1e46cb420384b6 0x902128c833086e 0xaac26a8251073e 0x80c674827f0516) (w 0x171c3b5862504b6 0x301420c840706a2 0x10e4279822b07da 0xc7c0d285350356)) (q (w 0x80e22284e702da 0x111468f81ab0089 0x11440d28bd70406 0xa2c22882de808b) (w 0x15bc10081a519d2 0x339417886b88407 0x1874230872f0d3a 0xfb42ee85e50b3a))) (q (q (w 0x8ae203876b0826 0x1d3c0cc85c716e9 0x96c11582fd15d2 0x293c33f422b8826) (w 0xb5c148822b0cee 0x104c101815505ba 0x6ac21c83ed0832 0x96c15d816d063e)) (q (w 0x80e022856f0402 0x8ae4b0839300d1 0x906343867f1a16 0x123c27f839108f9) (w 0x15944b080690656 0x1cbc68f878d0f12 0x18ac45a861d12ca 0xbf42ee85e30bca)))) (q (q (q (w 0x69444684a70a1a 0x20ac115819884a3 0x10e412082510e9e 0x12dc12d82bb0356) (w 0x33a416b81bb069e 0x15bc100853512d6 0x1dac2228045063e 0x80c446816d148a)) (q (w 0x2584473422b834a 0xa4239819c8483 0x1114120419d834a 0x6ac1158281033a) (w 0x80c446834f096e 0x5b42b782010a6a 0x21d2022c045034a 0x11462e81ab86a2))) (q (q (w 0x2952022c1a502da 0x24f42ae416d86d6 0x80e43683d68403 0x14aa115c29d03c1) (w 0x10c459980730296 0xeb44d6836b07ce 0x1bf4661424185aa 0x317467784b90726)) (q (w 0x105c1478acb1a3e 0x25ac55f84190822 0x69c014822d0cba 0x69429a804510b6) (w 0x10cc6dc884884a3 0x6741bb8ceb05c6 0x12fc25c8a2108e6 0x3f44ed8c5d06a2))))) (q (q (q (q (w 0x8b432e896b157e 0x11442d81a70052 0x67612881a50a6a 0x9fc41386f905bd) (w 0x8b432e819d0516 0x69407e81a70052 0x6020cec04510b6 0x3441cf83d90732)) (q (w 0x2d8c219842f013e 0x9fc16f82ab09aa 0xaec0d3825b0516 0x2a3c1f6815701fa) (w 0x13c44b583fd0ed6 0x69429a89db033a 0x10ba0c0c04510b6 0xd4426a8327077e))) (q (q (w 0x24f40c08c5d19d6 0x216c4b58a8f07fa 0x276c0ce84f10a6a 0x71a0c0c045034a) (w 0x33a4119823b0356 0x216c0ce84eb0302 0x1140d389db01fa 0x317c1f34045834a)) (q (w 0x13045fb4181935a 0xfc462a876a833b 0x158c35741a587da 0x71e15b82268357) (w 0x25aa113c4b71089 0x7fc014423b8a6a 0x13ac4ef824484a3 0x9de11d8ce8848b)))) (q (q (q (w 0x9ee36383f50cd9 0x24d213fc2690cc5 0xdc48d42819522 0xa1656f87fb0716) (w 0x7f2143c00b1799 0x83401441fd9316 0x13cc3bc428b80d6 0x32141198ce8851f)) (q (w 0x8ce07e88750476 0x15da16bc4711621 0x5fa16ec4f5089a 0x79c1d6892d14a2) (w 0x12cc45984a3115a 0x21cc16e83270672 0x79e280846482ff 0x2bea16ec7451056))) (q (q (w 0x171c19342df9122 0x2ac36a42f795ae 0x115449c42fd8146 0x31040eb81f6861b) (w 0xecc0748918861f 0x284218fc74110fa 0xc7a197c7491862 0x117c415433d9762)) (q (w 0xbb4022433d867a 0x11943a283f10ea6 0x17f4306823907da 0x12943a58bb90706) (w 0xecc36a80210046 0x10cc2188355073e 0xcf618f8743067a 0x23d21abc4451761))))))) (q (q (q (q (q (q (w 0x24941ab84310a36 0x2c43e8009067a 0xaf45ec832e867b 0x10ca15ec3ad1466) (w 0xcbe18f803706ae 0x1b541d983570861 0xaf418f833d065e 0xd5c2348bb0857b)) (q (w 0x47e18f82bd023e 0x28ca15ec02312c1 0xaf45d9431f875a 0xcf64158430865f) (w 0x306a13cc82b04f1 0x1c3c21782e9088e 0x34442b811506aa 0x1ac413c839f067a))) (q (q (w 0x4563a2831f0e86 0x4541f6882b08c9 0x1d046a1832f0e8a 0x2edc18f811f057a) (w 0x1b52011c0210046 0x8c698803301be 0x9e61748044822b 0xaf6352870f180e)) (q (w 0xf5435880231a86 0xaf2197c7450912 0x1d1419789610652 0xecc36a8be7088e) (w 0x1ac40118115073e 0x20aa08ac489023e 0x18341eb8045134e 0xba439388430b3e)))) (q (q (q (w 0x258419486a50e1e 0x45434a811f0d62 0xdc2198437073e 0x215c1b78358857b) (w 0x26400385f901ae 0x1cfc06b8d550126 0x1e34a86b10da6 0xba4197c6a50e1d)) (q (w 0x1d046a180070e4e 0xdc21b839f057a 0x47c35884cd005a 0x1e08a848907aa) (w 0x246421883570e81 0x8c00386d50766 0x20ac10e8752800f 0x167430c8439008a))) (q (q (w 0x1c9c02a87f71086 0xcc36a83b301e2 0x8c08a8695000e 0x2eba003c11f0d62) (w 0x7a40b9888309e6 0x14ac5da805b0462 0xecc16b891912f6 0x1d2c23888e90daa)) (q (w 0x47c01183d5000e 0x1d416b8a10800f 0x11c44748b3b0daa 0x1c3a180230e92) (w 0x171c43487f680ab 0x1b5403989570692 0xeb401187490066 0x15602a80070e86))))) (q (q (q (q (w 0x2d7416e83f90fc9 0x149c022852d0ea6 0x2ccc17588a90cee 0x10e402d86d505fa) (w 0x249c2188919006e 0x1d0c1d680551422 0x8c3a4811f000e 0x8e0d38232800f)) (q (w 0x22f443a893d0c49 0x301419340378a6a 0x26c436a40559606 0xba40cc836505c6) (w 0xfc41eb411585c6 0x5ce00f88ca823f 0x17aa094c5350251 0xa6c09f87310e52))) (q (q (w 0x4642c6887903ba 0x7a623086210b4a 0x1e2a0cec3ed033a 0x8c639785650b8e) (w 0x122c136819b09a5 0xf5c2a5854f0126 0x10fc1db83b907b2 0x184c31e865b0736)) (q (w 0x1b3c39a87370bd6 0x1ea4398873d0e52 0xc1c3b583ed0b8e 0x6742e38cd305de) (w 0x7e428184e70462 0xbbc4d8830706aa 0x26cc20d883b032a 0x2c00482e9022a)))) (q (q (q (w 0x60c13c82e3002e 0x1f2a049c27d02ea 0x1ea439741158542 0x454396419b8d72) (w 0xc1c0cd87f103d2 0x1cf43bd86c6822b 0x7742e0861d043a 0x1cf43c286c6833b)) (q (w 0x7a414c86ae8463 0x67411883f110f2 0x8c618f88c483d3 0x1ac11887730ed5) (w 0x342c1788cd304e6 0xb8c174819919a2 0x7a468f423384f2 0x141c5898439088a))) (q (q (w 0x1ac27b82310ed6 0x24c07b820683d3 0xb8c1938353082a 0x6440ac80a90016) (w 0x64441d84731812 0x74c27a823105e2 0xc9c21689b68127 0x1304239820796d6)) (q (w 0x5644d8850913f2 0x32dc04981d309ea 0xc1c178824f03d2 0x824108819905de) (w 0x30dc03580290466 0x15da049c27905c6 0x3340438109020e 0x27cc19383510196)))))) (q (q (q (q (q (w 0x2a44d8835b09f6 0x64c0ac80930016 0xa41048211196e 0x22dc68740cd80d6) (w 0x1f4c2a8810787da 0x342c13983010bc2 0xb8c0cc84a7019a 0xa4108827919a2)) (q (w 0x9e408340cd80d6 0x2b7403580290422 0xb8c0cc8d0b04e6 0x844677827919a2) (w 0x41e049806b0052 0x33d4083827d0329 0x32dc0ba80cd1076 0x1ac01482090422))) (q (q (w 0xb8c17781f8819b 0x21a066c093019a 0x2c0658ab708a2 0x347a054c31d0152) (w 0x96c1a38107873a 0x300c28e831d0152 0x82441d868f0996 0x3340aa827919a2)) (q (w 0x84467782e30332 0x8cc049806b0052 0x26c41ad82068153 0x554262847306a6) (w 0x57404982790152 0x41a054c06b019a 0x33bc4d8835b1316 0x3340ae82330126)))) (q (q (q (w 0x1ac05480290422 0x9cc1fa89f68127 0x24e61b80928153 0x21a46158c150cdd) (w 0xd940a38b0b088a 0x24c03583051a36 0x3082066c2e9008a 0x3a404982ef0f9a)) (q (w 0x84c1d980291232 0x3360498147019a 0x1b442b28b530029 0x15a427040158296) (w 0xecc1b287f70a4e 0x33400a82130052 0x11d2083c09305d2 0xd942728b0b0efa))) (q (q (w 0x54083806b060a 0x561748093019a 0x171c0198c9b0525 0x3361b3800f1842) (w 0x11d406688691005 0xba4035830515ce 0x11dc47140cd802a 0xcc57a80290412)) (q (w 0xb8c217843301c6 0x41e1b382e9008a 0x111468f8aed0cdd 0x1140498cd110d2) (w 0x334083836705d2 0x4540ce4109802a 0x11422284eb0336 0x12c18380490872))))) (q (q (q (q (w 0x1dac1b3803509c2 0xcc0038a110097 0xb8c08381091842 0xce066801505d2) (w 0x57424284dd196d 0xcc0af848102b2 0x5600a82e906ce 0x2462019c369122d)) (q (w 0x30ca066c07700e6 0xd9417480930296 0x12a049c015019a 0x30842e380070e06) (w 0x41c1b280eb10d2 0x12e04982e905c6 0x11d457788010525 0x3340498ae70096))) (q (q (w 0x52025c01506ca 0x56025802904aa 0x2e0a025c3290d49 0x7940d9409387da) (w 0xd7427684ef0a0e 0x12fc5fa40eb994a 0x19fc3f58790820f 0xbac01841098e2e)) (q (w 0x56648c806a822b 0xc20afc45118b1 0x384362403185d2 0xc6018872281c3) (w 0x4143a88d7101c1 0x1aa018c6890062 0x1e7c2328105881e 0xf6a018c4450062)))) (q (q (q (w 0x25e20bac32b07e2 0x30841b28c370f9a 0x1e3c1ce87b31786 0xc603581110062) (w 0x64e1878caf12b9 0x61e0c38549095d 0x13a2018c03101c1 0x234c2bb40e186e6)) (q (w 0xc608a8030832b 0x246208ac2690495 0x66e03580150cfa 0xd941a0804f0719) (w 0x167c30686ea833b 0x6460c8896283cb 0xc920f4c13716e1 0x24aa0fcc31b09ea))) (q (q (w 0x1a0449a899b07be 0x354416a42078cf6 0x19ec2008681108a 0x81e1cb820700d6) (w 0x1a1c19184ed0551 0x1a0449a8403040e 0x8263408844840f 0xb9433b8b5d10a1)) (q (w 0xd8c15381b305de 0x137444182bb051e 0x13c42bb84710a5a 0xfec1f68707079e) (w 0x100c34582070412 0x81e2008681126a 0xa41528aad12cd 0x15840188681108a)))))))) (q (q (q (q (q (q (q (w 0x342c20082070d0a 0xab42bb4207840e 0x8c61708b5c8413 0x2362119c33f0509) (w 0x81c634866b057e 0x93e17686750cee 0x67c3428d211a11 0x19d41798671049e)) (q (w 0x89c446419f85da 0x3b40cf42278046 0x2d244ab8d0881db 0x3b610382ed01da) (w 0x9020cfc20708c9 0x81e1038d0b088a 0x115c22d81391821 0xb840cf80ed0d02))) (q (q (w 0xc209ccd0701db 0x4e60768139040e 0x13ac53589530841 0x81e5db8030833f) (w 0xc2094c1290061 0x2cec018424f8556 0x9e602a824084ab 0x1e243c684a90211)) (q (w 0x1c82084c79116d2 0x1cea13ec687011e 0xa1638b8b690136 0x85c03c807d0861) (w 0xa3e0148445045a 0x3b604f808b01d9 0x4e214cca5f0039 0x111421842a98116)))) (q (q (q (w 0xaf617087368557 0x146416ec52b0061 0x3352182c39f08da 0x1a94359430f8a7a) (w 0x2112191c311062a 0x20cc018433d948a 0x22c41fe85d48683 0xaa6154830a868f)) (q (w 0x1aa185c3fd0a21 0x3c0058029103a 0xa1e143803086a7 0x25521abc3ed07b1) (w 0x50609f8141027a 0xc21acc8830061 0x834018435d875a 0xd8e29e8030841b))) (q (q (w 0xc21b4c5250061 0x149c018436d8a46 0xdce238803086df 0xc21bbc50d0a89) (w 0x14340b04379903a 0xdf628e803082c3 0xc21c6c5210061 0x143410d43918a36)) (q (w 0xe6629a80308437 0xc21cdc53b0061 0xecc01843a38752 0xea61d88030874f) (w 0xc21d6c51f0061 0x85401842118422 0x84e1098030842b 0xc21d8c50d08f1))))) (q (q (q (q (w 0x143423a43b3924e 0xef64af80308773 0xc21e5c9db0061 0x1434518425984b2) (w 0xf5e523803087a3 0xc21faca410061 0x27cc01843f78db2 0x103e3dc80308803)) (q (w 0x29c2208cabf0061 0x2b3401844178a1a 0x10be57c80308837 0x1c1a22ac50d14e5) (w 0x143451d44578a1a 0x11d628689e688e3 0xc223bcaff0061 0x1c0c01844798cce))) (q (q (w 0x11fe294803088fb 0xc2240c6f90061 0x2c640184485967a 0x122e5b58030890f) (w 0x2eaa246cb170061 0x220401844978a1a 0x12be62a8030894b 0x2572258cc530061)) (q (w 0x2f5c01844bb8a1a 0x130e2868912897f 0xc2262cc5d0061 0x2cd401844c79592) (w 0x134e55a80308997 0xc2241c4830061 0x31fc01844e99422 0x13e6522803089db)))) (q (q (q (w 0xc207ec0fd0061 0x303401844fb90ea 0x146663e80308a23 0xc228dc50d0e01) (w 0x325c018451d9512 0x148667c80308a3f 0xc2291c97b0061 0x33ac01845259a22)) (q (w 0x14a62868c2a8a4f 0x34ea151c2a30061 0x1434229452b8a1a 0x14c6286889088a7) (w 0xc2299c50d0b35 0x357c01845359622 0xb5616a80308a77 0xc229ecd6b0061))) (q (q (w 0x5f4018454593ea 0x1526446803082fb 0xc22b7cacb0061 0x22f401845858fea) (w 0x164e5dd80308b1f 0x29222cccaad0061 0x1434081459b8a1a 0x1ae286806a8207)) (q (w 0xc21c2c3850061 0x143414945378a6e 0xe628680388527 0xc20d3c1a70061) (w 0x9dc01845af99d2 0x906120803084ef 0xc2122c2450061 0x3e401842238446)))))) (q (q (q (q (q (w 0xc0e286830281f3 0x11a11dc23b0061 0x69401840478a1a 0x5b60b68030834b) (w 0xc2050c0a10061 0xdc018417f82fe 0xb5e16b8030806f 0xc202ac0550061)) (q (w 0x14340c94007800e 0x14e629c80308327 0xc2082c50d0209 0x255c01840238046) (w 0x1756286867c8b8b 0xb7a0acc50d02b1 0xc7c01842df8a1a 0x66e286819a863f))) (q (q (w 0xc2113c2270061 0x1944018427984f2 0xc3e18780308a1b 0xc219ec33d0061) (w 0x204439c403197c6 0x17f61ae8bce8baf 0xaa2302c4a709fd 0x12b427f4607826e)) (q (w 0x182e4f88ba0895b 0x2e82308c2e10e1d 0x21a42268afb0b8e 0x1c6c494871700d6) (w 0x188e17b89868c2b 0xff4313ca9f00d5 0x13c465346398e36 0xd141c98b008c7b)))) (q (q (q (w 0x296416f86cd0e42 0x1854482871b00d6 0x189c49a464d8c72 0x193638d864d0e2e) (w 0xfb454381f90e41 0x193438e86390e4a 0x1c6c49a84050272 0x2bec03541f98c22)) (q (w 0x1f743398a870e42 0x1c3c39283ed0e36 0x184423a89068c23 0x1c740fc871705c2) (w 0xc0c30a86390c9a 0x11d618d8cfa83f3 0x1f82308cafb1741 0x113420b461585ee))) (q (q (w 0x185420bc32106be 0x185638d81f900d6 0x1c6c18181050079 0xf60fc86150e2e) (w 0x237406881170d59 0x23cc04e839f0862 0xc0c170870f16ba 0x19cc3928445003a)) (q (w 0x1c6c23884531316 0x185438b844507da 0x1aa01ec03d03f2 0x1c5c01e893d082e) (w 0xf60fc871b0c2a 0x4be097812d16b9 0xc320fcc71b199d 0x303a186c71b082a))))) (q (q (q (q (w 0x285435644158256 0xd943fb8b63073e 0x743398725051e 0x27c04e4453888e) (w 0x1c3c5ae8c0f0256 0x114c5fc8cad073e 0x1c9400e82b7088e 0x111c6ac8c58813b)) (q (w 0x114e2808240856f 0x111c15b8303051e 0x29d204ec09d0e36 0x230a15bc1351b0a) (w 0x1ab2238c70f16ba 0x152280c01d161e 0xcac1cf871d1256 0x1c6c00e8501142a))) (q (q (w 0x1406356803d07da 0x140449a835f05a9 0x3362280c03d0e36 0xf4223835d17f2) (w 0xc6c1cf897e8c2b 0x185400e8421142a 0x1c9433985010a76 0x1ab401e84470e26)) (q (w 0xc34280c09d082a 0x1c6c095845918d2 0x116601e8b9a861b 0x2b4408384bd046d) (w 0x333c04e4107999e 0x1404232409d8e36 0x8de22d8c0f0266 0x1404235445b808a)))) (q (q (q (w 0x15ba0fcc1f90c8a 0x41c209840d08c6 0x4d422c871b046e 0x6f42e5410783f2) (w 0x252441b826f04d6 0x111c4e0809f1146 0x1c6404e82eb0dea 0xc3435680f70d96)) (q (w 0x4d4387845b052a 0x271c0fc81330ce6 0x85a04ec1070e42 0x41e1168575054a) (w 0x69c25f81cd1989 0x13e4281413389ee 0x2541ca81ac83f3 0x1d143e487d6846f))) (q (q (w 0x11cc4b086ab046e 0x7e400e8a43121e 0x7cc0e685730a5a 0x10e427b823f0a0e) (w 0x8de0ae8869088a 0x213c0ff82ed0ecd 0xc042ee80031a3e 0x9ae11f87450f92)) (q (w 0x152c31a88190955 0x1f4c3a386d30b22 0x994133825f0b1a 0x87404a86210c36) (w 0xc1c0dd826b07e2 0x22ac4878a02812b 0x1cf417686c70136 0x14b404a87b10aca))))))) (q (q (q (q (q (q (w 0x73418388f10ae6 0x13f40f981ed196a 0x5740aa815b047e 0x141c222843909ee) (w 0x21a427b823f003a 0x21a40fc823702ba 0x13dc24d84f702ba 0x28ac25e850a812b)) (q (w 0x69c25f844d039a 0x25627b815d012a 0x56e0ae8dc710d1 0x56c0aec4f70935) (w 0x56c65784ba82b7 0x290c51e4095812a 0xa0c144801082b7 0x73605586e0834f))) (q (q (w 0x7b60048b4f1681 0x12c20fcc34d1689 0x27343f3846d0a5a 0x103c29e83290e3a) (w 0x29a439086230e36 0x21a4224844d06ba 0x1f4c30c862b0e36 0x1c9421c84610c36)) (q (w 0x14d403a84e8846f 0x1f9212fc48504aa 0x24d439287170462 0x14b41f687dd07fa) (w 0x11cc38d825f0962 0xd742188439127e 0xe5422287168463 0xc9c118847d0e26)))) (q (q (q (w 0xd741de8431127e 0x24fa118c71b08e6 0x24d42218abd0412 0x12c2104c25506ba) (w 0x1c6c12f82550b32 0x1b344f2823084cf 0x24fc1fe84af0a7a 0x97c12a821506ba)) (q (w 0x22408b426b8e36 0x1134310892f0b4a 0xfb4104871708c2 0x3bc24686ad095e) (w 0x1c6c12f835d01e6 0x8dc11840ef8872 0x24b401383ed0942 0x1c6c2748483095e))) (q (q (w 0xfdc13584450e2e 0x7b4118402786ba 0x9c36682eb13ca 0x95410a835d127e) (w 0x9e1fb871b04be 0x99c01380d101dd 0x10944f88a1c804f 0x11c42bb40ef88be)) (q (w 0x45c2ce85dd140a 0x2ac07787170806 0x11cc1a283eb0112 0x2af41ad835f0e26) (w 0xb54013831b0642 0x1ab4257843101a2 0x25fa077c35d11ba 0x18420f6c3730cd2))))) (q (q (q (q (w 0x9c0f6847306ca 0x1c5c1ae831f05aa 0x12bc38d80ef126a 0x8c642b871281df) (w 0xff41c984c90e41 0x14941af84d50e2e 0xcec1a2871308e6 0xd7438d83eb126e)) (q (w 0x8de25782d5004e 0x1c6c1b2835f0c21 0x27438b84af05aa 0x3bc059800b0b46) (w 0x11d2133c35d046e 0x7b43348abd0c16 0x27438b826708e6 0x8dc05580b30b46))) (q (q (w 0x2c18f84af01de 0x8c2077c35d004e 0xd341e4832706b6 0xfac2e2836f0652) (w 0x3a403980790d5a 0x34401d80ef0d9a 0x1c6c16a843106aa 0x24a44ec40ef86ba)) (q (w 0x7b638980ef0e36 0x52c04480af0189 0x9c215836709d2 0x1c5c23086210b4a) (w 0x10e41f6871b1252 0x31618f81ed01de 0x4640a580e90d59 0x3141d980d11002)))) (q (q (q (w 0x16940138505063e 0x24a438b84610c42 0x3bc21c83ed0e36 0x2c6c48c40c583da) (w 0x9c1ae89ed08e6 0x7b606285c5095e 0x3bc222882d170d 0x9c1b988fb0e26)) (q (w 0x7b61ae80c503da 0x9c239833910d1 0x3bc38d80c5081e 0x56c193402783da) (w 0xdcc2f484eb0802 0x4dc6d3870e818b 0x44404f871b1082 0x1c3404e8691004e))) (q (q (w 0x1aa077c3950e2e 0x99417d413785ee 0x7b6222885a82b7 0x68a0a9c15302b5) (w 0x31cc5e04231837e 0x8dc0f68786846f 0x1dc0b980bc83db 0x46c3604237802a)) (q (w 0x9ae599802884cf 0x8dc1f1838b003e 0x8dc1f1896084df 0xf8c30b426f84de) (w 0x9bc44b823704de 0xbc411bc23707c6 0x1dc0b980ba84df 0x5ac42a40bb84de)))))) (q (q (q (q (q (w 0xbcc3668609060e 0x224618891b1692 0x8dc059826f00ee 0xb9c05d836707c2) (w 0xd9c13540bb846e 0x8dc05d8365014a 0x8dc0928388814b 0x8b410b40a5814a)) (q (w 0x38c21b40bb8052 0x239a092c0a506ce 0x2405c80bd080a 0xb4211bc12505c6) (w 0x6d401f426b83da 0x239a01fcbe706c2 0x49411b813108d6 0x6d617180090172))) (q (q (w 0xc9c4dd83c5019d 0xfa067c1ed0fba 0x10c02b866101c6 0x318425a84c1019e) (w 0x55414481f505c2 0x42a01fc2e50262 0x1f74021805781c6 0x440f680831826)) (q (w 0x9ac0988cfd03e6 0x10402b401183da 0x9ac00880c1034e 0x4c409281b5007e) (w 0xb8c00480bd0172 0x7b4193401183da 0x1060f687dc807f 0x24d2021c1ed10d1)))) (q (q (q (w 0x7b4463405783da 0x3060f6893c8107 0x32067c1ed1315 0x7b41fe400d83da) (w 0x42e0f68a2081c7 0x1042092c1ed15f5 0x7b420d413183da 0x6d60f6844a834f)) (q (w 0x2a3a11bc1ed08ad 0x7b45a3426b83da 0xa0e0f6865c84df 0x23e2144c1ed0915) (w 0x7b459042d183da 0xc360f68b1c85f7 0x134a193c1ed125d 0x7b4274433b83da))) (q (q (w 0xd6e0f687c2869b 0x19921b0c1ed0a49 0x7b46a8438983da 0xf860f6853c878b) (w 0x311a1fbc1ed1089 0x7b46d843fd83da 0x10360f68bfa880b 0x163a208c1ed1b91)) (q (w 0x7b4626441383da 0x7f60f681fc8837 0x9da212c1ed0b5d 0x7b407c427783da) (w 0x8060f6820081f3 0xda140c1ed0501 0x7b402a403783da 0x4160f6810480ab))))) (q (q (q (q (w 0xb7a17bc1ed05ed 0x7b411342df83da 0xcf60f6833c844f 0x7a213cc1ed04f1) (w 0x7b418541e983da 0xade0f682b68617 0x82212fc1ed04bd 0x7b4494420983da)) (q (w 0x3160f680c4888f 0x45209bc1ed026d 0x17c05f4115811e 0x2f94620405f86e2) (w 0x11843f88439145e 0x1a943ab41ed87e2 0x1d5c04d83a08897 0x1166170810c88af))) (q (q (w 0x133422dc2eb0241 0x223c121830088c7 0x16342f3873f03be 0xc4435983830c06) (w 0xc1c09082ed0626 0x1164266875508c6 0x283418680c88487 0xa0c15982a5096a)) (q (w 0x484014828b012a 0x1d5a064c243099a 0x38c119411f823e 0x11662b6836e8487) (w 0x1cfa231c2f30d65 0x167417285dd1446 0x1a5c17587291086 0x11d6172873e88e3)))) (q (q (q (w 0x31040f1804706b1 0x3243af82eb09d6 0x25467941e388e2 0x78c064875f06e6) (w 0x112a238c563052a 0xc5418883650ff6 0x9e2241c0c90ebe 0x17a4258803f079a)) (q (w 0xd6a13cc37307ea 0x23c40158043145e 0x862015c4eb147e 0x166c625415782ae) (w 0x254275802b02ae 0x1ca40f182e104f2 0xae064875f08e2 0x17fc1c184830ea9))) (q (q (w 0x1d5c04d83a10c1e 0xae18983110056 0xac0abc2ed0d65 0xdcc04a8c2e83c7) (w 0x3243af82f303c6 0x1d7c275802b0d66 0x1ca2064c5630192 0xac35980c905da)) (q (w 0x1fdc47e81b48057 0xc8a064c35d06ca 0x20b20f1c75705e6 0x1cc1934219894e) (w 0x1fdc40080eb01ea 0x3261ae80c91232 0x1544075c0450ec9 0x23ec31583ed0ca6))))))))) (q (q (q (q (q (q (q (q (w 0xd74064882d091e 0x78c17982eb0432 0xac3ae83170622 0xbac39440c98ac6) (w 0x8ac39440c98192 0x1d5c04d815683c7 0x139417b83b90b8a 0x1d540cb8365194a)) (q (w 0x1804189838303c2 0x78c12580890c62 0x18cc2c685d3048e 0x5ac1888317092a) (w 0xac3ae80c90df6 0xc4418b8b2e8193 0xbac015875d0df6 0x11d413280ea82af))) (q (q (w 0xe0a064c1570192 0xc92075c3130622 0x1d541b283871486 0x180402284eb01d6) (w 0x1bec0b584950c62 0xc5c18881570192 0x116c064c02b0eba 0x1d94132873e81d7)) (q (w 0x130428484c503ea 0x74c23f84f5007e 0x254123828304b6 0x174c014828b03fe) (w 0x5ac2b084950c66 0x11cc07586fb021a 0xac3ae80c90ebe 0x259a015c3170622)))) (q (q (q (w 0x3263ac84450b32 0xe4c3aa8521023d 0x1d943b083150622 0x218412480890192) (w 0x23040ff802b109e 0x32639f854704ca 0x13142a4826b0521 0x10342268155096e)) (q (w 0x1d941cc858517ba 0xa94145823f0192 0x326015802900d6 0x96c27f8399129d) (w 0x207c12384cf0eca 0x16342e98643100a 0x5ac24a86330c56 0xc5c18880c90eba))) (q (q (w 0x1ac01587610e7e 0x326266802903fe 0x2382075c16b02e1 0x1d5208fc3170622) (w 0x360c26241558466 0x9dc1a084b907be 0xb3416582a5084a 0x189c09b823282af)) (q (w 0xe0c08f87550eba 0xc4c18885ff0c5e 0x177443084570bc6 0x2bbc3ae41d38602) (w 0xe0c22b811f0eaa 0x17742fd88610c56 0xc4417686b30602 0x7863b282650626))))) (q (q (q (q (w 0xc441c1815508ad 0x1d7443085fb0626 0x38a0aac62b023e 0x21840aa8457153e) (w 0x25841c9875482ab 0xfc1a784990eb2 0x7ac22586271062 0x27ec12d82bb0cf2)) (q (w 0xc5418881d305fe 0x5542ee802b0ec2 0xbb439f86b30df6 0x3243af873f03c2) (w 0x10b428e41558df6 0xdcc15982b505ba 0x2241a6875683a7 0x30843aa888f0d4a))) (q (q (w 0xc54189831103a6 0x16c19f875683a7 0x23a45af86a51682 0x8fc18a831103a6) (w 0x3243af83730d66 0x16e17681550df6 0x97413081bd11b5 0x1634402830105fe)) (q (w 0x1d7408f86330bce 0x1436b875b00b6 0x1bec064873f052a 0xac1cb8760800b) (w 0x16170800480b7 0x1ca2064c3970ea9 0x74e00281558ac6 0x1d740f0c373043d)))) (q (q (q (w 0x4340e9811f0ebe 0x16c3aa80050df6 0xb5208fc60f0c5e 0x16c3aa844506ca) (w 0x14086875f03a6 0x23c02c867883c7 0x47c0f187570742 0xac1ce876083c7)) (q (w 0x11f20f1c1e30eb2 0xd741b282d10b8e 0x47c3af84570433 0x78c359810d03a6) (w 0x16002805b0eaa 0x246406681b51955 0xd742e2847d0482 0x16e00282eb0222))) (q (q (w 0x484086c2eb0009 0x1d6202dc05b023f 0x1fbc3b28403073a 0xc4403c836f0a5a) (w 0xac3b0875d062e 0x24641d4805b07da 0x176a090c11f0752 0xd7455e8033033a)) (q (w 0x16c08f82f70242 0xce0028463000a 0x1d5c19182f30009 0x4340aa40338066) (w 0x1d84064803300b7 0x2a843ac40338056 0xe9c48c40c98726 0x1d540bd85db05ae)))))) (q (q (q (q (q (w 0x6bc4cb80550192 0x14015876106e6 0x16019805b023e 0xae00282ef0e21) (w 0x1cfa019c35f15b5 0x1438882e30f52 0xba4394802b0df6 0x1438882f10d66)) (q (w 0x11145358464800b 0x16e224810a8057 0x1192064c3f708c9 0x154232410d8182) (w 0xf2422e8578823f 0x16cc2da8c948243 0x6f413682710b06 0x77418082ff03be))) (q (q (w 0x15da0aac7310d9e 0xbfc15d890f0086 0x16fc2ee815482f7 0x346408c85a10b3a) (w 0x158c2b080450ab2 0xbbc18382e3047e 0x29b42a641558912 0x1320cec7d30b0e)) (q (w 0x98c42c404d82d6 0x26b40878082835f 0x74e31e806a8107 0xea41f58333050d) (w 0x8ae1b283b283c7 0x90629387090989 0xdcc2c981a106d1 0x92c0ff81630052)))) (q (q (q (w 0x6862c387d30492 0xd140a4803b05a1 0xd3449983eb00f2 0x15201dc02906ba) (w 0x1561b985c5132e 0xd741f5403b8076 0xba43904247868a 0xc4646983d084f3)) (q (w 0xc4e051840b10f5 0xf5413e87051a4d 0x8743c6427d8f1a 0x1e3218ac439088a) (w 0x2e3c17c4317888a 0x1ed40b682730bae 0xba43a786c3008a 0xb8c05a80b10112))) (q (q (w 0x344a056c0ad0d0e 0x2b605680b185d2 0x1ac014821119dd 0x11dc26a8400816b) (w 0x24cc168835f007e 0x2b4174896d0b8a 0x1382056c0b1016a 0x5645bd40b19646)) (q (w 0x187c078816d8556 0xdac058421193ca 0x187c0d880f314b2 0x2792058c211075e) (w 0x3c4115421186ba 0x9ce05882110c3e 0x36240d782e10e9d 0x1b0c1758687060e))))) (q (q (q (q (w 0xa1c04480af0146 0xdcc108861f04e6 0x1c84058835d05ba 0xd1410340ad815a) (w 0x6be1aa83828163 0x224108c5c90491 0xc8e442874e84e7 0x2c612380250161)) (q (w 0x187a123c2ed0d85 0x1d3a193c0f101e6 0x1b0c06882e30bbe 0x1a8c078873901d2) (w 0x3c468940df81be 0xa1c61084728667 0xe7603c807304aa 0xc543fb85f70ee1))) (q (q (w 0x78c1b282d0862b 0x1ed418a8781050e 0x167430c8029008a 0x1e403980d10232) (w 0x3a436180f100f6 0xccc06f87210f4e 0xccc16b802880e7 0x1e32039c07300f2)) (q (w 0x101c22387b5023a 0x1b0a03dc43907da 0xf943b88329111e 0xf3401f807b08f2) (w 0x1d4343836f0a5a 0xd3404480af0146 0x10c421b8355127e 0x176203dc3a700e6)))) (q (q (q (w 0x1cc21884390386 0x1e343c086c3074e 0xe9c03982ab00f6 0x54c69885d681bf) (w 0xb9c3da87210e9e 0xe9c03984310872 0x1ec3c680df0f02 0x10c422280450e42)) (q (w 0xa203dc3a700e6 0x11143c6879b06e6 0xa8c218800b0682 0xe9c03d821300e6) (w 0xb8415d832280f7 0x136c1838d890572 0xb7417482eb06e6 0x10dc03d800b06f2))) (q (q (w 0xd4c0078073074e 0xaac5bc407b80f6 0x3a6689807a81bf 0x3a4105819b00f5) (w 0x37c3b840e980e6 0x37e039807d01d2 0x3a603d807302d9 0x223c1948b4105a5)) (q (w 0x15c41aa877109aa 0x1cc00584331932 0x63208ec7210136 0x155c08184b70772) (w 0x349c1f68d17101a 0xc5c3c0845f04fa 0x1c8404d811d084e 0xfc17682e90d86))))))) (q (q (q (q (q (q (w 0x3a41d783ab0f02 0xd4c039895b05d6 0x16e44cf411d80f6 0x1e04038839f0136) (w 0x1dc17986c3075e 0xfb4232870480e3 0x1f1a03bc781133e 0x1dc038816d84b6)) (q (w 0xbcc361809b073e 0x1a92038c3af0f02 0x1c421380778ff2 0x1b0c1d78781073e) (w 0x1ec39c820505e6 0x1c617582ef0e42 0x2c0298c210051 0xbb4038807d001e))) (q (q (w 0x12e025896080e3 0x56403d80711a25 0x345a038c07b00e6 0x136c25b8433088a) (w 0x105c5da84a3007e 0xd4c0b18d890652 0xeac196899f0d4a 0x1e0404d80e9073e)) (q (w 0x2c174872100f6 0xbb436182b9032e 0x1cc06f82eb060e 0x2b45e740e980e2) (w 0x2c06f80e9075e 0x1c60388073001e 0x1cc038806f0239 0x1a1c0e4827880df)))) (q (q (q (w 0x1b0c20b803f0206 0xddc3a78c9d05da 0x47416482cd0596 0x1c415d807b06a6) (w 0x344c03783ab075e 0x2bc02a406f80f6 0x1ce0b5811480e3 0x11a203dc14d1145)) (q (w 0xf9a056c46b07fa 0x142c040af8146 0x3a6002843e81bf 0x17c208ec0050631) (w 0x142f9418d800a 0x70e002857c8337 0x315a0b3c00502cd 0x140b441c9800a))) (q (q (w 0x78e00285ea82d3 0x6a042c0050109 0x140c3401b800a 0x16002805e830f) (w 0x25c202fc3270699 0xd741a684310112 0x1182102c4af07da 0x165430c80bf01f6)) (q (w 0x1ef455d859f0b3a 0x310a07dc2630116 0x3ec34380ab126e 0x81406880e50d46) (w 0xfb43c682e10e9e 0xd741748721095e 0xd9c62140fb848e 0x3ec193861f086e))))) (q (q (q (q (w 0x3ee037835d0f1a 0x11f4194888f0ee1 0xd5422383f707ca 0xd7407d84370862) (w 0x23340d08472840b 0x100c39084530f6a 0x2dc2cf8209088e 0xc9c08b84af0a72)) (q (w 0xb843a7820501a2 0xaaa102c08901f6 0x81436180b301ce 0x11ca059c0fb06ba) (w 0x824223834508a6 0x2cc02f85c507d6 0x4202fc35d01f6 0x11ec0c34011801e))) (q (q (w 0x39e08880ec8167 0xfda076c3f319e1 0xa1435c40fb923e 0x81622285b0830f) (w 0xecc1dc8ae700d5 0x8261b387fb06ce 0x12466c807719a5 0x54104801d0afe)) (q (w 0x1de1b38437073e 0x1904693899f0d71 0xd2c2a48235013e 0x74102830d16de) (w 0x12400a8009017a 0x82400782930afe 0x114421b83c1073e 0x4ec1c383670866)))) (q (q (q (w 0x15fc024845105c2 0x1dc1b38433040a 0xe1c1948b2c80ef 0xc1c35686bf02d6) (w 0x21ac101821c817b 0xca45b785570e4a 0x2f400e83870096 0x11b41c8837b05ee)) (q (w 0xd4270851d15ce 0xe7c219843900ee 0x8240078293086e 0x2f542bf8049040a) (w 0x4ee0048367002a 0x2f409d804b0e2d 0x1dc573851d08da 0x7421b8293073e))) (q (q (w 0xd402482050412 0x541b3800f0afe 0x33b2007c80117aa 0x3c0a5800f1932) (w 0xd7421840359616 0x1de13285148093 0x118205ec445145d 0x218430e83d9183e)) (q (w 0x19ea09dc5dd0bca 0x160a101c77504d2 0xd9401a41c38386 0xdcc2654205986e) (w 0x82e51784228413 0x84e0d683010e81 0x19fa0e6c0a30399 0xdcc37741398272)))))) (q (q (q (q (q (w 0x28c02185a2846b 0xd7420785c50672 0x9e6205880c848f 0xfa13ec339007d) (w 0x28c14342859266 0xa8e10d82b8850f 0x1ac17182e104bd 0x102412342c988e6)) (q (w 0x2ccc05d80110086 0xa401d80ab0146 0xb2403582e705c6 0x37438f401185c2) (w 0x1b04008877f05c6 0x120405d40a385ce 0x1ac17082e301bb 0x2bcc05d42478872))) (q (q (w 0x10e41ec839f0052 0x1a844c7859f0c1a 0x26c1708737048e 0xb8c38f80110efe) (w 0x1ec2123c2e70d82 0x91c1f683f10046 0x1ac008877f0872 0xa3427d40a38146)) (q (w 0x443bf83f10f62 0x4605183ed00d6 0x112051c0890075 0x944480424785c2) (w 0x12146c08b04d2 0x186412584610032 0x167c2ce85950b0e 0x36c13383f904d2)))) (q (q (q (w 0x1ec43cb86e7051a 0x1c7c360808b048e 0xaf4008868505c6 0x474325400585ce) (w 0x237c040807f06e2 0x187432980bf08c2 0x9242e8884f0b2e 0x9a4014806b03fe)) (q (w 0x7fc4c1401187f2 0x152425b80428033 0x7fc182407f8046 0x2060b585cd049a) (w 0x1a7205fc52f04fd 0x1dc1ec40db88a2 0x1de3e985870c1a 0x76a08ec3a30a6d))) (q (q (w 0x300209fc13f027a 0x1c4a123c36305b6 0xcea077c09b01de 0x99e20c826b09e2) (w 0x180a134c3bb14bd 0x16ea13fc38303c6 0x88c625428d84ca 0x5fc53b4223954e)) (q (w 0xaf60a28b4a82ff 0x1cb2164caa7175d 0x2efa169c3ed0466 0x1ea418342db8ac6) (w 0xa6c4e442eb85de 0x6842f0859f02b6 0x31447342f384ca 0x81216dc2db060b))))) (q (q (q (q (w 0x10e410243158086 0xd945768314840b 0x12a16dc2db062f 0x83c064404b873e) (w 0xec427781b28193 0x10cc32385e91952 0x111c14083fb00ae 0x1b42064c2ef0192)) (q (w 0x15c6918a8d0ac6 0x326064835f06d6 0x111421980d102a9 0x51461441b385b6) (w 0x348c5468cdb0296 0x6cc1af836b00ae 0x1192064c2db0192 0x184c2718675019e))) (q (q (w 0x10c4183839f03c6 0x11140aa80d105de 0x346422a87310d9e 0x158c16d80c90ed6) (w 0x51616f84648193 0xb6c0aac44503cd 0x1c3409384928367 0x3240d9876b0ac6)) (q (w 0x11144cb811e8193 0x32416d811f86e6 0xe8c16b82088193 0x17820d9c373077a) (w 0x1562107c15b0342 0x32616d811f0192 0xa0639e821d0e5d 0x88a16dc0c900d5)))) (q (q (q (w 0xc6622882f5112a 0xa02191c0c919a1 0xe7c30c85a30872 0x44408d899f0b3a) (w 0xc1c3d48bbe864f 0x52c12a433385de 0x114424084670292 0xd1418c433b86ba)) (q (w 0x240218cc25f0676 0x2340ff808901ae 0x44418c80290076 0x46a18cc02704ca) (w 0x26c1794097812e 0xc643b58cd905e7 0x32416d83231746 0xd343b543198666))) (q (q (w 0x32418c8d1e8677 0x83a1a5cc7b0633 0x7fc04489010536 0x9c13280290076) (w 0x1dac1798b88841f 0xc8c16d834b041e 0x347c06483190666 0xc6600a820f8192)) (q (w 0x1d408386f70085 0xec1be8b33003e 0x1daa00fc00f04be 0xa40ff801f0f8e) (w 0xc64064870d024e 0x1daa03ac2db041e 0x336401482f3003e 0x83c19180c900ea)))))))) (q (q (q (q (q (q (w 0x52a03ac2db0632 0x662107c97302e6 0xf8203ac0750192 0xbce2208443088e) (w 0x94c0fc8a09007d 0x111429d84650052 0xb6c03a82ef0192 0x330c1cb80b483f3)) (q (w 0x2d600a80c903f2 0x32405a828f00e9 0x2d61e282d480eb 0x23c20fcc23305e6) (w 0x1d41dc852b0246 0x35c69984328247 0x48c035425381a2 0x48e2948563102a))) (q (q (w 0x9c45f481c101c1 0xbdc55040e184da 0x2f46598d7c8383 0xe5c689402b8056) (w 0xe40e0872b0056 0x1d40358563008e 0x7bc5d740478246 0x7be2d382448247)) (q (w 0x9a122c2bb1219 0x111406d42db91d6 0xbce05b866e81b7 0x11cc1158a6918f5) (w 0xbec39782f304be 0x3441ae834d0556 0x10e430c821c85ef 0xeb411c88e310c2)))) (q (q (q (w 0xa45e78511073e 0x7242b384cd08e6 0x1cd436780d10d26 0x1dac1f880150e56) (w 0x19bc00b800905ee 0xd546cc82388633 0x11446988433073e 0xcac06883f10632)) (q (w 0xbdc3b580150e56 0xd5413f43198e6a 0xc6439784450866 0x1cc406882ef060e) (w 0x54395832b0d9e 0x11c39e82f70ed6 0x23aa13fc0750e6a 0x4ee04d83f10276))) (q (q (w 0xa3c4ad812508c9 0x1cf409d872f088a 0x319209dc70d0ed6 0x18dc39543198fb2) (w 0xa3c1cf843306ca 0xc6439782ab088a 0x1c3409d87390952 0x1cd417b876b04fe)) (q (w 0x34402380750e7a 0x15dc1c88d3e8277 0x4ea13fc4eb11ea 0x26c19d42ab85d6) (w 0x1a4447f82eb8112 0x3bc41b40d981b2 0x12043b580bb06ca 0x36422884330092))))) (q (q (q (q (w 0x35c14f829b0556 0x2ee02380d10276 0xc9206cca690649 0x4ee275882d069e) (w 0x36214dc94b05f1 0x1bdc1c440d989d6 0xb741b681490736 0xbde22284528557)) (q (w 0x52616e84670291 0xd7c26a81210509 0x10c16882bb0b46 0x24cc1ce815b08e6) (w 0x9c12f834d0b8a 0x1114397412186ba 0xd7405b82f30292 0xca420840b788e6))) (q (q (w 0x2dc49983eb0086 0x2e7c1ae873d01b2 0x2de00a872b04ea 0x196275806509c1) (w 0x19439b84d11495 0xbbc183885706aa 0x1cac05b876b0656 0x5458a8735002a)) (q (w 0x2de1ae80d880cb 0x19417787cb060d 0x19603a80470176 0x8e206cc35f05a1) (w 0x19bc0d2821d1656 0x11444c286a68293 0x2dc3b585f702b7 0x1eac02380bb0232)))) (q (q (q (w 0x1c94668873d00ea 0x27401541a580ca 0x3bc38e81750e2e 0x167c306838111d6) (w 0x16742ee82db0ed6 0x5d204ec075008e 0x33d466c8d1f0136 0xb6c3b5809d051e)) (q (w 0x167c2ce860d0bba 0x69408c804700ea 0x258204ec0650176 0x33443ba813b8276) (w 0x4ee09d8212834b 0xa466c81ff0519 0x69416d876b0276 0x3ba09dc075008e))) (q (q (w 0x69605b876b1842 0x2ec04e89a90275 0xd24090409d80ca 0xa6c6ba412186ba) (w 0xdd413281210112 0x44408c859d0bba 0x102090c0270702 0xbdc090413b81b2)) (q (w 0x8e604e8bc48243 0xa6a13ac1751715 0xa3639787170f92 0x1c74390824505fd) (w 0x9d4146844511d6 0x183445a85dd0472 0x45c2cf85a10b3a 0xe04090876b01de)))))) (q (q (q (q (q (w 0x11c03280bb00ea 0x34146aa409d813a 0xd43e58307009e 0xd63fb839f06ca) (w 0x1dac04d89c902b6 0x1cf439287750432 0x24cc09d867a809f 0xa6c044808b0b8a)) (q (w 0x9c10c82650e56 0x3bc14d412186ba 0x11c389872b035a 0x177409383008277) (w 0x87438b415b8b3a 0x186401a8439088a 0xa6a01ac1170b3a 0x45c0ad803504ca))) (q (q (w 0x56e102821c806b 0x56a102c6e90381 0x26c1028717137e 0x4843b5813b006a) (w 0x2ec03a809d009e 0x1daa01ac04700ca 0x97c0ff82650b76 0x11cc668802919b2)) (q (w 0x1d405d8065006a 0xd540a44035808e 0x18342ff86190706 0x13e2cf85a10b3a) (w 0xd942758d450629 0x45c0688d2680cb 0x9fc5538122813b 0x91c6208d3108a2)))) (q (q (q (w 0x1c9c06880d70d2a 0x1dac6a1804e8177 0x1d2c3a980b70232 0xd43a080bb00ea) (w 0x2dc3b5404f808e 0x45c2cf860d02ea 0x1d4c05d804f034a 0x11c00380750e96)) (q (w 0x24401a87410e8a 0x3082027c0350e8a 0x11c02780bb800e 0xb24015404f806a) (w 0x1d40f78445017a 0x13e0278047006a 0x1d61ae893306c1 0x2ec01a804f1205))) (q (q (w 0xd40cc8035008e 0xfa023c045006b 0x4fc0f1404f8a7e 0x26c5c440bb8b1a) (w 0xe640988dc08243 0x4c46df412386ba 0xfa09dc35d0732 0xe402b4149896e)) (q (w 0x2fc33a41a59542 0x1dac2b1873d105e 0x2fe1718303034a 0xb8c12f8373051d) (w 0x1e401441a5817e 0x11a409a85a305ae 0xfb45c1839f0862 0x167c306844508ca))))) (q (q (q (q (w 0x1dac04d81110236 0x336209ac0bf034a 0xb8c05f8135023e 0x1c4c4ec80bf808a) (w 0x69605f8528826b 0xce41c1804314f9 0xe540d242398652 0xfa41d2827c834b)) (q (w 0x694697424587ce 0x26c01d876a834b 0x347a13ec1a50112 0xa74126427f800a) (w 0x2401941db83b6 0x58c52d8bb5007e 0xdcc0d9825f03b6 0xc1c171856504fe))) (q (q (w 0x16842c385bf1792 0x2fc172811b0b3e 0x330a004c27d034a 0x2fc0d28009060a) (w 0x2417181348013 0xce0a582bc8013 0xcc5af896102c1 0xcfc444800f167e)) (q (w 0x24044809b0ed6 0x24577806a826b 0x1ac28d81c082c3 0x1fa404e41a58a52) (w 0x14cc1b2815b013b 0x69422f8d1900d6 0x4d40b0876b0012 0x4d61718303008a)))) (q (q (q (w 0xb8c66c82e503c1 0x9fa0b0c1350012 0x4d4004856503c2 0xdc407441a588be) (w 0x18645c18281076e 0x297c2cf859d0c1a 0x1cc422f876b01ee 0x10e4579802881ef)) (q (w 0xa040ad8327073e 0x167430686191706 0x1cf422f809b0b3e 0xb4c07b8a5f0383) (w 0x2422f82e5034a 0x347a0b0c1610ed6 0x4d400482e503c2 0x1205fc0bf02c2))) (w 0x7e4002cd1f0aca 0x4d4171825f06e6 0xb0c0bf0012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(2,1053965471060541499),(3,1058451475145834560),(4,1040444776573779999),(6,98967590600839),(7,1695883),(8,579392512081387005329606385686),(9,16712081624),(10,1695927),(12,806175123316138006),(13,1860211499386290207),(14,14362787926),(15,69823399115043919608832114),(17,136903963377778),(19,118209714733110),(20,1917106),(21,614091105937186064023470686364),(24,1121515066619011186),(25,8523364149782950002822),(26,136352328269855),(27,9187473961886441472114),(28,13758840947),(29,127008022642802),(30,119309226369078),(31,14228750536),(32,119311441690777),(33,1810632),(34,2039994),(35,12886425631),(36,120960708722802),(37,8670920087970156830751),(38,463901001343295514),(39,136905641001160),(42,1058472920454709362),(43,123709622509772),(44,15100797081),(45,9187559541275081933000),(46,124807254859944),(47,1080982120619196528),(48,128654806810711),(50,16175161551),(51,15704997989),(52,1121515068297052238),(53,1917043),(54,74961887138102021258993686),(55,16107331696),(56,8671010164365583343730),(57,93696215596118192817561625),(58,71032878418061497891733618),(59,1042382087327481035551121268758),(61,614090802119094935114110722070),(63,136904701575282),(64,7261870192064704909931283600498710),(65,972895730703474823),(66,299615948062335617408839131158),(70,128655343976476),(72,1080977173152276544),(73,12618550275370731888671),(74,16174653495),(75,157233854013447),(78,106695156502494351531958294),(79,963870386419859479),(80,1017931725836279922),(81,127008022347799),(82,14161666199),(84,544992735355478041),(86,123709487841437),(87,972895731106128019),(88,1058472920454586482),(89,4132543599405718667321),(90,8302025744398761451634),(91,9150670557278186954866),(93,1950113618595274783),(94,132506923573429),(95,9150625509734557892639),(96,136904298930380),(97,15100747927),(98,132506923622514),(99,8523413693780991590574),(100,9150643533478849101855),(102,129206509035667),(103,123709622419609),(108,129206710804680),(109,14831845404),(110,8634067120680888148082),(111,1823976541990764550),(112,61146942257474661218891827075759939618),(113,136903762043084),(115,68008977255345157205909527),(116,450411095665508380),(117,4464575972337149952047),(118,3800466176182080233497),(119,62266542718666632633507863),(123,5030567476263271734513522826469407),(124,9187496483181502464114),(125,1013431426623332502),(126,136903963148402),(127,132506654916777),(128,9150449851754554531870),(129,9187428918740993122419),(130,123709622001779),(131,1098999267572736146),(132,5030631862445970836595770831593519),(133,9187559541275551695048),(134,136904298954956),(135,118210990121095),(137,238046348001302),(138,11437526309087280939033),(142,136904366006386),(143,129208120254578),(144,72543814246064356996669463),(145,1121528812796493938),(146,132506923507916),(147,9150449853955188408377),(148,136902956515442),(151,9150598470542459920441),(152,136903762042994),(153,136905372311666),(154,1040437629277855775),(155,119310904819827),(156,118207701319704),(157,1121522765482541170),(159,20267261987),(160,30239724167190),(161,194621209395299),(162,9150670557277851451507),(163,94018043199622),(164,1121524415823773900),(165,124804368777350),(166,9150666030035837517881),(167,14905419600110310195234),(168,92918531571846),(169,36573585126071831024336951),(170,15772426455),(171,9187518998431464382578),(172,115462613713011),(173,12987566287611530846295),(174,16175038637),(175,13557522589),(176,9150625498189214998559),(179,255045873156951779398740230154),(180,30225322453892447301099559),(182,833213763510747167),(183,10847144912192706764806),(184,544971292731129894),(185,13892771975),(186,103367622153040725921095702),(187,1058472916629209118),(189,1441284387749290049),(190,136904365981810),(191,72846303995933943196516466),(192,65289927304984464110731294),(195,69521499588928199467917359),(196,9187564043226314096814),(198,222657816199244),(200,127006882013353),(201,9150670557275636482163),(202,990905181343809707),(204,128655746875456),(205,224307083640908),(206,127243907144476693860114454),(207,9150670557277314531480),(208,127247965455200005283831830),(209,10994736881380184383498),(211,1121528812528009330),(213,102265185525790),(214,9150512907648506642489),(215,183632065585222),(217,8671010163267883942002),(218,14832697501),(219,7084369466306188484638),(220,15704998003),(224,390685367492026037250210036255319411580959),(225,247603725516224686323537100806),(226,1085496717980680366),(227,7626800098753644282063944331755574),(228,15089589791726120427526),(229,70730425552676714456227929),(230,8265109703064537874528),(231,1099003118413635752),(232,136905372786861),(233,13758709875),(234,7637861873705840361526),(235,16175161513),(240,8671010159969348993138),(241,15975330763532491046943),(242,10589363421503380185110),(243,129207717560535),(244,123708749914265),(245,16711852220),(246,871580818505882134059428798494),(247,9150670557277851033714),(248,132506923311279),(252,1040455223410810994),(253,614090803521155593099473961025),(254,123708749635737),(256,1121523865665241272),(257,9150512885651294593079),(258,1058472371370508495),(259,1058472919313989746),(260,71032915243979706371031154),(261,72846451592388036389044278),(262,102816485367922),(263,69823841872942028716957834),(264,292764765796057110),(265,11807033213144284971086),(266,102816350888050),(267,837769598330101906),(268,129207046365298),(269,819754100241612915),(270,1585333595798208599),(271,1058470171139063982),(273,8892353081600971612274),(275,1121523315909525618),(276,103669853657478479611355161),(277,1058464123824849010),(278,14765433011),(280,10994750418568285085706),(281,127008090284239),(282,71032952232041246404968562),(283,9150643530181656510579),(284,12323465490962758975567),(285,136903694557298),(286,66495384587222947348234278),(288,616564869989672049215032983666),(289,1121523315238363340),(290,1040450275608461462),(291,1085496714960543858),(295,1121525514999611506),(296,1916979),(297,9150494853659323785243),(298,124259243802738),(299,9150548933144977547322),(300,1080992568530608242),(303,1017931725769457778),(307,1121525514395394162),(308,391843957598109727),(309,136903761952921),(311,118211594109078),(313,680079281619394610),(314,846823530906424248574941978646),(315,1121515066552057970),(316,136903627546777),(317,9150296712869919252510),(320,106394622720056504598847546),(321,98968060395688),(322,968390482211733654),(323,8486470661086244921458),(324,112163609067634),(325,15705006261),(327,128657961468086),(329,963881381267652723),(332,1288147153386397727),(337,465521978768795551508016021619),(340,1013393482733314071),(341,41210956499567602241238179512975442034),(344,131951999180830),(347,123709488111773),(352,157783073046566),(355,14430150810),(360,14094516424),(361,74961924220789191112073274),(362,120960709116018),(364,8486322015906839584791),(367,1117025214511390835),(373,6862882412438422282263),(379,129207717519474),(381,14094499994),(382,7932964726946336424000),(385,102266796138550),(387,1425454),(388,132506923311265),(389,1121514518406955189),(390,1040448076048294042),(391,1080992566382862450),(392,74961518338375825359200371),(393,136903627317395),(395,15772475599),(399,118207097659506),(406,211692274780987414),(407,58035154348203282918801439),(408,968389930576674995),(411,71335294236808805858263178),(414,1049462423068270706),(416,136903291977842),(419,75264487744112172197150889),(422,118207835979890),(425,15705006227),(427,1540350375411466262),(428,1062978720179241074),(429,98967590625448),(430,14430134386),(432,71032878418061497892143218),(436,134155586650226),(439,134154512908402),(441,129208120270962),(443,1117027411990839411),(444,842271545871089778),(446,134705409581170),(447,15975344274332178636847),(450,14295646322),(452,1117025214175805640),(454,124808731189362),(460,16712114290),(467,14161174642),(470,134704335839346),(473,118211057238130),(474,292764765796057126),(476,15436898419),(481,100957481297875221703344138),(483,8265136759850902552728),(485,136905037152370),(487,134156191015117),(489,950307905725521942),(491,124259244089458),(514,1121498023584948377),(521,1121508469750571122),(522,15100797085),(523,129206979240051),(525,98967590600871),(527,1117015867454570648),(529,819754099772031030),(535,111063224967282),(538,129207784259723),(551,136905372819687),(553,1058469622255902834),(556,995410979054829682),(567,1085494518286508233),(569,15705358563),(575,124259109658738),(579,1121520564580032626),(585,391848905467682847),(587,1117021912754921587),(588,15101141145),(590,1053955575052951699),(594,136904365719666),(598,7464223873909382567510261274869794),(599,118761685311602),(600,134155586953330),(607,136905036890226),(609,1117022462577901683),(610,136904768422002),(611,1121511768487010418),(630,124257364779122),(637,136903694680178),(646,129754990026866),(647,130568453148416927244681254),(652,1121525515335155826),(655,120958829617266),(657,1099007517198532722),(661,74962293205220706565341299),(663,4464630027627306311705),(664,136355616759923),(673,9187537022175688433817),(674,75263749811280684204097650),(676,136904768684146),(681,1121528809910419486),(682,31133455808771750302703654),(684,105565599457344),(691,224308023345210),(705,14315123789751604543522),(707,3449143),(708,2029367048982220718102),(709,19260629030),(716,1103502867535650930),(718,3383583),(724,14794739135668052885538),(725,217710953578554),(726,219909976834106),(729,3186983),(730,3186987),(731,3252579),(735,3481903),(737,11437274089914821189654),(738,118761685434482),(742,108202661326189092844003375),(743,1531950),(746,950359589014364275),(755,3547457),(756,132506923581645),(758,1504313882884890703),(759,3210026235790281293849),(762,711649014735487006),(763,8117031311027879731231),(766,8634044613675988369522),(767,3481935),(768,3514703),(770,202325776801900),(771,8301904116411758010391),(772,1035908187906162790),(774,3449175),(779,932353986195079307),(782,3514721),(783,1080944184179867760),(786,75264635291046463315312792),(787,13758849139),(788,1116992773347090489),(789,3383655),(790,3449191),(797,1080967826968477808),(799,3800281511003024515097),(807,8744679977246288764950),(811,1117015867252736089),(815,1441187618846343197),(844,7600896314770914394139),(845,1121528264315601077),(874,864771402066083904),(877,7600716159789227188321),(884,126458200187085),(886,783682963702538262),(887,8560329705972183711912),(889,1116998270905163831),(918,9150593984536695742522),(921,12618009843414642122777),(949,14362820694),(955,72846488039973085749190712),(970,963870386016215063),(992,1085496717980688557),(995,391843957598208031),(996,9150593972441799458873),(1000,35737886253082),(1001,3449209),(1007,3383599),(1008,113261912268854),(1013,4464580488031405129753),(1014,1896081971361808440),(1017,292766964282376230),(1019,129207381934287),(1021,127008023109834),(1026,1360143716006092842),(1030,136903694655641),(1035,131956429242426),(1036,166033168457775),(1039,11437526296992653131814),(1042,157233854013465),(1045,121508920557632),(1046,16175161576),(1047,15101075609),(1050,132506923581642),(1051,35738154688534),(1059,13893214362),(1060,1843360),(1061,544992184123187247),(1063,3383607),(1064,4464634531777360658488),(1065,292764215704494102),(1068,252231818252902422),(1070,2810143),(1072,3383639),(1074,2547999),(1077,9150593984536427307062),(1079,3514655),(1090,35738154819622),(1091,35737886384170),(1100,396364600662286358),(1102,8486340029205837258813),(1104,13208413754460270542886),(1105,35737886253078),(1106,123159128227894),(1107,116560246309013),(1109,25841073643542),(1111,8486340030308973068315),(1113,132505715417264),(1114,3481969),(1116,123157517049910),(1119,35737886384166),(1124,136905372827817),(1126,1116976274834137143),(1127,391843407305424927),(1131,9150639008432972570679),(1132,35738154819626),(1136,13208332681418425950255),(1137,9003002005453882687644),(1139,16107962574),(1141,175929981149239),(1143,13872496541113814548536),(1144,132506923581610),(1145,10589421956753596620825),(1149,8597218685024632193230),(1150,118211393175753),(1153,131955221332032),(1155,131953609941046),(1159,132506990731465),(1164,129206710821018),(1169,1099010266179010764),(1176,113813010899103),(1177,118211594494102),(1183,14094540954),(1188,25841342078998),(1196,134156593627341),(1197,15772262554),(1203,16376406204),(1205,136905573990569),(1208,995348849868660758),(1210,6973675491067398676618),(1215,1053963273178300620),(1216,20871110678),(1217,252231819058208790),(1220,113647623771502378138214455),(1225,1040449725517127830),(1226,932353986195153054),(1227,15772434637),(1242,131956832059494),(1249,132506721984673),(1250,1121530463808970968),(1252,1288077325875011610),(1262,1504258906229694538),(1264,131956429209654),(1265,29058392086),(1266,129206710657163),(1272,136905372827879),(1277,175926222970905),(1281,9150620988537844391975),(1283,120960038035644),(1286,14295728282),(1295,463918594066341919),(1298,226507516026905),(1299,13872964974300141355064),(1303,132506923532469),(1305,118211594018951),(1307,1121523315305160857),(1313,132506990485703),(1317,25841342079002),(1323,129207381516427),(1324,129207381745803),(1325,127008761258150),(1326,129757137559707),(1327,157236001693727),(1331,1040450275608043655),(1332,1085496717242679497),(1340,123709488177312),(1344,1085494518957547689),(1355,129757137608861),(1357,129207381745837),(1358,136903963140277),(1359,15772262587),(1360,1843416),(1374,15906521293),(1377,118211594469399),(1383,6715326495144419672203),(1386,1035947225669820618),(1388,1058472370833637583),(1390,4464621029226359300152),(1410,554655172828305338993608933524),(1423,131956429013022),(1428,571996609764109550677863374870),(1433,98416425255046),(1435,8486470663288824971398),(1440,8523413684433464967302),(1441,127007485845639),(1449,129207784562858),(1450,11031603344631304355874),(1454,1116998272919207993),(1457,13557293213),(1460,8486511180284925698087),(1462,1040450824827379878),(1466,927847083938684992),(1467,1080987069697228864),(1470,1008911877231206464),(1472,292764765795901465),(1473,12617969311018801094687),(1474,1008906379673067574),(1476,1080987069697146934),(1481,1008893185533534238),(1482,1080987069696950302),(1483,131956429291584),(1484,1080977170870575134),(1488,1080977172481187894),(1489,113262180704314),(1491,113260301787166),(1492,810742502202261534),(1494,131955221053470),(1495,864790096045736000),(1507,129207784399021),(1520,65289927304997658451706002),(1522,8892141388779454971934),(1524,1657391190910009447),(1526,136905036882101),(1527,126456320385126),(1528,136905372410025),(1529,113260301656094),(1532,120960373448861),(1536,134156593750204),(1548,1008925627905581208),(1549,837756402579759239),(1552,15772278926),(1553,108202698242195238399959087),(1558,136353267253361),(1562,1053967120931905690),(1563,15772278919),(1565,6715326496793754263686),(1566,123159128031262),(1567,1085496717578084539),(1568,16175161520),(1570,15839535292),(1573,124806650757288),(1585,8486430102296889712670),(1586,113643491624268673533354039),(1588,123709554942109),(1590,9150512902143969075257),(1592,8486430115490425069607),(1596,118761685377159),(1597,1080977172749623354),(1601,1121530463137374361),(1604,65289927304997659861041304),(1605,9150688561780017922200),(1614,1080962878159519856),(1615,1121530463808970936),(1620,132506923409578),(1622,15101075613),(1635,128656686399585),(1636,124807523311784),(1637,15100780697),(1640,136355146842232),(1641,128655343992862),(1644,128655344189494),(1645,1058457524204880006),(1646,75264635291042613279785112),(1649,9150422813660022513722),(1658,128658297012326),(1659,74961665925842512922214550),(1663,1035941171577012321),(1667,102264782872600),(1669,128655343943704),(1676,136351925076083),(1679,128657894359136),(1683,7453178213453494149142),(1688,14094147738),(1691,554662426678370931948009996436),(1694,1085496712611577990),(1696,7416487435122425118868),(1697,8486466157489234174016),(1700,120960037904523),(1701,129206509101195),(1702,129207381934219),(1703,1396198901371297842),(1709,131955221250102),(1712,7600743172038122463310),(1715,74962256293718157952106630),(1716,131956831207503),(1720,35737819144217),(1724,1441288232415461441),(1725,2066283055127776673814),(1727,123709487841433),(1728,1080987069697179706),(1732,8855473083357954695207),(1733,292764214899236889),(1735,544971292730974230),(1737,7600923336363443945494),(1741,3800277004654618165270),(1743,69521130654046725679284274),(1750,1499182),(1755,1302574),(1762,8302030234250869194904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c10789710091 0x264c044823307da 0x584397404986ba 0x2fc12f81f90092) (w 0x11409a800905c6 0x56c1f8809c8013 0x35843ba409d86ca 0x12cc5408234817f)) (q (w 0x5860208244826b 0x162408b829d0581 0x4d61b98134834b 0x33fa0edc451152d) (w 0x344175420f8456 0x366c10787a6846b 0x1db43068274841f 0x297c6cd859f0f56))) (q (q (w 0xd9404e825284fb 0x114107876b04fa 0xa8411a829f01a2 0x366c3c4420f8ac6) (w 0xa7c1508235041e 0x13540ed420f8ac6 0x2cda0dac1b505aa 0x24cc0da8c1b0432)) (q (w 0xb8c175825f06ba 0x1dac04480090222 0x142b181b58136 0x36241c98c7083b7) (w 0x8d62b18219034a 0x694501827518e1 0x94e08b859f0c1a 0x94c04e8a030349)))) (q (q (q (w 0x11418382350ed6 0x8d45b481a4846b 0x14171820f03b6 0x278400482e5060e) (w 0x12c48c41a585c6 0x76e068834c8097 0x7cc664850d1895 0x13ac0e28c4103ea)) (q (w 0x69400282e50ac6 0x6960e0811a800b 0x1cbc1dc821f18f5 0x706002800905ca) (w 0x70417181b50e19 0xee410f41b5800a 0x18cc06881128383 0x11b43b584910456))) (q (q (w 0x1cbc0e0821f013a 0xc1c0b580450e7a 0x1cbc0da8c7b0e6a 0x11439e87390952) (w 0x1cd4171870d05ca 0xa02089c009000a 0x10c44f184390c42 0x1dac1d380790136)) (q (w 0xa4187825f042e 0x24089847300d6 0x11417180050e1a 0xee40f8852a80f3) (w 0x1341834113808a 0x1dac08981db05ca 0x2439a80890136 0x1403c82e30e1a))))) (q (q (q (q (w 0x1e617286ec809b 0x1c340048735009a 0x692026c00505c6 0x114396872f01ee) (w 0x1ac12f876b0136 0x1c34004804d08e6 0x1cbc66382e3000a 0x1daa002c005009a)) (q (w 0x26c15486071afe 0xb8c386804d800a 0xb8c39a870d00f2 0x7a404f40798012) (w 0xb8c02680270dd2 0x13608880050012 0x22407780750ed5 0x1400482e3009a))) (q (q (w 0x3d406680fa809b 0x141158453056e 0x24102800f0222 0x1d600280790ac6) (w 0x1403c856305ed 0x3be6568004819b 0x1a6445780db0bed 0x1422f800901ae)) (q (w 0x1206bc0ef0222 0x2fc47740db905e 0x1dc43b687750406 0x11142fb8d68817f) (w 0x45c2cf87d3017e 0x3343b580d701b6 0x158c02680450012 0x356c03a800500f2)))) (q (q (q (w 0x512026c2e300ea 0x1140268005088a 0xcf44e18a7880f3 0x119205fc45306c2) (w 0x2fc066c445033e 0x1340028009105e 0xa3c03a8079008a 0x2c7a002c2e3000a)) (q (w 0xb9c0028cd300ca 0x1361738c3c8013 0x13203ac3af015d 0x87a004c009000a) (w 0x334a026c3651262 0xbdc56c4079800a 0x2e9c17b8204815f 0xa3c00286c30356))) (q (q (w 0x1faa05fc2e705c6 0x2fc00440d78952 0x36e0b481dc817f 0x2fc03c83091091) (w 0x5da03cc2e70012 0x1603c80050356 0x2400282e3051d 0x260a58d66800b)) (q (w 0x7da029c1d900a5 0x76417a407983b2 0x1460288306817f 0x1bba077c1d91329) (w 0x7645a040f583b2 0x3ee5f2830681ef 0x712088c1d90a55 0x7640c4411383b2)))))) (q (q (q (q (q (w 0x5160ec8616822f 0x64a063c1d9018d 0x7b4183414b83b2 0x6260ec833682d3) (w 0x4d20c9c1d903c1 0x13c2ad413583b2 0xb9c002404f896e 0x196430e815a800b)) (q (w 0x8fc10c801d18ca 0x12a400286b10d72 0x1b1c36181ab0d7e 0x1ae45cc8005006a) (w 0x6aa0d2c005006a 0x31020dac005006a 0x7207dc24701f6 0x187435c80b702d2))) (q (q (w 0x6940da88eb0bca 0xd436386b1047e 0x1411f80bf000a 0x1361dc804c817f) (w 0x2e5a0b4c3291141 0x13405f41a5800a 0x1342b18d80809b 0x1340888db6809b)) (q (w 0x2fa026c0bf0772 0x56c00e41119b6e 0xc042f2861d0432 0x6940268265047e) (w 0x6d45b488be836b 0x4440d28265047e 0x1460288c20836b 0x2d8c35382bf1109)))) (q (q (q (w 0x6d40888a0306ca 0x2fc11f8817034a 0x155400e40bf91ce 0x5ac0328741016e) (w 0x13411f80050e96 0x2fc088811308da 0x6d603280be834b 0x2da0e0c3291585)) (q (w 0x1da20e2c0bf009a 0x743bb87890b9a 0x177431581b5038a 0x13ac11f88eb04ca) (w 0x2fc088811308da 0x18cc2e641b5834a 0x1dd405b801d06fe 0x6d439e87ab00ca))) (q (q (w 0x11b4026823f034a 0x13605f81110226 0x18ac12581c111c1 0xaa05fc16b109e) (w 0x81435a82b101f6 0xd402681ab05ee 0x88c01540fb800a 0x1ad4158811303de)) (q (w 0x6ac22282f7040a 0x1401a80fb009a 0x2b4665819e81f7 0x3ea056cc690256) (w 0x16433b41119b6e 0x12a417b801d0fd6 0x1d2c3a7855902d6 0x143a095c23f000a))))) (q (q (q (q (w 0x69625483010bce 0x17ba0dac84b0255 0x4b4341811501b6 0x22743ef884f1092) (w 0xbdc20a85dd003a 0x1cd43c98bef0602 0x4440958265036a 0x36e02680fb047e)) (q (w 0x36c056c0ad0055 0x36e07d804d000a 0x1f7c40280511859 0x197c2f785dd053a) (w 0x4bc353868b057e 0x212420a801d025a 0x8fc3da8d1905ee 0x1b1c3a9873d009a))) (q (q (w 0x36c3d58005006a 0x13406d86c7015a 0x2eba026c005006a 0x1140264051868e) (w 0x2724068804a809b 0x2b61f780b28097 0x13400280c90355 0x1fec00e40b39b6e)) (q (w 0xe4c395815b06ca 0x179430e873d0e5e 0x95c047807681b7 0x7f468381e7003a) (w 0x178406d84450072 0x1c9c09387390602 0x3240d5823f0e7a 0xe62b18005009a)))) (q (q (q (w 0x2540eb8a2f175d 0x2cc002814a80ef 0xf8c59440398072 0x29c1048ce30cea) (w 0x8fc02a80710112 0xdcc00280c902ee 0x1c639e804d0072 0x140648db702ed)) (q (w 0x542047c039009a 0xda45a18d4b00fa 0x129c29680f50a46 0xe4c632854f0e56) (w 0x178400e872d0fa6 0x1ce4397830100e2 0x3240bb8727024e 0x23c089823f000a))) (q (q (w 0x1c6026803906e6 0xdcc089819316ed 0x13401c8005011e 0xa5c14e87f280fb) (w 0xfc52d8163076a 0xdcc059c1b3132e 0x8fc0268039011e 0x1c603e826500e2)) (q (w 0xdcc39e823f0165 0x1d4c047804d0072 0xe4c0d6407d800a 0x1ed43c8807d0326) (w 0xdcc089800500e2 0x8fc0268039011e 0xe601c804d023e 0x136135804f0ab9))))))) (q (q (q (q (q (q (w 0xd7c2bb8a570311 0xe2027c4f1089a 0x2c1494039808a 0x1c627384ac8017) (w 0x42a02dc31d00b5 0x11a03ec043108e 0xe40cc4047800a 0xe4669408f800a)) (q (w 0x36dc059c005006a 0x8fc22880dc8193 0x87206dc0390372 0x8f42e884390c3a) (w 0x5ac00e81cb103e 0x142398cf504be 0x347c064808f047e 0xe401481ff0372))) (q (q (w 0x10e411688e281bb 0x1442881530a5a 0x63207ac08f04ca 0x8740a7843b087a) (w 0x17940b8861d02ca 0x3d416282c311d6 0x23c00f82d3003a 0x7fc0338d1f0192)) (q (w 0x37406d808d0052 0x1b3c11f80390372 0x29c0088d0a803f 0x19c059803b0112) (w 0xe406d808d0372 0x347c00f8ba280cf 0x72c07a82bf0072 0x23406e8067003a)))) (q (q (q (w 0x140148d1f01b6 0x33440478039047e 0x8fc01c828f0072 0x2604126401f808a) (w 0x19e6db86ac8073 0x19a02dc32100b5 0x11e6d6801f008e 0x22e2033c01f0605)) (q (w 0x7f4339408d803e 0x13c3b580a9011a 0x1c742548067004e 0x1c3c39087250d5a) (w 0x11c0028035003e 0x7c66c404f802a 0x13e00a804f011b 0xd400f80150d59))) (q (q (w 0x19466c4015800a 0x54178804f003e 0x11c0338192809f 0xbc400a4047809e) (w 0x54178808d008e 0x135456a4015808a 0x3c0298c20808f 0xd400a8bac809f)) (q (w 0x7c6ad408d800a 0x114046408f802a 0x334a046c08f05e2 0x1401a81ab02ee) (w 0xd400a8c3c811f 0xbdc06640a7800a 0x29c66581ab19a6 0x2a60028035011a))))) (q (q (q (q (w 0x234669802b014d 0x23c00280350152 0x7442a94005808a 0x5400f88a48057) (w 0x19a00ac00505e2 0x336201ac00505e2 0x2340138059019a 0x7c00a8035000a)) (q (w 0x16022800505e2 0xb840024015852a 0xd61c987c8803f 0x12022c20d0009) (w 0x6a400240598596 0x2360d8800480cf 0x12047c3790009 0x3c400240a781e6))) (q (q (w 0x2ce07280048153 0x12064c2ad0009 0xb3c00240cd8572 0x37600a81a281b7) (w 0x12072c2e90009 0xbb400240f18b9e 0x3d6159800481e7 0x1207dc2b50009)) (q (w 0xa9c0024111854a 0x45610a80048227 0x12093c2cd0009 0x2964002412b855e) (w 0x4be00a85aa825b 0x159a0a8c0150b59 0x2a7c0024153802a 0x596217800482b7)))) (q (q (q (w 0x120b8ca9b0009 0x29740024189953a 0x64e23f8004831b 0x120ccc4870009) (w 0x2fb400241a3892e 0x6ae5fc80048353 0x120d8c9e50009 0x131c00241b3987e)) (q (w 0x6e62768004836b 0x120e0c51f0009 0x127400241c59a92 0x7462cc80048397) (w 0x1202ec05d0009 0x1f0400241d9978e 0x7862a1800483b7 0x120f3c0150451))) (q (q (w 0x73c00241e98516 0x2860508004839f 0x12073c0e70009 0x5411841ed86a6) (w 0x7c63138004802b 0x120abc1570009 0x18ec002415f82be 0x17e02f800483e7)) (q (w 0x652002c2a30009 0x65606d815f08a2 0xa140218a0705a1 0x10a407e41f59266) (w 0xc4421941f78192 0x2af44bf41fd888a 0x25d44b38577075a 0x80e22280a70166)))))) (q (q (q (q (q (w 0x7de25281f702f9 0x70a0e3c1c70e41 0x2244c14097812e 0x81613282688387) (w 0x8261d384590381 0x746a1832f0d61 0x14c63c800a841b 0x239c0788c21026e)) (q (w 0x130c1bb84d912ce 0x44c4ad808d141a 0x2d4c481400b80d6 0x14e1dc800b003e) (w 0x99445f839718e1 0x1754137413781e2 0x26c15d801d019a 0x83e45588850112))) (q (q (w 0xee45a981371406 0x856029800b01e2 0x2e8410bcaa10e2d 0x2c5a98215007a) (w 0x5ac0d242158772 0x1afc35686c7036e 0x3c400f8053042a 0x1040418cda80a7)) (q (w 0x1a1c0f9801d09ca 0x1d3c6c58005040a 0x1c846c4806f0f6a 0xee40e980530d86) (w 0x1ac005801f01e2 0x7420283468017 0x22c04d867700a7 0x65c0338baf065a)))) (q (q (q (w 0x1ac4035895b0016 0x7c387874b02d6 0x40c5d7408381e2 0xf9c002803f024e) (w 0x741358313058e 0x224045809b0cee 0x16387806b12b6 0x334106812700a1)) (q (w 0x161c12681ff0a2e 0x46c42c859f04b6 0x5ac0418b53000a 0x3c4358874b0e1e) (w 0x256c005801f0772 0xd1c14c400580d6 0x21bc2ee830104b6 0x256c40285c10fbe))) (q (q (w 0x40c341405181e2 0xd942198d710086 0x25a041c06b02b2 0x97416280d301aa) (w 0x1a7c43788d91496 0x7740ca85c1110e 0x14437187930106 0x65c033835b0306)) (q (w 0x3c4002806b0016 0x20e10780f080a3 0xfc08784350c11 0xee400e82c70626) (w 0x2da204bc06b12b6 0x28341c9803f0932 0x25c04d88370576 0x31c40b58d710d06))))) (q (q (q (q (w 0xee40288b530106 0x14035895b0016 0x15a44b5405181e2 0x1ac1b284dd0866) (w 0x7404c80de8107 0x18c1628347029e 0x1a4412d822501aa 0x221c46c8a4b1292)) (q (w 0x108c0c18083032a 0x2c1dc819700ce 0x3c4002806b12b6 0x14401e87190d96) (w 0x17e419483c28107 0x224017801b07d2 0xc0445187d10bba 0x3c400e834704b6))) (q (q (w 0xe4c10b402f8d96 0xf40418b530e26 0x14603583b900a2 0x246421b85ed0d69) (w 0x19b41a38103003a 0xc044fd803f04b6 0xaec30085dd141a 0x1fcc5d485c10fbe)) (q (w 0x2c0cb8067100a 0x5ac002806b12b6 0x3c402886ad0d7e 0x10c42b4855a8107) (w 0x19b42ea826b09be 0xaec12d8263019a 0x3c44ad8885117e 0x2d5400a40978d5a)))) (q (q (q (w 0x20c04b4015837e 0x14435f86ad02d6 0x3c41dc806b000a 0x26c02940058016) (w 0x32746c5832d0d0e 0x1b0c005819700ce 0x7c3a78d890e42 0x14600280f112b6)) (q (w 0x1a1c2b5826b12d5 0x3340f98d8b09be 0x256c037821b00a2 0x1c84361800b0772) (w 0x143a780f11b12 0x130a002c06b003e 0xee447884eb0226 0x23241ad400b80d6))) (q (q (w 0x1ac0ed88f109d6 0x1600283b90016 0x13fc34184a703c1 0x139c302855e8017) (w 0x38439281a90a82 0x14612d87190d96 0xf944a482d90039 0x65c02184271486)) (q (w 0x13ac5178125106a 0x256c35f80f111e2 0x35c4324800a80a7 0x6a43a584e70176) (w 0x1e9c3c980f1003e 0x65c5a981368017 0xc042ee87df03ba 0x1eac00f874b04ca)))))))) (q (q (q (q (q (q (q (w 0x14c3d380f10016 0x277400e400b8d7e 0x18042ee8a690426 0x201400f85c10fbe) (w 0x6a40218355084e 0x28bc41a8065032e 0x1ac07888f109d6 0xfa40b4875280a7)) (q (w 0x1d3c33b8041101a 0x20e1b288fc80cf 0xd663681fd0069 0x3341178d4107d1) (w 0x104041803500b2 0x99418587b50d16 0xfc033830104b6 0x18b42ee801d058e))) (q (q (w 0x1f7c044808b0136 0x77c455801f0b7a 0x1ac078816b12b6 0x7842738604806b) (w 0x27ec080866d0352 0x190c00f86b1117e 0x5ac0ef87df0bba 0x14c01a86c301e2)) (q (w 0xee4002806b0016 0x1f4c435854a8017 0x20b42de84a711f6 0x14b421381dd0e4a) (w 0x20d403281970352 0x13ac6008a2f017a 0xd602c80f111e2 0x18c06a82c502cd)))) (q (q (q (w 0x292c46c89490d22 0x2d4c1b2819702be 0x11145c240538e32 0x1c5a033c18900c7) (w 0x2fa42738ba1188a 0x16438980670e4a 0x14445f40838e42 0x19240418053110a)) (q (w 0x1c8438c82210176 0x3c400f870f00a3 0xd401e856100d6 0x2c38e86ad007a) (w 0x1600283b900d6 0x23c2005c08107b9 0x14e1dc803581f6 0x2a45a98c37028d))) (q (q (w 0x6ca040c3b9014e 0x26d2041c8350856 0x16fc04181df02d6 0xee407881190b42) (w 0x137a041c08101a2 0x4dc12e82c500e2 0x77418082ff032e 0x3c43d3874b0d3e)) (q (w 0x17742d085bf116a 0x16fc09f88190b3a 0x34407881190b42 0xd404180810166) (w 0x17d2040c3b9000a 0x29c0548083986e 0xee401a86c3174e 0xba01ac081000a))))) (q (q (q (q (w 0x1c94211835513ba 0x1c4c07081d909ca 0x17740e98b5305fe 0x16743018649032e) (w 0x78c52580510fa2 0x1b2c26683b90232 0x1c8438e803d0e32 0x14c00f870f01e2)) (q (w 0x1406880350d5a 0x52c078400580d6 0x1ac04a8553003e 0xd602b8b92805f) (w 0x10c17d8d4d0301 0x129c251833907c6 0xd41228089033a 0x7c35883010bc2))) (q (q (w 0x11940678b9280a3 0x214a029c6b50d86 0x14c336809f0a5e 0x1adc5cc86b9088a) (w 0x7740cb81d300a2 0x22fc2ee81630fbe 0x1b0c08086c70602 0x1ac00f86b1005e)) (q (w 0x14635a80f1000a 0x56c5ca84450219 0xbe035802f00a2 0xbc027cc37009d) (w 0x912017c06b01e2 0x5ea028c53105be 0x46c029c59d0bba 0x15e27580510112)))) (q (q (q (w 0x15c00e805314bd 0x234270405389d6 0x243c021405786d6 0x1400f805300ee) (w 0x27c403584eb005e 0x14e002806b09d6 0x1fb203bc95b02c1 0x15ec1f6859f0a5a)) (q (w 0x3440958a670232 0x7144ad81d30c3e 0x1bc0b084f1089a 0x74c0b040818d0e) (w 0xe4c0cb8139011b 0x2240458081110e 0x232040c8a301e2 0x228c0cb868b0112))) (q (q (w 0x3c404088871ae2 0x6f400a84ac8103 0x244a48837005a 0x58453380750112) (w 0x78c324815b0082 0x97446686f10f42 0x2040a6826504c2 0x3c400f84cd0912)) (q (w 0x3440448076802b 0x35c43e88d930cf6 0x14c00f8015035a 0x56002806b005e) (w 0x12b43c884e71889 0x252415d81bd0726 0x534132825d05fe 0x22d42ee849318da)))))) (q (q (q (q (q (w 0x297c0a085a10b3a 0x122400a801d0136 0x14c0178005003e 0x8dc5be401581e2) (w 0x19dc0b0831b0642 0x7c3a780890116 0x30ec0618744805b 0xd1411c8393048a)) (q (w 0x129c2a784a307da 0x7c4c1819d0a26 0x16842ff859f0fa6 0x74c45581630236) (w 0xbc0788949032e 0xe4c4154075800a 0x1bcc0b082fd025a 0x25240cb81d300ea))) (q (q (w 0x1d04078802f005a 0x543a980530e9e 0xb6002806b003e 0x1f4c3e38513144d) (w 0x119203aca5f0b3e 0x20ac03a86f3020a 0xb400e80910e8a 0xbc00f80150ea6)) (q (w 0x13cc02b401580a6 0x28dc5338c9d0c3e 0x128a016c06f04f2 0xd1401283a50292) (w 0x1bc01680b917c2 0x4e2012c0e3048a 0x27ec12d804d0726 0x16742ee80250602)))) (q (q (q (w 0x1a412280890236 0x1ac00f81f101c6 0x540028053005e 0x12dc100867e804b) (w 0x19ec343803f0726 0x96c15d804d03d6 0x105c6b8830105fe 0x7452f859d0bba)) (q (w 0x14c017806b004a 0x432012c005002a 0xe4c00f87451056 0x943a0874f03e2) (w 0x5600a8053003e 0x1ac012c04f01e1 0x52200ac015005b 0x96c15d855d03d6))) (q (q (w 0x224017c8a3106e 0x1c3c01e815b048a 0x18c0b8404d803e 0xbc3ca8a370846) (w 0xf4026815b00ce 0xbe389801f0e1e 0x1ac017844f0e41 0x9400280150d5a)) (q (w 0x406e402580d6 0x160c2d985b502de 0x25240c2826d037a 0x3c445588a3106e) (w 0x2240284001899a 0x82a000c4890002 0xbe10e843903ae 0xbc38b803d1541))))) (q (q (q (q (w 0x188439281a3003a 0x3c46ad800103c6 0x1c3c38c86cb0d5a 0x1c94002806b003e) (w 0x60168015004a 0x5d2002c0590d35 0x200ac11b10ba 0x136c066400181ca)) (q (w 0xb608b80f0804b 0xf663885c30cf5 0x2005c32b0015 0xaec66e400181e6) (w 0xe64451883704b6 0x19ca026c001172a 0x260c6cf871701da 0x27c0268b76809f))) (q (q (w 0x13600085190276 0x6d426b84290199 0x1741488573008a 0xe6427d823b0046) (w 0x30640924045849e 0x146409d8045009a 0x302026c00101ca 0x1140268051879e)) (q (w 0x136000839901ca 0x2ccc05082090049 0xecc1a681b10172 0x2e2012c00106ba) (w 0x14e1b980550142 0x22401e801b0069 0x9c49f84af02a6 0x3c4000835d069a)))) (q (q (q (w 0x17743ef813f109e 0x940588b770602 0x1345ae84cd01e2 0x2cda012c00100be) (w 0x40298c3b06ba 0x6c35f4025804a 0x54c2db8143017e 0x3c41ae8027025e)) (q (w 0x17743ef813f0002 0x940588b770602 0x1345ae84cd0002 0xca444c401b81e2) (w 0xdcc0bb80f7004b 0xd600e800101e2 0x1b0c3908d8904d1 0x2ddc08481fb0726))) (q (q (w 0x94103403d96ba 0x6e40ec800d02f2 0xf41b98177006a 0x6c00e809f0cae) (w 0x36026800101e2 0x14a00dc001016d 0x6e000801b0162 0x1d0433b80ed0e95)) (q (w 0x312012c6b10e8a 0x79c399403d8002 0x1ae43568c630d8e 0xf401288a30cda) (w 0x3400d801d013e 0x360268b5d0002 0x1d2a00dc001023d 0x96358870f0c7e))))))) (q (q (q (q (q (q (w 0x19da01ec1550019 0x228c13d4025804a 0x1afc56e86c680a7 0x9402988a30d86) (w 0x3714232402596ba 0x27c012819f08d6 0x3400d803d003a 0x36072804d01e2)) (q (w 0x89445a807106b1 0x168409e8197037a 0x46c4558949106e 0x9607884890002) (w 0xf633d82630e25 0x1d4c52f81a10b3d 0x228c00081770e1e 0x32a2026c00102ee))) (q (q (w 0xd741a6828501f6 0x98c005868280a7 0x18b4306858701e2 0x19cc076871c8017) (w 0x46c2cf800b0e2e 0x2f840988b5c8017 0x7b40ff83310492 0x156000802903d2)) (q (w 0x167c2c3808b001a 0x19dc38786b1104a 0x1660e8810680af 0x118400181ed0872) (w 0x3402b801d07e6 0x20942ce86190e8a 0x433b870f0d62 0x19fc6b8871680af)))) (q (q (q (w 0x4091805f0726 0x7fc0e1802680c7 0x18c5ae80290076 0x94442940678002) (w 0x1c4c01e8b8080d3 0x3e2033c0670cf6 0x904312806b839e 0x96c180406f8732)) (q (w 0x1d6000806f00e3 0x177403a8b5d1145 0x27c08d81e90b3a 0x19e02b800d00ce) (w 0xd342fe81cb159d 0x46c432805480eb 0x2241ae8cf680ab 0x19c23983d700aa))) (q (q (w 0x15c0318001001a 0x1d2031c001004e 0xf40458d7b01a2 0x18c33d871318e2) (w 0x15c078800d0002 0x7fc027406380ce 0x27c00e800b0006 0x31c401e82688017)) (q (w 0x18c00e800b0e26 0x15c00680f100ce 0xa407a80748017 0x19b201ec00d0002) (w 0x27c034404f80d2 0x19b4356803d00c7 0x2e00680570016 0x401380e700a9))))) (q (q (q (q (w 0x151201ec00b001a 0x11a45ae839f0126 0x80c30689830862 0xc2cf81ff088a) (w 0x43878677104a 0x27c00e800b001a 0x193c0604055807a 0x111427d83cb07da)) (q (w 0x44c1825b0c52 0x151202bc00303fe 0x11a4392839f06ae 0x111410188f30862) (w 0x167c30680570ce6 0x154000811b0006 0x27c00e800b001a 0x80c03a403d807a))) (q (q (w 0x19b403180010052 0x2c01e86b10d5a 0x2e07980e5001a 0x11144ac80c10045) (w 0x1a2006c0010732 0x433f87170146 0xe6402880448047 0x410c403d8002)) (q (w 0x12a02ac00b00a3 0x1d141f9800703ca 0x7435886770e1e 0x400580e5013e) (w 0x179c03884c4800f 0xf6420e861306a2 0x27c00e839f077e 0x15e1f6800101ca)))) (q (q (q (w 0xd040888047097d 0x1464127804500ae 0x1c005800101ca 0x10e43fb404580aa) (w 0x18741ec8461073e 0x742ee85e510c2 0x27c00e81091af2 0x3c400380450cae)) (q (w 0x154005831701ca 0x1d4c0b580d6800f 0x19dc387874f0e96 0x5ac45186be808b) (w 0x213c3e981c70496 0x27c18085dd0bc2 0x11600e8b5d008a 0x3c402a8007007a))) (q (q (w 0x1e005831701ca 0x13ac35c87770d8d 0x2c0328006807b 0x90c0ab8128800f) (w 0x1243a240478002 0xc7c01940498d62 0x10e40a2838b0382 0x8c2f2861d08c2)) (q (w 0x3c406380490602 0x2d7411983ed067e 0x7e4000800b01ca 0x4003800b008e) (w 0xce08881288047 0x8c23983990961 0x1542023c001000e 0x278c25483f90cb6)))))) (q (q (q (q (q (w 0x1d143a587530116 0x2d7435886770e1e 0x353c67b404981ca 0x7fc013835d109e) (w 0x12418080290bba 0x12600080e516ba 0xd7422280b51911 0xf5c02380490052)) (q (w 0x39402f802308e6 0x11e00080070016 0x12600081310025 0x9541558a33011d) (w 0x284024800f06ba 0x4023802308e6 0x42a011c0070016 0x8ec5b68c19078e))) (q (q (w 0x39403782910316 0x11e00080050016 0x89c060803300c1 0x8c00e8547008e) (w 0x11e003800101ca 0x1a541cf80b31a61 0x1d4c0f380111706 0x1d1c33b870f0e8a)) (q (w 0xa008c0e50d62 0x21439240038032 0x1c6433987210e2e 0xc02740198002) (w 0x7432b80110032 0x11c5ae8007013e 0xe00080e50046 0xe2c0e080210011)))) (q (q (q (w 0x108419a8b6d028a 0xc12c84451542 0x2c00080f1008e 0x61a001c023000e) (w 0xa4411d83ed1a4e 0x248c2228037084e 0xe640be81f7108e 0x27c00e80f1000a)) (q (w 0x394001800708e6 0x11401180010016 0x39401180f10006 0x6d45f882828007) (w 0x39400e83d30682 0x40998399193e 0x27c009802b07da 0x2600180e50046))) (q (q (w 0xfc14480f50709 0x63442340118002 0x4e021801109ea 0x24001841f08de) (w 0x1e200cc00b0046 0x8619a88b30322 0xefc2ba811106dd 0x57401084211916)) (q (w 0x2400c84451542 0x2c011800101e2 0x2fc414840098006 0x394006819900de) (w 0x11cc00180230002 0x9a2001c0070012 0x1ac4387874b02d6 0x213c039400796ba))))) (q (q (q (q (w 0x1ab435f86c7144a 0x7400388a30cda 0x2d7400480f1013e 0x3cc001802301ca) (w 0x280c04e8b688007 0xd940b28082800f 0x7c0014009801e 0x407285188007)) (q (w 0x2c40d8808e8017 0x41b9835d04aa 0xfc40128752801b 0x13401a814d0f92) (w 0x48400e800102ee 0x4452d841b02f2 0xc5c0ec89970372 0x74000837302ee))) (q (q (w 0x4d401f400d801a 0xdcc0c980f10bd2 0x394005800d0002 0x17427984be8017) (w 0x4018823b04ee 0x412782670006 0x1b6c0e6400d8006 0x1ae45b488aa8023)) (q (w 0x1b0c6c488ce8033 0x394006402181e2 0x171425780108047 0x41ae81b10006) (w 0x10420480d88023 0xd7402f82870022 0x4600580030002 0x2dd4451826500d9)))) (q (q (q (w 0x74078809b0032 0x4400e8021172a 0x465c480230016 0x1c078858b0095) (w 0x14400e80f10136 0x1b1c1f88adc800f 0x40435c86bf0d86 0x1c0ea40198d62)) (q (w 0x594028801d0032 0x40088365001e 0x14a003c0230016 0x34f425780ab07fe) (w 0x41ae82870362 0x543a540118006 0x1eaa00ac7410ea6 0xf6a00cc09b1b1e))) (q (q (w 0xcac6118859015a 0x18b41c7801902d6 0x3c408d859f0c1a 0x228a00cc01d0136) (w 0x13f400a8019035a 0x1c008801d0136 0x216200cc00b0046 0x26c00c87c916d2)) (q (w 0x1c008801d01e2 0xf200cc00b0046 0x7400c86b10202 0x2c01180070022) (w 0x16a40dd802e8033 0x9b40f181510c42 0x3c4275877704e2 0x1c6436584cd0002))))))))) (q (q (q (q (q (w 0x1ab438787170e4a 0x2c008801d0032 0x1c03280070046 0x1b4078400781ca) (w 0x2e04d8d8f0136 0x3c43878a1f0e95 0x7bc03c85068023 0x6600080f109d6)) (q (w 0x111400080af08c9 0x2c6ad40218036 0x6c00880190042 0xbdc222801d02e2) (w 0x4600680070002 0x2200dc2651405 0x6436140098002 0x11140068171072e))) (q (q (w 0x4400380090d6a 0x1134035400781ca 0x1fc1cc826b1906 0x160018001000a) (w 0x22404d834d0039 0x133c32484ac8013 0x252405d825d037a 0x3604d87c7106e)) (q (w 0x3d44e2893f04d5 0x4001837d071a 0x14008c02d0052 0xcc0b684128033) (w 0x425281ff0006 0xe64258801d08e6 0x1c00c84730002 0x4600889068033)))) (q (q (q (w 0x1f405284191a6d 0x7dc1c988a70e26 0x1c5c00184a502fa 0x40038473023a) (w 0x114407e40218e42 0x4010802381b6 0x106425e85488043 0xc000817d034e)) (q (w 0x1c5c00884730042 0x12008c0070032 0x16008802b000e 0x1064065825b0769) (w 0x454052808700fa 0x16c01181f703fe 0xc5ca84a502fa 0x1c23981990d62))) (q (q (w 0x3c435f816b0002 0x6404a85528033 0x1600886ad000a 0x844047800f0359) (w 0xec04480ab0726 0x7fc001800100be 0x1e84378800c8023 0x7fc10888d704ca)) (q (w 0x122403d809b0052 0x4400e809b01e2 0xec00e400d8052 0x1f2410880890136) (w 0x401481ff001a 0x27840038005172e 0xb1c0bf82fa801b 0x41ae80f50222))))) (q (q (q (q (w 0x6607784a28023 0x127c19481af1869 0x17fc12681630946 0x46c2cf85a10b0e) (w 0x6b43e3402183fe 0x8c18680fe8047 0x283425a801d0042 0x44414180110012)) (q (w 0xa40f481ff01ea 0x1404a8001000e 0x12cc00c4011801a 0x28343f08013061a) (w 0x3c401480f50222 0x1c0088717001a 0x2406481f4801b 0xd7401c80098112))) (q (q (w 0x1d2c0b581ff0002 0x6c4c1401181e2 0x9540ff80f10072 0x2400384730002) (w 0x412a83d706ba 0x954008800708e6 0x14239800107ae 0x2722004c00d000e)) (q (w 0x3a40cd886f0392 0x5c1db83710ba2 0x1b545c1821d049a 0x3c309862103fe) (w 0x5ac4f1802903da 0x1d4c3a5801507e2 0x3c436987470e8a 0x2400e800b0136)))) (q (q (q (w 0x26002800d000e 0xeb4083400b914a 0x6ac4538b048023 0x1304284818f0022) (w 0x87421c815d0846 0x5cc1c481e30c42 0x23c45c87210326 0xc01481e903da)) (q (w 0x1c078800d08e6 0x1c5c38787190d96 0x9c00e80050e4a 0x2c00780010012) (w 0x4139803a8007 0x262425140098d5a 0xed42f081630fa6 0x3c2fa83430602))) (q (q (w 0x1ab4004801d17e6 0x3ac35f400983fe 0xa40f681ff0012 0x1ac400386ad01e2) (w 0xc35c86c70202 0x162001c0e5000a 0x7b40148001088a 0x3cc0728003000e)) (w 0x3e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h97 h109 h126 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1236,Z2254,Z3686⟩,⟨Z472,Z1430,(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z700,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2898,Z4025⟩,⟨Z966,Z1958,Z3325,Z4120⟩⟩,⟨⟨(R u65 Z126 65),Z1288,Z2273,Z3764⟩,⟨Z541,(R u61 Z1467 61),(R Z2644 u123 123),Z3956⟩,⟨(R u95 Z753 95),(R u98 Z1739 98),Z2958,Z4046⟩,⟨Z1039,(R Z2085 u45 45),Z3464,Z4149⟩⟩,⟨⟨Z281,Z1344,(R u109 Z2356 109),Z3823⟩,⟨Z594,Z1508,Z2692,Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,(R u126 Z3004 126),Z4067⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3542,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1399,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3869⟩,⟨Z652,(R u127 (R u95 Z1583 95) 127),(R (R Z2750 u119 119) u125 125),Z4000⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),(R u63 (R u61 Z3135 61) 63),Z4095⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2200,Z3616,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1265,Z2258,Z3704⟩,⟨Z512,Z1437,Z2594,Z3937⟩,⟨Z710,(R u95 Z1640 95),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4031⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3335,Z4135⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1308 18),(R u109 Z2309 109),Z3774⟩,⟨Z546,(R u95 Z1476 95),Z2652,Z3962⟩,⟨Z804,Z1746,(R Z2963 u125 125),Z4051⟩,⟨Z1058,(R u109 Z2096 109),Z3489,Z4155⟩⟩,⟨⟨Z341,(R (R Z1364 u31 31) u59 59),(R u126 (R u109 Z2361 109) 126),Z3832⟩,⟨(R Z613 u68 68),(R u126 Z1530 126),Z2697,Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1795 u97 97),Z3091,Z4072⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3572,(R u82 Z1108 82)⟩⟩,⟨⟨Z429,Z1404,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3881⟩,⟨(R u109 Z657 109),(R u127 (R u95 Z1592 95) 127),(R Z2778 u62 62),Z4008⟩,⟨Z934,Z1894,(R u126 Z3220 126),Z4105⟩,⟨Z1167,(R (R Z2221 u111 111) u123 123),Z3620,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1274,Z2265,Z3722⟩,⟨Z524,Z1441,(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u61 Z2918 61),Z4036⟩,⟨(R u82 Z1009 82),(R u40 Z2014 40),Z3403,Z4139⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3791⟩,⟨Z554,(R u95 Z1484 95),Z2678,Z3966⟩,⟨Z815,(R Z1770 u36 36),Z2981,Z4057⟩,⟨Z1069,Z2106,Z3496,Z4160⟩⟩,⟨⟨Z346,(R u95 Z1372 95),(R u126 (R u109 Z2365 109) 126),Z3854⟩,⟨Z618,Z1538,(R u61 Z2720 61),Z3986⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4076⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),Z3578,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z441 65),Z1412,Z2525,Z3922⟩,⟨(R u109 Z663 109),(R u127 (R u95 Z1598 95) 127),(R u126 Z2787 126),Z4013⟩,⟨Z949,(R u40 (R u34 Z1916 34) 40),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4110⟩,⟨Z1217,Z2229,Z3639,Z1217⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1283,Z2269,Z3758⟩,⟨Z530,(R u61 Z1456 61),Z2624,Z3949⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2932,Z4042⟩,⟨Z1025,(R u40 Z2025 40),Z3439,Z4144⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2329,Z3800⟩,⟨Z559,(R Z1498 u125 125),Z2682,Z3972⟩,⟨(R Z824 u72 72),Z1780,Z2995,Z4061⟩,⟨Z1075,(R u34 Z2134 34),Z3536,Z1075⟩⟩,⟨⟨(R Z351 u72 72),(R Z1391 u123 123),Z2370,Z3863⟩,⟨Z630,(R u126 Z1542 126),Z2736,Z3991⟩,⟨(R u82 Z909 82),(R Z1877 u45 45),(R (R Z3119 u123 123) u128 128),Z4085⟩,⟨Z1129,(R (R Z2193 u47 47) u59 59),Z3602,Z1129⟩⟩,⟨⟨(R u65 Z449 65),Z1426,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z677,(R (R (R Z1627 u16 16) u24 24) u31 31),(R u126 Z2799 126),Z4019⟩,⟨Z953,(R u98 Z1938 98),(R u126 (R Z3228 u125 125) 126),Z4116⟩,⟨(R Z1232 u72 72),Z2242,Z3670,(R Z1232 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1247,Z2255,Z3688⟩,⟨Z497,Z1432,(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨Z703,(R u95 Z1633 95),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4027⟩,⟨Z970,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3327,Z4121⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),Z2274,Z3769⟩,⟨Z542,(R Z1468 u31 31),(R (R Z2645 u119 119) u123 123),Z3957⟩,⟨(R u95 Z764 95),(R u98 Z1740 98),(R (R Z2959 u123 123) u125 125),Z4047⟩,⟨Z1048,(R Z2089 u45 45),Z3465,Z4150⟩⟩,⟨⟨Z282,Z1349,(R u109 Z2357 109),Z3826⟩,⟨Z598,Z1512,Z2693,Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,(R u126 Z3010 126),Z4068⟩,⟨(R (R Z1100 u6 6) u24 24),(R u98 Z2151 98),Z3543,(R (R Z1100 u6 6) u24 24)⟩⟩,⟨⟨(R u1 Z417 1),Z1400,Z2474,Z3870⟩,⟨(R u109 Z653 109),(R u127 (R u95 Z1586 95) 127),(R Z2751 u125 125),Z4005⟩,⟨Z917,Z1888,(R u63 (R u61 Z3137 61) 63),Z4097⟩,⟨(R u95 Z1157 95),Z2211,Z3617,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1267,Z2259,Z3716⟩,⟨Z518,Z1438,Z2597,Z3938⟩,⟨Z718,Z1643,(R (R Z2911 u104 104) u128 128),Z4032⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3337,Z4136⟩⟩,⟨⟨(R Z139 u68 68),(R u82 Z1316 82),(R u109 Z2311 109),Z3784⟩,⟨Z547,Z1478,(R Z2670 u36 36),Z3963⟩,⟨Z807,Z1763,(R (R Z2964 u123 123) u125 125),Z4053⟩,⟨Z1059,(R u109 Z2097 109),Z3491,Z4156⟩⟩,⟨⟨Z342,(R (R Z1366 u31 31) u59 59),(R u109 Z2362 109),Z3847⟩,⟨(R Z615 u68 68),(R u126 Z1533 126),Z2699,Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3574,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1406,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3918⟩,⟨Z658,(R u127 (R u95 Z1594 95) 127),(R u126 Z2781 126),Z4010⟩,⟨Z935,(R u109 Z1898 109),(R u126 Z3221 126),Z4107⟩,⟨(R u95 Z1169 95),(R (R Z2222 u111 111) u123 123),Z3632,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,Z2266,Z3724⟩,⟨Z525,Z1442,(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 (R u1 Z1666 1) 34),(R u61 Z2919 61),Z4038⟩,⟨(R u82 Z1011 82),(R u40 Z2019 40),Z3428,Z4141⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3792⟩,⟨Z556,(R u95 Z1485 95),Z2679,Z3967⟩,⟨Z816,Z1777,(R Z2990 u62 62),Z4058⟩,⟨Z1070,(R u109 Z2109 109),Z3498,Z4162⟩⟩,⟨⟨(R Z347 u72 72),(R u95 Z1378 95),(R u126 Z2367 126),Z3858⟩,⟨Z619,(R u126 Z1539 126),(R Z2723 u55 55),Z3987⟩,⟨(R u82 Z902 82),(R (R Z1850 u68 68) u104 104),Z3111,Z4077⟩,⟨(R u82 Z1120 82),Z2166,Z3579,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1413,(R Z2537 u97 97),Z3923⟩,⟨(R u109 Z664 109),(R u127 (R u95 Z1599 95) 127),(R u126 Z2788 126),Z4014⟩,⟨Z950,(R u40 (R u34 Z1917 34) 40),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4111⟩,⟨Z1223,Z2230,Z3641,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1285,Z2270,Z3760⟩,⟨Z531,(R u61 Z1457 61),Z2636,Z3950⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1735 98),Z2946,Z4043⟩,⟨Z1027,(R u40 (R u8 Z2026 8) 40),Z3452,Z4146⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2342,Z3801⟩,⟨Z562,Z1500,Z2683,Z3973⟩,⟨(R Z827 u72 72),Z1781,(R u126 Z2997 126),Z4062⟩,⟨Z1076,(R u34 Z2135 34),Z3538,Z1076⟩⟩,⟨⟨Z352,Z1394,(R u126 Z2371 126),Z3864⟩,⟨Z632,(R u126 Z1545 126),Z2745,Z3994⟩,⟨(R u82 Z910 82),(R u109 Z1880 109),(R (R Z3120 u123 123) u128 128),Z4087⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3613,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z450 65),Z1427,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z690,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2802,Z4020⟩,⟨Z962,(R u98 Z1948 98),(R (R u126 Z3229 126) u128 128),Z4117⟩,⟨(R Z1233 u72 72),Z2250,Z3680,(R Z1233 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1248,Z2256,Z3697⟩,⟨(R Z509 u66 66),Z1433,(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨Z705,(R u95 Z1634 95),(R (R Z2907 u119 119) u128 128),Z4029⟩,⟨(R u18 Z972 18),Z1997,Z3328,Z4122⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),Z2275,Z3771⟩,⟨Z543,(R u95 Z1474 95),(R (R Z2646 u119 119) u123 123),Z3958⟩,⟨(R u95 Z767 95),(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),Z4048⟩,⟨Z1053,(R u109 Z2091 109),Z3467,Z4153⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1355,(R u126 (R u109 Z2358 109) 126),Z3829⟩,⟨Z610,Z1514,Z2695,Z3978⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z3015,Z4070⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),Z3559,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1401,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3872⟩,⟨(R u109 Z654 109),(R u127 (R u95 Z1588 95) 127),(R (R Z2752 u119 119) u125 125),Z4006⟩,⟨Z922,(R u109 Z1892 109),(R u63 (R u61 Z3139 61) 63),Z4099⟩,⟨Z1158,(R (R Z2217 u111 111) u123 123),Z3618,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1268,Z2261,Z3719⟩,⟨Z519,Z1439,Z2604,Z3940⟩,⟨Z721,Z1644,Z2912,Z4034⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3339,Z4137⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R u109 Z2320 109),Z3787⟩,⟨Z548,Z1479,(R Z2671 u36 36),Z3964⟩,⟨Z810,Z1765,Z2965,Z4054⟩,⟨Z1064,(R u109 Z2102 109),Z3493,Z4158⟩⟩,⟨⟨Z344,(R (R Z1367 u31 31) u59 59),(R u126 (R u109 Z2363 109) 126),Z3848⟩,⟨(R Z616 u68 68),(R u126 Z1535 126),Z2700,Z3984⟩,⟨(R u18 Z887 18),(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z4074⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3575,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1407,Z2488,Z3919⟩,⟨(R u109 Z659 109),(R u127 (R u95 Z1595 95) 127),Z2782,Z4011⟩,⟨Z936,(R Z1901 u97 97),(R u126 Z3222 126),Z4108⟩,⟨Z1212,Z2223,Z3635,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1280,Z2267,Z3745⟩,⟨Z528,Z1447,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 (R u1 Z1668 1) 34),Z2922,Z4039⟩,⟨(R Z1021 u68 68),(R u40 (R u8 Z2020 8) 40),Z3434,Z4142⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),(R (R u109 Z2327 109) u125 125),Z3794⟩,⟨Z557,(R u95 Z1487 95),Z2680,Z3969⟩,⟨Z819,Z1778,(R u126 Z2992 126),Z4059⟩,⟨Z1071,(R Z2114 u97 97),Z3517,Z4163⟩⟩,⟨⟨(R Z348 u72 72),(R u95 Z1379 95),Z2368,Z3860⟩,⟨Z620,Z1540,Z2732,Z3988⟩,⟨(R u82 Z906 82),Z1852,Z3112,Z4079⟩,⟨(R u82 Z1121 82),Z2170,Z3591,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1423,(R Z2538 u97 97),Z3924⟩,⟨Z665,(R u95 Z1600 95),(R u126 Z2793 126),Z4017⟩,⟨Z951,(R u98 Z1936 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4112⟩,⟨Z1226,Z2233,Z3642,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1286,Z2271,Z3762⟩,⟨Z532,(R u61 Z1465 61),(R (R Z2641 u119 119) u123 123),Z3952⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 Z1736 98),Z2947,Z4044⟩,⟨Z1037,(R u40 (R u8 Z2031 8) 40),Z3460,Z4147⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),Z2344,Z3809⟩,⟨Z564,Z1501,Z2690,Z3974⟩,⟨(R u18 (R u1 Z833 1) 18),Z1782,(R u126 Z2998 126),Z4063⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3539,(R u18 Z1081 18)⟩⟩,⟨⟨Z406,Z1395,(R u126 Z2374 126),Z3866⟩,⟨(R u109 Z648 109),(R u126 Z1546 126),(R (R Z2747 u119 119) u125 125),Z3995⟩,⟨(R u82 Z912 82),Z1881,(R (R Z3122 u123 123) u128 128),Z4091⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3614,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z452 65),Z1428,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2859,Z4022⟩,⟨Z963,(R u98 Z1950 98),Z3317,Z4118⟩,⟨(R Z1234 u72 72),Z2252,Z3683,(R Z1234 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,Z2257,Z3703⟩,⟨(R Z510 u66 66),Z1436,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z709,(R u95 Z1637 95),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4030⟩,⟨(R u18 Z985 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3333,Z4134⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1306 18),(R u109 Z2307 109),Z3773⟩,⟨Z545,(R u95 Z1475 95),Z2647,Z3959⟩,⟨(R Z772 u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),Z4050⟩,⟨Z1057,Z2093,Z3488,Z4154⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1363 u31 31) u59 59),(R u109 Z2359 109),Z3830⟩,⟨(R Z612 u68 68),(R Z1525 u62 62),Z2696,Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1794 u97 97),Z3071,Z4071⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3561,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1403,(R (R Z2484 u111 111) u128 128),Z3875⟩,⟨Z656,(R u127 (R u95 Z1589 95) 127),Z2753,Z4007⟩,⟨Z924,(R u109 Z1893 109),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4103⟩,⟨(R u95 Z1160 95),(R (R Z2219 u111 111) u123 123),Z3619,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1271,Z2262,Z3721⟩,⟨Z522,Z1440,(R (R Z2615 u55 55) u59 59),Z3943⟩,⟨Z722,(R Z1658 u128 128),(R u61 Z2917 61),Z4035⟩,⟨(R u82 Z1007 82),(R u40 Z2013 40),Z3341,Z4138⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3789⟩,⟨Z551,Z1481,(R Z2673 u36 36),Z3965⟩,⟨Z813,(R Z1769 u36 36),Z2968,Z4056⟩,⟨Z1065,(R u109 Z2103 109),Z3495,Z4159⟩⟩,⟨⟨Z345,(R u95 Z1368 95),(R u109 Z2364 109),Z3849⟩,⟨(R Z617 u68 68),(R u126 Z1536 126),(R u61 Z2709 61),Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),Z3577,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1411,Z2513,Z3921⟩,⟨(R u109 Z660 109),(R u127 (R u95 Z1597 95) 127),Z2783,Z4012⟩,⟨Z941,(R u40 (R u34 Z1906 34) 40),(R u126 Z3223 126),Z4109⟩,⟨Z1215,Z2224,Z3637,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1282,Z2268,Z3756⟩,⟨Z529,(R u61 Z1454 61),Z2623,Z3947⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u61 Z2931 61),Z4041⟩,⟨Z1023,(R u40 (R u8 Z2021 8) 40),Z3437,Z4143⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3799⟩,⟨Z558,Z1490,Z2681,Z3970⟩,⟨Z822,Z1779,Z2994,Z4060⟩,⟨Z1072,(R u34 Z2122 34),Z3527,Z4165⟩⟩,⟨⟨(R Z350 u72 72),(R u95 Z1384 95),(R u126 Z2369 126),Z3861⟩,⟨Z621,(R u126 Z1541 126),Z2733,Z3989⟩,⟨(R u82 Z907 82),Z1855,(R (R Z3118 u123 123) u128 128),Z4081⟩,⟨Z1126,(R (R Z2191 u47 47) u59 59),Z3601,Z1126⟩⟩,⟨⟨(R u65 Z447 65),Z1424,(R Z2539 u97 97),Z3925⟩,⟨Z671,Z1606,(R u126 Z2794 126),Z4018⟩,⟨Z952,(R u98 Z1937 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4115⟩,⟨(R Z1229 u72 72),Z2235,Z3651,(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1287,Z2272,Z3763⟩,⟨Z534,(R u61 Z1466 61),(R (R Z2642 u119 119) u123 123),Z3955⟩,⟨Z752,(R u98 Z1737 98),Z2948,Z4045⟩,⟨Z1038,Z2064,Z3463,Z4148⟩⟩,⟨⟨Z244,Z1341,(R (R Z2354 u45 45) u62 62),Z3813⟩,⟨(R Z588 u16 16),Z1503,Z2691,Z3975⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R u126 Z3003 126),Z4065⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3540,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1398,Z2435,Z3868⟩,⟨(R u109 Z651 109),Z1547,(R (R Z2748 u119 119) u125 125),Z3996⟩,⟨(R u82 Z914 82),(R u109 Z1886 109),(R Z3123 u128 128),Z4093⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2198,Z3615,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z471,Z1429,(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z698,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4023⟩,⟨Z964,(R Z1955 u104 104),Z3318,Z4119⟩,⟨Z1235,Z2253,Z3684,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
