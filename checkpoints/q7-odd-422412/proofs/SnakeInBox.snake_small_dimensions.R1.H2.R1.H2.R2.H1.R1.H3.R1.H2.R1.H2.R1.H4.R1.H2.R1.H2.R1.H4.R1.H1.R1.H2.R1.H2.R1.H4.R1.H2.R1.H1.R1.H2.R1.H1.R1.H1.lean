import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1093446 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816485367955) (lf 1135028616763703500) (lf 3178861)) (node (lf 7600842271574581174410) (lf 21475885112) (lf 1941613) (lf 102265185058846)) (node (lf 50031738707979) (lf 14832738507) (lf 136905641238745) (lf 126458199326806)) (node (lf 8486322021408760414342) (lf 7852466261) (lf 3506479) (lf 8486322021408760414342))) (node (node (lf 13355786375) (lf 1499191) (lf 12987084341976450695248) (lf 3342709)) (node (lf 10403111059) (lf 56630151012359) (lf 1135039063399170220) (lf 13825064995)) (node (lf 8117414157133615939724) (lf 114912858300559) (lf 139104664395965) (lf 16107044960)) (node (lf 32438747488267) (lf 119311441748167) (lf 3408193) (lf 32438747488267))) (node (node (lf 10403029131) (lf 136901614297269) (lf 1612345848116068390) (lf 3408255)) (node (lf 47832447049751) (lf 14564270279) (lf 1990771) (lf 113261912113206)) (node (lf 88521357631641) (lf 62128917192721) (lf 1056881) (lf 88521357631641)) (node (lf 11879686285) (lf 136903761928345) (lf 3162451) (lf 11879686285))) (node (node (lf 43433863553039) (lf 12550824091) (lf 136904835915977) (lf 117657945423896)) (node (lf 1253401) (lf 129207314784459) (lf 112434676557187076642734132) (lf 14630469699)) (node (lf 1417379) (lf 133605092925651) (lf 3211543) (lf 1417379)) (node (lf 792729753094504590) (lf 120960977617050) (lf 3514795) (lf 792729753094504590)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 6510338135) (lf 3441009)) (node (lf 7674566190327676371080) (lf 581699) (lf 110016824881924623227781164) (lf 119857371365406)) (node (lf 120407060603027) (lf 15906611405) (lf 136905574121688) (lf 136353804124246)) (node (lf 12416524455) (lf 16443416787) (lf 3424567) (lf 12416524455))) (node (node (lf 11208417415) (lf 12416639155) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 14161240211) (lf 127008023060679) (lf 1657386792527921232) (lf 14630469667)) (node (lf 17044242358287) (lf 936862535504150670) (lf 139104597278908) (lf 138553901154406)) (node (lf 129204361732267) (lf 118761685926086) (lf 3522881) (lf 129204361732267))) (node (node (lf 13624270987) (lf 136901614182553) (lf 127008828350631) (lf 3539327)) (node (lf 87421443301511) (lf 15638077641) (lf 1666395090623021106) (lf 131953610063926)) (node (lf 88521290481808) (lf 114912858284177) (lf 3195139) (lf 88521290481808)) (node (lf 8707709976289488486540) (lf 1794139) (lf 3359067) (lf 8707709976289488486540))) (node (node (lf 113809185431691) (lf 139100905971869) (lf 1080992019110232232) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 120410416439435) (lf 139104664576213) (lf 119860592590926)) (node (lf 1482925) (lf 133605361377491) (lf 3473695) (lf 1482925)) (node (lf 132503030833297) (lf 53332555817037) (lf 3359079) (lf 132503030833297)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 6376087631) (lf 3359091)) (node (lf 1204243) (lf 11953940565911115726914) (lf 139104127639757) (lf 128653464518686)) (node (lf 120407194820747) (lf 1695823) (lf 136904768684216) (lf 128657491050586)) (node (lf 15637815465) (lf 16443482325) (lf 3359035) (lf 15637815465))) (node (node (lf 22541666230281) (lf 828762948696850582) (lf 133056343859362) (lf 3375485)) (node (lf 954862087519248530) (lf 127007486173319) (lf 132507057856689) (lf 15436374118)) (node (lf 10805829787) (lf 1712209) (lf 25636634718) (lf 10805829787)) (node (lf 8633913991695816810658) (lf 1777753) (lf 3342661) (lf 8633913991695816810658))) (node (node (lf 7453250302387237781643) (lf 172627285393450) (lf 127008761233574) (lf 117657408552976)) (node (lf 118208171532435) (lf 15638012041) (lf 1099011914909499570) (lf 119859250413626)) (node (lf 417827) (lf 941365585509941392) (lf 3416479) (lf 417827)) (node (lf 166029410222094) (lf 12765570287955624935450) (lf 3490139) (lf 166029410222094))) (node (node (lf 113811198713999) (lf 1532079) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 7969822190145161576584) (lf 981897982156300426) (lf 136905641074869) (lf 128656685744206)) (node (lf 56628003282983) (lf 1089990970954121427) (lf 3227941) (lf 56628003282983)) (node (lf 1080961229026295952) (lf 68725987057693) (lf 3506535) (lf 1080961229026295952)))) (node (node (node (lf 4765048839) (lf 12416622741) (lf 6375989279) (lf 3506547)) (node (lf 5570453523) (lf 14228750536) (lf 139104396091565) (lf 138549069316126)) (node (lf 8043492070650799079562) (lf 12322848423588720623630) (lf 1711438235534524508) (lf 138553095848026)) (node (lf 1400875) (lf 12617996333166656897094) (lf 3506491) (lf 1400875))) (node (node (lf 1812062219) (lf 8120639543) (lf 958565) (lf 3506557)) (node (lf 30238650343447) (lf 1035945575462789254) (lf 132506990739632) (lf 117659421818926)) (node (lf 10671579287) (lf 53331750412305) (lf 8658034801) (lf 10671579287)) (node (lf 11879686315) (lf 136903762043081) (lf 3440975) (lf 11879686315))) (node (node (lf 1171471) (lf 12685107371) (lf 62129454243881) (lf 86871619387416)) (node (lf 118209782210711) (lf 99739700883462732043010058) (lf 66528306159701) (lf 133053390143546)) (node (lf 1466531) (lf 63228026183699) (lf 3547567) (lf 1466531)) (node (lf 97318524477583) (lf 121510733373595) (lf 3408225) (lf 97318524477583))) (node (node (lf 113811198697607) (lf 1433759) (lf 129758144512170) (lf 10603487262)) (node (lf 50029859676187) (lf 5436448843) (lf 2039929) (lf 138552290541646)) (node (lf 127005338427527) (lf 1744981) (lf 3359023) (lf 127005338427527)) (node (lf 32439284424723) (lf 121510733389981) (lf 3441003) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 133603213615283) (lf 995415378645057692) (lf 3244397)) (node (lf 7600842271574581174406) (lf 2621568) (lf 68727060930667) (lf 10603749406)) (node (lf 87421711769747) (lf 15906480331) (lf 136905641238713) (lf 128657222615126)) (node (lf 7046766601) (lf 7852499029) (lf 3522863) (lf 7046766601))) (node (node (lf 10134610055) (lf 1396146674501828646) (lf 12987084341976316444752) (lf 3252619)) (node (lf 12013723795) (lf 118211393167559) (lf 1974385) (lf 13825761358)) (node (lf 8117414155484147122316) (lf 114912858267791) (lf 139104127525053) (lf 16241279072)) (node (lf 58827831894059) (lf 119311441748119) (lf 3440961) (lf 58827831894059))) (node (node (lf 13624254603) (lf 136901614297257) (lf 1612345298024710182) (lf 3441023)) (node (lf 84023517438318590189256710) (lf 15638012103) (lf 1666395641519816786) (lf 117659958689846)) (node (lf 88521357598865) (lf 132505178595533) (lf 1056865) (lf 88521357598865)) (node (lf 15906250925) (lf 1117012018962530504) (lf 3424599) (lf 15906250925))) (node (node (lf 43433863667727) (lf 846779546229620890) (lf 136904835915945) (lf 119856968712216)) (node (lf 101715094462613) (lf 120410282221707) (lf 139104933028083) (lf 786499)) (node (lf 1482915) (lf 118211795902611) (lf 3359007) (lf 1482915)) (node (lf 132503030849709) (lf 120960977551514) (lf 3539297) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 6510338127) (lf 3457393)) (node (lf 7674638247921714299016) (lf 614467) (lf 139104396091627) (lf 10603986974)) (node (lf 120407060603019) (lf 14832738445) (lf 136905574121656) (lf 138552827412566)) (node (lf 15637749927) (lf 14295916693) (lf 3473719) (lf 15637749927))) (node (node (lf 13355901063) (lf 101717107957911) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 14161436819) (lf 118210990497927) (lf 1657395039200706640) (lf 14631067738)) (node (lf 1288081172555055126) (lf 114363102478478) (lf 139104060407996) (lf 138554169589866)) (node (lf 129205167038635) (lf 118761685926038) (lf 3547567) (lf 129205167038635))) (node (node (lf 11476885643) (lf 833265998702641304) (lf 127558852821190) (lf 86871082516496)) (node (lf 118208171548823) (lf 14027399305) (lf 134156727894226) (lf 138550679928886)) (node (lf 88521156264080) (lf 132505178595473) (lf 3293443) (lf 88521156264080)) (node (lf 1433647) (lf 51133398278171) (lf 3391835) (lf 1433647))) (node (node (lf 87420906365063) (lf 139100905906333) (lf 1117020816129196200) (lf 86871887822876)) (node (lf 7969714099905612644488) (lf 129206509461643) (lf 139104664576181) (lf 13825212494)) (node (lf 98967590600866) (lf 120410953375891) (lf 3490079) (lf 98967590600866)) (node (lf 132503030800529) (lf 68725987057755) (lf 3408231) (lf 132503030800529)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 6376087583) (lf 3391859)) (node (lf 3422740499) (lf 1679561) (lf 139104127639725) (lf 131951999451166)) (node (lf 120409073901723) (lf 44535523139599) (lf 1121530463204868280) (lf 131956025983066)) (node (lf 12416524425) (lf 16443416725) (lf 3391803) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 1515577) (lf 133056612294818) (lf 3391869)) (node (lf 1237015) (lf 127008023044231) (lf 132507057660081) (lf 16241680498)) (node (lf 10805829783) (lf 62127843434569) (lf 8658067569) (lf 10805829783)) (node (lf 8633859947400709554314) (lf 66526963769369) (lf 3244363) (lf 8633859947400709554314))) (node (node (lf 86321394720907) (lf 172627285393434) (lf 1908841) (lf 119856431841296)) (node (lf 118209782145171) (lf 8560262142083443769480) (lf 133605831098546) (lf 12483035194)) (node (lf 811043) (lf 1728595) (lf 3449251) (lf 811043)) (node (lf 11879702699) (lf 12765570287405265141786) (lf 3539291) (lf 11879702699))) (node (node (lf 113810124955787) (lf 1532063) (lf 1630362445917274154) (lf 10469769244)) (node (lf 7969822190145161560200) (lf 1053955576194228362) (lf 1117027414004367540) (lf 131955220676686)) (node (lf 30239724199943) (lf 981902380739747986) (lf 3309861) (lf 30239724199943)) (node (lf 1466419) (lf 139103053766869) (lf 3539303) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 16443187381) (lf 53332690018385) (lf 3539315)) (node (lf 10134659219) (lf 1630279) (lf 132507057627309) (lf 11678277678)) (node (lf 8043618172539944263826) (lf 12322848423588720590862) (lf 1711438235534458972) (lf 827488)) (node (lf 32438747504683) (lf 12617996333166656897046) (lf 3522875) (lf 32438747504683))) (node (node (lf 2885804043) (lf 66524279136281) (lf 1892455) (lf 3539325)) (node (lf 47830836387863) (lf 1646665) (lf 132506990543024) (lf 119858445107246)) (node (lf 10671579279) (lf 62127843434513) (lf 8658034785) (lf 10671579279)) (node (lf 12684992683) (lf 119311441666201) (lf 3457359) (lf 12684992683))) (node (node (lf 25839664226311) (lf 12685107355) (lf 66527500754985) (lf 10939990040)) (node (lf 118209782145159) (lf 120410416455883) (lf 66528306159669) (lf 138550948364346)) (node (lf 1859747) (lf 102157552558725185994768402) (lf 3383707) (lf 1859747)) (node (lf 11879702671) (lf 120410684874907) (lf 3440993) (lf 11879702671))) (node (node (lf 113811198828687) (lf 102266796621982) (lf 129758144315562) (lf 10940039198)) (node (lf 50031738724379) (lf 6241755211) (lf 13872528070710125199448) (lf 119861129461846)) (node (lf 6715398561535624495238) (lf 5973385299) (lf 3408175) (lf 6715398561535624495238)) (node (lf 63225878470707) (lf 139103053766813) (lf 3457387) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 6863008549520194945170) (lf 1135028616360984732) (lf 3309933)) (node (lf 1225023080250851336) (lf 21475885112) (lf 62129722712141) (lf 113260301500446)) (node (lf 87421711769739) (lf 14832771277) (lf 136905641107641) (lf 131955757547606)) (node (lf 10920940896786378440712) (lf 14564368595) (lf 3359031) (lf 10920940896786378440712))) (node (node (lf 11208351879) (lf 1396146674501828630) (lf 1859683) (lf 3375481)) (node (lf 14161207443) (lf 127007486189767) (lf 13577380161132188991568) (lf 14362001443)) (node (lf 8117414157133615890572) (lf 113813078204559) (lf 139104597410012) (lf 16643981408)) (node (lf 58827026554891) (lf 119311441649815) (lf 3473729) (lf 58827026554891))) (node (node (lf 10403045515) (lf 136901614297241) (lf 128108608643271) (lf 3473791)) (node (lf 87421443301523) (lf 13490512009) (lf 1666395641519816754) (lf 119858981978166)) (node (lf 88521290514584) (lf 114912858316945) (lf 3162371) (lf 88521290514584)) (node (lf 15906349229) (lf 977398781112287384) (lf 3473751) (lf 15906349229))) (node (node (lf 81605370651179753903570950) (lf 139100906021045) (lf 136905372803273) (lf 10201333784)) (node (lf 101715631349911) (lf 129206375243915) (lf 136905641320661) (lf 16241279043)) (node (lf 1417385) (lf 133605361361107) (lf 3408159) (lf 1417385)) (node (lf 132503030849705) (lf 120410617757850) (lf 3162467) (lf 132503030849705)))) (node (node (node (lf 1335443) (lf 1482805) (lf 6510338079) (lf 3482023)) (node (lf 7674638256168252850316) (lf 680003) (lf 132507057873101) (lf 10604027934)) (node (lf 120409073885339) (lf 15906480269) (lf 136905573990584) (lf 14630518874)) (node (lf 12416589993) (lf 14832836821) (lf 3506487) (lf 12416589993))) (node (node (lf 13356032135) (lf 12416639143) (lf 133606435250403) (lf 3187075)) (node (lf 86321931657363) (lf 127008023109831) (lf 1657395039200673872) (lf 786467)) (node (lf 1288081172555055118) (lf 114363102445710) (lf 1139544861982818492) (lf 136355548954736)) (node (lf 129204361715851) (lf 118761685827734) (lf 3178821) (lf 129204361715851))) (node (node (lf 13624369291) (lf 1531963) (lf 127558852821158) (lf 102264245534736)) (node (lf 118207768879239) (lf 15638143177) (lf 134156727894194) (lf 113262180548666)) (node (lf 319523) (lf 132505178579089) (lf 3326211) (lf 319523)) (node (lf 166029410254886) (lf 12765570287955625001034) (lf 3440987) (lf 166029410254886))) (node (node (lf 113809185431687) (lf 851282596235411612) (lf 1117024664621220008) (lf 100066027552796)) (node (lf 7969822190145161576596) (lf 129207314768011) (lf 139104933028053) (lf 13825253454)) (node (lf 1368103) (lf 133605092909203) (lf 3522847) (lf 1368103)) (node (lf 797232803100295312) (lf 53332555816989) (lf 3424615) (lf 797232803100295312)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 6376054863) (lf 3424627)) (node (lf 5570224147) (lf 1745097) (lf 130307900154029) (lf 133051511095326)) (node (lf 120409073868947) (lf 52232238784527) (lf 2072701) (lf 133055537627226)) (node (lf 15637881001) (lf 9003002018649834406036) (lf 3440955) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 3825655849) (lf 827491) (lf 3416479)) (node (lf 30238247673875) (lf 963883583378350214) (lf 132506789224625) (lf 16644333688)) (node (lf 10805829775) (lf 44535523123217) (lf 8658067553) (lf 10805829775)) (node (lf 8633913990596238000266) (lf 136903762043093) (lf 3359055) (lf 8633913990596238000266))) (node (node (lf 112711552966797) (lf 172627285327898) (lf 66528037642343) (lf 9664462864)) (node (lf 100615985488007) (lf 1663051) (lf 2007157) (lf 126456320278586)) (node (lf 1368227) (lf 63228026200147) (lf 3482023) (lf 1368227)) (node (lf 97318524510351) (lf 121510733439179) (lf 3318163) (lf 97318524510351))) (node (node (lf 113811198697611) (lf 1499311) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 1269787) (lf 1053962173263995018) (lf 1135041812513849524) (lf 133054732320846)) (node (lf 56628540203047) (lf 1089988771796639890) (lf 3326245) (lf 56628540203047)) (node (lf 32439284441139) (lf 121510733455517) (lf 3359083) (lf 32439284441139)))) (node (node (node (lf 10134560903) (lf 16443220149) (lf 70925010313297) (lf 3228021)) (node (lf 10403094675) (lf 56630151028807) (lf 1080994218401956012) (lf 12215148598)) (node (lf 8043618172539944263818) (lf 12322848423038629232654) (lf 139104664527069) (lf 15435874400)) (node (lf 58827026571307) (lf 12617996333166656798742) (lf 3350935) (lf 58827026571307))) (node (node (lf 5033385995) (lf 8120639513) (lf 1612345848116297798) (lf 3359103)) (node (lf 30238247673863) (lf 5973352521) (lf 132506722107568) (lf 11677728814)) (node (lf 10671546511) (lf 62127843418129) (lf 1056889) (lf 10671546511)) (node (lf 15906218155) (lf 136903762043033) (lf 3490127) (lf 15906218155))) (node (node (lf 25840603766799) (lf 103916399648939) (lf 136905372803303) (lf 100065759117336)) (node (lf 6715326495144419672198) (lf 129206509478091) (lf 68727329415253) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 102158438002440724053245970) (lf 3211535) (lf 10773348927599370633250)) (node (lf 11745452199) (lf 120960977617098) (lf 3473761) (lf 11745452199))) (node (node (lf 6420178585566483398790) (lf 2621496) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 50031738740763) (lf 7315628109) (lf 13872528070710125068344) (lf 14362083414)) (node (lf 8486322024707362447522) (lf 6241820755) (lf 3440943) (lf 8486322024707362447522)) (node (lf 63225878437907) (lf 139103053717661) (lf 3506539) (lf 63225878437907))))) (node (node (node (node (lf 1335431) (lf 8929061901273753084066) (lf 6510338139) (lf 3375473)) (node (lf 97317584773261) (lf 21475885112) (lf 62129722712109) (lf 117658348077086)) (node (lf 120407194837147) (lf 15906513101) (lf 136904835801273) (lf 133055269191766)) (node (lf 11879653543) (lf 14832804051) (lf 3408183) (lf 11879653543))) (node (node (lf 13355835527) (lf 1396146674501730326) (lf 63229100089443) (lf 3424633)) (node (lf 12013756563) (lf 113812943986823) (lf 1657395039200706664) (lf 14362632278)) (node (lf 1302559) (lf 114363102478534) (lf 139104597409980) (lf 16912449632)) (node (lf 58827831861259) (lf 118211661586583) (lf 3506497) (lf 58827831861259))) (node (node (lf 11476787339) (lf 136901614280857) (lf 128108608413863) (lf 3506559)) (node (lf 118207768879251) (lf 14564335817) (lf 1666395641519685682) (lf 12214599734)) (node (lf 88521290514576) (lf 132505178595529) (lf 3187075) (lf 88521290514576)) (node (lf 15906218125) (lf 1117012018828214424) (lf 3539287) (lf 15906218125))) (node (node (lf 87420906365067) (lf 139100906021037) (lf 136905372803241) (lf 136349643374616)) (node (lf 101715094462601) (lf 129207314800843) (lf 136905641320629) (lf 117661569302606)) (node (lf 1482921) (lf 120410819158163) (lf 3440927) (lf 1482921)) (node (lf 132503030849681) (lf 1810525) (lf 3342691) (lf 132503030849681)))) (node (node (node (lf 89070240874630) (lf 7852171315) (lf 6376087639) (lf 3539313)) (node (lf 7674638256168252833928) (lf 811075) (lf 132507057873069) (lf 126454441230366)) (node (lf 120407194820755) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 126458467762266)) (node (lf 11879653513) (lf 16443449557) (lf 3522871) (lf 11879653513))) (node (node (lf 7305658333200028598407) (lf 12416639127) (lf 128658297348258) (lf 3219847)) (node (lf 810733705035423890) (lf 118211393151111) (lf 132507057856721) (lf 1335392)) (node (lf 1288081172555022350) (lf 113813011087502) (lf 1056863) (lf 138554572243056)) (node (lf 6862972516324592599178) (lf 118211594469526) (lf 3227973) (lf 6862972516324592599178))) (node (node (lf 13624500363) (lf 32439015923739) (lf 127558852591782) (lf 113259361976336)) (node (lf 118209782161559) (lf 14564270217) (lf 134156727763122) (lf 117660227125306)) (node (lf 352291) (lf 132505178546321) (lf 3350935) (lf 352291)) (node (lf 166029410254862) (lf 12765570287955625000986) (lf 3473755) (lf 166029410254862))) (node (node (lf 113810124972175) (lf 1532087) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 7969822186296669536392) (lf 1053962173398221003) (lf 139104933028021) (lf 126457662455886)) (node (lf 30239724216359) (lf 133605361344659) (lf 3178789) (lf 30239724216359)) (node (lf 1080961229026328720) (lf 68725718605853) (lf 3457383) (lf 1080961229026328720)))) (node (node (node (lf 4764917767) (lf 12685090997) (lf 6376054815) (lf 3473779)) (node (lf 3422773267) (lf 1745101) (lf 139104396091597) (lf 136350046027806)) (node (lf 120409073868939) (lf 12322848423588720623686) (lf 1711438235534524524) (lf 136354072559706)) (node (lf 15637749897) (lf 1761367) (lf 3473723) (lf 15637749897))) (node (node (lf 1138699) (lf 3825655833) (lf 893029) (lf 3473789)) (node (lf 47830433718291) (lf 1035941177416278150) (lf 132506990739664) (lf 113261375242286)) (node (lf 87421577519247) (lf 62128917192783) (lf 1056893) (lf 87421577519247)) (node (lf 1417261) (lf 119311441764505) (lf 3408207) (lf 1417261))) (node (node (lf 918828892453707914) (lf 12685107379) (lf 62129454243913) (lf 131951059927056)) (node (lf 118208171532423) (lf 58829979639883) (lf 68727597867123) (lf 131953878499386)) (node (lf 1400995) (lf 63228026216531) (lf 3514795) (lf 1400995)) (node (lf 11879702695) (lf 121510733439131) (lf 3375457) (lf 11879702695))) (node (node (lf 113810124955783) (lf 1499295) (lf 129758144512202) (lf 131951865233436)) (node (lf 32437673631771) (lf 1679437) (lf 1135043461982617780) (lf 136353267253326)) (node (lf 56628003266567) (lf 1089990970819895442) (lf 3457321) (lf 56628003266567)) (node (lf 63225878454323) (lf 139103053766861) (lf 3391851) (lf 63225878454323)))) (node (node (node (lf 11208302727) (lf 16443154581) (lf 12987084341976450695256) (lf 3309941)) (node (lf 14161191059) (lf 56630687948871) (lf 1135037413930401964) (lf 12483584058)) (node (lf 6936696433977169445004) (lf 114912858300615) (lf 139104664527037) (lf 15704342624)) (node (lf 58827831877675) (lf 12617996332616565440534) (lf 3375425) (lf 58827831877675))) (node (node (lf 9597722763) (lf 66524279021593) (lf 1612345848116297766) (lf 3383707)) (node (lf 47832447000599) (lf 14027399367) (lf 1085497268139327664) (lf 102266795671606)) (node (lf 720663361889681550) (lf 62127843385361) (lf 8657969249) (lf 720663361889681550)) (node (lf 12685025453) (lf 136903762026649) (lf 3539279) (lf 12685025453))) (node (node (lf 43432789811215) (lf 12550824107) (lf 132506789404873) (lf 113259898847256)) (node (lf 7896026202252887867526) (lf 113813212455051) (lf 68727329415221) (lf 14362001475)) (node (lf 1384611) (lf 120410953392339) (lf 3490065) (lf 1384611)) (node (lf 11745419407) (lf 990912328639266970) (lf 3490145) (lf 11745419407))) (node (node (lf 7600842263877932630150) (lf 21475885112) (lf 129207784521898) (lf 100066161770526)) (node (lf 50031738707987) (lf 14027432139) (lf 13872528070709319761976) (lf 14362124374)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3457327) (lf 8486285992611741450374)) (node (lf 133602945179827) (lf 139103053652125) (lf 3539307) (lf 133602945179827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a398c3690751 0x10f2399c3370816 0x10fa39ac289051e 0xa6239bc14d02a6) (w 0x18fc2f44739858e 0x158e31f85628e77 0x17b42bec6290af9 0x1c7422a87248e7b)) (q (w 0x1d0631f859e8e7f 0x1f23a1c0fd0255 0x15642d44745808e 0xa142ab85a68e8f) (w 0x18a431347498ad6 0x18a430445a38b46 0x10b422546098c4e 0x1d361dd82988e97))) (q (q (w 0x176a3a7c63f0af1 0x12b22edc6270c52 0x115427d462788aa 0x1d4e2b185d68ea3) (w 0x155c323c6470a61 0x1d5e097856b0eab 0x1d662ad863d0a61 0x18fc312475b8c4a)) (q (w 0x1d7e11e84fc8ebb 0x1d4421e873b0c49 0x18fc2c8476188aa 0x1d963ad84fc8ec7) (w 0x17ba2d1c5a30509 0x1d6c3a847678aaa 0xa143a085788eb7 0x1d763ae85848ed3)))) (q (q (q (w 0x11b23b5c2e707b9 0x8c196446d8316 0x1dbe17f87388edb 0x18fc3034771865a) (w 0x15b62ac856c8ee7 0x156c3bac59f0505 0x157a3bbc5310c7a 0x1d3c3ba455f8bc2)) (q (w 0x1d3c3034779839e 0x15fc30685688ef7 0x1da63b481cc8efb 0x1bea066c0cd0759) (w 0x1c323bfc4070812 0x1dfe3bf86fd081e 0x7223c0c0fd0259 0x1d4034803f03e2))) (q (q (w 0x1dc4197403f808e 0x2c01f816a8393 0x101c2068688807f 0x1c34209868a8ee3) (w 0x68c0e747718ee2 0x1e1633e86810f07 0x1e1e15f82c70759 0x12942f4c7730bd1)) (q (w 0x1e2e1a182988f13 0xa023c6c2bf056e 0x1e462ad878f8b3e 0x149a3c9c2110409) (w 0x167a3cac1bb037a 0x122c25b47978ec6 0x1e6e1c2876e8f33 0x14423cec52f0505))))) (q (q (q (q (w 0x122c23b479f877a 0x18cc31a85d88f43 0x1e8e23285088bb3 0x18c23d2c6a7001d) (w 0x15e40e847a78ab6 0x15442d082828af3 0x169c14147a98c66 0x10842d3c5df0aae)) (q (w 0x177e2f085de8f57 0x15e22ddc60d0b75 0xa0c2bcc59f0ab6 0x1ebe2a1868a8f5b) (w 0x16f23d8c5430cc9 0x1ece2c085bd8bc2 0x16223dac5430ce5 0x1d4c21047b78aa6))) (q (q (w 0x18cc31a85a08ea7 0x1eee20786888f73 0x175c3dec63f0b91 0x1f062ab85988f7f) (w 0x15943e1c6350b25 0x1f063e085d08f8b 0x1c9a3e3c5430da5 0x1c323e4c5430a6e)) (q (w 0x1aac00747cb8a86 0x1f36357800e8d57 0x16c234fc69f001d 0x1f3e2ba82910a9e) (w 0x14c23e8c2ad064d 0xf8a2a9c5530c86 0x1d32321c3f705b6 0x1cc374474d876e)))) (q (q (q (w 0x15542bf47d38d56 0x1f3403986ea8fab 0x1b9c039800e8faf 0x1a9e3eb84090d4e) (w 0x1f6620584150df9 0x1d3c31846a78d4e 0x1bac03d86bc8fb7 0x1b9c03d86b88fbb)) (q (w 0x1af23eec7dd0812 0x46a3efc6b90812 0x1b9a08dc11d0012 0x1a1a08ec685082e) (w 0x47608e8419082a 0x89a3f0c63f0b09 0x1f842cf47e38eba 0x155c2c647e5844e))) (q (q (w 0x170a3f3c56b044e 0x1fa62b385c38c52 0x1edc2b347eb873a 0x12b42ac860e8fdb) (w 0x167a2d4c5a90fdf 0x1a7400747f18eb2 0x15fc30686448d3b 0x15642c1457f8a62)) (q (w 0x16e23f9c1d10c8b 0x8e438447f58b86 0xfdc14c47098d86 0x18ce31a86328fef) (w 0x94a2abc5570ad5 0x15ae2cf855b0b22 0x1b1c2c8c2390e49 0x1fee2d682908ff3)))))) (q (q (q (q (q (w 0x153e0ae854f0ae9 0x14322bac2e907c5 0x102434547fd89c6 0xe9c19747ff882e) (w 0x1b4c20486ce9003 0xa1e3f282869007 0x94c3f2c7c30b0d 0x17662ec8422900b)) (q (w 0x172a403c4e30999 0x138c28448098c6a 0x20362dd85689017 0x1174380480f8636) (w 0x125c25d48118e0a 0x150c29e87249027 0x205e2a186fc902b 0x162240cc0c701dd))) (q (q (w 0x12403e457d8afa 0x16e240dc32d064e 0x106433e481d8c52 0x1eec343481f8d6e) (w 0x105c20986fa8f77 0xba41ee46fb8f76 0x1d263a4812e8f77 0x3a410c5e90959)) (q (w 0x1a8c007469b8d36 0x1bf420686868d47 0x103434748238ffe 0x109c34848258e3a) (w 0x109c38f48278d2a 0x209e413840d0e46 0x19ee357840d0cf5 0x1abe33980f90e19)))) (q (q (q (w 0x20a60e8877d025d 0x20ae1ff826b0245 0xd8e1db83630755 0x12f20bfc15502fd) (w 0x182a416c2c7059a 0x20c6256882f8aaa 0x20ce0dd81c508f5 0x17d241ac3070941)) (q (w 0x20e631288378c7e 0x1826252860909fd 0x95241dc2b10659 0x15e4142483d8346) (w 0x20fe0ba85798a5e 0x9fa420c6290c29 0x18fc308427f8a5e 0xa043a085f48c7f))) (q (q (w 0x1d060c681ec8beb 0xa020bec18902f9 0xfc428c88438f72 0x20dc31848458a5e) (w 0x18fc303484788de 0x184c31a85869093 0x14643d386109097 0x14bc0fd84c50c23)) (q (w 0x21362ed84228f4f 0xcb2427c62509fd 0x115430448518662 0xa02304c52f0906) (w 0x1044386456b8ad6 0x18b42a248538dd6 0x21560ae80010ade 0x1a5a42bc3b309f9))))) (q (q (q (q (w 0x18d4309485989ae 0x217631f862490b7 0x17aa42fc52f0f1d 0x1a62430c6130c6a) (w 0x14bc3bc485990b2 0x2432c1a310c7 0xae22a2c5470a8a 0xecc2114547857e)) (q (w 0x156c2c2822490cf 0x732434c62503e6 0x43c3e6486b8faa 0x89c3ae84fe90db) (w 0x16142ad885e8ebb 0x21be11b885f844e 0x151c19548718166 0x1e442c24547865e))) (q (q (w 0x21ce31a857a8b0b 0x161411245938b26 0x8dc11c86668b0b 0x1e5e3cb82548ccf) (w 0x21122fac5f508e9 0x135c205866f0472 0x1c8c20586f4908b 0x1b1c20586c08deb)) (q (w 0x1c9420586f68d83 0x1be420587268def 0x21de08983e090eb 0x214c203840b0dd1) (w 0x21e61f3851890a7 0xa6243dc3f10a31 0x15642cd487d868e 0x166e297887a8ab3)))) (q (q (q (w 0x215a43dc2370cc1 0xecc42688578476 0x10c60ad8430909b 0x94c43fc7630c61) (w 0x220e2aa858a9103 0x221637584090dcd 0x221e3ec877f05ce 0x176e21185db09fd)) (q (w 0x12b2427c455109d 0x15e2444c52f0682 0x115427f488b8472 0x223e2458478911b) (w 0x1a122dac7730b69 0x1a2a3b9c40b081a 0x1dce3b986eb0832 0x1492448c77105ce))) (q (q (w 0x14bc2b5489389aa 0x149244ac1fb0ad7 0x8e437b48978916 0x196420686649133) (w 0x15542d282829137 0x103433f45558c16 0x7ec264460b8d8e 0x1fde1f987f6913b)) (q (w 0x1f64442489f87ba 0x19ee33d800e910b 0x5742e0862d0add 0x228e43986129143) (w 0x229626184811125 0x19f635e840d0cf9 0x1a42453c11507c1 0x942454c71f081a))))))) (q (q (q (q (q (q (w 0x18342fd47e58fca 0x1492456c5971157 0x2252457c52b043a 0x220c2f748b181ea) (w 0x220e45682548bdf 0x17da459c1a308e6 0x102c35148b58c6a 0x201411148b78f9a)) (q (w 0x9544568470900b 0x22ee44184749173 0x12aa45ec38906e9 0xd1c19648bf8902) (w 0x185431485f89183 0x230e261846f0c2b 0x73a462c82f1111 0x17da3bdc8890ef6))) (q (q (w 0x11d40e785f790e6 0x1f5c20387d290e7 0x1f4e429831100ee 0x231e36884070da5) (w 0x1c3a464c481096d 0x1c42387c71d080e 0x1bba465c71f080e 0x1702377c71d0816)) (q (w 0x176a2d6c5ad0c5a 0x73a2e0c34108aa 0x154630985510af6 0x1a6a2edc1fb04a1) (w 0x13fa309c07700f6 0x14bc44648cd88a6 0x233e241851a911b 0xf92468c2a30759)))) (q (q (q (w 0x120c25548d386d2 0x18a631485ec91ab 0x1cf60e6873d0881 0xeba46bc2ad065d) (w 0xa6246cc029005a 0x1e1c1d588db871a 0xa8c19348dd860a 0x12ec0c8846a91bf)) (q (w 0xabc1d74191896e 0x89c2be81cc91c3 0x238e1c382988afb 0x1424288821b09e9) (w 0x239e09a832a91cb 0x7be0f8816503dd 0xf8c18288e311b9 0x184426341f18546))) (q (q (w 0x11ba308c52f03f6 0x135428448a5914a 0x23ae229851091d3 0x11a2476c2110495) (w 0x23be284850d032a 0x14bc25685e90881 0x14bc423851a8bd3 0x4de09b832e908f)) (q (w 0x120c0e787db0a35 0x73a3edc52f0346 0x1fbc2c147d58faa 0x196e32d800e8b07) (w 0x156e2ad86310a35 0x11540ba8821087d 0x57c00747ef8a5e 0x20860d188b882bf))))) (q (q (q (q (w 0x149245cc7cf02b9 0x156412948f1871e 0x1bc4205871e91e7 0x1adc20586bc8de3) (w 0x169e2d3841e91eb 0x1cc09f804d065d 0x3363a680cc91ef 0xf8447cc3910995)) (q (w 0xb9c19348fb86ca 0x14240ca850c91fb 0xebc16083aa91ff 0xf9418083e09203) (w 0x18d631a85649207 0x1f1612987c50259 0x1902482c5430e41 0x14c41e689079012))) (q (q (w 0x101c29a83eb1213 0xb2415f844e87d7 0xf7402682f28a6b 0x1fb4097490b87c2) (w 0x14dc140490d844a 0x2446184849e921f 0x156e1e6855b0b91 0xd22e4c48308dd)) (q (w 0x64c162c021058a 0x244e22e84bc8327 0x1d0c2e5c6350b95 0xa1231ac0fd07a2) (w 0x70c4884915847a 0x156a488c4bd096e 0x18342e7455b8a66 0xb5c23a83cd0bf6)))) (q (q (q (w 0x17ee07b812a8b9f 0x245e14c835f05e1 0x23c046801b0069 0x246615683ae8037) (w 0x246e19680251035 0x13602680450655 0x1862320c6410a61 0x18662e884c30bc2)) (q (w 0x18f23aac7550ba1 0x1f3a31ec5310f22 0x133a1c0c15d0702 0x154c2c4479183e6) (w 0x13543c84553844a 0x21e04380508b13 0x4ba3c8c7ed0449 0x4aa3e7c39b0fd2))) (q (q (w 0xf9c2d347e98fd6 0x16c62d882908fd7 0x146a48ec42508fd 0x10f23dcc2810f72) (w 0x12bc28447898f12 0x1d5e0608756923f 0x1922490c0c1025d 0x21fc28d48f391e6)) (q (w 0x1d1c487492384a6 0x163e2d5858e924b 0x16ae1d4802b0755 0x249e1958027064d) (w 0x23841578023065d 0x168e2d184fe9253 0xcdc39985b50949 0x16ac15b83a88b6b)))))) (q (q (q (q (q (w 0xc9c49382b88e67 0x24b619b84209257 0x1442497c0c10255 0x24c6231844d0312) (w 0xa42499c2290999 0xb415a45af8b5e 0x114249ac44b089a 0x1422236c44b08da)) (q (w 0x138c292493788ba 0x24ee1d885a69273 0x10f249ec2dd1255 0x3f41e8493f884a) (w 0xa462d682909283 0xf922d6c5e10ba1 0x23cc29845d1822e 0x11dc02782f08bc3))) (q (q (w 0x20742f648f388f2 0x14c448383ce8bdb 0xa7c18b481d81f6 0x9740dd81ae920f) (w 0x1f1602f87c49287 0x12da4a2c2ad0751 0x203c096494788ba 0x56c217480f80be)) (q (w 0x82e0ac820a885f 0x10ca0bdc15502f5 0x564104443382b6 0x6be0ab81ae8413) (w 0x6d20d8c1570361 0x55c0d941b582ae 0x6060aa81808367 0x812103c159040d)))) (q (q (q (w 0x5643c9420582b2 0x1f4e3e987708f27 0x5f2309c0730c25 0x1504482417d82aa) (w 0x250e0ac8942920b 0xb623a8c5390ea1 0x10e427042d98516 0x122621b84888873)) (q (w 0xd721adc28d06b5 0x54c214435d851a 0x54e0a9842a8853 0x208a215c7dd1045) (w 0x31c1b144e18d4e 0x1a9e02a882a86c7 0x1d0a3eec53b10ad 0x14e43b047438826))) (q (q (w 0x16d629f85b48ec3 0x169a29dc53b1099 0x1064407482b8a86 0x213629b8776901f) (w 0x22e0c53f0b81 0x1534000454b8a96 0x62a480008a9b 0x5722a4c56f02b9)) (q (w 0x15cc0ae456f8ae2 0x6162bb818482bb 0x612298c6490a61 0x18b42f241858c1a) (w 0x631780008ae3 0x15ba2b9c6230c39 0x188c2d7456f8c46 0x152e2ea854a8aef))))) (q (q (q (q (w 0x3a2a6c59d0a99 0x58c007415582aa 0x56e0ad800e82c7 0x3a0abc157001d) (w 0x584007415982b2 0x1676358800e82c3 0x3a2d7c6b3001d 0x1c0b5400f8d6a)) (q (w 0x2e005816a800f 0x10a2006c00d02d5 0xa3c0a9416b851e 0x5ae21a816a82a7) (w 0x10aa0a9c43502a5 0x105c49744298fb2 0x175620986348857 0xdca2f2c5390c4d))) (q (q (w 0x183605581590566 0x16da30ec2d7120d 0x11ac25e46239012 0x11ae24f81c302ca) (w 0x562115c22b0f25 0x2452313c00b000e 0xb5c484462d8e8e 0xdcc05584cc8c5f)) (q (w 0x192618484ba8c6b 0x642358c7470505 0xb6c49546b3892e 0x1f662c782248d6b) (w 0x134a42bc38711f1 0x4b247cc4cd0712 0xbd2483c31d101a 0x242619683270092)))) (q (q (q (w 0x12dc25e81c3093d 0x14a40e2849c893f 0x245619884aa893b 0x134a3d4c7a90a35) (w 0x15342f3492f884a 0x252602381b28bcf 0x252e25b84530b45 0x133a487c59f121d)) (q (w 0x4fa4a6c1f306a6 0xd4c497494f8166 0x21fc12a492f83e6 0x12dc24087a890ff) (w 0x22d423747a988ba 0x254e42085b892a3 0x16b42f849558986 0xa7c21e83cd12af))) (q (q (w 0xae4196495985ae 0xbd44adc0490006 0x12824afc92b12bb 0x11dc23f8961837a) (w 0x251418f843112c7 0x179c0b549658752 0x11bc45585c492cf 0xb5c14f84270732)) (q (w 0x20e42e4496986ae 0x20e626b84270ea2 0x1276276849d0a49 0x14924b5c2330501) (w 0xb541ee496d89da 0xb9c4b1496f86a6 0x25c61a983aa92c7 0xa124b9c4d50a19)))))))) (q (q (q (q (q (q (q (w 0x16a414149758b52 0x25de10e852a8b53 0x173210ec21d09e5 0x18641e644f39082) (w 0x186622984b68b9b 0x876292821d0a55 0xd72316c62d0bfd 0x32c1d542918522)) (q (w 0xff41ff829886bb 0x23c61c688f087fb 0x2941bb4979843a 0x112a4bdc3ad0752) (w 0x12da22fc2a908be 0x12e24bec2c3057e 0xeb24bfc4bb0592 0x10b423b49818196))) (q (q (w 0x13a41b084ca9307 0x13ae27584cc930b 0x1314261809906b5 0x123417084768133) (w 0xbf417d846e86b7 0x1144161844c85f7 0x261e12d852a85fb 0x132a30cc6190879)) (q (w 0xc0447949898a3a 0xeb24c1c42d1306 0x25f41d4498b8566 0x4ae3a9812a931b) (w 0x1d4e16382cd0f31 0xdd24c6c48b131a 0x127a4c7c3e30152 0xa7c1cc4991859a)))) (q (q (q (w 0xa54154897a9327 0x25c60598970932b 0x2405482f307c5 0x24524cbc90b06ea) (w 0x26c05849158902 0x143204dc0f101e6 0x66412840f392d6 0xfe41fa829892d7)) (q (w 0x11fc184896087f3 0xb40bd496188ee 0x266e24b85249333 0xf8c1a982d51149) (w 0x266422548a587c2 0x14441168999889a 0xa624cec44d1262 0xed414c499f88ca))) (q (q (w 0x12c0d749a18772 0x125623b847f092a 0x262a4d1c4610895 0xb0449a498b81b6) (w 0xefc14c49358896 0xe4447249a58782 0xe341828738934f 0x263e4c783dc8e73)) (q (w 0x26a624988330a55 0x142a4cec45d1339 0x14a24d5c4ef0482 0x14aa4d6c4ef04ca) (w 0x90c288426b84d6 0x26c60c68510935f 0x26ce24584670972 0x13d24dac1b903d9))))) (q (q (q (q (w 0x264a27ac46902ce 0x714294499386ae 0x8a41308204936f 0x142c2678211014e) (w 0xc2418183dc9373 0x26f618282989377 0x24e24dfc4990a4d 0x1fdc4e0c299092e)) (q (w 0x18d426549c386ca 0x2716156844a8c6b 0x271e19382c11255 0xeb24e4c3850ed5) (w 0xa623b6c2af0eda 0x10c423b49cb8712 0x13241078438939b 0xe243b549cf8986))) (q (q (w 0x127414c49d18722 0x1fdc4b68298893b 0x1354119850e92db 0x274e023832a8a1f) (w 0x27224eac2eb08fe 0xec441549c9871a 0x276618f83dc93af 0x236a4edc2950805)) (q (w 0x29c1f049dd8602 0x16419549df899e 0xd8427284ca93c3 0x1f4418184b689cb) (w 0xc9a4f1c34308ba 0xd0c43e49e585ba 0xd1c232849e90fb 0xd1c46f49e78532)))) (q (q (q (w 0x27a61b683aa91bf 0xa6249ec2931279 0x27ae245875311e2 0x11ae0c8830308d5) (w 0x238a4f6c2d5065d 0x114c24f48e38602 0xcac14d82db087a 0xac419749ef865a)) (q (w 0xeb4052894493e3 0x28448c49f3855a 0xb3423649f58152 0x1ac430d446d8896) (w 0x268e15289a28d63 0xa624fbc23104f5 0xd5c1cd49f9860e 0x26063a6898093f7))) (q (q (w 0x1a6a4fec3570731 0xd5c3e749ff85d2 0x1d6442747cf8176 0xa8c3b6881a8eb3) (w 0x1f063e08254909f 0xa4c16087531211 0x175605c85d49403 0x280e29287390a11)) (q (w 0x1422502c0b91219 0x119425b8a078a3a 0x282e2ac82549413 0x10f2506c58f044d) (w 0x150c3bb4a0f8bde 0x12dc28085248eef 0x1ddc35e4a11892e 0xa641c2890a8eef)))))) (q (q (q (q (q (w 0x28562a5861e9427 0x55250bc0fb079d 0xf9250cc029014a 0x286e1b583af064a) (w 0xcba50ec3ed1055 0x287e47082af07b6 0x28861d683850391 0xa0a511c8e1055e)) (q (w 0xd3440947978f2e 0x64c0cb85109027 0xe144ef4193858a 0x277e484838d071e) (w 0xf0c063836d1231 0xa5c4ef43c3878e 0x132a1e1c3c3078f 0x27b24efc38f070a))) (q (q (w 0x26e41f049ed80b2 0x26e622e844b0866 0x14a2512c38506e5 0xd6c4b04a278426) (w 0xf8c05483dc92c3 0x2340c782c49453 0x11542d140898112 0x48404e8124811b)) (q (w 0x65c168801a813b 0x70c2954125811e 0x62c0c0418f837e 0xb161668298832f) (w 0x80e10184e70999 0xa62273c1bf0975 0x11ea2d1c643054a 0x224414c81990612)))) (q (q (q (w 0x10bc1c782550ed6 0x167c26984cf0ec6 0x14bc44a82810e46 0xeac4fa80a701ea) (w 0xdac05083af0546 0x45436988230ee6 0xef43324a2b8ee2 0x28ac516c2370ff2)) (q (w 0x1dc41b580a10756 0x21fa515c60b1046 0x146623d85190332 0x268434b823b1161) (w 0x1dcc16d874d1136 0x21fe20688230ee2 0x21641f888510a75 0x19f229dc6970d32))) (q (q (w 0x163c113817504e2 0x25e4240846f0bfe 0x238405980230a76 0x229c335867b055e) (w 0x109c43f8681021a 0xf6417482d50982 0x8ec44888a907b6 0x1d3444d89a10d2e)) (q (w 0x208c3b8877305b6 0x2cc3ec410d881a 0x19ec3ee88e10c56 0x132c0f980a709aa) (w 0x10bc086869509a6 0xf6c17488910876 0x226c4d086970476 0x1dc43b982db0e9a))))) (q (q (q (q (w 0x133a086c40d1046 0x114c1c784ff10d2 0x114422781c90866 0x2cc33d88d90046) (w 0x1a3c48c89f5055a 0x1a5c44d823b021a 0xba41ed89a10e9a 0x208c297889105b6)) (q (w 0xec420687710ee6 0x1a4c0cc877a821b 0x114c1a1830708f6 0x192c33e82990866) (w 0xd7c3c38451089e 0x94036807906d2 0x11433d89290046 0x1f44156832f00b2))) (q (q (w 0x1dc43b9882313ea 0x1e1c4fc453b881a 0x182a3bdc8fd08ee 0x21460ba87d984de) (w 0x19f4434c78503a2 0x2094197805900f2 0xda4218877b1152 0xabc470835f0a76)) (q (w 0x208c3b98771081a 0x22c641788d490ff 0x235426188930d31 0x25e6297860f0c36) (w 0x19143bd88a9104e 0x21fc34988250862 0xf8c1a183070a76 0xcc43c387390532)))) (q (q (q (w 0xda41af8695124e 0xabc47083ad06a6 0x1a2c3b887731046 0x25e6505897890ff) (w 0x27661d788dd13b1 0x133c28d81f31101 0x11ec4b2851b8902 0x18de45886369103)) (q (w 0x1a0444088a9119e 0x1a6433d81170096 0x1fdc07a80a10b56 0xf941f3838d0722) (w 0x1a4c198852f07ba 0x1dc414c835f13b2 0x182a440c8230ee6 0x284086867b01b6))) (q (q (w 0xc7c1d4873907c2 0x1dcc4ec888105d2 0x208c14c835f0d16 0xd141a4834b0ee2) (w 0x28433d43458ee6 0x1e22458c3df1103 0x109c42c87610836 0x106e34b84550a5e)) (q (w 0x20823b0c3dd0ee1 0xc3c34088218902 0x259607a83d7022e 0xd143b980690655) (w 0xabc036832893f3 0x28be32281ce8653 0x1862518c3e50ee1 0x1f542cb46198ece))))))) (q (q (q (q (q (q (w 0x166a519c1a3107a 0x95426a87630c62 0x11ec2188199099e 0x28cc4548495146b) (w 0xf741c682990612 0x4241d586810cd6 0x3d40508115014e 0x227c33e86991462)) (q (w 0xcac151805900e2 0x1a2c3b8836b064e 0x208c1a287730fa2 0x12544fc867a892b) (w 0xd143b988230652 0xabc036832c8653 0x15c0a28088892b 0x11ac2948191038a))) (q (q (w 0x4241d589a1071e 0xab41b583d90142 0xa8c14c83631122 0x125433d82db065a) (w 0xca41748823068a 0xf82044c7730ee2 0x8cc49241098fee 0x11ac4f7850d0be6)) (q (w 0xf841c68391124b 0xb6c14c88fb104e 0xab44128891085e 0xa8c04481090d32) (w 0x125433d836b065a 0x1dcc19482e9068a 0xf82044c7711046 0xb6c4fcc299071a)))) (q (q (q (w 0x133c0b384f6946f 0x112c227843302f6 0x1f7631287dc89ef 0x2844488991146d) (w 0xc941d782db0752 0x125433d836b0112 0xca41748823068a 0x98a51bc7730ee2)) (q (w 0x12dc13d81b30a46 0xf8441682cd03d2 0x28c0698a370212 0x1c41d483af0142) (w 0x19ec1b58089064a 0x22441a28823092a 0x1dcc3b8832905d2 0x113c0b681d08113))) (q (q (w 0x2342cf868f0e9e 0x164038867d050a 0x1a4c1a2852f065a 0x268434b83b10112) (w 0xca416d88230752 0x1a5c11d87710ee6 0xb6c41183a91342 0x28de3b887730652)) (q (w 0x208c06980db0cf5 0x34c51b860a81a7 0xebc1dd82cd1136 0x1dc419482e90752) (w 0x36e41187730546 0x229645a885b1149 0x115416989a10d2d 0x34c30542d388a6))))) (q (q (q (q (w 0x28e624a867a946f 0xd1441180db06d6 0xca43b9877105d2 0xebc0868a3681b7) (w 0x1dc417488230752 0x9d433e4a378ee6 0x22d423a81a31477 0x209c22a843d0bd6)) (q (w 0x22a421d842f130a 0xab43474a3d9046 0x43434b860b147a 0x229c1d58681076a) (w 0xa6c157867b0142 0x1fdc1af83e1146e 0x1a2c41180db0532 0xba416d889105aa))) (q (q (w 0x1a4c3b987710652 0x106c34a40db8112 0x29c1d584d31342 0xdac34c84830142) (w 0xf841f388468837 0xdac20d88fb104e 0x2094217867b0532 0xa6c15682af0546)) (q (w 0xb6c16a868b1046 0x120c3b9877105d2 0x22434980db0d32 0x28fe19488911152) (w 0x1a5c41c84d30d29 0xebc1d889a10146 0x10bc51c836b0752 0xb541a288230876)))) (q (q (q (w 0x1dcc3b882e905b6 0x1a4c19488911152 0x28fc06d86990112 0xf0c16684f69073) (w 0x28c2368433078e 0x27cc1d789a101a6 0xcb433d807106d6 0x1dc43b98823092a)) (q (w 0xf0c41c88248787 0xba404480db147e 0xd14194889105b6 0x1822044c7710ee6) (w 0x264423540db8682 0xc9c41183a91342 0x24a445843298ee6 0xd163b887731046))) (q (q (w 0x1ce41a28a3707c1 0x8ec06d86930652 0x1a2c3b880d30c16 0x22a434c80890c96) (w 0x1a5c1d783b10876 0xea43a6889b1342 0x1141ef40db9046 0xba4193832f0e72)) (q (w 0x1dc43b980db0653 0xd1206dc8230752 0xc9c19483458e72 0xea41d780db05b6) (w 0x36e3b887731046 0xf0e1a085d9119d 0xf0c34981db0975 0xf9c45486990a5e)))))) (q (q (q (q (q (w 0x192c345882311ba 0xa6403e83090112 0x1d8446e838d0656 0xa8c04483b1074a) (w 0x1dcc41180db055e 0xeac05083e4878f 0xabc3b8867b078e 0xf1e411877301b6)) (q (w 0x166c26a80f310b1 0x17cc2f587470c66 0x1422079c6990a5e 0x219c44d4495934e) (w 0x244406785df0662 0x166c349860b0c72 0x1a5c42c84550f4e 0x3cc21e8453092a))) (q (q (w 0xa6c34c852f074a 0xa8c1fc866b07ce 0x1a2c3b888230ee6 0xa6442b88270d2a) (w 0x45c18288dd0d02 0x10bc3b88a31009a 0x1dcc06d82a30876 0xf1c3dd83c71046)) (q (w 0x211a067c7710ee6 0x249434c86930906 0xe3442b8391104e 0x10bc454869907ce) (w 0xc9418f82d50876 0x33c15182db0532 0x1dcc41180db0ee2 0x1a4c4d0846a81e7)))) (q (q (q (w 0xf84050841b0756 0x10bc454868b01e6 0xb6c18f829b0876 0x33c174867b0546) (w 0x208c06d82af0ee2 0x13d447740cf8ee6 0x212425240db91ca 0x1a5c42c84550986)) (q (w 0x137445c40f38a5e 0x11c4261819f09be 0x19ea1e3c8370c7e 0x130a20dc07500f2) (w 0x1914434445590c2 0x2444229843d0be6 0xf8c02c80750cfa 0xa6416f804d0656))) (q (q (w 0xabc151867b0f1a 0xdac454843b0536 0x33c1b4882706be 0x11ae3b988230ee2) (w 0xec431f86250ebd 0x3343b684c31136 0x279c33d869710b2 0x14bc19382db05d2)) (q (w 0x21f43b987711046 0xdac1a9877308d6 0xda4413869506be 0x11ae4118771019e) (w 0x18fc13f850f0985 0x235430786070e8e 0x14bc14c89a10592 0x8c43f44df8682))))) (q (q (q (q (w 0x19ac1f883c289eb 0xe8c43f867b0216 0xc141f180db0762 0x14bc26f829305b6) (w 0x224325868b0ee6 0xd7c1b583530d32 0x208c3b883690d2a 0xb6c19343c38d26)) (q (w 0xc9a1f8c7710ee6 0x181c41b85c905aa 0xd043b9852f094a 0x120c34580890c96) (w 0xc9c174867a89bf 0xeb426f82d3003a 0xf0c1f882991342 0xd7c1b5843b0ee6))) (q (q (w 0x224325834101e6 0x22a434c84830d16 0x1a54413846b0d26 0xd4c411877106d2) (w 0xe8406d401d819e 0x120c079801d0546 0x209c23586930682 0xd4c1b4835f0d2a)) (q (w 0x1dcc41188a9019e 0x224325868b0ee2 0x275200ec6990876 0xa8c33d8299060e) (w 0x1dcc23b8823055e 0x237c14c40cf9122 0x33c47e8307106a 0x10c423b847f037a)))) (q (q (q (w 0x208c1b5836906be 0x36e44887710ee6 0x1dac47e87390751 0x1a0428d843081e7) (w 0x12c08b847f08f6 0x28414c867b13a2 0x24a429789d9060a 0x22441f280f507ce)) (q (w 0x1dac41180f30546 0x11da0dec7710ee6 0xe3414c89bb146a 0x45405383ab0d02) (w 0x6f4026867b0142 0x3cc15183f90cd6 0x1dac49483e501ea 0x1a6400e889101b6))) (q (q (w 0x1a2c3b887731046 0xa8c44f401d8876 0x11c33d41bd81e6 0x33c3bd832f0046) (w 0xda41af843108fe 0x208c44881bd06d6 0x1e120dec7710ee6 0x1a5c32287ef0fb2)) (q (w 0x147425585090c1e 0x6f4454852f0902 0xf0e33e843b003a 0x1a5a1f8c52f0aa9) (w 0xcc41f885e51406 0x82610a820887e3 0xfc4290826304de 0x83c0c1838087e3))))))))) (q (q (q (q (q (q (q (q (w 0x108c4448485090e 0x11c426184c9010a 0x216c2af85df0c0e 0x15ec2c0874f116a) (w 0xfc434087850346 0xd1c16486930786 0xa641f387390576 0x11433e864307c6)) (q (w 0x13d433d804700ea 0xc9c197833100b2 0x1a0c33c87730a5e 0x224325868b0d1a) (w 0xd7c1b583531152 0x1dc41b488270d2a 0x10ec00e81bd1046 0x83c2b785b2810b))) (q (q (w 0x1214243818385b2 0x11d426184c902e2 0x20dc31f81cd08e2 0x83e30786070c8a) (w 0x8cc261884b044d 0xaee284851109aa 0x1e3418389790d25 0x3d41a989650662)) (q (w 0x45c34081a30082 0x209c34a88a907c6 0x19ec21d81bd06d2 0x743fb836b055e) (w 0x1dcc04282a30532 0x1063b8882306be 0x5940df818103c1 0x14ac13a84ef04da)))) (q (q (q (w 0x1341838525043a 0x45c08580410cfa 0xa641f1804b008a 0xabc151867b0fee) (w 0x7421d8773010a 0x208c1af836906d6 0x16843ce40418ee2 0x1041ed83d5114a)) (q (w 0x208c1b48695104e 0x740de88a90ee2 0x22041d540418876 0xf8451b810d055e) (w 0x1dcc41187bb07ba 0x8c40d40858ee2 0xa8c1a38901065a 0x1a0441088f0821b))) (q (q (w 0x34c13788270756 0x3d414c860b130a 0x42416d82e9010a 0x208c086889f0fee) (w 0x1dc4044868b0ee6 0x740de842f1152 0x4360e580410876 0x45434b8a3d0d01)) (q (w 0xa8c33d849d0532 0x28dc305829b055e 0xf8404282d505b6 0x1dcc41187bb07ba) (w 0x740de87710d16 0x87634980410876 0x108c16988c50bb9 0xea41d88739059e))))) (q (q (q (q (w 0xf9c3fb83f70546 0x4343498341043a 0x1dc43b988230a5e 0x74044864b0d16) (w 0x20b4349410d8082 0x1a5c33381db0b82 0xec41dc83bb0392 0x1fdc1f982a30752)) (q (w 0x9d4305808507ce 0x74020810d0cfa 0x1a2c3b887731046 0x246a00ec0890c96) (w 0xb340e4844f03be 0x2143fb83f30e72 0x251419480d30c16 0xab4044868b1232))) (q (q (w 0x208c3b9801d0d1e 0x117c23640418ee2 0xb6c21989a10532 0x7434782ad1122) (w 0x208c1af83690ee6 0x1ce41f140858ee2 0x208c04287d10a76 0x74347868b0ee6)) (q (w 0x22fa044c0410ee2 0x4363a7847b0c0e 0x1a4c4e281d10866 0xb2433e816d03bf) (w 0x11c03a853511be 0x164321867b0532 0xcbc29d84f50662 0xab4345852f0fa2)))) (q (q (q (w 0xdac3b9801d0d1e 0x208c020835f06d2 0x286417e421d8ee2 0xb6c17484330532) (w 0x2241d6821d1122 0x1dc4020836906be 0x1dcc00e868f055a 0x28641d640419046)) (q (w 0x8ec50640898752 0x34c27d860b0c56 0x1a5c42c889b0166 0x2144d0874d1232) (w 0x114c0b680890762 0x1a54219844b08a2 0x7434782ad0a5e 0xb6c44880411046))) (q (q (w 0x2163b9877105d2 0x133c3f084d50fb9 0x19ec0b680a3044e 0x8ec1668023089e) (w 0xe3430582990392 0x2cc06986971136 0x28dc4d0874d07c2 0x2141b487311232)) (q (w 0x1a2c3b882db05d2 0x1dcc00e868f055a 0xdac1ef40859046 0x22401287390cf6) (w 0xab419787d10ee2 0x21429d87731046 0x876345801d0d1e 0x3cc27a836b0cf5)))))) (q (q (q (q (q (w 0xcbc10e84510866 0x14ec4698773055a 0x214345801d0d1e 0x101210ec8230ee2) (w 0xf8c1af830907f2 0x114421980f308f6 0x234c3e880410a6a 0x11c3b8868b0a76)) (q (w 0xab4042832f043a 0x1dcc00e868f1046 0x43608681d08083 0xa6446f82c903bd) (w 0x1f4419883e3060a 0x234c156832f00b2 0x1dc4345853b0a5e 0x87403a867d008e))) (q (q (w 0x208c1568085065e 0x5b43b9801d0d1e 0xca44a240418082 0xab410e804106be) (w 0x1dcc411801d0d1e 0x5b43ae401d8ee2 0x106225845108a6 0x1f8422786251199)) (q (w 0x28c0ac822511b2 0x10421984cf03e6 0xed444d87250476 0x3cc29783b7071e) (w 0x34c30583b10166 0x103415689450652 0x208c48c8771003a 0x5b43f140418ee6)))) (q (q (q (w 0x1c94227823b09fa 0x135414c89a1059a 0x14bc46984cf05b6 0x34c30583b10166) (w 0x31c44d80a313ea 0x1040e480230cf6 0x103415689450652 0x208c48c8771003a)) (q (w 0xd143e840858ee6 0x112c166829905b6 0xca402080850866 0xab448c894501e6) (w 0x1063b887731046 0xca41d78345064d 0x1dcc3b888230752 0x19f413886d2810b))) (q (q (w 0x89c112817503f6 0x13fc315858f018f 0xec4412852f08a6 0x77e00e840d0e4a) (w 0x2cc02080c71049 0x182c4d087250476 0x226c1d7832901a6 0x1dcc04282db0e9a)) (q (w 0xea400e840d0ee2 0x23c4393421d9046 0x11bc27e848109ae 0x162c3f088ab0c4a) (w 0xec400e840d0a5e 0x8ec16a88a9043a 0x34c30589a10e4a 0x1d3444d83af0652))))) (q (q (q (q (w 0x1c8c1d4808505b6 0x7420680f3104e 0x209441187730ee2 0x12dc390421d8082) (w 0x1894237888d0902 0x31c2c587e11156 0x209c0ef821d0ede 0x22a402088250e46)) (q (w 0xb5405983b101e6 0x182c4d087250476 0x226c1d7832901a6 0x1dcc04282db0e9a) (w 0x103441183a90ee2 0x8c0ac4085803a 0x277c26981c90146 0xebc2178329010a))) (q (q (w 0x1dcc41180f30752 0x1462042c0410ee2 0x134c267842f09aa 0x19ec08a80a70da6) (w 0x1c9c1f38305009a 0x26ec44f83dd01ea 0x103429782db1206 0xa8c1578041003a)) (q (w 0x1dc44118773010a 0x1b4c2408922818f 0x19ec025811708f6 0x133c07a80a103e6) (w 0x234c39383e70756 0x6f43b589c913a2 0xabc020852f1122 0xa8c06382990ee2)))) (q (q (q (w 0x10344118773010a 0x1eec33d40f3803a 0x23e442b83ab0146 0xa64079842f13be) (w 0xabc0208771018e 0x208c3b980850546 0x1d9c4f78720818f 0x94c42385970906)) (q (w 0x1dcc36980f703f6 0x209c45487230ee2 0x742068727104a 0x17bc22140f38c16) (w 0x5d411b81df844e 0x209c07982710cfa 0xc9418f860b104a 0x28406983e505aa))) (q (q (w 0xfd41d586730166 0xa6c1f387f7071a 0x31c00e840d0546 0x19ec1b1889b0082) (w 0x1dc43b98085055e 0x68c45d40f39046 0x3d451582750cfa 0x229c1f082d50da6)) (q (w 0x10343b880f307ba 0x31c41388a9003a 0xabc33d8041104a 0x3ce3b98823010a) (w 0x1eea10ec05d10c5 0x227c393852f10f2 0x1dcc15180f305d2 0x7420687711046))))))) (q (q (q (q (q (q (w 0x114c21e85eb0c66 0x21414d80c7104e 0x14444b98041104a 0x602169c823076a) (w 0x68c33e81e104ea 0xfd433941818332 0xb6607a80f707be 0x602194ca0b0be5)) (q (w 0x19f403a832b096a 0x10f447783290346 0xba44128453032a 0x60626a87730ee2) (w 0x14bc24186370a2d 0xca62978842832b 0x78c33e81a30439 0x120425c818d0016))) (q (q (w 0xd2c32a83290a2e 0x13419881950e42 0x125426a84f107be 0x1c9c063852f0a12) (w 0x227c1698233076a 0x1dcc04282a305d2 0x1dc400e840d1046 0x2ba0cac8a901e6)) (q (w 0xe54085821901c6 0x17ac319887907be 0x114c2818181087a 0x14bc16982d9032a) (w 0x209c45482af0536 0x240208825018e 0x3cc174889f0e4e 0x1dc43b980850546)))) (q (q (q (w 0xed41d5801d081a 0x116c45040af9046 0x10f404c819f03ee 0x1cec31f825504a6) (w 0x21e431d86310ab2 0x1dc41e487ff0a5e 0x7420686ad0e36 0x1c943dd84d706f2)) (q (w 0x174436982d9015e 0x3cc174889f0e4e 0x20943b888a9104e 0x214151829b0082) (w 0x31c39188230ee6 0x220204cc01d081a 0x11fc1f283ab0096 0x1dc404c88911392))) (q (q (w 0x1dcc4118085055e 0x12e02080c70862 0x26616d89610ed5 0x2644548a331475) (w 0x1040638431113e 0x28ac195805901ea 0x13433d81150da6 0xf9415783dd060a)) (q (w 0xa8c025829905b6 0x1dcc00e840d010a 0x9fa020c8230ee2 0x12e22185f30e8e) (w 0x2163a8885d0985 0x15ec42d88930985 0x1041b4872306a6 0x7420688230ee2))))) (q (q (q (q (w 0x182c13786d28133 0x7440e781750346 0x103433e87270132 0x6740c14099803a) (w 0x13242618171034a 0x18fc0e881cf0b92 0x183c3038645106e 0x22a4413809911aa)) (q (w 0x14bc21d84310ef6 0x1ab438d83c90622 0xe8c1b4872306a6 0xc1c17b833100b2) (w 0xf6c19382c70532 0x11433d80790cfa 0x1dc41af81c906d6 0x1dcc02088230742))) (q (q (w 0x28ba04cc01d081a 0x12b423d860f0332 0x113c22884530866 0xc1c33e80990e3a) (w 0x19ec14c8079004a 0x1640228331058e 0x14bc1ed81c9064e 0xdac00e840d0ee6)) (q (w 0xe843b8835f06d2 0xf8a03cc0411046 0x74204cc7711122 0x19f2057c52f0b06) (w 0xc9c19880af00ea 0x944d0867b05b6 0x1144236845302da 0x1dcc0e480590896)))) (q (q (q (w 0xe843b8835f06d6 0x2be25180411046 0xdac3b9841b0391 0x208c1d0877106be) (w 0x15d43b940c78082 0xf8a071c0790ee2 0x1dc4020835f0ede 0x1f62079c0791046)) (q (w 0x68c39286d30fde 0xb5416d88731342 0xe843b980f3064e 0x209441388a90cfa) (w 0x1041b48433015e 0x1e404c88230ee2 0x3ce00e840d018e 0x16c42a7823f0119))) (q (q (w 0x1c9404284d909b6 0x1d344d0819d1136 0xc9c16a82db10e6 0x3cc198833d067e) (w 0x38c33d806d0caa 0x1c6c37187730a5e 0x1c8c1b583530d5a 0x31c33e83a10762)) (q (w 0x2bc41288271152 0xda400e840d0866 0x26441187710082 0x1dcc0e4805900f2) (w 0x208c1d0877106be 0x232423740798082 0x1c94297862c810b 0xb6c3a6889b1342)))))) (q (q (q (q (q (w 0x1dc400e840d0ee6 0x209441380851046 0x10cc14c845f059a 0x224416d876f1152) (w 0x1e4390836905aa 0x10343b9877106be 0x2160208823003a 0x21419388df0f15)) (q (w 0x1dcc1d080790e42 0x1041af801d081a 0xf8a03cc7711046 0x8c022c67b008a) (w 0xdac042c3ad065e 0x1e441187710082 0xf1c3ba40998ee6 0x120c3c4845908ae))) (q (q (w 0x1ab438d86e30a5e 0x1041b4872306a6 0x7420688230ee2 0x182a057c82505ee) (w 0x68c0fd867d04ea 0x186c2ac825504a6 0xd4c29284d50986 0x1dc402083690e46)) (q (w 0x1c9c00e840d1046 0x3d408b86d3015e 0x33c454882707c6 0xabc41284310cf6) (w 0x1c8404c829b055a 0x1dcc1988343060e 0xd7c14c836906d6 0x10343b888230082)))) (q (q (q (w 0x1141954099803a 0xdac3b980990eda 0x1e441187710082 0x1141518084808b) (w 0x208c020836b0ee6 0x20fa022c0790ee2 0x9c433e805d046e 0x20941d680d30c16)) (q (w 0x195403c80890a6a 0x19ec066889b0692 0xa64151836b05d2 0xb6c206804106be) (w 0x208c3b88773008a 0x14443924085803a 0x163c11282330476 0x1b4c0fd84c90c36))) (q (q (w 0x226c3918353010a 0x2cc1b5867b019a 0xb241d680d30c16 0x22429a8825104e) (w 0xd7c16d82990546 0x103403c877305d2 0x1dc40208369003a 0x1db402288911046)) (q (w 0x1e402282e90cf6 0x1dc4020836b0ee6 0x1fcc2f940459046 0x1d433e81750886) (w 0xcac33d829b00b2 0x20941b58927064e 0x1141ea87730fa2 0x1e641187710082))))) (q (q (q (q (w 0xfa042c1bd01b5 0x90c069851d0a42 0x26ac28883ad0a12 0x190c229873f1342) (w 0x1fdc151804107ae 0x208c3b980450ee2 0xfe00e840d0e42 0x1b4a044c6b10991)) (q (w 0x164206826f10ca 0x209c03c860b1152 0x1f444128369010a 0x10402283d50ee6) (w 0x19f400e88230ee2 0x1141ea87730656 0x182c13a87710082 0xda4042882700f2))) (q (q (w 0xf543b987d1104a 0x208c3b88041008a 0x10cc0b6810c80f3 0xb24198844b0a6a) (w 0x74442886d28133 0x183c10786450346 0x1ab438d83c90622 0x19ec01b872306a6)) (q (w 0x21441388a906d6 0x8c3a28099104a 0xd2432a805d0f0e 0xa8c1a387210cfa) (w 0xd7c18282990ee6 0xda402283d500f2 0x103441187710082 0xaea057c52f003a)))) (q (q (q (w 0x1c9c01f860b02ea 0x2bc25688d50e7e 0x209404288a9104e 0x14bc01187450132) (w 0xf541b4872306a6 0xb2415187390662 0xd1c39087870166 0xd2432a867d00ba)) (q (w 0xd7c02283050532 0x1e43b888230082 0xcbc00e840d0ee6 0xc1414c82a307aa) (w 0x208c020835f008a 0x763b980790ee2 0xa8c00e841b065d 0xf5403c83050532))) (q (q (w 0x1041b5835f008a 0x7641187730ee2 0x1612011c2ff06a1 0x7ec01fc52f046e) (w 0xf8c1c389bc8083 0x854102404587ca 0xeb203cc4d30996 0x26619680858f36)) (q (w 0x134a057c237050d 0x7cc0fd872306d2 0x132c10a84d2818f 0x81426940cf86d2) (w 0x21d2067c369019e 0x9e400e40d38906 0x38e3b1877481b7 0xeac48182c113f1)))))))) (q (q (q (q (q (q (w 0x42e1b580f3875e 0x74088810f116d 0x344355410d90a6 0x62c0bd411581ae) (w 0x22208bc44b08a2 0x1c540fd8117084a 0x7243e9807706da 0x24641d68353070a)) (q (w 0xab406d801d0a5e 0x226362877f10a6 0xbac38881a30be9 0xcbc212823705aa) (w 0x45409e81170cc6 0x1b4404480d70196 0xab413b82730d8a 0x1dfc429801d0a5e))) (q (q (w 0xeba044c0db0d76 0x1f8411380b31442 0x198c11b82850b3e 0xcbc19682ff1302) (w 0x1c5c1de8662822b 0xeb441f888b046e 0x14bc08a8059027a 0x45613b86c502ea)) (q (w 0xcaa0c0c0591115 0x60e3c681910606 0x6040c1808d0e25 0xedc1de87170472) (w 0xabc0ba852f0e9a 0x1c52046c3b10546 0x7cc0fd842509a6 0x1f8439d82230886)))) (q (q (q (w 0x198c11b82850b3e 0x1b4429783a1011a 0x9dc362817504e6 0x54a0c0c1150536) (w 0x4c04981fb0bce 0x88c22181a30342 0x1cec0e681d1044e 0xa142cf874f0fc2)) (q (w 0x1aa4009c1750a5e 0x4fa049c29b0dc2 0x1f4c35580b1020a 0x3b41c4809f043e) (w 0x143433180cb06ba 0x9dc3628233046e 0x1c3c0c08115055e 0x1dfc06d86bb0112))) (q (q (w 0x8e438b801d10a6 0x1b1436881150126 0x214c00e827704e6 0x1c3c06d86bb0efe) (w 0x68c0e640898112 0x54e0ba886e8127 0x1af402c852f0f59 0x60606d8089080e)) (q (w 0xcc439088310c2d 0x7ec4f283430992 0xb3439184330532 0x10941a9836d08a6) (w 0x45c48c844f070a 0x5d438e82ad13e6 0x214c297818102da 0x9dc36380db0d7a))))) (q (q (q (q (w 0x22420382730da6 0x1dfc00e80d1000a 0x65651686c68303 0x1af435686e30025) (w 0xeac0ca829b01b6 0x27d4054870f075e 0x214c0688181027e 0x1b4c13b86c70efe)) (q (w 0x224203801d04e6 0x13415787cc8303 0xe141d6419d865a 0x3b20d2c2af11c2) (w 0x654332835d0716 0xa6c0098233046e 0xa640d287cd11ee 0x1b1c35686e30686))) (q (q (w 0x1af413986d304ee 0x4fc0ce878701b6 0x101c0c087d3003a 0x6963bf88530112) (w 0xe8428882330025 0x1cfc22986ad0dc6 0x5d4198829b0bd2 0x10ec39080db0d7a)) (q (w 0xeac0ca8012837b 0x1b8c47b829b037a 0x67413986d30d5a 0x214c0c087d3027e) (w 0x1b1c06d86bd0efe 0x101c0d2801d04ee 0xab438e419d8112 0x288c3e688f7033a)))) (q (q (q (w 0x101c3bf8853003a 0x6760c087d30112 0xab4387817510bd 0x2cc06d86bd10a6) (w 0x6740658665046e 0x7413b86c70efe 0x17d20d2c089080e 0x1c7408b81bd884a)) (q (w 0x1c7c0d1857d02ea 0x69419782d505d6 0x32c3e68665046e 0x1f4c0ce80b301ae) (w 0x9cc36386d30302 0x22420386bd04ee 0x7429788530efe 0x27b423a408981b6))) (q (q (w 0x167c3a78837039e 0x14bc2288425050a 0x1120c0c0db0d7a 0xab418f80df0142) (w 0x4dc02240df8562 0x37c0c0871f05ce 0x38429a8089003a 0x1f3403b89f081bf)) (q (w 0xb9c0228111021e 0x4444364137803a 0xac4191813f033b 0x1c7c00e80df0302) (w 0x37e0448535026e 0x4fc06480c50f99 0x7402282e90642 0x1e5c36941818112)))))) (q (q (q (q (q (w 0x7429780f50226 0x199411b80de834b 0x1c7429a81a50302 0x5b4044822102ea) (w 0x7206fc0db0d7a 0x9cc36941a584ee 0x14d409b871f0346 0x5b4044801d01be)) (q (w 0x69436381750e3a 0xa6206fc0db0d7a 0xf94152830906ce 0xb9c47e847b07c6) (w 0x4de0cc81a30e3e 0x2241b785db0e45 0x8762128474841f 0xb9c192871f08a2))) (q (q (w 0x22d410783e505aa 0x4dc0e7857b0f86 0x1dc3eb82730da6 0xc44044801d00b2) (w 0x1b1c0ba871d02da 0x37c06d86bd034a 0x133c0208722826f 0x29433283e10722)) (q (w 0x1f3414c80c50146 0xa9416d82e90da6 0xcac13980b30562 0x7409b813f065a) (w 0x1b1c0ba871d0112 0x37c06d86bd034a 0x67403b883a826f 0x5d438e80df026e)))) (q (q (q (w 0x36c35e8089003a 0x21aa06fc1a50d8e 0x4c38e41378346 0xcbc21682350536) (w 0x1c8c173847f02ba 0x7d40fd871f0a96 0x68c0cd81a103f2 0x1d8c0e682530332)) (q (w 0x14bc141859f0e9e 0x1af4356871b0dc6 0x4403b820f81b6 0x3d4089819d0da6) (w 0x6943638089003a 0xb24288423b81be 0x8dc33281810782 0x69436382330ff2))) (q (q (w 0x1644a741818476 0x1d3c3f081d1044e 0x14bc0c0878f047f 0x1b1c06d86bd003a) (w 0x60611d80df034a 0x32406282e90f99 0x22400e813f0656 0x74411b80590cca)) (q (w 0x1e742cf874f047e 0x1b1c06d86bd003a 0x60411d80df034a 0x19c08587cc81bf) (w 0x7409e888500d6 0xd4c212889c80cf 0x234c1f2847f0dea 0x114438e406b910a))))) (q (q (q (q (w 0x8fc2648175084a 0x36c35e801d0c7e 0x65437a81fb0f1e 0xebc1d6835306d2) (w 0x22142978025004e 0x9cc36982770d82 0x22406f801d027a 0x1ac0d186f08303)) (q (w 0x1d3c31f81cf034b 0x124023879d0b3e 0x164033818100fe 0x1b0406d86bd0112) (w 0x9cc36980df04ee 0x25ac0354067803a 0x1bbc213871f05da 0x216c2648425022e))) (q (q (w 0x7ec11285870f86 0xd4c1b483a70dea 0x2cc13986d301b6 0x8dc06b80d1116e) (w 0x1b0444280cb0cca 0x892035c01d04ee 0x1b0437a81fb0fca 0x1af437881a304ee)) (q (w 0x7413986d301b6 0x1fc0de80ce80ff 0xb5417686f10346 0x22dc11b806b07ca) (w 0x35c06580d10cca 0x14bc033813f0166 0x221406d86bd0112 0x1b4c06f82770d82)))) (q (q (q (w 0x12a033c01d04e6 0x31c402404b82ea 0x1bbc0ba804b084a 0xeac14d82b3032a) (w 0x221406d86bd075e 0xacc228406b8d82 0x1fe0b681750e3a 0x8cc3fc81950a19)) (q (w 0x109426a807f0446 0x1edc42084c9098e 0x1bd40fd82530b2a 0x4e4035835306d2) (w 0x1b4c03380f5021a 0x7413b82730d82 0x221406d86bd0112 0x164c128406781be))) (q (q (w 0x31e2fb847280d7 0x7206fc1a30ef1 0xb3422741398276 0x11fc18484310532) (w 0x1bba0c0c3e308f6 0xb34333844f107e 0xb844c089171342 0x6640d186f10302)) (q (w 0x1de41af8369003a 0x9401383af075a 0x164044852f0006 0x36c35b84090dce) (w 0x9cc36682770d82 0x19c205801d0272 0x37b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1116972981198831736),(9,2089323418942223355135705966043170),(13,515043509127709532471063355532),(14,1294431),(17,941365585442832528),(31,427872204525608982),(32,4243179011357081280534),(34,986403230916870298),(37,31133455844795599586517039),(38,114363102093451),(51,10738204767),(53,166579971440682),(60,8966135548799832473746),(63,68312241516216973422616615),(66,7933050326129072193686),(67,500181277111429727673608421515),(68,14631043167),(70,2564882460114647335914701794510028403462561839),(73,1360145915297783846),(76,64987548262642160155934862),(77,534854176828936409132123234440),(78,8117414157133615882380),(87,576490991423528982),(99,1364650067902414890),(102,968386083359498375),(103,73450582456316567458594962),(105,9298086816802575048799),(109,1433695),(111,576519580135317518),(113,2580608),(121,986406529988247702),(132,1139531116342476954),(133,986406526230118547),(134,113260100632671),(138,4422097670382173657777928154071087),(139,8523413684433464967302),(141,981886983952629915),(142,117661569892447),(146,70427603630808318149271692),(149,316941969976585266137321914390),(155,1914088669464354854),(156,10403045471),(169,3800457151388491915286),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(181,194620672491619),(189,819750800968704134),(190,1035929631336022183),(191,1035923583082487942),(192,40213913781033892552929768456716599450),(193,41210956499563370890180086359991107718),(194,15680200867803442757640),(199,139102986313901),(200,9150670557827942711496),(201,1121515067826962569),(202,977399328853983289),(203,1049465169229701254),(206,986375739971518560),(210,503654294838050095510959920352331489992747),(215,837765199746654346),(216,1053944579064430763),(217,1053937981860438154),(218,1053944578930204810),(222,7600779216781684301919),(228,977397681265098894),(239,31133455732197912253612054),(247,131953275027600),(248,542282724681472225721445466262),(257,1121529913046163637),(258,837769598330101906),(259,1089973376620331187),(260,1103514961828012178),(261,1089973376486105234),(263,36391815195004016798385341149684645894),(270,1630427866859126826),(277,837771247530205330),(309,1139540462862180509),(328,2312442308819152052944432278290450),(354,128107668996300),(381,1630361895557636173),(382,127008761258150),(429,1085496717980950733),(430,972895731106177177),(501,563003285842837578),(508,121510733349021),(510,139103053611165),(532,117657341517870),(533,1288077325875011610),(535,15705358563),(536,16242229475),(537,16242262243),(540,13724936103172250435636),(554,1616856045618741330),(559,1085494518957662409),(580,13429788193594314162220),(591,9298244509318241714380),(624,963850594203779167),(626,1121529913046393045),(627,1085497266528559277),(629,1139544311555596466),(633,3039579),(664,28992077918),(666,127007620407462),(674,14351864145614343323654),(675,8486466158039661658246),(676,14315123789751604543522),(677,14942159955973048975366),(678,15089733908562725388294),(680,203962561413134),(681,4722789852024635015190),(683,3514655),(684,3547451),(685,309519165960669290868844937290),(689,3383583),(693,427874403951722522),(694,3547423),(696,3187043),(697,3252597),(699,14647165200672710262850),(700,427872754080202766),(702,2066283060076317294614),(703,20335034462),(708,133604756594739),(711,3547447),(712,136345884762167),(718,1035908187906162790),(721,76473081472792229632860314),(723,576514084926357592),(724,70376328331344),(725,118761685926023),(726,3514715),(727,1089951383434608754),(728,15052993570294320398402),(730,34156139369260888311283782),(733,3481935),(734,3514703),(737,3449175),(741,2842911),(742,287236849347507371761057022026),(743,264948790558054204299589312554),(746,27808651491856697866313753),(751,3514721),(752,576512433309761562),(756,34155991790803599562948646),(758,2941263),(763,2973999),(765,10551960980964509982742),(774,69823509818040105039192202),(776,309520072913292922471682891831),(777,932332543839166510),(778,3039595),(780,128457260727661745998151750),(782,826976288808761382545797021775),(785,2842959),(787,810746350761476242),(788,3449191),(791,38689574254288856049926223),(794,9003105606939157643476),(798,8590704696),(799,3383667),(800,27918336094),(801,1139531116141191322),(803,28723642462),(804,1085489020191482032),(813,684627416971264024),(819,136349642858551),(845,783706608773414958),(846,819735405792378934),(847,837749804301860922),(849,927821796849270862),(851,9334975834338937225364),(855,981870487116439579),(857,76473708761179823231574216),(858,69521315265630145689002184),(864,113261912252470),(887,126457662455903),(888,128656685744223),(890,133054732320863),(891,136353267253343),(893,119861130018911),(900,1117010367546572857),(903,126458467762271),(921,8486475169637500305608),(922,196819561537603),(923,196819561537571),(924,14832836817),(925,3383655),(926,3837386676579267330086),(928,833263249520951440),(929,1288079525166702614),(931,3547457),(932,4722789852023024173070),(933,1094503917638443206),(934,119311441690777),(935,3383599),(937,1139543212648243401),(938,23287824478),(939,4722789869067065090062),(940,38690090848697360352739384),(941,38690090862213657397018712),(945,3383611),(946,4722911482202540408888),(947,3481959),(948,576491541783461926),(950,972895730972352647),(951,119311240405195),(954,3375232),(955,11677712430),(956,70371898638350),(958,2482463),(959,14631485535),(960,10551960998558575091726),(961,1360145915297783822),(963,118211527385238),(966,8892366588004559020166),(967,27649900600),(968,1292563883072307222),(969,837771247731761298),(970,139104596893867),(971,70372703944730),(972,1139543212648366288),(974,2621535),(975,1121523864993988761),(976,1139543212648317130),(977,1121530463808848073),(978,963850593868234838),(980,75264524642100065852170332),(981,576514084926357584),(983,10604257310),(984,10201604120),(985,2744623),(986,10470039580),(988,576529479028670520),(990,3383643),(991,2892123),(992,190769227186202),(993,3416379),(994,28412671612247299600891921),(995,12483305530),(996,2064513),(997,14630789210),(998,80273610948704),(999,284754622150102193025587552270),(1002,233649375363086),(1005,309519165923780306318905434126),(1007,117659421892654),(1008,3383607),(1011,1292563883072208918),(1012,28413003779752411055472662),(1013,995365892903387224),(1014,2547999),(1016,21542994014),(1017,238047421841422),(1018,2810191),(1019,139103053766856),(1020,136351656443961),(1021,14315123807345938333762),(1022,1139547611231617208),(1024,7933050325029493072014),(1025,117660227199034),(1027,1139547611231699122),(1028,3416411),(1029,1139547611231748312),(1030,2744607),(1031,2951834874649078087697),(1032,9187528005075795230806),(1033,1139543210634641553),(1034,2031745),(1035,14362353750),(1036,65289927187888124550340744),(1038,38689094629935189986861085),(1039,927837191353917486),(1044,3468199575932683599886),(1045,53332622934104),(1046,132505715417264),(1047,3481969),(1049,129206173802669),(1051,3383659),(1054,1414189110826229786),(1055,3800457151938784780302),(1056,3449203),(1058,510078448904772661006981390391),(1062,1024094),(1063,534855084408866455373198114960),(1065,14631419999),(1066,2028404384168011861222355525255174),(1067,133605831188693),(1069,3416435),(1072,3039591),(1073,52229956780046),(1079,427872203720302614),(1080,680095774226563097),(1082,138552290541663),(1083,990912328639144095),(1085,963853888912826423),(1086,132505379938511),(1089,199565320208410),(1090,14362984543),(1091,129206979223647),(1093,4464539938042035879950),(1095,1139543212648317098),(1098,4243179011357148635162),(1099,1139544862318485724),(1100,1117005963661353015),(1103,1139531116342493384),(1105,3039535),(1107,990912328639144083),(1109,3481963),(1110,2974011),(1111,139104060407989),(1113,3984978645767281827866),(1114,3416427),(1115,927821796849270879),(1118,1103514963975757970),(1120,1085481323140268174),(1121,35063092006408789468790858),(1123,119859250454586),(1125,128657491050591),(1128,972895730905194646),(1129,1094495120404332698),(1131,1040449725315760270),(1133,121510599164104),(1137,121510196502728),(1139,936862535503847583),(1140,136904768684149),(1141,136903694680169),(1142,833265998635532440),(1143,9187577558973267247304),(1144,139104060383445),(1145,8707921672962785788108),(1146,113261375381550),(1148,133605831123122),(1149,1094498968963555482),(1150,1058466322915647686),(1151,136905573990569),(1152,118211594494102),(1153,120410617782426),(1154,1966209),(1155,28412671679812289127727118),(1156,8634058125577939419334),(1157,8634067138824709456076),(1158,28411823044005510452002830),(1159,27649876024),(1161,1121528813870252208),(1162,1657454969027035249),(1164,1040449725517127830),(1166,129206173646947),(1167,9187577559523492823249),(1168,10551960996359283400718),(1171,114363102478471),(1173,8486466158589753508040),(1174,106390195001530327535157327),(1175,133597307232307),(1176,1121523315976634537),(1177,1099011914909294775),(1178,8560329705974532849870),(1179,1121530463808970968),(1180,1139547611231781084),(1181,977351494393905244),(1182,8671005660219488985293),(1183,1612413468148555846),(1184,104575551798932479471476767),(1185,851278747542053002),(1187,1121528814205984976),(1188,1053937981860438159),(1189,72846488431803298042544184),(1190,134156726722611),(1192,1878060425422848074),(1193,3039567),(1194,1508769654561849426),(1195,2941275),(1196,17780534069267299817583672046115242063),(1197,69521130771167260804972683),(1198,4746653365566915466453483746058440),(1199,579425459663930110651060027592),(1201,76171182131347190535807180),(1203,262474119589653374185372729350),(1204,2332744531810993868252225357930575),(1206,9335174027361318961352),(1207,120960976576587),(1208,118761684885527),(1210,576522881690370104),(1211,1139545411738632373),(1213,8929206035155875692742),(1214,132506990485703),(1215,132506990485680),(1216,968386083359547545),(1217,73450951463264434129682638),(1218,1139544311555875029),(1219,1139540462862295195),(1220,9335147006313780453586),(1221,1040450275608289415),(1222,9335137998014275797193),(1223,8929215044004330766538),(1225,846785747288966696202599587919),(1226,8929264583050610270409),(1227,599233709292125307270466224332),(1228,8560329705972183711912),(1229,1139544862318362829),(1230,9187564043226314375342),(1231,1121528814004502732),(1232,136903762043084),(1233,1121523315976560841),(1234,136903761952921),(1236,1139539913106604205),(1237,1139547610493149365),(1238,1139547609687875765),(1239,1121523865061089449),(1240,1121523865061040297),(1241,9335174030111171870889),(1242,797232803033186448),(1243,1139544862049927341),(1244,5050924178894851949597395089244358),(1247,1139544862318100653),(1248,76473745663681218024734920),(1249,76473745663681217957617864),(1251,8486479672687237652682),(1253,134704336044232),(1254,1090000867968205002),(1255,921139219441970303187357958226),(1257,936862535503929483),(1258,1058470171206344843),(1259,119303521943644),(1261,995415378108162204),(1262,121510599155912),(1263,133605831155925),(1264,114363102478351),(1265,9187564043225576104141),(1268,1094493471136465043),(1269,1139543212648243404),(1275,56221839815635784063762582),(1277,103367400751576146292432918),(1278,103367400751576146292432966),(1279,66196326490273854736351278),(1280,76473450403172853042766025),(1282,28411823044005510452027406),(1283,9335174027911947329752),(1284,76473745654663023385247945),(1287,1400676665629884486),(1288,76473745654662473696542925),(1289,70730278001255868154872008),(1290,13761568335255637671942),(1291,104575551798932480008347677),(1293,66196621656182437750923407),(1294,436900847009071133),(1295,66196621656182987506696327),(1297,968387729405624455),(1298,981904030141407378),(1299,1139544860908757171),(1300,120960977551507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1093446,get4 s1093446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1093446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6415481810759 0x11ec23f83090862 0xf8c43181a30de2 0xdac3518049008e) (w 0x1b9c02c808906be 0x1b3406d86b70812 0x102c00e813904e6 0x197a023c1bd00ce)) (q (w 0x222c11b86f70f3e 0x5ec0c4818b0af2 0x1adc20486e702da 0x126360840b01b6) (w 0x3cc0248369008d 0x22400e8277037a 0x102420586e700b2 0x7409e813900ce))) (q (q (w 0x1984068865a808f 0x167415684508093 0x13840ad8155107e 0x1dc03980590c26) (w 0x4f400e4139803a 0x3c41518032827b 0x8e400783bd075a 0x57c03781390466)) (q (w 0x74039807709c2 0x11c03b80730d3a 0x196c13b813d003a 0x74023807700e6) (w 0x1c0c48e84c882bf 0x167c0cc81a30c7e 0x7ec297828310c6 0xf941a9836f0e0e)))) (q (q (q (w 0x6063618059064a 0xc9c165873901d5 0x37c38140eb9452 0xa6407580df85ce) (w 0x3ae1b3809f0a5e 0xa4c16d8045064d 0x14bc06f83e48317 0x6040c580ea837b)) (q (w 0x10a440181bd0cc2 0x43c13b82731436 0x19c204808902be 0x4f400e804700b2) (w 0x68c0d0896681d7 0x18fc0fd81cf0992 0x5cc2cf87070e9e 0x20fc142835306de))) (q (q (w 0x200c43d81bd0af2 0x10a435286df0d86 0x43c13b8a1b04e6 0x1024044852f0122) (w 0x74023805900ce 0x24607580e1027a 0x9dc34e82370271 0x24400e807700e6)) (q (w 0x2c2023c04701d6 0xef41ae80ed06be 0x8dc11c865b001e 0x33c2d788950466) (w 0x1a7434f815b02c6 0xacc02586ee801f 0x33c1d784250536 0x1b0444a86f506d2))))) (q (q (q (q (w 0xeb401080f08097 0x8e432f86f7077a 0x1b340258233046e 0x3c50f86b70d82) (w 0x9dc033840b01b6 0x44408380f504e6 0x740238089027e 0xd0c234850a801f)) (q (w 0x2c435a8167043e 0x3c407483bf134a 0x12e1588021054e 0x14341c9821f0161) (w 0xcbc17f89a501da 0x1c2443d804b065a 0x1e9444281070466 0x1b0c044813f0222))) (q (q (w 0x7413b80670812 0x5bc14d84428097 0x57419784250e02 0x152c173847f085a) (w 0x68c0cd81a10e06 0x1d8c39d82550332 0x1c1c0fa81f90b3e 0x12c44a856b0502)) (q (w 0x1ae436188030022 0x1a9436f86ff0f4a 0x3d4088800f110a 0x14bc09f827704e6) (w 0x102404480db003a 0x872007c04700ce 0x1c042cf8451106e 0x68c43781750502)))) (q (q (q (w 0x7429782731006 0x1c0c16a80db0d72 0x2214044832f05ce 0x12e02380670812) (w 0x1ce033840910f5 0x12a020c0410e0d 0xa4015866100e6 0x1024059801d0192)) (q (w 0xafc022402980ce 0x444015c32f0656 0xa4361404b85d2 0x221402587a501aa) (w 0x19c2048089003a 0x1672014c00f008e 0x1a74228807382a6 0x1de025815502b6))) (q (q (w 0x2cc03b82ad00e5 0x1a7420480cb0092 0x1a6c06b804b01b2 0xf92024c0d70096) (w 0x113c377404b9002 0xb342be816d02ea 0xe3437882990346 0xf941f0890305da)) (q (w 0x1a8c35b80b30752 0x9cc36680d7021a 0x32c205865f046e 0x19c02380490d82) (w 0xa406c80db0112 0xa62039c00f003a 0xbb421783910552 0x133c1f0890300e6)))))) (q (q (q (q (q (w 0x1bd41b488d3019e 0x1b3401f81f303f6 0x434360865f04e6 0x32c06b80490d46) (w 0x3c059802901b2 0x102c04480db003a 0x14d2007c04700ce 0xcb4113802982da)) (q (w 0xa642ff82a50b1e 0x1094217839108ea 0x68c02084d3099e 0x8dc16a82e70e06) (w 0x19841f283e11206 0x200c44286b90d86 0x34406280a3014a 0x9dc09f82730166))) (q (q (w 0x74023800f021e 0x19c204808901b6 0x5dc0b88854801f 0x3c098801c807f) (w 0x149c18484028083 0x109c26140478a52 0x19e240847a8093 0x74039c133001d)) (q (w 0x22614d801280ef 0x24619581f1065d 0x288c32d80a385d2 0x31633180f306d6) (w 0xb6c14c82a31301 0x326079835f0122 0x1a72067c175015d 0x288c048836b05d2)))) (q (q (q (w 0x1b14099827701e6 0x9dc00786c7080e 0x12a06ac01d0082 0x194a025c04105d2) (w 0x21c2070c655080e 0x198a074c0d502ea 0x1aea075c665080e 0x3a4076c6bd080e)) (q (w 0x32c06d804b01d6 0x33c32d404b803a 0x32c06b804b0d36 0x36c29780b301a2) (w 0x1a7a025c0d5003a 0x33e51180f306d6 0x288c07983690b5d 0x1f8411181fb0216))) (q (q (w 0x33c11b82850b3e 0x3a60fd8222819f 0x32406280a3019d 0x452051c2730792) (w 0x9cc37086d10112 0x167c3a781cd029e 0x5d400e852f050a 0x116401881848113)) (q (w 0x7d42ae854900ca 0x1b4c00085450336 0x22420386e30e36 0x744111814f0076) (w 0x16943a787e1039a 0xa1405a80bd0b3e 0x49c2978237015e 0x740ba82730622))))) (q (q (q (q (w 0x8d406182268063 0x42a5815d0ac2 0x68402d81f903ea 0x7340e882530336) (w 0x167c3a787e10ec6 0x1b4c339828301f6 0x101c371871b0d5a 0x600e81270a5e)) (q (w 0x23438b88eb0bd1 0xd0411982390536 0x43868089022a 0x3ac0a0814301c2) (w 0x14bc0ba80a30062 0x35421d8397001e 0x74020804b04e6 0x2441b589fe8003))) (q (q (w 0x101c51186bb01e6 0x36c02580010d7a 0x55417e40018082 0xba421982990b3a) (w 0xd7c1b582e705b6 0x288c079809106d2 0x74020800f0266 0x101c36240318002)) (q (w 0x36c076403b8d8e 0x1dc04289188097 0x1c3c15688d7065a 0x2462000c0010062) (w 0xc615688d70132 0x16e1c283a10391 0x19639084070e25 0x232c11b81a30ed1)))) (q (q (q (w 0xcac1de82dd01d6 0x14bc14c878d0306 0x231c511800100ca 0xc4387817504e6) (w 0xebc02582770076 0x21600e805b1202 0x22639184070e29 0x7cc0fd842509a2)) (q (w 0x1f8439d82230886 0x199c3c7804b02ea 0x2141db83b5071e 0x14bc02d83af0536) (w 0x9cc46382770076 0x21600e80310e1e 0x8e42c884070e2d 0x88c0fd8088811b))) (q (q (w 0x11042298509011a 0x1e742cf87e10e76 0x9cc46383610712 0x2260258175003a) (w 0x12dc0d184530e79 0xcac16e83031196 0xa8c04482990f1a 0x2141d583ad0536)) (q (w 0x231c018870f02ea 0x9dc01d82731446 0x4032804b003a 0xa3c21a88548003) (w 0x7403980008063 0x16c46882988003 0x24201dc0f306be 0x403b803b05b6))))))) (q (q (q (q (q (q (w 0x1e1c02240018082 0x6c43d489cc8077 0x12ec02886f70372 0x21d4184830b108a) (w 0x14bc3fb83f90532 0x3c098885301b6 0xf9c37a82770d82 0xeb2020c01d04e6)) (q (w 0x12e25b897d059a 0x16e16682c30759 0xfec0d880870295 0x199c3dc86f90ea6) (w 0x14bc1d689811342 0xf9c13b86c101b6 0x120414982730816 0x12c02d84bd0386))) (q (q (w 0xf8c1f2835f0082 0x3c098803b11a6 0x12e0008853003a 0x4c11985111131) (w 0xa6c15482c10dde 0x23d4020805b0096 0x234c13b86c101b6 0xec1f2835f07c6)) (q (w 0x1b74429800f0262 0x9cc20586cd0d42 0x88a009c001003a 0xa140b6859f0fc2) (w 0x197c1678237005e 0xa4c15580cd075a 0x1d3c04986f08083 0x10c42cf817506b6)))) (q (q (q (w 0x1bdc3d482830dde 0xa6443a88450097 0x22dc02087f707f2 0x1b3437981fb0026) (w 0x36c47a852f0816 0x1bd413b86c104e6 0xd7c1f183e711a6 0x3c098803b07ca)) (q (w 0x4e0008853003a 0x21d430884d70095 0x214c29787f70532 0x9dc36080db11ea) (w 0x9cc36983e70dea 0x6640d24041803a 0x214c3a7863f039a 0x3c09880db11ea))) (q (q (w 0x12e00e82770d82 0x8cc44c81950a21 0x19600e82770d82 0x5d4212844d0ddd) (w 0x12c03bc4c902da 0x194142859f0c7e 0x1b4c0fd804100b6 0xd7c01d80130e42)) (q (w 0xf8c1f286f506a6 0x23d4429852f11a6 0x3c098827301b6 0x7400082770d82) (w 0x18fc03b82228027 0x194142859f0fc2 0x7ec06d88f50a5e 0x9dc36082730da6))))) (q (q (q (q (w 0x1ac0e6403b803a 0x10cc378807f0346 0xa6417182e1116e 0x36c47a803b00b6) (w 0x1b4c0fd835f06a6 0x3cc1b486f504e6 0x1b04429800f0262 0x1a8a020c01d04ee)) (q (w 0x117c159829905c6 0x5b40ba86ef08a2 0x19606d88f510a6 0x8dc28683bd0cbd) (w 0x19411182331132 0x1324263842509aa 0x7ec3ba87e10c7e 0x10420586cd0de6))) (q (q (w 0x1b04139852f0026 0x1bd41af835304ee 0x3c09880f306d2 0x4e0008853003a) (w 0x68c24084790de1 0xd0412884ab0332 0x7429781430c9e 0x102c06d88f5001e)) (q (w 0x1fdc06986f080cb 0xb8c24083e308ee 0xacc14c84a70d46 0x113422882fd08a6) (w 0x88c0b681750dde 0x1094032865f046e 0x1d8c31f882f0992 0xa0c2cf85a50fc2)))) (q (q (q (w 0x14bc20586cd03f6 0xd4c13b86c104e6 0x3cc1b486f506be 0x4c429800f0262) (w 0x36c00088f5003a 0x13240ba816a80cb 0x18fc02587db0ae2 0x167c18a83330ff6)) (q (w 0xbdc2d4861109ba 0x1fdc14c88750506 0xf8c229805b07ce 0x1bac020803b03f6) (w 0x194371871b0da6 0xda41af86f50026 0x4c436080f306a6 0x74297827704e6))) (q (q (w 0x36c47a8853001e 0x43c08540138002 0x4429801d0026 0x1142000c01d00e6) (w 0x2009c025004e 0x6007801d026a 0x9600080db0fbd 0x37a01dc0670955)) (q (w 0xfec1f140418a5e 0xec381404b820e 0x16940cc81a3105e 0x200c02082830ef2) (w 0x43bf88850a5e 0x9cc1a080250812 0x2454195403b803a 0x20bc381888708f6)))))) (q (q (q (q (q (w 0x1de42d281990346 0x4442852f0506 0x9cc3674041804a 0xec328806f0082) (w 0x10240008885003a 0x106139801c8077 0x221c23d8915124d 0x9540cc81a30e06)) (q (w 0x167c2d28763105e 0x44408787a50506 0x1dfc442852f01ea 0x9420480411006) (w 0xaa032c001003a 0x43bf8885110e 0x7d4243803080cf 0x5bc018c039012e))) (q (q (w 0x9442398475002a 0x1d8c41b81cd04aa 0x1b0c141859f0e9e 0x14bc01582d504ee) (w 0x68c352877f110a 0x16403280670e06 0x102402088030076 0x56000801d004a)) (q (w 0x3d40ce8011041d 0x68c02c871f00ce 0x221400e81cd03a2 0x1d3c01280010efe) (w 0x14bc00a82830b3e 0x11d401884728023 0x20dc0e7825104aa 0x5bc0d1874f0ec6)))) (q (q (q (w 0xb5438f859f02e6 0xac03382830022 0x14bc36381350262 0x1dfc442800f003a) (w 0x5435680250002 0x200a008c01d04ee 0x400e801104e6 0x1c1420487208023)) (q (w 0x942008c0110002 0x1c1c0fd801581c6 0xe615388c08063 0x23ec1b782990f4a) (w 0x11d40f9842509a6 0x167c3b1883704a2 0x940d180310f3a 0xb6c17480670e06))) (q (q (w 0x1b0c09a802b05aa 0x4c4139880304ee 0x43bf8011110a 0xc6297801d001e) (w 0xee14c83650211 0xdbc217898907c1 0xcb43e685a312fa 0xec14a83470072)) (q (w 0xac17482db00ce 0x4d400880310812 0x1dfc00e800f0262 0xcb201cc001110a) (w 0xee1a3849f0586 0x24dc3a387f90501 0x11d41c683910bfe 0xd94212842f07c2))))) (q (q (q (q (w 0xe401d829911f6 0xb6c16a82770a5e 0x68c44280110056 0x4c409a80670e3e) (w 0xc4204877f001e 0x741398803004a 0x14bc00a40118002 0x4d4033871f0346)) (q (w 0x7ec012800f0262 0x9cc40180110e46 0xc420486c70002 0x1422000c01d04ee) (w 0x119425b400f88a6 0x11e424986268023 0x23fc3c9821104be 0x268431a40158a1a))) (q (q (w 0x95c23f852907aa 0x138c26584cd04be 0x1e4c162850a803b 0x2ac00a801d004b) (w 0x5627184cd0996 0x84c23e825d0409 0x124429285270602 0x124c1338526803b)) (q (w 0x23fc3c982110c4e 0x277c00a402b8a1a 0x132c055801d0056 0x128200ac4e3099a) (w 0x92c0b2818d097a 0xa643b782cd0a16 0x80c23c847f134a 0x2ac00a802504be)))) (q (q (q (w 0x764ef84cd0996 0x9623c830308fd 0x195c36b87c50d25 0xcec407402b8de6) (w 0xc6366864d0d02 0x275408b83a10569 0xc201cc003035a 0x7cc01587c90f2e)) (q (w 0xacc08e829b0332 0x74c010808b124e 0x18341f180f50026 0x9e40ab817908a2) (w 0x97c1028169035e 0x123423480390156 0xc241838303061a 0x97c10281670526))) (q (q (w 0x11a2010c0ab004a 0x74c0ee84bb08a2 0xbfc31a81af0742 0x8423b82e105ca) (w 0x1e4c0b381690a16 0xa4c012825f040a 0x132c0558015003a 0x192a00ec9df099a)) (q (w 0x193a010c06100c6 0x86010868500ba 0x732015c81f0eed 0x14cc3ab40318afe) (w 0x1a2c36387270dfa 0x123c23c40398e42 0x204421586928077 0x1fb411140418d92)))))))) (q (q (q (q (q (q (q (w 0x1a62020c6c90082 0x155c252842b0a66 0x88c2c5858d105e 0x19b41f7855a80cb) (w 0x1c2a033c6c50d96 0x88c03287e1121e 0x5b402086fb00ce 0xac419684510662)) (q (w 0x7cc17581590026 0x10621d82d508a6 0xbc400182b5022d 0x162c41784a880cb) (w 0x19da033c0670446 0x19c389869301f2 0xb5422981f30082 0x4c19683310df6))) (q (q (w 0x564158845102da 0x984091806505d6 0xd941c5827304e2 0x23bc14c84e510ae) (w 0xec1198353002a 0x714240847f004a 0x1e4c0d58479038e 0x23fc28682110c4e)) (q (w 0x132c055801d0a12 0xa7c2da4013899a 0x1a4c34786850d16 0x150c01c40418d0e) (w 0x20401780b30e92 0xbe08e82330042 0x129c36489210e09 0x167c2d28563105e)))) (q (q (q (w 0x16401c8543050a 0xac119802f0116 0x564020817d023a 0x258c176827304e2) (w 0x132c05587930c6a 0xae24082d5099a 0x1d2429b85410e5d 0xfac345402f8002)) (q (w 0x8401786990d12 0x23c000884f0eee 0x16c12580b301ca 0xb44119827304e2) (w 0xb2401583690592 0xa5423082c305a2 0xb540e381c30026 0x54012847f08f2))) (q (q (w 0x6ac01d845306a6 0x143410886270f26 0x2ac00e850911fe 0x18f2009c4cd0996) (w 0xe1c1bb401d8a86 0x26dc292402587ae 0xce41a086f28057 0x1c5c1d98662805f)) (q (w 0xee24584b88073 0x149a020c2d7062d 0x16ac06e406589c6 0x1fdc20140678756) (w 0x1ae1c883fd060a 0xd42039c48f08f5 0x25dc44b4077852e 0x1ac295407f8916))))) (q (q (q (q (w 0x117425c406b8a4e 0x21e2a187aa810b 0x22627782650a4d 0x236233818d0979) (w 0x1fc200ec2370039 0x150c048c2830002 0x142a04cc68b0127 0x28e277852d042e)) (q (w 0xa62057c2d707a1 0x17b421e40b5869e 0x30e22a843c817b 0xddc4bd8005056d) (w 0x10b44998012818b 0x3260d184708027 0x33616682c10e95 0x33e21e88610991))) (q (q (w 0x34e1d482c30e65 0x3561a985ad142d 0x2502012c0a90049 0x3431340a98826) (w 0x37e1a3801081b7 0x1ca070c40f13f5 0x104430e40738352 0x3ae209878081c7)) (q (w 0x2802076c4111325 0x105c49040f1858e 0x3e629f892c81e7 0x1d6a085c28d0521) (w 0x10442e7410d8a72 0x45620987ce821f 0x256201fc14d007d 0x14f44a54117882a)))) (q (q (q (w 0x2040018082823b 0x20e20789fc8103 0x287207cc40b01f1 0x10443174123880e) (w 0x4c620a8968824f 0x4d60168447032d 0x6ba09cc04f0a8d 0x4f623c8477009e)) (q (w 0x4fe32a833b0dd5 0x4620a0c2d708e9 0xc3402b40a18142 0x466038808a80af) (w 0x1c005800d02b5 0xebc16088da8287 0xe34286414d8756 0xb1c288415389da))) (q (q (w 0xd5c08b41558592 0x5760fd822482b3 0x57e12082430285 0x55a0b3c1750fe5) (w 0x19c20abc00d000e 0x4b4075816b81ee 0x566213815882df 0x5c60e685f70191)) (q (w 0x31e0d180c70f05 0x5d423785f703a1 0x1b6435f86d5084e 0x18542624173818e) (w 0x5de0fd84270192 0x5e626288a30399 0x94c0d180f70ce9 0x5bc2b287c304a2)))))) (q (q (q (q (q (w 0x606271850a82fb 0x60e37582d70e19 0x162a0b5c0fd02d5 0x5d40fd8223026e) (w 0x30405c8660826f 0x3400387cc830b 0x3f433540078016 0x2ec361418b81f6)) (q (w 0x3aa0c2c1850cba 0x1c720cac1cf0efa 0x1b1c369871f026e 0x1ecc18c41978e46) (w 0x1740ca419b839e 0xc60ba8030832b 0x241a0cac1a30329 0x90406e419d8832))) (q (q (w 0x3760048003048e 0x6863e484ef1029 0x4ba0d2c0631051 0x1f542b441a980c6) (w 0x150429e872c8357 0x6f614f831a835b 0x1bf20e6c7c107a1 0xba419541cf8126)) (q (w 0x117428541d180d2 0x7c60ed832a83bb 0x7d626988f906e5 0x14a20fcc37f0871) (w 0xc2414c420389c6 0xa62102c4bb105a 0x7e4264420f892e 0x122c25d41f9898a)))) (q (q (q (w 0x88e0c28686843f 0x11ea102c38d0409 0x267a112c1b90386 0x89e25d84bd0936) (w 0x89c05ac34d0169 0x8d60d18250844f 0x86e10d82170a4d 0x25b211dc3e713ad)) (q (w 0x7fc275423f86b6 0x976078895c83ff 0x97e06087910855 0x7160e281bf0109) (w 0xbc32783370cad 0x119c0f584bc805f 0x2fc32c42618696 0x55a05fc397030a))) (q (q (w 0x91c286400b8016 0x1514300415789de 0x9fe3a0851084cb 0xa0637480fb0cdd) (w 0x1442143c97f0045 0x10cc226428f88ba 0x202417c83d08523 0xa8e1f486410f56)) (q (w 0xa2e144828b0339 0x152a018c1990061 0x7d2152c0ff0202 0x3ac34c41f581b6) (w 0x50c0fa42a78db6 0x277c31a4143801a 0x17602e811483eb 0x1c6208ac48b0279))))) (q (q (q (q (w 0x1340b0413d854e 0xb6016817e854f 0x2fa02bc1c700ad 0x10540de40bf8442) (w 0x106208804082ff 0xa120d2c4190349 0x103409541bd8a82 0x2be20880ae8257)) (q (w 0x1da0e3c1e9044d 0x20c36f4077852a 0x12fa110c2890dca 0x17432a422788a6) (w 0x754195405d8cca 0x253450b41d588f6 0xa163b187bd04a6 0xfb407c87bf015d))) (q (q (w 0x3ec05740f981f6 0xab61b084ce8557 0xa62027c04f13a5 0x69c12a42af8d66) (w 0x223c0dd81148563 0x85610a8a268567 0x9b215bc87d064d 0xd2c0e842bb842e)) (q (w 0xfe0fb803e83a3 0x88a0fbc4e90559 0x3444f440bf817e 0xab609983aa8447) (w 0x24d2140c28104a9 0x10b403c42c588ba 0x122c47940798e66 0xb4618082ee8597)))) (q (q (q (w 0x1a42169c0011099 0xb663448685024e 0xb8600080fd079d 0x1a2a171c7430b96) (w 0x1c7c33281830baa 0x62c0e642e58d8e 0x732174c00105ae 0x68c17442eb81f6)) (q (w 0xa4c14a840085d3 0x11d449783cc85db 0x1d8c16b81a3046a 0xbbe00088370f7a) (w 0x19a203cc22300f1 0x49c00e835306ba 0xf9c39582770d96 0x1be43e487190e4e))) (q (q (w 0x1ca200ec00105a6 0xc244c1847b0062 0x1e41c388e30802 0x1ddc00e82770d96) (w 0xb4c176824d04f2 0x2ba00ec0010f92 0xc4c05440318b96 0xbb6182864880f3)) (q (w 0x64618283090321 0xbe6180822505d9 0x15b440480790279 0x93429886410f56) (w 0x1e600086990e32 0x1e209ec467135d 0x1be439383e70f92 0xb6200ec2d3003a))))))) (q (q (q (q (q (q (w 0x204028407985c2 0xc14185812480a3 0x142422284ca8103 0x169c38641258752) (w 0xb8600085a685b3 0x7439383b10fd5 0x7600087c905a6 0xb4e37482e30d09)) (q (w 0x438680390b4d 0xaae15586728073 0x19cc0c181a305d5 0x1a2a175c0010e3e) (w 0x2a638f81830152 0x1a1408580950bf5 0x25600086ed0cde 0x2bc189816f0d21))) (q (q (w 0xa8c15e837b012a 0x1e41e88421083e 0x20242ab85df0152 0x40c586410c8e) (w 0x43aa80a880f3 0x2a640a8090812b 0x100a085c48b12fd 0x260c2168309130a)) (q (w 0xaf614989da8547 0xbf6000881d0ce5 0x10bc22e81bd0e41 0x156412981f3100e) (w 0x2bc14285d30b3e 0x1c34375867301f6 0x6f600084e30e3e 0xeb410b80cb0495)))) (q (q (q (w 0x201c0fb8445008e 0x14243fe82770f26 0x7de11184e311fe 0x10bc13b87930999) (w 0x1ff4271822303ee 0x204028816083ef 0x514125898b04ea 0x3e434940518616)) (q (w 0x206171866b0d22 0x1a243e5816b0255 0xb4c047802f0102 0xeb405980e701ca) (w 0x9143c98807088a 0x9b40df879500a2 0x11c182830b042e 0xd4c1b683870806))) (q (q (w 0xb4447f845d024a 0x14243fe8233037a 0x7dc08d83e709c6 0x146126801d0152) (w 0x1a2434282e90d21 0x6fc00d802102fa 0x9d413681450eee 0x844182830b048a)) (q (w 0x100c02381f30f26 0x1ccc4c284cd06da 0x1ff41f38051085e 0xaf40fb84e311fe) (w 0x4126801d0152 0x13341b6822a8037 0x118402d842f01a6 0x1ff4126801b07fa))))) (q (q (q (q (w 0x7405484e30a12 0x4e27180128037 0x238c10b883304d9 0x138c12682bd008e) (w 0x25d2010c3870ffa 0x1463908541027e 0x4028802f010d 0x864082811f00a6)) (q (w 0x54125815b04d2 0x260406c80d70266 0x1a2a00ac36d0466 0x2cc049870d05c6) (w 0x1194161805b002a 0xd4c01083ff07fa 0xf9c00d801301a6 0x142422988ff0ffa))) (q (q (w 0x4e00e80a909c6 0x1e200ac18b04a5 0x8e408e401b902a 0x260c00d87170d8a) (w 0xf9c13c8275055e 0xaf439c83b10982 0x6e1c684030612 0xbac010c8151275)) (q (w 0x4c1cb801b0eee 0x6e00083e7003a 0xbe15e82a30321 0x100c017801b05b1) (w 0xe341d883e7102a 0x6e000801d0026 0x1ddc26581a30439 0x22d413c835309aa)))) (q (q (q (w 0x190404a81270eca 0x438f81830dd6 0x1c943a68665047a 0xffc00983b107ce) (w 0xbe00e801b102a 0xbc00083e70041 0x1d3401c40218026 0x20544f58021005f)) (q (w 0x741f3801b07fe 0xaac375401b8026 0xf9c32088090e3e 0x48c33a40218002) (w 0xf9c17080208073 0x4c00d81ad0762 0x4342c485e08043 0xbf438e80fb06a6))) (q (q (w 0x6b439286730e42 0x8415182e10002 0x6c0d683b107ce 0x1c32010c013003a) (w 0xec41f380211056 0x1b1a010c0010026 0x2cc06c81f30aa6 0xd4c26a814d099e)) (q (w 0xf9c04a81270eca 0x8f4000871f0dd6 0x1c72028c7250cca 0x8f402880cd0eb2) (w 0x1c841fe874d0cca 0x6b400983b10e4a 0x7401083ff0036 0x449d40518002)))))) (q (q (q (q (q (w 0x6c0d6801307ce 0x841ff802f00a2 0x741f3801b035a 0x9e4172401b8026) (w 0x7340d1877704ea 0x1c7c339818301f6 0xa02010c001077a 0x178c2eb855905de)) (q (w 0x150c20f402f8346 0xbc01c40518002 0x544a683ce805f 0x1ef42f185590316) (w 0x1ddc13c80010bae 0x841d88051005e 0x74009801b09c6 0xa1200ac00107ce))) (q (q (w 0x8ec386402181f6 0xff40008013002a 0x4c00d83b9003a 0x133c06a8598802b) (w 0x1c0cc821304aa 0x1e64233847b1066 0xbe00080fb09c6 0x167c01789050505)) (q (w 0x138c33980fb050a 0x4010402f8002 0xec4415802e8043 0x275c386402f8002) (w 0xc141848301005e 0x138c1c680470806 0x6c1f3801d002a 0xee41fe80010026)))) (q (q (q (w 0x4e00e80130036 0x5600080310259 0x6e1c3838d0e65 0x7600087e70351) (w 0x4ba018c467096d 0x41cc40398002 0x146000812c808f 0xf32029c00107a1)) (q (w 0x41ce405b8002 0x206000839e80f3 0xf4a043c0010735 0x418c408f8002) (w 0x256000831a8127 0xc72054c001062d 0x448640cd8002 0x35e00085cc81ab))) (q (q (w 0x285a072c0010eed 0x40cd40e78002 0x416000816e81f3 0x1fa2086c0011409) (w 0x40d4411b8002 0x46e05d811a8003 0x476276891f0a49 0x2fe0c280bf0cfd)) (q (w 0x270208fc2290f25 0x332091c4e30f46 0x39205ec29f017a 0x18a449f412584f2) (w 0xb5405485b910ae 0xbd40048066824f 0x4ae196832b0572 0x392096c05f0071))))) (q (q (q (q (w 0x68c07c412f83c2 0x1a4196413385ae 0x143423289ca827f 0x203404a41458a22) (w 0x5360d58038812b 0x24da0adc49909cd 0x70c489416b89da 0xb3c01a416f928e)) (q (w 0xa641c7850a806b 0x118c22689a30312 0x251c1a189ea82fb 0x44c1f141838916) (w 0x1324279808e830b 0x5fc3fa80ec8323 0x49e09384308337 0x6a61a7834d12d9))) (q (q (w 0x14320d5c1fb04bd 0x109c08b41ad8436 0x6f61328488822f 0x1420e1c30105e1) (w 0x4b20e6c5bf0ada 0x15a04ac05f012a 0x10e195808b0086 0x51a045c1e70231)) (q (w 0x1f241ff830111ce 0x3bc04f80b08233 0x2c60a5835d0196 0x344353809f0755) (w 0x12a006c103001a 0xddc156409f85b6 0x1f24058800d013e 0x1e2a18006801b)))) (q (q (q (w 0xb7c0b080ad1031 0x51c0a48055061e 0x1c3b68119001a 0x274153400d8342) (w 0x1a2a02ac3ff0242 0x150c32a871f032a 0x19c13787c7013b 0x13432187cb06ee)) (q (w 0x1363b687c902c2 0x1f419583010a55 0x3943b6804d0012 0x1363e4815b03c6) (w 0x9cc3638237032d 0x1342a1866504ee 0x70444780550136 0x6e4072800d02b6))) (q (q (w 0xa64019800703c6 0x12c421881a10eda 0x143443e846508ce 0x1f243fe8511051e) (w 0x14240d08006801b 0x37c23280338932 0x86c003404d8f92 0x6340268299092e)) (q (w 0x15640a800d0f92 0x140c02a815b0a4d 0x13414c8497096e 0x3443e87c9031a) (w 0x1194107400d902a 0x21f400684bd0976 0x3648287c9102a 0xea40ad831f1065))))))))) (q (q (q (q (q (q (q (q (w 0x86c1c38527000e 0x143447f848b112e 0x241440a87c909da 0x7841ae827a80ab) (w 0x8bc19181350496 0x14241c383ab0752 0x6ec0df826702b6 0x23fc2868217000e)) (q (w 0x1f24482881509da 0x85c00384990a4a 0x2054276850d11fe 0x26e3e4800d120a) (w 0x1c7c39181370d8d 0x14a204fc5430e3a 0x1f2440a84ed070e 0x109c507815c815b))) (q (q (w 0x1c7438f87230d8e 0x1f409540b18a86 0x1fdc00380dd02ae 0x26fc13884af04e6) (w 0x2c43e385270a52 0x142422988ff0f92 0x8bc059850d0466 0xeac1d485ab0536)) (q (w 0x10bc4c2809b015a 0x13b40b5850d00aa 0xa5414b8905102a 0x266a006c7c9001a) (w 0x41202ac2b713ba 0xffc3fb830113c2 0x10f42f9856d1336 0x1c8c21380550536)))) (q (q (q (w 0x278c38e83b90f92 0x12dc28084531342 0x1561da890510fa 0x13340ff815b01b5) (w 0x14043e4805500ca 0xed443e84b708ce 0xc040f84055920a 0x1543e4899b04f6)) (q (w 0x12ec25b842f0a02 0x1a2c4d0887d13c6 0x24141da85430e3e 0x1c7a02ac00d049a) (w 0x56c4df407d8a86 0x1404233827903da 0x125c25d84b700aa 0xed43e489a110fa))) (q (q (w 0x1a02ac00d120a 0x1f24044852704ce 0xbe40ea81ec8137 0x1f1c02a889705ba) (w 0x12dc28084670136 0x268443e84970976 0x343e483b5120a 0x13b4284400d902a)) (q (w 0x2b625a887d00ab 0x13c0da82710365 0x2b43e440b18372 0x2b40e981ee815b) (w 0x39a056c8150162 0x19cc1ab80fb0f82 0x1f1c058c5430e46 0x12640dd809b00ca))))) (q (q (q (q (w 0x1f24276819902ca 0x1d409c40cb87ce 0x1d60d881b50006 0x12e4068c4670135) (w 0x2524001813881bb 0x247c06e40e78366 0xd1c1fe80cb00ea 0x13b43e5800d102e)) (q (w 0x1f24056887d02d6 0x1c72065c815120a 0x6ec29640ef8a86 0x9c407340fb8932) (w 0x5ac06580fb00ea 0x1f24482887d09da 0x24aa065c815001a 0x13c24b846505ea))) (q (q (w 0x13e48984bb097a 0x2e28682170015 0x2b4065804f1209 0x13e40a800d0f92) (w 0x24f2005c8ff0015 0x37c43e8299128e 0x32e0058526815b 0x205405684ed0f2a)) (q (w 0x1f24482848b001a 0x12d4284404f809e 0x1f40d180b0815b 0x1c8c0d586c68163) (w 0x62c04c80e78a86 0x2c4072827904ea 0xff40a988570466 0x3440b852507ce)))) (q (q (q (w 0x3743e3842f0f96 0x2b40b587c909da 0x1f241a1829909da 0x13b448f8815068e) (w 0x20541a383430532 0x842cf40ad8f92 0x1f1c2a1827d0ce6 0x54c4d982330136)) (q (w 0x225c21883e707fa 0x5ac056888f0916 0xd0c3e5829909da 0x13c40a87c9068e) (w 0x125c232895e8043 0x87c25d8913097a 0x2b610b80068137 0x149a058c7c902b6))) (q (q (w 0x37604d84b10a06 0x142207dc0fd01cd 0xcc25b41038342 0x1f2400680b101ba) (w 0xce40a8021011a 0x37c06ec465140d 0x4862a187228233 0x68c0778471084e)) (q (w 0x1b1a095c7c700fa 0x12c4288412d8a86 0x22bc0ad8006826b 0xc0409bc7c90a56) (w 0x119c4ad888f05ea 0x251c25b892b0862 0xcc3fe813501be 0x343e480210136)))))) (q (q (q (q (q (w 0x86482804f102a 0x23fc286802b0159 0x13b41f9802b8a52 0x4643fb40338f92) (w 0x1340468510809f 0x263c16d829908ca 0x1f2443e804f0246 0xe2019c9050066)) (q (w 0x144a056c7af017e 0x8208cc1a1048e 0x8600688150066 0x9cc137856d0159) (w 0x31c23787c70bfe 0x76c07780e5084e 0x80c21981211346 0x12dc240882d001a))) (q (q (w 0x72402c87c9059a 0x1f416a8295120a 0xf0416082c711fa 0x142a019c021102a) (w 0x39209ac2750e82 0x2b403d827302e6 0x109c23785ff0ada 0x10cc09089a301de)) (q (w 0x1f416a80590902 0xb0414a81c911fa 0x147409a83c1001a 0x12dc24c88150066) (w 0x241441687c9058e 0x23b203dc021059a 0x1ec0c084cf011a 0xcc1ea851d026a)))) (q (q (q (w 0xb3425b8499105a 0xf043e48905058e 0x2c2019c021102a 0x142c03dc815011a) (w 0x12dc40a80330a3e 0xb1c3e48905059a 0x241415b80f10042 0x843e482950582)) (q (w 0x22cc0c4812e8067 0x1d400384b30642 0x96c10b807b0f8e 0x120416a800d0a16) (w 0x3d429488f10932 0x1fdc1c289b90212 0x8403e838f0f92 0xb9c01982db0532))) (q (q (w 0x2b602887ae811b 0x12bc19680590276 0x42407a88f1011a 0xa6401087c9070a) (w 0x482046c03305b6 0x22d4237842713be 0x10bc077808d0aca 0xb9c16a89b900fa)) (q (w 0x12041c2838f0fee 0xcc16d829911e2 0x23640a87c90042 0x21dc3e388b30249) (w 0x46c3d8412f80fa 0x269440b812f0f5e 0x3d4046829b102a 0x23c41c284810212))))) (q (q (q (q (w 0xec400687f70532 0xb543e480330042 0x23648282e705b6 0x28a41c289c306e9) (w 0x8400687f7113e 0x241404687c90066 0x764148408d902a 0x77403d87410406)) (q (w 0x125c14c838f071a 0x11740c1894702de 0x234495832b0136 0x340108033102a) (w 0x84c0a1411b8f92 0x62410184cf038a 0x1174225844f0866 0x22b411a412f83ba))) (q (q (w 0x6d40f080e50192 0x112408f87c70012 0x12cc0f98257084a 0x133c26581c50902) (w 0x1f43e482031272 0x3a409640c983ba 0x1f244d682410f8e 0x71429640e98466)) (q (w 0x163c07480070932 0x1134041816d0b8e 0x324219812102fa 0x774097829b0646) (w 0x3440b83b108ba 0x27ac39c808d0f96 0xe141c787c90686 0x23c2074c02110fa)))) (q (q (q (w 0x4d601087c90932 0x54400bc0171429 0x8844e780ff0202 0x95411a80e10106) (w 0x17e42ac85c31082 0x1f1c09581a30bfe 0x205c1ab87c90a2a 0x3bc03e8121084e)) (q (w 0x12bc45780068257 0x4e63e4850b08ce 0x9cc3d7854300b9 0x17609088170256) (w 0x9c43d780fb0f8d 0x120402e80e504f2 0x1c0c682430972 0x8cc40b84f9042e))) (q (q (w 0x4e4283852900bb 0x2343e583b1026a 0xd0c4d289eb0e72 0x3a443e838f06f2) (w 0x1f2400680210236 0x3a421784cb102a 0x21f44f5838f070a 0x1f2440a811b0686)) (q (w 0x241207dc9050042 0x843e482dd13d6 0x2dc00b411b81f6 0x21040708083139e) (w 0x17200bc3570b86 0x120429681390a0e 0x109c00b85f908de 0xdc2658121026a))))))) (q (q (q (q (q (q (w 0xe141df82f50cca 0x1dbc1a18379071e 0xb541d887c90a2a 0x205c48288150a7a) (w 0x3bc04687cb001a 0x3ec4ee86ad0dc6 0x1c7c21780330042 0xbd200bc5430236)) (q (w 0x46c00b895b1422 0x1f2440a890513ba 0x2340198021001a 0x1ec294400d81f6) (w 0x125c14c838f03ba 0x2414074894713ba 0xcc01087c9102a 0x392006c00d01f6))) (q (q (w 0x15c16a88b30116 0x5e24081d107ba 0x7c03881e703c1 0x22cc00b80e5006a) (w 0x5e24083e101ea 0x7244d5806f017d 0x21c1e2829b059a 0xec41a98385008e)) (q (w 0x7c00b825c803f 0xb5423785f90b86 0x268440b89c700ea 0x1f1c24b8481134a) (w 0x4842138269135a 0x1f410a842f100e 0x1ec0ee80ef0916 0x126400381a10a52)))) (q (q (q (w 0x241413087c9026e 0x1ec2868815001a 0x126400381a10a52 0x20544828261026e) (w 0x241200bc7c9001a 0x1f2200fc00d0696 0x864828815009e 0x1c0d084b10a11)) (q (w 0x7c010809b03d2 0x241400682610f92 0x6bc4474033902a 0x256c180843105ea) (w 0x86c044892b0ffa 0x68449b803301be 0x26c0f481e7000e 0x7c00b87c90042))) (q (q (w 0x2054006890504c2 0x1c0d081ac8043 0x7c3e484bb03d2 0x2054006890504c2) (w 0xd6131827a8067 0x1a403789490142 0x84402183ab00e2 0x64c1c384b10482)) (q (w 0xa64284850d02ae 0x148c28e80071212 0xcc24c84970916 0x84026804f07fa) (w 0x98400f80170f92 0x8640a800d120a 0x31c3e3820104c5 0x164036894902c6))))) (q (q (q (q (w 0x72409f82d507b2 0x1f416080f1056e 0x125c24585230532 0x71c00387c90902) (w 0x39440a8261071a 0x5c010820503ce 0xce482800d003e 0xe94016806f13ed)) (q (w 0x84c4e383270656 0x86c044852713ba 0x68401980df128e 0x8140e381e7000e) (w 0x24141308021071a 0x5c00687c9102a 0x150c375400d803e 0x18642e24017801a))) (q (q (w 0xa7c09880ed0902 0xcd432a401f884e 0xdf420e828d0aee 0x7e412780af011e) (w 0x78c2b98007041a 0x1224072860303ce 0x1040a0819f0346 0x16f42d688b510b6)) (q (w 0x145421e85f10bd6 0x128c40a84f90f92 0x109c00b82d7120a 0xd640474021886e) (w 0x18043028545054a 0x53c0d3819f0912 0x17ac2d688b50282 0x642016c2d70be2)))) (q (q (q (w 0x6f2019c35903fa 0x50201bc1a7033e 0x145401980371106 0xe0c261404185ae) (w 0xd542fc810f1082 0x151401b87fb0282 0x1cdc020810101fe 0xa2414e82a1005a)) (q (w 0x1f2428a84370042 0x109c00b89050946 0x273c1c188c28043 0x11bc2fc88410796) (w 0x1062a1871a805b 0xca021c1010561 0xb402d403381fe 0x18842d88355011e))) (q (q (w 0xa7402180330a9a 0x1cdc21f843d0032 0x156431485ad0e6a 0x11bc2ff85f90bfa) (w 0x12dc22984670042 0x268417b84970976 0x1454213801f102e 0x13e448283b10f92)) (q (w 0x5c16b8041102a 0x2684009899a8033 0x48427189df0c6a 0x343e487cb0032) (w 0x142a009c905102a 0x270c055811f059a 0x6627188070996 0x1ebc07380f70f69)))))) (q (q (q (q (q (w 0x27c1fd80e504f2 0x2c44d588170a52 0x8cc0c680071342 0x12f42858499092e) (w 0x1f40098019096e 0x2414126842f01de 0x284a00fc7c9102a 0x7a010c7f71422)) (q (w 0x441dc89970a3a 0x841498295059a 0x1f421780130032 0x241440a800d0f92) (w 0x10c2009c24d01de 0x149c23b87cb005e 0xf9c1ff83010fee 0x122c3cc8a110a02))) (q (q (w 0x1f24009875313d6 0x342009c905102a 0x241440a84b70a02 0x48427181f48033) (w 0xec43e487cb0262 0x7e40b8017102a 0x1e42e3856d0001 0x9cc07287af017e)) (q (w 0x205c00b826f04e2 0x138c28e89968003 0x205c14f80008043 0x6424b89a51342) (w 0x1f2407780130f8e 0x5c48288150762 0x1f1c0d181708003 0x6cc51283d704c6)))) (q (q (q (w 0x3940bd8003000a 0xb04227816d03ae 0x8441c684cf0532 0x57c05880070a52) (w 0x10cc2718181031a 0x1f44d08935084a 0x5bc3cc8481092e 0x422e8913128e)) (q (w 0x241440a800d0f92 0x1c12187928003 0x201c26582110156 0x5e2002c8150f92) (w 0x1952009c17503f6 0x5c03080198a86 0xbe12b806a805b 0x9dc4a1847b0139))) (q (q (w 0x8c0e587c900d6 0x2ac08487cb001a 0x82c1038009014e 0x28c49c802f0f8e) (w 0x12d43e487390966 0x41638815120a 0x68c23d807c805f 0x8c4059814d0332)) (q (w 0x14143d78007030e 0x1ac2928277037e 0x1f2439c84b30146 0xb1c0118905096a) (w 0x2054017800d0002 0xbc13787c6805f 0x3bc0b385be805f 0x10cc16b844d0126))))) (q (q (q (q (w 0x9643e5847b00fa 0x1c4c3818707c6 0xcc400b806b037e 0x1ce425980a31272) (w 0x205448284b50f92 0x3400082c70046 0x1312021c02f025a 0x11ec21281990aa2)) (q (w 0x1f2c099807d022a 0x1354136827b0096 0x7ec0358525037e 0xbc09680430f8e) (w 0xcc400b800d0046 0x12d405181cb058e 0x241425989390242 0x439c87c9102a))) (q (q (w 0x7ac0f48006805f 0x12d425980a3005e 0x1ce448288150f92 0x66c3e5402f8002) (w 0x24e40d480ef0242 0x241440a87c9010a 0x3ba021c331002e 0x109400f8047858a)) (q (w 0x24c2db88b508de 0x5c00687cb05ae 0xd344f5807d0662 0x205c02184810f92) (w 0xbc40a80b5076a 0x448283b10e72 0xd341c289eb1216 0x241400687c9016a)))) (q (q (q (w 0x1f1a00fc0010e72 0x15640568185107a 0x109c261861b0ada 0x1f41a980f509aa) (w 0xd6c1ee80450a4a 0x4841a883070046 0x241400680771382 0x1f2011c8150f92)) (q (w 0x1f2415982550346 0x10e3e381cb120a 0xc1c29285010971 0x1f24017801f06a2) (w 0x1ce44828815001a 0x11a00fc001058e 0x5c1d884810262 0x1f2c03e83b5102e))) (q (q (w 0x1ce41a689eb1216 0xe3c2658121001a 0x241400080b5070a 0x2d447887c9102a) (w 0xbe48287c90002 0x10cc21780c9025d 0xe144f5890b005e 0x2d41a6838f076a)) (q (w 0x1f2400f8059005a 0x1ce44828815001a 0x9c064401f8002 0x10bc485812f056a) (w 0xed41c289eb0866 0x2d41a6802f071e 0x1ce440a800d0f92 0x9e4828001058e)))))))) (q (q (q (q (q (w 0x10c423d81d30109 0x28c003402f8866 0x1f2425a81e303ca 0x266a022c905102a) (w 0xc1c02284b90a02 0x7c072802706a2 0x24140008739058e 0x600687c9102a)) (q (w 0xd5c071842712a9 0x2a4311805a803f 0x5ea013c29f06ae 0x9e40aa82770312) (w 0x11e16482bf089e 0x77a026c0bb0129 0x3bc11b842702ea 0x150c332812d00fa))) (q (q (w 0x24dc0698508809f 0x1ccc035894680af 0x13a02cc0570a42 0x164027c98d132a) (w 0x13043e4827901ca 0x3405983a90536 0x41d580d906ba 0x130402787c880b3)) (q (w 0xeac05983a90536 0x1d02027c0e50002 0xa3c04281c5016a 0x14ac0278733128e) (w 0x15c276835d04f2 0xeac06c87c9001a 0x83a02dc0590002 0x36413c805b009e)))) (q (q (q (w 0x15c1ae83ab09da 0x1f241ab8815039e 0xd4c4828001001a 0x24178404f8792) (w 0x9cc08f82f908f6 0x36c24588970f2a 0x1174267842f0422 0x202c27184cb08ce)) (q (w 0x343e481210ffa 0x13c40a805d8002 0x13e48283530792 0x56c0df81c7050d) (w 0x22bc29584ed04da 0x18600687c90a4a 0x1a624b848b1215 0xf8443b810700c2))) (q (q (w 0x1863e4800d07ba 0x1f240d0821b0a25 0x44d8406d8002 0x4a037c90508ca) (w 0x26740d180ef084e 0x484000843300fa 0x254c049401381ca 0x109416a8071898a)) (q (w 0x1354009888f08f6 0x6e40728527005a 0x1bc00381e3037e 0x4b4198834f03f6) (w 0x1f1c13b801112fe 0x1b4000880b0242 0x1f2c03087f708ca 0xd4c02788150f92))))) (q (q (q (w 0x11945038273120a 0x20543e580610fee 0x43e48353009e 0x406e404f920a) (w 0x4a03ac7c9102a 0x6fc0f1852709aa 0x25fc096806f000e 0x202c03a806d04ee)) (q (w 0x241403087f708ca 0x1f1c3e488150002 0xbc0d740758226 0x42c23b847b044a) (w 0x44c08880750916 0x1fdc232880b07ca 0x2054000890500c2 0x1094038402f8f92))) (q (q (w 0x223c26a81fb005a 0x6e429387c701ca 0x1c0df827303c6 0xcc41a7812d00de) (w 0x1e64085806d04ee 0x119440581210916 0x448280610fee 0xbc16a87c9102a)) (w 0xdf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1777793),(2,73753441132027985282826369),(3,98967590600833),(5,9187577545776375890091),(6,1695873),(7,136905573990505),(8,1121528814205796553),(9,5050919227134694551321082040115255),(10,32342160285471891861487630),(11,1056846),(12,9664733200),(13,8486497687635838484680),(14,23878351220449002249248790),(15,287236849679589296934451019855),(16,42041886293351530485229595102545559756),(17,37555153553317587737443461383972053006),(18,133055739748507),(19,284757342270103324890820632650),(20,127007620407335),(21,9335174031759432679553),(22,79173494628367),(23,986403780672348289),(24,1121528814205796521),(25,4243192539749424783379),(26,56826228938466804081344666),(27,168798665395774055638519414805783537401862),(28,157232243326990),(29,1139543212648366256),(31,156547004622481810268906287430199360503818),(32,1056869),(33,94909015619352299743600666),(34,8707854109619774677121),(35,9187518995133734576262),(36,13651113095330943262802),(37,1139531115805270173),(38,26297088411492833627938833),(39,87419832131663),(40,157232243359758),(41,1558296054712582170),(42,1139547610493419733),(43,75264635367604908268863694),(44,41377110013894486334685169569716248691),(45,5050916749742868594924004897202291),(46,75264524583554372288389234),(48,75264524592566522768253057),(50,1139547611231781052),(51,65289927304997658451706002),(52,76473450488742895968469198),(53,1139540462124204220),(54,1121526065158070401),(55,8670956118421275680847),(57,1085496716369977517),(62,15704531050),(63,1139543212648267957),(64,1540278906820018198),(66,1121528814205984944),(71,1558295504352788506),(72,128),(73,1504246261309063182),(76,1294366),(88,8892267496166762283137),(90,132505379938449),(94,31435871780660140250316814),(97,35063091988392191936053318),(98,4908912642396202648349303235002568),(101,76473745668182068604272811),(102,1504245711217672206),(103,34760454700612563551961138),(105,8597218685024632193230),(106,2066283061724846407694),(107,35063091961364546388115530),(113,100949254004974105169363023),(114,1425454),(117,1288079525166702606),(119,15436095590),(121,1288077325875011598),(124,2951834876849175216142),(129,1121523865061073025),(130,10552519480646496935950),(132,1139531116342476954),(133,1139543212648112304),(134,2066283061724846432270),(139,2332742055024220923773504356761679),(140,9187523502580310417537),(142,76473745654662473629475025),(144,16241401970),(145,76473745663681218024767700),(146,1302574),(147,38219909533030240429049774435610517574),(150,12214870070),(155,8892393614000302391425),(158,1121528812863414441),(162,9187564034978970435768),(170,136903225057464),(172,284758551638698843234070356047),(181,9335174030110903435477),(187,287236849716500806075570118703),(191,12322888959833724805134),(194,990912328102273183),(199,139102986313901),(206,2914918868503522131982),(208,16443154561),(210,355810211635912726),(212,76473745654671269923790993),(225,995415378242396298),(230,184170278240270),(257,1139547611231649980),(260,1103514961828012178),(271,1139543212648169648),(274,129206173704365),(275,1085497266528452713),(287,626472924403067052012930293960),(309,1139540462862180509),(319,75264192533135705326846096),(325,355821206282387470),(327,1121528813870317752),(338,122407096840672632358789126),(349,851282596570955932),(357,76473450479738995181469900),(374,132505983885488),(380,1085496717645291693),(381,1630361895557636173),(429,1085496717980950733),(510,139103053611165),(535,15705358563),(536,16242229475),(537,16242262243),(540,13724936103172250435636),(559,1085494518957662409),(684,3547451),(694,3547423),(726,3514715),(733,3481935),(737,3449175),(788,3449191),(855,981870487116439579),(921,8486475169637500305608),(922,196819561537603),(923,196819561537571),(947,3481959),(963,118211527385238),(972,1139543212648366288),(976,1139543212648317130),(983,10604257310),(984,10201604120),(995,12483305530),(996,2064513),(997,14630789210),(1019,139103053766856),(1022,1139547611231617208),(1028,3416411),(1029,1139547611231748312),(1030,2744607),(1033,1139543210634641553),(1034,2031745),(1035,14362353750),(1049,129206173802669),(1099,1139544862318485724),(1107,990912328639144083),(1109,3481963),(1111,139104060407989),(1114,3416427),(1118,1103514963975757970),(1121,35063092006408789468790858),(1140,136904768684149),(1151,136905573990569),(1154,1966209),(1161,1121528813870252208),(1167,9187577559523492823249),(1176,1121523315976634537),(1179,1121530463808970968),(1180,1139547611231781084),(1187,1121528814205984976),(1192,1878060425422848074),(1195,2941275),(1206,9335174027361318961352),(1207,120960976576587),(1208,118761684885527),(1213,8929206035155875692742),(1214,132506990485703),(1215,132506990485680),(1216,968386083359547545),(1227,599233709292125307270466224332),(1228,8560329705972183711912),(1229,1139544862318362829),(1230,9187564043226314375342),(1236,1139539913106604205),(1237,1139547610493149365),(1238,1139547609687875765),(1240,1121523865061040297),(1241,9335174030111171870889),(1242,797232803033186448),(1249,76473745663681217957617864),(1283,9335174027911947329752),(1284,76473745654663023385247945),(1300,120960977551507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1093446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xcc41a7802d01f1 0x1fdc3e381a30022 0x1f24482881500c2 0x1bc03e802f05aa) (w 0x11945038273024a 0x43e480610fee 0x230a008c815120a 0x142407784d5084e)) (q (w 0x120414a837508be 0x202c219812100fa 0x2416a88150002 0x1f24245849705e6) (w 0x15414c4009801a 0x205400084970012 0xaec289402f8f92 0x1fdc27681850a52))) (q (q (w 0x12c40a80010532 0x428440558f92 0x5dc0724061902a 0x1f1c13c80ef025a) (w 0x1c0c2845f027a 0x1354277851d0042 0xbc02a829500c2 0x3440581210866)) (q (w 0x126424088150002 0x1f24245807d092e 0xa7c0fd80ce805f 0x109c09688170f8e) (w 0x9dc1af8121135a 0x1fdc4e1800701de 0x1194233845d0532 0x122c03e802f08a6)))) (q (q (q (w 0x13c4828499092e 0xbe00887c9102a 0x11d404b803d007d 0x22ac0218251087e) (w 0x186c30b85590ece 0x30c26181a30512 0x109c0db87c701ca 0x1f4003826704f2)) (q (w 0x22bc295812109aa 0x10c4077899b06b6 0x11744b687f71386 0x2054229846508ce) (w 0x12e201ec7c90082 0x1f241fb852b037e 0x260406c824a807f 0xafc4cb83ad0a22))) (q (q (w 0x14ac0df84bf0216 0x1b4000880b001a 0xfc4b6829502ca 0x1422020c8150f92) (w 0x89400940438a42 0x9dc4bf812d03c6 0xf54021852709aa 0x202c01f896d0082)) (q (w 0x1f1c3e488150002 0x1fdc4d8897e8027 0x1b40008013000e 0x392020c8150f92) (w 0x2d40228093005a 0x16ec25b84b90662 0x131c025861705aa 0x14ac26a84ed04da))))) (q (q (q (q (w 0x4b40fd80410a4a 0x1f1c0098007027a 0xf4405812100da 0x24140278011005e) (w 0x9cc3e488150002 0x12dc4be806a8023 0x14244bd85210027 0x4405838706e2)) (q (w 0x9fa016c7c9102a 0x14ac27681bf016a 0x1143e480010a4a 0x241401684b70972) (w 0xdc2016c011102a 0x1494276802f818a 0x343e48939007b 0x117423280110002))) (q (q (w 0x10640a8905005a 0xbc3fe80b100c9 0x1041c38299060a 0xb4232846708ba) (w 0x2414000800d0f92 0x1ff2016c011102a 0x205400087c9000a 0x23c15082a4800b)) (q (w 0x187c21e87370e6a 0x17f421c86290b5a 0x109c23788c30bf2 0x26b43e380050242) (w 0xde42768387041a 0xa6400380ef085e 0x114c232846708ba 0x13e448287c90a2a)))) (q (q (q (w 0xbe03e82d7102a 0xb5c21388e91185 0x2054000880b0242 0xaa41b840418f92) (w 0x3bc0b5844b0532 0xbc40584330082 0x126424b848b00fa 0x43e4802d0902)) (q (w 0x1f2c40a804f120a 0x9e44ce402d8022 0x2662021c48b0866 0x1c0f1843304ee) (w 0x13bc22e8511031a 0x13040218085126e 0x2054008802d00ba 0x11648280010f92))) (q (q (w 0x1ac0e18003008d 0x6fc022847b0a56 0x2140c680070372 0x13bc2888043128e) (w 0x343e4893708ba 0xb402e84c10002 0xe4828011102a 0xbfc1808031026d)) (q (w 0x343e484770596 0x89c0614031902a 0x1354003829f037e 0x14ac29288af102e) (w 0x109c02787c900b6 0x1304218803100fa 0xb402e800301de 0x10e4828011102a)))))) (q (q (q (q (q (w 0x149440b84d5003d 0x10c198801f80b6 0x1f407787cb0f92 0x130400184310062) (w 0x4440a802d00ba 0x7c3e44043920a 0xc403e80ef0f96 0x17426080030862)) (q (w 0x24140088815005a 0xcc44d884be803f 0x40218467003e 0x45a00fc905102a) (w 0x35c40b84d5001e 0x109c00f83e700b2 0x4018807d05ae 0x10c407787cb009e))) (q (q (w 0xb402e84c10006 0x3e4828011102a 0x10f414f8057102d 0x114c26a85f90c52) (w 0x109c02088c308de 0x1204245807d05ae 0x17400180ef001e 0x205400887cb005a)) (q (w 0x2414000800d0f92 0x255c0474003809e 0x734049400f887a 0xf7408482d501ea) (w 0x23c09480808023 0x16dc2dc88090b86 0x7e16b829f01c6 0x122c23d80730195)))) (q (q (q (w 0xb2c2298126805b 0x5ac276803b005a 0x132c0138120805b 0xb403e842f05ae) (w 0x5ac1c380ef053e 0xcc418280b509da 0x2054000800d0f92 0xf9c48281e70f96)) (q (w 0x132c0ac8120804f 0x1f42178299070e 0x3bc22984650a3a 0x12f417684bb043e) (w 0x1f241f380271226 0x24140f387cb102a 0xd5c213800e804f 0x1f1c00280fd0242))) (q (q (w 0x1c16b84ed135a 0x1f4217829f0532 0x11942338499092e 0x12ec10f80ef08a6) (w 0x24143e48913097a 0x3e00187af102a 0xd4c1ab84cb0241 0x3bc03e842f003e)) (q (w 0x2d4276816b112e 0x79c013800f0662 0x18c02f80e50032 0x43e487af0f96) (w 0x3e40a8003120a 0x43e4811d0169 0xba00fc905102a 0x120424c849706a6))))) (q (q (q (q (w 0x12f425d821f01a6 0x400687c91226 0x6a013c815120a 0xd3c05a801f02d6) (w 0x39400c81e7004e 0x1f2c40b806300be 0x400687c90f5e 0x3c40a8003120a)) (q (w 0x6e276891e801f 0xe240a282170a51 0x12640348299000e 0x12f425d846508ce) (w 0x640f38813001a 0x1ebc03180e500be 0xc0008815001e 0x2d200fc7c9120a))) (q (q (w 0x6400f81a90036 0x205400787af00be 0x1f2400089050006 0x2d423284bc8037) (w 0x79c00d83f30fee 0x18c02f80e50032 0x24143e4800f0f5e 0xa62007c8150006)) (q (w 0x24141fb83f31412 0x6e3e488150002 0x7940f1806d000d 0x7e40a89050966) (w 0x2cc0608787102d 0xc3d78175003a 0x7640a81550466 0x12e2013c29f0099)))) (q (q (q (w 0xb640a890508ca 0x8bc01282090069 0x41d683a9014a 0x692012c7c90a42) (w 0x7406080ef0052 0x3ba00ec0030f5e 0x8b43d8844f004e 0x205c00e812d048a)) (q (w 0x63407289b5004a 0x142428e802d003e 0xd3c15f801902aa 0x1194405801b0662) (w 0xfdc1f987af0532 0x205400189050002 0x63c08540198f92 0x48c4d58997000e))) (q (q (w 0x34149829508ca 0x205409e80190f92 0xa6200dc9050002 0x1c2768499007e) (w 0x4f43e489ab0a12 0x764828001102a 0x3bc21881a90045 0x270c00e845d095e)) (q (w 0x9d4072801b0022 0x640078815120a 0xcc400187af0f92 0x24dc27188bc8023) (w 0xb540778a2907ba 0x15a42dd809302fe 0xcc4008812d01e6 0x3c40a89050002))))))) (q (q (q (q (q (q (w 0xc3d780190f92 0x125c0104011872e 0x5ac22e89470f32 0x25bc066401f926e) (w 0x15a42e185bb0102 0x8607980c10ace 0x42416a80f50339 0x122c11f402587ba)) (q (w 0x15b407a8050804f 0x10f416a85f307c6 0x9c03e8427017a 0x944e181210862) (w 0x4b400d801d08a6 0x7c077829f0042 0x400683970022 0x640078815120a))) (q (q (w 0x4600187af0f92 0x6fc4098023026d 0x125c29588af000e 0xd7c4e182990862) (w 0x7422e80d301de 0x4f400c800f001a 0x241413a80e50002 0xb200dc7c9102a)) (q (w 0x1c24c852b037e 0x4f400d84651356 0x1f2440a89050002 0x6e00888170032) (w 0xf8c14d82d50199 0x14405980f5075a 0x185c2b685bb0072 0x1e8403e401d8c36)))) (q (q (q (w 0x9c44ce80ef084e 0x131c21281fb0f8e 0x241400087c90986 0xac3e4401f902a) (w 0x109c03e40218002 0x267400380ef1366 0x43e4827104ce 0x8e2128815120a)) (q (w 0x9606a8971098d 0x9241a988a700cd 0x99c01180070986 0x8cc01281fb0f8e) (w 0x1ebc00e801b025a 0x1354000800f0006 0x84271812109de 0x1f2400c8011102e))) (q (q (w 0x12403e4023902a 0x3bc218802706a6 0x1444147846501a6 0x1ebc00e8905001a) (w 0x1354000800f0006 0x205c01084e30242 0x20543e480190022 0xd4c004801e804b)) (q (w 0x14ac24b80690532 0x48401285030046 0x8426a84ed09c6 0x205c00d812d003a) (w 0x2414000800d0022 0x1f2400c800f102a 0x9aa004c0030f5e 0x3cc09640118932))))) (q (q (q (q (w 0x264000813d001e 0x6640a89050006 0x1e643e582d700f9 0x16ec0bf80cd0662) (w 0x1f2414f80190ad2 0x24142338009001e 0x26cc2194019902a 0x6e233880b1262)) (q (w 0x6c40b801901dd 0x1f240008905102a 0xe440680cc8033 0x4b403e80b905ae) (w 0x25ec3d8829b0f96 0x23fc28884ed0492 0x2400780191366 0x202c0018099027a))) (q (q (w 0x2054000890508ce 0x4400340198f92 0x159421389508037 0xb5c07581210902) (w 0x1f43e382030a5a 0x68403f89ad04d2 0x117400880ef000e 0x3c40a89050f92)) (q (w 0x1f2c00187af0032 0x408140118012 0x24143e480110036 0xda008c019102a) (w 0x11bc23a82fb0e6e 0x22d431482a10066 0xa2c00a819d084e 0x3f409085650ace)))) (q (q (q (w 0x1f1c16b8005020a 0x1fc4d6807d085e 0x1f2428a81690342 0xc3d7800f0946) (w 0x114c00880090f96 0x2054482845d01de 0x205c01e8732800b 0x1f416b8427017a)) (q (w 0x24e409084310062 0x3bc00280070932 0x1f24229846508ba 0x20544828001001a) (w 0x243e58019001e 0x362a186ae800b 0x6e1ab897b102d 0x1f2c0ce829b011e))) (q (q (w 0x4002880b0242 0x159440487c9102a 0x24008800d00a2 0x4600187af001e) (w 0xb5416b89a900f9 0x1f2428484ed0022 0x243e588150002 0x7ec0864011800a)) (q (w 0x1ec409687c70466 0x4644d589ad0a26 0x48400880070342 0x43e480051016) (w 0x1ebc00c800f102a 0x20cc00540058006 0x14c29382d508f6 0x159403e88090916)))))) (q (q (q (w 0xff40068051002a 0x43e4806108ca 0x1ebc0078815120a 0xf9c00487cb0006) (w 0x5403e400b800a 0xff414c800d05f2 0xc3d7800f120a 0x13b41f380090f96)) (q (w 0x2c2778007000a 0x3600c87c9102a 0x109416a801b01ad 0xec018897d044a) (w 0xf9c00487cb0002 0x1428e84ed09aa 0x48400c84ef000e 0x11943e4800b09c6))) (q (q (w 0x1e4828815001a 0xd5c40b801312f5 0x2674077842701ae 0x13b426a800104e2) (w 0x119409085210a3a 0x138c2198905001a 0xb5c40a87c90016 0x1f400a80fd0f8e)) (q (w 0x3c00283e7000e 0x243e580030f5e 0x91002e 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h24 h30 h32 h55 h59 h61 h95 h97 h111 h112 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1093446 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1267,(R Z2376 u112 112),Z3810⟩,⟨Z350,(R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32),Z2753,Z3965⟩,⟨Z638,(R u98 Z1936 98),Z3111,Z4118⟩,⟨Z967,(R u34 Z2131 34),Z3542,Z967⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R Z2459 u16 16),Z3849⟩,⟨(R u65 Z443 65),Z1765,(R Z2805 u114 114),Z3993⟩,⟨Z721,Z1988,Z3222,(R Z4137 u112 112)⟩,⟨Z1037,Z2198,Z3615,Z1037⟩⟩,⟨⟨(R u65 Z225 65),Z1424,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z531,(R u98 Z1827 98),Z2912,Z4038⟩,⟨Z804,Z2031,(R u63 (R u32 Z3273 32) 63),Z804⟩,⟨(R u82 Z1114 82),Z2269,Z3697,(R u82 Z1114 82)⟩⟩,⟨⟨Z310,(R u95 Z1485 95),Z2681,Z3929⟩,⟨Z565,Z1886,Z2991,Z4083⟩,⟨(R u82 Z902 82),Z2093,Z3424,(R u82 Z902 82)⟩,⟨(R Z1178 u119 119),(R (R Z2325 u111 111) u125 125),Z3763,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,(R u63 Z2388 63),Z3828⟩,⟨Z401,(R u34 (R u1 Z1663 1) 34),Z2779,Z3971⟩,⟨Z651,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3575,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1368 95),Z2511,Z3861⟩,⟨(R u65 Z450 65),Z1780,(R (R Z2882 u24 24) u55 55),Z3997⟩,⟨Z735,(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128),Z4157⟩,⟨Z1053,(R (R Z2217 u111 111) u123 123),Z3619,Z1053⟩⟩,⟨⟨(R u65 Z233 65),Z1440,Z2636,Z3886⟩,⟨Z543,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4046⟩,⟨(R (R Z828 u96 96) u112 112),Z2044,Z3319,(R (R Z828 u96 96) u112 112)⟩,⟨Z1126,Z2276,Z3733,Z1126⟩⟩,⟨⟨Z330,Z1545,(R Z2696 u114 114),Z3939⟩,⟨Z612,Z1893,Z2997,Z4104⟩,⟨(R u82 Z910 82),Z2102,Z3464,(R u82 Z910 82)⟩,⟨Z1224,Z2331,Z3784,Z1224⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R u63 Z2396 63),Z3833⟩,⟨Z406,(R u34 (R Z1729 u2 2) 34),Z2787,Z3976⟩,⟨Z659,Z1958,(R (R Z3122 u123 123) u128 128),Z4128⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3589,(R u82 Z1009 82)⟩⟩,⟨⟨Z158,(R Z1391 u123 123),(R (R Z2538 u97 97) u114 114),Z3873⟩,⟨(R Z510 u66 66),Z1791,Z2898,Z4006⟩,⟨(R u95 Z753 95),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u95 Z753 95)⟩,⟨Z1071,Z2223,Z3641,Z1071⟩⟩,⟨⟨Z244,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3907⟩,⟨Z551,(R u98 Z1841 98),(R Z2963 u125 125),Z4055⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2059 u112 112),Z3331,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R Z2300 u61 61),Z3739,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z336,(R u127 (R u95 Z1594 95) 127),(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨Z616,(R Z1900 u97 97),Z3007,Z4109⟩,⟨Z924,(R Z2111 u97 97),Z3491,Z924⟩,⟨(R Z1233 u96 96),Z2345,Z3791,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1328 82),(R u63 Z2402 63),Z3840⟩,⟨(R u1 Z426 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z3980⟩,⟨Z666,(R Z1982 u55 55),(R (R Z3200 u30 30) u61 61),Z4132⟩,⟨Z1023,(R Z2191 u59 59),Z3595,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1401 32),(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z518,(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨(R u95 Z762 95),Z2020,(R u63 Z3269 63),(R u95 Z762 95)⟩,⟨(R u82 Z1103 82),Z2257,Z3683,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R u95 Z1475 95),Z2654,Z3919⟩,⟨Z557,Z1874,Z2968,Z4062⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3339,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1161,Z2311,Z3759,Z1161⟩⟩,⟨⟨Z345,(R u127 (R u95 Z1599 95) 127),(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨Z622,(R u34 Z1906 34),Z3071,Z4113⟩,⟨Z962,Z2117,Z3536,Z962⟩,⟨Z1247,Z2364,Z3805,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1268,(R Z2377 u112 112),Z3813⟩,⟨Z351,(R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32),Z2755,Z3967⟩,⟨Z645,(R u98 Z1937 98),Z3112,Z4119⟩,⟨(R u18 Z986 18),(R u34 Z2134 34),Z3543,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1363 u31 31) u59 59),(R Z2461 u16 16),Z3854⟩,⟨(R u65 Z446 65),Z1777,Z2859,Z3994⟩,⟨Z722,Z1991,Z3223,(R Z4138 u112 112)⟩,⟨Z1038,Z2200,Z3616,Z1038⟩⟩,⟨⟨(R u65 Z227 65),Z1429,(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z534,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z4039⟩,⟨Z808,Z2040,(R u63 (R u32 Z3274 32) 63),Z808⟩,⟨(R u82 Z1115 82),(R Z2270 u112 112),Z3719,(R u82 Z1115 82)⟩⟩,⟨⟨Z320,(R Z1498 u125 125),Z2682,Z3930⟩,⟨Z594,Z1887,Z2992,(R Z4085 u112 112)⟩,⟨(R u82 Z903 82),Z2094,Z3460,(R u82 Z903 82)⟩,⟨Z1212,(R (R Z2326 u111 111) u125 125),Z3764,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,(R u63 Z2390 63),Z3829⟩,⟨Z402,(R u34 (R u1 Z1666 1) 34),Z2781,(R Z3972 u112 112)⟩,⟨Z653,(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),Z4123⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3577,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1370,Z2513,Z3864⟩,⟨(R u65 Z452 65),Z1781,(R (R Z2883 u24 24) u55 55),Z3998⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4161⟩,⟨Z1058,(R (R Z2219 u111 111) u123 123),Z3620,Z1058⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u96 96),(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z545,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z4049⟩,⟨(R (R Z829 u96 96) u112 112),Z2047,Z3325,(R (R Z829 u96 96) u112 112)⟩,⟨Z1129,Z2283,Z3735,Z1129⟩⟩,⟨⟨Z331,Z1546,(R Z2697 u114 114),Z3940⟩,⟨Z613,Z1894,Z2998,(R Z4105 u112 112)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2103,Z3465,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1227,Z2332,Z3786,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R u63 Z2398 63),Z3835⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),Z2788,Z3977⟩,⟨Z660,Z1962,(R Z3123 u128 128),Z4129⟩,⟨(R u82 Z1010 82),(R u98 Z2163 98),Z3591,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1394,(R (R Z2539 u97 97) u114 114),Z3874⟩,⟨Z512,Z1792,Z2901,Z4012⟩,⟨(R u95 Z756 95),Z2017,(R u63 Z3266 63),(R u95 Z756 95)⟩,⟨Z1072,Z2242,Z3665,Z1072⟩⟩,⟨⟨Z275,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2647,Z3908⟩,⟨Z554,Z1850,(R (R Z2964 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3333,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u95 Z1157 95),(R Z2302 u61 61),Z3741,(R u95 Z1157 95)⟩⟩,⟨⟨Z341,(R u127 (R u95 Z1595 95) 127),(R (R Z2724 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨Z617,(R Z1901 u97 97),(R Z3015 u114 114),Z4110⟩,⟨Z934,(R Z2112 u97 97),Z3495,Z934⟩,⟨Z1235,Z2361,Z3792,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1329 82),Z2440,Z3841⟩,⟨(R u65 Z434 65),Z1746,Z2795,Z3982⟩,⟨Z667,(R Z1983 u55 55),(R (R Z3201 u30 30) u61 61),(R Z4133 u112 112)⟩,⟨Z1025,(R Z2193 u59 59),Z3596,Z1025⟩⟩,⟨⟨(R u1 Z206 1),Z1404,Z2594,Z3879⟩,⟨Z519,Z1799,(R (R Z2909 u119 119) u128 128),Z4024⟩,⟨(R u95 Z764 95),Z2021,(R u63 Z3270 63),(R u95 Z764 95)⟩,⟨(R u82 Z1107 82),Z2258,Z3684,(R u82 Z1107 82)⟩⟩,⟨⟨Z306,(R u95 Z1476 95),Z2656,Z3921⟩,⟨Z558,Z1880,Z2969,Z4064⟩,⟨(R u82 (R u65 Z866 65) 82),Z2086,Z3341,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1163 95),Z2320,Z3760,(R u95 Z1163 95)⟩⟩,⟨⟨Z346,(R (R u95 Z1600 95) u96 96),(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨Z628,(R u34 Z1910 34),(R Z3092 u59 59),Z4114⟩,⟨Z964,(R u34 Z2119 34),Z3538,Z964⟩,⟨Z1248,Z2365,Z3806,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1282,(R Z2381 u112 112),Z3816⟩,⟨(R (R Z378 u16 16) u24 24),(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2756,Z3969⟩,⟨Z646,(R u98 Z1942 98),Z3113,Z4120⟩,⟨(R Z995 u24 24),(R u98 Z2145 98),Z3572,(R Z995 u24 24)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1364 u31 31) u59 59),Z2488,Z3858⟩,⟨(R u65 Z447 65),Z1778,(R Z2880 u55 55),Z3995⟩,⟨Z723,Z1997,(R (R Z3224 u125 125) u128 128),(R Z4139 u112 112)⟩,⟨Z1039,Z2205,Z3617,Z1039⟩⟩,⟨⟨(R u65 Z231 65),Z1430,Z2623,Z3884⟩,⟨Z539,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z4040⟩,⟨(R (R Z826 u96 96) u112 112),Z2041,Z3317,(R (R Z826 u96 96) u112 112)⟩,⟨(R u82 Z1120 82),(R Z2271 u112 112),Z3721,(R u82 Z1120 82)⟩⟩,⟨⟨Z322,Z1533,Z2690,(R Z3931 u112 112)⟩,⟨Z597,Z1888,Z2994,Z4097⟩,⟨(R u82 Z906 82),Z2096,Z3462,(R u82 Z906 82)⟩,⟨Z1215,(R (R Z2328 u111 111) u125 125),Z3765,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R u63 Z2392 63),Z3830⟩,⟨Z403,(R u34 (R u1 Z1668 1) 34),Z2782,Z3973⟩,⟨Z654,(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),(R Z4124 u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3578,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1372 95),Z2525,Z3866⟩,⟨Z486,Z1789,(R (R Z2884 u24 24) u55 55),(R Z3999 u112 112)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z2009 u111 111) u119 119),(R Z3229 u128 128),Z4163⟩,⟨Z1065,(R (R Z2221 u111 111) u123 123),Z3632,Z1065⟩⟩,⟨⟨(R u65 Z238 65),Z1447,(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z547,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,Z3327,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2297 u61 61),Z3737,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z333,(R Z1547 u96 96),(R Z2699 u114 114),Z3944⟩,⟨Z614,Z1898,Z3003,Z4106⟩,⟨Z917,Z2106,Z3467,Z917⟩,⟨(R Z1229 u96 96),Z2333,Z3787,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),(R u63 Z2399 63),Z3837⟩,⟨(R u1 Z421 1),(R u98 Z1736 98),Z2789,Z3978⟩,⟨Z663,Z1967,Z3177,Z4130⟩,⟨(R u82 Z1011 82),Z2166,Z3593,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1399 32),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z515,(R Z1794 u97 97),Z2904,Z4014⟩,⟨(R u95 Z758 95),Z2018,(R u63 Z3267 63),(R u95 Z758 95)⟩,⟨Z1074,Z2252,Z3680,Z1074⟩⟩,⟨⟨Z293,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2652,(R Z3909 u112 112)⟩,⟨Z555,Z1852,Z2965,Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,Z3335,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1158,Z2307,Z3756,Z1158⟩⟩,⟨⟨Z342,(R u127 (R u95 Z1597 95) 127),(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨Z618,(R Z1903 u97 97),(R Z3016 u114 114),Z4111⟩,⟨Z935,(R Z2114 u97 97),Z3496,Z935⟩,⟨Z1236,Z2362,Z3801,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1332 82),Z2449,Z3845⟩,⟨(R u65 Z437 65),Z1752,(R Z2802 u114 114),Z3984⟩,⟨Z668,(R Z1984 u55 55),Z3220,(R Z4135 u112 112)⟩,⟨Z1027,(R Z2195 u59 59),Z3613,Z1027⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1413 32),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z520,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨(R u95 Z767 95),Z2027,(R u63 (R u32 Z3271 32) 63),(R u95 Z767 95)⟩,⟨(R u82 Z1109 82),Z2259,Z3686,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,Z1478,Z2678,Z3923⟩,⟨Z559,Z1881,Z2971,Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),Z2088,Z3384,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1166 95),(R (R Z2323 u111 111) u125 125),Z3761,(R u95 Z1166 95)⟩⟩,⟨⟨Z347,(R u32 (R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31) 32),(R Z2751 u125 125),Z3963⟩,⟨Z634,(R u34 Z1922 34),(R Z3094 u59 59),(R Z4115 u112 112)⟩,⟨Z965,(R u34 Z2122 34),Z3539,Z965⟩,⟨Z1254,Z2374,Z3808,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1283,(R u63 Z2385 63),Z3826⟩,⟨Z393,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2757,Z3970⟩,⟨Z648,(R u98 Z1943 98),Z3117,Z4121⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3574,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1366 u31 31) u59 59),Z2499,Z3860⟩,⟨(R u65 Z449 65),Z1779,(R (R Z2881 u24 24) u55 55),Z3996⟩,⟨Z724,(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R Z4140 u112 112)⟩,⟨Z1043,Z2211,Z3618,Z1043⟩⟩,⟨⟨(R u65 Z232 65),Z1436,Z2630,Z3885⟩,⟨Z542,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),(R Z4041 u112 112)⟩,⟨(R (R Z827 u96 96) u112 112),Z2043,Z3318,(R (R Z827 u96 96) u112 112)⟩,⟨(R u82 Z1121 82),(R Z2275 u112 112),Z3724,(R u82 Z1121 82)⟩⟩,⟨⟨Z328,Z1535,Z2691,Z3938⟩,⟨Z599,Z1892,Z2995,Z4103⟩,⟨(R u82 Z907 82),Z2097,Z3463,(R u82 Z907 82)⟩,⟨Z1218,Z2329,Z3774,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1297 18),(R u63 Z2394 63),Z3832⟩,⟨Z405,(R u34 (R u1 Z1669 1) 34),Z2783,Z3975⟩,⟨Z657,Z1955,(R Z3121 u123 123),Z4127⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3579,(R u82 Z1008 82)⟩⟩,⟨⟨Z139,(R u95 Z1373 95),(R (R Z2537 u97 97) u114 114),Z3868⟩,⟨(R Z506 u66 66),Z1790,Z2897,(R Z4000 u112 112)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),Z4164⟩,⟨Z1070,(R (R Z2222 u111 111) u123 123),Z3635,Z1070⟩⟩,⟨⟨(R u65 Z239 65),Z1464,(R (R Z2645 u119 119) u123 123),Z3906⟩,⟨Z548,(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,Z3328,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R Z2299 u61 61),Z3738,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z335,(R u127 (R u95 Z1592 95) 127),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z615,(R Z1899 u97 97),Z3004,Z4108⟩,⟨Z922,Z2109,Z3488,Z922⟩,⟨(R Z1232 u96 96),Z2339,Z3789,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1325 82),(R u63 Z2401 63),Z3839⟩,⟨(R u1 Z423 1),(R u98 Z1739 98),Z2793,Z3979⟩,⟨Z664,(R Z1979 u55 55),(R (R Z3199 u30 30) u61 61),Z4131⟩,⟨(R u82 Z1012 82),Z2170,Z3594,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,(R u32 Z1400 32),(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨Z516,(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),Z4022⟩,⟨Z761,Z2019,(R u63 (R u32 Z3268 32) 63),Z761⟩,⟨Z1076,Z2253,Z3682,Z1076⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1474 95),Z2653,Z3914⟩,⟨Z556,Z1866,Z2966,Z4061⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,Z3337,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 Z1160 95),Z2309,Z3758,(R u95 Z1160 95)⟩⟩,⟨⟨Z344,(R u127 (R u95 Z1598 95) 127),(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨Z621,Z1905,(R Z3017 u114 114),Z4112⟩,⟨Z936,(R Z2115 u97 97),Z3512,Z936⟩,⟨Z1242,Z2363,Z3803,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1334 82),(R Z2458 u16 16),Z3848⟩,⟨(R u65 Z441 65),Z1763,(R Z2804 u114 114),Z3986⟩,⟨Z718,Z1985,Z3221,(R Z4136 u112 112)⟩,⟨Z1032,(R Z2196 u59 59),Z3614,Z1032⟩⟩,⟨⟨(R u65 Z221 65),Z1414,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z522,(R u98 Z1826 98),(R Z2911 u128 128),Z4034⟩,⟨(R Z772 u111 111),Z2030,(R u63 Z3272 63),(R Z772 u111 111)⟩,⟨(R u82 Z1113 82),Z2265,Z3688,(R u82 Z1113 82)⟩⟩,⟨⟨Z309,(R u95 Z1484 95),Z2679,Z3928⟩,⟨Z562,Z1882,Z2972,Z4081⟩,⟨(R u82 Z901 82),Z2091,Z3397,(R u82 Z901 82)⟩,⟨(R u95 Z1172 95),(R Z2324 u111 111),Z3762,(R u95 Z1172 95)⟩⟩,⟨⟨Z349,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨Z637,(R u98 Z1932 98),(R Z3096 u59 59),Z4116⟩,⟨Z966,(R u34 Z2125 34),Z3540,Z966⟩,⟨Z1265,Z2375,Z3809,Z1265⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
