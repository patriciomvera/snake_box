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
private def s1093446 : Store4 := (node (node (node (node (node (lf 90119) (lf 63225878470707) (lf 120960977617098) (lf 3359063)) (node (lf 7600842271574581174406) (lf 1532063) (lf 66528037642281) (lf 102264245534736)) (node (lf 8043618171440365453450) (lf 120410416439435) (lf 1666395090623021106) (lf 16107462768)) (node (lf 8486285992611741450374) (lf 120410953392339) (lf 3482023) (lf 131956025983066))) (node (node (lf 11208351879) (lf 1499191) (lf 16980353237) (lf 3359079)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 1288081172555055118) (lf 15906611405) (lf 68727597867061) (lf 133052584837166)) (node (lf 90067113590792198824411146) (lf 7852433429) (lf 3309861) (lf 136355548954736))) (node (node (lf 10403029131) (lf 66524279136281) (lf 1859683) (lf 3457393)) (node (lf 118209782161559) (lf 127008023060679) (lf 68727060930637) (lf 133051376877596)) (node (lf 352291) (lf 114363102478478) (lf 1693423836756607032) (lf 131953878499386)) (node (lf 15906218155) (lf 1540282755446259734) (lf 3473719) (lf 15906218155))) (node (node (lf 25840603766799) (lf 12685107379) (lf 1612345848116297798) (lf 3219847)) (node (lf 32437539397651) (lf 1712329) (lf 1135039063399170220) (lf 136350046027806)) (node (lf 30239724216359) (lf 16174948557) (lf 1056863) (lf 128656685744206)) (node (lf 11879702671) (lf 2040009) (lf 3547567) (lf 11879702671)))) (node (node (node (lf 1335431) (lf 133603213631667) (lf 120410617757850) (lf 3490135)) (node (lf 97317584773261) (lf 102266796621982) (lf 132506789404841) (lf 126453501706256)) (node (lf 1279072873654468620) (lf 1053955576194228362) (lf 133605898215603) (lf 16912449571)) (node (lf 12416589993) (lf 120410819158163) (lf 3211535) (lf 16643981413))) (node (node (lf 7305658333200028598407) (lf 1396146674501730326) (lf 16980353181) (lf 3506535)) (node (lf 954862087250813074) (lf 14228750536) (lf 129758144512202) (lf 131951596797976)) (node (lf 10805829787) (lf 44535523139655) (lf 136905641320629) (lf 113261912113206)) (node (lf 129205167038635) (lf 14295916693) (lf 3162411) (lf 138555109113976))) (node (node (lf 11476787339) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 118209782210711) (lf 127007486173319) (lf 139104396091627) (lf 10940039198)) (node (lf 1466531) (lf 62127843434569) (lf 16712016057) (lf 13825065027)) (node (lf 12684992653) (lf 118211594469526) (lf 3391803) (lf 12684992653))) (node (node (lf 81605370723237347941498886) (lf 103916399648923) (lf 128108608643271) (lf 3441021)) (node (lf 50031738724379) (lf 15638012041) (lf 1657395039200706640) (lf 12483584058)) (node (lf 56628540203047) (lf 14027399313) (lf 1056893) (lf 138552290541646)) (node (lf 132503030849709) (lf 1117010369560772760) (lf 3342661) (lf 132503030849709)))) (node (node (node (lf 89070240874630) (lf 8929061900174174208146) (lf 68725718491165) (lf 3440987)) (node (lf 1812127763) (lf 2621568) (lf 136905372803241) (lf 138548129792016)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 133605831098546) (lf 11677491246)) (node (lf 15637881001) (lf 133605092909203) (lf 3391773) (lf 133056342933606))) (node (node (lf 92918464454791) (lf 12282388631) (lf 6376054863) (lf 3441003)) (node (lf 30238650343447) (lf 56630687948871) (lf 129207784521898) (lf 86871887822876)) (node (lf 10805829789) (lf 12322848423588720623686) (lf 139104933028053) (lf 131953610063926)) (node (lf 129205167022219) (lf 16443482325) (lf 3408175) (lf 129205167022219))) (node (node (lf 13624500363) (lf 1116994424628740248) (lf 133056612294818) (lf 3342709)) (node (lf 1253401) (lf 1035941177416278150) (lf 139104127639725) (lf 113260301500446)) (node (lf 1384611) (lf 14027448525) (lf 1711438235534524524) (lf 15704342595)) (node (lf 166029410254886) (lf 1761481) (lf 3522875) (lf 166029410254886))) (node (node (lf 113811198713999) (lf 102816351084699) (lf 127558852591782) (lf 3408255)) (node (lf 120407060603027) (lf 99739700883462732043010058) (lf 132506990739632) (lf 14362632278)) (node (lf 127005338443943) (lf 1728595) (lf 3162371) (lf 128657222615126)) (node (lf 132503030800529) (lf 52232909905947) (lf 3342667) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 12148170901) (lf 14832853149) (lf 3514795)) (node (lf 12013723795) (lf 614467) (lf 1925227) (lf 95667712540696)) (node (lf 52228882915351) (lf 15906480331) (lf 66528306159669) (lf 11677769774)) (node (lf 32438613270539) (lf 1089990970819895442) (lf 3473695) (lf 133056611369066))) (node (node (lf 1812062219) (lf 66524279136309) (lf 1810593) (lf 3285391)) (node (lf 30238650327059) (lf 98530627489893313900199942) (lf 62129722712109) (lf 117658213859356)) (node (lf 10805813393) (lf 114912858300615) (lf 1135043461982617780) (lf 113262180548666)) (node (lf 7315234859) (lf 52232641372183) (lf 3522863) (lf 7315234859))) (node (node (lf 918828891648401546) (lf 32439015923739) (lf 958565) (lf 3449251)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 132507057627309) (lf 126454441230366)) (node (lf 1482921) (lf 132505178595529) (lf 139104597410012) (lf 117661569302606)) (node (lf 97318524510375) (lf 14430052505) (lf 3440961) (lf 97318524510375))) (node (node (lf 113811198697607) (lf 139100905906333) (lf 62129454243881) (lf 3539327)) (node (lf 120409073901723) (lf 129207314784459) (lf 64329148424243) (lf 15436374118)) (node (lf 127005338427527) (lf 63227757748243) (lf 3326211) (lf 138552827412566)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3211601) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 133602945179827) (lf 990912328639266970) (lf 3408215)) (node (lf 1187857) (lf 1499311) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 8043618172539877081226) (lf 129206509461643) (lf 134706483716307) (lf 16241680498)) (node (lf 3825541159) (lf 133605092925651) (lf 3514795) (lf 133055537627226))) (node (node (lf 13355835527) (lf 31339772796967) (lf 14832803997) (lf 3408231)) (node (lf 15944596496403) (lf 1679561) (lf 130307900334283) (lf 119856968712216)) (node (lf 1288081172555022350) (lf 15906480269) (lf 112434676557187076642734132) (lf 136351119769646)) (node (lf 90068884478223274941366282) (lf 1745107) (lf 3326245) (lf 138554572243056))) (node (node (lf 11476770955) (lf 3825541145) (lf 63229100089443) (lf 3482023)) (node (lf 118208171532435) (lf 127007083520135) (lf 68727060930605) (lf 136349911810076)) (node (lf 811043) (lf 114363102445710) (lf 1693423836756508728) (lf 133053390143546)) (node (lf 12685025453) (lf 14430134471) (lf 3506487) (lf 12685025453))) (node (node (lf 43432789811215) (lf 12685107371) (lf 1612345848116297766) (lf 3375485)) (node (lf 50029725442067) (lf 15638077641) (lf 1974385) (lf 138549069316126)) (node (lf 56628003282983) (lf 14027432081) (lf 25636634718) (lf 131955220676686)) (node (lf 11745452199) (lf 1646745) (lf 3178821) (lf 11745452199)))) (node (node (node (lf 1204363) (lf 133602945163411) (lf 1810525) (lf 3539287)) (node (lf 7674566190327676371080) (lf 2621496) (lf 136904835915977) (lf 131951059927056)) (node (lf 88521223397517) (lf 1053962173263995018) (lf 134156727894226) (lf 16912769148)) (node (lf 11879653513) (lf 133604958691475) (lf 3457297) (lf 16912449637))) (node (node (lf 13745036271623) (lf 1396146124410372118) (lf 6376087639) (lf 3342697)) (node (lf 1237015) (lf 1630279) (lf 129758144512170) (lf 133051108442136)) (node (lf 10805829775) (lf 52232104534087) (lf 139104664576213) (lf 117659958689846)) (node (lf 129204227498123) (lf 1810645) (lf 3309867) (lf 129204227498123))) (node (node (lf 13624270987) (lf 136901614297257) (lf 133606435250403) (lf 3424627)) (node (lf 118209782145159) (lf 127008023044231) (lf 132507057873101) (lf 95668115193886)) (node (lf 1859747) (lf 62127843434513) (lf 136905574121656) (lf 14362001475)) (node (lf 15906349229) (lf 1761493) (lf 3440955) (lf 15906349229))) (node (node (lf 113809185431691) (lf 12550824107) (lf 127558852821190) (lf 3539325)) (node (lf 50031738740763) (lf 1663051) (lf 1657395039200673872) (lf 13825064995)) (node (lf 56628540137479) (lf 132505178546321) (lf 8658034801) (lf 119861129461846)) (node (lf 132503030849705) (lf 1794139) (lf 3211591) (lf 132503030849705)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 14832853205) (lf 3473755)) (node (lf 3422773267) (lf 21475885112) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 2007157) (lf 113261375242286)) (node (lf 1400875) (lf 133605361344659) (lf 3359007) (lf 136354877866086))) (node (node (lf 900812294652502150) (lf 828762948696850582) (lf 6376054815) (lf 3457387)) (node (lf 47830836387863) (lf 47834057990151) (lf 1941613) (lf 95667980976156)) (node (lf 10805829785) (lf 12322848423588720623630) (lf 139104664330421) (lf 133053121708086)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3440943) (lf 6862972516324592599178))) (node (node (lf 15944059559947) (lf 1116994424628641944) (lf 827491) (lf 3375481)) (node (lf 1261038683667218452) (lf 1035945575462789254) (lf 130307900154029) (lf 117658348077086)) (node (lf 1417379) (lf 132505178595533) (lf 1711438235534524508) (lf 16107044931)) (node (lf 166029410254862) (lf 2040023) (lf 3350935) (lf 166029410254862))) (node (node (lf 113810124955787) (lf 139100906021045) (lf 127008761233574) (lf 3441023)) (node (lf 120409073885339) (lf 120410416455883) (lf 132506990543024) (lf 14630469667)) (node (lf 127005875314855) (lf 50033618231379) (lf 3187075) (lf 131955757547606)) (node (lf 797232803100295312) (lf 52232909840411) (lf 3440975) (lf 797232803100295312)))) (node (node (node (lf 4765048839) (lf 16443154611) (lf 139103053766869) (lf 3162467)) (node (lf 14161207443) (lf 680003) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 52228882915343) (lf 13758980237) (lf 68727329415221) (lf 126455514972206)) (node (lf 32438747488267) (lf 6241820755) (lf 3490079) (lf 136355146301546))) (node (node (lf 2885804043) (lf 3825655833) (lf 14832771233) (lf 3375473)) (node (lf 47832447049751) (lf 118211393167559) (lf 68726792478797) (lf 119857237147676)) (node (lf 10805780625) (lf 113813078204559) (lf 2039929) (lf 117660227125306)) (node (lf 1351139264859291660) (lf 1540282755446358086) (lf 3359031) (lf 1351139264859291660))) (node (node (lf 918828892453707914) (lf 172627285393450) (lf 1892455) (lf 3473785)) (node (lf 1269787) (lf 1646791) (lf 139104127393965) (lf 128653464518686)) (node (lf 1482925) (lf 16174948559) (lf 139104597409980) (lf 119860592590926)) (node (lf 11879702699) (lf 2040021) (lf 3473729) (lf 11879702699))) (node (node (lf 113811198828687) (lf 851282596235411612) (lf 66527500754985) (lf 86871082516496)) (node (lf 120409073868947) (lf 120410282221707) (lf 1666395641519816786) (lf 15704342563)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3350935) (lf 14630559834)) (node (lf 32439284441139) (lf 12765570287405265141786) (lf 3162451) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 133603213615283) (lf 120960977617050) (lf 3424599)) (node (lf 1225023080250851340) (lf 1499295) (lf 136905372803303) (lf 117657408552976)) (node (lf 51129237020685) (lf 129207314768011) (lf 134706483716275) (lf 16643981347)) (node (lf 11879653543) (lf 118211795902611) (lf 3547567) (lf 136354072559706))) (node (node (lf 13355901063) (lf 1396146674501828646) (lf 16980353229) (lf 3424615)) (node (lf 29139004497941) (lf 1745097) (lf 130307900137643) (lf 126454038577176)) (node (lf 88521357615255) (lf 8707854109071898132620) (lf 139104933028083) (lf 138550143057966)) (node (lf 90068884532266470469812234) (lf 14832804051) (lf 3309863) (lf 136355683172466))) (node (node (lf 13624254603) (lf 8120639513) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 118209782145171) (lf 127008023109831) (lf 62129722466349) (lf 138548935098396)) (node (lf 1368227) (lf 113813011087502) (lf 16712114409) (lf 136351925076026)) (node (lf 11879686285) (lf 14430134423) (lf 3522871) (lf 11879686285))) (node (node (lf 43433863553039) (lf 12685107355) (lf 1612345848116068390) (lf 3391869)) (node (lf 32437539397643) (lf 1908937) (lf 13577380161132188991568) (lf 11677319203)) (node (lf 56628540153895) (lf 132505178579089) (lf 8658067577) (lf 133054732320846)) (node (lf 11745452175) (lf 2039961) (lf 3195205) (lf 11745452175)))) (node (node (node (lf 1335435) (lf 133603213598867) (lf 68725718605853) (lf 3359067)) (node (lf 7674638247921714299016) (lf 21475885112) (lf 136904835915945) (lf 133050571571216)) (node (lf 103914654638235) (lf 1679437) (lf 134156727894194) (lf 100067235512366)) (node (lf 15637815465) (lf 133605361377491) (lf 3424537) (lf 128658296356966))) (node (node (lf 22541666230281) (lf 12416639155) (lf 6376087631) (lf 3359083)) (node (lf 30238247673875) (lf 56630151028807) (lf 129758144315562) (lf 136349643374616)) (node (lf 87421577519247) (lf 52232104534031) (lf 139104664576181) (lf 119858981978166)) (node (lf 129205167055019) (lf 2007253) (lf 3391789) (lf 129205167055019))) (node (node (lf 11476885643) (lf 833265998702641304) (lf 128658297348258) (lf 3473779)) (node (lf 7895918115861830975622) (lf 1035945575865450695) (lf 132507057873069) (lf 100066161770526)) (node (lf 368681) (lf 62127843418129) (lf 2072701) (lf 14630469699)) (node (lf 15906218125) (lf 16711868629) (lf 3473723) (lf 15906218125))) (node (node (lf 113809185431687) (lf 12550824091) (lf 127558852821158) (lf 3359103)) (node (lf 87421711769739) (lf 58829979639883) (lf 132507057856721) (lf 13825761358)) (node (lf 88858040197222780681601030) (lf 16174948497) (lf 1056889) (lf 14362124374)) (node (lf 132503030849681) (lf 52233044189259) (lf 3342663) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 12416622771) (lf 14832853197) (lf 3490139)) (node (lf 14161191059) (lf 21475885112) (lf 1117020816129196200) (lf 86871619387416)) (node (lf 8117414157133615890572) (lf 14027432139) (lf 68727597867123) (lf 117659421818926)) (node (lf 32438747504683) (lf 981902380739747986) (lf 3408159) (lf 138553901154406))) (node (node (lf 900812294652559497) (lf 1515577) (lf 6375989279) (lf 3539307)) (node (lf 30238247673863) (lf 56630151012359) (lf 68727060930667) (lf 102265050841116)) (node (lf 10805829777) (lf 12322848423588720590862) (lf 1117027414004367540) (lf 136351656640566)) (node (lf 8633913990596238000266) (lf 52232641470535) (lf 3457327) (lf 8633913990596238000266))) (node (node (lf 24740957921293) (lf 1116994424494424216) (lf 860261) (lf 3408249)) (node (lf 1261038683667218440) (lf 1646665) (lf 139104396091597) (lf 119857371365406)) (node (lf 1482915) (lf 114912858316945) (lf 1711438235534458972) (lf 16643981379)) (node (lf 166029410222094) (lf 1761433) (lf 3375425) (lf 166029410222094))) (node (node (lf 113811198697611) (lf 139100906021021) (lf 1908841) (lf 3473791)) (node (lf 120407194820755) (lf 129206509478091) (lf 132506722107568) (lf 14631067738)) (node (lf 127004935774343) (lf 63228026216531) (lf 3195139) (lf 133055269191766)) (node (lf 1080961229026328720) (lf 12765570287955625001034) (lf 3457359) (lf 1080961229026328720)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 121510733455517) (lf 3309923)) (node (lf 12013756563) (lf 811075) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 14832771277) (lf 64329148440629) (lf 128654538260526)) (node (lf 58827831894059) (lf 7852433491) (lf 3522847) (lf 138554169589866))) (node (node (lf 2885902347) (lf 8120639543) (lf 1712289) (lf 3408241)) (node (lf 87421443301523) (lf 127007486189767) (lf 68726792478765) (lf 126454307012636)) (node (lf 725166411895472272) (lf 114363102478534) (lf 1693423836756607080) (lf 119859250413626)) (node (lf 11879686315) (lf 1540282755446358038) (lf 3408183) (lf 11879686315))) (node (node (lf 1171471) (lf 172627285393434) (lf 57731273482279) (lf 3539321)) (node (lf 32437673631771) (lf 15638012103) (lf 1080994218401956012) (lf 131951999451166)) (node (lf 98967590600866) (lf 14027448465) (lf 139104597278908) (lf 13825253454)) (node (lf 11879702695) (lf 1745049) (lf 3506497) (lf 11879702695))) (node (node (lf 6420178585566483398790) (lf 1532087) (lf 57731273269289) (lf 95667175669776)) (node (lf 120409073868939) (lf 129206375243915) (lf 1666395641519816754) (lf 15704809578)) (node (lf 6715398561535624495238) (lf 102158438002440724053245970) (lf 3416479) (lf 126458467762266)) (node (lf 63225610018867) (lf 121510733439179) (lf 3277139) (lf 63225610018867))))) (node (node (node (node (lf 1204359) (lf 133602810945683) (lf 120960977551514) (lf 3473751)) (node (lf 97317584773263) (lf 1433759) (lf 132506789404873) (lf 119856431841296)) (node (lf 1279072873654468628) (lf 981897982156300426) (lf 134706483585203) (lf 16644333688)) (node (lf 15637749927) (lf 133605361361107) (lf 3383707) (lf 138553095848026))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 14832738461) (lf 3457383)) (node (lf 46731190542357) (lf 1745101) (lf 129207851638955) (lf 128653061865496)) (node (lf 88521357615247) (lf 1695823) (lf 136905641320661) (lf 102266795671606)) (node (lf 129204361732267) (lf 16443416787) (lf 3326247) (lf 138554706460786))) (node (node (lf 10403045515) (lf 66524279021593) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 118208171532423) (lf 118211393151111) (lf 110016824881924623227781164) (lf 10603487262)) (node (lf 1400995) (lf 1712209) (lf 16712114361) (lf 138550948364346)) (node (lf 15906250925) (lf 14430036119) (lf 3359035) (lf 15906250925))) (node (node (lf 43433863667727) (lf 103916399648939) (lf 1612345298024710182) (lf 3416479)) (node (lf 50029725442059) (lf 1646729) (lf 1657395039200706664) (lf 11678277678)) (node (lf 30239724199943) (lf 16174948553) (lf 8658067569) (lf 136353267253326)) (node (lf 11745419407) (lf 16711753881) (lf 3293509) (lf 11745419407)))) (node (node (node (lf 1335443) (lf 6863008549520194945170) (lf 68725718556701) (lf 3391835)) (node (lf 7674638256168252850316) (lf 21475885112) (lf 136905372803273) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 5167996941) (lf 134156727763122) (lf 102266258800686)) (node (lf 12416524425) (lf 120410953375891) (lf 3490073) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 12282388647) (lf 6376087583) (lf 3391851)) (node (lf 47830433718291) (lf 56630687899719) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 720663361889681550) (lf 52232104501263) (lf 134706483601589) (lf 128655075131446)) (node (lf 129204361715851) (lf 1745045) (lf 3359023) (lf 129204361715851))) (node (node (lf 13624369291) (lf 1116994424628740264) (lf 133056343859362) (lf 3506547)) (node (lf 7896026202252887867526) (lf 963883583378350214) (lf 139104127639757) (lf 102265185058846)) (node (lf 10773348927599370633250) (lf 12396716465226540220488) (lf 14020102025498824900700) (lf 15435874371)) (node (lf 1433647) (lf 14430150809) (lf 3506491) (lf 1433647))) (node (node (lf 113810124972175) (lf 12550758555) (lf 1044962122311188646) (lf 3383707)) (node (lf 120407194837147) (lf 58829979607051) (lf 132506990739664) (lf 14362001443)) (node (lf 88859811084653856798556166) (lf 8855378520966094717072) (lf 1056881) (lf 126458199326806)) (node (lf 132503030833297) (lf 51133398278171) (lf 3260747) (lf 132503030833297)))) (node (node (node (lf 2617434119) (lf 12685058227) (lf 16980353243) (lf 3318163)) (node (lf 10403111059) (lf 581699) (lf 1117024664621220008) (lf 10939990040)) (node (lf 1302559) (lf 14832738507) (lf 66528306159701) (lf 119858445107246)) (node (lf 58827026571307) (lf 1089988771796639890) (lf 3440927) (lf 131957099724906))) (node (node (lf 1138699) (lf 31339772813337) (lf 1810641) (lf 3178861)) (node (lf 47832447000599) (lf 56630687883271) (lf 62129722712141) (lf 113260167282716)) (node (lf 10805813401) (lf 12322848423038629232654) (lf 1135041812513849524) (lf 138550679928886)) (node (lf 1417261) (lf 52232641470487) (lf 3506479) (lf 1417261))) (node (node (lf 774704907479523466) (lf 1531963) (lf 893029) (lf 3424633)) (node (lf 12416393353) (lf 5436416071) (lf 139104396091565) (lf 10604027934)) (node (lf 1417385) (lf 14027448521) (lf 139104664527069) (lf 16912449603)) (node (lf 1360112928808026126) (lf 16711868617) (lf 3408193) (lf 1360112928808026126))) (node (node (lf 113810124955783) (lf 139100905971869) (lf 66528037642343) (lf 3506559)) (node (lf 120407194820747) (lf 113813212455051) (lf 1990771) (lf 15435874339)) (node (lf 127005875364007) (lf 50033618214931) (lf 3293443) (lf 136353804124246)) (node (lf 1080961229026295952) (lf 12765570287955625000986) (lf 3490127) (lf 1080961229026295952)))) (node (node (node (lf 10134610055) (lf 16443154581) (lf 139103053766861) (lf 3342691)) (node (lf 14161240211) (lf 630857) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 1288081172555055126) (lf 15906513101) (lf 68727597867093) (lf 131953073193006)) (node (lf 58827026554891) (lf 7852499029) (lf 3178789) (lf 133057014022256))) (node (node (lf 9597722763) (lf 66524279136297) (lf 14765654176) (lf 3441009)) (node (lf 87421443301511) (lf 113812943986823) (lf 59930564993069) (lf 131951865233436)) (node (lf 319523) (lf 936862535504150670) (lf 13872528070710125199416) (lf 128655343566906)) (node (lf 12684992683) (lf 1540278906820018198) (lf 3424567) (lf 12684992683))) (node (node (lf 25839664226315) (lf 172627285327898) (lf 56631493189671) (lf 3187075)) (node (lf 50029859676187) (lf 13490512009) (lf 1135037413930401964) (lf 133051511095326)) (node (lf 1368103) (lf 132505178595473) (lf 139104060407996) (lf 126457662455886)) (node (lf 97318524477583) (lf 16711852185) (lf 3522881) (lf 97318524477583))) (node (node (lf 7600842271574581174410) (lf 1532079) (lf 66528037642313) (lf 100065222246416)) (node (lf 6862900449933387776138) (lf 129207314800843) (lf 1666395641519685682) (lf 16107044899)) (node (lf 8486322024707362447522) (lf 102158438020455122562727954) (lf 3449251) (lf 128657491050586)) (node (lf 32439284424723) (lf 120410684874907) (lf 3342675) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd023d5c2e10551 0x18823d6c34505b2 0x19bc2c947af8cde 0x1ec632c85b28b27) (w 0x47a3d9c66f0ba9 0xd541a047b581d6 0x1ede2c285de86ab 0x17643dcc6590cad)) (q (w 0x1ef6149853f0f77 0x196431f47bf847a 0x112c23547c18cae 0xf661ec82a88f87) (w 0x14f23e2c66f0b5d 0x19dc2b147c788ee 0x161c33685628f93 0x194a3e6c6530f97))) (q (q (w 0x19bc33647cf8cde 0x1f4e3d786528fa3 0x1f5623b87c708c2 0x15023ebc66f0b8d) (w 0x1eec14947d98f9a 0x189a3eec5410fb7 0x1f4432947df8b02 0x1f863e687c68fa3)) (q (w 0xa4c3d9c7b30b5d 0x1f3e3e785ba8fc7 0x19c42be85c904b5 0xbfc20047e58ac6) (w 0x1fa60c384968fcf 0xd0c3f5c3150f55 0x1fbe337863a8fdb 0x16723f8c2f70551)))) (q (q (q (w 0x1fd609087f38b0a 0x161c3fbc5d50521 0x1fee2b1866d0ff3 0x1fda3fec16903a1) (w 0x20060e987ff8f8a 0x742401c7c50c75 0x6b436748058fc6 0x3ac09048078d96)) (q (w 0x1fb63f683449013 0x1b3c405c19d03a5 0x834008480d8d96 0x8f4112420d8292) (w 0x20463f78620901f 0x204e2a187c109cd 0x159425a881588ee 0xb441a982a8902f))) (q (q (w 0x1754147481985b2 0x83a40ec5871037 0x7042ad481f842a 0x1f5c2ea4821837e) (w 0x2096147825b1047 0xa2a413c4c909dd 0x1faa414c5870baa 0x101c202843f0746)) (q (w 0x20b62b082909057 0x198a417c6f10021 0x16bc0ea48318b0e 0x20ce2eb82908b5f) (w 0x17d241ac6650afa 0x161c2d748378c86 0x20e614885af8baa 0x17da41dc5690dc5))))) (q (q (q (q (w 0x20f62db85f78c32 0x20fe33286670bad 0x1832420c42b0da9 0x199c2e4460d8cde) (w 0x42422c5951087 0x183433146f58dea 0x1e1c21587788c1b 0x21263858010908f)) (q (w 0x17a2374c6e90021 0x168c15085e98af6 0x21361ab82a89097 0x2132427c2c50679) (w 0x19cc2b1484d882a 0x10fa2bfc57f10a3 0xf74154842506a2 0x1084154485387c6))) (q (q (w 0xbcc2034855884a 0xf6242cc41f10af 0x10c43b543cf879e 0x16042da43d9885a) (w 0x216e3e286628b6b 0x1de242ec3510551 0x1d6242fc6e30866 0x1b4a430c6d10866)) (q (w 0x218643084350862 0x218e395842b0e59 0x1754432c66f0b75 0x972434c22910cf) (w 0x160c2e1486b83f2 0x10fc3f584008b87 0x1964302486d882e 0xf04437c5970c0b)))) (q (q (q (w 0x21ce337860090e3 0x161432248758ca6 0x17522efc5df09d6 0x16142dc48778f96) (w 0x182c43cc1d50b73 0x21f630285f290f7 0x21fe395823d0eed 0x199220fc41f0551)) (q (w 0x160c2cd48818cce 0x161c2e3825c8b07 0x171e148859b8baa 0xa82378c6f102b9) (w 0x1c2c0ae48838bc6 0x53c2bd85a28e17 0x168e18084068af7 0x1fe61e087f90c01))) (q (q (w 0x143214ac8690529 0x112c25548698a4a 0x221e07a8010910b 0x180c444c6670c1d) (w 0x22362b686e09117 0x223e3ca84850f45 0x1802448c56d0eed 0xd6c3d148299052)) (q (w 0x20dc2cc48938ed2 0x12143b74335866a 0x1f7c30348958ee6 0x1ec63d885be912f) (w 0x1c5244cc22903aa 0x1f244dc6cb0866 0x22761a1833d0096 0x10fc19e83170551)))))) (q (q (q (q (q (w 0x22864388122913f 0x227a451c6cb0e2a 0x19642f948a586a2 0x1c4c21a86ca8be7) (w 0x210642086d2914f 0x2104219842f0ed5 0x22a618084009083 0x22ae370842f0f09)) (q (w 0x1d9a456c47708c9 0x1dda457c6e1086a 0x42458c6e10866 0x1bb400848b38dce) (w 0x1b7c22186da8ddb 0x206640c84f4916b 0x60245bc4d909dd 0x186433b4181828a))) (q (q (w 0xb8417284f49173 0x22f62c086409177 0x22fe02784ad08a1 0x23060df81cb0959) (w 0x194c461c66f0c59 0x231e1648342918b 0x942464c19d04bd 0xa4a128c25302b2)) (q (w 0x16be2b082538b5e 0x200c27348cb82d2 0x192e32c864a9007 0x1fbc31648cd8b96) (w 0x1584146462d89ce 0x233e33786468fdf 0x56c12748d18baa 0x6240f9424f82ae)))) (q (q (q (w 0x235641f828e91a7 0x230c33148d78aa6 0x199c2de48d98936 0x20c432348db8c92) (w 0x237644086549063 0x89246fc59b051d 0x8040ce81d70f62 0x1ec632f857083af)) (q (w 0x23860a780030b3e 0x14fa471c197033e 0x145c2a048e588ea 0x23a628a86e091cf) (w 0x194a324c6670c91 0x236c11348eb919e 0x194c2a048db89fa 0x191e2b086470b0e))) (q (q (w 0xedc11387cf0a81 0xede2b0864709fe 0x20e2323c5611035 0x23a437147cf82d2) (w 0x23b62b0880091d3 0x15c400148ef833a 0xb6416945718ae6 0x23c628985508ae7)) (q (w 0x191a479c51509fd 0x191e11485bb0b0e 0x15cc1a048f58476 0x20742dd4573868a) (w 0x23de33385b08b77 0x1ab22ddc5bb044d 0x97a47cc23b047a 0x158414788239046))))) (q (q (q (q (w 0x5fe0a2817e91f7 0x23f63a2819d0e45 0x236a47fc23d0e19 0x102c2a948db8402) (w 0x240e1ac82a89203 0x15422c2c5850ba1 0x52c22749058966 0x241e3eb8662889f)) (q (w 0x12c22e0c5810b81 0xd12484c04d009e 0x12c258490b85fe 0x14541db490d8092) (w 0x8f4149490f8402 0x244e23b85429223 0x176a48ac4c90955 0x144c2ac45818b02))) (q (q (w 0x24662b088de922f 0x9722c0c5810c81 0x246248dc57d0b92 0x247e39c891d8402) (w 0x1e12490c4c90ab1 0x1f8c0e94923847a 0x107e20d841e8fc7 0xeb429a49258802)) (q (w 0x219e4338226924f 0x24a627d84b3122d 0x18ca07dc0fb0809 0x24ae2e686338c86) (w 0x24b62af821d0ab1 0x9722e0c5c10c4d 0x24ac12f492f8402 0x24ce0ce849f1263)))) (q (q (q (w 0xe5a49ac6670c5d 0xd641a14937874e 0x24ee22184a09273 0x15f62be85c904bd) (w 0x18ba49ec48709dd 0x12cc277462f91ee 0x178c32f85fa91ef 0x24fe28985408bf7)) (q (w 0x21224a0c5150ed1 0x1e124a1c84701ea 0x104c4264887910e 0x1dc03d88b2909b) (w 0x251e17f8408928b 0x1552489c5611225 0xf2c1544949896a 0x10224a5c3c90576))) (q (q (w 0x12d4274494d871a 0x254632c8624929f 0xaa2401c80303a9 0x104c2004953882a) (w 0x255e1d582a892ab 0x12524acc07b0681 0x256e27784f3031a 0xaa24aec3ad0551)) (q (w 0xf224afc3cb07a2 0x4c421f4961858e 0x25961f082a892c7 0x13fa4b3c15704a9) (w 0x13fe28a854111d6 0x9ea4b4c3a50551 0x104c4a9496b842e 0x21e643c865c92a7))))))) (q (q (q (q (q (q (w 0x7d24b6c12b0681 0x126a0fac1f702ae 0x170411441f79252 0x85412645c188ca) (w 0x158446c8554842b 0x24a61ab885c91b3 0x12d40e9885b0aa9 0x74a42dc561033a)) (q (w 0x1bc19f45b58b6a 0xd6c19e496f86ba 0x5a443c891292e3 0x1bd4215882e90f3) (w 0x1a5e34b801092e7 0x25d62c386630aa9 0x161e2c3863b09d1 0xa8400187b10bc5))) (q (q (w 0x28c017802b0f63 0x25de06980d5014e 0x25e60fd81ff11c1 0x25ee3b3842d0f09) (w 0xaa20a8c1510021 0x10b4394497d86ce 0x10b4351497f8e5a 0xa9c1f449818d3e)) (q (w 0x10ac3ac49838546 0x53a4c2c3d90eb6 0xb8421f484b9096 0x15624c4c417130f) (w 0x10c43b8498b875a 0x10c4341498d8ec2 0x10c438a498f8d0a 0x10c43b149918e26)))) (q (q (q (w 0x161412e49938ee6 0x1cec215873c932b 0x1dbc215877c932f 0x1c5421587169333) (w 0x1a8421586a29337 0x12d42068554933b 0x10ac3c0499f8ac2 0xb6c16749a18ee6)) (q (w 0x4bc02783449347 0xec428549a580e6 0x26a61c38405134f 0x15724d5c2ff0679) (w 0x128c26e49ad882e 0x156428583190396 0xc5c20249af8aba 0x2cc08f49b18812))) (q (q (w 0x82428849b38866 0x26de3338594936b 0x211612e88450241 0x158c1fa88890ce1) (w 0xb412380d49373 0xb8c16c84709377 0x10040278308937b 0x15a414749bf880a)) (q (w 0x1f762b687dc9383 0x158a4e1c32109bd 0x96428049c58ade 0x12d424d42598942) (w 0x7416f8032938f 0x272e24284f49393 0xfe43da89b70c1d 0xdcc3d8460f81d6))))) (q (q (q (q (w 0x19d42b1437786ee 0x189c4dbc6430f63 0xf8c1ee82a8939b 0x27461228292939f) (w 0x25f24b2c3db12c9 0x71c4e1497d86c2 0x47a4e1c4f509de 0xb141e449d381ba)) (q (w 0xd0c010889c93ab 0x13c023834093af 0x19c6338856293b3 0x20762b1881d0cd9) (w 0x143a4edc4cf0951 0x15fc2df49dd83f2 0x170c304457f844e 0x132439245bf844e))) (q (q (w 0x170e2b585650e3e 0x277e1de886f0245 0x11b2438c871023d 0x198c2a849e18912) (w 0x158c336866f13c7 0x158c45c860893cb 0x279e33386709173 0x2ec3fc49e98cca)) (q (w 0x13840ba89e08ff3 0x9c236417582ba 0x27364e6846093c3 0x150a4f5c71f08ee) (w 0x1c7c23b84610fa6 0x20fc2aa49ed8e36 0x27ae4f5871a907f 0x19024f7c2a712bd)))) (q (q (q (w 0x1c7c23b84e5136e 0xd1c1ed872312e2 0x27bc4cd82d3067a 0x19b2320c71b0966) (w 0x18222c3c5630b0e 0x25d433649b78c32 0x6c410649758ac6 0xfbc4ca86788363)) (q (w 0xeec387856312ea 0x186439286090502 0x23fc4f687c90992 0x11040fc87f90d96) (w 0x1c341d6850b0a1e 0x1c4c158842d0966 0x279439243ef8e36 0x10b425985130a56))) (q (q (w 0x139a3fcc7170e26 0x18844bac66f0c76 0x2652310c47708c2 0x158c365867901d6) (w 0x27c63878995850a 0x143c0fc89f38412 0x10b41f787f913eb 0x27bc38a83db0e46)) (q (w 0x190638b86410e26 0x1fe6107800b0365 0x1c3c12e89070aa9 0x7e404e801101fa) (w 0x1c9428786e701b6 0x1004205841b0762 0x106e25986410812 0x142a320c7e10e3d)))))) (q (q (q (q (q (w 0x27e625189f7875a 0x1edc4e0441b8836 0x17162f085c493f7 0x27f605b82410afd) (w 0x27bc4cd83ad13e9 0x8c19e49f58e2e 0x161c38f49ff8682 0x12cc4ff834706b6)) (q (w 0x28061ed87228b0f 0x266c4fa858707de 0x106c38b89ef0e2a 0x158c4ba866c87df) (w 0x1c3c4ca820e8837 0x21542ae8261042e 0xfba2c3c1f90dce 0xfbe4fc895513f2))) (q (q (w 0x150a4aac35b13fd 0x9c40d949758fb6 0xfbc22589f6932b 0xfbc2e18a0087df) (w 0xcf44ff82d287df 0x186433b89c493df 0x1240d881b28cef 0xf4c310872293eb)) (q (w 0x1b9c4fa84b10882 0x1c8a310c71b0e3e 0x144c22083d30faa 0xaac310850f0a22) (w 0xcf41a089ff13de 0x1c9438d871f0ace 0xf0433b86088c43 0x27cc33bc70d016e)))) (q (q (q (w 0xf9438a86990562 0x1c6c38f856707a6 0x106a4fcc1f9085a 0x159c4fc872308ee) (w 0x10b4392871b0e3e 0xc7c26986210e26 0xaa418c84cf0996 0x1ed220dc4b307de)) (q (w 0x1c3c365859d0166 0x19e413e82850bc2 0xac434c85630cee 0x10b41e9871507ca) (w 0x16743f087228b3b 0x10b420d850f0a26 0xc6425986210e26 0x1c7c2b384d3063e))) (q (q (w 0x133c39284cb0e36 0x265220dc3ef0552 0x100438b4621809a 0xaa419083190836) (w 0x6c43fc441b87de 0x11ac236802702e6 0x86c0ae8539091a 0x112c28585110962)) (q (w 0xc6426784d30836 0xfbe37383ef0552 0xeea20dc8f10a19 0x1f8615886779172) (w 0x159c4f787131322 0xc64267831f0e4a 0x1c541b8871f12ca 0x1fe638d83ef07a6))))) (q (q (q (q (w 0x1fe44cac4cb12c9 0x196433989c48ff3 0x1c3412085430cae 0x1a6412288128caf) (w 0x1c6c38f847707aa 0x186c32f85e2938b 0xd2428f84490542 0x18a427287c708c2)) (q (w 0x19bc30c863b0ca6 0x11dc1dd86010c12 0x27bc38989910562 0xc7c39289c50e2a) (w 0x1c441868319099e 0x126427b87190dca 0x170c1f783710966 0x1c6c3fc87230e3e))) (q (q (w 0x178e1d182a88693 0x178a1a4c3ef0692 0xfbc1a486018996 0x182623b84608693) (w 0x14a415484d302b9 0x6cc25847f9874e 0xe5418c84d30016 0x5cc23649c58552)) (q (w 0x80c28649f9891a 0x133c2f14a018a52 0x12c431084069407 0xaa418c832109a6) (w 0x228a310c44b070e 0xaac1a080bb00ba 0x11ac38682cf0d96 0xc6418f80070502)))) (q (q (q (w 0xe544e2848d13f2 0x1b9c1d387f90552 0x10ac1f583490896 0x1fe61f783d30e2a) (w 0x284451c3a30729 0x112c1f587f90a1a 0x1fe61f783d30692 0x101c026826f0365)) (q (w 0xc6419084d30962 0x1fe438b83870552 0xd2422583ef0dce 0x4418182ce8ff3) (w 0x12c4235846d004e 0x27160ab81c1092e 0x28162368027059d 0x1fa42394a0788d6))) (q (q (w 0x106c39247e988d6 0xaa41ca84cf0142 0xd2422583ef0966 0x3ac12f441b87d6) (w 0x97c4f385c89413 0x279e1e183ee8b93 0x199433386030775 0xfbc1b8841b0ccb)) (q (w 0xfac4cd87150556 0xd2422587e913ce 0x161c270441b8ff2 0xe2c1d389c50a1a) (w 0xfbc373841b054e 0x1fa44f383eb1336 0x106e3fc83490896 0x564008849713c1)))))))) (q (q (q (q (q (q (q (w 0x12c42038539009a 0xc6426783210a1a 0xe1c1c982a90c42 0x1fe43f4841b0e2e) (w 0xd2422583ef0dce 0x1c7a1a4c3ef0c02 0x280c3928567132a 0xfbc1a485c30e46)) (q (w 0xfbe29285588693 0x106e2b3872510aa 0x24a42c3c2f513dd 0x167438d45c38552) (w 0x1c4c1a4871f0836 0x10022cec3d30b86 0x1c5c300c2f9082a 0x1676154859d0c43))) (q (q (w 0x1a622f3c5e70541 0x15ac1ea89ed048a 0x10bc2b147f98e3e 0x110415587f8932b) (w 0xbd41a884a9067a 0x26543e885428ff3 0x86c29c47d18482 0x27b24e2c50b0a22)) (q (w 0x1c7c391856b048a 0x27862a689c50882 0x5b415085e90b4d 0x150c231851f048e) (w 0x196432986250f8e 0x265433686730cde 0x1b9438886cb0fa2 0x1c8c23b856b0e32)))) (q (q (q (w 0x5b62a689c50882 0xf240b680c90cad 0x278415582ad056a 0x1c8c23b856b085a) (w 0x1a64310871b0e3e 0xd243fc871307aa 0x167439182a9061a 0x1c4c15889cc8193)) (q (w 0x11dc2b5842b0b86 0x110438d871f0e46 0x1c542ce854d138a 0x32615486210192) (w 0xd04131803f0365 0xd4425688c1064a 0x1f3429e403f85ea 0x144c01f8713085a))) (q (q (w 0x1b9c42a85590abe 0x11dc2b582a90692 0x1c6c38f859d0e46 0x249201fc0c90e4a) (w 0xfc38b416d85f2 0xaa4064872502da 0x27d4294850e807f 0x13cc24881bd02ba)) (q (w 0x12b41a089ff09de 0x6ca064c2f506a6 0x12ac13582fd037a 0x158a0b6c5110952) (w 0x189c32186750ad2 0xac40b6844108c2 0x13cc23a83d30e2a 0x1c4c216836109de))))) (q (q (q (q (w 0x1c6c1a486e70192 0x256a064c03f0552 0xd24064816d86c2 0x572064c03f0552) (w 0x85c46084ef0922 0x143c2ad8317063a 0x256a123c52507de 0x324392824712fa)) (q (w 0xfc15483490dce 0x6cc0de84f28193 0x1004137804d063a 0xbe425686e71362) (w 0x98e2fd82a0848f 0xfc06482470e2d 0x1c3a01fc3490552 0x7e40c9826b04b6))) (q (q (w 0x91e30c86148193 0xab601f82a712c9 0x1b2a15ac0fd0811 0x169e387859d8502) (w 0x1f722f4c6410e35 0xeb401f45fb848a 0x18861e5803e8c2b 0x27f4386827d13e1)) (q (w 0x19061ee86990c4f 0x143c0fc87e70e2e 0x18541d586210e2a 0x195e01f82ad0e46) (w 0xcc2320c6410e45 0x256c32183470bea 0xbac2b189eb0cea 0xac432087170802)))) (q (q (q (w 0x188438a86570e26 0x1c8c01f83490756 0x142c220871b055a 0x17d630a850f03f2) (w 0x169e06f80e90b4d 0x6cc142815b041d 0x9ac026809d01fe 0xbfc20e84ad0812)) (q (w 0xf2c4c8441d8fce 0x10741e5899a8c43 0x185428785f50c42 0x107601f83490dce) (w 0x12ac2548051060d 0x17ce2f986248beb 0x1f9a30ac2451039 0x10842ac46218826))) (q (q (w 0x1c94320c52b0c4b 0xab4391841d0aca 0x10fa01fc349007e 0x21542ac42ad8756) (w 0x195e1588330883b 0x19b613381bf0365 0x281a337c0631089 0x2714339c3d30a8a)) (q (w 0xaa418b82f50abe 0x144336850b13ee 0x221422585110952 0xfe3738349007e) (w 0xeea336c48509dd 0x8ec149467590ea 0x18c19a81208dcf 0x106c2b58722866b)))))) (q (q (q (q (q (w 0x17842e880c88837 0x142425585630cf2 0xfa064c03f0692 0x52c22645d18bc6) (w 0x8460a48210889b 0x11420bec14502f9 0x51c0d944518296 0x6d60a381b48367)) (q (w 0x207a107c149041d 0x1cc4a245e18292 0x68e0a081a28fa3 0x120a3e3c56b0f8d) (w 0xa64178448388aa 0x6960a081a48533 0x131a178c4590a45 0xa6c1bf44c788ae))) (q (q (w 0xdee14d837a86ff 0x6821bec29b06f9 0x4fc0b741a18282 0x5be14b82b8827f) (w 0x111215cc143088d 0x50c22444458286 0x111e21787b48287 0x221a224c56b0fa9)) (q (w 0x250c42f45238e0e 0x1f560a588be8f6b 0xdda3fcc14111c5 0x10d419a43778536) (w 0x207e15188a4866b 0x5d2443c5690ff5 0x15dc00141758012 0x15e62bc80028aef)))) (q (q (q (w 0x53a001c5750005 0x16840a745758b3e 0x6ee2d681ba829f 0x158a150c5e50541) (w 0x199c2c845638cf2 0x6ee33381ba8b23 0x162a2c6c6590b19 0x18642c7458b8c86)) (q (w 0x167e32f861a8b1f 0xa2d0c65f0b51 0x198415040038cc2 0x16a631c85ee8543) (w 0x179a2bbc6170aed 0x174c2bc45ad8c2e 0x5160a280108af3 0x420aac1550021))) (q (q (w 0x51c008414b8296 0x5260a48010828f 0x420a9c1530021 0x1be400845d38d92) (w 0x179e38180108bcb 0x422f7c7010021 0x1bf400846178e0e 0x26004815c8023)) (q (w 0x572006c00d02b9 0xa7415c400f801e 0xae614e844482bb 0x5720a1c29d0285) (w 0x114c15c415d88a6 0x50e22981428573 0x1f52222c42f0c1d 0x225c230460f809a))))) (q (q (q (q (w 0xfc1b886768c33 0x18e62b487248c37 0x256c2778545083a 0x186c20d871f06c2) (w 0x1c542e187130562 0xa9c38d83491336 0x8cc386461b8ba2 0x150c0af82350482)) (q (w 0x5b438f464388c6 0x25443dc864308ee 0xf14391869910a2 0x110438d83d307aa) (w 0xfc2e883490a1a 0x17a439140c98192 0x12a418a83d312b6 0x17441a485130a06))) (q (q (w 0xd02064c0c9007e 0x1b2c1a882f50fa2 0x5b6216842f0e26 0x322321c2ab0679) (w 0x174401f839102da 0xd841e9895a8193 0x186c064841b0e3e 0x32638b85d10692)) (q (w 0x1c3a0b6c6750f8d 0x64c06d826f0b92 0xbe42568415080e 0x140c20e87250ad2) (w 0xbe42e184a91322 0xfc1a480c9071a 0x83a064c5d1054e 0x11cc0ad85c982f6)))) (q (q (q (w 0x9ac1ca82cb0366 0x1fd22e8c0a10292 0x1acc32e80630b4e 0x4dc29e867d0d96) (w 0xfa423a813b0266 0x1c8c389842d140e 0x5ec47f87bc8b4f 0x51c235847308ea)) (q (w 0x1c8c2d383910786 0x174428685130ce6 0xc541538051087e 0xbe438b831705ea) (w 0x12a401f88850bc6 0x169e06483490896 0x2840a482cb0729 0x19662b687228c37))) (q (q (w 0x169c2e8850d0ce6 0x178c15382f905ea 0x12a44428051007e 0xfe06483490896) (w 0x32638982ed0cad 0x12cc25a841d0e49 0xfc38e847709ca 0x55c24a84f48693)) (q (w 0x256c24ac4df038e 0x1746074825c8b4f 0x178e01f844d0a15 0xaa41d182a9075a) (w 0x3400481488caf 0x1b2c07589b28cbf 0x198609b81310d32 0xd1c1b083490e3d))))))) (q (q (q (q (q (q (w 0x1acc213843f0693 0x19c445e88430ba2 0x2c42ce46678f62 0x1c4a2cec2410afe) (w 0x1c5c153842d114a 0x8242ce870c8ceb 0x199c387459d83f2 0xf5434c86750b3a)) (q (w 0xe540fc87170786 0xd022cec2a70142 0xcfc3894667862e 0xfec02e82eb05da) (w 0xd0a090c0eb0242 0x1c4c33cc6cb0fa2 0x1a6430a842d085e 0x16741e183d5087a))) (q (q (w 0x113428680a1072a 0x1c5c32b82a7007e 0x1b2a2cec5e30e36 0xeec09982ab0242) (w 0x1c8a30ac71507d2 0xd44064459d8b3a 0x109c330843f068e 0x160c42185d10d66)) (q (w 0x1ec43e48671106e 0x174617689b88193 0x19861ca80a10a19 0x16742f1867d87a6) (w 0xfc32b82a7089a 0x1c7c26a841c8b3b 0x15942b585e38e4a 0x1b2433e87228d93)))) (q (q (q (w 0xa9c226859d0a16 0x1c4a2cec03f0cae 0xd841a885e9085a 0x1edc4e886988cfb) (w 0x1f1c4cd865d07aa 0x1b2638d871f0bd2 0x1b2437cc4d512b5 0xa9c22689c50cfa)) (q (w 0x1c8c289803f0cae 0x1542364c7170b3a 0x12f424d46fd9102 0x16b41bb814f05de) (w 0x8dc0b5845f055e 0x8ac1e083730306 0x1c3405b83bd0afe 0x24d44db85c50412))) (q (q (w 0x19c43e485630e1e 0x1c544cd86990192 0x14440fc83d307ca 0x113437287110e32) (w 0x1c5c32b830d0e36 0x1494392803f0e3a 0x13a2064c59d0d92 0x10bc3e6416b8b02)) (q (w 0xa0447f86cb0a82 0x1674289872304fa 0xf0c33a41838e2e 0x240433187cb1336) (w 0x8ae21c88550e4a 0xf0c09082850d95 0x26dc2a0861511fe 0x1f2432988890b06))))) (q (q (q (q (w 0x1c8c1b887cb0ce2 0xe441e186788243 0x10b44cd842f0e26 0x1c3c115843f0242) (w 0xa9c391867d0306 0xfc38e87170cae 0x4862ce80c90a26 0x2dc36582850e19)) (q (w 0x1f244db83bd0166 0xf9438a899b0d32 0x3241b8812107a6 0x48629286388193) (w 0x3262ce80c90cb2 0x3fc09985fb0d31 0x27142af8269021a 0x144c288809d0e46))) (q (q (w 0x97438741838a16 0x160c4d986cb01f2 0x1a6433887c91086 0xf4c1f287151322) (w 0xc6418a843f0306 0x36c0fc82fb05e6 0x11344d885110802 0x101a0c1c415054e)) (q (w 0x9b4203422b85f6 0xef211bc415062a 0x4cc36580bb0b7e 0x8dc21f88ff07d2) (w 0xa9c0fc82090e1a 0x1c541b88657082a 0x8de39180c9071a 0x1c7c38982b102d9)))) (q (q (q (w 0x5b638d836106a2 0x9a62a088750779 0x9f438688ff0176 0x10fc1f481330d96) (w 0x8dc286851302da 0xdc420a82a7089a 0x195c0c1838d0e2a 0x5b639180c9007e)) (q (w 0x226c4c880f910ad 0x60c1c6841502da 0x5b6064803f0cae 0x1b2c35980dd04b9) (w 0x10fc1f48133026e 0x1134286834903f2 0x18ec3918415054e 0x1c3c33888430f96))) (q (q (w 0x195c0c1838d02da 0x5b638d80c9007e 0x1c4c11bc2f313dd 0xeec2f482b106c2) (w 0x1f244db816d0a26 0x1c6c1c6871506e2 0x1c8c32b80c90306 0x4cc1f4416d807e)) (q (w 0x26441a882af887e 0x1054153816d1136 0xfc32b8183071a 0x1f84389416d8192) (w 0x1f4419f42ef86a2 0x2cc38986cb05e6 0xeec1de82ab0562 0x8da177c2ef1172)))))) (q (q (q (q (q (w 0x1a64177899106a2 0xe4c38a816d07ca 0x1c6c0c18371071a 0x32632b80c9007e) (w 0x106c38f416d8cb2 0x178a0c1c31f06c2 0x5b4090856f0ad2 0x1652064c6570192)) (q (w 0xe944d341219236 0x14341d3851082db 0xd2644583fa85df 0xcf41b9c04b0615) (w 0x27cc38643778686 0x1c5434c872313fa 0x7e41e583dd12ca 0x26fc38b83ad0a1e))) (q (q (w 0xfc15483ab064e 0x13d40e384de8837 0x189c391445f89de 0xf744b287150d32) (w 0x143c0fc82a90796 0x271c31987b08aff 0x1b2a2cec71d0e3e 0xd0c094805d108a)) (q (w 0x36c2ce835b087e 0x43407f459d8e1e 0xd6c107843f050a 0x1c942ae89af042e) (w 0x2740a482c90b3a 0x101445482eb04da 0x7e42bf87170802 0xfc15483ab0a1e)))) (q (q (q (w 0x32420d87130882 0xaa44fb82a9075a 0x106e0e584dc807f 0x1676312857f8aba) (w 0xfe15483a3007d 0x16fe1c383831335 0x36c38788ff1231 0x1014140828503f2)) (q (w 0x266c44d87230a1e 0x16fc1e58965075a 0xfe15483ab007e 0xfe22dfc6fd0c79) (w 0x103407485550c1a 0xd2c45e84e887f3 0x17a641a85548bc7 0x271a04dc09b0729))) (q (q (w 0x1104288460d8882 0x5742bc861e8c2b 0xd8c09c843e8c4f 0x5ac1484657884e) (w 0x13bc23a897482d7 0x11d40af84708ce3 0x19e606f89b28ceb 0x7ca2f4c4b50bd1)) (q (w 0x13cc2af84890386 0x1f7233ec4d509de 0x1b2620e86b38a26 0x1012372c4b502d5) (w 0xc5420046fd86e2 0x1c0e1c883c88e03 0xb141a187d10186 0x10bc38986cb06a2))))) (q (q (q (q (w 0x1c1e38b899b085a 0xd44200838d1321 0x1f42387c415062a 0xbcc1a084010726) (w 0xf22388c89b1322 0x22cc06387198596 0xbec17988a701ea 0x1c441c689b10802)) (q (w 0x1fec38384150e1e 0x196201fc0c9007e 0x1c1e01f82a907b6 0x18e2387c56f007d) (w 0x1c7c24284ef09aa 0x3242b687230e1e 0xfe01f87070306 0x2702064c0b704d1))) (q (q (w 0x12cc279418390ee 0x18e6169834284d3 0xc2c383c04b000a 0x1c460e084e08e1f) (w 0x1f3625487bd8962 0x18aa064c2410191 0x1f72241c4830af2 0x1f46122862b8a2a)) (q (w 0xeec24d86330c0d 0xdd417682b10886 0x1f1c46289c68fab 0x212a3f0c5150886) (w 0x1c92260c4c30982 0x15fc2ac44c3910e 0x1f323fac5310aff 0x177c14947cd85fe)))) (q (q (q (w 0x20d641a899e908b 0x1fba2efc5df0521 0x157a428c20110ce 0x87429a4857843a) (w 0xdf229ac5590abe 0x57c236426384c6 0x8042a1880f08ea 0x21d61d5898a86fb)) (q (w 0x12d42a748778a6a 0xb7416c84ee912f 0x22ce22589c4914b 0xacc1e08013066d) (w 0x22e622584a88567 0x22fe29583830a15 0x231626582f90951 0x225a471c0cb0e31))) (q (q (w 0xc1420348978a2a 0xb7423648ff81fa 0xc5c2fa490188e6 0x209a48dc44b1172) (w 0xe5a4a1c2e105ca 0x18044a2c407013e 0x2656153841505f2 0x117a4d3c97d087d)) (q (w 0x36c43549af85ca 0xe52435c4050a1e 0xeea4dcc3070016 0x167c0ae49cd8562) (w 0x279e1e589a693c3 0x27ae151848708bd 0x2c04f8309080d 0x13aa4f6c9bf072e))))))))) (q (q (q (q (q (q (q (q (w 0xc8438849f18696 0x5f2388c4a90962 0x13542ac49f3804e 0xdc417581f693eb) (w 0x11aa0fbc405080e 0x12a24f9c46d13e6 0x123c15449f78996 0xf5c1e682a893fb)) (q (w 0x134c02681b2879b 0x11aa1ebc4a90962 0xb6c5034a038916 0xf7c1544a0b88d6) (w 0xc743d543df87ce 0x132c27743e78756 0x25164a284008f57 0x230626888c10abd))) (q (q (w 0x1012506c4cf0551 0xbe44ed4a0f81e2 0x284e1b889b09423 0x273250ac1bd03e5) (w 0x25f43d549cd86ea 0x285e20f83ee8f57 0x83a50cc2e113d5 0x2c408f4a1b84da)) (q (w 0xc8418c8400943b 0x288618e82a8943f 0x288e15484d507dd 0x142a512c387083e) (w 0xa9c4a246618cc2 0x2512513c7cd0e22 0x27ba514c7e70746 0x1f9a515c33d05b6)))) (q (q (q (w 0xbcc4a24a2d8746 0x28c617a82a8945f 0x1182519c1c10365 0x1f9a51ac2ab0886) (w 0xaa21d8c3b1074e 0xbfc51347f58fea 0xaa42678534944f 0x28e60248340946f)) (q (w 0x28b251dc3030962 0xbd44fb4a2d8756 0x17ae15085ea93ef 0x59623d816508c5) (w 0xd02111c2230a7d 0xe2c1544a3d85d6 0x29061558460947f 0x10124abc31712ad))) (q (q (w 0x149c2854a43813a 0xbd41aa4a458706 0x291e18c84ee86ab 0x240a524c2f50679) (w 0x123c22f490386a6 0x161a525c2a906b2 0x21d415445878546 0x293e2648943149b)) (q (w 0xb1442783730685 0x294615d837686e7 0xc6424a4a538546 0x291e523845e892b) (w 0x143a24ac49512b5 0xc5c4b44a558a26 0xe261c4840492d3 0x1fa2507c393141d))))) (q (q (q (q (w 0x193a52bc46b05ca 0x135429a4a59936e 0xaf45014a5b854e 0x29760c2817c9407) (w 0xef252fc2bf0685 0xdd41dd4a6186ea 0x2cc1ba89de94c7 0xf4c20a894493bf)) (q (w 0x215451b4a6592ca 0xb6c4a18376946f 0xf8442a4a678546 0x1562535c43f14d3) (w 0x25942a28439099e 0x12b4021805694db 0x10e426783251182 0x15bc38f404392ca))) (q (q (w 0x110c30c48c18ff6 0x1c6c38e82b1139a 0x13bc23a848514da 0xfc26a87150e42) (w 0x29ac1f0896507a6 0x1fec32c87130e2e 0x1962536c8c10986 0x29b41b087fb12ca)) (q (w 0x15142ac48c19182 0x29be26a84ef14db 0x21541a8856f0e3e 0x23043fd83e112ca) (w 0x130e3fd86590986 0xaa4460c3a3137d 0x1c7a538c4d50992 0x15642a2856f09de)))) (q (q (q (w 0xf6c01f89450632 0x105c1f0896507a6 0x1fec26185690e4a 0xfc538887694e7) (w 0x29cc32c4a71882e 0xc544a24a758ff6 0x29de4b283d307b6 0x1c8c538856b0e3d)) (q (w 0x29d4170803f14ee 0x1fec2b48725082e 0xd444b244c38986 0x19642618a7314e3) (w 0x151427744c38ff6 0x14de1d685368cb3 0xfda539c31b00b1 0x112c3f443f781d2))) (q (q (w 0x29de122873494eb 0x130253cc44b0961 0xa4253dc47f0902 0x108c15448239046) (w 0xc442634423884e 0x840ef8a5c8623 0x297604e850e83bf 0x29f61d683a30a15)) (q (w 0x85c2ae4a7f8896 0x2a0e17f8a289503 0x2a16203809f0801 0x2592450c0b31141) (w 0xd0a3d5c3db0f56 0xe8c04d4a8780f6 0xdd41a489cc8137 0xfec44583ba8693)))))) (q (q (q (q (q (w 0x23c0c589c89117 0x11dc4ba408b8116 0x150c3e98464811f 0x22e422587bc8317) (w 0x1ef617282a888cb 0x25d62258a7f1416 0x2a2610285290a19 0x162545c1c309e5)) (q (w 0x43e08781110392 0xaa20e4c0e91191 0x63c01a4a8d857a 0x241c4a440d781ae) (w 0x16d42e6418f9192 0x1012483c19d1192 0xeac2024a8f883e 0x19240fb4a918552))) (q (q (w 0x254423141f7926a 0x2a4e4d7849492a3 0x13ca54ac1c500ad 0x80427e4a9783c2) (w 0x2a6e1ac833c9533 0x16c254ec7b70fdd 0x13ea2bec1d30afa 0x8ec2dd45b1922e)) (q (w 0x80448bc5610b77 0x101c1d28a20953f 0x86c1074a218812 0xa52550c5110a16) (w 0xb6c16842958476 0x86c28842d18792 0x2a42551c38d0a16 0x2a961e489b105b6)))) (q (q (q (w 0x5f2548c9b11521 0x5f62358473030e 0x2582553c19d03a1 0x1dc4634aa98746) (w 0x2ab605b88f49557 0x28ce2588a330951 0x11c2317c62f093d 0xb142394aaf85ca)) (q (w 0x2ace15584669563 0xd141a082d91441 0x2ad622184fa868b 0x5ba2d0c5a10ae9) (w 0x205a14bc2970bd6 0x1f4c48945eb848a 0x2ade2dc81d08fa7 0x74255cc2010449))) (q (q (w 0x67440247b38f66 0xa7422988e09577 0x17544328224853b 0x84011847288a7) (w 0xf241608a908047 0x1c7c4778796957b 0xe942034abf8e82 0x33a15ac2b5072e)) (q (w 0x1542067c0050016 0xafc49c43a591ba 0x117c16e834291bb 0x1ff444a435986b2) (w 0x7ec12d47fd89de 0x4cc556899c9273 0x2fc37a4ac19082 0x109c21f40bd817a))))) (q (q (q (q (w 0x2fe1ee89cf1252 0x273c45989290b0d 0x8043c183e507ba 0x232412e809f0efe) (w 0xa0406d89970202 0x1f5c0ea805d025e 0x2fc14885d50f8a 0x2ab43518853017a)) (q (w 0x10ac4c288410ac2 0x199c4e740bd9582 0x1be1ae806f087e 0x143c4a7852b108d) (w 0x1e0c225838b0efe 0x2fe2b081f90402 0x2dc080c3dd0d45 0x8ec08046678856))) (q (q (w 0x25cc05f8667044e 0x11d4238846d0592 0x176c43288bd09d6 0xa044cb882d0baa) (w 0xd1c1ad89291342 0x57c21588410ac2 0x261405e81691332 0x1a8c1f28922817f)) (q (w 0x255c21f41018476 0x199e1a08343057a 0x1e0c45c88ef0efd 0xf944cb8785121e) (w 0xcec02e81010502 0x5a44cc8667113e 0x1e1c4208985017a 0xeac154832110aa)))) (q (q (q (w 0x40621580bf087e 0x216c0c984ad0efd 0x174140899711da 0x20b633689a11082) (w 0x1e1c190810107d2 0x227c42a82a90676 0x2f40b489990cce 0xeac205842b130a)) (q (w 0x2aba05fc0bf087e 0x57c05f8101857a 0x261405e81691332 0x12ec2d48298817f) (w 0x127425085fd00be 0xefc3fc837f1002 0x112c15584410efe 0x11d43c1847108da))) (q (q (w 0x150c31585210a3e 0x10ac3a6877b0a82 0x1ee42ea88c310e6 0xcee2b082930bb2) (w 0x26841d0802f0981 0x152c24280d301aa 0x1bcc3bd85130426 0x17e41a7437f8e9a)) (q (w 0x17c04284c10542 0x3544bb8105005e 0xf64208840f01a6 0x10ac3a686f30ef6) (w 0x4161408996810b 0x154a150c84103f6 0x10ac2b0837f010a 0x121427389a0810b))))))) (q (q (q (q (q (q (w 0x144c2a5834f88ea 0x1e1415080850aa2 0x245c21583d90676 0x16342eb8881016e) (w 0x176c2c588bd0bb2 0x2162b0823b0526 0x10a150c561069d 0x29c44b2845105ea)) (q (w 0x10e236854b0a4a 0x4d409889850542 0x143c3c142a19082 0xaac1df837109f2) (w 0x150c289847508e2 0x7e421585610a82 0x122c42a8a6c8677 0x1e1415084b30086))) (q (q (w 0x4c44c2842b0676 0x21cc05b8917026a 0x22f42ec87b90baa 0x267411d82930bb6) (w 0x10e42085610266 0x1e1c04281ff0209 0x267405b89170086 0x4d409986bb0d0e)) (q (w 0x5844cc80bf0262 0x2f40af816902ce 0x1cb2021c42b1082 0x21040218085850a) (w 0x29c453540438856 0x1e0c28a8786817b 0x268453d8554817f 0x147c21f84f50816)))) (q (q (q (w 0x15041a884750a42 0x1dec2b089cf0a86 0x214c3c3874d0de6 0x176444087b9130a) (w 0x234c14681058bae 0x1e14128824f00de 0x73c21589850ac2 0x21041428043046a)) (q (w 0x93e538843e80df 0xc841a0882d1455 0x26145388965062e 0x2f43c3824f0816) (w 0x1be215898500de 0x13dc22882f512d9 0x57c2368965087a 0xa4c2ea87c503aa))) (q (q (w 0x1bc42082350ac2 0xa860218549130a 0x265c05b827d0e59 0x1dfc0cf819d12ee) (w 0x11b415087830896 0x1aec3a686f30ef6 0x1634099899d0262 0x259418685490bb2)) (q (w 0x1f140ea815f03a6 0x8d42b082930baa 0x10ac09a86870086 0x212150c84100de) (w 0x754150899902d2 0x158414985d50f8a 0x10ac4208043046a 0x21605b80848543))))) (q (q (q (q (w 0x1dec150805f12ee 0x4c435d874d0de6 0x17642c68133133a 0x158409a86870526) (w 0x1bc4208043046a 0x17e2158965061a 0x4cc02f828504a1 0x10e420804300de)) (q (w 0x13a42b884c50ae9 0xd3401580a50146 0x15844bb80d501a6 0x14181857280bf) (w 0x15425c81ba80df 0xb4c19f41bb832e 0x144b283e105ee 0x9464c2884100e6))) (q (q (w 0xa8629286250cc1 0x25da128c43d04a1 0x110c3bf433b8772 0x1cc22d846100de) (w 0x1e121a6c9851082 0xd0417b89650a86 0x261442080730ac2 0x1e0a1a7c4eb068e)) (q (w 0xcec423834d0542 0xcee25984b7096a 0x26821a6c5610a85 0x11d42b08485069e) (w 0x158419d84e6869f 0x10ac3a686f30ef6 0x123c31c433b806e 0x113419d89a106b6)))) (q (q (q (w 0xd3c4cc806f0efe 0x163445e834d0f0a 0x17642ed87af0f72 0x142b082930baa) (w 0x1aec4c2804300e6 0x1a1c099899d0262 0x11d4420842b026a 0x15841a385de8677)) (q (w 0xd0417b8964869f 0x12144d0834f06ff 0xcec122878504a2 0x2614021807308ea) (w 0x21042158133133a 0x1cc21e837e84a3 0xcee4c288410086 0xa7c051802b0905))) (q (q (w 0x25dc06980d500be 0x1dec22d80851376 0xdc215874d0de6 0x126c0cb829c853f) (w 0x28c01588f7093e 0x21406980d5014a 0x1dfc4d0857305d6 0x2664037847708f6)) (q (w 0xdc00286f3053e 0x1aec4c2804300e6 0x175446182510262 0xd342ed88bd0b1a) (w 0x158414985d90f72 0x1e1412281350d0e 0x4cc4ce842b0676 0x21402f402b9082)))))) (q (q (q (q (q (w 0xac1ad89a10902 0x1ee42c688bd069a 0x91414985d90bb6 0x1a1c4ce833b0f0a) (w 0x4c409a81330d76 0x1d34379877b0ac2 0x210402180370856 0x17743f7402b930a)) (q (w 0x1bcc3bd805f0b1e 0x10c04280370e9a 0x191201bc8410856 0xde01b805f953a) (w 0x21040398a7106fd 0x9143c24251930a 0x10c215803704a2 0xeac16d87f0806f))) (q (q (w 0xd6c1a1843f0682 0x4bc14280ce84a3 0x17642c680d4819f 0x2142b082910486) (w 0x9444d08037005a 0x10c42080730056 0x25ba01bc9850856 0xdc343835d0116)) (q (w 0x344067804f0082 0x210402180730856 0xb4a01bc02b130a 0xd741a0408585b6) (w 0xbdc4e7408b930a 0x2104039808b025f 0x4bc4c2408b930a 0x90e1a889ce825f)))) (q (q (q (w 0x1a8c0978341130a 0x10c039842b006e 0x270201bc9851082 0x1e1c3c2823d020a) (w 0xf94045886303ea 0x3b4067828510a6 0xac12880370d76 0x21040e7804300e6)) (q (w 0x244a015c42b130a 0x91401bc2930f76 0xa1c4cd408b8ac2 0x2382015c8410056) (w 0x41a029c05300aa 0x13f202ac0e30146 0xf3433040cf8886 0x984258855d07fa))) (q (q (w 0x1494285850d04d6 0x17843de854a81c7 0x142c05080e301db 0x83a071c5250a1a) (w 0xc5c10b84af04ce 0x41626785590ab6 0x2840828a7d01c5 0x38e292850d0a16)) (q (w 0x55c0c484f509c1 0x1fac172854b049a 0x12ac25883df0552 0x38c076826b1512) (w 0x29f4286850b0142 0x12ac18c84b081db 0x1d0433786dc820b 0x208a097c7630d16))))) (q (q (q (q (w 0xd2c19a41f58ade 0x7d439c86810d9e 0x101c04680db025e 0xb2c30d89c910c2) (w 0x5e414384730556 0x51c0d989ff0046 0x56c0ac819303f2 0x4be050826b041e)) (q (w 0x28ec0be83c3059d 0x3620fac005035e 0x8642f0812f026e 0x3fc0ed801d004a) (w 0x5e4239861b080e 0x56c0d98287028e 0x7d4050826b041e 0xc6419184cb0926))) (q (q (w 0x5641518321063e 0x284082826b041e 0x13cc2398492804b 0x6cc1e181db03c6) (w 0xbe417e83150cc2 0x56c2a580250952 0x9ac10785e102b2 0x28407682a3020a)) (q (w 0x9653e850d0a16 0x36603280670cf5 0x36436880610d05 0x4be1e9886081db) (w 0x78e17c8415080d 0x1e8a126c4cd0955 0xcda128c5690ade 0x9ae3b1878f0562)))) (q (q (q (w 0x101c27082a70cc1 0x14402687110952 0x6842bb85aa853b 0x3400486e88343) (w 0x342e9429f801e 0x2522169c00f0012 0x14fa19ac40d11aa 0xc7c26f433b874a)) (q (w 0x13d21a6c4f109ea 0x2d44bb434f92fa 0x10244d8830886ff 0x35e17380d68613) (w 0x1d921c2c3850551 0x14543cc43a19282 0x1a4428a868c8773 0x103e229828c87b3))) (q (q (w 0xd8e1b183690551 0x139a1b4c1c105a5 0x21f4198441188ee 0xf2443043318776) (w 0x132442b89208793 0x11ee42a855e88a7 0x25f2241c48509e1 0x135c1b388551316)) (q (w 0x124e2ab84ee891f 0x2592257c23b1039 0x29bc4b244bb89aa 0x13361b582a8898b) (w 0x118226fc0f30809 0xf3445144eb8be6 0x128c18c850d0142 0x6441728496879b)))))))) (q (q (q (q (q (q (q (w 0xe412f41918a92 0x6743e287d703a6 0x13e60ce849c89e3 0x1f6412083d50d29) (w 0x10b42e9820b0d9a 0x284445c86d505fa 0x1b844e2856b099e 0x1444285851314fe)) (q (w 0x2c51942fd8896 0x15260b98171041e 0x144429481b105a6 0x174a2c5c44b0a16) (w 0xa760508507053a 0x19da0fac1f50ba5 0x7d400583930086 0xb4c0b981710d96))) (q (q (w 0xdc414e850d0a52 0x1b4c22581050b16 0x1b8c2b384d3063e 0xaa417a88b9099e) (w 0x1432021c6dd14fe 0x11b20b9c50b053a 0x133c0b985450086 0xaa44fb82f51172)) (q (w 0xb14155844b14fe 0x28fa021c2bd0592 0x6ac45c85d305ea 0xaf416480430382) (w 0xaa41c585d28087 0x10c25881050606 0x10e15e82c90896 0xb4c0b9c48d08d9)))) (q (q (q (w 0xbd445c84d30b16 0x149c29482a9020a 0xb2422580430a16 0x21cc1dd4043857a) (w 0x1034332854e83eb 0x1b5442081130d62 0xdc43698393013e 0xe2e51d85d2853b)) (q (w 0x144c29c821d0539 0xe2c1c980950cc2 0xc7c26786e3138a 0x15ac25983210646) (w 0x27dc17a86dd1172 0xa76370844b054e 0xb4c244854908d9 0x12c423281c10362))) (q (q (w 0x1ac21c5c44b1172 0xfe40e681cb0226 0xfe637184b309c2 0x10c14e8a7d0551) (w 0x112c16282c9057a 0xbf418340438556 0xa7602186d107d6 0x1b7414e8abd0da9)) (q (w 0x11b44808489059e 0x112c16981b302e2 0x271214ec0510086 0x246c183855f054e) (w 0x27cc16e82cf157a 0xa740ab81bf034e 0x81c105809d0132 0x10c22580070142))))) (q (q (q (q (w 0xb4a14ec051094a 0x12242af84f30386 0x55c14181b285fb 0x14b410782fd092e) (w 0xc5430d89c50cc2 0x129448d8307054e 0x174c16182cb140e 0x112c0218051053a)) (q (w 0x1b8c2b287e485fb 0xaa41c3850b0a56 0xb0c43082fd05f2 0x1b3c14e85d30596) (w 0x64c37080430896 0xaa214ec1f900a2 0xbf622582f91352 0xa9c30d855f1389))) (q (q (w 0xb0c17e891b060e 0xa74133820d04e2 0x14425280430896 0xb3c0038394841b) (w 0xb2c1c885d284cf 0xaa417c826684e3 0x17d41c985d2853b 0x9c414e82a30586)) (q (w 0x144106851105de 0x836021844b094a 0xbf61c983050ba5 0x20f40ea44d39372) (w 0x23406c83370a0f 0x366175890d008a 0x3641838a430ba5 0xb4c0c281710d96)))) (q (q (q (w 0x271410d84d10aae 0x57c269850b0a22 0xb0c16f890110c2 0xaac15282d90582) (w 0x41425580430da2 0xb3a06cc44b041a 0x1c04e8099157a 0x55c12684968133)) (q (w 0x174c1658175140e 0x142c297852b0132 0x12ac0218305070e 0x41406c82a905de) (w 0x279204cc44b041a 0x142c37185130aca 0x141678383117e 0x26436a8307085a))) (q (q (w 0x41425980d90552 0x1b44225820d0956 0xe2a04cc6e10086 0xe0c45f850b0a5e) (w 0x36622582a705de 0xaa426783c31389 0x10c00282cf01b2 0x83622580991172)) (q (w 0x9c406c8a0d1389 0x26445c844b0596 0x99c26789c481b3 0x36453f844b0552) (w 0x26445c8043041a 0x14bc2958174841b 0x5d615383870a16 0xd2c27281f50c75)))))) (q (q (q (q (q (w 0x6341b8808d0cf6 0x1b7424b89c50ad6 0x2314191831f099e 0x8c00e81750552) (w 0x218450382cf08ea 0x10c36882ab0da6 0x22e40e084b30dc2 0x83422580990962)) (q (w 0x253402680d8803b 0x264258820d003a 0xda200ec2db0896 0x281c08288b9091a) (w 0x9c416d82a9053a 0x14a429380430896 0x6c40d94023803a 0x1234236802702e2))) (q (q (w 0x26600e844b05a6 0x27cc013820b0ba5 0x55c0d3854508da 0x149c15481050132) (w 0x112c288801d0a52 0x92011c02305b6 0x9e225850d0406 0xa0c5198a7f0539)) (q (w 0x142c28680a1041e 0x82401240998896 0x174c16180270132 0x142c28682710142) (w 0x74021844b0046 0x134441088848047 0x143410189f905a6 0x9e225852501c6)))) (q (q (q (w 0x12c418283cd0a15 0x7401181ab0956 0xb6c15440998896 0x41404c852701b3) (w 0x80c4fc82d30356 0x266225801d0046 0x83c0d8810501b1 0x1422585270a52)) (q (w 0x26400e80230016 0x742258099004a 0xaa416084d28133 0x1402184b1020a) (w 0x26417785110046 0xa8c33941758896 0x5d4028804308ca 0x26428680270046))) (q (q (w 0xaa2021c44b003a 0x61402184cb1176 0x22e4169848d08da 0x14a40ba80510356) (w 0x8c04c850d05de 0xaa200ec44b003a 0x1192011c4cb090e 0x14b401184970546)) (q (w 0x143417785290087 0x22e40be82d30406 0x1402881af0356 0x1f0c2258473030e) (w 0x5e42e94099803a 0x142c28681b30142 0x6ca0bac5291512 0x28410285d302f2))))) (q (q (q (q (w 0x10a0d5c50b0a1a 0xb4c0ba81ab0a5e 0x11cc0c381c1094a 0x26400e87c30896) (w 0x14fc55b865c8087 0x5dc13e81b2835f 0x6be11e81ae8363 0x57c3e184750d96)) (q (w 0x1b8c2b285130326 0x14b40d886cd0dc2 0x2640ad81750356 0x7d6225801d08e6) (w 0x102c35881370221 0x8361fd83f501d2 0x18443dc823d0a7d 0x21040648695041a))) (q (q (w 0xe4404f86d50da6 0x5e440385d305fa 0x6c436681f5039e 0x271437183710aca) (w 0x14bc10e821f0a5a 0x5d40d586e10a26 0x11d4225847302b6 0xbac04c801d0f86)) (q (w 0x174a064c0431172 0x5e605081758b92 0x143417785450a71 0x15340d4809902f2) (w 0x11cc0c380c905a6 0x5e600e87c30896 0x5d4003820b02f9 0x102c2af417588e6)))) (q (q (q (w 0x15ac3e4824707ea 0x10c45c82eb0dba 0x21043708371037e 0x5e437185250722) (w 0x14441c986d50a1a 0x6a404c81a702ea 0x11cc0c380c905a6 0x6ae00e87c30896)) (q (w 0x1b320d8c48f09e5 0x15ac2e9817b035e 0x1b840d886dd0356 0x144c0bc86e30a4a) (w 0x1b2c0ba850d0a22 0xb4c0de81a70352 0x64c04c80430192 0x11cc0c3815f08ea))) (q (q (w 0x10e00e87c30896 0x7401384c914ad 0x9e22580430956 0x56c0bb827f041d) (w 0x23407688028133 0x11d40ba890d0606 0x74239815f0f86 0x10c25584b30962)) (q (w 0x1682064c6cb0896 0xec0d28239047e 0x17140e881d5044a 0x1b3427386450b72) (w 0x1b2c06482570412 0x14e428681f90132 0x125c15282e305d2 0x126436b86c70dc2))))))) (q (q (q (q (q (q (w 0x11cc0c3815f08ea 0x159c259801d0f86 0x6dc0ad86e30dba 0x41427081cd038e) (w 0x112c02184ab004e 0xaa429380248193 0x41400e87c30916 0xfe20bcc44b0086)) (q (w 0x8243678175009e 0xea401586d502f2 0x142c04c86d3070e 0x149c0b682ef148a) (w 0x56c064848b0552 0x1f0c36e84e10ace 0x414255801d08e6 0x112c02184b105d6))) (q (q (w 0x8a013c0270dc6 0x743e1802714fe 0x9e22580430956 0x8c169820705dd) (w 0x1f0c2398187049a 0x112c02184ab003a 0x149c53a4099804e 0x122c15440c9854a)) (q (w 0xb4c26880c9138a 0x61c05082070a16 0x12ac00e87c308e6 0x9c2258043020a) (w 0x134429c40278132 0x14b427040c985a6 0xaa424580c902b6 0x264013850d05de)))) (q (q (q (w 0x61c02184ab020a 0x112c00e87c308e6 0xbc016884a803b 0xb617f8340804f) (w 0xbe15282a706dd 0xd02021c8310aa1 0xdb407640999252 0x296428040c986b6)) (q (w 0xd620bac37514c2 0xa1436741798546 0x1064415418784fa 0x69e29982a8834b) (w 0x11ec2ae831f12b9 0x254a0d4c2e107ce 0x25fc39581ab87a2 0x106a0d7c3270862))) (q (q (w 0xd6c4948875145a 0x214c05e843f1306 0xecc01540bd882e 0x26e1e2809a8057) (w 0xa420d8c04514e5 0x159c4a741bf8ad2 0x81e007865e83eb 0x2982104c5671291)) (q (w 0x10bc404420d8856 0x87e21689cc843b 0x104211cc2e114cd 0xa9c40f423f8ad6) (w 0x95e14d8262849b 0x1b920c7c567031d 0x5040d042638ade 0x99e21882b28343))))) (q (q (q (q (w 0x20d211bc2a3046d 0x15a446b42718ace 0xace2b385de853b 0xd22160c4570981) (w 0x10ac44542c3885a 0xb4e22a8a7a859f 0x228216cc42f13bd 0x15bc19a42df8866)) (q (w 0xba6218833085c7 0x19c217ec3db14c9 0x15b44e843038ada 0x1fc0028080860f) (w 0x2062158a6280ff 0x208a198c56b112d 0x10b42e843358ad2 0xd662b487e48693))) (q (q (w 0x23a1b4c4310fa9 0x14e4286408f8ade 0x1c07f438385de 0x7b41a7438b800a) (w 0x1f0c2258a048753 0x12e425b884a879b 0x115e30f814287f3 0x11ee3b482b10f29)) (q (w 0x125a247c8810411 0x1ea2252c46d1202 0x138225bc79508ee 0x185a25cc4ab020a) (w 0x1306004800d001e 0x13463ba85150ef1 0x23202dc32300b5 0x3c0a5407180e2)))) (q (q (q (w 0x1e7a191c009001a 0x1e12269c7a30a2a 0x2592297c6c3081a 0x145439a453385e6) (w 0x10f451545498e66 0x28c05280528a9f 0x142a029c109020e 0x22f40fa40a3871a)) (q (w 0x15ae02385d28aaf 0x162e24e88c313c5 0x154200fc01f0ad5 0x804113426984d2) (w 0x10e02184fc8ad7 0x926124824b0645 0x10e2b482010085 0x1a9c25681930af9))) (q (q (w 0xa0434e80e910b6 0xd044ad805d0d52 0x1a544ac8699109e 0xc842138693085e) (w 0x26741e8895f12ae 0x10dc20586a31302 0x12d42b285548497 0x1edc2b282908afb)) (q (w 0x1a9c205857d0cd6 0x15f618b895e8acb 0x1ab22c7c3e7109e 0x2864354856507c2) (w 0xaa435782bd1356 0x26742098415082e 0x1a6a1f3c3e70b1e 0x1742b082850f9e)))))) (q (w 0x1a54352807b0d32 0x1aa203dc6a10866 0x1a9c03d81790bd2 0xf9c2b0840b05fe) (w 0x1abc20a84130552 0x7b882e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(14,1094503917570736158),(15,5829869268257387700254),(17,8892398125847945208020),(18,9187577560622870315190),(19,16617053857904990317674203731435069449),(21,14630510679),(22,1058466322915647630),(23,1080981022584717456),(27,4722911480553877004344),(31,133604085973038),(33,37783212025555599678201911),(41,386577386038278509654456906192164514570246),(42,10478165015062468829203),(45,1067447680156934282),(47,24763949112),(55,8671005660219421343883),(56,62871780364736984255660168),(61,547235693948900802733913399320),(63,927837191354318991),(64,1540294300586926150),(66,126458200121478),(69,544997684231790617),(71,66528037625912),(76,116562125734030),(77,14631461015),(81,1099011914909573335),(94,9335038907277064511648),(95,9298249004114326233178),(100,1085482419764977679),(103,13651113095330943262770),(107,12416319625),(108,14228750535),(113,9335174031210683580598),(118,927828394320977935),(125,990912328639144083),(128,127007486189734),(130,129207784546474),(135,544755278406032920444406988938),(144,157783878418458),(151,136903023378527),(159,10847144907794660253702),(161,194621209395299),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,194621209362531),(178,13208413748962376736809),(181,70376328364112),(182,133605831188693),(183,12027664488512367419398),(185,1121523315976249510),(186,34760233299147434435690518),(190,8523413684433464967302),(191,1035927981531660455),(192,1035923583082487942),(193,70377133555768),(195,12281397278),(197,38690090808164962095530022),(199,37783101309053561691562010),(200,16108036281),(208,163425616307353245215308726278),(209,10994736874783114616842),(210,120407261946010),(211,1139545409590984885),(212,16980254908),(213,14832853207),(215,995395579582996534),(216,111611974123661),(217,837765199746654346),(218,1053944578930204810),(221,126034686140896751493816337),(223,2621565),(228,11585037213481465929757),(235,284758549978280187073805991950),(239,100067437764751),(241,129207314784410),(250,1657393389933256784),(251,1032518465439651539981880352866),(259,98968060395688),(260,1711436585461702748),(262,1540294300586926102),(263,837769598330101906),(264,1089973376486105234),(266,833265998635532440),(270,1288079525166702606),(271,12618090917005437362255),(273,930969599633468175430514532391),(277,990912328303329419),(283,8486488679886492393677),(284,1139543211507310793),(287,1657391190910009447),(289,14027448473),(291,3514715),(292,1121521114201645228),(293,74961555258855878493462552),(294,113813212414112),(295,136903963304096),(296,16913399937),(297,576491541783429134),(299,282280555275775397087943393298),(300,7505387856700126030729720984199195),(305,68727060914256),(307,12619077196526933065735),(308,114856845130878787708231796),(309,6774919088359350094984720541106190),(312,4612194984015528943645),(330,576490991423528982),(331,247614002861602096447494873094),(332,12175256455500821782538),(334,68727262117944),(335,837768498281513018),(336,76473745663678469648367830),(342,14295892128),(343,74961518347386323484606623),(345,68727060889680),(346,599229175598864247485581377675),(348,194620672491619),(352,2535581007851665260734022372622370),(353,34760417753075173089165338),(359,3357699279667662995482),(360,8486470663288824971398),(361,2535600816102142132265419658395682),(364,4243161012350123974670),(367,391851652568784910),(369,4612194984015260221469),(372,3210102807980673679430),(375,133605831123122),(376,13724936103172250435636),(382,136905439797450),(385,1085497266528002104),(387,21475827737),(388,8634062630277010899082),(392,13429788193594314203180),(401,124806650757288),(408,114852565094406983399596124),(410,68723436503066),(413,38690238458685894813351992),(418,986402131404865678),(420,4722848418613416312911),(422,9298244509318241452204),(423,132506722140336),(426,1058459725644046478),(428,563001634427650090),(433,14228791441),(436,34760602292582301121044559),(441,70730683825120790760251596),(443,8634058125577939419334),(445,12470404365078758055954),(446,62480003920864785225875750683276673079),(447,3122240453370060352856836095339397995703648263),(449,9298276039463032750258),(450,968389932053233811),(452,990912328840200339),(453,837756402579759239),(464,9298248997517256466510),(466,1697927436652413036),(468,1085495067773624465),(472,1103511116020621519),(475,299616552599009877521965965362),(476,8929278042715825545322),(484,7748560361343505580127),(486,73450914556265487358607560),(487,14430077081),(491,71032730754029767500349595),(492,9298248963432396005392),(495,16711778457),(499,8523391171381116526616),(503,1139547611231781084),(507,104575551798932480008347677),(508,18777556488058129388781529378379333666),(519,576491542320398374),(520,13577380165530571079783),(525,1080994218401956029),(526,139104597409992),(527,139103053766856),(529,14832697501),(546,3394610777814538117142),(547,1288079525166702614),(548,4464634545523806453830),(550,15705358563),(551,16242229475),(552,16242262243),(553,1139543212648267957),(555,224308023345251),(559,9298244509318241714380),(562,76171292834334579537576138),(573,9298194954321929101383),(577,1121528814205984944),(583,1878069771674411100),(585,9335156015712461103312),(586,623996742093032377856596467912),(594,9150666051479267508390),(599,70375052861465),(603,9298276032309361516649),(604,9298240006267967209642),(605,139104932995309),(608,1116991675178483832),(609,11677712430),(610,1139547611097432272),(611,13429788193594314162220),(614,1085484072456257681),(616,9298249001915302977622),(617,9298249016208954138736),(623,990912328639144093),(629,1508763056686776390),(632,1860045473935908875),(636,13355929156955920621615),(639,38690238458685343312314418),(643,184171352080398),(657,74959267578856266007511130),(663,9150566931049000927325),(665,136903896195275),(666,9335169527061367455956),(667,138554908754100),(676,9150675031733708955702),(679,1035945575932575905),(683,1914098568693375056),(689,28992077918),(693,11437499272096421175318),(696,14351864145614343323654),(697,8486466158039661658246),(698,14315123789751604543522),(699,14942159955973048975366),(700,15089733908562725388294),(701,15089887040847405711394),(702,14832820427),(703,9335151511563212128460),(704,3023169),(705,3514655),(706,3547451),(707,8671005660219488985293),(709,38690238436163498562830378),(710,3449113),(712,3416349),(713,3383583),(717,176475576090650),(718,76473561182725833756418252),(719,3187043),(721,990912328437547147),(723,623996742093032377856596476104),(726,14942313105852063088706),(727,427872754080202766),(728,111834973429824961750253650),(730,233649375363086),(732,3547439),(733,576490992228835350),(735,1661898639633449068),(736,31435871654542306642804758),(737,8671005660219757420744),(738,3547447),(739,70372704010266),(745,711649014735487006),(751,70376328331344),(752,837771247731761298),(753,15680308985535077670929),(754,1035908187906162790),(755,1089951383434608754),(757,4612231016111888195609),(759,1080944184179867760),(763,3514703),(765,8121122841),(768,129207314825421),(770,3449175),(772,13208413754460270772294),(774,13356465095208189386826),(775,1090000867430719627),(778,133604757094499),(779,1116972981198831736),(780,1544791853705740358),(784,1058466323251216591),(787,282281160218219458583758716934),(789,68727597850680),(790,1634877041063854184),(791,1364650067902414890),(793,3481963),(800,139104530301141),(801,114363102478407),(803,427872754617073686),(804,3416435),(805,3449203),(811,13758603409),(812,1121531013564825808),(816,9003105606939157643476),(822,1121528814205984976),(826,127006881423399),(828,10551947485558790660121),(830,626470506182420868841535291536),(843,684627416971264024),(857,16442662968),(868,1139540461519577144),(882,576529479364337744),(883,175930450829337),(886,927821796849270862),(888,963869287847886934),(890,981864992377716826),(892,76473708761179823231574216),(894,120960977158227),(896,990912328639324365),(897,1094492920239800467),(899,69521130771167260804972683),(901,1135006073687965820),(903,4746653365566915466453483746058440),(904,9298240006267967611082),(908,1040449725516660871),(981,136905372819688),(982,113813011112078),(983,3383655),(984,28455207006),(985,176474770718758),(986,76170222540319003232927839),(987,3547457),(988,3449209),(991,576527280542384183),(992,3088753),(993,1094503917638443206),(994,3383599),(995,1693419988130340967),(997,27717009502),(998,76171182131347190535807180),(1000,68727597850649),(1001,13245307242607689850936),(1003,3383611),(1005,25301090360),(1006,8121122872),(1007,3481959),(1008,37783396492999086157127754),(1009,576491541783461902),(1011,1058466873409683663),(1012,9150666051479267770566),(1013,14228791499),(1014,116562125701262),(1015,21475614776),(1017,3547423),(1018,76473745650166570851860680),(1019,3375232),(1020,2170465435547780508135207559380998),(1021,1048670),(1022,411102476350507556234101627801132148842538),(1023,2482304),(1024,70371898638350),(1026,576491541783461926),(1029,1360145915297783822),(1030,91280762353413126405472270),(1031,1396182408629731366),(1032,3023207),(1033,4722911480554212622392),(1034,4722911480554212614200),(1035,4612231016111888195640),(1036,72846340956976084891861126),(1037,27649900600),(1038,8590704696),(1042,576493191654948906),(1043,1139543212648366288),(1044,2809912),(1045,120960977207450),(1047,963850593868234838),(1049,3408000),(1051,3481935),(1052,70371898605582),(1053,138549069357086),(1054,2744623),(1055,1445725857519599708),(1056,119861130018911),(1057,3416379),(1058,576522881690370104),(1060,1134987379708313724),(1062,121510733422799),(1063,1040449725382910154),(1064,4243179011357148635158),(1065,139102113759385),(1066,16980353224),(1068,1139531116141191322),(1069,309519165923780306318905434126),(1070,116562259992776),(1071,1135024764445753439),(1072,117661569892447),(1074,3383607),(1075,1445686270402904086),(1076,1139547611231699122),(1077,94909679945352030904270907),(1078,1139531116476776608),(1079,2810143),(1080,3468379737509964496918),(1081,3383639),(1082,16980476117),(1083,1139547061408858332),(1084,299615645461923291738558291982),(1085,188569398591502),(1087,1117010367546572857),(1088,3416445),(1089,14315123807345938333762),(1090,1094504467595583658),(1091,1024094),(1092,3416411),(1094,136350046101534),(1095,9298280537558256320614),(1096,136353804197974),(1097,1135022013384884302),(1098,9187528005075795230806),(1100,2066283060076048728078),(1101,963865988372881454),(1102,62871780463815627174445190),(1106,132506990485703),(1107,927837191353917486),(1108,990912328639307915),(1109,1117012564959494239),(1110,13208413754460270542886),(1111,1117005967889727583),(1112,1117010365936238687),(1113,76171477315286115515269330),(1114,8929278060856559296542),(1115,1085495067505434797),(1116,1094504467595583690),(1117,16174882992),(1118,3481969),(1120,8634067138824910782668),(1121,3383659),(1122,1085496717980950733),(1123,1040445877024571527),(1124,1414189110826229786),(1125,3800457151938784780302),(1126,3039547),(1127,3383667),(1128,3039553),(1129,833263249520951440),(1132,37782916841616125547216970),(1133,35063091961346402097225750),(1134,1085481323139809415),(1135,576493191654948890),(1137,1040449725516931207),(1138,13873000952519625441336),(1139,13872528070710057934904),(1140,9298275992726473170974),(1141,3088755),(1143,481937390890770446),(1144,1711502557166149740),(1145,13651153631026661179442),(1146,427872203720302614),(1148,136349642858551),(1149,427874403951656986),(1150,9150422825756194070571),(1151,1058466873409495179),(1153,132505379938511),(1154,1711498159119638644),(1155,481917598875992078),(1156,129207784136843),(1157,1058466322848465038),(1158,129207784038539),(1159,309521584070567438007828676663),(1160,175930451370039),(1161,13872496541113814605880),(1162,1139543212648317098),(1163,427872204525608982),(1164,427874403951722522),(1166,4243179011357148635162),(1167,510087515479367775317572116506),(1168,1139544862318485724),(1170,1139531116342493384),(1171,136355885498548),(1172,14228791503),(1173,2974011),(1174,139104060407989),(1175,1414193508872806426),(1176,199565320208410),(1177,3984978645767281827866),(1178,3416427),(1179,1103514963975757970),(1180,1414162722278776874),(1181,13355960682153647882282),(1182,1085497268072218825),(1183,1693488158656634936),(1185,139104396075209),(1186,8929215044004330766538),(1187,1058466323049865370),(1189,968389382498779286),(1190,1094495120404332698),(1192,1896072624640639014),(1193,14832853192),(1194,132505044336775),(1195,14832722120),(1196,936862535503962271),(1197,9150670557827942711496),(1199,1761484),(1200,968389382498336903),(1201,120960239001757),(1202,2040012),(1203,1116994424494465176),(1204,121510196502728),(1205,851282596168302748),(1208,132505044336838),(1210,8966176092743230144716),(1211,381132867843024945416319464148066944294922),(1212,16616688732438838669006218255830958086),(1213,1117012568180719711),(1214,16174973137),(1215,981897980679020598),(1216,981897978665754648),(1217,136353804820632),(1218,119861130412127),(1219,14765596832),(1220,139102919401632),(1222,1053959974374162527),(1223,963883579619401744),(1224,963883581632667694),(1225,1080981572138434655),(1226,1090000317138518221),(1230,981902376712265752),(1231,114852565058373787126030365),(1233,117661570228358),(1234,7637843847213575487627),(1235,132505916833952),(1236,1094498968963555482),(1237,1058466322915647686),(1238,139104597270716),(1239,9298244509316631068873),(1240,120410617782426),(1241,1288077324264357913),(1242,1094498968359362743),(1243,3514711),(1246,127007620407462),(1247,8634067138824709456076),(1248,21475860536),(1249,9298244509318241820880),(1250,9298276039463033012434),(1251,13356005721448725102666),(1253,1121528813870252208),(1255,1671321),(1257,10551960980964509982742),(1258,1040449725517127830),(1259,62871780463815627778539664),(1260,114363102093451),(1261,1139539913509281994),(1262,134156727762995),(1264,213862662848611),(1267,132505916858528),(1268,25569525854),(1269,9298244509318174605513),(1270,599233709292125307270466224332),(1271,8486466158589753508040),(1272,13577380161131920351249),(1273,8560329705972183711912),(1274,1139544862318362829),(1275,1085496717980852429),(1276,1121523315976364201),(1277,29059162168),(1278,1121528814004502732),(1279,114363102478471),(1280,1121529913046130869),(1281,1121523315976560841),(1284,1414180314733166623),(1285,1044962122311319758),(1287,1094495670428213395),(1289,120410281820243),(1290,797232803033186448),(1291,9335174031210750632136),(1292,1135039612953878729),(1293,819754100241686674),(1294,10551960978765486702617),(1295,130306826453197),(1296,986403230916870298),(1297,76473745663681218024734920),(1298,76473745663681217957617864),(1299,623994928667413969166757707983),(1300,73148683047312037466726602),(1301,1035945575999725770),(1302,129207314849999),(1303,73148129640483477639520461),(1304,1058462474557808840),(1305,8670987639222433071242),(1306,13208765036330985783399),(1307,9335169527061300281544),(1308,936862535503929483),(1310,114363101986891),(1312,1612398074985767010),(1315,9298244509318241714379),(1316,1058460275534569670),(1317,76171514199766512648708300),(1318,139104060276936),(1319,139104396075212),(1320,70730204196260227071967433),(1321,8634058129426297249993),(1322,133604757094517),(1323,1117024664487215302),(1325,9335169527061703000269),(1326,1099011913835307155),(1327,936862535436583047),(1332,16980582621),(1333,139104932724896),(1334,1139547610761994460),(1335,9335174030110165172429),(1336,16711819471),(1339,1116992766971658265),(1340,1094503917571096746),(1342,16309305557),(1344,1139544860908757171),(1345,8929282598548832698575),(1346,120960977551507),(1347,936862535235526815),(1349,1085497266528559277),(1350,1040448076048335047),(1351,1139531116342476954),(1352,120410617741466),(1353,623996742093032377856596476107),(1354,797222905616375946),(1355,1085497266528444559),(1356,13651113095330338922551),(1357,1085481323207401670),(1359,4243179011357081280534),(1360,8966135548799832473746),(1361,1094498968963571893),(1362,986406529988247702),(1363,1360145915297783846),(1364,968391031765778567),(1365,1040445877024710791),(1366,427889797047304217),(1368,1040455773166624934),(1369,1612398074918617126),(1370,13651113095330943262802),(1372,11437499272096421175334),(1373,4722848400469125357606),(1375,72544183090869442272026638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1093446,get4 s1093446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1093446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b435484b50d4d 0x22042aa84b309de 0x200414881930bae 0xd0434c82dd00ba) (w 0x102c03d8959067a 0x105420982a90ac2 0x10cc34a84170d5e 0x1ee20a895f0d42)) (q (w 0x92c03d83d31339 0xf4442a417980f6 0x26740bc86af0497 0x15842ef407b80f6) (w 0xf4c356847702f3 0xd6c42686a9133a 0xf9c352807b068e 0x10c40d586a080f7))) (q (q (w 0x1ee03d89810d3e 0xf9e0078009028d 0x15963af81690e51 0x202a2c7c0dd0d75) (w 0x152a2d0c19d0c5e 0x3ac2c745a98a4a 0x172621b85588b1f 0x1d922e8c2010e7d)) (q (w 0x2c435045dd80ca 0x5a42e040bb8176 0x44402080588b83 0x10bc3684059822a) (w 0x2cc3954111885a 0xcca05dc0bb0d36 0x1e4a08ac1d3107a 0x13d22efc73502d2)))) (q (q (q (w 0x24a44ec45e986be 0x159e2b387b08be7 0x7422fac0dd1439 0xf40d145f98326) (w 0x48a0d1c25b04ba 0x16d42cc45fd80ce 0x27042b4883e8b33 0x60e2b481828b6b)) (q (w 0x186e2b7856d0f41 0x259a312c4b509f1 0x3644b8462f82b6 0x18e643f828e81b3) (w 0x5c0d1814d027d 0x21942b582011572 0x134454c413f8fae 0xe4c07d414d8eea))) (q (q (w 0x191603688c68347 0x118232fc05d1479 0x18cc24e46438c86 0x199e0ad83828ccb) (w 0x19be03c8075105d 0x1ae03583010681 0x60a338c4850a95 0x21fc0c1467390c2)) (q (w 0x1eb41c385c28cef 0x101a340c8611082 0x5c40b946938832 0x1cac25786a082e3) (w 0x1dac34986b882e7 0x97c06d80eb01ba 0x79434085630b0a 0x143428784a70896))))) (q (q (q (q (w 0x1dc40c986d30ad2 0x12be1f286a0894f 0x19dc3e585d50dce 0x2622b1c5690e56) (w 0x21041d882ff03ca 0x1dc4253856310c2 0x158e2b48638894f 0x175437386a107ca)) (q (w 0x1dd4100825b0fae 0x64c253872b0ad2 0x18e606e86b8894f 0x225424181c10699) (w 0x159a241c45b0ee6 0xd0a2b3c4b50cca 0xd6c27a866588d2 0x231c028882e8cef))) (q (q (w 0xe1c0f289290682 0x1a4e43088410726 0x1dcc11a867110fd 0x64c34985670306) (w 0x159e24c844d0882 0x143a34cc1db0905 0x1cec253850d0ace 0x101c205829c8acf)) (q (w 0x2c028804d072a 0x14441c1815b036a 0x162a0dac54d05de 0x79433b8773096a) (w 0x11340c1886103b6 0x15a443f81b50882 0x159c28984990326 0x9a20dac73b094e)))) (q (q (q (w 0x15a43e5866303b6 0x210411b8a4a84d3 0x15344be826910c2 0x27fc0f2857284d3) (w 0x127c43082eb1252 0x154433188c30f96 0x15a41348773096a 0x1852134c4990326)) (q (w 0x230c3e5849d0d26 0x1a6425a85510cc6 0x15340da852704d2 0x129c24c81930ad2) (w 0x6d62b385130e76 0x1dcc0ed884d09e5 0x12cc25a83710802 0x1404430884105d6))) (q (q (w 0x110c1ac84a1093a 0x172c32585cd0c66 0x11b20edc19304b6 0x1dbc44a848303b2) (w 0x4dc02680fe83b3 0xbac1278407150a 0x127c20588611082 0x18cc25a820906b2)) (q (w 0x96c3eb86630b9a 0x762134c73b0326 0x9a424c854d03b6 0x175437386a10ac6) (w 0x1144100825b0fae 0x129c24c81b50eea 0x1cec2b4872b0326 0x256c4528342836b)))))) (q (q (q (q (q (w 0xa9406c41d9952e 0x19aa06cc35b13de 0x144c0edc55113f6 0x112c259850d04d3) (w 0x3621acc569110a 0xd6c2c381d90946 0x129e430881c8907 0xd6428685690906)) (q (w 0x154442089e88ac7 0x76425884b305fe 0x129c2b4835b0906 0xd642b185130ad2) (w 0xd6633384b883b3 0x1a02241c079105d 0x210417f83930cde 0xcec52a84a790c2))) (q (q (w 0x210417f84ad0966 0x1dbc23b818310c2 0x7643b983590896 0x15a42a6877710fe) (w 0x143c253818283b3 0x129e11d84ae86b3 0x149c33983e10b85 0xd663b884a706b2)) (q (w 0x280c33188610f95 0xbbc28982a90aa2 0x112c2598025020a 0x1cac0ec8359110a) (w 0x2ae20ecc7710ad2 0x16ac09f43598b8a 0x2e401e85770b4a 0x15ac12d825d002e)))) (q (q (q (w 0x80443287d7044a 0x11741ac866a802f 0x134419d85510086 0x15a42a6877710fe) (w 0x97201ec72b0eea 0x1f5c3e5856b0232 0x1dd4100856910ca 0x2102021c5691036)) (q (w 0x1a8205cc86105fe 0xf4021823b07be 0x113c08284ab0966 0xf6369872b0ede) (w 0x1bbc3a580171035 0x1cac3ba86d30ad2 0x466253887e802f 0x1dc401e845b002e))) (q (q (w 0x5e0e781d90e56 0xd6c2778a970cc9 0x1fb41808482807b 0x8dc15482db1456) (w 0xbbc1c98929027f 0x113443088410a22 0x4642b4881d0932 0x17cc41741d98e56)) (q (w 0xbcc4aa84070677 0xe1c1c982a9082a 0x144c482803c86b3 0x22041ac850f0a22) (w 0x153450c828f0bae 0x27fc19d403d8ad2 0x824175840b080e 0x175c4618881138e))))) (q (q (q (q (w 0xe4c14789290baa 0x14342878441070e 0x1dcc25a82690ad2 0x60c4308841007a) (w 0x76408c84990ad2 0x10a00bc0170e56 0xf639586d30232 0xf2021c62b0ee9)) (q (w 0xa1c39d81b5002e 0x14441778394802f 0x6d61a88236807b 0x7661538415145d) (w 0x1cac35080bb0b75 0xbbe2b485c684d3 0x36c07581a50ed5 0x4dc13441a585de))) (q (q (w 0x1f5c12e80dd0d72 0x5c0fc82910baa 0xbbe39d86d30ad2 0x171a134c56904d1) (w 0x694369433b81ba 0xd661f2887e834b 0x9743eb85d5051e 0x7e40d286b901ba)) (q (w 0x1cec3698569002e 0x5c0fc826905de 0x1bc200bc2870da6 0x23920d2c27704f2) (w 0x126c3b842698a26 0x12cc22082eb0946 0x3ac203876a85df 0xc7c4e7439581b6)))) (q (q (q (w 0x156409b843f08bb 0x210409b80bc8907 0xa3c2ea87cb10c2 0x120c29287770ada) (w 0xf7c267844c8907 0x21a42d483ef091a 0x694241823510fe 0x1acc3bb41a58852)) (q (w 0x15741efc52510fe 0x5c3bc81a50852 0x14341778558834b 0x43405e886085df) (w 0x1dac1ca8407023e 0x1dda1cac6d3088e 0xbbc28985250a82 0x164c46187b9072a))) (q (q (w 0x2ec37385d50bb2 0x1b4c39586a10476 0x1dcc25d83ee872b 0xe542b6856f0eee) (w 0x4040f387ec872b 0x283c09f83e905b6 0x5cc43088411252 0x149429587770ada)) (q (w 0x5c3bc83950aba 0x1de40d284290e76 0x17cc07f413f802e 0x21041c98387080e) (w 0x230c17787cb10c2 0x143c43f828f0baa 0x15b400b8779027e 0x1de41ef83e50eee))))))) (q (q (q (q (q (q (w 0xf8c42a4173802e 0x5ce00b877902e6 0x4f405e81a9087d 0xc2c480690106) (w 0x5412f81ff0076 0x210421a89170c8e 0x1f5c50e811d10c2 0x1d2c14585d50b26)) (q (w 0x1a8411d80dd0dde 0xe0e786d30d72 0xfdc18780a704ad 0x2224084810700aa) (w 0x111c22285950b22 0x105c16a876b1082 0x2ec001840b10aa 0x1ae406e81730d42))) (q (q (w 0x1cec3b684f7027e 0x1b4c00b87790e56 0x15b41f287768007 0x214c43087fb00d3) (w 0xe741784083826e 0x5c0418778817b 0x80419d86d28107 0x1a4083c72b0eea)) (q (w 0x1cec00180830d72 0x37443f88de8213 0x15740e5896a823b 0x41c08e852507de) (w 0x1b4c3bc80830d72 0x1cec00b810903f2 0xc3ba406980d2 0x1cac39d81f90402)))) (q (q (q (w 0x2ec433828a8007 0x1cac350823b0da6 0x37409085f48107 0x1a404141078d72) (w 0x3742cd40698006 0x4261ac828a8107 0x42208ec4171081 0x1b4c21486b90106)) (q (w 0x1a8421481068107 0xc034811d0106 0x5c3bc872b0e76 0xd8a001c2870da6) (w 0x157200bc43f07ba 0x210c49740698a4a 0x41e44387788107 0x221401284b311e1))) (q (q (w 0x48600182888213 0x2a3209fcaa70ee1 0x112c4fb817d14fa 0x1ddc43f804282e7) (w 0x50c0b241a58ef2 0x15c42bb85750c3a 0x8a40cd81950026 0x1f1443287af03a2)) (q (w 0x175410081fb03fe 0x15a44e0840f04a6 0xd6c555425782d2 0x25d20b9c1a502e6) (w 0x15e20d2c44b118a 0x59c048861f0336 0x15ac49782b904b6 0x1dd40a682011572))))) (q (q (q (q (w 0x26120a6c6ef0e96 0x1dbc0c18173034a 0x21943eb88cf029a 0x48412b89c10baa) (w 0x12643a5876d0dde 0x1c543bc877710fe 0x48639d872b0006 0x7e425281590705)) (q (w 0x5ce0e8825b02be 0x55c273847513e5 0x64c44284b90966 0x112c090877302e6) (w 0x1f5c46788bd029a 0x176c3b787c510ca 0x12644e082570baa 0x1cac377876d0e96))) (q (q (w 0xc3bc85690e2a 0x48643f87770e76 0xaa20a6c7b31381 0x5ce27988bb0642) (w 0x6743bc81690299 0x57427c41a58ee2 0x15dc2ba861d097a 0x24e410081ff0ae2)) (q (w 0x1f5c46184f104b6 0x5342ea816702c2 0x69412bc19d1382 0x1d2c43f81210ee2) (w 0x1c5439586ef0eda 0x48639d80030ef2 0x11f40b7c32f02dd 0x17b40a1846308ce)))) (q (q (q (w 0x15dc2bc85750c3a 0x1ebc11480130ae2 0x8040fd81ff10ca 0x94c2ea819b032a) (w 0x60c4e0814d081e 0x1d2c25381690ad2 0x12643bc86ef0eda 0x60e24287aa8287)) (q (w 0x6dc294848d0de1 0x112c0a7802508da 0x8040ff87750aee 0xe40af816702c2) (w 0x53412d893904be 0x1bbc3b6874b0fc6 0x17543eb85690e56 0x112c08440259382))) (q (q (w 0xae428d84fc8213 0x15e42bb861f029e 0x15ac0b381610122 0x1dd449782011572) (w 0x64c0cd81950212 0x1f5c4678881004a 0x27042ea85d710ca 0x1cac377876d0e96)) (q (w 0x129c3b784990ad2 0x963bc872b0286 0x95a084c4a70299 0x6740848169094e) (w 0x1d2c09080250ee2 0x1c5439586ef0eda 0x9639d87790006 0x66c0b3816112f1)))))) (q (q (q (q (q (w 0x115c0b24109832a 0x4860ff89790af2 0x50e21f842712c9 0x4fa0a6c01303a9) (w 0x2f4280413f8896 0x167c32882b909fa 0x38a05ec5750af6 0x9a423640e38896)) (q (w 0x1dca0b2c44b0a1a 0x2454259847509ce 0x696225888508da 0x53c15c851909f9) (w 0x4c4bc41fb8c3a 0x95e26484f28027 0x1ebc090814d0451 0x66c0ca87c510ca))) (q (q (w 0x1d2c14688050baa 0x5a42b686ef0eda 0x8040b4856d1576 0x4860b4856d081e) (w 0x53609a836d087d 0x8a43b984810025 0x21943dc89150a7e 0x64c0cd81950a26)) (q (w 0x201428685d50bb2 0x1d2c225828d04a6 0x7e42b686ef0eda 0x1dc2009c2010eea) (w 0x1dbc2b680131576 0x943bb887f0242 0x1cec39580030e2a 0x15b43ed81648027)))) (q (q (q (w 0xfcc196829882cb 0x57427c84a1097e 0x15dc2bc861d0be2 0x13c43e5825f12f2) (w 0x1f8c2ea87d71186 0x5760ff8201051a 0x58408481650ee2 0x1dd4009815f02ce)) (q (w 0x1db43a581f90402 0x4843b7856d0dde 0xc38a877710fe 0x1dd2009c73b0e56) (w 0x6542bb81fb034a 0x96c04881930336 0x233c45e822704ba 0x17542ed88650fae))) (q (q (w 0x1db43a58771051a 0x57c090876f0dde 0x15b4207816102ce 0x4840ce88248243) (w 0x1ddc43f856d0026 0x1cac0018715004a 0x2ec36940138e76 0x5961d581728243)) (q (w 0x105c21f845d10ed 0x46608c872a82e7 0x574071c0e30ee1 0x5a40b381610ede) (w 0x1bbc3b6874b100a 0x17b40b7415d8e56 0x15e4231846708fa 0x4fc05a876f12f2))))) (q (q (q (q (w 0x65408482530452 0x21a4220815d0336 0x1db43a581f903fe 0x21943e2872b0dde) (w 0xa342ea87cb0f5e 0x674071876e816b 0x103c12d80e382d2 0x17543eb872b016a)) (q (w 0x172427740b5851a 0x113423184c908ea 0x1104292813f0ede 0x259426a87fc827f) (w 0x4fc08483db12fa 0x1db43a581f910d2 0x892084c7730dde 0x1ebc084825b01c6))) (q (q (w 0x17543e288650fae 0x1a8405a856f0516 0x1cac39d811907ca 0xc38a8013004a) (w 0x14741f8837a816b 0x17fc15c84fd0a02 0x15dc2bc80bd0c3a 0x2440ce819b032a)) (q (w 0x1f2c2b5892f04b6 0x58443287d7119e 0x103c2ea816902ce 0x1dc2048c201051a) (w 0x5a40ce876f0306 0x21943eb8ab904b6 0x15bc3b9828b0baa 0x1bbc3b6874b0122)))) (q (q (q (w 0x80438a853b0a9a 0x2d43ba84a70e56 0x94001872b0e76 0x1341a240038026) (w 0x71c2564013921a 0x13644fe4025837a 0x1332026c4f309ea 0x96a026c04d06ca)) (q (w 0x1843424091833a 0xdac27a40b59016 0xa1436940bd890e 0xc141871481c7) (w 0xd1c3d786428213 0x11040df82b30baa 0x3643b987cd08ee 0x3663bc876f036a))) (q (q (w 0x112c53c80131465 0x2e4430884101b2 0x73c3bb8003050a 0x38a009c1070212) (w 0x67440083350236 0x15a400180130ee2 0x41c084873b0ef2 0x36614288408027)) (q (w 0x10c12289cf0d41 0xa14430884103b2 0x1ddc08380130006 0x6d44b240138ef2) (w 0x28040e086f08087 0x112c53c88b913f2 0x2184420804305fa 0x4c08382850172)))))))) (q (q (q (q (q (q (q (w 0x4e405a40138006 0x37435c84191056 0x1f143eb825f01b6 0xa0c00140b5833a) (w 0x97c08d880a81bb 0x17543e287d70213 0x6fc3698771033a 0x37438a82850ef2)) (q (w 0xc39d8013020e 0x41e2b682908027 0x1ddc2b687cb0baa 0x1a141aa89648233) (w 0x17403380610eb2 0x1b4c141821d0e2a 0x164c001873b050a 0x6743eb8a0880c3))) (q (q (w 0x1dc406e871501c6 0xc39d876b00c2 0x133c4b240618232 0x4fe20b83ef0237) (w 0x4fc0aec99512c9 0x4fc05a8770827f 0xa1436982830e2a 0x464009873b00c2)) (q (w 0x109453640618006 0x1dcc26489650f56 0x4fe00982910ade 0x28d20b0c0610fed) (w 0x13bc1a1876f08ea 0x19c06487590cda 0x1f7c2c1821d00ba 0x3ac12f85cd0b9e)))) (q (q (q (w 0x24f2064c19d022e 0xa8420e844d06ce 0x32407141678a4a 0x1c543b587710e76) (w 0xc25d81670eea 0x4c09f856f0ee6 0x1842ea80dd02c2 0x25f432c40618232)) (q (w 0x1dcc25d85590a62 0x18420b81610ade 0xa030c0130232 0x14d2064c06101b2) (w 0xec43f384a90a06 0x38e43085590172 0x38c3b8819d0211 0x1f143eb82850da6))) (q (q (w 0x32420b82910baa 0xc39d80dd0e2a 0x38e03085610026 0x42631a87b7060d) (w 0x4662088581020d 0x230c405865f093d 0x67408385d50f8a 0xa14430835b027f)) (q (w 0x1ddc03080030e76 0x1dc406e87150966 0x58607180130992 0x133c4d58a2d1519) (w 0x13a41a3813f0ee2 0x1dbc08385db117a 0x1842b0873b0232 0x32407184b30eee))))) (q (q (q (q (w 0x1c540b087730026 0xa1443040dd81ba 0x18400180dd01c7 0x41e0ec896481bb) (w 0x46608d841707de 0x4643b880b50fed 0x1b4c43082830e2a 0x158406e80c9050a)) (q (w 0xc39d801300c2 0x5e09d80168027 0x20aa030c0651001 0x1b1205ac13101de) (w 0x74a064c6c10a2a 0x12242f440dd80ca 0x23e453b869a81df 0x2ec05b86948233))) (q (q (w 0x2cc2fe411b8766 0x3600683e6827f 0x12a20b0c5250cc1 0x21bc10641679462) (w 0x7bc0f8820682df 0x6562b886368307 0xa6c3a683490ea1 0x1d6c07486b68337)) (q (w 0x116422a853c834b 0x1400381028383 0x7ee47e879a8207 0xa7a077c1f101dd) (w 0x19b20ffc27904ee 0x3c01e421d89aa 0x7243c2400f840e 0xf63a2879b0d86)))) (q (q (q (w 0x7263a0819d0f2d 0x94e39c80670d9d 0x1a1a12dc6390e75 0x754134c75b00ca) (w 0xa3617f8a3284f3 0x52a037c90d00dd 0x295a14cc0c50196 0x6743ce429b858a)) (q (w 0xb143f6429f8e8e 0xace23b875e8543 0x213c279831906ed 0x275c55842b9858a) (w 0xbbe25a83b885ab 0xbc634780650ecd 0x16a187c5dd0d19 0x4b400f405b839a))) (q (q (w 0x46e110811a803f 0xa4a096c27503fd 0x10842ce41cd8ade 0x4fe218813e83ff) (w 0x7a110c56f1029 0x14ac0ff401f812e 0x7fe2b68910812f 0x1320bac42b02e9)) (q (w 0xe843e3404d83de 0x69a196c7630ebe 0x69e20f855d14b6 0x1b12197c0b313a5) (w 0x103435a433b81d2 0x105c43b43458e7a 0x8fc3e087c68693 0x1b7419786be86ab)))))) (q (q (q (q (q (w 0x18c16f432f8d52 0x1a44357876908f6 0x1d021acc7790dc6 0x14f2197c773065e) (w 0x27c431f83658f72 0x145c14b436b88ee 0xe56300895e86f7 0xe34200439d871a)) (q (w 0xf7e206875a8773 0xb56162835b05a9 0x163a1f3c80d0db5 0x1b421f8c0db151e) (w 0x1b8436c867b06d6 0x105c3f3436b8dba 0x103e0a384b887ef 0x1a5c208c245011d))) (q (q (w 0xb02213c5e50bde 0x1442160c6fb0ea2 0x15ca105c20b0726 0x14451c442985fe) (w 0x10ae37c82a880a3 0xcf4151831912b5 0xd4c215444586ee 0x24ec3ce4353854e)) (q (w 0x11563ca87a7053e 0xcf210dc21b1501 0x1ebc55944579206 0x13c023857288bb) (w 0x27404f851088fb 0x1ae1af806a813f 0xc0403a894d0ae5 0x10c448c873886bf)))) (q (q (q (w 0x12361c389288907 0x1b6c17f87e713fe 0x1a442f8335033a 0x93a083c419020e) (w 0x226c20c8107021a 0x41e06d86cf0716 0xa1408384330025 0x41e13e80e30506)) (q (w 0x41a19ac2850715 0xa14081410787a6 0x1dc2081c10704fa 0x101a083c6db0866) (w 0x63c3b944a38a66 0x63e219825b0e76 0x10e142804310c1 0x96e17f8a211355))) (q (q (w 0x158431284b50c59 0x47442c87f4894b 0x96c08384a50dc6 0x110421986dd030e) (w 0x4c23a848b090a 0x5ec164847108e6 0xa0c44d81030086 0xf4c13e828510c2)) (q (w 0x10d43ad404381b2 0xa14081c1110daa 0x10e1e980428223 0x1a5212dc4830025) (w 0x120e21981370116 0x122e21f8a7d1251 0x15841c581f71065 0x273c183869483ef))))) (q (q (q (q (w 0xaa2183c6350f6e 0xe2a253c92914be 0x104c4d4848b0906 0xd2420d81a88917) (w 0x1b8c0fb8483087e 0x122c36f88b5094a 0x1b6423b84a70826 0x22c4430844d036a)) (q (w 0x6a621986dd020e 0x24a425280970dc5 0x1104228847506a2 0xb242398471118e) (w 0x10c36e81a902f6 0x61c141889b10c2 0xa1408380130866 0x12cc183849e8353))) (q (q (w 0xbac17988c712b6 0x6a44aa835b11ba 0x67402188b110c2 0xa14141889b020e) (w 0x6a60098433030e 0x6a402e87ff07cd 0x10cc14282830ac2 0x28b449441a98026)) (q (w 0x6a417f89ff03ef 0x1a520d4c28510c2 0xc1e219808b139e 0xcd20d4c27d0351) (w 0x287c2af886d021a 0x257c4a985390612 0x25844da83cb07a2 0x141c68aa30146)))) (q (q (q (w 0x28e0d480cb0086 0xaa4184c2f313fd 0x32c1e88aa91252 0xd543b143358352) (w 0x15841b584350ebe 0x4344d68513115e 0x10fc203838b0272 0x14d4259831f0632)) (q (w 0x105c19a895f054e 0x113405181a90086 0x1b7420886948693 0x1da425a835486d7) (w 0x10d43b087630742 0x10d43af435586d6 0xf541aa43e78db2 0xcd41f38043115e))) (q (q (w 0x113405181a90692 0x1b7421a8762866b 0xa1413e83348693 0xd56179895e866b) (w 0x1e6220dc1a912aa 0x15041298515033a 0x1ee40e881d508aa 0x17542ec87c51186)) (q (w 0x94e2b082eb0526 0xe2c09c80ed0b5d 0x10544d38253080e 0x10d434f4253854e) (w 0x3cc08944558d2a 0x8cc0ac821081e7 0x1c01480d7006a 0x57c12940d78196))))))) (q (q (q (q (q (q (w 0xe2c09c807f01ae 0x287c20382450786 0x229c13e895b092a 0x269c1b082a3115e) (w 0x10c22680a314b6 0x105415383d508aa 0xcd420d81a912be 0x1e6418788ee8147)) (q (w 0x18ac39240d78e86 0xa1405142538e42 0x114423940a38506 0x5ec47182cb071a) (w 0xf5a051c1a90146 0x113c4af81e305f2 0xcd60d480a3073a 0xcd21ebc92913fd))) (q (q (w 0xf6219ac28304fa 0xcb42a081d500ca 0x1ee42ea87c504a6 0xcb62b082930bb2) (w 0x564119827d0421 0x6ca108c4970322 0xa0c27984ad004a 0x844011897d04fa)) (q (w 0xe041e8895f05f2 0x5ec47182cb08e2 0x32c051839d066a 0x10c00380050352) (w 0x8e2b08036800b 0x1b62012c00501b1 0x1b8a051c77d085e 0x1a8a0d4c787085e)))) (q (q (q (w 0xdac21787810822 0x1405180431156 0x1d7a0d9c02507aa 0x6ca108c77d085a) (w 0x133c20e41b3850a 0x10b43b143358546 0xb1c222436b8f02 0x120e21686868837)) (q (w 0x257c1b0841b0221 0x6cc01280050086 0xe8421680be8837 0x122e46888f2817f) (w 0xb1c1ad8a4912bd 0x9400282850206 0x8ca0d9c1b30836 0x2ac428484710322))) (q (q (w 0xb2c0bd80cb0222 0x1c00283cb0732 0x64601281b311c6 0x25f432288d30571) (w 0xa1431781030896 0x11cc28482830466 0xf541e583990322 0x6cc0bd88e30596)) (q (w 0x10c00280250196 0x11f41af4005800e 0x24a4042833e804b 0x22a42038387008e) (w 0x216c42f40438602 0x15cc205841700ba 0x1b742e983010086 0x4c44d8433030e))))) (q (q (q (q (w 0x14083827d0506 0x38c142844d0416 0x7c1c989468087 0x4c14684330296) (w 0x7e002827d0506 0x6d400289cf0199 0x10a400f800b00e6 0x28aa00fc043000a)) (q (w 0xa340a58a85109a 0xa0c17f800504fa 0x8d42da40858086 0x217c0ab81810466) (w 0x102c20b84b309c2 0x102420384ad0a12 0x1cc23e806f0092 0x6d400f808500ea))) (q (q (w 0x10c002842905fe 0x8c4288401f81c6 0x10544544043871a 0x14021894b0292) (w 0x10e1c685110416 0x1262e984350dd9 0x1444021823105a1 0x1da2021c38d000a)) (q (w 0x1132037c6e3086a 0x7c1c68043072a 0x174c21786f4803f 0x1e0421786dc810b) (w 0x1c5c21786ca8197 0xf2c04d89c4819b 0xf4c4e2409b87a6 0x1a8c217869482af)))) (q (q (q (w 0x6061e1833c82f7 0x22ac0c8c41102f5 0x28c06583d307aa 0x7e142801f01b2) (w 0x1b6436f87e10db9 0x6ce3f0877481b3 0x6d641784330ba5 0x8d63b784330db1)) (q (w 0xa363b984330db9 0x194c1da88cf1569 0x22d447487c70892 0xb1e45884330dbe) (w 0x21840ec83071161 0x9f400989651082 0x210400f886103b2 0x15fa183c28d046a))) (q (q (w 0x76408e88a9126e 0x476005884110c2 0x3f600580fd0569 0x109a15ac2c7020d) (w 0x30600286170182 0x1574429813704f5 0x8cc493827d04aa 0x514183801f0182)) (q (w 0x5440a9814902aa 0xf4c0028049082e 0xbcc4a540c1860e 0x3141c78a8505a2) (w 0xc1c00284170182 0x12cc12282208183 0xf441c2894a8443 0x22ac110853484ab)))))) (q (q (q (q (q (w 0xa9c06580a3003e 0x215412a83d502f6 0xc1c08180c507a2 0x14060808507a6) (w 0xd9433440c1860e 0x1544110c4770ac2 0x12d42b08515058f 0x1400885ef1092)) (q (w 0xd7c1e9861686bf 0x7c00285e70bca 0x9521afc0c1060e 0x6ac542436585e6) (w 0x3141c782d106ca 0xd7e183800506be 0xf540bd85eb0145 0xd9606583070352))) (q (q (w 0xe163bf842f0db5 0x3061af80c106ca 0xd7c06083d31155 0x51c25840c1860e) (w 0x1f320a3c04905fe 0xe3c30082d107ee 0x113c0028147018a 0x51e0608307003e)) (q (w 0xbd413e82831465 0x40c04280c504aa 0x113c00280c1028e 0x262042c307003e) (w 0x22a42038381008e 0x26620b8301008f 0xf144af8a1f10ed 0x104422a40c1882e)))) (q (q (q (w 0xd241f388af07aa 0x4bc18380850132 0x26604283070132 0x2141808047060d) (w 0x3164af8306808f 0x312097c2210661 0x1002023c047082a 0xf144af80c585f6)) (q (w 0x88621a8764828f 0x230c4e388b50886 0x158425a84e50c76 0x1b6c21a876084ab) (w 0x88611086de8663 0x100446783711569 0x95427282eb0c76 0x12d42b084770a2a))) (q (q (w 0xc1a12ac2210662 0x1f1a0a3c085028e 0x22bc28a8ab511d6 0xb441b8835f87a6) (w 0xd241838005028e 0x7c110809900de 0x11e02383e70662 0x11a097c515025d)) (q (w 0x101a023c3070356 0x7c182844f1212 0x2643888085008e 0x7c2278047060a) (w 0xf540c8401f810a 0x22ac18380cb0146 0x204411f401f803e 0x10bc36f4047915a))))) (q (q (q (q (w 0xf4c00f40858f06 0xd444af401f860e 0x51e131879a8133 0x56c0e589271359) (w 0x13720c8c41710ee 0x105c43b81911506 0x3d41c441cb83b2 0xb4607b85a2847f)) (q (w 0xc163bb84310ecd 0xc1e3ca862b0f21 0x28aa00fc285003d 0xd6c00281b50602) (w 0x13e21b2c841003e 0x61c34a88b50212 0x9f444d80130866 0x21dc25981070506))) (q (q (w 0x293c458844d0416 0x8d420b8965139e 0x210400f835b046e 0x2e4549436586ca) (w 0xd6c11b89650a9e 0x7c1b283899082 0x254c05c89ae871f 0xd6c11b843f1456)) (q (w 0x7c1b2838f1082 0xf2c1e8842a846f 0x10021b2c35b07a6 0x12541c7c9710786) (w 0xd6c1e983d10872 0x10e41c7439586ca 0xe3e00f839505fe 0xd6c1c781ab087d)))) (q (q (q (w 0x7a1c7c01f046e 0x2121cac23706ca 0x11141e181570c56 0x256c12284cb089a) (w 0xf444af88ab02f6 0xd6c1e983d50796 0xc842d343998352 0xaee22282bb12b6)) (q (w 0x7c1c783950731 0x44c09e4237846e 0x12541728a46871f 0x7ca1caca2b05fe) (w 0xa1411b4399835a 0x8ae07b822a846f 0x1ba071c23701c5 0x22bc1dac2210fa2))) (q (q (w 0x113402183d508aa 0x132c07182370206 0xf444af842b12b6 0x38c00f83d30796) (w 0x1ce4216873c8087 0x1e1c2168768846f 0x2fe05f87dc87ef 0x38a021c2850085)) (q (w 0x7c021836112be 0x1b7c3e88694803f 0x101a021c0130866 0x24c2071c30113b2) (w 0x110420284a101b6 0x41c0ce820b0726 0x2a14175801f003a 0x72c42f401d9082))))))))) (q (q (q (q (q (q (q (q (w 0xbcc4e7801d0086 0x61c07181b5150a 0xa0c009889b0866 0x218413e80051162) (w 0x2a140da441b9082 0x106c4b282f301c6 0x106e4308841000a 0x226c0c785a1030d)) (q (w 0xa3425a827d0506 0xd0c08382eb00ba 0xaa415e89ab067a 0x1054209841910be) (w 0x210420d840b082e 0x127a0c7c01f10c2 0x217c43b84b30212 0x273c0ce80430d2a))) (q (q (w 0x2e4179801d020e 0x10cc542818705d6 0x38c009889b036a 0x9f400288b10506) (w 0x1f200ec8611082 0xd04043828301c6 0x12144b2831909ea 0x1421f801d0cda)) (q (w 0x63c00f88611082 0xaf405c8a9a803b 0x105420982a91432 0x21040c7801d082e) (w 0x76142801f10c2 0x11440a582990e05 0x21c14282d48213 0x279c55881770572)))) (q (q (q (w 0xbcc52481090fd2 0xf4c1e8895f12ae 0x213c16283430096 0x61e00e801f000a) (w 0xe341e184510fd1 0x156428985fa831f 0x18344e24299943e 0x7342ea83b51186)) (q (w 0xa64037840105d6 0x22bc12283cb12be 0x61c00e83d508aa 0x1ce421a86ce839b) (w 0xcc40c781cc8573 0x741e88349003e 0x28dc1da41cd830e 0x11540e68601071a))) (q (q (w 0xf541e583d112be 0x7360c388af003a 0x732062c0c5137d 0xf4c142801d0356) (w 0x65c0a741cd803a 0xb563a487610b5a 0xed6216834b0d0d 0x10b4473851905a9)) (q (w 0x74413c830f0282 0x12040e0854103aa 0xdac2b0854308fe 0x1c4c21687168283) (w 0xb56241868284f3 0x4460c381cd0221 0x73635b842d0d75 0xc3e2b088390e49))))) (q (q (q (q (w 0x14541ea85fb08a9 0x4444af8a5b00de 0x88400e83d3115e 0x42220cc285030e) (w 0x3144e28a4708d2 0xe3430082990802 0xf2c4af84550832 0x741e988af07aa)) (q (w 0xa140818111003e 0x40c0d58005030e 0x7600e8187050a 0xd6c1b0895f10c1) (w 0xc7c43b40c5803a 0x1152084c3d312be 0xf4c1ea88af0fa2 0x61e110811190c2))) (q (q (w 0x61c14cc10900dd 0x257a0c3c861003a 0x61c1c68401062a 0x10dc0818861003a) (w 0x10cc3674187803a 0x2640c344198e76 0x12cc307441b803a 0x13a454284070296)) (q (w 0x41c45e80b90f9a 0x217c0df82630bb6 0x158420d8841051a 0xd440628347000a) (w 0x720dfc01d030e 0x12cc0b54427886e 0xce4542416b8ab2 0x1fd408e87e9036a)))) (q (q (q (w 0x7c062800508a2 0x740c3835106ae 0x109c0df841b1082 0x7c1d8816a803f) (w 0x106c420828d1252 0xd1c2b08427037e 0x7e00e8187018a 0x126c461863b03e9)) (q (w 0xbac25a820b0882 0x41c04b81b50f6a 0x188445484050802 0xa34494884d070e) (w 0xd4400f841b1082 0xd1c00280c5030e 0x1ca2002c285003a 0x7600286cd086a))) (q (q (w 0x88452d811100dd 0x7e43083d312be 0x115412083a50a81 0x12d400e886107aa) (w 0x14542b083490662 0x287a062c06f115e 0x7c0628535031e 0x257c1e883cb0442)) (q (w 0x295a00fc86107a6 0x233c27d8441118a 0xf0c28a85410ca6 0x28dc300806f06e2) (w 0xf2c1108561003e 0x1154120895f07a2 0x21841e988af07aa 0x1254200401f803a)))))) (q (q (q (q (q (w 0x194c4678ab506e2 0x296c03785150a82 0x9044af83d10ac2 0xf4c45783d508aa) (w 0x884198801d10c2 0x1d7414b40c587ce 0x1f8416b83290736 0xecc12a812f06be)) (q (w 0x182400d895f061a 0x244c32987af08c6 0x21841ea84550482 0xcc42218477003a) (w 0x11641bd41118442 0x139455a832b05ae 0xf2425983710936 0x44403780c10a6a))) (q (q (w 0x182423182ab0036 0x1ebc46188cf117a 0x11dc48986530cb6 0xcc422180c50692) (w 0xf2c1d982210ac2 0x1154120895f061a 0x21841e988af07aa 0x6e00f83e7003a)) (q (w 0x80415c826f0209 0x244c32988cf11e6 0x231403783710692 0x6c51b860103c6) (w 0x90400f83e7089e 0xf2c1e8895f08aa 0x22bc00e822107aa 0x76a00dc86107a6)))) (q (q (q (w 0x1ba00fc5150ac2 0x100443b837109fe 0x11543f5831f0482 0xf541e5895f115e) (w 0x884430856107a6 0x1c044df40c1803a 0x15042ab865a818b 0x22bc22a85150482)) (q (w 0x21842b083d307aa 0xd1c1108349003a 0x3141c0897d0662 0x218414c801b10c2) (w 0x3b40e941058036 0x6b432e88a70b72 0x12b415c85410326 0xc7c10085150482))) (q (q (w 0x1fac457845506c6 0xf541e5895f0182 0x884430856107a6 0x306082801b003a) (w 0x2702076c23d0039 0x41611e82010916 0x218400d80c10531 0x1b3411e890e8037)) (q (w 0x1002060c0050866 0x44600d83550302 0x1436684330e55 0x14542b08550823b) (w 0x60621986de82d7 0x6d41c486450279 0x22040b586aa830f 0x139c409863d0482))))) (q (q (q (q (w 0xb24010846f08ea 0x114408e8561118e 0x5ae083828d096a 0x5ac11a82b50365) (w 0x10c26f8187051a 0x259445889cf036a 0x444083885f03b2 0xbac00d88a9087e)) (q (w 0x30436f40438802 0x1400184190866 0x30407d80428183 0x7644b288b110be) (w 0x295a021c1110036 0x6ca0b5c2db13d6 0xe5406c828d0866 0xfa4175816b046a))) (q (q (w 0x273c02183a3128a 0x6c0ec89651162 0x444083845110be 0x6c05c8a288087) (w 0x9dc139838a81b3 0x121c2448009034e 0x231c164802108de 0x22d428988da8013)) (q (w 0x46c47c89ad0dbe 0xc20c810d0866 0x5ae08e80050716 0x26b403683ad094d) (w 0x5ac26f8265027a 0x11444e78009046a 0x10c0e5843f0322 0x4440ec896501b2)))) (q (q (q (w 0x16f2004c4050036 0x80412082270106 0x10cc08d86df0d2a 0x6d407d80030832) (w 0x1420280db0012 0x38c45889cf023a 0x6c08881d912ca 0x21c0f0889c8013)) (q (w 0x1c16d88bb0686 0x241d1839707d2 0x36402181cb087e 0x4440ec89cf12ca) (w 0x6c04c80098036 0x20e11e88448087 0xa3206cc5610b7d 0x14540c0411183ea))) (q (q (w 0x4420b5c85f09a2 0xd1c14684b501b2 0x217c00d800906b6 0x10c08388b102d6) (w 0xce407e81b481b3 0x11d404140fd8592 0x242c010856108e2 0x30447f80fd0296)) (q (w 0xd6c146811d068e 0x10c05c8a850012 0x364513844f0036 0x6c004835b1162) (w 0x24538804310be 0xd6c0e540838036 0x6c02180830012 0x24bc46685008183))))))) (q (q (q (q (q (q (w 0x242436f84410402 0xc20c80ff0866 0x99406d811d000a 0x2a142038371021a) (w 0x14c405c87e70aba 0x20c060824f0fea 0xd5c1a880431252 0x2600d800906b6)) (q (w 0xdcc18c81df09e5 0x6e4278ab10542 0x14366842f0e59 0x6c482895a8087) (w 0x9042a086551102 0xf541e583d102f6 0x40c42080050ac2 0x21445585150086))) (q (q (w 0x28a041c4510012 0x32c14d84b5058e 0x40c42085610106 0xe1404288ab0a2a) (w 0x33a041c4510012 0x233c3dc84630446 0x139431d863f0f5e 0x12d405184770886)) (q (w 0xd1c1ad80cb0536 0x15841c284510106 0x145402181031082 0x20e00480851156) (w 0x257a060c2f512bd 0x213c4ad80cf8996 0x213a06cc3d10182 0x11dc3df40fd8182)))) (q (q (q (w 0x36406580fd0146 0x10c08188410ac2 0x20c04288ab0a2a 0x2102041c0090352) (w 0x606004811192be 0x6020c3c23d0085 0x24081808306a2 0x20e004884107a6)) (q (w 0x6e228801b0535 0x28c1b280370195 0x15841e581870036 0x20c0818841000a) (w 0x21041e980091156 0x40c42080990012 0xf4451b40378012 0x20c01b83d30796))) (q (q (w 0x1c62004c0091082 0x27411380490156 0x1504289850f03f2 0x18d431885c50f72) (w 0xf5422a82410ac2 0xc0c1a44037803a 0x11541208037138e 0x100402782eb07aa)) (q (w 0x74004838d080a 0x287c4e28441089a 0x22bc03789bf054e 0xd54004838d0662) (w 0x76004838d0802 0x100400e83550189 0x47200ec009071a 0x230c24d4037847a))))) (q (q (q (q (w 0x29f42a184410ca6 0xbac52382a908ea 0x12cc2b08401143e 0xaa418481b48093) (w 0xc0c02483870726 0x38c01b81071432 0xa22024c00910c2 0x79c01081b50346)) (q (w 0xfa416d81010fda 0x2443080e3000a 0x171408d8226809f 0x7e413686350006) (w 0xeb4220850f0936 0xbcc4e7804f14fa 0x14202840105d6 0xdc08e88610012))) (q (q (w 0xc244e7406f9162 0xe1c1c9804f036a 0x12414684b500de 0x41c430800901c6) (w 0x12600e885f1162 0x8d41ca88170519 0x41c43080370092 0x12600e885f1162)) (q (w 0x38c54289ff0369 0x85c02c408390c2 0x9b407f820f02b6 0x24002850f013a) (w 0xebc1d6882b1152 0xd44494843d070e 0x2184004804906ba 0x17c0fa401d803a)))) (q (q (q (w 0x3b43594049868e 0x22bc4df8a1f0ab2 0xd54004838d003a 0x166004838d0802) (w 0xc0c1c384b300dd 0x22c401b8009009e 0x1be465889a80bf 0x22ec3f681e100ba)) (q (w 0x113453e82a905b6 0xbcc4e7805f046a 0x47443080090106 0x1644588037020e) (w 0x144404f8a1a80bf 0x226a04fc005080a 0xe4c0da807910f2 0x17411a844d013e))) (q (q (w 0xdc08e87ed009e 0x14b44e78301051a 0x25c15482db0afe 0x2184458808305e6) (w 0x74004805f00b2 0x17e08d8120809f 0xd6c1a880971251 0x164430804f012f)) (q (w 0x20a00ec009003a 0x741e988610a66 0x741e9886114e2 0x741ce8008803b) (w 0x1f9c2468082809f 0x7402788610172 0xc64181401d8012 0xf0c0ab404f909e)))))) (q (q (q (q (q (w 0x13c2268365088a 0x13e4af83cb07a6 0x8a41c880ab13a9 0x11c40af8021028a) (w 0x17143dc854308ea 0xb142b086350c62 0x6a435985588043 0xbdc2208021138e)) (q (w 0xa8452b82eb0632 0x24081884f058a 0x5ec120895f0796 0x21041e988ab07aa) (w 0x8600e80cb0086 0xf540bd82410045 0x10c42083d31156 0xe1401080a3003a))) (q (q (w 0x5ec120804f0196 0xf4c455804307aa 0x7408188410012 0x7442081030132) (w 0x11040f284b08013 0x1ebc0b48609019a 0x244c23b86530316 0xcf412080a30556)) (q (w 0x3040bd884f0682 0x22ac021856107aa 0xf4c00480d90196 0x2600e88410206) (w 0x40c00483510221 0x760d58009803a 0x217c20580370539 0x74004841702d6)))) (q (q (q (w 0xde00e80368043 0x105401089651161 0xe52010c01d0012 0x16616d89ab1432) (w 0xb744e283fd12e1 0x105c50c845f089a 0x1ba041c413082a 0x17440c823503c2)) (q (w 0xb41eb82bd05ba 0x47404182ff1356 0x10541548861109a 0xdc01080090826) (w 0x2362037c01d1162 0xbac1fe89c50882 0x213420582bd067a 0x104c20a82a910c2))) (q (q (w 0x1bc14684b50042 0x2420b801d10be 0x226c0b48046813f 0xaac15f81b5004a) (w 0x10541548861023a 0x8d401080090826 0xe4c19e801d051a 0x27c22689c507fa)) (q (w 0x217c2098107096a 0x2184004884d082e 0x1bc14688b10042 0x15842aa4025803a) (w 0x105c00e885f0816 0x297420440478012 0x12b402881b50726 0x14fc28980470966))))) (q (q (q (q (w 0x188c3d788810ca6 0xaac11a860908ee 0x26ac1eb84650882 0xa3401282ff0f9a) (w 0x105420b856100de 0x2184004884d0826 0x7445880370042 0x76004841512ca)) (q (w 0xaec427831706e5 0x2104004835b0043 0x28a012c01d0206 0x94065829b025e) (w 0x22ac205838508a2 0xf4442a81a9010a 0x7400488410206 0xc84427895a806f))) (q (q (w 0x59a023c95f062e 0x40c00482a70642 0x3f4227895f003a 0x210408183d1006e) (w 0xde0048437003a 0x9442a842514a1 0x7408188410012 0x244c2478654804b)) (q (w 0x1ec42782410146 0x40c20583d512ae 0xe1442088ab0086 0x21540d480250196) (w 0x2104529801d0012 0x2421b801d0206 0x27144b48710804b 0x10e4004405182da)))) (q (q (q (w 0x9043e9860880df 0x444126807b0556 0x10c420800907aa 0x28c00e81031156) (w 0x32c02884410896 0x2442a806f008e 0x40c01280371082 0x7442083d1003a)) (q (w 0x21041e98009086e 0x1f4434b4009803a 0x3dc29185e71092 0xfac004840301ea) (w 0x54c07a8aa4803b 0x291c279848903e6 0xf0c00e831905f6 0xf54002817d078e))) (q (q (w 0x1144004843f026a 0x2200ec95f14b6 0x91418140258252 0xde00287350d36) (w 0x4d406b82f103ad 0x10e3a2879b0012 0xdc47c83030e46 0x9420382810632)) (q (w 0x74165847302be 0x1144004843f07aa 0x23bc393401d92be 0x11e1838792806f) (w 0x1c32028c025080d 0xde002872f006e 0x10fc00e849500a1 0x24143895f14b6)))))))) (q (q (q (q (q (w 0x1c340328036803b 0x4d400287290cfe 0x15242fd40378012 0x1439b87350d36) (w 0x1be465830680a3 0x1be03788cb0f25 0x2160c780251549 0x179c42487e10bc9)) (q (w 0xbec2f786170022 0x5a4129401185d6 0x27e0048135065a 0x27c39185df0085) (w 0x1401b88f9008e 0xf5400480850502 0x10e26987dc806f 0xde0048287006d))) (q (q (w 0x21dc0948319080d 0xde4af8009006e 0x2a3c2018a570021 0x31c1e28125078e) (w 0x114400480370186 0x8c021401192be 0x10fc00e80108047 0xe340128a908023)) (q (w 0xc0a008c43f0022 0x10402b401d89aa 0x5041438278806f 0x1144186846d02be) (w 0x244c10885d50f8a 0x17643dc854308ea 0x2fc00e836b0fde 0x25ec2b0813512be)))) (q (q (q (w 0x14008897f11f2 0x76004843f07aa 0x9a440582810689 0x27042ea87c50012) (w 0xfa020c1cd081a 0x1dfc0208047850e 0xc0c2598555081a 0x27042eb88810012)) (q (w 0x1062b081cd07ee 0x27d202bc169101d 0x4d409880410d66 0xf7a020c009087e) (w 0x15842748555076a 0x21425a82c0810b 0x126a042c51f0a42 0xe7c1f6888313c2))) (q (q (w 0x6000837e813f 0xfcc07386270935 0x27c02a800100a6 0x1d24375875b0ec2) (w 0x107425984e9076a 0x11fc289808507ee 0x150c2a081c10902 0x1ee42c688bd1226)) (q (w 0x176c46185911102 0x1fbc2ea85d70bb2 0x7427b804106d6 0xb5447c895f061a) (w 0x25fc4bd81cd1302 0x10fc09881350022 0xf5400480050ac2 0xf642f185da8023))))) (q (q (q (q (w 0x15843ee828f0742 0x1060678302803b 0x2409481e312bd 0x156011830680a7) (w 0x14e0088053087d 0x2fc45983c30f85 0xf544c082410796 0x2164bd800512fe)) (q (w 0x11d42898211066a 0x1ee42a185411226 0x1041b587ef0bb2 0x9044af80110ac2) (w 0x144bf83d51302 0x842008c05312f6 0x150c4898475010a 0x15844e085d90f72))) (q (q (w 0x25fc1ea89810482 0x14e1fb897b000a 0x10402a408586d6 0x140d7872880ab) (w 0x28e216877e813f 0x2e62b0819b0e91 0x2fe16982090df5 0x2e405f830306d5)) (q (w 0x1f74290851f0642 0x102c2eb88810aaa 0x27042ec87b90a86 0x158442a83f712be) (w 0x1ec0d5897b0482 0x2e6008809f07aa 0x2e4029804106d5 0xf5403d897b0482)))) (q (q (q (w 0x4404f81ab10aa 0x10605187608023 0x4d43ee82ef0039 0x14641fc401d8012) (w 0x11fc2a088e709d2 0x21143dc88bd0902 0x1fbc1a585d90bb6 0x1d5c3c586910ed2)) (q (w 0x743d3879d0e12 0x2409a85610086 0x7e25a801e8087 0x14e1538387137d) (w 0x26144a982af0011 0x277412d40a38022 0x101408c80db01f2 0x28c0998387075a))) (q (w 0x254c0048005087e 0x245a05cc011130a 0x10c43b440bf816e 0x28c15388c08187) (w 0x28e008898512a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,381132867843024945417094249919360106897415),(1,117660227911766),(2,1499231),(4,1294431),(6,98967590625448),(7,73450582451812417672675496),(8,9150553448842857611359),(9,14362820694),(11,14765203601),(13,41210976791882237659650134210573361334),(14,41875590789767137706395247904864067640),(15,37783396492999086157062200),(16,5111781311226121198874339982311631),(17,76171255940783751364862008),(18,10805796959),(19,16617053857904990317674203731435069449),(21,14630510679),(22,1058466322915647630),(23,1080981022584717456),(27,774704908217745549),(30,777501306706093033125370069039),(31,133604085973038),(32,1053962173397418079),(33,5111766455643418251822047098036280),(35,133604085850158),(36,7711302034893602283576),(38,1121528812594897041),(39,4929222291516495662571910511665208),(40,9298276038908310183990),(41,8966171583096624423118),(42,5111766454132113443909406122827832),(43,11437526317883374059567),(44,623996742092964815066092921033),(45,130302598029450),(47,7896026205551489114135),(48,576504186167181329),(52,1139547611231649980),(53,1085487920612253835),(55,5111781311528204512282783370305550),(56,62871780364736984255660168),(61,121506236194840),(63,927837191354318991),(64,1540294300586926150),(65,5030639293411121663376351271968969),(66,623996742056143386712204755039),(69,544997684231790617),(71,66528037625912),(72,1414189110826254383),(75,1139544312092696783),(76,14430118095),(77,9298253512118510477463),(79,121509860073526),(81,9150639017235777650783),(90,120960977199261),(92,9150679549632423985247),(93,963870386016215063),(94,1085494517279621265),(95,427889797047402521),(96,129207046365387),(97,1135020364117303383),(98,8634067138824709480654),(100,9298248970029465772060),(110,1360130521329647633),(113,990912328505090187),(119,1085494517682217105),(121,66499000599488434212601996),(125,990912328639144083),(128,127007486189734),(130,4612231017209721741367),(132,1139543761397407953),(135,544755278406032920444406988938),(138,28412708595820634780811278),(140,136351656902713),(150,1139514620849135674),(159,10551929466763308425241),(161,136903157612701),(162,91819019944070),(163,9150638971600273023056),(164,98416089710726),(165,124804368777350),(166,132505916399761),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,1121529363894591702),(176,76473745663672971553325268),(178,132505983910064),(183,1292596321081548822),(184,1121523315976298665),(185,9335169527060226113689),(186,4243192539750297124886),(188,62129387069520),(190,8523413684433464967302),(191,1035927981531660455),(193,1085466478256726161),(202,13466420430076284846086),(208,163425616307353245215308726278),(210,8043708243427744768027),(216,111611974123661),(221,126034686140896751493816337),(224,206716776947813),(228,8855491099955487432747),(229,76473708765688921155354831),(250,1657393389933256784),(251,129207314817231),(253,9150639005139001606187),(255,21475827767),(259,98968060395688),(262,1540294300586926102),(263,837769598330101906),(264,1035947774887903327),(266,833265998635532440),(269,139102986346675),(270,9335174030110903369933),(271,12618090917005437362255),(277,990912328303370379),(283,981897980947456058),(284,1139543211507310793),(287,990912328840241299),(289,14027448473),(291,3514715),(292,1121521114201645228),(293,16980353239),(295,136903963304096),(296,16913399937),(297,9298248979925069922350),(299,1139543212648169648),(300,7505387856700126030729720984199195),(305,68727060914256),(307,12619077196526933065735),(309,6774919088359350094984720541106190),(312,4612194984015528943645),(316,981897980142149678),(330,576490991423528982),(334,68727262117944),(335,9298212957725321977899),(336,1040449725651345550),(342,14295892128),(345,8486430081957669707854),(353,34760417753075173089165338),(359,3357699279667662995482),(360,990912328437588107),(362,981897978128883728),(364,4243161012350123974670),(367,391851652568784910),(369,4612194984015260221469),(372,3210102807980673679430),(376,9150512881256066572303),(382,136905439797450),(386,1117010369157464159),(387,9298249010711395876920),(391,9297942707660873056270),(392,13429788193594314203180),(401,124806650757288),(407,5801363422547628973613459480379486),(410,139104597401805),(413,9297861642867312123931),(422,9298244509318241452204),(423,132506722140336),(425,76473708761179823164465352),(426,120410953343179),(428,623991300930593791669250949244),(433,14228791441),(434,1139543212312682703),(436,34760602292582301121044559),(437,1080983771161690207),(443,8634058125577939419334),(446,62480003920864785225875750683276673079),(449,9298276039463032750258),(453,837756402579759239),(455,4462595626923232900505789285925004),(460,71031291781874734907850896),(462,133606435152087),(468,1085495067773624465),(475,299616552599009877521965965362),(476,1094495670428688586),(486,73450914556265487358607560),(487,14430077081),(503,1139547611231781084),(504,76472306623941944652587035),(507,1135026966690234463),(519,623994324019996159026714984582),(520,66528037625881),(527,139103053766856),(529,14832697501),(533,76473708761179823500034248),(547,1288079525166702614),(550,15705358563),(551,16242229475),(552,16242262243),(553,1139543212648267957),(555,1085484072322023622),(558,1860096054423994406),(562,76171292834334579537576138),(573,9298194954321929101383),(583,1878069771674411100),(585,9335156015712461103312),(586,623996742093032377856596467912),(593,1121517268192845978),(603,9298276032309361516649),(608,1116991675178483832),(609,11677712430),(610,1139547611097432272),(611,13429788193594314162220),(617,9298249016208954138736),(629,1508763056686776390),(632,1860045473935908875),(643,184171352080398),(663,9150566931049000927325),(665,136903896195275),(667,138554908754100),(679,1035945575932575905),(690,8486430115490425069607),(696,14351864145614343323654),(702,14832820427),(703,9335151511563212128460),(706,3547451),(707,8671005660219488985293),(710,3449113),(716,157783073046542),(720,3984978645767281827854),(726,14942313105852063088706),(727,427872754080202766),(728,111834973429824961750253650),(732,3547439),(736,31435871654542306642878486),(737,8671005660219757420744),(744,8633913959255793655859),(751,9150620988537844391975),(752,837771247731761298),(763,3514703),(764,166037731794982),(766,10551960991960700018710),(770,3449175),(780,1544791853705740358),(781,16644964481),(784,1058466323251216591),(789,68727597850680),(793,3481963),(800,139104530301141),(802,1040445877024596103),(804,3416435),(805,3449203),(811,13758603409),(816,9003105606939157643476),(822,1121528814205984976),(824,1121530463808970936),(826,127006881423399),(828,10551947485558790660121),(830,626470506182420868841535291536),(868,1139540461519577144),(882,576529479364337744),(894,120960977158227),(899,69521130771167260804972683),(901,1135006073687965820),(903,4746653365566915466453483746058440),(981,136905372819688),(983,3383655),(987,3547457),(988,3449209),(994,3383599),(998,76171182131347190535807180),(1003,3383611),(1007,3481959),(1009,576491541783461902),(1013,14228791499),(1014,116562125701262),(1015,21475614776),(1017,3547423),(1018,76473745650166570851860680),(1019,3375232),(1020,2170465435547780508135207559380998),(1021,1048670),(1029,1360145915297783822),(1037,27649900600),(1043,1139543212648366288),(1044,2809912),(1045,120960977207450),(1051,3481935),(1053,138549069357086),(1058,576522881690370104),(1060,1134987379708313724),(1062,121510733422799),(1063,1040449725382910154),(1064,4243179011357148635158),(1066,16980353224),(1068,1139531116141191322),(1070,116562259992776),(1074,3383607),(1077,94909679945352030904270907),(1078,1139531116476776608),(1079,2810143),(1080,3468379737509964496918),(1081,3383639),(1082,16980476117),(1083,1139547061408858332),(1085,188569398591502),(1088,3416445),(1090,1094504467595583658),(1092,3416411),(1094,136350046101534),(1095,9298280537558256320614),(1096,136353804197974),(1097,1135022013384884302),(1100,2066283060076048728078),(1115,1085495067505434797),(1116,1094504467595583690),(1117,16174882992),(1118,3481969),(1121,3383659),(1122,1085496717980950733),(1124,1414189110826229786),(1125,3800457151938784780302),(1127,3383667),(1129,833263249520951440),(1139,13872528070710057934904),(1145,13651153631026661179442),(1146,427872203720302614),(1148,136349642858551),(1149,427874403951656986),(1155,481917598875992078),(1157,1058466322848465038),(1159,309521584070567438007828676663),(1161,13872496541113814605880),(1164,427874403951722522),(1166,4243179011357148635162),(1167,510087515479367775317572116506),(1168,1139544862318485724),(1170,1139531116342493384),(1172,14228791503),(1173,2974011),(1174,139104060407989),(1177,3984978645767281827866),(1178,3416427),(1182,1085497268072218825),(1183,1693488158656634936),(1185,139104396075209),(1186,8929215044004330766538),(1192,1896072624640639014),(1193,14832853192),(1194,132505044336775),(1195,14832722120),(1196,936862535503962271),(1197,9150670557827942711496),(1199,1761484),(1201,120960239001757),(1202,2040012),(1208,132505044336838),(1210,8966176092743230144716),(1211,381132867843024945416319464148066944294922),(1213,1117012568180719711),(1214,16174973137),(1215,981897980679020598),(1216,981897978665754648),(1217,136353804820632),(1218,119861130412127),(1219,14765596832),(1220,139102919401632),(1222,1053959974374162527),(1223,963883579619401744),(1224,963883581632667694),(1225,1080981572138434655),(1226,1090000317138518221),(1231,114852565058373787126030365),(1233,117661570228358),(1234,7637843847213575487627),(1235,132505916833952),(1236,1094498968963555482),(1237,1058466322915647686),(1240,120410617782426),(1241,1288077324264357913),(1243,3514711),(1246,127007620407462),(1247,8634067138824709456076),(1248,21475860536),(1249,9298244509318241820880),(1250,9298276039463033012434),(1251,13356005721448725102666),(1253,1121528813870252208),(1255,1671321),(1261,1139539913509281994),(1267,132505916858528),(1270,599233709292125307270466224332),(1271,8486466158589753508040),(1285,1044962122311319758),(1289,120410281820243),(1290,797232803033186448),(1291,9335174031210750632136),(1295,130306826453197),(1297,76473745663681218024734920),(1298,76473745663681217957617864),(1301,1035945575999725770),(1307,9335169527061300281544),(1312,1612398074985767010),(1315,9298244509318241714379),(1318,139104060276936),(1319,139104396075212),(1325,9335169527061703000269),(1332,16980582621),(1333,139104932724896),(1335,9335174030110165172429),(1342,16309305557),(1346,120960977551507),(1347,936862535235526815),(1349,1085497266528559277),(1351,1139531116342476954),(1354,797222905616375946),(1359,4243179011357081280534),(1360,8966135548799832473746),(1365,1040445877024710791),(1366,427889797047304217),(1375,72544183090869442272026638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1093446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c43b2891f0e51 0x36c07c81190006 0x144e783a3080a 0x265415489850012) (w 0x26144a980b90146 0x5541c140118022 0x269419f80770292 0x26c4e283910786)) (q (w 0x15f4004884f089a 0x26e0088439055a 0x1409981191381 0x215404d40a38012) (w 0xf5408c804e8137 0xa8205cc011000a 0x31e1e580090256 0x15e39880570f1d))) (q (q (w 0x1df43c6899f0d79 0x14340fc8057011e 0x22043dc85410a26 0x17542eb85d910ca) (w 0xf0c543803f0526 0x2e4063844d138a 0x4c41e580110ac2 0xf54004843f0232)) (q (w 0x12da02bc0050136 0x17643dc8543018e 0x15c02787a30fde 0x10fc08c80110ac2) (w 0x13e002809b07aa 0xa04543803d0e45 0x1554259895b058a 0x175c3d087d71102)))) (q (q (q (w 0x103405182e30baa 0x1e143d4879b0d86 0x4c40088561009e 0xf54004843f0232) (w 0x2201ec0050136 0xa04107404f850e 0x142c28682170722 0x113400480050aba)) (q (w 0x7ea02bc43f018e 0x15042ef81d10502 0x1f143dc80570a26 0xfc14985d50bb2) (w 0x46401e80c7009e 0x158404d843f07aa 0xf60088009000a 0x134c3cc82e30f05))) (q (q (w 0x15e14e80c90a2a 0x94c02e806f00a1 0x4424a89590682 0x240998119007a) (w 0x6c1838023000a 0x1409981190796 0x8e01e80110012 0x1e52028c40b00ad)) (q (w 0x46402887a3011e 0x6c0108423000a 0x8c156843f07aa 0x8e01e8011000a) (w 0x12cc1e5801b12b5 0x175c3d088810aaa 0x14bc47c80a305c6 0x158409881330d86))))) (q (q (q (q (w 0x1e1401e80110012 0x1e6c3d480050e6a 0x9c436140518046 0x10fc01084230f42) (w 0x1e143d4879b00a2 0xcfa010c0110046 0xa4c02e85d508ba 0x256438f81691196)) (q (w 0x1439880090ac2 0x8c18c88768047 0x1e7c3cb878f0886 0x16b40dd814e8047) (w 0x11fc24088e70a32 0x1bdc34487910e36 0x7042a186bd0e9e 0x17643dc85411226))) (q (q (w 0x1462b082930bae 0x14435384110f19 0x7f423c87f880a3 0x7441128463015a) (w 0x177c0008443052a 0x1ab4361868f0f26 0x1d543c4879b0f4a 0x1ebc2c687350e0a)) (q (w 0x14439187c510ca 0x13c14985d50bb2 0xc341b281190046 0x257c09881350036) (w 0x215421f83d50796 0x4400480050ac2 0x1c8a000c021007a 0x1f8a00dc7931196)))) (q (q (q (w 0x10fc19084ad0326 0x257c1a0805d0256 0x13c01f85610182 0x2400883d50232) (w 0x28dc02a4021800a 0x30442780210796 0x141ea81190022 0x8400d87348043)) (q (w 0x213c1ea80050232 0x3041a0805d12b2 0x600080110012 0xcfa00dc153081d) (w 0x100420383c3024e 0xd544a9843f0012 0xa000c0010022 0x401580118502))) (q (q (w 0x2712010c009000a 0xa040044023889a 0xac0028003007b 0x96012840480a3) (w 0x4cc1f483a30042 0x254c0008009087e 0x2aac0a540018042 0x3e45504021889a)) (q (w 0x2400283871352 0x1840d2825e80ab 0xf440004057833a 0x24002801100c3) (w 0x134c2a9406f8056 0x52c00d408f8f46 0x26e06187788037 0x28e35c84310d6d)))))) (q (q (q (q (q (w 0x1592056c9750ac9 0x1a7c556815f08e2 0xc4c884310e52 0xb9416d8281050e) (w 0x400480050266 0x123c2eb40b980c2 0xb944e189c11326 0x400283e30232)) (q (w 0x184205898d0136 0x1dd421887648183 0x30405687648187 0x2dc39c890f11ea) (w 0x46403d809f0862 0xf8c4c380031322 0x1404d8281050e 0xc1400082a30012))) (q (q (w 0x2e44c480b900c2 0xb204fc06f0002 0x4ac3f6402d8256 0x27c00082a505b6) (w 0x2a1c0be40ad8012 0x2400282bd1556 0xc1a05cc09f0002 0x271c38e40c19226)) (q (w 0x57c55f830f03aa 0xbac22081010502 0x230c3e2841700ba 0x101404182930baa) (w 0xc0401080f50726 0x2a1c4d580b9067a 0x27c00082bd0686 0x1bc2b080050232)))) (q (q (q (w 0xf8c00040838012 0x105c02c40838106 0x1bc00082a5134e 0x1660568061013e) (w 0x28ac4d583fd0045 0x27c00082a505b6 0x8e037808300c2 0x8a041c0ad087d)) (q (w 0x8e0378083082e 0x1ee423780c1011d 0x175c2ec815f1102 0x114412982930b5e) (w 0x1fb44d58a8700ba 0x242b082e505b6 0x27c0378001054a 0x20e205802300b2))) (q (q (w 0x2dc54f82810e89 0x20c3bb87350f4a 0x18400480050232 0x2b421f807b0046) (w 0x27c0e5806e80f7 0x8e011805900c2 0x401183e300f5 0x41e989848003)) (q (w 0x13c42c689768047 0x17542ec80b70476 0x1ca434f8739131a 0xa443ae87490dd6) (w 0x2594218830d05f2 0x28c4c780031322 0x4a421c83d3080e 0x142b08281050e))))) (q (q (q (q (w 0x4d409981310002 0x9a011c0230012 0x9e06980d5014a 0x1439584310e51) (w 0x1a7c21886a080b3 0xac1e9801080c3 0x1be0008009000a 0x1ee39788c90e4d)) (q (w 0x2dc35388c90d39 0x1f5c43983bf00f6 0x1fdc0048133000a 0xcfc1b882ab0ac2) (w 0x3e409384010006 0xfc251853301b6 0x13c21c83d307c2 0x24011806f005a))) (q (q (w 0x282a016c0050002 0x2a7c39c407b890a 0x140018431016e 0x6f41cc408380b2) (w 0x13cc25584ef031a 0x8c2998944811f 0x421c83db07a6 0x10fa011c06f005a)) (q (w 0x401183e112a6 0x8e21b800180de 0x1f5c02b8281046d 0x13c13c81ff0baa) (w 0xdb44f382d50262 0x261400080090ac2 0xb64bd800512fe 0x904024c0490001)))) (q (q (q (w 0xdac4bd800512fe 0xb60208023005a 0xb4020c3d51301 0x1b22016c3f7130a) (w 0x2614000895f063e 0x25ec002897f0482 0x21943dc837c809f 0x15e2b085d50bb2)) (q (w 0x2614020804f0059 0x4170898507a6 0x106045878c805b 0x1e6a027c0990001) (w 0x211425b80490082 0x46400083470ac2 0xb2020c00501a2 0x25c000402d809e))) (q (q (w 0xb6016805080df 0x41a385610dc9 0x25e21e800080a3 0xb841c689530189) (w 0x279a04fc02d0002 0x296000836712a6 0x1e843cf823d0c55 0x27c00280a50e62)) (q (w 0x257a052c097005a 0x405287a306c2 0x2b61318798814b 0x46400e80510f35) (w 0x2940048133000a 0x2e60248798803b 0x30600281190091 0xa7402485150f35))))))) (q (q (q (q (q (q (w 0xc741e781190172 0x29400080050816 0x8f405c40c7813e 0x32600287330f4a) (w 0x1439781050e7d 0x141ea81188197 0x33400f80ca819b 0x32e415802c803f)) (q (w 0x32c07c801f028d 0x31c06283710192 0xb400083470012 0x76052809f003a) (w 0xb400082e112a5 0x8f42718042803f 0x102021c0050e6e 0xf5435787ef00ae))) (q (q (w 0x1439b87a9047a 0x7422887a70e8e 0x32a02bc0a5013e 0x7c021805701f2) (w 0x27c052802d0012 0x42200ec01d0f52 0x7420b80c5071a 0xf4c027802d0002)) (q (w 0x10e4878738803b 0x44be83a30189 0x12202bc01f005a 0x1444c6409f91f2) (w 0x7402b8993003a 0x12cc49f8558814b 0x176c3dc88bd09d2 0x4cc47c87ef0bb2)))) (q (q (q (w 0x1641a380090ac2 0x26c02b8993060a 0x7c00e8001014a 0x1f5c11e881a80af) (w 0x1ce44c8819d04be 0x3e40018431050e 0xc1402b882b01b6 0x142b08059131a)) (q (w 0x7c00e802d0012 0x240ce804680af 0x152023c00106ae 0x173431984a10882) (w 0x3e43a0804704be 0x100420282eb01b6 0xaa411f8797070e 0xb400f835106ae))) (q (q (w 0x402b835b0012 0xd6c11e8730808f 0x1d0202ac0050002 0x1e7c02a890f0502) (w 0xc9c0048893008e 0x1cc43d0801d0ee6 0x402b835b000a 0x80407c8740808f)) (q (w 0x144c1d383b7151e 0x1bc2bf80550f3e 0x1e8439882a9008e 0xb400480050ee6) (w 0xd6c1a8801f003a 0x11e000805706ae 0x2e4060890f0e7d 0x1400e8003008e))))) (q (q (q (q (w 0xd1c0fa4055847a 0x144c435406f8002 0x1cfc4948541070e 0x1f5c3dc88bd00de) (w 0x1fbc2ea85d90bb6 0x11c00080570ac2 0x1be11e801f005a 0x46403780490e5d)) (q (w 0x2037c047000a 0x15c03780a58486 0x1e6c052809e80df 0x15c002806f0e6a) (w 0x304397406f808e 0x1bc023800500aa 0x402b8351139e 0x1cd404f804680ab))) (q (q (w 0x273c02a879b000a 0x15602b800106a2 0x2ab416486751089 0x11c1a385610082) (w 0x4494823f1092 0x15c00f802d05a2 0xc3d482410012 0x1402a8737003a)) (q (w 0xd444e780550d5e 0x2414080570002 0x15fc1d689288083 0x15c1a8835b0082) (w 0x2a7a00fc001003e 0x1d043cf8041816e 0x11e00287310d52 0x2fa02ac0510d4d)))) (q (q (q (w 0xc02a80510ba2 0x1cba028c005003a 0x14056805104c6 0x1e9a028c001068e) (w 0x1cdc35787470082 0x74001804700a2 0x254c0294041800a 0xb4000836712fa)) (q (w 0x11c0248992808f 0x7402c823b131a 0x11c42880c2808f 0x26c39c80b70476) (w 0xc218805900c2 0x9200ec005003a 0xb421d8929070e 0x213412740258002))) (q (q (w 0x7c0168001004a 0x41ad8040804b 0x24140801d004a 0xbf418f83ee803b) (w 0x25c41583ff12ca 0x105c00f8001018a 0x1fd2012c02d003a 0x41a8835b06ae)) (q (w 0x940168417003e 0x7600f83e5003a 0x30a00fc08b0421 0x90402140258106) (w 0xc18280c30862 0xb600280590136 0x7404b89e70109 0x22e400f4041930a)))))) (q (q (q (q (q (w 0xf2c4af87eb063e 0x7e4c2801d0002 0x26141e980230081 0xee417c895e8083) (w 0xa1c4c84043803a 0x144c189750aca 0x23d4218801d0012 0x22023c059016e)) (q (w 0x11c0014049816a 0x1401180410086 0x104011804300c2 0x1d1431587428087) (w 0x24743d3404791f6 0x64c02387370e8e 0x257c3f5831f095a 0x25c41580db0796))) (q (q (w 0x8c020801d0002 0x1408c8043005a 0x36c37e88f2805b 0xa3c2ea8919119e) (w 0x80435685610232 0x1a7435580050d36 0x104021802d0d5e 0x664013402d8046)) (q (w 0x23ec053898f12ee 0x36c0698363061a 0x25c41583db12ca 0x8ec4e085d90b1a) (w 0x1d7402c8001016e 0x28c21886eb0e92 0x1ce403083d30092 0xf4c04d80030862)))) (q (q (q (w 0xb40208023000a 0x13c011c0090502 0x170c1c38620804f 0xc01582ff08ca) (w 0xd4400e8005004e 0x4011835706b6 0xac0138002805b 0xb244854027800a)) (q (w 0xb44542801b00ee 0xbfc3e6844f12a6 0x74004802d004e 0x8c1ab835b06a2) (w 0x6e00482810002 0xd844e7402387aa 0xacc0bc40278002 0x1fac182831f1172))) (q (q (w 0xd1c1f289cf07ba 0xc218801d0002 0x6c0138993000a 0x26544e740278046) (w 0x8c00d801d004e 0x6c121803d0082 0x424000401b8002 0x7c4bd40238036)) (q (w 0x26144f3836b07a6 0x215200fc0971302 0x400f802785c2 0x9c011401f8036) (w 0x261400d8001003e 0xe7400fc98507aa 0x14ac4be4027803a 0x7420b80011242))))) (q (q (q (q (w 0x26f41e6402d8036 0xa5423a815f0aca 0x8ec21880b7108a 0x1844c980031322) (w 0xa04143802700b2 0x240028561005a 0x7c00e8001068e 0x6c20b8022804f)) (q (w 0xcd428189da8047 0xbc1b7886d0fd6 0x9c0998017130e 0x105c0008009005a) (w 0x5e00d801d003e 0xa04011802500c1 0x8e00b801f0012 0x4cc1ea815d02e5))) (q (q (w 0x2400f80170046 0x26400bc01d0036 0x2400280110002 0x7400b81f70056) (w 0xcec3c340018002 0x262b48786800b 0x1d9a008c0010ff5 0x15b43c240178ada)) (q (w 0x15a42b687a88037 0x7e1e98011003b 0x1b7435480b10bf9 0x12b2011c0010e62) (w 0x9618b83210bf2 0x16cc220847512a1 0xc7401284a909de 0x47a012c3170642)))) (q (q (q (w 0x409140278002 0xb600083ba8057 0xf02017c00107e9 0x41de403d8002) (w 0x10e00083fa8083 0xcda023c0010665 0x426140498002 0x146000826a809f)) (q (w 0xcba029c0010229 0x443840558002 0x15e2b487a68003 0x166190866d13dd) (w 0x1312000c0b30001 0x15e02b83e110aa 0x15c030c3db12f9 0x9240c4821480af))) (q (q (w 0x1134242867109ea 0x1702037c4d90996 0x1cdc3ca80b70476 0x15a43bc86af08f6) (w 0xa142b4835880ef 0x60c0f4803f00ee 0x288c1f283d30646 0xa1c1ac408387c2)) (q (w 0x13c042c1ed0ad2 0xf4c041820300ee 0x170c1f08a2307ca 0x13bc22684750922) (w 0x259403784f30cda 0xf4c287850b12fa 0x1b32037c3e507c2 0x1de202fc0bb00be)))))))) (q (q (q (q (q (q (q (w 0x186401640778ad2 0x15a4041c47b0f2a 0x1eac2e1847500ee 0x11041f083d3089a) (w 0x4a44d986e28117 0x2420389a701b6 0x1fcc319849b05da 0x2dc020860b0c0e)) (q (w 0x1e7435787370ed2 0x78446940978ad2 0x25c1a089a7010e 0xc6427a824900ee) (w 0x19c422584b309b2 0x2594045866d090a 0xf941e9844112fa 0x1bc1b883e11446))) (q (q (w 0x38c16481448117 0x1ec236846b06b6 0x28aa03dc3d3090a 0x25e1e9835b0a66) (w 0x2660ee822f02fd 0x7cc10281350511 0xa0409e409b840e 0x83c0548113013f)) (q (w 0x28e0ad81c303de 0x8640f68287071d 0x28c103809b042e 0x1fc01a80288137) (w 0xa1414182310306 0x52404c809b0406 0xffc17d84f30922 0xf9418c831b148e)))) (q (q (q (w 0x25c16680a11446 0x259421f83e107a6 0x71408580368053 0xd627983250112) (w 0x20ea01bc22d0bc1 0x10430587f3004e 0x81c101800300be 0x136401b854b0922)) (q (w 0x36c1368129006a 0x25944628029080e 0xf8451183e5087e 0x1434050807b06e2) (w 0xf4c045866100de 0x15a439b400392fa 0xd62b486ae8053 0x1cda01bc5690f29))) (q (q (w 0xf405580b70466 0xaac24e86310c0a 0x11c40ce84410a0a 0x7ac0c2803f08da) (w 0x1e7435787470e16 0xf941e9856900ee 0x288c1a685470a52 0x25f427784b307c2)) (q (w 0xf2037c0030a8a 0xa405b823b1052 0x614238827d0556 0x15a403b86af0e16) (w 0xf941e9806f069a 0x288c00185450a52 0x25f44b288b707c2 0xf2037c0030a8a))))) (q (q (q (q (w 0xf605b816910f6 0xf41ac82850e6d 0x7c401f869100ca 0x1c2c3b4847b03d6) (w 0x15a403b80370d5e 0x291c27784d91456 0xf4c4be8965069e 0xb201fc3e507c2)) (q (w 0x181406d80051426 0x1d1c0e985b3120e 0xb7a016c79d053e 0x1da423d86e300ce) (w 0x288c037803e80f7 0xc2a2852907c2 0xe00185450f56 0x3e3308529001d))) (q (q (w 0xfe15884eb0091 0x13a024c5690ed1 0xf6c001406f850e 0x9f4014400380ae) (w 0x13c01b803d005a 0x285403284ad0ad2 0x15a401b82b10d22 0x5a4012402d809e)) (q (w 0x3c142844d0052 0x13c03d802d009a 0x12440248569010a 0xdc0b284ef1456) (w 0x108c01a83210cda 0xf841f2895712ca 0xc02b807707b6 0x3e0018437003e)))) (q (q (q (w 0xc00783e112a5 0xe0018a69001f 0x44a00fc3610439 0x16640154025812a) (w 0xae26b8a8a8053 0xb633681c71395 0x101a019c2e70065 0xd6c016403781f2)) (q (w 0x2cc0b789b2805b 0x282a026c3e50d5e 0x12143d5807b88a2 0xf941e9835900ff) (w 0xaac02e82de810b 0x2902045c9710682 0x17430387ed0fbe 0x223c16c820d0886))) (q (q (w 0x1e74523800908ea 0x21404582f50a66 0x195c09886e30166 0x3c27b84e30286) (w 0xd41e9807707b6 0x744b2836107ca 0x37c026408584a2 0x3c04585330012)) (q (w 0x25941b083d300ee 0xd404286c504a2 0x1d1a026c01d07ca 0x20ec04280050502) (w 0x22e00e8533009a 0x58c05782130ff1 0x83427d8501009e 0x192c54384630942)))))) (q (q (q (q (q (w 0xadc3ef86330c0a 0xb3c30986110556 0xdd4221808b0086 0x291c0048475111e) (w 0xbac17a85330f3a 0xf4c03b84e3001e 0x25941b083e5006a 0x9443c58757003a)) (q (w 0x14da01ac04d1076 0x234c0f9854b02b2 0x2564242802d1396 0x10e40a6803513de) (w 0xf841e9800f09ee 0x94400e896506c2 0x162016c04d1076 0xf4c01689a7062e))) (q (q (w 0x25941b083db07c2 0x1e72016c251003a 0x11d404184430952 0x13bc1ba8795089e) (w 0x254c19080090cda 0x1dc1f0800f09ee 0x744b2836107a6 0x4f201ac02d04a2)) (q (w 0x2240f9804d850e 0x13cc1928491038a 0xd8421f83e509de 0x166128801d12ca) (w 0x1e741b482fd0011 0x1e5402c84b30996 0xf4c03b800f09ee 0xd40168049010a)))) (q (q (q (w 0x1fc128801d12ca 0xf4c128800f09ee 0x131a01ac02d003a 0x6e401d8059832a) (w 0x24d4133849b0942 0x18a431185f7136e 0x20c230803f06f2 0x1e7422184ef08ea)) (q (w 0x1c2418684e3001e 0x1e5417580490eae 0xd418c866d08f6 0x1dc128896506c2) (w 0xee016801d07a6 0x20ec3a3814d011d 0x2416180df000a 0x1e54227803b132a))) (q (q (w 0xbac18c89570cda 0x1b140168049006a 0xf8400784f7010a 0x25941b083d300ee) (w 0x162b48251003a 0xd04046804500b5 0x3e0f680708013 0x135427981e10cf9)) (q (w 0x10ac42a82a90542 0x186c1ad83cb07a2 0x1d1200ec00507a6 0x15b43d2402d8ada) (w 0xee2b7879e806b 0x4f201fc3e10c35 0xb6c15287ed0256 0x1420b82e1087e))))) (q (q (q (q (w 0x15b43cd404587c6 0xb413a80f28093 0x56400380a90b42 0x1402781f300fa) (w 0x15b4260407180ba 0x3c4012840480ef 0x1e403b827702aa 0x258c024807103d6)) (q (w 0xf8420b83e3008a 0x12cc15287ed1176 0xc0417582db1356 0xb9427784d70362) (w 0x8e401f800505c2 0xa9416d803f08ae 0x49c09e4025800a 0x10fc4e78343021a))) (q (q (w 0x107c1d6855d06b6 0xbcc15483a3151e 0x4f2022c005004a 0x10fc4e7810d0252) (w 0xce400283ad0aba 0xaa41d18a8f008a 0xbcc0028025083e 0x1144b2861a808b)) (q (w 0x86c286404585e6 0xdc115802104f6 0xcd408684db027a 0x10fc50b852500d2) (w 0x2a1449489450552 0xf9420b83db080e 0x14012801d0c36 0x28941cb4021808a)))) (q (q (q (w 0x107c4928a850746 0x1140028025003a 0x55403b40698042 0x2a14038c15302a2) (w 0xd6c20b895501c6 0x14022802100d2 0x1162b686ac8043 0x157413a801305be)) (q (w 0xaa44e783ad027a 0x1d4039867d111a 0x215421f805d003a 0x1a61ad8025000a) (w 0x1ab416f812b0dc1 0x1ce2b6805d07ba 0xc9409b8a9509e5 0x215415483e909aa))) (q (q (w 0x15b4039877680eb 0x744f7806900ea 0x10fc1a089710556 0xd6c012800510aa) (w 0x27bc00f82a880d3 0x242039c35b07b6 0x1cc03440759256 0x1a6012801d000a)) (q (w 0x17416f812b0db9 0x1aa419e83410556 0x2174535856f0ee6 0x1a430d83db07ca) (w 0x1a6012801d000a 0x67c057801900b1 0x2040178313032e 0x91c24d84a1041a))))))) (q (q (q (q (q (q (w 0x19343278633136e 0xf6c30d401986ea 0x1417a8a4f0552 0x1c3a02cc069004a) (w 0x186c1ad805906a6 0x84012801d000a 0x255c537407380d2 0x1cc4b28005004a)) (q (w 0x642d8407980d2 0x1d4c37f854d009e 0x156a00cc3750f2e 0x13ec3a0851304ea) (w 0x180c3f98649088e 0x4f4059820d0c16 0x110c00c82870dba 0x1aa43cb803b06ea))) (q (q (w 0x1e43b987810f1e 0x2594535831907de 0x74002895700b2 0x1a41758021004a) (w 0x217403983e50ade 0x66039802507b6 0x2234098856d0d85 0x27a039c0e901d6)) (q (w 0x142ae807984ea 0xdd403982ce80fb 0x1fe03e8013005a 0x83c1418933009d) (w 0x12cc024802d00e6 0xe8c287821b0c82 0xd0c155807f006a 0x186c1ad82ad0096)))) (q (q (q (w 0x6c153830b0016 0xbac1ee80590042 0x141ed801d00d2 0x157413083ad0756) (w 0xaac03f80350a1e 0x12c1ad8343055a 0x164185861b0036 0xeac1d183db07ba)) (q (w 0x7400282a7075a 0x12e03482eb0042 0x1fe30d867d0009 0x1fc0f4892d00ed) (w 0xc6427984ef0912 0xfa41ad89cf12ae 0x9400e80050c36 0x1fe025801900d2))) (q (q (w 0x1afa041c56f0e81 0x3a416740858ade 0x15bc3c0408986ea 0x2362b786dc8117) (w 0xb3c04280eb12c6 0x2172044c3750112 0x20a025c04b004a 0xaac03c80130112)) (q (w 0x114401d854508d6 0x22c1f785590abe 0x1644b2801f0632 0xf940258957087e) (w 0x1a4175801900fe 0x1400e80250042 0x762b786a88033 0x36c06f88590115))))) (q (q (q (q (w 0x15bc3b94021800a 0xfbc16c803a804b 0xbcc18c805d0116 0x4155833d0fda) (w 0x23400e8021004a 0xf6c4b2801f010a 0x4e409a800507a6 0x7e00c843f0276)) (q (w 0x13cc1f480870541 0x12e15182a709aa 0x1fb202cc93d1499 0x2f416d805d810e) (w 0x3c02740698552 0x100402d82eb1266 0x112007c4b300d6 0x3c1bb82ab0002))) (q (q (w 0x9cc009802d07e2 0xa941d683a30aba 0x16426b807700d2 0x12c4af8a4f0092) (w 0x186c44680ef0066 0x4d40028645003e 0x6421f813b0272 0x3c0ac80328027)) (q (w 0x4d4016827b0716 0x135c00c813b0272 0xeb42ae804910ea 0x1c1c1858a8f01b6) (w 0x4c21f83650a9e 0xe8c15282a7149e 0x22007c61b000a 0x1dc036803103e2)))) (q (q (q (w 0x3c07d827300e2 0x293c2ae84d70616 0xeb41d188750e0e 0x6409c82a5054e) (w 0x186c00283650a9e 0x22ea004c013087e 0x241f482db00ba 0x4ec002861b06ca)) (q (w 0x260098019087e 0x22c0b083750075 0x1002007c025000a 0x1041b8800f0a66) (w 0x26cc22685970c0a 0x942c380210166 0xaa4042808d003a 0xf4c1f083db098a))) (q (q (w 0x4e409d80130012 0x1400c843f026a 0x3e1ae80188013 0x2420b823910a9) (w 0xaa2009c005001e 0x10842128013007e 0x2600780050012 0x5a007c9650091)) (q (w 0xd2009c00912ca 0x25943c9401980ae 0x21d44d3401f8ada 0x8621e8437000a) (w 0xc600484f700f5 0x27413d800b021d 0xa0c13f821b041e 0xc401a850f0aba)))))) (q (q (q (q (q (w 0x257c27684d706da 0x269c1d183af075a 0x13240308437087a 0x2e1b08021000a) (w 0x10dc21e8a7d134d 0x84264800b089a 0xda44484031800a 0x2c00f80310032)) (q (w 0x257c1d189bf0036 0x4c0078061134e 0x1401084b30992 0x10f41b084370012) (w 0xbc428380468017 0x7c239815f0ada 0xdd417482ab0562 0x26fc00d82ed1122))) (q (q (w 0x4c527800f08a2 0x2400283cb07b6 0xdb41b08437068e 0xe8c00c800b009e) (w 0x1d4016402192fa 0x29f422082610936 0x6c176850f03f2 0x3c4df855d0966)) (q (w 0x293c1d683a30c82 0x8427b8003134e 0x10f4005804f0026 0x24002843706c2) (w 0xb4039825c8017 0x126c31a82610b0a 0x2c1568a7d0882 0x244df801b05da)))) (q (q (q (w 0x1904259800f0026 0x143c0fc83ab0aba 0x141538a4f075a 0x1cd2010c3a307b6) (w 0xc62b686ad016e 0x122427a81f100f9 0x9cc1b48077003e 0x21dc2ae84b309ae)) (q (w 0x22240218073005a 0xab41ee83ad0c06 0x3c00982ed0016 0x2244010801906ea) (w 0x293c4df801b0796 0x241d582a70746 0x24ca019c3db000a 0x12cc13e802d00e6))) (q (q (w 0xbb400582ad10ee 0x11cc0bb804f001e 0xc422880810556 0x87c00f83dd041a) (w 0xf2c44880130066 0x26fc00d80210032 0x241d583a3149e 0x4e15383db000a)) (q (w 0xaa44af82e51415 0xce20b89ec8043 0x222443b840b005d 0xda41ba86030966) (w 0xcc00d82ed043e 0x144af801f1122 0xbe0248009002e 0x1cd2019c42514b5))))) (q (q (q (q (w 0x114401040358ada 0x140198a4f005e 0x6600c80130012 0x1094537402f92ca) (w 0x640058005005e 0x1422d842a8033 0x6427b80030026 0x1e4a017c2e50016)) (q (w 0xac03b40338ada 0x2c01780330912 0x157c49684f70006 0x2c27780050032) (w 0xbe158803c8057 0x7c238815f1131 0xb940048017005e 0xd400982a905b6))) (q (q (w 0x257c44880310232 0x6427b8003139e 0x19c0a6888c803f 0xbe004801705e2) (w 0xbc4e7801f0d59 0x7e00c84f70006 0x2cc014827d03f5 0x1ab4027895f1122)) (q (w 0x6427b8003139e 0xa4142888c8053 0xac26a802f003e 0x6427b8003000a) (w 0x13200fc56d009e 0x1dc296855d04ee 0x7c1d488bb03d6 0x13544e782a905ca)))) (q (q (q (w 0x14009802b09ae 0x10fc00c84f70006 0x70c006401f8016 0x221422984890abe) (w 0x10ac264882704ae 0x4c005801f1286 0x6427b8003000a 0x2234140802c801b)) (q (w 0x7540e88067033a 0x126c02786350b72 0x12cc220815f03ba 0x16401088bb08e2) (w 0xb6c17280130016 0x3c20b801b05da 0x3442a8943084a 0x13dc0018017000a))) (q (q (w 0x1982001c0090032 0xb94001844d0926 0x215420b824b1286 0x2c0098019001a) (w 0xa0c3984003800a 0x20a005c0b70ade 0x1fcc02f827f088e 0xa1c31a8283011a)) (q (w 0x58425984410936 0x10941f283d307de 0xfc30d83db0552 0x361f580050006) (w 0x111c042812d0ab9 0x741e980250cf2 0xf6c154842507ca 0x14001803f0c36))))))))) (q (q (q (q (q (w 0x3c143808c801f 0x5c450585450006 0xc30d83d30012 0x4e2b7878e801f) (w 0x6e400a80930341 0xe40ba84a104b2 0x110c158836908ce 0x20dc3a9878f00a2)) (q (w 0x192430386330fbe 0x10430188890086 0x3c2b782ed06ea 0x24020860b0fe6) (w 0xdd424c8451039e 0x94176800d0076 0x2c001861b07a6 0xf9400e83d3004a))) (q (q (w 0x10fa005c0030c36 0x1cc2006c13506c6 0x2342b7800f850a 0xf9400e80b3016e) (w 0xc30d83d3004a 0xa0413e8022802b 0x10430587f307ca 0xc30d83d3004a)) (q (w 0x13c0ce80830ade 0x941ba80150016 0x5e001861b07a6 0x23400680dd0d15) (w 0x1fcc00b856f027e 0x54020860b0b72 0x741e9802506ea 0xf6c154842507ca)))) (q (q (q (w 0x14001803f0c36 0x20a00ac00b009e 0x8ec405873104fa 0x74345828b00ca) (w 0x15bc001861b07ca 0x1fcc09f808d001a 0x126c31a87b70b72 0xfbc0b084b30882)) (q (w 0xf4c01280150076 0xaa421283e5003a 0xc01f861b07b6 0x13c17683eb000a) (w 0x36c483400b8016 0x109401b84070106 0xf6c01f82a9000a 0x15c200ac0030c36))) (q (q (w 0x18142fb863704ce 0x3942d985b70622 0x202c02981b701c2 0x72413d89070b42) (w 0x94002854d0106 0x1bfc24c861b07a6 0xa0400180850ea6 0xc644b1892d0abe)) (q (w 0x19400a82eb062a 0x34345800b0116 0xfc1548005084a 0x1bc001861b07b6) (w 0x21bc013400d8ade 0x101c1b880db0082 0x4a00ac319143e 0x13ec221801388d6))))) (q (q (q (w 0x1c30189a30c92 0x241b883970082 0x12641f784510076 0x542ac85450a26) (w 0x2341f2801d0166 0x22c1e98025001a 0xf6c15484250016 0xc30d8005007e)) (q (w 0xaac1588012800f 0x1c4d880db0002 0xfbc2ac84510a8a 0x3404680b3002a) (w 0xf9400e83d3004a 0x186c1ed82a9084a 0x2c0458499007e 0x1d8a000c0050006))) (q (q (w 0x152003c0090ade 0x1a2c3f9827f0cae 0x19c031860b009e 0x45c05982d9041a) (w 0xa2c11d800e8013 0x2e2b7860b0f6e 0x2c10680b7001d 0x26540458009011a)) (q (w 0x1e5c26783ef0076 0x741e980250ade 0xf6c154842507ca 0x4002803f0c36) (w 0x88003000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h95 h97 h108 h111 h112 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1093446 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1248,(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨Z351,(R u127 (R u95 Z1595 95) 127),Z2665,Z3902⟩,⟨Z669,Z1893,(R (R Z2938 u59 59) u61 61),Z4010⟩,⟨Z966,Z2091,Z3335,Z4129⟩⟩,⟨⟨(R u65 Z126 65),Z1341,(R u112 Z2367 112),Z3784⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1948 98),Z2978,Z4031⟩,⟨Z1044,(R u34 Z2137 34),Z3495,Z4163⟩⟩,⟨⟨(R u65 Z225 65),Z1404,Z2488,Z3829⟩,⟨Z548,Z1780,Z2767,Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2008 u111 111) u119 119),(R (R Z3094 u44 44) u59 59),Z4061⟩,⟨(R u82 Z1109 82),(R (R Z2195 u44 44) u59 59),Z3577,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R u95 Z1474 95),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z624,(R u108 (R u98 Z1836 98) 108),(R Z2805 u114 114),Z3979⟩,⟨Z922,(R u112 Z2051 112),(R u63 Z3235 63),Z4109⟩,⟨(R u95 Z1163 95),(R u112 (R u108 Z2266 108) 112),Z3620,(R u95 Z1163 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1274,(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z393,(R (R u95 Z1600 95) u96 96),Z2680,Z3912⟩,⟨(R (R Z695 u16 16) u30 30),(R Z1901 u97 97),Z2958,Z4015⟩,⟨(R u82 Z1007 82),Z2097,Z3384,Z4149⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u59 59),(R u112 Z2371 112),Z3791⟩,⟨(R Z509 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨(R u95 Z753 95),Z1959,Z2995,Z4038⟩,⟨Z1058,(R u98 Z2152 98),Z3517,Z4167⟩⟩,⟨⟨(R u65 Z232 65),Z1424,Z2513,Z3835⟩,⟨Z557,Z1791,Z2781,Z3962⟩,⟨(R u82 (R u65 Z864 65) 82),Z2017,(R u108 Z3117 108),Z4079⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3591,(R u82 Z1119 82)⟩⟩,⟨⟨Z323,Z1479,Z2623,Z3876⟩,⟨Z628,(R u98 Z1841 98),(R (R Z2883 u24 24) u55 55),Z3986⟩,⟨Z935,(R u112 Z2055 112),(R u63 (R u32 Z3268 32) 63),Z4113⟩,⟨Z1212,(R u108 Z2273 108),Z3641,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1286,Z2349,Z3737⟩,⟨(R u1 Z417 1),(R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32),Z2691,Z3917⟩,⟨Z720,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1011 82),Z2106,Z3452,Z4155⟩⟩,⟨⟨Z173,(R u95 Z1379 95),(R u63 Z2399 63),Z3805⟩,⟨Z518,Z1763,(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨(R u112 Z807 112),(R Z1979 u55 55),Z3003,Z4046⟩,⟨Z1069,(R u98 Z2160 98),Z3538,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R Z1443 u96 96),(R (R Z2539 u97 97) u114 114),Z3849⟩,⟨Z565,(R Z1795 u97 97),Z2788,Z3969⟩,⟨(R u82 Z901 82),(R u112 Z2039 112),(R (R Z3199 u30 30) u61 61),Z4093⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u112 (R u108 Z2254 108) 112),Z3596,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z336,Z1490,(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨Z651,Z1874,(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨Z950,Z2064,Z3317,Z4119⟩,⟨Z1227,Z2289,Z3670,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1322 82),(R u112 Z2359 112),Z3763⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),Z2700,Z3922⟩,⟨Z737,(R u98 Z1937 98),Z2969,Z4026⟩,⟨Z1031,(R Z2115 u97 97),Z3464,Z4159⟩⟩,⟨⟨(R u1 Z205 1),Z1398,(R u112 (R u108 Z2474 108) 112),Z3823⟩,⟨Z524,Z1768,Z2757,Z3950⟩,⟨(R u112 Z818 112),Z1985,(R Z3017 u114 114),Z4053⟩,⟨(R u18 Z1083 18),Z2188,Z3543,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1464,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z612,(R u98 Z1826 98),Z2795,Z3975⟩,⟨(R u82 Z907 82),Z2043,(R (R Z3224 u125 125) u128 128),Z4103⟩,⟨Z1156,(R u108 Z2258 108),Z3616,Z1156⟩⟩,⟨⟨Z345,Z1546,Z2654,Z3886⟩,⟨Z660,Z1886,Z2922,Z4006⟩,⟨Z962,Z2080,Z3327,Z4123⟩,⟨Z1235,(R Z2300 u61 61),Z3690,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1265,(R Z2324 u111 111),Z3718⟩,⟨Z353,(R u127 (R u95 Z1597 95) 127),Z2670,Z3906⟩,⟨Z670,Z1894,Z2946,Z4012⟩,⟨(R u18 Z972 18),Z2093,Z3337,Z4130⟩⟩,⟨⟨(R u65 Z127 65),Z1343,(R u112 Z2368 112),Z3786⟩,⟨Z460,(R u98 Z1735 98),Z2732,Z3930⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1950 98),Z2991,Z4032⟩,⟨Z1046,(R u108 (R u98 Z2145 98) 108),Z3496,Z4164⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1411 32),Z2499,Z3830⟩,⟨Z551,Z1782,Z2768,Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2009 u111 111) u119 119),(R (R Z3096 u44 44) u59 59),Z4062⟩,⟨(R u82 Z1113 82),(R u108 Z2198 108),Z3578,(R u82 Z1113 82)⟩⟩,⟨⟨Z309,(R u95 Z1475 95),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨Z625,(R u98 Z1837 98),Z2859,Z3980⟩,⟨Z924,(R u112 Z2052 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4110⟩,⟨(R u95 Z1166 95),(R u112 (R u108 Z2267 108) 112),Z3632,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1277,Z2329,Z3724⟩,⟨Z401,(R u32 (R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31) 32),Z2681,Z3914⟩,⟨Z699,(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z4016⟩,⟨(R u82 Z1008 82),Z2100,Z3395,Z4151⟩⟩,⟨⟨Z146,(R (R Z1367 u31 31) u59 59),(R u63 Z2394 63),Z3800⟩,⟨Z512,Z1746,(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R u95 Z758 95),Z1969,Z2997,Z4039⟩,⟨Z1059,(R u108 (R u98 Z2154 98) 108),Z3524,Z1059⟩⟩,⟨⟨(R u65 Z233 65),Z1429,Z2525,Z3837⟩,⟨Z558,Z1792,Z2782,Z3963⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R (R Z3119 u123 123) u128 128),Z4081⟩,⟨(R u82 Z1120 82),(R u112 (R u108 Z2250 108) 112),Z3593,(R u82 Z1120 82)⟩⟩,⟨⟨Z330,(R u95 Z1484 95),(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨Z634,Z1852,(R (R Z2884 u24 24) u55 55),Z3993⟩,⟨Z937,Z2056,(R u63 Z3269 63),Z4114⟩,⟨Z1215,Z2276,Z3644,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),(R u112 Z2356 112),Z3738⟩,⟨(R u1 Z423 1),(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),(R Z2696 u114 114),Z3918⟩,⟨Z722,(R u34 Z1922 34),Z2965,Z4022⟩,⟨Z1023,Z2109,Z3460,Z4156⟩⟩,⟨⟨(R Z191 u66 66),(R Z1391 u123 123),(R u63 Z2401 63),Z3806⟩,⟨Z519,Z1764,Z2753,Z3943⟩,⟨(R u112 Z810 112),(R Z1982 u55 55),Z3010,Z4047⟩,⟨Z1070,Z2170,Z3539,Z1070⟩⟩,⟨⟨Z249,(R Z1445 u96 96),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R (R Z588 u16 16) u44 44),(R Z1796 u97 97),Z2789,Z3970⟩,⟨(R u82 Z902 82),Z2040,(R (R Z3200 u30 30) u61 61),Z4095⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R u112 (R u108 Z2255 108) 112),Z3613,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z341,Z1533,(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨Z654,Z1880,(R (R Z2909 u119 119) u128 128),Z3997⟩,⟨Z952,Z2065,Z3318,Z4120⟩,⟨(R Z1229 u96 96),Z2291,Z3683,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1323 82),Z2361,Z3765⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨Z739,(R u98 Z1938 98),Z2972,Z4028⟩,⟨Z1037,(R u34 Z2122 34),Z3465,Z4160⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1400 32),(R u112 Z2476 112),Z3826⟩,⟨Z531,Z1777,Z2761,Z3951⟩,⟨(R u112 Z821 112),Z1997,Z3071,Z4054⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z2191 u44 44) u59 59),Z3572,(R (R Z1100 u24 24) u30 30)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2594,Z3862⟩,⟨Z618,(R u108 (R u98 Z1827 98) 108),Z2799,Z3976⟩,⟨(R u82 Z910 82),(R u112 Z2045 112),(R (R Z3225 u125 125) u128 128),Z4104⟩,⟨(R u95 Z1157 95),(R u112 (R u108 Z2261 108) 112),Z3617,(R u95 Z1157 95)⟩⟩,⟨⟨Z346,(R Z1547 u96 96),Z2656,Z3897⟩,⟨Z663,Z1887,(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨Z963,Z2086,Z3328,Z4125⟩,⟨Z1236,(R Z2302 u61 61),Z3697,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1268,(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨(R (R Z377 u16 16) u24 24),(R u127 (R u95 Z1598 95) 127),Z2678,Z3907⟩,⟨Z689,Z1898,Z2947,Z4013⟩,⟨(R u82 Z997 82),Z2094,Z3339,Z4131⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),(R u112 Z2369 112),Z3787⟩,⟨Z471,(R u98 Z1736 98),Z2736,Z3934⟩,⟨Z751,Z1955,Z2992,Z4033⟩,⟨Z1048,(R u98 Z2148 98),Z3505,Z4165⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1413 32),Z2511,Z3832⟩,⟨Z554,Z1789,Z2769,Z3960⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2010 u111 111) u119 119),(R u108 Z3111 108),Z4063⟩,⟨(R u82 Z1114 82),(R u108 Z2200 108),Z3579,(R u82 Z1114 82)⟩⟩,⟨⟨Z310,(R u95 Z1476 95),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨Z626,(R u108 (R u98 Z1839 98) 108),(R Z2880 u55 55),Z3981⟩,⟨Z926,Z2053,(R u63 Z3265 63),Z4111⟩,⟨(R u95 Z1169 95),(R u112 (R u108 Z2268 108) 112),Z3633,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1280,Z2339,Z3733⟩,⟨Z402,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z2682,Z3915⟩,⟨Z700,Z1905,(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1009 82),Z2102,Z3434,Z4153⟩⟩,⟨⟨Z158,(R u95 Z1368 95),(R u63 Z2396 63),Z3801⟩,⟨Z515,Z1752,(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨Z761,Z1973,Z2998,Z4040⟩,⟨Z1064,(R u108 (R u98 Z2157 98) 108),Z3528,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u96 96),(R (R Z2537 u97 97) u114 114),Z3839⟩,⟨Z560,(R Z1793 u97 97),Z2783,Z3964⟩,⟨(R u18 Z890 18),Z2027,Z3177,Z4083⟩,⟨(R u82 Z1121 82),(R u108 Z2252 108),Z3594,(R u82 Z1121 82)⟩⟩,⟨⟨Z333,(R u95 Z1485 95),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨Z646,Z1866,Z2897,Z3994⟩,⟨Z938,(R u112 Z2057 112),(R u63 (R u32 Z3271 32) 63),Z4116⟩,⟨Z1218,Z2278,Z3651,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),(R u112 Z2357 112),Z3739⟩,⟨(R u65 Z441 65),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R Z2697 u114 114),Z3919⟩,⟨Z723,(R u98 Z1932 98),Z2966,Z4023⟩,⟨Z1025,(R Z2112 u97 97),Z3462,Z4157⟩⟩,⟨⟨(R Z193 u66 66),Z1394,(R u63 Z2402 63),Z3809⟩,⟨Z520,Z1765,Z2755,Z3945⟩,⟨(R u112 Z812 112),(R Z1983 u55 55),(R Z3015 u114 114),Z4048⟩,⟨Z1074,Z2181,Z3540,Z1074⟩⟩,⟨⟨Z261,(R Z1446 u96 96),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨(R (R Z590 u16 16) u44 44),Z1799,Z2793,Z3971⟩,⟨(R u82 Z903 82),Z2041,(R (R Z3201 u30 30) u61 61),Z4099⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R u112 (R u108 Z2256 108) 112),Z3614,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z342,Z1536,Z2647,Z3884⟩,⟨Z657,Z1881,(R (R Z2910 u119 119) u128 128),Z3998⟩,⟨Z953,Z2076,Z3319,Z4121⟩,⟨(R Z1232 u96 96),(R Z2297 u61 61),Z3684,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),Z2362,Z3773⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1942 98),Z2975,Z4029⟩,⟨Z1038,(R u34 Z2125 34),Z3467,Z4161⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1401 32),(R u112 (R u108 Z2479 108) 112),Z3827⟩,⟨Z539,Z1778,Z2762,Z3955⟩,⟨(R Z824 u96 96),(R (R Z2005 u111 111) u119 119),(R (R Z3092 u44 44) u59 59),Z4055⟩,⟨(R u82 Z1103 82),(R (R Z2193 u44 44) u59 59),Z3574,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2598,Z3864⟩,⟨Z621,(R u98 Z1828 98),(R Z2802 u114 114),Z3977⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 Z2046 112),(R (R Z3226 u125 125) u128 128),Z4106⟩,⟨(R u95 Z1160 95),(R u112 (R u108 Z2262 108) 112),Z3618,(R u95 Z1160 95)⟩⟩,⟨⟨Z347,(R u127 (R u95 Z1592 95) 127),Z2657,Z3900⟩,⟨Z664,Z1888,(R (R Z2934 u59 59) u61 61),Z4008⟩,⟨Z964,Z2088,Z3331,Z4127⟩,⟨Z1239,Z2307,Z3703,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1271,(R (R Z2326 u111 111) u125 125),Z3721⟩,⟨Z387,(R u127 (R u95 Z1599 95) 127),Z2679,Z3908⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1900 u97 97),Z2948,Z4014⟩,⟨(R u82 Z1000 82),Z2096,Z3341,Z4132⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),(R u112 Z2370 112),Z3789⟩,⟨Z472,(R u98 Z1739 98),Z2745,Z3935⟩,⟨Z752,Z1958,Z2994,Z4034⟩,⟨Z1053,(R u98 Z2151 98),Z3506,Z4166⟩⟩,⟨⟨(R u65 Z231 65),Z1414,Z2512,Z3833⟩,⟨Z556,Z1790,Z2779,Z3961⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,(R u108 Z3113 108),Z4064⟩,⟨(R u82 Z1115 82),(R u108 Z2205 108),Z3589,(R u82 Z1115 82)⟩⟩,⟨⟨Z320,Z1478,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z627,(R u108 (R u98 Z1840 98) 108),(R (R Z2881 u24 24) u55 55),Z3982⟩,⟨Z934,(R u112 Z2054 112),(R u63 Z3266 63),Z4112⟩,⟨(R u95 Z1172 95),(R u108 Z2269 108),Z3639,(R u95 Z1172 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1282,Z2348,Z3735⟩,⟨Z403,(R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32),Z2690,Z3916⟩,⟨Z719,(R u34 Z1912 34),(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨(R u82 Z1010 82),Z2103,Z3437,Z4154⟩⟩,⟨⟨Z159,(R u95 Z1378 95),(R u63 Z2398 63),Z3803⟩,⟨Z516,Z1754,(R Z2751 u125 125),Z3939⟩,⟨(R Z772 u111 111),Z1976,Z3001,Z4045⟩,⟨Z1065,(R u108 (R u98 Z2158 98) 108),Z3536,Z1065⟩⟩,⟨⟨(R u65 Z238 65),(R Z1442 u96 96),(R (R Z2538 u97 97) u114 114),Z3840⟩,⟨Z562,(R Z1794 u97 97),Z2787,Z3965⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2032 u48 48),(R Z3198 u61 61),Z4091⟩,⟨Z1129,(R u108 Z2253 108),Z3595,Z1129⟩⟩,⟨⟨Z335,(R u95 Z1487 95),(R Z2643 u119 119),Z3881⟩,⟨Z648,Z1872,(R (R Z2906 u119 119) u128 128),Z3995⟩,⟨Z940,Z2060,(R u63 (R u32 Z3273 32) 63),Z4118⟩,⟨Z1224,Z2283,Z3666,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1319 82),(R u112 Z2358 112),Z3756⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),Z3921⟩,⟨Z724,(R u98 Z1936 98),Z2968,Z4024⟩,⟨Z1027,(R Z2114 u97 97),Z3463,Z4158⟩⟩,⟨⟨Z194,Z1397,(R u112 (R u108 Z2472 108) 112),Z3810⟩,⟨Z522,Z1766,Z2756,Z3949⟩,⟨(R u112 Z816 112),(R Z1984 u55 55),(R Z3016 u114 114),Z4049⟩,⟨Z1076,Z2183,Z3542,Z1076⟩⟩,⟨⟨(R Z294 u66 66),Z1447,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u108 Z611 108),(R u34 Z1800 34),Z2794,Z3973⟩,⟨(R u82 Z906 82),(R u112 Z2042 112),Z3220,Z4101⟩,⟨(R (R Z1155 u31 31) u55 55),(R u108 Z2257 108),Z3615,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z344,Z1545,Z2652,Z3885⟩,⟨Z659,Z1882,Z2912,Z4005⟩,⟨Z961,Z2077,Z3325,Z4122⟩,⟨(R Z1233 u96 96),(R Z2299 u61 61),Z3686,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1334 82),Z2363,Z3774⟩,⟨(R u65 Z450 65),(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1943 98),Z2977,Z4030⟩,⟨Z1039,(R u34 Z2134 34),Z3488,Z4162⟩⟩,⟨⟨(R u65 Z221 65),Z1403,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3828⟩,⟨Z543,Z1779,Z2763,Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2006 u111 111),(R Z3093 u59 59),Z4060⟩,⟨(R u82 Z1107 82),(R (R Z2194 u44 44) u59 59),Z3575,(R u82 Z1107 82)⟩⟩,⟨⟨Z303,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2610,Z3866⟩,⟨Z622,(R u98 Z1829 98),(R Z2804 u114 114),Z3978⟩,⟨Z917,Z2047,(R (R Z3227 u125 125) u128 128),Z4108⟩,⟨Z1161,(R u108 Z2265 108),Z3619,Z1161⟩⟩,⟨⟨Z350,(R u127 (R u95 Z1594 95) 127),Z2664,Z3901⟩,⟨Z665,Z1892,(R (R Z2935 u59 59) u61 61),Z4009⟩,⟨Z965,Z2089,Z3333,Z4128⟩,⟨Z1247,Z2320,Z3706,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
