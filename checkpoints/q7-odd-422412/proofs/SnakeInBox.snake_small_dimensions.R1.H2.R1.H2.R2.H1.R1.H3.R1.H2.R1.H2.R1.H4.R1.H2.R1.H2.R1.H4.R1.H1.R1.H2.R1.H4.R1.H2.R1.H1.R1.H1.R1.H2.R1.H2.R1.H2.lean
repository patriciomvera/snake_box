import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (lf 90119) (lf 65424633258023) (lf 1974505) (lf 3309933)) (node (lf 96216999387271) (lf 5973352521) (lf 62129856946225) (lf 10940022812)) (node (lf 1286173) (lf 62127843385361) (lf 1135045111048913082) (lf 133053390143546)) (node (lf 129205167055019) (lf 68725987057741) (lf 3244331) (lf 129205167055019))) (node (node (lf 11208302727) (lf 1126003273486450858) (lf 138004616011947) (lf 3187075)) (node (lf 114910844690577) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 1335350)) (node (lf 1288081172622131214) (lf 8265082710607389065360) (lf 1139548161054703804) (lf 138552290541646)) (node (lf 15906349229) (lf 6510338127) (lf 3506491) (lf 15906349229))) (node (node (lf 5033385995) (lf 16980091037) (lf 132507057873101) (lf 85771570872336)) (node (lf 14161240211) (lf 13758980237) (lf 1126034063570518194) (lf 16912769148)) (node (lf 352291) (lf 7852466261) (lf 8658067569) (lf 16107044965)) (node (lf 1450033) (lf 123709890896033) (lf 3408207) (lf 1450033))) (node (node (lf 918820095555379338) (lf 1876169) (lf 7584210991) (lf 10469212184)) (node (lf 1269787) (lf 114912858267791) (lf 8389615731) (lf 737334)) (node (lf 95668720124038) (lf 53332287332377) (lf 3457297) (lf 95668720124038)) (node (lf 132503030833297) (lf 2007269) (lf 3375457) (lf 132503030833297)))) (node (node (node (lf 1204359) (lf 1396180759362289702) (lf 1925227) (lf 3408241)) (node (lf 113811198697607) (lf 15638012103) (lf 111225898279995991999184976) (lf 10469531676)) (node (lf 121506840682651) (lf 132505178595533) (lf 70926889492541) (lf 15033172035)) (node (lf 8633913990596238000266) (lf 139103322218701) (lf 3440943) (lf 8633913990596238000266))) (node (node (lf 11208417415) (lf 1548349) (lf 9224444023324234498250) (lf 3416479)) (node (lf 7674638256168252833928) (lf 129206509461643) (lf 64329148555347) (lf 13825064995)) (node (lf 2214830097) (lf 1728595) (lf 1056891) (lf 15704342618)) (node (lf 26941189349415) (lf 778319) (lf 3178821) (lf 26941189349415))) (node (node (lf 10403045515) (lf 1548449) (lf 130307900154029) (lf 9664118800)) (node (lf 29139004497941) (lf 15906611405) (lf 2007157) (lf 113261375242286)) (node (lf 1400995) (lf 14295916693) (lf 3187075) (lf 16912449637)) (node (lf 62125695688745) (lf 123709957996704) (lf 3244369) (lf 62125695688745))) (node (node (lf 25839664226311) (lf 1630279) (lf 16175194347) (lf 442392)) (node (lf 6107144219) (lf 8781650092566125297806) (lf 8255332459) (lf 15704342582)) (node (lf 32438747504683) (lf 50033349713947) (lf 3490077) (lf 32438747504683)) (node (lf 63225610018867) (lf 16040927431) (lf 3514795) (lf 63225610018867)))) (node (node (node (lf 1335443) (lf 1531963) (lf 61030076604459) (lf 3539313)) (node (lf 26940249612303) (lf 1044949476249747592) (lf 132507192107241) (lf 15369207836)) (node (lf 8117414157133615939724) (lf 123709085573265) (lf 114852675792889672658288700) (lf 16912449603)) (node (lf 4094042157) (lf 139103053652125) (lf 3244337) (lf 4094042157))) (node (node (lf 22541666230281) (lf 12685107373) (lf 9224444022773874507946) (lf 3359103)) (node (lf 5570224147) (lf 1679437) (lf 138005152948451) (lf 15033720928)) (node (lf 6509830161) (lf 16309199059) (lf 1007727) (lf 15033213024)) (node (lf 11142328842320922066958) (lf 1843297) (lf 3293509) (lf 11142328842320922066958))) (node (node (lf 13624369291) (lf 581699) (lf 139104127393965) (lf 9664413712)) (node (lf 1677910035) (lf 61028331806795) (lf 139104664576213) (lf 15369355310)) (node (lf 1417379) (lf 14967005383) (lf 3326211) (lf 138554169589866)) (node (lf 11879702701) (lf 1089999767986790562) (lf 3342675) (lf 11879702701))) (node (node (lf 43433863553039) (lf 1646791) (lf 1958123) (lf 737304)) (node (lf 6107389979) (lf 53331750412365) (lf 8255266875) (lf 12482797626)) (node (lf 58827831894059) (lf 104576584825607806998102042) (lf 3473695) (lf 58827831894059)) (node (lf 92487031301390908245950482) (lf 130857454813382) (lf 3342691) (lf 92487031301390908245950482)))) (node (node (node (lf 1543626759) (lf 11585104749883086422042) (lf 109412288176132714901618730) (lf 3309941)) (node (lf 88520417992845) (lf 58829979639883) (lf 1085498367919587536) (lf 138548935098396)) (node (lf 1812127759) (lf 132506252353737) (lf 139105067049149) (lf 15369617486)) (node (lf 15906218155) (lf 1135030266232406172) (lf 3522871) (lf 15906218155))) (node (node (lf 1006739467) (lf 139100906021037) (lf 68726792478765) (lf 3473791)) (node (lf 10403111059) (lf 7315496973) (lf 134706483585203) (lf 16107462768)) (node (lf 15100813469) (lf 133055135768722) (lf 2056431) (lf 133055940280416)) (node (lf 1071953480082866342) (lf 106390194929471084095471648) (lf 3342663) (lf 1071953480082866342))) (node (node (lf 42333143965709) (lf 696393) (lf 9298240007367613317292) (lf 128652524994576)) (node (lf 3691175943) (lf 100949364644900102929465358) (lf 205616661282870) (lf 138550143057966)) (node (lf 30239724216359) (lf 14899888278) (lf 3514795) (lf 30239724216359)) (node (lf 16174686383) (lf 958565) (lf 3473755) (lf 16174686383))) (node (node (lf 5301723143) (lf 1630343) (lf 1958063) (lf 15704342552)) (node (lf 85772310036618) (lf 53331750412305) (lf 16980598971) (lf 12483076154)) (node (lf 96218878664843) (lf 68725987057755) (lf 3195173) (lf 96218878664843)) (node (lf 133052920774802) (lf 130857454583974) (lf 3391851) (lf 133052920774802))))) (node (node (node (node (lf 155655) (lf 65424633258007) (lf 16175145161) (lf 3342701)) (node (lf 113809185431687) (lf 7047159881) (lf 70926084186193) (lf 95667980976156)) (node (lf 33537051025421) (lf 62128917192721) (lf 2072701) (lf 138550948364346)) (node (lf 129204361715851) (lf 68725987057693) (lf 3326251) (lf 129204361715851))) (node (node (lf 10134610055) (lf 1126003273486450842) (lf 138004481728715) (lf 3219847)) (node (lf 6493974569610265067656) (lf 99740291233316286277107722) (lf 1990771) (lf 12482723875)) (node (lf 1288081172219478030) (lf 8855378520966094717072) (lf 1139548161054572732) (lf 15033172058)) (node (lf 15906218125) (lf 794719) (lf 3522875) (lf 15906218125))) (node (node (lf 5033517067) (lf 139100905906333) (lf 132507057873069) (lf 9663963152)) (node (lf 14161436819) (lf 14832771277) (lf 1126034063570387122) (lf 11677384750)) (node (lf 417827) (lf 7852433429) (lf 8658067553) (lf 16108003440)) (node (lf 26941189365777) (lf 123709958095056) (lf 3457359) (lf 26941189365777))) (node (node (lf 1171471) (lf 1745101) (lf 7449960527) (lf 286744)) (node (lf 1946378259) (lf 8781650092566125297862) (lf 8389615723) (lf 15033172022)) (node (lf 3288670247) (lf 53332287234073) (lf 3522833) (lf 3288670247)) (node (lf 16174686353) (lf 16040927459) (lf 3408225) (lf 16174686353)))) (node (node (node (lf 1335431) (lf 1396180759362289686) (lf 61030211084363) (lf 3457393)) (node (lf 783705509597364358) (lf 15638077641) (lf 111225898279995991999184944) (lf 113260167282716)) (node (lf 121506840682637) (lf 123709085573321) (lf 68727329366109) (lf 15704342595)) (node (lf 1417261) (lf 123709890863261) (lf 3457327) (lf 1417261))) (node (node (lf 13355901063) (lf 68723570860085) (lf 9224444023324234498218) (lf 3473789)) (node (lf 1204243) (lf 113263389532298) (lf 64329148424243) (lf 13825761358)) (node (lf 6509830173) (lf 63228026200147) (lf 1056887) (lf 16107044954)) (node (lf 61026049810471) (lf 1843423) (lf 3195205) (lf 61026049810471))) (node (node (lf 11476787339) (lf 12685025441) (lf 139104396091597) (lf 102264245534736)) (node (lf 46731190542357) (lf 14832738445) (lf 13724904574675183108148) (lf 11677679662)) (node (lf 1466531) (lf 16443482325) (lf 3195139) (lf 16913309820)) (node (lf 62125695688721) (lf 1859683) (lf 3162451) (lf 62125695688721))) (node (node (lf 43431850270727) (lf 1468213065706651654) (lf 1974511) (lf 12482723864)) (node (lf 50031738724379) (lf 8781650092566125265038) (lf 8255332443) (lf 16107044918)) (node (lf 58827026571307) (lf 104576584825608357357961290) (lf 3359007) (lf 58827026571307)) (node (lf 32439284424723) (lf 15637995687) (lf 3539297) (lf 32439284424723)))) (node (node (node (lf 89070240874630) (lf 11585104750433446281258) (lf 109412288176133265261609034) (lf 3424627)) (node (lf 82209907356971112272592904) (lf 1663051) (lf 132507057856721) (lf 128653330300956)) (node (lf 8117414155484147122316) (lf 132505178595473) (lf 114852675792889672121417788) (lf 13825163342)) (node (lf 11879686315) (lf 1135030266232471756) (lf 3162419) (lf 11879686315))) (node (node (lf 40133852274697) (lf 12685107357) (lf 1941613) (lf 3383707)) (node (lf 5570256915) (lf 5436448843) (lf 138005152948435) (lf 15704342563)) (node (lf 18143888220177) (lf 14295916691) (lf 974959) (lf 15369764960)) (node (lf 97318524510375) (lf 53332555800657) (lf 3342661) (lf 97318524510375))) (node (node (lf 13624500363) (lf 614467) (lf 9298240007368016167116) (lf 123154966773776)) (node (lf 1677910023) (lf 61028331806735) (lf 16980549845) (lf 128654538260526)) (node (lf 1876141) (lf 14967005335) (lf 3350935) (lf 133057014022256)) (node (lf 97318524526737) (lf 827491) (lf 3277145) (lf 97318524526737))) (node (node (lf 3154239499) (lf 1695943) (lf 16040943823) (lf 15033171992)) (node (lf 50031738707979) (lf 53331750412361) (lf 8255135803) (lf 113262180548666)) (node (lf 58827026554891) (lf 1810525) (lf 3490079) (lf 58827026554891)) (node (lf 133603213598867) (lf 130857454813350) (lf 3309929) (lf 133603213598867)))) (node (node (node (lf 4764852231) (lf 138001394393267) (lf 131407546245291) (lf 3252619)) (node (lf 88520417992841) (lf 50033081278475) (lf 1085498367919587504) (lf 11677319203)) (node (lf 10551960966120767406094) (lf 123709085524113) (lf 139104664527069) (lf 128656685744206)) (node (lf 12685025453) (lf 1135028616360984732) (lf 3359035) (lf 12685025453))) (node (node (lf 2885787659) (lf 139100906021021) (lf 110016382146554406048989228) (lf 3506559)) (node (lf 12013723795) (lf 14027432139) (lf 138005018599635) (lf 16241279011)) (node (lf 15100813457) (lf 1744981) (lf 2056415) (lf 138553498501216)) (node (lf 1071953480082866318) (lf 106390194929471083827036192) (lf 3244363) (lf 1071953480082866318))) (node (node (lf 9887797121270329483274) (lf 11953940565911115726914) (lf 1957999) (lf 131951059927056)) (node (lf 10134634630) (lf 100949364644900102929432590) (lf 2007273) (lf 12482723894)) (node (lf 30239724199943) (lf 14094483606) (lf 3547567) (lf 30239724199943)) (node (lf 132503030849681) (lf 1876195) (lf 3490139) (lf 132503030849681))) (node (node (lf 5301985295) (lf 5436416071) (lf 16040714415) (lf 16107044888)) (node (lf 102265051635858) (lf 62127843434513) (lf 16846315755) (lf 15369453626)) (node (lf 129204361732267) (lf 53332555816989) (lf 3227941) (lf 129204361732267)) (node (lf 4094074931) (lf 130857051930790) (lf 3457387) (lf 4094074931))))) (node (node (node (node (lf 9518817198302440800262) (lf 65424633159703) (lf 1908937) (lf 3285391)) (node (lf 113811198713999) (lf 5973286921) (lf 70926084186161) (lf 10469425180)) (node (lf 85837127663781805736280084) (lf 101553901283135817486237712) (lf 68727732084845) (lf 13825065027)) (node (lf 129205167022219) (lf 139103322218709) (lf 3359023) (lf 129205167022219))) (node (node (lf 11208351879) (lf 1126003273486385306) (lf 129207851638955) (lf 3375485)) (node (lf 7674638247921714299016) (lf 129206509478091) (lf 65428794531939) (lf 12483584058)) (node (lf 1318945) (lf 8855446076609906933904) (lf 1139548160517701820) (lf 827482)) (node (lf 8707709976289488486540) (lf 6376087631) (lf 3350935) (lf 8707709976289488486540))) (node (node (lf 10403029131) (lf 1135011022429847708) (lf 139104127639757) (lf 10939924496)) (node (lf 1220629) (lf 15906513101) (lf 1099011914909499570) (lf 102266258800686)) (node (lf 811043) (lf 14832804051) (lf 8657969249) (lf 16241279077)) (node (lf 62125695688749) (lf 123709958095008) (lf 3490127) (lf 62125695688749))) (node (node (lf 1140973579) (lf 1876173) (lf 7449960495) (lf 1335320)) (node (lf 1946378251) (lf 8191291231262545068174) (lf 8389615707) (lf 827446)) (node (lf 7046832169) (lf 1549291054346960968) (lf 3424537) (lf 7046832169)) (node (lf 1466419) (lf 15638225095) (lf 3473761) (lf 1466419)))) (node (node (node (lf 1204363) (lf 1396180759362191382) (lf 61030211084331) (lf 3482023)) (node (lf 927820697673220230) (lf 14027399305) (lf 111225898279995991998988336) (lf 10469720092)) (node (lf 6936696433977169445004) (lf 132505178595529) (lf 114852675792889672658419804) (lf 16107044931)) (node (lf 4094009387) (lf 139103322218653) (lf 3506479) (lf 4094009387))) (node (node (lf 13356032135) (lf 68723570860077) (lf 8781713157805590528170) (lf 3506557)) (node (lf 1543675923) (lf 128656552321162) (lf 111830139851395719213367378) (lf 737315)) (node (lf 2214797329) (lf 63228026183699) (lf 1056879) (lf 16241279066)) (node (lf 11142328842871013457934) (lf 15101321423) (lf 3227973) (lf 11142328842871013457934))) (node (node (lf 13624270987) (lf 1450145) (lf 139104396091565) (lf 9664225296)) (node (lf 14228299922) (lf 8707854109071898132620) (lf 16980549875) (lf 123156980039726)) (node (lf 1859747) (lf 14832803989) (lf 3260675) (lf 131957099724906)) (node (lf 62125695672337) (lf 13060808269526108487714) (lf 3277139) (lf 62125695672337))) (node (node (lf 3154255887) (lf 13893181639) (lf 16175194319) (lf 548888)) (node (lf 6107127827) (lf 8781650092016033906830) (lf 8255332411) (lf 16241279030)) (node (lf 58827831877675) (lf 104576584825608357357961242) (lf 3408159) (lf 58827831877675)) (node (lf 63225878470707) (lf 16040878279) (lf 3162467) (lf 63225878470707)))) (node (node (node (lf 1105927) (lf 11585104750433446281242) (lf 109412288176133265261609002) (lf 3506547)) (node (lf 82209907429036952849072140) (lf 50033081294923) (lf 132507057660081) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 132506252353741) (lf 139105067245805) (lf 123159127523406)) (node (lf 12684992683) (lf 1008927826794610844) (lf 3424567) (lf 12684992683))) (node (node (lf 9664798854) (lf 16980091067) (lf 68727060930667) (lf 3408255)) (node (lf 5570453523) (lf 6241755211) (lf 134706483716307) (lf 15704809578)) (node (lf 10805813393) (lf 133604958691475) (lf 974943) (lf 128657893703776)) (node (lf 97318524477583) (lf 106390194929471084095537232) (lf 3162439) (lf 97318524477583))) (node (node (lf 15944059559947) (lf 680003) (lf 8855504637150434525356) (lf 9664503824)) (node (lf 3691192343) (lf 61028197556239) (lf 1135041812513980628) (lf 131953073193006)) (node (lf 15302230178) (lf 14161600663) (lf 3449251) (lf 138554572243056)) (node (lf 132503030849709) (lf 860261) (lf 3359067) (lf 132503030849709))) (node (node (lf 5301723147) (lf 13893165191) (lf 16040943791) (lf 827416)) (node (lf 102814874558611) (lf 44535523123217) (lf 16980599027) (lf 12482986042)) (node (lf 90068884478223274941366282) (lf 53332555817045) (lf 3522847) (lf 90068884478223274941366282)) (node (lf 102266595197074) (lf 1071984269831225510) (lf 3342697) (lf 102266595197074)))) (node (node (node (lf 4765048839) (lf 138001394393259) (lf 130307900334283) (lf 3342711)) (node (lf 114909770817679) (lf 58829174300683) (lf 1085498367919390896) (lf 11678277678)) (node (lf 1288081172622163990) (lf 132506252353681) (lf 139104664527037) (lf 131955220676686)) (node (lf 15906250925) (lf 1826911) (lf 3391803) (lf 15906250925))) (node (node (lf 1812062219) (lf 12684992669) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 14161207443) (lf 14832738507) (lf 133605898215603) (lf 16241680498)) (node (lf 123156108116112) (lf 5973385299) (lf 1958111) (lf 15704342629)) (node (lf 1071953480082833550) (lf 123710025212065) (lf 3342667) (lf 1071953480082833550))) (node (node (lf 9887797121271134789642) (lf 1679561) (lf 7584211051) (lf 133050571571216)) (node (lf 10330573015638421454868) (lf 100949364644899552838074382) (lf 1999080) (lf 548918)) (node (lf 10846928731713944436742) (lf 14899789974) (lf 3383707) (lf 10846928731713944436742)) (node (lf 11879686289) (lf 1908965) (lf 3539291) (lf 11879686289))) (node (node (lf 96216999387275) (lf 5973286983) (lf 1974385) (lf 16241279000)) (node (lf 102265051635850) (lf 62128917192781) (lf 16846315707) (lf 128655343566906)) (node (lf 129205167038635) (lf 68725718605853) (lf 3326245) (lf 129205167038635)) (node (lf 7852236853) (lf 1908841) (lf 3506539) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 16175145161) (lf 3375473)) (node (lf 113811198697611) (lf 14027399367) (lf 70926083956785) (lf 102265050841116)) (node (lf 85837127663781805736280076) (lf 123709085573325) (lf 70926889492573) (lf 737347)) (node (lf 8633859947400709554314) (lf 123709890928797) (lf 3408175) (lf 8633859947400709554314))) (node (node (lf 13355835527) (lf 1126002723126591642) (lf 138004481532075) (lf 3391869)) (node (lf 7674638256168252850316) (lf 113813212455051) (lf 65428794531891) (lf 1335363)) (node (lf 2214830105) (lf 8855446076609772716176) (lf 1139544861982818492) (lf 1876058)) (node (lf 1433647) (lf 778331) (lf 3547567) (lf 1433647))) (node (node (lf 11476770955) (lf 1548465) (lf 139104127639725) (lf 95667175669776)) (node (lf 15944596496403) (lf 14027432077) (lf 1126033512673722546) (lf 11677491246)) (node (lf 1368227) (lf 16443416787) (lf 3162371) (lf 16242221170)) (node (lf 26941189333009) (lf 1013431976714698912) (lf 3539279) (lf 26941189333009))) (node (node (lf 43431850270731) (lf 125358554317000) (lf 7449731119) (lf 11677319192)) (node (lf 3959660571) (lf 8781587041621250719886) (lf 8389615675) (lf 1876022)) (node (lf 1400875) (lf 51133398212635) (lf 3391773) (lf 1400875)) (node (lf 32439284441139) (lf 15638225063) (lf 3490145) (lf 32439284441139)))) (node (node (node (lf 1335435) (lf 11437512780695877238806) (lf 59930564976683) (lf 3506545)) (node (lf 1187857) (lf 15638012041) (lf 111225898279995991730552880) (lf 123155772080156)) (node (lf 8117414157133615939732) (lf 132506252353743) (lf 114852675792889672658419772) (lf 16241279043)) (node (lf 3020251149) (lf 139103053717661) (lf 3522863) (lf 3020251149))) (node (node (lf 13745036271623) (lf 68723570860061) (lf 9224444023324234301610) (lf 3539325)) (node (lf 3422740499) (lf 128656686538890) (lf 111830139851395168316571698) (lf 1335386)) (node (lf 6509830169) (lf 12470512450370236071954) (lf 1007735) (lf 16912449626)) (node (lf 11142328842871013425166) (lf 1827023) (lf 3260741) (lf 11142328842871013425166))) (node (node (lf 11476885643) (lf 12617908384) (lf 132507057627309) (lf 113259361976336)) (node (lf 1237015) (lf 1695823) (lf 16443662549) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 1098999269653364884) (lf 3293443) (lf 133056611369066)) (node (lf 11216124826914660876304) (lf 16309379299) (lf 3293523) (lf 11216124826914660876304))) (node (node (lf 5301739535) (lf 13893181639) (lf 16175194287) (lf 13825064984)) (node (lf 6107127819) (lf 1712209) (lf 8255266907) (lf 16912449590)) (node (lf 32438747488267) (lf 104576584825608357357895706) (lf 3440927) (lf 32438747488267)) (node (lf 63225610002451) (lf 15235342503) (lf 3309923) (lf 63225610002451)))) (node (node (node (lf 4764803079) (lf 11585104750433446215706) (lf 109412288176133265261412394) (lf 3539315)) (node (lf 82209907429036952849072136) (lf 58829174317131) (lf 132506789224625) (lf 133051376877596)) (node (lf 2214813711) (lf 123709085556881) (lf 139105067245789) (lf 13825253454)) (node (lf 11611234445) (lf 1135030266232471708) (lf 3506487) (lf 11611234445))) (node (node (lf 13422895238) (lf 103916399599773) (lf 68726792478797) (lf 3441023)) (node (lf 12013707411) (lf 5436448781) (lf 134706483716275) (lf 16107044899)) (node (lf 123705863938193) (lf 16309182611) (lf 14093889000144529899614) (lf 131956428636256)) (node (lf 96218744414351) (lf 106390194929471084095537184) (lf 3211591) (lf 96218744414351))) (node (node (lf 24740957921293) (lf 811075) (lf 9298226494919463764140) (lf 15369109520)) (node (lf 3691175955) (lf 100949364644900102929465414) (lf 7986896951) (lf 133052584837166)) (node (lf 1368103) (lf 14899888326) (lf 3482023) (lf 138554706460786)) (node (lf 11879702673) (lf 893029) (lf 3391835) (lf 11879702673))) (node (node (lf 3154239495) (lf 13893165191) (lf 1958095) (lf 1875992)) (node (lf 102814874558603) (lf 62128917192783) (lf 16980599019) (lf 123157785346106)) (node (lf 102816082665643) (lf 53332555817037) (lf 3178789) (lf 102816082665643)) (node (lf 133053390676130) (lf 127558517047462) (lf 3359083) (lf 133053390676130)))) (node (node (node (lf 9597689991) (lf 846779546229620890) (lf 130307900334251) (lf 3449251)) (node (lf 114910844559501) (lf 58829979607051) (lf 1085498367650955440) (lf 442403)) (node (lf 1288081172622163982) (lf 8855446076609906966728) (lf 1139548161054703836) (lf 133054732320846)) (node (lf 12684992653) (lf 6510338139) (lf 3473723) (lf 12684992653))) (node (node (lf 5033287691) (lf 16980091053) (lf 139104396091627) (lf 9663873040)) (node (lf 12013756563) (lf 15906480331) (lf 1126034063570518226) (lf 16912449571)) (node (lf 319523) (lf 6241853525) (lf 16779165918) (lf 15705350250)) (node (lf 1071952929991475342) (lf 123710025113761) (lf 3359055) (lf 1071952929991475342))) (node (node (lf 95118293082253) (lf 1745097) (lf 7584211023) (lf 138548129792016)) (node (lf 10330573015638421454856) (lf 114912858300559) (lf 2056315) (lf 13825065014)) (node (lf 11745419399) (lf 122059885166742) (lf 3326221) (lf 11745419399)) (node (lf 16174686381) (lf 1941733) (lf 3318163) (lf 16174686381))) (node (node (lf 113809185431691) (lf 7047028807) (lf 62129856946257) (lf 16912449560)) (node (lf 102264984453258) (lf 62128917192777) (lf 16846250171) (lf 131953878499386)) (node (lf 102816082649227) (lf 68725987057749) (lf 3211559) (lf 102816082649227)) (node (lf 30239992635415) (lf 1621353596925313064) (lf 3539307) (lf 30239992635415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6632981cb0d99 0xb5a21ec3d70879 0x1d6e17b845f0742 0x6b23aec26906ad) (w 0x18cc2b5475f80da 0x1d8607886f68ad7 0x16123b1c3cf07e1 0xe8c1dd45858c66)) (q (w 0x1d9e2b585e08ecb 0x18c429b47698242 0x18cc2f0476b8aba 0x178431986308edb) (w 0xeec3b8c5370edf 0x166e319859a8ee7 0x181a3bac02305d5 0x1de631887778c66))) (q (q (w 0x15d23bdc2cd04cd 0x1dfe08f877d8ab6 0x181a3c0c181037d 0x18ec29b45858b0a) (w 0x14dc2ad863c8c77 0x18342b845758aea 0x13c437a47838b16 0x3c408f478589de)) (q (w 0xe8c1d387228f0f 0x1e2e0b881ac8f13 0x1e360a581f30025 0x7c42bb86210b25) (w 0xa1c1ae41f1829e 0x1e3e0ea849a8b27 0x1e460dd804d085d 0x4823c9c783023d)))) (q (q (q (w 0x14823cac12f01aa 0x126a3cbc1950332 0x133426147998802 0x1e7618783c88f37) (w 0x179a2aec55d0c49 0x18342e1479f8bd2 0x17162f485c48b87 0x15542ca47a18b1a)) (q (w 0x16563b383b88aab 0x175208dc3a30236 0x1e8e2f085d58c66 0x1e9637a84e50e05) (w 0x16723d3c5590b41 0x1eae2b687a98c52 0x4a3d3c7a70bb5 0x3d407b86af8d5e))) (q (q (w 0x175431247ad8dea 0x1ec636080128f5f 0x4a358c6b10025 0x154c2d946a58d4a) (w 0x99a3d9c57d04b6 0xf241c483850616 0x9cc17147b5878a 0x18de31b85368f6f)) (q (w 0x99a3dac3ad0f69 0x93a3dcc389070a 0x155c2c547bb833a 0x3f400680fa8b17) (w 0x3f6183826681f7 0x165a3dec1e50429 0x1efe2b9820d0ab2 0x18423e0c5550add))))) (q (q (q (q (w 0x4a3e1c48f0ab6 0x156c2c746a18d42 0x1f1e0bc81ba8f8b 0x8fc3e4c1d1049d) (w 0x189e31486268f97 0xee22b9c5590ae5 0x14422acc5590bce 0x16a412d47cd89c2)) (q (w 0xf7c1f085208f9f 0x1d2c36081548fa3 0x53c2a9857c8d83 0xf6c1f084c08aa7) (w 0x1d2e11a82228afb 0x1f4e111804f0441 0x13023eac1810371 0x15742df47d7899a))) (q (q (w 0x1f661e7842a8abb 0x17843edc6330b7d 0x1f7e31485d68fbb 0x13723f0c27305d5) (w 0x170c2b847e3899a 0x1b523f3c2db0fcb 0x77c12747e98802 0x19fc2a0867a8fd7)) (q (w 0xb8c026808a8fdb 0x13cc394408b85d6 0x1b223c2c7850dfa 0x1a7400947ef8752) (w 0x1aae35580128fe3 0x1fce34780e90e45 0x1fd61ed83e1097d 0x4823fbc17f0375)))) (q (q (q (w 0x4823fcc1af0f06 0x155c30547fb8aea 0x1d3423286d48aaf 0x118422e86d28c17) (w 0xdf4391460b8c16 0x11623fec68f0e76 0xc9a3ffc3df058a 0x17da193c25f04c6)) (q (w 0x9dc17545f78c66 0x8bc0b882169003 0x184e30f86129007 0x20160b381e50441) (w 0x151a403c3df08ad 0x142bb88098c42 0x5ac0b9880b829e 0x20360b881b082e7))) (q (q (w 0x151e2a485470009 0xbaa2a4c6270c11 0x64c0c446098056 0x16743148586901f) (w 0x156e2ad85a28b3b 0x18922d1c22f0d19 0x14421848118b36 0x1342184813809e)) (q (w 0x1ddc2df48158096 0x1dde0b381be8b7f 0x17ea40bc1ed095d 0x66c0dd48198c1a) (w 0x7b410a481b832a 0x207e0b88416903b 0x11522fcc6290bf1 0x156c1094495892a)))))) (q (q (q (q (q (w 0x208e20184989043 0x12622c2c5850359 0x18842e548258866 0xc3c1e145cb8b52) (w 0x20a611a8522904f 0xd7a415c4350a25 0x9b41ae482d84e6 0x20c621a848c905f)) (q (w 0x20ce23b827305d9 0xd623dbc4770f6d 0x132426e48358172 0x20e61a28266906f) (w 0x20da41dc4d509b9 0x206420b483787fa 0x3f618580fc907b 0x1eee3ff81a10f75))) (q (q (w 0x163a41fc4ff0851 0x1994009458f8f86 0x1440485a88ccb 0xcc01785a984b6) (w 0x37406f80cb018e 0x7ac40540338266 0xd141e240cb83ce 0xc6413340df86b2)) (q (w 0x13741f0883a8f87 0xf2416183c49013 0x1ece3d9814e9083 0xe5e1cb82630731) (w 0x12fa1ccc5e90c1d 0x1b4324460f8696 0x11c43ec48438d86 0x21160eb81ba8fb3)))) (q (q (q (w 0x211e08e8767076d 0xeda424c6290ad9 0x1f7c31a47718ee2 0x213629b836b1097) (w 0x213e1cf854306f2 0xa5614a829b0b51 0x2146145828707f1 0x214e10587c10241)) (q (w 0xf0c1e281370645 0x115a42ac26304be 0x10d420944578592 0x127a42bc4e308ba) (w 0x3c408e48598802 0x175e42485d690b7 0x2126078836f10b6 0xdba3e1c3150f85))) (q (q (w 0x2176277829901d2 0x127c24c819d08ad 0x17ec30685d888af 0x4c0bc81548bf7) (w 0x13ec19c485f82be 0x47c3b383ba90c3 0x472431c06f05f2 0x13f429f486581ce)) (q (w 0x18fc094866090cf 0x21ae27a851e90d3 0x2a4053801f006d 0x20b61d7882c90db) (w 0x21be272837906dd 0x1b2a1ccc3990bcd 0x133c13345e789ca 0x13240f284c290e3))))) (q (q (q (q (w 0x21d617b848890e7 0x14da43bc12f0ccd 0xe0c3b846358c6a 0x21ee26784be90f3) (w 0x1dc243ec23b0d05 0x16cc12d487f86f2 0x13ec1e7887a8b67 0x21fe272887e9103)) (q (w 0x1db6318876d0769 0x18f2441c2ef05ad 0x14dc10c88858ab6 0x16662d38598910f) (w 0x222629b820b0c7a 0x222e1ab802b06b1 0x852446c2ef05c5 0x29c323488f845e))) (q (q (w 0x18c04881250382 0xee43b3811e8123 0x99c22481548ecf 0x2206368869d1102) (w 0xf0a448c7a30771 0x14da449c2c9058a 0xcc413347798ef2 0x96a224c1550892)) (q (w 0x13ec29f45ad8b5a 0x220244bc471112b 0x112634e86d10892 0x1432440c3ab0d99) (w 0xfea44cc4890a92 0x100426e427784ee 0x2276266886a9137 0x86244fc5e10771)))) (q (q (q (w 0x9a41ad48a181e2 0x229643b83b89147 0x14dc31886330bc2 0x18ce1bc84e50c63) (w 0x1b6436687b91139 0x229e36885410a8a 0x96a454c0f106dd 0xe9c29b45b18b62)) (q (w 0x1db429b48ab89ca 0xb643ee83b88edb 0x21f436247dd80de 0x127243ec0f101d2) (w 0x172c12d48ad8326 0x176e2f485da8b97 0xaaa442c8850a6d 0x22be215842900a6))) (q (q (w 0x21aa442c8850429 0x1dbc1dc486b870a 0xdb23b7c3791156 0x88a425c5371096) (w 0xeb441348ab8466 0x22c61d583c2904f 0xd5a459c2bd0576 0xb40b048b584e6)) (q (w 0x12fc26d83f107e6 0x11c427d83cf0d3a 0x22de20084988d3b 0x47a45cc13b0c8d) (w 0x1f9c08f48bb80de 0x1bc32347e780de 0x5860a38160917b 0xf4226ac3e109a9))))))) (q (q (q (q (q (q (w 0x52c0fc43d1829a 0x6260a4818883f3 0x7da0c3c149030d 0x52c0fa41f78296) (w 0x11561ef845483eb 0x114a22cc3df08b1 0xebc3db445387be 0x203e0a4880e8f6f)) (q (w 0x5d23ecc4fb0fb1 0x94413541758282 0xa8e12982a284d7 0xffa150c2530541) (w 0xf6426543ff87aa 0x10ee1eb843a8997 0x572197c255065d 0x5141e6415d827e))) (q (q (w 0x1e561d18794879b 0x1252417c3ab105d 0xe9c42d449587be 0x21be1cf886e90b7) (w 0x200a0f8c14303e1 0x1394427480389ce 0x21561c38854909f 0x212242fc14910bd)) (q (w 0x5040b9484989e6 0xa56129829482e7 0x21fa431c3a910c5 0xea43f3487f873e) (w 0x1dbe1d1876e8fcf 0x122a7c54f0009 0x152c00245518aa2 0x162a680048a97)))) (q (q (q (w 0x53a2a6c577029d 0x15ec0a745778af2 0x15e62d5825a829f 0x136212dc5af04b5) (w 0x18f429b44d98c3a 0x14de31c85368af7 0x15922b3c6290acd 0x18342b045658c3e)) (q (w 0x15a62f485688ac3 0x17b22b1c5a70ac5 0x18842da45a78c42 0x152e311854a8b57) (w 0x15e22bbc6230aed 0x186c0a745798c46 0x16b630d85ac829f 0x96a002c6050009))) (q (q (w 0x177c2e7425b8c0a 0x153e2ef854e8b5f 0x157a2d8c5df0b61 0x16942c1455f8b4a) (w 0x15462d285508b07 0x4a0a3c1470025 0x524009414d829a 0x52e0a580128293)) (q (w 0x4a0a8c1510025 0x1af400945a58d4e 0x173e35c80128b6b 0x4a2efc6810025) (w 0x191400945e98d6a 0x2e00581548027 0x552007c00f02a9 0x95c1e640118022))))) (q (q (q (q (w 0xf6c1e8415587a6 0xf461628494879b 0xd6224ac3a71091 0x4c443145ed8756) (w 0x18362a1887e8c0b 0xf0a30dc5430edd 0xeac44b461d857a 0x18863ef85c08c3f)) (q (w 0x52a311c0eb111d 0x61a314c00f0016 0x13c07c4639809e 0x6540c3463d8446) (w 0x304322c2270446 0x175c08f4681801a 0xc5445386d48d4f 0xd1430746b5858a))) (q (q (w 0x1ae63f2811e8c1f 0x1bc07486bd85ba 0x4ec09c86470d06 0x11ac29f476f824a) (w 0xb8c02682ac9093 0xf9426e42e385d6 0x22d4364486386ae 0x218c307487f874a)) (q (w 0x14fa431c3450696 0x201a447c35707da 0x22fe24c849f033a 0x182c42b88190a6d) (w 0x21ea460c6d30daa 0x223e3688267111e 0x230e29181a108a9 0xcc4447486b90d6)))) (q (q (q (w 0x22d2447c6d104ce 0x1ebc1b748c58662 0x8bc1be80eb0a26 0x231c42a8682918f) (w 0xa6436286d5086a 0x13d436c86cb0d92 0x99c44784df09fa 0x223e30f86d30da2)) (q (w 0x93a464c4cf1135 0x232444748cb847a 0x99c46286d104ce 0xcc443f488f8da2) (w 0x1b4413386cb111e 0xc7445e82d8911f 0xdf442e48bd85de 0x223e1d5888e918b))) (q (q (w 0x22e2466c5570919 0x17743be811f00de 0x210409280e910ba 0x233e1c5868306e6) (w 0x1f7c46281390d05 0x191c03782d90b82 0x233c1e182ef062e 0x234614c84631082)) (q (w 0x234e2fb83cb0825 0x187c36988d1111d 0x235615e87b691a3 0x234436483070786) (w 0x17c2468c3ab111e 0x14fa2f8c1550aa2 0x15442e848d78756 0x4400587f08ba3)))))) (q (q (q (q (q (w 0xca426148d9801e 0xbec35c82d891b7 0xb1445846b980de 0x234436c8389113a) (w 0x4b435c488f911e 0x115e200845691a3 0x1b2a46ec2350a49 0xe9c365488f911e)) (q (w 0x1b52447c88f11bf 0x1b64470c5411192 0x232443548e3870a 0x238c47086d909ea) (w 0x187c3688267099e 0x11ac22b48e1911e 0x1ee445386d508af 0x1ad430f86d10592))) (q (q (w 0x1ad41e1888f11c2 0x187e1d5888f11c2 0x1ad631d85730239 0x704447c229049d) (w 0x238e09487e6914f 0xb5a14ac32d0529 0x35435a48e584d2 0x23a63d7836c91cf)) (q (w 0xa64286855d05ad 0x21fa2aec45f086a 0x14fa43fc6cb073a 0x13741d5835707d2) (w 0x1b44133834b068a 0x23b636888d891d7 0x8bc07588e90f99 0x170c16e47cd89d6)))) (q (q (q (w 0x188c255836c91d3 0x1ea43ef84ab8a22 0x13ac3b586350c4a 0x1b0a477c0eb045e) (w 0x23be47788f189ae 0x16fc16b48f38d8a 0xf2247ac45f0912 0x23d417782fb1172)) (q (w 0x13fc36984350532 0x22d4364845f11e6 0x1a0c30f86d70daa 0xd5c13484dd07fa) (w 0xd141b9889b0a76 0x1b2c1c383850db2 0x1b4413388eb0696 0x1b44133834510fe))) (q (q (w 0x22e6067835c90ff 0x17ca475c025028d 0x1343f848f38b62 0x18ec2e288bc91ef) (w 0x1f361be87cc917b 0x23e60ef8231049d 0x12223bcc7790911 0xeac1e248fb886a)) (q (w 0x14fa47fc87f11fb 0x240e1d6890188ee 0x2362482c4710a7d 0x1b44269851f088e) (w 0x241e1d5890491b3 0x24261e1813b0645 0xeac47f884910fe 0x242e19488b491ff))))) (q (q (q (q (w 0xeb429f847711fd 0x230c28f48ff91fe 0xca41ac48c389a6 0x14ec48483c4921b) (w 0x126a484c8ff10fe 0x1004476824d0886 0x14ec48483c50a72 0x22f2487c87f11fe)) (q (w 0x1b4c231829911e2 0x187c36b8909121e 0x14ec1e186c909be 0x23ba45ec8ff10fe) (w 0x23be09c868306fa 0x7b408e87ab0c45 0x1a0c36180e901aa 0x242609281390cce))) (q (q (w 0x12ae1be80eb0955 0x1b0c07484d711cd 0x49409c86670d06 0x242436284ff0c16) (w 0x7b444448e789be 0x199c36184d701aa 0x13dc27c860b0d8a 0x22f441388e70db2)) (q (w 0xf1426f861f0dae 0x1b2c43f88ff0a76 0xdf41b6487f91be 0x172c19748bd81d2) (w 0x118c14c884c8b97 0x237e00d826a909b 0xbdc22f82d90eb6 0x117c17b876c91cf)))) (q (q (q (w 0x6c2a885b88edb 0xb64473832d007a 0x13ac1b5836f0eb6 0xe4413348e785ee) (w 0x1a0c29288ff871e 0x21f636880e910fa 0xca4214829306d5 0x1a7634e83cf08e2)) (q (w 0xd5a0f0c1e111d9 0x24261b582690652 0xd741ab80bd0671 0x11ac20183f0921f) (w 0x78c127491184e2 0x245613883f09227 0xcba48bc3cf1221 0xa2c24d49198166))) (q (q (w 0x16bc2f7491b893a 0x104c0598155065e 0x17542fb886f06d6 0xdaa2d7c50d0c4a) (w 0xb5a48cc86f1232 0x191a46fc2d911be 0xbbc17c849d03c6 0x24642ec85c311be)) (q (w 0x15e412d85b70b9a 0x1b1c36785af086e 0x1d8a48cc29908d6 0x13ec34e476388e2) (w 0x247e0f1849e923b 0xf400d80b30be1 0xb641b7836b0826 0xcbc12c88de9243)))))))) (q (q (q (q (q (q (q (w 0x142a585cd0b6e 0xdac01e801b0166 0x175416b82d906de 0x161da85e10fb6) (w 0x11c412cc3cf0851 0x173619884be8a97 0x173246fc9170da5 0x9aa2e6c4f509a2)) (q (w 0x154c2fa49238002 0x17d613883568aa7 0x11240cc825d08b1 0x11c41e782590862) (w 0xfec14483f2924b 0x24a611a8224924f 0xf3c12c82bd115d 0x24ae13c835c84b3))) (q (q (w 0x472496c1f9044d 0x794105492f8b2a 0x24ce07b82249263 0x18e2340c0c30d01) (w 0x243a49ac2230326 0x243a49bc25f050e 0x237a49cc25f04e2 0x100c45f48df88c6)) (q (w 0x2432201c25d08d6 0x97c41d493b819e 0x53c2c08174927b 0x15662ac863a8b03) (w 0x582479c8f307fd 0x24fe1f983f1005a 0x126c24c81e10641 0x2506220842883c3)))) (q (q (q (w 0x24524a1c40704cd 0xd2c41d4915880a 0x251e200889b128b 0x252612f84071075) (w 0x20ea4a5c4410931 0x594479494d880a 0x23ce014816082cb 0x9c44a7c35d07ee)) (q (w 0x89405f81f892a3 0x106c28e89538442 0x97c145883a8837 0x18dc30984ac8a3b) (w 0x25561fe83f0895b 0xda41ab82690eb5 0x110c47643698652 0x20ec13181e112af))) (q (q (w 0x256e200894912b3 0xb3c368845f0daa 0x1b444ad495d8a7a 0x256e482853d059e) (w 0x155c28688370911 0x17962f186270bca 0x18ce17b88f10c65 0x24144ae895b0daa)) (q (w 0x1b5c36586cd0db2 0x1b442008958906f 0x117c31949598a72 0xb3c49c89590daa) (w 0x1b3436586d90dae 0x1492319c8370a76 0x20de27b84470486 0x126c4acc1df11d9))))) (q (q (q (q (w 0x11c421f840112b7 0x1a0c41b88ec92bb 0x18c24afc37306f6 0x257c17b863189d6) (w 0x18cc4ae86d508be 0x23c436b86cb0d9a 0x98c43f46338dae 0x117c3f4495d84be)) (q (w 0x20fc47786c492bf 0x1b6436b847107ca 0x224c459895f1082 0x1b2c487828910fe) (w 0xeac4ae86d11076 0x13dc483483f8c66 0x18ce319883f1167 0xbdc21a84a91131))) (q (q (w 0xa6423186d51182 0x1b2c2758379109a 0xff420086d30dae 0x12942fb88568953) (w 0x10d424488990c0e 0x12a420086d505ee 0x118c36b84eb07fa 0x1b2c1bc86d30532)) (q (w 0x1b5423581e0894b 0x13242868433086a 0x20ec26e825f04c6 0xb3c368876b0c4a) (w 0x1b4c23186d709d6 0x1b6425286cb06f2 0x1b5c47886330d9a 0x129612188ec83c3)))) (q (q (q (w 0x149c29d84d3121d 0xdec34184a50a4a 0x239a252c26906e6 0x10cc252876d04fa) (w 0x1b5417b875b0912 0xa6434d86c70802 0x181c1fe81e10d9a 0x18ec2ed85c50ed6)) (q (w 0x13ac31986d308c6 0x21f2254c6d70d96 0xdbc1b583690a76 0x1b5c47884a886d3) (w 0x20fe22688ec8953 0x1234244827f02c9 0x20fc36a82f70eb6 0x59636386cf0866))) (q (q (w 0x12641f882ef11c9 0x12943ad487d88d6 0xddc0b2887d0daa 0x18ec30385c506ea) (w 0xf3436b84eb0ed6 0x18cc369829908c6 0x12a40f086cd0d96 0x24e429e8914894b)) (q (w 0x1b5c47884a49133 0xda443e86d4894b 0x226413382b102ca 0x181c2e285db0656) (w 0x1b443b5863b109a 0x118c1e686d709d6 0x1b2c31986d30532 0x137426984a50d9a)))))) (q (q (q (q (q (w 0x1b5c47881e10952 0x9a417788f482cb 0xeac467890f1162 0xff420086d5086a) (w 0x1b444a6883b10fe 0x1b2c31986d30532 0x78636c816512ba 0xf1448782690edd)) (q (w 0x1b4420287b90756 0x18cc369829908c6 0x7840b2895d0d96 0x9a444188b086d3) (w 0xeac44c894f0f72 0x13ac368863b0b8a 0xa6423183cd0dae 0x78436586330da6))) (q (q (w 0x1b5c478816506d2 0x786195829482cb 0xdb214ac4ff0a7d 0x13dc29f436981e2) (w 0x252a254c471094b 0x2441dc46338f86 0x155c2f182d9091e 0x1f7c16082bb0b86)) (q (w 0xbdc14988af0bb2 0x1b5449284490d3a 0xf3c2388401080a 0x13ec2978533059e) (w 0x5941fe86d906f2 0xf3c238893e8123 0x1a76224891c8583 0x1b2c0b280910581)))) (q (q (q (w 0x96444e40918d9a 0x13ec23884050892 0x133416784dd0583 0x247a048c1650122) (w 0xbe436a864708d6 0x1b1c00282ef05ee 0x14cc0b284a30d36 0x68429140058a5e)) (q (w 0xb6408b836e8893 0xee430387db0baa 0xbdc21a85e50912 0x14cc3f483790532) (w 0x45e1fe86d30a5e 0x16bc2ea833d06d5 0x179428683b50c4a 0x14bc29982f7086a))) (q (q (w 0x123b7c3790532 0x1b641bc86d30532 0x16bc2198918800b 0x594251836306c2) (w 0x1433383790532 0x1dbc36a852f0a66 0x1b6408b84dd0992 0x160b284a30da6)) (q (w 0x23b208bc4330a41 0x234c30745af847e 0xb2424482670c0e 0x16bc29185210866) (w 0x14cc36882f7080a 0xff427a82990a5e 0x1fa40b284cd09ba 0x1426684dd0da6))))) (q (q (q (q (w 0x1604886cd02ca 0x1b2a048c0d50239 0xbdc47d4005800a 0x143417788248edf) (w 0x13942f08625076a 0x1a7436943b586f2 0x17543b5846311be 0x226c23584c9076a)) (q (w 0x5943b686d50802 0x1b341bc84e5000a 0x1b4c219891c876b 0x176c17b876f0912) (w 0x1dac31d86d50c0e 0x5941fe895f0802 0x1b341bc84e5000a 0xbcc13e82d68d3b))) (q (q (w 0x21bc19e80b30b96 0x1b4c14c884d086e 0x13242868433123a 0x18942e285db09ba) (w 0x1b1c367876b0c76 0x139400281650946 0x1a741da86cd06f2 0x1b4c1e7893e8167)) (q (w 0x1a74059845b08c6 0x1262059c6d902ca 0x1b2a1dac46912ae 0x16bc08b40b38166) (w 0x1b4a08bc6070912 0x137436584ef0582 0xbdc08b876b099a 0x13d400286cd059e)))) (q (q (q (w 0x133426e895f07fa 0x13743f480b302ca 0x160b280b3099a 0x22c41e481370735) (w 0x101430f40b38756 0x245208bc00502ca 0x187c160c3cf08e2 0x248234ec00502ca)) (q (w 0x18943ed85d50bee 0x10d414c855d0a1a 0x1a6c363869d0da6 0x132422f86d90946) (w 0x1b2c0b2811709ba 0x9744ae80b2822f 0xbbc0b280050c3e 0x179c08b82fb0c8e))) (q (q (w 0xed420140b38db2 0x2cc36a87c3080e 0x59430f895d0da2 0x4e41e240b3800a) (w 0xdcc1dac3ab022f 0x1b2c002837d0d06 0x1372059c0b30db2 0x2cc2aec4cd080a)) (q (w 0x160b280050c3e 0x12aa059c2a50f6d 0x10043054165845e 0x11dc13983f08957) (w 0x1a6e47886d68bcf 0x1edc149890b06d5 0xccc01180da8d3b 0x9cc133835d05d6))))))) (q (q (q (q (q (q (w 0x1b3e36888b51272 0x1db613a877506b9 0x1a721c7c38f11b1 0xff42f3469d89d6) (w 0x1434e86c88eeb 0x1b5c275863b0bb6 0x116c05986ce8d3b 0xf3425585e68167)) (q (w 0x14364869d0166 0x12ae03f82ec8167 0x9cc487834511b1 0x1b5a34ec4f7116a) (w 0x1a6c05982ef0c62 0x1fc3f846318d9a 0x21dc44846cf8106 0x1b3c176829306d6))) (q (q (w 0xd1c199889b064e 0x22d41398329121e 0xbbc36b84eb0d9a 0x1a6c059863108b6) (w 0x99a059c0050d92 0x13dc1c7433389a6 0x18c64618266871f 0x1b2a34dc28b09b9)) (q (w 0x23dc17540b38166 0x209613987b70eda 0xd7243bc0bb0445 0x22d41398825017a) (w 0x97c136890e904b 0x11cc152894090fb 0x220e14982e8854b 0x132e2d886190995)))) (q (q (q (w 0x1436484f51201 0x179417788248c33 0x137c00286c908ee 0x224627d86d3086a) (w 0x11dc41282ef1149 0x1b5427d860b1122 0x1b2448080050d92 0x132a412c6d9000a)) (q (w 0xbf41a0c1fd0682 0xba2448c5130a1a 0x11cc36787f10552 0x21ee198887a8fe3) (w 0xd0628983410a19 0x186405988250d99 0x12d42f346198166 0x2cc200889b116a))) (q (q (w 0x2ce00286c90c32 0xb8a30cc27305c5 0x684127482584da 0xdbc2eb81229133) (w 0xaf441c48a581e2 0x1b241d780b29183 0x10042f340b3800a 0x1b641bc86ca9187)) (q (w 0x22d2467c0b30d9a 0x9cc1d7835d017a 0x23661e688c291a7 0x237e06080b91059) (w 0xebc3f886cf1001 0xe3c48746cf88e6 0xdec34183af04e6 0x1b2405986cd0d96))))) (q (q (q (q (w 0x23cc1ae40b3800a 0xe3e23b827307f6 0x2cc1e687f1875e 0x2ce46780050d92) (w 0x2cc472c4f50a7d 0x55420c40b3919e 0x1b241d780b2919f 0x143648477000a)) (q (w 0x239e1d683c88167 0x14364895d01fa 0x23be05981370da2 0x23c6136833706ad) (w 0xf0a479c78d0445 0x2cc4ae80fd075a 0x23d636880050d92 0x22e136876d0115))) (q (q (w 0xeb447a838b10fe 0x1b24059895d01fa 0x9b647786d1000a 0xf0c13688d50735) (w 0xeb4368895d01fa 0x9b605980050d92 0x9b243fc7a7042d 0x9b600286c908ee)) (q (w 0x3f41e1887d0f71 0x1b241d686d112ba 0x9b613680b3000a 0x187c47886cf0115) (w 0x1b444ae80fd04da 0x2cc00286c9075a 0x9b430f825d104a 0xeb4368895d01fa)))) (q (q (q (w 0x11dc05980050d92 0x1272002c0050d92 0x1b54045c83f12b2 0x2ce2a186d90a8a) (w 0x1494291844b0665 0x9b636884070b5e 0xdcc199c0d50929 0x136c29386c30cce)) (q (w 0x125c2d7824f024a 0xa6427c86c5107e 0x256c36484f70da6 0xd2c133444b907e) (w 0x16bc16185210d87 0x1b44145849304da 0x9b441f895a84db 0x1b54059844b04db))) (q (q (w 0x1b342a186d90a8a 0x16bc26d85208167 0x2ca225c5390922 0x1b342a286d508d6) (w 0x15043f440b38d96 0x127a2d7c0050923 0x150436a85af12b2 0x1b622d7c6d9000a)) (q (w 0x24fa248c0050922 0x256424d8443079a 0x142a086d511da 0xc5418c88e10922) (w 0x1b642a086d50b5e 0x234218ac0050166 0x199c341864701d2 0x1429681390276)))))) (q (q (q (q (q (w 0x16be20287b88633 0xc6414c84a50da5 0x1b2436583c90c8f 0x199e00283150166) (w 0x1b443dc86470789 0xf12323c6d50d92 0x1b4c28b82990632 0x214a341c4f709ba)) (q (w 0x1a0c29f46c581aa 0x1b5433386470516 0x1405986c90d96 0x146c44d4647862a) (w 0xf0c3dc84070932 0xc5400280b30da2 0x17142fe46678c8e 0x1b3e269889a8d07))) (q (q (w 0x199c3f4c6d10f86 0x1405983150c8e 0x191e35388c4862b 0x1504333c46b0da9) (w 0x11c436946a7800a 0xf2418cc3190532 0x1b2400280b3062a 0x199e18a86670d96)) (q (w 0x1a6a369c55b042d 0xf1234dc61f099a 0x1b643f486d50632 0x199c36586c90d4e) (w 0xc6600280b3062a 0xc64364c9370f71 0x1a9c36c86d10d36 0x1405983150cce)))) (q (q (q (w 0xc3436782668167 0x1b64236808b0612 0x1b442a285430daa 0x127a184c0b3000a) (w 0xf242368491049a 0x1b642a086d5061e 0xc2436680050166 0x1ee443e80b2861b)) (q (w 0xc2436686d1061a 0xf0c36887b90aba 0xc5618683090d9a 0xfec18cc02901b5) (w 0x234c13983cd06ba 0xc2c18388e10d3a 0x1b34059830d062a 0x11cc31844918612))) (q (q (w 0xc3c1e084910a72 0x1ed418a83070616 0x2cc18486cd061a 0x20fc25040b38da2) (w 0x10041f8430992b2 0x22c2258308861b 0xc260ce85208117 0x2cc00285451101)) (q (w 0x126c1df8898862b 0x14f447681df093e 0x1b642a186cd0802 0xc5436a80b3000a) (w 0x14136808a800b 0x14ec29e83150daa 0x13fc48240058166 0x2ce1d7853e8117))))) (q (q (q (q (w 0x3ac1b6426d88e6 0x112e1fe848e862b 0x124601480bd028d 0xd72250c15f0379) (w 0x60c217466784ea 0x1a760c082268d37 0x20c2353c3cf0861 0x138c41546cd88ba)) (q (w 0x1b6627988a88da3 0x153e07680ef0a9d 0x1fa61c5838704cd 0x3c35048258786) (w 0x582350c6e70022 0x1a820dac025036a 0xf2c4aa46a18016 0x20c611d85249057))) (q (q (w 0x1812040c0810379 0x892302c52d01e2 0x7540dd483f8302 0x226604382ec9103) (w 0x203e0de880f037d 0xaaa454c2bb0559 0x2346218842b057e 0x1b8a350c6e70d41)) (q (w 0x77446548d5825e 0x23860f982229197 0x21b2477c23d0d41 0x1492054c0a9051e) (w 0x882147c19b033a 0xfe247ac225017e 0xe9c08f48f78802 0x204436848fb81d2)))) (q (q (q (w 0xbaa408c22f1006 0x137213ac2750106 0x12441ae4901928a 0x163c0d7490586ae) (w 0x1b340b885848b1f 0x242e05d814a8b0b 0xbaa48cc1f5098d 0x10e428748a99152)) (q (w 0x5240a381be923b 0x24960cc849a9243 0xfea4a0c47b0fc1 0x5c439a494582c2) (w 0x11dc400494b8dee 0x16762ce82129003 0x99a4a6c27307f5 0x9cc4a2495584e2))) (q (q (w 0x1484164839492af 0x72c325495b8a46 0x257e239829492bb 0x179a4b0c1ed0411) (w 0xd724b1c3db07ba 0xf4c405496584e6 0xa241ae496784ae 0x25ae0d0845892d3)) (q (w 0xfea2cec59d0361 0xd62012c025004e 0xc0c3a9496d8186 0x25c6236853e92df) (w 0x84a4b9c40107e5 0x3f2115c1e70456 0xab24bac3c9070e 0x114429249778846))))))))) (q (q (q (q (q (q (q (q (w 0x25e613787b888a3 0x15602a80571015 0x18a422382390a41 0x30c26e81f507ba) (w 0x15e26684c1097e 0x202e21582bf0861 0x25ee03d806d0c9d 0x1fea3f7c7ef0009)) (q (w 0x39c345497d80f6 0x39c34a497f8de6 0x150424449818dfe 0x261617b82d89307) (w 0x89243ac54510e9 0x25ae405842b12d6 0x1972410c8210af5 0x13e446e498783ae))) (q (q (w 0x3c00585b491bb 0x74400549898e8e 0x3c00586a49317 0x11e40dd46a58df6) (w 0x263e31082d8931b 0x2c0a481470371 0x1244754991801e 0x1a92475c1bb0372)) (q (w 0x13f40fc46a58022 0x23aa4c9c225043e 0x444c8499591ea 0x26564ca82249323) (w 0xd1419c499782ee 0x16fe2df82d89333 0x201a4cdc46f0371 0x267624d849f058a)))) (q (q (q (w 0x267e11381950445 0xfca4d0c3cf07f5 0x9a41fd49a3879e 0x269e11c8952934b) (w 0x11d40bd84470855 0x206c11249a989ee 0xc0c38e49ab82ee 0xdec34c49ad85f2)) (q (w 0x1f0c24f49af86f2 0xc96192877a9363 0x1dee37b837b0d0d 0xb624d9c29905ad) (w 0x23a42ec49b58532 0xfe2474c36b04d2 0x13f447049b788e2 0x1a341c1872e91c3))) (q (q (w 0x21041cd49af935e 0x133429049b9878a 0x87c05d89929377 0x26fe1648454937b) (w 0x236a3c0c4750f01 0x97c1cd48db8992 0x26bc3fe425d84ba 0x14844df85228ffb)) (q (w 0xd6444580da935f 0x270601284a0937f 0x270e18b831b04cd 0x271601180290379) (w 0xee24e3c2630641 0x1f0c20149c985ee 0x11ac24d440384be 0x66c4e6c4011397))))) (q (q (q (q (w 0x22de23588b6939f 0xf0a18ac4f30629 0xa641b749d18f86 0xf141a589b893a7) (w 0x10d43bc49d58a76 0x5c420a47798a82 0xe741e1878893af 0x250e220894293b3)) (q (w 0xb9a4edc40504cd 0x127a172c2e50a7a 0x13d43eb42e788da 0xb601689048faf) (w 0x277612f82630645 0x6e24efc2990ea1 0x11d4252404b8096 0x2506043894093c3))) (q (q (w 0x6f23c8c1830f21 0x49c048404b8096 0x3c00885e88123 0x26ea4f1c73f0016) (w 0x5fc48549bb89ea 0x14fa4f2c223044a 0x160c2de49e788f2 0x27a60ef86a08b7b)) (q (w 0x27ae37582f70dbd 0x1b7a452c4f31149 0x11943c549ed80f6 0xf460ce83d08f17) (w 0x152a4ccc0c11331 0xebc419454b89f6 0x27be27c853e9067 0x1b6245ac3af1169)))) (q (q (q (w 0x150436646d9874e 0x21d622f88748d9b 0x9d2252c4690949 0x443144275875e) (w 0x8ae273822a8c53 0x199a02bc4f500ad 0x15043684667875e 0x253623b894c8da3)) (q (w 0x22f242ec3a510b9 0x139431148bd874e 0x22ee1d488ba8c47 0x1e1a462c3a51189) (w 0xebc3b64787874e 0x252613089488edb 0x1243ec3af10f9 0x117c4c249f18f12))) (q (q (w 0x259e0a28966930b 0x250a4e4c5451391 0x13c44eb494387be 0x1e4623a879093af) (w 0x231a2e5c2550b95 0xebc30c48c789ce 0x132e1ec84ca8c33 0x20423b7c5450edd)) (q (w 0xebc4b248118a82 0x255e23b895692cb 0x1ae2426c4ef1099 0x13ec12c46b98752) (w 0x18ce234863284b3 0x1de220dc5150835 0x13d4435451588ba 0x161623285848ef3)))))) (q (q (q (q (q (w 0x17920b2c4eb02c9 0x13e449445e58a82 0x22f627288bc90d7 0x2612478c3af11e1) (w 0xe844e449298742 0x272623289d6930b 0x1dba30cc4770c31 0xebc4a0476f88c6)) (q (w 0x22961d388a49283 0x1ae2426c3a51099 0x11c412c46b988be 0x25660ec895884b3) (w 0x161228ac4e30a29 0x66422a45858a82 0x1a9637d86a493af 0x27ce39082f90cbd))) (q (q (w 0x6e402581990311 0x109e21381ba8313 0x22ba4fac2bb0555 0x27e613289f787be) (w 0xf7c24d49fb87b6 0x10d420a49fd87ba 0x13e02788ea93ff 0x98c1a283230785)) (q (w 0x154c1ff4a0184be 0x194c17d87148aa7 0x11ec04486089407 0x10ac4058458940b) (w 0x3c008892088b3 0x10624c5c1d11316 0x8c44c84a078532 0x282e21f88dc9413)))) (q (q (q (w 0x1062506c4fd0441 0x6641104a0f8bf6 0x3c008814c9423 0x51a509c3db0016) (w 0xd1c26a4a158022 0x197417d871e89ab 0x1a5c1be872c942f 0x259e0f789669433)) (q (w 0x286e1d6847b0a7d 0x13fc0c084751329 0x1ffc1f782e4943b 0x31c06480548fff) (w 0x154202ac107020a 0x1542063c0e501c6 0xbbc3db40c981a6 0x1b442a486cc81c7))) (q (q (w 0x11bc0ed81ba81cb 0x287e238842e8a93 0x206a510c4f90a41 0x288e11082270092) (w 0x10aa512c4750861 0x1442513c459033a 0xc3246dc36d11b6 0x7b4105430d8a72)) (q (w 0x3c00886649453 0x199633b800b0cee 0x1a0627e86810985 0x28ae008800b0291) (w 0x1aaa516c3af0e25 0x1c64008800f0016 0x28c6073868c945f 0x882519c11f0f0e))))) (q (q (q (q (w 0x39c3494a3589f2 0x1ea4109821502e2 0x1c8a51bca330ada 0x85a51cc7150532) (w 0x3c45184a3b89e2 0x28f614c84949463 0x51c47689591335 0x44007800b0292)) (q (w 0x24fa4acc3df089a 0x8d451a4a3f88d6 0x25640d38a3e946b 0x113450989598802) (w 0x290e11a8a209483 0x69c522c401147d 0x2642524ca13148f 0x23b40ec846f13fa))) (q (q (w 0x20e444548ed9492 0x272e26d89ca9497 0x1482526c0710e3d 0x23b411f81df1396) (w 0x5c437445219482 0x14e43cc49cb8db6 0x290447681df0a42 0x4400586b08a43)) (q (w 0x1c01646b1801e 0x118c4d9402d8a76 0x26ce07486868f33 0x26d637489b50dbd) (w 0x2906096812f0ca5 0x293e0d687830f0d 0x1ac2009c00f0025 0x444c446b18e66)))) (q (q (q (w 0x6b43d082d89313 0x293e0368a4e8f43 0x1da2173c31305cd 0x1af23b4c98500f6) (w 0x39c04846bd8752 0x294e03d871494a3 0x2956233807b0ff1 0x137252bc5d71179)) (q (w 0x275252cc3e107ba 0x275629d83c50a2e 0x296e23384650e35 0xd6252ec1d7049d) (w 0x7741274a5f8176 0x13cc43f836e94c3 0x3c4036811e90ff 0x11940b88a4e94c7))) (q (q (w 0xe041bf85b0949f 0x9de0af82768703 0xbfc24482830775 0x288a1ddc5350a66) (w 0x20c400453582fe 0x200603188828107 0x1fda441c1830375 0xde41dc47f780fa)) (q (w 0x299604381ba9447 0x16e62a885b904d5 0x299e4e681991339 0x15ea534c31d0939) (w 0xc441e446d38da6 0x270a536c3ad14d7 0x29be1e483c5070e 0x29c6289840f06dd))))))) (q (q (q (q (q (q (w 0x236a422c1671089 0x24a46dc6270fbe 0x17844c24a73805e 0x29de187885894eb) (w 0x29e610b87ab0245 0x288e2a083031445 0x151a53dc9c30791 0xa042d44a7d81b2)) (q (w 0xe41a180ad0032 0xedc1dc8511056e 0x41c082811f023a 0x15a42b9879f0c4a) (w 0xe0c10a85a10b36 0xe8c273822f01ce 0xde449740398a86 0x2b62a183a301e2))) (q (q (w 0x1134292891b11fd 0xade2eb885c820b 0x26c21a1c0fd0785 0x13b440e4569880e) (w 0x13d42668522903b 0x146e28d84dc9237 0x22ea53fc43310e9 0xa8a2bac45f0aea)) (q (w 0xbbc45b42a39246 0xf2c4e449238866 0x1a9e27d86a69503 0x29f2173c1e305cd) (w 0x56406540d781ae 0x29f60b4816f02b6 0x20823cec3ad0f39 0x15a410c46502e2)))) (q (q (q (w 0x11a424e4057879e 0x2a163c181ac9507 0x139c1bc80f111b5 0x1ef627380f10f7a) (w 0x10ba543c2990db1 0x1e1a544c193033a 0xa6440f4a8b80f6 0x105a40fc46709e6)) (q (w 0xc6c3dc48019002 0x1c7a546c3c9078a 0x1ca2547c74f08c6 0x1cb2548c4e309ca) (w 0x5fc4994a9389c2 0x2a560cb81129267 0x1e0e09087830361 0x236e2b684e511b5))) (q (q (w 0x128254bc0890379 0x2a5411244a18112 0x2a4e2728a92952b 0x6fa4e7c1a1139d) (w 0x119c4be40898112 0x2a6604e854892fb 0x1c7254dc45d0e55 0x1baa54ec46308ba)) (q (w 0xbdc32d4a9f8802 0x1d5a550c9ad0c9e 0x2a4e549872f09d6 0x1cd2423c0e9108d) (w 0x14ec3e94aa389c6 0x1bc23187fa8fa7 0x2a9e2a08736954b 0x5dc554c1d30375))))) (q (q (q (q (w 0x2ab603d81209557 0x2882515c00f1455 0x1f5a1f0c3e107be 0x3c07c4a219426) (w 0x13bc3a74aaf8022 0x8e45084ab189d6 0xdec4234a118a76 0x26263a38988908f)) (q (w 0x14ec5098a2b0855 0x118438e4ab38a7a 0x23342b84ab588ce 0x26141cc8874919b) (w 0x197c1bc8650956f 0x1a54074872a9573 0x18a451582269577 0x2afe15b88fa957b))) (q (q (w 0x1ad2560c77d11f5 0x1cba561c0f109e6 0x18a45104ac589ce 0x2b1e2b988fa9443) (w 0x15643ef82b306dd 0x1cb2564c3770c6a 0x13a6558872909d2 0x2ac6003800901f1)) (q (w 0x4e00580110025 0x1a5a565c53b0f35 0x3c436d4acd8706 0x14ec1c88450959f) (w 0x13cc56243918486 0x94412986bc88a3 0x135c0f68884958b 0x2b4651c8734910b)))) (q (q (q (w 0x234629e853b11a1 0x7861b781e106d9 0x2a4439784ef0ea1 0x1d34277872a9523) (w 0x1d54272872a95a7 0x1c6c21a871c95ab 0x2c00885de95af 0x442e745df801e)) (q (w 0x1eca56cc00f0016 0x1ece39286ad0e0e 0x2b6e3a883790e51 0x2b7626080c303e9) (w 0x2b8629d8adf897e 0x88a317c62f0a21 0x5c44504ae38182 0x2b961bd885c9143))) (q (q (w 0x11940b88a0f0db1 0x2b9e0d0849a941f 0x28aa574c7af0a19 0x135c2da4aeb8326) (w 0x1a84005800f0022 0x2b0656085dc95db 0x2bbe3a885210e99 0x2bc614c80e90d71)) (q (w 0x284a579c1df1425 0x165447d4af5847e 0x150c3aa4af786f6 0x1e2c38d4af98a8a) (w 0x5c43a64afb8de6 0x2b044624afd8dfe 0x2bfe03d86f29583 0x16724bfc07b12fd)))))) (q (q (q (q (q (w 0x257437f459d82e2 0x1c740e5864e92bb 0x221627688849603 0x1d5a228c4510f49) (w 0x1c023d2c4ed09ce 0x1e963d2870309c2 0x14ec46889f91455 0x29824fcca130a7a)) (q (w 0x13cc3804b038462 0x13b43964b0589d6 0x1b6a582cb050dea 0x1aba583c6e109e6) (w 0x1abe008800f0016 0x4bc31f81dd0cc9 0x4ac3304b098262 0x1d0c56c4b0b825e))) (q (q (w 0x274e27789d295b3 0x28d2357c7270d5d 0x195c0094b0d9456 0x2c3e1d786f28027) (w 0x2c460ee81e315b1 0x1a64390807b11f5 0x4c4097863e9627 0x2c5e56b8720962b)) (q (w 0x2c663908ad70a25 0x434088834d0199 0x44611e86ae821b 0x4721a6c1351225) (w 0x1dca489c12112fe 0xd8c2e5497f85ee 0xdb41db80b506c2 0x1ea43ef85e11142)))) (q (q (q (w 0x2b42b6856b0566 0xde4097885b092a 0x3c439740b581e2 0x4d44654b1b8e06) (w 0x2c76408868a9197 0x2c7e38f82f90cb9 0x2c8638181710ea1 0x2852255c2a90955)) (q (w 0x1c4a50ac00f0016 0x47403d8aff01e2 0xc244d74b238242 0x1dee3bd86f48613) (w 0x26be34380e90de9 0x2c96432885b0d19 0x177a3c9c7930359 0x1b4439545df8d22))) (q (q (w 0x77c573824e8d23 0x29c146803695cf 0x8f43f540378146 0xa36526865c8147) (w 0x1a9a3f5c4690529 0x98420146a788e2 0x258626b89608807 0x2223ccc3a50f31)) (q (w 0x994319408988f6 0x18ce26b8a2884cb 0x29da526c3a914a9 0xe7c5114a5588ee) (w 0x1de61c287789447 0x154a130c2610a39 0x15141dd451d87aa 0x154e0f986808777))))) (q (q (q (q (w 0x15a2340c4f11041 0x50c53e482184be 0x228627788a094ef 0x2bc2507c4f3141d) (w 0x13fc4b54a7d8252 0xe8e1d1892e92d7 0x1da23d0c4670f41 0x4ac01c43a18742)) (q (w 0x1da61d689748073 0x211a065c1430195 0xea44be4847873e 0x1676232859c925f) (w 0x4124bac39f15ed 0xea42ba410582a6 0x25f62718a708aeb 0x1520f0c4eb03c1))) (q (q (w 0xe7c3de40558266 0xf3c27d84be873f 0x274e1d289d28f7b 0x298a3bcc4d10ef1) (w 0x4ac4234a63874e 0x1676278859c908f 0x4124bac12b12e9 0xe940f041058486)) (q (w 0x90e2a1839e83c3 0x271a1cfc2f905b1 0x664515425f84be 0x271e3148b0c874b) (w 0x1cd20c3c193030d 0x72c32c4a71886a 0x1a62578c17115fa 0x4b43204af781d6)))) (q (q (q (w 0x2c9e09488fa961b 0x1cbc34c8b2980da 0x2ca434b4b2b8cbe 0x1a62594c65d0e5a) (w 0x49c34a4b2d824e 0x2cc61188988965f 0x2c32599c12710c9 0x28ca434c869024e)) (q (w 0x2c36582863b0ae6 0x11622c2c2fb0b09 0x75c44744598342 0x1f2611e87c8911f) (w 0x1a3a597cb2f0cf5 0x9a445c4b35824e 0xa5623a82949173 0x8522c2c1cb0b09))) (q (q (w 0x1a5a59bc22f01ce 0x270a59cc67d024e 0x29f439740df81be 0x1d4434c87210cbe) (w 0x17d41334b3b8eaa 0x15fc001815c8beb 0xe0a1857703e2 0xc1e983d71391)) (q (w 0x6c40c881fb02c6 0x5c43c588a11476 0x15c43d485f90b16 0xe07884650ada) (w 0x177a0aec1e51141 0x7743328163824e 0x1e8c4e9419190d2 0x7c6075837b130a)))))))) (q (q (q (q (q (q (q (w 0xe03d80031515 0x14920fdc23f14c1 0x9041e3824f07a2 0x5dc51543c7871a) (w 0x1f603e888287a3 0xf4e0dd8197006d 0x1c4a2bbc2f70f31 0xbb22bfc6f31586)) (q (w 0xcc4261488388f6 0x1bfc279872a94c3 0x1f623a807c967b 0x131a446c2931119) (w 0xaaa05fc0bf0182 0x183c1c942ab85be 0xe9c1d4871285bf 0xf1e09c83c68753))) (q (q (w 0x29821d3c3a70e4d 0x1f1c00744d189a2 0x98419147c79316 0xf741ef849894c3) (w 0x24140a6894c8933 0x13459fc27311a6 0xcc445a4b4185d6 0x2e44df4b4381fa)) (q (w 0x253418c835c968b 0xea41ce827311a6 0x240a5a4c3cd168f 0x36c01188330846) (w 0x9cc4698b4706ba 0x2d241d48789073a 0x18641538b3e8847 0x2d0c4ec42a78f6e)))) (q (q (q (w 0x108c1d383a90f12 0x1edc1548b3e8847 0x18624ecc4730eda 0xa9a30cc7b7057a) (w 0x11dc1ce83a90eda 0xe741d489d90752 0x3f41a288b4854f 0xea41d382a7073b)) (q (w 0x1612153c7890846 0x7d426243a780e2 0x246a1d4c4cf0662 0xd2c26244238492) (w 0x204437544c5868a 0x161637786e90d0a 0x1d4439089d30e5d 0x137425983568f13))) (q (q (w 0x204629d828b050e 0x1d3257bcaf70e5d 0x1ca25a1ca9d08be 0x1e241b686918d22) (w 0x2d1e15386270fbe 0x14e424cc49908ad 0xf045a4c4f509f6 0x9c011835c9697)) (q (w 0x1a344e98692804f 0x1f7c10b822f0d16 0x28c4592856d0f52 0x33c0b38b4d854e) (w 0xcdc12683590376 0x14ec407802d028e 0x13f427d853909be 0x32c3114b4f824a))))) (q (q (q (q (w 0x2b1439e87290d26 0x56c0ac816902de 0x6bc3c98afb0f16 0x162c2b687a91462) (w 0x5a61538a330ae2 0x6c45a681ff0431 0x1ea42c5816915e2 0x1614519856d0ae2)) (q (w 0x2d3c3f7860b12f6 0x13ec27a84df1462 0x2cec15384fd024a 0x5a627d84f50276) (w 0x5a4013813b0119 0x24433541698a76 0x21740b7c5dd0efa 0x1bcc37e868701d2))) (q (q (w 0x2d2c0b486db0dea 0xa9c27e84fb06e6 0x2d1c1b685a282d3 0x1fba2c2c2a70fbe) (w 0x934519804b12f6 0x161426e83eb0ada 0x36c19484b306ba 0x137c29d813b137e)) (q (w 0x1c09284f50a72 0xa9c27d8a31001a 0x35433f404b86e6 0x1c843978299092a) (w 0xdcc02586ef0ea2 0x12e09284fb09ea 0x1a1c46280e902dd 0x1bd437986fd0e06)))) (q (q (q (w 0x5a45a5804b0db6 0xa9c27e84fb09ea 0xea405d84c48097 0xd5c27e84dd07ca) (w 0x275429d834506b2 0x14ec27a804b1372 0x1c6451e873e8097 0x1bc32841698e4e)) (q (w 0x5be1538ac30ff6 0x9c41ab84bb1229 0xdcc06781690fd2 0x49402585390a76) (w 0xa243f4416989f6 0xd742598a5909ba 0x12c29d816906b2 0xa9c0b7857e82d3))) (q (q (w 0xa26153836882df 0x20441b4ca590fd1 0x12c29d81690792 0xea6037865e82d3) (w 0xf22201c4030fd1 0x175c14444c59022 0x263c4e9457f90b6 0x3c4231829900de)) (q (w 0x1c9c38c873f0cae 0xa9c17787c3063a 0xbec2df86cc8b0b 0x1fa409c84c48b47) (w 0x14ec02581690df6 0x24243cc404b89fa 0x137c29d87db0baa 0xcca0b4c2a70532)))))) (q (q (q (q (q (w 0x1b8c39a86731472 0x131606a8aa48667 0x16fe58a8a410ce5 0x1cd232bc0d51479) (w 0x226a3c5ca3d015a 0x2d2416183930696 0x227a3f7c04b09ea 0x1792408c2a702d2)) (q (w 0x137c408872b086a 0x217615385430772 0xd642ea83290511 0x2b41dc80cf0bc2) (w 0xa9c2a184df0a76 0x2a844658a2e913f 0x242638a8713113e 0x105c03188450009))) (q (q (w 0x206432987871516 0x17742ec86b90efa 0x28e421a86d901e2 0x2d0c39b87230e6a) (w 0x75c05346b9854e 0xe4c03180050596 0x1df41a287871516 0x1b6406785dd06b2)) (q (w 0xbbc5508135147a 0x14ec1b988110532 0x2172053c2a7072e 0xdcc053872b05ee) (w 0xbdc44f40a78a86 0x1ae405387290e9a 0x137c1b989091686 0x13d41cb84fb0a72)))) (q (q (q (w 0x1c54097866e814f 0x123445386d08597 0x211621a86070c4a 0x1b44501888f0009) (w 0x20643128845103e 0x10d436c85d90baa 0x1c8c39a8a390a82 0x21761538b430e6e)) (q (w 0x2112447c12f0cf5 0x49444782f702d2 0x4bc338488f8a86 0x19e2447c88f113f) (w 0x2d0c42e888f025e 0xdcc05381250596 0x4bc33f40a789f6 0x2be417b88110597))) (q (q (w 0x1d44390872f0eaa 0xdcc3f780a70e76 0x29e27a804b09f6 0x20440b481251089) (w 0x118c3f786ff05ee 0x1bcc37e87030a86 0x12c05386f70dea 0x13f427d84f506e6)) (q (w 0x3ac117887e8097 0x1e82053c299054e 0x2a1c395416980e2 0x204603787948fdf) (w 0xf3c164860f0735 0x5c4053439b84b2 0x2176237853e908b 0x115a43fc1e511b5))))) (q (q (q (q (w 0xdcc52c88c90b0a 0x200c3d58a32911f 0x229e1538a3100f6 0x223e025839b111d) (w 0x161446dc1390791 0x16161c383ab06e6 0x1fa2484c3db13ed 0x16142348909122e)) (q (w 0x1616447804b0716 0x223e39484630e25 0xe4a484c5d713a5 0x12641c9c2c31192) (w 0xb7a24cc46b0b0a 0xb7e12c83cf0592 0xa9c17c85951175 0x12c16f84988b2b))) (q (q (w 0xe4c22b44998b0a 0x28c358439394b2 0x17d63fa85f48b0b 0x263e54e8b430e35) (w 0x19624eac819103d 0x11d429f49f78b2a 0x29644ed84dc950f 0x1fa24edc3870716)) (q (w 0xb041cd82df07be 0x2c7438d425984b2 0x2bf40534a9d8e3a 0x2b16108874d0d2a) (w 0x20aa57dc9e70009 0x1e64209876f04d2 0x18ac3ed85f70aae 0x1b4421a82f70c4a)))) (q (q (q (w 0x2ec0fa462b8532 0x10d457489d29057 0x1b443d789d295d3 0x183c1f184dc8f5f) (w 0x12d44a74b1d8696 0x28da59dc40504e2 0x49403d8a3310fe 0x2c7400289b9153a)) (q (w 0x12c1b9853f13ce 0x3c41d5821108a2 0x27542ec487f854e 0x2b1434989d3086a) (w 0x3c443f8a9d045e 0x1424c83730736 0xa9c02583ab13ce 0x276c59d85f490ff))) (q (q (w 0xe1e1c3838b0fd2 0x12c1d589e710fe 0x1ea4121438b94b2 0x13741f284be8487) (w 0x1b7c06a80b48beb 0x1c5438b871b0cde 0x57426040b5854e 0x283c2ee83cb0ab6)) (q (w 0x576078829913a6 0xbdc09780d50f15 0x1d3439a86790dd2 0x57625180b502ba) (w 0x156c31a82031141 0x229437585dd0fbe 0x3c414c8ae913a6 0xe82101c2a700f6))))))) (q (q (q (q (q (q (w 0x19e43c5c12f01aa 0x1d3439a86e910ff 0x57426480b50406 0x128c1b989e7000a) (w 0x263c10884510096 0x1df43c340b5854e 0xccc55083b90bd6 0x232c0de85bf00c6)) (q (w 0x1450983e703a2 0x84426e815d15c2 0x288a0aec2a70a7a 0x18b4327879f0262) (w 0x2b5c517850d1196 0x1962316c7150e3a 0x1754078859513a6 0x1ae455083b90bc2))) (q (q (w 0x1ae61538125026a 0x22964f18ae915b1 0x80c2df89f70e69 0x229446587c9000a) (w 0x132431686b901e2 0x263c05a853d02ba 0xdcc1c5839705be 0x126410884510096)) (q (w 0x179451140b5854e 0x1c7456b864f1542 0x29641c3415d8e2a 0x2b12101c3ab13ce) (w 0x279c00282030736 0xeac38e804b06e6 0x2d42a185410e6e 0x218a05ac2a70932)))) (q (q (q (w 0x49445343878756 0xe6c4dc80050e52 0x80c1c389e70d1a 0xeac05a87130096) (w 0x2c24127438b854e 0x10d42f28985024a 0xdcc16f81110e52 0x117c10884510096)) (q (w 0xe2c39182f7072e 0x126405a872b0e26 0x26e409d8b2a816b 0x206420c83cb0c1e) (w 0xa642ee85d90efa 0x2bdc3a887891642 0x1c8422883730736 0x8444f380050e5e))) (q (q (w 0x117c0258203054e 0x2d439084990eaa 0x24a403d8afa8717 0xa6436c85d90b86) (w 0xe2c39d82df0ea2 0x1d54397804b06e6 0xa9c05a87210932 0x178416589848717)) (q (w 0xb7c39087890baa 0xe2c1d5873b01e2 0x126405a872f0eaa 0x1cda05ac04b06e6) (w 0x10d440f42cb94e2 0x1c4c17b872a85bf 0x12663f7874c8717 0x1c8a307c29910ad))))) (q (q (q (q (w 0xc6c1e4462d9516 0xf6c1ee893e8d73 0x1c5423187348fdf 0xa9c3df811c903f) (w 0x1fd41a883f090c7 0x229629e83db07ba 0x15fa4eac4f30511 0x20ac565457f89e6)) (q (w 0x17d41ad435386a6 0x276e2ea8a748beb 0x1ae24fbc7ab0431 0x29742df46b98276) (w 0x4d452e4a0f824a 0xd5c1a9835a946f 0x10141f28267068a 0x2b7c57a89bb0592))) (q (q (w 0x12c2668a5909ba 0x2d605a821106a7 0x1a643a882b71625 0x22f434542b78e42) (w 0xa6445e869294e3 0x29c6153836b14e2 0x115a53ac8fb0d15 0xe5c52c88c90f86)) (q (w 0x190414c85a288af 0x168e15386930d2a 0x122c0fe83010a39 0x5644be850d0d9a) (w 0x5ac3ef86270aae 0x1e4c2b685710ff2 0x193c53a80e901aa 0x1c7433786df1602)))) (q (q (q (w 0x1aa4345871b15ae 0x5ae153897b131e 0xa9c3a68abb0c8d 0x4944bd8abe83fb) (w 0xd5c1948a708603 0x1f9c2b682690fbe 0x196417d80e9023e 0x4944c781fd0602)) (q (w 0x168a180c2a712f6 0xc0434a86410396 0x5aa180c97b131e 0x494180871d0a82) (w 0x5ae0928a91056e 0x158c08f81030129 0x123407286110efa 0x10d42a082fb0396))) (q (q (w 0x1a34394872b0ca2 0x25ec0b587130e5e 0x263c1d589e70c3e 0x26e4153813b024a) (w 0x12c1b98457070e 0xe6c1cb83ab04ba 0x5dc31440e58096 0x5ae17c87dc8207)) (q (w 0x24aa15bca5f137d 0x24cc4794301938a 0x5ae153816a870f 0x40e11281030445) (w 0x219a040c15f0101 0x47a1cbc46b0756 0xe4a1cdc2a71212 0x39405a86fb0806)))))) (q (q (q (q (q (w 0x115e3c686448807 0x213416e83291145 0x23a2245c2a70532 0xa9c1ac835d0652) (w 0x100c1cb83928a3b 0x19cc26286528727 0xa9c2df87350dc6 0x33c2458658872f)) (q (w 0xe5c2ac892f05f2 0xa9c2df85370b86 0x1c542a18720872f 0x122e3f287948807) (w 0x1d320a6c0f50299 0x2b5c20a44c585ee 0x158e4c787210e36 0x11e413c815f07f5))) (q (q (w 0x3d40a482208b47 0x24cc1c3861f8f1a 0x53607b814c870f 0xb7416d82990989) (w 0x21fc3a644c5854e 0x1aaa323c9d30dd2 0x5a23eec0f701ea 0x1cdc32982991406)) (q (w 0x187a0b4c2a70e6a 0x115e22b861f81ee 0x1bac33d80d51559 0x8144da47f9854e) (w 0x5ae098816a90ff 0x18ac1148a370c96 0x18ae2a0829908f2 0x1b6c379878b0cd5)))) (q (q (q (w 0x1bfc37b862b13e2 0x263c37986fd0e06 0x4243e4800a8c57 0x279c1c388a50206) (w 0x57439041038466 0x1d640b4415d931e 0x21fc55641698e6e 0x1f143be87db0362)) (q (w 0xe5c1dc85eb0bc2 0x2be41c3c2a712f6 0x4d40ae81691542 0x59c023810d024a) (w 0x187c22b822511c2 0x11e4f88233131e 0x57409a8b030015 0x1c5438c866f025e))) (q (q (w 0x8940b38168821b 0x5761198109026a 0x8942df80e10735 0x93c00581931196) (w 0x1ccc39a807b02ba 0xe1a005c23306e6 0x4d41128aa102ce 0x263c1b981250212)) (q (w 0x16fc08f415d8466 0x1b020b4c2a712f6 0x2c0c17b89e30d9a 0x1df42ab81691622) (w 0x70432385dd0bb2 0x3840c3822482d3 0x2be40ae824f02d2 0x11c003810d0016))))) (q (q (q (q (w 0x40c4f8823306e6 0x2e10183730c56 0x19c4365878b0dc1 0x1bd439587230206) (w 0xdcc101800b0e26 0x2a4407280b50096 0x5fc0a4400b8726 0x2be4553873a808f)) (q (w 0x2c0258258816b 0x17fa072c3530017 0x18f451a41038efa 0xa9c425410d846a) (w 0x2ac406d89688293 0x36a0aec3ab0f72 0x256c1a285f51562 0xe9443588f502ba))) (q (q (w 0x8d452187d109ba 0x2c26680e50096 0x1f442ae88fe82bb 0x12c072815d0476) (w 0x118c3a8400b8016 0x24e43f4404b8e42 0xb54168876681cb 0xb4c1dc415d854e)) (q (w 0x17543be85e1023e 0xa9c0ae836f0bba 0x476153811c82bb 0xeda090c2a70241) (w 0xa9c08f4169854e 0x48e1538122823f 0xdb2101c2a706dd 0xa9c1b54259854e)))) (q (q (q (w 0xd4e15383b885ab 0xb621b5c2a706e1 0xa9c16d42d9854e 0xb5e15382d685b7) (w 0x1fea16ec2a705b9 0xa9c429436d854e 0xdc6153877086df 0x22221c3c2a710c9)) (q (w 0xa9c3b54393854e 0xede15387cc872f 0x18da1dcc2a70af5 0xa9c31a4457854e) (w 0x15ee153863a8abb 0x221a29bc2a70a6d 0xa9c35a45d9854e 0x59615381648bbb))) (q (q (w 0x1230fc2a7118d 0xa9c3b94005854e 0xc5615383148c57 0x12b228ac2a70a29) (w 0xa9c2ac44ad854e 0x24615380908ab3 0x1e8231ac2a71369 0xa9c5194637854e)) (q (w 0x18f61538a508c77 0x1a02323c2a712f9 0xa9c53c4681854e 0x1b2e1538ac88d6b) (w 0x2a92369c2a70da5 0xa9c3bf4733854e 0x1b1615386c48eb3 0x1e4a3b3c2a71109)))))))))) (q (q (q (q (q (w 0xa9c3c1476b854e 0x1dce1538b0c8ee3 0x2c921cfc2a7073d 0xa9c599477f854e) (w 0x1e4e15389128f07 0x21e23d0c2a71645 0xa9c4bf47cd854e 0x212e1538ac28ff7)) (q (w 0x15ea153c2a71559 0x176c2bd4853958e 0x21e6290875690cb 0x21fe2a285430ea6) (w 0x22c43a387b9128d 0x146c4134885861e 0x221441184071292 0x2622203c46d061e))) (q (q (w 0x1d1c4108823033a 0x146c3dc88b08a37 0x251c458451b8e8e 0x146e28d88218e8e) (w 0x208e0ab84430311 0x221609c80a31311 0x1c4443c1bb0009 0x110c4e6407180c6)) (q (w 0x55c13488f69113 0x15542e1820d05b6 0x354090856f0ae2 0x4cc296852b0dda) (w 0x101c38f82ef0cfa 0x221434b831d0cba 0xc7432e806f0a36 0x11ac203871f0a36)))) (q (q (q (w 0x146e3e188b0880f 0xefe1df84db15cd 0x101c4648a590a35 0x146c5a584068a37) (w 0x228e3ce800a910b 0x2216203851b110a 0x221445183bd0a7d 0x1a1a1dec51b080e)) (q (w 0x1bd437986fd157e 0xef623583bc880f 0x57c046800d137d 0xd1c1df899b0376) (w 0xc7444d8991074a 0x273452a849f1362 0xc521dfc9fd0802 0x1f7c12c43158f4e))) (q (q (w 0xf34522451b8ada 0xef42518889110b 0x216c4d948a3877e 0x93445148c7823a) (w 0x69c2358a451426 0x76423783be9147 0x2af21dfc8a3000a 0x150436048a3955e)) (q (w 0x8d44a948e995b2 0x1f441e848f389f2 0x48247ac23511e6 0x3a439648f780de) (w 0xbbc489c3a31213 0x234c1ae80db0106 0xebc33e80d50a56 0xbdc489408384e6))))) (q (q (q (q (w 0x19f406a80830e3e 0x4ec09a87390d2e 0x1d3a041c1250a56 0xff40ab840f136e) (w 0x2cfa489c1ad091a 0x24ce41983af00fe 0x4844a4c12d0cf9 0x163c30882050efa)) (q (w 0x10043a981cb091e 0x1b5c0b083f907fa 0x9cc23b85330a56 0x20cc03187b705de) (w 0x2cfa499c9330cba 0x11dc1d789331132 0xebc419802704e6 0xaec4bb853e9267))) (q (q (w 0x8c01482eb07f6 0x9cc23b83af0cce 0xde43ab495b800e 0x25f61d78b3e92d3) (w 0x1341e687c71289 0x1d1c4ad897d0552 0x24ce499827308ee 0x256e1d78027167d)) (q (w 0x814308877d054d 0x285c0e5858f091e 0x1ec299852b0cba 0xf22247c9330e3e) (w 0x184639c858f8756 0x23da4bfc2ef05ee 0xdec39649b18efa 0x269e27c89a69367)))) (q (q (q (w 0x226a45cc8b905b5 0xde439649b589aa 0xe8a519c3531373 0x1b241e44a439372) (w 0x1b263a383ab078a 0xb6a528c4f913cd 0xd8c2d9475d8eba 0xbe45194a5f86c2)) (q (w 0x1d5c499871f0a56 0x26d4177875c94e3 0x29c439c83ab1042 0x15c42b585c30bc2) (w 0x14cc037812d0242 0x19f406a89330e3e 0x291454c8a5c8ebb 0xe944e78443079a))) (w 0x78c48f89cd15da 0x1004290875d0cba 0xf1c74708d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282282671080404632232341659680),(2,1425454),(5,16309264590),(7,15302230155),(8,15302230163),(9,11543904272),(18,130857051480199),(19,14899339399),(22,16845693063),(25,381132868086438622483239765877504878977034),(27,6493974569610265067654),(28,309515236545801054768156917789),(35,842269349062525062),(37,1135035762783256687),(39,8781442908837834277003),(42,3166841946425577600608726120151796729356886022),(43,16980533483),(56,8781442906083953877007),(62,1058442681200550027),(64,1071953480082661511),(65,599211643628455314286631944247),(68,932341341542989959),(69,15772401851),(72,1288059731944095769),(81,132502762291357),(83,309517351981630540618521722909),(84,8597119583838905966732),(86,37782510941179011878092822),(89,16779165903),(90,138554573062273),(95,1126033512673271955),(99,15089733908563463725062),(100,123615100178949695544115210),(101,2028404386284037923462673126735878),(107,14351864157160289263626),(111,68917073752781059236479121),(113,13893189713),(114,8929251076100421558429),(125,12483526811),(126,1026944424327389391),(129,2973983),(130,76473782548160513968545949),(134,9335178504020159594642),(136,12684861530),(139,123709958095005),(141,316941969902744220258340618254),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(163,91819019944070),(164,316949526648482644502111731738),(165,98416089710726),(166,1022419930287661190),(167,14647165183078376472610),(168,95117554827398),(170,23757471843),(174,2596450520188270024089781601042458),(176,11678310534),(177,94568469241881),(178,7708172398800220013494626989596701),(180,12987084341976316444704),(181,38689684948264096383975441),(183,34231393776213284379926112513755971606),(185,2170465435547780508135207559380998),(186,10994736874783114616842),(195,1053939631262097546),(196,71939831077705953421156518),(200,11879546913),(218,11879637135),(240,57491443542417847953778846112267059206),(241,1090003608961695799),(248,279806791223248854758038175773),(250,12483715218),(251,16241868979),(252,16241811602),(253,139099832058001),(254,39881586343669805999375561905334886414),(257,12765696388745191309338),(277,11585118260682304167978),(289,1032517559593413686697973481531),(300,12765696388745191374874),(301,14794739153262386675778),(302,138553297805468),(303,1008923428546789520),(304,138554707157193),(306,8892389116998885998797),(309,179225227747334),(310,16779141327),(314,1071971074416189575),(315,1071980970021085319),(324,12765696388745191374907),(326,8929151952371149299727),(327,1139548159443607725),(330,129207515963567),(336,12175328513094859710474),(337,817138957293764683090524438599),(338,9224457533572756660429),(339,1288072927291637782),(341,941364485930737802),(347,14899888307),(352,16309379273),(357,8855491120847081283680),(362,12765696388745191374922),(363,12322920481182758551622),(364,12322920481182758551566),(365,12322920481182758518798),(366,12322920480632667160590),(367,896306371543924372040243961903),(369,71939720343210412343918790),(370,936862535504150670),(371,132506722099345),(384,1071978768917454983),(388,76473782561672416254722225),(390,138004884373702),(394,11621863147636018077725),(396,11208417426),(402,326710289094920633212013418610348648431756),(403,1080987070167130256),(407,1522279351851835410),(409,579423645831947342402778783776),(416,4237315833064344087779009381475393138711920706),(417,8412728729588270268623),(422,132503768899729),(425,12987084341976316379168),(436,123709890822301),(437,12765696388194831515674),(438,38690127764707350038102030),(439,4353679326864897916942),(440,316949526648482647250957959200),(448,122408351372412926619615298),(451,1288061931168702486),(453,1080977166776877137),(455,124259713802414),(456,1139533315029967005),(457,38690127764707351581835286),(459,1860057023036440686),(460,3023201),(461,32342160285471891928596494),(462,1026944424931369167),(463,100949364658410351719751694),(464,34155733486838173420224534),(465,38689205310393581574504470),(466,15906668715),(467,37783101309046414865981457),(468,1134986279256711183),(474,15101296797),(475,316950433269082896626931425309),(476,1945625415956480110),(477,911230258777000025374033780768),(478,132506251698290),(479,132506251960449),(483,9335178529861837504669),(486,16242262243),(488,125356876357803),(489,589312657893043691040210534534),(496,139103590383803),(511,197919140020264),(513,1135030265225158734),(515,579418204928159529598537957390),(525,76473598085223930350362811),(529,139104530170017),(531,75868876889454591134261390),(541,13429734148749316948012),(542,13429788191944845393964),(548,9335178535360200933549),(549,111229772163807114817044528),(552,16912957563),(553,1135039063399416012),(554,1080994218401956012),(555,1891582220428034158),(556,5111786262684194531511312586350762),(581,1508759205174255630),(583,4908699686784767932262365673152544),(584,116009685147786),(586,3394610777814538125334),(588,104580938887724695827374139),(592,1071970522580246663),(594,139104396075230),(596,16980467934),(597,71939757236698009402744971),(598,316949526648509678745534873682),(610,6774919089564734072181553266999310),(613,35365286459720864111280180),(616,1139548160987406514),(618,138554908754131),(620,224308358955062),(628,16242262139),(650,4612217505313006092368),(653,10588980588047464284186),(654,4503066350898752644522364252012558),(656,2072817),(666,75566645218364407764328587),(667,1909596618937516142),(675,14351864145614343323654),(676,1085463728873414798),(677,133606502392010),(678,14315123789751604543522),(679,14942272563556993163270),(680,15089733908562725388294),(681,9003105611335123452051),(682,3449143),(683,3481969),(684,316949526648482647250957893664),(685,3547451),(686,1873567821918552174),(687,3350797),(688,3481873),(689,7342856270845887706040300701597738),(690,3449113),(691,3416349),(692,72846562308904917849940144),(693,3383583),(697,3514655),(698,316949526648496148150208380945),(699,100949475383920686996774982),(700,14499591248083033849922),(701,1927611017446998126),(702,137455262802098),(703,3394610782212584636438),(704,2150183021712667094620374800023562),(705,3350827),(706,1085490666237304928),(709,3481903),(711,15101198496),(713,122059818082454),(714,38689205310393031818690577),(716,3547447),(717,3383611),(718,32340979549720044529565710),(721,15168036999),(722,80273610948675),(723,3187043),(724,2028448957264014187361744988487686),(725,3187015),(726,14647165200672710262850),(727,1139538814132035805),(728,14942313105852063088706),(729,15052993570294320398402),(730,1089951383434608754),(732,21763284487978060213207046),(734,2711851),(735,15033565217),(737,3481935),(738,3514703),(741,34458075586179676921987090),(742,139104530219221),(743,1080944184179867760),(744,12507189738243388162054),(746,3383643),(747,2842911),(748,316949526648482626357418082330),(749,3514715),(750,38690127764707350038134806),(751,11544002588),(754,874023451168855952463902769232),(755,15571108047),(756,1053922586415644778),(758,15101214870),(760,34458038611599794282512390),(762,1126034063570387094),(763,3383659),(764,3416427),(765,2974043),(770,33551270572532209155530769),(772,71939277558301695017074823),(773,131957100232815),(774,37783285790007848596078624),(775,109412398870107956041179215),(776,1089985469771300960),(777,3449203),(780,128657693212879),(781,37783285790007848596013088),(782,1013431975909368011),(783,38690238400125353480118301),(784,2842959),(785,11585118278274758623261),(787,3416445),(788,15302287532),(789,316949526648482647250689458208),(790,86446460676180006767288352),(791,130568711447879851929468988),(792,626473226597619456474856653000),(793,1396179110363324438),(794,827014676003635483799829528590),(795,24181431311148993462222862),(796,1053937981860438171),(797,1288115259294613518),(798,1288061932712206361),(802,75566497644411818020651146),(803,63145347830456800377835441619514777626),(811,264946977058585753524415758361),(818,1409048),(819,13892763783),(832,38689980141187678482087983),(833,2974031),(840,114856808354456190638047292),(845,75566645439072127398830219),(846,9224430485583491883162),(848,1409078),(850,12483657786),(851,133606435012778),(853,927821796849270862),(855,1409114),(856,15033794656),(858,36874451373270504478785550),(860,123709957939345),(862,33248374958270805893660686),(864,16912842876),(865,1103507267864068296),(866,4353679326864897941518),(868,1139543761732501618),(869,2596450522304369846279297107755034),(870,13577366650333239574576),(871,16980517077),(872,14020088508102268911676),(873,316949526648482626907777875994),(876,1558296054712582203),(921,316949526648469126552444125201),(933,1139548157229023386),(940,238046415110158),(941,12322934001327489499206),(943,11142328842871013457937),(944,1008908577555570715),(945,133606435258566),(946,12987084341976047943712),(947,38689869474234035106930714),(948,8412728729037641613469),(949,33247231138525652799668238),(950,130855844044935),(951,111225787599529900205940815),(952,33247194222517308220424206),(953,4908803684931148266996137873113102),(954,15168299113),(955,1071952929722843179),(956,76473524289237686672859340),(957,1008908581582118970),(958,3547423),(959,1288115259294613526),(960,1058448728514674830),(961,1288061930967343126),(962,15704998011),(963,1288079525166710798),(964,104581381609634144050708506),(965,34155733486838173957218329),(966,1094477525801844870),(967,8892402629997260824749),(968,9224435015571264102539),(969,86445796998759650079014934),(970,1288082823433101326),(971,1139548161054187691),(972,12322906976431257542726),(973,1139548160987381938),(974,132506252337312),(975,3514721),(976,10552465453942837608470),(977,2892123),(978,138554706968699),(979,2842939),(980,3416379),(981,2580767),(982,707150362641645626),(983,309519165923766794971609792538),(984,1134987379708313724),(985,27203930336646697224339496),(986,1139536065151492256),(987,13960339658),(988,1139536065151606984),(989,1135039063399211168),(990,134156727967954),(991,1292597967932669974),(992,2547999),(993,1085492869623087313),(994,3547439),(995,1071982067384959115),(996,96218878574749),(997,139099966382240),(998,2596457951153826584630849458929693),(999,14315123807345938333762),(1000,139105000005820),(1001,1004406083547447435),(1002,8781708627814328426662),(1003,139104530219186),(1004,133606502391978),(1005,3383631),(1006,7600900817820719300686),(1007,3416411),(1008,1071978771065200782),(1009,16980533480),(1010,2744607),(1011,33248411874276951449616401),(1012,1026944424931295389),(1013,132506923548859),(1014,138554572283928),(1015,15973785774),(1016,15168299182),(1017,123155772080155),(1018,137455262802130),(1019,8781492448984833335435),(1020,10552618535650385584160),(1021,2596450522304480585293833794347040),(1022,138553498763357),(1023,5111761502976308495699086725669006),(1024,492768416337603473975611538198276272898063),(1025,94905289007684416478355482),(1026,1126003273485410347),(1027,1135037413930401964),(1028,138554707345620),(1029,9224444022773874532522),(1030,91277958146518317667762190),(1031,71939720181062681064751242),(1032,10551974502760118951953),(1033,9224444022773874122891),(1034,9224444022773874024587),(1035,916112505662629218849355423799),(1036,3481963),(1037,1071960626908471438),(1038,11585073225236054728730),(1039,1053965471932342368),(1041,596759038766414820175059984423),(1042,8412728729587464863901),(1043,132506252443855),(1044,1139548161054572731),(1045,12483715223),(1046,14094557334),(1047,123708951306390),(1048,9335178530961013301405),(1049,13893189774),(1050,122059884814483),(1051,1139539913106366621),(1052,1026942225236984008),(1053,1135040162575450324),(1054,128452869835063674763034666),(1055,9224430486133851676826),(1056,123709957972128),(1057,95667175735311),(1058,309517351981630540618521763869),(1059,4722803382067185033238),(1060,16779190494),(1061,38689980154715519794282518),(1062,38689980141205272815878223),(1063,37783285790007848596029514),(1064,130855911104678),(1065,316949526648482643948396060686),(1066,8855450587356829696157),(1067,13356005721448725102666),(1068,132507124760752),(1069,1288079525166710806),(1070,137455128527023),(1071,1026916933784887442),(1072,1130532713315066002),(1073,4353679320267828183062),(1074,1562819447629987950),(1075,133606636503227),(1076,10470162465),(1077,139100771664026),(1078,7674746351356409421964),(1079,12765709902292852490266),(1080,1103515514671038664),(1081,1126033511599218739),(1082,13577312604388730871887),(1083,9224218816399394660499),(1084,133057081213042),(1085,137455262777557),(1086,16242041033),(1087,133049564938337),(1088,8892402596458196713614),(1089,8191286724913870004366),(1090,133057082114222),(1091,1071953479747092526),(1092,132506923172013),(1093,14899888263),(1094,8781650092015764512843),(1095,128656685785178),(1096,284361451966161770636067034493633311269756935076380738),(1097,130307229204685),(1098,133606636609758),(1099,16309379294),(1100,71939277553795349765021835),(1101,1999089),(1102,139104530301148),(1103,6510297121),(1104,11585037213481465954351),(1105,1126025263718957212),(1106,137455262802143),(1107,386275075136860651513390039069),(1108,589330189051575192122328989834),(1109,1126002723126485146),(1110,8892402629995650195627),(1111,75566645439072129009696972),(1112,15101296848),(1113,16980467937),(1114,1720527),(1115,16175169744),(1116,100953496787630207906537486),(1117,1288072926284955665),(1118,1558314196654506013),(1119,76171219038350535755956428),(1120,1026942225236975816),(1121,16175087823),(1122,12765709907790410670109),(1123,10552375365460568571926),(1124,16309428437),(1125,11611119761),(1126,86745150432799751211188272),(1127,896375582879170238531899047978),(1128,8670987650768647307402),(1129,1695891),(1130,123148926459929),(1131,16779165921),(1132,133057082114255),(1133,123709957996701),(1134,139104060407995),(1135,13892804755),(1136,1094478076094660755),(1137,33248411874276951248289809),(1138,139104530317534),(1139,123709018464416),(1140,138554572636289),(1141,8781442908838840983698),(1142,1974444),(1143,12684861494),(1144,133604555956371),(1145,139104462790826),(1146,1139548160920084655),(1147,1288072926284922897),(1148,132503701921952),(1149,1288079523354746894),(1150,15101296800),(1151,1139536064882999453),(1152,1135040162575450333),(1153,16779059407),(1154,122059079606410),(1155,16779141345),(1156,133048557608987),(1157,98416425255046),(1158,14899396691),(1159,133055806865606),(1160,16175087817),(1161,2256059441491179265684387974695666274747989681217231708174),(1162,15973761225),(1163,133606837936329),(1164,9224466535823135162514),(1165,139104530170044),(1166,940873120095352198417707663405),(1168,8781438389294415822982),(1169,16174129233),(1170,8892402627794479456427),(1171,130857051955366),(1172,12322934001327489499150),(1173,14899396743),(1174,9224462010780346433682),(1175,38690127764690308614586390),(1176,1396214298694836246),(1177,1089984917264023607),(1178,619040748739955635969806680235),(1179,133055806841033),(1180,16242163913),(1181,14898847767),(1182,1135040162575450313),(1183,130857454813358),(1184,114363102257291),(1185,1085497818096672980),(1186,1071980969417097350),(1187,1135040163179430109),(1188,133048557641745),(1189,8634085135073625366571),(1190,15168299174),(1191,1044959373263683758),(1192,1044959373263708334),(1193,1126032960367583402),(1194,125358554316999),(1195,124258706899078),(1196,139104396091618),(1197,13892706442),(1198,8855274904080005603375),(1199,129207516127419),(1200,1396179110363324454),(1201,1876175),(1202,1695894),(1203,2332722233172369314840953806209030),(1204,9298248946938110779483),(1205,623994324130717185555184304282),(1206,122057804398739),(1207,8929305058264664907793),(1208,137455128527055),(1209,132507124908198),(1210,4722803382066648162318),(1211,1130528314731618442),(1212,9335079445721964470471),(1213,113259361722383),(1214,13892665478),(1215,8928944770295549009999),(1216,1080966175620202523),(1217,111225787599531549741875280),(1218,12987016787981905813536),(1219,1089968428347703312),(1220,16241754226),(1221,1071982067519447182),(1222,96768768688270),(1223,131957100494959),(1224,1071982067452338348),(1225,846779545692618898),(1226,75566645222872955261149354),(1227,75566645222872955261149357),(1228,133055739748507),(1229,1085464278964977830),(1230,76171219038350535755694252),(1231,1126002723126616218),(1232,1094505567106941094),(1233,1094505567107219622),(1234,130857051668551),(1235,1139543759182471338),(1236,1139539913509036205),(1237,75566645218362758362513550),(1238,1080977166776803345),(1239,102265050841115),(1240,1950102071508385809),(1241,1089933788496764957),(1242,138554707419347),(1243,129208187142310),(1244,1089939836951601245),(1245,139104530301116),(1246,846779545692618903),(1247,14899888274),(1248,1071980967940710535),(1249,1026944424327389329),(1250,1071953480082710663),(1251,139103523266732),(1252,13355929156955920621615),(1253,1053944571010342955),(1254,16175169712),(1255,16174784685),(1256,8892357587953002447060),(1257,12765628834750780792858),(1258,1558296054712647739),(1259,1080994218401956011),(1260,129207516135631),(1261,12802549347244810297376),(1262,1080981022584717456),(1263,9298212923638247186507),(1264,139103993315503),(1265,15704883306),(1266,75564800543955386132258950),(1267,16779034799),(1268,16174686262),(1269,1080977166776803382),(1270,113253321924623),(1271,139104194642107),(1272,15033810990),(1273,9298086833846011830353),(1274,114912791191690),(1275,10588980569902770634778),(1276,1058468521804398730),(1277,1126030764498788558),(1278,132507124932784),(1279,896306371875992797412019945514),(1280,72543851211627149206864016),(1281,8265069165717538734161),(1282,8191291231260732743815),(1283,896305464738879200475201789994),(1284,8781677103717186666671),(1285,1139543212648267963),(1286,1094478076094857386),(1287,123157920210977),(1288,9335119977016817238189),(1289,1859756),(1290,15302230183),(1291,8929151952371149840465),(1292,1089956880120168541),(1293,137454054662319),(1294,1058449279075877039),(1295,1126029664986939562),(1296,139104530235564),(1297,106390084321065885076029457),(1298,9224430507025579237546),(1299,623997346519066714172261015722),(1300,11437512813681830191126),(1301,15302230187),(1302,14966014030),(1303,13825835086),(1304,10469466139),(1305,871582932391923894095792701472),(1306,139100771729578),(1307,103365838348433),(1308,1008919573410086987),(1309,11585037196439035658266),(1310,32342160285471893740584982),(1311,132506722255022),(1312,123154966257689),(1313,4908660074516899457444722942099478),(1314,16175087790),(1315,16175087663),(1316,16174645295),(1317,8412715218238558503047),(1318,2914801762269296590870),(1319,32342123247851515010088977),(1320,139103120613551),(1321,1008919572671488015),(1322,132506252337328),(1323,1292601818639646749),(1324,229),(1325,128656685785135),(1326,103365838373009),(1327,123314123386405014953541657),(1328,76171255940832136789590160),(1329,10551947470166701637649),(1330,8781582520977380950155),(1331,76171219038350535755694251),(1332,8892402629996791070865),(1333,1013431975841890449),(1334,123708950970513),(1335,8412728729584243286161),(1337,673463561068343382183501725703),(1338,86445796863615929210372110),(1339,247607957310063223079140941863),(1341,8412728729587732971665),(1342,4169446095851568209937),(1343,13577871053491303882831),(1344,13356465085861937504303),(1345,1085497268340654256),(1346,10588926520659726909454),(1347,137454725873839),(1348,9224444022772263690413),(1349,10551947481162623344672),(1350,9335079445722031194257),(1351,1089999766509469807),(1352,16913350779),(1353,16913416315),(1354,619036517499586982017573798036),(1355,8781582520977380917383),(1357,131948845293658),(1359,15637282870),(1360,1080977169931051089),(1361,1053965466496622688),(1364,8781438404139701903502),(1365,8781492448434943303822),(1367,125355869569179),(1368,10470252679),(1369,1062978719978348716),(1370,131955220668463),(1371,34156139369260889183739936),(1372,1134986277444886544),(1373,131951865233435),(1375,32342160285471891928621070),(1376,37782879876059934501347342),(1382,8928926761944420720733),(1383,102260688732187),(1384,1053965471932219467),(1385,131957099815024),(1386,138554572234864),(1387,8855491110951476633678),(1388,16107536496),(1389,1135035756072149085),(1390,9224471048769685315770),(1393,9224322399742794809491),(1394,12765628837499559862301),(1395,1085498367650668704),(1396,21270183535851543029111614094478794778),(1397,15302271147),(1398,133056209191031),(1399,128651182866538),(1400,594281947880267333963476230187),(1401,16175095985),(1404,138554572284001),(1406,8855491099955487432747),(1407,927843781712404495),(1408,8855364976073895190575),(1409,102815948341393),(1410,16241868923),(1411,12483256374),(1413,10469777441),(1415,122608029384762),(1418,9664471073),(1419,9298240005716868702286),(1420,63143441561285572801942744025963020348),(1421,138550948364315),(1423,8929151952371149709393),(1424,9298212957725321977899),(1427,1288079523153321998),(1428,10552627567043258761263),(1430,1134992876326101017),(1431,131951865233441),(1432,133053592068210),(1434,1008892084880678937),(1435,11585118295317188853789),(1436,133051376877601),(1438,131953878589552),(1440,71939277558301698507194502),(1441,1080992567254704207),(1442,122059884814487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c1d5813b0789 0x984480883b04c6 0xfc03c85d08ebb 0x96410182db065e) (w 0x15b42b887df0b86 0x3a405582690122 0xd1439680db06ae 0xf1434b83731496)) (q (w 0x4ec42a833b01be 0x1d1c18f82670756 0x14bc29986bb0e1e 0x78c33e89330e3e) (w 0x20401b403f85de 0x18c03d8005130e 0x16dc151431f8cba 0xd8c2d685790b76))) (q (q (w 0x26143b2837f06f2 0x17843b782db05b2 0x15c42b585570b86 0x4bc299852b0242) (w 0x4d456680828547 0xcbc23c831e865f 0x1ce4151807b000a 0xfc1588317058e)) (q (w 0xbbc130875d07fa 0x1c7c38787450e8e 0x1d4c33e80d51266 0xfe3ab865d03c6) (w 0x261c04083d31321 0x18c03d800508f2 0x24f2151c65d0e8e 0x93a054c86d0152)))) (q (q (q (w 0x1d1c0548aed033e 0x2a40ee8aec8153 0x1ce2054c65d0e8e 0xfc054813b065e) (w 0x19740f187530eae 0x1ce44d98696807f 0x1d4c09d81350106 0x103c21e408383c6)) (q (w 0x7240e283ff10ea 0x2a62998a4d0ee2 0x11e44c387cb1321 0x9ac00e80a9000a) (w 0x15e42f986010b6e 0xad41b083630b62 0xb6c16c89850eca 0x15ac2ab85c30bc2))) (q (q (w 0x1ce43ca812f0ae2 0x20c364897f0546 0x1d143a3803f0a06 0x1c7c299852b0e1e) (w 0x1d4c33e80d51266 0x17200ec65d03c6 0x5c04b8093039a 0x157c2db826b0002)) (q (w 0xd8c15a85b30af2 0x1d944c2810106c2 0x1c3c3a28739027a 0x617d808f0cfa) (w 0x218406d83cd0b45 0xd5c1ae8a01017a 0x5e23c83ab11ae 0x26cc34b87c915d9))))) (q (q (q (q (w 0x5c39c8001130a 0x1584047852b0e8e 0x9a416c856b0bc2 0x4842b885c305b6) (w 0x1bc33e80d5025a 0x78c3a9801d05f6 0x6499871f0a66 0x72c24789131499)) (q (w 0xb6413480010dae 0x155c2c585c305b6 0xbec09681210ae2 0x1d4c00e808f00de) (w 0x1c7c299852b03c6 0x633e80d51266 0x5e14c81710c6d 0x172a00ec8b90241))) (q (q (w 0x1ec16d403f867a 0x11b418988588107 0xbc41bb83528127 0x73600086ec8153) (w 0x6e20f1c7e51251 0x39c08f42a388f2 0xb1e06885508563 0x48218bc46f1101)) (q (w 0xcbe036831f950a 0xbbc1e9c46b10b1 0x10f62f08a32881f 0x11b645b819d07a5) (w 0x19f2247c4f90a49 0x27c08a45b1825e 0x16ee3be83b8813f 0x1d1c53745d18246)))) (q (q (q (w 0x18062d88739024a 0x19f4300812d0cb9 0x29dc0d746019672 0x1d76078872c8d93) (w 0x13a410ca6d0e3d 0xbdc38f404f801a 0xaae15d82aa9077 0x216623081cb0ebd)) (q (w 0x220a430c37905a9 0x13fc34e486d9152 0x22062eb80908d3b 0x220e29682fb11c5) (w 0x171a2ebc5d706d5 0x249418b47598eb2 0x25e417148b783aa 0x244e27a84be91c7))) (q (q (w 0x24e248fc26905b9 0x1f9445d49258016 0x1d6416c493385b2 0x24f6070811e8eb3) (w 0x1e1a4bcc269121d 0x27424bfc0f10bae 0x1eac10b46cf8d9e 0x1dfc46386f49367)) (q (w 0x10a415d88ae8eff 0x11bc0ea89969403 0xa842de81749467 0xdac0c68043056a) (w 0x176c10c82150512 0x12bc30b86150ab6 0x1504390404381e2 0x8560bd8aa8831b)))))) (q (q (q (q (q (w 0xa2629e898b0379 0xa8621987d915ad 0x24215ac53b133d 0xf9c0dc45bd81d2) (w 0x20f429b4617892e 0x267e1bc8168907b 0x5ae14c846302d5 0x8923bdc77b080d)) (q (w 0x7444ca4a4d8466 0x183a538c1770462 0x273c51941038206 0x29e640c85369467) (w 0x7e2542c3791309 0x3a42ee4a998186 0x6744dd8952953b 0x80a552c4f90326))) (q (q (w 0x57c0444aa786f6 0x26560db89948113 0x15a63dc83850ad1 0xbaa554c5c50af5) (w 0xa6441e41b5836a 0x88241ec46309de 0x264231cc2230c72 0xa641b54aad846e)) (q (w 0x6c4578895c957b 0x1bc4994ac3835e 0x2b16575824e9267 0x1562563c5210ddd) (w 0x2a9a564c5430706 0x117c3fd4aa781d6 0x214e27588528ff7 0x1bc38e83ab0fc1)))) (q (q (q (w 0xbbc2c7813b0cb6 0x11ec38e47e180c6 0x196c036806f0daa 0x1f8429e83c90276) (w 0x2aec10146d585de 0x163a3f0c3730e56 0x2342565c73705de 0x1f8445848d1879e)) (q (w 0x1f7c09c852905de 0x1b54092811f0ada 0x4e455d87371596 0x2aea3f0c7371596) (w 0x2b3639b8acb0272 0xbd456fc7b70e39 0xbbc56f42f585de 0xca570c7e10526))) (q (q (w 0x34c12d85d306ca 0x9643a981e10656 0x22c41b9872b0016 0x1c3417a8ae1059e) (w 0x14a417787410d6e 0x4e434a813b0cb6 0x1f8415982930cf6 0x15bc2b2856d0fbe)) (q (w 0x1b540928acd023e 0x1caa019c7371596 0xa4c0198adf0536 0xd2019c2ef0fc2) (w 0xa44175809b003e 0xeb4202826f0792 0x243412c401f88ee 0x24ca04dc4df006b))))) (q (q (q (q (w 0x1c74550898f0532 0x173a12dc65b0e9a 0x15ea137c0f501ee 0x29e420c429188ba) (w 0xbd607486928537 0xcae39580f10dfd 0xd9626b81ed0bb1 0x174e297853313fd)) (q (w 0x16f235bc77d0241 0x1eac59b46d594ae 0x39c3d581228fc3 0x104c385490d966e) (w 0xe8a4ffc25304ae 0x22360788495111a 0x289252bc0cf12c9 0x1d4a53cc2a90306))) (q (q (w 0x47a566c541077a 0x23360368303119a 0x262243bc0b910ed 0x3544254adf83be) (w 0x2bd60be898895c3 0xf2257bc06d0ed5 0xebc4f74afb8276 0x8d457a89529613)) (q (w 0x13a45498b0509be 0x2c3626f895295eb 0x2c32588c79f06a5 0x2a4e5498b05046a) (w 0x2bd427587271455 0x13ae2748b0502fa 0x2a4a155c04d0555 0x28404f44eb89d6)))) (q (q (q (w 0x28603d82dc813f 0x2a4e39d89290e41 0x19f20fec1fd0e55 0x25ca270c67f09c2) (w 0xd1c19c497388d6 0x1d341cd872a8673 0x2a845018736868f 0x14ec059800a95eb)) (q (w 0xac434c40b38a7a 0xa643ac4b058e06 0x16ec3c34b0d8e6a 0x2c4e1bc816a8b77) (w 0x1cec38a88450d1d 0x1ff437b87230e6a 0x2c762908402908b 0x7f253dca5914f5))) (q (q (w 0x1c743aa869500f6 0x2c8e17d82da83fb 0x1432484791555 0x2c96031807b00de) (w 0x2cae0dd81771321 0xaee17682bb05d5 0xbae27a84cd0611 0x1c72184c7e1070d)) (q (w 0x2b343ab418d831a 0x1f860738af6870f 0x2b3603182ef12e9 0x127257bc68b093a) (w 0x269c22a4b338332 0xf7c1d249a793ae 0xf7e1678b42874b 0x992000c4d70001))))))) (q (q (q (q (q (q (w 0x14ec452426584c6 0x20fe27f883e914b 0x244a414c4f91051 0xc2c00f4913899a) (w 0xc2e23889a2803f 0x2cda3bcc2630ef1 0x13d426849a389ce 0x226623d889889a3)) (q (w 0x202213c475084d 0x119c041408188f2 0x267e2a1899e8107 0x12824ebc4f3154d) (w 0x119c05044a188ee 0x2a9e22f8b228143 0x281a578c21115e1 0xdf40534a0789de))) (q (q (w 0x25fe279897e814f 0x2402184c4e70611 0x4c42ca490194b2 0x43627c810c8b2b) (w 0xc021efc3df0989 0x11ec436430188f2 0x16060a08580898b 0x2a922b4c46b0ad1)) (q (w 0x11ac30b486d8336 0x114e4d384528c2f 0x37a4d3c18d1631 0x150c3e640df8756) (w 0x2a962778ae88f9b 0x572453c101114d 0x8443b9415d8a5a 0xcce19987228ee7)))) (q (q (q (w 0x10b2466c1cb1199 0xc5c026849b07ce 0x5ec23781b90886 0x11d40dd404d83aa) (w 0x118c5034ae98302 0x27661d789d8940f 0x1fea486c4e71219 0x150455247fb8a8a)) (q (w 0x23d627c88f4954b 0x12466c5451199 0x2a8c39d4b1980f6 0x2c8e11c8a129547) (w 0x99c29182c91375 0x2cde26684051646 0x148a0f1c1e30241 0x2cdc3f14b399646))) (q (q (w 0x2a4426887850fae 0x134627484df0afa 0x24722bec4b506ad 0x16440e7422d845a) (w 0xf844e3414f829e 0x27ec00741cf846a 0x164629d853d13f2 0x247639d813b0751)) (q (w 0x1a524e3c4f911ad 0x24ca34cc6990a82 0xb3c3918a3901e2 0x2cde1fe876e93f3) (w 0x194a59dc9cf0489 0x11ec53249f993f2 0x79c265851094cb 0xbc41b08039045e))))) (q (q (q (q (w 0x1c4c338868d0dc2 0x150c35687070e4a 0xe6c34540398502 0xe4121822f0d26) (w 0x1e242a1835302d2 0xccc3ef86270bc2 0x128c31d856d0ad6 0x19ca01cca310ffa)) (q (w 0x101a121cb0b166a 0xbd2178c2430072 0x14c4447815d08c6 0x14c4074815c85eb) (w 0x16440bd880a8737 0x27ec16083cf04ce 0x133c29d83af0a7a 0x26340ce8628880f))) (q (q (w 0x52c0c188150fb2 0xf3c19b84c10b46 0xebc29e89fb0f7a 0x10ba203c4070a76) (w 0x1340ea849d13ea 0x12026c44302f6 0x1a4a203c467080e 0x132e092812b0f92)) (q (w 0x3c437e8237132d 0x223c298815d05ea 0x119c00281d508c6 0x41434942f5931e) (w 0x132c17a8adb06f6 0x263c233800503aa 0xbd640f8463111e 0x14ec231840713c6)))) (q (q (q (w 0x101e1d783ab0a7a 0x206a265c3af145e 0x1a2c292849d159a 0x11360ea8105089a) (w 0x18c1778b330375 0x15b42f1878706a6 0x1432288c1d50a7a 0x1044205821910e6)) (q (w 0x189c4ea86d90652 0x3c428887a90fbe 0xde4298852d0a76 0x8dc0d08af68817) (w 0x7540bb89970376 0x4ac051868a8823 0x1044379840b024a 0x14265844d0096))) (q (q (w 0x14ec4c78a5b0e36 0x1c4c29680b30a7a 0xeac1d784070e2a 0x14f402685908147) (w 0x102e1d780a30a76 0x1c64468817b1455 0x104605183af080e 0x60c40a8a270375)) (q (w 0xf3c29e853b0822 0x16420c1c0a30816 0xebc1e781831352 0x280445641838146) (w 0x99c4a1880b145e 0x14ec1a883310ec6 0xf3c20387190a7a 0x1455a80a3122e)))))) (q (q (q (q (q (w 0x1272205c3af0306 0x202c2208a0115d6 0x102c25f88710823 0x1455a83cf122e) (w 0x101c38c80a30306 0x28e1d7853d0a76 0x60e33880d50dc1 0x3fc07d80450229)) (q (w 0xebc29d82f0808b 0x21ea07dca910756 0x29c44a240ff8a76 0x2294314853d0a76) (w 0x136c538893e85e3 0x18a41788351097e 0xbc6452853d0a76 0x1a3c203c8cb0b7d))) (q (q (w 0x19cc06a85bd054e 0x15bc2aa82068817 0x19cc06a840b0883 0x113639187150dc6) (w 0x4bc0f28441054d 0x794103444181aa 0x17c11b8112840f 0x4744bd868b01c2)) (q (w 0x165c2b987950b7a 0x3542208713040e 0xfec0ab80b3075e 0x292103c12f0a7a) (w 0x192434280a580be 0x1ba417782f915ca 0x7040b388d10c6a 0x162c2e181af0362)))) (q (q (q (w 0x1b7c2b685710fbe 0x8dc54a44418dc2 0x23ec08f868501c2 0x1b7c3708b250882) (w 0xebc29d812f040e 0xfec0ab80a30166 0x24f44c942078a7a 0x8dc02f81970b7e)) (q (w 0x384092811e80bf 0x8dc02f8113022a 0x2c2c47d866080bf 0x29431f405f80be) (w 0xb641cf866105de 0x234433c829915ca 0x6bc0d881c102ce 0x15c43ef858b0b86))) (q (q (w 0x19bc03d805f0ada 0x1c05982070ce2 0x7cc07f80cd004a 0x2294314844d0042) (w 0x14f413c83fb02ae 0x79417885a3000a 0x861d783ab0146 0x96202fcaab0009)) (q (w 0x284424740a593b6 0x136c26040cd8472 0x14ec263835107e2 0x8601081158a7a) (w 0x6be38980f10de5 0x2af2103c25b0e55 0xcdc0fa425981e2 0x147a12dc021022a))))) (q (q (q (q (w 0x133425f42f18892 0x3ea1a8c25b0a76 0x8f4220c0630ffa 0x11261d5853d1036) (w 0x2340db80990349 0x123e58885a0889b 0x1bfc34380e91549 0x1bcc37a87030dfa)) (q (w 0xccc24782188997 0xbbc3fe84cb1462 0x59c0cb82cd0226 0x2cc29e844d0376) (w 0xabc1d580b508a2 0x44c220444d875e 0x11341d281a30376 0x7442248a0f049e))) (q (q (w 0x58405983ab0a7a 0x68e0bd88d08227 0x68c089844f0f1d 0xebc29e816107d6) (w 0x44c26d83f28227 0x2454314826706b6 0x2fc05b80bb06a2 0x132448c8009001a)) (q (w 0x4540f2825b097e 0x14f429d88a50042 0x26bc08f402181fe 0x7cc26340b78c76) (w 0xa644bf40bf866e 0x1c8439787030ea2 0x44e29e88b681ff 0x1c5439a89f90ded)))) (q (q (q (w 0x5864ef872e822b 0x2c740b0854315a1 0x58454941a3816a 0x16ea12dc7210eaa) (w 0x2c3438a435189e6 0x280c49943f38e46 0x110638a87370ca6 0x1c8c38a87350532)) (q (w 0x284c29e8a70889b 0x82227c53b0042 0x2cdc395448f879e 0xd4c56d837909ba) (w 0x15ac0b085570bc2 0x144608f87590ae2 0x233432745bb816a 0x16ec39082a10e3a))) (q (q (w 0x25ec2df844d1542 0x17841a0899e8b77 0xbf42b6856b0c4e 0x3541d1811d05fe) (w 0xa8438e866f06f2 0x1c4c38b86df0e42 0xd1a150c4a30e0a 0xbdc3aa872b06f2)) (q (w 0x2a44150807b0a22 0xebc1d580a3016a 0xa840928b028543 0xebc1d580a30b76) (w 0x1cdc081840a8543 0x1c5439d86e30e6a 0xebc15081038e46 0x14247889b0756)))))))) (q (q (q (q (q (q (q (w 0xf2c11280e1089e 0x8425b8b391426 0x96a150c53b0166 0xd1e0c1898506f2) (w 0x158c15387f900f6 0x17e42f085c30ae6 0x15741cb85370af6 0x1fe2227c0b51522)) (q (w 0x17143cf82a7068e 0x2b6a1a3c07b0ae6 0x78c1d081610ba6 0x1ec29d85f5019e) (w 0x1cac503874c83c7 0x113c1a385fd03c6 0x78e1d783ab0146 0xd4c4cf83bb1121))) (q (q (w 0x17dc3cf86070c4a 0x2b5c2b183790bfa 0x1c4c38b87210e3a 0x128c22781e30e0a) (w 0x2d454880a3075e 0x2c0c2df41e38756 0x40c1d581e3024a 0x6645758005139a)) (q (w 0xa840b3817d02ee 0xf6c1e583ab075e 0x12dc59c84bd1426 0x8c429d80b30042) (w 0xc92081c0211426 0x3e419884051196 0xeac2a984c309ba 0x29c415a83db0166)))) (q (q (q (w 0xebc3e982af0a7a 0x8c411081970332 0x21dc18c40f98a76 0x14f429d835b07f2) (w 0x17dc041856283c7 0xbbc1a985e10fb6 0x99c0a682cd0ffa 0x78c134827104f2)) (q (w 0x3e425a84cf09b6 0x65c57589cd016a 0x88415781670332 0x29c411889f10fa6) (w 0xeac1d7853d0a76 0x2a4415a83db0796 0x2cc5098103019a 0x88207cc021091e))) (q (q (w 0x49429d8231158a 0x40c1ed80f9029b 0x1cda07cc0211426 0x17e4177860f08da) (w 0x102c03d856d07e6 0x1cd438a8723000a 0x8dc3fe87ae832f 0x28cc11087370452)) (q (w 0x28c29d819702ee 0x8415a80e10796 0x1cec1d787150e46 0x1cd437180b3019a) (w 0xf6c07c814d0756 0x123c08180211426 0x158c4c28498819b 0x15ac3ef85f90bc2))))) (q (q (q (q (w 0x132c067877f0ada 0x137419b84c906b6 0xfbc0a381670226 0x6ec3e3808107ce) (w 0x93c031813d0512 0xebc29e844901f6 0x33422883db0796 0x1ff40108a1303a2)) (q (w 0x195c32540f98756 0x3ee324863f0cb2 0x16540b580f10df9 0x2c6c49940fb81f6) (w 0xde455c829913e6 0x26b2081c0fb15b6 0x3541d182ef08da 0x6bc337864f06f2))) (q (q (w 0x44e08186df0e42 0x16ac02e8a7304d5 0xd8c52f87cf0abe 0x1d9414e829706fe) (w 0x17841cf82db06a6 0x15c42b585610b86 0x19c440882f900de 0x1c4c39786e10ca2)) (q (w 0x44c38387250e52 0x24cc32f405d8316 0x68c2a189f31636 0x28dc02e80b5163a) (w 0xebc07c8101047a 0x284c06680a30756 0xbbc23640f98042 0x8f451b8441022a)))) (q (q (q (w 0x28e439186f701e2 0x1ff419941138e6a 0xf3c07c86f70226 0x284c05183ab075e) (w 0x281a07cc0cd0042 0x18b40b8856d0bf2 0x1c8c38a86f70e6a 0x158c0ef89cc8227)) (q (w 0x5c44e48a070866 0x19bc06a87a0829b 0x17fc3be8a8b0dbe 0x40a0a6c451029a) (w 0x2bfc2a1877b1196 0xe2081c6f30e06 0x1ec2a180fb1196 0x53438d875115b6))) (q (q (w 0x44c228853b0206 0xe4465805c81f7 0x1bd403d8543114e 0x3ec39487130e5e) (w 0x11441e5853b0226 0xebc07c8005079e 0x8450980a30756 0x101c1214039819a)) (q (w 0x8450983ab0072 0x17611f891a8073 0x8450980b30072 0xb644948a028043) (w 0x28e34182d88073 0x1c82059c0d50159 0x1ec38e40cd86f2 0x290447b865281f3)))))) (q (q (q (q (q (w 0x40e19488bc81f7 0x1c4a022c045021d 0x13bc39f40cd819a 0x8e431441138e4e) (w 0x44c3c284d11522 0x44e2758a911236 0x1e14548802113dd 0x11dc005414d89d6)) (q (w 0x534275811302d7 0x10a41d284308227 0x7c36183c2829b 0xeb418782651136) (w 0x28643ab401f8802 0x13ac02b8784832f 0xbdc37f41a388a2 0x8e601084ea83c7))) (q (q (w 0x9da132c3ab14dd 0x3f43db427788f6 0x1152144c3451182 0xa8629d84f71126) (w 0x1ee426d82470a4d 0x1ba2123c40507ba 0x1bac342864914fa 0x14ec12683c4855f)) (q (w 0xad60cd819d0a4a 0xeac48782710f71 0x66c0ce81531376 0xb620cec2b5070a) (w 0x10d44c142b58532 0xc662318692859b 0xc9607480f10d0d 0x93a199ca31135d)))) (q (q (q (w 0x4721a3c23f033a 0xc64345435b8a36 0x18c03d88868633 0x5c4369437f8a7a) (w 0x15bc2aa8632873f 0xf76134808287b7 0x28bc2c8846313c5 0xfce56786e087cf)) (q (w 0x1eda1fcc3bf0d31 0x10aa203c76d1682 0x14ec24d849d0c2e 0x9f42d9440b8a7a) (w 0x3a444088c48853 0xf4a218c6490c7e 0x2882220c9cd058a 0x2414493444994b2))) (q (q (w 0x11c41e7802104e2 0x12fc1a2839484e3 0x1b121cac5390a46 0x11c44d0444f80c6) (w 0x112602e844888a3 0x6c01e832d0b71 0xad416b89d305aa 0xcb614c87db0baa)) (q (w 0x25f413982a91131 0x123e078836a88ab 0x29ba24cc06d0cb5 0x8c3044137826e) (w 0x19c4272867e896f 0x11cc154869a897f 0x13462a18aee8997 0xd4a148c4e30521))))) (q (q (q (q (w 0x10aa288c51308fe 0x2b8c086442b88b2 0x2bd222cc4f9046a 0x244228dc2ef1162) (w 0x22fc13382870afa 0x99c160846b0042 0x1104464889b0fc6 0x1106200846b13fa)) (q (w 0x148e50a8a1312e5 0x75452284b11091 0x110444d8a590a46 0x12c626b81cd0042) (w 0x179c4a684970369 0x99a0dac46b04e6 0x8420345538576 0x244a2b1c00b04e6))) (q (q (w 0x15f626684f515ba 0x1cea2c8c0d510b5 0x154a2cac02111ca 0xb522a9c27312c6) (w 0x8f400845ab8f46 0x51450386b28b73 0xb8419041418282 0x13f41e68261061a)) (q (w 0x2740bb83171466 0xb140bb88f9062e 0x11bc24d849f133a 0x9cc0db84c4828b) (w 0x10040a241b7929a 0x219457241458a06 0x1cb427581cd10fe 0xe3408b42c588c6)))) (q (q (q (w 0x2872190c3ab061b 0x60423a842b144e 0x29c4509442b89fe 0x126e21584ff08ea) (w 0x1d2a24fca570239 0x35419744c589f2 0x734362867c8b77 0x197403689490dda)) (q (w 0x26222e9c1e50dae 0x20b438f45f59606 0x35436b81cd125e 0x1ce443f86ed0cfa) (w 0x17d4092813b09d6 0x174e05d80c30ba6 0x1d4c38f84ff12e1 0x119423084670e9e))) (q (q (w 0x174e2e981f88beb 0x73406a84eb06d9 0x1d4c230867d0dda 0x72c19745f78dae) (w 0x4ec32e80d50bfb 0x28d411a8167158a 0x21fc2a087390eae 0x174c37687470bee)) (q (w 0x1b5c3a984610cfa 0x18261d587388bef 0x180433e860f825e 0x18022fbc5f70c2f) (w 0x2b1410f460f8c1e 0x1a5c11985dd01c2 0x1d1c1dc877d0b7a 0x1d4c23085d3039a))))))) (q (q (q (q (q (q (w 0x1b5c30786ed01aa 0x18ee39684eb0cfa 0x150439c87b50ead 0x18ec32bc74710fe) (w 0x17dc03d871f0ea6 0x2a74396463b8dae 0x1ce434b887f09d6 0x183c31d813b026a)) (q (w 0x17dc03680d50cba 0x1b5c0e6875308c2 0xd322fbc67d0dda 0x1004173434d8466) (w 0xdb41d685f485cf 0x73403680d5027a 0x1974275867d0dda 0x49436b85f705ce))) (q (q (w 0x46c14980e28c1f 0x282c3ab837910de 0x13fc45580e10212 0x11942b6874f0fbe) (w 0x1b406a836d0f2a 0x49430781390e72 0x13ac33e86ed039a 0x17dc173865d0e5a)) (q (w 0x17d2071c6d70ba6 0x1b406a836d075e 0x13ac33e86ed039a 0x17dc36b82e70cba) (w 0x17dc071879c8237 0x1ce458a811a81c7 0x38e2fb82e701c6 0x119c06a807b06d9)))) (q (q (q (w 0x13ac071871f0c2e 0x19f437686d7039a 0x1d3c23283b881c7 0x1ce208dc1cd09d2) (w 0x38c2e9c87f077a 0x15cc2de40e38bee 0x1a5c07582170b42 0x13ac37682290482)) (q (w 0x1cb4459874f02e2 0x38c33e86d70e02 0x17d643f8739070e 0x4ec32e81cb149d) (w 0x285c0e080168bef 0x93c0fd871f051a 0x17d44c485f70cae 0x174c3a988b30e9e))) (q (q (w 0x1ce41c383ab0c02 0x38c38086d710fe 0x5c43af40178e5a 0x1194204811b0f8a) (w 0x56c03481b0851b 0x1a041cf80f30196 0x71c0e1824f0452 0x1d14387828d0382)) (q (w 0x5c423286ed039a 0x1a6204811b0f8a 0x93c11480f1073d 0x2622079c465039a) (w 0x1a432e80f303ba 0x1a627587010e5a 0x1a409d81391651 0x1a6204811b0efa))))) (q (q (q (q (w 0x119c3a9801f0e3d 0x180200fc74708c2 0x7c1a880f38756 0x197439681cd00da) (w 0x5c034874f0e02 0x2a2a00fc6d701c6 0x15cc396870101e6 0x13ac0e684670af6)) (q (w 0x1b5c00f813b1042 0x1d4a00fc01701c6 0x1a5a034c46105ce 0x295c2ee40f393ae) (w 0x1c7c0e6860100d2 0x13ac36b83af01e2 0x38c380871f002e 0xebc38f40698e5a))) (q (q (w 0x33c4b4888c8387 0x70c13989650952 0xd443be845b0236 0x1974098806d14c6) (w 0x1c0436b81cd00d2 0x1ce400b872d01c6 0x19f2034c71f003e 0x1ce4376807b0f2a)) (q (w 0x119c2bd8573003e 0x73400b86d700d2 0x1b243f0401789d6 0x7e15885710b16) (w 0x14dc1b688191001 0x38e06a82a680d3 0x18ac1ba82f30b65 0x1e7c0548a5f06e2)))) (q (q (q (w 0x2c41b5411b8af6 0x15ec2ed80ed0bba 0x4c648486968163 0x5c0bf800d1259) (w 0xe6c38f41c789fe 0x17741f7837b1132 0x13ac39687810d2e 0x204c028804901ee)) (q (w 0x11d427f81c701c2 0x33c3008017039a 0x6d43a9404990fe 0x1d3c1e681c788ba) (w 0x1d4c177844a851b 0xf340da89410bce 0xa341cb86070382 0x21fc00b817f14ca))) (q (q (w 0x6d602484e9039a 0x1ccc32e89870fed 0x18040e681b50e3e 0x13a400b887f019e) (w 0x5c23c80490e9e 0x89c05d81f88093 0x14e422d85dd01c2 0x6d643f80cf039a)) (q (w 0x242c173cb31043d 0x38403181bf0052 0x5c0e685dd06da 0x2e4173439f819e) (w 0x224225c5b51216 0x5c0da839f151e 0x5120dac4e910fe 0x6dc547414583b2)))))) (q (q (q (q (q (w 0x18040da81b7879a 0x213a1cfc049002e 0x1a41498437007e 0x18c3a7874505d2) (w 0x186c14082ef06da 0x21fc274872d0c1a 0x2132034c601039a 0x1a438f80a9007e)) (q (w 0x186c30683790502 0x17843a787450e5a 0x73443f84e9072e 0x2ac0da81670c02) (w 0x33c1cf80490b6a 0x8ec098403f8c02 0xfc3ab84f913ca 0x16d405c839f0bba))) (q (q (w 0x21fc0678017039a 0xfe300804909d2 0x2c7c4c281db0ea5 0x15641778a050e3e) (w 0xe5c2f08601002e 0x1d4a034c1cd10fe 0x117425b83f5092e 0xac3a783cd151e)) (q (w 0x4c600b89c50052 0xd9c2f781550535 0x1c3c35d872d0a9e 0x13a40e6887f0e9e) (w 0x4c42ee806902ab 0x73401f8015138a 0x13a443f80cf002e 0x180402481b502ce)))) (q (q (q (w 0x261403c8154807f 0xdb43a9871f0bc2 0x11bc23d83970bba 0x6d40b3803f08b6) (w 0x180400b81cd09d2 0xfe024887f019e 0x1a601480230f01 0x16d448580b90d39)) (q (w 0x5c024803f00d2 0x12614a8016807f 0x23142ee828d0e3d 0x14fc27c8757070e) (w 0xfc39c81cd009e 0x5c024874f09d2 0x1f7c07b86970e5a 0x1804070811d0ada))) (q (q (w 0x23cc1c34131819e 0x384098845b0bba 0x1ce40678601039a 0x5fc02484e9007e) (w 0x11e400b4131802e 0x79410786ec82ab 0xb9c0ab80cf039a 0x16641b68063037e)) (q (w 0x5fc06781cd0772 0x29920aac155002e 0x5fc0248a8f051a 0x21ac1c341b5802e) (w 0x5fc09881b502aa 0xfc39c8601002e 0x112c098c04909d2 0x4c402481b682ab))))) (q (q (q (q (w 0xd0a0bfc01702aa 0xba41568263057a 0x16f433e41b5861e 0x93c09c86ed0d2e) (w 0xba4177848d0382 0x1d4c21a84170526 0x4c43a78747036a 0x55410e853902ce)) (q (w 0x15ec2b9872d0eae 0x14dc40c83970c0e 0x1ce427c838702fe 0x73402484e9007e) (w 0x19c03585f0836b 0xbbc18e82b50cba 0x1972033c70f0d76 0x19c24e81db11ee))) (q (q (w 0x20f421984350ea6 0x5c0da871f140e 0x2ac3a780cf0c02 0x5540b381310b6a) (w 0x15cc39687570a72 0x14dc40c857b0b8a 0x1ce427c838702fe 0x73402484e9007e)) (q (w 0x19c031836c80cf 0x73427c838702fe 0xfc39c80cf0c02 0xe1a033c04909d2) (w 0x22ac34b406b898a 0x15ec2b9811d01d2 0x33c300872d039a 0x1ac033804909d2)))) (q (q (q (w 0x4c448585b50172 0x1d4a01fc03f0e72 0x19c01f845d10ba 0xfe024874f002e) (w 0x5c3a3898b1389 0xfc00b84790046 0x59c4c381ba807f 0x2141748293082e)) (q (w 0x12600b847b0cba 0x19e43f83870e71 0xac2035c4ff12a5 0x19f2098c9a30f56) (w 0x1bb42d085730c7a 0x11e40dd8167042e 0x1e94073822f002e 0x55638086970eae))) (q (q (w 0x1d4c38f8575130d 0x5c0e6846f08f6 0x5c3a3898a82ff 0x55409280e702fe) (w 0x1c0434b87a500ce 0x25c018867c82ab 0xec23f84810b02 0x65c0838513031e)) (q (w 0x5c0d3874508ba 0x1a5c0338757024a 0x10ec2c186028063 0xec02c840d02ea) (w 0x5d60838513031e 0x5d41c18a550e71 0x21432e80310ea6 0x15843138567034e))))))))) (q (q (q (q (q (q (q (q (w 0x1ea410b824d0ae2 0x15ec11780e70ada 0x73403382b10ae6 0x4c437681e7002e) (w 0x4943ab869700c6 0x10ec2af86028063 0x63c01d82b900b6 0x65c083851302ea)) (q (w 0xc438f845f08c6 0x85c3138567034e 0x8bc073856d0f52 0xac42b9857b0eae) (w 0x19c34b812500c6 0x1e940aa8017039a 0x1d1c4c840318e02 0x29a201dc01708de))) (q (q (w 0x19740dd88d70842 0x2b7c08f88bb00c6 0x1c7c547845f0ea6 0x19c369845b002e) (w 0x16842b981cd0a06 0xc202dc4e7042e 0xeb41e241078272 0x55614488b48263)) (q (w 0x4c447387470739 0x16c2818211020e 0x4c60e8898880b7 0x41c02d8229049e) (w 0x16e2818211002e 0x4d40bac8bb0cb9 0x5d438f417f8062 0x93c3a385b882eb)))) (q (q (q (w 0xbbc541418f95be 0x9141c181a106a6 0x2042da818f0d2e 0x5fc127817500fa) (w 0x15cc3cf875315be 0x1b4c2d08a8f08be 0x84400b81cd042e 0x1ce4281806709ce)) (q (w 0x1cb203ec71f00b6 0x2c7c376867d0166 0x8bc34b8017146e 0x16c39c807d0452) (w 0x17ac3be849e80fb 0x19c4dc808186a6 0x261c3a983030a06 0x16c39c801703b2))) (q (q (w 0x189428840b380fa 0x1b4c2d0859b0f3e 0x19720bac4e7042e 0x20400b8303146e) (w 0x5d4114822f0d2e 0x1ce42818067039a 0x1ce44dc807d00b6 0x208c431405b80b6)) (q (w 0xec33e80d5139a 0x1f423d8211039a 0x1d4c05986ed002e 0x6644e6403b80b6) (w 0x1f601d887880b7 0x14942d9828314fd 0x6403a83730aa2 0x1b2c1a88559067e))))) (q (q (q (q (w 0x1fec30380af0452 0x1764369872d05ee 0x8e438f83970bba 0x1f43ab8753075e) (w 0x1c3c35d87010076 0x21fc29d81cd0e8a 0x1d5a00cc3ab0e72 0xdcc1bc84331062)) (q (w 0xb144e9883d0d2e 0x7341d7871f0e5a 0x15743ef887f0a76 0x640c084e90e9e) (w 0x21fc00b81cd02ce 0xdfa00cc3ab0e72 0x15cc08f88bb130e 0xebc11c871f0af6))) (q (q (w 0x1ce443f8017039a 0x1c0200cc0190756 0x7644b740818eba 0x1c02057c017130e) (w 0x3a40788697155a 0x1cb4059c0170e8e 0x16c400c853d0336 0x5d64c483ab0e72)) (q (w 0x14ec00b89970101 0x1ce42d880190a7a 0x5fe0ba89890756 0x64c0c7c2250101) (w 0x3844c4817502fe 0xeac39c85b10032 0x66c0c740198a76 0x5d6070853b0326)))) (q (q (q (w 0x5ec3a984430815 0x5c38f8a8f08be 0x2cc4cb870082ff 0x5c0ba872d01e2) (w 0x2ce4c4853d0a76 0x2aca03ec07d0e01 0x5741bc8757087e 0x14c43a385b10e5a)) (q (w 0x1d4c0bf8a8f0166 0x641d7871f08be 0x7544c440b38c12 0x2ce56f80b282eb) (w 0x2cc3a9845f0385 0x2c42a840198032 0xa6415a807500f2 0x1e6421485370b86))) (q (q (w 0x12a2059c5370b86 0x15641bc87570032 0x21fc00c8601039a 0x73452b884a82ff) (w 0x63e43f80190c02 0x11ec0c789ef0e01 0x1c3c35d80b30e3e 0x18ac19f80170e8a)) (q (w 0x15641bc875706ee 0x21fc00c8601039a 0x297a059c17f0e9e 0x2cc396417f858e) (w 0x63e2008a668167 0x68623d883b0ea5 0x109c3a784350091 0x1c7c04282e90a7e)))))) (q (q (q (q (q (w 0x19741e9875305ee 0x14dc40c8019002e 0x2bc17781cd10fe 0xf4c3a940498166) (w 0x2bc17780490606 0x3cc39640498166 0xba414989891196 0xc0c38f865d010a)) (q (w 0x23d43a9870105ee 0x5c02487570a42 0x7342ae87df0032 0x12605982ef10fe) (w 0x12400b846f0341 0x8d450e40498166 0x122057c0170936 0x2364547404989d6))) (q (q (w 0x1243a7845d0ea6 0x18c57480808167 0x643008121023a 0x1f2040c0b3002e) (w 0x1f60dd8ae902ce 0x180400b80630232 0x3ce024845b0032 0x1d743808a990d39)) (q (w 0x33c1ac80f3023e 0x1c7c22f87530102 0x180400b830108aa 0x20605980490032) (w 0xec079c4a90ead 0x180400b81bb02ce 0xee024845b0032 0x21432e8a2301e5)))) (q (q (q (w 0x180400b80f10076 0x1c0201dc7530032 0x2cc396803b015e 0xee040856b0bc2) (w 0x18041bc840f06a5 0x1d5c396887f0032 0x2cc00c803b094a 0xee040856b0bc2)) (q (w 0x1a5c3808aad1439 0xde40ae839b01e2 0x1d4c25287570e5a 0x1d1c01d871f08be) (w 0x116c00c8601002e 0xee05980490a62 0x13c25088df0b69 0x5c024845b0076))) (q (q (w 0x1f7c437872c809f 0xb44169811f0ada 0x1d5c01d80e10c02 0x1c7c22f8753094a) (w 0x1240278a8f0032 0x180403e80168103 0x15ac21e407d8032 0x20403e8063023e)) (q (w 0x117c3a984a50eae 0x384027871f151e 0x21fc00c86010076 0x2b7c01dc04908b6) (w 0x1c7c17789d8809f 0x124027875308be 0x21fc3008a4280fb 0x1f400c84a90eae))))) (q (q (q (q (w 0x1d4c22f871f14ae 0x1c02027c049009e 0x13c00c875d12be 0x117c0ba8752809f) (w 0x12400b804f0e3e 0x71c547404f8076 0xec02783cd0e9e 0x5a01dc0190092)) (q (w 0xa8412340498262 0x29f432e404f833a 0x1ce400c83c50276 0x1c7c19086970076) (w 0x1ee43a9872d0e9e 0x5c4f087471272 0x1f600c803b0e72 0x25f453280531131))) (q (q (w 0xf344e0807d04e6 0x5c23c801913c2 0x1d1c42f407d8092 0x1c44bf4081802e) (w 0xd5c19480bd0102 0x11e430083fb06ba 0xa645288701079a 0x27843a788270e3e)) (q (w 0xc7432e80170e5a 0x1242b480190786 0xec39c807d0e8e 0x1bb42c8867c8103) (w 0x9a43cc85c70efa 0xf0c38f82ef0102 0x27843a78601104e 0x643968a510e02)))) (q (q (q (w 0x1ce40248569002e 0x1f603e87470076 0x9a42e1807105b5 0x201c1f885370332) (w 0x11e40e683cd151e 0x1f40338049002e 0x13fc08340718e3e 0x23f400b89e700fa)) (q (w 0x20601d87390032 0x279c26f849300e1 0x27441318827002e 0xf0c18e865d05de) (w 0xec39c80190e8e 0x251c02489cd0102 0x1dfa038c07d0e8e 0x15ec06f8573019e))) (q (q (w 0x24e422f87e90646 0x115426f84ff0e3e 0xb0c1e089e70602 0x180400b81cd0e8e) (w 0x12401d87390032 0x1c43a9807d00ce 0x12401d86108093 0xc449c88248103)) (q (w 0x643a384ff0102 0x12403e803b0e72 0x12600b801913ce 0x20600b801913cd) (w 0xfc39680e90135 0x39434b822f0e02 0x176c31386d10102 0x1d3c22e82910aba))))))) (q (q (q (q (q (q (w 0x1d1c1b9804909d2 0xec39c8019039a 0x1d4c03e80670eae 0x213438f404980e2) (w 0xd644b2874f0652 0xf14018803f09fe 0xec39c8019039a 0x65c396804900ce)) (q (w 0xec39c88d700fa 0x6408b801708f2 0x5e024803b0e72 0x23da00cc2ab0859) (w 0x4944d84031825a 0xfe13984068077 0x12623583ab061e 0x19dc1e18563128d))) (q (q (w 0x1e62033c46b0756 0x19aa038c4631552 0xec317822f0fd6 0x45c330403b86fa) (w 0x18fc024866f0076 0xf1433f8067063a 0x135c334403b8756 0x9a401d867900e2)) (q (w 0xd641ab83bf019e 0x251c4da84c9078a 0x19bc1d586771136 0x5c03382ef0092) (w 0x1f0c464867109c2 0x239201dc67700ce 0x12601d83ab08d6 0xeac49c87b90d9d)))) (q (q (q (w 0xee024803b0cee 0x12622485af0fc5 0x19e400284550cdd 0x19e22e846108be) (w 0xf2c33881ed0085 0x222c2d183290cd2 0x118422f8067000a 0x279c002404388ba)) (q (w 0x19bc034866680fb 0x117c0338679000a 0x19c2033c45d08c2 0xd1c0e740818206) (w 0x224c20d8452810b 0x2be46e88290846 0x19bc2ba82691105 0x443e84eb121e))) (q (q (w 0x264a059c67101d2 0x20bc06d8ab1074a 0x8d400589bb11e2 0x4ec059863e81bf) (w 0x2bc3dc838501be 0x21409281390cc2 0x19ec1d5867713de 0x19ba042c6690076)) (q (w 0x974074857502aa 0x19fc2a086770ce2 0x1984092803b0cf6 0x409d863f0272) (w 0x2be04284e10cd2 0x2bc27e816b0a7d 0x2c0c33240af8756 0x21041ce800b14c2))))) (q (q (q (q (w 0xeac33b80af0792 0x23da057c0850076 0x1452059c06f1172 0x257c33c83cd0eea) (w 0x1df42e280b30cde 0x19a400083b90af6 0x19ec33f854100ce 0x49404284bf0076)) (q (w 0x4ec31f83c305de 0x61d580af078a 0x22c33c8a7d0ce1 0x427e89030cde) (w 0x45c09d86610c7e 0x19ec1d580af078a 0x2041ab40018076 0x1f9c2b682690fbe))) (q (q (w 0x19fc31f80e71176 0x108c092813b0cc2 0xeac00583c5022e 0x19bc22f80010cd6) (w 0x19e177803b0cf6 0x277407389790fcd 0x49409d86610c7e 0x117c1d583c5022e)) (q (w 0xbbc01d867b0cde 0x206000866b00ce 0xb0c1d589370645 0x8bc0758766810b) (w 0x1984338867f0a82 0x21435c81370f72 0x19dc03380170102 0x433586690756)))) (q (q (q (w 0xec33d866f08be 0xca44ea867080cf 0x15b413487df06ae 0x1bc07382b10fce) (w 0x4ec330863f05f6 0xf2446d8373024a 0x19bc22f80670786 0x19ac01d867b0756)) (q (w 0x11dc01f403b8002 0x19e01d83ab007f 0xcc43bf83db002d 0x4944b288b5019e) (w 0xe7407e83c5022e 0xeac33b803b00ce 0xee000866b0cd2 0x5a033c4331501))) (q (q (w 0xddc3e7408188a2 0x6a410940af86ea 0x19ea059c1ed12c2 0x150c33f85450a42) (w 0x40e465866481e7 0x1b7a083c02111c9 0x1b8a08cc64900de 0x19ca098c6eb0a8a)) (q (w 0x17f432840f381e6 0x13343cb41558e56 0x21b4127416b89f2 0x15143914175846a) (w 0x8d403541978e56 0xc7c402836e833b 0x6a61d588e28343 0x1ba436d81710fc1)))))) (q (q (q (q (q (w 0x6d600286850c92 0x148457e85451295 0x148432d41b7800a 0x6dc19786530a8a) (w 0x3c439441c3800a 0xc4457d41c78246 0x1ec036871b0cb2 0x151426841cd8756)) (q (w 0xef4251888483b7 0x1cd4112c1a7043b 0x1ee211dc74d03b6 0xf1c4a9844901be) (w 0x37e1d584f9046a 0x2bc40e6801f0d89 0x4ec33c86930cb2 0x14b429581250272))) (q (q (w 0x1bf4385873d0dd2 0x11f42a0875101be 0x1cfc0ed87350476 0x1de44e1401f82ce) (w 0x7b453b80171586 0x1c2c39e86e90a5a 0xf240b380df0dfa 0xeac23e873f003e)) (q (w 0x1cd411d85410ea2 0x15542c5820b03b6 0x3540e3856f0ae2 0x1bf4374852b039a) (w 0x8ec2a0875101be 0x59c39f81db0e6a 0x150c590401f8cf2 0x5c40d381b70dee)))) (q (q (q (w 0x1f8c48741b7803e 0xe143dc828b050e 0xf241e286fb0756 0x71e1d5801f02e2) (w 0x5d60e38175039d 0xf1452c800b128d 0x71e0ba879d0756 0x2c5308b0311d1)) (q (w 0x21041e28a59073a 0x23a20e6c3ab0792 0x150432d423b8462 0x7a40b942478cbe) (w 0x82c0ac815b03de 0x16a20b9c52b041a 0x254142802f00b2 0x1baa017c133012e))) (q (q (w 0x73202cc6ef0a82 0x1bfa04ac175038e 0x2545908541043a 0x7c0b881a702ea) (w 0x1ac42a186c0812b 0x4ce47c8521012f 0x8d412782eb12a5 0x6dc09980b509f2)) (q (w 0x1f8a04ac167012a 0xb24084839507c6 0x41c26689bb1236 0x13e411a886b12a6) (w 0xf8406f4109816a 0x1b5439540df846a 0x19ec11082b70652 0xca45a289bc8267))))) (q (q (q (q (w 0x2aec1be86d50136 0xeac33d81330e56 0x79450680168137 0x1f7c04d413382e6) (w 0x126406a81210ada 0x26e0b385410cf6 0x6840bac4fd002d 0x4842b7855502e6)) (q (w 0x19fc0e580d500da 0x26c3a487110eaa 0x91c02c852d0a56 0x1d042a087488137) (w 0x71e06a80008343 0x37c1fc823b0135 0x4ec09c8125003e 0x26e04a81670212))) (q (q (w 0x5cc06fc049002d 0x1b4090856f0aaa 0x19ac3258b2101aa 0x6dc57e813b0a82) (w 0x272c37c86fb0de2 0x49400f81710136 0xefc0db409b812a 0x1c220b9c09b012a)) (q (w 0x14841df87110a86 0x1d242a18730836f 0x9762a18652843b 0x155412481330415) (w 0x6dc10e801f0a56 0x26c0b381730a42 0x23844424133812a 0x59c0d382491326)))) (q (q (q (w 0x197a0dbc0950136 0x3840db421d84ba 0x494099856f023a 0x2541df809502e6) (w 0x150c56341338136 0x19ca0b9c3bf0dc6 0x4290867f0a86 0x26c0b9813301aa)) (q (w 0x4cc06a866b012a 0x5c404a809b02e6 0x8c404b4001803e 0x2560ed8734803f) (w 0x26e37185430ddd 0x19fa099c1df1491 0x1a640938b2f0a82 0x6de06a803a82e7))) (q (q (w 0x6b42c485550416 0x76e296852b00da 0x79447481dd048e 0x2d400080590382) (w 0x4a43f042498266 0x7e4006818684bb 0x7dc17584f912a6 0x92409981a705d6)) (q (w 0xccc4fb80b68267 0x841ac41878a52 0x42441581f50186 0x24fa124c9bb074a) (w 0x1e5c26d83590a7a 0x13e447981cf10ee 0xf340fb81f91532 0x93c0d385210492)))))))) (q (q (q (q (q (q (w 0x21dc1ac42498266 0x7dc0fc8a9909f2 0x1b1433d41f98756 0x76e0ed806d0396) (w 0x9ce27a87d10091 0x91a0fcc24903f2 0x4ec1df805903b6 0x8720edc1250a56)) (q (w 0x1ec03684030126 0x26c05a852b0d8a 0x93c09281db01e6 0x7e409981e50002) (w 0x257448687548127 0x91c0db831f0396 0x49409c813b07f2 0x25b2099c0590a5a))) (q (q (w 0x235c10d81f50176 0xfa426e41f98126 0x86e1ac835d0972 0x23a410d82311055) (w 0x86c11d81f68437 0x18a210dc1f90126 0x7d40fb80c30fea 0x14e410d8235047e)) (q (w 0x8941d5809303f2 0x86e1088b3a83f3 0x87637b85430e05 0x7e0fc801f0125) (w 0x87410d823d012d 0x7e40498521003e 0x30c5098912803f 0x8d411f81f503ee)))) (q (q (q (w 0x24c0fc801f016a 0x2bcc22083cc803f 0x26cc31e4093948a 0x69c04940c381ce) (w 0x4a44d982b08127 0x19aa0fbc06d01ce 0x131c00b41f981aa 0x8761ed811c8437)) (q (w 0x14b429480a3082d 0x8961f086fa8147 0x39c35a80d50cc9 0x7b40c3424980f6) (w 0x14b4199876b12ba 0x20d2140c0930002 0x14f4262810d08b2 0x1dac24286ea821b))) (q (q (w 0x5c08683330502 0x7c000852d0092 0xf1c09287d10126 0x93c09d853d0a72) (w 0x6d407084c48093 0x1bac32481cb0ed6 0x7c00081a70a5a 0xf1c08641b58126)) (q (w 0x552086c53d0a72 0x6c4580829903fe 0x162c4818187082e 0x15b42b8895d0bf2) (w 0x14a419980b70ed6 0x14e404980010a5a 0x1d3442c865882ab 0x2dc2b8858b02aa))))) (q (q (q (q (w 0x4940008049036a 0x4ec29e8539078e 0x24c00f824f021a 0x62c0f3814e8093) (w 0x50c3a08ad90dfe 0x11dc14e8714816f 0x1c2437b84170196 0x151424281c50e62)) (q (w 0x4842b685f9016e 0x1dc418f815902b6 0x4f404780d50d8a 0x4296852b0a52) (w 0x24c0988095024a 0x2de024824f01e6 0x5c3eb80671375 0x1adc4ae85ff03da))) (q (q (w 0x4d406a86c50386 0x69c296852b016e 0x2541278125003e 0x12404980f30262) (w 0x222c43b80da8093 0x5ac292899906b2 0x28d426286390332 0x14f400f81a70092)) (q (w 0x24d451a40498a72 0x1bda05bc53900cf 0x65a086c6ff0a8a 0x5c08681ed1142) (w 0x24c04a813105d6 0x7040d685870f52 0x12405b852d0002 0x28a204ac1a7003e)))) (q (q (q (w 0xbac330801701aa 0x4f629586870d0a 0x19aa091c0e70245 0x48e0918121024e) (w 0xac20a7c1f90db5 0x6b42c685730322 0x53c29680010382 0x1554049813d0246)) (q (w 0x6b42c685730b12 0x2dc29680010382 0xf1c0d3801f0092 0x12629e8539012a) (w 0x1bfa04ac09311d1 0x1a6458282b10a82 0x2de05a81250272 0x48e3a885410e99))) (q (q (w 0xa64395854102c1 0x53e049813d8246 0xb6420b84831595 0x40a7852d0a52) (w 0x556049812315f2 0x2dc0aa84770319 0x171404a81930442 0x161c2c685f90ae6)) (q (w 0x429681c1035a 0x24c0248539003e 0x71c2b980b6812b 0x14b40d887710b1a) (w 0x49405a80590002 0x142402a41558126 0x7a44b340558a0e 0xfdc26d84c1002e)))))) (q (q (q (w 0x38402a84150796 0xa7406586ff0446 0xcc04182d904d2 0x159c386867b0eaa) (w 0x17fc2b681cb031a 0x48418f89030b8e 0x5640ad81ff0d6e 0x1a640a1815502ae)) (q (w 0x4e40ed818b048e 0x93c47481250276 0x2d457c8123012a 0x14a402480590342) (w 0x24c00f80010a5a 0xa6439540498a72 0x42968529082e 0x24c2fc818d0246))) (q (q (w 0x24c1188ad880ab 0x169c02088ce812b 0x84c2a680cb03da 0x25437f822b042e) (w 0x1c343aa80550872 0x8a4000852d0a52 0x4fc09181a10092 0x164481815b02b2)) (w 0x1ea429c8093016a 0x418bf2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128651517878315),(1,282282671080404632232341659680),(2,1425454),(5,16309264590),(7,15302230155),(8,15302230163),(9,11543904272),(11,1982578),(12,71939794188743398076530831),(14,827030392629586278290425118734),(15,128654873993263),(16,1990879),(18,130857051480199),(19,14899339399),(22,16845693063),(23,203543699398981691647473618431188522392223822651703306),(24,1288072925815160849),(25,1080934836585889873),(26,104580274426641171142631450),(27,6493974569610265067654),(28,6774879467022250653375403920015374),(29,1843224),(31,14899871951),(32,8458388798744497777671069940113422),(33,549682254034156665727498018840),(34,66497856892333821558685842),(35,842269349062525062),(36,8818597612908720807950),(37,1135035762783256687),(38,75566756128543769179316397),(39,9335183036760536654001),(43,16980533483),(44,138554572283958),(45,132502963724459),(46,139104530170029),(47,8781492447333552603182),(51,626473226376051339464675827886),(52,1058448728514551943),(53,1090000315057922218),(56,316949526648469133152735584326),(62,16779034670),(64,129205905178738),(65,1504246261309030447),(66,73148867537271871875170448),(68,113811198918791),(69,15772401851),(72,1288059731944095769),(73,16175153199),(75,138553498894465),(77,138553498542134),(79,66498631664601462463430801),(80,1504245711217672239),(81,319421175080721269091400499214),(82,2474733775414228024100663272407066),(83,37782879876059936313393181),(84,106390194929469433955590176),(86,37782510941179011878092822),(87,117269494288334069109948482),(88,316949526648482643951214657555),(89,6369444175247461968521434312876079),(90,138554573062273),(91,86447494342425311561392142),(95,1126033512673534099),(97,36874451373277652378165273),(99,15089733908563463725062),(100,123615100178949695544115210),(102,1135020362305347662),(107,14351864157160289263626),(111,139103523577970),(113,10551893424772149936153),(114,8929251076100421558429),(121,15033442328),(124,1080977167783157775),(125,86446460892362136071905302),(126,1026944424327389391),(127,623992509561175410430129209358),(129,10537279512),(130,76473782548160513968545949),(131,16980533486),(132,8855446064512862789761),(134,1080987068354535482),(136,12684861530),(137,1917051),(138,4746638506658633277094459983134752),(139,123709958095005),(140,113259361779727),(141,4549526265345231173796813101664601765528731673),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,1135039063197229162),(152,131956428775478),(153,41875550202658965066837457277720805390),(155,1026944424998051985),(158,9298240005711701073995),(160,1630431714076123171),(162,8892384608998661677181),(163,91819019944070),(164,316949526648482644502111731738),(165,98416089710726),(166,1126030764498763978),(167,9298212926386220916783),(168,95117554827398),(170,76170960437098595737714702),(174,302090920856209824533436432410),(176,1135035757279961163),(177,94568469241881),(178,7708172398800220013494626989596701),(180,12987084341976316444704),(183,34231393776213284379926112513755971606),(185,1135039057962737697),(186,16845856882),(191,16617317561419301641822431885672923142),(193,737303),(196,71939831077705953421156518),(198,1135039061318180942),(199,9298244511517398925483),(203,131956428775514),(206,1139543762403811498),(208,138554572284005),(209,1523835),(212,5132038959913145634454350987911372),(215,113262180548635),(218,5132029032815678383485115429027854),(219,15099944983),(227,123707607932951),(230,9298240000767791726721),(231,16980074668),(240,57491443542417847953778846112267059206),(241,8855274878243026100282),(248,279806791223248854758038175773),(250,12483715218),(251,36874451373273254331654161),(252,102258474147863),(253,139099832058001),(254,623994323983012590088373002272),(257,12765696388745191309338),(259,594281948618137126052137533466),(266,8781708621217057087630),(269,1126024165750882418),(270,4243016879569929191446),(274,139103590383674),(277,11585118260682304167978),(278,940873120095352198417707655213),(284,1826939),(285,1135039060177805441),(289,15033663521),(291,1135039057157431312),(292,3488876533076171758126391693230109),(300,104576584884154602153959483),(301,827020117424760866123138695182),(302,33247636971401623487356945),(303,1008923428546789520),(304,138554707157193),(306,1026944420837302417),(309,179225227747334),(310,16779141327),(311,8855279414832968810608),(312,133606435004554),(313,139104530211004),(314,1071971074416189575),(315,124258706907271),(320,38883691791175886839457898334691524622),(327,1139548159443607725),(330,129207515963567),(337,96768768688294),(338,9224457533572756660429),(339,1288072927291637782),(341,14027415695),(343,72544182955744959367077942),(346,100949364703452945466384398),(349,8781650092016235233422),(352,16309379273),(357,8855491120847081283680),(358,111225787599531549674766416),(362,12765696388745191374922),(363,12322920481182758551622),(364,12322920481182758551566),(365,12322920481182758518798),(366,12322920480632667160590),(367,896306371543924372040243961903),(369,71939720343210412343918790),(370,936862535504150670),(373,9335147007963584495793),(376,1139548161054572717),(378,619041959363042353959366680655),(388,4611951758295341178902),(389,133606435258534),(390,139103322226845),(394,11621863147636018077725),(395,1085463729074946190),(396,1053955572972249116),(399,33247231138525652799635470),(402,102265051111451),(403,1080987070167130256),(405,131953878499355),(406,4605269960401514866108840365439442163344097314),(407,33247231138525652799635473),(409,12483526683),(412,134706416476306),(416,4237315833064344087779009381475393138711920706),(417,8412728729588270268623),(422,132503701790865),(424,38689980154715519794282510),(425,12987084341976316379168),(429,36875632109028400601186326),(434,316949526537802161915496316954),(436,123709890822301),(437,12765696388194831515674),(438,38690127764707350038102030),(440,316949526648482647250957959200),(447,1004399485336018959),(448,122408351372412926619615298),(453,1080977166776877137),(455,124259713802414),(456,1139533315029967005),(457,38690127764707351581835286),(459,1860057023036440686),(460,3023201),(461,33551270577037458050121757),(462,1026944424931369167),(464,34155733486838173420224534),(465,38689205310393581574504470),(466,1941675),(467,37783101309046414865981457),(468,1134986279256711183),(474,15101296797),(475,316950433269082896626931425309),(476,1945625415956480110),(477,911230258777000025374033780768),(479,132506251960449),(483,9335178529861837504669),(486,16242262243),(488,125356876357803),(489,16174940336),(493,1292596318933803030),(494,1504311682318065711),(495,827016490425324027076103684110),(499,122609372332143),(505,12482691099),(508,9298172411586928451612),(511,197919140020264),(515,1071978771065200838),(520,619042866205030569215010652365),(533,9298240006267967332527),(536,43525941674080270886871056),(544,16309428400),(548,16980533468),(550,4868357728522233065272421141184538),(551,5276300260076886949913),(555,1891582220428034158),(566,16174940333),(581,1508759205174255630),(583,12765696388194831515707),(584,116009685147786),(586,3394610777814538125334),(588,1080943082922696719),(596,16980467934),(597,71939757236698009402744971),(598,316949526648509678745534873682),(600,16174211127),(603,8781650092566124880007),(610,139100771729562),(613,9224435015573344477323),(618,138554908754131),(620,224308358955062),(628,16242262139),(629,1982587),(653,1080984870673580113),(654,4503066350898752644522364252012558),(656,2072817),(657,16175104172),(666,75566645218364407764328587),(667,1909596618937516142),(675,14351864145614343323654),(676,1085463728873414798),(677,133606502392010),(680,15089733908562725388294),(681,8781650094765148536974),(682,3449143),(683,3481969),(684,316949526648482647250957893664),(685,3547451),(686,1873567821918552174),(688,3481873),(690,3449113),(693,3383583),(697,3514655),(699,100949475383920686996774982),(700,14499591248083033849922),(701,1927611017446998126),(702,139104530219194),(703,3394610782212584636438),(706,1085490666237304928),(709,3481903),(711,15101198496),(712,10551947470167238508569),(713,122059818082454),(714,1094505566368137312),(716,3547447),(718,32340979549720044529565710),(722,80273610948675),(725,13023950805777125097546),(726,14647165200672710262850),(733,272363433143902484979454779409),(734,1288079524898250777),(735,15033565217),(737,3481935),(738,3514703),(741,34458075586179676921987090),(742,139104530219221),(743,1080944184179867760),(744,38690127764707349635448846),(746,3383643),(747,10588980587497104424986),(749,3514715),(750,38690127764707350038134806),(751,11544002588),(754,874023451168855952463902769232),(756,1053922586415644778),(758,15101214870),(764,3416427),(765,2974043),(770,33551270572532209155530769),(773,131957100232815),(774,37783285790007848596078624),(777,3449203),(780,128657693212879),(781,37783285790007848596013088),(782,1013431975909368011),(783,38690238400125353480118301),(784,2842959),(785,11585118278274758623261),(787,3416445),(788,15302287532),(789,316949526648482647250689458208),(790,86446460676180006767288352),(792,626473226597619456474856653000),(793,1396179110363324438),(794,827014676003635483799829528590),(795,24181431311148993462222862),(798,1288061932712206361),(802,75566497644411818020651146),(803,63145347830456800377835441619514777626),(818,1409048),(840,114856808354456190638047292),(844,1135039057962737692),(846,1058448728716075162),(848,1409078),(850,12483657786),(851,133606435012778),(853,927821796849270862),(855,1409114),(856,15033794656),(860,123709957939345),(862,33248374958270805893660686),(869,2596450522304369846279297107755034),(870,13577366650333239574576),(874,4612095891077146583065),(876,1558296054712582203),(941,12322934001327489499206),(944,1008908577555570715),(946,12987084341976047943712),(947,38689869474234035106930714),(948,8412728729037641613469),(951,111225787599529900205940815),(953,599210131843986991691763810318),(955,1071952929722843179),(958,3547423),(959,1288131758478589974),(960,1058448728514674830),(961,1288061930967343126),(963,1288079525166710798),(964,104581381609634144050708506),(965,34155733486838173957218329),(966,1094477525801844870),(968,9224435015571264102539),(969,86445796998759650079014934),(970,1288082823433101326),(971,1139548161054187691),(972,12322906976431257542726),(973,1139548160987381938),(975,3514721),(976,10552465453942837608470),(979,2842939),(980,3416379),(981,2580767),(982,707150362641645626),(983,309519165923766794971609792538),(984,1134987379708313724),(985,27203930336646697224339496),(986,1139536065151492256),(987,13960339658),(988,1139536065151606984),(989,1135039063399211168),(991,1292597967932669974),(992,2547999),(996,96218878574749),(997,139099966382240),(998,309521886412770365601294319645),(1000,139105000005820),(1002,8781708627814328426662),(1004,133606502391978),(1005,3383631),(1006,7600900817820719300686),(1007,3416411),(1010,2744607),(1011,33248411874276951449616401),(1013,132506923548859),(1014,138554572283928),(1015,15973785774),(1016,15168299182),(1017,123155772080155),(1020,10552618535650385584160),(1021,36876591438807675395760160),(1022,138553498763357),(1023,5111761502976308495699086725669006),(1025,94905289007684416478355482),(1028,138554707345620),(1030,91277958146518317667762190),(1031,71939720181062681064751242),(1032,10551974502760118951953),(1035,916112505662629218849355423799),(1036,3481963),(1037,1071960626908471438),(1038,11585073225236054728730),(1039,1053965471932342368),(1046,14094557334),(1049,13893189774),(1051,1139539913106366621),(1052,1026942225236984008),(1055,1058449279075868826),(1056,123709957972128),(1057,95667175735311),(1058,623992510225348303166047518767),(1059,4722803382067185033238),(1061,38689980154715519794282518),(1064,130855911104678),(1065,316948317611982564876964044814),(1066,8855450587356829696157),(1067,13356005721448725102666),(1068,1360149213027319825),(1069,1288079525166710806),(1070,137455128527023),(1072,104576695632176337960714314),(1073,4353679320267828183062),(1075,133606636503227),(1076,10470162465),(1082,13577312604388730871887),(1091,1071953479747092526),(1092,132506923172013),(1095,128656685785178),(1098,133606636609758),(1099,16309379294),(1101,1999089),(1102,139104530301148),(1103,6510297121),(1104,11585037213481465954351),(1105,1126025263718957212),(1108,589330189051575192122328989834),(1109,1126002723126485146),(1111,75566645439072129009696972),(1112,15101296848),(1114,1720527),(1121,16175087823),(1122,12765709907790410670109),(1123,10552375365460568571926),(1125,11611119761),(1129,1695891),(1130,123148926459929),(1131,16779165921),(1134,139104060407995),(1135,13892804755),(1138,139104530317534),(1140,138554572636289),(1141,8781442908838840983698),(1142,1974444),(1143,12684861494),(1145,139104462790826),(1146,139104462790831),(1147,1288072926284922897),(1150,15101296800),(1151,1139536064882999453),(1152,138554707345629),(1153,16779059407),(1154,122059079606410),(1155,16779141345),(1159,133055806865606),(1162,15973761225),(1165,139104530170044),(1166,9297884160865784684559),(1167,12323321318042268942350),(1168,8781438389294415822982),(1169,16174129233),(1170,122060623429833),(1173,14899396743),(1175,38690127764690308614586390),(1176,1396214298694836246),(1180,16242163913),(1181,14898847767),(1183,130857454813358),(1186,1071980969417097350),(1187,1135040163179430109),(1190,15168299174),(1191,1044959373263683758),(1192,1044959373263708334),(1193,1126032960367583402),(1194,125358554316999),(1195,124258706899078),(1196,139104396091618),(1197,13892706442),(1198,8855274904080005603375),(1199,129207516127419),(1200,1396179110363324454),(1202,1695894),(1205,623994324130717185555184304282),(1209,16175087782),(1210,4722803382066648162318),(1211,1130528314731618442),(1213,113259361722383),(1214,13892665478),(1216,1080966175620202523),(1218,12987016787981905813536),(1221,1071982067519447182),(1222,96768768688270),(1223,131957100494959),(1224,1071982067452338348),(1225,846779545692618898),(1226,619041957665775249499335483535),(1229,1085464278964977830),(1231,12987070831177367224352),(1234,130857051668551),(1235,7707939643711617773671350822092860),(1237,75566645218362758362513550),(1242,138554707419347),(1243,129208187142310),(1246,846779545692618903),(1247,14899888274),(1251,139104194666683),(1254,16175169712),(1255,16174784685),(1258,1558296054712647739),(1262,1080981022584717456),(1264,139103993315503),(1265,15704883306),(1267,16779034799),(1268,16174686262),(1269,1080977166776803382),(1270,113253321924623),(1271,139104194642107),(1275,10588980569902770634778),(1278,132507124932784),(1279,13356496618756112220227),(1280,75566645439072129009721550),(1284,8781677103717186666671),(1289,1859756),(1290,15302230183),(1293,137454054662319),(1294,1058449279075877039),(1295,1126029664986939562),(1296,139104530235564),(1297,106390084321065885076029457),(1298,9224430507025579237546),(1301,15302230187),(1302,14966014030),(1303,13825835086),(1306,139100771729578),(1307,103365838348433),(1308,1008919573410086987),(1309,11585037196439035658266),(1310,32342160285471893740584982),(1311,132506722255022),(1315,16175087663),(1317,8412715218238558503047),(1318,1126002722589614234),(1320,139103120613551),(1321,1008919572671488015),(1324,229),(1325,128656685785135),(1326,103365838373009),(1327,123314123386405014953541657),(1330,932341891634380939),(1333,1013431975841890449),(1334,123708950970513),(1336,1126030761277120685),(1338,86445796863615929210372110),(1340,9224430507025914781835),(1341,1013431976177434769),(1342,4169446095851568209937),(1346,106390084321065885076414496),(1347,137454725873839),(1348,9224444022772263690413),(1349,10551947481162623344672),(1350,9335079445722031194257),(1352,16913350779),(1355,8781582520977380917383),(1356,16242073779),(1357,131948845293658),(1359,15637282870),(1360,1080977169931051089),(1361,1135035763991208032),(1363,12322933991431280402446),(1365,8781492448434943303822),(1366,71939498833651193173368989),(1367,125355869569179),(1368,10470252679),(1370,131955220668463),(1371,34156139369260889183739936),(1372,1134986277444886544),(1373,131951865233435),(1374,104576584884154602153959450),(1375,32342160285471891928621070),(1376,37782879876059934501347342),(1377,6125881982250684735394070776823822),(1378,125356943433888),(1380,309521886412770365600757448733),(1385,131957099815024),(1386,138554572234864),(1387,8855491110951476633678),(1388,16107536496),(1389,1135035756072149085),(1392,316948317427429538156305973273),(1395,1085498367650668704),(1397,15302271147),(1398,133056209191031),(1399,128651182866538),(1402,1080987069696835665),(1404,138554572284001),(1408,8855364976073895190575),(1409,102815948341393),(1411,12483256374),(1412,139104194519227),(1413,10469777441),(1415,122608029384762),(1417,38690238395625053528645649),(1419,9298240005716868702286),(1420,11677589519),(1425,139103456174267),(1427,1288079523153321998),(1429,8781677102616936833166),(1430,1134992876326101017),(1431,131951865233441),(1438,131953878589552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c17d81610c6d 0x63400080410a82 0x91c29c80b51206 0x53c16c40418126) (w 0x17040d681cb0066 0x14b412380410b0e 0x240c0c68af90002 0x1060498539016a)) (q (w 0x1bfa02ac5410e55 0x12142cc855b0166 0xb6431b80a30b8e 0xd142618017027a) (w 0xf2453d82ef0696 0x10409d823b078a 0x14b42948903031a 0x14e429e801f0002))) (q (q (w 0x2d402c80490452 0xf22020c0930246 0x55404980b50a7a 0x14ac10640958082) (w 0x296441c40a380b2 0xd642c983c51082 0x55404a80a3019e 0x1040d885890aaa)) (q (w 0x2d429e80010a5a 0x151435840418126 0x15cc31e409595b2 0x8fc04980948147) (w 0x32e02480410167 0x177c3508249145d 0x14a406589030d4a 0x8d411485390002)))) (q (q (q (w 0x124020823f0482 0x4ec23b897a8083 0x1b43da82468093 0x1b412340cb92f6) (w 0x1ec23b8a2e827b 0x29ac0c6413f8082 0x53e09e807b0276 0x1240a981fb0195)) (q (w 0x14f4020813f029e 0x151424c40498126 0x252065c06d0ca6 0x11dc529413f83ba) (w 0x1c72024c0490082 0x1ec024854508ee 0x19a020c0930082 0x3c40cb404989f2))) (q (q (w 0x69c00f8049021a 0x4fc06540678126 0x167c2c581ad0126 0x4340f680670432) (w 0x704000852d0a52 0x12404982eb002e 0x14fa024c1a7003e 0x1241d5893f009e)) (q (w 0x24c0d382eb079a 0x1fc44bd40498082 0x69c25183cd0502 0x1684051803a809f) (w 0x19e29480e70432 0x4e409d8125009d 0x2392027c049049e 0x13c00b40a38756))))) (q (q (q (q (w 0x1044e380410146 0xf3426d893e809f 0x13e451a81070f2e 0x3541ed85908147) (w 0x5c0a7c1970197 0x3cc0928041020e 0x254051810d0126 0x69c024824f009e)) (q (w 0x7e0208093003e 0xcba024c0e713ed 0x2a32027c1cb025a 0x1a12051c3ab0276) (w 0x56e1c686e1164e 0x192408081290369 0x1a120b5c1a71086 0x15cc0ad816b022e))) (q (q (w 0x69c42188590b1a 0x19241d586eb0002 0x1b9c04981310146 0x1fba00fc01f02b7) (w 0x2c020b5c041034e 0x170c0d683fb07ba 0x16742cf81570b16 0x5c1e681ed0426)) (q (w 0x24c000852d0a52 0x121c01941878082 0x14b44bd8187035a 0x84c2cf858b0126) (w 0x14a4000801703da 0xeac0d3838e8067 0xf340ad82290066 0x7c11f816b1442)))) (q (q (q (w 0x4a414040338762 0x8d4343864b00da 0x288400b815b0482 0x1b600f823f02d6) (w 0xcc34981f70cb1 0x8a4000852900da 0x24c04a801f0482 0x7a019c01f047e)) (q (w 0x1fbc051401f8166 0x7c0198041034e 0x2d402088d6803f 0x7da019c093003e) (w 0x21644ae8755045e 0x15c40ff858b065e 0x14b429480b70266 0x91c09280590002))) (q (q (w 0x4f40aa81390d32 0x7c04980b50276 0xf343f881fc8083 0xcc19784fd0396) (w 0x4e41238041038e 0x69c29681250276 0x7c05a80590002 0x1eac04840338126)) (q (w 0x260437f867b1006 0x30c38140418eaa 0x1a6402085410cfe 0x23a4114823d0462) (w 0x1640008529049e 0xcc049801f0246 0x1b60ee88e88083 0x4296825d048e)))))) (q (q (q (q (q (w 0x1040e08093003e 0x2cc0e687028167 0xcc049801f016a 0x2cc0e686fe816f) (w 0x7c05a80b70a82 0x16ea059c0330126 0x14b433d80b7825a 0x24c00f80590002)) (q (w 0x91a061c0410382 0x2d43a180c304ca 0x24c05986990066 0x2dc33f4033803e) (w 0xcc2a0806d048e 0x429680410382 0x6049801f00b2 0x1c0a00fc15311d1))) (q (q (w 0xf12019c6ff0a82 0x14ec0d387ef128e 0x427d84f70a72 0xf9400c80368083) (w 0x93c1ab8195033e 0x99c52581dd068a 0xe7413088e9010a 0x21041e489010f76)) (q (w 0x1cba00cc01f078a 0x10400c403780aa 0x14ec29c84f709f6 0x241c00040198002) (w 0x77c44440198032 0x15625480008083 0x22c00b86330065 0x15bc2aa80d5112e)))) (q (q (q (w 0x15409e80d50242 0xefc09d81250002 0x16202ac03b0032 0xefc00080550952) (w 0x5a00cc3ab0032 0x6404b40558f36 0x10600080410a42 0x252036c00b1139)) (q (w 0x10405a8001088e 0x12a405a40858032 0x24e02080190002 0x1f7c14986d90219) (w 0x59c2b68a1f033a 0x25ec2df831f0242 0x14b42928373027e 0x35400080b509ee))) (q (q (w 0x6407980410262 0x8fc04a40b38382 0x65c05a80850166 0xebc01080190082) (w 0xf6c08640858126 0x90411a82430f26 0x10409880d5016a 0x23ca059c01901e6)) (q (w 0x4940a7810d02fa 0x214059824f012a 0x841d780f3002e 0x2d409880010126) (w 0x1dfa000c0190082 0x844080886907b6 0x640e786a48033 0xbac00b81d703a2))))) (q (q (q (q (w 0x400281b70a42 0xeac18685de8033 0x400281d10032 0x140e886a08033) (w 0x74404a80190002 0x662908001000a 0x128c06588f50219 0x14840988001000a)) (q (w 0x1554498879a8083 0x16442bf856f0652 0x1e5c1b98109021a 0x5c27a84cd1236) (w 0x4c407980d50082 0x494290852b012a 0x12020c019049e 0xd0a042c0011436))) (q (q (w 0x24e1d5851709a6 0x149c1c483c10351 0x62404280930167 0x192c53e86f308f6) (w 0x1bf434382250dfe 0x231c43183db02ae 0x494290852b036e 0x23d419280170276)) (q (w 0x93c020813904e6 0x21600080050032 0x1423d83a50165 0x234c0a840b38002) (w 0x2cc0dc8a6502be 0x1b7c23d86a10dce 0x10409c813b055e 0x2142908019049e)))) (q (q (q (w 0x1b9c0498001000a 0x4e409d82af0dbe 0x148400c824f0082 0xabc36f8a1b010a) (w 0x10409d8139010a 0x40028019049e 0xf6c31e40198a42 0x1a340c186f50ce2)) (q (w 0x23d400b80418dc2 0x141e3801904e6 0x102042c3ab0002 0x5c35787cb0272) (w 0x1404284f509f2 0x640cb80190002 0xaac1e440198a42 0x28ac12683ab144a))) (q (q (w 0x264404a8a131316 0x400284750a42 0x10600c84f70fa2 0x182042c8d70129) (w 0x14940858099057a 0x6ec0d28791085e 0x1f2c0e8817b088e 0x6423a84f70082)) (q (w 0x5a00cc001000a 0x764042404180ae 0x6411f8001000a 0x92c28c83c480af) (w 0x140ec80950756 0x15c00c823f0002 0x15e000800508f2 0x4030c4790009))))))) (q (q (q (q (q (q (w 0x24e52c8990810b 0x8fc0008005010a 0x264200cc0570032 0x48202bc24f139e) (w 0x3cc06a80858f7e 0x266c0ab852b024a 0x76423781bb00c6 0x6404d8001000a)) (q (w 0x93c4e78096812b 0x140ec8019012a 0xefc02b40958002 0x76423789fd012a) (w 0xa8a02bc001000a 0xcc073886302ae 0x1f24118869902e6 0x14ac12788e9036e))) (q (q (w 0x16405a8001000a 0x21204ac01900ae 0x6e40dd815700c6 0x25409281b708f2) (w 0x2d400080050a56 0x21600c805700b2 0x1404281d111d1 0x15e00c80570002)) (q (w 0x6402b819511d1 0x7b40248782810b 0x12602b81670a52 0x37414f8485005d) (w 0xf2c0628419082a 0x1ec419a83fb069e 0xb8454b833b099e 0x18c53e818d01fa)))) (q (q (q (w 0x14a429c81bd006e 0x4ec12381a10a5a 0x7ac0a18179049a 0x15bc2b285f900ce) (w 0x218c0ab85710ac2 0x12400b81250a56 0x28ec11787550e22 0x1fb43c1856d0f52)) (q (w 0x48c0738059036e 0x4e41fc816702f6 0x2d400f8085158a 0x15c47481770066) (w 0xbbc00c8001000a 0x1405a83c313ce 0x2d2017c0190002 0x1e2201bc0190756))) (q (q (w 0xdc01783730fbe 0x15b43d48a3b045e 0x1640db87ed0f06 0xcc07381670246) (w 0x5ec09c83f902ee 0x15c00f8ac511d2 0x1400c80b5010a 0xbc1e086190002)) (q (w 0x2b14474817b006e 0x1405a801f010a 0x7e02b80190002 0x15c12781951321) (w 0x1423781d913fa 0x76402d402f8002 0x7c000800500ae 0xefc00c80968003))))) (q (q (q (q (w 0x6000801f005e 0x1c6a00cc46d0a45 0x40a00fc72109c6 0xec458585bf025e) (w 0xce08c8634805f 0x5a01bc7d9002d 0x13ec00b40498982 0x1661e7801680af)) (q (w 0xf3202dc78d002d 0x12f400b40678946 0x25625d8016810b 0x1d9204bc4b5002d) (w 0x40b440998002 0x2ce27a80168137 0x5a05ac331002d 0x12e400b40b7866e))) (q (q (w 0x31625980168187 0x1222065c0010919 0x428640dd8002 0x3ce000850e81cf) (w 0x140207ec00106a5 0x7cc00b41018946 0x426000836c8207 0xdc2085c4a31011)) (q (w 0x219c00b410d8002 0x4a600083928247 0x243a098c89d002d 0x173400b41338946) (w 0x4fe0008396827b 0xee20a1c001076d 0x422b414f8002 0x54e000855c82a3)))) (q (q (q (w 0x14da0aac0010af5 0x42ee415b8002 0x596000816482d3 0x5a0b5c0010c3d) (w 0x225c00b41738582 0x61e2a5801682f3 0xd020c4c4a31271 0x4315418b8002)) (q (w 0x64600084ac831b 0xe8a0c9c0010ab1 0x225400b41978002 0x67e0008646833b) (w 0x5a0d0c91b002d 0x442341a58d4e 0x6b6000892e8353 0x2bb20d8c0010d95))) (q (q (w 0x44ba41b58946 0x70e00087668383 0x71625180010ee5 0x5a0e3c0011095) (w 0x40a4400b8016 0x5be000816e8293 0x2a20e6c4a31369 0x128c4a940a98002)) (q (w 0x76e25184d4839f 0x2b820f3c00106c9 0xc2c00b41e98002 0x7ce000885283d7) (w 0x13aa0fbc0010ba1 0x128c27441fb8946 0x84e251833883ff 0x5a112c0010459)))))) (q (q (q (q (q (w 0x4589405d80ba 0x8ee0008350845b 0x5a010c021002d 0x15f400b40bf817e) (w 0x91e1388016847b 0x1aa124c595002d 0x408d406b8946 0x92e22480168237)) (q (w 0x5a126c4a31531 0x4058425d8882 0x39625180e48163 0x5a000c00100e1) (w 0x1b400b4071820e 0xcb413f8798802f 0x10d42f08ab70fb6 0x1bac37486ef01fa))) (q (q (w 0x1a7c37186df0dc2 0x7fc4c784d70dba 0x8bc0cf821680db 0x41e27380eb06fa) (w 0x63a0cfc3150c45 0x6ce29c89730366 0x32a10bca9b0e51 0x60c10542618aae)) (q (w 0x135c0a7859903da 0x1bd427b82170166 0x85e37084df09f2 0x1b7a138c1ed0251) (w 0x9ce37486eb0aee 0x9fe33481270d09 0x9fc09286e704c9 0x994096864884cb)))) (q (q (q (w 0x99633488d50cd2 0x4e413fc769022d 0xeac07281168503 0x1da400542838dce) (w 0x4e447e86e70506 0xa1e02c842a850b 0xa26282850b0325 0xa2e447837b0631)) (q (w 0xa3600389551289 0x1bfa148c55114bd 0x117c34a429b88be 0xa7e22f86ea853b) (w 0x56a0a8c61302a1 0x16ac07e42a18b86 0x216c07885d68547 0xac639186f70557))) (q (q (w 0xade3298ab901f9 0xbb417782930545 0xae011802b096e 0x202151c4e506f2) (w 0xd5405e80db0052 0xaf6109889a8573 0x4cc15e8327007d 0xd5415c80bd075e)) (q (w 0x1afc3a48290807f 0x186c1bb867f0e22 0x5a4058803d031a 0x1a400284610212) (w 0x1d54377870309ae 0x5423982a30056 0x2932015c0cf0556 0x1a3c230816901c2))))) (q (q (q (q (w 0x135c03486d5000a 0x1cdc39d82b10ce6 0x7ec067802b0dc6 0xa2406e402b85de) (w 0xf609f81910c0e 0x1184058c1bf0009 0x1c8c39784d7007a 0xff401586e10e56)) (q (w 0x26dc1e5842512ee 0x98c0fd8329129a 0xbbc24882b90266 0xa4c01f82750626) (w 0x2f406d802305da 0xae1d7847306aa 0x13dc4a6841d0a3d 0x36c01182ed0056))) (q (q (w 0xd1405e821308e6 0xebc1aa82b90266 0x4bc335402b8922 0x19ec02181c2807b) (w 0x10e26b812f01e2 0x84402182290089 0x227c585812503f6 0x8cc04f824e8087)) (q (w 0xd245858043007a 0x11cc13a8313024a 0x2f41a2803f01b6 0xd54099802b04ca) (w 0xdaa01ec2b9075e 0x118407081550bb6 0x1a41198005021e 0x20743d3836a8087)))) (q (q (q (w 0x11437b822901e2 0x1c8c39b82430086 0xc4c1768293007a 0x135c06d82750046) (w 0xca4015812504ca 0xd240fd8473017a 0xd5415c8133068a 0xfc255803f075e)) (q (w 0xae2398355075e 0x154a01ec7770831 0x101c248895b10a2 0xfe1d7847706aa) (w 0x2992021c0671185 0xbb4029895703ae 0xb8c021832700fe 0x19c482802908ee))) (q (q (w 0xd5409982630056 0xac033894d075e 0x10e00380da8057 0xac05a803f017a) (w 0xb9430e82ac8057 0xc1c1568832807f 0xd544ad83af007e 0x25dc136402b8056)) (q (w 0x256c17682bb129a 0xebc248802b08e6 0xae05e804306aa 0xfe36683991445) (w 0xfa021c5e501f9 0x2b4377403f8606 0x99437186e10db6 0xae01588b4808b)))))))) (q (q (q (q (q (q (q (w 0x9c2029ca59026d 0x2964208406983f6 0x2964133407f854a 0x2d652c87b8813f) (w 0x3a008ca590021 0x2964318400f94b2 0x37652c88fe817b 0x262a087ca590c51)) (q (w 0x2964504413794b2 0x70e52c8aae8323 0x6d2109ca591455 0x296445141b594b2) (w 0x99e52c8aac84c7 0xf42136ca5915d5 0x2964595427194b2 0xa2652c8a1484eb))) (q (q (w 0x37a148ca591589 0x296405140df94b2 0x39652c80e48147 0x9fa00cca590031) (w 0x2964140427f94b2 0xa3652c828c8503 0x1fe234805700fd 0x1c8a08ac81f0229)) (q (w 0x1ea43ef8627020e 0x8c437b863d0ada 0x7443e4824f0d1e 0x1cec37186730d62) (w 0x1f2c358424f8e6a 0x135c12e424f849e 0x4842b78555041a 0xc5c4cd806302ae)))) (q (q (q (w 0x24c33980d5031e 0x11bc12781250dc6 0x4220c7c52103b2 0x9d4339806301aa) (w 0x1cdc22e81250dc6 0x63c551824f0e6a 0x5d4010853e84eb 0x9d40e886b08547)) (q (w 0x5d401089e684eb 0xe2155c4d7054b 0xe638a865300de 0x171401c81d70125) (w 0x7fc1d781551472 0x13e40388a5114e2 0x117437182ab04ea 0x9d639a818f0e6e))) (q (q (w 0x1bdc09281c70e45 0x71e39a873708ba 0x1a3a015c02b12c9 0x3c40b5844d026a) (w 0x92416587231472 0x1cd439b845d024a 0x71c06a867282d7 0x135c0b541c78dc6)) (q (w 0x9d437b802b038e 0x11e40c7824f0dc6 0x63e277870682d7 0x48a0e3c7c90125) (w 0x248c4ff424989ae 0x54c2e285f905ae 0x1024129825102aa 0x135c010415388c6))))) (q (q (q (q (w 0x1c142588152849f 0x22220a9c02b031e 0x11ac0ec809303b2 0xaae0a9870b04eb) (w 0x19b2156c2671439 0x1b1c03d80a10916 0x1c241d787050556 0xac61d5825304a2)) (q (w 0x205a15cc02b0e09 0xaee12a825709da 0xaf623382a10141 0x94c128802b0e0a) (w 0xaae25882ab0d8e 0xaac27385210e21 0x954129848e8557 0x94c12882bc8583))) (q (q (w 0x54c3f5870a857b 0x54e15586f10562 0xaae12a825310c1 0x1c1a158c4f30581) (w 0x4c6098837305aa 0x1c44160c4e50e0d 0x94405042c38082 0x10cc00b42c584a6)) (q (w 0xb142e085f90826 0x1c14230825704a6 0x215c238870a858f 0x95c12985c10bf2) (w 0x1c12164c1530e1a 0xb161648477058a 0xb2615e84710225 0x135c23882c70e15)))) (q (q (q (w 0x1c3416782c90a5e 0x11dc38242c782a6 0xb161628711058e 0x257c38542c79612) (w 0x94c0ad881910ae 0x54c386846104ae 0x92416387110582 0x92636383af058a)) (q (w 0xaf2160c4e50579 0xb04388807103f6 0x48a15ec2c50e0e 0x1c1415e84d7049e) (w 0x92636382c50492 0x1f7c158c2b10e0d 0x94c12880a10b82 0x92636382490de2))) (q (q (w 0x54615d84ed02a1 0xa1a124c2490571 0x63c38542878082 0x20b20c7c1fb0586) (w 0x169405b821b0176 0x15c02c8a7904ee 0x1c2c30a82490576 0x55422f870508ba)) (q (w 0x86e0a9870d031e 0x1a7422f88df0e09 0x185414384af03ca 0x1174385825504ae) (w 0x54c386818f02aa 0x9de124821b0de2 0xaa43c08b230ffd 0x21c29a84cb14f2)))))) (q (q (q (q (q (w 0x79411082770b4a 0xa1c27f8089095e 0x1c1410d86f10302 0x55422e845f0e16) (w 0x1c3412a82570c2a 0x63c124847902a6 0x1c2c144803c810f 0x63c0ad881904ae)) (q (w 0xb5c17d864d1556 0x92423c81510de2 0x21c2e282dd00c6 0x1c34015870508be) (w 0xa54129825102a6 0x54438486f10756 0xac382845f0eb6 0x54c386825304a2))) (q (q (w 0xf604385c50492 0x1bc404385db0561 0x54c124803d050e 0x10cc09887108113) (w 0x56c40c89ff10ae 0xf4044870b08ba 0x94c0c780870bb6 0x54c386825504ae)) (q (w 0x11e4127853e807b 0xaaa043c249007a 0x1c4438388570bf6 0x21c02b80b30e16) (w 0x54c386825704a6 0x21e01e84d70a5e 0x21540a682bf013d 0x15c02c81731402)))) (q (q (q (w 0x215c1be870b0d12 0x17043ef85f905aa 0x2c45882ef05ae 0x95c12982510e0e) (w 0x14cc0a9870d04aa 0x92423c824f0a5e 0x37c388802b0e0a 0xf4043870909ae)) (q (w 0x840bc403d8dba 0x226010819c810f 0x1d603a80ef023d 0x32601e80d10191) (w 0x3be0ba84ff00cd 0x4c633980d502d1 0x18c35589211631 0x107c09e809e829b))) (q (q (w 0x614123409f888a 0x27c00b415183f6 0xac0a881fb15aa 0x6ec2278670802f) (w 0x874078809302f6 0x1f5204fc53303da 0x14c32f41518a7a 0x2cb4097812d0e76)) (q (w 0x5ce010892a82a7 0x5e611189ab021d 0x2b6a021c4350085 0x20c0c3730496) (w 0xf41d980af04fa 0x2b5400b8a348003 0x20613c8080831f 0x164222813d0519))))) (q (q (q (q (w 0xde2388287006e 0x40c00b8ad50296 0x5e0fd8ad3031e 0xa60b980290101) (w 0x5e56981fb002e 0x22a2040c00b0341 0x20209ec83308ee 0x9e4011813d046a)) (q (w 0x52e0148021000e 0x1439b812f0ff1 0x48c33d847900a6 0x16f432d86950042) (w 0x1c7433d86eb0062 0x267c19e82d48063 0x4bc05483790af2 0x22c413587370b6e))) (q (q (w 0x28415a82ef04f6 0x17844f3800501f2 0x15c42b587df0b86 0x52c3aa80310ada) (w 0x1c74005898f0532 0x33c011867b027a 0x8400b872b0e82 0x9e400a800702ea)) (q (w 0x24ac01e80290e9a 0x5f403540158042 0x1444b54023846e 0x61423881a500b2) (w 0x9fc00583c48053 0x23f2018c3ab0272 0x4e401883ab01ca 0x25f44f0898e8063)))) (q (q (q (w 0x5a41d5800d0012 0xc455d84d703f6 0x22c4be898e80a3 0x1bfc1d5800d0012) (w 0x1cac028875502ca 0x135c0fd81690d2a 0x15b431387df0f52 0x260188abb023a)) (q (w 0x24002802b1569 0x7ec0188abb02d2 0x6dc0188b2f09ae 0x5c59e40098dd6) (w 0x1c744628754802f 0x21c01580df0e9a 0x1bac2de856d0fbe 0x322028c67b0e56))) (q (q (w 0x1a52050c11d00ea 0x26004803100a2 0xc12018c0b300a9 0x35c2e4807500ca) (w 0xf41ba80af0b5a 0x1f7c159820280ab 0xd6c0cb856d0b96 0xd841b18379023a)) (q (w 0xc433d8755025e 0x2ac1ac80cf0176 0x2439b872b0e82 0xc600b80b70042) (w 0xdcc3aa82410341 0x1a542f0809b133e 0x35408e81a90ad6 0x1bac018867b025e))))))) (q (q (q (q (q (q (w 0x2600487370e56 0x151a018c03d0aa1 0xf40c54065807a 0x2ee01e80c68157) (w 0x35a063c03d0701 0xf452f40d7807a 0x46e01e811a8247 0x5fa057c03d015d)) (q (w 0x25c1ab403d807a 0x14fc1f683e309ba 0x147204bc02102ea 0x36c07c875506f2) (w 0x2fc3a682990342 0x54002871d0016 0x11e423b80970116 0x5c010853f08b6))) (q (q (w 0x5e56c81750462 0x841ae801501b5 0x30c4df40978206 0x14fc04b83e909ba) (w 0x25e08181750042 0xa60148185006d 0x2401bc8ab1575 0x5d42e7805b0172)) (q (w 0x2fc00680da817f 0x240708036817f 0x260ba85cf00b6 0xde0ba80971155) (w 0x144b28b2f03f9 0x25c11384c5008e 0x240068029006e 0x1cda004c0bf02ea)))) (q (q (q (w 0x1a54395801700a2 0x2600a800904de 0xb32006c4630569 0x11d410a401588ba) (w 0xa61d58052802f 0xe6a01bc3ab0501 0xeac07240478256 0x136237804c80a3)) (q (w 0xbd2029c21102dd 0xa8412d405b859e 0x117c3aa40979522 0x19c48a80bc817f) (w 0x30e14d8b0e817b 0x396389845f0e55 0x12a081c88911d9 0x39c081806712b2))) (q (q (w 0x132407e85e30c4e 0x273444d82ef0866 0xebc010823907a6 0x1a54156832a8097) (w 0x11e22f804702ba 0x30c3c387c112c1 0x18c02386df14e2 0x5ec0dc81bb02ae)) (q (w 0x3944c7853d0a76 0x140498ab5000a 0x8429e804b156a 0xf9a023c239075e) (w 0x1484066404b875e 0x332073c467156a 0x134145805b020a 0x33202dc0e7000a))))) (q (q (q (q (w 0x2fe0728379017e 0x2fc41b829d0d15 0x16c4c780e506f6 0x14ec02383730096) (w 0x11e1d583af0a7a 0xdcc05f828f07cd 0x20fa025c3af0a76 0x1b6410180c301c2)) (q (w 0xa4c07e85e10baa 0x66c0e98a891542 0x144c7853d0a76 0x39402583e7156a) (w 0x12e02383af0472 0xf9a02dc1d715e9 0x11c02583af03be 0x1402686b0808f))) (q (q (w 0x1c5422f84670e6e 0xebc29d8047103e 0x55c10440478756 0x168410c81670372) (w 0x1b7a025c1ed0b2e 0xebc010804d89ae 0x39e06a866e8187 0x16640ab86df041a)) (q (w 0x8e402380c3029e 0x9c40df4103875e 0x14f4337879500c6 0x5542b983ab0e2a) (w 0x1b7c02382390186 0x1dda082c103075e 0x6bc3c381e700c6 0x1b7c08181050de6)))) (q (q (q (w 0x14f406181550ae6 0x28b402382390042 0x7a436f40c3875e 0x11c01086f3009a) (w 0x1361d7866f145a 0x4340b481b10079 0xdec074807700e6 0x1aa438b868b14ea)) (q (w 0xa4201ec1550ae6 0x3845268233026a 0xf4084816912f6 0x13436f84d701aa) (w 0x1c5406180050cde 0xebc010853b145a 0xf602382390756 0x1b94026c0310235))) (q (q (w 0x38c06980d10d3e 0x5542b98075035a 0x1e4076803080e7 0x46c064810902d2) (w 0x15cc03a869f0dca 0x190c02640c382aa 0x7bc0de81d70caa 0x4a4031807902ae)) (q (w 0x3544088795041a 0x1d403980c3000a 0x53c2cc81550ae6 0x55c0eb81bc809b) (w 0x83400280630ca2 0x1b840d6810911ee 0x15cc29e804d0306 0x1360a7859902aa)))))) (q (q (q (q (q (w 0x5a403c80ed00c9 0x15cc03a80c90212 0x13401040c982aa 0x13601e80470472) (w 0x14ec41b83910179 0x78205ec0210a7a 0x1b6a068c11f00f2 0x7043c386850046)) (q (w 0x46400b80048047 0x1df4011806300f6 0x261403680178bd6 0x1bbc1bc847d05ee) (w 0x263451f402389ae 0x97c0cc8067013a 0x2b9c08589cd1112 0x1bac54f89e908da))) (q (q (w 0xf4350853d0046 0xebc010804d09ae 0x37434240238756 0x1ec26d81c105e2) (w 0x14f429d8005127e 0x1a1406e80bc80db 0x1b453886db03e2 0x14ec03386e9122a)) (q (w 0xbdc01086a10a7a 0x1b601e85210dd6 0x14941b980171309 0x1bac17b806d088e) (w 0x1a840118521047e 0x13426b803d0a76 0x135c37083af0042 0xb6a00bc021009a)))) (q (q (q (w 0x1982011c3df0716 0x3c4074866b069a 0x18fc17b867b0ce2 0x154068404d85f2) (w 0xbcc0268169023e 0x15cc331867505ee 0x178405481550bb6 0x19c433484d7027e)) (q (w 0x19e441b8664809b 0x19d40b480d70002 0x5542b980750cc6 0x61bd866106e6) (w 0x6c13e8065015d 0x3b41b382d705b2 0x63433f80010037 0x1d4026861b0326))) (q (q (w 0x135c0aa85730b8a 0x19a433886750cc6 0x6e03a801a8003 0x11c01e80170001) (w 0x4c2000c0210472 0x1bdc37180f109ae 0x1c8c02382390042 0x1ac200bc3ab0002)) (q (w 0x5e2026c37f02ee 0x14f429d8267132a 0xfec14c891e80ab 0x1540a880670e6a) (w 0x47c34780e10a7a 0x1714002804d03e6 0x1b8c26b81550ae6 0x38c339404d8e46))))) (q (q (q (q (w 0x135c0aa8573009a 0x8e41d580210dc6 0x5c000803d008e 0x135c06a81ac802f) (w 0x8400286730dc6 0xeac000803d0472 0x3540eb80fa809b 0x135c0aa85730ce6)) (q (w 0x400b804d0dc6 0xeac0108047007a 0x232c35840018472 0xeac12185bf002f) (w 0x6000802f0002 0x19ca010c4d700d1 0xfac0dc403b8076 0xd1423c84dd06ae))) (q (q (w 0x65453d83c50696 0x29740eb8001048a 0x2c0c0b1403d8052 0x494017803b007a) (w 0x2d41e2403d8052 0x401e858f0636 0x4b4009403d824a 0xbc01d81250f92)) (q (w 0x2872009c03d10d2 0xac38a403d8466 0x8639b802108be 0x840b584750111) (w 0x35401e86f70b0a 0x16fc121816b03ae 0xec13281250026 0xbc00b4013805e)))) (q (q (q (w 0x435c40178052 0x7dc58183328043 0x1a2c26b807b0bbe 0x118447e8a6d0016) (w 0x99406a8013000a 0x2d40a9868d09ca 0x84092812711fa 0xec00080170486)) (q (w 0xc742c74013805e 0x5c1218013165e 0x1440054013824a 0x4c2df8869006e) (w 0x400985bf078a 0x24941b44013824a 0x6fa00bc3c5006e 0x20a010c1bd04da))) (q (q (w 0x24ec0a440298fca 0x1d42017c00102d2 0x203a01bc9ef028a 0x14e4003802d004e) (w 0x4c3068aee804f 0x28dc32c83030e52 0x1d441bd86930482 0x4c306810d031a)) (q (w 0x1c6a01ec1130e52 0x12c12e40478056 0xa2c075809b0f3e 0x76439486e90d26) (w 0xb3c01e80370dfa 0x1fec3a6846f0002 0xec40898013008e 0x4d430286588097))))))))) (q (q (q (q (q (q (q (w 0xdc37e804b038e 0x1d3423781d9007a 0xec400080470ff6 0xf608987290026) (w 0x217401b810104b9 0x423781d90a42 0x64c06480ae806f 0x1c6c4c782f70236)) (q (w 0x1ca4009873d0d66 0xdc3a683630226 0xac1d8803d0cf2 0xa4c3db871a806f) (w 0x2b424a82ef05ee 0x2b6c258874d01aa 0xa8c03886fd0ea2 0x1ca401b84d708f2))) (q (q (w 0xde33c86e90026 0xdc00281810f15 0x19e4374802b0e36 0x11e25886e8807b) (w 0x135c023803d0e99 0x1ca408980730dd2 0x4c015871b14b6 0xf601b80050cf2)) (q (w 0x12023c0ed02d1 0x5dc002404b83aa 0x14601e8734809b 0x1b7a02ac7610e45) (w 0xf5c43a4065853e 0x364090406987aa 0x10541e5804880db 0x5b411284390992)))) (q (q (q (w 0x2af436f404989e2 0xba038c6e10dd2 0xf5c079402f86f2 0x1f7c01a407387b2) (w 0xd600083790ada 0x1fc45784430511 0x11ac02c805703d6 0x425440598802)) (q (w 0x226195820680ff 0x192436f83f30fcd 0x2a60f186f2813b 0x1b2057c00113cd) (w 0x1df400e406d80f2 0x42f087db0bd6 0x226c0ed8358803b 0x44a840798002))) (q (q (w 0x1dfc09c8016817b 0x15cc00bc001036e 0x68c26b80c982aa 0x59405186ee81a3) (w 0x18942ed855b0232 0x4fc0aa814f038a 0x34e14186850dc2 0x50c1be84a7033d)) (q (w 0x2d428d809c81af 0x35c37780a30a42 0xd641ae832904d2 0x34c14186850dc2) (w 0x34e00081a30db6 0x2744ee82690265 0x148405a851b1162 0x189c0b286ef0146))))) (q (q (q (q (w 0x1dfc2b687a90fbe 0x1a140c480d3019e 0x34414186e10db6 0x68c064409d8002) (w 0xd5c05b80da8147 0x247205ac00106ba 0x190432886590862 0xfea064c2db0fce)) (q (w 0xd5c29c8095005a 0x5c4349402d8002 0x3fc10083090432 0x279c002807b1586) (w 0xd5c05a8329005a 0x68c1d880c904d2 0xbbc06f81b7010e 0x4ec08b83331162))) (q (q (w 0x15b43d4800b078a 0x5c2b885c30b16 0x405184b1013a 0x1c6c083868a805b) (w 0x21c01687130e42 0x1ea4005811701be 0x5c2b686270fbe 0x1a1a016c001013a)) (q (w 0x1bcc37e8703118a 0x15b43ef802d0dea 0x2c00b80df022e 0xb6000809d010e) (w 0x18c08c85490dd5 0xdf456081670f5e 0x2cc37780a7045e 0x1a14001800513ce)))) (q (q (q (w 0xfcc36d82850dd2 0x21c01686e10dbe 0x65a016c001013a 0x2d204ac3330ffa) (w 0xadc2e18aa704d2 0x276090801d0ae2 0x1bc1d480ad0ca1 0x5ac57a8089013a)) (q (w 0x25451e838a80df 0x75c04988cb0ffa 0x9c0b5803700de 0x222013c0010a72) (w 0x45415b803d074e 0xe840fe403795ea 0x1aba01ec7fd108a 0x232c4f18ad905be))) (q (q (w 0x178412d8037007a 0x15c42b585f90b86 0x14153807b0ada 0x9f43d94027804e) (w 0x12404c80fd067e 0x7d451c800d052e 0xb641348357016e 0x152006c00105b6)) (q (w 0x3410c88a10716 0x2034115820102b2 0x178412d805102e2 0x17e4313858b0b86) (w 0x15b42b8856b0f52 0x279c00282a700f6 0x12c40d1802d004e 0x28da006c0870002)))))) (q (q (q (q (q (w 0x216c3bf86510222 0x10cc0c38ad6804f 0x189c2f0809b0156 0xbfc2b6856b0526) (w 0x2b41bc849505fa 0x1c54390871d10b6 0xb400687130e2e 0x284a006c4b10346)) (q (w 0x18b201bc23d00ba 0x16342b985c50046 0x1e1a011c07b101a 0x19fc03180f1006a) (w 0x13741f580210306 0x11e44f3816b018a 0xd741348023000a 0x402880cf06b2))) (q (q (w 0x21c06a82050cde 0x68c01684b1001a 0x1bfa006c00b006e 0x77412e80a90086) (w 0x8b432581a30d4a 0x1c0c1bc808700a2 0xb437b86f50de6 0x12010c00b006e)) (q (w 0x14c3d0808f004e 0x8e0d181550ae6 0xd6419482590305 0x33c0d181550bb6) (w 0xde44ea40278002 0xca438987150e42 0x21c0288359004e 0x5542ed8023019e)))) (q (q (q (w 0x2c01b8021001a 0x3600081a3005a 0x66177801913d5 0x12010c6e3008a) (w 0x1044f386e90006 0x1b8436f80210166 0x19a2001c0010db6 0xdc37780350142)) (q (w 0x1b84583800b09b2 0x1b8c34f83f30dbe 0xb40068003019e 0xc06186688007) (w 0x2c1c37186e10dbe 0xba001c02d001a 0x60c339867f01e2 0x4dc0dd400d83f6))) (q (q (w 0x18c002816708f2 0x3c411d8a8b03ce 0x8626b81550ae6 0x279c1ae83dd0009) (w 0x84391838b042e 0x33c0fd81550b8a 0x135c06a800d0a42 0x8c06a866f0002)) (q (w 0x3600184d7005a 0x11c018811b0cd5 0x15cc03a86a30df2 0x1bcc03681f902aa) (w 0xb400686f70dea 0x7ec26b81550ae6 0x294375400d8006 0xca437781cd06f2))))) (q (q (q (q (w 0x1c431082728043 0xa454540238dc2 0x27ac01189e1000a 0xca413480210a42) (w 0x1b840fd835906ba 0xca010c0010dbe 0x8e00089e1146e 0x1403d84a90c69)) (q (w 0xdec34288ef0046 0x170c00c8045032e 0x84067885b0ae2 0x1b8436f83f30db6) (w 0xb4001800d0dc6 0x1cda001c02b0002 0x1bca006c71508be 0x6ac10740198536))) (q (q (w 0x15bc3d485550432 0x14cc29887a10ada 0x8623381af0de6 0x39c04f805b032d) (w 0x116c00680bf02ba 0x144f080650a62 0x394078898f156a 0x6dc1ed400d8002)) (q (w 0xac032800d002e 0xc01580190006 0x7b40738020801b 0x5e23386f30dbe) (w 0x1442e82750201 0x34290802b002e 0x1f2006c0010006 0xac4c78ab500ae)))) (q (q (q (w 0x5e000800d0006 0x66002805914b5 0xac00c81d904b9 0x4c001800d002e) (w 0x3617e80aa8007 0xd7200bc1cb007d 0x41af40198002 0x8e00083568043)) (q (w 0xd62013c0010a7d 0x44f740298002 0xbe000894e805b 0x2172018c0010115) (w 0x454340338002 0xd60eb80048003 0x1201bc15f0009 0x744002403d8372))) (q (q (w 0x1060d3860a807f 0xba021c81b0009 0x2484002402f834e 0x11e4758004808b) (w 0x12024c0af0009 0xcc00240538322 0x1560d386448067 0x1202bc2a50009)) (q (w 0x6cc00240598856 0x6000800480b7 0x1620281a70179 0x1c5434587cd0e41) (w 0x196108800280bb 0xa016c02d0005 0x3dc001406d89fe 0x1c6119800280df))))))) (q (q (q (q (q (q (w 0xa03ac0f50005 0x13e4001407d8442 0x22610f8002810f 0xa045c1750005) (w 0x8d4001404d809a 0x24e1188002811f 0x1eb204ac2370005 0x2374001406580ca)) (q (w 0x26e4de80028133 0xa029c0530005 0xc4001405f80be 0x27658180028063) (w 0xa04fc7dd0005 0x98c001405580aa 0x28e0e780028143 0xa02bc0570005))) (q (q (w 0x1314001406b80d6 0x16602c8002814b 0xa053c0ef0005 0x264c00140098012) (w 0x1a603487168007 0x1fec4c281410035 0x17840a7877d05ee 0x20640aa85c5027e)) (q (w 0x181c034801b82b6 0x22c01940a9827e 0x2e406080208157 0x18404680448043) (w 0x1360268212808b 0xa024c0870091 0x934014400380e2 0x236044809b0053)))) (q (q (q (w 0x1340018011012a 0x1b603680008007 0xd4049800f0089 0x2aea007c06100a6) (w 0x1a4403987f30036 0x10c0318097023e 0x8a44d3800f0022 0x18940aa857300c2)) (q (w 0x1243fe898f027e 0x1b40268003011a 0x4200dc1fb0056 0x17b2007c00f0126) (w 0x3c044809b049a 0x3e015804d0036 0xabc560806300bd 0x1bbc37086850dbe))) (q (q (w 0x4626b81b50dd2 0x184001806d001e 0x82001c02b0092 0x66c01e804707de) (w 0x18402c806b1426 0x3e02680030092 0x53414c89a50d79 0x19404f81470bd2)) (q (w 0x384030807500de 0x18c01f88868037 0x263c0aa8573023e 0x263c00d80110386) (w 0x124030800f00ce 0xc0fd802b01c2 0x40334003809a 0xdc0588025014e))))) (q (q (q (q (w 0x4c001400180c2 0x602b804d0002 0x1e404d80b9008d 0x18447689cf0096) (w 0x124055806700b6 0x600080310066 0x28ba001c8cb021d 0x384052400f813a)) (q (w 0x354105811d03ca 0x53c3be85990cde 0x1ec016845b08ee 0x4626b81ff0002) (w 0x47c07080290149 0x53c084877d019e 0x135c0ff80010082 0x19c0008011148e))) (q (q (w 0x1b8455f86848023 0x66404c837301ba 0x1404786a10146 0x19c04380010dbe) (w 0x16008802b0dd2 0x44002802b13d9 0x19c2002c07f0002 0x47c33d803b0152)) (q (w 0x42406a81550ae6 0x135c01881ff14b6 0x42406a866f0002 0x7fc26b800114b6) (w 0xbf409140118062 0x17404880bb1592 0x4ec337868b14a6 0x1aa4390800f026a)))) (q (q (q (w 0x1dc03d80f90e2e 0x15cc002801112f6 0x135c0008a5b02aa 0x19c523803103fe) (w 0x4601580310002 0x27ac00dc01d1509 0x2b0434282850dc6 0x119c37786eb0dc2)) (q (w 0xc437480010dbe 0x27b40188067148e 0xac00280110002 0x2b0434240058026) (w 0x202008c2850dc2 0xffa010c08f000a 0x31c06585f30392 0x1a417b876f0776))) (q (q (w 0x17842b885570f16 0x10d406a82a70ad6 0x1c4001807c804b 0x105c56081670d1e) (w 0x9451c87230072 0x44c0a7825b086a 0x11ac52d80210012 0x1ec002808b004e)) (q (w 0x170c2b685f90efa 0x35400082a70ae2 0x1962001c03100a2 0x59c1fe804f002a) (w 0x15404d8085005e 0x8c05a80071562 0x24c13481610032 0x28409d808305b2)))))) (q (q (q (w 0x22c41da88fd05de 0x11ac52d80090016 0x1ec002808b004e 0x155c2e180030002) (w 0x8400082a70ae2 0x32001c0d50062 0x15b41b181970c4e 0x1a2c2de81a901d2)) (q (w 0x5c327800f026a 0x140008713019a 0x1c54390871701aa 0xc4010801f0e36) (w 0x2c041308570800f 0xbbc345813b0b7a 0x1c4c45883b511fa 0x11ac38e80010016))) (q (q (w 0x1c002808b004e 0x840018b170e3a 0x11ac000803114b6 0xe002808b004e) (w 0x1ec00e8a850ce1 0x19ec01d82f70002 0x84001866f0cfe 0x11ac000803114b6)) (q (w 0xe002808b004e 0x1e17b801b0dc1 0x1bac00380110dc5 0x27b436f86ef0dd2) (w 0x296c010846b0006 0x22c01380010062 0x9802b000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h79 h92 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1356,(R u124 (R u115 Z2678 115) 124),Z3816⟩,⟨Z332,(R u34 Z1810 34),Z2863,Z3942⟩,⟨Z671,Z2030,(R Z3175 u109 109),Z4062⟩,⟨Z1064,Z2343,Z3521,Z1064⟩⟩,⟨⟨(R u65 Z117 65),(R Z1495 u95 95),Z2735,Z3866⟩,⟨Z399,Z1875,(R Z2911 u128 128),(R Z3984 u91 91)⟩,⟨(R (R u15 Z749 15) u31 31),Z2059,(R Z3225 u128 128),Z4113⟩,⟨(R u82 Z1120 82),(R u63 Z2390 63),Z3595,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1542 96),Z2782,Z3896⟩,⟨(R u65 Z450 65),(R u98 Z1938 98),(R Z2960 u123 123),Z4016⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2131 34),(R u63 Z3266 63),Z4145⟩,⟨Z1182,Z2476,Z3682,Z1182⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1737 98),(R u63 Z2815 63),(R Z3918 u76 76)⟩,⟨Z618,Z1991,(R u63 Z3125 63),(R (R Z4040 u91 91) u109 109)⟩,⟨(R (R Z964 u84 84) u91 91),Z2236,Z3395,(R (R Z964 u84 84) u91 91)⟩,⟨Z1224,(R u98 (R u82 Z2587 82) 98),Z3758,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u28 28) u31 31),Z2700,Z3827⟩,⟨Z345,(R u98 Z1828 98),Z2880,Z3947⟩,⟨Z701,Z2040,Z3192,Z4085⟩,⟨Z1074,Z2369,Z3539,Z1074⟩⟩,⟨⟨(R u65 Z128 65),Z1500,Z2747,Z3875⟩,⟨Z405,Z1894,Z2920,Z3993⟩,⟨(R u15 Z779 15),Z2064,(R u63 Z3232 63),(R Z4128 u109 109)⟩,⟨Z1130,(R u63 (R u15 Z2402 15) 63),Z3632,Z1130⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u92 Z1644 92) 96),Z2789,(R Z3901 u91 91)⟩,⟨Z471,(R u98 Z1948 98),Z2965,Z4022⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2152 98),Z3318,Z4151⟩,⟨Z1189,(R (R Z2486 u108 108) u128 128),Z3691,Z1189⟩⟩,⟨⟨Z306,Z1746,(R u127 Z2834 127),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u15 Z622 15),Z2008,(R u63 Z3135 63),(R Z4045 u91 91)⟩,⟨Z1025,Z2294,Z3456,Z1025⟩,⟨Z1239,(R u115 Z2626 115),Z3763,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2716,Z3832⟩,⟨Z361,(R Z1850 u108 108),Z2886,Z3954⟩,⟨Z721,Z2046,Z3200,Z4101⟩,⟨(R u18 Z1087 18),Z2375,Z3547,(R u18 Z1087 18)⟩⟩,⟨⟨Z158,(R u96 Z1528 96),Z2752,Z3880⟩,⟨(R u1 Z421 1),Z1905,Z2943,Z4000⟩,⟨(R u15 Z786 15),(R u107 Z2093 107),(R u63 Z3238 63),Z4133⟩,⟨(R Z1155 u31 31),Z2435,Z3639,(R Z1155 u31 31)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),Z2799,(R Z3908 u109 109)⟩,⟨(R u15 Z513 15),Z1961,Z2997,Z4027⟩,⟨(R u82 Z902 82),(R u107 Z2207 107),Z3327,Z4161⟩,⟨(R u96 Z1210 96),(R Z2539 u97 97),Z3706,(R u96 Z1210 96)⟩⟩,⟨⟨Z310,(R u115 (R u107 Z1780 107) 115),(R u127 (R u115 Z2843 115) 127),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u15 Z634 15),Z2013,(R u63 Z3139 63),Z4051⟩,⟨Z1038,Z2302,Z3464,Z1038⟩,⟨Z1259,(R (R u115 Z2641 115) u123 123),Z3774,Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1473 u31 31),Z2726,Z3848⟩,⟨Z381,Z1866,(R Z2906 u128 128),Z3960⟩,⟨(R u15 Z735 15),Z2054,Z3213,Z4107⟩,⟨(R u82 Z1109 82),(R Z2379 u109 109),Z3579,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1535,Z2762,Z3884⟩,⟨(R u65 Z443 65),(R u34 Z1924 34),Z2948,Z4010⟩,⟨(R u96 Z819 96),(R (R Z2115 u97 97) u109 109),(R u127 Z3254 127),Z4138⟩,⟨(R Z1177 u95 95),Z2459,Z3651,(R Z1177 u95 95)⟩⟩,⟨⟨Z262,(R u34 Z1720 34),Z2805,Z3913⟩,⟨(R u15 Z529 15),Z1982,(R (R (R Z3042 u43 43) u51 51) u60 60),Z4033⟩,⟨Z922,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3337,Z922⟩,⟨(R u96 Z1217 96),(R u34 (R u18 Z2561 18) 34),Z3738,(R u96 Z1217 96)⟩⟩,⟨⟨(R u15 Z318 15),(R u115 (R u107 Z1792 107) 115),(R u127 (R u115 Z2850 115) 127),(R Z3935 u76 76)⟩,⟨(R (R Z666 u79 79) u109 109),Z2020,(R u127 Z3154 127),Z4057⟩,⟨Z1052,Z2332,Z3489,Z1052⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R u115 Z2645 115) u123 123),Z3803,(R (R Z1285 u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1357,(R u115 Z2679 115),Z3817⟩,⟨Z333,(R u34 Z1813 34),Z2873,Z3943⟩,⟨Z679,Z2031,Z3177,Z4064⟩,⟨Z1065,Z2345,Z3525,Z1065⟩⟩,⟨⟨(R u65 Z125 65),(R Z1496 u95 95),Z2743,Z3868⟩,⟨Z400,Z1877,Z2912,Z3985⟩,⟨(R (R u15 Z750 15) u31 31),Z2060,(R Z3226 u128 128),(R Z4124 u109 109)⟩,⟨(R u82 Z1121 82),(R u63 (R u15 Z2392 15) 63),Z3596,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1546,Z2783,Z3898⟩,⟨(R u65 Z452 65),(R u98 Z1942 98),(R Z2961 u123 123),(R Z4017 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),(R u63 Z3267 63),Z4146⟩,⟨Z1185,(R (R Z2482 u108 108) u128 128),Z3684,Z1185⟩⟩,⟨⟨Z300,(R u98 Z1739 98),(R u63 Z2820 63),(R Z3920 u76 76)⟩,⟨(R u15 Z619 15),Z2005,(R u63 Z3126 63),(R Z4041 u91 91)⟩,⟨(R u18 Z971 18),Z2241,Z3399,(R u18 Z971 18)⟩,⟨(R u96 Z1228 96),(R u115 Z2621 115),Z3759,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1364 u28 28) u31 31),Z2703,Z3829⟩,⟨(R Z347 u79 79),(R u98 Z1837 98),Z2881,Z3949⟩,⟨Z712,Z2042,Z3194,Z4093⟩,⟨Z1076,Z2370,Z3540,Z1076⟩⟩,⟨⟨(R u65 Z129 65),Z1507,Z2748,Z3877⟩,⟨Z406,(R (R Z1900 u97 97) u109 109),Z2922,Z3994⟩,⟨(R u15 Z781 15),Z2070,(R u63 Z3233 63),(R Z4129 u109 109)⟩,⟨Z1142,(R u127 (R u107 Z2414 107) 127),Z3633,Z1142⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1646 96),Z2793,Z3902⟩,⟨Z472,(R u98 Z1949 98),(R Z2989 u60 60),(R Z4024 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2160 98),Z3319,Z4152⟩,⟨Z1192,Z2488,Z3697,Z1192⟩⟩,⟨⟨Z307,(R (R Z1770 u43 43) u51 51),(R u127 (R u115 Z2837 115) 127),(R Z3924 u76 76)⟩,⟨Z628,Z2009,(R u63 Z3136 63),(R Z4046 u91 91)⟩,⟨Z1027,Z2297,Z3460,Z1027⟩,⟨Z1247,(R u115 Z2630 115),Z3764,Z1247⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1469 u31 31),Z2721,Z3837⟩,⟨Z375,Z1852,Z2897,Z3956⟩,⟨Z722,Z2047,Z3201,(R Z4104 u109 109)⟩,⟨(R u82 Z1103 82),(R Z2376 u109 109),Z3553,(R u82 Z1103 82)⟩⟩,⟨⟨Z159,(R u96 Z1529 96),Z2753,Z3881⟩,⟨(R u1 Z424 1),(R u34 Z1906 34),Z2944,Z4007⟩,⟨Z788,(R u107 Z2094 107),(R u63 Z3241 63),Z4134⟩,⟨Z1156,Z2446,Z3641,Z1156⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z2800,Z3909⟩,⟨(R u15 Z517 15),Z1968,(R u124 Z3003 124),Z4029⟩,⟨(R u82 Z912 82),(R u107 Z2209 107),Z3328,Z4162⟩,⟨Z1211,(R u34 (R u18 Z2551 18) 34),Z3729,Z1211⟩⟩,⟨⟨(R u15 Z314 15),(R u115 (R u107 Z1789 107) 115),(R u127 Z2846 127),(R Z3931 u76 76)⟩,⟨Z638,Z2016,(R u63 Z3140 63),Z4053⟩,⟨Z1039,Z2329,Z3465,Z1039⟩,⟨Z1280,(R (R u115 Z2642 115) u123 123),Z3799,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1480,Z2730,Z3854⟩,⟨Z384,Z1867,(R Z2907 u128 128),Z3981⟩,⟨(R u15 Z746 15),Z2055,Z3220,Z4109⟩,⟨(R u82 Z1113 82),(R Z2380 u109 109),Z3589,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1536,Z2776,Z3885⟩,⟨(R u65 Z446 65),(R u98 Z1932 98),Z2955,Z4011⟩,⟨(R u96 Z823 96),Z2117,(R u127 Z3255 127),Z4140⟩,⟨(R Z1179 u95 95),Z2460,Z3665,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z270 u2 2),(R u34 (R Z1729 u2 2) 34),Z2806,Z3914⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1983,(R u124 (R u92 Z3112 92) 124),(R Z4034 u91 91)⟩,⟨Z934,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3339,Z934⟩,⟨Z1218,(R u98 (R u82 Z2577 82) 98),Z3739,Z1218⟩⟩,⟨⟨(R u15 Z320 15),(R u34 Z1800 34),(R u127 Z2852 127),(R Z3936 u76 76)⟩,⟨(R (R Z667 u79 79) u109 109),Z2021,(R u127 Z3161 127),Z4058⟩,⟨Z1053,Z2333,Z3491,Z1053⟩,⟨(R u18 Z1293 18),(R (R u115 Z2646 115) u123 123),Z3806,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1361,(R u124 (R u115 Z2681 115) 124),Z3823⟩,⟨Z336,(R u34 Z1814 34),Z2874,(R Z3944 u91 91)⟩,⟨Z694,Z2034,Z3182,Z4079⟩,⟨Z1069,Z2367,Z3536,Z1069⟩⟩,⟨⟨(R u65 Z126 65),(R Z1497 u95 95),Z2745,Z3873⟩,⟨Z402,Z1881,Z2914,Z3986⟩,⟨Z777,Z2062,(R Z3227 u128 128),(R Z4125 u109 109)⟩,⟨Z1126,(R u63 Z2396 63),Z3613,Z1126⟩⟩,⟨⟨(R u65 Z225 65),(R Z1551 u90 90),Z2787,Z3899⟩,⟨Z459,(R u98 Z1943 98),(R Z2962 u123 123),Z4018⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),(R u63 Z3272 63),Z4147⟩,⟨Z1186,(R (R Z2484 u108 108) u128 128),Z3686,Z1186⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1740 98),(R u63 Z2821 63),(R Z3921 u76 76)⟩,⟨(R u15 Z620 15),Z2006,(R u63 Z3127 63),(R Z4042 u91 91)⟩,⟨(R u18 Z983 18),(R (R Z2244 u43 43) u60 60),Z3434,(R u18 Z983 18)⟩,⟨Z1235,(R u115 Z2623 115),Z3761,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1366 u28 28) u31 31),Z2704,Z3830⟩,⟨(R Z348 u79 79),(R u98 Z1838 98),Z2883,(R Z3951 u109 109)⟩,⟨Z718,Z2043,Z3198,Z4095⟩,⟨(R u18 Z1081 18),Z2371,Z3542,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1509,Z2749,Z3878⟩,⟨(R u1 Z408 1),(R (R Z1903 u97 97) u109 109),Z2933,(R Z3997 u109 109)⟩,⟨(R u15 Z782 15),Z2083,(R u63 Z3234 63),(R Z4130 u109 109)⟩,⟨(R Z1153 u31 31),(R u127 Z2416 127),Z3635,(R Z1153 u31 31)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u92 Z1649 92) 96),Z2794,Z3904⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z1955,(R u124 Z2992 124),Z4025⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2161 98),Z3323,Z4158⟩,⟨Z1198,(R Z2512 u51 51),Z3703,Z1198⟩⟩,⟨⟨(R u15 Z308 15),(R u107 Z1777 107),(R u127 Z2840 127),(R Z3926 u76 76)⟩,⟨(R u15 Z631 15),Z2010,(R u63 Z3137 63),(R Z4047 u91 91)⟩,⟨Z1032,Z2299,Z3462,Z1032⟩,⟨Z1248,(R u115 Z2632 115),Z3765,Z1248⟩⟩⟩,⟨⟨⟨Z88,(R Z1470 u31 31),Z2722,Z3840⟩,⟨Z377,Z1854,Z2901,Z3957⟩,⟨Z723,Z2051,Z3208,Z4105⟩,⟨(R u82 Z1107 82),(R Z2377 u109 109),Z3575,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R u96 Z1530 96),Z2755,Z3882⟩,⟨(R u1 Z426 1),(R u34 Z1910 34),Z2946,Z4008⟩,⟨(R u96 Z817 96),Z2100,(R u63 Z3242 63),Z4136⟩,⟨Z1161,Z2456,Z3642,Z1161⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1668 1) 34),Z2802,Z3910⟩,⟨(R u15 Z518 15),Z1974,(R Z3016 u90 90),Z4030⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u107 Z2211 107),Z3333,Z4164⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z3733,Z1212⟩⟩,⟨⟨(R u15 Z315 15),(R u107 Z1790 107),(R u127 Z2847 127),(R Z3932 u76 76)⟩,⟨Z650,Z2018,(R u127 Z3151 127),(R Z4055 u109 109)⟩,⟨Z1046,Z2330,Z3467,Z1046⟩,⟨(R (R Z1282 u90 90) u91 91),(R u115 Z2643 115),Z3800,(R (R Z1282 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1482,Z2732,Z3857⟩,⟨Z388,Z1868,(R Z2909 u128 128),Z3982⟩,⟨(R (R u15 Z747 15) u31 31),Z2057,Z3221,Z4110⟩,⟨(R u82 Z1115 82),Z2382,Z3591,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1540 96),Z2778,Z3886⟩,⟨(R u65 Z447 65),(R u98 Z1936 98),Z2958,Z4012⟩,⟨(R (R Z825 u76 76) u79 79),(R u34 Z2119 34),(R u127 Z3260 127),Z4143⟩,⟨(R Z1180 u95 95),Z2465,Z3670,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z1735 98),(R u63 Z2808 63),Z3915⟩,⟨(R Z588 u28 28),Z1984,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R Z4036 u91 91)⟩,⟨(R Z941 u51 51),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3341,(R Z941 u51 51)⟩,⟨(R u96 Z1222 96),(R u98 (R u82 Z2583 82) 98),Z3741,(R u96 Z1222 96)⟩⟩,⟨⟨Z329,(R u34 Z1801 34),Z2859,(R Z3937 u76 76)⟩,⟨(R (R Z668 u79 79) u109 109),Z2025,(R u127 Z3163 127),Z4060⟩,⟨Z1058,Z2339,Z3496,Z1058⟩,⟨(R u18 Z1306 18),Z2647,Z3808,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1362 u28 28) u31 31),(R u124 Z2690 124),Z3826⟩,⟨Z342,(R u98 Z1826 98),Z2879,Z3945⟩,⟨Z695,Z2039,Z3191,(R Z4083 u109 109)⟩,⟨Z1072,Z2368,Z3538,Z1072⟩⟩,⟨⟨(R u65 Z127 65),(R Z1499 u95 95),Z2746,Z3874⟩,⟨Z403,Z1882,Z2916,Z3991⟩,⟨(R u15 Z778 15),Z2063,(R Z3229 u128 128),(R Z4126 u109 109)⟩,⟨Z1129,(R u63 (R u15 Z2398 15) 63),Z3620,Z1129⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u92 Z1643 92) 96),Z2788,Z3900⟩,⟨Z460,(R u98 Z1944 98),(R Z2964 u123 123),Z4020⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),Z3317,Z4148⟩,⟨Z1188,(R Z2485 u128 128),Z3688,Z1188⟩⟩,⟨⟨Z304,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2826 63),(R Z3922 u76 76)⟩,⟨(R u15 Z621 15),Z2007,(R u63 Z3128 63),(R Z4043 u91 91)⟩,⟨Z1023,Z2285,Z3452,Z1023⟩,⟨Z1236,(R u115 Z2624 115),Z3762,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1367 u31 31),Z2710,Z3831⟩,⟨Z353,(R u98 Z1841 98),Z2884,Z3952⟩,⟨Z720,Z2045,Z3199,Z4097⟩,⟨(R u18 Z1082 18),Z2374,Z3543,(R u18 Z1082 18)⟩⟩,⟨⟨Z146,Z1510,Z2750,Z3879⟩,⟨(R u1 Z420 1),(R (R Z1904 u97 97) u109 109),Z2938,(R Z3998 u109 109)⟩,⟨(R u15 Z784 15),(R Z2088 u43 43),(R u63 Z3237 63),(R Z4132 u109 109)⟩,⟨(R Z1154 u31 31),(R u127 (R u107 Z2425 107) 127),Z3637,(R Z1154 u31 31)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2795,Z3906⟩,⟨Z512,Z1958,(R u124 Z2994 124),Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2166 u108 108),Z3325,Z4159⟩,⟨(R Z1208 u32 32),(R u115 Z2525 115),Z3704,(R Z1208 u32 32)⟩⟩,⟨⟨(R u15 Z309 15),(R u115 Z1778 115),(R u127 Z2841 127),(R Z3928 u76 76)⟩,⟨(R u15 Z633 15),Z2011,(R u63 Z3138 63),(R Z4049 u91 91)⟩,⟨Z1037,Z2300,Z3463,Z1037⟩,⟨Z1251,(R u115 Z2636 115),Z3773,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1471 u31 31),Z2724,Z3841⟩,⟨Z378,Z1855,Z2904,Z3958⟩,⟨(R u15 Z726 15),Z2052,Z3209,Z4106⟩,⟨(R u82 Z1108 82),(R Z2378 u109 109),Z3578,(R u82 Z1108 82)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z1534,Z2761,Z3883⟩,⟨(R u65 Z440 65),(R u34 Z1918 34),Z2947,Z4009⟩,⟨Z818,(R u107 Z2106 107),(R u63 (R Z3247 u31 31) 63),Z4137⟩,⟨Z1167,Z2458,Z3644,Z1167⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1669 1) 34),Z2804,Z3911⟩,⟨(R u15 Z524 15),Z1979,(R u63 Z3031 63),Z4031⟩,⟨Z917,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3335,Z4166⟩,⟨(R u96 Z1216 96),(R u34 (R u18 Z2560 18) 34),Z3735,(R u96 Z1216 96)⟩⟩,⟨⟨(R u15 Z317 15),(R u115 Z1791 115),(R u127 (R u115 Z2849 115) 127),(R Z3933 u76 76)⟩,⟨Z652,Z2019,(R u127 Z3152 127),Z4056⟩,⟨Z1051,Z2331,Z3488,Z1051⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R u115 Z2644 115) u123 123),Z3801,(R (R Z1283 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1494 u95 95),Z2733,Z3861⟩,⟨Z395,Z1872,(R Z2910 u128 128),(R Z3983 u91 91)⟩,⟨(R (R u15 Z748 15) u31 31),Z2058,(R Z3224 u128 128),Z4111⟩,⟨(R u82 Z1119 82),(R u63 Z2385 63),Z3594,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1541 96),Z2781,(R Z3895 u76 76)⟩,⟨(R u65 Z449 65),(R u98 Z1937 98),(R Z2959 u123 123),Z4015⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2128 34),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4144⟩,⟨(R Z1181 u95 95),Z2470,Z3680,(R Z1181 u95 95)⟩⟩,⟨⟨Z287,(R u98 Z1736 98),(R u63 Z2814 63),Z3917⟩,⟨(R Z590 u28 28),Z1988,Z3124,(R Z4038 u91 91)⟩,⟨(R u115 Z962 115),(R (R u107 Z2222 107) u123 123),Z3380,(R u115 Z962 115)⟩,⟨(R u96 Z1223 96),(R u98 (R u82 Z2586 82) 98),Z3756,(R u96 Z1223 96)⟩⟩,⟨⟨Z330,(R u34 Z1802 34),Z2862,(R Z3939 u76 76)⟩,⟨(R (R Z670 u79 79) u109 109),Z2028,(R u127 Z3165 127),Z4061⟩,⟨Z1063,Z2341,Z3500,Z1063⟩,⟨Z1355,(R (R Z2671 u51 51) u60 60),Z3809,Z1355⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
