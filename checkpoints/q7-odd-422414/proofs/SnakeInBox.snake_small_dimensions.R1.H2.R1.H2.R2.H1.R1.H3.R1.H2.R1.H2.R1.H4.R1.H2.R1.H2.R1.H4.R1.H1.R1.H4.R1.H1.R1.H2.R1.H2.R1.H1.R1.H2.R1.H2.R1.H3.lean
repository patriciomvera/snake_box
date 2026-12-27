import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568373 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128652524994576) (lf 90119) (lf 90119)) (lf 122606218076311) (lf 12953460897) (lf 15638225063)) (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 1876149) (lf 1053962173263995018) (lf 1657386792527921200)) (node (node (lf 14161207443) (lf 786499) (lf 14161207443) (lf 14161207443)) (lf 97318524477583) (lf 120410953392339) (lf 3482023)) (node (lf 50031738724379) (lf 12685058197) (lf 1117012018962530504) (lf 3162439))) (node (node (node (lf 2617434119) (lf 128653061865496) (lf 2617434119) (lf 2617434119)) (lf 35736342749201) (lf 12027664485213765386246) (lf 16712016041)) (node (node (lf 113809185431691) (lf 11677491246) (lf 113809185431691) (lf 113809185431691)) (lf 11879653543) (lf 15906611405) (lf 134706483585203)) (node (node (lf 954862087519273109) (lf 14362124374) (lf 954862087519273109) (lf 954862087519273109)) (lf 62126769446957) (lf 14564368595) (lf 3490077)) (node (lf 102815008776339) (lf 136351522816152) (lf 121510733373595) (lf 3473755))) (node (node (node (lf 84122371432583) (lf 10469810204) (lf 84122371432583) (lf 84122371432583)) (lf 88521357598865) (lf 5436416009) (lf 130307900137643)) (node (node (lf 7600842263877932630150) (lf 786486) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129204361732267) (lf 8781650092566125297806) (lf 991287)) (node (node (lf 118208171532435) (lf 16241279072) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833297) (lf 122610110882003) (lf 3408175)) (node (lf 51131384569869) (lf 35738222026797) (lf 121510733455517) (lf 3359083))) (node (node (node (lf 13624254603) (lf 10603986974) (lf 13624254603) (lf 13624254603)) (lf 1400995) (lf 58829979639883) (lf 16175177901)) (node (node (lf 7674638256168252850312) (lf 133053390143546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992683) (lf 114912858316945) (lf 16376496348)) (node (lf 10805780629) (lf 837768498751226002) (lf 66526963769431) (lf 3277117)) (node (lf 8117414157133615939732) (lf 12953559221) (lf 1585320401323098144) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 999887088878043286) (lf 680003) (lf 15235342503)) (node (node (lf 1171471) (lf 1876131) (lf 1171471) (lf 1171471)) (lf 30239724199943) (lf 7315497035) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1071953480082866318) (lf 133605361377491) (lf 3227913)) (node (lf 50031738740763) (lf 3691307031) (lf 51133398212635) (lf 3408207))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 35736342732825) (lf 118210990497927) (lf 9150666052578913616040)) (node (node (lf 96217938927759) (lf 11677728814) (lf 96217938927759) (lf 96217938927759)) (lf 15637815465) (lf 1695823) (lf 134156727763122)) (node (node (lf 30238650343447) (lf 133055269191766) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446929) (lf 14832836821) (lf 3473695)) (node (lf 120409073901723) (lf 1414163272303001642) (lf 999920078253867162) (lf 3318163))) (node (node (node (lf 900812294652502150) (lf 133051376877596) (lf 900812294652502150) (lf 900812294652502150)) (lf 106113677893785) (lf 14564270279) (lf 1071986469458493610)) (node (node (lf 1187857) (lf 16107044918) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 53331750412365) (lf 2039929)) (node (node (lf 963853893275631750) (lf 16107044965) (lf 963853893275631750) (lf 963853893275631750)) (lf 132504104607889) (lf 119311441649815) (lf 3162419)) (node (lf 121506840682651) (lf 11658617006051033448476) (lf 14832803997) (lf 3539307))) (node (node (node (lf 11476885643) (lf 131951999451166) (lf 11476885643) (lf 11476885643)) (lf 434211) (lf 129206509478091) (lf 16175194347)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 132505178579089) (lf 134156258083004)) (node (lf 14563877013) (lf 1089973376418857106) (lf 53332287332377) (lf 3408193)) (node (lf 1302559) (lf 12685058205) (lf 13060808269526108487714) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10200989720) (lf 1335443) (lf 1335443)) (lf 1318945) (lf 1679561) (lf 130857454583974)) (node (node (lf 25840603750411) (lf 16107462768) (lf 25840603750411) (lf 25840603750411)) (lf 11342766215) (lf 6241755149) (lf 1085498367919390896)) (node (node (lf 29139004497941) (lf 13825253454) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622125) (lf 981902380739747986) (lf 3457297)) (node (lf 87421711769739) (lf 16711590041) (lf 1558296054712647706) (lf 3211601))) (node (node (node (lf 11208417415) (lf 10469425180) (lf 11208417415) (lf 11208417415)) (lf 53330676293661) (lf 14430036103) (lf 1630362445917470794)) (node (node (lf 113810124955787) (lf 133052584837166) (lf 113810124955787) (lf 113810124955787)) (lf 1400875) (lf 1504246261309030414) (lf 136905641320629)) (node (node (lf 30238650327047) (lf 15369715802) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783081) (lf 14832803989) (lf 3195173)) (node (lf 8043618172539944263826) (lf 103916399648939) (lf 1810525) (lf 3490145))) (node (node (node (lf 1812062219) (lf 95668115193886) (lf 1812062219) (lf 1812062219)) (lf 864779649745649816) (lf 15638077641) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849072140) (lf 113262180548666) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913991695816810658) (lf 62127843434513) (lf 16712114409)) (node (node (lf 10330320810210796666888) (lf 16643981413) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 63225878454323) (lf 999917878962176198) (lf 3424567)) (node (lf 103914386186381) (lf 106115557187741) (lf 14967070927) (lf 3375473))) (node (node (node (lf 9887797121271134789642) (lf 11678277678) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1384611) (lf 129206375243915) (lf 1958123)) (node (node (lf 3422773267) (lf 15369502784) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486540) (lf 1080978823360118928) (lf 3162371)) (node (lf 1269787) (lf 11363716799950764785684) (lf 103972048106303450790821912) (lf 3522881)) (node (lf 1288047087694594062) (lf 1441187618913386528) (lf 860261) (lf 9664118800)))) (node (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 53328528793629) (lf 1876173) (lf 16712081641)) (node (node (lf 43433863536647) (lf 16644333688) (lf 43433863536647) (lf 43433863536647)) (lf 3288670247) (lf 13758980237) (lf 7718330419)) (node (node (lf 99516339658901) (lf 133054732320846) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 5973385299) (lf 3424537)) (node (lf 120407060603027) (lf 16711491737) (lf 122610379350219) (lf 3211609))) (node (node (node (lf 13745036271623) (lf 113260167282716) (lf 13745036271623) (lf 13745036271623)) (lf 53330676293649) (lf 5973286983) (lf 131407546245323)) (node (node (lf 113811198697607) (lf 548918) (lf 113811198697607) (lf 113811198697607)) (lf 90067113590792198824411146) (lf 131405532684431) (lf 16712114357)) (node (node (lf 118207768879251) (lf 136354072559706) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 5973401671) (lf 3211559)) (node (lf 1286173) (lf 103366643761306) (lf 53332555767837) (lf 3178857))) (node (node (node (lf 5033517067) (lf 10603749406) (lf 5033517067) (lf 5033517067)) (lf 352291) (lf 15638012041) (lf 15906726093)) (node (node (lf 6493974569610265067656) (lf 12483076154) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009387) (lf 53331750363153) (lf 16443613405)) (node (node (lf 10268893333) (lf 136355146301546) (lf 10268893333) (lf 10268893333)) (lf 102816485367955) (lf 999917328870719638) (lf 3391803)) (node (lf 121508719763613) (lf 103916399599773) (lf 14966972575) (lf 3539313))) (node (node (node (lf 112710479093899) (lf 12483584058) (lf 112710479093899) (lf 112710479093899)) (lf 1482921) (lf 129207314768011) (lf 1958063)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 1360113478899417126) (lf 63228026200147) (lf 3293443)) (node (lf 50029859676187) (lf 16443154611) (lf 119311441666201) (lf 3227973)) (node (lf 88521357615247) (lf 175926222913568) (lf 1941733) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 122606218076303) (lf 106115489988768) (lf 15637995687)) (node (node (lf 918828891648401546) (lf 14362632278) (lf 918828891648401546) (lf 918828891648401546)) (lf 1026919682631073954) (lf 1679437) (lf 1657386792527724592)) (node (node (lf 12013756563) (lf 15704342595) (lf 12013756563) (lf 12013756563)) (lf 131403519221903) (lf 133605092925651) (lf 3514795)) (node (lf 50029859659795) (lf 16443220149) (lf 977398781112287384) (lf 3211591))) (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 53328528793617) (lf 118211393167559) (lf 15638012073)) (node (node (lf 87420906365063) (lf 113261375242286) (lf 87420906365063) (lf 87420906365063)) (lf 1384615) (lf 14832738445) (lf 133605898215603)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 62125695672337) (lf 14832804051) (lf 3359007)) (node (lf 120407194820755) (lf 136352328122520) (lf 122610245066955) (lf 3490139))) (node (node (node (lf 110512261111943) (lf 15369207836) (lf 110512261111943) (lf 110512261111943)) (lf 106113677910169) (lf 7047159881) (lf 129207851638955)) (node (node (lf 7600842271574581174410) (lf 827446) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 102815948431499) (lf 8781650092566125265038) (lf 942167)) (node (node (lf 118208171532423) (lf 16643981408) (lf 118208171532423) (lf 118208171532423)) (lf 106114751733905) (lf 119311441748167) (lf 3457327)) (node (lf 85835946946058649289785356) (lf 35738222026781) (lf 14832853197) (lf 3391851))) (node (node (node (lf 10403045515) (lf 10604027934) (lf 10403045515) (lf 10403045515)) (lf 1466531) (lf 50033081278475) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611234445) (lf 132505178595529) (lf 16376496316)) (node (lf 119307817394325) (lf 1089973376486105250) (lf 53332287348761) (lf 3326269)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 1585320401323032608) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 999887088878043278) (lf 811075) (lf 130857454813382)) (node (node (lf 25840603766799) (lf 15704342563) (lf 25840603766799) (lf 25840603766799)) (lf 10846928731713944436742) (lf 6241787981) (lf 132506789224625)) (node (node (lf 1220629) (lf 117661569302606) (lf 1220629) (lf 1220629)) (lf 1071953480082833550) (lf 120410953375891) (lf 3326217)) (node (lf 50031738707987) (lf 1396146124410372118) (lf 50033349713947) (lf 3457359))) (node (node (node (lf 10134610055) (lf 10469269532) (lf 10134610055) (lf 10134610055)) (lf 53328528777241) (lf 14430101703) (lf 1925227)) (node (node (lf 113810124972175) (lf 15369355310) (lf 113810124972175) (lf 113810124972175)) (lf 1384585) (lf 44535523139599) (lf 133605831098546)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 16443449557) (lf 3490079)) (node (lf 120409073868947) (lf 1414163272303001626) (lf 999920078253801626) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 136349911810076) (lf 900812294652559497) (lf 900812294652559497)) (lf 106113677893777) (lf 15638012103) (lf 1062978719843958954)) (node (node (lf 44532435656719) (lf 16241279030) (lf 44532435656719) (lf 44532435656719)) (lf 129204361715851) (lf 53331750412361) (lf 8121131097)) (node (node (lf 963857191877664902) (lf 16108003440) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855301943827497320616) (lf 122609976631495) (lf 3309875)) (node (lf 86322065875085) (lf 11658630518499183001628) (lf 14832738461) (lf 3244397))) (node (node (node (lf 13624369291) (lf 133051511095326) (lf 13624369291) (lf 13624369291)) (lf 368681) (lf 113813212455051) (lf 1974511)) (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 132505178546321) (lf 134156258083004)) (node (lf 14563942553) (lf 1482805) (lf 66526963769417) (lf 3440961)) (node (lf 17044242358287) (lf 12684992669) (lf 16309379299) (lf 86871082516496)))) (node (node (node (node (lf 89070240874630) (lf 102264782405656) (lf 89070240874630) (lf 89070240874630)) (lf 18144022470681) (lf 1745097) (lf 130857051930790)) (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 11745419399) (lf 14027432139) (lf 1085498367650955440)) (node (node (lf 46731190542357) (lf 15369617486) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688749) (lf 1089988771796639890) (lf 3490065)) (node (lf 102815008792731) (lf 12953395353) (lf 1558296054712582170) (lf 3162451))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 35736342700049) (lf 963883583378350214) (lf 1630362445917470762)) (node (node (lf 113811198697611) (lf 136351119769646) (lf 113811198697611) (lf 113811198697611)) (lf 32438747504683) (lf 1504245711217672206) (lf 16443662549)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 97318524493969) (lf 9003002018649834406036) (lf 3260709)) (node (lf 8043618172539944263818) (lf 103916399648923) (lf 53332555817045) (lf 3514795))) (node (node (node (lf 2885804043) (lf 10603642910) (lf 2885804043) (lf 2885804043)) (lf 864779649745649808) (lf 14027399305) (lf 16175177963)) (node (node (lf 82209907429036952849072136) (lf 117660227125306) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 62128917192781) (lf 16712114393)) (node (node (lf 10330573015638421454868) (lf 16644874360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 63225878470707) (lf 999917878962176150) (lf 3506487)) (node (lf 121506572230797) (lf 12953559227) (lf 14967070879) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 442403) (lf 86321394720907) (lf 86321394720907)) (lf 1417379) (lf 129207314800843) (lf 16040943823)) (node (node (lf 5570256915) (lf 128655746220096) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 1080978823360086160) (lf 3187075)) (node (lf 17044376608787) (lf 1482931) (lf 136903762043093) (lf 3547567)) (node (lf 1288047087694561294) (lf 175926223011888) (lf 893029) (lf 102264245534736)))) (node (node (node (node (lf 4764803079) (lf 119856968712216) (lf 4764803079) (lf 4764803079)) (lf 18144022437905) (lf 1876181) (lf 16175145161)) (node (node (lf 43433863667727) (lf 11677384750) (lf 43433863667727) (lf 43433863667727)) (lf 2751782921) (lf 14832771277) (lf 7718199347)) (node (node (lf 117108525703317) (lf 136353267253326) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 6241853525) (lf 3490073)) (node (lf 102814874558603) (lf 105565197238424) (lf 122610379350171) (lf 3277145))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 88521357631641) (lf 7047028807) (lf 131407546245291)) (node (node (lf 113811198828687) (lf 13825065014) (lf 113811198828687) (lf 113811198828687)) (lf 90068884478223274941366282) (lf 8781650092566125297862) (lf 9150688575524852891828)) (node (node (lf 87421443301511) (lf 1876064) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849681) (lf 5973401623) (lf 3309863)) (node (lf 33537051025429) (lf 102816283967642) (lf 53332555702301) (lf 3211625))) (node (node (node (lf 9597722763) (lf 113260301500446) (lf 9597722763) (lf 9597722763)) (lf 417827) (lf 8560262142083443769480) (lf 15906726061)) (node (node (lf 7674566190327676371080) (lf 15369453626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 62128917192721) (lf 16443613373)) (node (node (lf 10805780631) (lf 133057014022256) (lf 10805780631) (lf 10805780631)) (lf 133603213615283) (lf 1777753) (lf 3473723)) (node (lf 121506572181645) (lf 12685107373) (lf 1004422578034032798) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 12886237248) (lf 95118293082253) (lf 95118293082253)) (lf 1876137) (lf 1053962173398221003) (lf 16040714415)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 1360113478899417102) (lf 63228026216531) (lf 3326211)) (node (lf 32437539397651) (lf 1548469) (lf 136903762043033) (lf 3260741)) (node (lf 122606352326811) (lf 12953559217) (lf 2007269) (lf 119856431841296))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133050571571216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 720663361889681550) (lf 581699) (lf 16040878279)) (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 1368103) (lf 5436448843) (lf 1657386792259289136)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 1071953480082866342) (lf 118211795902611) (lf 3547567)) (node (lf 32437673615371) (lf 3691405351) (lf 1117012018828214424) (lf 3342663))) (node (node (node (lf 4765048839) (lf 133051108442136) (lf 4765048839) (lf 4765048839)) (lf 53330676293663) (lf 13893181639) (lf 136905372803273)) (node (node (lf 96216999387271) (lf 117659421818926) (lf 96216999387271) (lf 96216999387271)) (lf 15637749927) (lf 15906480269) (lf 134156727894226)) (node (node (lf 17044108140563) (lf 128657222615126) (lf 17044108140563) (lf 17044108140563)) (lf 35737416572945) (lf 16443416787) (lf 3408159)) (node (lf 102815008776331) (lf 1531963) (lf 122610245066907) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 106113677910161) (lf 5973286921) (lf 1071986469458690250)) (node (node (lf 7600842271574581174406) (lf 1876022) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129205167038635) (lf 8781650092016033906830) (lf 942135)) (node (node (lf 711652314142883974) (lf 15704342629) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607913) (lf 119311441748119) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 33539064504349) (lf 121510733389981) (lf 3457387))) (node (node (node (lf 11476787339) (lf 15369224222) (lf 11476787339) (lf 11476787339)) (lf 1859747) (lf 58829979607051) (lf 15906480301)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 114912858284177) (lf 16376365244)) (node (lf 10268876937) (lf 1089970077883973778) (lf 66526426882073) (lf 3350935)) (node (lf 8117414155484147122316) (lf 12953559213) (lf 1585320401054597152) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (lf 999887088878010510) (lf 696393) (lf 130857454813350)) (node (node (lf 43432789811215) (lf 15704809578) (lf 43432789811215) (lf 43432789811215)) (lf 96218610196615) (lf 5436448781) (lf 1085498367919587536)) (node (node (lf 15944596496403) (lf 119860592590926) (lf 15944596496403) (lf 15944596496403)) (lf 1071952929991475342) (lf 133605092909203) (lf 3244301)) (node (lf 50031738707979) (lf 12953493657) (lf 1558296054712647754) (lf 3490127))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 35736342732817) (lf 118211393151111) (lf 59930565173291)) (node (node (lf 113811198713999) (lf 128654538260526) (lf 113811198713999) (lf 113811198713999)) (lf 1908905) (lf 1504246261309063238) (lf 16712114419)) (node (node (lf 47832447000599) (lf 14630518874) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526737) (lf 14564368533) (lf 3522847)) (node (lf 120409073868939) (lf 1414163272302936090) (lf 990912328639266970) (lf 3408225))) (node (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (lf 106113677861009) (lf 13490512009) (lf 1071985919098699946)) (node (node (lf 44533509398541) (lf 16643981366) (lf 44533509398541) (lf 44533509398541)) (lf 129205167022219) (lf 62128917192783) (lf 8121032793)) (node (node (lf 963857191810515078) (lf 16241279077) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855234388183685070992) (lf 122609976631447) (lf 3473717)) (node (lf 103914386186389) (lf 106115557187765) (lf 995415378645057692) (lf 3309933))) (node (node (node (lf 13624500363) (lf 136350046027806) (lf 13624500363) (lf 13624500363)) (lf 434217) (lf 129207314784459) (lf 16175194319)) (node (node (lf 3422740499) (lf 12885688384) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 1080978823360118984) (lf 1958111)) (node (lf 14563877001) (lf 4094074931) (lf 53332287234073) (lf 3473729)) (node (lf 10551681742394114621454) (lf 7084401006900703232156) (lf 1089999767986790562) (lf 10939924496)))) (node (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 18144022470673) (lf 1876169) (lf 1908841)) (node (node (lf 25840603750407) (lf 16241680498) (lf 25840603750407) (lf 25840603750407)) (lf 783718705347707014) (lf 14832738507) (lf 1990771)) (node (node (lf 86321931657363) (lf 128656685744206) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 1089990970819895442) (lf 3424531)) (node (lf 120407194837147) (lf 16711688361) (lf 1558295504352788506) (lf 3277139))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 53328528744465) (lf 1646665) (lf 1630362445917274154)) (node (node (lf 96217938911367) (lf 12482723894) (lf 96217938911367) (lf 96217938911367)) (lf 32438747488267) (lf 122609573945543) (lf 16443662517)) (node (node (lf 84023517546404981246148614) (lf 131956025983066) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030849705) (lf 1761367) (lf 3309861)) (node (lf 8043618171440365453450) (lf 103366643826858) (lf 53332555817037) (lf 3539297))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 864779649611399312) (lf 15638143177) (lf 132507057873101)) (node (node (lf 114908697059469) (lf 119859250413626) (lf 114908697059469) (lf 114908697059469)) (lf 8633913990596238000266) (lf 53331750395921) (lf 16712016089)) (node (node (lf 10330573015638421454856) (lf 131957099724906) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 63225878437907) (lf 972895731106496662) (lf 3522871)) (node (lf 121508719730843) (lf 103916399665309) (lf 14967038159) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 1335350) (lf 95117487743115) (lf 95117487743115)) (lf 1482915) (lf 120410416439435) (lf 16040943791)) (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 26941189349415) (lf 1080978823225868432) (lf 3195139)) (node (lf 17044376608779) (lf 12685058227) (lf 119311441764505) (lf 3178821)) (node (lf 1288046537603203086) (lf 175926223011872) (lf 1876195) (lf 105562780467216)))) (node (node (node (node (lf 2617368583) (lf 10201333784) (lf 2617368583) (lf 2617368583)) (lf 35736342749209) (lf 125358554317000) (lf 16175145129)) (node (node (lf 87420906365067) (lf 102266258800686) (lf 87420906365067) (lf 87420906365067)) (lf 3288670217) (lf 15906513101) (lf 134706483716307)) (node (node (lf 954862087250813074) (lf 119861129461846) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688721) (lf 5973385237) (lf 3522841)) (node (lf 120407060603019) (lf 136352328220840) (lf 121510733439179) (lf 3359067))) (node (node (node (lf 9740205152083120300038) (lf 119857237147676) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88521357631633) (lf 4899528713) (lf 130307900334283)) (node (node (lf 6420178585566483398790) (lf 14362001462) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816082665643) (lf 8191291231262545068174) (lf 991347)) (node (node (lf 118208171548823) (lf 15704342624) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 5839151127) (lf 3309867)) (node (lf 51129237069837) (lf 1548349) (lf 12839352759550854397980) (lf 3309929))) (node (node (node (lf 10403029131) (lf 117658348077086) (lf 10403029131) (lf 10403029131)) (lf 811043) (lf 1663051) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 128655343566906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234829) (lf 101553901283135817486237712) (lf 16443482301)) (node (node (lf 10268893321) (lf 136355548954736) (lf 10268893321) (lf 10268893321)) (lf 133602810945683) (lf 53332287348821) (lf 3506491)) (node (lf 6936696433977169445004) (lf 12685107357) (lf 1585320401323098192) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 13825064995) (lf 112710479126669) (lf 112710479126669)) (lf 1482925) (lf 981897982156300426) (lf 1974385)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 1360113478899384334) (lf 63228026183699) (lf 3350935)) (node (lf 50029725442067) (lf 1482901) (lf 136903762026649) (lf 3293509)) (node (lf 122606352326799) (lf 12953559201) (lf 16040927459) (lf 9664462864))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 8191075032088930599054) (lf 614467) (lf 16040878247)) (node (node (lf 918828892453732493) (lf 1335392) (lf 918828892453732493) (lf 918828892453732493)) (lf 30239724216359) (lf 6241755211) (lf 132507057856721)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 8781442908838841073806) (lf 133605361361107) (lf 3383707)) (node (lf 50029859659787) (lf 3691405335) (lf 1794139) (lf 3359055))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 18143888220177) (lf 14430052551) (lf 136905372803241)) (node (node (lf 113809185431687) (lf 119858445107246) (lf 113809185431687) (lf 113809185431687)) (lf 1450153) (lf 8707854109071898132620) (lf 134156727894194)) (node (node (lf 17044108140551) (lf 131955757547606) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446953) (lf 14295916693) (lf 3440927)) (node (lf 120407194820747) (lf 33539064422427) (lf 999920078253867210) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 88521223381137) (lf 14027399367) (lf 1071986469458690218)) (node (node (lf 7600842271574514024582) (lf 15704342582) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 102816082649227) (lf 1712209) (lf 712759)) (node (node (lf 963857191877664914) (lf 15705350250) (lf 963857191877664914) (lf 963857191877664914)) (lf 132503030800529) (lf 122610110881991) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 14832853149) (lf 3506539))) (node (node (node (lf 13624270987) (lf 128653464518686) (lf 13624270987) (lf 13624270987)) (lf 368675) (lf 120410416455883) (lf 8855504637150434525356)) (node (node (lf 1543675923) (lf 113262583201856) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 132505178595473) (lf 15839494332)) (node (lf 119307280490633) (lf 8929061900174174208146) (lf 66526963769429) (lf 3375425)) (node (lf 8117414157133615890572) (lf 12953559197) (lf 1859683) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 95667712540696) (lf 1335435) (lf 1335435)) (lf 999886538786652302) (lf 11953940565911115726914) (lf 127558517047462)) (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 11745435815) (lf 7315628109) (lf 1085498367919587504)) (node (node (lf 29138736029715) (lf 13825212494) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 133605361344659) (lf 3326221)) (node (lf 87421711769747) (lf 16711688373) (lf 12765561280206010400794) (lf 3539279))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (lf 53328528777233) (lf 13893165191) (lf 59930564976683)) (node (node (lf 96217938911371) (lf 131953073193006) (lf 96217938911371) (lf 96217938911371)) (lf 15637749897) (lf 1504246261309063182) (lf 136905641320661)) (node (node (lf 30238650327059) (lf 14630559834) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849709) (lf 16443482325) (lf 3178789)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 999919527894007962) (lf 3473761))) (node (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (lf 725166411895472272) (lf 14564335817) (lf 1941613)) (node (node (lf 82209907356971112272592904) (lf 105565599039546) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 6862972516324592599178) (lf 53331750412305) (lf 136905641238745)) (node (node (lf 1253401) (lf 16242221170) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 118211661586583) (lf 3359031)) (node (lf 121506572230805) (lf 106115557187757) (lf 14967070935) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 11677319203) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10773348927599370633250) (lf 120410282221707) (lf 16175194287)) (node (node (lf 5570224147) (lf 12885729344) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 941365585509941392) (lf 1949918)) (node (lf 7969714099905612644488) (lf 4094074901) (lf 66526963769369) (lf 3506497)) (node (lf 1288047087694594070) (lf 1581121) (lf 827491) (lf 95667175669776)))) (node (node (node (node (lf 1006706695) (lf 113259898847256) (lf 1006706695) (lf 1006706695)) (lf 35736342749213) (lf 1745101) (lf 13282196222757233557544)) (node (node (lf 43432789794823) (lf 16643981347) (lf 43432789794823) (lf 43432789794823)) (lf 1384489) (lf 15906480331) (lf 7718330451)) (node (node (lf 117108257235091) (lf 131955220676686) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 1089990970954113170) (lf 3211543)) (node (lf 102814874558611) (lf 16711688345) (lf 122610379350227) (lf 3342675))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 53330676293657) (lf 5436416071) (lf 1630361895557480490)) (node (node (lf 113810124955783) (lf 12885426230) (lf 113810124955783) (lf 113810124955783)) (lf 58827831894059) (lf 122609439662223) (lf 16712114389)) (node (node (lf 87421443301523) (lf 133055537627226) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783057) (lf 5973401683) (lf 3326245)) (node (lf 8043618172539877081226) (lf 103366643826842) (lf 53332555816989) (lf 3195235))) (node (node (node (lf 5033385995) (lf 105563719991326) (lf 5033385995) (lf 5033385995)) (lf 319523) (lf 14564270217) (lf 132507057873069)) (node (node (lf 114909770817679) (lf 12483035194) (lf 114909770817679) (lf 114909770817679)) (lf 1417261) (lf 62128917192777) (lf 136905574121688)) (node (node (lf 84122774184073) (lf 133056611369066) (lf 84122774184073) (lf 84122774184073)) (lf 92487031301390908245950482) (lf 999917878962077846) (lf 3359035)) (node (lf 103914654638229) (lf 12685107381) (lf 14967038111) (lf 3506545))) (node (node (node (lf 95118293049483) (lf 12482723875) (lf 95118293049483) (lf 95118293049483)) (lf 1417385) (lf 129206509461643) (lf 1958095)) (node (node (lf 82814444134824463330082835) (lf 133053792796736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941189349391) (lf 1728595) (lf 3260675)) (node (lf 32437673631771) (lf 12148170901) (lf 136903762043081) (lf 3195205)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 1908965) (lf 113259361976336)))) (node (node (node (node (lf 4764852231) (lf 15369175064) (lf 4764852231) (lf 4764852231)) (lf 53328528793625) (lf 1630279) (lf 16712016073)) (node (node (lf 96216999387275) (lf 105564793733166) (lf 96216999387275) (lf 96216999387275)) (lf 7046766601) (lf 14027432077) (lf 134706483716275)) (node (node (lf 954862087519248530) (lf 14362083414) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416605713) (lf 6241820693) (lf 3391773)) (node (lf 120409073885339) (lf 136352328220824) (lf 121510733439131) (lf 3391835))) (node (node (node (lf 9740205152083657170950) (lf 10469769244) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106113677910173) (lf 5973352521) (lf 130307900334251)) (node (node (lf 7600770206283894702214) (lf 14630469686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96218878664843) (lf 8781587041621250719886) (lf 991319)) (node (node (lf 118207768879239) (lf 16107044960) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607917) (lf 5839052823) (lf 3359023)) (node (lf 51131384569877) (lf 35738222026805) (lf 14832853205) (lf 3342697))) (node (node (node (lf 11476770955) (lf 119857371365406) (lf 11476770955) (lf 11476770955)) (lf 1368227) (lf 50033081294923) (lf 16175177933)) (node (node (lf 7674638256168252850316) (lf 131953878499386) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686315) (lf 132505178595533) (lf 15906611389)) (node (node (lf 14563877015) (lf 136355683172466) (lf 14563877015) (lf 14563877015)) (lf 133603213598867) (lf 53332287348809) (lf 3522875)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 12986944727638820388896) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 13825761358) (lf 112711552868493) (lf 112711552868493)) (lf 1876141) (lf 1053955576194228362) (lf 1657386792527921232)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3449251)) (node (lf 32437539397643) (lf 2007221) (lf 136903761928345) (lf 3342661)) (node (lf 87421577519247) (lf 106115557105825) (lf 15638225095) (lf 15369109520))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19424b0c5090aa1 0xca444f49638be6 0xc6c3fa4965863a 0x12b24b2c9650fde) (w 0x113c20e4967899a 0x25ae3f2872292d3 0x25be0f7896d8ece 0x208a4b8c7e50ecd)) (q (w 0x25ce4ae893f0ade 0x1dc24bac18903dd 0x25de1fc87718e0a 0x1cac1fc87030edd) (w 0x25ee0c488d692f3 0x182a4bec44f0b09 0x15e420e497f8bd6 0x260e3f2873e9303))) (q (q (w 0x1eaa4c2c2250bc9 0x26260f9898792d6 0x1cd23abc7e50ead 0x103c137877d0f52) (w 0x263611c85e49317 0x18a24b8c9710e7d 0x14242d3498f854a 0x264e01584c29323)) (q (w 0x130c4cac49312d1 0x26663f287d0932f 0x266e27084e50839 0x1cb24cec46b0839) (w 0x1f6c3e5472d8e0a 0x194620786510ef2 0xc32389c7b30e25 0xac41dc47cb8592)))) (q (q (q (w 0x7c417d8171133f 0x268638387230e7e 0x211a4d1c31b07f1 0x1ca24d2c9350b6e) (w 0x25724d3c7430faa 0x1afc4a149a98d7e 0x136c11a85e49357 0x26be09f8556935b)) (q (w 0x8944d8c18903e1 0x22cc35f88a49367 0x1afc36388cc936b 0x24ac36088bc936f) (w 0x265c26249b9936e 0x26ee15b82fa932f 0x1ff24dec85110aa 0x20ea4dfc2250442))) (q (q (w 0x247440c85b70476 0x17942f185610ade 0x1d9c1fc49c18422 0x98c1af80129387) (w 0x1cbc3ef8748938b 0x155a3a4c26f06ae 0x19224e3c447089e 0xcbc32b830900ce)) (q (w 0x4a40f949c98582 0xdcc1b049cb843e 0xb8417286e2939b 0x27463ab8766939f) (w 0x78a4e9c6530d19 0x14844ca49d587ce 0x276635686a893af 0x276e1fb896d03e5))))) (q (q (q (q (w 0x1b5a4eec38d0505 0x4f410649df8c4a 0x82409e88bc93c3 0x2796441801293c7) (w 0x1ecc3d849e7815e 0x178c4f5c76f13d3 0x1e2a4f7c3f713db 0x1ecc3c6478b8faa)) (q (w 0x1d424f8c7450f1b 0x261c2f146ff8dfe 0x1e720f6c1ed0ea3 0x27ce3d5879d8fca) (w 0x1d624fac7030eb9 0x27e639289f78fc6 0x4a4fac9f50f45 0x21ec0094885910a))) (q (q (w 0x221e443801290f7 0x64443cc8790025 0x10ac25d49fb831e 0x27fe15b886693fb) (w 0xf9437382eb0805 0x27761c989dc9403 0x280e2e184670b55 0xfda4c0c5751301)) (q (w 0x1c043a14a0593d6 0x281e3b682fd0e87 0x1c1e383873f05f9 0x6c60d9800d0361) (w 0x6ce20e88890025 0x1b8239fc7e50e9d 0x1c8a3a7c5f90bf6 0x1c143ec47239332)))) (q (q (q (w 0x1b0445d48898d0a 0x22da505c91b1413 0x2172506c8e90d8e 0x28464298a0f8d8e) (w 0x1d1a43ac8750025 0xafc1844a138e0a 0x285e1958402942b 0x170c20e4a1987ca)) (q (w 0x22f42b088cc9437 0x1c0c3954a1d9182 0x1cae4d5891e8e07 0x220e49188830505) (w 0xed24d5c775081d 0x1b8a50fc26104c6 0x2774510c5f90bf6 0x1afc43649dd943e))) (q (q (w 0x1b044364a1f90ba 0x1bf439b4a2390a6 0x2bc10546fd84de 0x289609b82088e6f) (w 0x17ec3534a278342 0xf4c1db4a298bea 0xedc03483b49457 0x28be4c187aa945b)) (q (w 0x2bc1074a3185fa 0x28d616486489467 0x28de47c86bd11ed 0x28e645b86c111f1) (w 0x230451dc6c11285 0x28fe35686a6947b 0xfda520c5eb0c8d 0x68c1044a43940e)))))) (q (q (q (q (q (w 0x291e3f28786948b 0x292e2588a498f56 0x1f8c3cf4a4d8bc6 0x294635686d6949f) (w 0x12c4529c78b0e51 0x295e30c892694ab 0x184252cc65f0d21 0x100a52dc28f0c3a)) (q (w 0x297e1f28a5d867e 0x2f2530ca5503e5 0x2f626184bb00ce 0x298e42483c311c1) (w 0x4a532c97903e5 0x73c08f4a6790e2 0x4a08fc0f90a62 0x5e4496487f90fe))) (q (q (w 0x17ec3524a69907e 0x269c0f94a6b8bea 0xfac0f24a6d85fa 0x14142a94a6f8b96) (w 0x11543494a718aea 0x124c27a4a73889e 0x29d626184c5089e 0x13d253bc7010fa5)) (q (w 0x1f0253cc413082e 0x10bc26147e58fca 0xe8c13c839e94f7 0x9dc13e83a0873f) (w 0x29f618c83f88747 0x36253fca0707f1 0x1f0202fc05f00ca 0x8ec10447c19332)))) (q (q (q (w 0x11fa541c13d1503 0x2a162d485af092a 0xab422d4a878176 0x2a2e1bd83b69513) (w 0x1d9c1fa4a8d86e6 0x2a464e883aa951f 0x1cbc549c7df0de1 0xfda54ac26f000a)) (q (w 0x1254bc2fb12e2 0x130a378c6f30de2 0x68c44346f38066 0x2a6e16f82d49533) (w 0x1d6454ec7e30e81 0x27464e883ac8eb3 0x2a7e47182b71165 0x10724cfc3bd133d))) (q (q (w 0x1c143af4aa189c6 0x1d7e05b820c8e0b 0x2a8e034806b0c99 0x1932552c4730989) (w 0x191a553c06500ce 0x26643c34aa98ca6 0x1c06380876c8f0f 0x1f4a4ccc52f0b99)) (q (w 0x194c37047018e02 0x286e2df8a1a8fa7 0x16a2555c59f0771 0x1f543e24aad8356) (w 0x1b9c1c186e0955f 0xb8417383089563 0x2ad615083089567 0x18d255bc3530755))))) (q (q (q (q (w 0x1f8c3e14ab9856e 0x2af632786e69577 0x186c3464abf877a 0x1f0e54e87c29583) (w 0x1e4a54ec52f0dcd 0x1b923c9c7750fbe 0xc644014ac387a6 0xbcc18d8ac5915e)) (q (w 0x2b164b28ac4958f 0x1312564c5090b5d 0x27f2565c6770856 0xd42ac49fd8cee) (w 0x14a420e4acd8062 0x2b4621184ba959f 0x155a569c1a3041d 0x115c20e49d793ae))) (q (q (w 0x10b42ac44578a56 0x2b5e15b88ce95ab 0xfb256cc5230839 0xdcc1cd4adb86ea) (w 0x1d1e444874695bb 0x100a406c80d0025 0x12406d488986f6 0x2b7e04e80df0686)) (q (w 0x103c0028a930ee9 0x43401d80390eeb 0x89c0a981550226 0x1dc1f181dc8073) (w 0x1de13880128077 0x9c620182a70741 0x79a549c09d0415 0xf3c1dc4ae187c6)))) (q (q (q (w 0x2b961de86e695c7 0x20ea573c52b0dc1 0x10ca574c91d0302 0x28142f04aeb8892) (w 0x2bbe26d85e495db 0x1f5a578c06b0989 0x14242a94af38f66 0x26be4c089ae95eb)) (q (w 0x12ea57bc52f0d49 0x1b5a57cc67308e6 0x11242a94afb855a 0x22c3f84afd8ab2) (w 0x128c06e4aff9136 0x19c45204b018936 0x2c0e4c385e09483 0x12542d44b0583de))) (q (q (w 0x4ac0f74b078b5e 0x2c2e3f187249613 0x118e22f84630ee9 0x2c3622884470c21) (w 0x16a42d3806b08fd 0xdec1768282961f 0x1aea588cafb0dc2 0x1a3a589c3790d42)) (q (w 0x29242ee4b15868a 0x1a4a58bc4cd095e 0x2c6e3768b198c32 0x1e7a58ec53b0bc1) (w 0x164c4ba879f9616 0x5e42c94b0b8312 0x1f543d04b1f88c2 0xafc14147c58f8a))))))) (q (q (q (q (q (q (w 0x2c86149828f0026 0x2c8e1bc83830769 0x7c4592c9870bc9 0x2ca604684cf164f) (w 0x1562595c17703dd 0xc32596c5d50856 0x18c2604ab5956a 0x27cc2f04b2f80d6)) (q (w 0x1912599c5911663 0x2bcc3d84b358cb2 0x2bce0ca820a8f63 0x2cde2f28a490959) (w 0x7ba59cc3bd0771 0x133433f4b3b964a 0x17ac35986a4967b 0x2d0626585e4967f))) (q (q (w 0x8125a1c4cd115d 0x20ba5a2c09d048a 0x1dfc2074b4787ba 0x2d2616689c48eff) (w 0x1d524c3c98703dd 0x131c33f47558ee6 0x154401985529697 0x2d3e3c3867e969b)) (q (w 0x10725a8c4cd0d05 0x22ac59f8b538cb2 0x2d5e4f985e296ab 0x18325acc13303dd) (w 0x2d763108b5b8546 0x14842918b110dc9 0x2c4632c86ad083a 0x2d525afc6c71135)))) (q (q (q (w 0x2c4643888ab1622 0x2d4a3bcc779081d 0xd42194b539156 0x2d8e3058b618c1a) (w 0x2d545a985031369 0x263c30949b59622 0x186436b498f8c16 0x2d4e35686a49623)) (q (w 0xeba5aac6ad0dc1 0x8e43f74b658312 0x2da60b8859296cf 0x103a5b5c1890b25) (w 0x13a4348477d8efa 0x2dbe33486ee96db 0x2dc62578a490bc5 0x2d1c44e4b73811a))) (q (q (w 0x103a44ec18902f2 0x292c2f247938f26 0x1e8e3d987a29497 0x14ca5a3c1ad0b5d) (w 0x16fc3704b758236 0x2de633986ee96ef 0x191c322806d08f9 0x2df62d886e096f7)) (q (w 0xeda5bfc45d0c89 0xb841674b8187a2 0x10ac2a84b838762 0x1b45c186e6970b) (w 0x12544388a410d56 0x19144558b3f083a 0x21c633889b50bd6 0x1a3259fc4950dcd))))) (q (q (q (q (w 0x18c1064b838c32 0x7c25c3c6ed0412 0x29540f84b89811a 0x98c1b34a55811a) (w 0xa5612f829486cf 0x17b235dc5fb0d75 0x98c1b245ed84ca 0xb3e13082ce86cb)) (q (w 0xb52168c26105a1 0x98416942d584c2 0xda6131836885a7 0xd821b1c26306c5) (w 0x17e4333436184c6 0x18a62fb86288ccf 0x2732501c5d11405 0x173c56449cd84c6))) (q (q (w 0x27f62ea89fc9593 0x115a562c3ef1589 0x98454d44578bf6 0x2c4e2fd8b129537) (w 0x108215dc2590575 0x17c430b4421880a 0xd5e12d83568c2f 0xae227fc40909fd)) (q (w 0x95c14542b984b2 0x97612e85e884af 0x29ba145c13914e1 0x175456a45e98102) (w 0x272633789c894df 0x1d224eec3d313b9 0x984590474984b6 0x118e203846294e3)))) (q (q (q (w 0x1237cc6f90009 0x1bd400246fb8df6 0x1637b80048deb 0x9ba07bc71501ed) (w 0x1cc413746f78e5e 0x1cbe399826e8e2b 0xdc2137c73504dd 0x1ddc20743718e9a)) (q (w 0x103e3bd840e8e63 0x1c6238fc7e30e3d 0x1f7407b47198fba 0x1c463ea871081ef) (w 0x1c8238dc7b30e35 0x1dcc38e47218f66 0x1cce3ef87808e3b 0x1bd239ac7e10f6d))) (q (q (w 0x1f8438a46f58fc2 0x1cc63f087308e2b 0x1de2384c7db0e11 0x1f3c002474d8fb6) (w 0x1cbe3e7872e800b 0x1be2207c7cf081d 0x1ea43be46f98f52 0x1c2e3b2870a8ee7)) (q (w 0x1d8a387c7650e1d 0x1d9437d47638eca 0x97e12f80128df7 0x4a13ac2750025) (w 0x984009426584ca 0x98e131801284c3 0x4a139c2730025 0x22540094765909e)))))) (q (q (q (q (q (w 0x1de644880128eef 0x4a3bdc82d0025 0x2234009477d9132 0x4e3f680128f03) (w 0xa0a005c00b0505 0x44141400f801e 0x17bc205825c8023 0xa0e2fa85ec84bb)) (q (w 0x2ca22f6c5251625 0x293c3c447a98446 0x1ede4fb83aa8f67 0x1f3e007800b04c5) (w 0x1a423eac3c307e9 0xac0a447db8942 0x1f7e03482d28fbb 0xeec1db82e105a5))) (q (q (w 0x1f8e00681050fc3 0x1c923f6c7010d05 0x5e45ac47b78f6e 0x213e2918af6905b) (w 0x223635385250d55 0x12cc448ca5303e1 0x226633586ee912b 0x12ec56ac0670901)) (q (w 0x1e7c2ca4af78986 0x1b9417686669627 0x2ca60c983b69643 0x77a5c5c6af1621) (w 0x2e360c8820b00b6 0x18c25c7c3e30805 0x2e4e3f28b918bce 0x14425cac1010a21)))) (q (q (q (w 0x179c3554b97820e 0x2e6e03282d29733 0x299a3f6c7ed07ed 0x2e7600780110016) (w 0xd3c5cfc4f70d51 0x185414286109743 0x2c8e1588b229747 0x6d2448c891095d)) (q (w 0x13444484ba58012 0x13dc5cc4ba7811a 0xf4c3734b99869e 0x2eae21885589753) (w 0xfd25d6c4fd08c5 0x1e7c2c84baf8ee2 0x25b64b683f49763 0x2ece33f87870959))) (q (q (w 0x155a5dac3dd0dc9 0x193c33f4bb78246 0x2eee016825e9773 0x8325dec65316f5) (w 0x6a42d54bbf8146 0x3f40358a669783 0x154c5a685a70b52 0x2f0e187868494cf)) (q (w 0x2f1619f83cf0805 0x1b825e3c17103dd 0x2f2635b8b219642 0x11745e5c1710b55) (w 0x2f3e35b86e0979b 0x1a125e8c6570d1d 0x1b9a5e9c3f90e02 0x3e408e4bd58706))))) (q (q (q (q (w 0x15625ebc1e703c6 0x12543224bd9805e 0x13a45b383f697b7 0x2d9e347868d061e) (w 0x26325c8c64f1721 0x13a43b787ef13d2 0x2e724c6c68d16ce 0x131c4c64b679156)) (q (w 0x227c5b3861d0d1a 0x1ad41de83e707d6 0x19ac32f8b7d0dce 0x26362db882f0b62) (w 0x2bb25cec237175d 0x1e4c27f4bdd8462 0x2f7e230858c8f27 0x1dd25f0c01f0841))) (q (q (w 0x4f42a94be3812e 0x172c20e4be58bae 0x2fa63738be78b92 0x22ac0bc889d105e) (w 0x2fae360889a913b 0x13dc322845d0b19 0x2fb643885eb0ce2 0x2dd25f7c5d71131)) (q (w 0xfd25bac6b30a06 0x2f842564bf1877a 0x118459b4be1895e 0x2b9e2948ae697e7) (w 0x15425fac23707e9 0x16345fbc41f09ee 0xf9c2014bf992ce 0x1544080851497f7)))) (q (q (q (w 0x186c3054bfd8aae 0x16425ffc4270cd6 0x109c3054c0189ee 0x2fae5f588b29807) (w 0x301634884510d1d 0x25fa603c13d0aad 0xd24349497f8ce2 0x302e32f841c9813)) (q (w 0x1e0c27f840d17c1 0x3cc00286f50f2a 0x164c2c68051003e 0x291c3ce84ad095e) (w 0x278a002c5dd0f56 0x17ac32240f38bae 0x1a923cac671081b 0x1ed24f1c6b30a06))) (q (q (w 0x125c23f4c0d975e 0x1d343d385bc981f 0x1d3633489d28b7b 0x1e9e2e7850914cd) (w 0x15424e9c6fd0f7d 0x27ac2f04a67884e 0xb841674c1187ea 0x30562138a1a9827)) (q (w 0x1bba60bc45d095d 0x112c3064c198ce2 0xf4c1dc4c1b8c26 0x307e0cf83b6983b) (w 0x2dea610c3c317b9 0x10362f5840d092a 0x155a611c69f0dc5 0xdd41b24c258862)))))))) (q (q (q (q (q (q (q (w 0x30a61dd8c278772 0x1d32615c75103dd 0x1a9a227c44f08aa 0x78a616c6b506b6) (w 0x66c1dc4c2f87ba 0x144a619c2cd1863 0x1f8a289c5ab020a 0xb7c3ef47e3820e)) (q (w 0xb141dc4c35876e 0x109c5fe4c37879e 0x11742d54c398826 0x2ec65d881ee9877) (w 0x17062e285c10839 0xa5261ec1431849 0x197c3704035806a 0x183401a860a987f))) (q (q (w 0x22c4362889a806b 0x310e312841c9883 0x31162bb85730839 0x300a623c61f0c15) (w 0x11245b14c038c3e 0x15f420e4c498c16 0x24c5f1457d8afe 0x14a424d89688aff)) (q (w 0x144e28985a692d3 0xa525f1c7bd0c2d 0x183c0188c4b8546 0x2cd2626c4270aae) (w 0xf6c3734b3588da 0xf5c3724c4f8cb6 0x173c3774c518d72 0xee4081836498a7)))) (q (q (q (w 0x259a62bc3b518ab 0x13dc2c58551083e 0x31662638b1a8b17 0x316e32d83eb0dcd) (w 0x1a3a62ec6b70dad 0x194c3348627054e 0xfa41f58b6698bf 0x175c44e885098c3)) (q (w 0x162e2c9858d0b16 0x227661c86ed1805 0x2eb2631c6650dcd 0x318437244f989f2) (w 0x2eb62d885b7105e 0x293c26687ad0bb9 0x26d430c8bed115e 0x31242a1887097db))) (q (q (w 0x25fc2f586710892 0x21c622585508a87 0x1aaa632cb5d0069 0x2df45f64c678a1e) (w 0x150c2ad8455136a 0x2d522a1c6ad0952 0x19c430f89b5081a 0x12a42c385430dae)) (q (w 0x2d522a1c6ad1152 0x22ac4da8b7d9436 0x112422a897e936b 0x31a630f86d697db) (w 0x150c45389b517da 0x150e5f58c410d5a 0x228400286191685 0x25dc3da49b590de))))) (q (q (q (q (w 0x31ae11b85e11687 0x3024349889f061e 0x133c45787ef0cd6 0x228400284c7099a) (w 0x16620869510de 0x1fbe4da86211759 0x8dc1fa89eb0bc9 0xef41f384cd113e)) (q (w 0x2634372882f115e 0x1fbc00285b10b6e 0x14d4622857b101e 0x22b423086951156) (w 0x31045f586ad0ab6 0x1fbe17686e4800b 0x14407cb5f1149 0x2fe2002c5431152))) (q (q (w 0x162a437ca470f3a 0x291c3ce8a771772 0x162e26687ab0f5e 0x20bc1f28231113d) (w 0x20be1bd8c6116ce 0x10743e88b93109d 0x1b8c32784a10cfe 0x162c2f1882f0dca)) (q (w 0x118445584cd0c3e 0x1ab436b861515f6 0x2eba2c5cbeb1882 0x1864457482f877a) (w 0x1ab436b88ad0b16 0x2eb44078beb1882 0x310400286ad15f6 0x162a188a917d6)))) (q (q (q (w 0x169a2a1c12903dd 0x2d522c5c4a1092e 0x173c622858b0b86 0x2fac45588a18a12) (w 0x14453880f1882 0x22b624d841c9153 0x14242e788711435 0x1b5c40788ab0f4e)) (q (w 0x1445388a90d5a 0x1aa2002cbeb1882 0xee23d3c6b106b6 0x1ec06c48718352) (w 0x1b8c1ee85cc914f 0x1b8a454c6ad16aa 0x197c5aa48ab8cc2 0x2e5c35348af883a))) (q (q (w 0x1c0a2498d8d4a 0x19dc215860a936b 0x2e4e32f857c96bf 0x155a5cbc2991315) (w 0x10724c9c42d1326 0x196c3714bad8d6e 0x2ee65e4841c975f 0x228c5e4c6770ddd)) (q (w 0x1b6436b4beb800a 0x286c5e7841c97f3 0x31063d88682979f 0x2ff2630c5c10b55) (w 0x1ba2636c4130846 0xb414a4c6f8bda 0x45e08b810898e3 0x1732639c4f70ab1)))))) (q (q (q (q (q (w 0xc9c37e4c758826 0xf4c1da46fd8642 0x31e60b881f098ef 0x2b3a63dc13303e5) (w 0x18543084c7d892a 0x100c19e89dc98ff 0x6ac2d74c8187a6 0x125c3464c838a1e)) (q (w 0x137c336861913fa 0x321e23484ba990b 0x2b4226fc4df1541 0x14342a944e389c6) (w 0x113c573841c9543 0x2b542614ad18ca6 0x82a56ac42b13fa 0xdd41b04ae780d6))) (q (q (w 0x322e11f84029913 0xeea58ac61d1629 0x1e7c0fa4c8d86be 0x324624a8ad8991f) (w 0x1bb4649c61918c9 0x228c2ea880e992b 0x1792002cbeb000a 0x2fae33f880f8f62)) (q (w 0x145264bc5610bc9 0x4045c24c998a42 0x326e21585d50aae 0x327608280fd1659) (w 0x327e3058455131d 0x109633b8425188d 0xa52623c5d11791 0x17543774ca18542)))) (q (q (q (w 0x32962638b3a9947 0x2bbc653c7b10d09 0x26046034ca989b6 0x32ae4e283b6980f) (w 0x2c2a656c9f50759 0x25a436b4caf8252 0x32ce35a86e49963 0x1a323c6c78d0f8d)) (q (w 0x32d632f86e10d9e 0x2bba65bc2eb0dc5 0x1792620c4db1882 0x2ac1064cb9994e) (w 0x32f60c085909977 0x97a65fc5eb131d 0x83a660c0310202 0xf744184cc38286))) (q (q (w 0x10ac4dc4cc58b6e 0x33260c78874998f 0x286a665c2311181 0x33362a985590892) (w 0x2042667c7b50bc5 0x107c5264cd1827a 0x28742b78cd0949b 0x17ac3264a1d919a)) (q (w 0x1314270848099a3 0x155c290899699a7 0x332266aca6f085a 0x8bc4604cc98322) (w 0x336616683ba99af 0x304266dc461117d 0x25c417d4cdd8ade 0x337e2b3898a92e3))))) (q (q (q (q (w 0x163a670c0ad0611 0x30822c7c5e313e6 0xefc1fa4ce38b6e 0x29662748a5899cb) (w 0x339e188831504dd 0x33a61dc83750775 0x2314008800f10e9 0x33b60cf83b899d7)) (q (w 0xc0601683011941 0x2cca650c50d1659 0x2c6754cef8b6e 0x14ac29086a499d7) (w 0x33ce1ee83b899e3 0x33c267ac0a50615 0x2cc2624cf78bd6 0x33ee290851099f3))) (q (q (w 0x2a6e1858a9b0619 0x33f62d581050b4d 0xc2a67fc3e90dc9 0xa3c3064d018676) (w 0x341605d84c29a07 0x12025cac5211729 0x27cc2c64d078926 0xd6c1da4d098bc2)) (q (w 0x6940d088749a17 0x191c24b847c9a1b 0x29242574d0f8c9a 0x33ae4628cea9a23) (w 0x344e429821f1181 0xeda5c7c33d171d 0xf7c6754d1586be 0x3e40f34d1787c6)))) (q (q (q (w 0xbac37340f983c6 0x28443a4d1985ce 0x27146334d1b814e 0x1ac43534c6790ea) (w 0xa3c1824d1d86b6 0xee408183b49a3f 0x348e17386909a43 0x34961c6839319d5)) (q (w 0x20a2693c17903e1 0xef41d64d29845e 0x34b650d85a89a57 0x155a697c6dd0771) (w 0x98a698c5511982 0xbf2699c0ff0056 0x124c27747478e8e 0x154c2248d2c9a6b))) (q (q (w 0x5045694d378ab2 0x27464e883f695a7 0x221a69ccc990aad 0x3fc1314d3b8286) (w 0x16ac29188ac9a7b 0xde41b04d3f8b5e 0x130a6a0c6ab0d4a 0x275c2614d079a0e)) (q (w 0x29160a08a4493af 0x1aaa6a1c5090d55 0x351628486a506f2 0x14246a283610d55) (w 0x35261638c289a8f 0x352e130825f0619 0x182c30982a50529 0x1d663ac83ac9a9b))))))) (q (q (q (q (q (q (w 0x353e1e1822d07ed 0x10b453785210aad 0x2a660d38a989aa3 0x353253dc67714f5) (w 0x1f0c31a4d53884e 0x35560a082088f87 0x20326abc4550c21 0x184a6acc8190282)) (q (w 0x69c1054d5b8856 0x357e2e381e29abb 0x35326b0c4270839 0x12842e64d638856) (w 0x359e37286e31acb 0x1fca6b4c6a70766 0x17dc5af4d6b863a 0x275c5964d6d8bea))) (q (q (w 0x18424ebc42b1596 0xff41cd4d6f8856 0x184a6b8cafb06f6 0x155a6b9c02d005e) (w 0x29cc20e4d75884e 0x35e62e385aa9aef 0x340a44d7b832a 0x18643064149800e)) (q (w 0x35fe32489329afb 0x5f60be810d0389 0xdd432583b106c1 0x196437086e3092a) (w 0x16741d8864a9b03 0x2aaa2cec6e10dc6 0x1bb42d5464b8dbe 0x168c3774aab8c9a)))) (q (q (q (w 0xecc55545a38c72 0x1b9231cc64b0dca 0x18ec1d886ef0b2e 0x27342ce85a30c72) (w 0x41c6c08c45131a 0x33c435686a70d4a 0xd842ce88a88763 0x33c41d882810bf2)) (q (w 0x1a9c35281071b02 0xf6c37143b18d5a 0xdcc2fb87cf0cb6 0xec457d86d7139a) (w 0x1ab435386a5020e 0x191c24b864c8763 0x23c04d87ea8b3b 0x216c04587f68b47))) (q (q (w 0x134434245a38b46 0x18ee2668bea8c73 0x192e2668d110bc9 0x1fd2454c07d01c5) (w 0x2aae47688570446 0x234442d81771071 0x22fc363891c97d7 0x360e26684ae9b03)) (q (w 0x1a04266831b11cd 0x8c44144d858cfe 0x239c04d88569b0f 0xae437c873c9b13) (w 0x201419b88f68573 0x3c00587769b17 0xcac0054d8d929e 0x2c43c4d8f8662))))) (q (q (q (q (w 0x83243cc8db001e 0xc226c8c13b016a 0x1ecc2574d938cf2 0x98412f83049b2b) (w 0x2eea6cbc00f0016 0x2eee184830500c6 0x1b9a43cc01110f1 0x17643af4d998b62)) (q (w 0x366e0d283b88ebf 0x34845dd4d9d8586 0x365e0088d969b3f 0xaf46cfcd9f0771) (w 0x368e4328d971b43 0x36962cf85230a29 0x2194005800f0ec9 0x21ea6d3c8650022))) (q (q (w 0x23c4005800f0022 0x6840d2887a9b53 0xeec17083b69b57 0xa8c1b9839c9b5b) (w 0x133c2308b709b5f 0x10ce60d84329b63 0x18326d9c5eb0c25 0xdec1da4db58bd6)) (q (w 0x36e61538d1e9b6f 0x315a6ddc241177d 0x148c2884dbd87b6 0x175c37286a91b7f) (w 0x2a7654e86ba9b83 0xb4c250866f0ccd 0x370e4e786e50dc6 0xb94333866f05a5)))) (q (q (q (w 0x370c20b852f0dce 0x1fbe3f786e09b87 0x106c2fc85cd0dc1 0x191a6e2c5fb0832) (w 0x19d41608dc78cb6 0xaf455983b89b93 0x183c33882829b97 0xdcc6db4dcd8c22)) (q (w 0x133c26d89169b6f 0x6940d088869b9f 0x15bc40d4dd191ae 0x17a420e4dd39272) (w 0x375633c86ee8bd3 0x20ca6ebc66b14e5 0x36626ecc8d70b6e 0x291c2574d998c9e))) (q (q (w 0x3776329868e9bb7 0x12ba6efc4610959 0x63c6aa4de188c2 0x175c0d08d549bc7) (w 0x50c05a820e9aab 0x2a1c5694de58bae 0x6a46f282610a16 0x2a1e16482c70bae)) (q (w 0x2b4e1c783950015 0x2d7a6f2c6751a1d 0x18426f3cc9b0daa 0x273c1dc4de98ce2) (w 0x37b61b283b69bd7 0x37b26f7c2c30771 0x1941dc4ded951a 0xeda6f8c1a50416)))))) (q (q (q (q (q (w 0x1b8a699c20b1a66 0x127c0424df38d5a 0x34ca042c0d901c2 0x19c5644d339be2) (w 0x37de04787f09beb 0xb246fcc4a10ccd 0x8126fdc6e50dc6 0x37926fec1a1026e)) (q (w 0x19d43e54de58592 0x345408286a88f97 0x1b8c6fc86e49bff 0x154c5a681449bf3) (w 0xa361468cf49c03 0x287c3618b5510d5 0x1a1c2764e0390ba 0xc2a276c49d08a2))) (q (q (w 0x3816376802b0062 0x273c456c52f1159 0x381e17082e50dce 0x382623c819d0b55) (w 0x662228019007d 0xfe278841109e5 0xc12222c41709dd 0x13c637682e505d6)) (q (w 0x178a279c6c710a5 0x19416a4e0b899a 0x36e66dc8e0d8616 0x383e15382a304ee) (w 0x38461a083471b4d 0x934709c04702dd 0x33b61ee8cec9c2b 0x1a4c33082a11b4d)))) (q (q (q (w 0xcfc6024e178d1a 0x215c1518da70cc2 0x168c53f4e198472 0x104c30d8e1709be) (w 0x29fe335828510ca 0x2f563298bd50fa5 0x1984560c66b1581 0x214453f88569c2f)) (q (w 0x3864187832f067e 0x1fac3358611180a 0x385c228844709d6 0x173253fc66104fa) (w 0x22b43734e178936 0x30342f148ad8dc6 0x215c43082310b6e 0x169c249841c9c33))) (q (q (w 0x386e2e785090d66 0x186470ec66b0d1d 0x388635e886d1c3f 0x386c70cce1910bd) (w 0xef426386dd1c06 0x3862701c865115a 0x21ac70186e11436 0xb9c1f288291c42)) (q (w 0x131c45683bd07d6 0x1a42701c66110ca 0x380c33082e70cd6 0x216c2d18db09c33) (w 0x19244fe822d10ce 0x287c3f5885110ae 0x3844197833f05be 0x19ac24a86911706))))) (q (q (q (q (w 0x1074430885f1052 0x16c42978a1b17ce 0x380c70c86e30dce 0x2146330827d10ca) (w 0x21464288a7f10c1 0x29fe35c83d70dc5 0x36c62e685291621 0x19bc6db87df1519)) (q (w 0x2f9c6d84e038d26 0x219470186251436 0x194c62884a10d72 0x1a1c6584db194fe) (w 0x31ac42b468790ca 0x156c2be838f1016 0x16c435c88650dae 0x36c4187868910c2))) (q (q (w 0x314453f84a10d0e 0x1b1442946878d72 0x1ab4658c86b18d7 0x19ac3494db195f6) (w 0x384631382a71c07 0x38666d8886512d2 0x1b8432f8c451421 0x36c470c86d310ca)) (q (w 0x1a1e3438e1b9b4e 0x1e4a710c6b90dad 0x1234089843f0ac6 0x7142f185e106a6) (w 0xeac65e817d038e 0x1d5c3ce871f13d2 0xfd43b387690ede 0x217c41483c30302)))) (q (q (q (w 0x1b942d88a1b17ce 0x202c4298861046e 0xdec1c7839110ae 0x1ae4431885910ca) (w 0x36c46d38e210c4a 0x283a0bec68710aa 0x214c432865f188a 0x1a1e35c837b0dc6)) (q (w 0x5f43438e191b4d 0x1a1e35c86e082fb 0x1ae442cc37b0dc9 0x5f60be8e1b1b63) (w 0x164a70cc46110bd 0x13ac20e4e1b88c2 0xab422a86289c43 0x9b41ab46d58daa))) (q (q (w 0x1be439d874b04ae 0xea41d6801d01e2 0x260c3ab82f905f6 0x7615b83f30ece) (w 0x1d5c17d80510759 0xfcc00e87671306 0xadc319401d856e 0x9b62f583b081e3)) (q (w 0xd21abc6210c19 0x19c413b82c10c52 0x1cee2e78d368c67 0x6da3a5c26d1445) (w 0x1bb425f4e2380d6 0x19b434944bd897a 0x38962288628897f 0x15862b085651039))))))))) (q (q (q (q (q (q (q (q (w 0x158441385631285 0x247c2b788188ac3 0x1a8408383668acb 0x1594495436786f2) (w 0x19418245618ac2 0x389e33a86ee8acb 0x20a2b2c5650615 0x18645114e29894a)) (q (w 0xe541c78da69c57 0x38be3a5886a9c5b 0x84c2a14e318d7a 0x17d41478d968a87) (w 0xee41638d3c9c67 0x3cc45e4d3d876e 0x1fac11c886081e7 0x2af434149bf937e))) (q (q (w 0xcfc6754abd8b62 0x133445d4e35868a 0xd0c6754e379192 0x26c45d4e39867a) (w 0x38f62e388309c77 0x27ba6afc1951abd 0x21d24f7c3c30462 0x1b9a71fc1370276)) (q (w 0x3906252807d07da 0x390e20884170b05 0x36925cac5451729 0x173c4b04da5820a) (w 0x28d633a8a3492c3 0x2b2a5c1c66b1705 0x26fc5554acb8baa 0x2aae2e98d7a937f)))) (q (q (q (w 0x2c5200cc29b0031 0x17545c2429b8cd6 0x2dde3598b76962b 0x321a52dc66b14b5) (w 0x174c5794b858ce6 0x138e2ea84e295e7 0x1f3a522c5d71489 0x17546a847cf8022)) (q (w 0x347e33c8d1e990f 0x37726a8c13b1b75 0x19dc6ad4d7b8cd2 0x2dd62ba8b749ab7) (w 0x22724c9c5d51325 0x1754636489d8aee 0x1026204879298db 0x301a3c9c5d515a9))) (q (q (w 0x17544eb4ad58bae 0xae612c82b893af 0x2b7a603c6771ac5 0x1fc7204adf800e) (w 0x30c00380c480ff 0x51c004814a8187 0x51e2e88af8818b 0x2dd20a5c66d09c5)) (q (w 0x15dc63644e38b92 0x2dd61af8dfe95f3 0x275a3c9c6770f25 0x346a449d78cee) (w 0x2b7e1228ade9a93 0x3372206c6710819 0x19c465f4cdd846e 0x33562ea8cd4997f))))) (q (q (q (q (w 0x1fa6b1c5d31b81 0xb94333407f8946 0x21e646d88789b77 0x23225ecc02b17b1) (w 0x17ac5b04dc18ca6 0x12742774b6192fe 0x2e926eec6930d1e 0x27a42f04ba5800e)) (q (w 0x1fa426788389bff 0x391617282d49c83 0x3912723c64100da 0x1bba722c3050aca) (w 0x17e45bd4e498ba6 0x17d420cc4191c97 0x17dc2fc868e9c9b 0x2fce2668bf29c9f))) (q (q (w 0x18a2728c22b1069 0x82a729c60d1836 0x1b41674e558322 0x262a72bc6470c8a) (w 0x274c30b498b8226 0x1ff4268890e93a7 0x2e405987649cb3 0x39760088d4a9cb7)) (q (w 0xcac1988d8f001e 0x3c008877c9b1f 0x184a72fc9530016 0x11842ca44338866) (w 0x398e23086369cc3 0xeda732c4590091 0x198434847df8fbe 0x39a6330868e9ccf)))) (q (q (q (w 0x376a3e2c7c50c6d 0x19843734e6b88c2 0x39be17283b49cdb 0x992738c6150c1d) (w 0x17d4005800f0022 0x39d6008825e9ce7 0x39de40284d11231 0x34841dc806b035d)) (q (w 0xb2433a8d9e9cf3 0x39f628486a49cf7 0x1bea73fc5091699 0x1bea0b9c17502e6) (w 0x67c2d54175824e 0x19bc19d83089d03 0x3a1633886489d07 0x154c2ac8449159d))) (q (q (w 0x3a1e1ed8da6959f 0x10441bf8dbb0dc5 0x3a2615686290742 0x3a2e33c84310c21) (w 0x2eea743c3d71d0d 0x1d2c4334e8d8356 0xe541c78e728e97 0x1a40368ac89d1f)) (q (w 0x14d40a18d589d23 0x281e50383f29ab3 0x207c00780111019 0x7ca749c81f0016) (w 0x1f8c3544e958a7e 0x3c00587809d2f 0x348274cc9470022 0x2c1304e9b857a)))))) (q (q (q (q (q (w 0x17544864e9d8022 0x2c43f4e9f8b9e 0x21fe4898011001e 0x23c2308d110bbd) (w 0x34460bb883c8bbf 0x26ea750c1f11362 0xd23e1c2b70f86 0x16dc2ef4ea38c32)) (q (w 0x235c46a87f311a2 0x24b22efc8dd1066 0x3442752c90f08c2 0x1b146754d118312) (w 0x4400587771d4f 0x1f3c51f8ea9801e 0xe3c3308e730bf2 0x19ac01a4eab872a))) (q (q (w 0x2aa63348aa89d5b 0x3ab2757c3d30dc5 0x3ac61798ead8c32 0x3ace1c783951ce6) (w 0xce43378e4f1b2d 0xe541c78eb316ce 0x2b6656c8b4c96cf 0x24a4759c6c51179)) (q (w 0x3ade04789189d6b 0x206270ec33f1c39 0x387275cc1330252 0x2d9c1f286e30da2) (w 0xadc4634b679d56 0x2c4434e1d916a 0x1f9a755c00f0022 0x20a275dc22f0456)))) (q (q (q (w 0x234a75ec1810312 0x3afe40988550256 0x3ae4408812b1179 0x231c6f088ba9d73) (w 0x86c10f87fc9d83 0xbec4d389b09d87 0x3b1e00780129d8b 0xbea755c93b1d55)) (q (w 0x27c42574ec9945e 0x22c76249f185f6 0x234426785de9d97 0x177e41987f3045e) (w 0x3b3615b82231d95 0x34da25fc4e7097d 0x258269bc5cf0a12 0x2582225c44b08aa))) (q (q (w 0x107463e884f0bfe 0x16a45838ac90896 0x2622767c5090b9e 0x150a768ce0b0136) (w 0x9142014ed382ee 0x3b5e1538eaa9dab 0x8226e3c2c51b8d 0xc6c1fb4ed98056)) (q (w 0x3b7610e83f49db7 0x29b276fc09b121d 0x22c5324ee18136 0x171c3724ee38632) (w 0x24a2772c91d1076 0x1b5a773c6c50d8e 0x23d2774c5fb0bee 0xd2a4b2cac712ca))))) (q (q (q (q (w 0xcdc201434b854e 0xe441cc887e958f 0x3bb607f85529dd7 0x164a777c33d0805) (w 0xbac06f4cad995a 0x37c3fc4ef185de 0x32e10884c70196 0x3b2a779c5b103c5)) (q (w 0x22c42e4ecb856e 0x82c0c889e49deb 0x34ce69982089def 0x15ac5a04ef98326) (w 0x3bee2b387729683 0x2892065c0890195 0xac41d74a25831e 0x3bfe2f58ee69dfb))) (q (q (w 0x29ea780c50f1559 0x1bf43c240a7814e 0x194624786509e07 0x1082782c0b30611) (w 0x7c2783c6fb0f0a 0x6445494f098136 0x3c3623a8cc09e17 0x1f941d68bcd0c6d)) (q (w 0xa3c1ab4bcd8eae 0x3c3e33a85eb06af 0x3c4619a832f1105 0x18e2789c225123d) (w 0x63c10246398652 0x22342884f15826e 0x10fc2044f178d56 0xf8c1c988829e33)))) (q (q (q (w 0x19bc3774f1b8806 0x9241c68f1a9e3b 0xcc419588829e37 0x206478dcf1b071a) (w 0x3c7e10c821f1076 0x27e61d689f903e9 0x1bc20fec1fd1ba9 0xac41834f218262)) (q (w 0xe2c1d48089050a 0x1cfc3ab867903e6 0x107239fc76712d6 0x13a4275857d1716) (w 0x10fc3ba4b8b9636 0xfa41f58882887f 0x3c961fa88e89e47 0x2f9a4f6c9ed07f1))) (q (q (w 0x3c9e33086e7180a 0x3c8a794c6c11255 0xe447944f2b854e 0x3cb619783351106) (w 0x27a43418d990bc5 0x36663b6876f14ee 0x249c26d8f2f87f2 0x22f41878f2b1e5a)) (q (w 0xe444dc4f2d91d2 0x3cce35689b89e63 0x1ab47944f358dca 0x300660086a89e53) (w 0x29dc34184db123d 0xfe4199876d0ff2 0x1ad432782eb1106 0x23a418786e50dce))))))) (q (q (q (q (q (q (w 0xccc1c888829e6f 0x1b043fc892b065a 0x3cb645e891f1e5a 0x3c8c79cc3991371) (w 0x3cf66f989b89e77 0x30063928a4f1801 0x273c18480891362 0x3cfe33c81891106)) (q (w 0x3cf436c8f311e72 0x3cd42d885c7123a 0x21744698f2d1e76 0x3cc61bd83ec9e5b) (w 0x14743ba4f3985ce 0x4bc098804f09ae 0x7c46cc84d315da 0x248447e891f1656))) (q (q (w 0x71c3b3896b1102 0x1da438f8177038a 0x13e2d883c307ee 0x26e23b4cf2d1e71) (w 0x247c610855b0dae 0x3cee3cf8b1e9e73 0x1b8c2d886891e71 0xcd444186b50dca)) (q (w 0x3cda79cc30f065e 0x1da479c8927009e 0x20ec47488bd061e 0x13e469885d1e5a) (w 0xbb44dc839107d9 0x165c2e647698dc2 0x128437786a90a46 0x3cde7998f350dc6)))) (q (q (q (w 0x375479cc5970d51 0xfb413b8f3f123a 0x3ccc3b485b106f6 0x13c42e8f2d11a6) (w 0x1da633c8f36809f 0x1da25cfc6ad173d 0x1b92027cf2d009e 0x171c3b4cf2b1e52)) (q (w 0x1d9c4b58975123a 0x22f4794c30f07f2 0x1d9c4b585429e5b 0x20ec1e1817707e2) (w 0x22f442e830f1e5a 0x19e4151830a87e3 0x1d9c4b581f30112 0x23a41de8f2307ea))) (q (q (w 0x62460089749e5b 0x1b942d885c7123a 0x3ae44698f2d1e66 0x3cb67198e449803) (w 0x217475c83f11801 0x234c474804f1032 0x25ac3b38edc87e3 0x20ec1e181770a86)) (q (w 0x234c027881907e2 0x13e42e88e9117a 0xeaa1f8c04701c1 0x220a600c757070e) (w 0x2172799cf231966 0x32f2794c8bd1e52 0x194c70f4f378b6e 0x3cfe04483089e7b))))) (q (q (q (q (w 0xd827a0c04f1d69 0x3cac79a4f4387d2 0x5dc1d54f2b9d6a 0x1b941cc8f229e8b) (w 0x3d1e75a89b90d5a 0x2d5437282ed15b5 0x3d1c75a89b90d5a 0x91c7144adb9e82)) (q (w 0xde40f081e50dd6 0x3408180fb04fa 0x38a21b1c36906c6 0x7840f2824705de) (w 0x3504006810301f6 0x1b94373869f06ce 0x13c494436386c6 0x22f4469834f06a6))) (q (q (w 0x3ae47948ee6809f 0x3b721b3c8bd10ba 0x206445e8eb90e7e 0x3b4a1b3c85d06ce) (w 0x20ec1b4c1770f6e 0x22f440c885d06ce 0xd9c1de8f3486cf 0x234c0278adb11d2)) (q (w 0x1dd21b3c8bd1dce 0x154375c519090a 0x17842f1812f0262 0x25d44d88b6b0b22) (w 0x1d7438187a313d2 0x10d448f81890756 0x23f42e38be7123a 0x217444089231242)))) (q (q (q (w 0x5dc548473f8b62 0x22f439f883b1e4a 0x14c375473f90ba 0x17842f1812f0262) (w 0x7c41d78b6b0b22 0x1d5c3ce89e903de 0x6243b3876f12d6 0xebc4fa8b6a8dd7)) (q (w 0x4c4378805300aa 0x6240f781f1025e 0x91c27583f080a7 0xc9419387f9124e) (w 0x7c402980890dee 0x624440892111fa 0x118426e4053861e 0x1bf43c882bb064a))) (q (q (w 0x1dfc398873d04de 0x16428c84850ee6 0x2dac2c885e10bc6 0x27dc52787ab075e) (w 0xfe4029872512d6 0x10d448f81890dd6 0x20ec2e38be7123a 0x1cfc1e083c3077e)) (q (w 0x2204491892111fa 0x217447482f3117a 0x14645cb40538b62 0x16441c585e10782) (w 0x3b7467283f9090a 0x30ac52786ff0f56 0x1c94393896b0dd6 0x247c0c489751616)))))) (q (q (q (q (q (w 0x171c5f3891d086a 0x2204491892111fa 0xf0c1b440558b62 0x206475c80551076) (w 0x234c027836700a6 0x13e42e88e9117a 0x14e19683331e65 0x23a442e8f13009d)) (q (w 0xfa41f58f2c809f 0x2d5437286791dfe 0x22f44dc86ad147e 0xd4c494876900ab) (w 0x16645e88d3069e 0x824105813713cd 0x1b9468f8f22826f 0x26e41d486ad0562))) (q (q (w 0x1d5c7958ee711a6 0x22f402c83f50ece 0x8e448f405991d2 0x206411b891e86a7) (w 0x1fe40298ee686cf 0x364477b405386a6 0x3d0c1b143699e2a 0x1fe40548f1500aa)) (q (w 0x164029821106a6 0xd9c02788bd11d2 0x22f477388e900b2 0x2bc0c789e480a7) (w 0x8ec6c88369026e 0x22f479a8ee680ab 0x27ba029c053077a 0x8c448f40598b6e)))) (q (q (q (w 0xd8e35686e4826f 0x3b9c5aa82ed1e61 0x14e02988bd1372 0x3b9a1b3cc0d1c15) (w 0x26e4029836986c6 0x133c4f64053917a 0xcec1e0c7f906a6 0x3bfc4c643f1861e)) (q (w 0x1ae437186671dce 0xcb41998f231106 0x17242e583f10782 0x1fe21e0c30f0b62) (w 0xd9c26789270676 0x20ec1e1823113de 0xf062d8830f0782 0x18945398bf91809))) (q (q (w 0x37cc3278b3c87e3 0xc9c1de83bf13a6 0x29dc1fc83f505b6 0x1ed43d78ee70ee2) (w 0x1b2444089211c16 0x1bae1cc88828c4b 0x11c06c839100f6 0x8dc3fc88190152)) (q (w 0x249c312821106a6 0x248c5f3843507e2 0xd3c5cf43538b62 0x2adc1d58f371252) (w 0x8c454787570f3a 0xd4c41d8ae90786 0x247448f89b90782 0x1bb42ec85d31216))))) (q (q (q (q (w 0x23a402780531baa 0x1b92027c8bd11a6 0x35ec707405386fe 0x220a1a9c2ad0cde) (w 0xf841f283c1872a 0x189602789b907e3 0xda64dc88bd06d2 0xcac37bc38f1105)) (q (w 0x136c615473f8662 0x92c48e87f90312 0x1da642e85b10b8e 0x242c4e7867b19c1) (w 0x30ac49484cd0d5a 0x20ec12781771d66 0xe5c4418eb90ed2 0x18942018395071e))) (q (q (w 0x234c48f8f1f0e7e 0x13c4dc8b67124e 0xda61b4885d0b62 0x7f433c89cf0611) (w 0xe3c4418ee70d5a 0xfc41ca873f0806 0x22f402789b906d2 0x7f62638b82809f)) (q (w 0xbe41b4c3850751 0x18962f58c9287e3 0xfc64c1875707e1 0x1a4453984a10839) (w 0x249c52b84be8e7f 0x1e8e0978f208ed3 0x1d6c1c4874305fd 0xfca3dbc3ad13f2)))) (q (q (q (w 0x302a1f8c3f10ece 0x2c4470f8a730a42 0xc3c18d89270cd6 0x3bfc49282b707e2) (w 0x248c1a78a3f0d52 0x3bfc1d843f38d5a 0x2e4c40c4929917a 0x249c5fa8b111c3e)) (q (w 0x1d5c187831b0ece 0x249415b83a907e2 0x248c35683f31252 0x13c45288bd11a6) (w 0x26e445e8ee7123e 0x37fc3e343f191d2 0x249440c80f1046e 0x179c2f5855b0afa))) (q (q (w 0x171c30f898d0dae 0x16c42e48be70b96 0x1ab46f983630c9e 0xef4773891f1246) (w 0xfc44dc83c31076 0x229445e88d311d2 0x174c57443f1809e 0x2174102820f047e)) (q (w 0x2240b8812303d6 0xfce1f28e8e83d7 0xbfc2f080cb0bb9 0x1b5c50989e90ab6) (w 0xbbc30f87c90f8e 0x199c20e80f105d6 0x16c425085230c9e 0x179c1f986e51be6)))))))) (q (q (q (q (q (q (q (w 0x2d9c4918a3f0d52 0x32e49282b70d5a 0xfcc078864f1be5 0x286c37243f38bce) (w 0x27d608389cc93cf 0x1d6c55783f30d4a 0xadc356834f0752 0x2294469826d124a)) (q (w 0x1c141b4475b809e 0x28fc06583f30f92 0x9b449282b70eb6 0x229448f83f1117a) (w 0x3b9c4dc88d3009e 0x41c1b04369917a 0x28fc352827d0eb7 0x249425083f30cce))) (q (q (w 0x9b43568df306c6 0xef402788a511a6 0x26e41f88b6706d2 0x21741cb8eb887e7) (w 0xc3c18e87f91daa 0x32a0f5c1eb05f6 0x32e773834f070a 0xebc0f587550715)) (q (w 0xadc382891f0196 0x1f245098929124a 0x249c45e8ee707e6 0xda41de89b916ce) (w 0x234c02788a507e2 0x5fc0bd86f883d7 0x9bc39787610796 0x624645885c82f7)))) (q (q (q (w 0x5ec1e2883b1dca 0xebc0f58289050e 0x1c1416b82eb0196 0x12843e482b70cce) (w 0x37cc1b183f3124a 0x2d9c77389290d5a 0x220449088fd1372 0x13c45288bd11a6)) (q (w 0xef41f883ef123e 0x19a4348404f86d2 0x3ae442e40cb8ca6 0x5fe294873e82f7) (w 0x10ca0f5c9a705f5 0x1e642b842878bd6 0xbac32442898e62 0x198c621436985be))) (q (q (w 0x38821e5c6910d26 0xfce1e583f189d2 0x220a397c2b70751 0x37a39fc3470682) (w 0xdec371475580f6 0xd4e19a83528ec3 0x22b23b0c37f0ec1 0x13346cc4799980a)) (q (w 0xdd46fc488187f2 0x2b02456c27d0d72 0x25dc3e448d389d6 0x186c27586929253) (w 0x27e63278b5489d7 0x1ae46fc4a918b62 0x2b6e4bb87d8956f 0x18da469c8d317d1))))) (q (q (q (q (w 0xc6c4404ae99576 0x13346cc89a29103 0x2e4e60b86489617 0x2ae25cbc09b1361) (w 0x16c461d4ab988c2 0xadc3ac89ba973f 0x2fe604782fa8eb3 0x284c1fb899f05f5)) (q (w 0x17924cfc7b50ee2 0xb1c61849899312 0x30c617181e4982f 0x22ea621c61d097d) (w 0x269c17f4c938ba2 0xb941dc49a783e6 0x133c6494ce185da 0xee2649c7f1117e))) (q (q (w 0x14f44c34c319862 0x2ec229ecb330bc2 0x261e29e85370a76 0x1cb45238e950961) (w 0x29825d8c7b50f56 0x2ec42f2853b0a72 0x324c45d808d14c3 0x1b1c3f885870ba2)) (q (w 0x324e04589da9763 0x232a6bdc5eb0b39 0x20f26c8c6c70d86 0x387a6ffc8290ba6) (w 0xc32710c2ed05ce 0xc6464940b98172 0x38a630c88c89927 0x373c3fb84cd1005)))) (q (q (q (w 0x2c160bc8b049b9f 0x1ca43d78b1d03e5 0x184274ac2fb0e86 0x7241db4eb38c42) (w 0xd1c34941d983b2 0xc22769c4e70c4e 0x3c4e15e8ee5865a 0x270271dce3b10a5)) (q (w 0x4b440549c193d6 0x7ca78fc5351d72 0x3c8e0958f218136 0xd9274ec00f1d39) (w 0x65c0e48c5106c6 0x19640414f2587ba 0x3408a82d303ca 0xd8c373836505ca))) (q (q (w 0xee44b58bc68107 0x268c1ed89cf0ece 0xe6458887cf1192 0x364429d88530d5a) (w 0xe4477486c7141a 0x142ea82110ab6 0x1ab44c64bc78bb2 0x3cae1cc87ce9e53)) (q (w 0x35946f94f2d8722 0x3ba47964d6586c6 0x3cce2d883629e5b 0x1eac36185e111ee) (w 0x1fd40458c7b12d6 0x3cd610883dd048e 0x20d441685b71605 0x215c45b88eb1e6a)))))) (q (q (q (q (q (w 0xc6474a482d8422 0x1fc457f82b10b62 0x91c79283b906c6 0x2bfe002821107ba) (w 0x20c42db81790a79 0x36044298aff0a7b 0x2f1c41686c71b22 0x142e885d50422)) (q (w 0x1b1c460482d8bb2 0x3a72416c82d15ff 0x1b9c1728b038732 0x7641da8a2118a2) (w 0x2bec7394bc787ba 0x6ba74ac6ad147e 0xed279ac011001e 0x1ab474a83db139e))) (q (q (w 0x3d062ad83911b22 0x3604460853d10a5 0x20b45e38f410d8e 0x17642e885d50422) (w 0x20b60bc89868a7b 0x2f1e1ed83d71d55 0x29f27a0c77114f9 0x1c043404f438ece)) (q (w 0x249c30a831b1346 0x37cc58886d70c9e 0x3cb41ed8ee70d5a 0x175410888bd02d6) (w 0x4d437a87169e8f 0x23a47a380049e93 0x3b9a7a3c5d50a7a 0xf6c1da82e51be6)))) (q (q (q (w 0x22f41c883991106 0x14f629e8f470baa 0x3d1e1a083470f9d 0x3d2e4ae865312b1) (w 0x3d3640186531001 0x2c12737c3db1cdd 0x29ac4a74b058b6e 0x175429e89b89e9f)) (q (w 0x20e04183b68a7b 0x171c1ee819f18a2 0xee27a8c25319da 0xf6c17287ef0b36) (w 0x3d4c0b58f2c9ea7 0xb9462a4f538d5a 0xb4c6904c5584fa 0x37e435c8365001a))) (q (q (w 0x41c2d64f5598aa 0x1b7c3338365092e 0x3d541ed83d70766 0xece2be8f2c820f) (w 0x3d4c083865f0cc2 0x19641d941078bf2 0x176c2fc81070cb6 0x29ac2be41078a6a)) (q (w 0xf6c2cb85c31e5a 0x41c6c88df316aa 0x41e29e85350bb6 0x2a2c1d9c16b1d29) (w 0x39bc35686a90b4a 0x1f7e3ef83b49ea7 0x14d42ed8f531b21 0x2d527a9c1070a7a))))) (q (q (q (q (w 0x191a79cc6ad1e72 0x3d563768e731d3a 0x41c7a98f391b21 0x41e29e85350bb6) (w 0x3cae2fc835b1e55 0x364279ccce11b22 0x33aa7a9c3db1be6 0x3d663638f578732)) (q (w 0x3b242f14f5b94fe 0x3ce47a98f5a9d93 0xfdc34188f49e73 0x1ed43d7877114ee) (w 0xecc6c84f538bca 0x3ce41db8a8b07b6 0xf2a083c10703f6 0x22ac16f86b70f32))) (q (q (w 0x1bb41ed8ce10772 0xf2e1ed8e6c8767 0xb4a3ccc3b30b36 0x33842d6806d0c82) (w 0x1b941db86e70bda 0x33b42e383dd033e 0x41e08389b68b5b 0x17b60368641181d)) (q (w 0x382a320c31b16a1 0x24623d8c6410f62 0x382a545c8bb0d8a 0x19325a8c4cd194e) (w 0x348473c83650d3e 0x3b22607c6ed076a 0x329e0028dcf12ca 0x3014348849b09dd)))) (q (q (q (w 0x3b2603181ae9cf3 0x3ce642381791269 0x382c7adc9eb1345 0x373c4b289ec9ebb) (w 0x3a741dd49ed800a 0x1cb463c4f5f8f9e 0x178c15887b50772 0x337a653cdcf194e)) (q (w 0x176a66fc3c70992 0x267c2f14f519ea2 0x7ec41d891d0b6e 0xc647a8823b0ba6) (w 0x242c3fc84cf011e 0x41c29e821111d2 0x1ab4588499f800a 0x3d8636289191ea3))) (q (q (w 0x373c48b8abd194d 0xc647a087d91ec2 0x216c45d88e70fee 0x142eb85a30422) (w 0x3d046674abd87ba 0x3d444024ccf899e 0x3d866678f518d8a 0x329a7b1cccf0fe1)) (q (w 0x1faa7b0c0051ec2 0x168c7b18f61199e 0x317c6d44f61800a 0x5c423083b311e6) (w 0x1cb452381f1095e 0x133c2f187b50f56 0x215c47587f5194e 0x142d18ee91ec2))))))) (q (q (q (q (q (q (w 0x103c362894c8767 0x146c21c85710f36 0x12c42f28407090e 0x3d043c787b5095e) (w 0x20c1dc4ca7899e 0x2c0c1da408387ba 0x20c7928e6f1607 0x2af41d985b10dce)) (q (w 0xe44774825307ba 0x267c2bd85d70b9e 0x246a041c53d0422 0x1b0440343b38d82) (w 0x28e47b18ccf133f 0x16f255eca0b000a 0x1b047a5492f925e 0x146c21c892f08c2))) (q (q (w 0x17943208407090e 0x1ed43ec84af0962 0x193c2678f410f1e 0x3c962d886e7133e) (w 0x1f6476086411b81 0x3d046e0c64f0f1e 0x3c943f888bf099e 0x2af451c85b10dce)) (q (w 0x6e41ee85ad1416 0x1410882530b46 0x133c4e08a7c8b5b 0x23a448587f91256) (w 0x20c2d685d70ba6 0x14083853d0422 0x16b64d087668107 0x94c43083dd14fa)))) (q (q (q (w 0x1ff42eb808f0632 0x20c48f88ed121e 0x14083853d0422 0xe643cc88828107) (w 0x31fa3ccc9230722 0x12c43428285083e 0x260c5238a7705fa 0xef41fb87670eda)) (q (w 0x249c266831b1102 0x176c42e809b0f32 0x1e6637688e91216 0x1ab47758c551cdd) (w 0x193c34086150dae 0x140c2ff85549257 0x173c6b28363109e 0x3bac1ed86ad0dae))) (q (q (w 0x15ec1238a8b02b6 0xb1460786e29343 0x3cb458149c18cb6 0x3cea545c57b0722) (w 0x255404d81f10b6e 0x211c4348f39126a 0x1a4427485cc957b 0x19841a086b71607)) (q (w 0x303e37683cb1156 0x16dc63fcf3b1a4d 0x215c6c488eb11e6 0x303c55e8881106a) (w 0x173c6e28a8b1382 0x3cd41dd4d658722 0x3cb41cc8eeb9d3a 0xe444d08d6507b6))))) (q (q (q (q (w 0x1e642e7857b1b8a 0x268612082470422 0x2a2c60789a3127d 0x7c44b587671276) (w 0x2a2e43085cf14d2 0x26c5458399178d 0x247c476890f10c2 0x90412382111342)) (q (w 0x16b62d683f89343 0x2a2e41889791a4d 0x2d042f18cdf0bc1 0x1eac188831507ea) (w 0x16dc4b585ad0ece 0x223c4a4895d03e2 0x211c4828f39126a 0x14bc58143118136))) (q (q (w 0x1bb445586610796 0x1b8c2748998862b 0x13a632980cb0dce 0xc524ccc6c11095) (w 0x2c8c72f43158682 0x1b8c187834705f6 0x2c7c4ac8f4b09d2 0x1c943948a4f0e86)) (q (w 0x26c49c85b71a4e 0x144cc86c1062a 0x1ad46754b038b9e 0x194c27486e3068e) (w 0x232c5278b1f118e 0x16dc69386bd0e4a 0x2c0c45f8831119a 0x26c4408311062a)))) (q (q (q (w 0x28e451180050b9e 0x193c3178d7e8623 0x1904705845d0b12 0x29dc4f481f11b06) (w 0x1dbc158896b148e 0xfdc54b87670eda 0xc5604d86ed0636 0x24e4274c96d1a4d)) (q (w 0x20c2581c09b1096 0x2c0c36088bf09d2 0xef451c8a230136 0xc4600285cf0622) (w 0x26844dc8a0b147a 0x1404182470482 0x20e083853d0422 0x16b2083c5b10bc5))) (q (q (w 0x14f604d84e9877a 0x349a4d0ce3110cd 0x6244c34b038e5a 0x303e2e88d809647) (w 0x231a66fc6c71169 0x1fc413683191d96 0x303c66f86c71b22 0x8446b2c04f000a)) (q (w 0x20c02784f30106 0x1b1c4184d7f8bb2 0x337c6c08b230b6e 0x3c960278aff0ba2) (w 0x17646bf824709e6 0x35fe041804f0422 0x7a42ed8bb115fd 0x162796c04f0422)))))) (q (q (q (q (q (w 0x1fc441884cf0632 0x8ec36388bb117e 0x13ca02cc0050bb6 0x3cb466f80590ba6) (w 0x2bfc041804f1afe 0x255a02cc083009e 0x256a279c9551716 0x13ce279826d1e7a)) (q (w 0x21a4428c85102f9 0x13ca79ac31b1e5b 0xc6c1d686c3056e 0x27dc3b383f7061e) (w 0x5dc0f8872512d6 0x214c418809b0786 0x337c36388c51176 0x90412380050422))) (q (q (w 0x20c0278d7f00b2 0x2834041804f136e 0x13ce5c5891880b3 0x20e26bfc3eb1cd9) (w 0x201a736c90d0302 0x25b40f84f3b8d7e 0xa843474f3d82ee 0x3d862db8b229e97)) (q (w 0x19240658c051a69 0x21e27b1c6ed0ca6 0xd8c1c88afb07d6 0x333c2d88ca70d5a) (w 0x15ec45a86c9029e 0x3d962ea88d10a6a 0x238c7b3c6c11169 0x8443f98f651ed3)))) (q (q (q (w 0x175c12985d50b46 0x3d0e4b58f429ecb 0x168c74f87f71366 0x3a527b5c5d70baa) (w 0x1ab41f58afb0f9e 0x333c2d88ca706c6 0x2e4a653cee90d92 0x231c158878b1b82)) (q (w 0x3b2c76287290e5a 0xe4465388bf172e 0x53c3768319099e 0x25944dd88009727) (w 0x1b144028f5104da 0x1fec5cb87290e86 0x14d47b58b930fe2 0x175c2ea85a30b9e))) (q (q (w 0x24ba5c9c0050af6 0x261424385678ace 0x1e3c3da84af1682 0x24e447f8ccf1e82) (w 0x1c24386492f899e 0x178c24880710032 0x1eac06980d105fa 0xad415987110e86)) (q (w 0x3b143d4872912d6 0x133c4978189172e 0x267c3f840198632 0x168c2e78f6b0032) (w 0x159a00cc5d70baa 0x2d042f189850922 0x1c443d582b381a2 0x23fc267872912d6))))) (q (q (q (q (w 0x1c4c4f482b2856b 0xbea159c8ff099e 0x1dbc3a283f7074e 0x24e415a81f10566) (w 0x3d0c5cb42b38632 0x3d32159c2b3056b 0x20021d3c64f1572 0x34d4257879508c2)) (q (w 0xe9c6028691098e 0xfe4187831b158a 0x1e2c3b386bd100a 0x1c94394896b1576) (w 0xacc3fd8807172e 0x1bb47b28b931ed6 0x17542d185cf0422 0x94c0dc8083000a))) (q (q (w 0x2502159c0590bae 0x124613683a78d8a 0x243c49682b50ff9 0x1410882b311ae) (w 0x1642e785d50106 0xfe418780ca8567 0x382c46e84c711be 0x1d9c3d58b1f0bc6)) (q (w 0x349c392896b149e 0x2354419809b1bb2 0xbdc1d642b591a2 0x159e3b7875d07ee) (w 0x1474073848d087d 0x71c4ba85e30bc2 0x1c8438189e9038a 0x20e41e185b70ace)))) (q (q (q (w 0x21f44888e9f1cda 0x25404d809111f6 0x3c62048c5cf0baa 0x146407a848d0d36) (w 0x71c1d585e30bc2 0x20e41e185b71e6e 0x14d44888e9f1cda 0x20f204ac5cf0baa)) (q (w 0x3a844b587670faa 0x2af20e2c5cf0122 0x1ab41368b111346 0x1d9c41886c51092) (w 0x25ac3b387d512d6 0x175c2bd8095038f 0x1c9452789f70e3e 0x244750896b0f56))) (q (q (w 0x25221fc5cf000a 0x1c9452789f70e3e 0x244750896b0f56 0x266441840958b9e) (w 0x25ac3b387d5091b 0x117c77d451d9d42 0x1c265a08b6b0bc2 0x1c242da85b30ee5)) (q (w 0x339467347099682 0x2104415884b0e12 0x2541fc87d5106e 0x1d9c3d5843f038a) (w 0x3a84392896b149e 0x1410882b50122 0x1642e785d50106 0x25b2048c2b3048e)))))))))) (q (q (q (q (q (w 0x24b441f8b970786 0x91c04888d7121e 0x20c00282110566 0x24602c85cf0baa) (w 0xfac588888110d1 0xe644358da70d5a 0x15ec42983910d8a 0x175c00285d510b6)) (q (w 0x260c4de89a0812b 0x2544368a7d0ece 0x1fac12985a30632 0x142ea88610422) (w 0x1642eb80830122 0xf0c1b38f2c812b 0x173c42f88290b6e 0x7162eb85d510b6))) (q (q (w 0x1d5c1d68e3113fd 0x71443683f50ece 0x91c4148ebd0786 0x218442a885f012a) (w 0x20c00282110122 0x24602c85cf0bae 0x1e6c2b886c91471 0x178c21c85b3081e)) (q (w 0x295447288ef0f52 0x133c257845f099e 0x14d4108814f0fea 0x239c2eb885711da) (w 0x2562e788eb0baa 0x102407a8efd19a1 0x15c436486bd146e 0x132c28c840f0f36)))) (q (q (q (w 0x239447785e30bc2 0x117422f85b70312 0x3cdc58f8b6b11e6 0x25412388350b6e) (w 0x27dc527878b0f56 0x624392872912d6 0x239c6c488eb1362 0x24447688cf10ae)) (q (w 0x14d42eb85d50b9e 0x844041800500b2 0xee202cc14f0dda 0x8947a1408387b2) (w 0x247409988be8123 0x2a5c11284e8812b 0x5c418c83b90562 0x22c112809103e2))) (q (q (w 0x1b1c3f8409187ba 0x1404887f901eb 0x7161ee85ac8123 0x2ec2129cf3b0ff1) (w 0x25477142b3844a 0x8945454095844a 0x22c04a86c7056b 0x174404880050632)) (q (w 0x3d0c693409581ea 0x1fe448e883b0116 0x89400285d1012a 0x4cc771408b8122) (w 0x89448587f71176 0x3a72045c0050116 0x1f3a048c3b51cde 0x256510809118aa))))) (q (q (q (w 0x2547aa82c518ad 0x131c6cc40f584da 0x103e6fc89a31de2 0x2561b180950dcd) (w 0x3d221fc3410ea9 0x3d651083990722 0x1ab46f9826d081d 0x1433e831b07ba)) (q (w 0x103e0448d91044a 0xf54274c35b0fbd 0x10fc73985eb0ae3 0x1bb42738ed31d46) (w 0x16c46628362887f 0x10fc20788c88e1b 0x103e3638d910112 0x1cc43c889a309b9))) (q (q (w 0x157429b858d090a 0x1eac2f085e30abe 0x1c944b58a4f0ece 0x3232242c22503e6) (w 0x33840508d1b05a6 0x3a8c5c1843f0bd6 0x268c46484e71da6 0x121458e87b50ee2)) (w 0x1c344c38171081e 0x1b1c6c888c31172 0x89400286ed181e 0x40f8192)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,2765595972215014040542393163649087642204864536),(14,18943669321190374361728577888852500514),(26,1071984269831028904),(28,381132868086438622483239765877504878977034),(29,58337054090517623562469515),(31,131955422773392),(39,14362820694),(41,14765490357),(42,67103278983292823385874518),(44,1004408281698148505),(47,6494024117452704669832),(59,92918531571846),(63,7564029863616033464461),(65,842268249483878554),(66,435806883542358030672054009992),(69,4523507236474838829791136593747999),(72,71637267374243936520781992),(74,9187469443992022057128),(83,999913480378261639),(92,8781582520427289559175),(94,4827763193918320733557128191672454),(97,927837191354318991),(98,117658348617879),(101,132506923434160),(120,13355929156955920621615),(121,5903674260600472125494),(122,9187537017227953266841),(123,127242468005662085500534803),(124,8117414157133615882380),(131,1585388571379499040),(139,64383048328715367900954771),(143,121508115734677),(155,963817603619627037),(163,1058466322915647686),(164,117657945956491),(165,1085485721589465289),(185,123615100178952994481725446),(186,1012654900665982928595003260938),(189,963857191877132311),(190,1121528809910419486),(191,72846562308902719162286256),(216,981886983952629915),(217,7822338331537795268742),(226,463037027429445025212406161422),(227,3200495893452441952369535490843664730403758112),(236,995398333932773533),(245,1292559484488859662),(246,240188175866838093827227697166),(254,136905372827729),(297,136353804320784),(299,1324087979945549830),(302,23757471843),(303,91819019944070),(304,94018043199622),(305,98416089710726),(306,124804368777350),(310,16712098027),(311,14905419600110310195234),(312,9150454358654194024600),(313,95117554827398),(314,99515601338502),(321,16242262243),(323,73451025250231382111993990),(324,2434136767347830231678982132613144),(325,999917329071677587),(326,8781442908838773792903),(330,95668787273862),(333,132506990420137),(345,67405694765991539767779359),(346,386266612065764485606966288398),(348,163425616307353245215308726278),(349,10994736874783114616842),(359,837765199746654346),(360,1053944579064430763),(361,1053937981860438154),(362,1053944578930204810),(384,11879637135),(392,2765595972215987819065522396728666317830873120),(394,37056652227601894265845969801175105567),(421,1080969475564880044),(425,132503634829481),(427,1121527164266995881),(432,102266662445202),(433,136905506914492),(434,133052988022930),(435,34155733486838174628413472),(436,1071985917487882413),(440,15643361425051380760596),(463,16644571288),(465,16644415640),(467,16241131575),(472,136905507037410),(473,136353266909239),(480,9187442425142567075926),(485,132505916629165),(504,1085492868750647441),(505,616566986126428274668372074641),(516,282280555275775397087943393298),(518,8966180598542350631118),(519,186344292805573971812194985934471181667307560037261343),(524,8781708650907428405454),(528,1468220762355195910),(530,136904365957321),(537,8781668110263102259334),(546,959381633421082768),(549,1094502817254269129),(551,132506923507913),(555,134704738697353),(561,2028466290842674116885172300431366),(582,16644276252),(584,136904969027639),(606,936862535504150670),(607,1085495067438088337),(623,1085492868750647503),(625,1094492921246490777),(628,73450877464594764864536748),(629,1085498365570318481),(630,130307765969102),(632,1067475718978773158),(633,41377109994088049726131362994399887438),(636,2332724719933924086383570313297926),(639,12470512451469814947858),(649,73148203431966121018425546),(654,614084151698394531050887045134),(670,463013453376021087289417662495),(673,10551785325185745502233),(688,136353804386393),(690,1071953480082833547),(691,1059696320886729280101571313679),(696,73450877460087866232504477),(702,1121521666105114777),(703,16617053865335653605904364094353457167),(709,1067475172176052429),(711,240188176272891670371462545434),(718,1071985919098724522),(721,927828394320977935),(726,465521974451662895481014706190),(734,247616118703174372530829410332),(736,1026942225773822109),(751,38884340952089902338810253204984905775),(756,68916594038336159575392404),(758,130305953980587),(779,1621361843598065704),(786,9187573055923932717230),(788,1117024664621220008),(793,74962256311732560085754027),(796,13577312602188029632529),(797,34156139369260888915304480),(800,111225344855148633803726895),(805,34155733468823776722681870),(808,269902968788200383292715319340),(819,1080994218401956012),(835,136905037152437),(861,1117027414004367540),(874,16108036313),(885,9187442417995204468822),(888,14351864145614343323654),(889,71939277558301695017074823),(890,14499438098204019736582),(891,9187442425142030172246),(892,14942159955973048975366),(893,15089733908562725388294),(894,123616834470152191827386402),(895,3449143),(896,3023169),(897,3514655),(898,3547451),(899,1860013037537509390),(900,4516380077766641104394520402734461919988809759),(901,3350793),(902,75264598230856951841644598),(903,3350797),(904,3481873),(905,3514641),(906,14499591230488700059682),(908,3449113),(909,3514649),(910,3547417),(911,3416349),(913,3023135),(917,16644751456),(918,3547423),(919,11585037196439035723823),(920,14499591248083033849922),(921,3187015),(922,3219811),(923,8191142586633432547467),(925,8412701704141543784598),(927,8892294512816187121750),(929,3481903),(931,34155991687194967395319822),(932,282280554095039643588122443794),(933,133601266843678),(934,132506923630800),(935,1876188),(936,1292586425543950368),(939,3383611),(940,32340979549718945017839630),(941,116010960453811),(943,932333094467453063),(944,1933493),(945,3350845),(946,711649014735487006),(948,75263528409816103434190934),(952,3547457),(953,14942313105852063088706),(954,2028448957264014187361744988487686),(955,1089951383434608754),(956,1080944184179867760),(957,702641815480746012),(958,1116972981198831736),(959,15052993570294320398402),(960,1053922586415644778),(963,3023183),(965,3481935),(966,2974031),(969,8634058129426297249996),(970,133606502392010),(972,2776746344649383597280956296891962983476224032),(974,3383643),(975,2842911),(977,117570471175457090184601610),(979,1121529911972421813),(980,3579064710499651502097),(984,279807093454708262015361998880),(985,2842959),(987,148570638399438489150583685134),(992,3023211),(993,32644945066125572801159182),(994,1562807901146923050),(997,1058448728514674830),(999,1026919683100868776),(1001,134156593750236),(1002,1441187618846146589),(1005,8892402621749313249456),(1006,963853893275631759),(1007,8633923006042299809964),(1008,8633918497494601515146),(1009,1053958323832209555),(1010,3383659),(1014,34156139261156903793066016),(1015,16376365229),(1030,684627416971264024),(1031,1661881594719895584),(1046,29319845736439717038383133),(1047,238056951521312),(1063,133605831188693),(1064,136905372188702),(1068,16376365237),(1079,68625898512183373512982781257176440906),(1080,986391685037899935),(1082,80273610948662),(1084,837768498281513018),(1085,864771402066083904),(1087,927840490828922958),(1088,56823682922940828496551968),(1089,963869287847886934),(1090,981864992377716826),(1091,80273610948704),(1092,106115020226720),(1094,133605831123122),(1096,24181431311140196295327758),(1098,23879015370781403396653070),(1100,1974494),(1102,9187568544076625797321),(1104,9187573048775831920855),(1107,53199119357155448965939336),(1108,62871706577752443885592712),(1109,134156593365165),(1110,1121528264315543731),(1111,75264598474123358255087816),(1129,8892393618397006635153),(1172,199565722910752),(1173,500937021136456152153665256070936839962672),(1200,1094495120471548102),(1201,1639370194860736556),(1202,8855301942176215605295),(1203,12322934001327489499206),(1204,125359158403281),(1205,3383583),(1206,157784281153568),(1207,1445673074652561430),(1208,1445681871819456526),(1209,1117024659184681049),(1210,10551947470165694996502),(1211,238048629882912),(1212,157784281055264),(1213,837722313356206107),(1214,1117012018828288152),(1215,133606435258566),(1216,1026940026482163865),(1217,3383599),(1218,12986944725439260139551),(1219,29319845736439717038383130),(1220,29319698112917294823948302),(1221,136125575894832257351907518491613175422997),(1222,9003105606939157643476),(1223,74962256325244460224544966),(1224,8966117539901095993546),(1225,8781623074816718921863),(1226,1026940026280878283),(1227,589328375662890811123247399054),(1229,1026937277300465809),(1230,8412670174545636294795),(1233,1441214007527989280),(1234,8855419025868775497821),(1235,14206428078128464511811598),(1236,136355548889175),(1237,14315123807345938333762),(1238,12987016787981636935697),(1239,68916963040788673358667911),(1240,10551947470165694996494),(1241,86441775180659589822799886),(1242,711652314142883979),(1243,2031703),(1244,2031830),(1245,11142315338119512449038),(1247,105563720646689),(1248,4766918444009057816271311850422428),(1249,226503757791264),(1250,1094477525801844870),(1251,999917328803635350),(1252,1085496714558021771),(1253,10551974489564368805902),(1254,12483715218),(1255,16375980203),(1256,19647258443765338347929626),(1257,297137347420929252496962289698),(1258,8117436675131752792204),(1259,1026938926433222798),(1260,136905506832562),(1261,19647258394216945615552526),(1262,106115422847129),(1263,1121530463808848073),(1264,8191322730618527359118),(1265,133605831139541),(1266,963850593868234838),(1267,1099003668102447292),(1268,3514721),(1269,2892097),(1270,4868288394207445935432128887529504),(1271,29319845686888028321480733),(1272,24181431311148993462222862),(1273,2892123),(1274,14161494195),(1275,3416379),(1276,136905506914413),(1277,6862904954082770862138),(1278,118211460325578),(1280,120959232483488),(1281,120410416455834),(1282,1589806406616612896),(1283,2398346971951317434382),(1284,13825417294),(1285,16644685902),(1286,14362869824),(1287,117658347823134),(1288,14362591262),(1289,3547439),(1290,8781442908839042203787),(1291,869298093920985248),(1292,106114617548960),(1293,125359158419656),(1294,9150301215920327696438),(1295,136353804435486),(1296,1876156),(1297,16644292638),(1298,8191075032089131950227),(1299,8191196629828960985235),(1300,16309330098),(1301,106115422896282),(1302,103366643826827),(1303,2892079),(1304,1589797059895279630),(1305,8191142586083341156491),(1306,1062978718233223343),(1308,16644571200),(1309,16643784759),(1310,2031712),(1311,136905506963634),(1312,133606502391978),(1313,19647258394225192422604814),(1314,986406526632845459),(1315,3383631),(1316,2892111),(1317,29319698112943135964528654),(1318,60147638608553252579704846),(1319,3416411),(1320,136905507012824),(1321,2744607),(1322,24181431293125797785845777),(1323,1121524414682103894),(1324,1085498365838753937),(1325,132504440135849),(1326,1085473625686253728),(1327,132504104575136),(1328,29319661219454985995280398),(1329,8929061886975671803965),(1330,2398292919958622093326),(1331,999917878962176201),(1332,981870487116439579),(1333,16309330130),(1334,14508844000472858901004302),(1335,968389382498336903),(1336,8412526041763226640530),(1337,1085498366644265136),(1338,594283158134581366046397169806),(1339,3481969),(1340,131955691233424),(1341,999913480378237063),(1342,1441187618040840209),(1343,136905036882101),(1344,8191070527389791625366),(1345,8191322730068637335705),(1346,70730351788228314701971594),(1347,8080642281020750913695),(1348,7969930299079226892424),(1350,12550840474),(1351,226503757889568),(1352,136905506005085),(1353,8191075032088930558091),(1354,2028404384168011861222355525255174),(1356,986375739971518560),(1357,71939720181062681064751242),(1358,9150688575525389566132),(1359,9150422825756194070571),(1360,8966117537701803770003),(1361,1071985919098314891),(1362,71939757236704607076925582),(1363,1071985919098216587),(1364,132506923581610),(1365,120410080534685),(1366,8191345281055680061587),(1367,3481963),(1368,15839494325),(1369,1071960626908471438),(1370,1071952929991499918),(1371,9187559541273404022956),(1372,109411771653779054783848495),(1373,3416427),(1375,14764843069),(1376,132506990543049),(1377,134155184119995),(1378,1080959577744744497),(1379,869298093920878737),(1380,1094495120404332698),(1381,118211393175694),(1382,999917328870465671),(1383,68916963067816319242567830),(1384,1085496718115152076),(1385,1121521664494239879),(1386,8412683683694915084441),(1387,7084387452663326171179),(1388,564567761451555793583522513031),(1389,202864257794080),(1390,105565130129560),(1391,515043509754858294182025461899),(1392,66498041301227763498385548),(1393,869297544030929050),(1394,15839494205),(1395,8191268687422998823051),(1396,1878059875062857770),(1397,977398780709625990),(1398,29319845722916825407553568),(1399,12987016787981636993041),(1400,71939277553793147855814795),(1401,986376289995956366),(1402,8966117539351138853014),(1403,589330189051624734467613622470),(1404,9187568539678377894089),(1405,136905573990569),(1406,999917328870744214),(1407,786519),(1408,8154384215269987958920),(1409,15975290212992829071374),(1410,29319808829410534100279318),(1411,999919527894032538),(1412,10551929440923711389721),(1413,465499610504731267043820953632),(1414,130855911104678),(1415,70730351792736862400528588),(1416,136905574195416),(1417,1292583126337929242),(1418,118761685926095),(1419,34155733486843123370377230),(1420,1121528814340014256),(1421,1121528813333381296),(1423,104576031414278396255133725),(1424,1099010266179010764),(1425,29319845736439718850330655),(1426,1292586425275514912),(1427,29319698112917294823981070),(1428,846779546229530781),(1429,10551803340134145040406),(1430,118211594543254),(1431,8781650092566124912779),(1432,1562802403186245664),(1433,29319845736440270149648410),(1434,1071985919098839245),(1435,29319698112943136233275424),(1436,102815746965565),(1437,29319698112917294823981078),(1438,13577312604388730871887),(1439,129756131057852),(1440,12987052816778052313120),(1441,194068164771872),(1442,7121159369465101688971),(1443,8191340772507713495179),(1444,8966176068551625236614),(1445,1657439569421631592),(1446,999917878962176135),(1447,1508768004824694864),(1448,34155991763780352463994912),(1449,136905506963666),(1450,136905507045596),(1451,1562802403186180128),(1452,10551929453568162258970),(1453,130857454813353),(1454,136905171419305),(1455,127558517186767),(1456,73451025250241278253842632),(1457,8781695138458473447624),(1458,11584965138294637936671),(1459,16712081601),(1460,1558330689396105290),(1461,12765561280205473407007),(1462,8892402629995448893585),(1463,16175161566),(1464,29319845686895725909377038),(1465,240188175867049786649616834577),(1466,1099011912359174291),(1467,133606502260949),(1468,15772401871),(1469,71939794188743398680805580),(1470,9187573053174482428104),(1471,1071986469458690123),(1472,869297544366366874),(1473,136905372827856),(1474,8670969628123868012742),(1475,1076448282543308939),(1476,10551893412126692425745),(1477,616567590700018552472530526353),(1478,67103500276667713489895563),(1479,869289846577012881),(1480,1630433372470599754),(1481,22747106056726553382459073455638371157307031814175),(1482,119861331779735),(1483,86441553765684210439553055),(1484,133597307232307),(1485,1053937981860438159),(1486,1950111969327939609),(1487,999919524135018571),(1488,134156726722611),(1489,130855172120615),(1490,981886983818403975),(1491,34155069322960886986653713),(1492,129757137608891),(1493,999917328870326407),(1494,1121531012692148424),(1495,134156190711981),(1497,34156139369251542462447686),(1498,134155184070813),(1499,999917878962077719),(1500,75264487762133718606119112),(1501,8781442908838840983698),(1502,72846562340430665400041676),(1503,8191075032088662122631),(1504,8191345281055143190687),(1505,1657421977235554384),(1506,1085473625619144864),(1507,103916399558752),(1508,1818831),(1509,999920078253801499),(1510,8377184878184582828580199610146858),(1511,9187541523578440220872),(1512,8892402629447505019053),(1513,4169432579004432777248),(1514,132506923532469),(1515,544757697290793403921059741836),(1516,999917328870269063),(1517,8781713157805590683853),(1518,29319845722916825407553565),(1519,12765628834750780817487),(1520,100957333602311148436799560),(1521,1819520227202367528),(1522,972895731106177177),(1523,125359158263965),(1524,1062974869808316573),(1525,7600896314770914394139),(1526,133606435135689),(1527,16174997663),(1528,175934544551968),(1529,279806791223248859707182989344),(1530,1441205211435073561),(1531,999917878961135687),(1532,11142189231282564972561),(1533,106114684551325),(1534,73148203422957272563351750),(1535,132506319511753),(1536,15237280853301016084503),(1537,1121527164267323593),(1538,1085498367919333552),(1539,1017931727178678406),(1540,8892402627796627103889),(1541,1085497817626738888),(1542,194068164870176),(1544,3579082729848245288992),(1545,851282595832750218),(1546,1026942225773945031),(1547,846779546028187787),(1548,1925342),(1549,130857051955366),(1550,106115422830746),(1551,986391685037965469),(1552,29319845722916825340444701),(1553,1094504467058360499),(1554,999917878961684615),(1555,8929066403223441719442),(1556,1089973925570625682),(1557,29319845686869884500394006),(1558,133605830910133),(1559,8117409653533988569228),(1560,66497856896844568011686036),(1561,1058449279075721355),(1562,70729097265498520244568235),(1563,1058452027854921882),(1564,8929224050653963935945),(1565,999920078253408331),(1566,999917878961758343),(1567,134156593627341),(1568,34156139337730741036646417),(1569,1085481321462309009),(1570,1121521666105204940),(1571,1794255),(1572,8781695138458674839758),(1573,11678310534),(1574,70126036465887687812391086),(1575,129207381745837),(1576,136903963140277),(1577,15973703895),(1579,1089974476467503274),(1580,1121528813333119057),(1581,129207381631133),(1582,136904768684245),(1583,136905372819625),(1584,68916963058801972490772634),(1585,120960037912749),(1586,1121527164670066862),(1587,73450582456301171074187318),(1588,136905573990601),(1589,10604142622),(1590,8929206035155875651785),(1591,9150648031032437604531),(1592,95668787273871),(1593,999917328065019987),(1594,995415378108162204),(1595,106115422896298),(1596,1288114707726852110),(1597,10551929453568162258958),(1598,1026942225639629000),(1599,264946977058585738679398146062),(1600,869297543158374545),(1601,8966117539350199099539),(1602,1121528812796502221),(1603,968391031765778567),(1604,103916332540050),(1605,869298093987979421),(1607,1562766114872803342),(1608,1026942225236975816),(1609,19647258389713345988182033),(1610,1121528813534830766),(1611,12987052816778589241376),(1612,1089990971155439762),(1613,118761685901459),(1614,118211392790675),(1615,74962256325244460224684230),(1616,1094492920843780243),(1617,15973671119),(1618,63169953139549035506647062),(1620,34155991763778151360233489),(1621,8965964399367460831366),(1622,27808651491857247890653210),(1623,227808473021290068920909422617),(1624,16241639454),(1625,133605428265141),(1626,75264524673631866286899405),(1627,134153036505261),(1628,34155991763778153507848224),(1629,8191286701821508370577),(1630,12765561280206010277917),(1631,74962367014719950161510598),(1632,116009685147786),(1633,8191322730068435910791),(1634,6973711486325084610614),(1635,16644694215),(1636,716158662817660982),(1637,35737752051741),(1638,68916963067818518601416854),(1640,1094505567106973866),(1641,39549279508159773321316679840215187594),(1642,71939498950755776856178823),(1643,29689028780049),(1644,1058448728715903115),(1645,981843547941068854),(1646,4464548965583463874585),(1647,12482961466),(1648,130304678666394),(1649,29319808829428677921341469),(1650,1441187618846318624),(1651,122105197422654854925770786),(1652,102816485294234),(1653,98967590600758),(1654,120409073991837),(1655,29319808829438021958082586),(1656,133605831155925),(1657,102815746990234),(1658,8781442908838572466311),(1659,133606435135701),(1660,71939277553795349765021835),(1661,981904030141407378),(1662,999920078253801619),(1663,134155184021661),(1664,8892402596457726746766),(1665,1071984269831037097),(1666,71939277558301698171461791),(1667,4827792908710909820252891741536394),(1668,29319845736440270149992480),(1669,1094478076094881962),(1670,842260551895662646),(1671,71939757254718455763255434),(1672,981870484633411611),(1673,86865042743321),(1674,1094478076094660755),(1675,869298643206905910),(1676,14765400237),(1677,932325396946477110),(1678,1121529913046163637),(1679,96768768688297),(1680,103366643761299),(1681,8892402629995650326701),(1682,106114416058422),(1683,10551947455322220896270),(1684,5829873742162616893457),(1685,1414234190802927642),(1686,8412715217139449528474),(1687,1103503417291391130),(1688,8191327264457341853834),(1689,8191201148272062488730),(1691,8966144560948835467414),(1692,599230082440861471039386992786),(1693,7932816107058786025568),(1694,6936818041062713122950),(1695,68916963058805820916039834),(1696,1094498968359354514),(1697,1094498968963571890),(1698,1094498968963571893),(1699,8966135553749580988562),(1700,1089973925906169995),(1701,8781438389294415822982),(1702,1071980969417097350),(1703,11806208973588706598929),(1704,999886538719502471),(1705,8781668110812522594438),(1706,968376734960574611),(1707,1071976021816295590),(1708,7932816107608877383704),(1709,124259244040358),(1710,8191340745017036750987),(1711,8080520668986331078796),(1712,1026938926769209543),(1713,73753441118518285442474130),(1714,41376744876048026454915850629193924639),(1715,1098998170074448028),(1716,604188189753717385469403299995),(1717,6862837375892594237487),(1718,15369691343),(1719,1071984269093101734),(1720,9187577545776375799960),(1721,130857051480199),(1722,999917878962102422),(1723,72846562308900519803453616),(1724,999919527356768410),(1725,1094505567106998442),(1726,1121528814340161702),(1727,132505916514461),(1728,14631485530),(1729,12322934001327489499150),(1730,911186135677808726171221499951),(1731,5829873742164764401694),(1732,7600923336362504347663),(1733,8929021365024385925136),(1734,8929034874177625145458),(1735,71939498851661743459262606),(1736,1982551),(1737,96768768688270),(1738,1562793056464879630),(1739,71939498793112749145948328),(1740,97023233508805795637493792),(1741,846779545692659851),(1742,846779545893986443),(1743,8781496958631842013354),(1744,8781496958631842013357),(1745,4827679007647792551463010193096734),(1746,133055739748507),(1747,810742502202261534),(1748,864790096045736000),(1749,7084391984856363483200),(1750,102816283992218),(1751,136352328212647),(1752,16711909557),(1753,1094505567106941094),(1754,1094505567107219622),(1755,12550840490),(1756,589330187723269991831885389990),(1757,1080994218401956011),(1758,1089973926241869994),(1759,995415378779332754),(1761,8818597626656576594058),(1762,15369715868),(1763,1071985919098577069),(1764,129207784300717),(1765,8781492448434943377550),(1766,133056477839526),(1767,1080977169931051089),(1768,716157561896435770),(1769,9150566928848098377817),(1770,1818799),(1771,132505715417264),(1772,837755298839748666),(1773,1860030631871332366),(1774,72846562326908870193447056),(1775,12322906976431257542726),(1776,12322906976431257542670),(1777,8191322730618527391891),(1778,71032730812578761746538634),(1779,1121520566459293843),(1780,129208187142310),(1781,1098981675722186906),(1782,1089974476467290258),(1783,846779545893945483),(1784,8191201148272062488715),(1785,136905507045564),(1786,8966104026349072146571),(1787,648561780674912271),(1788,1099010266178748588),(1789,73753330280427306270163115),(1790,6899802946929194852494),(1791,1004388484850630684),(1792,67103352950441140932509842),(1793,132506722107568),(1794,1004399485672153223),(1795,1026935627428765867),(1796,8670969634721742692491),(1797,12987016787981905813536),(1798,589330187723269991831885406374),(1799,1071985366658310313),(1800,136905372598441),(1801,65289410570967669760229521),(1802,65289410719586457463455889),(1803,995415378645098652),(1804,8043492043707663343646),(1805,12765628834750780792858),(1806,1053944571010342955),(1807,136905372827824),(1808,136905372442797),(1809,8043694749126906568850),(1810,1117024664621293736),(1811,15772401839),(1812,136904834940982),(1813,132506788806686),(1814,1121502421631352862),(1815,129203220398110),(1817,71939461899624601726845095),(1818,1085473625149415478),(1819,1080977166776803382),(1820,869293696008462390),(1821,927828388281180175),(1822,121510732152860),(1823,716156463526002742),(1824,7600761199081552486428),(1825,119311374590104),(1826,71939831077705953421156518),(1827,130305752514731),(1828,15973703839),(1829,71939757268233653497479372),(1830,1071985919300157646),(1831,132507124932784),(1832,7084252339176946802713),(1833,9150666055327558205606),(1834,8191075032089131860107),(1835,71939794188743396533059756),(1836,927820695659610193),(1837,7637740263321761865758),(1838,4827778040735130712100415426609286),(1839,1116991675178483832),(1840,12765628834200420999194),(1841,13355924648408021327914),(1842,1049431082355728518),(1843,1085498366040080557),(1844,1085498367650693293),(1845,15237492540077366697998),(1846,8043708243427744768027),(1847,130304678707373),(1848,124258102853737),(1849,124806650757288),(1850,68915413320611904489603206),(1851,8929151952371149840465),(1852,72846562344931515442790544),(1853,1058449279075877039),(1854,1099011914909573335),(1855,8966117539351138852999),(1856,8191345281055143190685),(1857,1085463728873414798),(1858,129758144315562),(1859,851283145185804318),(1860,74962256307232807943757976),(1861,1044953322795352199),(1862,71939166783244619765596315),(1863,136904432951468),(1864,1094495120404078731),(1865,810742502202212376),(1867,73753441168057331587858579),(1868,1053941280395296874),(1869,846779546028318867),(1870,1026919682631098536),(1871,122609975640142),(1873,9187564047074604728488),(1874,981897975645864011),(1875,98967590600819),(1876,1089996466230231208),(1877,98967590600800),(1878,1121528813534429352),(1879,134156257861819),(1880,1121528813534380079),(1881,1121527162387898534),(1882,16242098262),(1883,8929151935873978343439),(1884,117657944973335),(1885,684626314707345437),(1886,711654509138894875),(1887,7896044219949998620695),(1888,100953939941839588544659470),(1889,79167052046361),(1891,564555065922452710034360025104),(1892,8043492070650799079567),(1894,264948488215770193770485899281),(1895,8966167083895043580058),(1896,279803768724178316658479456278),(1898,869298093987979409),(1899,98967926177888),(1900,8191075032088930541703),(1901,11806425149670160719904),(1902,1441187618913247257),(1903,927794302950825999),(1904,23878056036510077672480790),(1905,2398288416358994722833),(1906,8781438404139701903502),(1907,16242098231),(1908,16711983320),(1909,4624929188013632979045581614989468),(1910,8191327264458147258515),(1911,869298093786661009),(1912,8744693534779314937998),(1913,6936696433977169379421),(1914,7895918079570966880271),(1915,4503224818710384533219968612876374),(1916,8191201148272062488733),(1919,129207851728951),(1920,8966117539901095764115),(1921,98833855168052293745909794),(1922,8781582520977380950155),(1923,212947450041573385342862573574),(1924,10551893420373096783898),(1925,8191075032089131884683),(1926,8080624277619236724887),(1927,1121529913650045097),(1928,8892294512816187367510),(1929,8781492448434943303822),(1930,5903674262249740066958),(1931,8966135553199758000274),(1933,7896075754493575372886),(1934,16175055023),(1935,711652309847171095),(1936,10551893420373096783894),(1937,86441406191725022686732313),(1938,67405510582326512094281759),(1939,72846562308884574468677789),(1940,9187573047676253159636),(1941,75264598456086417005445273),(1943,56823682922941378252374048),(1944,864795044787617948),(1945,136905506652253),(1946,9187190153185897865246),(1948,8855419025868774957083),(1950,19647258443756541516685326),(1951,1071953480082866191),(1952,1950094375933706257),(1954,11584825526706189361181),(1955,8892357563211104788625),(1956,1744450650320982378149293051691014),(1957,8892402629997260775591),(1959,15369650290),(1961,4868253706496062682078940643065888),(1963,1121495274805731382),(1964,1121495274805731415),(1965,1589832795231215648),(1966,34155733486838174628306976),(1967,8412557569709464420506),(1968,29319808824921777947009053),(1969,72846451605912029679141008),(1971,12483239994),(1972,16644522042),(1973,37056591457125365709634786305992032287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568373,get4 s2568373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c130804101b1 0x1ec1dc8d150586 0x10fe1c8888307b2 0x15f4272861f08b5) (w 0xf741b185cb17ce 0x65c4f28041085e 0x3b9c1cc843f0336 0x10fe45e89230112)) (q (w 0x268a242c3910e7d 0x15c226ec96b0ece 0x1da4312873f0682 0x281a2aec6ed124e) (w 0x7cc1c485ad077a 0x3b9c2ae831b09ba 0x1420788bd087e 0x1dc44d1440f844a))) (q (q (w 0x15767ad85e0887f 0x3604418870d1059 0x174411286c71b22 0x157e02c808b081e) (w 0x15c61c88afb1105 0x36646f984c71de1 0x156c2b883db1346 0x20ec2db831b0aba)) (q (w 0x1da22b8c6ad123a 0x349a242c927090a 0x12142b8808909ba 0x247445e883b1dce) (w 0x1402c840f0abe 0x26e42e8808b044a 0x22ec363890a8117 0x78a045c08b081f)))) (q (q (q (w 0x339c1fc448580f6 0x1c00481ae8abf 0x338416286468ae3 0x1f3c77546258dda) (w 0x1c861ec8dee8e1b 0x3b1a04acc510129 0x2523aac00b0022 0x25ac3b383f5077a)) (q (w 0x8940b8859b03e2 0x1da64ec8d908ebb 0x1e461eb83db1ebd 0x1d9c4b58c7b118a) (w 0x1e6e11283bd07ea 0x1b1c5308c591191 0x1e6c2d6830f0636 0x26c11283990eba))) (q (q (w 0x22c25485db000a 0x8940f4879903d2 0x26e4002808b0952 0x4400781b68117) (w 0x1e661de82f08ebb 0x1e6e3768e731d45 0x20ae376834117a1 0x384a416c1891169)) (q (w 0x3e42e58be70afa 0x1ec1f5827f022a 0x210632d8bb8906f 0x36446c08f33130d) (w 0x5c4112804f07d6 0x75437148e58ba2 0x7562fd85f90e9e 0x17440f483990eb9))))) (q (q (q (q (w 0x7560ea839111ca 0x14443aec3610ed1 0x1ec0ee811b022a 0x1da62e8827d07d6) (w 0x3d62472c07d03bd 0x35940ea87690722 0x12120eac225009e 0x1b1c45d448587d6)) (q (w 0x13c02c81d50ed3 0x16943ae41d58116 0x3d623aec3910332 0xacc1c8875d090a) (w 0x75425485db0b8e 0x22c02781e900b2 0x129c07c8e2283ab 0xfac2e58c628567))) (q (q (w 0x4641f481e08ebb 0x7541128f2491df 0xf0c79e48ff8116 0x26c66f86c71062) (w 0x89400288ff0ed2 0x22e0ea808b009e 0x25620eac07301b1 0x22c4dc48ff953e)) (q (w 0x37c04485ac8117 0xbbc27682eb13da 0x21fc58886d70b62 0xe6435683631be6) (w 0xef41c886c51232 0x15ec112800500b2 0x24be04585d51176 0xf6c48b892b1be5)))) (q (q (q (w 0xe44356887f1622 0x1db448c8a770732 0x89449783f70d8a 0x22c2ea88bb0af6) (w 0x1fdc36284f29257 0xc3c18d8319122e 0x3ba400288bb1256 0x13ce04585d50af6)) (q (w 0x29943b383890e0d 0x894495c3f90e0f 0x71415a492f8136 0x173c112892f117e) (w 0x24da0e2c0050136 0xad677486c51716 0x22fc49a87fb8ff6 0x261e045857b0b9e))) (q (q (w 0x338431383910f35 0x266637686910d26 0x16c42308b6919c1 0xd8c6f989551bf2) (w 0x3d64ad80f50d5a 0x25ac3d58c590bc5 0x26861cc8094933f 0x3d44d085b1133d)) (q (w 0x26f63928a4f0d8a 0x27fe57d88ab19d5 0x27fc4d086d91c3d 0x15ec4de88c90722) (w 0x26842638106937b 0x293c4f480f51332 0xe2417f87410e8a 0xee415880050d8a)))))) (q (q (q (q (q (w 0x26661cc879a81eb 0x27fc3568365106e 0x23243f888310722 0x48c0b883b701ea) (w 0x26f40f981f11a4e 0x3d6002809b0af6 0x25ac0f881710f21 0xef41cc83f50ece)) (q (w 0x3ba4112898701ea 0xc6c187809b0af6 0x22c27981c50632 0x107207ac00500b2) (w 0x234c4af865f09c6 0x254c37686c509d6 0xc441ee81c5919a 0xc6c4ae8319100e))) (q (q (w 0x8940f4892f061e 0x1404585d51236 0x3d2207ac0f5119a 0x175450440218042) (w 0x13ac60588d289e7 0x1b0445f47918dda 0x3d4469c5cf106f 0x14f400249878116)) (q (w 0x1b0407a453d844a 0x232c27187909343 0x7a418887918d7a 0xc3c1de86c9044a) (w 0x1fc418d88c9118a 0x13cc29e83191342 0x14f600280f50116 0x8209ac7170269)))) (q (q (q (w 0x7c417e81870306 0x276c3b3896b1306 0xf743c8402187ee 0x231436481e90622) (w 0x1fc418783151192 0x21cc45c80210632 0x1b040a782250136 0x3d427989870a7a)) (q (w 0x1404585350b9e 0xc6c15a89348043 0x20f45c9892f061e 0x235411280050786) (w 0x3d62bd85cf1d3e 0x24bc18783190ff5 0x1407a8315126a 0x15ec2e78e9f044a))) (q (q (w 0x173c49c85cf117e 0x1b5c2768ef081eb 0xe643568df310fe 0xe4404486c51232) (w 0x1ab4455879a856b 0x137448c89170732 0xe4415a89b30d8a 0x22ec1128005077a)) (q (w 0xc466008a8e856b 0x8942b3870312ea 0x25b44d9453d8312 0x22ec2bd82b50a7a) (w 0x14468891b1ed6 0x1fa215ac5d5044a 0x8943f98b930786 0x23845c588de8a7b))))) (q (q (q (q (w 0x9b44aa47179dd2 0x16c4327899f1572 0x1c9455d83631be6 0x387c33089988f23) (w 0x1c5c5cb879112b6 0xc3c18d83190a7a 0x894002892f0d8a 0x14f62bd8391077a)) (q (w 0x3254675882b0505 0x27fc3568e290732 0x2e4c44083911192 0x14f445a8b97038e) (w 0x173c11281e90af6 0x22c01080f5056a 0x71e1de800500b2 0x6418781c512b9))) (q (q (w 0x2e5c1e1892f09ba 0x71c47188cd0a3a 0x173c112814f077a 0x8407a82b50136) (w 0x6600280590116 0x2e5a0e2c7170fe5 0xc640e281c792da 0x1449786c5061e)) (q (w 0x71c45a41c5844a 0xc542bd81c4838f 0x71611280050b9e 0x2a7c20e8d7b12b1) (w 0x1edc27584e30562 0x257c403851d0312 0x714471895312ba 0x24bc362830f0632)))) (q (q (q (w 0x1bb400c8315038e 0xad404d85cf044a 0x164045802101ea 0x1c242af4019800a) (w 0x1b0446188731172 0x25ac52787670f56 0x3d9c5cb83bf0e4a 0x3d6469822509e6)) (q (w 0x3d450486c1038d 0x142ea822511a6 0x7163768a5881eb 0x22c01080f50031) (w 0x8657f891e8033 0x5c4670408b8032 0x71e1a38c4281eb 0xc6449f8b8b0ff9))) (q (q (w 0xad649d830f0636 0x29941de8389140d 0x155218ac09b0b5a 0xad44a044e38862) (w 0xad636086c51286 0x1b5c279c61f17cd 0x1ab441f8bc7012a 0x250410b857b0732)) (q (w 0x1b0436283151286 0x235c2ea890f1276 0x22c46082b51182 0x192204ac019000a) (w 0x1d74162865b08fa 0xc562e785d50dda 0x147637682ad16b5 0x14f63768547193d))))))) (q (q (q (q (q (q (w 0x1f0a159c2b303c5 0x37cc49e864f1d4a 0x26c51e83a704da 0x23042e785d5121e) (w 0x23042488a3c874f 0xe9c1de8759127a 0x6242ea890f0136 0x25400285cf125a)) (q (w 0x2302045c0190116 0x1400c808b056a 0x17442ec885e8033 0x216c2e9890c8117) (w 0x13b436b408b8116 0x3cac3328ef10afa 0x28843568df31ac6 0x1bb468740959bfa))) (q (q (w 0x214c2e988be856b 0x8c411c87e8874f 0x64c04a89ed0923 0x358c79588ab19c2) (w 0x1ab42ec80591bfa 0x1661b185b11be6 0x80c1db8ce11e55 0x3b9c02ccdf300b2)) (q (w 0x2564dc8019141e 0x214c45e80591b21 0x1664dc8019012a 0x16404accdf009d) (w 0x1ec45f38d8680b3 0x193c2d888690c3e 0xe446d388ab0dae 0xe643568df306c6)))) (q (q (q (w 0x1b14511886b0af6 0x214c2ea885b10ca 0x1b1471742038bae 0x164c27c859089db) (w 0x179c574874089f3 0x19022afc28505f2 0x80c02c45ad8fa2 0x2db202cc019000a)) (q (w 0xeda101c6ed0caa 0xd6c3e7470986b6 0x18745bd888d0cae 0x10743768b610bd6) (w 0x80c3768e4f09d6 0x1c5e36389268407 0x39cc15a47599192 0x174c2ec8e9d001e))) (q (q (w 0x2c008877a8f23 0x1b1c375479b801e 0x26e41eb83db1eae 0x3a1a04ac059012a) (w 0x175c42a8a230732 0x16602c8019012a 0x3c00580110ef1 0x1bae1188838812b)) (q (w 0x395a3fdc3911331 0x20ae376864705c2 0x220635289f50d4d 0x234e352875b0d4d) (w 0x30142978be70b99 0x24be37686e30dce 0x1b1c6c88b8b0fe1 0x1b1c46486ed1c9e))))) (q (q (q (q (w 0xc6418d830f1372 0x1641d2804f000a 0x1fec71088aa930f 0x16b23fdcd910d5a) (w 0x18dc6f987e50c9e 0x220400e85e7077a 0x9b446382b708c2 0x21cc45c88bb0d5a)) (q (w 0x1b1c1d28d91074e 0x1fec46485d90d86 0x193c3d8401d8d8e 0x744dc43a78b62) (w 0x1641d2804f130e 0x645088019000a 0x18dc3e08684803b 0x21a42f38615099a))) (q (q (w 0xe4458888d30dae 0xadc23086ad1e6a 0x1b142bd886710d6 0xe944298a2309da) (w 0x173c42f85d510b6 0x1402c801d0bae 0x2cfc322401d8032 0x8202cc6ed1056)) (q (w 0x7400c88610bae 0x7661183b48033 0x18dc31882b10c9e 0x39ca276c5e70506) (w 0x29fc27683db0732 0x16b62f386310c9e 0x166376805916f5 0x28323d8c26d11ed)))) (q (q (q (w 0x723e0c0190bae 0x234a321c6430c7a 0x23dc3568df307b6 0x1f446c286c50c9e) (w 0x23d430a8d83148e 0x227c3768c9518ca 0xe446d488e7116e 0x2b5c31b47fb8732)) (q (w 0x360c3c48abb0b5a 0xa0c3568b1111ea 0x176c2bd87fb0bce 0x23cc476858708c2) (w 0x227c3e08d8911ce 0x173c50645ad8032 0x28e400c85ad11d6 0x175450645ad8032))) (q (q (w 0x1ec22d6c0190b5a 0x642d688b70d8a 0x1ec65a4859c8b5b 0x6600c85ad1471) (w 0x191441585990dcd 0x86441a45998dda 0x1f0615b8b648b5b 0x2e0a3fdc2191609)) (q (w 0x16dc58f489f8cbe 0xadc3e28b6a9157 0x61c23285948f8b 0x1662cc805888cb) (w 0x3a722ccc19b10f5 0x2666154898785be 0x1af436283971199 0x5dc0f8499f8032)))))) (q (q (q (q (q (w 0x26ce1a188789343 0x64360839712bd 0x1e924cfc99f1196 0x26f645582191606) (w 0x5e45d349db8136 0x4478b49ed88c2 0xf8473949ff8f9e 0xe5c4dc4a0787ca)) (q (w 0x283e00c85d71413 0xd430d868917d1 0x234c20183930bf6 0x1bb41c6824907ce) (w 0x29663608e5e946f 0x29646924a8b9c6a 0x297c54bc38d0726 0x1eda52fc01916ce))) (q (q (w 0x21e467582b702ee 0xffc6ee861d1d32 0xffe1de83e507c2 0x1a2437186b51515) (w 0x1bb41a2833f006a 0x385c348468996ce 0x1a2454b86610dce 0x173c4f18bff07fe)) (q (w 0x168c51189b9091a 0x1bb451b8a5f049a 0x2d9c507899f000a 0x297473946898032) (w 0x1ede1c9838d140e 0x99409c850d0aa9 0x11ec308806f0522 0x10442bc8427010e)))) (q (q (q (w 0x281c1ff82d10c3a 0x123412686ed07ca 0x26e42e787b70492 0x138a1ffc01916ce) (w 0x1aa41ae8265027e 0x11ec4c0806f0a06 0x1b8c25080870b9a 0x39cc16886b50dca)) (q (w 0x9242fa8345067e 0x21e2e787b7049a 0x1b9c348849b125d 0xffc0438a970cc2) (w 0x288c4dc85cf0362 0x92412685a30186 0x2d9c34485f50f6e 0x267c00280190dda))) (q (q (w 0x1ab454b4087941e 0x641f283e111a6 0x88c40142d1933e 0x1f442f186851446) (w 0xbf43a2898313d2 0xcf42d885a31b9e 0xa1414a800b1402 0xd472985fb0c2a)) (q (w 0xe4c1c68881061e 0x1bb41688403072e 0x283c4cf80050032 0x2c14a42d1810e) (w 0x349a1ffc6ed1ca6 0x24e223dc5b70ea2 0x173c23d84e3906e 0x168c51189b9091a))))) (q (q (q (q (w 0x9346e783970d13 0x2a5a41bc2110492 0x1a14401492f87ca 0x7b4394822314ee) (w 0x77430a817103ea 0x48c0ae815908b6 0x2f9c4c084270aaa 0x1a220f6c5b10eba)) (q (w 0x1a740f6848d0432 0x168c6e7803f0dc6 0x280419e82e905d6 0x24bc2018a97061e) (w 0x17d41cb8a231372 0x283c043883705a2 0x21e4cf80050032 0x7b610c82230fd1))) (q (q (w 0x7d613e83e11bf1 0xa5422c803102dd 0xd472986d50c52 0x31dc757811f0d3e) (w 0x280416f82eb15c6 0xe4c1c689dd178a 0xf4c3768403072e 0xcfc3e787de823f)) (q (w 0xb4619f84e9068a 0x27743308e790795 0xf4c51086ed05a2 0x107c34e855485a3) (w 0x291c31484b1006a 0x178c2e687ab0822 0x2ea475785b10d66 0x16c452644598dda)))) (q (q (q (w 0x1a7c35186e50aaa 0x33842b882951ca6 0x288437684590122 0x11ec41c409187a6) (w 0x176c0488e9f10b6 0x2442e789b88123 0xe340b5815b13ba 0xb446e783970726)) (q (w 0x92412682430b46 0x267c002811f0422 0x3c5a043c019010e 0x175c4ff40918f9e) (w 0xe0c353411f8ba6 0xadc4aa42d186ea 0x39cc08f437591be 0x1c342e78882823f))) (q (q (w 0x641cb8a3a88b3 0x1b9a043c0871182 0x1faa344c9e9020e 0x21520f6c1ed1a52) (w 0x237a36ac8d10136 0x17e441548379ad6 0x162497c7911ce6 0x36323dbc6530f6e)) (q (w 0x17e436d801111a6 0xf841f28a071056 0x5dc22e8ba691a7 0x27fe1588d2a933f) (w 0x3d8c0658c051c0d 0x93420085f51ce6 0x1bb432987b700b2 0x64043838d0726)))))))) (q (q (q (q (q (q (q (w 0x100c1f2892e8197 0xe341c980870486 0x3a9c46947b78032 0x93420188d387ca) (w 0x641c68393010e 0x1de44cf8012925f 0x44007879b0c9a 0x395c2fc8e9d0016)) (q (w 0x21e443f8da71ce6 0x17ac54e464d8dda 0x196c02c899f8dc6 0x100c10882490c9a) (w 0xe341c9808711a6 0x1edc00c83970196 0x17e41ff4059925e 0x1bb419e8e731cae))) (q (q (w 0x191c1fd899e87ff 0x1bb41a682eb05be 0xe4c1c6805907fe 0x32c00c8087072e) (w 0x32e36088e280b3 0xd361e882490805 0xe343c88e730831 0x3a721fdc6ed0ba6)) (q (w 0x39cc37682b50832 0x106632182b487ff 0x100c0d28c5706d2 0xfec1e78c37058a) (w 0xfee37682430ba6 0xda40cf841918ad 0xd344ee8c37058a 0xe341e986ed1866)))) (q (q (q (w 0xd3600c808700b2 0x313a20cc38d1381 0x277461b84190b36 0xe341fd83d3069a) (w 0xe4c02c8019010e 0x85441f40598032 0x1642ea8a08810f 0x1ad46fc40198032)) (q (w 0xf3c777405984fa 0xfee6c88eb4869b 0x1066411823711e9 0x190e112821f1029) (w 0x191e11282371015 0x2324326c6c112b9 0x1ede0c98a8c8f23 0x242469c6ed16b9))) (q (q (w 0x2212048c0111ce6 0x2216008800f0016 0x87c3f3833d1d25 0x864404492f8446) (w 0x8ac414499f843e 0x2524cfc99f1016 0x15bc48d40959296 0x1afc48549c1902e)) (q (w 0x6244714a0f9236 0x24c44424a379272 0x201c2b787e6910b 0x17842f189c1099e) (w 0x297619e8ed4949b 0x1fe252fce9d18ed 0x1d52545c819046a 0x8d43f447558ffe))))) (q (q (q (q (w 0x1e6a3ffcebb1012 0x297254ece930456 0x17544414ab987ca 0x2fac5844abd90fe) (w 0x13344b94ad7902e 0x25ce2f085e31382 0x270611182351015 0x27043f5821f0fcd)) (q (w 0x205c11588389383 0x26a64d4892695d3 0x2c0e411822b108d 0x2a74749822b1085) (w 0x78c298811c953b 0x1f3c51f453183ba 0x2c763048558960b 0x2e3a59fcc9f0aad))) (q (q (w 0x105c2c24b498496 0x2d86266895a96b7 0x2d9648c84cf1009 0x2cfa5b4c09b0c95) (w 0x27f259fc42b1ada 0x389458a8c391e1a 0x35b45af8c9f131e 0x16aa5b6ce530856)) (q (w 0x107c6394b8b892e 0x26c2668988971f 0x2e4e2fb860a9313 0x2ec63d584cf1bb5) (w 0x10ac58a852517f9 0x2fa6215855697a3 0x3006007800b1ce9 0x1f3a605c46116d1)))) (q (q (q (w 0x6244864c0f87ca 0x7cc0f7809b0daa 0x18144f185849847 0x30de2a985590892) (w 0x2eba621ccb71bf1 0x11242c24baf87ca 0x265a62ac5530ab2 0x2eda62cc42b0cee)) (q (w 0x376446a4c63884e 0x31ce75e83aa98cb 0x1e6a646c31d1951 0x1b0c42e479b9086) (w 0x208c2b189269087 0x329e04e8d5c992b 0x34da573c09d15cd 0x32a628481a714d6))) (q (q (w 0x12265bc6a30c1d 0x114e06c80df08a6 0x2012667c0670181 0xabc7324cdf9d6e) (w 0x339e05d8e5a855f 0x2592687c5cf1cfd 0x4f46ac496585e6 0x34ae2fb8ece9a53)) (q (w 0x1c82668c67119a1 0xe5c54b47218336 0x2a962e88aa4952f 0x13aa682c5d91a09) (w 0x8ec78a44eb8cd6 0x2e633d80b89a6b 0x329a6acc23d1e15 0x1c8418a4ca78ba6)))))) (q (q (q (q (q (w 0x24be4978642862b 0x274a62cc5d518b1 0x19e471949d38be2 0x358e1af8e969abb) (w 0x324a328c5f30ca1 0x8847714c938442 0x85610a89ec8443 0xfca4f6c5d517a1)) (q (w 0x175459f43f384fe 0x2f4613f8f26967f 0x2db2276c62b09d9 0x175c4f04b6d8baa) (w 0x2bca6b2c24313c3 0x19cc5524d6b847e 0x341633d8d04954b 0xfca0bfce4f02fd))) (q (q (w 0x86423d43f38682 0x2f461f58bd088f7 0x11126bdc4cf095d 0xbc69c44458826) (w 0xb9474e4d3997b2 0x297e3e78a5e9b0b 0xb4a677c18119dd 0x4ac5954d8785be)) (q (w 0xdd418e88009b1b 0x35644434375856e 0x29761e78a5c9b33 0x37064348213108d) (w 0x211a6ecccdf1375 0x377641188691b1a 0x7b43fe808710c1 0x249c6ee88de810f)))) (q (q (q (w 0x285e1f18a1683db 0x20fa6e0cdc11045 0x107c5db4ddd8426 0x37be1608308976f) (w 0x1e741d58ba11979 0x2e1c0da4cbd8eae 0xa945b64dfd8412 0x19dc5af8d5b167e)) (q (w 0x2db63028558967f 0x95a533ca670839 0x1c543a487390006 0x17cc078400384b6) (w 0xdb414c80030bde 0x1f041d682ff05b6 0x1d0c001c2b71376 0x1c9439489f71576))) (q (q (w 0xd3c3e042578312 0x17e43e786a684b7 0xa665d786e31ce6 0x216a1b6ce0d0609) (w 0x16dc49c45ef95ae 0x382c4f98e1a8e2b 0x6043a4c5b70e73 0x3af4688885e95af)) (q (w 0x381e0c08e1a975f 0x383604d8257172d 0x3a7270bc3e51ddd 0x2eec6fa4e23857a) (w 0x114a6face910612 0x215a712c30905c6 0x942717c6430c8e 0x38c607080dd00e6))))) (q (q (q (q (w 0x289a719c2350fe9 0x13346ef4e358482 0x20d40cb85989cb7 0x16666d588570432) (w 0x952374c64f0dd1 0x82404e806519e6 0xf7477c4cf3841e 0x6840c9877a9b57)) (q (w 0x39967ad85e49cbf 0x1b3434287011345 0x38cc40a4e758636 0x16b62d688569c67) (w 0x131273cc5b71c15 0x140c3544e7f8cf6 0x3a5612381dc9d0f 0x16b411882251051))) (q (q (w 0x239c112885a8b5b 0x3a7e2e385a89d2f 0x65c750c2250ec9 0x21ea751c5ad0b32) (w 0x11c06d4ea19d42 0xdde1bb81e49d6b 0x1df275bc7711db5 0x131275dc1a1034a)) (q (w 0x98c3f04ec58cda 0x12ee26f84ba9d8f 0x3b2e08181050d55 0x3b3e11c82370fcd) (w 0x16640d282311cbd 0x16b40cd8ea28b33 0x3b4e118877a9d47 0x124441a822f0fe9)))) (q (q (q (w 0x219411288f08923 0x11cc69f8146906b 0xc341538e22828f 0x1974742430d8616) (w 0x1454537465d858a 0x34e2432c009190e 0x2ec6a54a6f8012 0x1acc7434c878cf6)) (q (w 0x34fe03384c29a73 0x28566c78a15001d 0x1a325a5ca771695 0x16aa6a5c5f70bf2) (w 0x327a6c7c46f035a 0x9946ad4b939726 0x327e2158c9b1a62 0x16aa556c50b1559))) (q (q (w 0x183a667c679199e 0x1f943184e23850a 0x5ee78f817a9d0f 0x34ca771c33f1d39) (w 0x50c5df4eeb8352 0x3bbe6d28208977f 0x83a550c1411541 0x4ec3af4ef18292)) (q (w 0x97c03b8e529df7 0x35866b089609ca7 0x2b7657d8add0d4d 0x3bf6140827b0735) (w 0x22ec3f886391191 0x6840d287788c73 0x3c360d387769e17 0x155a4a5c94b0839))))))) (q (q (q (q (q (q (w 0x164278ac02f0056 0x25d43cf8f178312 0x3a9465788609e33 0x32be460893d103a) (w 0x38ae2308b6b1c55 0x219c40081891711 0x1eac396879d1c56 0x138c6578a4d0f6a)) (q (w 0x243476687f69c57 0x3b36487885b122a 0x270440e8ec310c1 0x3a5e74b890e9383) (w 0x3b0e49e822511e5 0x207278fc22511d5 0x1b044ac4f25843a 0x8e43fb4f27918e))) (q (q (w 0x217a795c90f11ce 0x3b0c4334f1f9e3e 0x3cb619483f89d87 0x25be76e812912dd) (w 0x1632725c5f51c95 0xadc39786371732 0x1f943ce875708c2 0x2ec65d885e29733)) (q (w 0x2c42799c4cf011e 0x8cc3fe4f358d62 0x386a119cecf103a 0xe1c001479f8f3e) (w 0xe1e78f892c8007 0x1d4626787511711 0x123edc49b0fb5 0xc3c1a483391d9a)))) (q (q (q (w 0x3b3e4448eaa9d9b 0xda624a83690fb5 0xd82533ca6b14cd 0x3fc4e64f1f8a1a) (w 0x30f62eb8c3c9e6f 0x3cee36b85ff0d49 0x179c382825b0d4d 0x118470d87c50f4a)) (q (w 0x4a4768425b8312 0xe3c78f47c5843e 0x12768c6a50d4e 0x3cec2a84f3d8136) (w 0x8945ab8b6a9e87 0x19227a6c4611e93 0x2f7c43342cf859e 0x2434266893497bf))) (q (q (w 0x285c1c98e729ea3 0x21827aac249071a 0x2daa7acc92d172e 0x3502598c2251662) (w 0x3c6442d4f5b9542 0x10a44d74f5f921a 0x12347038f26935f 0x1232703c79d09c6)) (q (w 0x3d8e51e8a390462 0x17d413d85f70069 0x3c9c56b8a3c9ecb 0x32b27b3c791091a) (w 0x3a9415b81810786 0x39927b5c93d107e 0x3d9c5054e659cea 0x3dbe6ea80049edb))))) (q (q (q (q (w 0x24d426689ef0636 0x3db4475883d125a 0x22642d88f631416 0x382c43787aa9ee3) (w 0x1e447938a3d08c2 0x209a7bac5b11ee7 0x4f450e8f778d82 0x17744b3841f0aae)) (q (w 0x21bc3d087ab0f16 0x133423082370b1a 0x1e4451c8f27147a 0x299c27b85b11eea) (w 0x138c50585cb0b92 0x2a3a437cf711132 0x123451c8e070786 0x20fc10b8860943b))) (q (q (w 0x3db42d6c5ad11da 0x24d41e18366951f 0x2434475883d125a 0x16c444c85ad151e) (w 0x3fc355436790de 0x2f9a547c5531a82 0x16c44898f5f18c6 0x2f7e78b8bde98c7)) (q (w 0x299c27b8f7318c5 0x318e2d885cb0b92 0x28f451182251471 0xd9c4378c631edb) (w 0x282a1b3c4e31132 0x13aa437c5b1143a 0x175c5114a1d8676 0x2ffc5c88ac09ee3)))) (q (q (q (w 0x131c5578d4b17ce 0x118470d8f490f42 0x6242d88a391e4e 0x29ac2a5860a9583) (w 0x17de37685f50bee 0x1bb451e8ac11ee1 0xfe47818be09583 0x1eac3b88a4719ca)) (q (w 0x11842668e0b0f6a 0x218c426886710d2 0x218e2eb853510ae 0x28e479384cd1e99) (w 0x2b044318b918f22 0x16c42fb8be7086a 0xd9c4378a0b147a 0x45409c816e90c7))) (q (q (w 0x28745c88a2290df 0x38bc5f380190bae 0x26fc2d68a3d106a 0x175c2d888631d2e) (w 0x30121b3c4e306ce 0xd9a41ac6530cd2 0x278c2e648639832 0x2b0620685eb0942)) (q (w 0x21a25c8c41118e9 0x1a9a602c85b099a 0x17ac36c8c1b1b5e 0x392c2e4841d081a) (w 0x218c56085cb0dda 0x1ad4739436786ce 0x31d636c888090c7 0x24b44768f6b1edd)))))) (q (q (q (q (q (w 0xdec09e839a9a97 0x34e42ff8d670aae 0x2bec36b89cd147e 0x21a2781caa10d5a) (w 0x3c64414886715ae 0x217c6888c2a9e9b 0x3d7c0718dcf1e9a 0x155c091815d02b6)) (q (w 0xe6c4e68a3f0bfe 0x128c1bd83ed05ce 0x148c2e68d670936 0x18647a184f70a1a) (w 0x1ab436b8d4b15f6 0xe941b38f030b62 0xd9c1d28f030b5a 0x1ab436b8ee909e6))) (q (q (w 0x38cc476415d86ce 0x30640ae4d118466 0x153479b89d882bb 0x273c18280189a97) (w 0xdec1f6839b05ce 0x17fc2aa85231ace 0x220637688810c02 0x1b5a719cf3b0aa9)) (q (w 0x352c3568afb1102 0x1b5c77484f3074a 0x5760ae83670d5a 0x3c9c505825b1445) (w 0x18147ad425b89c6 0x1ffc7b943678aa2 0x2b7c2718a0b147a 0x18141328557027a)))) (q (q (q (w 0x128c1f083610d4e 0x148c2e68d670936 0xe942d88c3d06ce 0x96a1b3c6ef1542) (w 0x22641b38f6f0b62 0x100a12dcb9102ba 0x310c6458c630422 0x57444c825b07ce)) (q (w 0x4f4138425b89c6 0x3d9c27143679bfa 0x282c1b3821109e7 0x96c35a86dd074a) (w 0x5743778aa11132 0x123410c8a2286cf 0x138c51e8a0b1ee6 0xd9e1b388990b62))) (q (q (w 0x82422681cf02dd 0x8fc138813d15aa 0x360a226cbe70b96 0x1e442308dd51e7a) (w 0x1e2c51e8f271446 0x282c2718bdf0f42 0x13dc34e844d17fe 0x1acc0ae85b114ce)) (q (w 0x2f9c2e586b50dba 0x96e12d85fb06ce 0xd9e5ef8189191d 0x306c2ab80311a99) (w 0x113633885eb084e 0xa6236ecac104b5 0xa66140827b0bf6 0xf9c14c844d0839))))) (q (q (q (q (w 0x389c36e85cb0b92 0x1a3a12dc15d04b6 0x15542ff86091c8a 0x34e41b9836101fe) (w 0xce43ed85cd109e 0x276c51146dd8dda 0x28f4793848d1416 0x1456fc4e313b7)) (q (w 0xe942eb86dd18c7 0x21c00c8e2a8dbb 0x1a341a48ecd0672 0x173424d84a10fb6) (w 0x5742d886dd0a46 0x2b0412d85d70dda 0x288c10c8f668dbb 0x138c51e848d1416))) (q (q (w 0x175c36e8ac1191f 0x2f7c50546dd84b6 0x1aa43d584f70f3a 0x1ad41b98caf149a) (w 0x365c108824b0492 0x393c5e8840306a6 0x175c37685b10672 0x57436e83e704b6)) (q (w 0x1b643544353874a 0x51414a80ff0536 0x109c2aa86110062 0x642eb86ed0c36) (w 0x2f465358be7149b 0x62404d800306cd 0x2abc7938a230f82 0x1e943d08a130e0a)))) (q (q (q (w 0x2f4427b8a0b17be 0x1a542d88353000a 0x1b7412d85d702ba 0x2b1c4e0400389c6) (w 0xd9e4b983538422 0xd9c1248a19152d 0x11845b5879d0f56 0x28f47938a0b1446)) (q (w 0x39ac3d5436787ce 0x3c9c6e785a31416 0x8441258caf12e6 0xd9c002801904e2) (w 0xc27183e700b2 0x1b7412d85d70b62 0xcfc431400382ba 0x20d45bd86e3068a))) (q (q (w 0x17ac63a425b8ca6 0xe00183a5081a 0x172c725825b17cd 0x92c563425b87ce) (w 0x15446a5855486cf 0x187c2ff841d0a46 0x3b445038df30942 0x1ab477486d715f6)) (q (w 0xe1d2815d0006 0x1eaa0aec6eb11cd 0x3d8c50585e11c0e 0xc3c2af86108dbb) (w 0x5fc22a844917fe 0x11847b2896917ce 0x3c9c505866b056e 0x392c568455f800a))))))))) (q (q (q (q (q (q (q (q (w 0xc6c67146eb8cd2 0x20d6479884512aa 0x156c2d886dd1479 0x18da36ecac10006) (w 0x1cd437a825d04b2 0x7c3c1818d0316 0x259c5f08e1b080a 0x1eac523879d0fca)) (q (w 0x11842668b170bba 0x62e7938a0b0f22 0x16c429a8585086a 0x636294855b0d2a) (w 0x29ac12ccf1f0d4d 0x260414085f50bf6 0x226400183a5031a 0x63651e86dd0b96))) (q (q (w 0x9762948bed0b09 0x9744c085f90819 0x1b742e58003031a 0xfe451c418d89c6) (w 0x29ac4b4817f061e 0x1bb434a85350316 0x17843da8771086a 0x260451e855b1c5e)) (q (w 0x29ac36e8be70b96 0xc0c685d70a82 0x1b745f38bed0b62 0xc0c6854114d6) (w 0x2fb45f3418d89c6 0x6419c817e84bb 0x16140c688990dda 0x14a42e6849b1722)))) (q (q (q (w 0x2db4765417f8006 0x1bbc6fe82090a1a 0x144ed8243027a 0x323a206c3a51baa) (w 0x16140bf840d0bae 0x63400185291722 0xc78e855e82ff 0xce42af440d82fe)) (q (w 0x2f9c20686ed14e6 0x5fc0c683e71442 0x1a540c5440d8006 0x28845f38435081a) (w 0x16c429a817f07ce 0x28f40c680030ab6 0x9720c5cac102ff 0x5fc0c583e70532))) (q (q (w 0x5fe271818d0006 0xd3c35485411ba9 0xadc38280050756 0x60470d8cad0f4a) (w 0x243c49e883f1d4a 0x126c5c1418b8d5a 0x5fc29485cd0942 0x39b41d6418d8006)) (q (w 0x1ed43d587051732 0x133420c425d856e 0x17842ee815d0533 0x103612e883482bb) (w 0x3af46398ba10b21 0x1eac3ce87b50e0a 0x5742068f6e8abf 0x62c2bd855b031a))))) (q (q (q (q (w 0x1ab42948d67077a 0x6362d8800302fe 0x175c2af8b8302b9 0x126c2bd855b031a) (w 0xef40c585cd0942 0x5fc35685291ace 0x17820aec5b10006 0x63648a8ae904ba)) (q (w 0x97442281811979 0x1334581425d8f56 0x9740c685e10bba 0x150474786a4831b) (w 0xf940c680051baa 0x16c40c5815d16ce 0x359c1de857b0ab6 0xc0bf86ad0a52))) (q (q (w 0x17845ce87b482bb 0xef42ad85b111d6 0x8ac35685291ace 0x24b42bd881b107a) (w 0x62e001817f02ba 0x7d41f283951109 0x359c0ae818b16ce 0x5fc35680030a52)) (q (w 0x23c45ce87a482bb 0x11841de83e70b1a 0x251c40f8a2109ee 0x24ec498891314d6) (w 0x15ec2d8815d17ce 0x576001817f0aee 0x62e18d823715d9 0x23c20c6cac102b9)))) (q (q (q (w 0xef41f380050316 0x207c510894b0cea 0x2f9c375893b1c96 0x15dc0ae818d0b96) (w 0x156c294817f0af6 0x1d9a001c5b10006 0x3cca0aec08f1bb6 0xaf43e7417f88c2)) (q (w 0x133c5b9418b86b6 0x9767768e00831b 0xeda206cc171955 0x33d20c5c3b90316) (w 0x5fc3fa46dd8526 0x7c2375c8e711e6 0x27143f047358f3e 0x1cc03d82d28f3f))) (q (q (w 0x20d63998420903f 0x218e0c985d71505 0x22161e8823f1df1 0x23c66a680311835) (w 0x3c9c3c884610c95 0x24c626689549227 0x251e33c828f1d65 0x19e421882930c25)) (q (w 0x65c13083b49297 0x103660b840d138a 0x27121abc67906ad 0x281e1da83b90336) (w 0x245c40b82370ab9 0x24c22aec90f11ce 0x24c625984b108c2 0x1baa541c2a30c21)))))) (q (q (q (q (q (w 0x3a375c5e3140a 0x4a47904a058e42 0x23244348823155f 0x636111818c95a3) (w 0x367a5b5c5d71109 0x2db61fa830f077a 0x28d625084951469 0xe6a5b9c2371eb9)) (q (w 0x148c29787a715f6 0xda633483688a5f 0x234442a86d51379 0x1ed41de8b9c9733) (w 0x15ec2f08d671026 0x8c42d8855b0a52 0x22025cec8d71066 0x3d740028dd51a96))) (q (q (w 0x2bec36b8b1111be 0x16c44198231173a 0x220635688cf11ae 0x2f9c5cecc4518d1) (w 0x1ab44408ba18b96 0xc46888db1ed2 0x2f460018f689103 0x2f7e36b85fd1da1)) (q (w 0x91470b89b301bd 0x2c5c2ef84a30112 0x2f7c2ad8c4512d2 0x37540028b990dde) (w 0x237423088db0b62 0x1ab40fa88d111aa 0xc4198b6711be 0x22ac10c8b568bbf)))) (q (q (q (w 0x20cc2ef85d710aa 0x133446e88d50b62 0xc4688b6711be 0x22045e886ad1742) (w 0xe00188d711b6 0x2f42226cbed0899 0x2992001c00304da 0x220604685df8652)) (q (w 0x1f6c4e28d390b99 0x3a0c19d86dd058e 0x634044880711b7 0x288c23088b3137a) (w 0x3c9c4ed848d0d82 0x2fbc33585b1147a 0x2712459ca0b0006 0x22cc27149b38aca))) (q (q (w 0x342409e8b8e9167 0x156c2948585166e 0x3d8c7b98461099a 0x138c51e8f270f22) (w 0x2e442d885d71416 0x1b0449c49db9166 0x382c4f988aa96af 0x3c9c3c8848d1446)) (q (w 0x16b45058b57147a 0x22ce2d888b313b6 0x26c3f888db1135 0x214c4de818d0112) (w 0x20c42d8866b17de 0x236e45f84611182 0x175c4edcdd51135 0x2c7c1fc88530636))))) (q (q (q (q (w 0x1ed43d587710f3a 0x8c446d88c91c16 0x20c446088c7116e 0x16c445988bf1176) (w 0x2db41fc48b38006 0x211c118893e91b7 0x22ce56088b296af 0x260c22a8e2305f1)) (q (w 0x1a8434f876714ce 0x36ec56286e307f2 0xee41db823d0562 0x109c1ee81931a66) (w 0x2572533cdd5000a 0x226451d86c11eba 0x375400285b10766 0x133473a8b688767))) (q (q (w 0x226453388c910a6 0x233446088c708c2 0x141d988bf1176 0x2f9c2e485cb1baa) (w 0x22cc00183dd1442 0xecc713844c8767 0xc1ee8a2117ce 0x89443643b39166)) (q (w 0x894429444d9286 0x113436085c99182 0xf741d982111df2 0xece51c88b30006) (w 0x2c15e84f10039 0x3a2c30d862300b2 0x288420682931296 0x1cb43e4401d87ba)))) (q (q (q (w 0x209c04d84ed1396 0x3c9c3608a2308c2 0x175c5ff8a3d09c6 0x1ed43968ad08c37) (w 0x186c51d89731eba 0x1f94276461b8bae 0x23242f08bff0f56 0x20447ae84610ade)) (q (w 0x22fc46688c1118e 0x1400c8a0b0c36 0x28845f383dd003a 0xc45983b307ba) (w 0x3c9443044ed8b62 0x13b400e80190c8e 0xecc5108be70bae 0x13b6459800307ba))) (q (q (w 0x25fc616862307fd 0x30cc18a84270bd6 0xecc5108be709da 0x28e4459800307ba) (w 0xf4c1d18df88767 0x8447b984e289db 0x1acc35a858504e2 0xf4c2d88a0b09da)) (q (w 0x32dc63b461b9132 0xb7c314843117b2 0xc044ee839304e6 0x359451384031be2) (w 0xf4c44c861b0486 0x1456f80030766 0x186e5608b911baa 0x51422a8acd0c1d))))))) (q (q (q (q (q (q (w 0x1a7c3508c3704ba 0x9c40e48d15076e 0x1bbc1e984ed0d6a 0x281a12ec899084e) (w 0x26bc20189dd05be 0x2dac2e5825d0492 0x186c1e98a2117ce 0x1bbc33880030766)) (q (w 0x26c70c886684bb 0x28f230dc4b1095a 0x186c52387ab0bc6 0x107c18580051416) (w 0x302430884c701ae 0xd6c3e7861d0546 0x10043ed85cd1a72 0x28842d88211049e))) (q (q (w 0x13a206bc3d30746 0x35c20182710672 0x175c37683d30746 0x12c40f88c0481af) (w 0x107c1db808902e2 0xa8c30889c5061a 0x1b741d08e89058e 0x84451083371b3e)) (q (w 0x291c63183d304e2 0x25cc3da87ab0e5a 0x9c451e8211049e 0x16c406b80591416) (w 0x1bb400183b307a6 0x277206bc25d0bae 0xf4c19c861b9b42 0xcac19884588c47)))) (q (q (q (w 0x6431180590c36 0xf4c510853501ae 0x175c37680030766 0x7412e40d784ba) (w 0xf4c51080d717ce 0x375a30dc0030766 0x3abc5268d85068a 0x30741ad869f0d46)) (q (w 0xf4c51081c903b2 0x2f14274462397fe 0xd1477144e984e2 0x186c31184e88fb7) (w 0x288406b8be704ba 0x13a600183b307a6 0x109c29e88f10aa9 0x1a8434f801d0dda))) (q (q (w 0x164276827103b2 0x35c5f3825d09d2 0xc1d983d31442 0x6450b89dc803b) (w 0xc06b801d0492 0x3aba00ec25d0766 0x7202cc69f0c7e 0xcc43e740d79582)) (q (w 0xb2463b8d9f06b6 0x1d82274c3d31442 0x7641388c2d0c7e 0xda0ecc3d318ee) (w 0x15042a6845b054a 0x1645bd86d90d4a 0x92c60e803f0186 0x9c421480430392))))) (q (q (q (q (w 0x7641ad89c50f9e 0x28845f385cb0bae 0x13a41e98c3304b6 0x1bb400e80d7062a) (w 0x6400183b304ba 0x7406b831509d2 0xecc001825d0dda 0x1ff410a8860803b)) (q (w 0x24b441f893d127e 0x166294852e8087 0x274061c0a300ed 0x39cc1a582ab01ba) (w 0x83c67980c281af 0x1a946b487cf172a 0x9546b880d7147e 0x359c1ed83d71dfa))) (q (q (w 0x1bac47540c38d5a 0x25943ff8dcf15da 0x8cc0ae8a7c83b3 0x24fc3fe8e591d4a) (w 0x15740ec893d11da 0x17f406b86d70ab6 0x82206bc0050d5a 0x1a946b48add172a)) (q (w 0x358c44c80c301ae 0xef46ea85b10dde 0x1ab46b383db07ae 0x1642e684a30936) (w 0x10a061c01d0006 0xaac2ae80e303b2 0x1ab457d855b0696 0x3a4a021c251000a)))) (q (q (q (w 0x2f1c04a887f16e6 0x10c1ed83d71b52 0x126c25180c31706 0x17341de86df07b6) (w 0xc2d880591ace 0x3754002801d0d5a 0x35e7398b048187 0x3d0c2918d6707b6)) (q (w 0x15ec7748afb0722 0x7435680030186 0x151c4a380428187 0x128c22c8b8315f6) (w 0x1b7c1eb83db0936 0x1646b385cd077a 0x175c35685b10a6a 0xbac6cf40439b8a))) (q (q (w 0x1c341ed82bd1be6 0x15ec1c8801915f6 0x1bb42eb8dc50086 0x7435680030186) (w 0x19a4313868c8087 0x10e560804280b3 0x38cc2eb85710289 0x34846b385231e86)) (q (w 0xe3c1cb8d85183a 0x28842508c4515f6 0xc02183d31d5e 0x2e72021c01d0d5a) (w 0x172c35683dd1442 0x10c1ee8a2117ce 0x1632001c003003a 0x154a00ec4611b2a)))))) (q (q (q (q (q (w 0x1b144af40439dde 0x1af446640c38d82 0x120aec0c31196 0x766044808f0612) (w 0x214a12ac74f115d 0xda0bdceb902f6 0x11843e1404b8096 0x9763578afa84b7)) (q (w 0x20ca1d9c6c71021 0x235446888dd18fe 0xe541c78d9688b3 0x13a677a87f88947) (w 0x3342297c08d03e5 0xc746ec453d8592 0x19dc4ad88b112ae 0x32433586790ce2))) (q (q (w 0x27a42f189408a83 0xc7410886850fae 0x5e428089368a9b 0x13942708c2b083a) (w 0x155c0a280a7098e 0x4a44a78b151936 0x10ac2ea88251962 0x119c4fe44e59dce)) (q (w 0x31143fd84e1126e 0x30c4a784e50ab6 0x209465881291dce 0x1736629893689cb) (w 0x14615867902f2 0x139448c87c5099a 0x32c442488250252 0x914125824d1282)))) (q (q (q (w 0x3752272c2111dce 0x37a44ab461b8b9e 0x1a0c30a82850c5e 0x153417e862385f6) (w 0x3b9c30d88b1063a 0x18fe44c895a8a9b 0x12bc258841f0a9a 0x327a2a6cee70b9e)) (q (w 0x175427080a1188a 0x29ba36fcacb13fa 0x2b6437046eb8056 0xa0c31e8c4513da) (w 0xc426186130926 0x253c57c88650056 0x3b9c21586770baa 0x34c46ad463d8186))) (q (q (w 0x119c2398c450506 0x18f421585d5129e 0x11ce77380c3000e 0x32c440281290bbd) (w 0xa0c6a68d05015a 0x11a4044823712b6 0x31644ca8825190a 0x15cc2bd8c451282)) (q (w 0x10ac33b80c3129e 0x364a2efc4731dce 0x34f4470463d861e 0x1cb41fb8975077a) (w 0x18f434287d90ee2 0x19c03685570246 0x2d7c30a8d4d00d6 0x2c444ad89370506))))) (q (q (q (q (w 0x2bdc26380c313da 0x105c2398c9f08ee 0x10ac2ea85df17fa 0x212231ec6771dce) (w 0x18f4108821703be 0x11cc64f806100d6 0x30c57c894f1922 0x10ac2ea8bfd0a4e)) (q (w 0x18f677385df162a 0xc24108830f17a5 0x131c31e886b0e6e 0x105c588895b15ee) (w 0x1b40618bfd13da 0x10ac6a6806b00ce 0xa0c5af86150cee 0x11cc2ef8c9f08ee))) (q (q (w 0x327c23a8ee70baa 0x11cc77385d50bbe 0x11a41418de68bbf 0x253c3bb8c9f188a) (w 0xe3c50a463d8baa 0x19c1418d4d06ae 0x177c47b863d08ee 0x19dc061894f08e6)) (q (w 0x2cb2239cee70856 0x15cc2bd8515028a 0x105c58884f488ef 0x28423b8bfd13da) (w 0x1754003800d0162 0x11cc56589fd0856 0x11de77380c315f2 0x177e2ea8f15193d)))) (q (q (q (w 0xc7465c8ba305f9 0x272c43580bb1162 0x26b43da8a130e5a 0x13844ad8805046a) (w 0x31144a084bb104a 0x253c2ad85730af6 0x10ac33b85d50186 0x2b2c04489fd098e)) (q (w 0x29b231ecee708e6 0x2c3418e8223050a 0x12ec0a3895b1282 0x301c65885010506) (w 0x18c23b88051162 0x48c36f8cf90162 0x2c542ab8f150bbe 0x27f456580890c7a))) (q (q (w 0x175433b842b08e6 0x51e77380c3129e 0x11ce18d87071345 0x250223bc3970185) (w 0x26c239863d844a 0x19ac4ad81471232 0x11dc47b86791162 0x41461e87768dbf)) (q (w 0x4f45f28b870412 0x3b9c2bd86df10d6 0x1e3a36fc6ed0186 0x23dc20f84b1087e) (w 0x90c2ab8e7719be 0x51c48c813d0482 0x1bb40618ee70af6 0x19e4458866b12b6)))))))) (q (q (q (q (q (q (w 0x23da21fc6df0422 0x256c061839708e6 0x26c36f82110cd6 0x51c48c843f1962) (w 0x11ca21fc6791162 0x1cb479044738136 0x1d1c34283890fb2 0x26c4028e77063a)) (q (w 0x250236fc1471232 0x16dc2e64707899a 0x25b41888b2a8b9b 0x23844248a6302ee) (w 0x109c28085e88623 0x24dc2e785570aa6 0x3b9c2bd894f1362 0xaf41dc45e98186))) (q (q (w 0x5c42f488e107b2 0x51c48c808d1712 0x121c28d82888bd3 0x12bc4c285e30872) (w 0x25ac3c587ab0962 0x32c404685e90e52 0x8ec4a0880516ca 0x1b04483894d048e)) (q (w 0x53c0a389190d8e 0x17a6108847711ee 0xc44386c2bd1b79 0x3aa423b88f70e6f) (w 0x1d1e4a780c30732 0xc3c53182bd03b1 0x291c1fc83f50962 0x178c3da87ab0ee2)))) (q (q (q (w 0x250420f84cf0b9a 0x175c1208557100a 0x17a4424874710d6 0xe440ad81611d52) (w 0x10fc0a38919129e 0xe64108847711ee 0x5860618ee70af6 0x133c2588f410f1d)) (q (w 0x201466f8941083e 0x175c09e82410aae 0x3b9c2bd81471232 0x84423b88f70186) (w 0x387c187892a8bd3 0xdfc1418ea90cae 0x11cc4ad8b111d5a 0x22c42f48cb10136))) (q (q (w 0x24644a7839902c2 0x30c773857b028e 0x586108847711ee 0x1ed22f4cbb70961) (w 0x1cc0ef4657905e 0x300c60c82828e8f 0x1d86773843f0186 0x11f47a489c916c1)) (q (w 0xc5474288e108ba 0x6449b8b910582 0x1b6475487610b9e 0xa0c36b8cb10722) (w 0x109c601861f15aa 0x51c48c894f0822 0xe6423b88f7087e 0x3b9c061857b1282))))) (q (q (q (q (w 0x1cdc754447d8b62 0x175c00c83911962 0xe6423b88f7129e 0x10a36ccee70186) (w 0x1b646ea4043827a 0x1cde4a7847d17ce 0x30c2bd81610085 0x11f45f386d91dce)) (q (w 0x194c0fe4043929e 0x1cd44ad847b12ae 0x32c40bc84730136 0x212439b88b10086) (w 0x11f450d8be7126e 0x51c48c894f0b62 0x30c4a0847711ee 0x199471086e68087))) (q (q (w 0x1ae435b8ea9083a 0x7f6061894f1622 0x3aa41f583db0621 0x253c37386e10706) (w 0x10c23b88f70623 0x210223ec0c30732 0x10c0fe847d0cca 0x15ec1cc83911d52)) (q (w 0x7f64a780c31dce 0x300c141865b0621 0x11dc47b843f03fa 0xe641c88ea90086) (w 0x10e4a780c31dce 0x82408280630eed 0x30f409e8be5041a 0x10c43581fd8bae)))) (q (q (q (w 0x5840618ee70af6 0x15ec0b081fc8087 0x32c20b0c0c31dce 0x23dc02181610c7a) (w 0x1adc588404388ee 0x1274622841d02c3 0x13ac0fece1f0d26 0x20143358619061e)) (q (w 0x26c110895b14ca 0x3b9c061894f08e6 0x87409481471232 0x7f2188c043104a) (w 0x253c30c8a1d0676 0x1433c8ee70186 0x21220feccb10622 0xef408581bb03ca))) (q (q (w 0x1dc438e8edd02a6 0x179424f81710f6a 0x156c62289691676 0x4a477380c3129e) (w 0x42e0218825043a 0x1bec01e810f02a1 0x15b43bf870b0dfa 0x261404980970ad2)) (q (w 0x25ac38c89e91396 0x4a43b3876b0ede 0x6ee19384cd043a 0x10fe2b4856d0efd) (w 0x25c1b780e91529 0x1c744e581530126 0x2cec2f287b50e5a 0xa0c5ae44778252)))))) (q (q (q (q (w 0x1d7462b8ea90592 0xefc1e388e11092 0x11dc21f86fd06d6 0xc9c0dd8edd077a) (w 0x241c4a6894f0642 0x209410e80c31126 0xc4400286790086 0x51c48c8941099a)) (q (w 0x60c2de43c78906 0x15b421f81730df6 0x7bc70589850ad2 0x1d9c3b7896b13d2) (w 0x29941fc8093012e 0x241c4a68483078e 0x209410e81291126 0x24644a084cd0086))) (q (q (w 0xa5c5f14173828e 0x15b41e3c39b0ee6 0x26141bf848f0ad2 0x27a436b86831c16) (w 0x1db43b7861514ee 0x8741f783f917a6 0xd5c754447d899a 0x315c16482bd0506)) (q (w 0xef41b583bf11c2 0x6ec21f8edd0dfa 0x11f418880051126 0x3b9c4a78173188a) (w 0x246402188251282 0x241c06186c1028e 0x109c5d641bb929a 0x253c622894715f6)))) (q (q (q (w 0x2cf22decee70186 0x291c53b8be10912 0x122626687ab0f5e 0x121c2478b4f17c1) (w 0x1efc30b84891c16 0x2382244c4cd0f0a 0x16f41df8ea90e1a 0xdac18880051dba)) (q (w 0x87419384890dfa 0x311423e88930d8e 0x25044ad8ee7129e 0x51c48c8043104a) (w 0x253448380c30d82 0xf4074815086d7 0x7bc04980970df6 0x1dac4b587191396))) (q (w 0x1224385836b0ece 0x1b1c449856d0376 0x11f4193821d0252 0x3b9c4a78173188a) (w 0x246402188251282 0x241c06186c1028e 0x1ec95b129a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094496220117393614),(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,14966702233),(14,32342160285473544417697806),(16,1753184),(26,1071984269831028904),(28,381132868086438622483239765877504878977034),(29,58337054090517623562469515),(30,599235518769559435712091381776),(31,131955422773392),(33,133051175551031),(37,4056972195766900522854823616430215),(39,14362820694),(41,14765490357),(42,67103278983292823385874518),(44,9187564045975697359017),(47,6494024117452704669832),(59,92918531571846),(63,7564029863616033464461),(65,842268249483878554),(66,435806883542358030672054009992),(67,86871888756769),(69,122601586933790),(72,73450656238788712510881960),(74,1080962878159519856),(83,999913480378261639),(92,932341341542989959),(94,4827763193918320733557128191672454),(97,16644980791),(98,117658348617879),(101,136351924568119),(107,9187573048773214306472),(120,13355929156955920621615),(121,5903674260600472125494),(122,130304678666267),(123,127242468005662085500534803),(124,8117414157133615882380),(131,1585388571379499040),(133,4908880453231334467040869869871135),(139,64383048328715367900954771),(143,73450656261288018413158559),(154,118477903405421912725274630),(155,963817603619627037),(163,133054799429687),(164,117657945956491),(165,1085485721589465289),(174,2031858),(176,136905372664021),(185,599224940668745894097869594640),(186,1012654900665982928595003260938),(189,117658348617751),(190,1121528809910419486),(191,264948488252807814148411097105),(197,73450656103665879947215002),(198,3579082724901046706193),(216,981886983952629915),(217,7822338331537795268742),(226,1085490119501545617),(227,132505044066449),(234,53198639728292136364368008),(236,8781442906083953877007),(245,1292559484488859662),(246,5801363422547628973613459480379424),(250,1099010266178789557),(254,73148904128977056442097719),(257,40380189014580523814341855242523902097),(266,34156102417216046910119953),(272,292759816382890001),(281,83572547919905),(297,136353804320784),(298,9187573055922724569288),(299,5821333838919109726230351664373774),(300,73753441132043929946374324),(301,267427390608980068933149515790),(302,1121529912375287977),(303,91819019944070),(304,94018043199622),(305,98416089710726),(306,124804368777350),(310,16712098027),(311,14905419600110310195234),(312,9150454358654194024600),(313,95117554827398),(314,99515601338502),(321,16242262243),(323,73451025250231382111993990),(324,2434136767347830231678982132613144),(325,999917329071677587),(326,8781442908838773792903),(330,95668787273862),(332,72542633411202530060918817),(333,132506990420137),(343,128103306305670),(345,321263112565330333312722423503567937839244),(346,71032730835103358228185226),(348,163425616307353245215308726278),(349,10994736874783114616842),(359,589330793994077818007768629386),(360,133605830926517),(361,1053937981860438154),(362,1053944578930204810),(384,11879637135),(390,71939498824640145560748174),(392,8928737577770762493983),(394,8670974135570443640989),(421,1080969475564880044),(422,869297544030847121),(425,7121289985399704453153),(427,136904365695145),(432,102266662445202),(433,136905506914492),(434,133052988022930),(435,869298093920854161),(436,1085496717645291693),(438,71939720181063231424790694),(440,15643361425051380760596),(442,594281947880267333963476230187),(443,66497856869826268782346380),(451,981890282486972449),(463,16644571288),(465,16644415640),(467,586850375942205011821372760096),(472,136905507037410),(473,10201260056),(480,9187442425142567075926),(483,31905123108936681841978384022866821186),(485,132505916629165),(504,1085492868750647441),(505,9187564047073665196177),(509,1982678),(511,581899224122280501407271682186),(516,282280555275775397087943393298),(518,8965964399368870273158),(519,14362984526),(524,8855301930079440609313),(528,1468220762355195910),(530,136904365957321),(537,8781668110263102259334),(543,123314123386405014953541657),(546,117112015798416),(549,1094502817254269129),(550,1116979577060073505),(551,132506923507913),(553,435805674616520401644369838214),(555,134704738697353),(556,38884340952089902338576044580126580750),(561,2028466290842674116885172300431366),(562,12765628834200420605963),(569,34155069282441135797829663),(571,74837745166360240231197640265446318445907575461634073),(573,3579078221848289452046),(574,22747027918355237771871393130407761393592945598489),(578,8117346603139205382289),(582,16644276252),(584,864776900026572833),(593,75264413948116581597175980),(605,596759038434535576228230414534),(606,936862535504150670),(607,1085495067438088337),(622,1292595219824762912),(623,1085492868750647503),(625,16644784218),(626,599221315625425135269046878263),(628,7895918111459421577231),(629,132504641470609),(630,74962403908207545475883160),(632,1067475718978773158),(633,614090803668783591082493960224),(636,57491443542417847953778846112267059206),(639,12470512451469814947858),(649,73148203431966121018425546),(654,15168430249),(663,10551893412126692392977),(664,465519862336850895076083253388),(670,1094503915624816815),(672,11142923423029683249169),(673,10551785325185745502233),(678,33618262294160234562361899536484043220471603404814),(686,594273485620927007385346228271),(687,7160294778276284340555670570369083),(688,136353804386393),(690,1071953480082833547),(691,1059696320886729280101571313679),(696,981871590655615111),(702,1121521666105114777),(703,16617053865335653605904364094353457167),(709,1067475172176052429),(711,240188176272891670371462545434),(716,58035339139943329654644769),(718,1071985919098724522),(721,927828394320977935),(726,105563720744993),(736,1026942225773822109),(740,86865781112865),(742,73148793705200749374054429),(751,972895730904719498),(756,827011049595584393299989028878),(758,130305953980587),(759,5801279234161443803774831741747232),(763,133606032531671),(779,1621361843598065704),(781,14698602671),(785,33617905400561977127617733348758174577654118014990),(786,8670987650767372263578),(788,1117024664621220008),(793,74962256311732560085754027),(796,111230030769521959713120310),(797,34156139369260888915304480),(799,133055806062704),(800,111225344855148633803726895),(801,864774697848676383),(803,711652310518341665),(805,34155733468823776722681870),(806,136355548889143),(808,32947139713123221101887532),(811,194076486410272),(814,1058458625931436205),(819,1080994218401956012),(835,136905037152437),(836,15828369368115457949728),(861,1117027414004367540),(874,7600896314764337471503),(878,1071953480082661511),(879,4908699685273573723696596567457823),(884,134155184078957),(885,8929224050653896237191),(888,14351864145614343323654),(889,71939277558301695017074823),(890,14499438098204019736582),(891,9187442425142030172246),(892,14942159955973048975366),(893,15089733908562725388294),(894,123616834470152191827386402),(895,3449143),(896,3023169),(897,3514655),(898,3547451),(899,1089933789570408527),(900,1094478076094881946),(903,3350797),(904,3481873),(905,3514641),(906,9150566911255912357917),(907,131955757547575),(908,3449113),(909,3514649),(910,3547417),(911,3416349),(912,102815948316811),(913,3023135),(917,16644751456),(918,3547423),(919,11585037196439035723823),(920,14499591248083033849922),(921,3187015),(924,279806791223253364956077490202),(925,8412701704141543784598),(927,8892294512816187121750),(929,3481903),(931,66496823744058005491163275),(932,279806791223248854756226211866),(933,133601266843678),(934,132506923630800),(935,1876188),(936,29319845682366284873023505),(938,810742502202146832),(939,3383611),(940,16107880560),(941,116010960453811),(942,13758734493),(943,932333094467453063),(945,3350845),(946,711649014735487006),(948,13825138766),(952,3547457),(953,14942313105852063088706),(954,2028448957264014187361744988487686),(955,1089951383434608754),(956,1080944184179867760),(957,702641815480746012),(958,1116972981198831736),(959,15052993570294320398402),(960,1053922586415644778),(963,3023183),(965,3481935),(966,2974031),(968,16644964464),(969,8634058129426297249996),(970,133606502392010),(972,8707655931444491026493),(973,810742502202245148),(974,3383643),(975,73450877460084016599351430),(977,117570471175457090184601610),(979,1121529911972421813),(980,3579064710499651502097),(984,601710798849949524908637053062),(985,2842959),(987,102816485204125),(992,94904624852840169098043423),(994,279803768724178321057532600345),(997,1058448728514674830),(999,1026919683100868776),(1001,134156593750236),(1002,1441187618846146589),(1005,8892357570357997478059),(1006,963853893275631759),(1007,8633923006042299809964),(1008,8633918497494601515146),(1009,1053958323832209555),(1010,3383659),(1014,34156139261156903793066016),(1015,16376365229),(1021,3579078226246335963158),(1023,702645114417979425),(1030,684627416971264024),(1031,1661881594719895584),(1039,8633859946850014077069),(1045,71335294344913888814252206),(1046,837719562094108699),(1050,1751947538879537158),(1051,8855274904080005603375),(1057,117658348314654),(1063,133605831188693),(1064,136905372188702),(1068,16376365237),(1073,968376734893449369),(1079,65289927079803932852248712),(1080,986391685037899935),(1082,80273610948662),(1084,837768498281513018),(1085,864771402066083904),(1087,927840490828922958),(1088,34155069282428490340286481),(1089,963869287847886934),(1090,999905232698990749),(1091,80273610948704),(1092,106115020226720),(1094,133605831123122),(1096,24181431311140196295327758),(1098,23879015370781403396653070),(1100,1974494),(1102,9187568544076625797321),(1103,136905372598477),(1104,9187573048775831920855),(1107,53199119357155448965939336),(1108,62871706577752443885592712),(1109,104576031436796394391986205),(1110,1121528264315543731),(1129,136904366088361),(1133,96722847061618768717815840),(1138,66498483964537087903039633),(1143,8117382631936224346265),(1151,9150639005139001606187),(1161,5030631863650210773352926176083982),(1172,199565722910752),(1173,19647073926784454924427278),(1175,54408192786748712834834463),(1176,827016490425324027076103684110),(1187,136902486646953),(1189,124259243778183),(1200,1094495120471548102),(1201,1639370194860736556),(1202,1080969473349263407),(1203,12322934001327489499206),(1204,125359158403281),(1205,3383583),(1206,157784281153568),(1207,19647258425742143007178777),(1208,1445681871819456526),(1209,871584749913088801011032358944),(1210,10551947470165694996502),(1211,238048629882912),(1212,157784281055264),(1213,837722313356206107),(1214,1117012018828288152),(1215,133606435258566),(1216,1026940026482163865),(1217,3383599),(1218,12986944725439260139551),(1219,1026919682966642856),(1220,279803768576604364068803043350),(1221,136125575894832257351907518491613175422997),(1222,9003105606939157643476),(1223,74962256325244460224544966),(1224,8966117539901095993546),(1225,8781623074816718921863),(1226,1026940026280878283),(1227,589328375662890811123247399054),(1228,1049464069583937707),(1229,1026937277300465809),(1230,8412670174545636294795),(1231,711654513232846881),(1232,10551803340134145040398),(1233,1441214007527989280),(1234,8855419025868775497821),(1235,14206428078128464511811598),(1236,136355549724784),(1237,14315123807345938333762),(1239,68916963040788673559994503),(1240,10551947470165694996494),(1241,601710797078850408706309668998),(1242,711652314142883979),(1243,2031703),(1244,2031830),(1245,11142315338119512449038),(1246,32342344752912628957028366),(1247,105563720646689),(1248,86871620321313),(1249,226503757791264),(1250,1094477525801844870),(1251,999917328803635350),(1253,10551974489564368805902),(1254,12483715218),(1255,16375980203),(1256,19647258443765338347929626),(1257,36271648728982117673140258),(1258,8117436675131752792204),(1259,1026938926433222798),(1260,136905506832562),(1261,14898610222),(1263,1121530463808848073),(1264,968361891486441614),(1265,133605831139541),(1266,963850593868234838),(1267,1099003668102447292),(1268,3514721),(1269,2892097),(1271,29319845686888028321480733),(1272,24181431311148993462222862),(1273,2892123),(1274,14161494195),(1275,3416379),(1276,136905506914413),(1277,6862904954082770862138),(1278,118211460325578),(1279,1414234198319259674),(1280,120959232483488),(1281,120410416455834),(1282,8412557569709195894923),(1284,14362878105),(1285,16644685902),(1286,14362869824),(1287,136353804828750),(1288,14362591262),(1289,3547439),(1291,869290946961080477),(1292,106114617548960),(1293,125359158419656),(1295,136353804435486),(1296,1876156),(1297,16644292638),(1298,8191075032089131950227),(1299,8191196629828960985235),(1300,16309330098),(1301,106115422896282),(1302,103366643826827),(1303,2892079),(1304,1589797059895279630),(1305,8191142586083341156491),(1306,1058467422225785007),(1307,9150566947541339070491),(1308,16644571200),(1310,2031712),(1311,136905506963634),(1312,133606502391978),(1313,19647258394225192422604814),(1314,986406526632845459),(1315,3383631),(1316,2892111),(1317,29319698112943135964528654),(1319,3416411),(1320,136905507012824),(1321,2744607),(1322,24181431293125797785845777),(1323,1121524414682103894),(1324,1116991675178483767),(1325,132504440135849),(1326,869297544030838929),(1327,8412584595156056244392),(1328,29319661219454985995280398),(1329,8929061886975671803965),(1330,2398292919958622093326),(1332,981870487116439579),(1333,16309330130),(1336,8412526041763226640530),(1337,1085498366644265136),(1338,594283158134581366046397169806),(1339,3481969),(1340,131955691233424),(1341,999913480378237063),(1342,1441187618040840209),(1343,136905036882101),(1344,8191070527389791625366),(1345,130857454583977),(1346,70730351788228314701971594),(1347,8080642281020750913695),(1348,7969930299079226892424),(1349,7895891089862395871265),(1350,12550840474),(1351,73450582469827918042906810),(1352,136905506005085),(1353,8191075032088930558091),(1354,2028404384168011861222355525255174),(1355,12953419929),(1356,986375739971518560),(1357,71939720181062681064751242),(1358,54408008319310178454085665),(1359,9150422825756194070571),(1360,8966117537701803843731),(1361,1071985919098314891),(1362,1058466322848465038),(1363,1071985919098216587),(1364,132506923581610),(1365,120410080534685),(1366,8191345281056015605907),(1367,86441110935733452277014553),(1368,15839494325),(1369,1071960626908471438),(1370,1071952929991499918),(1371,9187559541273404022956),(1372,106114483216529),(1373,3416427),(1374,8228058599376661692494),(1375,14764843069),(1377,134155184119995),(1379,869298093920878737),(1380,1094495120404332698),(1381,118211393175694),(1382,999917328870465671),(1383,68916963067816319242567830),(1384,708174243850270131006313193504),(1385,1121521664494239879),(1386,8412683683694915084441),(1387,279806791223248854758038175773),(1389,202864257794080),(1392,66498041301227763498385548),(1393,869297544030929050),(1394,15839494205),(1395,8191268687422998847627),(1396,7600761203479598972961),(1397,977398780709625990),(1398,29319845722916825407553568),(1399,12987016787981636993041),(1400,71939277553793147855814795),(1401,986376289995956366),(1402,8966117539351138853014),(1403,589330189051624734467613622470),(1405,136905573990569),(1406,999917328870744214),(1407,786519),(1408,8154384215269987958920),(1409,8855139800492855271457),(1411,999919527894032538),(1412,10551929440923711389721),(1413,465499610504731267043820953632),(1414,130855911104678),(1415,70730351792736862400528588),(1416,136905574195416),(1417,1292583126337929242),(1418,118761685926095),(1419,34155733486843123370377230),(1420,1121528814340014256),(1421,1121528813333381296),(1422,8375821726793006899350),(1423,104576031414278396255133725),(1424,1099010266179010764),(1425,29319845736439718850330655),(1426,1292586425275514912),(1427,29319698112917294823981070),(1428,846779546229530781),(1429,10551803340134145040406),(1430,118211594543254),(1431,8781650092566124912779),(1432,240188176272918688670088126495),(1433,29319845736440270149648410),(1434,1071985919098839245),(1435,29319698112943136233275424),(1436,102815746965565),(1437,29319698112917294823981078),(1438,13577312604388730871887),(1439,9150675063626324959439),(1440,12987052816778052313120),(1441,194068164771872),(1442,7121159369465101688971),(1443,8191340772507713495179),(1444,106114483200145),(1445,1914144748181749864),(1446,999917878962176135),(1448,34155991763780352463994912),(1449,136905506963666),(1450,136905507045596),(1451,1080949679992610849),(1452,10551929453568162258970),(1453,1117012018358452376),(1454,136905171419305),(1455,127558517186767),(1457,8781695138458473447624),(1458,8929151952371149709393),(1459,16712081601),(1460,279803768576604378913216659487),(1463,16175161566),(1464,29319845686895725909377038),(1465,34155733486838174628306969),(1466,1099011912359174291),(1467,133606502260949),(1468,15772401871),(1469,71939794188743398680805580),(1470,9187573053174482428104),(1471,1071986469458690123),(1472,869297544366366874),(1473,136905372827856),(1474,8670969628123868012742),(1477,8744756611016581292186),(1478,67103500276667713489895563),(1480,121510666248348),(1481,9150666055327558607046),(1483,86441553765684210439553055),(1485,1053937981860438159),(1487,999919524135018571),(1490,981886983818403975),(1491,34155069322960886986653713),(1492,129757137608891),(1493,999917328870326407),(1495,981871590654828571),(1496,240188175867049786649616719886),(1497,34156139369251542462447686),(1498,134155184070813),(1499,999917878961037335),(1500,75264487762133718606119112),(1501,8781442908838840983698),(1502,72846562340430665400041676),(1503,8191322730618527293575),(1504,8191345281055143190687),(1505,1657421977235554384),(1506,1085473625619144864),(1508,1818831),(1509,999920078253801499),(1510,8377184878184582828580199610146858),(1511,9187541523578440220872),(1513,4169432579004432777248),(1514,132506923532469),(1515,544757697290793403921059741836),(1516,999917328870269063),(1517,8781713157805590683853),(1518,29319845722916825407553565),(1520,100957333602311148436799560),(1523,125359158263965),(1524,999917878962151574),(1525,7600896314770914394139),(1526,133606435135689),(1528,175934544551968),(1529,279806791223248859707182989344),(1530,1441205211435073561),(1531,999917878961135687),(1532,11142189231282564972561),(1533,106114684551325),(1534,73148203422957272563351750),(1535,132506319511753),(1536,1026919682631073959),(1537,1121527164267323593),(1538,8855364983771751915550),(1539,1017931727178678406),(1540,8892402627796627103889),(1541,2292177233700854658721241505202207),(1542,194068164870176),(1543,8412584596255567929512),(1544,3579082729848245288992),(1545,851282595832750218),(1546,1026942225773945031),(1548,1925342),(1549,130857051955366),(1550,106115422830746),(1551,986391685037965469),(1552,29319845722916825340444701),(1553,5801308950768048777592174132060182),(1554,999917878961684615),(1555,8929066403223441719442),(1556,1089973925570625682),(1557,29319845686869884500394006),(1559,8117409653533988569228),(1560,66497856896844568011686036),(1562,70729097265498520244568235),(1563,614091710547633789634365030550),(1564,8929224050653963935945),(1565,999920078253408331),(1566,118761685508231),(1567,134156593627341),(1568,34156139337730741036646417),(1569,1099010266178748593),(1570,1121521666105204940),(1571,1794255),(1572,8781695138458674839758),(1573,11678310534),(1574,70126036465887687812391086),(1575,129207381745837),(1576,136903963140277),(1577,15973703895),(1578,74961592138866218084008086),(1579,1089974476467503274),(1580,8412692696942423695502),(1581,129207381631133),(1582,136904768684245),(1583,136905372819625),(1584,68916963058801972490772634),(1586,981886983817895994),(1587,73450582456301171074187318),(1589,10604142622),(1590,8929206035155875651785),(1591,9150648031032437604531),(1592,95668787273871),(1595,106115422896298),(1596,1288114707726852110),(1597,10551929453568162258958),(1598,1026942225639629000),(1599,264946977058585738679398146062),(1600,869297543158374545),(1601,8966117539350199099539),(1602,1121528812796502221),(1603,7637740263871517638790),(1604,103916332540050),(1605,869298093987979421),(1606,34155991763778151293124625),(1609,2398346971400487747601),(1610,8855401009271242760281),(1611,12987052816778589241376),(1612,1089990971155439762),(1614,118211392790675),(1615,8191327264457945596038),(1616,1094492920843780243),(1617,15973671119),(1618,63169953139549035506647062),(1619,986376289995858059),(1620,8966104026349407748235),(1624,16241639454),(1625,133605428265141),(1626,75264524673631866286899405),(1629,8191286701821508370577),(1631,74962367014719950161510598),(1632,116009685147786),(1633,8191322730068435910791),(1634,6973711486325084610614),(1635,16644694215),(1636,716158662817660982),(1637,35737752051741),(1638,68916963067818518601416854),(1639,4848045607149192620700532959469702),(1640,133606435012778),(1641,39549279508159773321316679840215187594),(1642,71939498950755776856178823),(1643,29689028780049),(1644,1058448728715903115),(1645,981843547941068854),(1646,4464548965583463874585),(1647,8929151952371149299727),(1648,130304678666394),(1649,29319808829428677921341469),(1650,1441187618846318624),(1651,932341339932188702),(1652,102816485294234),(1653,98967590600758),(1654,120409073991837),(1655,29319808829438023770046493),(1656,133605831155925),(1659,133606435135701),(1660,71939277553795349765021835),(1661,981904030141407378),(1662,999920078253801619),(1663,134155184021661),(1664,8892402596457726746766),(1665,1071984269831037097),(1667,4827792908710909820252891741536394),(1668,29319845736440270149992480),(1669,1094478076094881962),(1670,842260551895662646),(1671,1094495120471548039),(1672,105563317993505),(1673,86865042743321),(1674,1094478076094660755),(1675,869298643206905910),(1676,14765400237),(1677,932325396946477110),(1678,1121529913046163637),(1679,96768768688297),(1680,103366643761299),(1681,8892402629995650326701),(1682,106114416058422),(1683,10551947455322220896270),(1684,968361341193633816),(1685,1094502817254269082),(1686,8412715217139449528474),(1687,1103503417291391130),(1688,8191327264457341853834),(1690,716158662683549838),(1691,8966144560948835467414),(1692,133605092925618),(1693,7932816107058786025568),(1694,6936818041062713122950),(1695,71939277558301698507194507),(1696,1094498968359354514),(1697,1094498968963571890),(1698,1094498968963571893),(1699,8966135553749580988562),(1700,1089973925906169995),(1702,1071980969417097350),(1703,11806208973588706598929),(1704,999886538719502471),(1705,8781668110812522594438),(1706,968376734960574611),(1707,1071976021816295590),(1708,999886538987937931),(1709,124259244040358),(1710,8375632554165831827623),(1711,8080520668986331078796),(1712,73450656243293413999018188),(1713,9003105611335123452051),(1714,968380033428299918),(1715,1098998170074448028),(1717,986394431937814670),(1718,15369691343),(1719,1071984269093101734),(1721,130857051480199),(1722,999917878962102422),(1723,72846562308900519803453616),(1724,999919527356768410),(1725,12322861933837510909966),(1726,1121528814340161702),(1727,132505916514461),(1728,14631485530),(1729,12322934001327489499150),(1730,1067478468093370536),(1731,1053939631262097546),(1732,7600923336362504347663),(1733,8929021365024385925136),(1734,86441406101644783734988825),(1735,8191345281055344517259),(1736,1982551),(1738,1562793056464879630),(1739,71939498793112749145948328),(1740,67101249760372774411485280),(1741,846779545692659851),(1742,846779545893986443),(1743,8781496958631842013354),(1744,8781496958631842013357),(1745,4827679007647792551463010193096734),(1746,133055739748507),(1747,810742502202261534),(1749,999901932352168093),(1750,102816283992218),(1751,136352328212647),(1752,16711909557),(1753,1094505567106941094),(1754,1094505567107219622),(1755,12550840490),(1756,589330187723269991831885389990),(1758,1089973926241869994),(1759,995415378779332754),(1760,8855148809893817745441),(1761,8818597626656576594058),(1763,1071985919098577069),(1764,129207784300717),(1765,8781492448434943377550),(1766,133056477839526),(1767,1080977169931051089),(1768,716157561896435770),(1769,9150566928848098377817),(1770,1818799),(1771,132505715417264),(1774,702614320642777113),(1775,12322906976431257542726),(1776,12322906976431257542670),(1777,8191322730618527391891),(1778,71032730812578761746538634),(1781,1098981675722186906),(1782,1089974476467290258),(1783,8781708621766947348622),(1785,136905507045564),(1786,601710798259604159010306146443),(1787,648561780674912271),(1788,1099010266178748588),(1789,73753330280427306270163115),(1791,1004388484850630684),(1792,67103352950441140932509842),(1793,132506722107568),(1794,1004399485672153223),(1796,8670969634721742692491),(1797,12987016787981905813536),(1798,2312459641490674747247342876098591),(1799,1071985366658310313),(1800,136905372598441),(1801,65289410570967669760229521),(1802,65289410719586457463455889),(1803,106114483224721),(1805,12765628834750780792858),(1806,1053944571010342955),(1807,136905372827824),(1808,136905372442797),(1810,39548103012022795903290971965470392454),(1811,15772401839),(1812,136904834940982),(1814,1121502421631352862),(1815,864778000075071521),(1816,4219216619733198953004432920502408),(1818,8191196629278802469009),(1819,1080977166776803382),(1820,869293696008462390),(1821,927828388281180175),(1822,121510732152860),(1823,716156463526002742),(1824,7600761199081552486428),(1825,119311374590104),(1826,71939831077705953421156518),(1827,130305752514731),(1828,15973703839),(1830,1071985919300157646),(1832,7084252339176946802713),(1833,74962256325243355343700102),(1834,8191075032089131860107),(1835,71939794188743396533059756),(1836,927820695659610193),(1837,100949475383920686996774982),(1838,4827778040735130712100415426609286),(1839,6899798441129537486876),(1840,12765628834200420999194),(1841,13355924648408021327914),(1842,36574175444396339576037408),(1843,1085498366040080557),(1844,1085498367650693293),(1847,130304678707373),(1848,124258102853737),(1849,124806650757288),(1851,8929151952371149840465),(1852,106389641527147222668673053),(1853,1058449279075877039),(1854,1099011914909573335),(1855,8191286724913870004366),(1856,8191345281055143190685),(1858,129758144315562),(1859,1860046026913366090),(1860,74962256307232807943757976),(1861,1044953322795352199),(1862,71939166783244619765596315),(1863,136904432951468),(1864,1094495120404078731),(1865,810742502202212376),(1866,56825306493165181198278796),(1867,927847086958428193),(1868,1053941280395296874),(1869,846779546028318867),(1870,1026919682631098536),(1871,999919527893639322),(1872,58034269170230913495998497),(1873,58035339135439730027274273),(1874,981897975645864011),(1875,98967590600819),(1876,1089996466230231208),(1877,98967590600800),(1878,1121528813534429352),(1880,1121528813534380079),(1882,62871558931738411075223692),(1883,15975389310328519385120),(1885,9150427321111833264248),(1887,7896044219949998620695),(1888,100953939941839588544659470),(1889,1053947876525031457),(1890,8892330556458291216526),(1891,70729060313450381449445510),(1892,8043492070650799079567),(1893,133605830647955),(1895,7121235940555579719776),(1897,47153494035810483368894497),(1898,869298093987979409),(1899,98967926177888),(1900,8191075032088930541703),(1901,11806425149670160719904),(1902,1441187618913247257),(1903,927794302950825999),(1904,23878056036510077672480790),(1906,8781438404139701903502),(1907,16242098231),(1908,16711983320),(1909,8191340760412078735519),(1912,67103278911232480233242763),(1913,6936696433977169379421),(1915,4503224818710384533219968612876374),(1916,8191201148272062488733),(1917,932333094467477639),(1918,15369502872),(1919,129207851728951),(1920,8966117539901095764115),(1922,8781582520977380950155),(1923,212947450041573385342862573574),(1924,10551893420373096783898),(1925,8855279415932480438384),(1926,73148092476746912555384946),(1927,1121529913650045097),(1928,8892294512816187367510),(1929,8781492448434943303822),(1930,999917878961627271),(1931,12765561280206010277919),(1932,27808651527885493341773846),(1933,7896075754493575372886),(1934,16175055023),(1935,8966086009753687195827),(1936,10551893420373096783894),(1937,86441406191725022686732313),(1939,16644915306),(1940,9187573047676253159636),(1941,927847086018904097),(1942,1441214007527866385),(1943,56823682922941378252374048),(1944,864795044787617948),(1945,29319845682389375690997777),(1946,1121529914053034165),(1947,12483715223),(1948,8855419025868774957083),(1949,9187577560621595115719),(1951,1071953480082866191),(1954,11584825526706189361181),(1955,8892357563211104788625),(1956,240188176272882659873069162527),(1957,8892402629997260775591),(1959,15369650290),(1960,8855419053355559501905),(1961,4868253706496062682078940643065888),(1962,1022423230030520473),(1963,1121495274805731382),(1964,708167594758010030823435526176),(1966,34155733486838174628306976),(1968,29319808824921777947009053),(1972,16644522042),(1974,136352328040481),(1975,1818670),(1979,136349642842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc3da87711db9 0xc84193803d0bca 0x13340b98c4508fa 0x253c06481fd12b6) (w 0x30c4498907129a 0x51c48c86c11dce 0x25040218825043a 0xdfc1cd403d9962)) (q (w 0x107c588894702a3 0x1e2c34984b10216 0x256c394830f0c32 0x234440852f14ca) (w 0x19e401e880516ca 0x8744a08311000a 0x51c48c80c307de 0x10c4128cb10252))) (q (q (w 0x42e5b380c2807b 0x362c36e8e250945 0x22404d80050cf2 0x5ce40288f7129e) (w 0x5143c180150841 0x15b42ab8cfd0e62 0x12bc2f2841f08ba 0x25ac3c587ab0962)) (q (w 0x22c404d8f210e52 0x133449b85cf1baa 0x16c42dd85b70b72 0x92c27289411092) (w 0x3b9c483894d0422 0x4a40a389190d8e 0x42c4ad8043104a 0x6ee658803d11ee)))) (q (q (q (w 0x185c59e862f12c5 0x3b844d383170626 0x362c50c84a283fb 0x940fe80050cf2) (w 0x1ef43e687830842 0x15a42b687730e62 0x12bc70585e5090e 0x29dc3c587ab0962)) (q (w 0x272c10f872912d6 0x6ec38381731282 0x241c4a6894f072a 0x246436386c10186) (w 0x10c4128129028e 0xf447b810b12b6 0x2122012c8051962 0x5cc12584e50b9a))) (q (q (w 0x19e46c5830b051e 0x272c7908089000a 0x13342f287b50e5a 0x942ad8941043e) (w 0x246477380c3100a 0x10c4128129028e 0xf447b810b12b6 0xc8c03840259962)) (q (w 0x400d80d3019e 0x1cc438787830842 0x15a42b684870efe 0x93c2f28e0b0372) (w 0x2094483894d1282 0x3aa2000c4d10192 0x17344248a17071e 0x251c4a080011c16))))) (q (q (q (q (w 0x3b9c061894f0cf2 0x25ac3d587110d8e 0x1e2c258841f095e 0x4a410d81f30e52) (w 0x13440468043104a 0x23dc085895b004a 0x51c48c8cb1007a 0x1b7c3118ee08003)) (q (w 0x107c00088b1063a 0x1d0c3c584b1095e 0x86c0f9872914ee 0x94064808d09a2) (w 0xf447b810b12b6 0x32c409481471232 0x3752000c043104a 0x2b5c47040258bae))) (q (q (w 0x35640d289371092 0x50c0a08777034e 0xf62eb820d0416 0x193c2b68687078d) (w 0x29dc4f486410bca 0x2f4c2d885b90b76 0xc6c5b9876d0ede 0x91442488f71346)) (q (w 0x1b04483894d047a 0x13340008043104a 0x1c606181471232 0x175c60c803d12ad) (w 0x3b9c01288b100e2 0xf60a389190002 0x51c01e8cdf1edd 0x22477380010bae)))) (q (q (q (w 0x50c786403d9282 0x29142eb820d0416 0x69c66786ee80e3 0x29142d885d70eee) (w 0x39c464640cf80e2 0x30644a0828301a7 0x3c5401688b10ab6 0x3240678431016a)) (q (w 0x403885d7028e 0x28c3bb40b59dce 0x1c405a8805194e 0x2d60008ee7148a) (w 0x2d449b85b71281 0x118460c8956816b 0x382c3d58a47095e 0x24dc4a084cd0193))) (q (q (w 0x42eb81471232 0x33e05a803d1dce 0x310c18086d10c1d 0xe54754410b8806) (w 0x30c4a783e107ca 0x291c258841f0216 0x24642668e0b0f56 0x2d401e867d028e)) (q (w 0x33c60c828300e2 0x30c77380010bae 0xadc4f840b59282 0x24dc47080cf88c2) (w 0x22c473b8d5f1b7a 0x286470b82e905be 0x322c1ca830f1d52 0xe3c60c83e712ae)))))) (q (q (q (q (q (w 0x24644a780b51092 0x3b9c00085d7028e 0x32205ac0c3007a 0x3b9c2eb89190b6e) (w 0x39dc11f8849007a 0x2d44a08147048a 0x29dc2a640c98002 0x1eac3d78a13148e)) (q (w 0xf448c8e0b0f6a 0x51c1228e77100a 0x1792085c0011282 0x23842ad89bb145e) (w 0x16ac0fb81a90aae 0x12c4257841f08ba 0x42eb81471232 0x193c5d441739dce))) (q (q (w 0x1f442a0868311c2 0x5cc3c78a471426 0x173433c88b1063a 0x30644ab810b0b62) (w 0x39dc4a080c9126e 0x8fc1228849100a 0x42eb8147016a 0x298a05ac03d1dce)) (q (w 0xc240388a87047a 0x201418786790152 0xfd479683f9000a 0x23dc0008ee71346) (w 0x69c5cf4071816a 0x15440808c3d0eee 0x175c2ad841f0aae 0x179470580011dce)))) (q (q (q (w 0x12bc258876f13d2 0x24640388767148e 0x1c64a0803d028e 0x1942064c7071231) (w 0x10ec23082dd0b66 0x12bc34180d11c16 0x29dc38889e90962 0x1db43b78bd3148e)) (q (w 0x42e79683290ece 0x107c2ad8c5d17f9 0x291c4f484b10bca 0x175c48c87670ede) (w 0x40648071007a 0x25040618ee7028e 0x175c4d18f6e82e7 0x3b9c00080b511ee))) (q (q (w 0x15b419086508373 0x17945e984610b66 0x18542578b3d1c16 0x5cc5238a7713d2) (w 0x6e43b3876d0ede 0x23dc01e8919120e 0x24dc0218825016a 0x25040a380c900e2)) (q (w 0x1c611b8940807b 0xe3c1ca8b491d51 0x8d411588051092 0xf403888f71282) (w 0x10c41280c3129e 0x3b9c00085d70c7e 0xf632f8e1e8003 0x7ca021c0a10985))))) (q (q (q (q (w 0x14dc20440718bd2 0x26c25840b58a32 0x13242da85e28187 0x51e5298d828193) (w 0x7ca0b9c1250df5 0x3a43ba41b983d6 0x19ac58c41bb8a3e 0x7f63308d2283d7)) (q (w 0x7aa10dc5d517d1 0x822125cb8305d6 0x7ba16ec193047a 0x3a6092815301d2) (w 0x38a000c0011195 0x36a188c16f12d2 0x69466c41d383a6 0xc5e24e8e848627))) (q (q (w 0x1f40ef816701c5 0x1cc0c881de8647 0xf1e32c8e8486d7 0x1ba2204c4cd1495) (w 0x29dc1fb8641077a 0x17943da87af0ee2 0x82223bc4cd0636 0x15bc2f0447d8486)) (q (w 0xf1e23483c68913 0x39fa272c09f1e25 0x40454245199a0e 0x2ad4007451f8356) (w 0x12ba29bc2c71b96 0x133c5d845418f0e 0x50c0a0887a8a9b 0x189c15386928b77)))) (q (q (q (w 0x11844ac45bd8dda 0x13c62888828b9b 0x3c0058e5c8c47 0x18fe6db8c568c7b) (w 0x12343c3dd06c5 0x5c444a42f785ee 0x1b662d38d2d08ba 0x19ac5ae8c5f0505)) (q (w 0x26c2313c62714a2 0x1dba36fc1891626 0xcbc4518a7d0d12 0x131c3fb890f1e56) (w 0x92c1f98e211c3e 0x584473887f0cc2 0x2c4435c86270cd6 0x197c21281b287e7))) (q (q (w 0x39cc008800f0016 0xfcc26f824b1706 0x58431385fb0d72 0x29a44b741619622) (w 0xfce47688c1103a 0x1096322849316f5 0x1916337832f1b41 0x2aa41b482e10dcd)) (q (w 0x8744b743698cc2 0x2d8c223860a8cdf 0xb061608ee48d13 0x1ba6404812b0a5d) (w 0x7c2383c1790a85 0x247a385c85d09d2 0x20ec1c988190456 0x356471a89e48e1b))))))) (q (q (q (q (q (q (w 0x23a2387c0191aa2 0x1edc42e4137826e 0x247c115821f1076 0x1c46027838d1032) (w 0xd0c20183d10e19 0x13c1a687111106 0x4de09b870d8422 0x279469e83d50a6d)) (q (w 0x1bb41028d350276 0x1c3c0c980550152 0x8dc112881910ba 0x23a409b883b123e) (w 0x844491870d009e 0x84469a8ef6826f 0x3c6c00c822310ba 0x8e4474822f1076))) (q (q (w 0x4dc48f8a8b0ff2 0x1c361e883b88a6f 0x27940318065009e 0x3c6c00c8a250a6e) (w 0x8bc41d822310ba 0x2a2c3fc823911d2 0x14de1088137123e 0x11f4388c193009d)) (q (w 0x3c6c00c85370276 0x88c474883b10ba 0x247c11c822f1516 0x37ca09bc1370ff2) (w 0x2ce41fb453785d6 0x30ba39ac3190ee2 0x1cd43da47378b62 0x1c3409b88e90bc6)))) (q (q (q (w 0x19448584cf0e6e 0x4ec4f280b100b6 0x1c3c104820b0ff2 0x229411d804f144e) (w 0x156388891f00aa 0x1c3e369837f0739 0x77a388c61d1c05 0x3a6c4f24735822a)) (q (w 0x319422c4737813e 0x217c56b886688b3 0x216c42a886110d2 0x1b1c46347619052) (w 0xe24521476b924a 0x1fe427483191926 0x38841bd8883038e 0x21744938137077a))) (q (q (w 0x1dce2ff86d6838f 0x1dd632783db1be5 0x1cfa3bbc09b1255 0x186425f81c70e12) (w 0x20a0e3cee70cfa 0x20e027834b05be 0x26e41ec8ce11be5 0x27141558e308697)) (q (w 0x188430884b5085e 0x12d633b835b157a 0x12d225fc3dd009d 0xac417c834b050a) (w 0x20c25f83b9076e 0x1c1c0b8883b038e 0x2244b5898303de 0xfe453287f90ece))))) (q (q (q (q (w 0x20640bd8d810442 0x19dc37780190ba2 0x4dc0f487771216 0x13c45e8ee71372) (w 0x242a041c2f307de 0x217409b85d91616 0x3bc20e3c91f0106 0x42a17cc2d31736)) (q (w 0x1fe46e7890b011e 0x3be4377823d0cee 0x4dc47e8927038e 0x247c041885d009e) (w 0x80c40f85308217 0x23c3fc823d1e8e 0xfe43b3898305f6 0x226400c85d91216))) (q (q (w 0xbcc49185870216 0xd6c68a808310ba 0x3b9c1dc82b1076e 0x42e09b88bd009e) (w 0x249c48587750c81 0x306444c867705f2 0x24742e98e4900aa 0xbcc4dc891f0216)) (q (w 0x25dc3ec808310ba 0x22f40278ee70772 0x2a443204055826e 0x249c33b890b1c16) (w 0x26e409b88990dde 0xe6a085c8bd1dce 0x249c26382039c22 0x36042db81c70bc6)))) (q (q (q (w 0x247c08580190ba6 0x1ed43ec80551076 0x4dc1db835b12ee 0x13c45e8ee71372) (w 0x20c42e82f307de 0x131c1bd820280ab 0x16dc70585e3124e 0x360448584bf1076)) (q (w 0x42c00c85d30bb2 0xbcc1f789b9123e 0x1db453b808310ba 0xef41fb876f13d2) (w 0x1ce4485410b826e 0x306449386770ed6 0x71e09b88990dde 0x13dc26387a70405))) (q (q (w 0x1e744f485910bc6 0xfe449387670ede 0x176440c890b16e6 0x247c2db81c70032) (w 0x64c0d4883b1b02 0x2174085805502e2 0x4dc02782f30106 0xfbc45e8ee71372)) (q (w 0x20e4bb87a480ab 0x164c492845d0a79 0x3474441410b9c36 0x71e2f58f0f0c4a) (w 0x178c2f38e870f55 0x387c26386890c9e 0x13dc3d38f111636 0x19e409b84610b1a)))))) (q (q (q (q (q (w 0x2492101c6191216 0x42c1018171038e 0x42e48581370106 0x16c42db86871075) (w 0x80e5a18e0a838f 0x242c0e3810b124e 0x4dc72485d91b02 0x146ea86791372)) (q (w 0x22f4773804f00aa 0xb1c21782608217 0x62c1dc8d15128e 0x251c25b830c85f3) (w 0x19e44dc8923051e 0x13c02a80051baa 0x3a6c29b8bba8697 0x1e9c1a58883057a))) (q (q (w 0x5c433c859109ee 0x3b9c02a800505f2 0x13c49189b9117a 0x2d2041c1370106) (w 0x5e42c881ef025e 0x178c41d84d709a6 0x25ac3ce89e9097e 0xfdc57687670ede)) (q (w 0x161c2ed8083077a 0x375436281371242 0x217445e8055000a 0x242a041c91f0216) (w 0x20c48e85d10406 0x1540028dd5026e 0x3c440f54083923e 0x178c2ad84c71e6a)))) (q (q (q (w 0x249c5a181370bc2 0x3b9c4dc81370106 0x247c02a8005117a 0x156c26385e48107) (w 0xf2c3118a510b7a 0x25dc3da810b826e 0x20c2d881370c32 0x146ea89b9123e)) (q (w 0x22f4773804f00aa 0x16c44fc86828407 0x24742e8890b099a 0x13c6ea89b9038e) (w 0x249c56d88bd1dce 0x4dc48f80830406 0x220a02ac055000a 0x20e327877514fe))) (q (q (w 0xaf41e7832b1b3d 0xbe633c83c10407 0xd2e266880f0d05 0x15425ac39511d1) (w 0x20c1a544bf9372 0x3d459d434b826e 0x642638e1f02f6 0x4dc44c824b067e)) (q (w 0x3d60f4804f1372 0x249a269c34b123d 0x242c48f80f50696 0x22f477389b9188e) (w 0x156c02a88e9009e 0x31045a487f88697 0x249c3fd80831076 0x247c00c80f502f6))))) (q (q (q (q (w 0x36042ad81e9026e 0xbe425f88830696 0x3b9c02a88e9071e 0xd2e02789b9117a) (w 0x249c33b84d31215 0x156c1a588990dde 0x22f477384bf009e 0x22f47738a511372)) (q (w 0x29741e0434b9372 0x11840e38f330ff2 0x17646c0891f1216 0xbe400281370ba6) (w 0x13c4dc88bd1dce 0x1184438891c838f 0xf0617d84af0562 0x1f643e88a13148e))) (q (q (w 0x1fe404784d10d06 0x220c04183cf14ba 0x249c33b890b097e 0x21740e388990dde) (w 0xe3c17c80050696 0x13c45e8ee71372 0xf021a5c05511d2 0xe3c17c43c1811e)) (q (w 0x12fe1e0800505f3 0x134e1e683cf1105 0x12fc3fc8a5d0ded 0x13441e044bf89a6) (w 0xf0609b87f90e16 0xf0452e8f0910b9 0x12fc42e43c1826e 0xbec31a809b0956)))) (q (q (q (w 0xf040b883b90562 0xe3c44180050106 0x20ea17dc4d305f2 0x272c38384e91692) (w 0x176400c885d1032 0x311c48f86ef1b02 0x220c17d890b0cee 0x1f9417c8005071e)) (q (w 0x1f44509872d148e 0x295c04186810fb2 0x26e41a586150c42 0x23a402788bd1dce) (w 0x9b4492405580aa 0x26e445e8ee700aa 0x20e00c858280ab 0x2a0a17dc62114a1))) (q (q (w 0xbec31080830892 0x26e445e8ee70dda 0xd8c32b810a8107 0x3a3c474831b124e) (w 0x20c6788529123e 0x22f4773813705f6 0x188413b8055009e 0x12d2041c0051372)) (q (w 0x20c44c89270636 0x20e4dc8055000a 0x12dc0178aeb14a1 0xd5c6ae89470616) (w 0x188404186791baa 0x3b9c4dc827904ee 0x20e02a830f117a 0x9d2085c1510dad)))))))) (q (q (q (q (q (q (q (w 0xd6c1bd8b75145a 0xf6c39b41518d62 0x1b740a888831e26 0x15418783290ff2) (w 0x20c17c88e90cf2 0x13c4dc88bd1dce 0xbe6710864482a3 0x1e9c79a85211aed)) (q (w 0x2c6c24e82f91106 0xbe633c89231c3e 0x375417c8151124d 0x26e445e8ee70106) (w 0x54602a830f009e 0xbe66b182c51a41 0x150c06e8b4b0e51 0xbc40b880630c9e))) (q (q (w 0x2794161807515c6 0x20ec52e885d055e 0x1d630a88191692 0x37aa157c92313cd) (w 0x1d400382af035e 0x3b9c30f86d105f2 0x2d2404184d3117a 0x29744dc830f072e)) (q (w 0x23a418e87f9009e 0x54400280550636 0x242c623891c80eb 0xabe09b89890ff6) (w 0xabc2ad807514a1 0x26e41cb817b123e 0x297442e8b491076 0xc743fc831b11d2)))) (q (q (q (w 0x3b9c0a8800500aa 0x217203ac04f117a 0x247c1cd80f5038e 0x1a7c588855b0afa) (w 0x3614331876b076a 0x3ab470f8e211dfe 0x220c03a89271132 0x22f477389b91246)) (q (w 0x20c02a830f009e 0xdec3ef405582a2 0x347477f835b04fa 0x26e4773815100aa) (w 0x25c202ac8bd009e 0x1d618d89a30136 0x223408285a50a21 0xd6c16883b70d56))) (q (q (w 0x3d626d85e28107 0xb7c1758df30c7d 0x71e26685e482a3 0x12f2157c5b70b25) (w 0x9f455b42d194f2 0xbe618084c285e3 0x148c2cf81050a21 0xd2e31c88b68603)) (q (w 0x1521adc08903e1 0x38fc10443c18d86 0x12d60f988528957 0xbf417f8375106d) (w 0x12fe3638054896f 0x134e20182a7130d 0x822157c181055d 0xdbc54a44d79992))))) (q (q (q (q (w 0x54c14e801705b6 0x7cc0aa83f901d2 0x130c2248c7c81d3 0x17ac15a429d8982) (w 0x85e10b87d4856b 0x24fa074c0e907e9 0x190c47642db844a 0xc4c1668c2686df)) (q (w 0x13061df86fc8627 0x1a0a274c7010c81 0x1f8c54245378a82 0x3b6a29ec00d0356) (w 0x171c74044e989d2 0x167e1238e128a83 0x134a2d2c9eb1309 0xf741dc823f151a))) (q (q (w 0x4a453246238326 0xc2415087ca8c4b 0xee231cc2c90cea 0x3b22321c3dd0326) (w 0xdcc26946458206 0x198e0cb81dc8caf 0x366a344c3dd1651 0x7240e946dd859a)) (q (w 0x1bde04d84b283a7 0x21841b7c21d06dd 0x1f9a380ce2f103a 0xb8c16947098ac6) (w 0x124c18b42d381ba 0x1c2e3358d7c862f 0x145239bcc95127d 0x294c37b47398a4a)))) (q (q (q (w 0x396449f473f9e42 0x328c00147759b9e 0x26323bbc6ed18a6 0x165e42786a50b2e) (w 0x3aaa29cc5390961 0x95c0f8478587c2 0x19e478942578312 0x26c04680050fe2)) (q (w 0x10ec33f47878112 0x124c2614437886e 0x1ab462147b7898a 0x1efe1228cba8f7b) (w 0x279a3e1c27d1b79 0x34b23e6c4130d6e 0x12ea3eac4130a02 0x17e46c244bb8cda))) (q (q (w 0x350c2848b1c8faf 0x10e02180bc8fc7 0x307a05ece9f0b59 0x69472f47f987ba) (w 0x203e2e78990900b 0x58240fc5d71541 0x174c5e0416196ce 0x20be3388db4904b)) (q (w 0xdba41bc5cf1559 0x1ddc2cb436f829e 0x84e1098d8c8b2f 0xdaa41dc67b19f1) (w 0x174c775436b847a 0x1f3620d87cc9083 0xdd2424c6791a05 0x10444d74375874a)))))) (q (q (q (q (q (w 0x147e006851e90bb 0x1f5210ec21d0c49 0x37040f6441b8836 0x18960f48c2283db) (w 0x1d423eac5d5193d 0x19ec28c47518446 0x54617381508a33 0xc8a021c0070085)) (q (w 0x341894323848e 0x21963768c368627 0x106a20ac41510b9 0x19a45de441b8b9e) (w 0x21ae0068df490bb 0x22061c9838d0015 0x220e2e981951501 0x22365558067040d))) (q (q (w 0x224e1ed83d71ce5 0x107437284a11be5 0x1ab4310861f1126 0x51e0a381f29147) (w 0x992452c8930dc9 0x34dc2ac81a30862 0x22be28485cf1952 0x34c2458c1430ab1)) (q (w 0x35cc215800718b2 0x2a0a459cc071ab6 0x37bc00248bd9146 0x1b82465c0890136) (w 0x17ec2fc894f0006 0x23861f08cb28bf3 0x23a61958ab30805 0x297a2c9cd950b25)))) (q (q (q (w 0x3a478c3d31442 0x14c21ffc3ff1c9a 0x5c477948f780b6 0xffa483c5950b1a) (w 0xfc405f43ff8dda 0x246679b86a89217 0x3cea33dc67b1e09 0x377440e491d8d5e)) (q (w 0x1224436491f933e 0x19840be448990c2 0x382c244886916aa 0x2fd442b417d90c2) (w 0xef42af88551586 0x20a42db86ad06c6 0x5f451187b50ee2 0x218441485b710b6))) (q (q (w 0x202c430899f10be 0x1ddc2eb85cf0baa 0x3794553863882fb 0x17ac6e483fe8913) (w 0x271469c841c8abf 0x10c472285650cbe 0x296c147868f084e 0xcd6376861d066a)) (q (w 0x109434889990d19 0x109642e859d0caa 0x1e4231cc1450aa9 0x291c5058f271cb6) (w 0x1a3627189730f56 0x6dc0d8805d03cd 0x1a461248a168363 0x38bc4cf83d104e1))))) (q (q (q (q (w 0xd6c6d149218422 0xbac0b8872d0612 0x25cc373818b0f6a 0x1f3c15e83cb07b6) (w 0x26ca1adc9210dda 0x249614788490552 0x1ec21adc6ed06b6 0x3d2c30647b18dda)) (q (w 0xf2c32f87cf0c3a 0x1ec434683cb8dda 0x353420f8427083a 0x173c2ea86ed06b6) (w 0x24842fb89e30eee 0x12246a9435b8bae 0x371c3d883ff083a 0x278c2e785d50dda))) (q (q (w 0x2e4c2aa43ff8bee 0x2c8420e86a1084e 0x12262fb87770dda 0x231c45f8c0b1191) (w 0x15bc36088bb10a6 0x4a4230873e926f 0x21b448d893912b2 0x204249bc937119a)) (q (w 0x23224a0c8270d82 0x22ec46388bf17e6 0x10324a6c56f0d82 0x16dc425894f87ba) (w 0x24dc002894d1272 0x10444c7841f1282 0x173c2ea86ed0912 0x175c1af81450bee)))) (q (q (q (w 0x2ffc1e5841c926f 0x278c3bb83ff126e 0xd6c2eb89210bee 0x3534101839a86b7) (w 0x17dc46987cf0dda 0xf2c2a58b528797 0xbac6d0435b86b6 0x1ddc37683db0dce)) (q (w 0x17dc1e5c7cf0032 0xd6c00c892506b6 0xaa468f435b8dda 0x6416383cb1092) (w 0xd7c1ad88870bee 0x80c46d88ec8553 0x3a943d8893c858f 0x107c21384b3083a))) (q (q (w 0xb1c0028d4d0136 0x1ca44b5878b0ece 0xb0c534891f03de 0x173c37687cf140a) (w 0x175448785f713c6 0x2074094835f110e 0xd6c43088c10552 0x234c51e42a98bae)) (q (w 0xdba154c35b0552 0x3c8441f89c11692 0x218440e81290e0e 0x1c9c37f838a858f) (w 0x207409482c706b7 0x2184496890f1182 0xd3c1ad8f20858f 0xe2a1adc129043e))))))) (q (q (q (q (q (q (w 0xf640f2436f869e 0x168c41c817100f6 0x1c0c4e5870703de 0xd6c486836f0ea6) (w 0x175c2e785d50252 0x1bb430982850eee 0x1ec06e435b843e 0x22ac3f8883106df)) (q (w 0x3b0446384c7099e 0xbfc18782b1056a 0x293c3a1878b05fa 0x22fc45d87250e52) (w 0x5c41ec8c308797 0xf2c69381f11062 0xd6c45d88bf0f0e 0x1ddc2e785d5043e))) (q (q (w 0xd6e3768613050a 0xb8c4e08c790771 0x7c2171c3d900f6 0x7940f381710422) (w 0x2022171c3d905c6 0xb8e171899f1a4e 0x2024263836f0fcd 0x118445584af1af6)) (q (w 0xc3c15882b51042 0x1d0c3c582fd05fe 0xb8c3928729149e 0xd6c40d88170136) (w 0x4746b980070eee 0xb1c013835f13c6 0xa142fb82910f9e 0x1437684310c26)))) (q (q (q (w 0xd3c154894b0032 0x9e2ea85cf0bae 0x5f41ec83631445 0x184c14887cf004e) (w 0xaa44a584310032 0x17dc3bb85d70dda 0xf6c73786e6804f 0x184c1528c010553)) (q (w 0x9c355854b0c16 0x9e2fb87770dda 0x163a15ac1891cc1 0x8640bc81fd098e) (w 0x198424686e70b6e 0x2f0c18441799afe 0x1e840028a7714e2 0x742c680890136))) (q (q (w 0x60c15c401d88c2 0x165431a80970136 0x1f946c18465056a 0x1f442028a470f3a) (w 0x1b9c3278b3d1766 0x742db848d07d6 0x11840bc8791099a 0x288c2718f271416)) (q (w 0x13dc2e785d5147a 0xa9460082d70c2a 0x1bb42a5860b0c26 0x20ac373401d8bae) (w 0x28fc00e855f0cb6 0x182c30982a51802 0x1bb4355850d0a96 0x17dc3bb85cf0baa))))) (q (q (q (q (w 0x9c78f401d804e 0xf943734179803a 0xab43e7839d0cca 0x1bb460d860d083a) (w 0x742fb89e30eee 0xae60bc86a50d5a 0xb1e28e8c0f1b5d 0xa540fe890b1565)) (q (w 0x18747a541fd8f9e 0x107432f86e703fa 0xb1c37341fd97fe 0xa546e484890cca) (w 0xae40fe851d0f9e 0x1ddc2ea86ed0d5a 0x175c35285f713c6 0x350407f800d0012))) (q (q (w 0x7600e802702f2 0x1aaa013caa3036d 0x26ea0bcc50d06be 0x18c0db41fd9306) (w 0x2d5417687ce852b 0x16b215cca3f06c6 0x23e2163c21103c6 0x111c27742e3889a)) (q (w 0x1a3c349865f07e2 0x243c03a893e85fb 0x1a7c45242ff90c2 0x1ddc154801d0eee) (w 0x1162154c01d1ce6 0x2aec731435b89e6 0x24f47ac82b70e4a 0xdbe496890f11ae)))) (q (q (q (w 0x22ec40b81290c49 0x247c0be43cb90b6 0x56c2aa43ff8bae 0x10741d0816b084e) (w 0xd8c332869d0d66 0xf9450086e70dca 0x7473985f50eee 0xd8c1768b5482b7)) (q (w 0x1d841ad8a0a82d7 0x224300868f06b7 0xbb455985ad060a 0xd6a176c3eb05c2) (w 0xfc22d815703ca 0x9945dd809f058e 0xa4c2aa80890272 0x107418486010c12))) (q (q (w 0x13c434e86b31302 0x198433287d705de 0x1bb417686e70dca 0x56c2eb85f50baa) (w 0x5ac15485cf0032 0x34643bb801d1ce6 0xfe00e8e730eee 0x282c79384610c61)) (q (w 0x17ac01f415789c6 0x87440e403f803a 0x18c43c684ae8527 0x179c2f5836e85db) (w 0x1b0447f8e62860b 0x1c9455d84e31e4e 0x3ddc002809b1396 0x22d412b88c686b7)))))) (q (q (q (q (q (w 0x1404d835b117e 0x17ac226ca2304af 0x179c34a8005060a 0x1c043bb816b1416) (w 0xc162ea85cf0bae 0x1b9c55d864f02ad 0x19bc4ba83bd0e4a 0x238c46681890252)) (q (w 0x1f5c79f415789c6 0xfac3c886e70c96 0x1fc4246832d1afe 0x62459887a90b6e) (w 0x55c2b786c1116a 0x138c7938a3908c2 0x179c2f589410dda 0xc142ea87011416))) (q (q (w 0x74739816b1446 0x1ddc154815b007e 0x5ac51e85cf0bae 0xfe00e8e730eee) (w 0x398a0abce0d0009 0x217c42a874b056e 0x1bb4146415b90b6 0x91c437428d8666)) (q (w 0xc164c0886e8553 0x7212ec57304b9 0xa4c46044598bd6 0x23b449f831b0527) (w 0x3b7c430445b90c2 0x231c70688b488cb 0x122645d8853117e 0x1844259c54714a1)))) (q (q (q (w 0x1bb434a82570c42 0x11641b782f3007e 0x175c00e85e70e02 0x24a2277c5d50b9e) (w 0x13bc434815b0636 0x175c00e87010bce 0xf2a0adc5d50b9e 0x56a1e5c91709ba)) (q (w 0x1c0401f83cb0546 0x56e2ea85cf0bae 0x20540948461028d 0x23cc6c483cb91ea) (w 0x56c42b88eb11ce 0x175434a836f0912 0x7422c85e70b9e 0x120adc5d70e02))) (q (q (w 0xfc376815b1c1e 0x383c00c415b88b2 0x116401f86ed02b6 0x28f448984e282b7) (w 0x12344de84e289bb 0x13c650584ef9e4e 0x2fc1548a23147a 0x3a2c044854704ca)) (q (w 0xe7c18685650c22 0x1bb415382ad0556 0x175c2fa85cf0baa 0x116401f828f02b6) (w 0x12cc4a340bf803a 0x2fe01f80bf0c42 0x22dc47583cb11e5 0x25dc3c7430d90ae))))) (q (q (q (q (w 0xc6c23988bf1d82 0x5f41ee8f2e873f 0x133418d839f0797 0x1c0422d830d0baa) (w 0x1f7a1cfc5cf0bae 0xbd41de838b069e 0x1bfc3b38e631dba 0x1c94393896b1576)) (q (w 0x23245688129043a 0x21a449a89551046 0x179c2e7830d073e 0x7422c803f04ee) (w 0x1422d870102b6 0xbd62eb80bf0032 0x245c40b831b0439 0xbd442d88bb11ce))) (q (q (w 0x2fc00280190baa 0x1a1c41c421d8bae 0x1d9c505896b0e0e 0x243445d88171346) (w 0x13341e542f590b6 0x173c18d82f50136 0x11946c487010eee 0x245a17ac5d50bae)) (q (w 0x87417a88690136 0x56c05f8019000a 0xfc205fc5d70baa 0x5f43498bb50d66) (w 0x1bb42d1809b068e 0x6430e87770baa 0x17d405f8335000a 0x175c01f8459003a)))) (q (q (q (w 0x87634f87de82b7 0x5f417ac3dd176a 0xcd400c82770eee 0x116400e85f5017e) (w 0xa9c01f430d807e 0x1a8c1af8638869f 0x13c41de83f28717 0x375c148838b0fbe)) (q (w 0xbf420e88bd0c22 0x1a4c34784450cbe 0x173c2ea86ed069e 0xbd42eb87010c3a) (w 0x17d405f83350032 0x7401f827708b2 0x13bc1f942fd8eee 0x97435986e5077a))) (q (q (w 0xd1c27581c5083a 0x56c18682f505fa 0x1c0413b87770b9e 0x17d405f83350032) (w 0x175c01f8459003a 0x7161ad8a2282b7 0x189c12a82a714e5 0x1ddc37681c504ba)) (q (w 0x56c24485e706de 0xcd400280190e02 0x7401f85f5017e 0x17542e785d708b2) (w 0x974505415b8d2a 0x1fdc1a3869307e2 0x239c40b81290442 0x140ad885b1176))))))))) (q (q (q (q (q (q (q (q (w 0x2fc30e83350032 0x175c2ea86ed08b2 0x2fe01f801d0bea 0x56e56183d30439) (w 0x95c1088bfb133d 0x3a9417641c59416 0x193c04d81c5127a 0x56c5118a0b000a)) (q (w 0xcd43888019098e 0x173c2ea86950536 0x9dc2fa85e70eee 0xfc5b383450bae) (w 0x742f580bf003a 0x1bb46ae8db8838b 0xe4c01f421d84ee 0x13342584221817e))) (q (q (w 0x1ca44d2891b0f16 0x7c43468941129a 0x103420f817d147a 0x5c40448e8b0c22) (w 0x347c1db830b1d12 0x1ab41a983311aba 0x2b0c1e9815b0d3e 0x175c2e785d50dda)) (q (w 0x2fc01f82770eee 0x7422c8221038a 0x716198821c82b7 0x844505844d06dd) (w 0x1434a836304e2 0xdbc1ad8a0a843b 0x5f42448395000a 0x1410e83e707fe)))) (q (q (q (w 0x1a5422c815b038a 0x1ddc2eb85cf0baa 0x2fc01f801d0bce 0x1ad442c401d8442) (w 0x33fa00ec01d0eee 0x6c40f0403f8d6a 0x56e1bf8858817f 0x27020bec01d0ddd)) (q (w 0x196462241b1871a 0x148403485131d0a 0x71623c85a70b56 0x19643738c131d09) (w 0x7162e181c508da 0x1772042c2510109 0x1ff210ec5e10532 0x124441f88ed045a))) (q (q (w 0x23d426688e68443 0x94626688de845b 0x5ba02cc65500b1 0x276212ac0410482) (w 0x1ed212bc1050206 0x34fc0a5425d9d6e 0x52e336842309be 0x198a14cc99f10c1)) (q (w 0x854463429b822a 0xbd646488310fe2 0x30a17ec37d02dd 0xf9c138430d883e) (w 0xd1641688be866b 0x27f426180670fa9 0x740ae434f9326 0x5dc4668b59009e))))) (q (q (q (q (w 0xa1a9c84b11c6 0x8f4403435b9592 0x6f4068436f9096 0x136c38989e901ea) (w 0x3ba41bd80d6837b 0x154a1c5c36305f6 0xe7e00e85030aea 0x109c5f68d311835)) (q (w 0xede33885eb003a 0x20521e5c01d1131 0xfc6404881d0462 0x6ea114c229107d) (w 0x175c60c41bb8882 0xffe3388db287e7 0x10362e7850917b1 0x21721c5c16b0715))) (q (q (w 0x1106334865317b6 0x1c2c70f82a11d59 0xf361e68d0a8543 0x14427d84fd1e0d) (w 0x12b470d858d003e 0x1184523879d1bc2 0x33dc5f6841c803f 0x28c09d8206889b)) (q (w 0x4741c081e288b3 0x2bca22dc00d00e6 0x11960ca85d31db2 0x21a2169cd8705a5) (w 0xac37942db85b6 0x12462ea8b788913 0xfe41fa830f0f31 0x1b943f783ec895b)))) (q (q (q (w 0x137e653877a8967 0x1df2273c4e70911 0x351a275c1430282 0x34dc45781a30352) (w 0x35046978e7c89df 0x13c6284801d0b52 0x28f45b98c1d1471 0x9444c800512ba)) (q (w 0x16a42d8813d104e 0x742d784751236 0x13ac0d38e910a12 0x4360895309de) (w 0x13ee36380550d8a 0x18dc289c025153d 0x256422e87ab0fca 0x3a4427885e708f2))) (q (q (w 0x69c2d784fb0282 0x13bc2758509003a 0x154362800112a6 0x223cc6c10d8e) (w 0x15436284fb82fa 0x25cc51e45218d8e 0x84423c85210cd6 0x16a42d8813d0416)) (q (w 0x742d7847500ce 0x13bc27581a70a12 0x1b1400086c112a6 0x81a23cc6c700aa) (w 0x3062290c191013a 0x43638055003a 0xf2c02a454b8d8a 0x155636280010d8e)))))) (q (q (q (q (q (w 0x157e0c8818f0ef9 0xdbc51e85b716e5 0xdbe23c84e30d82 0xdbc268808f1bc1) (w 0x138c4d18767148e 0x1b042a5895908f2 0x8ac279436f8422 0x13ce48d848d147a)) (q (w 0x19dc48d836f0009 0x7436086ef004a 0x1b1400086c700aa 0x23e42aa895d104e) (w 0x5c43a4436f8d82 0x275c107848d1236 0x15400e813d0476 0x254c36280010d8e))) (q (q (w 0x152c4ac847909c6 0x844360855512ba 0x5fc48d423b947a 0x942db8677000a) (w 0x8fc403848d0dde 0x15400e836f048a 0x138c36280010d8e 0x1b042a5895908f2)) (q (w 0x5fe11d8a3d0422 0x1ac4718acb09e5 0x13ac2af8ebb104e 0x82c1068143027a) (w 0x15400e855502fe 0x11e436280010d8e 0x39e20bfc6c10a96 0xac4321848d0462)))) (q (q (q (w 0x1eac5d48e6311f2 0x1e24523864f1576 0x11842668d8305da 0x1b1c02a891b0006) (w 0x11e427186c50002 0x224360854b12b2 0x1e7a11dca3d02fe 0x2ec05b80b11d76)) (q (w 0x1b0436280010476 0x1df211dc17f0a96 0x2dc05884eb1942 0x2aec2898e6285db) (w 0x28f411d8d830f12 0xbb448d84610112 0x2564363805502fe 0x11e427186c10a96))) (q (q (w 0x137211dc6c50002 0x3b2c2ad82090422 0x74275877d103e 0xbb448d80890a96) (w 0x19f423c86c102fe 0x1b1c02a823b0bce 0x27c21b7c6c50002 0x134418e85370c5a)) (q (w 0x2bc268c807000a 0x1342057c089013a 0x2bc1b7894b0146 0x1184044823b0bce) (w 0x40bf82ed1236 0x256436380550d8a 0x11e427186c10a96 0x2bc1e58790815f))))) (q (q (q (q (w 0x1b1400086c700aa 0x8ee09e847c815f 0xbb636080af10d9 0x4a1b7c38b0001) (w 0x5040a18d29046a 0x3004739870a88f3 0x356c34582f888fb 0xbe6335842b16be)) (q (w 0x301c638803119a9 0x1edc20e44d19ab6 0x1abc48c855289bb 0xe2a275c01d0a06) (w 0x143464444f38ab6 0x144e3568b530d4e 0x2f2229bc1411659 0xd844ec454b803a))) (q (q (w 0xbb40a08545071e 0x1b1400083a503d2 0x17e22afc6c700aa 0x2d4a2b2c5fb1cfa) (w 0x1b1c02a83a504b2 0x1b1400081e905da 0x40f482ed0d5a 0x13bc00188e10d8a)) (q (w 0x42af854b0aca 0x96636380550d8a 0x20611f808115c1 0xc2b2c16b1d1d) (w 0x157c12c85f5115e 0xbb436280010a96 0x966363805503d2 0x1ab41b1837b0965)))) (q (q (q (w 0x7a417683a50006 0x412c86c700aa 0x143429b437b8d8a 0x316405b80b104ca) (w 0x69c13244b38bea 0x13bc58381430282 0x13be2fa801d0a12 0xdde1b08c8906ed)) (q (w 0x6441bb854513b1 0x5040a1826500f2 0x3114277837b0006 0xbb42b984b30bea) (w 0x154362800103d2 0x148203cc3a50d8e 0x1a0c4aa4377847a 0x193c3f28a7701e2))) (q (q (w 0x17945aa87ab0f5e 0x141bb877512ca 0x155400e81911466 0x17ac2f382590ab6) (w 0x3114277800306f6 0xbb42b984b30bea 0x4363805503d2 0x3d4a29bc0790d8a)) (q (w 0x28c2a5c77512ca 0x1414882ab006e 0x943278e73077a 0x2d540b58363007e) (w 0xdec12c855b0aaa 0x17d462284ef0006 0x7a417685730966 0x1e429b82650862))))))) (q (q (q (q (q (q (w 0x1b1400086c700aa 0x77c11e854a806f 0x193c25283bd01f6 0x15545aa836313b2) (w 0x63c00182590ab6 0x17d462284ef06f6 0x7a417685730966 0x1b1c02a80370a1a)) (q (w 0x1fda0c7c6c50002 0x12c448b88e71e5a 0x1ed43d58771148e 0x22405487750bca) (w 0x18140c780051536 0x14342ac841f0c12 0x12cc03c8537006e 0x1b14000801d0bd6))) (q (q (w 0x15cc2ad8555074a 0x1b1c02a81e905da 0x14345a9403784b2 0x7a417686c50002) (w 0x1e601b86c700aa 0x2ee6b680bb18b1 0xc0c7c51306c5 0x351c05dc0bb04b3)) (q (w 0xe94362800100f2 0x1540f482ed0ae6 0x1cea03cc0370d8e 0x351c0d18a6b0282) (w 0x19dc459437b8a12 0x14de12c85139ada 0x7401b807906f6 0x15cc1d286c50002)))) (q (q (q (w 0x1b1c02a81e905da 0x15cc00e8536806f 0x1b1400083a506f6 0x1b1c02a81e905da) (w 0x1b14000837b0176 0x7a41768573074a 0x5f203cc6c700aa 0x1b1405dc0010cf2)) (q (w 0x23b229bc6c700aa 0x1f243b889a30aca 0x14dc00282b70c6e 0x12cc27780031d4a) (w 0x449e80790bce 0x155449f85730d8a 0x15401b893b188a 0x9b40f482ed0d8e))) (q (q (w 0x7a417686c50002 0x10ac6b684dc806f 0x137611f8e5480f3 0x7458a850300f1) (w 0x157e3b985508a97 0x311420e891d0aa1 0x175c6f14565803a 0x83c11f8ba48b1b)) (q (w 0x163e2eb8143041a 0x1522d5c23f0b19 0x48c096820f0bae 0x17d6122820a825b) (w 0x3d618e8a3101e9 0x5821bec37d03b9 0x16c45b845f78ab6 0x17e62d785a908ba))))) (q (q (q (q (w 0x11743d581070b4d 0x5c40f8889112d6 0xac3e541078bf2 0x1b428c45a78062) (w 0x5cc21f45199cfe 0x17e633b8d6e82e7 0x82a143c671050d 0x104c0a545fb91ee)) (q (w 0x1806215834e8297 0x17a604685e90a5d 0x2062300c6770c01 0x191c2eb86098766) (w 0xffc000460b903a 0x1876363881887ff 0x18962d985b51355 0x35645df858d1019))) (q (q (w 0x18d622d836a8c5b 0x6441b5852d08b5 0x2044316861c86d7 0xfc430586470422) (w 0x8ce119881d07de 0xfc662284eb0839 0x27521d8c3b10001 0x350c000445b8b8e)) (q (w 0xdfc1a1892e8c17 0x171c1f384030dca 0x844316880b0422 0x173c1198815103a) (w 0x116e02d845a8c3b 0x29146b58195101a 0x205430e89c108ca 0x203230ec2110466)))) (q (q (q (w 0x1ffc6538bbf148a 0x8442e7861d133e 0x1b14000461d903a 0x13cc2ee46399022) (w 0x2bc2aa8823099a 0x208470d879d0f56 0x2b2c66888170006 0x206c2db88110c72)) (q (w 0x1a40b88ae7103a 0x2efc406809d0416 0x13ce2aa881080d3 0x164c2308c191041) (w 0x205c2798823099a 0x8340c080890156 0x1a46aa81411026 0x844404899f0b6e))) (q (q (w 0x1a630e881b103a 0x288410184a31371 0x22ea251c17d07a6 0x246a279c7f1011a) (w 0x2b0a2c9c807011a 0x128a2eec3010d42 0x1ad46fd44a38cf2 0xcc419588f1079a)) (q (w 0x36441e984a30672 0x1ab41d1432b80aa 0x5441384331939e 0xce613e83d30806) (w 0x21b440382231285 0x1814303804a8747 0x7dc3778b9104ca 0x7ec43881a503f2)))))) (q (q (q (q (q (w 0x724690827714ba 0x30ac508404b95c6 0x191402480dd098e 0x16c42008b910ae2) (w 0x93c0bd8df305de 0x17745a9804b0392 0x9dc13e83a106c6 0xce41088ae302e2)) (q (w 0xfec5048331076a 0xa7c4e9404987a6 0x2cf442688290222 0x2c24568815302aa) (w 0x1ebc396871d14ee 0x17841d9840f0f6a 0x228c21a86d70ab6 0x1242df8a1b188e))) (q (q (w 0x16c436482d71442 0xcac0028df30c9e 0x1ab402581c902f6 0x2d9c1b185dd16a6) (w 0x5c413b827d0742 0xed419c821115c6 0xf4c1fd8a090662 0x12602a8aff00aa)) (q (w 0xf4c356826d1bf1 0xfec024cb670092 0x17643df404b9372 0x7260068d868223) (w 0x1f7a0fdc6ab0001 0x1ad4000429f87a6 0xcae61a8c7685df 0x7d2198c7bd0001)))) (q (q (q (w 0xd441d543a18d6a 0x27640004351878a 0xf160018b548767 0x37da1e6cb6705e1) (w 0x28321fdc8bb1c72 0x1884624440f803a 0x165c3a7838b0572 0xe2e00e86ed0d5a)) (q (w 0xbac6d080190735 0x1bb473988930dc6 0x2052024c01d0092 0x8d440644a38466) (w 0x6405685da8ae3 0xccc196863c8bbb 0xb9c5eb46078dda 0x13cc760463985d2))) (q (q (w 0x19161ea8e728c7b 0x234419e808f0fe5 0xcac323c2a710f2 0xd0c3f9465585e6) (w 0xf944688879011e 0x3b2c6a0466187a6 0x1a7c350820b0096 0x9c432a80191aca)) (q (w 0x1956330808905e6 0x72662b81c906c9 0x30743ed87bd05d9 0x198451083fb034a) (w 0x1a84432466383d2 0xc0fb8ac306c6 0x198c6c388710772 0xcac0e4817d0486))))) (q (q (q (q (w 0x5f602582f30cc2 0x168c19e834311e1 0x1fca0bec17d0393 0x234436a808f048a) (w 0x315c0018c4e83ef 0x12c4c388f110e2 0x7241f9804a8657 0x168a0bec1f702fa)) (q (w 0xa9c478832b069a 0x310c32a85a28393 0x23c45e2834d02a2 0x72426982a70c7e) (w 0x1984510817d0c8e 0x1b141984151874a 0xfec173808902fe 0xcf419f85a304fa))) (q (q (w 0x1b14520800082fb 0x9f41fd82df05d6 0xe3c43f417d82fa 0x5fe0be8a0b054e) (w 0x1fc460c83490741 0xe3c4dc82ed003a 0x7260bf809b011e 0x23c0be82a70ea9)) (q (w 0x9620fbc1c902fe 0x39cc0a88da706f6 0xbb402a81f70686 0x26c0e483fb0d8e) (w 0xfea0a8c17d02fe 0x40ae86c5071e 0x1424000415182a2 0x5fe1ae800082fb)))) (q (q (q (w 0x20e4c6b10001 0x17ac00041f78d52 0xb7e34a86ba84b3 0xa0a195c9c50001) (w 0x1a7c00042838d2a 0xd363518000867f 0x14521aec69506c9 0x1ab400043658d2a)) (q (w 0xfce359800086f7 0x21fdc5030001 0x1a5428b44d38a0e 0x141e28780008a07) (w 0x2284c50d0001 0x2b24000435f86be 0x143e5aa80008a1b 0x228ac69517f9))) (q (q (w 0x25fc000451793c6 0x17ae42780008b47 0x231fcb770001 0x1a5461c46478f2a) (w 0x19864b080008cab 0x2331c8a10001 0x1a5444e46699906 0x1a3634a8c6c8d0f)) (q (w 0x2347ccbf0001 0x351c000469399e2 0x1a7e6a280008d3b 0x2350c6951a91) (w 0x1a546d246a398ce 0x1a9e68a80008d4b 0x2354c6951bd9 0x343c00046ab947e)))))))) (q (q (q (q (q (q (w 0x1abe6f980008d5b 0x2358c7a70001 0x2df400046b39d22 0x1aee69580008d6b) (w 0x236acd370001 0x112c00046e39ac6 0xd8e1b180008897 0x2136c26d0001)) (q (w 0x3c0400046f399a2 0x1c1e34a8c568dff 0x2385c6951d51 0x1a5459f411f823e) (w 0x1d2643280008e77 0x1baa3a5cd390001 0x21ac00046eb8d2a 0x1d4e76580008e9f))) (q (q (w 0x20aec69502b9 0x2a3c00040038006 0x1dce40780008ec3 0x20c5c18b0001) (w 0x207c00047779ac2 0x1e363cf80008f0f 0x23cac6951b99 0x3ca400040918122)) (q (w 0x1e7e5a980008f33 0x23d3ca510001 0x20bc00040838106 0xc4e34a83128f63) (w 0x30a22cbc5970001 0x1a5464c47bd8d2a 0x1f263f180008f7f 0x1ce23e5ca290001)))) (q (q (q (w 0x1a543e147398d2a 0x5ae0b580008f87 0x212bc2570001 0x35c00047cf929e) (w 0xd6e1ad800081af 0x23ebc8e10001 0xae4000403f807e 0xbee17d80008573)) (q (w 0x200ec01d0001 0x1a540e2417982f2 0xf2e1e58000838b 0x20c7c18f0001) (w 0x113400043b7876e 0x12ce2598000889b 0x22b2c5650001 0x13ac000454b8a96))) (q (q (w 0x1a5657a800089d7 0x21cfc39f0001 0x13c400044ef89de 0x1036206800089e3) (w 0x2143c2870001 0xe8400043f187e2 0xf161e280008743 0x2207c40f0001)) (q (w 0x124000438b8716 0x1262eb85568003 0x340048c450fa9 0x1c5638a89428fab) (w 0x4823edc17d1509 0x58c29681d70702 0x1a9c28485530212 0x175c0a08d5506be))))) (q (q (q (q (w 0xccc196800e8213 0x58e18783f68243 0xad20ebc5d91791 0x6dc0f1438189ee) (w 0x8dc11940f981f2 0x1f8e5df8d988a5b 0x22d23fbc4cd166d 0x396c45d480d8d8a)) (q (w 0x135a407c8c71192 0x28641ce44d79c7e 0xbdc731481999d6 0x10ec34b802516a2) (w 0x2c7c00f8d0910a6 0x231c4078ec108c2 0x1e7452388b910e6 0x156c2f087ab0fca))) (q (q (w 0x7e46488bb099a 0x1c2c7ae8395116d 0x7c51a865d000a 0x2e0c4fe88c91176) (w 0x8ac2e18a7f117e 0x204425084951182 0x25a42d8857b188a 0xbde0ae8831118a)) (q (w 0x251c67582bd0f85 0x19e462886ef0a8e 0x1c2e0ae82f70cbb 0x2ea43e1c6650fbd) (w 0x1f0c37347df87a6 0x3064628883706ba 0x1f0e2e788c5188a 0x232423b89fd1175)))) (q (q (q (w 0x197c24e84970db6 0x10c4148879488ef 0x33ac23b86e10d9e 0x1f7c45b87c307b6) (w 0x363c60c835d10ea 0x142ad85cf106e 0x23146228c511182 0x11de01e88c88523)) (q (w 0x22dc5768edb061e 0x1ed43b883bd07a6 0x27f400f46db8bc2 0x196432f849d092e) (w 0x22fc2db86db0dce 0x1417b855b0522 0x8ac4628c450e16 0x20c42bd88111182))) (q (q (w 0x197c150401f82ba 0xa860ae82830523 0x27a450181c71175 0x27443b788bf02e2) (w 0x232418d8edb19c6 0xf0c2ad82310542 0x7c70e88b51062 0x159a150c8c1000a)) (q (w 0x192c45f89e90302 0x117423688c9038e 0x3a1418b874d1176 0xfb417086cf078e) (w 0x156c55886e70dc2 0x8c40ae865907de 0xbde45a88310786 0x2f74187831b08ed)))))) (q (q (q (q (w 0x23040ae82f70b62 0xf0c2ad80050542 0xa8600f88b51062 0x20c42db861b117d) (w 0xf0c2ad82311822 0x230400f88b51062 0x31140ae42318542 0x2d6a118c231118a)) (q (w 0x2afc07842a18822 0x1b9a078c7e5179a 0xebc1de81711716 0x1c1407886990752) (w 0x22ec0e387b50f56 0x375400285131c3a 0x22d42ad88c51436 0x7c2e78283118e))) (q (q (w 0x311441888c10456 0x5742bb8573118a 0x17546ea851281e3 0x3c445f8ad71176) (w 0x231c1418b671192 0x2304115801f116a 0x22dc0ae85731062 0x232c6cb40f18462)) (q (w 0x1fc423d8337071e 0x22fc4a387a9099a 0x151c4298baf1176 0x375401285d50b9e) (w 0x19c4418855b118a 0x3a1217bcb671192 0xebc15782b108ba 0x1ed43d587050f3a)))) (q (q (w 0x33bc2db869b0bc2 0x173c0e241818302 0x196417b8181117e 0x22dc00f88b50ab6) (w 0x20c4460822b0462 0x3c4462815d188a 0x3c62bd815c803f 0x7e1e0801f1022)) (w 0xf020b3c16701b5 0x158c59240f181e2 0x8ac46041819e46 0x1c59062))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,616567892414942084276879163506),(1,995415378846400626),(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,14966702233),(14,14967038066),(15,119307481538614),(16,1753184),(18,14429839519),(19,589330491430653578616667070610),(26,1071984269831028904),(27,977368534273679392),(28,381132868086438622483239765877504878977034),(29,58337054090517623562469515),(30,136905372573872),(31,120958427046002),(33,589326561757607511420547874955),(36,972895730300870806),(37,14362878139),(39,14362820694),(41,14765490357),(42,1753174),(44,9187564045424129581225),(47,6494024117452704669832),(52,67103315791208728787951640),(56,55501070142877549440903508809371344910),(58,34155069282436737415774239),(59,92918531571846),(60,71939277589829644946309262),(63,7564029863616033464461),(64,66498484113164672034906260),(65,8338932741693915963506),(66,31905042028827355483800354445518258312),(67,86871888756769),(69,122601586933790),(72,68916815462319288170643570),(74,1080962878159519856),(83,999913480378261639),(87,16644300855),(90,34458075608697675058839570),(92,932341341542989959),(93,14429839474),(94,67103463608377689448333345),(95,4462669911486872350414054800654482),(97,12322785372643577421855),(98,117658348617879),(100,12986944727088460570656),(101,136351924568119),(103,264946674421302480245042307086),(105,4584314844855425441466253473742865),(107,9187505468389987778674),(116,29233222134314316329596799642261265991261227237386),(120,14563876979),(121,5903674260600472125494),(122,279803768724034196522601160718),(123,127242468005662085500534803),(124,4462669911486872350414054800588938),(131,4503237213220062389126429973667854),(132,7932942212246935855218),(133,9187523502581048737944),(136,932351236409311377),(139,64383048328715367900954771),(143,68916999776633239620542578),(144,8412526042863006523531),(150,5866758247851269234711),(154,118477903405421912725274630),(155,14362001441),(163,279803768244540444497489870862),(164,117657945956491),(165,72846193346996348001001611),(168,927847637989056527),(171,3529421553706471058399054065303583),(173,1802421),(174,2031731),(176,136905372663886),(177,1441249191900184608),(179,537328847096122236276697055372),(181,136903963025522),(185,136129065463146919049809389030130734678022),(186,1012654900665982928595003260938),(188,1017931725836279922),(189,117658348617751),(190,120410953375858),(191,99517816004722),(192,240186664709775253519741476889),(197,68915708536074926610923634),(198,3579082724901046706193),(199,9187496483183851421810),(216,869294244489199649),(217,7822338331537795268742),(220,14508844018487257410486286),(221,136128400686889749762659555718424179056646),(222,8701433523733667265032464413892622),(226,85765531115545),(227,12987016787981637378080),(228,136905640812658),(233,66800826086393288456257672),(234,53198639728292136364368008),(235,1695903),(236,8781442906083953877007),(245,136905372598448),(246,708174245916458614943049252976),(250,1099010266178789557),(251,134154512908402),(253,124258908258418),(254,15237492522483032907790),(257,1071962826737049773),(265,10551929455767118389273),(266,34156102417216046910119953),(267,1441187618846138397),(269,118761685901462),(270,871582330290318916059782643791),(272,105563586428961),(276,702614322790277145),(278,8855365002463449587776),(281,83567246057496),(285,8191322748760469225625),(293,136905372598445),(296,8855274878243026100282),(297,136353804320784),(298,65287861012938631364616327),(299,136899600736370),(300,15772442738),(301,267427390608980068933149515790),(302,13023910258534991126560),(303,91819019944070),(304,94018043199622),(305,98416089710726),(306,124804368777350),(310,16712032370),(311,14905419600110310195234),(312,9150454358654194024600),(313,95117554827398),(314,99515601338502),(321,15705333875),(323,8670933598224585375858),(324,2434136767347830231678982132613144),(325,999917329071677587),(326,1004398935513636999),(328,1121528813534683310),(329,5608242579709280641038),(330,8043618172539877081231),(332,711654513232322590),(333,56826413324833400894414988),(334,589328375662908828270603133070),(335,8633945524040436662444),(336,136354006147224),(340,65289927066290934544212104),(345,321263112565330333312722423503567937839244),(346,104576031409769848825667615),(348,75264045004242751826755698),(349,10994736874783114616842),(352,8781708621217057087630),(355,66498004475292510776819745),(359,589330793994077818007768629386),(360,72543408422209337580191886),(361,579418808948415062281202778248),(362,1053944578930204810),(365,1080950779504238625),(366,8191196629279070929041),(367,1117027411990839411),(369,1116998271308333089),(374,16643448862),(375,16443154546),(376,1121528264315601077),(378,594281946773462707135102500895),(380,8892348579104010395825),(381,136903694557298),(382,7969808679346279465096),(383,594273484366296193947805237280),(384,121510397894811),(386,564565645203929936007949082760),(390,12323321301549594304543),(392,37887480728195765903539943364824760456),(393,8670811975195317854323),(394,8670974135570443640989),(401,4462667441652123926058495919726737),(405,842271545871089778),(408,9187559541273403990130),(410,9150454354254805311640),(412,869297544030847128),(415,134705409581170),(418,981886976972283931),(421,111230030769548350676860982),(422,124808731189362),(423,71939277594334893908287686),(424,11585073224685896048666),(425,708176664100139236426242064415),(427,136904365695145),(429,8154429267762761384050),(430,98968060182643),(431,102816350888050),(432,102266662445202),(433,136903963148402),(434,981901281160478835),(435,869298093920854161),(436,1085496717980836013),(437,544759207414955676838015410315),(438,71939720181063231424790694),(439,136903963377778),(440,15643361425051380760596),(442,72544182901655031775617067),(443,8191070527389523124363),(445,16712114290),(446,6936791011218813042828),(448,104579868404599722252656671),(451,981890282486972449),(453,9187496484832514834546),(463,968391028141899890),(464,1080992566382862450),(465,1116979578671136801),(467,586850375942205011821372760096),(472,136904970092658),(473,136903291977842),(475,1058464123422064754),(480,1753203),(482,9187541518080613662834),(485,16174997618),(486,1121524963029254325),(504,75264044954694361174982770),(505,16443416690),(509,118211795902578),(511,129205905178738),(516,34155733468823776454246414),(518,986406525491798130),(519,122608432332864),(522,999917328266371207),(524,8855301930079440609313),(525,120410953392282),(528,1468220762355195910),(530,596759038692817022555247984820),(537,8781668110263102259334),(539,1657386792527667271),(543,123314123386405014953541657),(544,8892389113700082729166),(546,117112015798416),(549,1049459124130619506),(550,1058471271321927794),(551,132506923507913),(553,435805674616520401644369838214),(555,134704738697353),(556,67101286662872519668801671),(557,66195809787775661580083339),(561,2028466290842674116885172300431366),(562,986376289995956359),(569,34155069282441135797829663),(572,64985629549024475609833505),(573,3579078221848289452046),(574,9187564041573959565480),(578,8117346603139205382289),(580,8781650092566124880007),(582,16644276252),(584,15772344527),(593,105563317084184),(597,67101286662872519668744246),(598,96722773211589328304087072),(601,68614547118448677620015218),(602,10552249208591949676558),(603,747788327911460538984306098190),(605,72846193346994698733568198),(606,936862535504150670),(607,1753143),(608,1012669107979486760398422941730),(616,71939499000299774629232808),(617,120410819158130),(619,549693740342265191925235630134),(622,8191223650876835086475),(623,542266100106548402828392579100),(625,16644784218),(626,8781492448434943303819),(627,72846562281873420386967687),(628,279807093454649707523289243680),(629,9187451444438664429682),(630,74962403908207545475883160),(631,8375808215993789177970),(632,68312389450498221863485554),(633,927820691699654671),(636,57491443542417847953778846112267059206),(637,15973671026),(639,12470512451469814947858),(641,981902380672106611),(643,120410684416114),(644,118211661160562),(646,986406529451376754),(647,136905037152370),(649,8338928238645722341550),(650,67103426741923787801411699),(651,124259244089458),(652,579423041812259350695613128846),(654,15168430249),(655,70730351788226114403623059),(656,67101286662874168734916747),(662,83569393803297),(663,10551893412126692392977),(664,465519862336850895076083253388),(667,1433655),(668,12322825909438941618190),(670,70730351788226114403811475),(672,999919527357014173),(673,10551785325185745502233),(677,71939056228898011182383218),(678,29319845682389374684241934),(682,1974327),(686,594273485620927007385346228271),(687,75264635304557812087709906),(688,136353804386393),(690,75264044954697659978416242),(696,45944568216195854193926161),(702,1121521666105114777),(703,16617053865335653605904364094353457167),(709,1067475172176052429),(710,968361891486474387),(711,65894390138245978464043143),(713,9150512881256066441231),(715,1099002568859426930),(716,58035339139943329654644769),(718,1071985919098724522),(719,65289410557456870878118033),(721,129208187142258),(722,11843246592869267939359),(723,1058448728514551943),(725,968380033428332691),(726,105563720744993),(733,7932964730244871307328),(734,1121528813333381289),(736,1026942225773822109),(740,86865781112865),(742,9150638968849547518027),(750,67405658187788905799098511),(751,972895730904719498),(756,55501070142877549440903508809371344913),(757,124259646742642),(758,130305953980587),(759,5801279234161443803774831741747232),(762,8191223650876633784462),(763,136905371623502),(764,127557778923686),(765,36889890421743679029413597390425964683),(768,999917878962159823),(771,68916999776635988869259406),(772,14362542104),(773,1017933926738837618),(779,1621361843598065704),(782,986406526094942232),(785,1026926830463213725),(786,117269494288334069109948482),(787,136905372663977),(788,1117024664621220008),(790,549710363109187390623024554008),(793,74962256311732560085754027),(794,4462655047742924050855373231497355),(796,544757696995631995089851752600),(797,34156139369260888915304480),(798,827014676003788606187160125471),(799,129757070663794),(800,111225344855148633803726895),(801,102815747006621),(802,8375673092609590755485),(803,129758144315506),(805,34155733468823776722681870),(806,136355548889143),(808,32947139713123221101887532),(810,8191336272207493537907),(811,8412584595705744941216),(814,616560638491053486230284951606),(816,986407080079966322),(817,9187505489833484804210),(819,1080994218401956012),(820,8191340768108660023410),(823,2398346975798534291481),(829,932341891634380939),(835,9187496482084339916915),(836,102816283877533),(838,8043753311868269699187),(839,74962256311733659597586546),(840,869290946961055897),(841,124259378307186),(842,8191340775807120490610),(846,8338914727845094899826),(847,1017933926738862194),(848,842269347921617011),(849,68312389324379838768627766),(850,121510196109427),(851,846779544618819698),(852,846779544618811507),(853,136904365719666),(854,986407080079450226),(855,136905036890226),(856,1121511768487010418),(857,986406527370879090),(858,9187541523578440188018),(861,1049459124130234482),(874,8412701704137785655410),(876,310374409171451304110629795672867597443086),(878,1058449279075737739),(879,27506087995559712257204238),(881,9003065053099081228402),(884,5801155429879026014521381324292113),(885,8191336271652905345139),(888,14351864145614343323654),(889,129206173646962),(890,14499438098204019736582),(891,12322780866295170981919),(892,14942159955973048975366),(893,15089733908562725388294),(894,123616834470152191827386402),(895,8191345281054136230002),(896,105563720712225),(897,3514655),(898,3547451),(899,846779546363838579),(900,5608458770086332391440),(902,869297543829495962),(903,134704738599080),(904,132505111232681),(905,3514641),(906,1117012562409136157),(907,131955757547575),(908,3449113),(909,3514649),(910,3547417),(911,3416349),(912,102815948316811),(913,3023135),(917,16644751456),(918,3547423),(919,11585037196439035723823),(920,14499591248083033849922),(921,3187015),(922,66496823744058005826723980),(923,1080981568514555993),(924,1103501769634365555),(925,9150666048729750560883),(927,23879015370789649801011222),(929,3481903),(931,66496823744058005491163275),(932,74962219328163620804804722),(933,118211795632242),(934,132506923630800),(935,71939166909345409331716210),(936,3579082724898160984081),(937,124255217016946),(938,810742502202146832),(939,3383611),(940,16107880560),(941,116010960453811),(942,13758734493),(943,932333094467453063),(944,68312500135491006518214770),(945,3350845),(946,711649014735487006),(948,13825138766),(949,15705227370),(952,3547457),(953,990912328974811250),(954,131955220938833),(955,68916852364833878982623346),(956,1080944184179867760),(957,702641815480746012),(958,1116972981198831736),(959,15052993570294320398402),(960,1053922586415644778),(962,869298643475431520),(963,972895727683526770),(965,3481935),(966,70729060313450380912541810),(968,16644964464),(969,8634058129426297249996),(972,9187496482084272898162),(973,810742502202245148),(974,3383643),(975,136904365981810),(977,117570471175457090184601610),(979,136904768684146),(980,3579064710499651502097),(984,129208186880114),(985,2842959),(987,8781650092016235233422),(990,842266599142604915),(991,981904029939548275),(992,94904624852840169098043423),(994,279803768724178321057532600345),(996,67103463630887991607738482),(997,15369388146),(998,136903896244412),(999,842269348122902642),(1001,134156593750236),(1002,9187505487633790369939),(1003,120959232548978),(1005,579423041849188872036688150642),(1006,963853893275631759),(1008,8633918497494601515146),(1009,549710363109187390622621900896),(1010,3383659),(1014,34156139261156903793066016),(1015,16376365229),(1019,34155733468823776722993184),(1020,120409074057373),(1021,3579078226246335963158),(1023,702645114417979425),(1026,842260551895662620),(1030,12483190842),(1031,827016490425814922734827257910),(1036,9150395804711407321142),(1042,990912328102273183),(1050,1751947538879537158),(1053,8191286724913870004363),(1056,986391685037818015),(1057,117658348314654),(1064,136905372188702),(1073,968376734893449369),(1080,986391685037899935),(1082,80273610948662),(1084,837768498281513018),(1085,864771402066083904),(1088,1026926829456531591),(1089,986375740105891990),(1090,999905232698990749),(1091,80273610948704),(1092,106115020226720),(1094,549711572035007005252333518987),(1096,24181431311140196295327758),(1098,23879015370781403396653070),(1100,1974494),(1103,136905372598477),(1106,1099003118413635752),(1107,53199119357155448965939336),(1108,62871706577752443885592712),(1109,104576031436796394391986205),(1110,1121528264315543731),(1112,8191322758108935348359),(1113,589328375810487283360663724206),(1138,66498483964537087903039633),(1140,8781519470032707649678),(1143,8117382631936224346265),(1144,869297544500707496),(1151,9150639005139001606187),(1155,856711332602670283501880361034),(1167,711654513232322591),(1173,19647073926784454924427278),(1176,827016490425324027076103684110),(1189,124259243778183),(1203,12322934001327489499206),(1204,125359158403281),(1205,3383583),(1206,157784281153568),(1210,10551947470165694996502),(1211,238048629882912),(1212,157784281055264),(1213,837722313356206107),(1214,1117012018828288152),(1216,1026940026482163865),(1217,3383599),(1218,12986944725439260139551),(1220,279803768576604364068803043350),(1221,136125575894832257351907518491613175422997),(1226,1026940026280878283),(1227,589328375662890811123247399054),(1229,1026937277300465809),(1230,8412670174545636294795),(1231,711654513232846881),(1232,10551803340134145040398),(1233,1441214007527989280),(1234,8855419025868775497821),(1236,136355549724784),(1237,14315123807345938333762),(1240,10551947470165694996494),(1242,711652314142883979),(1243,2031703),(1244,2031830),(1245,11142315338119512449038),(1247,105563720646689),(1248,86871620321313),(1249,226503757791264),(1251,999917328803635350),(1253,10551974489564368805902),(1254,12483715218),(1255,16375980203),(1256,19647258443765338347929626),(1259,1026938926433222798),(1261,14898610222),(1263,1121530463808848073),(1264,968361891486441614),(1268,3514721),(1271,29319845686888028321480733),(1273,2892123),(1274,14161494195),(1275,3416379),(1277,6862904954082770862138),(1278,118211460325578),(1279,1414234198319259674),(1280,120959232483488),(1285,16644685902),(1286,14362869824),(1287,136353804828750),(1288,14362591262),(1292,106114617548960),(1293,125359158419656),(1295,136353804435486),(1297,16644292638),(1299,8191196629828960985235),(1301,106115422896282),(1307,9150566947541339070491),(1308,16644571200),(1310,2031712),(1314,986406526632845459),(1315,3383631),(1316,2892111),(1317,29319698112943135964528654),(1319,3416411),(1321,2744607),(1322,24181431293125797785845777),(1324,1116991675178483767),(1326,869297544030838929),(1328,29319661219454985995280398),(1330,2398292919958622093326),(1338,594283158134581366046397169806),(1339,3481969),(1340,131955691233424),(1341,999913480378237063),(1348,7969930299079226892424),(1350,12550840474),(1353,8191075032088930558091),(1355,12953419929),(1356,986375739971518560),(1357,71939720181062681064751242),(1358,54408008319310178454085665),(1362,1058466322848465038),(1363,1071985919098216587),(1365,120410080534685),(1367,86441110935733452277014553),(1368,15839494325),(1372,106114483216529),(1373,3416427),(1375,14764843069),(1377,134155184119995),(1379,869298093920878737),(1381,118211393175694),(1382,999917328870465671),(1383,68916963067816319242567830),(1385,1121521664494239879),(1386,8412683683694915084441),(1387,279806791223248854758038175773),(1393,869297544030929050),(1394,15839494205),(1396,7600761203479598972961),(1397,977398780709625990),(1399,12987016787981636993041),(1400,71939277553793147855814795),(1403,589330189051624734467613622470),(1405,136905573990569),(1406,999917328870744214),(1407,786519),(1408,8154384215269987958920),(1409,8855139800492855271457),(1411,999919527894032538),(1414,130855911104678),(1415,70730351792736862400528588),(1416,136905574195416),(1417,1292583126337929242),(1418,118761685926095),(1419,34155733486843123370377230),(1424,1099010266179010764),(1425,29319845736439718850330655),(1427,29319698112917294823981070),(1429,10551803340134145040406),(1430,118211594543254),(1431,8781650092566124912779),(1433,29319845736440270149648410),(1434,1071985919098839245),(1435,29319698112943136233275424),(1437,29319698112917294823981078),(1438,13577312604388730871887),(1440,12987052816778052313120),(1442,7121159369465101688971),(1443,8191340772507713495179),(1444,106114483200145),(1446,999917878962176135),(1451,1080949679992610849),(1452,10551929453568162258970),(1454,136905171419305),(1455,127558517186767),(1459,16712081601),(1460,279803768576604378913216659487),(1463,16175161566),(1471,1071986469458690123),(1472,869297544366366874),(1473,136905372827856),(1474,8670969628123868012742),(1478,67103500276667713489895563),(1481,9150666055327558607046),(1483,86441553765684210439553055),(1491,34155069322960886986653713),(1492,129757137608891),(1493,999917328870326407),(1498,134155184070813),(1499,999917878961037335),(1500,75264487762133718606119112),(1503,8191322730618527293575),(1508,1818831),(1509,999920078253801499),(1510,8377184878184582828580199610146858),(1511,9187541523578440220872),(1513,4169432579004432777248),(1514,132506923532469),(1516,999917328870269063),(1520,100957333602311148436799560),(1523,125359158263965),(1525,7600896314770914394139),(1528,175934544551968),(1530,1441205211435073561),(1531,999917878961135687),(1532,11142189231282564972561),(1533,106114684551325),(1536,1026919682631073959),(1537,1121527164267323593),(1538,8855364983771751915550),(1539,1017931727178678406),(1540,8892402627796627103889),(1542,194068164870176),(1544,3579082729848245288992),(1546,1026942225773945031),(1548,1925342),(1550,106115422830746),(1552,29319845722916825340444701),(1554,999917878961684615),(1557,29319845686869884500394006),(1565,999920078253408331),(1566,118761685508231),(1567,134156593627341),(1569,1099010266178748593),(1570,1121521666105204940),(1571,1794255),(1573,11678310534),(1574,70126036465887687812391086),(1576,136903963140277),(1577,15973703895),(1578,74961592138866218084008086),(1580,8412692696942423695502),(1581,129207381631133),(1584,68916963058801972490772634),(1589,10604142622),(1591,9150648031032437604531),(1595,106115422896298),(1597,10551929453568162258958),(1599,264946977058585738679398146062),(1600,869297543158374545),(1602,1121528812796502221),(1603,7637740263871517638790),(1605,869298093987979421),(1610,8855401009271242760281),(1611,12987052816778589241376),(1614,118211392790675),(1618,63169953139549035506647062),(1619,986376289995858059),(1626,75264524673631866286899405),(1632,116009685147786),(1633,8191322730068435910791),(1634,6973711486325084610614),(1635,16644694215),(1636,716158662817660982),(1637,35737752051741),(1638,68916963067818518601416854),(1641,39549279508159773321316679840215187594),(1643,29689028780049),(1645,981843547941068854),(1646,4464548965583463874585),(1650,1441187618846318624),(1651,932341339932188702),(1652,102816485294234),(1653,98967590600758),(1654,120409073991837),(1661,981904030141407378),(1664,8892402596457726746766),(1667,4827792908710909820252891741536394),(1668,29319845736440270149992480),(1670,842260551895662646),(1672,105563317993505),(1673,86865042743321),(1675,869298643206905910),(1677,932325396946477110),(1679,96768768688297),(1682,106114416058422),(1684,968361341193633816),(1688,8191327264457341853834),(1693,7932816107058786025568),(1702,1071980969417097350),(1703,11806208973588706598929),(1704,999886538719502471),(1706,968376734960574611),(1707,1071976021816295590),(1708,999886538987937931),(1709,124259244040358),(1715,1098998170074448028),(1721,130857051480199),(1722,999917878962102422),(1724,999919527356768410),(1727,132505916514461),(1728,14631485530),(1732,7600923336362504347663),(1735,8191345281055344517259),(1739,71939498793112749145948328),(1742,846779545893986443),(1744,8781496958631842013357),(1747,810742502202261534),(1749,999901932352168093),(1750,102816283992218),(1752,16711909557),(1759,995415378779332754),(1761,8818597626656576594058),(1767,1080977169931051089),(1768,716157561896435770),(1769,9150566928848098377817),(1770,1818799),(1771,132505715417264),(1775,12322906976431257542726),(1776,12322906976431257542670),(1788,1099010266178748588),(1791,1004388484850630684),(1792,67103352950441140932509842),(1794,1004399485672153223),(1796,8670969634721742692491),(1797,12987016787981905813536),(1798,2312459641490674747247342876098591),(1802,65289410719586457463455889),(1803,106114483224721),(1805,12765628834750780792858),(1806,1053944571010342955),(1811,15772401839),(1812,136904834940982),(1814,1121502421631352862),(1819,1080977166776803382),(1820,869293696008462390),(1821,927828388281180175),(1822,121510732152860),(1823,716156463526002742),(1824,7600761199081552486428),(1825,119311374590104),(1827,130305752514731),(1828,15973703839),(1832,7084252339176946802713),(1833,74962256325243355343700102),(1834,8191075032089131860107),(1835,71939794188743396533059756),(1840,12765628834200420999194),(1841,13355924648408021327914),(1842,36574175444396339576037408),(1843,1085498366040080557),(1844,1085498367650693293),(1849,124806650757288),(1853,1058449279075877039),(1861,1044953322795352199),(1862,71939166783244619765596315),(1863,136904432951468),(1865,810742502202212376),(1866,56825306493165181198278796),(1867,927847086958428193),(1868,1053941280395296874),(1870,1026919682631098536),(1871,999919527893639322),(1872,58034269170230913495998497),(1873,58035339135439730027274273),(1875,98967590600819),(1877,98967590600800),(1878,1121528813534429352),(1880,1121528813534380079),(1882,62871558931738411075223692),(1887,7896044219949998620695),(1888,100953939941839588544659470),(1889,1053947876525031457),(1890,8892330556458291216526),(1891,70729060313450381449445510),(1895,7121235940555579719776),(1897,47153494035810483368894497),(1898,869298093987979409),(1899,98967926177888),(1901,11806425149670160719904),(1902,1441187618913247257),(1908,16711983320),(1917,932333094467477639),(1918,15369502872),(1923,212947450041573385342862573574),(1925,8855279415932480438384),(1929,8781492448434943303822),(1930,999917878961627271),(1931,12765561280206010277919),(1932,27808651527885493341773846),(1934,16175055023),(1936,10551893420373096783894),(1937,86441406191725022686732313),(1939,16644915306),(1944,864795044787617948),(1945,29319845682389375690997777),(1948,8855419025868774957083),(1954,11584825526706189361181),(1955,8892357563211104788625),(1956,240188176272882659873069162527),(1959,15369650290),(1960,8855419053355559501905),(1962,1022423230030520473),(1963,1121495274805731382),(1966,34155733486838174628306976),(1968,29319808824921777947009053),(1972,16644522042),(1974,136352328040481),(1975,1818670),(1979,136349642842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2efc2d58d5910e9 0x38e41c789b90bae 0x1fc441883e70806 0x8d41158853116e) (w 0x2304108821f046e 0x2ae469242319022 0xabc66b87f0855f 0x86446042b18462)) (q (w 0xbdc158885285ef 0x3322158cccb116e 0x3cc09e8579184a 0x233400c86bf00aa) (w 0xe341cb83931032 0x88c11c8853116e 0x23145f382310422 0x3ce15888311182))) (q (q (w 0xaa4290841510e9 0x11c2eb813d0af2 0x167c08a88748553 0x356471f43178a42) (w 0xc5e4628be7062e 0x116409d81cf0b3d 0x4ee4628be7062e 0xc5e22c80a303a5)) (q (w 0x36c1d4c0731c7d 0x27425543c7840e 0x25a418b8cc9078e 0x23145f380470276) (w 0x36c1d482048277 0xe4446641d383a6 0x1cc06c86070d7e 0x2a446282051c7e)))) (q (q (q (w 0x73c100859e862f 0x2a40e98969062e 0xaa402a813b0032 0x4ee4628be7008e) (w 0x172445b8b491a49 0x3cc3f8813b039f 0x84411882b11062 0x332439a887481e7)) (q (w 0x82c06a809d0146 0x3546a88cc881ab 0x1b94153870e81ab 0x72c0e88e3f04aa) (w 0x36c1e380731992 0x35606a82af01c2 0x35404e80a309ad 0x12144778cea81ab))) (q (q (w 0x4ee02080451992 0x81430381d51c7d 0x33aa0e5c0a911de 0x56c4628607114e) (w 0x2a40e58cc9051a 0x73c09d80d50032 0x2a646280f30422 0xbdc45b82af10a5)) (q (w 0x2a605488311996 0x35605481c51021 0xf9c76a80531c71 0x22dc11b88c080a7) (w 0x2a440880f300a6 0x2a44088d1301aa 0x20445008d2480a7 0x3cc10888c1046a))))) (q (q (q (q (w 0x2302054c0530fe2 0x1fc405488b70472 0x33c463405380a6 0x35607488b68153) (w 0x3ce4dc815d0005 0x4ee4b58a470bd1 0x71630a86190695 0x15420e5c6011371)) (q (w 0x64410441cf8b9e 0x6c60d889be83a3 0x74e00c85dd1a01 0x4da0eac6bf05c5) (w 0xe4c00742018d8e 0x88c0094205871a 0x1b140294223910e 0x95630f87a68463))) (q (q (w 0x247a154c4491aad 0x2efc43d42af83d2 0xac62eb858d1ab2 0x163c1068479110d) (w 0x34ea17bc5d70422 0x8dc11443178282 0x8a472888ec8453 0x291444342298946)) (q (w 0xd2e2eb8bbf194e 0x1e6a034c5d700d1 0x1dda1d4c755045e 0x16fc2e1844d118a) (w 0x3fc36a43c7918a 0xfb634e860b0ea6 0x23243f88f4701b9 0x116646284cd099e)))) (q (q (q (w 0x1e7c2c2844b0c1d 0x4fc01886610d26 0xfb42d481ad0d46 0x5f400e8559118a) (w 0x1cb409181ee88ef 0x17842e187b5159e 0x214c356855b1182 0x14c0d681a90d46)) (q (w 0x23141f6817d003a 0xcc30744ab8b62 0x1b5435d801d159a 0x13c226bc17d118a) (w 0xd7c26b88750d66 0x135e46283ed0c16 0x12ae26b81710955 0x230424c8459166d))) (q (q (w 0x1a4c4ca841d1176 0x10a421680290ab6 0x107c351840d0d5a 0x16a423b845d035a) (w 0x1a7c1f684ab0ee6 0x7446280530c16 0x329453d402982fa 0x16a40b88259161e)) (q (w 0x5f400e8baa885b 0x2e0c0e388c888b3 0x29ec2c582a11176 0x1eac59d84c7085a) (w 0x214c0f7896b1182 0x1164091813f0286 0x14c20686ad0ab6 0x5f42d481710052)))))) (q (q (q (q (q (w 0x2a6c44d442d803a 0x225430280891c76 0x119c23688bb0f92 0x107c224852b083a) (w 0x214c2ac869503ee 0x1bfc0d180fd0206 0x5c4035842d10ea 0x14c3b985a908ba)) (q (w 0xa40be801d118a 0x10b64628a1b0207 0x2b3474589891135 0x6b40d4826510a6) (w 0x268c44d444980a6 0x1acc60e8dd5116e 0xf1c28f84490fb6 0x71c3da87710052))) (q (q (w 0x14c2ad88bb1182 0x104456781230896 0x5f400e8103085a 0xadc4ed4449918a) (w 0x179c1e388c70c6e 0x71c3d587e50052 0x14c2ad88bb1182 0x112445a801d0206)) (q (w 0x69c43a43c79192 0x3f461588530286 0xf1c22e835b02e2 0x10b42088acf0246) (w 0x7402988c9099a 0x40c46085b102fa 0x39221e3c8bb118a 0x48c666442d8cd6)))) (q (q (q (w 0x5c4216885303de 0x1ed4396817d003a 0x14c46288c10bc2 0x10b608185b10ab6) (w 0x11260298b2b1c79 0x48c2248e4910a5 0x1cb445a842d0daa 0x231446085e10f6a)) (q (w 0x40c2d8855b00a6 0x352216c3c70cd6 0x7cc02887f11812 0x48c40881ef031a) (w 0x125435d86d51302 0x21cc461845d0b42 0x1cb43b889691172 0x23042f087b50e3a))) (q (q (w 0x16c42ad8053118a 0x392442988bb0206 0x226a06ac3c70cd6 0x2b343f88e3b1a02) (w 0x9943a881f1081a 0xd6c3348b4702e2 0x10b4724885301aa 0x7445d83c70cd6)) (q (w 0x1ed4396802902fa 0x156c02988c10bc2 0x12d206ac1030b62 0x1b5413281230282) (w 0x1cb401485a108ea 0x231446085e10f6a 0x40c2d8855b00a6 0xd6e206808901aa))))) (q (q (q (q (w 0x7c413281a310a5 0xd6c2868171165e 0x7414e8089081a 0x1ed439689690052) (w 0x14c46288c10bc2 0x35408185b10ab6 0x3052014c0d50cee 0xa43308103118a)) (q (w 0xdec22789de8053 0x15206ac6530d6a 0x2314361815d188a 0xa7633882ce8207) (w 0x11b432c8e0918b6 0x5c459342cf8b96 0x2aac63088531c76 0x22da1adc8c500a6))) (q (q (w 0xef41f381c704ba 0x125c5c186e71192 0x9762e580530926 0xd6c26682911191) (w 0x22ec167828304ba 0x230400f855b188e 0x173c44d81030822 0x3b02148c15d0782)) (q (w 0x133c04785e51492 0x14c14185131176 0x16446442cf9136 0x27a42f28aef098e) (w 0x22dc18c83f70ede 0x1b9c67583bd07ce 0x14c32c8c5b1562 0x62459340598b96)))) (q (q (q (w 0x22ec4298e3b099e 0x16416785d50bae 0x22d444d841700a6 0x133465a88c880b3) (w 0x38ec0c48b27098e 0x17542eb88bb10a6 0xb3e029855b0dda 0x2304266889f1191)) (q (w 0x144a1adc4c70206 0x40c20b84690506 0x131c1ad88bb13fa 0xa4445f815d059e) (w 0x7c2e583c1116a 0xd6e46081031136 0x144c2158b850505 0xa721e3c4171336))) (q (q (w 0x226c32c8c5b04ba 0xef4483425d8b96 0x398c34c86970e5e 0x9744638e1d08c2) (w 0x2e5c635823d06d6 0x1e743f283c71176 0x1ed43d5872d0e0a 0x1f4167835b0bca)) (q (w 0x5742bd80590fe2 0x156c45a8291117e 0x226c46088c500a6 0xf04081801f0b96) (w 0x1643698bb480b3 0x574081801f0b96 0x7c2e5865c80b3 0xf200fc0590206))))))) (q (q (q (q (q (q (w 0x7c2c1425d8676 0x40c20b84110542 0x2afc1d5401f81e2 0x16543fb869b086e) (w 0x1eac3ce87b50e0a 0x3c60e387af14ee 0x196437389ff0c91 0x3c422e8461118e)) (q (w 0x22e446185b10c4a 0x71c3da8705116a 0xb6415d40f180a6 0x386c34d83ab075e) (w 0x1be439e80f11e2e 0x494382879d0de2 0x71c59d87b50f56 0x24c12e88c9099a))) (q (q (w 0x316445d84f3012e 0x14c45c88730112 0x19e40c48417118a 0x22d41e0857b1022) (w 0x40c1798853003e 0x3c602c855b1182 0x22ec3f880ad18b1 0x227c46484cd09b6)) (q (w 0x6240788b27098e 0x230446280530ab6 0x214c02c8103082e 0x7e1e0801f116a) (w 0x22fc2e78dd500b1 0x7e0ae83c1003e 0xf0400f802500b1 0x1662eb83c0803f)))) (q (q (q (w 0x13a078c33b03d5 0xb2414141038d86 0x976153851d1a3e 0x21ea148ced310f5) (w 0x8e600988870472 0xf62c0803d0839 0x1dd214ec7090ff9 0xf215dc4c703d6)) (q (w 0xf66eb81eb088a 0x1792164c6270215 0x1d6c7a742cf899e 0x3bf216cc2810f96) (w 0x382a1adcee90af6 0xd6c4a9436b8b62 0x231436386c11246 0x23c436282d886b7))) (q (q (w 0x231413f827b0502 0xf44201427b86b6 0xa06750888684ff 0x12ea16cc9bf0142) (w 0x9ec2ea814b133a 0x2844cd84bc8297 0x25d40c48b1286b7 0x2c34269841c8757)) (q (w 0x2a9424487b70506 0xac33b86130ba2 0x1ac0ef43c784f6 0x9ec1ad43d180c2) (w 0xfde0ce8d7886b7 0xf1a123c2470e8d 0x4040a680330062 0x105c3398b20878f))))) (q (q (q (q (w 0x169c72386e0885b 0x13d424480190172 0x31421682d10902 0xac0198031000e) (w 0x105c2098dbf029a 0x4041e385110a4a 0x381434586108173 0x120476284bd0032)) (q (w 0xac0198031000e 0x31405c87d30cda 0x149420b8dbf029a 0x2e608083c70a22) (w 0xc433681d309cd 0x120401883fe83a7 0x13140038511082e 0xf1c281802b0066))) (q (q (w 0x1842168c101029a 0xa3430383910c52 0x10b416880191c0a 0x104c29280b903a6) (w 0xac1e38dbf0a22 0x53406280310066 0x1244019c27b0202 0x31611187648173)) (q (w 0xa0c0e9ccc11ab5 0x88e01980b902fa 0x1754111883b0a25 0x5f414185010a9e) (w 0x74a111c0b90066 0x5f4141822308ea 0x1e20e9c0b90066 0xd3c66085df161a)))) (q (q (q (w 0x175433b854f0a8a 0x11443d382ec8447 0xfec33b85d500f2 0x126c28782ec85a3) (w 0x312c586841d093a 0x88c00382d119ce 0xd3c429810107f6 0x175433b854f0a8a)) (q (w 0x1cea168c27b0066 0x105c141868d1772 0xbe433d43c784f6 0x301c6738519078e) (w 0x148c6ad8d310062 0x40416885150506 0xcc2a785450baa 0x22d2168c1d30172))) (q (q (w 0x19ea1e3c8bf0756 0x301c17c80b30a32 0x175469882830baa 0xf1e36283c685f3) (w 0xffe01886a1180d 0xf1c2d683370cf5 0x1ac1238c0707fe 0x284262845d00da)) (q (w 0x19dc57b82f914f2 0x48c6988031028a 0xa0c08082d109ee 0x148c29384170172) (w 0x17542a2854f0a2a 0x16b2018c1d30066 0x356a035c21107a2 0x2e401982830062)))))) (q (q (q (q (q (w 0x91e1a683ba8063 0x152c036845116be 0x175433b834f098a 0x1941238c0680db) (w 0x1b603680070166 0x19dc036806315e1 0x153c01885450baa 0x3c64271406d8066)) (q (w 0x107422887a71ed2 0x16c433b834f0936 0x9ec1fd85d509ee 0x2cc1b784e28167) (w 0x74c168803100da 0x48c01985450a9e 0xebc1c287f0848f 0xbe63428375063a))) (q (q (w 0x23244aa83850f81 0xa142fc861505f2 0x6245658089096e 0x29dc3a1883b000a) (w 0x1c94394845d13ee 0xa162ea89750756 0xd6a17cc36f1ed1 0xbe41d5828508ba)) (q (w 0xfec0a584f7048e 0xb44018806d0166 0x15142a780b903a6 0x72a05cc1230066) (w 0x175405c84c706de 0xb44018806d0166 0xcc2a2854f03a6 0x3ad420e406d8246)))) (q (q (q (w 0x2841ad846b00c2 0xe8a030c27b1336 0x1844df86c1072e 0x514036821100a6) (w 0xfec2a78101000e 0xdba030c0330062 0x184111406d8b62 0x75c019803107f6)) (q (w 0xce73288cc8063 0x1372030c0311629 0xafc10240a18162 0x15d44cb40b184f6) (w 0x2ce13d85d50a92 0x57c00380610299 0xa030c007028a 0xec10240b986ca))) (q (q (w 0x9ec00381450492 0xee003814502b2 0x5641cb80f3017d 0xf9c0cd819d0492) (w 0x1c0a280610076 0x9ec6228e008077 0x105c2e280b880c3 0x52e13d841c8203)) (q (w 0x26020a6c27b1329 0x9ec50d415f84f6 0x4613d80108397 0x2a007c27b001d) (w 0x9ec5e7400b84f6 0x75e13d8c4483a7 0x198a111c27b1771 0x9ec4b4424784f6))))) (q (q (q (q (w 0xb4613d85c0850b 0x1a3a17cc27b0af9 0x9ec56a434f84f6 0xd9613d8be686b7) (w 0x2b4a1bac27b13ad 0x9ec6cb438584f6 0xeee13d86b4875f 0x3a721e3c27b0da9)) (q (w 0x9ec08f43d184f6 0x62e13d818a823f 0xc421ffc27b0eed 0x9ec36c431184f6) (w 0x24613d8090883b 0x266a216c27b0c45 0x9ec600443784f6 0x112613d88b2888b))) (q (q (w 0x35a225c27b1101 0x9ec15c40d784f6 0x109613d84248573 0x1342226c27b0899) (w 0x9ec2b2444f84f6 0x116613d847c88a3 0xfc2233c27b0cad 0x9ec3ea43f184f6)) (q (w 0x48613d812088d7 0x812182c27b0609 0x9ec1f6420584f6 0x35613d80d487db) (w 0x230201ec27b0079 0x14dc460427b8aaa 0x1b5c0eb802088db 0xd8c35784a106f6)))) (q (q (q (w 0x187c1f8802088ef 0xd8c35784a108ee 0x54c0dd815487e3 0x156c03641bb8916) (w 0x226400e804a80db 0x2c54018821a88ef 0x1b1c00e88fc8437 0x120644c847d8d8a)) (q (w 0x3214244c1d70435 0xb440cc81e08917 0x11f623e86ee83c3 0x101c20289671201) (w 0x170c12383fe880b 0x193c37083c50c7e 0x10143c48abb0c62 0x23ec205840706f6))) (q (q (w 0x23f433b86711206 0x1b1436086c71212 0x1016240890508fa 0x75a203c5bf0445) (w 0x102e1bd836f187e 0x3d12202c4051171 0x92c464447d8786 0x158c59d84c7099a)) (q (w 0x5dc675817b1022 0x22ec1c78395072e 0x284445a88c11062 0x174c02786c7136e) (w 0x103a240cc530ba2 0x7c2207c8b70d8a 0x5d224ac093030e 0x62a0bac405024a)))))))) (q (q (q (q (q (q (q (w 0xc20544978c8a 0x10ec02b8f068817 0x102459380eb0046 0x133404d8b691312) (w 0x742ed4023880a 0x3ae4b681ee80af 0x330a204c97903e1 0x28c10744998352)) (q (w 0x45e28281168937 0x4dc255c6c700a5 0x103a25ac01d026f 0x131c01085e5181a) (w 0xd8c11183bd0b7a 0x1bb415485830a52 0x390c2ad8395096a 0x741cc82a305f6))) (q (q (w 0x743498798896b 0x390c22684b4896f 0x12d61cc801d05f6 0x7434a8b350899) (w 0x35d225dc67104b2 0x113600e814b089a 0xedc1d88b6f069d 0x96400e80070862)) (q (w 0x395c14783d0869f 0x19c4301874d0c66 0x10441b486328763 0xda415683d086d3) (w 0x15640bf83b10f62 0x984284817903f6 0x124c2348471078a 0x10442ce86590c8e)))) (q (q (q (w 0x7428b84bb089a 0x5fe1a7867104b2 0x2f52156c57b1045 0x2bfc02743698882) (w 0xd4a1dbc5cf0763 0x291c39687ab192e 0x133c3d485390f1e 0x212c403859302ee)) (q (w 0x13c2e888e310da 0xedc2e980870b9e 0x283c2e7804f0d7e 0x22ea1a9c5cf0ba2) (w 0x1792220c72d16b2 0x32d417c444d8bee 0x17dc2f085b102c2 0x586376844d098e))) (q (q (w 0x156c2d886c306dd 0x11363ba85e50bc6 0x2fac22087b502c2 0x13c2e885870116) (w 0xedc2e980870b9e 0x1744226416186a6 0x1792220c5d3010e 0xbe2226c78f0a72)) (q (w 0x1b0c1bd836f187e 0xedc1a984410b62 0x399a234c5cf009e 0x1bb41c88755065e) (w 0x178c26384cf0732 0x173c027844108d2 0xedc00c85d3010e 0x13ca1a9c16106a6))))) (q (q (q (q (w 0x1fa40bb89a116b2 0x22d21dbc7f30fd6 0x11060468c7b1342 0x173c234c5d31421) (w 0x1cb41db81610882 0x13c04383530f6a 0x11062e885d30b9e 0x37fc0468c7b1061)) (q (w 0x1ed439683b70882 0x17442c3816106a6 0x174c04385cf009e 0xd4e3748dfe82c3) (w 0x23429789a11d7d 0x17bc1a98a11076f 0x173c02785d10b0e 0x11062e98161010e))) (q (q (w 0x133c238c5630bc9 0x22e430808b1016 0x124e027847115fd 0xc7c192898b0385) (w 0xf0c6a78ce5019a 0x25ac3b387250e3e 0x133c57f40cd880a 0x25ac3d5804f0926)) (q (w 0x2074267844c8387 0x22c396808d0386 0x584220896b0f56 0x174c2e7804f010e) (w 0x2d9c473408b8b0e 0x373c26a84d9019a 0x21f44688beb08e2 0x22c48788171222)))) (q (q (q (w 0x21c2e7804f0ba2 0x25ac3d581610ba6 0x11c4404408b8882 0x1eac045883f1c82) (w 0x13c2e8844112d6 0x5842e980870b9e 0x22c238872a8117 0x173c02785d3010e)) (q (w 0x1cac2678a0e819b 0x173c04585d1019a 0xd4c1db8a1e819b 0x161c3da872d0bde) (w 0x174c043804f0ba2 0x70e2e781610116 0x33440e82cf102d 0x174404585610386))) (q (q (w 0x5842e980870b9e 0xf0c0b182ba8117 0x1d9c1298b670fea 0x84c59d896b0eea) (w 0x1fac3f481770256 0x1ff414e87e70fe6 0x174404381610116 0x22e2e7804f0ba6)) (q (w 0x7ac1a38db108b1 0x22c46485b10496 0x1eac2f084cd098e 0x173c02786c712d6) (w 0x17444288c04819b 0x3c400241638ba6 0x3c602788551e46 0x7b4078821302c5)))))) (q (q (q (q (q (w 0x173c02785d3019a 0x33626684c70116 0xadc36180d51089 0xcec002809b0372) (w 0x211c09581eb061e 0x161c0668dff1066 0x131c04585cf009e 0x2f5441040cd899a)) (q (w 0x30844e882b70b62 0x20540028e930786 0xd2419d83470682 0x208c0bb81eb061e) (w 0x33440988091016 0x22c2e984c7099a 0x22d41098a108117 0x173c02786c71062))) (q (q (w 0x17943da872d0ba6 0x13c04586c71022 0xda4212408b8b9e 0x23d479c866e819b) (w 0x3561de83d307ba 0x3c600183630f21 0x58e56586771a0d 0x208c46480d501e1)) (q (w 0x58c0a18869027e 0x7400384310056 0x2694684402b869e 0x15ec5618bb50832) (w 0x1e442ad893506f6 0xac2ac84f7184a 0x24d42308431003a 0x12a4001834f12aa)))) (q (q (q (w 0x2f2448b402b927e 0x17d2015c01d0056 0x26947998803013a 0x3c2c442878d1606) (w 0x24d44aa8461000a 0xf64162870681ab 0x6ac0d6877881e3 0x26a436182568357)) (q (w 0x4a446441b9924e 0x10720e1c1a310d2 0x17842d885b90afe 0x25ac26584c90f56) (w 0x245c0e181ef1676 0x2bf420f855b193a 0x223c07285590aa6 0x41407e81711292))) (q (q (w 0x66442382190b9e 0x24fc20281a310d2 0x70e36288c88347 0x249c0d182ad0d29) (w 0x232407e86c70f22 0x6e20d1c8c90d8a 0x11fa0d1c1a30b9e 0x1434583825908d6)) (q (w 0x249c28385cf07da 0x232436386c50f22 0x11aa0dcc1a3001a 0x249c2e787db160e) (w 0x96446487910d8e 0x70c195850703f6 0x68e0d1800d0012 0x1b1c01b8787124d))))) (q (q (q (q (w 0x68e0d181b883db 0x87207fc0ff0765 0x1e1a0dcc93f0e6e 0x7a417686c50af6) (w 0x1b1c464892703f7 0x1b140f642139192 0x269458185e0843b 0x94e108858c8497)) (q (w 0x92e49f87370495 0x1b14493825303d9 0x8720f6c8c90d8e 0x7b4464893f1606) (w 0x1b1408441ed8426 0x7b446f81098342 0x2fd447a421d9192 0x92c3da87710096))) (q (q (w 0xcac35383bd0d12 0x24fc10e89270d86 0x208c0d1800d0012 0x7b446f81a10426) (w 0x84e09c855283db 0x742ad80ff0aa5 0x3fe3c887590a12 0xef41f3866f11e9)) (q (w 0x1eac2f085b106c6 0x7bc3fd896b108e 0x84a10ec21f0252 0x3fc10e88230af6) (w 0x1d6400e85090f22 0x21a40d189351192 0xe207fc93f03da 0x101437c4039880a)))) (q (q (q (w 0x92e20286fa8427 0x1dfa14ec4051355 0x101439842ad880a 0xb1620286f08577) (w 0x1e8a167c4050de9 0x1014328431f880a 0xd06202843e864b 0xa22074c40501d1)) (q (w 0x10143124289880a 0x5ce20281728693 0x23d20ddc4050375 0xf741e989a51822) (w 0x43774353877a 0x1b5c17d86b10bfa 0x359c29485230bd6 0xda61a9836306f6))) (q (q (w 0x1d642bb821b0005 0xd8c1b483650b0e 0x23d21a9c58706a6 0xda65818b57072e) (w 0x1bbc33b800306c5 0x8441a98c95003a 0x161c1e78403072e 0xedc17d8094876f)) (q (w 0x9fc1b443b7871e 0xedc2ad83530422 0xe5c19c809484ff 0x9fc200838f072a) (w 0x1acc06a893e812b 0x9400e86dd0772 0xf4c23382431e16 0x3c2c1af8263183a))))))) (q (q (q (q (q (q (w 0x9433b8916804b 0x96003801d0dde 0x68c07f8b811e71 0x3563bc832b01fa) (w 0x340a283970f21 0x28aa06ac86901aa 0x7b43bc8f0b004a 0x6ac1e3402581aa)) (q (w 0x24fc04a879081ab 0x9601280d5126a 0x6bc35682470c99 0x9400480071192) (w 0x67c015409583d2 0xaa04ac025012a 0x9404a88690352 0xae0158024812b))) (q (q (w 0x4fc0a180610f21 0xac0be83c7160e 0x740128009012a 0x272c02881ee804b) (w 0x1dc4396871d01d2 0x232441185e10f6a 0x16a4091813f0b62 0x744478949078e)) (q (w 0x894356855b02fa 0x54c0df85e08057 0x1c9c4b587190f56 0x894094866f0a86) (w 0x208c09f8baa80a3 0x5c40cf884700a2 0x24fc01288f50056 0x5f446486ad0ab6)))) (q (q (q (w 0x1264434402b803a 0xae00e840d0056 0x33744ae81d70f4d 0x4f44388823077a) (w 0x2c1c49f802511ea 0x16a42d880d50d76 0x1de4359801d02fa 0x14601581ab0346)) (q (w 0x33a409086790e9d 0x73c20f873f000a 0x5140c6815f1006 0x245c028886905b6) (w 0x1acc22e84750b62 0x16bc2d48b070246 0xac0d580d50ef2 0x9447a801d127e))) (q (q (w 0x21a2015c1a302fa 0x2d5c20c822510c6 0xdba028c93f11ea 0x1e44015821b0006) (w 0x156c1a9879080c3 0x24fc015893500c2 0x20a012c02500a2 0x3401d402b803a)) (q (w 0x14615782988077 0x2efa030c6750581 0xf841e640838bae 0x3562cc8ea2812b) (w 0x18e205cc0b91b7d 0x87c0c040fd84fa 0x3c613e80f081ff 0x6f200ec01d0ec1))))) (q (q (q (q (w 0x1a40284121845e 0x6062e787da80d3 0x1e20c6c5d50891 0x342fd40798cee) (w 0x178c2da83408347 0xc645fc41ab930a 0x5c0c381ba835f 0x7bc4e585e10bca)) (q (w 0x1c6c38189e902aa 0x4a00bc129043e 0xf7c3aa41878ae2 0x89442a41bb87c6) (w 0xfac0f341bd919e 0x133408341bf80f6 0x18a42bd8c2483db 0x15a131c415027e))) (q (q (w 0x175c2ea85cf18d6 0xa0c601822284ff 0xabe36288ba8533 0x175c2e785d500ae) (w 0xb6e1a387108583 0x1bb462d875d0531 0x175c2e785d500ae 0x7c404b84f88533)) (q (w 0x1d8c13483c88633 0x49c2da834102e6 0x117c399829c84d3 0x291c25884af0842) (w 0xc8413485e30f56 0x7cc09383f907ea 0x1dc439684951362 0x133423d856d0ad2)))) (q (q (q (w 0x185c1928b3c824f 0x25ac4e183270642 0xaec2c487bb03e2 0x12bc6f080c90bc6) (w 0x49c3c787b50fb2 0x49e266856d0ad2 0x1f646ef83250d05 0x7ba134c9770f1e)) (q (w 0x185c0c186850e46 0x99c13581750496 0x1ccc3dd842104d2 0x16d41a483410576) (w 0x24c266856d0ad2 0x13e20c1c127012e 0x1c9a133c5e313e6 0x7ba07bc10f01ee))) (q (q (w 0xb22087c49502ea 0x3a9a0bac8c91c52 0x368473d825d05e2 0x84a12ec15d0dda) (w 0x25d41378097024a 0x97445a8ce51362 0xc3c1938321077a 0x268c1fc83f5000a)) (q (w 0x125433e86c510e6 0x178c3da87710e5a 0x43c0d54125899a 0x1dbc0c4896b13d2) (w 0x33141fa88b50ece 0x52c32c86e7077a 0xa0c35b8611084e 0x18845ae8afb0546)))))) (q (q (q (q (q (w 0x9fc2d88db10736 0xfbc0ba84cd10e6 0x15c362815d003e 0x53c2eb85cf0baa) (w 0x9fc09282c10dda 0x7c1f781750582 0x175402b86c502ba 0x4960a785d70b9e)) (q (w 0x26c441880f11169 0x18400240f188f6 0x3c4044809b09e6 0x20c2078c7b50e5a) (w 0x1b4423d87ef06ca 0x1bb400280350136 0x20c41b28298806b 0xd410188b515ae))) (q (q (w 0x1bb414188c71806 0xe5413f838f19d6 0x175c2e785d500ae 0xb045b388c9099a) (w 0x16c40788e0a806b 0x133401a865b0dce 0x33ac5b383e51192 0x4942078395071e)) (q (w 0x1b14160827f02ba 0x175c2e785d500ae 0x175402b86c5117e 0x230a01ac5cf0bae) (w 0x15c01a80f18d8a 0xd62eb85cf0baa 0x4964758189119d 0x4d20bac6c51021)))) (q (q (q (w 0x25d404b8135859e 0x231a0d5c4951362 0x377c675820398b6 0xa2441884390722) (w 0x3242d8851b0b6e 0x1e2c3d585e30bca 0x326461872912d6 0x33ac12ecd7f0531)) (q (w 0x16c42db88310722 0x5743628399117e 0x175c2e785d500ae 0x13cc03088c684d3) (w 0x18623d88ab0112 0xa0c0c483151169 0xd9421a86870632 0x33ac030883104ba))) (q (q (w 0x230c43980190722 0x57445f83990192 0x1eb452786c50d7a 0xd40ba82690bc6) (w 0x175c02b827f0582 0x18629a85d50b9e 0x1fc419d81eb02b9 0xd40ba80191192)) (q (w 0x17542e785d700ae 0x18426784cd098e 0x175402b86c50582 0x230201ac5d70b9e) (w 0x15c01a80618d8a 0x8c42eb85cf0baa 0x17542eb85cf00ae 0x4fc02082fc806b))))) (q (q (q (q (w 0x3262cf836480af 0x5d60418a4509bd 0xbb212ec15b0669 0x1d7a134c053043e) (w 0x38b2135c01308f2 0x15cc275427f9692 0x267c13f89c08533 0xa76134821f04ff)) (q (w 0x5044e686c50765 0xc61d281110062 0x1ffc2c680a104d5 0x20ca088c211006a) (w 0xc4105880513f6 0xa7408880ab0106 0x8d40298211006a 0x2a72018c2690456))) (q (q (w 0xe544198a5d071e 0x21e40c9870c8223 0x4441c78b4907a2 0x44613483950456) (w 0x2d241c786c501ad 0x9ae134839500a6 0xd40a082570411 0x140a880ce853b)) (q (w 0x174229830f066e 0xa743bd809d0416 0x30644238845099a 0x5d441e86c50aaa) (w 0xe54088826b15d2 0x14c10880350106 0x33e01882690456 0xd41068e5508f1)))) (q (q (q (w 0x7fc2a941118422 0x3f429883fb0ae6 0x6ec3aa8c8b05d2 0xe542c6838f006a) (w 0xf9c0d140fd8006 0x3f4375818700c6 0x4442c6838f006a 0x9a406787ff0062)) (q (w 0x61a018c211046a 0xc40ca846508b6 0x33c3ff858d0222 0x87c134827f0422) (w 0xe3c1ca8e928063 0x267c4e08b490062 0xdfc1b981f6819f 0x14c0678f7681fb))) (q (q (w 0x1a43ff40cf8062 0xf8c03181a280d3 0xe5478a8e93030e 0xd431681110b1a) (w 0x33c034838f0422 0x2dc0c341758062 0xe140c340b78142 0x75c08e8b8d0102)) (q (w 0xc1c781750ae6 0x44405b861d0462 0xd4034862d0b1a 0x97401880cf0422) (w 0x44411880b70006 0x33c034858d0c5a 0x84401a80310c3a 0x163401a87e28063))))))))) (q (q (q (q (q (q (q (q (w 0xc5c3af888680d3 0x2062c680350142 0xc5c02d837d0345 0xf9c01a82090416) (w 0xcc4001825c80b7 0x100c60c86eb04f6 0xbdc040803507ce 0x64c0ca8191110e)) (q (w 0xc410880690b1a 0x16e018821100b6 0x35546e88a93110d 0x2060418035074a) (w 0x8c43a582ef1acd 0x3b5c76a40a1939a 0x2041a580a11572 0x89c3fe8211001a))) (q (q (w 0xc440e805b107e 0xd0c19e87848143 0x114c15580d8816f 0x82c02e80a1016e) (w 0x1ff40418035013a 0x207402d883f044e 0x1d2202ec2110062 0x1b1408284fb04ae)) (q (w 0x17418b88870412 0x20fc11387fd0106 0x14c108803500b6 0x3b3a02dc031103a) (w 0x17601882111692 0x84413c83950669 0xe3c51e405d80ba 0x1741a1833d1d56)))) (q (q (q (w 0x270402d80510062 0x1461c9803180b6 0x112c03e89c70365 0x229c06c80e1040a) (w 0x2fc08d816502b2 0x6fc008405b806a 0x108c063405d822a 0x78c03e80730296)) (q (w 0x56478a82950aae 0x2fc02d811b02d2 0xf9c563838d00ba 0x5a478a405b806a) (w 0xd403d827303ce 0x39cc11883ec80bb 0x286018838d00a2 0x105445382d100b9))) (q (q (w 0x17601a82730082 0xb440b289c701c5 0xec0ce81e303ba 0xd4050807b00ba) (w 0x17610883e70062 0x4540f085791c29 0xc41f3805d0272 0x5b42a9405d8422)) (q (w 0x3e474a8311020a 0x4e408a801100f6 0x2fa050c035001a 0xa1445440b78192) (w 0x2fc05b815f02da 0x2e421b80e2816f 0x5942a9805b03b6 0xd405b811b02d2))))) (q (q (q (q (w 0x2a5a02dc38d0142 0x16c09f803b04e6 0x844018838d0142 0x32041f3805d00a2) (w 0x296201dc2110062 0xc41c6823101ae 0xec19e805100a6 0x369c10c8eaa8077)) (q (w 0xec1c98e170f36 0xc41c680310422 0xdd4059821a8077 0x2c00780c480a3) (w 0x286213814a80bb 0xe8a059c3970061 0x2cc01d80530d82 0x4c28485588077))) (q (q (w 0x278401a8efb0972 0x10340014013827a 0x172c3bd40b38182 0xd6c2848887045e) (w 0x3bec25c80130ab2 0x13ec11d89e100c6 0xc401a803b027a 0x19e405940138422)) (q (w 0x8444f080630026 0x13ec01880350476 0x2fec1d440138076 0x8441c9846d0606) (w 0x112c33b80c08167 0x4c50087d70166 0x8444f0806309f6 0xc401a803b0476)))) (q (q (q (w 0x2ce1c980108027 0x4e02986c50025 0xd8436286ab015d 0x320455c80b304ca) (w 0x14c1c680130106 0x8ec10889e100c6 0x4e01880350076 0x3c52018c2ed00a5)) (q (w 0xc201dc0350af6 0x1562018c03b03d2 0xee01a80490f7e 0x126070849f01b1) (w 0x84401a80310419 0x20c68840318286 0xc601880130422 0x52c00584291511))) (q (q (w 0x36a031c07d00f6 0x84401a80411e2a 0x1c040188013137e 0x1c02059c0310026) (w 0x18a05bc0310026 0x10402b816f0236 0x2cc05b813f137e 0x16b401880130422)) (q (w 0x235a031c0310026 0x1b0402940b3837a 0x2fe2bd8f6c816f 0x1c0401880630026) (w 0x26fa031c0310026 0x1c02062c0310026 0xc400980c50082 0x31624e86e68083)))))) (q (q (q (q (q (w 0x15c153800b05ce 0x3c5420a814b0092 0x10409f816f0236 0xd403185ad0e02) (w 0xc41088013137e 0x10545a6814b0202 0x46c21b8009006a 0x104108813f02de)) (q (w 0xc44df85ad0e02 0x1b82020c0630026 0x1040af849d050a 0x4c01880630e02) (w 0x6dc0b481de8093 0x1241c182df0ee6 0x16b400480070422 0x127c0a6857b050a))) (q (q (w 0x1c04020857502be 0xf74009803100c6 0x31400980310b5a 0x104031815f050a) (w 0xc600980310e02 0xd428581990179 0xa02020c0130b5a 0xc401a804107ee)) (q (w 0x362024c0130b5a 0x52c0078047054e 0x11bc08c811b090a 0x1cc035819d00ce) (w 0x84402082810b8e 0x26fc2d687010062 0x220a020c0490026 0x21ec11b84a31a52)))) (q (q (q (w 0x29140188013110e 0x2232024c0410422 0x15e01a8211027a 0x15c1088ca71a21) (w 0x12602080130092 0x81c04e8291110d 0x1241148221027a 0x29140188013006a)) (q (w 0x2a62024c0410422 0x1240d381950522 0x4c1088041148a 0x7ec02940418062) (w 0x10400981b50452 0xd4108820c8093 0x844024820880af 0x4c114813d006a))) (q (q (w 0x12404e820c8093 0xd41148221027a 0x1a2024c0130422 0xe7a031c0490422) (w 0xac411b82330d8a 0x12402980130422 0x14b42dd406b80c6 0x1ac05ec013027a)) (q (w 0x12401a8d5900c6 0x1ae6ac80bc80c7 0xd403580ab00ad 0x1ae0c8863480af) (w 0x2f403582310005 0xe72035c211027a 0x1b1413a80770572 0xc4009825304ca))))) (q (q (q (q (w 0x1ac01a837700a6 0x124020806300ae 0x18c362800280c7 0x124029804100ae) (w 0x15e024821100d2 0x4c01882530471 0x4f4108803503a2 0x12402b80131a22)) (q (w 0x15e52980c28093 0x18e1f583e9001d 0xb8c035c57b06dd 0x4c38086c10d8a) (w 0x111c02983650157 0x2f602480130b5a 0x1c02062c0350ab1 0x31e0248013017e))) (q (q (w 0x1b1401a83fb0aa1 0x10405c80aa8193 0x124063855100a6 0x14c06480bd006a) (w 0x155a055c0bd018e 0x2f406380ab0272 0x4c0248701006a 0x13840af821a8157)) (q (w 0x1240098701137e 0x11403140ab8156 0x79c14a80b981b6 0x41447240bd83be) (w 0x45414585530296 0x167a063c0350272 0x2fc06340c98af2 0x4c10880c906ca)))) (q (q (q (w 0x26fc08a81390092 0x4c2d680490026 0x19541b240bf8092 0x1042d680350006) (w 0x31e024821b0026 0x10405582110179 0xc405f828100e6 0x4c02489bf0b5a)) (q (w 0xa9c07140bd818e 0x2ac1088063008a 0xc405f828100e6 0x12400985ad137e) (w 0x52c17582b280c7 0x37c0228047001e 0x18c163829501b6 0x31c05e81190236))) (q (q (w 0x16b44df828100e6 0x10401880130422 0x11e05f80ab0092 0xb1c0f3829502cd) (w 0xd944df85ad0422 0x1cc02085790156 0x16b401880bf0502 0x4c0248047137e)) (q (w 0x193c187825a80c7 0x1bcc25383231d86 0x3a5c00286bd0006 0x19c032809f052a) (w 0x2cc055808905b2 0x15e40a58041070e 0x1cc2bd82e30aea 0x16b401880bf0502))))))) (q (q (q (q (q (q (w 0x4c0248047137e 0xa0403980630172 0x84405f85ad137e 0x2ac02480310026) (w 0x10600980490e02 0x11e08c83d503b9 0xf6414d87210501 0x104018821100f6)) (q (w 0x4c4df85ad0e02 0xf741dc80408093 0x10400985ad0336 0x18c153805e80c7) (w 0x66c023800f008a 0x16b438080410422 0x3e0248013137e 0x4402282a70621))) (q (q (w 0x4e408a804703be 0x8440078281032e 0x16b438080410062 0x3e0248013137e) (w 0x52c0088359022d 0x4e408a859f008a 0xa040af8305032e 0x124007807300fa)) (q (w 0x84438085ad137e 0x3e02080310026 0x4f404080d50411 0x84401a82290442) (w 0x10400780310026 0x1a411b82b08063 0xc443184a31a22 0x8440098041001e)))) (q (q (q (w 0x35541308642801f 0x356416e8143047a 0x321c6034013806a 0xae2018c08304ca) (w 0xfb4001827500ee 0x99443a80af0d8a 0x163401a8d590062 0x4e009823d0106)) (q (w 0x1c053842f19a5 0x106007876a8063 0x3c9a022c0350ddd 0x26c0834047872e) (w 0x17e09c82648093 0x231c36280bb0ed5 0x19dc022876a80c7 0x114420983fe80cb))) (q (q (w 0x219c0d48b0703ae 0x71c3da872d155e 0x1b1444c817d12aa 0x11c41088c70082) (w 0x19448a8063000a 0x2b8a034c76b006a 0x1e0474c81a90d66 0x1ab41c783951c02)) (q (w 0xd446386c502fa 0x19429e80690ab6 0x1dac01a8063008e 0xdc27783fe80d3) (w 0x12443340778d8a 0x255414c84cd00ee 0x1b142aa83ed02fa 0x1dac01a806911ba))))) (q (q (q (q (w 0x19448a88c70082 0x2622024c063000a 0x1402087c500da 0x4a4032891500c6) (w 0x1a60238821118e 0x43421e801b08c5 0x2c5c0a981550226 0x20844a2888b1262)) (q (w 0x291c3da871d008e 0x21142db85e30f56 0x1b140348867110a 0x13340208933118e) (w 0x1dac01a889912aa 0x6e03289150092 0x23c10582451001 0x18c002801b0112))) (q (q (w 0x1a44338065122a 0x1dac01a889912aa 0x22c200dc8c70d8a 0x6942c8878109ee) (w 0x114302801b02e2 0x178c3d5879d0212 0x219c44288450b6e 0x24cc46386c500d2)) (q (w 0x22644aa84cd0082 0x2454024876b006a 0xb4069401b80ca 0x5c424d820f1002) (w 0x10c42ac84f71666 0xb601a80410286 0x222c5a280391001 0x219c0238821128a)))) (q (q (q (w 0x1c7446386c500d2 0x24cc2db85e30f6a 0x22644aa84cd0082 0x156c0328915006a) (w 0x1243b581d70906 0x15143cf4039809a 0xb43c081a50072 0x42403180050036)) (q (w 0x219c44288450b6e 0x24cc46386c500d2 0x1dac01a889912aa 0x3d200dc55b0092) (w 0x2d1409688010112 0x20844638041034a 0x48c0318005008e 0x2ccc0b887e08073))) (q (q (w 0xb42ac84f7069a 0xe2401c87810862 0x1042ad801b0246 0x16dc0848063000a) (w 0x1a44338885108a 0x231c362889912aa 0x124499876b006a 0x1e041e78d9c8037)) (q (w 0xe5461e838f1d32 0x1a443381090036 0x1dac01a889912aa 0xdba00dc8c70d8a) (w 0x219c00d88dd006e 0xc44c895500d2 0x19446380410d8a 0x6e024876b006a)))))) (q (q (q (q (q (w 0xd4304402d9e4e 0x2a3418086b08073 0x1062cb80350002 0x152022c61f0395) (w 0x11e01a80390ac6 0x152024c37b0081 0x11c0104063806a 0x1241b74021806a)) (q (w 0xdbc02287a6808f 0x1cb438e80e8808b 0x2cec3da81850ee2 0x964066404988e2) (w 0x125c1ec818a80cb 0x1b601a89b880d3 0x2a3203bc0350781 0x1ee0368c510b36))) (q (q (w 0x10403ecb231169 0x12d445f803f0b62 0x1fec418839b0392 0x1b1c45f80211182) (w 0x122020c06d096a 0x2c8467585bd098e 0x22d404585c7007e 0x230c439812b0042)) (q (w 0x9b41bd85d11176 0x21401e403f80da 0x72c0038667176a 0xaa4575802f0776) (w 0xa8c15582a70c22 0xfc03d8ceb0c42 0x230450681e90dda 0x390c136837b0ba2)))) (q (q (q (w 0x1b40958041008a 0x1dc03186c7006a 0x9f413b839a805f 0x164421402f805e) (w 0x342201ec02f006a 0x3f40ad84f70b62 0x230445d84610042 0x9b401a86c70ed6)) (q (w 0xf4031802180da 0x12d41cd80351b02 0xd4234806d007a 0xd4508403d805e) (w 0xbc01e85d9007f 0x252017c035026e 0x154361806d04da 0x1b1c03e403d806a))) (q (q (w 0x16c41f88a111b02 0x154025816b07ca 0x1b0c25a803d0122 0xbc01a805500da) (w 0x2c842e38480807b 0x12c13680451c86 0x1b43768b6706f6 0xf403b8035005e)) (q (w 0x11840ec854c807b 0x6c3f885b11886 0x2ae40b589cf07ca 0x1bb45b3837b04da) (w 0x33ac2ec88bb00b2 0x360436380211182 0x12d42ec803500aa 0xbc03685d300b2))))) (q (q (q (q (w 0xd402a84ab007a 0xf9419884028037 0x6e00d80388043 0x22fa017c97b1259) (w 0x111421940398d8a 0x3d541c9800b8016 0xd4376838d0d22 0x4402e403d8036)) (q (w 0xe4c0d880870d22 0x1bb400540118036 0x3d84418400b806a 0x1b1c6c088c1116a) (w 0x6a020c035009e 0x26dc02740498722 0xbe412a4059806a 0x6c0b5875d06ca))) (q (q (w 0x124048805d80ee 0x16425a803500c7 0x13a03dc0770082 0x1f603d803503aa) (w 0x1ec01a80630b59 0xfc03b807d096a 0x222447483ae807f 0x441c983370bba)) (q (w 0x6401a86ed0422 0x1a4404840118036 0x1dc00d8035071a 0x18c008804080c7) (w 0xfc03b8059096a 0xd4508801b0032 0xfe02480588023 0x1bb430c832f1cd1)))) (q (q (q (w 0xfc08f801b0032 0x1dc02c84b50022 0x20c456b88c88083 0x1dac02988bb116a) (w 0x96402e86c71b02 0x176401a804f0716 0x12d4008803f023e 0x46020807700b2)) (q (w 0x4600880350761 0x1dc13c80690055 0xdec00084b68057 0x12403b84b5008e) (w 0x2a000c01100da 0x170c17c400b9ce6 0x1dc00d804502d6 0x174401f800b00b2))) (q (q (w 0xa1c1b640118002 0x9dc1478333051a 0x6403b80350dda 0x4400085d10036) (w 0xfe000801b02c2 0x6c008839900b1 0x1cb43d5844c8023 0x133c297808d12d6)) (q (w 0x154020c6c70fe2 0xcac6d64047806a 0x3c4c19680a51d1a 0x1dc37682bd09ca) (w 0x126000801b0032 0x12400d83911ead 0xd402a86c700b3 0x11e0368011008e)))))))) (q (q (q (q (q (w 0x133c29d853f1495 0x16409987f109e6 0x42e880470266 0x1b4008803500aa) (w 0x15400085d10ed2 0x42e98a11006a 0xd402a8aff006a 0x2c14687ce808f)) (q (w 0xac4df80490ba2 0x174c02385ad033e 0x6400880770002 0x12c01f400b8036) (w 0x174400d8019007a 0x600580350002 0x2262005c66b00c9 0xe042a940118002))) (q (q (w 0x66000801f118e 0x48c099817f009d 0x57c09488268037 0xae2ad89431676) (w 0x17a01ac25f1ab5 0x1b7c27b8b2d17b2 0xa8422e8089031a 0x27f402184c3082e)) (q (w 0x10ac10d81e90f26 0xca4204403d8002 0xfe0c48593100e 0x29d426d8089164d) (w 0x42ad8943100e 0x11e04480508087 0x3752024c0110f21 0x17600280598002)))) (q (q (q (w 0x1cc1658aa700dd 0xeac3be802708ba 0xd3c00e84f70a12 0x7633c81e904b2) (w 0x256415a8bf71bbd 0x293c3c5848d003a 0x1c9439485b70ab6 0x28f44ba8c2b1676)) (q (w 0x47b481891372 0x377c21c81c6803b 0x1e843ce878b0f56 0xd243cb84ff056a) (w 0x16cc049831f0496 0x25642308f491122 0x7400d8131025e 0x233401f8473000a))) (q (q (w 0x13344db8951112e 0x3da40c48a0b147a 0x3ac26082ac803b 0x16cc2da856b1386) (w 0x25d46158b3b12d6 0x3bc05a40278312 0x1eac15a81c71682 0xfe392896b149e)) (q (w 0x259c1df878b06e1 0x107c07680e70dfa 0x155c5e981ab055a 0x1b34365856f0ad6) (w 0x9c09186c10ab6 0x13347a485b50b66 0xe042ac405f8002 0x1fdc3d5841f0f3a))))) (q (q (q (q (w 0x16d401f805f038e 0x5fc46384611e92 0x230c43980270246 0x3da4266801d0d82) (w 0x28f450589b9136e 0x460c401d8002 0x3d447328f6e804f 0x400e8939125a)) (q (w 0x76024815d0022 0x1440b1800d0289 0x19dc056803106ea 0x136c59340318002) (w 0x29d436080890fe2 0x156c66387910086 0x233201fc001147a 0x131c2708e650056))) (q (q (w 0xfc0188005007a 0x1e4433b81e9147a 0x6244dc821b198e 0x86c5c9825909c6) (w 0x444dc8f69198e 0x28e400e867702ba 0x894007872a803b 0x2dc47c402b803a)) (q (w 0x13a00ec01d0056 0x4377402b8d8e 0x257447f80748063 0x446ea80051236) (w 0x401381e905c6 0xfe0008bc8807b 0x1b04014403d807a 0x57401e80439372)))) (q (q (w 0x3c7200eca39003a 0x398445d403d8002 0x7b2024c8bf118e 0x17e4ae89430002) (w 0x7ac16d833b1d59 0x22ec09d87d080c7 0x1b1400081c50fe2 0x19600e86c3009e)) (w 0x1fc445d834514a9 0x428a841f0d8a 0x19436b86b70206 0x19600e80110eea))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,995415378846400626),(2,1425454),(5,1085496717443973234),(7,1761313),(8,241),(9,118208171581585),(11,8701401337294232517351529311887385),(12,57493857433904421848078933768557477919),(13,8670807446850034196503),(14,136352328269855),(15,14563565622),(16,75264487762114473998155890),(17,18777475333657287292751875249528897567),(18,1080982120619196528),(19,235),(20,120410952581174),(21,14362820663),(22,128655813328993),(23,981886979790856219),(24,238),(25,614052415218981403631745884192),(26,8338896709045854486662),(27,977368534273679392),(28,14630674522),(29,65894390160749132589973619),(30,1974447),(31,207),(32,43524908566333550380703766),(33,136354139676786),(34,136903896268914),(35,1071974922706952207),(36,104580717454789893650038810),(37,14362878139),(39,14362820694),(40,1071974922706952334),(41,442401),(42,1753174),(43,10588791429714879569951),(44,175),(45,19915357401471622196342352206039348528944302440593),(46,46),(47,5030631859120908044558163366895630),(48,942176),(49,1121528813534707857),(50,4422100145959799534325667413098527),(53,1121517267923968114),(56,55501070142877549440903508809371344910),(60,8191322759209051291790),(63,7564029863616033464461),(74,136904902713525),(80,118211728736455),(84,4746309176523072062011986095235086),(87,16644300855),(88,869290946826805387),(97,12322785372643577421855),(98,118211594469526),(101,136351924568119),(106,7084391982655930638369),(107,1121495274805854322),(117,2398346963154150572054),(120,942181),(121,136354274689230),(123,710602367484690443780088840211),(127,29319661219454987001913369),(129,14362820723),(133,9187523502581048737944),(135,8296213657101981575848109505986585),(144,1062186709440144928164131512334),(146,8043645209524696244251),(147,10962522408214554370479063757878135211033087909902),(154,212942008510136900825406062598),(157,8377184876975509313405343580282897),(163,279803768244540444497489870862),(164,117657945956491),(165,14228750536),(168,927847637989056527),(171,3529421553706471058399054065303583),(174,2031731),(181,136903963025522),(185,16617317561419300461217300369379508230),(188,1017931725836279922),(189,117658348617751),(190,120410953375858),(191,129207045898354),(192,70730241089747271422132338),(193,89804983568093629735312061499730327769652164070465561),(199,9187496483183851421810),(215,11142189240628413808657),(220,871582331102155829526009708623),(225,16107069552),(227,12987016787981637378080),(229,14832853192),(231,986407080080064710),(233,1121526064285843656),(235,136903762043084),(250,1099010266178789557),(254,15237492522483032907790),(256,14361747489),(257,990887036314271798),(265,1823976541990764550),(266,34156102417216046910119953),(267,1441187618846138397),(269,14497276111),(270,338961116605600279790607406148592083353625),(272,105563586428961),(273,9187559541275551695048),(276,105563586494497),(278,8855365002463449587776),(280,942113),(291,1121516718302879858),(296,8855274878243026100282),(300,15772442738),(302,9150575958591569895576),(304,94018043199622),(305,72544146359533425185202311),(306,124804368777350),(307,1282428977981034861928598644399261375155879942),(310,16712032370),(311,14905419600110310195234),(312,9150454358654194024600),(321,15705333875),(324,297135835857889432578000748568),(329,5608242579709280641038),(332,1121514519010951282),(335,8633945524040436662444),(336,136354006147224),(342,1837523629186318408),(343,13825368142),(348,9187496483181502464114),(349,1769969634775760968),(354,1751918947952836614),(361,579418808948415062281202778248),(362,1053944578930204810),(365,132505111175313),(374,16643448862),(376,1121528264315601077),(378,594281946773462707135102500895),(380,136903761952921),(381,136903694557298),(383,594273484366296193947805237280),(390,12323321301549594304543),(393,8670811975195317854323),(405,842271545871089778),(415,134705409581170),(418,981886976972283931),(420,14315123814493904920648),(423,129207045775474),(424,11585073224685896048666),(427,136904365695145),(430,98968060182643),(433,136903963148402),(434,14832697501),(435,869298093920854161),(437,12987503185538090393632),(439,136903963377778),(445,16712114290),(463,968391028141899890),(464,1080992566382862450),(467,586850375942205011821372760096),(480,1753203),(482,9187541518080613662834),(483,986406526230118514),(485,16174997618),(504,1121499673791447136),(505,16443416690),(515,75264487762128770334032072),(517,9187564036078750515314),(518,986406525491798130),(525,120410953392282),(528,1468220762355195910),(534,106115422740637),(551,8781668110812925247656),(555,134704738697353),(569,34155069282441135797829663),(571,132504104689778),(573,3579078221848289452046),(574,11584848044704326213661),(580,136903627759820),(581,136905372655823),(582,16644276252),(584,15772344527),(598,96722773211589328304087072),(601,68614547118448677620015218),(607,1753143),(625,16644784218),(628,279807093454649707523289243680),(630,74962403908207545475883160),(637,15973671026),(644,118211661160562),(647,136905037152370),(651,124259244089458),(655,70730351788226114403623059),(670,70730351788226114403811475),(672,999919527357014173),(682,1974327),(686,594273485620927007385346228271),(687,75264635304557812087709906),(718,1071985919098724522),(721,129208187142258),(722,11843246592869267939359),(742,9150638968849547518027),(757,124259646742642),(758,130305953980587),(779,1621361843598065704),(797,34156139369260888915304480),(798,827014676003788606187160125471),(800,111225344855148633803726895),(805,34155733468823776722681870),(810,8191336272207493537907),(816,986407080079966322),(823,2398346975798534291481),(836,102816283877533),(850,121510196109427),(852,846779544618811507),(853,136904365719666),(855,136905036890226),(857,986406527370879090),(881,9003065053099081228402),(891,12322780866295170981919),(894,123616834470152191827386402),(896,105563720712225),(899,846779546363838579),(905,3514641),(906,1117012562409136157),(907,131955757547575),(918,3547423),(919,11585037196439035723823),(924,1103501769634365555),(925,9150666048729750560883),(939,3383611),(941,116010960453811),(952,3547457),(954,131955220938833),(965,3481935),(966,70729060313450380912541810),(968,16644964464),(974,3383643),(975,136904365981810),(979,136904768684146),(985,2842959),(990,842266599142604915),(998,136903896244412),(1006,963853893275631759),(1008,8633918497494601515146),(1014,34156139261156903793066016),(1020,120409074057373),(1030,12483190842),(1031,827016490425814922734827257910),(1042,990912328102273183),(1050,1751947538879537158),(1056,986391685037818015),(1082,80273610948662),(1096,24181431311140196295327758),(1100,1974494),(1106,1099003118413635752),(1110,1121528264315543731),(1173,19647073926784454924427278),(1189,124259243778183),(1203,12322934001327489499206),(1205,3383583),(1210,10551947470165694996502),(1211,238048629882912),(1214,1117012018828288152),(1217,3383599),(1218,12986944725439260139551),(1233,1441214007527989280),(1242,711652314142883979),(1244,2031830),(1245,11142315338119512449038),(1249,226503757791264),(1256,19647258443765338347929626),(1268,3514721),(1271,29319845686888028321480733),(1274,14161494195),(1275,3416379),(1278,118211460325578),(1280,120959232483488),(1285,16644685902),(1286,14362869824),(1288,14362591262),(1292,106114617548960),(1297,16644292638),(1299,8191196629828960985235),(1301,106115422896282),(1307,9150566947541339070491),(1308,16644571200),(1310,2031712),(1315,3383631),(1328,29319661219454985995280398),(1330,2398292919958622093326),(1339,3481969),(1355,12953419929),(1367,86441110935733452277014553),(1382,999917328870465671),(1387,279806791223248854758038175773),(1394,15839494205),(1407,786519),(1408,8154384215269987958920),(1416,136905574195416),(1424,1099010266179010764),(1425,29319845736439718850330655),(1427,29319698112917294823981070),(1430,118211594543254),(1434,1071985919098839245),(1435,29319698112943136233275424),(1437,29319698112917294823981078),(1455,127558517186767),(1459,16712081601),(1471,1071986469458690123),(1483,86441553765684210439553055),(1491,34155069322960886986653713),(1492,129757137608891),(1499,999917878961037335),(1508,1818831),(1509,999920078253801499),(1510,8377184878184582828580199610146858),(1513,4169432579004432777248),(1520,100957333602311148436799560),(1528,175934544551968),(1537,1121527164267323593),(1539,1017931727178678406),(1540,8892402627796627103889),(1542,194068164870176),(1548,1925342),(1550,106115422830746),(1554,999917878961684615),(1557,29319845686869884500394006),(1565,999920078253408331),(1574,70126036465887687812391086),(1578,74961592138866218084008086),(1581,129207381631133),(1591,9150648031032437604531),(1595,106115422896298),(1599,264946977058585738679398146062),(1600,869297543158374545),(1645,981843547941068854),(1653,98967590600758),(1654,120409073991837),(1661,981904030141407378),(1670,842260551895662646),(1672,105563317993505),(1675,869298643206905910),(1677,932325396946477110),(1702,1071980969417097350),(1704,999886538719502471),(1706,968376734960574611),(1709,124259244040358),(1721,130857051480199),(1728,14631485530),(1732,7600923336362504347663),(1735,8191345281055344517259),(1749,999901932352168093),(1752,16711909557),(1759,995415378779332754),(1761,8818597626656576594058),(1768,716157561896435770),(1769,9150566928848098377817),(1770,1818799),(1776,12322906976431257542670),(1788,1099010266178748588),(1792,67103352950441140932509842),(1797,12987016787981905813536),(1798,2312459641490674747247342876098591),(1803,106114483224721),(1805,12765628834750780792858),(1806,1053944571010342955),(1811,15772401839),(1819,1080977166776803382),(1821,927828388281180175),(1825,119311374590104),(1833,74962256325243355343700102),(1842,36574175444396339576037408),(1863,136904432951468),(1871,999919527893639322),(1875,98967590600819),(1880,1121528813534380079),(1888,100953939941839588544659470),(1891,70729060313450381449445510),(1901,11806425149670160719904),(1902,1441187618913247257),(1936,10551893420373096783894),(1939,16644915306),(1944,864795044787617948),(1945,29319845682389375690997777),(1960,8855419053355559501905),(1966,34155733486838174628306976),(1972,16644522042),(1975,1818670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568373 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x194034c6c5003d 0x1843628e3680cb 0x1b141a2406d8022 0x13f41aa80f680df) (w 0x5cc162810f0dfa 0x60c2da8349055a 0x15a4049809704ce 0x80a039c56d024e)) (q (w 0x2244418846106ca 0x316c407407588f6 0x1e2c14488310872 0x16c42d985b50b6e) (w 0x1de4ba8c2b0e52 0x180c43a82bf060d 0x48c09a855701ca 0x224049809700ee))) (q (q (w 0x98c753832d00ea 0x21cc03988110722 0x19e429a86c90d8a 0x165203dc0010c42) (w 0x6427b85ff16fe 0x193c3ce85530aae 0x18ec36287ab0246 0x19e403d89851676)) (q (w 0xe400080f10c2a 0x432a880d00de 0x154c07287388033 0x429a8123026a) (w 0xe403b8b3a8073 0x53c03a8093012e 0x14d4364810b1d4e 0x21cc45f86d70d72)))) (q (q (q (w 0x2b941fa40398d8a 0x1ed404487711602 0x1cc32c8985164e 0xccc15588110506) (w 0x21cc01c839906ae 0x14d436486c5117e 0x195436b86b70296 0x2034037800101e2)) (q (w 0x19403681c30032 0x661578011003a 0x1b1445f80a91169 0xc6c60c82af0136) (w 0x70c0308019000a 0x1a4000801100da 0x94446840198206 0x15ec10e88228073))) (q (q (w 0x1c5c001836f0ab6 0xef4337881680c3 0xc1b783630af6 0x62403084cd0056) (w 0xe671b8f510072 0xac030c00300d5 0xfc41de866f103a 0x1f1a017c02f1182)) (q (w 0x156c2f38631002e 0xdbc0c7864f1026 0x236400183c500c2 0x234423088b510ee) (w 0x22d446e802b11aa 0xef4606898480cb 0xc1b783630ab6 0x14fc523880e80d3))))) (q (q (q (q (w 0x261459d86c70f56 0x2c8c2d8836f0ab6 0x1940c48069009e 0xef42d28edc80cb) (w 0xdbc1b1881b0ab6 0x1946c0800300c2 0x64136802f0072 0x1200cc01d0022)) (q (w 0x1cb4038402f807a 0x43d58a470f6a 0x42bb8c4c8073 0x1961238044807b) (w 0x1a61bd82471621 0x1ae49e82b705fd 0x4194813b1385 0x196c0e68f3080db))) (q (q (w 0x1f3420d85010a66 0x72c0a581d30d6e 0x460c828280df 0x2cd4601806e80e3) (w 0x2edc4b3406f8ce2 0x25ac523862f03de 0x44e187ed13a2 0x1d60bb80ea80e7)) (q (w 0x25c13783550425 0x1d5c0f8835108fa 0x134256876712d6 0x48c2a9850b10ea) (w 0x5dc039832700ea 0xef41f582e11062 0x1fc16b86650dce 0x72c1118db11d4e)))) (q (q (q (w 0x19e41ab894b1806 0x232403687f11186 0x1c403788c710e6 0x4362801d003e) (w 0x26c0fe89c2809b 0x231c02680050636 0x232471b807100de 0x7436288bb003e)) (q (w 0x1b6000855e809b 0x64008804d1019 0x19400c404d8206 0x20c2037c01d009a) (w 0xd8a038c5c7042e 0x1ed43b8807117e2 0x2324022855b038e 0x4436388bb116a))) (q (q (w 0x13400c806f009e 0x5ac7474019803a 0xae0158003031e 0x19fc79386150b45) (w 0x30c3278de1083e 0xf9c00286e70136 0x29dc3c5848d1baa 0x7bc61587290e2a)) (q (w 0x451e84cd09c6 0xb54170805a809b 0xc2c184828f0162 0x9240028679066e) (w 0x123440380890136 0x118456b8ba71122 0x6c0948959104e 0x28dc266804d0246)))))) (q (q (q (q (q (w 0x3cc7b484e30f22 0x15543608a0b1372 0x6e01581e9147a 0xae6ea8157118d) (w 0x22d445f88bb04da 0x38347b7404d8002 0xc346a6405b8002 0x2c7138e37000a)) (q (w 0xb4338834f04b2 0x1e2c02689b900b6 0x22fc46089750e52 0x2e00088b51176) (w 0xaa026c01b0099 0x48c02689b902fe 0x22d445d88bf0016 0x1b14005c0010036))) (q (q (w 0x1243d9880e8037 0x15c5cb402b917e 0x38dc0158e27000a 0x155c27b841f16ce) (w 0x7c45d88bf0aa6 0x30243f8402b8002 0x38dc267866b0c32 0x18f2026c8bb098e)) (q (w 0x15e0008e2706ce 0x1404d8c191d81 0x16dc4188d1700ae 0x1ca43c5804d1856) (w 0x13c015812312ea 0x22d40ae83950d86 0x230445f88bb068a 0x2e000800b0036)))) (q (q (q (w 0x109c37b81cb1875 0x28200dc001083e 0x42a985570a02 0x26e40be805e8057) (w 0x1404d80430aaa 0x282c00586c500b2 0x1b1c032804e8087 0x10e36280430016)) (q (w 0x1cb42d88bcb03e1 0x30c01c878f0bc6 0x11bc02c80051c76 0x154c20f850b10ea) (w 0x7a4612802b0aae 0xae000804d1176 0x7c00581230206 0x15e02188c102ba))) (q (q (w 0x53c21080150289 0xaec144850b0f06 0x107c21c8487039e 0x1e2c28d80c3095e) (w 0xe439485e30bca 0x1640028e3b1e42 0x2c0f485350056 0x1b2400f88c31176)) (q (w 0x10c460815d009a 0x26e200ac10300ae 0x2c02180150052 0x1471d8a608057) (w 0x13c015804d1baa 0x230445d80150052 0x40f4800b0086 0x5613280348017))))) (q (q (q (q (w 0x410d857300f1 0x45e4800a8057 0xb6016893c8017 0x5609c813f0029) (w 0x14c01ac00f0401 0x1e7a005c00b0073 0x972021c6ab13ea 0x84747404d8726)) (q (w 0x2c17680218086 0xbb2021c0270d8a 0x10c005805796ce 0x27a41b58a008087) (w 0xc740a889bb0e8a 0x28643f88403000a 0xe546758e1707ca 0x22d4464815d012a))) (q (q (w 0x1601688bb1182 0x9c0028b6702b9 0x33aa002c03f0086 0x280456b848d009a) (w 0x13c0148003117e 0xe8401088cd0d7e 0x232401688bb116a 0x1400088991182)) (q (w 0x1601f8043004e 0x1b14005826d05d9 0x10e00582ec8043 0x136355875b0f3d) (w 0x128436381d7009d 0x3a3c1fe816b0d5e 0x13437785fd0f4e 0x10c01080050742)))) (q (q (q (w 0x155a010c0010d8a 0x410740438002 0x1660008552809f 0x82a02dc0010411) (w 0x4513405f8002 0x1c60008acc80df 0x3802039c0011849 0x46a840758002)) (q (w 0x1e60008bcc80ef 0x3a7a03dc00118a9 0x46c7407d8002 0x206000851e80ff) (w 0x36aa041c0010a79 0x42a040858002 0x2c02b80208003 0x5c4044805e8043))) (q (q (w 0x21e1328e5280af 0x1f82044c2f30181 0xbcc6a6408b85e6 0x2461798c06811b) (w 0x3b1a049c2f30dc5 0xbcc3c6409585e6 0x20e1798082812f 0xb4a04fc2f3089d)) (q (w 0xbcc14f40a185e6 0xf6179803c814b 0x17a010c0350041 0x3c108805b0fba) (w 0x8401388c680b7 0x382c0e083ac814f 0x1c4c4f4812101a2 0x26ec3a0874513ee))))))) (q (q (q (q (q (q (w 0x387404788c9063a 0x20c4018805d0cd6 0x29c31588b5047e 0x1fc401f88bb099e) (w 0x214c0298005048a 0x1601088c10016 0x1a02005c2410291 0x6446b40218636)) (q (w 0x101a047c005119e 0x22b402640a78826 0x13636280270d56 0x21540188677011d) (w 0x2a6259821a811f 0x193c4f4836b0a1d 0x2ae76d84e90ede 0xef41b183a70d5d))) (q (q (w 0x2a446880ab8156 0x1b1c02a8299011e 0x233c36280cb009a 0x235c02e88df000a) (w 0x74176408f806a 0x1400c401d800a 0x2c9c0328124815b 0x2b41168d89141a)) (q (w 0x17f43d3855b0cee 0x1402e81e90062 0x136362801d009a 0x19dc026806b11d9) (w 0x23c00281e90062 0x216a026c05d004e 0x215c43088690156 0xdbc022800280d7)))) (q (q (q (w 0x1ac363803700aa 0x23c002804d007e 0xd402e801d0d8a 0x3ac2017c02f006b) (w 0x1864335860d0546 0x136034840a806f 0xa0c36380550916 0xd4013802f006e)) (q (w 0x86c1e0401d803a 0x1224208802a805f 0xd620b80a68057 0x1a667d8dbf06dd) (w 0x22dc42980191181 0x6601f801d000a 0x18ea01ec61f0079 0x1a6403c40238046))) (q (q (w 0x27bc45f872f0b62 0x4c4188ad70786 0x387446381af0fe2 0x270c4c18757004e) (w 0xc6c45d8019116a 0x22dc01f805d1c6e 0x40c00e88c9000a 0x6600e88c08027)) (q (w 0x1445b40138026 0x38dc0194005803a 0x1401f801d0067 0x2ac45d407980ba) (w 0x1403c803f003a 0x74464801300ba 0x4400e80530032 0x4e034879e800b))))) (q (q (q (q (w 0x12a00cc3a50009 0x31ba00ec00509f6 0x1fe42e3807d0bda 0x140cf83dd0002) (w 0x14e1eb80048003 0x12034c2cd0009 0x6b400240798656 0x23e0d4800480fb)) (q (w 0x12053c1930009 0xed400240ad8342 0x2ce1ee80048163 0x1205ac3d30009) (w 0xf6c00240b78586 0x1be03780048173 0x1205dcd0d0009 0x307400240bd9752))) (q (q (w 0x22e0458004817f 0x1200cc0191ba1 0x33b400240c18d52 0x3266aa8004818f) (w 0x12065cc770009 0x25400240938126 0x1fe03f8004812b 0x12066c4ed0009)) (q (w 0x25c00240cf885a 0x3463838004812f 0x12040c0810009 0x210400240d3904a) (w 0x20e041800481b3 0x1206dc3130009 0x1a2400240df8f7a 0x396452800481c3)))) (q (q (q (w 0x12073c1790009 0x28ac00240e988ee 0x12e025800481d7 0x12042c0850009) (w 0x29400240d581aa 0x3b66408004814b 0x386a002c0250009 0x35400c40258b6e)) (q (w 0x282c17a84e28033 0x7d206aca230d82 0x29613e80a506f2 0x1cea076c24d01d9) (w 0x35cc048402b8056 0xae02e86770056 0x107c00d8cdb0ded 0x57200dc05d0086))) (q (q (w 0xde02e8283006e 0x12443a807f0445 0x13dc08286a502e2 0x7c03980590036) (w 0xa0c01e88bb118e 0x6e3d2878f00ba 0x25dc00d812314c9 0x1b0c02a805d0636)) (q (w 0x20c200dc8c902ba 0x170c1b288bf18fe 0x370c05e814b0b62 0x33ac06880b705ca) (w 0xc405a80a5072a 0x15401e801b116e 0x17445d86c302ba 0xf0200dc8c70506)))))) (q (q (q (q (q (w 0xa0c01b801b0056 0x38ea00dc6c510a6 0x1b1400f801b005e 0x27a00dc02700ba) (w 0x19dc6ad8b5f054a 0x600080c6803f 0x2522015c05305e1 0x862f885f30042)) (q (w 0x37a00dc2310035 0x27404a402f84c2 0x2ea01bc05d00be 0x16dc7ae40438d8a) (w 0x230445b8831117e 0x70c02e86c51176 0x14e218803a8093 0x72c04a807f0295))) (q (q (w 0x12402e8083006a 0x9c02e8283007a 0xd74045403580aa 0x17401a80070012) (w 0xea003c0270056 0x2b402184310286 0x12943734035811e 0xd7407d81e50446)) (q (w 0x1c07080b306ca 0x17402a803d006a 0x6c013802b0506 0x2740a4804e800f) (w 0x17401b80950482 0x1e3618006806b 0x274027800b00bd 0xbc0a0804e8017)))) (q (q (q (w 0x6c06d805d0112 0x8c401f8006806f 0x2b4029400782ba 0x36c017403b811e) (w 0x50c01d402f8036 0x22fc01288c68077 0x1a012c8bb1062 0x91406440078022)) (q (w 0x12c017801b006e 0xd74075402f800e 0x1c017805d014a 0x914044402f8022) (w 0x340a080c9009e 0x1c00d805d005e 0x302006c0070096 0x1c0068009016a))) (q (q (w 0xbe00d8043001b 0x6c017803b0019 0x1244006c0070096 0x6c141801e8037) (w 0x1c025800d00ba 0x964213808c800f 0x36003805d0ce2 0x239c40a822d01fd)) (q (w 0x1984475401b91da 0x17946f0841f0ab6 0x28e4026822d0186 0x362401388f3000e) (w 0x25ac3d587290f16 0x239c45b8857155e 0x6a017c05d102a 0x23b401780550022))))) (q (q (q (q (w 0x6e380805d10ae 0x1418d80ab0525 0x17404d8007009a 0xde07282b8805f) (w 0x11cc019c0331479 0x1c002805d005e 0xee0038064805f 0x24341b7855b002d)) (q (w 0x268c3b7803b0006 0x243c40b88bb1416 0x14017891110fa 0x1c1e5800700ba) (w 0x17842d880e4802f 0x38dc3d582db00c6 0x29842b1896b098e 0x204446081f30082))) (q (q (w 0x1b1c1bd8e3b1176 0x5c02a817b1372 0x6c380805d000e 0x60404089b4802f) (w 0x134035401b878e 0x1c04511800700ba 0x5e00b8a11002e 0x185c04c88350f71)) (q (w 0xa5c325863b0876 0x193c06b855b166e 0xf140b5836f08c2 0xac01d800311d6) (w 0x3c29a805d11ce 0x1c00288f30d92 0x1c0268027045a 0x25a017c8ed1472)))) (q (q (q (w 0x29c005805b0012 0x1c02e82291a22 0x2e0178a0c8013 0x7e404e80a3012d) (w 0xaac15380e301ba 0x129424e87ed0eea 0x5ac59083bd01ae 0xf14001864f0dca)) (q (w 0x3c1bd802b0076 0x17400380050636 0xbe0058027002e 0x27a40dc8e0b15fd) (w 0xfd42d8876f0aba 0x156c72183bd1642 0xe6c13b82fb1bf2 0x2c02e837b0056))) (q (q (w 0xbc0048055000e 0x1732004c017004e 0x11740698dd31cca 0x110c15d878317c2) (w 0x2f4c2d8848f0a36 0x13347ae8641038e 0x1d9c523831b0a6a 0x29dc010876f13d2)) (q (w 0x282c00789a30eda 0x1740058017147a 0x1c0028009004e 0xfc00880091372) (w 0x1c338801c8013 0xec001400b8012 0x32a00bc00706c6 0x1c4050860f067e)))))))) (q (q (q (q (q (w 0x115c22a8145081a 0xa842c2897d0a92 0x1f403a824f00f6 0x6c041800102fa) (w 0xfcc02e80a504e2 0x12c05a8017019a 0x1c004801d0cd6 0x209c09481468003)) (q (w 0x1b04271809b08c2 0xb451e8a231416 0x23042b780228037 0x21cc45d8811119a) (w 0x2f4327801b10a6 0x1400b80010006 0x7405a805d0cd6 0x240258535000e))) (q (q (w 0x85440340018016 0x246c49c89591096 0xfc000400b90da 0x19dc05a80168003) (w 0x5e004804b0062 0x5e00b80af0001 0x3b04012824500ad 0x3ccc523879d0fe2)) (q (w 0x22ec2f184610f56 0x9c33b8e37005a 0x16dc018805d01d2 0x20c44608029117e) (w 0x240008007019e 0xe4004804b002e 0x52c034859c8003 0x39c28b800d010e)))) (q (q (q (w 0x19c40038259069e 0xe642e180368013 0xac022837b05f2 0x12fa006c001000e) (w 0x52c2f5852300da 0x128417c87a70c3e 0x35c0b580b90d5e 0x4015837b0732)) (q (w 0x5e2aa8027000e 0x1c055803f1175 0x4445b805d1192 0x28e400bc0171182) (w 0x24ac33b80468037 0x1e44239831b1416 0x5c000801b1372 0x1424596401b80ba))) (q (q (w 0x1440338d1b002a 0x19dc000800713fa 0x38dc26d87f11372 0x23344648e65098e) (w 0x5c00d88b71182 0x5c511801100ba 0xbe43d340158072 0x4c35785fd0942)) (q (w 0x35c030816b0172 0xac1cc80930cee 0x174006837b0062 0x3601380070002) (w 0x28e2009c0a9003d 0xbb40194017801a 0x4f4002839f0026 0x7a4000800700ba))))) (q (q (q (w 0x5c4dc800d002a 0xd2008c011001a 0x21411080770032 0x44108806f001e) (w 0x3e01380150002 0x1c13080790161 0x1f435980be8023 0x4e007804b000e)) (q (w 0x4409f84310189 0x174041817d0026 0x3400480b50002 0x3c025800701d2) (w 0x45008a968023 0x3540054013801e 0x4400180130492 0x3a40068009000a))) (q (w 0x12c003800101da 0xc0094005801e 0x1c002824301b2 0x3c05a804b0002) (w 0x7e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h91 h92 h95 h97 h112 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568373 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3913,(R u1 Z8 1),(R u1 Z8 1)⟩,Z763,(R u92 Z1649 92),(R u115 Z2624 115)⟩,⟨⟨Z293,Z3995,Z293,Z293⟩,(R u82 Z914 82),(R Z1903 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4085 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1161,Z2091,Z3335⟩,⟨Z628,(R u82 Z1331 82),(R Z2270 u112 112),Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,Z785,(R Z1770 u51 51),(R u115 Z2682 115)⟩,⟨⟨Z330,Z4020,Z330,Z330⟩,(R u82 Z997 82),(R u98 Z1948 98),Z2948⟩,⟨⟨(R Z511 u66 66),Z4116,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1197,(R u98 Z2145 98),Z3456⟩,⟨Z656,(R u92 (R Z1444 u91 91) 92),Z2311,Z3738⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,Z808,(R u34 Z1812 34),Z2736⟩,⟨⟨Z349,(R (R Z4041 u91 91) u112 112),Z349,Z349⟩,Z1053,Z2008,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z551,(R Z4138 u112 112),Z551,Z551⟩,Z1224,Z2197,Z3538⟩,⟨Z691,Z1502,Z2362,Z3801⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3972 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R u65 Z862 65) 82),Z1866,(R u126 Z2794 126)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,(R u82 Z1107 82),Z2041,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u92 Z603 92),(R Z1282 u91 91),Z2229,Z3602⟩,⟨Z720,(R u126 Z1539 126),(R (R Z2458 u47 47) u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z773 u95 95),(R u34 (R u1 Z1668 1) 34),(R u115 Z2636 115)⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,Z934,(R u34 Z1911 34),Z2898⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R Z1179 u95 95),Z2102,Z3353⟩,⟨Z634,(R u59 Z1361 59),Z2285,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,Z789,Z1781,Z2699⟩,⟨⟨Z334,(R Z4025 u112 112),Z334,Z334⟩,(R u82 Z1009 82),Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,Z1202,(R u98 Z2154 98),Z3464⟩,⟨Z660,(R (R Z1469 u31 31) u61 61),(R Z2325 u125 125),Z3756⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3958,(R Z191 u66 66),(R Z191 u66 66)⟩,Z815,(R u98 Z1827 98),(R Z2750 u125 125)⟩,⟨⟨Z353,(R Z4046 u91 91),Z353,Z353⟩,Z1064,Z2013,Z3071⟩,⟨⟨(R Z562 u91 91),Z4145,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1228,Z2205,Z3553⟩,⟨Z701,(R Z1525 u62 62),(R u126 Z2374 126),Z3809⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3977,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z887 18),Z1881,(R u127 Z2834 127)⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1114 82),Z2053,(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u92 Z607 92),(R Z1287 u91 91),Z2236,Z3615⟩,⟨Z724,(R u126 Z1545 126),(R Z2512 u51 51),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3923 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,Z777,(R u98 Z1735 98),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z314,Z4010,Z314,Z314⟩,(R u115 Z953 115),(R u34 Z1923 34),(R Z2909 u128 128)⟩,⟨⟨Z471,Z4106,Z471,Z471⟩,Z1184,(R Z2112 u97 97),Z3395⟩,⟨Z646,(R u92 Z1436 92),(R (R Z2299 u47 47) u61 61),Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3944 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z793,(R u115 Z1792 115),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z341,Z4031,Z341,Z341⟩,Z1023,(R (R Z1983 u47 47) u55 55),Z2995⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,Z1213,(R u98 Z2161 98),Z3489⟩,⟨Z667,Z1478,Z2329,Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3963,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z826 u112 112),(R u98 Z1837 98),(R Z2778 u62 62)⟩,⟨⟨Z377,Z4053,Z377,Z377⟩,Z1071,Z2021,(R u92 Z3112 92)⟩,⟨⟨(R Z586 u28 28),Z4149,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1242,(R Z2217 u123 123),Z3575⟩,⟨Z705,Z1529,(R u127 Z2422 127),Z3826⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3982,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z901 82),Z1888,(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R u1 Z423 1),Z4072,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1126,(R Z2061 u112 112),Z3317⟩,⟨Z618,(R Z1311 u28 28),Z2247,Z3619⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1627 u28 28) u31 31),(R u34 (R u18 Z2557 18) 34),(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3929,(R u1 Z91 1),(R u1 Z91 1)⟩,Z781,(R u98 Z1740 98),(R u115 Z2678 115)⟩,⟨⟨Z319,Z4014,Z319,Z319⟩,(R u18 Z971 18),(R u98 Z1938 98),(R u59 Z2927 59)⟩,⟨⟨Z497,Z4111,Z497,Z497⟩,Z1190,(R u34 Z2119 34),Z3434⟩,⟨Z651,(R u92 Z1440 92),Z2304,Z3726⟩⟩,⟨⟨⟨Z146,Z3949,Z146,Z146⟩,Z797,(R u34 Z1801 34),Z2729⟩,⟨⟨Z345,(R Z4036 u91 91),Z345,Z345⟩,Z1044,Z2003,(R u126 Z3004 126)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,Z1217,(R u59 Z2178 59),Z3500⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2342,Z3793⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3967,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u126 Z2787 126)⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,(R u18 Z1081 18),Z2029,(R u126 Z3220 126)⟩,⟨⟨(R u92 Z594 92),Z4160,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1267,(R Z2222 u123 123),Z3591⟩,⟨Z713,Z1534,(R u127 Z2428 127),Z3832⟩⟩,⟨⟨⟨Z282,Z3986,Z282,Z282⟩,(R u82 Z907 82),Z1898,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3325⟩,⟨Z622,(R u82 Z1323 82),Z2258,Z3635⟩,⟨Z752,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,Z765,(R (R Z1656 u95 95) u128 128),(R u115 Z2630 115)⟩,⟨⟨(R Z296 u66 66),Z3996,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 (R Z916 u66 66) 82),Z1905,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1165,Z2093,Z3337⟩,⟨Z631,(R u82 Z1332 82),(R Z2271 u112 112),Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,Z786,Z1777,(R u115 Z2683 115)⟩,⟨⟨Z331,Z4022,Z331,Z331⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1949 98),Z2958⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1198,(R u98 Z2148 98),Z3460⟩,⟨Z657,(R u92 (R Z1445 u91 91) 92),Z2313,Z3739⟩⟩,⟨⟨⟨Z177,Z3954,Z177,Z177⟩,Z809,(R u34 Z1813 34),Z2745⟩,⟨⟨Z350,(R Z4042 u91 91),Z350,Z350⟩,Z1057,Z2009,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z556,(R Z4139 u112 112),Z556,Z556⟩,Z1225,Z2198,Z3540⟩,⟨Z692,Z1503,(R u126 Z2363 126),Z3803⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3973,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R u65 Z864 65) 82),Z1867,Z2795⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,(R u82 Z1108 82),Z2043,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z604,(R Z1283 u91 91),Z2230,Z3604⟩,⟨Z721,Z1540,(R (R Z2459 u47 47) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z774 u95 95),(R u34 (R u1 Z1669 1) 34),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,(R Z941 u51 51),(R u34 Z1916 34),Z2904⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R Z1180 u95 95),Z2103,Z3359⟩,⟨Z637,(R (R Z1362 u28 28) u31 31),Z2294,Z3684⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3941,(R u65 Z125 65),(R u65 Z125 65)⟩,Z790,(R u115 Z1789 115),Z2700⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,(R u92 (R u82 Z1010 82) 92),Z1962,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1210,(R u98 Z2157 98),Z3465⟩,⟨Z663,(R (R Z1470 u31 31) u61 61),(R Z2326 u125 125),Z3758⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3959,(R Z193 u66 66),(R Z193 u66 66)⟩,Z817,(R u98 Z1828 98),(R Z2751 u125 125)⟩,⟨⟨Z362,(R Z4047 u91 91),Z362,Z362⟩,Z1065,Z2016,(R u59 Z3074 59)⟩,⟨⟨(R Z563 u91 91),Z4146,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1230,Z2207,Z3560⟩,⟨Z702,(R Z1526 u62 62),(R u126 Z2375 126),Z3813⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3978,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z890 18),Z1882,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),Z2056,(R (R u126 Z3229 126) u128 128)⟩,⟨(R u92 Z610 92),Z1288,Z2240,Z3616⟩,⟨Z735,(R u126 Z1546 126),(R u115 Z2525 115),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3924,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z778,(R u98 Z1736 98),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z315,Z4011,Z315,Z315⟩,(R u115 Z962 115),(R u98 Z1932 98),(R Z2910 u128 128)⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,Z1186,(R Z2114 u97 97),Z3397⟩,⟨Z647,(R u92 Z1437 92),(R (R Z2300 u47 47) u61 61),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z794,(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z342,Z4032,Z342,Z342⟩,Z1025,(R (R Z1984 u47 47) u55 55),(R u126 Z2997 126)⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,Z1214,Z2166,Z3493⟩,⟨Z668,Z1479,Z2330,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3964 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z827 u112 112),(R u98 Z1838 98),(R u126 Z2781 126)⟩,⟨⟨Z378,Z4054,Z378,Z378⟩,Z1072,Z2025,(R u92 Z3113 92)⟩,⟨⟨(R Z588 u28 28),Z4150,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1248,(R Z2219 u123 123),Z3578⟩,⟨Z706,(R u126 Z1530 126),(R u127 Z2424 127),Z3829⟩⟩,⟨⟨⟨Z275,(R Z3983 u91 91),Z275,Z275⟩,(R u82 Z902 82),Z1892,(R u127 Z2846 127)⟩,⟨⟨(R u1 Z424 1),Z4074,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1129,(R Z2062 u112 112),Z3318⟩,⟨Z619,(R u92 (R u82 Z1316 82) 92),Z2252,Z3620⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,Z782,(R u98 Z1742 98),(R u115 Z2679 115)⟩,⟨⟨Z320,(R Z4017 u91 91),Z320,Z320⟩,(R u18 Z973 18),(R u98 Z1942 98),(R u59 Z2928 59)⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,Z1191,(R u34 Z2128 34),Z3437⟩,⟨Z652,(R u92 (R Z1441 u91 91) 92),Z2306,Z3729⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,Z804,(R u34 Z1802 34),Z2730⟩,⟨⟨Z346,(R Z4038 u91 91),Z346,Z346⟩,Z1046,Z2005,Z3015⟩,⟨⟨Z543,(R Z4134 u112 112),Z543,Z543⟩,Z1218,(R u59 Z2180 59),Z3505⟩,⟨Z677,(R (R Z1499 u95 95) u125 125),Z2344,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3969,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R u1 Z838 1) 18),Z1850,(R u126 Z2788 126)⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,(R u18 Z1087 18),Z2031,(R u126 Z3221 126)⟩,⟨⟨(R u92 Z597 92),Z4162,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1268,Z2223,Z3594⟩,⟨Z715,(R u126 Z1535 126),(R Z2430 u112 112),Z3854⟩⟩,⟨⟨⟨Z287,Z3988,Z287,Z287⟩,(R u82 Z909 82),(R Z1899 u97 97),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3327⟩,⟨Z624,(R u92 (R u82 Z1325 82) 92),Z2259,Z3637⟩,⟨Z754,(R u92 Z1643 92),(R u98 (R u82 Z2587 82) 98),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3915,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z771 u95 95),(R u34 (R u1 Z1663 1) 34),(R u115 Z2632 115)⟩,⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,Z917,(R u34 Z1906 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1177 u95 95),Z2094,Z3339⟩,⟨Z632,(R u59 Z1356 59),(R Z2275 u112 112),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,Z787,(R u115 Z1778 115),Z2690⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1199,(R u98 Z2151 98),Z3462⟩,⟨Z658,Z1447,Z2315,Z3741⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,Z811,(R u34 Z1814 34),(R Z2747 u125 125)⟩,⟨⟨Z351,(R Z4043 u91 91),Z351,Z351⟩,Z1058,Z2010,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z559 u91 91),Z4143,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1226,Z2200,Z3542⟩,⟨Z694,Z1506,Z2364,Z3806⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3974,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z866 65) 82),Z1872,(R u126 Z2799 126)⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,(R u82 Z1109 82),Z2044,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u92 Z605 92),(R Z1285 u91 91),Z2233,Z3613⟩,⟨Z722,(R u126 Z1541 126),(R (R Z2460 u47 47) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3921,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z775 u95 95),(R u34 Z1720 34),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z309,Z4008,Z309,Z309⟩,Z949,(R u34 Z1918 34),(R Z2906 u128 128)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R Z1181 u95 95),Z2106,Z3375⟩,⟨Z638,(R u92 Z1432 92),(R (R Z2297 u47 47) u61 61),Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,Z791,Z1790,Z2707⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,(R u92 (R u82 Z1011 82) 92),(R (R Z1979 u47 47) u55 55),(R u126 Z2992 126)⟩,⟨⟨Z522,(R Z4124 u112 112),Z522,Z522⟩,Z1211,(R u98 Z2158 98),Z3467⟩,⟨Z664,(R (R Z1471 u31 31) u61 61),(R Z2327 u125 125),Z3759⟩⟩,⟨⟨⟨Z194,Z3961,Z194,Z194⟩,Z820,(R u98 Z1829 98),(R Z2752 u125 125)⟩,⟨⟨Z369,(R Z4048 u91 91),Z369,Z369⟩,Z1069,Z2019,(R u59 Z3079 59)⟩,⟨⟨(R Z564 u91 91),Z4147,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1231,Z2209,Z3568⟩,⟨Z703,Z1527,(R Z2377 u112 112),Z3816⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3979,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z891 18),Z1886,(R u127 Z2840 127)⟩,⟨⟨(R u1 Z420 1),(R Z4070 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1120 82),(R Z2058 u112 112),(R u127 Z3260 127)⟩,⟨(R u92 Z611 92),(R u18 Z1293 18),Z2241,Z3617⟩,⟨(R Z746 u47 47),Z1547,(R Z2539 u97 97),Z3899⟩⟩⟩,⟨⟨⟨⟨Z88,Z3925,Z88,Z88⟩,Z779,(R u98 Z1737 98),Z2647⟩,⟨⟨Z317,Z4012,Z317,Z317⟩,(R Z964 u91 91),(R u98 Z1936 98),Z2912⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,Z1187,(R Z2115 u97 97),Z3405⟩,⟨Z648,(R u92 Z1438 92),(R (R Z2302 u47 47) u61 61),Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,Z795,Z1799,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z343,(R Z4034 u91 91),Z343,Z343⟩,Z1037,Z1989,(R u126 Z2998 126)⟩,⟨⟨Z536,Z4129,Z536,Z536⟩,Z1215,Z2170,Z3495⟩,⟨Z669,(R (R Z1495 u95 95) u125 125),Z2331,Z3764⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z829 u112 112),(R u98 Z1839 98),Z2782⟩,⟨⟨Z383,Z4055,Z383,Z383⟩,Z1074,Z2026,(R u92 Z3117 92)⟩,⟨⟨(R Z590 u28 28),Z4158,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1254,(R Z2220 u123 123),Z3579⟩,⟨Z707,Z1532,(R u127 Z2425 127),Z3830⟩⟩,⟨⟨⟨Z276,(R Z3984 u91 91),Z276,Z276⟩,(R u82 Z903 82),Z1893,(R u127 Z2847 127)⟩,⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1130,(R Z2063 u112 112),Z3319⟩,⟨Z620,(R u82 Z1319 82),Z2253,Z3632⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3931 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u115 Z2680 115)⟩,⟨⟨Z328,Z4018,Z328,Z328⟩,(R u18 Z982 18),(R u98 Z1943 98),Z2946⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1192,(R u34 Z2132 34),Z3439⟩,⟨Z653,(R u92 (R Z1442 u91 91) 92),Z2307,Z3733⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3951,(R Z164 u2 2),(R Z164 u2 2)⟩,Z805,(R u34 Z1803 34),Z2732⟩,⟨⟨Z347,(R Z4039 u91 91),Z347,Z347⟩,Z1051,Z2006,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z545,(R Z4136 u112 112),Z545,Z545⟩,Z1222,(R u59 Z2186 59),Z3524⟩,⟨Z680,Z1500,(R Z2354 u62 62),Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3970,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z840 1) 18),Z1852,Z2789⟩,⟨⟨Z402,Z4060,Z402,Z402⟩,(R u18 Z1095 18),Z2034,(R u126 Z3222 126)⟩,⟨⟨(R u92 Z599 92),Z4163,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1271,Z2224,Z3595⟩,⟨Z718,(R u126 Z1536 126),(R (R Z2456 u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨Z288,Z3993,Z288,Z288⟩,(R u82 Z910 82),(R Z1900 u97 97),Z2859⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1154 u31 31) u55 55),Z2083,Z3328⟩,⟨Z625,(R u92 (R u82 Z1328 82) 92),Z2265,Z3639⟩,⟨Z759,(R u92 Z1644 92),(R u115 Z2621 115),(R Z3909 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,Z772,(R u34 (R u1 Z1666 1) 34),(R u115 Z2633 115)⟩,⟨⟨(R Z299 u66 66),(R Z4000 u112 112),(R Z299 u66 66),(R Z299 u66 66)⟩,Z922,(R u34 Z1910 34),Z2897⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1178,Z2096,Z3341⟩,⟨Z633,(R u59 Z1357 59),Z2276,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z788,(R u115 Z1780 115),Z2691⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,(R u92 (R u82 Z1007 82) 92),Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1200,(R u98 Z2152 98),Z3463⟩,⟨Z659,Z1455,(R Z2323 u125 125),Z3745⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,Z814,(R u98 Z1826 98),(R Z2748 u125 125)⟩,⟨⟨Z352,(R Z4045 u91 91),Z352,Z352⟩,Z1063,Z2011,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z561 u91 91),Z4144,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1227,Z2201,Z3543⟩,⟨Z695,Z1512,(R u126 Z2365 126),Z3808⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z886 18),Z1880,Z2802⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1113 82),Z2047,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z606,Z1286,Z2235,Z3614⟩,⟨Z723,(R u126 Z1542 126),Z2488,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3922,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z776 u95 95),(R u34 (R Z1729 u2 2) 34),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z310,Z4009,Z310,Z310⟩,(R u115 Z950 115),(R u34 Z1922 34),(R Z2907 u128 128)⟩,⟨⟨Z462,(R Z4105 u112 112),Z462,Z462⟩,Z1182,Z2109,Z3380⟩,⟨Z645,(R u92 Z1433 92),(R Z2298 u47 47),Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,Z792,(R u115 Z1791 115),Z2710⟩,⟨⟨Z340,Z4030,Z340,Z340⟩,(R u82 Z1012 82),(R (R Z1982 u47 47) u55 55),Z2994⟩,⟨⟨Z524,Z4125,Z524,Z524⟩,Z1212,(R u98 Z2160 98),Z3488⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),(R Z2328 u125 125),Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3962,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z825 u112 112),(R u98 Z1836 98),Z2753⟩,⟨⟨Z375,Z4050,Z375,Z375⟩,Z1070,Z2020,Z3111⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,Z1235,Z2211,Z3572⟩,⟨Z704,Z1528,(R u127 Z2420 127),Z3823⟩⟩,⟨⟨⟨Z244,Z3981,Z244,Z244⟩,(R u18 (R Z900 u2 2) 18),Z1887,(R u127 Z2841 127)⟩,⟨⟨(R u1 Z421 1),Z4071,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1121 82),(R Z2059 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z613,(R u18 Z1305 18),Z2242,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,(R u34 (R u18 Z2551 18) 34),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3928,(R u1 Z89 1),(R u1 Z89 1)⟩,Z780,(R u98 Z1739 98),(R Z2671 u51 51)⟩,⟨⟨Z318,Z4013,Z318,Z318⟩,Z970,(R u98 Z1937 98),(R u59 Z2926 59)⟩,⟨⟨Z489,Z4110,Z489,Z489⟩,Z1189,(R Z2116 u97 97),Z3424⟩,⟨Z650,(R u92 Z1439 92),Z2303,Z3706⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,Z796,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z344,(R Z4035 u91 91),Z344,Z344⟩,Z1038,Z2002,(R u126 Z3003 126)⟩,⟨⟨Z539,Z4130,Z539,Z539⟩,Z1216,(R u59 Z2173 59),Z3496⟩,⟨Z670,(R (R Z1496 u95 95) u125 125),Z2333,Z3767⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3966,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z2783⟩,⟨⟨Z388,(R Z4056 u112 112),Z388,Z388⟩,Z1076,Z2028,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z593,Z4159,Z593,Z593⟩,Z1259,(R Z2221 u123 123),Z3589⟩,⟨Z709,(R u126 Z1533 126),(R u127 Z2427 127),Z3831⟩⟩,⟨⟨⟨Z281,Z3985,Z281,Z281⟩,(R u82 Z906 82),Z1894,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z429,Z4076,Z429,Z429⟩,Z1132,Z2064,Z3323⟩,⟨Z621,(R u82 Z1322 82),Z2257,Z3633⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3933,(R u1 Z101 1),(R u1 Z101 1)⟩,Z784,Z1746,(R u115 Z2681 115)⟩,⟨⟨Z329,Z4019,Z329,Z329⟩,(R u18 Z986 18),(R u98 Z1944 98),Z2947⟩,⟨⟨(R Z510 u66 66),(R Z4115 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1196,(R u34 Z2135 34),Z3452⟩,⟨Z654,(R u92 (R Z1443 u91 91) 92),Z2309,Z3735⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3952 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z806,(R u34 Z1810 34),Z2733⟩,⟨⟨Z348,(R Z4040 u91 91),Z348,Z348⟩,Z1052,Z2007,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z547,(R Z4137 u112 112),Z547,Z547⟩,Z1223,(R u59 Z2190 59),Z3536⟩,⟨Z690,Z1501,(R u126 Z2361 126),Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3971,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 (R u65 Z859 65) 82),Z1854,(R u126 Z2793 126)⟩,⟨⟨Z403,Z4061,Z403,Z403⟩,(R u82 Z1103 82),Z2040,(R u126 Z3223 126)⟩,⟨⟨(R u92 Z601 92),Z4165,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1280,Z2228,Z3596⟩,⟨Z719,Z1538,(R Z2457 u47 47),Z3866⟩⟩,⟨⟨⟨Z289,Z3994,Z289,Z289⟩,(R u82 Z912 82),(R Z1901 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z3333⟩,⟨Z626,(R u92 (R u82 Z1329 82) 92),Z2269,Z3641⟩,⟨Z761,Z1646,(R u115 Z2623 115),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
