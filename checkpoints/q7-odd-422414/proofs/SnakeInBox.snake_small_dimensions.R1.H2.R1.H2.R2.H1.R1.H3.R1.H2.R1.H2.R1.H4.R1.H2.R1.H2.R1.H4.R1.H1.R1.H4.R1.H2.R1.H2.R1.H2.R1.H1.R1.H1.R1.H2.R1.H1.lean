import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2514912 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564368595) (lf 131957099724906) (lf 141838208024582)) (node (lf 14698373275) (lf 68727060930667) (lf 14698373275) (lf 14698373275)) (node (lf 96768768655502) (lf 2072795) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548469) (lf 3342691) (lf 1548469) (lf 1548469))) (node (node (lf 13624270987) (lf 8120901705) (lf 13624270987) (lf 13624270987)) (node (lf 1368103) (lf 70926084186217) (lf 1368103) (lf 1368103)) (node (lf 133602945179827) (lf 1056831) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745101) (lf 3187075) (lf 1745101) (lf 1745101))) (node (node (lf 10134659219) (lf 133606435250403) (lf 10134659219) (lf 10134659219)) (node (lf 11879653543) (lf 2007157) (lf 11879653543) (lf 11879653543)) (node (lf 93696104730989123407757334) (lf 3547567) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638012103) (lf 102266795671606) (lf 15638012103) (lf 15638012103))) (node (node (lf 14429905047) (lf 66528037642281) (lf 14429905047) (lf 14429905047)) (node (lf 7315234859) (lf 7986798679) (lf 7315234859) (lf 7315234859)) (node (lf 1116994424628740264) (lf 3522871) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 100949364644900102929465358) (lf 126458199326806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)))) (node (node (node (lf 9799024774) (lf 52232641470535) (lf 136355683172466) (lf 9799024774)) (node (lf 120958896783500) (lf 139104396091565) (lf 120958896783500) (lf 120958896783500)) (node (lf 7583703087) (lf 1990843) (lf 7583703087) (lf 7583703087)) (node (lf 2072765) (lf 3309929) (lf 2072765) (lf 2072765))) (node (node (lf 1171471) (lf 14832853197) (lf 1171471) (lf 1171471)) (node (lf 10847144912192706764806) (lf 132506990739664) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1089973376486105234) (lf 14093888997944969642046) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 127007486189767) (lf 3383707) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 12013756563) (lf 57731273482279) (lf 12013756563) (lf 12013756563)) (node (lf 15637815465) (lf 68727597867061) (lf 15637815465) (lf 15637815465)) (node (lf 101167352135830) (lf 3162407) (lf 101167352135830) (lf 101167352135830)) (node (lf 58829979639883) (lf 126456051843126) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1269787) (lf 136904835915977) (lf 1269787) (lf 1269787)) (node (lf 11879686285) (lf 66528306077753) (lf 11879686285) (lf 11879686285)) (node (lf 11584834534455804051482) (lf 3522875) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 113813078204559) (lf 126458467762266) (lf 113813078204559) (lf 113813078204559)))) (node (node (node (lf 13355835527) (lf 103367511432038389123694614) (lf 13355835527) (lf 13355835527)) (node (lf 1228942) (lf 7584211023) (lf 1228942) (lf 1228942)) (node (lf 16174686383) (lf 1135040162709586106) (lf 16174686383) (lf 16174686383)) (node (lf 12685090993) (lf 3375473) (lf 12685090993) (lf 12685090993))) (node (node (lf 11745222795) (lf 6376087639) (lf 11745222795) (lf 11745222795)) (node (lf 100617059360903) (lf 1990771) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685090997) (lf 3162371) (lf 12685090997) (lf 12685090997)) (node (lf 127007486173319) (lf 3506559) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1237015) (lf 127558852821190) (lf 1237015) (lf 1237015)) (node (lf 58827831894059) (lf 1135041812513849524) (lf 58827831894059) (lf 58827831894059)) (node (lf 66524279136309) (lf 3440943) (lf 66524279136309) (lf 66524279136309)) (node (lf 1053962173263995018) (lf 126456320278586) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 1269899) (lf 1117020816129196200) (lf 1269899) (lf 1269899)) (node (lf 91277957943850287122169894) (lf 113643749955258445145505848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12685107371) (lf 3342661) (lf 12685107371) (lf 12685107371)) (node (lf 113813011087502) (lf 1982578) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 9597722763) (lf 118761685827734) (lf 9597722763) (lf 9597722763)) (node (lf 1417385) (lf 7449960495) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 16980484285) (lf 1466419) (lf 1466419)) (node (lf 1507504) (lf 3391859) (lf 1507504) (lf 1507504))) (node (node (lf 13892706439) (lf 63229100089443) (lf 13892706439) (lf 13892706439)) (node (lf 819750800968704134) (lf 16443662515) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16443220149) (lf 3416479) (lf 16443220149) (lf 16443220149)) (node (lf 1035945575462789254) (lf 126455514972206) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 12282159251) (lf 127008761233574) (lf 12282159251) (lf 12282159251)) (node (lf 129204361715851) (lf 8121147447) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416639145) (lf 3408183) (lf 12416639145) (lf 12416639145)) (node (lf 15906480331) (lf 126457662455886) (lf 15906480331) (lf 15906480331))) (node (node (lf 12550627475) (lf 13355938164705535279146) (lf 12550627475) (lf 12550627475)) (node (lf 97318524510351) (lf 136905573990584) (lf 97318524510351) (lf 97318524510351)) (node (lf 12685107381) (lf 3391835) (lf 12685107381) (lf 12685107381)) (node (lf 114912791199944) (lf 131956831289446) (lf 114912791199944) (lf 114912791199944))))) (node (node (node (node (lf 1138823) (lf 16443449557) (lf 136355146301546) (lf 1138823)) (node (lf 103364428988556) (lf 132507057873101) (lf 103364428988556) (lf 103364428988556)) (node (lf 96218677297294) (lf 2072763) (lf 96218677297294) (lf 96218677297294)) (node (lf 16980091061) (lf 3408231) (lf 16980091061) (lf 16980091061))) (node (node (lf 11476885643) (lf 12765570287955625000986) (lf 11476885643) (lf 11476885643)) (node (lf 30239724216359) (lf 111225898279995991999184944) (lf 30239724216359) (lf 30239724216359)) (node (lf 102816485367955) (lf 974943) (lf 102816485367955) (lf 102816485367955)) (node (lf 14228750536) (lf 3375485) (lf 14228750536) (lf 14228750536))) (node (node (lf 10403111059) (lf 16242262243) (lf 10403111059) (lf 10403111059)) (node (lf 12416524455) (lf 68727597867123) (lf 12416524455) (lf 12416524455)) (node (lf 93696104730988573316399126) (lf 3383707) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564335817) (lf 117659958689846) (lf 14564335817) (lf 14564335817))) (node (node (lf 118209782145159) (lf 13282196226605859799080) (lf 118209782145159) (lf 118209782145159)) (node (lf 11879686315) (lf 7986798647) (lf 11879686315) (lf 11879686315)) (node (lf 1531963) (lf 3391803) (lf 1531963) (lf 1531963)) (node (lf 100949364644900102929432590) (lf 133055269191766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)))) (node (node (node (lf 2617368583) (lf 103367511432038939215151174) (lf 138555109113976) (lf 2617368583)) (node (lf 120958896734348) (lf 1135037413930401964) (lf 120958896734348) (lf 120958896734348)) (node (lf 11879702701) (lf 1925339) (lf 11879702701) (lf 11879702701)) (node (lf 4228341815) (lf 3391851) (lf 4228341815) (lf 4228341815))) (node (node (lf 5301985295) (lf 16980353237) (lf 5301985295) (lf 5301985295)) (node (lf 100617059377319) (lf 132506990739632) (lf 100617059377319) (lf 100617059377319)) (node (lf 12416622771) (lf 8658067577) (lf 12416622771) (lf 12416622771)) (node (lf 127008023060679) (lf 3408255) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14161240211) (lf 108203214782563847118798886) (lf 14161240211) (lf 14161240211)) (node (lf 15637881001) (lf 139104933028083) (lf 15637881001) (lf 15637881001)) (node (lf 101167352037526) (lf 3326247) (lf 101167352037526) (lf 101167352037526)) (node (lf 58829979607051) (lf 136351656640566) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 50031738707987) (lf 136904835915945) (lf 50031738707987) (lf 50031738707987)) (node (lf 15906250925) (lf 113643749955258445950943320) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455803985946) (lf 3350935) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 114363102478534) (lf 1884262) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 11208417415) (lf 118211661586583) (lf 11208417415) (lf 11208417415)) (node (lf 10335993998) (lf 7584210991) (lf 10335993998) (lf 10335993998)) (node (lf 16174686381) (lf 68727329235005) (lf 16174686381) (lf 16174686381)) (node (lf 12617973936) (lf 3457393) (lf 12617973936) (lf 12617973936))) (node (node (lf 13892706443) (lf 6376087631) (lf 13892706443) (lf 13892706443)) (node (lf 127005875364007) (lf 13651122103080490647602) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416622741) (lf 3293443) (lf 12416622741) (lf 12416622741)) (node (lf 127008023044231) (lf 3539327) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 5838921751) (lf 127558852821158) (lf 5838921751) (lf 5838921751)) (node (lf 129204361732267) (lf 8121147507) (lf 129204361732267) (lf 129204361732267)) (node (lf 66524279136297) (lf 3457327) (lf 66524279136297) (lf 66524279136297)) (node (lf 5436448843) (lf 131953878499386) (lf 5436448843) (lf 5436448843))) (node (node (lf 1532059) (lf 1117024664621220008) (lf 1532059) (lf 1532059)) (node (lf 91277957943850287122169870) (lf 136905641238713) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 846779546229620890) (lf 3490127) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7583965263) (lf 2031736) (lf 7583965263) (lf 7583965263)))) (node (node (node (lf 10403029131) (lf 118211594469526) (lf 10403029131) (lf 10403029131)) (node (lf 1482921) (lf 7449927759) (lf 1482921) (lf 1482921)) (node (lf 32439284441139) (lf 1139544861982818492) (lf 32439284441139) (lf 32439284441139)) (node (lf 178126521466952) (lf 3424627) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 13892968591) (lf 194620672491619) (lf 13892968591) (lf 13892968591)) (node (lf 1035923583082487942) (lf 16309313715) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1499191) (lf 3449251) (lf 1499191) (lf 1499191)) (node (lf 7047028807) (lf 128654538260526) (lf 7047028807) (lf 7047028807))) (node (node (lf 14429642899) (lf 1908841) (lf 14429642899) (lf 14429642899)) (node (lf 1053937981860438154) (lf 7986896999) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16711622839) (lf 3424567) (lf 16711622839) (lf 16711622839)) (node (lf 15906513101) (lf 131955220676686) (lf 15906513101) (lf 15906513101))) (node (node (lf 14698111123) (lf 13355938164155175485482) (lf 14698111123) (lf 14698111123)) (node (lf 97318524477583) (lf 136904768684216) (lf 97318524477583) (lf 97318524477583)) (node (lf 12685107373) (lf 3318163) (lf 12685107373) (lf 12685107373)) (node (lf 63228026216531) (lf 133056342933606) (lf 63228026216531) (lf 63228026216531))))) (node (node (node (node (lf 1204359) (lf 14832803989) (lf 136355548954736) (lf 1204359)) (node (lf 120956615032972) (lf 132507057873069) (lf 120956615032972) (lf 120956615032972)) (node (lf 1450033) (lf 1990891) (lf 1450033) (lf 1450033)) (node (lf 1548461) (lf 3424615) (lf 1548461) (lf 1548461))) (node (node (lf 13624369291) (lf 990912328639266970) (lf 13624369291) (lf 13624369291)) (node (lf 30239724199943) (lf 111225898279995991998988336) (lf 30239724199943) (lf 30239724199943)) (node (lf 133603213631667) (lf 909407) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630279) (lf 3416479) (lf 1630279) (lf 1630279))) (node (node (lf 12013723795) (lf 1892455) (lf 12013723795) (lf 12013723795)) (node (lf 15637749927) (lf 66528306159669) (lf 15637749927) (lf 15637749927)) (node (lf 101717107859607) (lf 3178789) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638077641) (lf 119858981978166) (lf 15638077641) (lf 15638077641))) (node (node (lf 963870385950048390) (lf 136905372803303) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992683) (lf 7986667575) (lf 12684992683) (lf 12684992683)) (node (lf 32439015923739) (lf 3440955) (lf 32439015923739) (lf 32439015923739)) (node (lf 100949364644899552838074382) (lf 136353804124246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)))) (node (node (node (lf 10134610055) (lf 103367511432038939215151126) (lf 10134610055) (lf 10134610055)) (node (lf 1261718) (lf 7584211051) (lf 1261718) (lf 1261718)) (node (lf 132503030849709) (lf 1925307) (lf 132503030849709) (lf 132503030849709)) (node (lf 4228341807) (lf 3457387) (lf 4228341807) (lf 4228341807))) (node (node (lf 43433863536651) (lf 16980353229) (lf 43433863536651) (lf 43433863536651)) (node (lf 127005338443943) (lf 132506990543024) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058227) (lf 8658067569) (lf 12685058227) (lf 12685058227)) (node (lf 127008023109831) (lf 3441023) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12147925139) (lf 108203214782563847118569510) (lf 12147925139) (lf 12147925139)) (node (lf 32438747504683) (lf 136905641320629) (lf 32438747504683) (lf 32438747504683)) (node (lf 100617260679318) (lf 3359023) (lf 100617260679318) (lf 100617260679318)) (node (lf 129207314800843) (lf 119859250413626) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 50031738707979) (lf 136905372803241) (lf 50031738707979) (lf 50031738707979)) (node (lf 15906349229) (lf 113643749955258445950943288) (lf 15906349229) (lf 15906349229)) (node (lf 11584834533905444192282) (lf 3547567) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 114363102478478) (lf 1917034) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 13355901063) (lf 118761685926086) (lf 13355901063) (lf 13355901063)) (node (lf 368681) (lf 7449960551) (lf 368681) (lf 368681)) (node (lf 16174686377) (lf 14020102025498824900668) (lf 16174686377) (lf 16174686377)) (node (lf 1540280) (lf 3482023) (lf 1540280) (lf 1540280))) (node (node (lf 113811198697611) (lf 6376054863) (lf 113811198697611) (lf 113811198697611)) (node (lf 127005338427527) (lf 13651122103080490516530) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443187381) (lf 3326211) (lf 16443187381) (lf 16443187381)) (node (lf 963883583378350214) (lf 100067235512366) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 47832446984211) (lf 1044962122311188646) (lf 47832446984211) (lf 47832446984211)) (node (lf 102816082649227) (lf 8121147495) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120639543) (lf 3506479) (lf 8120639543) (lf 8120639543)) (node (lf 7315497035) (lf 136351925076026) (lf 7315497035) (lf 7315497035))) (node (node (lf 1794203) (lf 1925227) (lf 1794203) (lf 1794203)) (node (lf 91277957943850287122137102) (lf 136904835801273) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1548349) (lf 3359063) (lf 1548349) (lf 1548349)) (node (lf 132505178595533) (lf 2064508) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 10403045515) (lf 8120901719) (lf 10403045515) (lf 10403045515)) (node (lf 1482925) (lf 7449927727) (lf 1482925) (lf 1482925)) (node (lf 32439284424723) (lf 1056887) (lf 32439284424723) (lf 32439284424723)) (node (lf 1679561) (lf 3375481) (lf 1679561) (lf 1679561))) (node (node (lf 927837190347636870) (lf 194621209362531) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1035927981128999046) (lf 16309182643) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 93696104730989123407855654) (lf 3482023) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399367) (lf 131953073193006) (lf 14027399367) (lf 14027399367))) (node (node (lf 12282159239) (lf 66528037642343) (lf 12282159239) (lf 12282159239)) (node (lf 1053944578930204810) (lf 7986896983) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16711622837) (lf 3473719) (lf 16711622837) (lf 16711622837)) (node (lf 14832738445) (lf 136353267253326) (lf 14832738445) (lf 14832738445))) (node (node (lf 12550627467) (lf 15772442795) (lf 12550627467) (lf 12550627467)) (node (lf 96768768688294) (lf 2072819) (lf 96768768688294) (lf 96768768688294)) (node (lf 1548475) (lf 3514795) (lf 1548475) (lf 1548475)) (node (lf 1089990970819895442) (lf 136354877866086) (lf 1089990970819895442) (lf 1089990970819895442))))) (node (node (node (node (lf 1204363) (lf 48934106488855) (lf 138554572243056) (lf 1204363)) (node (lf 120958896783508) (lf 139104396091597) (lf 120958896783508) (lf 120958896783508)) (node (lf 62125695688745) (lf 1990875) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980091053) (lf 3457383) (lf 16980091053) (lf 16980091053))) (node (node (lf 112161729912970) (lf 14832853205) (lf 112161729912970) (lf 112161729912970)) (node (lf 56628540203047) (lf 132506789224625) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089971177462849682) (lf 778303) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 56630687948871) (lf 3359103) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14161207443) (lf 65427989127267) (lf 14161207443) (lf 14161207443)) (node (lf 12416589993) (lf 68727597867093) (lf 12416589993) (lf 12416589993)) (node (lf 101167352135846) (lf 3326245) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638143177) (lf 1490998) (lf 15638143177) (lf 15638143177))) (node (node (lf 466967) (lf 132506789404841) (lf 466967) (lf 466967)) (node (lf 12685025453) (lf 2039929) (lf 12685025453) (lf 12685025453)) (node (lf 11584834534455804051498) (lf 3473723) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 114912858267791) (lf 1785946) (lf 114912858267791) (lf 114912858267791)))) (node (node (node (lf 11208351879) (lf 103367511432038939215052822) (lf 11208351879) (lf 11208351879)) (node (lf 1261710) (lf 7584211047) (lf 1261710) (lf 1261710)) (node (lf 11879702697) (lf 1794235) (lf 11879702697) (lf 11879702697)) (node (lf 4228309039) (lf 3539307) (lf 4228309039) (lf 4228309039))) (node (node (lf 43433863536647) (lf 1135028616763703500) (lf 43433863536647) (lf 43433863536647)) (node (lf 127005875314855) (lf 132506722107568) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170901) (lf 8658034801) (lf 12148170901) (lf 12148170901)) (node (lf 118211393151111) (lf 3473791) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 116560313360530) (lf 108203214782563297027211302) (lf 116560313360530) (lf 116560313360530)) (node (lf 32438747488267) (lf 139104933028021) (lf 32438747488267) (lf 32438747488267)) (node (lf 1515577) (lf 3408175) (lf 1515577) (lf 1515577)) (node (lf 120410416439435) (lf 1523770) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 1269907) (lf 1080992019110232232) (lf 1269907) (lf 1269907)) (node (lf 1433647) (lf 113643749955258445950812216) (lf 1433647) (lf 1433647)) (node (lf 12685107379) (lf 3293509) (lf 12685107379) (lf 12685107379)) (node (lf 114363102445710) (lf 1966192) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 13356032135) (lf 118761685926038) (lf 13356032135) (lf 13356032135)) (node (lf 160532187676712) (lf 7449960527) (lf 160532187676712) (lf 160532187676712)) (node (lf 1080961229026328744) (lf 16980484317) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1540272) (lf 3539313) (lf 1540272) (lf 1540272))) (node (node (lf 11745222791) (lf 1859683) (lf 11745222791) (lf 11745222791)) (node (lf 127005875298439) (lf 13651122102529593851954) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685058197) (lf 3350935) (lf 12685058197) (lf 12685058197)) (node (lf 1035941177416278150) (lf 1425454) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 47832446984199) (lf 127558852591782) (lf 47832446984199) (lf 47832446984199)) (node (lf 129205167055019) (lf 8121147479) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416639157) (lf 3522863) (lf 12416639157) (lf 12416639157)) (node (lf 14027432139) (lf 1687630) (lf 14027432139) (lf 14027432139))) (node (node (lf 12550627475) (lf 13355938164705535475754) (lf 12550627475) (lf 12550627475)) (node (lf 91277957943849737030778894) (lf 136905574121656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68723570860085) (lf 3490135) (lf 68723570860085) (lf 68723570860085)) (node (lf 132505178595529) (lf 128658296356966) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 11476787339) (lf 8120901717) (lf 11476787339) (lf 11476787339)) (node (lf 12081004712) (lf 7449731119) (lf 12081004712) (lf 12081004712)) (node (lf 63225878470707) (lf 1056879) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745097) (lf 3449251) (lf 1745097) (lf 1745097))) (node (node (lf 1204243) (lf 194621209395299) (lf 1204243) (lf 1204243)) (node (lf 7046832169) (lf 133605898215603) (lf 7046832169) (lf 7046832169)) (node (lf 93696104730989123407855638) (lf 3514795) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564270279) (lf 136351119769646) (lf 14564270279) (lf 14564270279))) (node (node (lf 14429642887) (lf 66528037642313) (lf 14429642887) (lf 14429642887)) (node (lf 1417261) (lf 7986896951) (lf 1417261) (lf 1417261)) (node (lf 16711622825) (lf 3506487) (lf 16711622825) (lf 16711622825)) (node (lf 1695823) (lf 1753174) (lf 1695823) (lf 1695823))) (node (node (lf 14698111115) (lf 15772246187) (lf 14698111115) (lf 14698111115)) (node (lf 96768768688270) (lf 2072811) (lf 96768768688270) (lf 96768768688270)) (node (lf 16980091067) (lf 3309923) (lf 16980091067) (lf 16980091067)) (node (lf 7852433491) (lf 138553901154406) (lf 7852433491) (lf 7852433491))))))
set_option maxRecDepth 65536 in
private def p2514912 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf62206c109076d 0x68a148c28f0522 0x6f40f641c38386 0xa4c1dc41bd83e2) (w 0xa741de41ed87f2 0xd420f6c1ed051e 0x103e1c283b9873e 0x10461f5825d07e5)) (q (w 0xbaa1a6c3a90699 0xca2175c25d05aa 0xe9a1a1c343074e 0xcf41c343a78752) (w 0xe9e1d3839c870f 0x31413944138652 0x7bc0eb81c2882b 0x105e06b81028387))) (q (q (w 0xe4220cc0a701e1 0xec4194441b869a 0x1076021808e8763 0x107e16a82d707c1) (w 0x1086146829507f1 0x107c1fe82e107c9 0xf7c11883e6883f 0x70e0e181f08847)) (q (w 0x109616a82d90791 0x10941e582e307f9 0x109606880f28797 0xcac16481770629) (w 0x41c13082a282ef 0xb2601d808e820f 0xed4213c0310011 0xdce1be83728853)))) (q (q (q (w 0xd8a215c33b06b5 0xcdc1b84363874a 0x10b60d681ea86e3 0xd4a1d6c3ad0651) (w 0xcc1eb442f867a 0x8d41ef44318012 0x10d601d83b68867 0xcfc1af443787ae)) (q (w 0xd7e1d48374867f 0xe541d74375873a 0xd5a1a9c32906a6 0x42c0cb43578682) (w 0xfca21cc1870753 0x27a21dc3df05ae 0xcdc1a3443d8216 0xc40474337812e))) (q (q (w 0x10fe087843c868f 0x24e03e80310125 0xd6216cc2d907e5 0x1ec046444186c6) (w 0xde61d283788887 0x111619d83850499 0xfca223c32b07e5 0xee41ad4449865e)) (q (w 0xee6089819686b7 0x2cc21f812d028d 0x11360fd83e88897 0xab415581c504e1) (w 0xa541478400889f 0x112622483ee88a3 0xef219ec33d0725 0xeea1c9c4010532))))) (q (q (q (q (w 0xe4e1c98293051a 0xedc1ddc29907d9 0x114e10e83f2877b 0x23a22ac1b103dd) (w 0xe7c1cd445780ea 0xaac0ed828a8737 0xa2e06581db855e 0xf161e280a707d1)) (q (w 0x3da1f4c39d05e1 0x824127445986b6 0x8cc1f34209856e 0xe84198423387ae) (w 0xcc604b8001068a 0xe6222dc0390861 0x34407b445d874a 0x118602c808c88bf))) (q (q (w 0x118e1e3815507e5 0xad21b1c3630705 0x1ec00443838586 0x119607180dc80f7) (w 0xefa233c3a5069d 0x68a1dfc3d501a2 0xd041b441f783ee 0xda6053824e8683)) (q (w 0xf5a234c0390121 0x7341eb446b8866 0xe620e6c4330846 0xe541c6446788ce) (w 0xe5606080fe871b 0xd641c5c3a50715 0x11b61a08166874b 0x116a20dc41b01e5)))) (q (q (q (w 0x232237c23303be 0x1e41e7447180b6 0xe641c2820888e7 0xd3c1a883390676) (w 0x826193832501ee 0xe12152c2810549 0x3241384339873e 0x86a154c2a9055a)) (q (w 0xd6c07842ad835e 0xd46024808c8677 0x110409f4385829a 0x94047439982ce) (w 0xe3413c439f83e2 0x11d601d81f08883 0x11de0cc8131032d 0x46e08d811d0661))) (q (q (w 0x242198c25b05ed 0x5640ca44798086 0x664073819488f7 0xc9c19d814288fb) (w 0xcee0538323064a 0xe9e19483a705dd 0xaaa1bcc3790755 0x6b410d447f822a)) (q (w 0xe561ca81028903 0xcfe09f833f06ed 0x662241c1890329 0x121e08a848582b2) (w 0xdda1d5c3ab0651 0xd041d9437786fa 0x5b6194816d06fb 0xecc1b0c36d06c1)))))) (q (q (q (q (q (w 0x2421b6c329027e 0x4c05d4489802a 0x51a245c1470292 0x6c412c448d82b2) (w 0x94420a8258891f 0x9be062826e882b 0x66a248c0510121 0xdc41a5436f86de)) (q (w 0xdf4194419b8336 0xde4111416982d2 0x6b410a42238652 0xdc600e80908697) (w 0xbaa105c3750415 0xcbc08342eb865e 0xde60c8844a820f 0x2104c2e10411))) (q (q (w 0xcd400043338666 0x25e1a280968003 0xca219ac3b30651 0xe841a44329875e) (w 0xcce1bd8332868b 0x21a4c37b06dd 0x10cc21b400186d6 0x41e149810686d7)) (q (w 0x82e170820b05d5 0x23c046800d00c9 0xbbc1ba820c86df 0x7ac01081d085df) (w 0x6140cb437583de 0x10409b804e86f7 0x10604680850112 0xbba042c1b30435)))) (q (q (q (w 0x53c0ca413780a6 0x4de0aa813685df 0x2421a4c3490711 0xa4248437d80ba) (w 0xe860ac80ba8713 0x6640ca80e7022d 0x44c0bd8196875f 0x10ce008821a8767)) (q (w 0x8ae115822d0345 0x86410a804703f9 0x8b61bf823a842b 0x94a031c0630109) (w 0x862042c2590382 0x6ac10a44378366 0x4940a34215833e 0x8a411381a2824b))) (q (q (w 0x94400b80b88347 0x4ac094401784a6 0x2dc113c14d0296 0x6b4128405d80ba) (w 0x112e00780b88453 0x6520fac1f503ed 0x3b40cb41f78272 0x7f610081fc8927)) (q (w 0x10e02580430901 0x125612881c70829 0x83224bc0c10171 0x4640a3449983f6) (w 0x127606481988937 0xaaa24fc34102d5 0xb42249c1130926 0x128e17b84a18406))))) (q (q (q (q (w 0x129600980470011 0x74253c06f0011 0x86410081c28953 0xa920d7c2ad035e) (w 0x1c425341c3851a 0x3c07d84968403 0xe5405e8102854b 0x4042328102855b)) (q (w 0x1196039808e872b 0x6520ebc1d703a1 0x2b407e44978302 0x5ec0bc809e894f) (w 0x126616e84988957 0x12b6022800d0011 0x43604c810d089d 0x106e0e180d10835))) (q (q (w 0x8cc221c05b0885 0xdc01d836b0012 0x8ca1b5c0ef0062 0x68c119444f80ea) (w 0x113e227808e895f 0x7f410c44b186d6 0x108c02f80088967 0x23c040847300fa)) (q (w 0x2225ac3cf0122 0xdac25a44b7808a 0x2403f808e896b 0x7341ca44b986d6) (w 0x17c00a801308ea 0x107425c41cd8006 0x12c425a8163039a 0x10761b5809106d6)))) (q (q (q (w 0x11d40ebc1d703dd 0xe56011839483df 0xab225cc36b0121 0x940118475035a) (w 0x18402d8009011e 0x107421184b9039a 0xdac25884b502c6 0x960df81b68047)) (q (w 0x52a03dc07f00f5 0xcc1cf407f8166 0x17c02d8008836f 0x96406280b8837f) (w 0x1c404740b984a2 0x16c2188009039b 0x8cc0ef842300be 0x96c15783ee84a3))) (q (q (w 0x3d41268105081a 0xc94193842f070e 0x93601183b70646 0x5ac192c0d107d9) (w 0x6541f88175060a 0x5040a1814f023e 0x79c126835d06ce 0x11cc025821b034a)) (q (w 0x234014846f00d2 0xc8c19382510122 0xedc05384230466 0x1bc23741e78046) (w 0x79c0288091011a 0x16c021808c83cf 0x94602f8090849b 0x934237836b8012))))))) (q (q (q (q (q (q (w 0x108c11981ad036e 0x5241d0814c836f 0x23423780390092 0x8cc01180610122) (w 0xf1a119c1b70846 0x6dc1f5823303ce 0x118422d808e836f 0xe41be41df83be)) (q (w 0x77e0db81df00f6 0xc2c0f3c325079d 0xc3c1e74233861e 0x12bc112424d823e) (w 0xfac05c82130356 0x14401183b70676 0x11ac03083c700be 0x5d40a783988357))) (q (q (w 0x6ac08281970332 0xf3c18582330486 0xc1c1f8824d061e 0x16c1e380090042) (w 0x234028806100be 0xedc0db8323064e 0x1d4227846b0046 0xc2c0db4021836e)) (q (w 0x84e22b81b68357 0x82605382390411 0x7a40d481a30449 0x47c10483eb0172) (w 0x8cc1e783f10486 0x8c1db830f060e 0x6ac1f681df078e 0x16c1ef80470052)))) (q (q (q (w 0x240db807b011a 0x8410980390066 0x8e0d682588043 0x522023c1ad0171) (w 0x2ec04d80c30252 0x12cc10d407b844e 0x6a622e82b48347 0x4f20d5c35701e1)) (q (w 0x4401241b7823e 0x89a012c21b042e 0x19203dc07b001e 0x126a032c003000e) (w 0xd0407881670142 0x29c1f541df86ae 0xe601c845483d3 0x52602c83510291))) (q (q (w 0xf1a019c0330399 0x11b419a41e983d2 0x3f407280dc8413 0x5cc184812681bb) (w 0x3c01d80ba824f 0x6d604281b48427 0x2210bc3950205 0x86e1e7807d00f2)) (q (w 0x242031c0630049 0x2cc01e422580c2 0x12041094025804a 0x53411280c3004a) (w 0x184004804b0092 0x184046806106e2 0x24415e8062804b 0x140a6822708d2))))) (q (q (q (q (w 0x242024c061004a 0x940308049001e 0x12601b8426804b 0x232025c0e5032d) (w 0x61404f42138952 0x802119c197044f 0x936048808f00be 0xdc214805b0425)) (q (w 0x940c683b5049a 0x30c05e40258316 0x16e07f80fd006e 0x84e19b83810479) (w 0xf3a126c06f08e1 0x1e42384025804a 0x5740af809e856b 0x3e40b88196857b))) (q (q (w 0x5cc095812682e3 0x20418481a28647 0x17c048808d0022 0x9202fc025056a) (w 0x18400f832302fa 0x2403e808d011e 0x9601282b500be 0x2740b9830d01b5)) (q (w 0x9403280730256 0x23c256817280bf 0x27c071807300fb 0x940328197018e) (w 0x1cc046817d00be 0x17c0be819480bf 0x36e0bc819480bf 0x27c0bc812302e5)))) (q (q (q (w 0x3e607c810b021e 0x20c04381dd004d 0x1cc024808e8247 0x30c04f404980be) (w 0x23a095c1790332 0x3f20d1c04900f2 0x1f40bd80f90256 0x23402f81a3000e)) (q (w 0x68c0b8804900f2 0x57c0cc404980be 0x34009810080bf 0x1f616a834280f3) (w 0xbdc17c81c704dd 0x67c13782fa81f3 0x4ae07c82d10406 0xa8a0b8c1a103f1))) (q (q (w 0x5fc0c9417b84ba 0x68e13282aa8343 0xbd406581c704e5 0x7760688276838f) (w 0xfd209bc21d026d 0x1bc0464203888e 0x62e0c583c684df 0xbea0e2c1c504e5)) (q (w 0x43c24242d182b6 0x16602c838485eb 0x64a17cc45307bd 0x3f2191c10b030e) (w 0x1140944325803e 0x402022c14b028e 0x5bc0a34325864a 0x314080416f808a)))))) (q (q (q (q (q (w 0x7440de43278192 0x1f41ce41bd833a 0x27a03ec2eb051e 0xa6421241d18226) (w 0x70e19681c28677 0x172118c2310931 0xb9409b405d800a 0x18e0068062826f)) (q (w 0x106a03ec32f00f9 0x6340ef43518532 0x77614c81dc83bf 0xd420f7c03b03dd) (w 0x342194351865a 0x134037812286e3 0x92a026c0070302 0x55c0c941238472))) (q (q (w 0xe160ab809e86fb 0x6341db439582b2 0x4a400280ba831b 0xe660ad81988253) (w 0x11821cfc00d0295 0x2cc07c406f80de 0x6e60de81b881f3 0x216129808504e5)) (q (w 0x4040a584ad028d 0x12c1ca414b864a 0x62c07e814b0316 0xffc12e840a8297) (w 0x24400e8008837b 0x2c41378273811a 0x62c0a58199028a 0x125c04f40b1831a)))) (q (q (q (w 0xbda0a5c395028b 0x7cc1eb426f8272 0xe860c18194872b 0x9621dac157087d) (w 0xed40c541b5836a 0xbda0c5c18d0162 0x8c41ef41f783ee 0x125a118c3f107ce)) (q (w 0x43c085809f0316 0x10fa058c0b1031a 0x55c0ca418b892e 0x57c0878192831b) (w 0x5f403b81728837 0x10760ad819480ef 0xb421cfc00f073d 0x43c25342d18946))) (q (q (w 0xbdc25082fa8847 0x108a0afc15f04d6 0x47c09f40d781ae 0xa7414c83f6827f) (w 0xacc23380f085f7 0x60c0c3809e8847 0xbda213c195084b 0x7241f342cb8596)) (q (w 0x63c1e0442987ae 0x45402f43c18162 0x4f2213c4270863 0x8e405381dd074a) (w 0xe9608f818f05be 0x98c0ea81ff0691 0xadc15981bb017e 0x3c4125824f04f6))))) (q (q (q (q (w 0xa7411c80d1074a 0xd741c68387085e 0x47c09e835908ba 0x2fe0c782e3014e) (w 0xee209ec2bd084d 0x4f609e81bb830e 0xc6c0898135013d 0x9a09ac47f0556)) (q (w 0x6e04580870036 0x31c00d8133013d 0x21e05881b68037 0xa24143801b032d) (w 0xc64155401b826a 0xe1209ac1910117 0xc5c155811308fe 0x21a0dbc1350036))) (q (q (w 0x34405380f106b6 0xf1c1e783ed07d6 0xedc17d83c107e2 0x4440db80170796) (w 0xc5c23f82ab020a 0x4f40a781350036 0xbf417f82430606 0x6c04581928037)) (q (w 0x6c1d0809e8117 0x6e0458113022a 0xca2045c1ab0669 0x5a209ac0b1065a) (w 0x4740a141698162 0x6ae0ad8146823b 0x78a0dbc28103b9 0x2120eac1a70536)))) (q (q (q (w 0x104c17641e38142 0x2d605a848e83ff 0x3c4079800b0151 0x94c19380848017) (w 0x54c0a883368153 0xa8c174831481e3 0x25c1a2800a82a3 0x54e1c68276812f)) (q (w 0x4d20e7c1cf0949 0x54e146828102a6 0xe9a127c49f0669 0x652131c02105f2) (w 0x28c08d427b82ba 0x28e06680cf014a 0x822066c1550281 0x46e058829901a2))) (q (q (w 0x59a04bc0d1012d 0x1e425b420981a2 0x2cc03f8147064a 0xa1e16983e280ff) (w 0x51e0968131028d 0xa8a144c0ab0089 0x44424542ab848e 0xfda159c15b04ca)) (q (w 0x1022174c42108a2 0xda216bc2d705ba 0x39c0d142ed834e 0xa741ec40ed81da) (w 0xcb41f741a3853e 0xb9417083c885f7 0x5e0608016862b 0x100a18bc0af0089)))))))) (q (q (q (q (q (q (q (w 0x47c0b44319877e 0xa1c1f2432785be 0xb94176428785ae 0xf8417183c285af) (w 0x7ec15b42ed862a 0x1b419942b7823e 0x38c04f406b80d6 0x38e053812280db)) (q (w 0x304064812505a1 0x112092c1590136 0x8140274147828e 0x862027c0830112) (w 0xb541fd4089892a 0xb6c204420585a6 0x2260d680888433 0xd2c10a81cf0859))) (q (q (w 0x8a424a8415038a 0xc5a0d6c085035a 0x8641fe41c58136 0x2bc0b741cf840a) (w 0x56408a81930136 0x8161a183e882df 0x26408a826703b5 0x3ae0758116842b)) (q (w 0x54c045823703c5 0x4ac022415381a2 0x122c09480448257 0x486090809e8253) (w 0xaec05780c904a5 0x78e15f8254815f 0x7401e80430011 0x1405d80588087)))) (q (q (q (w 0x2ee0c283b880b3 0x5640ab8219813e 0x16403d809084ab 0x2c40b5405980c2) (w 0x59e058816682d7 0x21a15dc0b10675 0x8d40ea408785be 0x13604e804c83ab)) (q (w 0x4fa04ec09b02bd 0x9b4159413f85be 0x5ee197817a82bf 0xd4211ac29b05ad) (w 0x2c40b6426d8162 0x93e058824e82db 0x4fa159c15b05a1 0xa3c0bd413f8162))) (q (q (w 0x826058820882f7 0x5c2147c2e5056d 0x3a408b4171833e 0x5f4037804f032e) (w 0x3a60ab815900e6 0x461b880110965 0x52208bc1570741 0x24402c807b02b2)) (q (w 0x174021407b80c2 0x234048830300f6 0xe7c00442b780c2 0x234048801d0292) (w 0xbf415b401d80c2 0xade14083ec8293 0x14404684690435 0x69c1af83d70462))))) (q (q (q (q (w 0x7ec175820b073a 0xbe41f883df07ce 0xfbc1f98163061e 0x2c417c807c82c7) (w 0xfd41618163079e 0x1f61f783f307e2 0x3bc0be80e90329 0x53c0e283ae81d3)) (q (w 0xfd4161828704c6 0xfbc14983f307e2 0x2c4077807d07d6 0x51203ec0e9079e) (w 0x654074c19901ce 0x1f40b1c255090e 0x7160c0809e80fb 0x39c0bc8125013d))) (q (q (w 0x26c06482b2824b 0x82c07783ae8417 0x86e03e815b0332 0x4b409c815f05ed) (w 0x994094412d82b6 0x82c10d812d0566 0x56c20e8199024a 0x120c03ec0ef00fa)) (q (w 0x98412e80968253 0x8141f682c5085e 0x37c17f82630652 0x27c17c82930162) (w 0xfcc1f883ef079e 0x65c0828303050e 0x4ec094814f02b2 0x1f40c4807d022e)))) (q (q (q (w 0x37e0dd809e812f 0x25c094c117090e 0x30404f409780fa 0x6640bf8187008a) (w 0x45c04b815b083a 0x54c208407d80fa 0x2c4182820507da 0xfd41f782f9079e)) (q (w 0x25e08283f30876 0x9e400581d30335 0x2c414080d10386 0x97412f82c70017) (w 0x8141d381bd04c2 0xeac1c583430722 0x84a096c329085e 0xa040db810702ee))) (q (q (w 0x54e0f9826c820f 0xc240a7847b012d 0x25e03e8195032e 0x3bc04b83050725) (w 0x55c0e8409780fa 0x11ec04b8195032e 0xfb408d83ce812f 0xc24060848d0232)) (q (w 0xebc04b817500fa 0x46604b80ef0322 0x107c06080af0919 0x25c0738119038a) (w 0x2be03e830500fa 0x11dc08cc159044d 0x2be04b80af0332 0x25a08dc0e70389)))))) (q (q (q (q (q (w 0x25e057848701d2 0x55c05784870431 0x1f603e82fd012e 0xf6a042c0b30109) (w 0x25e14883f90536 0x2be1f5829b07ad 0x43c04f83790319 0xed40a240e98216)) (q (w 0x6620a2c10b021e 0x51423b81970232 0x66208cc07d076e 0x6141d441458316) (w 0x65c19280dc82bf 0xfba06ec0e90166 0x10440ff4177881a 0xfbc1f983f50586))) (q (q (w 0x46401281cf07e2 0xba408c801d029e 0x4620bfc30d0612 0x10fc02c4187803a) (w 0x5640ab817f0232 0x55c0ac8233030e 0x3440ef4059830e 0xfd20c6c3b70317)) (q (w 0xd0c1c8817b056e 0x87c04a800a8323 0xfdc09681070442 0xe2c0c883ff07a2) (w 0xeac1ab83910746 0xedc01283350686 0xba408c813b087e 0x53c02c82b102fe)))) (q (q (q (w 0x2e0c3810502ae 0xdec00582d507d5 0x61c0ac8157013e 0x9601482248017) (w 0x41408583b70576 0xcd41ab8185032e 0xf4c04f82d50162 0x564005840107f2)) (q (w 0xba408c818702ae 0x4140c6400b82fe 0x6540cc814502ea 0x2561ea80b1066a) (w 0xc640db82490115 0x41408582a3076e 0x56404f8185032e 0xcf41c6809502ae))) (q (q (w 0xa041ea80b1026a 0x25620584050806 0xa8c1db8247036d 0x41e1408105076a) (w 0xe3c1cb82ab036d 0x5d408283b70316 0xf540ca8199028a 0x4b620584050502)) (q (w 0xd341c58391020d 0xedc01282bb069e 0x6140cb8105076a 0x4b40ab8159013e) (w 0xff41ea8403012a 0xba4005840b080a 0xa22005c17f0232 0xc1402c40258136))))) (q (q (q (q (w 0x3140d6400b8016 0x16611480230112 0x10da044c10902a5 0x204021806303fa) (w 0x18415a808d0122 0xc34184824300b2 0x9ca021c00b0232 0x2c02e806100de)) (q (w 0x532021c0430232 0x2dc0d981c703c6 0x2440048371086e 0x74037808d00e2) (w 0x10c08c800b00c2 0x564087807e803b 0x9f407480fc8087 0x2cc02180850486))) (q (q (w 0x37202cc01d0016 0x21402c82410612 0x58c005801d0086 0x760ac80248017) (w 0x2a021c04b013d 0x1ec03e404b8606 0x2c17e804b076e 0x1660c1837c8097)) (q (w 0x12c21c82f5013d 0x1f2025c00b022e 0x17600583b70292 0xc0c121801d0109) (w 0x12c17f805d05fa 0x16406f401d8016 0xbf40b7805d0222 0x2e005804b003a)))) (q (q (q (w 0x7ac0ce81d90551 0xa14086401d86ea 0x1600280108097 0x46028814f027d) (w 0xab202cc02b0111 0xcac203405d81aa 0xcb42024061865e 0x60413d40638656)) (q (w 0x6740cf822e80df 0xb8c1a980f680f7 0x27a03ec021014e 0x10c405d807f80de) (w 0x186030840a8103 0x17a042c2b707dd 0xa5c1f6405f821e 0xb8c1e3408987ae))) (q (q (w 0x2de0888196812b 0xfaa030c06300c1 0x2141fa4063812a 0x31617d83f4812b) (w 0x83a06ac0210445 0x8410840dd8042 0x3a6010820c81bf 0x792083c02103c1)) (q (w 0x841b641098042 0x45e0108342821b 0xeb208cc0210669 0x841d5412d8042) (w 0x4ee01083b0826b 0x4da0a2c0210651 0x840b641378042 0x53601081688293))))))) (q (q (q (q (q (q (w 0x93a045c0210115 0x8419341538042 0x5a6010820482af 0x372005c0210015) (w 0xcfc074402186ee 0x2f206ec321063a 0x34002400f801e 0x2f60688148800b)) (q (w 0x352074c1d703e1 0x47c21140d583f6 0xc8418f831d014e 0x37608f80dc8293) (w 0x4d206fc37701bd 0x11040a2416d8352 0x4c6098826e82df 0x3e07f800f01f9))) (q (q (w 0x3f614b81c902dd 0x1b207fc29d0831 0x65c0ca806d818e 0x69c010813a818f) (w 0x4940cc40218536 0x496181815b083a 0xfba0b7c39507dd 0x56c1d7417f8526)) (q (w 0x4e609c841c8303 0x61601d84790591 0x4aa0c3c3990015 0x56c05980f90272) (w 0x51c20e40b38016 0x2c0ad80b30257 0x2c0ad812a8167 0x3e4167843e8257)))) (q (q (q (w 0x2c0ad80b30256 0x3e4166843e8167 0x42c05981210356 0x2c0ad8187021e) (w 0x27c073841c8167 0x56c0cc800b0182 0x60400540e78016 0xbda073c0e70136)) (q (w 0xebc0a380c90572 0x39c0d5841d0332 0xeba064c00b02b6 0x322060c1990182) (w 0x2ac06040b38166 0x127416540ab82b2 0x56404d80ab008a 0x92055c0b3018a))) (q (q (w 0x112012c15905fa 0x18401280c105fa 0x2cc04d81590156 0x11622480b2804b) (w 0x940a5815b08f9 0x3b404f4025808a 0x26e101800a808b 0xe0a055c18f01fd)) (q (w 0xa7403e40b385a6 0x30616e80d480fb 0x82064c29501c5 0xaf4030402185c2) (w 0x1f60c7807c80c3 0x26a064c2e30191 0x1124005409b8252 0x64027400b8136))))) (q (q (q (q (w 0x94092800a809f 0x34c007400b82c6 0xfb404a80fc804b 0x26e06283e707ae) (w 0x2f2069c395020d 0x4bc04140bd8532 0x7ec09b40d582e6 0x39e068815281c7)) (q (w 0x36a07cc00b0091 0xb403e40db82ba 0x15408e402d819e 0x33e06880aa80ab) (w 0x3c40b482070281 0xe1c125823f0702 0x3c608c8361028a 0x3f60a680a302a5))) (q (q (w 0x17200ec1f50039 0x37201ac003006a 0xc1c1f8405d83f6 0x3fe18283f081bb) (w 0xb62083c2fd07e1 0x4c0d7411d8102 0x8e01180470896 0x11e05880f9079d)) (q (w 0x27a07cc3b303b5 0x66423b83b30196 0x4cc04140f981f2 0x4340ba82ee8107) (w 0x3cc07a80a301fa 0x502051c11906ae 0x6640ba814f01fa 0xd840518105032e)))) (q (q (q (w 0x1c41a340a38232 0x4c006841681eb 0x13e027808e81fb 0x27a090c2b10621) (w 0x36e1d9843101b6 0x36e06d83030405 0x79c06d83030189 0x49618483f081b7)) (q (w 0x326055840f0191 0x322094c00b078d 0x854022412b8662 0x10c410140458406) (w 0x3dc1c48140825f 0xd9c1b2842f0856 0x3de190831f063a 0x14401484590281))) (q (q (w 0x5ac034808d011e 0xc740cc814f01ee 0xf3c0538321063e 0x4a40ba812f0956) (w 0x3de097811b01b6 0xfac13281310089 0x80a022c20301ee 0x27a07bc04504f6)) (q (w 0x3dc022812f0772 0x3de0ae81f6808b 0x47c091836302cd 0x5d4083831f063a) (w 0x64c1f581e9079e 0x96c06582670342 0x6c08a800b078e 0x46e02283ed01b6)))))) (q (q (q (q (q (w 0x48e022813d07e5 0x9c40cf81c10039 0x14c0aa805c803b 0x2c1ef83c705f2) (w 0x4a60c1809e80bb 0x90c00e802300b9 0xbf400d83e707e2 0x48c18183cf0602)) (q (w 0xf5c077800b0236 0x17200ec045027a 0x2e41e782a504a2 0x6941f9830304b2) (w 0xc041f381c90212 0xfc41f6800b063e 0x8e09e82fd0486 0xfac064825b0035))) (q (q (w 0xf1c1f680ef0046 0x3cc1aa83730016 0xc7c06d8321020a 0x7401582fd07e2) (w 0x10940cb401b808a 0x6e022811b0036 0x5240a782c10255 0xe2c13b82a1017e)) (q (w 0x2ac11c80c9069e 0x94a00ec2e7063e 0xbcc0ca4017802e 0x8ac075831a8047) (w 0x9a400d80ef0046 0xbf4121801704d6 0x741f5800b01de 0xfc408280db079e)))) (q (q (q (w 0xfb40cb830305fa 0x11240c4800b078e 0x5e00d80c50036 0x5c04082ff0189) (w 0x5c17f82028037 0x2dc22440178036 0x65a00dc017076e 0xedc20d806f087a)) (q (w 0x6e0c4801b002e 0x18424b401d8406 0x444087810b013e 0x8e00d8017076e) (w 0xedc0cc815f00c1 0x6e011801b002e 0x10c415e80ed001d 0x740058199032e))) (q (q (w 0x5c1db801b0046 0x65c07282bc801f 0x8c007801d0332 0x5e1588242801f) (w 0xa8a00dc00f05e1 0x3c086401d801e 0x11600781168047 0x4b202ec00f0231)) (q (w 0x3c09a4061801e 0x2fe007813a8173 0x22a04ec2b10139 0x3c0ab408b801e) (w 0x3260078168818b 0x1f2002c2b10009 0x3c060407d801e 0x8600780208183))))) (q (q (q (q (w 0x2f206dc00f02d9 0x3c07140bd801e 0xb6007802c81c7 0x28a072c00f01cd) (w 0x3c07840a3801e 0x3e007815081cf 0x3e2075c03704a1 0x26414540ed8222)) (q (w 0xd1c15a800881e3 0xab207cc07301d6 0xe001803101b2 0x2f2011c11f0045) (w 0x1a406240bd823e 0x33e06783ea81b3 0x4fa04dc0470135 0x4261e383cf00a6))) (q (q (w 0x2a6054803b0369 0x61400480650125 0x2c1868017016a 0x12ac06b82148127) (w 0x5c05440b5816e 0xdc04e80d7015a 0x11940bc80b5013e 0xc3400b40a98606)) (q (w 0x6d407d8196802f 0x11940548037002e 0x36a00bc3b70126 0xb7c06280c10626) (w 0x2fa049c11f03f6 0x47c05940a981be 0x3c4141847e815b 0x95a059c0cb022a)))) (q (q (q (w 0x2401c8015054e 0xf5c0e6804d0122 0x7a407980290056 0x17404583570142) (w 0xedc1de809f01a2 0x41408881150226 0xf1c08e80b107da 0x332015c3cf0016)) (q (w 0x1a4072403980a6 0x3c404f40b582ea 0x2ec23b81990312 0xf7a015c02b032e) (w 0x10a422180dd0212 0xc401b80d30012 0x10ac05f83730052 0x2c41f6828d00c2))) (q (q (w 0x502018c3d7079e 0x10ac10b80a10922 0x2c41f7828d00c2 0xf1c1f683cf0056) (w 0xec01840b78016 0x1cc01580b707de 0xc41f740b78016 0x2dc164800b0056)) (q (w 0x34c18784288063 0x3b405f83ef06e6 0xa401880490606 0xf5c044800b07da) (w 0x2dc04780b70592 0x93407a80088063 0xf1c17283df01d6 0xc601880898016))))))))) (q (q (q (q (q (q (w 0x6640ca810f0251 0x2de018814f0646 0x6540828175001d 0x118a007c14f0332) (w 0xaa05dc0310016 0xf3a060c0b701da 0x9ba024c0b10092 0x42c00e809f04b6)) (q (w 0x6640ca8105021e 0x12402283910176 0x3041f78095051a 0x224018814f016e) (w 0x9200ec00b07da 0x97400d40258132 0x11c05380388037 0xe602381428063))) (q (q (w 0x172022c0470089 0x11c0304049808e 0x18602380b880bb 0x22a044c047017d) (w 0x11c064408b808e 0x8602380208133 0x28a02ac04700a9 0x11c07340a3808e)) (q (w 0x2a602380a88163 0x117a011c0470045 0x11c04940b7808e 0x1561728054808f) (w 0xc2049c2df0179 0x1c027403185aa 0x13e0aa83dc800f 0x11dc15780cb02c1)))) (q (q (q (w 0xe205cc1110332 0x47c16f808700ce 0x8e16f802280cf 0xcc0df84690011) (w 0x20c00340bb849a 0x23404781bf0032 0x41a003c1890906 0x1641f74083800a)) (q (w 0x1661e783ed0056 0x3fa002c00501fd 0x7a4024836100ce 0x1402c406380c6) (w 0xdc1db808307ea 0x1d4038800906d6 0x2ec1eb824d00e6 0x2c03183c6800b))) (q (q (w 0x2741d74063876e 0x53c0aa83f30102 0x16403180ff0046 0x14400583c7079e) (w 0xedc14f800707ea 0x1404681bf01ea 0x49a003c0bb07ae 0x64003817d01aa)) (q (w 0x23404781bf003e 0x16005824d000a 0x1e080806d0205 0x66058844500b9) (w 0x9200fc0b9076d 0x362011c00b0216 0x41c0402582ea 0x59401c4001847e))))) (q (q (q (q (w 0x7600e83b680b3 0xf3c1fa808503b9 0x19e10e83dc80c7 0x166053805900f9) (w 0xf7402780670035 0x33a00dc3db07b2 0x13e1e7802b02ee 0x5d404680110329)) (q (w 0x47c049820900d2 0x654012808c8023 0x21c01c814f00a2 0x1ac1164025823e) (w 0x6201cc047051e 0x10440bd80ab01c2 0x1241ab83ef02ee 0xfac1db80450722))) (q (q (w 0x13c1f6401987e6 0x2d40cb404f876e 0x22c0148105011e 0x3440248357016e) (w 0x614001800880cf 0x44403c809080d3 0xee005803b00d2 0x2c1e683c50049)) (q (w 0x1b616f804906c2 0x99424980f7013d 0x16c0cc40718862 0x10a02dc00b0222) (w 0x10e088805b08ee 0xff422680ad07fd 0x96c04c405b87a2 0xde01b83b680eb)))) (q (q (q (w 0xeda01ec0ef0079 0x40c1db40798222 0x20607781ec80fb 0xeda041c1ef076d) (w 0x12c1db408582be 0xd601a83b68097 0xeda043c0fd076d 0x3e41db40038006)) (q (w 0x1e00383b68117 0x13a011c023076d 0x3bc00c404f81de 0x1a603483b68033) (w 0xeda01dc03b076d 0x17c1db40438086 0x24e00283de80bf 0x5403e827f03e1))) (q (q (w 0x10d403480910026 0x9d400c40138016 0xd841e780a7004a 0xb9400980810092) (w 0x16a009c3eb0126 0x561728025014e 0x24402884530041 0x6c04981d50052)) (q (w 0x114044839d06e6 0x5bc04b809305ca 0x28a009c3eb0026 0x402b802f00b2) (w 0x17419c802d046a 0x1241b080a700aa 0x1241b0801505ca 0x6172805d0736)))))) (q (q (q (q (q (w 0x1241b0803107e5 0xec04982e5053a 0x10200ac3eb0026 0x7e40b8820100f6) (w 0x1c00f8027006e 0x66423b80c30166 0x1e402580030086 0x41eb40038016)) (q (w 0xc2c00181a3079e 0xbfc00982750126 0x1fa000c3eb002a 0x6000802300be) (w 0xffc1bf806b008d 0xa3c05380a50476 0xe6c1e782e5004a 0x12402e806d06c2))) (q (q (w 0xbfc13a809305ca 0xe07f80010616 0x4001829d07d5 0x13a001c01d0003) (w 0x24c172804906ae 0x41f680030532 0xc2c07183e68003 0xfcc17f83f50586)) (q (w 0x27a001c0ff0126 0xc02f806f010a 0xe41fa4007803a 0xf3c01280a507ce) (w 0x12402e83610736 0x1c122809305ca 0x3fc17f830b04ea 0xc038817f0002)))) (q (q (q (w 0xf3a001c0070002 0x1241b083410022 0xeec1f6809305ca 0x41c008c0070006) (w 0x4600880dc8027 0x94a00ac00506dd 0x3c11b82f900ea 0x25403183f507de)) (q (w 0xe44000800507e6 0x1841c580450746 0xeec1e780670142 0xfb4009809305ca) (w 0xc01580070006 0xccc01f8008801f 0x72c12c837f0362 0xf9c13c8237047a))) (q (q (w 0x284052809500c6 0x4841e7806701a2 0x1c41f682450066 0x3c030838b0002) (w 0xb9400380030776 0x2600980110126 0x241e780d10135 0x403883ed0026)) (q (w 0xb940038003001e 0x2c1e380110126 0xe0dc80e88003 0x2003c30f0001) (w 0x5f4000400980e6 0x460928000801f 0x2009c0770001 0x21c0004019806a))))) (q (q (q (w 0x7604580008037 0xa000c0170001 0x10d400c80830912 0x6c0344003803a) (w 0xe21a80910006 0xf1c0fd80530151 0xf5c0d380af07ce 0x7417683df07d6)) (q (w 0x2c00380110006 0x7404280008007 0xf2000c0110006 0x194047808d001a) (w 0x404680050016 0x13406380128003 0x12dc0058015001e 0x23c00680010066))) (w 0x9011a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2514912 : (runProg 5 (evenMask 217) (s2514912,get4 s2514912 0) p2514912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h12 h16 h95 h111 h112 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u79 := (R (R (R Z3972 u15 15) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2514912 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z2145 98),Z4158,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z660 79),Z2755,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u127 (R u125 Z3153 125) 127),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3774,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u12 Z2243 12),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z917,Z2870,Z917,Z917⟩,⟨Z1265,(R u63 Z3236 63),Z1265,Z1265⟩,⟨(R u98 Z1739 98),Z3866,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z434 65),Z2525,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z997 82),Z2965,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1366,Z3339,Z1366,Z1366⟩,⟨(R u98 Z1828 98),Z4034,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u79 Z557 79),Z2665,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u18 Z1083 18),(R u63 Z3035 63),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1444 u76 76),Z3579,(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨Z1982,Z4118,Z1982,Z1982⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2181,Z4165,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R u78 Z721 78) u80 80),Z2794,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u8 Z1192 8),(R u127 (R u125 Z3163 125) 127),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3799,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩,⟨⟨Z300,(R u78 Z2364 78),Z300,Z300⟩,⟨(R Z941 u17 17),(R (R Z2906 u119 119) u128 128),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1286 u81 81),(R u63 (R Z3247 u61 61) 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1778,Z3881,Z1778,Z1778⟩⟩,⟨⟨(R u65 Z449 65),Z2598,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1009 82),Z2978,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3498,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1866,Z4044,Z1866,Z1866⟩⟩,⟨⟨Z618,Z2681,Z618,Z618⟩,⟨(R u82 Z1114 82),Z3086,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1470 u61 61),Z3596,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1997,Z4127,Z1997,Z1997⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u63 Z2814 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1217 96),(R u125 Z3175 125),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 Z1643 96),Z3826,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z2394 63),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z960,Z2912,Z960,Z960⟩,⟨(R u82 Z1325 82),Z3317,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1791,Z3885,Z1791,Z1791⟩⟩,⟨⟨Z512,(R (R Z2641 u119 119) u123 123),Z512,Z512⟩,⟨Z1038,(R Z3016 u114 114),Z1038,Z1038⟩,⟨Z1398,Z3539,Z1398,Z1398⟩,⟨(R Z1903 u97 97),Z4059,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z2697 u114 114),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1151,Z3096,Z1151,Z1151⟩,⟨(R u125 Z1482 125),Z3641,(R u125 Z1482 125),(R u125 Z1482 125)⟩,⟨(R (R Z2010 u111 111) u119 119),(R (R Z4138 u48 48) u112 112),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z2221 u111 111) u123 123),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z906 82),(R u63 Z2821 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R u125 Z3212 125),Z1235,Z1235⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3835,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),Z2499,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z964 u81 81),(R u125 Z2945 125),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u82 Z1332 82),Z3331,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1796 u97 97),Z4028,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2646 u119 119) u123 123),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1065,(R u63 Z3025 63),Z1065,Z1065⟩,⟨(R u96 Z1425 96),Z3574,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u98 Z1937 98),Z4108,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u79 Z656 79),(R Z2724 u61 61),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1158,(R (R Z3120 u123 123) u128 128),Z1158,Z1158⟩,⟨(R u96 Z1527 96),Z3735,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2059 u72 72) u112 112),Z4154,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2157 98),Z4160,(R u65 Z24 65)⟩,⟨(R (R u78 Z718 78) u80 80),Z2782,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 (R u125 Z3154 125) 127),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1539 96),Z3786,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z2299 u61 61),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z922,Z2881,Z922,Z922⟩,⟨Z1267,(R u63 Z3242 63),Z1267,Z1267⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3873,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z998 82),Z2966,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1367,Z3341,Z1367,Z1367⟩,⟨(R u98 Z1836 98),Z4039,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z558,(R Z2673 u50 50),Z558,Z558⟩,⟨(R u82 Z1103 82),(R u63 Z3036 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1447,Z3591,Z1447,Z1447⟩,⟨Z1983,Z4121,Z1983,Z1983⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2191,Z4167,(R u1 Z100 1)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z2804 u114 114),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1210 96),(R u127 (R u125 Z3164 125) 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u63 Z1566 63),Z3803,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u8 Z310 8),(R u78 Z2374 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z948,(R (R Z2907 u119 119) u128 128),Z948,Z948⟩,⟨(R u82 Z1316 82),(R u63 Z3265 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1780,Z3882,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z450 65),Z2616,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1011 82),Z2992,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3506,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1872,Z4048,Z1872,Z1872⟩⟩,⟨⟨Z637,Z2682,Z637,Z637⟩,⟨(R u82 Z1115 82),Z3092,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1471 u61 61),Z3613,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2005 u111 111) u119 119),(R (R Z4135 u48 48) u112 112),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u63 Z2815 63),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 Z1223 96),Z3196,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3829,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z2396 63),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z961,(R Z2934 u61 61),Z961,Z961⟩,⟨(R u82 Z1328 82),Z3325,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1792,Z3886,Z1792,Z1792⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z2642 u119 119) u123 123),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1053,(R u63 Z3019 63),Z1053,Z1053⟩,⟨Z1403,Z3540,Z1403,Z1403⟩,⟨(R u34 Z1906 34),Z4061,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z2699 u114 114),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1153,Z3112,Z1153,Z1153⟩,⟨(R Z1494 u95 95),Z3686,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u8 Z2021 8),(R (R Z4139 u48 48) u112 112),(R u8 Z2021 8),(R u8 Z2021 8)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z2222 u111 111) u123 123),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z907 82),(R u63 Z2823 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1236,(R Z3229 u128 128),Z1236,Z1236⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3837,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z966 u81 81),(R u125 Z2956 125),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1341,Z3333,Z1341,Z1341⟩,⟨(R u34 Z1802 34),Z4029,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u79 Z551 79),Z2647,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1072 u81 81),(R u63 Z3029 63),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u96 Z1427 96),Z3575,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u98 Z1943 98),Z4110,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u79 Z657 79),(R Z2726 u61 61),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1161,(R (R Z3122 u123 123) u128 128),Z1161,Z1161⟩,⟨(R u96 Z1528 96),Z3756,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2076,Z4155,Z2076,Z2076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2161 98),Z4163,(R u65 Z25 65)⟩,⟨(R (R u78 Z719 78) u80 80),Z2783,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1182,(R u127 (R u125 Z3161 125) 127),Z1182,Z1182⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3787,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2324 u111 111),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z934,Z2883,Z934,Z934⟩,⟨Z1274,(R u63 Z3244 63),Z1274,Z1274⟩,⟨Z1746,Z3875,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z446 65),Z2594,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1000 82),Z2969,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1375,Z3488,Z1375,Z1375⟩,⟨(R u98 Z1837 98),Z4040,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z562 u76 76),Z2678,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u82 Z1107 82),(R u63 Z3037 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1464,Z3593,Z1464,Z1464⟩,⟨Z1984,Z4122,Z1984,Z1984⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2193,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u63 Z2808 63),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1212,(R u127 (R u125 Z3165 125) 127),Z1212,Z1212⟩,⟨(R u63 Z1568 63),Z3806,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z316,(R u78 Z2375 78),Z316,Z316⟩,⟨Z950,(R (R Z2909 u119 119) u128 128),Z950,Z950⟩,⟨(R u82 Z1319 82),(R u63 Z3266 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1789,Z3883,Z1789,Z1789⟩⟩,⟨⟨(R u78 Z491 78),Z2619,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1025,Z2995,Z1025,Z1025⟩,⟨(R (R Z1393 u95 95) u123 123),Z3536,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1892,Z4055,Z1892,Z1892⟩⟩,⟨⟨Z638,Z2691,Z638,Z638⟩,⟨(R u82 Z1120 82),Z3093,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1473 u61 61),Z3620,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2008 u111 111) u119 119),(R (R Z4136 u48 48) u112 112),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2217 u111 111) u123 123),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z890 18),(R u63 Z2817 63),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u96 Z1226 96),(R Z3199 u61 61),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3830,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z342,(R u63 Z2399 63),Z342,Z342⟩,⟨Z962,(R Z2935 u61 61),Z962,Z962⟩,⟨(R u82 Z1329 82),Z3327,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1794 u97 97),Z4017,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨Z528,(R Z2644 u123 123),Z528,Z528⟩,⟨Z1063,(R u63 Z3023 63),Z1063,Z1063⟩,⟨(R u12 Z1404 12),Z3542,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u34 Z1911 34),Z4063,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z2700,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1154,Z3117,Z1154,Z1154⟩,⟨Z1500,Z3716,Z1500,Z1500⟩,⟨Z2040,(R (R Z4140 u48 48) u112 112),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u12 Z2233 12),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z910 82),(R u63 Z2824 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1247,(R u63 Z3233 63),Z1247,Z1247⟩,⟨(R u98 Z1735 98),Z3858,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z2512 u17 17) u33 33) u50 50),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z967 u81 81),(R u125 Z2957 125),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1363,Z3335,Z1363,Z1363⟩,⟨(R u98 Z1826 98),Z4030,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u79 Z555 79),Z2652,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1074 u81 81),(R u63 Z3030 63),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u96 Z1433 96),Z3577,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u98 Z1949 98),Z4112,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R u79 Z658 79),(R u125 Z2744 125),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 (R u125 Z3151 125) 127),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3763,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2115 u97 97),Z4156,(R Z2115 u97 97),(R Z2115 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2179,Z4164,(R u65 Z28 65)⟩,⟨(R (R u78 Z720 78) u80 80),Z2793,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1189,(R u127 (R u125 Z3162 125) 127),Z1189,Z1189⟩,⟨(R u96 Z1541 96),Z3789,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u78 Z2362 78),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z935,Z2904,Z935,Z935⟩,⟨(R Z1285 u81 81),(R u63 Z3246 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1763,Z3880,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z447 65),Z2596,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1007 82),Z2977,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3496,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),(R (R Z4041 u48 48) u112 112),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z2680,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u82 Z1113 82),Z3071,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1469 u61 61),Z3594,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z1991,(R (R Z4124 u48 48) u112 112),Z1991,Z1991⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u63 Z2811 63),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1213 96),(R u127 (R u125 Z3166 125) 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u63 Z1571 63),Z3809,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z319,(R Z2376 u112 112),Z319,Z319⟩,⟨Z952,(R (R Z2910 u119 119) u128 128),Z952,Z952⟩,⟨(R u82 Z1322 82),(R u63 Z3269 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1790,Z3884,Z1790,Z1790⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z2620,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨Z1037,Z3004,Z1037,Z1037⟩,⟨Z1394,Z3538,Z1394,Z1394⟩,⟨Z1893,(R (R Z4056 u48 48) u112 112),Z1893,Z1893⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z2696 u114 114),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1129,Z3094,Z1129,Z1129⟩,⟨(R u125 Z1480 125),Z3639,(R u125 Z1480 125),(R u125 Z1480 125)⟩,⟨(R (R Z2009 u111 111) u119 119),(R (R Z4137 u48 48) u112 112),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2219 u111 111) u123 123),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2820 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1231 u72 72),(R u125 Z3211 125),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3832,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z2488,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z963,(R Z2938 u61 61),Z963,Z963⟩,⟨(R u82 Z1331 82),Z3328,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z1795 u97 97),(R (R Z4025 u48 48) u112 112),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z532,(R (R Z2645 u119 119) u123 123),Z532,Z532⟩,⟨Z1064,(R u63 Z3024 63),Z1064,Z1064⟩,⟨(R u96 Z1421 96),Z3543,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u98 Z1932 98),(R (R Z4105 u48 48) u112 112),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u78 Z650 78),(R Z2722 u61 61),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1155,(R (R Z3119 u123 123) u128 128),Z1155,Z1155⟩,⟨Z1507,Z3722,Z1507,Z1507⟩,⟨Z2043,Z4153,Z2043,Z2043⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u12 Z2239 12),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2826 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1248,(R u63 Z3234 63),Z1248,Z1248⟩,⟨(R u98 Z1736 98),Z3861,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z406,(R (R (R Z2513 u17 17) u33 33) u50 50),Z406,Z406⟩,⟨(R u18 Z983 18),Z2958,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1364,Z3337,Z1364,Z1364⟩,⟨(R u98 Z1827 98),Z4032,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z556 79),Z2664,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1076,(R u63 Z3031 63),Z1076,Z1076⟩,⟨(R u96 Z1438 96),Z3578,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z1958,(R (R Z4115 u48 48) u112 112),Z1958,Z1958⟩⟩,⟨⟨(R u79 Z659 79),(R u125 Z2746 125),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u125 Z3152 125) 127),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1530 96),Z3773,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u34 Z2125 34),Z4157,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2514912 ok2514912)
