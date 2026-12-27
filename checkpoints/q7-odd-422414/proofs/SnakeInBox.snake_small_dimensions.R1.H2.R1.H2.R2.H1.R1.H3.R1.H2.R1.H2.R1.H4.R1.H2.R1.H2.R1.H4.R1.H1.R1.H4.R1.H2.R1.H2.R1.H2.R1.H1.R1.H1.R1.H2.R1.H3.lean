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
private def s2577738 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 111225898279995991999184944) (lf 141838208024582) (lf 141838208024582)) (node (lf 1417261) (lf 1056887) (lf 1417261) (lf 1417261)) (node (lf 1531963) (lf 3375473) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 136354072559706) (lf 1810525) (lf 1810525))) (node (node (lf 14362787991) (lf 68727597867123) (lf 14362787991) (lf 14362787991)) (node (lf 96768768688294) (lf 3350935) (lf 96768768688294) (lf 96768768688294)) (node (lf 1548461) (lf 3383707) (lf 1548461) (lf 1548461)) (lf 57731273252903)) (node (node (lf 30239724216359) (lf 7986896951) (lf 30239724216359) (lf 30239724216359)) (node (lf 133602945179827) (lf 3359031) (lf 133602945179827) (lf 133602945179827)) (node (lf 7047028807) (lf 136351656640566) (lf 7047028807) (lf 7047028807)) (lf 132506789404841)) (node (node (lf 15637749927) (lf 2072819) (lf 15637749927) (lf 15637749927)) (node (lf 101717107859607) (lf 3440975) (lf 101717107859607) (lf 101717107859607)) (node (lf 16107839694) (lf 1982578) (lf 16107839694) (lf 16107839694)) (lf 13429788193594314162220))) (node (node (node (lf 3154239495) (lf 132507057660081) (lf 3154239495) (lf 3154239495)) (node (lf 11879686285) (lf 974959) (lf 11879686285) (lf 11879686285)) (node (lf 11584834534455803985946) (lf 3482023) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087631) (lf 136354877866086) (lf 6376087631) (lf 6376087631))) (node (node (lf 14832607387) (lf 139104933028083) (lf 14832607387) (lf 14832607387)) (node (lf 11879702701) (lf 3547567) (lf 11879702701) (lf 11879702701)) (node (lf 4228341807) (lf 3506559) (lf 4228341807) (lf 4228341807)) (lf 1900775)) (node (node (lf 10847144912192706764806) (lf 2039929) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12416622771) (lf 3506487) (lf 12416622771) (lf 12416622771)) (node (lf 1695823) (lf 126456320278586) (lf 1695823) (lf 1695823)) (lf 131957033582760)) (node (node (lf 1044936280432255142) (lf 1990891) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 100617260679318) (lf 3391835) (lf 100617260679318) (lf 100617260679318)) (node (lf 103367511432038389123694614) (lf 131955220676686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7584211051))) (node (node (node (lf 13892968591) (lf 132506990543024) (lf 13892968591) (lf 13892968591)) (node (lf 34637770743847) (lf 909375) (lf 34637770743847) (lf 34637770743847)) (node (lf 1548349) (lf 3424633) (lf 1548349) (lf 1548349)) (node (lf 1802456) (lf 138554169589866) (lf 1802456) (lf 1802456))) (node (node (lf 1261710) (lf 138554908754100) (lf 1261710) (lf 1261710)) (node (lf 16174686377) (lf 3326245) (lf 16174686377) (lf 16174686377)) (node (lf 12617973936) (lf 128654538260526) (lf 12617973936) (lf 12617973936)) (lf 1892518)) (node (node (lf 127005875364007) (lf 113643749955258445145505848) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443187381) (lf 3473723) (lf 16443187381) (lf 16443187381)) (node (lf 100949364644899552838074382) (lf 136351925076026) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13355938164705535475786)) (node (node (lf 32438747488267) (lf 1925307) (lf 32438747488267) (lf 32438747488267)) (node (lf 8120639543) (lf 3359079) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 131955757547606) (lf 1777753) (lf 1777753)) (lf 7449960551))) (node (node (node (lf 5838921751) (lf 13651122103080490516530) (lf 5838921751) (lf 5838921751)) (node (lf 91277957943849737030778894) (lf 8658067569) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1548475) (lf 3375485) (lf 1548475) (lf 1548475)) (node (lf 194620672491619) (lf 136355683172466) (lf 194620672491619) (lf 194620672491619))) (node (node (lf 1482921) (lf 8121147479) (lf 1482921) (lf 1482921)) (node (lf 63225610018867) (lf 3440943) (lf 63225610018867) (lf 63225610018867)) (node (lf 178126521466952) (lf 1490998) (lf 178126521466952) (lf 178126521466952)) (lf 66528037642313)) (node (node (lf 7046766631) (lf 136905574121656) (lf 7046766631) (lf 7046766631)) (node (lf 93696104730989123407855638) (lf 3293509) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965263) (lf 1785946) (lf 7583965263) (lf 7583965263)) (lf 15839617194)) (node (node (lf 129204361732267) (lf 14020102025498287898684) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711622839) (lf 3359083) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 126458467762266) (lf 51133398278171) (lf 51133398278171)) (lf 7449927727)))) (node (node (node (node (lf 2617368583) (lf 111225898279995991998988336) (lf 2617368583) (lf 2617368583)) (node (lf 11879686315) (lf 1056879) (lf 11879686315) (lf 11879686315)) (node (lf 32439015923739) (lf 3408241) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810651) (lf 128658296356966) (lf 1810651) (lf 1810651))) (node (node (lf 1269787) (lf 68727329415221) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 3449251) (lf 96768768688270) (lf 96768768688270)) (node (lf 16980091053) (lf 3408255) (lf 16980091053) (lf 16980091053)) (lf 108203214782563847118798886)) (node (node (lf 56628540153895) (lf 7986798679) (lf 56628540153895) (lf 56628540153895)) (node (lf 133603213631667) (lf 3408183) (lf 133603213631667) (lf 133603213631667)) (node (lf 58829979639883) (lf 1523770) (lf 58829979639883) (lf 58829979639883)) (lf 136904835915945)) (node (node (lf 12416589993) (lf 2072811) (lf 12416589993) (lf 12416589993)) (node (lf 101167352135846) (lf 3490127) (lf 101167352135846) (lf 101167352135846)) (node (lf 63228026216531) (lf 2031736) (lf 63228026216531) (lf 63228026216531)) (lf 131957302050988))) (node (node (node (lf 5301985295) (lf 132506789224625) (lf 5301985295) (lf 5301985295)) (node (lf 15906250925) (lf 974943) (lf 15906250925) (lf 15906250925)) (node (lf 11584834533905444192282) (lf 3391859) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376054863) (lf 138553901154406) (lf 6376054863) (lf 6376054863))) (node (node (lf 103364428988556) (lf 136905641320629) (lf 103364428988556) (lf 103364428988556)) (node (lf 11879702697) (lf 3383707) (lf 11879702697) (lf 11879702697)) (node (lf 4228309039) (lf 3539327) (lf 4228309039) (lf 4228309039)) (lf 15571148966)) (node (node (lf 100617059377319) (lf 66528306077753) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058227) (lf 3522871) (lf 12685058227) (lf 12685058227)) (node (lf 100949364644900102929465414) (lf 128655343566906) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136355080093864)) (node (node (lf 1400875) (lf 1990875) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 3318163) (lf 1515577) (lf 1515577)) (node (lf 1769687) (lf 138552290541646) (lf 1769687) (lf 1769687)) (lf 7584211047))) (node (node (node (lf 13825851535) (lf 132506722107568) (lf 13825851535) (lf 13825851535)) (node (lf 91277957943850287122169894) (lf 778303) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68723570860077) (lf 3449251) (lf 68723570860077) (lf 68723570860077)) (node (lf 1802448) (lf 133057014022256) (lf 1802448) (lf 1802448))) (node (node (lf 1228942) (lf 138555110105268) (lf 1228942) (lf 1228942)) (node (lf 1080961229026328744) (lf 3326247) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1540280) (lf 131953073193006) (lf 1540280) (lf 1540280)) (lf 1908841)) (node (node (lf 100067236446375) (lf 136905641238745) (lf 100067236446375) (lf 100067236446375)) (node (lf 16443220149) (lf 3522875) (lf 16443220149) (lf 16443220149)) (node (lf 1704143) (lf 138550948364346) (lf 1704143) (lf 1704143)) (lf 13355938164705535475754)) (node (node (lf 58827831894059) (lf 1794235) (lf 58827831894059) (lf 58827831894059)) (node (lf 8120639529) (lf 3424615) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 133055269191766) (lf 8120901719) (lf 8120901719)) (lf 7449960527))) (node (node (node (lf 47832446984211) (lf 13651122102529593851954) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318524510351) (lf 8658034801) (lf 97318524510351) (lf 97318524510351)) (node (lf 16980091067) (lf 3391869) (lf 16980091067) (lf 16980091067)) (node (lf 194621209395299) (lf 138555109113976) (lf 194621209395299) (lf 194621209395299))) (node (node (lf 1482925) (lf 8121147447) (lf 1482925) (lf 1482925)) (node (lf 32439284424723) (lf 3457327) (lf 32439284424723) (lf 32439284424723)) (node (lf 56630687948871) (lf 119858981978166) (lf 56630687948871) (lf 56630687948871)) (lf 66528037642281)) (node (node (lf 7046832169) (lf 136905573990584) (lf 7046832169) (lf 7046832169)) (node (lf 93696104730989123407757334) (lf 3342661) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965261) (lf 1884262) (lf 7583965261) (lf 7583965261)) (lf 68727060930667)) (node (node (lf 102266259734699) (lf 16980484285) (lf 102266259734699) (lf 102266259734699)) (node (lf 16711622837) (lf 3391851) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 128657491050586) (lf 50033349713947) (lf 50033349713947)) (lf 7449731119)))) (node (node (node (node (lf 1409165) (lf 111225898279995991730552880) (lf 1409165) (lf 1409165)) (node (lf 12684992683) (lf 1056863) (lf 12684992683) (lf 12684992683)) (node (lf 11584834534455804051498) (lf 3441009) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 2072797) (lf 131956831289446) (lf 2072797) (lf 2072797))) (node (node (lf 1532059) (lf 68727597867093) (lf 1532059) (lf 1532059)) (node (lf 1450033) (lf 3482023) (lf 1450033) (lf 1450033)) (node (lf 2072765) (lf 3441023) (lf 2072765) (lf 2072765)) (lf 108203214782563847118569510)) (node (node (lf 30239724199943) (lf 7986798647) (lf 30239724199943) (lf 30239724199943)) (node (lf 102266796671155) (lf 3424567) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448843) (lf 117660227125306) (lf 5436448843) (lf 5436448843)) (lf 136905372803241)) (node (node (lf 15637815465) (lf 2072795) (lf 15637815465) (lf 15637815465)) (node (lf 101167352135830) (lf 3424599) (lf 101167352135830) (lf 101167352135830)) (node (lf 1761367) (lf 2064508) (lf 1761367) (lf 1761367)) (lf 138554371817644))) (node (node (node (lf 43433863536651) (lf 132506990739664) (lf 43433863536651) (lf 43433863536651)) (node (lf 15906349229) (lf 974911) (lf 15906349229) (lf 15906349229)) (node (lf 12685107379) (lf 3424627) (lf 12685107379) (lf 12685107379)) (node (lf 14832836817) (lf 131957099724906) (lf 14832836817) (lf 14832836817))) (node (node (lf 120958896734348) (lf 139104933028021) (lf 120958896734348) (lf 120958896734348)) (node (lf 16174686383) (lf 3178789) (lf 16174686383) (lf 16174686383)) (node (lf 12685090993) (lf 1425454) (lf 12685090993) (lf 12685090993)) (lf 15571148966)) (node (node (lf 127005338443943) (lf 113643749955258445950943320) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685090997) (lf 3391803) (lf 12685090997) (lf 12685090997)) (node (lf 100949364644900102929465358) (lf 131953878499386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136355549880488)) (node (node (lf 32438747504683) (lf 1990843) (lf 32438747504683) (lf 32438747504683)) (node (lf 66524279136309) (lf 3514795) (lf 66524279136309) (lf 66524279136309)) (node (lf 14497276054) (lf 126458199326806) (lf 14497276054) (lf 14497276054)) (lf 7584211023))) (node (node (node (lf 1474709) (lf 1990771) (lf 1474709) (lf 1474709)) (node (lf 91277957943850287122169870) (lf 14093888997944969642046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12685107381) (lf 3539321) (lf 12685107381) (lf 12685107381)) (node (lf 1769680) (lf 136355548954736) (lf 1769680) (lf 1769680))) (node (node (lf 160532187676712) (lf 8121147507) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 3359023) (lf 1466419) (lf 1466419)) (node (lf 1540272) (lf 136351119769646) (lf 1540272) (lf 1540272)) (lf 66528037642343)) (node (node (lf 126455515512999) (lf 136905641107641) (lf 126455515512999) (lf 126455515512999)) (node (lf 1499191) (lf 3350935) (lf 1499191) (lf 1499191)) (node (lf 1695886) (lf 1687630) (lf 1695886) (lf 1695886)) (lf 13355938164705535279146)) (node (node (lf 58827026554891) (lf 1135040162709586106) (lf 58827026554891) (lf 58827026554891)) (node (lf 12416639157) (lf 3457383) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 136353804124246) (lf 16711885015) (lf 16711885015)) (lf 7449960495))) (node (node (node (lf 47832446984199) (lf 16443662515) (lf 47832446984199) (lf 47832446984199)) (node (lf 97318524477583) (lf 3162371) (lf 97318524477583) (lf 97318524477583)) (node (lf 1548469) (lf 3416479) (lf 1548469) (lf 1548469)) (lf 1892455)) (node (node (lf 12081004712) (lf 7986896999) (lf 12081004712) (lf 12081004712)) (node (lf 63225878470707) (lf 3506479) (lf 63225878470707) (lf 63225878470707)) (node (lf 56630151012359) (lf 126456051843126) (lf 56630151012359) (lf 56630151012359)) (lf 13282196226605859799080)) (node (node (lf 11879653543) (lf 136904768684216) (lf 11879653543) (lf 11879653543)) (node (lf 93696104730988573316399126) (lf 3293511) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7583965257) (lf 1917034) (lf 7583965257) (lf 7583965257)) (lf 68727060930637)) (node (node (lf 128655344107691) (lf 139104664395965) (lf 128655344107691) (lf 128655344107691)) (node (lf 16711622825) (lf 3457387) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955625001034) (lf 131956025983066) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1974385)))) (node (node (node (node (lf 1171471) (lf 132507057856689) (lf 1171471) (lf 1171471)) (node (lf 12685025453) (lf 1056831) (lf 12685025453) (lf 12685025453)) (node (lf 11584834534455804051482) (lf 3457393) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087639) (lf 133056342933606) (lf 6376087639) (lf 6376087639))) (node (node (lf 1794203) (lf 68727597867061) (lf 1794203) (lf 1794203)) (node (lf 7583703087) (lf 3514795) (lf 7583703087) (lf 7583703087)) (node (lf 4228341815) (lf 3473791) (lf 4228341815) (lf 4228341815)) (lf 108203214782563297027211302)) (node (node (lf 56628540203047) (lf 7986667575) (lf 56628540203047) (lf 56628540203047)) (node (lf 133053390684339) (lf 3473719) (lf 133053390684339) (lf 133053390684339)) (node (lf 7315529805) (lf 119859250413626) (lf 7315529805) (lf 7315529805)) (lf 136355549880550)) (node (node (lf 15637881001) (lf 2072763) (lf 15637881001) (lf 15637881001)) (node (lf 101167352037526) (lf 3490135) (lf 101167352037526) (lf 101167352037526)) (node (lf 103367511432038939215052822) (lf 128656685744206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 138554573168812))) (node (node (node (lf 43433863536647) (lf 132506990739632) (lf 43433863536647) (lf 43433863536647)) (node (lf 1433647) (lf 909407) (lf 1433647) (lf 1433647)) (node (lf 12685107371) (lf 3375481) (lf 12685107371) (lf 12685107371)) (node (lf 14765719760) (lf 136355146301546) (lf 14765719760) (lf 14765719760))) (node (node (lf 1261718) (lf 136355885498548) (lf 1261718) (lf 1261718)) (node (lf 16174686381) (lf 3309861) (lf 16174686381) (lf 16174686381)) (node (lf 12617973936) (lf 126455514972206) (lf 12617973936) (lf 12617973936)) (lf 15571148966)) (node (node (lf 127005875314855) (lf 113643749955258445950812216) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416622741) (lf 3440955) (lf 12416622741) (lf 12416622741)) (node (lf 100949364644900102929432590) (lf 133053390143546) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1925227)) (node (node (lf 58827026571307) (lf 1925339) (lf 58827026571307) (lf 58827026571307)) (node (lf 66524279136297) (lf 3342691) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761430) (lf 128657222615126) (lf 1761430) (lf 1761430)) (lf 7584210991))) (node (node (node (lf 1237015) (lf 13651122103080490647602) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122137102) (lf 8658067577) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12685107373) (lf 3187075) (lf 12685107373) (lf 12685107373)) (node (lf 63229100089443) (lf 138554572243056) (lf 63229100089443) (lf 63229100089443))) (node (node (lf 1417385) (lf 8121147495) (lf 1417385) (lf 1417385)) (node (lf 32439284441139) (lf 3408175) (lf 32439284441139) (lf 32439284441139)) (node (lf 1507504) (lf 102266795671606) (lf 1507504) (lf 1507504)) (lf 66527500754985)) (node (node (lf 126456052383911) (lf 136904835801273) (lf 126456052383911) (lf 126456052383911)) (node (lf 93696104730989123407855654) (lf 3547567) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712209) (lf 1753174) (lf 1712209) (lf 1712209)) (lf 13355938164155175485482)) (node (node (lf 102816082665643) (lf 14020102025498824769596) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416639145) (lf 3342697) (lf 12416639145) (lf 12416639145)) (node (lf 16644776150) (lf 138552827412566) (lf 16644776150) (lf 16644776150)) (lf 7449927759))) (node (node (node (lf 14429905047) (lf 16376553650) (lf 14429905047) (lf 14429905047)) (node (lf 96218744414351) (lf 3326211) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980091061) (lf 3359103) (lf 16980091061) (lf 16980091061)) (lf 57731273482279)) (node (node (lf 1368103) (lf 7986896983) (lf 1368103) (lf 1368103)) (node (lf 63225610002451) (lf 3522863) (lf 63225610002451) (lf 63225610002451)) (node (lf 12027736546106405347334) (lf 131953610063926) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 136905372803303)) (node (node (lf 12416524455) (lf 1121530463204868280) (lf 12416524455) (lf 12416524455)) (node (lf 101717107957911) (lf 3359055) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948559) (lf 1966192) (lf 16174948559) (lf 16174948559)) (lf 68727060930605)) (node (node (lf 128655344124075) (lf 1139544861982818492) (lf 128655344124075) (lf 128655344124075)) (node (lf 1116994424628740264) (lf 3342701) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14765744282) (lf 133055537627226) (lf 14765744282) (lf 14765744282)) (lf 111225898279995991999184976)))))
set_option maxRecDepth 65536 in
private def p2577738 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbe1c281ef065d 0xcbc0f581f90665 0xbc619082f0865f 0xe7617983130571) (w 0xc1618883130609 0xa5215ac3210569 0xc3a155c2ab063e 0xc8418f43118642)) (q (w 0xe8615282f4873f 0xe7c18743a3834e 0xb0618882c0873f 0xc02188c0610399) (w 0xc7e18f83a58642 0xc021d3c0470125 0xca414a42b5856a 0x8dc11c836c8653))) (q (q (w 0xe2412183748753 0x8ec19e43a98752 0x9141c4433d846e 0x25219ec33d0682) (w 0x34411943ab80e6 0xebe06480c4875b 0x6521d8c15f0419 0xbb417143b382be)) (q (w 0xb1215ec2bd05c7 0xc7416642a38546 0xb3615082da858b 0xa5216dc2b10272) (w 0x22c09a4325864a 0xede15282ba876b 0xb92153c2a70591 0xc2419342c98626)))) (q (q (q (w 0x25c15dc2950576 0xafe15482be85cb 0xb2417043b9812e 0xeee054813485c3) (w 0xc7418d43bd8246 0xf06054803c877f 0xa8601a82a10561 0xba2158c0ab0781)) (q (w 0x7040d742e9863a 0x2bc09a41af809a 0xd6c0f5835e8783 0xf160b183788787) (w 0xcca183c2a5060d 0xcc2199c38d03ea 0xcc619981ef03d2 0x94217cc32105f1))) (q (q (w 0xec07f4305860a 0xc4c1864321806e 0xcce0f2820e861b 0xc3c12843c780ce) (w 0xab418b829c8793 0x1d414ec0350002 0xc74185407580de 0x364160824e855b)) (q (w 0xc5e03980988617 0x9421e5c2210431 0xcd21e6c0db0582 0xb4a19ac35100e6) (w 0x11c0d342a98552 0xa9615282c6834f 0xb7a169c1b504a1 0xc1410242df874a))))) (q (q (q (q (w 0xbf618482fc860b 0xc2604280870145 0xbea152c2a505e9 0x8240f142f5863a) (w 0x826154810483c7 0xcb215ac2b50129 0xa1416942fb8022 0x76c13c42d38516)) (q (w 0xe960ed820284f3 0x72a179c31305e5 0x846106821100ca 0x93a189c3b90629) (w 0xa9406d431582e6 0xee6032825c854b 0x8021e7c2fd03a9 0xad4101419f833e))) (q (q (w 0xbec0ed80a700e6 0xd941ae8343000e 0x994137827302aa 0x54c0ab815f06be) (w 0xad6149828f050a 0xbee0f3808d0769 0x54a1dac01102a9 0xc4c16943d182be)) (q (w 0xa3e149828f008e 0x6c40d4806100a5 0x3c4147835b05a7 0x5c40ba833906c6) (w 0xcb40b7816b003e 0xd7c0538155000e 0xd5c1da832d07a2 0x4d20c3c359030e)))) (q (q (q (w 0x4ca147c137019a 0xebc06283138196 0x2dc05d829c87a7 0xd640c48354816f) (w 0x4cc03180fe853b 0x62c1ab43d5826a 0x3dc09943d786aa 0xb6e16d803487b3)) (q (w 0xf6e09b80870265 0x93a0c3c2b5030d 0x884127c295073e 0xba419142b5846a) (w 0x7920bec29502fa 0xba6109820d0116 0x4ca153c2a705cd 0x3dc09b439f824a))) (q (q (w 0xa521efc0b107bb 0xc7419143e18646 0x63a18dc2950636 0xbb4173418f82ae) (w 0xbb6154832a85cf 0xb2a18ec2950216 0x36419582cb85ae 0x3ac09b42d7852a)) (q (w 0xf8e03381368647 0xa521f2c05501c5 0x3dc071431f863e 0xfa602781aa87cf) (w 0xc460d483110361 0x4e21f5c0610391 0xb3415942d985b2 0xbb414a41398272)))))) (q (q (q (q (q (w 0x4ec0a54107820e 0x614f80008297 0xa5201ac2af0069 0xc9c14a429f8656) (w 0xabe17582dc852b 0x2159c2eb05b1 0x50c0a5400185aa 0x72c109414b83e2)) (q (w 0x8440f2808b006e 0x84e0c0819283cb 0xb360ed831f0405 0xb5605281110269) (w 0xc8a16cc0eb0265 0x3ac09842dd814a 0x77c0ee82da85d7 0x4cc04380b283bb))) (q (q (w 0x45c09a41df826e 0x82c09b42ed815e 0x7fe18f81fe8647 0x5f60f9814302f9) (w 0xbda17fc2a105fd 0x34c11942f78542 0x30e06180e2863f 0x3a407380c9018d)) (q (w 0x3a606982308193 0x85a193c0650391 0x9da111c2230172 0x10c0d142778442) (w 0x34c0994043836e 0xfb603281368657 0x6a2084c2a90211 0x3f412e43ef837e)))) (q (q (q (w 0xfc6118825884bb 0xfce0dc81bb03b9 0xaaa1d2c1e90749 0x9401843f5847a) (w 0xfe608e813287ef 0xf321fdc04d0141 0x6a40d881b3007e 0x17c06380e4879b)) (q (w 0x32606480550072 0x24a072c2ad0431 0x2f406b43fd857e 0x3a613e80e887ff) (w 0xcb2104c209053d 0x53213ec3390256 0x5640a183a505be 0xb7e1498291050e))) (q (q (w 0x156019801100a9 0x1006031805f0141 0xce2201c01f02dd 0x100c19c4405824e) (w 0x15a093c127080f 0xd0a02fc0a100be 0x43c09a4127824e 0x43e09383f70136)) (q (w 0xf2204c3f7024d 0x4d41fd80cd022e 0xb7c1af411780be 0xd6408b80a5015a) (w 0x9c4139836506ba 0xd54003810f04ce 0x49c20484030022 0x43c201827c821f))))) (q (q (q (q (w 0xd7416f8358821f 0x46c1b2827104e6 0x2b41af8133000e 0x4bc0088355014a) (w 0x43c010802e822f 0x9408c8031022e 0x26c09a411784fa 0x49e07e81368137)) (q (w 0x8c413ec3eb04b1 0xb7e0f782048463 0xfae01b807d0801 0x83a200c1b50401) (w 0x76c0ff4409837e 0x1cc0e941ff8532 0x103615e80968817 0xe8e0cb83a30529))) (q (q (w 0xd5a207c17306a1 0xa401844118806 0xd8a014c1710322 0x105607c841382e6) (w 0x440b080ad026e 0xa60b881950052 0x104401484150265 0x2ac1ee4029880a)) (q (w 0x105e0b78356882b 0xcb220cc0c701c5 0x38a014c1290052 0xd5220dc419021a) (w 0x7d41d5441d876a 0x78e04581e28757 0x9da1d2c2990749 0xa6413c4277852e)))) (q (q (q (w 0x52e0c4814a84f3 0xad2021c23b0085 0x7a40ff42b5852e 0xe8e0f883a283ff) (w 0x102a1e6c23b0799 0x6240be440b83ea 0xe8e11e83a282fb 0x68a20fc0fb07f1)) (q (w 0x3d401e4421832e 0x692212c0f70847 0x32c06341a58276 0x10a607c8136884f) (w 0x28410780510396 0xf42028085011a 0x4ec1c541cb851e 0x72c09a436b86d6))) (q (q (w 0xcb20e5c40507ba 0x72e0e583dd8252 0x101213ec05104f9 0x7340d5442b8852) (w 0x10be0428134885b 0x4bc03480850079 0x28407180c1038e 0x1014217842480d3)) (q (w 0x28421581cb00d2 0x282034c4050362 0x71e2028425085e 0x38c20c80cb025d) (w 0x10140808069038e 0xe2c0da839a80d3 0x5840bb81948203 0x12c028810f00aa))))))) (q (q (q (q (q (q (w 0x4dc07081cb0856 0x4a4196840500d2 0x1a602e841a80ab 0x2ca087c05d0831) (w 0x1072094c0390076 0x4ca097c3dd02b2 0x6d41cc41c7823e 0xa1c18241cb870e)) (q (w 0x2940148291051a 0xd8a014c12f00aa 0x274019412f81f2 0x4be0978404851b) (w 0xf2146c28d01cd 0x2ac054812f07f2 0x962097c05507ba 0x1440d542918656))) (q (q (w 0xa40d981b506b6 0xf74097840501d6 0x1541ee8405051a 0xc1607a83f8851b) (w 0xf7402a83f90561 0x386146840501c2 0xa4075831301c5 0xf40708405025e)) (q (w 0x1541ee80ab0152 0xa40da835a8053 0x2ac070842d025e 0x1540fe812f0492) (w 0x50c0eb402987ba 0xf74056835e81c3 0x772014c02900aa 0x8841c9405582ba)))) (q (q (q (w 0x3e4099412f872e 0xa5c18d827682bb 0x2ac1fd41dd846a 0x3f40e183f084ef) (w 0x36605e80d8851b 0xc4e0fc81f50705 0x4cc08f81230079 0x8a61148258823f)) (q (w 0xc6e014812b066d 0x47c195c0b1024d 0x3f407d803c823f 0xf0208fc11f066f) (w 0x5b208fc11f0246 0x344117416d802e 0xe1e130811f04fe 0xffa1eec1e30325))) (q (q (w 0xf7409a43fb8052 0x83a1c3c263070e 0xffe09683dd84f6 0xe1e1ff8185070d) (w 0xf761c383dd0261 0x4cc13d83b106a9 0x68a0c4c3870312 0xbcc10b83fb0496)) (q (w 0xadc15c82ad0546 0x2f40cb80470126 0xcec1c0837900e6 0xcf41bd837f068e) (w 0x532125c3130636 0x50c0058095057a 0x1cc0ab815f06aa 0x4cc13d8343041a))))) (q (q (q (q (w 0x294056832d0626 0x98c133838707ba 0xc6c125818906ba 0x99c08f81a9065a) (w 0x294130826304ca 0x4ca0c4c3dd015a 0x2b413083e5084e 0x99c1c383dd0162)) (q (w 0xa7a0c4c1890352 0xa6414a420d87fa 0xa4083424b8052 0x2ee05d80dc820f) (w 0x102a13dc0f901c5 0x7dc0a742b983b6 0xfc216414f8276 0x2540018048857b))) (q (q (w 0x3b415040038126 0xbf40e9404981de 0x3be0f482cc8127 0x7a40ed80930495) (w 0x426084829e8127 0x474150c1210079 0x8ac07d825a859b 0x86010803284b7)) (q (w 0x64c13f826303c5 0x2da189c18503c7 0x1b403880450082 0x7d403982088083) (w 0x1b61b780458052 0x4d403183210165 0x9540c840b78266 0xc6e03981048413)))) (q (q (q (w 0xdca049c1970125 0xc9c114433b846a 0x78617f81e0864f 0xa41d580070065) (w 0x33407142ff857e 0x12c20c40e38196 0x6fc05683e4867b 0x8fc1cc434781f2)) (q (w 0x58c10c43798472 0x69e09d81a68433 0xdee04680870811 0xda60f981e906d1) (w 0xb92029c0530361 0xb9612281f9008e 0xdfe023840d029d 0x106210cc2890431))) (q (q (w 0xcd41c74289809e 0xe1e1f982de866b 0xec612080bd020d 0xcee1bc833b06e9) (w 0x69a0d2c0470349 0x23410741a7848e 0x83e041803c811b 0x86a1bcc0470841)) (q (w 0xe320bdc1d702f6 0xd7a0ebc34d00e6 0x30c1f8421b83de 0x3dc01c805d00ca) (w 0xf7607184188187 0x4c200ac0150055 0x24a015c0af011a 0xe3c19a8395047a)))))) (q (q (q (q (q (w 0xd441cd83990712 0x24e01c8288811b 0x1b61a283a900d9 0x6d4098c2ab0791) (w 0x2c40e083328513 0x22c05941c1806e 0x1cc15e820c8117 0x7bc1c38202857b)) (q (w 0x8c611884188407 0xf2063c0c707c9 0x1141c140c18182 0x1141c743358692) (w 0x1940d5438786a2 0xa4098404f809e 0xd0c1af81b50357 0xad21e4c35b06c6))) (q (q (w 0xd8c1a183650052 0x4841e043e586c2 0x86e10d83e48783 0x412085c0290215) (w 0xa41d541058052 0xf9612083fa8757 0xfd20a7c18b029d 0x8e418a418b8052)) (q (w 0xa3601c828c862b 0xd1a06cc24101b1 0xa6c2004347838a 0x69e0fb81a687e7) (w 0x692172c12b05c9 0xa418e41a583ee 0x4260148108863b 0xdfa1f8c0f907e1)))) (q (q (q (w 0xa5c101437f83ee 0x36601480d88407 0xc6a0f5c1eb07e5 0x90c0d2431b8052) (w 0x3be14c80ee834b 0xc521bfc12b06fd 0x4be1ca8371025e 0x4dc0ef811500d1)) (q (w 0x22405940698266 0x9408c8015026a 0x71a00ac0f501ee 0x3cc02a408981ea) (w 0x8041028227044a 0x68a02ac24d04a2 0xaac0cb81d30122 0x7ac18082f105f2))) (q (q (w 0x77a048c1ef03b6 0x6d404840f38126 0x5404780688123 0x5dc0c84015811e) (w 0xdc4048836e80d3 0x43a0bbc37706da 0x5409b81df0252 0x62c187410f811e)) (q (w 0x4a61a68385025e 0x6aa097c01504e9 0x62e1a9810102e6 0x2cc045808303b1) (w 0x23c09782cd026a 0xd2a041c10f01ee 0x93a048c3490122 0x884048802902e6))))) (q (q (q (q (w 0x23c19781770316 0x4a419d808d014e 0x20c137808f065e 0x20e08780eb002a) (w 0x5cc01481cb0261 0xdcc1cc834f0726 0xcbc08780eb0106 0x20e00a808f0676)) (q (w 0x3cc07584130435 0x540418357011e 0x20e08c8132802b 0x2361ef82ed0846) (w 0xf2048c3d106a9 0x4cc09a80f5015e 0x3ce00a83df0167 0xb32087c3c10079))) (q (q (w 0x56079801507be 0x21c08a80c30079 0xe403283f08187 0x3cc04781de81e7) (w 0x4a600a80f9026e 0x32c069834704b1 0x6fc06340cb81f2 0x3cc09480cb07e2)) (q (w 0x3e40ae81370186 0xd0a00ac08f002a 0x8bc0f140c78052 0x22409a81850197) (w 0x54092801501e7 0x3ce09280f28253 0x48c20c805d0079 0x3e40ae81370236)))) (q (q (q (w 0x5600a80890252 0x75400181450271 0xa40ed8073074a 0x6e40ad82da8007) (w 0x3bc11382250376 0x103c1a5831500aa 0xd141a88353069a 0x3be155830f0602)) (q (w 0x6d40dc82250005 0x4c412781010376 0xf8417a82ab0602 0xe0b98295076e) (w 0xe240ed819f0571 0x1cc10680030736 0xf8417a82ab0602 0xe0c0b982888007))) (q (q (w 0x7aa001c003071e 0xdd41b6836f03b6 0xaac180800306ee 0x80c0ad82b28007) (w 0x8940dd81b9006a 0x5cc18a8131044e 0xaf41c7839106de 0xc3c18080d50006)) (q (w 0x50409f40038556 0xd40b382af0342 0x5c005800900b2 0xeac1068131044e) (w 0x75c0b9831505fe 0xe541cb8371071a 0xb241db80ef0006 0xc9414a829f061e)))))))) (q (q (q (q (q (q (q (w 0x5640a740038556 0x31c13480028013 0x9b405284230102 0xf6409a813301d6) (w 0x8e41b14003802a 0xcc2001c00306ae 0x23c001803584d2 0xe1ec80b3002a)) (q (w 0xefc13c818100d1 0xd2c0ed81eb0606 0x15202cc11106a6 0xe44180830f02e6) (w 0x16401480450556 0x2940368335036a 0x1741f380b5070e 0xc088801504da))) (q (q (w 0x1141c64055809e 0xf9c05a8055069a 0xc136811100ba 0x23c09681df002a) (w 0x13c1d440458006 0x15608e803c809f 0xc0438045009e 0xa82022c01504d2)) (q (w 0x4dc027c0f7051e 0x23c01a8003008a 0x21c02a4035802a 0xd41ef8003026e) (w 0xd41ef810e8007 0x54130800301ea 0x5602881b08007 0xd605480ab0845)))) (q (q (q (w 0x2ac01a82cd0265 0x4d2001c003065a 0xe0018137009e 0xeea01ac28f0079) (w 0x100c00140458242 0x13e01c833c8007 0x64202cc0f70125 0x32c09a4069830a)) (q (w 0x5b2036c185024a 0x9841d6408182e2 0xec1194093843e 0x100c0c383d68167) (w 0x5c07580d8816b 0x32e0ba8362818f 0xc2a077c1870539 0x5c11080bd01e2))) (q (q (w 0xd841a1833902e2 0xa140b5836302de 0x9cc05a828b0526 0x9941b280ef04d6) (w 0x5d40b540b581de 0x61c1eb80b501df 0xa6c14b8396816b 0xda40f6838c81eb)) (q (w 0xa5c14c83948203 0xe9416a8278823b 0x48e07883cc8243 0x3c409181e50791) (w 0xa5c00f83390476 0x5c014818d02ea 0xd0c06581f302e2 0xd941ae816b02de))))) (q (q (q (q (w 0x984134826d06aa 0xaec04c401f816a 0x26605a8047048a 0x4061b4810106cd) (w 0x49a094c08500f5 0xe6a07ec0fd0772 0xa6c1c640f581ea 0xa6c1be4127871e)) (q (w 0xa6c1c2412d8702 0x47407a412f8712 0x476031832681eb 0x5a2098c0b502cd) (w 0x2d40a64139816a 0x53605a8150827f 0xb5a0a7c0b50569 0x2d41554151816a))) (q (q (w 0x59e05a829e82b7 0xf820b4c0b50649 0x2d4194416d816a 0x5de05a829482e7) (w 0x7fa0c3c0b50639 0x2d41d1418b816a 0x68605a81dc833f 0x92a083c0b5020d)) (q (w 0x2d410641a3816a 0x6e605a82e48357 0x4220ddc0b506fd 0x2d41d84109816a) (w 0xe05a8002837f 0x1c00580a30659 0x2d60e2825c8147 0x4da0e3c2e70261)))) (q (q (q (w 0x87a0e5c0f9015e 0x9640e281cb0182 0xc8c0c941c581f2 0x9b410f83af04b2) (w 0x2c401e41c5838a 0x984134802b0666 0x71412a82530456 0x43a015c3610322)) (q (w 0x2d61b0825b016a 0x4dc09980af00a9 0x9a419582e904ae 0x2d40c6836104c2) (w 0x1cc0c3402b8056 0x2d60b5835680ab 0x5da087c1630271 0x3940b6418d860e))) (q (q (w 0x7161e7817681cb 0x5ca02bc0570141 0x50c0e241cb85c6 0x7e41d341c583e6) (w 0x52e0e5814a83a7 0x4d40998063041d 0x4ec0e381728397 0x34c13e41c783ee)) (q (w 0x90405e818683ab 0x5740618136830f 0x43a061c26701f2 0x37c099410f8276) (w 0x47420c40df821a 0x3e40ef410d80ba 0x34e069815c823b 0xd7a0ebc15306a9)))))) (q (q (q (q (q (w 0x10a400141dd87de 0x9f4069823083cb 0x14600180f900a2 0x144069c3dd02b9) (w 0x34a028c00301f2 0xac2069c00301f2 0x144069827d045a 0xac2028c00301f2)) (q (w 0x30413d827d0456 0x79405580a900a2 0x572028c00301f2 0xc02e803d010e) (w 0x30600180f9026e 0x30401c811d0005 0x19410e82588183 0x57409b81df07ba))) (q (q (w 0xc07c80c104f6 0x4dc02e81de80cb 0x14602880648183 0x1961af829b06c5) (w 0x12e07b804b0181 0x12c20c83ed0451 0xd92025c0f70072 0x12c069c35f0532)) (q (w 0x984027404b80a2 0x98420c404f81ee 0x3d402780c1023b 0x14401c80f70096) (w 0x13e03280508097 0x1460ef81d501c5 0x3e4060c3db0079 0x12e025804f060a)))) (q (q (q (w 0xd54025815f03ad 0xc13380f48097 0x39a027c04b0186 0x37e07c827b01be) (w 0x12e027808d0095 0xf2a027c12b03a5 0x7e404c408d846a 0x38e0f883788133)) (q (w 0x52a07bc243038d 0x70c1f4414b83e6 0x71e19b80f482bf 0x262070c1f301c1) (w 0x91407140998256 0x4ae121814a81c7 0x52e1b1829706c9 0x74e05483090269))) (q (q (w 0xf7c0eac3050079 0x98407941d78782 0xe0eb800301ea 0x3ce1a6829b06a1) (w 0xe400180f90219 0x70c1148058821b 0xf4086800301f2 0xc07c81370112)) (q (w 0xf6c02e81d480b3 0x22600180f9026e 0x37c07c803b0239 0x22406f80590006) (w 0xb8409840598006 0x2c1b580098012 0x52414c83770716 0x5d40af835f0502))))) (q (q (q (q (w 0x105407e832d02e2 0x16407380170096 0x30400180f90112 0x16600180f9060a) (w 0x4dc04380510079 0x146001815d01f2 0xdc41c2802901ed 0x3dc1ad4087869a)) (q (w 0x57c1ab804b02e2 0x4dc02e80e7002e 0x14407e817501f2 0x22044c0590006) (w 0xd1400582430276 0xa404440098692 0x5c0af80870012 0xcb40b8817501ce))) (q (q (w 0x14420a80fd00ba 0x3e402580c3026e 0xe0eb80590006 0xf52004c07900ad) (w 0xa9c09c404b824a 0x7d402a405181ba 0x166104827e80ab 0x45a02ec20b0391)) (q (w 0xa601483430006 0x4fa02ec05d0329 0x1cc08440798286 0x12e001804a810f) (w 0x3404c408981a2 0x6c05d400d80e2 0x5140a381d08037 0x2ee039804e80e3)))) (q (q (q (w 0x30608380410211 0x30e11080bd0431 0x3460f7818d05bd 0xd8206fc26b06c1) (w 0x3de12080e784d2 0xd8207cc23b06c5 0xbb419940fd84c2 0xbb4033803c820f)) (q (w 0x19e0838137051e 0x3040a8811105b1 0xafc04a80970082 0x30406d404182ce) (w 0x4d409b811101d6 0x59c1658041014a 0x6fc0bc80e48083 0x8ec11080bd0342))) (q (q (w 0x2de00180b6812b 0x99c1ae80730685 0x3040ba814a8183 0x4cc07d814a820f) (w 0x2c41e34109822a 0x3d607a82ed007a 0xb1c1d081a70121 0xd6c023819701b6)) (q (w 0xac19c83ef0032 0x34c00182870502 0x4241ae80eb01ea 0x20c060810706ae) (w 0x2c41e381368107 0x6415281a681eb 0xce41ad8197008e 0xc143828101d6))))))) (q (q (q (q (q (q (w 0x3a402e825e820f 0x6ea02ec133026e 0xd6c005805d031e 0x41c09b80a50672) (w 0xd5401582150006 0xd7407a814b07de 0x20c1d982ed0182 0x3040698083016a)) (q (w 0x1761ae80730686 0xd02041c26d06c1 0x306001833f0536 0x3a6027839d01c5) (w 0xa8c02782dd07c9 0x41416882cf076e 0xf1a07ac047017a 0x3fe00180ff0642))) (q (q (w 0x3fc01580f50671 0x334088805d0006 0x33608c81370686 0x3fe1c582970711) (w 0x334083c3ef06b5 0x3fc0e082cc8213 0x33609a8109019a 0xa4207fc0030671)) (q (w 0x3a40d9803d01f6 0x3fc1ae81070056 0x33405280af0162 0x4d2015c14b00ba) (w 0x81c0c440af8416 0x622066c02b026a 0x842057c02b015e 0x23c08f800300a6)))) (q (q (q (w 0x494066802b015e 0xf8c0c440538056 0xae01580530162 0xbd4156817b0215) (w 0x14e1418281058a 0x18c045818500b1 0x4d4047802b0266 0xe40364059824a)) (q (w 0xe607e821500b2 0xadc09a80a5009d 0x65c07a80530222 0x3cc096812f017a) (w 0x17413382650352 0x73407e81270182 0x34c01c802b00b2 0x58c028402b8056))) (q (q (w 0xa1c14080190276 0x2f402380ef06ae 0x34c1b0835b0122 0x9a4169834306b2) (w 0xce4138826f04c6 0x52c015808f0006 0xe4131802a8073 0xe61d081a48057)) (q (w 0xcb409a80ad00c9 0xef4196404f8056 0x1a412a831280a3 0x49402781350266) (w 0xfe2029c14b009f 0x2ac054803d038e 0x13c015832d015a 0x4dc02281c680b3))))) (q (q (q (q (w 0x164027802b065a 0xcdc1bd8056809f 0xc09b81350656 0xcb4027805900a6) (w 0x21419b402b8056 0xac0298137026a 0xc7c099402b80b2 0x14e0058354809f)) (q (w 0x93202bc21f06c1 0xac0ad40598056 0x18e015816680bb 0x5b2032c02b02d1) (w 0xac0b940698056 0x216015817680db 0x322045c02b02f9 0xac0cf40ab842a))) (q (q (w 0x2c610a828c815f 0x6e2060c02b0355 0xac0df40c98056 0x24e0498360819b) (w 0x26200fc01f06c1 0xac09140998056 0x3a6015818681a7 0x4aa079c02b0389)) (q (w 0xac07240f58056 0x156015805481cb 0x21a006c02b0019 0xac06840878056) (w 0x106015804081a3 0x382015c02b0129 0x2b40334095832e 0x386133827100cf)))) (q (q (q (w 0xb8c03c827306b1 0xd541af806d02b2 0xce4080823b06ba 0x1c0088363022e) (w 0x38413880030062 0xd8a070c02501de 0xd5406981ed03ba 0x15605e805481a7)) (q (w 0x6440f182550111 0x4d41cf8185024a 0x8c0664089824a 0x860018020819b) (w 0x45401e804d0361 0x6c404e8134809b 0x392010c021009a 0x84196404d82c6))) (q (q (w 0x23605e808c8043 0x2760888023010d 0xa3c09b83eb0079 0x4d408d806681cb) (w 0xdc0044067815a 0x4e00980308013 0x36a01bc029012d 0xa406b40978052)) (q (w 0x36e01480dc81af 0x17206ec029029d 0xa4031405d8052 0x196014806480c7) (w 0x1b2034c02900d1 0xa4042406d8052 0x22e014808a810b 0x2ba07dc0290315)))))) (q (q (q (q (q (w 0xa406040af8052 0x3ce01480f28183 0x6a07ac02901e9 0xa4068401b8052) (w 0x106014804081a3 0xc5a015c0290055 0xa406941018052 0xa6014804c81a7)) (q (w 0x6a026c1f300f1 0xc1e9401b848e 0x41e11e842080f3 0x152084c23d021d) (w 0x7b41af40558482 0x91c079410b86aa 0x94c0ee80b503b6 0x3141aa80570466))) (q (q (w 0xd6404f803b02aa 0x6a40d8807d06ba 0x39c06f836505a6 0x31619c806b01fa) (w 0x36c00b8019082d 0x2f412080650546 0x37e0d8803f0686 0xd7406f81f30839)) (q (w 0x9bc1ac40f380fe 0x98c1b183650186 0x7cc0f6835d03ba 0xb0c16582ad00c6) (w 0x36a061c3550482 0x90401f80c30032 0x3140d88155017a 0x6c200cc3430672)))) (q (q (q (w 0x6606a8019013e 0x5c406d82c100b1 0x8840b7816b002e 0xfbc131836306ca) (w 0xfc04f81550216 0x6c406f80f30366 0xb4c00c83570352 0xd0c06a8241017a)) (q (w 0x39c03f401981fe 0x6600c80c5002a 0xf202cc09106bd 0x6a40d8807700c2) (w 0x7cc02c406185a6 0x384010407783d2 0x184169803b011e 0x3ea00cc0030032))) (q (q (w 0x14c196402182b2 0xd7404a835880c3 0x42204fc27104e6 0x2ae20880ab002e) (w 0x3fa030c14900c1 0x30e0aa80070132 0x18404c80ab0671 0x27c03f826f06b2)) (q (w 0xb9c17e80c306aa 0x1ac11e806d010a 0x641ad832d03f2 0x39c041807e80c3) (w 0x1fe20e806180c2 0xd5c04fc0ef06c5 0xd6c055c243046e 0x9c0c1817e8187))))) (q (q (q (q (w 0xd7404a8082804f 0xbf41ac806b04e2 0x7dc01380c3010a 0x25600c835b00fe) (w 0x41401881110135 0x1ac07480bd0046 0x11403e80e700d7 0x7dc06180630552)) (q (w 0xc19c834306b6 0x64030807f012a 0x33c002802c8033 0xe7c092804b0642) (w 0x162002c003030a 0xd92016c1fb03de 0x13a002c00501ba 0x14049805701fa))) (q (q (w 0x5c40ba80cb01e2 0x1e4001833902d6 0x2da025c02d000b 0x12c04782490232) (w 0xf440128012809f 0x4e025808f009e 0x59400980cb0169 0x7dc069835a8027)) (q (w 0x5c40b78017000a 0xce41da835502d6 0x1619680e10006 0x20406c40138026) (w 0x6cc068402581ba 0x13e09481ca8097 0x2600180a90011 0xbba030c1110199)))) (q (q (q (w 0xcb2000c19b0002 0x40c06d4015802a 0x1fe0b0819280fb 0x11c05282eb012d) (w 0x1f404c40818176 0x31c099407d808e 0xc6c0118111005e 0xba02ac0bd00aa)) (q (w 0x3ac00b813300c2 0xbe05e83e501b6 0x294018809d0269 0xafc08080c1000e) (w 0xf2030c07300c6 0x74c18880b1083e 0x11c01740118022 0xf6120835b0686))) (q (q (w 0x240568337026d 0x13c01d807a8127 0xbbc02480248077 0x85c08983570332) (w 0x674110802b0052 0xc3403182cb017a 0x4da012c24100ca 0xa600180ad00be)) (q (w 0x182015c0ad01c9 0x61403f4049808e 0x17e17d81d8809f 0xe241e2808d0715) (w 0x6d401040618692 0x1ee00c805e8043 0x2360c081590241 0xcb201dc06b0075))))))))) (q (q (q (q (q (q (w 0x2b4196406b8142 0x25e1da832c812b 0xb4a04dc1af0659 0x114196408f811e) (w 0x19e033832c808b 0xcb204ec2770659 0xac19640098012 0xa6014832c8057)) (q (w 0xcb2049c0930659 0x4c1ab40118022 0xbc02380608027 0x1f40204061848e) (w 0x69c000801d001e 0x6c03282f3001a 0x91c03182cb008e 0xc3403182cb00c2))) (q (q (w 0x202000c24700ca 0x8c00b80870222 0x26400380310066 0x7d403182cb057e) (w 0x24402f400d80e6 0x3e0a482630032 0x3400bc08f06b5 0x3c1a1835d012e)) (q (w 0x360018013048e 0x22007c09500d5 0xd940f381a30072 0xd0c1af81b504c6) (w 0x640ec800d06aa 0x4c1ad836301ee 0xa413780008013 0xd6c009800904c6)))) (q (q (q (w 0xd541a18019039e 0x941ac4001801a 0x39c131826f06ca 0xd0c0e783630002) (w 0x24c01e80e68003 0x18c165826300f6 0x92404f8357048e 0xfc01740098002)) (q (w 0xb2c00480e70362 0x27c1ab824700c6 0x61a180010492 0xd6c0248029009d) (w 0x3400c834306ba 0xd7a004c00101f2 0xd9402480290042 0xd541ae836306b6))) (q (q (w 0x3400480190686 0x132004c0f90002 0x10b2005c1590016 0x1440158009013a) (w 0x3f40178055007e 0xb2c00c834306ba 0x407c80630552 0x15401f800e8037)) (q (w 0xaa4165803b005e 0x2cc015400f80c6 0xc44007808f00ae 0x6c1a1835d00f2) (w 0xc00080f90012 0x3e006804e8013 0xd7c1aa808d00fd 0xd74006800f06ca))))) (q (q (q (q (w 0x91c02e83190602 0x24124809f06ae 0x124014400d8002 0x91c00683ef06b6) (w 0xd0c1ae809f06ae 0x400482490032 0xf0c0fc80288003 0xd2004c01906b6)) (q (w 0xc4404a809b008a 0x42a006c003011e 0x98c1f7808f0022 0x1dc1ae800d01ce) (w 0xce400180010012 0x56407a40018006 0x3617b81bc8013 0x2007c2710001))) (q (q (w 0xfdc00040118106 0x603380008037 0x7605c80ed01ad 0x26402d806f0019) (w 0x2fc03a400d8192 0x341108043042e 0x19418682230132 0x38c02380af0282)) (q (w 0x12a006c0850742 0xb8c005402182ae 0xd7c009824700da 0xd54007835d0216) (w 0x2e07f802706b2 0x2941d2808906c9 0xc1c0ac804d0146 0x91c036808505c6)))) (q (q (q (w 0x54002833906ae 0xd64007835d0016 0x42c1af8355004e 0x241ab40158032) (w 0x2c007800506ba 0x541ad802706b2 0x42002c35506be 0x104400b4009847e)) (q (w 0x782005c0ab0012 0x6dc00681d100e2 0x7f40838197003a 0x19417980630596) (w 0x27c026806905ea 0xd640a1814d027a 0x2c03682e3004e 0x1bc023835503e6))) (q (q (w 0x100c047835b0132 0x14007835d080e 0x3400f8192801b 0x9c1ac804d02ae) (w 0x7cc005806d05c6 0x36007835d06aa 0x440b182130115 0x1340ab800d06ae)) (q (w 0x1b4171802706b2 0x3c1ae81f30016 0x3c000805306aa 0x160a48001800a) (w 0x240d6802102a5 0x402c80a70026 0x32401f835b000a 0xb403182bf006e)))))) (w 0x16405380130012 0xe00280030672 0xe00180070035 0x180970001)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577738 : (runProg 5 (evenMask 217) (s2577738,get4 s2577738 0) p2577738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h12 h16 h95 h97 h111 h112 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R u97 (R Z3948 u14 14) 97)
  have u79 := (R u97 (R Z3968 u15 15) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u96 := (R u97 (R Z4066 u32 32) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u68 := (R (R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76) u100 100)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2881,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z1076,(R u63 Z3233 63),Z1076,Z1076⟩,⟨Z1447,Z3826,Z1447,Z1447⟩,⟨Z2329,Z4131,Z2329,Z2329⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z2966,(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3328,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3881,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,Z2604⟩,⟨⟨Z922,(R u63 Z3031 63),Z922,Z922⟩,⟨Z1265,Z3572,Z1265,Z1265⟩,⟨(R u34 Z1802 34),Z4048,(R u34 Z1802 34),(R u34 Z1802 34)⟩,Z2680⟩,⟨⟨(R u82 Z1000 82),(R u127 (R u125 Z3151 125) 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1375,Z3683,Z1375,Z1375⟩,⟨(R (R (R Z2060 u72 72) u100 100) u102 102),(R u97 Z4098 97),(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R (R Z2060 u72 72) u100 100) u102 102)⟩,(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u8 Z306 8),Z2901,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u82 Z1114 82),(R u63 Z3241 63),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1471 u61 61),Z3830,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2396 63),Z4156,(R u63 Z2396 63),(R u63 Z2396 63)⟩⟩,⟨⟨(R u78 Z707 78),Z2992,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u96 Z1210 96),Z3339,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u63 Z1568 63),Z3885,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨(R Z941 u17 17),Z3071,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u82 Z1316 82),Z3578,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1958,Z4059,Z1958,Z1958⟩,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R Z1021 u68 68),(R u127 (R u125 Z3161 125) 127),(R Z1021 u68 68),(R Z1021 u68 68)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3735,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2196,Z4110,Z2196,Z2196⟩,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z2909 u119 119) u128 128),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1140,(R u63 Z3245 63),Z1140,Z1140⟩,⟨Z1500,Z3860,Z1500,Z1500⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z4161,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z3016 u106 106) u114 114),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1226 96),Z3496,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z4029,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z961,Z3096,Z961,Z961⟩,⟨(R u82 Z1329 82),Z3594,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1984,Z4063,Z1984,Z1984⟩,(R Z2721 u61 61)⟩,⟨⟨Z1037,(R u127 (R u125 Z3165 125) 127),Z1037,Z1037⟩,⟨(R u12 Z1404 12),Z3784,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2223,Z4120,Z2223,Z2223⟩,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u12 Z522 12),(R Z2935 u61 61),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1155,(R u63 Z3266 63),Z1155,Z1155⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3873,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R (R Z2511 u17 17) u33 33) u50 50),Z4165,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩⟩,⟨⟨(R u82 Z907 82),(R u63 Z3024 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1239,Z3539,Z1239,Z1239⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u97 Z4037 97),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2664⟩,⟨⟨(R u18 Z974 18),(R (R Z3119 u123 123) u128 128),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1364,Z3639,Z1364,Z1364⟩,⟨(R u8 Z2021 8),(R u97 Z4084 97),(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R (R (R Z2749 u101 101) u113 113) u119 119)⟩,⟨⟨Z1053,(R Z3201 u61 61),Z1053,Z1053⟩,⟨(R u96 Z1427 96),Z3801,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2283,Z4127,Z2283,Z2283⟩,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1103 82),(R u63 Z3234 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1464,Z3827,Z1464,Z1464⟩,⟨(R u112 (R u78 Z2359 78) 112),Z4153,(R u112 (R u78 Z2359 78) 112),(R u112 (R u78 Z2359 78) 112)⟩⟩,⟨⟨Z618,Z2972,Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),Z3333,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1541 96),Z3882,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2616⟩,⟨⟨Z926,(R u63 Z3035 63),Z926,Z926⟩,⟨Z1274,Z3574,Z1274,Z1274⟩,⟨Z1866,(R u97 Z4052 97),Z1866,Z1866⟩,Z2682⟩,⟨⟨(R u82 Z1007 82),(R u127 (R u125 Z3152 125) 127),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3686,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2076,(R u97 Z4100 97),Z2076,Z2076⟩,(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u8 Z310 8),Z2904,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u82 Z1115 82),(R u63 Z3242 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1473 u61 61),Z3835,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2399 63),Z4157,(R u63 Z2399 63),(R u63 Z2399 63)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z2995,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u96 Z1213 96),Z3341,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u63 Z1571 63),Z3886,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z948,Z3086,Z948,Z948⟩,⟨(R u82 Z1319 82),Z3579,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1979,Z4060,Z1979,Z1979⟩,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z1023,(R u127 (R u125 Z3162 125) 127),Z1023,Z1023⟩,⟨Z1394,Z3756,Z1394,Z1394⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z4113,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R (R Z2910 u119 119) u128 128),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z1151,(R u63 Z3246 63),Z1151,Z1151⟩,⟨Z1509,Z3861,Z1509,Z1509⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z4162,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z3017 u106 106) u114 114),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1231 u72 72),Z3506,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z4030,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,Z2647⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z3111,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u82 Z1332 82),Z3596,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z4064,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩,(R Z2722 u61 61)⟩,⟨⟨Z1038,(R u127 (R u125 Z3166 125) 127),Z1038,Z1038⟩,⟨(R u12 Z1414 12),Z3787,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2233 12),Z4121,(R u12 Z2233 12),(R u12 Z2233 12)⟩,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z528,(R Z2938 u61 61),Z528,Z528⟩,⟨Z1158,(R u63 Z3269 63),Z1158,Z1158⟩,⟨(R u96 Z1530 96),Z3874,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2513 u17 17) u33 33) u50 50),Z4167,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩⟩,⟨⟨(R u82 Z910 82),(R u63 Z3025 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1247,Z3540,Z1247,Z1247⟩,⟨Z1763,Z4040,Z1763,Z1763⟩,Z2665⟩,⟨⟨(R u18 Z983 18),(R (R Z3120 u123 123) u128 128),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1366,Z3641,Z1366,Z1366⟩,⟨(R u8 Z2027 8),(R u97 Z4092 97),(R u8 Z2027 8),(R u8 Z2027 8)⟩,Z2755⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R u125 Z3212 125),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u96 Z1433 96),Z3803,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2294,Z4128,Z2294,Z2294⟩,(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),Z2884,(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R u82 Z1107 82),(R u63 Z3235 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1469 u61 61),Z3828,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 (R u78 Z2371 78) 112),Z4154,(R u112 (R u78 Z2371 78) 112),(R u112 (R u78 Z2371 78) 112)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z2977,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1182,Z3335,Z1182,Z1182⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3883,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,Z2619⟩,⟨⟨Z934,(R u63 Z3036 63),Z934,Z934⟩,⟨(R (R Z1282 u73 73) u81 81),Z3575,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u34 Z1906 34),Z4054,(R u34 Z1906 34),(R u34 Z1906 34)⟩,Z2691⟩,⟨⟨(R u82 Z1009 82),(R u127 (R u125 Z3153 125) 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3719,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2170,(R u97 Z4102 97),Z2170,Z2170⟩,(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨⟨Z316,(R (R Z2906 u119 119) u128 128),Z316,Z316⟩,⟨(R u82 Z1120 82),(R u63 Z3243 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u125 Z1480 125),Z3837,(R u125 Z1480 125),(R u125 Z1480 125)⟩,⟨(R u112 Z2472 112),Z4158,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z3004,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1217 96),Z3488,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 Z1643 96),(R u97 Z4021 97),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z2643 u99 99) u113 113) u119 119)⟩,⟨⟨Z950,Z3092,Z950,Z950⟩,⟨(R u82 Z1325 82),Z3591,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1982,Z4061,Z1982,Z1982⟩,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z1025,(R u127 (R u125 Z3163 125) 127),Z1025,Z1025⟩,⟨Z1398,Z3763,Z1398,Z1398⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),Z4118,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106),Z2912,(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106),(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106)⟩,⟨Z1153,(R u63 (R Z3247 u61 61) 63),Z1153,Z1153⟩,⟨(R u96 Z1527 96),Z3864,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z4163,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z3019 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,Z3536,Z1235,Z1235⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z4032,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,Z2652⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z3113,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1341,Z3613,Z1341,Z1341⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R u97 Z4080 97),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩,(R Z2724 u61 61)⟩,⟨⟨Z1039,(R u125 Z3175 125),Z1039,Z1039⟩,⟨(R u96 Z1421 96),Z3789,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 Z2255 112),Z4122,(R u112 Z2255 112),(R u112 Z2255 112)⟩,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z532,(R u125 Z2945 125),Z532,Z532⟩,⟨Z1161,Z3317,Z1161,Z1161⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3875,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,Z2594⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z3029 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1248,Z3542,Z1248,Z1248⟩,⟨Z1765,Z4044,Z1765,Z1765⟩,(R Z2673 u50 50)⟩,⟨⟨(R u82 Z997 82),(R (R Z3122 u123 123) u128 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1367,Z3649,Z1367,Z1367⟩,⟨(R u8 Z2030 8),(R u97 Z4094 97),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2767⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z3222,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u96 Z1438 96),Z3806,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2297 u61 61),Z4129,(R Z2297 u61 61),(R Z2297 u61 61)⟩,Z2859⟩⟩⟩,⟨⟨⟨⟨Z300,Z2898,Z300,Z300⟩,⟨(R u82 Z1113 82),(R u63 Z3236 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1470 u61 61),Z3829,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2394 63),Z4155,(R u63 Z2394 63),(R u63 Z2394 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z2978,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u8 Z1192 8),Z3337,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u63 Z1566 63),Z3884,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2620⟩,⟨⟨Z935,(R u63 Z3037 63),Z935,Z935⟩,⟨(R (R Z1286 u73 73) u81 81),Z3577,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u34 Z1917 34),Z4055,(R u34 Z1917 34),(R u34 Z1917 34)⟩,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u82 Z1011 82),(R u127 (R u125 Z3154 125) 127),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3722,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2195,Z4109,Z2195,Z2195⟩,(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨⟨Z319,(R (R Z2907 u119 119) u128 128),Z319,Z319⟩,⟨Z1129,(R u63 Z3244 63),Z1129,Z1129⟩,⟨(R u125 Z1482 125),Z3858,(R u125 Z1482 125),(R u125 Z1482 125)⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4160,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z3015 u106 106) u114 114),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1223 96),Z3495,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z4028,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R (R (R Z2645 u99 99) u119 119) u123 123)⟩,⟨⟨Z952,Z3094,Z952,Z952⟩,⟨(R u82 Z1328 82),Z3593,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1983,Z4062,Z1983,Z1983⟩,Z2700⟩,⟨⟨Z1027,(R u127 (R u125 Z3164 125) 127),Z1027,Z1027⟩,⟨Z1403,Z3774,Z1403,Z1403⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z4119,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z512,(R Z2934 u61 61),Z512,Z512⟩,⟨Z1154,(R u63 Z3265 63),Z1154,Z1154⟩,⟨(R u96 Z1528 96),Z3866,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2499,Z4164,Z2499,Z2499⟩⟩,⟨⟨(R u82 Z906 82),(R u63 Z3023 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1236,Z3538,Z1236,Z1236⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z4034,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,Z2656⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z3117,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1363,Z3620,Z1363,Z1363⟩,⟨Z2011,(R u97 Z4082 97),Z2011,Z2011⟩,(R Z2726 u61 61)⟩,⟨⟨Z1051,(R Z3200 u61 61),Z1051,Z1051⟩,⟨(R u96 Z1425 96),Z3800,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R (R Z2273 u76 76) u100 100) u106 106),Z4123,(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R (R Z2273 u76 76) u100 100) u106 106)⟩,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R (R Z2962 u105 105) u113 113) u123 123),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1167,Z3327,Z1167,Z1167⟩,⟨(R u96 Z1539 96),Z3880,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2598⟩,⟨⟨Z917,(R u63 Z3030 63),Z917,Z917⟩,⟨Z1251,Z3543,Z1251,Z1251⟩,⟨(R Z1769 u33 33),Z4046,(R Z1769 u33 33),(R Z1769 u33 33)⟩,Z2678⟩,⟨⟨(R u82 Z998 82),(R Z3123 u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1370,Z3680,Z1370,Z1370⟩,⟨(R u112 Z2045 112),(R u97 Z4096 97),(R u112 Z2045 112),(R u112 Z2045 112)⟩,Z2768⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z3229 u128 128),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1444 u76 76),Z3817,(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R (R (R Z2324 u101 101) u105 105) u111 111),Z4130,(R (R (R Z2324 u101 101) u105 105) u111 111),(R (R (R Z2324 u101 101) u105 105) u111 111)⟩,Z2880⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577738 ok2577738)
