import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2577287 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362894422) (lf 90119) (lf 90119)) (lf 58827831861259) (lf 7584096329) (lf 3260709)) (node (node (lf 43433863667727) (lf 138554169589866) (lf 43433863667727) (lf 43433863667727)) (lf 106114751733905) (lf 53332555817045) (lf 3359083)) (node (lf 118209782161559) (lf 101717107875993) (lf 1080992018976014504) (lf 131951596797976)) (node (lf 15101075615) (lf 1876169) (lf 942135) (lf 983075))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 1744981) (lf 3211577)) (node (lf 113811198828687) (lf 6863008549520194945170) (lf 121510733455517) (lf 3309943)) (node (lf 32437673631771) (lf 1548349) (lf 68726792478765) (lf 15369207836)) (node (lf 352291) (lf 598087) (lf 1925339) (lf 131953073193006))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 5973401623) (lf 3227973)) (node (lf 1812127763) (lf 12416622741) (lf 9298167940976408625308) (lf 95667175669776)) (node (lf 120407060603019) (lf 139101174472877) (lf 132507057856689) (lf 119857371365406)) (node (lf 1482925) (lf 129206509461643) (lf 3195139) (lf 133053121708086))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 62126769446957) (lf 53332287234073) (lf 3473755)) (node (lf 117110136316053) (lf 101167352037526) (lf 1908965) (lf 86871619387416)) (node (lf 157232243359758) (lf 106115490054320) (lf 16309313715) (lf 1335363)) (node (lf 3825606697) (lf 1062970472097464460) (lf 3375385) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 50033618231379) (lf 3211559)) (node (node (lf 87420906365063) (lf 16241328242) (lf 87420906365063) (lf 87420906365063)) (lf 7084346957107568115856) (lf 68725718605909) (lf 3539307)) (node (lf 100615985488007) (lf 1531963) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 12953297041) (lf 1026937276964864194) (lf 8121131097) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 13825253454) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 5973385237) (lf 3506491)) (node (lf 7600842271574581174410) (lf 4094074931) (lf 139103322218709) (lf 3219847)) (node (lf 32437673615379) (lf 68723839311931) (lf 110016824868412175078228012) (lf 10469965852)) (node (lf 1400995) (lf 15638012103) (lf 2072701) (lf 102266795671606))) (node (node (node (lf 10403029131) (lf 123159932829786) (lf 10403029131) (lf 10403029131)) (lf 96768768655502) (lf 118211661586583) (lf 3342663)) (node (lf 5570256915) (lf 1499191) (lf 15101305049) (lf 13087408144)) (node (lf 120407194820747) (lf 1581121) (lf 16175169712) (lf 128653464518686)) (node (lf 1368103) (lf 8634058123378647646346) (lf 3326211) (lf 12482797626))) (node (node (node (lf 918828892453732493) (lf 15705350250) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783085) (lf 123709622509769) (lf 3375457)) (node (lf 17044108140563) (lf 66524816023607) (lf 15637995687) (lf 100065759117336)) (node (lf 10671579279) (lf 680003) (lf 2007157) (lf 14362001443)) (node (lf 11342766217) (lf 13893189774) (lf 3375389) (lf 117660629778496)))) (node (node (node (node (lf 1335435) (lf 15705071722) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 133605092925651) (lf 3408175)) (node (lf 113810124972175) (lf 63225878437907) (lf 68725987057741) (lf 3285391)) (node (lf 6715326495144419672198) (lf 1414163272302936090) (lf 15906726115) (lf 102265050841116)) (node (lf 15100747921) (lf 13893181639) (lf 13872496542763149099064) (lf 13087653934))) (node (node (node (lf 13355901063) (lf 133054732320846) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 14832836821) (lf 3375425)) (node (lf 1140973581) (lf 7852204085) (lf 139103322218653) (lf 3473789)) (node (lf 50031738740763) (lf 68723839311917) (lf 132507057873069) (lf 95668115193886)) (node (lf 434217) (lf 58829979623499) (lf 1711436585126035516) (lf 113261912113206))) (node (node (node (lf 11476787339) (lf 131956025983066) (lf 11476787339) (lf 11476787339)) (lf 26941189365777) (lf 118211594469526) (lf 3457359)) (node (lf 12013723795) (lf 3691405351) (lf 16309379299) (lf 123154966773776)) (node (lf 8043618171440365453450) (lf 175926223011896) (lf 7852679251) (lf 138549069316126)) (node (lf 100617059360903) (lf 7315628109) (lf 3514795) (lf 119859250413626))) (node (node (node (lf 25840603766799) (lf 16242221170) (lf 25840603766799) (lf 25840603766799)) (lf 97318524493969) (lf 1008925627771322520) (lf 3490145)) (node (lf 47830836371475) (lf 35737953443865) (lf 15570878630) (lf 13087473688)) (node (lf 10671595665) (lf 1728707) (lf 68727597867061) (lf 15033720928)) (node (lf 15637881001) (lf 5302231057) (lf 3359007) (lf 128655746220096)))) (node (node (node (node (lf 873787397950750854) (lf 16241942642) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094009387) (lf 133605092909203) (lf 3162419)) (node (lf 113811198697611) (lf 133602945179827) (lf 123709890977997) (lf 3359091)) (node (lf 10330573028832560988168) (lf 102816351084699) (lf 1941613) (lf 113260167282716)) (node (lf 1008893188419813520) (lf 13893165191) (lf 2072763) (lf 123156980039726))) (node (node (node (lf 900812294652502150) (lf 123159664394326) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417102) (lf 14832803989) (lf 3506497)) (node (lf 1204243) (lf 12685058227) (lf 8265136760400524181660) (lf 83572547584016)) (node (lf 87421711769747) (lf 106115557187741) (lf 9298240007368016167116) (lf 10603749406)) (node (lf 1482915) (lf 120410416455883) (lf 139104664395965) (lf 12214640694))) (node (node (node (lf 7453250302387237781643) (lf 15033213024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622097) (lf 66526426882073) (lf 3293523)) (node (lf 14161436819) (lf 100617327796375) (lf 860261) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 106115557171377) (lf 63228563054643) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 13758980237) (lf 3162391) (lf 128655343566906))) (node (node (node (lf 43432789794827) (lf 16913309820) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849681) (lf 1558295504352788506) (lf 3309923)) (node (lf 118207768879251) (lf 106115288719541) (lf 13282160193960214593576) (lf 123155503644696)) (node (lf 12953313433) (lf 1679555) (lf 991347) (lf 16107044899)) (node (lf 58827026571307) (lf 7584096335) (lf 3490079) (lf 138551351017536))))) (node (node (node (node (node (lf 155655) (lf 14630469699) (lf 155655) (lf 155655)) (lf 102816082665643) (lf 6510157841) (lf 3309861)) (node (node (lf 87420906365067) (lf 133057014022256) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607913) (lf 53332555817037) (lf 3391851)) (node (lf 100615985488019) (lf 864792845495992472) (lf 1925227) (lf 133051108442136)) (node (lf 10537345169) (lf 1745101) (lf 712759) (lf 1335416))) (node (node (node (lf 4764917767) (lf 117661569302606) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 6241820755) (lf 3359035)) (node (lf 6420178585566483398790) (lf 8929061900174174208146) (lf 139103053766861) (lf 3424633)) (node (lf 50029859676187) (lf 35738222026805) (lf 68727060930637) (lf 128653330300956)) (node (lf 417827) (lf 729161) (lf 1925307) (lf 133052584837166))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 96218744414351) (lf 5839151175) (lf 3260741)) (node (lf 3422740499) (lf 16443187381) (lf 1843297) (lf 100065222246416)) (node (lf 102815008776339) (lf 9298023808194401697948) (lf 16175169768) (lf 123155906297886)) (node (lf 1876141) (lf 8634058124478226456770) (lf 3227907) (lf 12214796342))) (node (node (node (lf 112711552835723) (lf 15033368672) (lf 112711552835723) (lf 112711552835723)) (lf 35737416572945) (lf 66526963769369) (lf 3490139)) (node (lf 954848893111279762) (lf 100617260679318) (lf 1941733) (lf 10200834072)) (node (lf 157232243326990) (lf 1597507) (lf 16309182643) (lf 1597603)) (node (lf 7046897705) (lf 1695823) (lf 3424537) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 1876035) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 63228026216531) (lf 3309863)) (node (node (lf 96216999387271) (lf 138554706460786) (lf 96216999387271) (lf 96216999387271)) (lf 8855234388183685070992) (lf 68725718605853) (lf 3244397)) (node (lf 118208171532423) (lf 33539064422427) (lf 1630362445917470762) (lf 10940022812)) (node (lf 15100780689) (lf 1630279) (lf 8121131065) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 15369617486) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 7852433429) (lf 3522875)) (node (lf 7600842271574581174406) (lf 7852171315) (lf 123709890928797) (lf 3375485)) (node (lf 50029859659795) (lf 68723570860077) (lf 110016824881924623227781164) (lf 138548935098396)) (node (lf 1466531) (lf 13490512009) (lf 1711436585663037532) (lf 105565330604086))) (node (node (node (lf 11476770955) (lf 14630559834) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 118761685926086) (lf 3162443)) (node (lf 5570453523) (lf 3825655859) (lf 15101296856) (lf 113259361976336)) (node (lf 120409073901723) (lf 35738222010417) (lf 16175136944) (lf 131951999451166)) (node (lf 10846928731713944436742) (lf 1679437) (lf 3350935) (lf 13087752250))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 123709622509721) (lf 3408225)) (node (lf 17044108140551) (lf 66524279136281) (lf 15235342503) (lf 102264782405656)) (node (lf 10671546511) (lf 811075) (lf 68727597867123) (lf 14362632278)) (node (lf 15637749927) (lf 13893157006) (lf 3391773) (lf 119859653066816)))) (node (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (lf 8633913990596238000266) (lf 118211795902611) (lf 3457327)) (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 53332555702301) (lf 3457393)) (node (lf 7895918115861830975622) (lf 1414162721943142426) (lf 130307900334251) (lf 105563585773596)) (node (lf 15101075609) (lf 14430052551) (lf 2072819) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 13825409102) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 16443449557) (lf 3408193)) (node (lf 3288473609) (lf 4094074901) (lf 139103053717661) (lf 3506557)) (node (lf 50031738707987) (lf 68723839311901) (lf 139104396091597) (lf 100066161770526)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 16980549869) (lf 117659958689846))) (node (node (node (lf 13624270987) (lf 133055537627226) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 1777753) (lf 3539279)) (node (lf 14161207443) (lf 3691405335) (lf 8929278099347788546210) (lf 15369109520)) (node (lf 8043618172539877081226) (lf 175926223011888) (lf 7852679219) (lf 11677319203)) (node (lf 12282355879) (lf 7315496973) (lf 3547567) (lf 123157785346106))) (node (node (node (lf 43432789811215) (lf 983141) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849705) (lf 1558296054712647754) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 66524816023593) (lf 15168225446) (lf 113259898847256)) (node (lf 12953313437) (lf 1859779) (lf 112434528969722038816768052) (lf 1876003)) (node (lf 8560118009301034123400) (lf 6510207049) (lf 3408159) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 983107) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 133605361344659) (lf 3277107)) (node (lf 96217938911367) (lf 102816619585683) (lf 139103322218715) (lf 3342709)) (node (lf 14564139161) (lf 12550824091) (lf 68727060930667) (lf 117658213859356)) (node (lf 1008911880251703440) (lf 14430036103) (lf 1990891) (lf 11677769774))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3522881)) (node (lf 1543675923) (lf 12148170901) (lf 9298167940976811344028) (lf 85771570872336)) (node (lf 87421711769739) (lf 106115557138589) (lf 9298226494919463764140) (lf 13087522846)) (node (lf 1417385) (lf 129206509478091) (lf 1139544861982818492) (lf 15369420854))) (node (node (node (lf 9887797121270329483274) (lf 15369764960) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446959) (lf 66526963769429) (lf 3342675)) (node (lf 1220629) (lf 101167352135846) (lf 893029) (lf 9664659472)) (node (lf 1302559) (lf 12953559225) (lf 13651113095330339110962) (lf 12482723875)) (node (lf 1384489) (lf 15906611405) (lf 3211543) (lf 131953878499386))) (node (node (node (lf 25840603750407) (lf 131957099724906) (lf 25840603750407) (lf 25840603750407)) (lf 106114751766673) (lf 14698569931) (lf 3342691)) (node (lf 100615985504407) (lf 101717107974297) (lf 13282196222757233557544) (lf 10201374744)) (node (lf 15100797081) (lf 1745091) (lf 991319) (lf 16107462768)) (node (lf 58827831877675) (lf 6510206993) (lf 3522847) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218878664843) (lf 7584096273) (lf 3326245)) (node (node (lf 96216999387275) (lf 16107110512) (lf 96216999387275) (lf 96216999387275)) (lf 132503030800529) (lf 68725987057755) (lf 3457387)) (node (lf 118208171532435) (lf 864792845495894168) (lf 59930564976683) (lf 10201530392)) (node (lf 12953297049) (lf 1876173) (lf 1684412238985347126) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 7852433491) (lf 3391803)) (node (lf 7600770206283894702214) (lf 1482805) (lf 121510733389981) (lf 3449251)) (node (lf 50029725442067) (lf 35738222026797) (lf 68727060930605) (lf 131951865233436)) (node (lf 811043) (lf 860233) (lf 1794235) (lf 11677925422))) (node (node (node (lf 2885902347) (lf 14362280022) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 5839151127) (lf 3293509)) (node (lf 5570224147) (lf 16443220149) (lf 6510321753) (lf 102264245534736)) (node (lf 120407194820755) (lf 9298023808194401632412) (lf 132506990739632) (lf 10604027934)) (node (lf 1876149) (lf 8043708269824413548682) (lf 3260675) (lf 138550679928886))) (node (node (node (lf 918820095555379338) (lf 138553498501216) (lf 918820095555379338) (lf 918820095555379338)) (lf 62126769446953) (lf 123709622509781) (lf 3539291)) (node (lf 954862087519248530) (lf 1515577) (lf 2007269) (lf 10939990040)) (node (lf 1288046537603203086) (lf 581699) (lf 133605898215603) (lf 13825064995)) (node (lf 11879653543) (lf 1504245711217672206) (lf 3277083) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 1876163) (lf 1597575) (lf 1597575)) (lf 129204361715851) (lf 102158438002440724053245970) (lf 3326247)) (node (node (lf 113809185431687) (lf 16912449656) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827363070096) (lf 68725987057749) (lf 3260781)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 15101075613) (lf 12027664485213765386246) (lf 8121032761) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 128656685744206) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 14564368595) (lf 3277117)) (node (lf 7600842271574514024582) (lf 4094107701) (lf 139103322218701) (lf 3391869)) (node (lf 32437673615371) (lf 68723570860061) (lf 139104396091627) (lf 10603487262)) (node (lf 1859747) (lf 15638143177) (lf 1711436585663037500) (lf 12214362166))) (node (node (node (lf 13624254603) (lf 15369715802) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 118761685926038) (lf 3359055)) (node (lf 12013707411) (lf 3825655847) (lf 1859683) (lf 117657408552976)) (node (lf 8043618172539944263826) (lf 1441187618913452080) (lf 132506990739632) (lf 133051511095326)) (node (lf 100617059377319) (lf 630859) (lf 3416479) (lf 113262180548666))) (node (node (node (lf 17043571204107) (lf 16108003440) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849709) (lf 119311441666201) (lf 3440993)) (node (lf 30238650343447) (lf 35737953542169) (lf 15571108038) (lf 105563317338136)) (node (lf 87421510402190) (lf 1630403) (lf 68727329415221) (lf 14630469667)) (node (lf 12416589993) (lf 113813011087502) (lf 3490077) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 8633913991695749628042) (lf 133605361377491) (lf 3506479)) (node (lf 96217938911371) (lf 102816619602099) (lf 68725987057693) (lf 3482023)) (node (lf 1253401) (lf 12685107379) (lf 15772442827) (lf 10469531676)) (node (lf 15101075601) (lf 14430101703) (lf 2072811) (lf 117659421818926))) (node (node (node (lf 92919001391241) (lf 138552290541646) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349391) (lf 14564368533) (lf 3440961)) (node (lf 11879456911) (lf 7852171285) (lf 139103053652125) (lf 3539325)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 139104396091565) (lf 102265185058846)) (node (lf 1384611) (lf 58829174300683) (lf 16980484317) (lf 119858981978166))) (node (node (node (lf 11476885643) (lf 14630715482) (lf 11476885643) (lf 11476885643)) (lf 26941189333009) (lf 66526963769431) (lf 3162451)) (node (lf 12013756563) (lf 101717107957927) (lf 1876069) (lf 128652524994576)) (node (lf 10478164998020038606868) (lf 175926222979120) (lf 64329148424243) (lf 11678277678)) (node (lf 11745419399) (lf 14832738507) (lf 3383707) (lf 12483076154))) (node (node (node (lf 43433863553039) (lf 1876088) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783057) (lf 1558296054712647706) (lf 3539297)) (node (lf 87421443301523) (lf 66524816023577) (lf 1908841) (lf 117657945423896)) (node (lf 15100797085) (lf 11953940565911115726914) (lf 1135041812513980596) (lf 15704342563)) (node (lf 1400875) (lf 7583948873) (lf 3440927) (lf 133053792796736)))) (node (node (node (node (lf 1543626759) (lf 1597560) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 8929206034056162730178) (lf 3309875)) (node (lf 113810124955783) (lf 133603213631667) (lf 123709890977949) (lf 3252619)) (node (lf 7969822186296669536392) (lf 12550758555) (lf 62129722712109) (lf 119857237147676)) (node (lf 1008911880117485712) (lf 7896134315035445444742) (lf 1990875) (lf 15369355310))) (node (node (node (lf 1006739467) (lf 15369683030) (lf 1006739467) (lf 1006739467)) (lf 1360112928808026126) (lf 1761367) (lf 3547567)) (node (lf 3422724115) (lf 16443154611) (lf 9298167940976811278492) (lf 86871082516496)) (node (lf 102815008792731) (lf 139101174472885) (lf 1974385) (lf 113260301500446)) (node (lf 1482921) (lf 113813212455051) (lf 3162371) (lf 128655075131446))) (node (node (node (lf 86321394720907) (lf 128657893703776) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688721) (lf 53332287332377) (lf 3359067)) (node (lf 15944596496403) (lf 101167352135830) (lf 958565) (lf 138548129792016)) (node (lf 17044242358287) (lf 12953559217) (lf 16443662515) (lf 12483584058)) (node (lf 3288670247) (lf 14832738445) (lf 3277079) (lf 133053390143546))) (node (node (node (lf 43432789794823) (lf 133056611369066) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607917) (lf 990912328639266970) (lf 3309929)) (node (lf 118208171548823) (lf 106115288719529) (lf 16175145161) (lf 15369175064)) (node (lf 12953313425) (lf 1679561) (lf 991287) (lf 16241279011)) (node (lf 58827831894059) (lf 7583948817) (lf 3178789) (lf 13826023502))))) (node (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 1728595) (lf 3162407)) (node (node (lf 113809185431691) (lf 138554572243056) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607889) (lf 53332555816989) (lf 3506539)) (node (lf 118209782145171) (lf 864792845361676440) (lf 58830516477995) (lf 138548666662936)) (node (lf 15100780697) (lf 1876181) (lf 8121131113) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 5704933397) (lf 3473723)) (node (lf 7600842263877932630150) (lf 3825639475) (lf 139103053766813) (lf 3187075)) (node (lf 50031738724379) (lf 35738222026781) (lf 110016382146554406048989228) (lf 133051376877596)) (node (lf 1368227) (lf 14564270279) (lf 1135040162709586106) (lf 138550143057966))) (node (node (node (lf 9597722763) (lf 138552827412566) (lf 9597722763) (lf 9597722763)) (lf 96768768688270) (lf 119311441649815) (lf 3342661)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 193520556802136) (lf 105562780467216)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 132506990739632) (lf 15369224222)) (node (lf 1026919682631073954) (lf 8634004080183119200394) (lf 3293443) (lf 105565599039546))) (node (node (node (lf 918828891648401546) (lf 15704342629) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446929) (lf 119311441764505) (lf 3318163)) (node (lf 1237015) (lf 35737953558553) (lf 15638225095) (lf 95667712540696)) (node (lf 10671579287) (lf 614467) (lf 1099011914909499570) (lf 13825761358)) (node (lf 12416524455) (lf 13893189830) (lf 3293467) (lf 113262583201856)))) (node (node (node (node (lf 1204363) (lf 15704342595) (lf 1204363) (lf 1204363)) (lf 8633913991695816810658) (lf 120410953392339) (lf 3359023)) (node (lf 96217938927759) (lf 1466419) (lf 53332555767837) (lf 3342701)) (node (lf 118209782145159) (lf 1414163272303001626) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 12953264273) (lf 118211393167559) (lf 8120901689) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 14832804051) (lf 3350935)) (node (lf 1187857) (lf 3825639445) (lf 123709890863261) (lf 3416479)) (node (lf 50029859659787) (lf 68723839311925) (lf 132507057873101) (lf 10940039198)) (node (lf 434211) (lf 1663051) (lf 1711436585662906428) (lf 13087719478))) (node (node (node (lf 10403045515) (lf 128657491050586) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 118761685827734) (lf 3408207)) (node (lf 10403111059) (lf 3825655831) (lf 13060808269526108487714) (lf 119856431841296)) (node (lf 8043618172539944263818) (lf 1441187618913452080) (lf 1990771) (lf 10604183582)) (node (lf 12282306727) (lf 630797) (lf 3482023) (lf 117660227125306))) (node (node (node (lf 17043571204103) (lf 16241279077) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783081) (lf 977398781112287384) (lf 3473761)) (node (lf 47830836387863) (lf 66524816023605) (lf 15571108006) (lf 10201096216)) (node (lf 10671595673) (lf 1663171) (lf 68727597867093) (lf 14631067738)) (node (lf 15637815465) (lf 6510207053) (lf 3522845) (lf 15369502784)))) (node (node (node (node (lf 1597587) (lf 16241279043) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 120410953375891) (lf 3522863)) (node (lf 113810124955787) (lf 100617462112403) (lf 123709890978005) (lf 3539313)) (node (lf 10330573028832560988180) (lf 12685107371) (lf 15772442795) (lf 13087506460)) (node (lf 864778000343957648) (lf 118211393151111) (lf 2072795) (lf 119858445107246))) (node (node (node (lf 900812294115631238) (lf 119861129461846) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417126) (lf 16443482325) (lf 3473729)) (node (lf 792713258540826760) (lf 12416622771) (lf 9298167940976811344076) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 106115557187757) (lf 132507057627309) (lf 105563719991326)) (node (lf 1417379) (lf 99739700883462732043010058) (lf 16980484285) (lf 123157516910646))) (node (node (node (lf 13624500363) (lf 138553095848026) (lf 13624500363) (lf 13624500363)) (lf 62125695688745) (lf 53332287348761) (lf 3277139)) (node (lf 14161240211) (lf 101717107859607) (lf 827491) (lf 131951059927056)) (node (lf 10478164998020038606860) (lf 1441187618913452080) (lf 7718199347) (lf 12214255651)) (node (lf 12282290311) (lf 15906480331) (lf 3244301) (lf 15369453626))) (node (node (node (lf 25840603750411) (lf 16912449637) (lf 25840603750411) (lf 25840603750411)) (lf 132504104607919) (lf 1558296054712582170) (lf 3162467)) (node (lf 100615582834835) (lf 94300641405253634983526424) (lf 66528037642281) (lf 119856968712216)) (node (lf 10671562897) (lf 1646787) (lf 1135041811574325428) (lf 15704809578)) (node (lf 32438747504683) (lf 5302198289) (lf 3473695) (lf 12885884992)))) (node (node (node (node (lf 2617368583) (lf 16912449603) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 8929206032956583854226) (lf 3326259)) (node (lf 113811198697607) (lf 133602945163411) (lf 139103053766869) (lf 3277175)) (node (lf 1269787) (lf 846779546229620890) (lf 68726792478797) (lf 123155772080156)) (node (lf 319523) (lf 1646665) (lf 1990843) (lf 128654538260526))) (node (node (node (lf 2885787659) (lf 128657222615126) (lf 2885787659) (lf 2885787659)) (lf 97318524510351) (lf 5973401683) (lf 3178821)) (node (lf 5570207763) (lf 12685090997) (lf 9298154428528259072156) (lf 10939924496)) (node (lf 120407060603027) (lf 106115557073053) (lf 1657386792527921200) (lf 117658348077086)) (node (lf 1876137) (lf 120410416439435) (lf 3187075) (lf 131953610063926))) (node (node (node (lf 95118293049483) (lf 131956428636256) (lf 95118293049483) (lf 95118293049483)) (lf 35737416605713) (lf 66526963769417) (lf 3391835)) (node (lf 99516339626131) (lf 828762948696850582) (lf 1876195) (lf 85772107743256)) (node (lf 157232243359766) (lf 12953526449) (lf 16309313747) (lf 12886237248)) (node (lf 3825541159) (lf 15906480269) (lf 3293463) (lf 12483231802))) (node (node (node (lf 43433863536647) (lf 15704457322) (lf 43433863536647) (lf 43433863536647)) (lf 132503030833297) (lf 1810525) (lf 3342697)) (node (lf 118207768879239) (lf 106115288719513) (lf 16175145129) (lf 128653061865496)) (node (lf 15100797073) (lf 1745097) (lf 942167) (lf 16241680498)) (node (lf 58827026554891) (lf 6510190609) (lf 3195173) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e62447c4150895 0x1e32448c6d104ba 0x1b1a449c25d04ce 0x224e44986c104b6) (w 0x225643183f91065 0x18c444bc6b70be1 0xfa244dc15f1133 0x1adc318489d80a2)) (q (w 0x228644c8352913f 0x221442f84630e01 0x2296098815e9147 0x229e42a874f0fbe) (w 0x18e231dc5d30c75 0x22a62fc83550ba2 0xfaa351c6a50d45 0x4c43e948ab8052))) (q (q (w 0x22be26884ec915b 0x183a236c46d0711 0x225c33448b18d6e 0x188a45ac1631167) (w 0x22de33486238d6e 0x6cc32286670c05 0x183a45dc3751173 0xb9416e460f913e)) (q (w 0x22fe1ca83e6917b 0xfaa460c1eb0a01 0x174c2fd48c380a6 0x231604683ea8bf7) (w 0x14a4320869d0d15 0x82c125452986ea 0x1a2e20286da8c83 0x96c1aa48c790c6)))) (q (q (q (w 0x214424387249193 0x184c34a85f69197 0x233e1938724919b 0x23461a883270e39) (w 0x1e52469c13102c1 0x235e3d288d58af6 0x23662bd85830f85 0x2364422857d0f65)) (q (w 0x236e0fe82388f67 0x214a46ec7310e6a 0x186246fc57909a2 0xa4c2fe86198d4e) (w 0x4340b648e18366 0x23961de83e691c7 0x15da473c329069d 0x13dc29f42c38586))) (q (q (w 0x9401c425784ae 0x13de4668160804b 0x13ba474c6230c61 0x22640b148eb83a6) (w 0x1dac00c48ed86a6 0x175435548ef9002 0x19c633986708bab 0x1a5432848f18c72)) (q (w 0x17562ea85f08ca3 0x17c635686af0c65 0x19a4479c6b70cb9 0x23de2e8862891eb) (w 0x17cc47cc6af0c49 0x23de47b866291f7 0x1dbe402876f0031 0x6247ec8f30d55))))) (q (q (q (q (w 0x6247fc7871042 0x623afc7e50ebe 0x623b8c7711012 0xe223aec7cb0eba) (w 0x1d22254c4ad0952 0x119c236490183fa 0x9dc0e9824488cf 0x184e2e7861288db)) (q (w 0x532481c6370476 0xc3a0a6c14f001e 0x15ec446414f851e 0x15f43d84905908e) (w 0x1d6400c49079066 0x174c30b47598f5e 0x24260e982e28c2f 0x1ab2251c4a30711))) (q (q (w 0x17442fc46ad8d5e 0x188435485fe9217 0x15ec431490d8366 0x9a40e3490f9072) (w 0x2446050824684d3 0x17e411d85d10c29 0x20f43b581c68ba3 0x1dae31f83748bf3)) (q (w 0x1e1e43c8787038d 0x244e3e7857b0fbd 0x245639f857b0e9d 0x1d3a48bc46b0f65) (w 0x181248cc7330afa 0x22e22e5c1b30b96 0x9a2157c375055e 0x23c41a9426984de)))) (q (q (q (w 0x22e620b844c8c0b 0x246e0d381ab05c5 0x5b248ec20b0489 0x24860a3891f812a) (w 0x248e1b6837108a1 0x1fd2492c0a102d9 0x1fda493c7f70af2 0x218a494c7ab0afa)) (q (w 0xd4a495c7b70afa 0x1adc326492d9206 0x24be357865e8c9b 0xfaa498c4a90995) (w 0x19442fb4933872a 0x69c0d582da926b 0xf9c02980a2926f 0xae416d493987d6))) (q (q (w 0x12640a680589277 0x24ec134493d87aa 0x13c2134c93703a6 0x74c125493783a6) (w 0x2641f480571277 0xca4193872a927f 0x1c9c19387dc9283 0xdb41b984f29287)) (q (w 0x15241138244928b 0x22a40b1494784da 0x21cc48682f69293 0x1d543c88018921b) (w 0x248c48d80188eab 0x1ff43b380189237 0x39615d80e48ecf 0x252e38f81231091)))))) (q (q (q (q (q (w 0x253611d88cd02c5 0x157615e855d0545 0x1a4a4a7c3ad0a95 0x122c42445cf8b9e) (w 0x1a02349c71f10ca 0xe641f549518d6e 0xcb40fe831092a7 0xc140de830292ab)) (q (w 0xc1612c83548607 0x1a624abc90306a9 0x14642a446998d6e 0x1a0644f86808d6f) (w 0xf9a4acc1ed0511 0xd424adc36d06de 0x1014420495d8be2 0x2586271853a92bf))) (q (q (w 0xc3a4b1c03107d5 0x259e1a8896591d2 0x17f44b4c6a70b79 0x7fc4b5c1b3000a) (w 0x9342a441f983f2 0x25be0fe823c92db 0x25c611c860f06a5 0x16f62df85bd0009)) (q (w 0x84a2dfc1450ee1 0x1abc30849738442 0x1c124bbc62512eb 0xd424bcc2e705d2) (w 0x23a4188497b91d2 0x1f7c0fe87a491d3 0x1e24174878c92fb 0x174e2e9862a92ff)))) (q (q (q (w 0x1aaa315c32d0e39 0x101441749818c46 0x261620287009307 0x1b324afc95f0d99) (w 0x127c2514987880a 0x128e34a8684893f 0x1a0a4c4c1fd0a19 0x1894188498b8d5e)) (q (w 0x1a0a2e6c5cd0642 0x1a9c32a462592ea 0x192a341c63f0cab 0xdd41db863f0d4e) (w 0x1e8412c86d6876f 0x25d6119825b0c97 0x16c2325c8930c95 0xa3c16e498d8a36))) (q (q (w 0xbae17587f6931f 0xfb24c8c3fd0fe5 0x12641c44993872a 0x265e1968712932b) (w 0x2666017803308a1 0xfa24cdc4310711 0xff4363499d8142 0x11942348388933f)) (q (w 0x268e1cb84509343 0xc1a4d2c51912d9 0x10bc1c449a78376 0x265624b89949353) (w 0xfb24d5c20d0495 0x1b9400c49ad8142 0x25a431f46e58de2 0x15da31fc375000a))))) (q (q (q (q (w 0x62162c5b9058a 0xff442841b5836a 0x9342a645b98d9e 0x20dc093871a8a9b) (w 0x26be1d3839c92d3 0x12f2302c605098d 0xb8a25dc4bb0706 0x1054226429d853a)) (q (w 0x26c613a8246897b 0x10ac1e9821f1175 0x16bc2d882ef05e6 0x1aac1a8815502ae) (w 0x131a4d9c6310bd2 0x26de0af89b59166 0xb724dcc0ef02bd 0x1abc2f949bb852e))) (q (q (w 0xc3c47d8160937b 0x48c4d949bf8652 0x23ec18849b38666 0x270e09089b91383) (w 0x14ea4e2c33306a1 0x111c21d453b87b6 0x146c284443b8892 0x9c1d58038938f)) (q (w 0xeae4de865e804f 0x197e0988477114a 0x26f61d9812308ed 0x152c2a1822b0a75) (w 0x1a1434a86608a77 0xe22342c50f08e6 0x166c20f46958a6e 0x4840af49c98b42)))) (q (q (q (w 0x27361ca84509397 0x24e24e7c48508ed 0x131a4e8c3eb0056 0x1e824e9c47511ea) (w 0x13fc27749d587f2 0x118c26349d7839e 0x386070811c93b3 0x1b9a323c64706e9)) (q (w 0x25c0b649db8202 0x17c62f885b093bb 0x27124efc8b302bd 0x1c324f0c6750c76) (w 0xc422649e3865a 0xcb418749e58896 0x22ce459816093cf 0x27a638681750e61))) (q (q (w 0x1b024f5c3db0995 0x7b417049ed87fa 0x27c606982dc93df 0x13ca4f9c1cf09dd) (w 0x230427949f58732 0x4c418948c189da 0x27e6098847693ef 0x112c228810108e1)) (q (w 0x1916322837493f7 0x198a341c68306e9 0x227c32e46638ce6 0x227e4f084c68cbb) (w 0x1e344bf82f513b5 0x276e1ca844a92ff 0x5824f0c9810b5d 0x7a401249fd80e6))))))) (q (q (q (q (q (q (w 0x39606680e4804b 0x7620f4c1ab0545 0x6b426941d9834e 0xe761b6839c8547) (w 0x83a20fc371083d 0x6a4109420f8352 0x8460d482108427 0x10721e2c36f0789)) (q (w 0x13942ba441d86e2 0xa860d582a089a7 0x15da161c4e50585 0x6a410a457589ca) (w 0xf261b783c8842b 0xf0a1e3c36f078d 0x138428043c386de 0x14e627185388a03))) (q (q (w 0x192a2aec1ab0ab9 0x6a44b945778692 0x25ce1b689ae8c97 0x2722162c4370589) (w 0x136427c49af86e2 0xe361b2838c89f3 0x15ca27dc4d909f5 0x68c149457389ba)) (q (w 0x14ae26d852a8527 0x1032293c4db0a4d 0x67c0e5440d86d2 0x6960d284ce8397) (w 0x2382267c0951355 0xd6413448e18346 0xd663c0890c84d3 0x7e2486c4af1279)))) (q (q (q (w 0x171c00241f98342 0x17262e480048b8f 0x122e0c5c10009 0x171400245c38b86) (w 0x17162fe81b2800b 0x6ca2fec5ff0365 0x180c0d945ff8c02 0xdd632183748367)) (q (w 0x1612300c69f0b09 0x1abc2f545858d42 0x178e35285e28bd7 0x17ba2f6c6730bd9) (w 0x1a9c33b45ef8c7a 0x176635385d88c07 0x1702303c6a70c0d 0x1aa42fe45c18d52))) (q (q (w 0x170e34e85c28bfb 0x1231ec6910d19 0x1a442ff40058d22 0xdd634883748bff) (w 0x179a2efc6670bbd 0x199c32c45e78cce 0x171e33385c68c87 0x1832322c6670c89)) (q (w 0x18bc30f460d8c5e 0x172631785c88c3f 0x620d3c1a70031 0x6b400c41b98372) (w 0x6a60d48018835b 0x620d5c1ab0031 0x1d8400c41b7836e 0x196639780188c5f))))) (q (q (q (q (w 0x62333c77f0031 0x1c2c00c46738ef6 0x1a363c180188cef 0x62348c7770031) (w 0x2c0e340198d7e 0x4600881c68017 0x71a00ac015038d 0xdac0d241c78ec6)) (q (w 0x137c15141a589ae 0xb1627282c48547 0x18ba0d6c3730359 0x20340e3436386c6) (w 0x18be39d8658838f 0x19ca32cc8190ccd 0x1c5c33b4667902a 0x19de40e868c8ce7))) (q (q (w 0x62346c8110d21 0xf7448640198d92 0x1a7616380148d23 0x6aa34fc12713cd) (w 0xd42350c0110016 0xf6c2a446a5864e 0x1034321861c8d4f 0x278c2d746a98526)) (q (w 0x1432357c47f095e 0x72417046bf8616 0xf9449a81608d93 0xf2602983c88e17) (w 0x235a397c3eb07ce 0x1d8e265876188ca 0x150c2a5822b12c1 0x1dde1d584788457)))) (q (q (q (w 0x1b023bdc3310b95 0x55c398817f0162 0xe2c07383e50cbe 0x194446b844b089a) (w 0x11dc33286610bde 0x10bc386832d024e 0x1e2c23f84310956 0x23f423b40b18766)) (q (w 0xcb424581270b62 0x122c077865e8eff 0x64c38687310dce 0x1d8a3c1c18d0302) (w 0x166c3cf87930162 0x1e9c3c8879d0712 0x16743cb859f0b26 0x10bc4ed88d68163))) (q (q (w 0x26e42ea85b08ec7 0x1b9c196848b024e 0x6040c9870d0e62 0x1d8c26545d5831a) (w 0x1e741c480b10ec2 0x122c4de40b18f22 0x1d8e0c589ec8ec3 0xebc1d988bf0f25)) (q (w 0x243612683529023 0x4400a800b0ea9 0x26ae40888d6927b 0x239a4dcc59b0f3e) (w 0x1524357824d0b16 0x23cc3d0863b0d56 0x1dfc23b851b0cca 0xf6c23f87a51356)))))) (q (q (q (q (q (w 0x1abe257870d024e 0x1e542ea85051385 0x604398832d1022 0x1e4a2eac1930dce) (w 0x199445f85fb13fa 0x17543c184770f2a 0x6040ca87310d82 0x1c3409386af0f1a)) (q (w 0x2c423f83d5095e 0x164c3d3859b0f3e 0x263a058c59f0f16 0x1e242a4830f06be) (w 0x39c07687a10ba6 0x197c28c851b0cca 0x122c196877f08ee 0x634398870d0262))) (q (q (w 0x1bc0b045d58302 0x195c3608731000a 0x1c34206818b02ea 0x804244848b0196) (w 0xc44187847708f2 0x27a2244c7530f1e 0x23cc2448131024e 0xd4431888970c46)) (q (w 0x17543c6832905ea 0x235c21e846b0dce 0x1e9405884cb1372 0x1e9c2cd879f0a9e) (w 0x2c62cf878b0b26 0x122614f810305b9 0x1e5a2eac28f1179 0x1142058c0b10b3a)))) (q (q (q (w 0x23f423a46af8736 0x1e0e2bc87a48ea7 0x2046058878b8f46 0x16c245ec3ab08e9) (w 0x26ae126898f8d6e 0xcb409387530b5d 0x26e632883e48ea7 0xd5e35a863b06ad)) (q (w 0x16bc34f855508e9 0x57c44c83509393 0x279e298854893c7 0x1d4a4f4c0530ea9) (w 0x148c45d47538916 0x278434f45238a4a 0x149624585570aa2 0x27222a8c4070899))) (q (q (w 0x1e8a2abc48b024e 0x122c23a49c98af2 0xe2c22849ed8246 0x2806016845093ff) (w 0x103249ec79d1279 0x3f422646838d06 0x12cc25a83889407 0x12d62e5868e8967)) (q (w 0x1e943d385931391 0x112c069841e8d1f 0x13f427649c9889e 0x281e2688a058726) (w 0x19e2504c0c90819 0x3240d2840d0c86 0x25444e784730a12 0x282e2d586ab11e6))))) (q (q (q (q (w 0x282c506c5930f4d 0x14642cd879f0766 0x75c2794a0f8f46 0xd543c64a118736) (w 0x1b0431d824d050e 0x284e1fd86650a92 0x284c4e78a0908e5 0x282c28f83750cae)) (q (w 0x1a3c1d9878f0f36 0x1624507859b0f3e 0x116c22a845f0b1e 0x27543d287830f46) (w 0x2756143854a8a3f 0xe242d585330f4d 0x1e743c88421084a 0x19c426347918a32))) (q (q (w 0x1e44504c6b30f3b 0x11dc23980c90d06 0x16aa3c8c78f0f36 0x19e434786450ade) (w 0x128c3558509034a 0x1e6c3c8866111e6 0x166c3cf87a50f1e 0x8aa284c5190f46)) (q (w 0x14241be84fd0b26 0x15ec28f83f307de 0x1e942cd879f0766 0x1e0c3d183f90f42) (w 0x25fc14c82dc8a13 0xa1c2c8893d05ca 0x152427a84ff04fe 0x19b435187a50a86)))) (q (q (q (w 0x3243418425098e 0x1e3c3cd847708e6 0x1e242cd879f0766 0x131c33488f30f46) (w 0xfcc1f783fb0d82 0x15f446b857b0a12 0x1e9428f83f90f42 0x121450640c98f06)) (q (w 0x3263c187a30192 0x42284c1cf05c1 0x43c357451f8676 0x19fe2e5867e8d1f) (w 0x16ba357c3930895 0x23c426346c19412 0x16743d1479186a2 0x3243cb87a50af2))) (q (q (w 0xd601a81f28193 0x13ba072c0e50239 0x18120f9c4f30752 0xe6c227479b864e) (w 0x3fc07c87548f3f 0x25fe06a82dc927b 0xd3a4d9c48b1365 0x15bc29182f304ca)) (q (w 0x9962d885af0ae2 0x148e1bf83931391 0x1e2c05884690995 0x3243cc8a0991ae) (w 0x1abe20a86ae9417 0x8ae1be84fd0455 0x235c3c580b1140e 0x12fa503c0c90f32)))))))) (q (q (q (q (q (q (q (w 0x281c3d086af0ec6 0xdf41bf84691416 0x1e6446b878b0162 0x11a446b46af8192) (w 0x1e862bd87a48ec7 0x48c45ec8bd02bd 0x101c073810d0e62 0x1e241c9844b089e)) (q (w 0x1e943d087950afa 0x132423f878b0162 0x126c3cb84b10e1a 0x1abc06487991416) (w 0x1abe2e5869a8193 0x128625284a10711 0x762252c10b0f3d 0x1c3627784ed0066))) (q (q (w 0xb8c17082b703d1 0x1e5e08481d70e63 0xd423ccc10f0f3d 0x13a417047a18652) (w 0x282e1948352940f 0x2042506c29b05c5 0x11fc2654a0f86fe 0x285619486049427)) (q (w 0x22ba4aec95d0b5d 0x57a457c3a7075a 0xcdc1b04a1781da 0x5760ae8474866f) (w 0xe5450cc3bb07cd 0x155e19685569437 0x113a50ec39509d9 0xf9a455c3971156)))) (q (q (q (w 0x27a41f54a1f877e 0x27a61ca88bf1156 0xe544f480d3089d 0x39c0b149e993b6) (w 0x288e20384509443 0xfaa512c2a711c1 0xf544cd4a2780d6 0x28ae2fd88a49453)) (q (w 0xfa2357c6af0ae5 0x41c2264a2d8782 0x27a43c94a2f8832 0x106422649e98192) (w 0x1d5401584f29463 0x24f44e684190abe 0x11c41ca83eb11ca 0x3243c9837d0706))) (q (q (w 0xf241f547558f16 0x1d541e4c395117e 0x1e4c3c5859d0b36 0x1cba3aac8d70192) (w 0x2352397c37d071e 0x1d563d2875513d2 0xfb246ac3d51351 0x80428743998732)) (q (w 0x24f60eb89f491cb 0x276a4d4c42d083d 0x27a61ca844f01a6 0x27d627683ad1181) (w 0x1d52519c1e503b1 0x28243aa4a358316 0xe3c45589389413 0x2044264817511ae))))) (q (q (q (q (w 0x3243c987551412 0x23dc18840c9946a 0x12fc3b184ca871f 0x2c41be80c9141e) (w 0x16743aa87830f46 0x1e2a064c7830f46 0x197a064c0c90b26 0x1254360475581da)) (q (w 0xf661ec80668ec7 0x69a3c1c12708e9 0x9223c5c02f01a6 0xfec3d8479383aa) (w 0x235e20286c29023 0x1eca504c4851429 0xfe43d84a0f872a 0xd442c585ae942b))) (q (q (w 0xf3c21482ae946b 0x55c0aa81e1043a 0xabe235844e843b 0x10a63d883fd0d85) (w 0x1eda51bc3fb0f6d 0x227a51cc7bf07f2 0xebc45f489f892a 0x28f617a87c29477)) (q (w 0x16c251fc32706a5 0x7d41234a41865a 0x285650a87be9487 0x1642522c5f11415) (w 0xbd43c844f989f2 0x4b42e44a4788c6 0xcbc1a84a498252 0x16ba526c2ef1497)))) (q (q (q (w 0xac619783510562 0x293e12782530b89 0x294619488e91415 0x294e095812f0b8d) (w 0x295625784ab0711 0x121c3cd4a578996 0x93c12981b28f37 0xac1208a3294b3)) (q (w 0x28ce20c89cc8483 0x92252dc48713a5 0x2641f64a5d8116 0x924325824a87db) (w 0x28de51b86c28c97 0x23d626388f508e5 0x297e0a381430eb1 0x2552530c669098d))) (q (q (w 0x48c0b04a63824e 0x25544c0898c94cb 0xe5c4624981865a 0x112c3c5844e918b) (w 0x29a61dc83e694cf 0xd4a535c5a1078d 0x26a42274a6d91d2 0x29c606881aa94df)) (q (w 0x25aa539c3fd0da1 0x46c238496b8432 0x29de0e982e094eb 0x29e60d481a70495) (w 0x26b61b6836f1359 0x29ee08581050edd 0x13b427981eb03b1 0x29f60fe885c83b3)))))) (q (q (q (q (q (w 0xe5c4d1842d089d 0x16fe0a485be94ff 0x16942d08a7d0fa5 0x2a064bb830c94fb) (w 0x13c2312c6250a19 0x4143724a83875a 0xe542794a858dea 0x2a261c98388950f)) (q (w 0x1142545c39503b1 0x138450e4a8d94de 0x183c11b4a8f89be 0x2a4613e83368c1f) (w 0x13c2549c3af0a1d 0xea42274a95872a 0x175c02d43a9875a 0x8bc02c405b8b86))) (q (q (w 0xb4279422f844e 0x36422645c38056 0x2a5e238844c8baf 0x23ba54cc2591415) (w 0x29c254dc1090206 0x2a7617082db0212 0x254a54fc9a506a5 0xe445414aa1813a)) (q (w 0x49406e81548723 0x2a0e1fe86c481bb 0xfe43f34aa38f9a 0x1d404086bc954b) (w 0x1cf403886ca954f 0x29cc4134aa7954e 0x2aae1fc87f29553 0x1d0a51bca370f61)))) (q (q (q (w 0x20aa556c73d07f2 0x28e43d84aaf87f2 0x1cf409087189473 0x4843924ab18f9a) (w 0x131a559c7db0e96 0x2ab43a54ab5892a 0x440058658955b 0x2c3ae4ab790e2)) (q (w 0x91255cc7d70022 0x4400581a9034e 0x102c4e94abb838e 0x2afe1fd86c4957b) (w 0x5455c4ac18f9a 0x2b0e1fc87cc9573 0x1cf255dc0151575 0x443174ac587fa))) (q (q (w 0x1d1c00a87470016 0x122c1ab898c958f 0xff435e43578666 0x4400a875e9593) (w 0x1d7a565c7ef0016 0x50c0b64acd8136 0x2545664acf81ea 0x81404d81a8959b)) (q (w 0x2b4613682450492 0x1b1c3f683fb0fcd 0x2b561fd86c695a7 0x1f9a1cec1f30739) (w 0x79c1224ad595aa 0xff44424ad783da 0x260e1fd898295b3 0x2b6e39284050d75))))) (q (q (q (q (w 0x2b7624284870e55 0x2b7e3ed84050d89 0x2142570c42d08e1 0x2b964128ae387f2) (w 0x2b9e39484630dbd 0x2ba642a84630ded 0x1f6a575c3fd0f99 0x11f42d34aed9546)) (q (w 0x121c3884aef878e 0x14b42a24af18fa6 0x172c33d81a495e7 0x26640198a6e95eb) (w 0x2a9655287f29333 0x198257bc3f90dad 0x26e6239838b1372 0xb8a57cc10d1235))) (q (q (w 0x22448d4afb83a2 0x5b2044c10d0106 0x2bfe2278afd805a 0x29c4580c0a702d9) (w 0x2bf60858afc9607 0xdf41c1841f152d 0x2c161fd86ce952f 0x20cc583c3fb0db5)) (q (w 0x1c7424a88569613 0xfec4124add95ba 0x220c20286d89617 0x2c3e3458884961b) (w 0x12e2588c56b10f9 0x167c54644b98862 0xc7618e824a951b 0x2b5a589c3fd0de5)))) (q (q (q (w 0x29cc42f4317862e 0x2bdc3654a73904e 0x2bde53989839306 0xdfe1be837f097d) (w 0x1b4a349cadd0d25 0x1d22369c82b07fa 0x27940884add8a36 0x170c3c94b15889a)) (q (w 0x167c15184ee8f27 0xbc1244b178b46 0x9b45634b198052 0x2343174b1b84e6) (w 0x1441094b1d810e 0x6ec56b8b1f8492 0x1af20f3c1ed03ce 0xecc23b4ad787f6))) (q (q (w 0x7c41d685009643 0x72c0d882929647 0x31c2e3860b0c3a 0x8e41868311003e) (w 0x18c44588623046e 0xc420d8c1fd069e 0x22c431182390082 0xd3c0d886310083)) (q (w 0x7f402041b183fa 0x2c960fe850a8083 0xd12593c4850e81 0x299a1a1c3430382) (w 0x116437c43458066 0x115c431445988aa 0x1bd222cc4590e0a 0x69a37ac83908c6))))))) (q (q (q (q (q (q (w 0x2112594c1450292 0x220222cc4590dea 0x246c47746f58766 0x2cb6562874a9657) (w 0x69a597c1070c5d 0x1441224b318022 0x2cd61fc874a9667 0xb8416d80d103d1)) (q (w 0x2cce5998248966f 0x2ce6141827d158d 0x15e459dc59b0e99 0x2cdc18a82da967b) (w 0x7bc0f58248862b 0x51c0a18b2a967f 0x1ae25a0c10d11c6 0x15a41634985930a))) (q (q (w 0xc3c2d780db051e 0x17ac47c86ad02aa 0xdcc1514b43865a 0x1e2e1b8878a8547) (w 0x2a6a1ecc04d07b1 0xdbc5144a9b821a 0x23561b888d49453 0x1a8258ec0911639)) (q (w 0x43c57d46a1802a 0x1a0e1b4868295f7 0x2aa3cbc0090f2d 0x1a82054c0a9000e) (w 0x169454640ab838e 0x149619685248d43 0xf121abc26706ad 0x1f5c55c43c594d6)))) (q (q (q (w 0x28060148a0094d7 0xa8a546c33312b9 0x12543ce45118a22 0xbe419e83609573) (w 0x20d41fd86dc968b 0x1aec1fd8718968f 0x2ccc11382129693 0xbe41b04b4b848a)) (q (w 0x2d3e1d9877e969b 0x2d4600980170ebd 0xb724ddc1031375 0x138c2a24b538572) (w 0x2d2c2a44b5589c2 0x2d5e01482e09697 0x2d66081829f05c5 0x8140db4acd959a))) (q (q (w 0x2d4414c829f1596 0x1d0c0ca8ac8840b 0x2d6e28b82a296a3 0x2d7627781f30a01) (w 0x1b6a596cb2d0d79 0xfe45a84b5f87fa 0x26ee4dd801496a3 0x1cf25b0cb2911c5)) (q (w 0x19fc27d4b5196a2 0x40c0848a7889f7 0x2d8e0e982da8cff 0x2c00880150ced) (w 0x13ca5b3c87516cb 0x40c4bf439d873a 0x23bc54d892292ff 0xecc23c48ef801a))))) (q (q (q (q (w 0x2dae1d9850e96d3 0x9125b6c5350a91 0x40416e4b6f840e 0x2dce289854496e3) (w 0x8c25bac4af1341 0x20c2032c53900ca 0x2dde44186d907fa 0x69a5bcc2950155)) (q (w 0x122c42a4b7b802a 0xff435d4b7d8e52 0x18b62ff862c96ff 0x1f0a562cac50d79) (w 0x27c1cc4b818ad6 0x2e0e20a89e48733 0x91a5c2c0eb0b91 0xa045bc4b8784f2))) (q (q (w 0xc4170427b84f6 0x2e2e2d182a29713 0x114449183a71335 0x2bec597499b889a) (w 0x2d5e0158b56965f 0xb725c6c25d0d79 0x73c5bc4b8f820e 0x152a5c8c2dd05c2)) (q (w 0x6ca5c9c28309fe 0x166c3a44b958ae2 0x43453b4b978e9a 0x10f40858a849733) (w 0x5400581a8950b 0x2e76090871c9737 0x236a5cfc16111a6 0x150a312c1fd0c4a)))) (q (q (q (w 0x21225d0c4e109c6 0x2e725d1c8270766 0xecc32f4b9d8262 0x2e9e03a8830974b) (w 0x2ea63d481fd0f79 0xa8c5b282f90e19 0x2eae151870c96cb 0xbe400a8579156d)) (q (w 0x7b413b8b651756 0x341a24b6589c6 0x4c43844345800e 0x48c3884bad824e) (w 0x14d45b2854a975f 0x2d962c985950a86 0x234a5d8c5b70a89 0xd825d9c239119a))) (q (q (w 0x21825d8cb651762 0x2ede4318bb58af2 0x2ada2dbc5b70a85 0x16545d54ab7802a) (w 0x2ec413b82830b26 0x2ee61d7850c9757 0x1f745ddc5790fbd 0x1c42e88a64977b)) (q (w 0x6040c687350e22 0x234c48045d18d8a 0x185447c890b0626 0x20fa480c23b0c22) (w 0xc4c0fe887d0afe 0x1d225dfc61111f2 0x8dc0fe86d500e2 0x24045538395177e)))))) (q (q (q (q (q (w 0x1744276818d175a 0x165415184ef0392 0xa1c13b80c90b26 0x17462cc8bb1049a) (w 0x11bc08984350d39 0x16cc26583a7088e 0x64c2a184e30b6a 0x174414782dd0b6e)) (q (w 0x13bc27681d70302 0x9f42c985950546 0x11be5b28bb10506 0x1854485818d173d) (w 0x6043a0807111b6 0x11bc42787d10d9e 0x16542cb85990192 0x2ec413b8287049a))) (q (q (w 0x150e0388bb288df 0x2eda2d9c57910c5 0x11be2c98bab08de 0xfa4418857f1045) (w 0xebc1d982e1021a 0x8dc23b806b0392 0x18a4309866311b6 0x18522dac1fd0c4e)) (q (w 0x72422c82370f3a 0xb7416d80fb021a 0x130c2da8313051e 0x15e439345b583fa) (w 0x16d424385b78e52 0x16d409385b68b6b 0x15e443f45b58e1a 0xa8c2da85b790fa)))) (q (q (q (w 0xa0c12685930b2a 0x2ec413b846f0192 0x164c5de8b6502e6 0x15e442a446f8b32) (w 0x11bc2e8c8530b6b 0x150a237c5930b2e 0x1b643a6869d83fa 0x1a743a7470d90fa)) (q (w 0x1c342bc887f0db6 0x17445de8287049a 0x2ec413b80c908de 0x16542cc85970b26) (w 0x240625884ca88df 0xd4a5b2c08107c9 0xb9c1a84bab84b6 0x2ec6040894c85cf))) (q (q (w 0x2efe12c80711291 0xa4c2b9861f0d35 0x224c3f942ab8556 0x17c4473457392ea) (w 0x187e28d8b248be3 0x11da34dc1c1134d 0x225c2f0438f871e 0x224e2bd88368bc3)) (q (w 0x6c20a7c14f05c5 0x15e42be832305de 0x2f060388160934f 0x12343224bc38262) (w 0x2f1e17a8350978b 0x191a3bdc32f0ef5 0x2f125e4c491091a 0x2a0411b4bc58922))))) (q (q (q (q (w 0x15ac2b88af49503 0x72a57ac5ad0ad7 0x7e11b8239003e 0x124424683f9076d) (w 0x1ab44c68401090a 0x7a1dbc3530c66 0x57a00fc5c50c0e 0x7d41894bcb81ce)) (q (w 0x2f3e49f864a979b 0xe321e8c3d10a51 0xefc3c5438d8c92 0x19262c485ae8a53) (w 0x2574359858f0f39 0x16243c846b38b5e 0x16f2359c6b30b16 0x48438d412d825a))) (q (q (w 0x1e4654f85b08f17 0x25a254fc5a1106d 0x141423b4bd182ea 0x7d44d84bd38b62) (w 0xc440358a429363 0x23ec0b24a4382c2 0x13f42a541658622 0x2f5e2cd883e97ab)) (q (w 0x2ec00e83a30c7d 0x16bc1e7803d0856 0x5540b0815f098e 0x242c33886ab02ae) (w 0xc3c31486230bda 0xf61968121092a 0x26f205dc59d106d 0x17b64fe83cf8756)))) (q (q (q (w 0xc3a31fc4870f05 0xb2c1874bd98242 0x2bcc0f34bdb86a2 0x17ec4fe4af383e2) (w 0x8dc168830c97bb 0x2a02168c8b10c46 0x18c447382cb059a 0xe22165c32905a2)) (q (w 0xb362a4894f07b6 0x210a168c1a51649 0x8ac1c443db8b36 0x4b6094812c9503) (w 0x16ba5efc27d13cd 0x14b42a44be1890a 0x2f96299838897c7 0xb325f3c24d0475))) (q (q (w 0x233411c42cd8862 0x2fae0fa8a5097d3 0x2ee35984850175 0x21125f6c4850d65) (w 0x1f3c42383290176 0xecc1c740bb9072 0x2fbe2bc88429073 0xe7205dc8450176)) (q (w 0x2f1452c4bf189a2 0x210c2bc884497e7 0x2fde5e9831097eb 0x2fe631188f30d5a) (w 0x18025fdc3b313f1 0xedc286437586ea 0x25440fe851b0082 0xca412d83530c62))))))))) (q (q (q (q (q (q (q (q (w 0xede06582aa8083 0x263a300c1fd0619 0x28924c7c6330d5a 0x31e188830d018e) (w 0x289603581f51275 0xb6c5998b1914e1 0x1fa258cc1d314ee 0x289418840bb8176)) (q (w 0x2bca512c13111a6 0x164c5f74af384e6 0x2ee05d884517fb 0x14aa4f9c1f113e5) (w 0x188c06344b5896a 0xd4c0d8863105e6 0x163429f452b83fa 0x14ac0d8851d0b1b))) (q (q (w 0xd4c31b85790b9e 0x4c4521451d84b6 0xae415f82da9487 0x9341728b1897ff) (w 0x30061948a0b06a2 0xf6e422857907b5 0x24ea601c0a1179d 0x1fa43e78bd117d6)) (q (w 0xb8a5f5c7b30176 0x26c54d839d0ac2 0x1cfc6018beb012a 0xca42ce8837144a) (w 0x18c4311889703a6 0x1f3c3d987e91802 0x5bc4b44a259002 0x84c39f83110d36)))) (q (q (q (w 0x9145998a4303ea 0x167412688371632 0x15e442181d3144a 0x225c311884507b6) (w 0x20043d98c010c62 0x1f3c42387e90652 0x161c29f43db8f2a 0x4c45e8873e8b0f)) (q (w 0x1f3c05d859d106e 0x14844b6852a8177 0x1da441d87ff0a32 0x1f3c19487b30592) (w 0x2bd4592452b8fd2 0x94c12784a30d56 0xc4452886270c46 0x14ac05d81fd0652))) (q (q (w 0x166c41f851d1082 0x1da441d87ff0a9e 0x1f3c19487b30592 0x211c1ed88450fd2) (w 0x234a05dc84517de 0x2ff405d43db8102 0xecc4c440bb908a 0x14ae0e68b368a3b)) (q (w 0x7f446d89770621 0x12144da8bc28f2b 0xfc10f805a92d3 0x16c407480eb07a6) (w 0x1ab44e581570622 0x19ac2fd85ef0ba6 0xfe090832d0cea 0x16e2bd857f1111))))) (q (q (q (q (w 0x87e446848510a9 0x1fda2f7c4851369 0x15ec36d496d8af6 0x2626202888692ef) (w 0x23360b188cd0479 0x277a512c0711299 0x277e4e984c7088a 0x277c21f84411179)) (q (w 0xcd631683348883 0x23b2316c04b02b1 0xfe444148bd80e2 0x290e1fc887a93bf) (w 0x2bd60e480450479 0x1b6245ec2591179 0x2af25e8c83107f6 0x1b3c36c84550246))) (q (q (w 0x26da55ec6db0d76 0x121458549b78246 0x2fae2c187be9617 0x922585cb0b098d) (w 0xfe441a4bef83da 0x28f43744bfd910e 0xbac3764a3d92f2 0x2040b142eb92f2)) (q (w 0x922600c0ef12f3 0x1c0a601c271039a 0x301e3828c058af2 0x2e6e0e380111735) (w 0x176a604c1230881 0x2aa605c0f30b82 0x296213fc27f050a 0x121c4db428594a6)))) (q (q (q (w 0x341b681d8936f 0x2ade4388ab6981b 0x303e12c807512e1 0x304636d82e90d85) (w 0x273a609c1a705b5 0x12144284c158766 0x12143674c17910e 0x2c9c3a84c198dba)) (q (w 0x1c941998886964f 0x1c9409188509837 0xf3e1e78a64983b 0x123c3234c1f890e) (w 0x15f43944c218926 0x7d40e4823c9847 0x309e2fd8a64984b 0x1102614c5791115))) (q (q (w 0x302438844418262 0x209409387189813 0x23cc35685569857 0x30be0e78b36985b) (w 0x121c618c57b0e51 0x30d62bd887e9867 0xd540e482e505c1 0x8d41884c378476)) (q (w 0x8d631c862906a6 0x1b32611cc230e1d 0x121447f497792ee 0x30ee02d8bf49873) (w 0x30f62fc857b16cd 0x1b6a618cc310e35 0x310636c8c3f8af2 0x1ea2621c4950e4d)))))) (q (q (q (q (q (w 0xdcc6064c458262 0x3036242844086e7 0x304a623c2590d39 0x30344464c138356) (w 0x3126489857b10aa 0x171a4bec97d10fd 0x20c257ac2e115ea 0x15f43da4c4b8af2)) (q (w 0x313e2ed80f2989b 0x31460d0819f0479 0x225c47c863117b5 0xa645b84bdb8be6) (w 0x15f43d44c5385f6 0x315e1f98bc898ab 0x1f6a62cc2a514b1 0x75c0d64c5b87f2))) (q (q (w 0x317e59e874e98bb 0x3186416851b105d 0x318e3d882e91065 0x212c3b688031175) (w 0x2204242884e9177 0x319e1fc876698cb 0x1c4a4fbc1fd13ed 0x17643b54c69890e)) (q (w 0x31ae2bd87e88bb3 0x2e6a636c22d0a89 0x4840b04c6f8442 0x309e613866498e3) (w 0x31ce39e8bc30d95 0x20943a08081173d 0x7f443f4c758fa2 0x313442a4c778fbe)))) (q (q (q (w 0x1b140fe86d4989b 0xd0419e8b6698f3 0x2e365c6874a98f7 0x22343948a6310a9) (w 0x255263ec7df10fe 0x1ca43a78c7f8242 0x31d2640c7df111a 0x236c4164c8394ca)) (q (w 0x7f443d4c858f9a 0x234c3a84c878fb6 0x15f44464c898fc2 0x309c3b04c8b8f8a) (w 0x4040728b70984f 0x15e438687dc81cb 0x1f3404087348e1b 0x20bc12e86ca991b))) (q (q (w 0x32466418710991f 0xff436e4c93973e 0x325e41a8887192b 0x1ea464cc57d0fbd) (w 0x1b1409086ba9937 0x1cd264ecab304ba 0x32245a48c830d3e 0x185447c890b18ea)) (q (w 0x2a9c11d8aa70c22 0x1e2e3c587ce9693 0x3022641c69d0db5 0x272a604cc330882) (w 0x9f41b04c3381ce 0x2f421382aa993f 0x1a7c4f685570b5e 0x23e449786ad02aa))))) (q (q (q (q (w 0x1c453285f30bd6 0xf6c37040bd865a 0xaae37986f70dd6 0x109e3df857d1109) (w 0x54008800b0edd 0x21544db87289943 0x15ec0778704936f 0xd8414381989947)) (q (w 0x329e13e8b6c994b 0x2d9a654c57b1109 0x118c4194ca7994e 0x32b61fc8cab8de6) (w 0x15ec4114caf9146 0x6244c14cb19066 0x1b141ed86ce9967 0x1f6c1ed8850996b))) (q (q (w 0x32864268ca0996f 0xf6c65cc4630fbd 0xaae5748cab0556 0xfec36d84630d71) (w 0x312265dc4c71956 0x118c4464c49887a 0x32346484cbd8e0e 0x32e43754c918e6a)) (q (w 0x245460087049973 0x19d42fd843d0af6 0x32fe24a87289803 0x330638c84951069) (w 0x330e2638485168d 0x1c6441a8765007d 0x331633a85fb07b6 0x305e60c8405182d)))) (q (q (q (w 0x331e65d84851979 0x330a65fccbf1119 0x224c42a4cc3998e 0x1b345e0873e9127) (w 0x312e6258832998f 0x1d3c664c5790e99 0x33362bc8ab69997 0x1f243ef8a531729)) (q (w 0x58446980eb0eb6 0x29925cac4dd02c6 0x333e39588350102 0x32be2618caf098d) (w 0x334638d8a63107d 0x334e41280750d9d 0x1b3c669825d0475 0x15ec6684cd590a2))) (q (q (w 0x224c482891318fa 0x32a6654884099a3 0x335e41a8c610b61 0x2d0c16e85f31795) (w 0xeac5904cd98242 0x26d44524cdb82c2 0x167461d49b5890a 0xcec6504cdd887a)) (q (w 0x33746244cdf867e 0x1f344da88249893 0x254e0148952936b 0x3124670c5931875) (w 0x6f46174c49887a 0x338e2cf8c3a985f 0x31266248ce5887a 0x1c6a14ec0290539))))))) (q (q (q (q (q (q (w 0x9f401e8361067e 0x1da43ff883b0f9e 0x2ac22fcc5f9108e 0x2ac60b1815f0102) (w 0x41c50f81ad13e9 0x1a3c4e6839513b6 0xd841408198943f 0xd1e0dd81bd068e)) (q (w 0x17cc4978b2117ad 0x208c098848507b6 0x208e41b88470f9e 0x17ec64888a518e9) (w 0x130c3498caf0cea 0x32d412e8cb697af 0x324c0ae8c74996f 0x19d433485fb11e6))) (q (q (w 0x130c3498bd7195e 0x32446628c7482bb 0x32bc1b486750bf6 0x2c2a5ebc69302ba) (w 0x330c60c885715d2 0x276463e4b0b9976 0x17cc44b88f90cd2 0x274a4ecc4c30d26)) (q (w 0xaac6488c750262 0x454261869313b2 0x4c423189d28557 0x1e1c5358b67090a) (w 0x322442b4a6b9942 0x2a9c45a8b0a9913 0x20d465589b4916b 0x32860c488b4936b)))) (q (q (q (w 0x1142661c2dd01ce 0x2046494ce789d2 0x330c07389d9136a 0x58a661c11505ba) (w 0x26d40c4808113b2 0x4540738ce9916a 0x9f4636836099d7 0x31d40388cc498db)) (q (w 0x31d61b48c931922 0x1a4c0ae89d9195e 0xe1c0558c6d1966 0x11341c984e908e2) (w 0x158c67582e108a2 0x4542618cc30532 0x166c624859d1046 0xb5c22484f282bb))) (q (q (w 0x3316274854a9987 0x281413e8471089e 0x330c1718cb319d7 0x10442af82ab14d6) (w 0x208c08a84c3080e 0xbe42cd8c490b3a 0x4546744a6b82ba 0x10ce21985669987)) (q (w 0x11341c984eb08e2 0x130c53582e308a2 0x39c6248823022a 0x29ae2ce859b1986) (w 0x47c55388b31615 0xcfc02f81590312 0xaac63a84c680bf 0x2ac02f869313b2))))) (q (q (q (q (w 0x246c22984350862 0x1a3c226847109c2 0x158c16a81f309de 0x39c535829f0ac2) (w 0x130c0ae82f91986 0x31242ce8823022a 0x32841a3405f8b36 0x130c0e782e101ce)) (q (w 0x6241a3415d85fa 0x8ec65b8c8e8557 0x2c2c33a86170bf6 0x57402f42d5954e) (w 0x1a0a02fc59d022a 0x131c065845d08c2 0x24bc33489f708ea 0x17cc44b83cd11f2))) (q (q (w 0x4c424288a50cbe 0x21040c4898682bb 0xa6401e85f90e36 0x57407382dd051e) (w 0x20ec3e7859b107e 0x20dc42387690ffe 0x305c26343478a9e 0x1f840988856886b)) (q (w 0x118c34588a29047 0x228e1ca89d08d17 0x16741a3823305b6 0x2a1a459c05f1892) (w 0xd1c45982d90ac2 0x22ce2ce805f1892 0xf2445f83d70a91 0x58a535c287130f)))) (q (q (q (w 0xe540c489d9144e 0xd1c2cd88b301ce 0x22ce624859d00be 0x1a2a4ecc3951271) (w 0xfaa345c1150986 0x158c4e64a27810e 0x113a63ac2dd182f 0x22cc63a4c8f93ea)) (q (w 0x17c2ce8c49068e 0x1f3c0ae883e868f 0x57641b88471076 0x276c5918a6b1271) (w 0xe5454384f10abe 0x43c1a382d70466 0x17c2cd80e702ba 0x576624854f0b3a))) (q (q (w 0x1b3401f81890e35 0x11642428969098e 0x211c3b487ff0f9e 0xd1e08a84c3106e) (w 0xe5453589d105c5 0x17c119859b182e 0x31242ce834702ba 0x1cbc2af88c09167)) (q (w 0x166c4e68395151e 0x10d634584348e5f 0x5741a388b30e5d 0x17e02f859d1892) (w 0x1c436781310d89 0x17ec0aec16302be 0x39c5c984350cea 0x17c17e82ab0b3a)))))) (q (q (q (q (q (w 0xbf428484c3022a 0xe0c238405f80be 0x41c08781ac8557 0x17e2cf805e886b) (w 0xa2c0cc833b1699 0xdbc45f428b8382 0xf0445f433b834e 0x233219dc33b0783)) (q (w 0x1d9c34681fd0102 0x4844c045098eba 0x25a454f468b892a 0xf438d81890d9a) (w 0x1da43ff883b0f9e 0xfec63c471b908e 0x17dc3098c850472 0x22223b4caa702c6))) (q (q (w 0x118c5748ae70aae 0x19a42638cb9197a 0x225c47c892f0d5a 0x20434981630be6) (w 0x130c45a89b50312 0x168419d883b822a 0x30ec087810705b6 0x22fa19dc05f01ce)) (q (w 0x20ec54388b38a2a 0x2d9a41dc0e70b42 0xb5c41d48b5999a 0xcee02f8c3b0676) (w 0xd840cc833f0a3d 0x2a9c4a6824d16aa 0xcfe640887e8333 0x131c28fcc431115)))) (q (q (q (w 0x19a419f84630af2 0x2ac42f9889711f2 0x41c28481990312 0x39c08a84c31876) (w 0x276461d419980be 0xbc02f85098466 0x8b4534896093b3 0x27542a4836109d2)) (q (w 0x169c0cc89d9050e 0x66601781c900be 0x32bc2bc89df1981 0x225c47c8669067e) (w 0x8b60c48ab10be6 0x17c07381151306 0x112c23d88be92c3 0x30ec1ca8a8f13ea))) (q (q (w 0xb6c0cc89610b4e 0x66602f833b0546 0x9f421d86950a91 0x39c08b88b501b6) (w 0x13cc26280db89a6 0x13bc50284e1128a 0x178c3348cbb08fe 0x2a9c0b185f5112e)) (q (w 0xa8c07381151876 0xbe4172805f0676 0x30ea21dc19905ae 0x134e15184c5950e) (w 0xb5c02f833b0876 0x11fc06d443b8332 0x225c2f18669098e 0x39c0c48ab10bea))))) (q (q (q (q (w 0x58c47d833e81b7 0x118c65580810312 0x7cc27984e101b6 0x39c08a84ef128a) (w 0x10ec2628c3b0546 0xb9402f833b0546 0x36e0cc82d705f2 0x30ec08785091305)) (q (w 0x2a1c08a822c8877 0x36c21d822d9876 0xcec151819905ae 0x30ea06dc0e700be) (w 0x36c02f82d91076 0xcee07387688333 0xcea0a0c14108f9 0x2d34126828709a6))) (q (q (w 0x3440f482d917fe 0x8b4145433b80be 0x7a40cc82a30676 0x39c06d80d105b2) (w 0x17c08a84c30466 0x1f34639882481a3 0x337c5ca8be081b7 0x95412883610642)) (q (w 0x36c65a823b049a 0x17ec3568c931912 0x2c2c33a866b0c2e 0x1c6a06dc115154e) (w 0x29ba0ccc4c308b2 0xa5c0cc89cd072a 0x27320ccc2dd051e 0x6640f485f901b2)))) (q (q (q (w 0x36c2d082dd051e 0x72408a8c4900be 0x6662d080d105c2 0x17e463680d919cd) (w 0x2d5415c80ab03d2 0x664116c28706c2 0xa3c1708c4900be 0xe220ccc0d105ba)) (q (w 0x75c50281b900c2 0xf6423e840f038a 0x47c23f892302b2 0x19c40b08cbb1876) (w 0x93411d86151216 0xa5c15d8b4d194a 0xb7426181c10572 0x2a9c15182e10392))) (q (q (w 0x31b41c380aa80c3 0x113450284e908e2 0x7a42fc841708a2 0x312426180db00c2) (w 0x72416e828f022a 0x66415180d105c2 0xefc45f406180be 0xa5c61d81d71656)) (q (w 0x94620b89cc81b7 0x169c06d81e90bf2 0x95616e828f05c2 0x66412a822d00c1) (w 0x34416e82e1051e 0x22d2030cc4900be 0x279c00a419997be 0xbe402f8198845b)))))))) (q (q (q (q (q (q (q (w 0x2a1c577419980c2 0x11c421883830546 0x364228844d074e 0x1cc4171800f01aa) (w 0x103c662845084ab 0x130c45a827d19d6 0x9542d382a3022a 0xa2e261811505f2)) (q (w 0x2fd219dc5791611 0x34403081990516 0x2f5a030cc4900be 0x260c0ccc0af0312) (w 0x130c2d08347139a 0xf4394428b822a 0x206c3c08873111a 0x36414543478fbe))) (q (q (w 0x17c068873105c6 0xb52145c0611892 0x1840e484c30332 0x22cc4fa4199822a) (w 0x6641ca8a8f089e 0x17c06885a11876 0x220a0ccc28b00c2 0xfe4660428b8af2)) (q (w 0xa2c65f42d5898e 0x1ca21ecc4c705aa 0x1e044468cbf007e 0xfa21dc7df1036) (w 0x1df44458727092a 0x10ec2bc88170fba 0xf642318cbe807f 0x2bc0c4803f195e)))) (q (q (q (w 0x260c030805f022a 0x2a3c647403f80c2 0xa8c01f83d9872a 0x34403081991876) (w 0x7f4440403f80be 0x14a445f40618fc2 0x27d446089db0a46 0x3465ae8395151e)) (q (w 0x66639881d71655 0xfc17e805f185d 0x39c1c58a22807f 0x23cc0b183e508e6) (w 0x19d433485fb0c9a 0x12141d98081098e 0x2154422888d1066 0x15e45e8443b90fe))) (q (q (w 0x14a60408c1e8a13 0x20c443e88530e4e 0x10ec28481890af2 0x17c2d185a51892) (w 0x29ac451443b807e 0x27642694509950e 0x134e01f805f0b46 0x17e62d28a6b17e9)) (q (w 0x17e45fa88a3150d 0xa8c62482330876 0x17e601f805f0b46 0x9ee5bc827b066d) (w 0xd8219bc2d716b9 0x1384276461597ce 0xa2e145888489db 0x30ea34acc4b07f2))))) (q (q (q (q (w 0x168c151871b81a2 0xa8c1ec8c3a8ed3 0x1da4459c5a31077 0x17e401f805f0876) (w 0x6f40e783148877 0xa0e17e828306c2 0x25e22fcc5791109 0xb5433a8c4b0bf6)) (q (w 0xa041b083390516 0x39c15184c51306 0x6ec0e78b910b46 0x10ec14182fd037e) (w 0xa8a140c05f007e 0x2c1a16aca870782 0x20460f8ae70312 0x4542d28ae91956))) (q (q (w 0xce623185a310fe 0xe5453584d3089d 0x168c2d284590672 0x114c01f81150986) (w 0x32b444243398502 0xce41408463022a 0x10ee1ca844e8783 0x130c1e084590ed2)) (q (w 0x114c01f805f022a 0x20ca1e0c3390502 0x43c53883f905aa 0xb6c22c881d110a) (w 0x6ec26181cf1722 0xf0419c82fd037e 0x17c01f828108c6 0xd0464f403f822a)))) (q (q (q (w 0xa062a186da80bf 0x26dc1b08189049a 0x31ec3ef897d10aa 0x1c342e842d58466) (w 0x32941b08189049a 0x2dea19cc5970986 0x2e00881c70016 0xb5419c833d062a)) (q (w 0x13842cb828300be 0x4c438542d588de 0x21f442980810766 0x15e43ee85791896) (w 0xe2c65384c5062b 0xb5417c82d709e6 0xa0c2ca82a301ce 0x12ca16ac5970b26))) (q (q (w 0x32942a085bb0026 0xa5c5a682bd1656 0xb8405581d7067a 0x13f4270805f05ba) (w 0x10b4675433988de 0x13cc2278451156e 0xc541c58c3b0af2 0x142461d43158546)) (q (w 0xce417c8ca7062a 0x8cc141859705aa 0x164c2ca82a30986 0x16ec2a0846e85ab) (w 0xaf619e8b4d057a 0x45462482d5007d 0x320a16ac03f0b32 0x32941b08189049a)))))) (q (q (q (q (q (w 0xc5417c8ca6862b 0xa0c2cb8c7b15d2 0x164c2ca887f0986 0xb5423185991972) (w 0x209216ac03f022a 0x57c0408c8d0262 0x164c01f431582c6 0x11441d384708673)) (q (w 0xfe4625433d889a 0xce416a86948683 0xa8c617871a874f 0xbf419b43c18b2a) (w 0xe9c2ca82a30782 0xcde19c82d5007e 0xcdc1d385951075 0xb5616a803f0672))) (q (q (w 0x1f4219bc79d0c51 0x166416a433995e2 0x2ae4314403f807e 0x131c66e8b2685ab) (w 0xe9e01f81151802 0x10841f2838b13f5 0x190c2e3840d00fe 0x13340d28a050cf2)) (q (w 0x143c09a8133080e 0x23cc4a88b2108e6 0xecc26386690c9a 0x130c2ce8741164e) (w 0x153c39f872d0e72 0x1cd42cd874903fa 0x332401f873d074e 0x1cf459a803f0e9e)))) (q (q (q (w 0x118c3a7407f807e 0x24e203fc03f00fe 0xe5463a8135821e 0xbe459c8986874f) (w 0x166c2ce8915074e 0x332403f803f0466 0x24521d3c03f0e9e 0x33242cd859d14d6)) (q (w 0xfc3a7807f074e 0x16ac195856a874f 0x1ab430f8257131a 0x19bc33589510b9e) (w 0x95e28d84c70cd2 0x2454195c415143d 0x166c3a48257164e 0x1d443a2872d0e8e))) (q (q (w 0x1d3a12bc74b0e9e 0x95c3a643c18af2 0xe9c3a784630782 0x164c01f873500fe) (w 0x1fe01f874f1992 0xfc03f859f1995 0xcb40388794807f 0x21ec55987250dae)) (q (w 0x1aea03fc8870fb6 0x95e20286c50d16 0x25521d3c4050db9 0x614559872505aa) (w 0xb5644387db10f6 0x19d416e85fb1865 0x125401e84c7051e 0x1dd443381850e46))))) (q (q (q (q (w 0x13163ec8881101e 0x484038825d0f29 0x95c3f0872b0dba 0xc4223897284af) (w 0x1ae44b486f6888f 0x1b7a269c2870b3a 0x101434586b90312 0xd84269870109fb)) (q (w 0xc42269c59b0dfe 0x121409884c7116e 0x15062ce86f68a13 0x7f426983210a12) (w 0xfc37587070dfe 0x7245a444d38b36 0x2dc4170828f182e 0x174c0ae8cd101ce))) (q (q (w 0x1a4c26386750bf6 0x6142cd84c30b3a 0x14261b0824d031e 0xa3c60b86011921) (w 0x174c668810116e2 0x1a4c26386750bf6 0x131419084c3030a 0x16742cd84d30a12)) (q (w 0xf6147803c89a7 0x30b2284c78b198d 0x19a433586df0ba6 0x1ae426381890cea) (w 0x1c0c37b848512d2 0x324a2b5c6eb0e0e 0x48c3e845ab954e 0x17460b08b9f0e22)))) (q (q (q (w 0x228c2848abd00e2 0x57407382e10b56 0x1a4c26386750bf6 0x15ac2618233030a) (w 0x63c01f84d30b42 0x1684269803f0ad6 0x15ae5b88c3a82bb 0x33622d5c5790e09)) (q (w 0x32fc3948347051e 0x187e44687df16ce 0x21bc3ee803d0e4d 0x15e45b888170efa) (w 0x190e614803d9876 0x9f613e835d0c3e 0x1ca41a385530ec5 0xc84321888d1112))) (q (q (w 0x301c0c2827d06c2 0x9f62698c2f007e 0x1c1c38084fd0dfd 0xf41d3435d8dd6) (w 0xf6587824d00fe 0xc84262825705a9 0xd740c2803d06c2 0x9f41ae818f007e)) (q (w 0xf6269815d007e 0x1fe58785791619 0x190c5b8828f068d 0xf641a0415d9876) (w 0x95e61d828b0202 0x9342f985cd06c1 0x4c40fe869d1786 0x2b9c2948caa84fb))))))) (q (q (q (q (q (q (w 0x9f435c818914d6 0x1bac37f86f708b2 0x158c22642d58986 0x21521a0c10116e2) (w 0x1f3a1d3c4551812 0x20fc366883704fa 0x63c0c28341074e 0xfc2cd859d05aa)) (q (w 0x2f216ac03d08a6 0x1b6c39488550242 0x57205ec88d0fbe 0xb5401f8c07030a) (w 0xb562cd8c0682bb 0x3840f44341807e 0x148c06c89af006e 0x4045b88799089a))) (q (q (w 0x1a4c05e845517ea 0x114c26182c90b42 0x47205ecc2f030a 0x3860f480370576) (w 0x166c01e80bd0681 0x39205ec341031e 0x73c1c98185006e 0x1134170844f0822)) (q (w 0x26144af81010f32 0xde2298b0f08aa 0xfc0ae80bd06b9 0xf401f8037031e) (w 0x364070403782ba 0x1e64227844d0726 0x11544af810116e2 0x30bc2298b0f130a)))) (q (q (q (w 0x3840c7835c81c3 0xf40ae80bd006e 0x146c5884037807e 0xfc0c286e0807b) (w 0x305c5b840bd806e 0xecc48a873d0202 0x16743a08bad071e 0x1254196859b0e92)) (q (w 0x1d240fe80bd0e12 0x1d4401f86e10b36 0xdc66580370e6a 0xec40658682806f) (w 0x24bc4fb89cf08ea 0x116c22f85f311f2 0x25a40988bc30882 0x1bfc35c8541090a))) (q (q (w 0x1b8437d859b0312 0xbfc37587070e0a 0x30142a7803f006e 0xfc01b82ff0e0a) (w 0x1aac32484c6817b 0x255431486230ce2 0x1c0a070c32d092a 0x38437f85790b36)) (q (w 0x1c1405e86df0242 0xbfc37086eb0e0e 0x301201bc03f006e 0xfc05ec7050b26) (w 0x3960c280e1806e 0x215208ec593006d 0x1f7c36d827d0b2e 0xbfc0c7859510fe))))) (q (q (q (q (w 0x272c452871c82bb 0xdc0ae80e0831f 0x2044998c4a82bb 0x189c309823d00d6) (w 0xb8414781c90626 0x4045b881fd0242 0x30ec3ee887d0e4e 0x39401b85950af2)) (q (w 0x57408e80e105fe 0x1d3c2c98cc881c3 0x1c1201bc0e1006e 0x2de42b540e1807e) (w 0x167c43a8a910506 0x9ec58740e585fe 0x4045b88b910376 0xdc17f88751876))) (q (q (w 0xdc070859f01ca 0xdc2cf8c0481c3 0x95a01fc03f01c2 0x21c40808b911522) (w 0x167c15185791876 0x168c070803f05fe 0x7bc2774037806e 0x13dc11c403f839e)) (q (w 0x3960b9803681c3 0x1a4c6688459066d 0xe1c19e411d8986 0xb7414c85630156) (w 0x158c673415d821a 0x57416e82e118da 0x39408e415d821a 0x2e4c0ae81bb8b3a)))) (q (q (q (w 0x57626180370b36 0x1b1436e869f0d75 0x2c0a12bc07519a6 0x2d4c0f4800f12fe) (w 0x95c11d824d06c2 0x312c33a86170ba6 0xdc3cb82331976 0xb7414784c30d26)) (q (w 0x26ba12bc2e10392 0x2734227842d01b2 0xb744918257072a 0x5cc61d8257821a) (w 0x9ee01b815d0b42 0x147a13ec15d1875 0x185215dccbf0af2 0x19d40f486170572))) (q (q (w 0x8cc0538cbb001e 0x105c0f442b980d6 0x36e21e89cd01b6 0x5b406d82bb0571) (w 0xb8449181c91652 0x1e5c13e810d05ba 0x9ec01b85a702e6 0x115c42040db82ba)) (q (w 0x2634428415d8e02 0x9f64c486dc84f7 0x167408e810d0e5d 0xcde4c1859b006e) (w 0xda1a0c0e501b6 0x1684072834104ae 0x16c212bc3411876 0xcb42d78b0f007a)))))) (q (q (q (q (q (w 0x131c33586ad15b6 0x9f456f828b0576 0x169c15c8b60807b 0x248c22781c9072a) (w 0x125408682dd05c2 0x114c65e8ae708b2 0xdc2618797007a 0x36c1a080e504ae)) (q (w 0x36e04b8982807b 0xf601b817d0079 0x95e60981d71539 0xf213ec10d1875) (w 0x6ea01ec03702f2 0x6ee2cd803d05fe 0xf417f80e5066d 0xdc08681ba8573))) (q (q (w 0xcf427584328577 0x106451782e308a2 0x167408e891b053e 0xf407282ff0986) (w 0x1c6208ec59b0576 0xaee38e87230a3a 0x220442b851d1069 0x19a44a882bb1482)) (q (w 0xcde35b866b0d5a 0xcda1a0c0971265 0x1674349859b06be 0x1a4c2638ac1066f) (w 0xd0407284c30b3a 0xdc08e81bb007a 0x2c2c19b8cb886bb 0x130c2ce834106ba)))) (q (q (q (w 0xf417f80e5006e 0x39615c81bb023a 0xb8c0dd85630d1d 0xdc072810903ae) (w 0x2152072c03702fa 0x223439488890aae 0x39461d411d8fbe 0x11f402980a68377)) (q (w 0xe0c207899b139a 0x33ac20b8b308573 0x2ca40b682b9067a 0x1e5c2d082a304aa) (w 0x8b212ac10d1246 0x279c008422d96aa 0x169c1168731034e 0x6ec086892304aa))) (q (q (w 0xbe4261823316aa 0xf41af82fd05fe 0xf601b80e50f2e 0x6644f480d71601) (w 0x434226843d0f2e 0x39401e807e8377 0xb5c4a281b6807b 0x5f401e40e58206)) (q (w 0x1d4419403d806e 0x2e9c36c422d8db6 0xb8c18d816c84ab 0xf215cc1d70b86) (w 0x107c19e42d799c6 0xb745c8829b070e 0x312a18dc5a51522 0x43448d834107f6))))) (q (q (q (q (w 0x2834612831e866f 0x43462083370536 0xdc21e8b4100d6 0x131c33a8617007a) (w 0x32ac1fd8c40866f 0xcdc229844f072a 0x2d040b4831b06b6 0xb5c21e810d0572)) (q (w 0x168c15185a50d26 0xdc2cf817902e6 0x15ca15cc4c3007a 0x3f4542431b8466) (w 0xcde00988ee81fb 0x2cba1aec43d1681 0xafc5a94387821a 0xe9e26c84fa857f))) (q (q (w 0x2e321d8c4db07a1 0x136c25a43d1993a 0x39608480e48823 0xcda0d7c1af134d) (w 0xca42f84337802e 0xb365aa82cc8867 0xae601b817d0571 0x69a12bc01104ad)) (q (w 0xb7414d8b5701b6 0x10f419b810d05c2 0xd7206dc17d11c6 0x4340b4814b1332) (w 0xb7414d80db08af 0x22d206dc10d05c2 0x2cac02380510462 0x2a5c350853915fa)))) (q (q (q (w 0x238c086843d0986 0x3c45980a68463 0x8c225ac2330012 0x43447184b50b4a) (w 0x22d2118c2f905fa 0x2a5c171831900ca 0x52c0a3814308ae 0x5cc08684c30462)) (q (w 0xbe417e817902fa 0x36c2d1835b06be 0xb5c15c803d006e 0x2e6a01ec03d0b3e) (w 0x49c52d4065844e 0x71c4dd825681b7 0x89e670803c838f 0x35406c89cd1605))) (q (q (w 0x1fa0f4c1e9001e 0xf42c9803702fa 0x273457081ba80ff 0x113a0ddc10d0682) (w 0xaf42748a970972 0x17c17089bb038e 0x5e40b9810d05ba 0x13842c982830b2e)) (q (w 0x2b84228405f88de 0x7a417184e9089e 0x1e5c1d4805f05f2 0x1fc2cc859308de) (w 0x43401e84c30466 0x5f4113843d066e 0x217201bc03702f2 0x604487403d8a36)))))))))) (q (q (q (q (w 0x168408e405f806e 0x71e01b890e80ff 0x167439a8a630e81 0x167c19f41e98b3e) (w 0x328c0b185f311f2 0x89e038859b0af6 0x23e42cf859d19a1 0x1422118c59b0be6)) (q (w 0x25dc11382310b3e 0x6340ca8193122a 0x17e02f8c3b038e 0x21720e3cb510e95) (w 0x338402f42278b2a 0x8c607789ca80bf 0x1caa12bc59d0d25 0x122c38842b9824e))) (q (q (w 0x1c453242bd8fa2 0x1b64429872705af 0x15e440e43198e9a 0xea658986b886b7) (w 0x38222bc3fd1961 0x115c4bb44b58242 0x12e6093898088af 0x6aa262c1cd1239)) (q (w 0x74c5ae44d38536 0x1c9227bc0c909b3 0x8c6380874b0462 0x13ee0e989451631) (w 0x26451644fd8192 0x74c2b082da8a13 0x3241af826f09b2 0x1f6a28fc05f1876)))) (q (q (w 0x131a118c8410462 0x243c22c8529890a 0x14e40c68c308a73 0x225c0b28669065a) (w 0x224c48a88a50262 0x39c07289051226 0xbf426c856105c6 0x2c640fa821305fe)) (w 0x25141228b3300d6 0x147c0e9859d0492 0x17c2cf80c90b36 0xe59876))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073959),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,50180385215554181418736295569766285346),(18,109962371203209),(19,109412682498185),(26,70124486732194071539032209),(27,106115153797167),(30,8634085101539662078048),(31,124257096310953),(32,2535581007247792759327058047754287),(45,1982551),(47,117660697681967),(48,9298212957725321977899),(50,1067478468093370536),(63,7708172398804795333012040434548856),(68,7932924197847889485967),(84,927837191354318991),(85,1026919683100868776),(88,1094498417932353582),(93,117660630597718),(94,16979787800),(99,52174511276858908223245567086349860904),(100,1425454),(104,73148867541772172833128599),(109,3579078226249758760989),(110,85837127803408787347546131),(112,1771099123350428139534),(114,1135039061855576247),(126,968361341193633816),(142,7708172398804795333002694585712760),(150,117570471193471488694116358),(154,532376786109613482855321755792),(160,8117553796212875042955),(166,981886983952629915),(167,94907429095759373452927002),(174,8855401009271242760281),(199,10552519480646496935958),(204,73146875099721690002833494),(210,23757471843),(211,873790146729820294),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,299613830707999702000601530415),(216,155186539079191546771280519075977541050402),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(221,329430553924581042691515208955385422741648),(227,1080977173219885086),(229,1324087979945549830),(236,1017922379652120710),(243,1053944579802652841),(244,777499792744494537431679483933),(249,15168250022),(252,2170465435547780508135207559380998),(258,4929100957977402469016370397888576),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(266,1053944579064422538),(270,3166841946426044125748030028604974470801891354),(271,1135026960918650973),(275,139103254167648),(277,138554640253129),(278,927820696128970767),(279,8744666513181148037259),(280,708174245916458614943049252976),(282,129357461045743320324849679),(288,100067437764751),(296,986406529786888339),(298,8929151952371149299727),(299,1135040711793803357),(306,4237577169922119083631047376055497164277121058),(308,8412584596255769239727),(317,940906973449409311594649436220),(318,133053189185687),(319,8892357563211104788625),(320,356563002446351118230775742495),(321,1090003613928317097),(322,136128068075627420567365118791552516448262),(325,16242311280),(329,11289920813158069854226),(334,8965959893569615552647),(336,837769598330101906),(337,16242262243),(341,1008925627301560472),(343,1013428126947156118),(344,14020966716625669070901),(348,9297861642867312123931),(349,7342811698354348181614135569932316),(350,8043618171438351753274),(351,103916131229846),(353,138554908508345),(354,16443482301),(357,37781330205429361757511722),(358,1085489020795371696),(360,109420847483397865002721327),(362,15771828248),(363,10551947463568558104593),(371,1441187618913443865),(373,105563317280823),(385,105565532897432),(386,1441187618644942865),(394,708167596529302829295919685654),(395,851283146326794409),(396,708174850526816272957429399599),(397,1080969473349263407),(398,842269348727054478),(405,73451099005685228941992119),(410,2515266397298923014271456770277404),(411,107214665932886),(412,8265123232005697019962),(413,113259362279521),(414,8265109735504090431638),(415,777502515631768517173306130479),(416,118211392823435),(417,1135012671898730652),(418,118761685573767),(419,76169189527144577037123615),(427,309519165923762277076787503121),(428,36269877760486248263516184),(429,1597555),(430,7932942225441410891910),(433,80273610948675),(441,13087719598),(442,2434171432993476226266909538533430),(447,1135028616763613340),(451,64986515114354246910296094),(454,1837515931799576582),(455,27808651491857247890653210),(456,119310904795302),(460,113813010899079),(462,1017931177355690118),(467,36271648728982117673140258),(468,927825095786635288),(469,2842911),(472,307042076882487431396084695084),(475,36272091640008665855344691),(480,10604142622),(481,1053962173398221003),(482,113263389532298),(483,1053955576194228362),(484,1053962174002225356),(487,32342160285471891861512206),(488,594267439737468380210417491995),(492,1080988169812959382),(493,10551947481162623344671),(502,932356186829086859),(518,12470512451469814947858),(520,307042983687456028022492430370),(526,1089990970954121427),(527,1089990970819895442),(531,16107618416),(532,927841588461051958),(537,37782916774043986778587184),(538,1022435325195247754),(541,118761685901462),(544,3579082731498989117471),(547,119310837670039),(555,117661569777777),(556,123159664853081),(563,8412692696941886718105),(566,1085473625350725802),(567,139104396050625),(580,1094475876803010707),(591,9335079443522806939842),(592,8412710713539151020189),(593,3481963),(594,118761685508231),(596,9335079445721964413122),(601,9335079443521531822237),(602,17833426938439130755080206),(604,309519165923766794970267508765),(605,1135030266232520860),(606,1094495120471548054),(610,8670811988390934077609),(615,1058442130840871051),(617,7158178974346951868550),(620,1080988167665213608),(630,15369781446),(635,1080988167665156142),(636,7627077364375599745621268613234728),(637,101167352119471),(638,101167352119342),(640,131957033337000),(644,129206509232267),(648,16242286819),(654,109411771653779054783848495),(657,1089990971088363721),(658,4612203982417885093917),(659,13429734148749316948012),(660,1585335794821455960),(661,73146875104243433854066857),(669,9298244509318241878237),(672,133600864059416),(673,27505239328232134907518993),(678,132506990739505),(680,118761685434451),(683,940939013525403965817992208413),(686,134702658117778),(698,138554908508340),(699,1080959577744744497),(706,1819520227806462006),(707,13577348638134156230704),(710,13577348635934797013040),(725,10201489432),(729,15033327712),(730,14630674522),(731,16242262122),(732,1080983767000760399),(734,14351864145614343323654),(735,8265127720761850642528),(736,14499438098204019736582),(737,15167774855),(738,14315123789751604543522),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(743,3481969),(744,10552519497145680912398),(745,3547451),(746,100615380738099),(747,972895729025728659),(748,10293733599277256081474),(751,3318039),(752,2351385),(753,3449113),(755,3318043),(757,3416349),(758,264946977058585738129508089873),(759,1292601819042373720),(764,16107069552),(765,3547423),(766,14499591230488700059682),(767,14794739135668052885538),(768,11585037196439035723823),(769,3187043),(770,3579082729848245289008),(771,3186983),(774,3350823),(775,1445681871819456550),(777,3481903),(779,3547439),(780,3186995),(785,3383611),(786,32644945066125572801159182),(789,8043483046404751335483),(790,66497856824778177679360139),(791,711649014735487006),(797,3547457),(798,3285357),(799,12765583798204147130397),(800,1058448728514674830),(802,14942313105852063088706),(803,15052993570294320398402),(805,8633913992245169733770),(806,3383631),(808,3481935),(810,3187027),(812,1089951383434608754),(814,2842945),(815,3394610777814538117142),(817,3514715),(819,1080944184179867760),(824,3514721),(825,702641815480746012),(827,80273610948728),(831,58639654547857848767987850),(832,2974017),(833,282280555275775397087943393298),(834,32342381650910976496189482),(838,1053922586415644778),(839,118211594346631),(840,557139818393957665187208216715),(841,1135030266030686301),(844,3383667),(845,105565532823704),(846,32342123247851515010080785),(847,11585118278274758623261),(848,968382784086392978),(849,3449209),(850,1441187618846343197),(851,132505983885488),(852,282276323961615250046836957202),(854,3416445),(855,2434178864865468816020628893401122),(857,4612231007314788229180),(863,109411771653769707727052827),(864,4612208489316651565116),(868,101167351906343),(873,125907906986097),(882,684627416971264024),(890,9298212923638247186507),(901,2914918868503522131982),(919,8966198603594608533654),(920,8929061901822569136274),(937,4612208486017445355549),(938,27808651491856697866313753),(940,819735405792378934),(942,837749804301860922),(943,864771402066083904),(944,104576695564619044209549341),(947,927821796849270862),(949,14315123807345938333762),(951,981864992377716826),(952,1008886590141939808),(955,1292583126337929242),(957,123617277192009961460531234),(959,4612172457219889520669),(961,12765561280206010277917),(963,1135006073687965820),(968,114859759865033181557694524),(969,124256626532487),(970,32340979549718945017839630),(971,1089973376687267975),(972,118761685704839),(973,29319808829428677921341469),(975,118761685434503),(976,1441220604597854264),(985,1753270),(1032,927841585306451985),(1041,9298140900131283918875),(1052,264946977058585754074440089626),(1095,1094495120471548102),(1096,8264925050529462878257),(1097,14631485530),(1098,123159127720049),(1099,3383583),(1100,2629919),(1101,176473696845846),(1102,113813010866315),(1103,4612122915974116999197),(1104,157784281153584),(1106,1288079525166702614),(1107,10552519497145815859222),(1108,157784281120816),(1109,118761685901447),(1110,8264979067335235330075),(1111,133606435135689),(1112,3383599),(1114,133052987965608),(1116,986407080079573139),(1117,539769061058762446553242501160),(1118,2398346971400487747601),(1119,14430101706),(1121,113813078196363),(1122,118211392708743),(1123,123154966970481),(1124,1441214007528063023),(1125,8855419025868775497821),(1126,1734183115005848895502),(1127,8855139778499468304443),(1128,96722109052197495596605496),(1129,1288079525166702606),(1130,1026942225236975816),(1131,819734304602726454),(1132,1491031),(1133,11142315338119512449038),(1134,747772005199160331514836926478),(1135,1058470721632542810),(1136,282280554095039643588122443794),(1137,968374535870169230),(1138,13355924648406880313355),(1139,11806479192865622130736),(1140,1445688469694529562),(1141,127558516924591),(1142,2398346971950243561486),(1144,2892097),(1145,3383643),(1146,3579082731499056414794),(1147,2842939),(1148,3416379),(1149,2580767),(1150,3121499),(1151,1134987379708313724),(1152,139103322177693),(1153,1445681871819423758),(1154,16913186940),(1155,13825917006),(1156,100617260753046),(1157,3514655),(1158,175933739245628),(1159,15034138720),(1160,932341891634380959),(1161,14362820666),(1162,14362591262),(1163,123709622239385),(1164,12215107614),(1165,7932924192900087103622),(1167,788217356300238987),(1168,842269348257251467),(1169,14430003350),(1170,932341340804694166),(1171,16241918016),(1172,12886392896),(1173,15033876576),(1174,2398346971951317434382),(1175,3416411),(1176,9335079445721628868802),(1177,14430101646),(1178,2744607),(1179,127556637876399),(1180,7637843854910089724038),(1181,100617059385486),(1182,124258706972807),(1183,113811735830667),(1184,1134992872366907451),(1185,8929061886975671803965),(1186,1597606),(1187,132502896615590),(1188,2398328957551734079502),(1189,8265123215508995563547),(1190,1771099121151404851214),(1191,132505715417264),(1192,3383659),(1193,13892771975),(1194,94905289007684416478355482),(1195,2398328957552807952398),(1196,7084382987553988771984),(1197,1695939),(1198,4612208486566060326968),(1201,113809588076679),(1202,1445688469694595098),(1203,2398346977999235465242),(1205,16616688737389691836617105506075492358),(1206,12885614656),(1207,11142315338119445266446),(1208,2398346971951317467150),(1210,1080943079768596527),(1211,14362476560),(1212,1288072927291629590),(1213,173177443942456),(1214,1053944579064004651),(1216,309519165923766777377276010522),(1217,131955220938849),(1219,8892384605702006104240),(1221,3416427),(1222,14020088508102268911676),(1223,11843895159597141033020),(1224,1080969468987310097),(1225,118211393175694),(1226,8412728729038447247554),(1227,7084252354570109820987),(1229,8412710711340798935190),(1230,113813010899103),(1231,864770300876283968),(1232,8412728726839155589314),(1233,968389382498336903),(1234,16174129201),(1236,1089990971155439762),(1237,14020610932255106760753),(1238,113812541137055),(1240,869290945081884715),(1241,560806112327559904653583697038207839625245),(1242,5111707024243891956183860701814806),(1244,60147454136610015368790030),(1246,104576031414278396255133725),(1247,37781330205426611837419534),(1248,1292566082363932698),(1249,26296350451642499535708185),(1250,1441220604597829661),(1251,13356005721448725102666),(1252,8929206035155875692742),(1253,1288061931101593622),(1254,118211594543254),(1255,12765709902292852490266),(1256,7637843854910693818512),(1257,3579082731499056414746),(1259,132506319249577),(1261,118761685926095),(1262,932332544376094859),(1263,1090003058870198351),(1264,1418702609883824188),(1265,2398346976348290105366),(1266,118761685926023),(1268,118761685901459),(1269,130307229155533),(1270,12765709898993713274909),(1271,824256049930616982),(1272,950360688727310483),(1273,124257230577833),(1274,1080989270062866630),(1275,94904624852840169098043423),(1276,12765561280205473407007),(1277,67707778953249512037597367),(1278,1288072926217846801),(1279,118211594076231),(1280,118211594018951),(1281,972895731106177177),(1282,132506319511753),(1283,1049448126933819542),(1284,37782510941183410327478320),(1285,1441220604597854256),(1286,842273746773524627),(1287,13893165238),(1288,124259243843719),(1289,15101263965),(1290,1080977172481187894),(1291,1288059732078313497),(1292,129206509478086),(1293,129207046365389),(1294,127558517186767),(1296,157240296464398),(1298,1771099121151404851217),(1299,113812742217867),(1300,1026942225639629000),(1301,1950108670390165526),(1303,1094493471136735379),(1304,1094493471136465043),(1305,1094492920843780243),(1306,114859759342613425759461436),(1307,1008919578443644982),(1308,1080987069697146934),(1309,14430101579),(1310,100065759207481),(1311,1441187618846277661),(1313,1080992560543703119),(1314,37782916774043986845720624),(1315,4464548965583463874585),(1316,123615100291544634567647238),(1317,1441220604597829685),(1318,1441220608355999797),(1319,117269494144196338226946082),(1320,4611978784841981575194),(1321,122407096840658888262115334),(1322,8412728729037172129949),(1323,8412728726288393060509),(1324,122105197422654854925770786),(1326,792729752825897095),(1327,6899902026121131114550),(1328,226505905635416),(1329,94905289007702009469853725),(1330,1288079523287638030),(1331,7969961822627082592394),(1333,72846414689910834006073489),(1334,2398346977998698528794),(1336,873796744135131270),(1337,1080987069696835680),(1338,1008925627771322553),(1339,101167352111254),(1340,7158124910807975280774),(1341,8043748777478558138458),(1342,1008926719497068587),(1343,968391031765778567),(1344,76171219020332837369381058),(1345,837748703112060986),(1347,124259244040358),(1348,8412683688093364576450),(1349,8338896709048270700678),(1350,4612208486566060294173),(1351,15369691343),(1353,1630414672719790122),(1354,127557778923686),(1356,11806479192865622056977),(1357,824246153117778006),(1360,13892837511),(1361,927843787484307514),(1362,1080977173152276544),(1363,927828394320977935),(1364,1008919575893254240),(1365,1080969470195392576),(1366,1080987069696950302),(1367,125907906732129),(1369,8855274911783164182555),(1370,1585335794821431325),(1371,1089970077414260850),(1373,8412526042313250930856),(1375,837748702038319162),(1377,927843785403801658),(1378,927828394321518622),(1379,810742502202261534),(1380,711647913545687070),(1381,864790096045736000),(1382,601696894284332867983982583872),(1383,842260551761551502),(1384,72844938756707060769087634),(1385,1008919579114733632),(1386,927847086019059776),(1387,711647912471945246),(1388,131949449043985),(1390,8633787863964255625246),(1393,1080983763846643791),(1394,1080983771161567322),(1397,927843785403482129),(1398,1080977172750008378),(1401,9335137971074227364009),(1402,4516311994377647635237340834997019526157156358),(1403,131956429406352),(1404,7932924197847889428614),(1405,968374537145409671),(1406,968383331963191431),(1407,7969961801183921356935),(1410,981863890114265167),(1411,79172891058255),(1413,106394770266998495654314081),(1414,1090003060883603553),(1417,927825093705531409),(1418,65289927304997658451706002),(1419,127556369473702),(1420,873799495061995695),(1421,8892141388779454971934),(1422,932325396946477086),(1423,70729023428980979902275750),(1424,12765628834750780792858),(1425,131957033476281),(1426,13355929156955920621615),(1427,9298140884736309698590),(1429,6752183951195412414550),(1430,1080977170870960158),(1433,96768768655499),(1435,8929061902373466046630),(1437,129203220398110),(1438,129203220455454),(1439,128104850071694),(1441,8458230325794783856397525666996250),(1442,1139516820879220912),(1443,1135020365459718241),(1445,8892384588107202551974),(1447,37782916841612276182507549),(1450,16175112368),(1452,1094475325906346131),(1453,16242204843),(1454,131956563312806),(1455,79172891189327),(1457,101167352135855),(1458,12322780866295170981919),(1460,12765628834200420999194),(1461,13355924648408021327914),(1462,139104395591853),(1463,1058442681200779430),(1465,8892389116999019921579),(1466,68917073748281861346967709),(1467,1090003065044598898),(1468,8412557571359201657000),(1470,981870489063325789),(1471,702640714290946076),(1472,819723859510845494),(1473,1094495120471548039),(1474,1012654900665982928595003260938),(1475,1085463728873414798),(1476,896317493198766215),(1477,16242204859),(1479,968375087236792467),(1480,8412557571909225906326),(1483,86869069873182),(1484,968375087236767903),(1486,981870484633411611),(1487,10552519480646496935950),(1488,1974501),(1489,8265123242997524987979),(1490,32342160285471893740576790),(1492,8633913996085943459883),(1493,1441214007528095791),(1494,711654509138894875),(1495,6862891406993494630427),(1496,2914801762269296582678),(1497,27505239328232134907518990),(1498,133055940337760),(1499,16242180192),(1500,1630414672786972714),(1501,12483190842),(1502,16241868858),(1503,2398328957001978265617),(1504,1288055334031802385),(1505,10551947470166701629457),(1506,122408351372412926619615298),(1507,1441218405574606873),(1508,123315045737123898500644930),(1509,157240296464410),(1510,1414224295198343194),(1511,70729798237272470224945294),(1512,1089984369185931361),(1513,7708172341677700124820318760296474),(1514,16174882992),(1516,11584825526706189361181),(1517,10588723865274370416666),(1518,1950102071441309713),(1520,14020088509750865256508),(1521,139104396075184),(1522,76473450488747293545136322),(1524,1292559484488859662),(1525,131953610063959),(1526,4612231007314721120316),(1527,833262149673730190),(1528,8966176083396844109958),(1529,170157800778040553344717729201773397532706),(1531,63145348290970494991996903881989120026),(1532,8458787380978076171463203540656154),(1533,104576031414278396255363103),(1534,1135039061318140001),(1535,103916131229862),(1537,824254950418817166),(1539,16241590296),(1541,1744450650320982378149293051691014),(1542,4612122917624860860447),(1543,2914878330610391531537),(1544,819734301381173264),(1545,7158165463545855164550),(1546,104576695564622343550132250),(1548,9298140877039728304144),(1549,9298239962829606625341),(1550,8855419025868774957083),(1552,123314123386407213708361757),(1553,12215091228),(1555,37782879876059934434238478),(1556,138554706460793),(1557,8043708243427744768027),(1559,1089973376754573481),(1560,14362574876),(1562,15704342615),(1563,792372905794208187097280798734),(1564,76167713706561583562072155),(1565,1982678),(1566,117659825176744),(1567,9664618512),(1568,16241524752),(1570,6863008500583537827867),(1571,32342123274879160088256529),(1573,16242032718),(1574,14631223386),(1575,118477903405421912725274630),(1576,166029410197518),(1577,1094492919233421465),(1578,102266796187706),(1579,123315045737123898500702274),(1580,122108185952827929656680482),(1581,1080966171660509242),(1582,1022417731935420554),(1583,15771877406),(1584,8855491110951476633678),(1585,927841584031473721),(1586,9298212975316300472413),(1587,7600716159789227188321),(1588,7084252339178893434944),(1589,117660630065216),(1591,1026919682966642856),(1592,1288061931101593614),(1593,708163967980767366316370124847),(1595,1053944575439527979),(1598,777502515631912647754544775215),(1599,94905289007684416478371869),(1603,8855491099955487432747),(1604,86447494243346119557873678),(1605,16912924796),(1606,7600896314764337471503),(1610,1134986279256989775),(1611,1135039061318303868),(1612,12482723895),(1613,12483739706),(1617,83568722436119),(1620,16107880560),(1624,14362984526),(1625,1080977173219876961),(1628,837753100084912186),(1629,12987435652987310841948),(1631,1134992876058189917),(1637,16241639454),(1639,708177872398634426966338822175),(1642,747788327321254800621033611302),(1643,940910601039015841510602686524),(1645,32342160285471891861487630),(1650,1531991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577287,get4 s2577287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32413b81d31695 0x3942cd805f0b3e 0xff436a40e59876 0x7d41884165905a) (w 0xd1c43142ff848e 0x6340c488c6868f 0x1c40c0874e8a3f 0x6f60de852a8a73)) (q (w 0x20cc295c19516bd 0x15ce01b8bb48ad7 0x2a1c1ec81eb01a1 0xff462540d1943a) (w 0x15cc0ca81eb9882 0x168c1ecc2a301a2 0x173614580c901ca 0x251417e803f1631))) (q (q (w 0xa8c2e681d309b2 0x14541f345cd8b46 0x6540f5839501a2 0xdc07283d9176e) (w 0xbf461741eb8192 0x49c5a185f287b3 0x1f7439389cb0916 0xa8c2bc8b3d11be)) (q (w 0x29dc59b80e71852 0x914134835f1732 0x137c15185170b42 0x3940f581d309b2) (w 0x7ae14585cd07b2 0x217409082571301 0x95e38f87d30e86 0x12e2134c32d17b1)))) (q (q (q (w 0x1d2438487410916 0x4d439743d98e6a 0x2f0209ac59d072a 0x65431486d71216) (w 0x2acc3a5885f12aa 0x12e63ed872510f6 0x1b7412e807101c1 0x17363a88121032a)) (q (w 0x216c554832b0e5d 0x4340c0817d10be 0xf641958ac48be3 0x4d457543d98e8e) (w 0xf444aa46158d8a 0x2a9c28d88db0576 0x23e44c5861302ca 0x2a9c5cf85f30bee))) (q (q (w 0xf6430a859d026a 0x17c42cd8257032a 0x7ac2cf80c9006e 0x166c2f884b901ca) (w 0x7ac2cf80c9006e 0x6042e6413581ca 0x1f84395806110ca 0x32401b8135110e)) (q (w 0x4d60f5859f0b36 0x2c642b0826f16b9 0x5960e9894505b6 0x2ccc2b0843505c5) (w 0x59417e835f09b2 0x3940f5813503a6 0x7ae01b8bb6826b 0x624064803714e5))))) (q (q (q (q (w 0x167c15180d1031a 0x95e09a80e50b46 0x2aa434e832b1091 0x15e4430859b10ba) (w 0x216c42f86d11122 0x6240b987d30e86 0xdc09a80e5031a 0x2c6212bc2570192)) (q (w 0x2ed2137c2fd04de 0x29dc21a80991306 0x9141af8275031a 0x4d415185171276) (w 0x74c4a2826f09b2 0x10d209ac25701ca 0x594171835f1666 0x136409a81658ac2))) (q (q (w 0x95c0e9894504de 0x3442b5413581ca 0x95e44285a30546 0x23e449786ad00fd) (w 0x3840b0897d0be6 0x1b6c090825d0a72 0x6040ca87290e9e 0x95c3ef8885031a)) (q (w 0x3943d2803710c6 0x22fc4194257826a 0x18941fe82bb875e 0xcae28d825d0a72) (w 0x1f7c19581950db5 0x95c2cd859f10fe 0x3943d2803710c6 0x95e09a8885111a)))) (q (q (q (w 0x24bc356851f0239 0x1d3c46985f311f2 0x2154035835f1732 0x168449d82450fbe) (w 0x22141518b5b0b46 0x207413781d316ba 0x59412b80e5026a 0x95c0e9826f16ba)) (q (w 0x4760728135103a 0x219209ac4530aa1 0x1b420b2c7a7006e 0x31fc43e42579786) (w 0x2ed2195c7270fba 0x2a9a1afc0370302 0x20c21e8c06b1266 0x24bc4de84771476))) (q (q (w 0x214c2f9848b0246 0x1c9c43e874d0632 0x2ed40ca85791116 0xdc2d185a506be) (w 0x6345da43d981ca 0x32401b83d90973 0xd7e1af80c887b3 0x1aa228bc5730191)) (q (w 0x27b42d7856f0ae2 0x1684429848b01ba 0x24bc356832b04d2 0x5842f985eb11f2) (w 0x1f743a6832d0242 0x15e444587030e4e 0x145c0c9819507a2 0x39421e82c906be)))))) (q (q (q (q (q (w 0xdc25c83d90192 0xaec23b435f8192 0x29942f9892f0ec2 0x21fc42a8b7d0246) (w 0xaee39485a30b4a 0x24bc356807f067d 0x4840b085f311f2 0x1d3c1e882bb0fbe)) (q (w 0x6340c081950e52 0x22343d2803710c6 0x2a0203fc0e506be 0xaee2d084970932) (w 0x1f4438882d70d89 0x2734203878285af 0xe3c3148ba30cc6 0x7f4196812714c6))) (q (q (w 0x1c7c42e88490d26 0x6040b987d302ca 0xd7e0648037021a 0x2e8c4858a6b04ad) (w 0xcb4531838f0c52 0x2124349894b03fa 0x5943a1871f10ba 0xd7c06480370fa6)) (q (w 0xecc45f8c7282cb 0x18a41c7890b075e 0xcb40f48bad0916 0x1d443a4874103fa) (w 0x1f320f4c7350e12 0x24bc3b084771476 0x1f6416b81230be6 0x1f843e882bd0e22)))) (q (q (q (w 0x182400181ca84af 0xe0d185fd11c2 0xc26b84db1649 0x8f410d82a903ba) (w 0x7f446d89f70622 0x149c31e861a8007 0x7dc1e982b50526 0x55406e85b10b5e)) (q (w 0x9a4245831102ae 0x220439186ff065a 0x1c720abc00301bb 0x55c42b884f12aa) (w 0x262c3568613173a 0x17cc2fb85eb11f2 0xf440f48257173e 0xb240b28193032a))) (q (q (w 0xd7c064854f0a7a 0x184c00141578b36 0x17cc2fb88f91316 0x4c40388bc302cb) (w 0x1d0c42e88490da2 0x55c0c681890fa6 0x166c2a782c906be 0x5920abc0c9006e)) (q (w 0x16740ab41658262 0x474072807f0b3e 0x39617e81bc80ff 0x2c6417c80650a91) (w 0x74c122894504de 0x47403f827716aa 0x199c633877080cb 0x47646e874880ff))))) (q (q (q (q (w 0x1b6c090853901c1 0x55e064897d0e52 0x55a031c06307c1 0x32444286db04ba) (w 0x7760fa830c82af 0x1f4a10dcb1f0489 0x2e743a042579586 0x1664032426f975a)) (q (w 0x7ae0f580c88553 0xad6040816507b5 0x7ae032859303d5 0x3104393825d0969) (w 0x332c0ab828b0af2 0x16dc0648aa703fa 0x165415180d115da 0x6040328195031a))) (q (q (w 0xaa4064805f03d6 0x13620abc0650b26 0x164c2cc82a301ca 0x396032859502ae) (w 0x9345a28b6d1169 0x7f46658b9d01c2 0x6541e885b7177a 0x165c0f58181031a)) (q (w 0x17c2ca85930506 0x19407285990192 0x2d145b68aba80bf 0xa0c270805f04ee) (w 0x194072859308de 0x19614d8b8e80bf 0x22e2072c1cd1665 0xc8418f4157820e)))) (q (q (q (w 0x97619487dc83d7 0xa0e17180d90e61 0x2ea154c60f06a5 0xb5e2298455089a) (w 0x5160a28a9b1235 0x3cc21081150679 0x1432d85dd081a 0x234c00e80c50b92)) (q (w 0x19d420385fb114a 0x4c426184c713a6 0xbe60838a0c822b 0xbfa17ecc690fd5) (w 0x17ec45342ff8ba6 0x45426380e70cea 0x21543ef881b0f02 0x25447141158e9e))) (q (q (w 0xd7e02b889c867b 0x1aca1e8c085170d 0xf6624283d38652 0x912072c27301c9) (w 0x2fca0e6c273039a 0x3644f843e1949a 0x10f40a4814481b3 0xd442ea830e828b)) (q (w 0x294222ac6390c52 0xa3c300446f83fa 0x74404f864a8933 0x29fc20f89a2896b) (w 0x2c8c16f441f8012 0x12e6543856509e2 0x2cca26bc8c307cd 0xdb422544db849a))))))) (q (q (q (q (q (q (w 0x91c2bb451786e2 0x3ec183451f849a 0x69c0d58c1305c6 0x65a293c1b9036a) (w 0x174c188453982b2 0x232412d89028aa3 0x13b627689f48ad7 0x27a453381ad150d)) (q (w 0x13a41714573872a 0x16de226844f0ac6 0x26822e6c9f3185d 0x26822eac36f0772) (w 0xe221ddc36f0776 0x17762348875103a 0x17c645f83d50791 0x1e52214c4290f7d))) (q (q (w 0x1e243d48075064e 0x1ec438787bd0d86 0x183e0828a308c13 0x6d60d381b516b9) (w 0x2a2230ac3331319 0x1f8230dc88f0a2e 0x1c443ec87db0c2a 0x10bc21b85668c2b)) (q (w 0x50c0a38666886f 0x21b440a83888c3f 0x1f7c4be8a508c4b 0x934125857d111a) (w 0x189e29d854909d2 0x18c447984751899 0xbac313851f06aa 0x1822313c47f0592)))) (q (q (q (w 0x16dc274824d0496 0x166c2c9853b0a92 0x3352304c44f0b3e 0x18c445888f308ea) (w 0x32417281c906aa 0x147c49d82dd05c6 0x11fc31386090852 0x101c227859f0b36)) (q (w 0x10bc25f83850ac6 0x322214c593089a 0x7f4494851f9276 0x1fe419683b3071e) (w 0x1fac38987f10fce 0x164c23f84290f8e 0x1544f5859f0b36 0x10642178151097e))) (q (q (w 0x6040b48167089a 0x164c0ba817b02fe 0xe3a0a8c11f0b3e 0x1b141d981fd0652) (w 0x1b2c36a86cf0dba 0x93412380c904b2 0x5a62be87bc82cf 0x8b643f822d0f29)) (q (w 0x1ef436180750f29 0x8b6116857d0f62 0x10a6611832d1915 0x1ca2304c2eb0f55) (w 0x21fc44688851302 0x1c3c4c087be8c4f 0x215a31ec7c50f7a 0x190e44088351642))))) (q (q (q (q (w 0x49c064816708dd 0x29e43af868d11fe 0x29ec3ae81a90ce6 0x11be0b581050216) (w 0x19263ac857d0ced 0x113c0b68419005a 0x166c2c9846f089a 0x2bfc48d446f8b3e)) (q (w 0x11ba337c10d145e 0x11fc337817f0302 0x23a2237c17502a2 0x164126835503ea) (w 0x27ac1ee83d50a92 0x25941aa466f9282 0x10dc599828f049a 0x10bc22584e709d2))) (q (q (w 0x2e8429d866f097e 0x19be2c989410b36 0x152402b822f041d 0x324116824d02ce) (w 0x164c23f89410cde 0x167c64d859f0b36 0xae615c8856845f 0xb1c02c828f03b9)) (q (w 0x38c1ee83d503bb 0x772071c00f097e 0xe0c21c83c300d2 0x2cfc136801101c6) (w 0x7761ea83c281c7 0xa24114822100b1 0x14642a481ef01c6 0x18cc31186ad0b62)))) (q (q (q (w 0x25741a885690c62 0x77423f89410572 0x8bc64d8ba10a76 0x164c1a1859b147a) (w 0x91a071c3030b3e 0x8b403480c90452 0x7d402c816707ba 0x25040ee847f0622)) (q (w 0x31340938c2280b3 0xd44318862300b2 0xd5c3ed40599282 0x1f6436287e10e22) (w 0x28f407180590fa2 0x164c086816b1252 0x5ec0bf859f0b36 0x5a463e40598302))) (q (q (w 0x18c4458862311b6 0x1a664d8941069a 0x1a4126854912e9 0x1c4a071c929147a) (w 0xd543e387eb0f06 0x1844458892f0c62 0xb940e4831b0476 0x16dc16e82e30a76)) (q (w 0x12fc1c289eb01c6 0x10bc2b1806b0162 0x11340b6891f080e 0x167c2cd847f00b2) (w 0x5ec2c9837f02fe 0x25ec18840598302 0x38e13d884e8163 0x1620eec3fd0d71)))))) (q (q (q (q (q (w 0x38a02cc46f02a2 0x24bc32180e388ea 0x5d402c41518d5a 0x8a62748a6680b3) (w 0x65c07f80f90c91 0x934214822c845f 0xb141618b9d06c2 0x29c42b381e9086e)) (q (w 0x166c018844909ce 0x13ca0f4c59f0b26 0x8ba116c44b0abe 0x2e8429d80c903d2) (w 0x20d20f4c5930b36 0x257403487510102 0xa1c4948a3d1282 0x167c064847f03d2))) (q (q (w 0x15d40dc80f90ad2 0x139c21b84490ace 0x29c42cd8ba10a76 0x326c12680310b26) (w 0x10dc25f89eb0a92 0x8b40188a7109ce 0x164c5d0853b0452 0x1a62cd859f00b2)) (q (w 0x113420c879f0c91 0x29405a8b4a8373 0x6e401880690c96 0x8a42cf8059045a) (w 0x166c2c98ba10a76 0x25044ae8c8a80d3 0x2d0c61141b9947a 0x71c0c78b9d0be6)))) (q (q (q (w 0x6e44948195192e 0x15a416282c30aea 0x29c407c8567086e 0x1064275844d01ce) (w 0x192c5338345034e 0x1642c9859b08fe 0x189a0dcc0690b3e 0x24645ce863d0afa)) (q (w 0x164c23f81b90192 0x6e603480590b36 0x137432b81e10bfd 0x103450582b1042e) (w 0x71e1a885af084a 0xc4406581a30c86 0x1ab40a88631061e 0x17cc44b88f9125e))) (q (q (w 0x250448c8b9d173e 0x166c2cf8c9b0a9e 0xa422741a38b26 0x65405281e9805a) (w 0x6e403581a31252 0x167c23f843d1936 0x20b2034c06900b2 0x7f444b884f07b6)) (q (w 0x6e61a98a510c62 0x1fe410bc51b169d 0x1c4c3f587f10fce 0x2c8439142298fe6) (w 0xc4419687190e3a 0x63c2f988f9125e 0x85c3a5422d973a 0x1d0439e87490e12))))) (q (q (q (q (w 0x68406581c6842f 0x25041888151061e 0x225c31886ad11f2 0x2e745cf81a18be6) (w 0xeac644422f842e 0x1baa13dc2b90c86 0x19940c885fb142e 0x7d40b342c38d8a)) (q (w 0x23e431883111416 0x30420b3c5f3112e 0x3243378c6313fa 0x11fc0b38b9f154e) (w 0x2e742cf814d0b36 0x5362c989411232 0xb160fa8691097d 0x28f458a80b1085e))) (q (q (w 0x24645ce814d0322 0x3c2cf85931282 0x88413b820e829b 0x12fc4f586910a92) (w 0x3c0c98b15085e 0x24a40a68c8a841f 0x167c2cd8593041e 0x1ab43188790829b)) (q (w 0x24645cf85f3112e 0x2cca107c5931282 0x2a4227827709d2 0x1c0c981950222) (w 0x83c13d40a9801e 0x53403580a91252 0x2e8429d859f08fe 0x16464d859b0b26)))) (q (q (q (w 0x3042054c0690b3e 0x18cc1a88c6300e6 0x39c226840702a2 0x25045ce8167031e) (w 0x101c0a88632829b 0x64451e8b1506a2 0x10f44a081a3029a 0x85c5ce859f0b26)) (q (w 0x11d4315414d8b36 0x38a0a8c92f02a2 0x18a431186630d56 0x1cc35d40e38622) (w 0x2e7c071832d0e32 0x1a440fa81510be6 0x2c54203842f097e 0x5344948193032a))) (q (q (w 0x3c2cf859308fe 0x5362cd8217173a 0x64c0a884071629 0x68c5cf89290be6) (w 0x85c5ce814d00d6 0x166c2c9847f087a 0x5362c98c8b001e 0x101c21782c501c5)) (q (w 0x1d8409182c281c7 0x1f8438887db07fa 0x1ea43e887cd0fb2 0x1a4054814d0e6a) (w 0x1642cf859b0b26 0x1d9c5d2876e80d3 0x39c087862f0d1a 0x158c1a282e28153)))))))) (q (q (q (q (q (q (q (w 0x10f4054844d1656 0x1cda0a6ca2f0b36 0x17c31d86ab146a 0x2c84196866511e6) (w 0x1d24384874f175a 0x5462cd87410e7a 0x17cc35689410f21 0x213a0b3c8970c62)) (q (w 0x2e7406481fd01ba 0xf44236819681bb 0x17ac47c86ad01ba 0x63c11685f303ea) (w 0x16dc073810102a2 0xb242cd85930a9e 0x215a06ec53d029a 0x1d444408835174a))) (q (q (w 0x14ec2db80dd01ce 0x1a42c9859b1742 0x113206ec47f00b2 0x6840c780e701c6) (w 0x10f44a0822f00d6 0x167c2c9854f08fe 0x38e2cd8217173a 0x164c071805f0451)) (q (w 0x38e23f814d0b36 0x113406485631211 0x197c2fd80e7199e 0xae432183b30cca) (w 0x1d44440883510ae 0x166c23f80dd01c6 0x376034859300b2 0x167c39a8bcb0b6d)))) (q (q (q (w 0x1f5c2cd85930a76 0x17c3e340e38b3e 0x17ec35580e30c2a 0x48c4de866511e6) (w 0x1f443e687d90e22 0x11fc03480dd0e6a 0x164c02c859f0b36 0x3761158a5480d3)) (q (w 0x15f443f40e39742 0x5460988474829b 0x1b720c9c18b1929 0x64c44341a180e6) (w 0x1f5c06e4193906a 0x22941d5815081bb 0x295c36986248347 0x99c17a8432841f))) (q (q (w 0x1b2c41987e70de6 0x99210bcc61105e 0x1fc443f887b0652 0x1ab4318877510ce) (w 0x17cc44b83690766 0x68e45281a30cbe 0x1b5c36383291319 0x17ec35589fd0daa)) (q (w 0x101c0a8866511e6 0x4c40d180e7089a 0x83c1cf82170b72 0x6340c3818b165a) (w 0x38c25784ab08fe 0x164c2cd805900d2 0x166c2c980e30326 0x62c541405980d2))))) (q (q (q (q (w 0x1643e680dd0fb6 0x167c2cd859300d2 0xca4523883280b3 0x11fc41387e70de6) (w 0x2c2c495406980b2 0x37650586390ce2 0x3741a8824d131d 0x3764948329147a)) (q (w 0x1bfc071c329148d 0x64e42e87f110fe 0x164c06e810d0b6d 0x166c23f8ba10a76) (w 0x12ec0b9816f02e2 0x239a06ec59300b2 0xca431886ab1356 0x83e0fe82ca8347))) (q (q (w 0x5c410bcb4710c9 0x164c02c84bb01ba 0x8a608085b681bb 0xf643328bdd0db5) (w 0x24a448c813113f2 0x68a116c3b31256 0x4c417489fd112e 0x1ef43f8887f0daa)) (q (w 0x2122116c22d0e92 0x8a4483822d160a 0x166c23f8ba10a76 0x16406e819b0b26) (w 0x3b402f87b08337 0x209c39e86f3136a 0x164c06e80590b3e 0x2e8c3aa8742845b)))) (q (q (q (w 0x8be3db885d0df2 0x9961d989f91231 0x1d2436a813113f9 0x19a42fd88f304ca) (w 0x31341178cbb0cea 0x66c0c2822d00be 0x16406e84bb08fe 0x1b820cdc59b0b26)) (q (w 0x1d0c39b874f01c6 0x164c0cd8216845b 0xb3c3e1419b80b2 0x23cc49483d90346) (w 0x4c45d28b211256 0x5360a687bc8347 0x166c48c8c4d0346 0x16406e847f120e))) (q (q (w 0x8a423f822c8347 0x166c2c98ba10a76 0x1fac07186f6842f 0x39c5d2884910aa) (w 0x8a42cd85b70326 0x14ec114847f00d2 0x85c2cd85931742 0x1a602c80dd0346)) (q (w 0x32425b82790d4d 0x17ec22683db085e 0x27e432f866501ce 0x220441a88570766) (w 0x66c0c480690ea2 0x12ec2cd847f01ba 0x2bda034c59300b2 0x1a425d80dd82e2)))))) (q (q (q (q (q (w 0x2382071c0590b26 0x98415382cf0186 0xd44452830f03c2 0x18ec2fd85d31416) (w 0x4c41948cd70d6a 0x20a441788250fce 0x23f44c641938e7a 0x2e8c3a1832913f2)) (q (w 0x1fb442f884910ba 0x18ec3d087f28337 0x2e944fc8665059e 0xecc1fc874b0f7e) (w 0x198c22a41a395c6 0x2e944fc832901ce 0xfe43a587f30262 0x290c0d18ae30766))) (q (q (w 0x66c2c9854f0326 0x1a423f80e30b36 0xfe444340e380b2 0x85e5fe88648347) (w 0x1a42c9805901c6 0x8a6659882681c7 0x143403589b10191 0x128c36888d307b6)) (q (w 0x199433083fd0bf6 0x2e8c3a1851b13f2 0x8b642f884910ba 0x8a41168cb30975) (w 0x12ec2cd847f02e6 0x1a407182170b26 0x1642034c59300b2 0x45433682f50d46)))) (q (q (q (w 0x117421282c9098e 0x4ac2038683162a 0x153c21e8b2108e6 0xfcc1f783b30faa) (w 0x5c439a853b09ea 0x1f6425d83fb0d8a 0x1643e987d10f9a 0x166c2c987d708fe)) (q (w 0x38e2cf80690dd6 0x23cc3348cb9098d 0x60c3ae803b01c6 0x1f4c3e683fb0d8a) (w 0x12ec034859f08fe 0x23d2071c59300b2 0xecc4f284071972 0x166c23f87cd0fb2))) (q (q (w 0x28bc64d41158b3e 0x454071412b8b3e 0xfec362812b0306 0x1f443e687c70976) (w 0x167c2c980590fa6 0x62455f40e380d2 0x1f4c3e684bb01c6 0x167c2c9806900b2)) (q (w 0x1a43e987cd18b6 0x2f4a02cc59f00b2 0x18cc034c8f30d5a 0x30ac05887a10c62) (w 0x20cc3798a5505ea 0x1f9c23584690652 0x20b441a882b104a 0x2c82058c47f104e))))) (q (q (q (q (w 0x38e318812711e6 0x1b4208ac4c900b1 0x109434183f702e2 0x2c8423985af0266) (w 0x18c431988f30d5a 0xca4166824d1416 0x219442c87ed0796 0xecc08a84bb096e)) (q (w 0x10c42a7847f087a 0x164c2cd80590162 0x4ac26488488257 0x132442e412b80b2) (w 0x4ae02c812b0b36 0x27f406482790d8d 0x282c389873714c6 0x1fe2099cbad049a))) (q (q (w 0x174c099872b147e 0x2c84332863b0bf6 0x1b3a099c24d175a 0x6e44fe80c904f2) (w 0x1fac5ce832902ce 0x85e126874110ae 0x27f406482790da9 0x1fc419481670372)) (q (w 0x2eb409987491102 0xb3452a824d042e 0x4ce23f84691742 0x1994126863b1415) (w 0x2e8c3a189f9059a 0x2194424885d0fda 0x2c423f812b0266 0x2c62c9859b00b2)))) (q (q (q (w 0x45425d817114e5 0x2192095c0b10b26 0x2c409581150336 0x2c62cd859308fe) (w 0xecc093832d071d 0x4ce0c284708257 0x164c08a81730975 0x17c0b441678162)) (q (w 0x2f74332416990fe 0x6244fc81310da2 0x209c42e8ba30e86 0x11fc08a84bb1092) (w 0x59c058859b0b26 0x209450487e68163 0x5bc2384115906a 0x59e25b837d0976))) (q (q (w 0x22320c2c4310986 0xc2c286841105e6 0x23cc4a883550c86 0x19a419283230c76) (w 0x114c26386050cea 0x1fe41d987851102 0x1620cdc88110ae 0x6162c980b1030a)) (q (w 0x1aba0dcca091555 0x1de443584250a42 0x26345f085b103c2 0x85e19482b10f42) (w 0x1fcc4c6851b0d7d 0xecc23981b9042e 0x23cc33a863b1642 0x19ac356866912a2))))))) (q (q (q (q (q (q (w 0x2fec39b41b9898e 0x23cc50587eb0fe2 0x131c33a86690c76 0x114c12681150b36) (w 0x93408a819b0b26 0x166c23f853d059a 0x130c25b83cb08a6 0x164c05880590862)) (q (w 0x64c41a4115830a 0x27e41ec87368327 0x19a447983b30372 0x3140e3419b898e) (w 0x22940a883290622 0x1d243ba87f10262 0x174c47986ad0336 0x19a4335863b0bf6))) (q (q (w 0x68c57184c70cea 0x10f40c281150326 0x166c2c9854f08fe 0x456058805908a6) (w 0x12dc1be81330975 0x10c42c980b10986 0x59a058c11500b2 0x164c02c84310992)) (q (w 0x1d8432e8354822b 0x1f7c375871105ea 0x4ce3eb846b14aa 0x11c44fd8101140d) (w 0x1ea41aa82e5075a 0x19d42038c990c76 0x4cc3e984c711ea 0x14ec16683ad049a)))) (q (q (q (w 0x1f5c218845308fe 0x1f643e883b300b2 0x1f843e387cd0b36 0x45405887350b26) (w 0x23f43b041338b3e 0x1f843ec87110c2a 0x6161fc87d282cf 0x4cc3ed816716ea)) (q (w 0x11fc3e381150e6a 0x1f442c987d700b2 0x167c05887cd0b36 0x1f7c02f8c5480b3) (w 0x16605880590b3e 0x5c009810d0151 0x2a42be87588153 0x248c3e584b70bba))) (q (q (w 0x4c00b83790a2e 0x167c02c800d06f6 0x16623f85930b36 0x303a054c1fd0255) (w 0x226a058c1fd0652 0x303a08ac2e701da 0xfe4213413383fa 0x64e572884882cf)) (q (w 0x66e4c688fd1641 0x27da0d1c5510d69 0x2b743a541b985a6 0xf601e885e838f) (w 0x147210bc05f1255 0xc9c1c742298a36 0x9e4124422d824e 0x98617785c4845f))))) (q (q (q (q (w 0x11520b3c167120d 0x1fca132c4c70ce2 0x2c64064427b919e 0xb0e09185ec8573) (w 0x1f0c162c123142d 0xb1e38287290e9e 0x26e2166c1d514b9 0xb9e226844f080e)) (q (w 0x6163e681850fb5 0x7561cd81d509e5 0x21d201ec03d10c9 0x83421a42e98afa) (w 0xc2e0408cda8607 0xd0e38983cf0fe1 0x22221a2c3b305cd 0x1f0a1a6c57d0b02))) (q (q (w 0xd5e1a687c10af2 0xd8652a8b750a45 0xb8c57d81070351 0xd1e1a3874e86ff) (w 0xb8c172828f12cd 0x2ada1c2c1d314ee 0x49c3ca438f83da 0xe7e39387dd1286)) (q (w 0x1c421d5c0331711 0x1f443e687d9079e 0xf0e47b8782875b 0xf3e0af88a5175d) (w 0x15ca1e8c07302c5 0xccc2d743d583d2 0xb4c167896687bb 0x10962cc888a8823)))) (q (q (q (w 0x191a1b0c49d06c1 0x1e82214c45d08c2 0xae2218c8d31132 0x2f3a15cc2e5049a) (w 0x1f72219c0c903a6 0x10e642984378b4a 0xccc236c4251285 0xae41a8446f8e4e)) (q (w 0x175a15cc3531756 0x91432c837f020e 0xd343e088191666 0x1e8c12a823a8957) (w 0xd343e081c903a6 0x49c2d08852895f 0x1f740d8830f10fa 0xb8c50682e5051e))) (q (q (w 0x196449681c905c2 0x25c0b5809d0f46 0x1df440b806b0142 0x18c4311834d0f82) (w 0x964393846f06a6 0x2443d18c4102ea 0x17c3fa89330142 0x5ae61d834d0f82)) (q (w 0x11be27785110a89 0x5ac0f881ed16ee 0x1f0461d810d05c2 0x5fc25744bb869a) (w 0x12ec183416b82d6 0xb8c0bf82e1056e 0xd5431888b102d6 0x4340bd870305ea)))))) (q (q (q (q (q (w 0x1f0461d805f0fea 0x2aea0b5c889069a 0x11bc34d82b709fe 0x74c5cc817b05c6) (w 0x99c12c88830192 0x43402f87f510e2 0x93461d834d0f82 0x12be2a5888288df)) (q (w 0x5ac237817f0db1 0x222c1c9893082d7 0xccc080846b055e 0x20644388727032e) (w 0x1f0461d805f0fea 0x72a237c16b069a 0x182c34d8b7903b6 0x7242e382e105c6))) (q (q (w 0x58411d8239008a 0x3a407588971162 0xd545df863101ce 0xa8a0edc07104b2) (w 0x2de40f689f3098a 0x74c53b82e30d36 0x12fe03589488977 0x2ccc104824d1276)) (q (w 0x39c08781070cb2 0x76c06481d30976 0x205c438870305ea 0x17c3fa88890efa) (w 0x1d341a687c11876 0x140458b41db82d6 0xbec1808ab704da 0x20640e98a770956)))) (q (q (q (w 0xabc1c9846b0f3e 0x30ec1a687c10202 0x225c2d283188957 0x1e8c12c83530c62) (w 0x76c0c3846f0956 0x1f0402f87f51882 0x11520edc16b069a 0x48441889fd1216)) (q (w 0xabc3938943072a 0x17c3fa81870202 0x1d341a687c11876 0x86a157c7dd02d6) (w 0x74c2ca83198d36 0x934064888b1632 0x18c41aa83050f42 0xbd43ee8819112e))) (q (q (w 0x1f0402f87f50e06 0x2fba237c889069a 0x3c4e68307014a 0x1cc414182b70012) (w 0x12ae0e98a7705c6 0x236c262c5a110f9 0xc1442986311162 0x1e8c03882591786)) (q (w 0x1f740b5874d0956 0x17c3fa870305ea 0x22241a687c11876 0x264a255cc4108de) (w 0x20c40358853077e 0xf440b188a50cb2 0x12ac073810f020e 0x76c3ee82af08de))))) (q (q (q (q (w 0xd343e08c3b1882 0x6440edc16b0e9a 0x93412d84ae855f 0x13a4418808112ae) (w 0xbd40b5874d072a 0x222461d805f0fea 0x1f040e987a30392 0x188c195446f869a)) (q (w 0x271400786310d42 0x2dc45f888b015a 0xf5c299852f0e4e 0x220c2a4818b07be) (w 0x5ac3a6824d04b6 0x222402f87f505ea 0x1f040e987a303ae 0x76c40c89a1069a))) (q (q (w 0x113c234802510e2 0xabc61d870308de 0x2044998830815b 0x2b44ab832b80d6) (w 0x1c0c17a816b0e9a 0x30ec02f87f5055e 0x74c3d181c91112 0x20c2056c34d0f82)) (q (w 0xf7e035808107d6 0x62c024831f1285 0x250a024c321016e 0x124027831f0316) (w 0x2f541a880250642 0x225c0fa88830c62 0x58c466824d04b6 0xb6432c83df12ae)))) (q (q (q (w 0x11bc05680e7020e 0x7240e981d70f46 0xbd40b5874d03b6 0x17c3fa82af0e06) (w 0x22241a687c11876 0xd444e2846c804b 0x48421c40498e4e 0x18c444b816114ca)) (q (w 0x5ac3a687270092 0x1f0402f87f505ea 0x76c0c58889069a 0x1ac056c2af0e06) (w 0x66414b837e83af 0xa8c320820d086a 0x9e41358b5d156e 0x324601893b0492))) (q (q (w 0x940eb80ad0656 0x16c1a687c11032 0x76c0b5874d1876 0xdc12d87f4804b) (w 0x94430834d0f82 0x8406080f2815b 0x5ae0b1823b02c2 0x17620ccc06b1265)) (q (w 0x2041f2816b079a 0x19341c583951062 0x18c422788971162 0x163c38183550202) (w 0x205c437888908c6 0x1fd402d884308a6 0x1d341a687c1006e 0x18a01bc02510c2))))))))) (q (q (q (q (q (q (q (q (w 0x17c3fa40638a6e 0x19620b5c34d0f82 0x2c320ebc10f020e 0x6f20edc26d04d6) (w 0xbd44a441bd83da 0x39c080874d0e06 0x30ec0b58a771732 0x93449d806b1112)) (q (w 0xd343e081d3048a 0x4344a4874c855f 0x5ac1a687c101ce 0xadc0ed8ab685b3) (w 0xb9416c82e303da 0x914035824d055e 0x30ec01288611276 0x76e1a687c103a6))) (q (q (w 0x222a157c221071d 0xca41c7c1590966 0x33406a81f31286 0x1f7439882a3061a) (w 0x80c10382250446 0x7d40b5881910e2 0x74c171828f03b6 0x220a111c34d0f82)) (q (w 0xe5441883f90a8e 0x7c415189370a26 0x188c1118ab713e6 0x30ec01288610c62) (w 0xb8417182b7055e 0x76c1a687c103a6 0x222c57989de8447 0x1f741ca87a11062)))) (q (q (q (w 0xc040f884bb126e 0xd24012886110e2 0xb8417282231876 0x5ac1a687c103a6) (w 0x3540f9838e855f 0x250c15187a1019a 0x81c11287dd0e62 0xc841578ab70406)) (q (w 0x2064438822306a2 0xadc17281db02d6 0x1f040e982e105c6 0x9e436c40cd869a) (w 0x252426c883100e6 0xa8c126899305ea 0x15c3a68703037a 0x144104820d1666))) (q (q (w 0x39c0eb810d0202 0x22240e981db019a 0x5ac1a687c11876 0x1c45f4816280a3) (w 0x1c0078112819b 0x6f62cb885281ab 0xd343e0827d0e99 0x7ce0ef823683b7)) (q (w 0xda103c05b1085 0x94430846108ba 0x1e8a106c0510f46 0x81c0ed80510656) (w 0x75c04389328447 0x75e1a687c1040e 0x896231845d06e9 0xb6408b82b314b1))))) (q (q (q (q (w 0x1df42c282f5178e 0x178c02887a302d6 0xfbc11286310bea 0x39c0b1889707e6) (w 0x75c418822303b6 0x10f43e081010e06 0xd340128861040e 0x222a13ec86f102e)) (q (w 0x2f140dec481037a 0x894263827d0c8a 0x75c41883f307de 0x94430881710de) (w 0x81c0808703087a 0x225c334834d0f82 0x76c073822302c6 0x2f140de864683af))) (q (q (w 0x1c0c10684c70806 0xd343e088170202 0x172c0ad802510c2 0x25340ef82ad0366) (w 0x33410c877d177e 0x21bc0b588bd04b2 0x1c40b188970cd2 0x1443d181d70db2)) (q (w 0xffc61d81db01ce 0x9443081d70db2 0x840ef896a819b 0x8ec11c80c1008a) (w 0x17ec30b816302c2 0x24cc42141d7855a 0x21bc2e285bd01e2 0x8da0edc77d102e)))) (q (q (q (w 0xd343e082190d92 0x81e06680510f46 0xd54106c2f31111 0x7aa10cc16b0c76) (w 0xb9411e835103ea 0xa6c50682dd0392 0x21c0b08659023e 0x1e8c0b5806b011a)) (q (w 0xd343e080cd00a2 0x88e4998c3a83d7 0x1e8c12c86d903d6 0x30ea0f5c16b00a2) (w 0x234c32c885304a2 0x88c035808d010e 0x1b6406681eb0fba 0x5ac02887a304b2))) (q (q (w 0xcbc21287dc83d7 0x8f2112c16b0646 0x2042e380450396 0x17ec4bc80c10c2e) (w 0x60c02442378c0e 0x293c11b80eb0e06 0x21bc1a8822514b2 0x2f441a6877d102e)) (q (w 0x5ac129802510c2 0x1443d185fb12f2 0x2f2435940499062 0x15245ea8be4844b) (w 0x206443882251116 0x94430881710de 0x3ac57a423782d6 0x1884210823705ee)))))) (q (q (q (q (q (w 0x29642e585fd0c8a 0x1f043be881710de 0x94c12680cd069a 0x30402887a3049e) (w 0x8de0b5834b05ca 0x12411b82ef1111 0x5ac30b85fb12f2 0xfcc02887a30102)) (q (w 0x94430883107de 0x2adc3228c588093 0x14cc1c484ff0842 0x15245ea854b0a6a) (w 0x22241f0888b046f 0x21c40248675098e 0x1df440b886f1032 0xfcc02887a302d6))) (q (q (w 0x94430883107de 0x21c411b4049849a 0x1df440b886f1032 0x93402887a302d6) (w 0xbbc2b884f8846f 0x2f245e285cb0cfa 0x21bc44482371116 0x94430877d102e)) (q (w 0x1e8c12782530a7a 0x9f6263816b00a2 0x18d431c86a30ce2 0x20c41f783f30092) (w 0x9f2024c02510c2 0x17d444b86a30cd2 0x1e8c040804902c2 0x20c41f783f300a2)))) (q (q (q (w 0xcd2024c02510c2 0x172c33d8c2105a2 0xab42d4802510c2 0xd541a981d70d12) (w 0x1df402887a302d6 0x5aa13ec86f102e 0x2e443ee420d841a 0xb94106827d064a)) (q (w 0x1f04438835506a6 0x204066816b069a 0x4da106c0510f46 0x17943238c210902) (w 0x8402280050b92 0x8ec11c88db0182 0x225c458897902c2 0x14d443e820d0c62))) (q (q (w 0x1df440b886f0a5a 0x1e8c040802510c2 0x1722002c51900a2 0x8e40608021008a) (w 0x22c44bc81610476 0x10da022c081112e 0x214c02286311416 0x144458bc9090a)) (q (w 0x5ac3be881710de 0xfbc1f980510f46 0x12401288611062 0x12145058438800b) (w 0x8360b5802510c2 0xb7413f82970ab9 0x8e62dd85990a92 0xc8411c820d1115))))) (q (q (q (q (w 0x21c41aa835305ca 0x3340b5834d0f82 0x2f240de420d88fe 0x83431880450c8e) (w 0x1df440b886f000a 0xfcc02887a317a2 0x94430883107de 0x75c1aa40058092)) (q (w 0x131c30286750c76 0x20c40408049000a 0x21843be881710de 0x1443d1816b004a) (w 0x4b45298438800b 0x76c2e281b302be 0x1ac03d80770432 0xb9415681d7040e))) (q (q (w 0x17ec0f5860506aa 0x131c33a863b0c2e 0x21843be881710de 0x1443d1816b004a) (w 0x8e44454049800a 0x214c20f84851272 0x1c0c23383d70772 0x22fc1ca82f5089e)) (q (w 0x20644388c3b1112 0x94430834d0f82 0x11fc00280cd00a2 0xd54172874d0092) (w 0x1ee0b583530642 0x72454385150545 0x1e8c19588bf0476 0x18c44588c3b00a2)))) (q (q (q (w 0x1ee3a6800500f6 0x12144458be3130d 0x218461d825110a6 0x23432c80cd004a) (w 0x96411186d9010e 0x14024807b049a 0x1d3402887a302d6 0x114c066843a800b)) (q (w 0x126002805b1086 0x222422f845b006d 0x1443d1802510c2 0x214c2428344806f) (w 0x14c41c4887d081e 0x218440c88710a6e 0x1ee066844d004a 0x172c5c8825d0449))) (q (q (w 0x21c455b82a505f6 0x1f043be881710de 0x5ac0128861069a 0x1ec2a44087819a) (w 0x1d3402488310102 0x93422783930f46 0x114c0668051006e 0x1ee002805b1086)) (q (w 0x73c27f83010069 0x103c15a8852806b 0x2e4443e83890fba 0xbec5f185490a66) (w 0x21c40438ab71116 0x124418874d1032 0x113422f824f04a6 0x114c066844f0726))))))) (q (q (q (q (q (q (w 0x1c0c01a805b1086 0x94430888908c6 0x1443d182590db2 0x1401b824d02d6) (w 0x222a01ac34d0f82 0x93401a807b16da 0x2a32002c005006e 0x1c0c0b78727092a)) (q (w 0x2224231858f0b12 0x140b5802510c2 0x95412c839e806b 0x1c0c0bb816f0db2) (w 0x1664429888908c6 0x16542cb839510fa 0xd44458c3b089e 0x5ac012886108a6))) (q (q (w 0x1406680510f46 0x1c9c0b88bd0806b 0x166442987dd01b6 0x11342cb8395080e) (w 0x3340128861089e 0xde61d8005006a 0x1c0c39382f5113d 0xe545e8817702e2)) (q (w 0x218461d8889089e 0x14066816b004a 0xde01b888b006a 0xbd412c81b10989) (w 0x5bc0b887030db2 0x1acc42984950e4e 0x1df440b832907b2 0x1e8c0b5802510c2)))) (q (q (q (w 0x2224002834d00a2 0x6ec5e840498fba 0x1e6c393817102de 0x1f040b5802510c2) (w 0x1ee3ee8051069a 0x20c41f983ef046d 0x3340128861139a 0x214c1518a0500f6)) (q (w 0x12444585950b2e 0x11c2043c005006a 0x1b64043842d02ee 0x214c502807b04b2) (w 0x222c2ca85970546 0x1e8c0b580250092 0x1401b803500a2 0x12543598888806b))) (q (q (w 0x5ac01288610666 0x2a841a08526806f 0x255c0e48a0d17a2 0x218440c888905ea) (w 0x5bc3818349004a 0x96409e88e300d6 0xdc39381710db2 0x1f0401a85991116)) (q (w 0x1e8c0668005069a 0x1661d816b00a2 0x7a01ac1e3074d 0x7244ab401f83e6) (w 0x1c0c1c882f5006f 0x2864233842d0712 0xe5421d82a300d6 0x20c40688933139a))))) (q (q (q (q (w 0x21c44448c3b07f2 0x5ac01288611032 0x1444180ad019a 0xd4a002c0510f46) (w 0x9631d835503ae 0x12631d8617186d 0x11ca028c3331755 0x74c279407b890a)) (q (w 0x2b618e816c810f 0x2002066ca3d0c11 0x5c00c40db8a2e 0x1ddc46940198026) (w 0x284c66d413d8262 0x63c1e787d082d7 0x6ee222815e831f 0x1eca0dec1d30191))) (q (q (w 0x2ee05d81d780be 0x11da0edc3390759 0x9041f541e3890e 0x7ce46887ea83d7) (w 0x2fc0af85e1022d 0x78a05fc40d018a 0x98c13040c5824e 0x45e1a9835104be)) (q (w 0x199a0f1c59f0515 0x1c8a103c107021e 0x1f42106c8810916 0x166c61d41f383e6) (w 0x214409887da8433 0x24ac086890e8447 0x8de2038478844b 0x2aa11cc0931265)))) (q (q (q (w 0x73412280ab84da 0x217a11dc209052a 0x2c9c3a1415d82ba 0x25e449a8b648483) (w 0x9761fd897684ab 0x219441380a90e3d 0x1a4c3e9884910ba 0x9864ad87fc8153)) (q (w 0x225c09181bb13d9 0x18c43a781bb91e6 0x10ac357427d8af6 0x5541ee82b1049e) (w 0x2c642f486ab0192 0x1e0440e81230376 0x160c3a787c310e6 0xb94245857b0afe))) (q (q (w 0xccc1a981e1049a 0x15ec13e87f7138a 0x16e2cd805a82ab 0x596098816502c1) (w 0xd629f83a50069 0x6ee2bd8ce50fbd 0x2844d685090cfd 0x5442aa8be084fb)) (q (w 0x23e449786ad061e 0x121446981310be6 0x9fe1ca84d682a3 0xe5420c810708a1) (w 0xae015829c8517 0x44a14ac09d02d9 0x24e214ec41b082a 0x11942ee42af944e)))))) (q (q (q (q (q (w 0x4ae245812a8567 0xaea168c15b0629 0x1c15742bb8936 0xe5425c89cc855f) (w 0xe098800285b3 0x1c412c88a102c1 0x93448880c885bb 0x2a2c2e1893285e7)) (q (w 0xc36093871e8603 0xc5623c855916d5 0x1ca442a876110fd 0xb0c43f431d911a) (w 0x1ca436d885516fa 0x164c43842c3911a 0x6860d087508657 0x89a19ac0750dad))) (q (q (w 0xbf41a1422783fa 0xbf63f587ed0fce 0x220442b82b50fc1 0x1f7a19cc8350ea2) (w 0x1f321a1c6eb05ea 0xd1639e88250262 0x2e7a1a4c13116d1 0x27ba1a5cb9d1382)) (q (w 0x13c0a9435583ca 0x22041d9813c82a7 0x20d43a888570fc2 0x2400780a486eb) (w 0xe4637a8856871f 0x241c0a684850615 0x241a185cc4d1916 0xca408a439f87f2)))) (q (q (q (w 0xe9e5158688874b 0xeb6374857d0e09 0x3ac0b082850049 0xcbc2fd82d10102) (w 0x121429486b30cea 0x1f243ea86eb1972 0xa163e887cd0eb6 0x1d821e6c4851069)) (q (w 0x1f821e7c9c50cba 0xf664a087110666 0x11e023815302b1 0x2aa0a9c3cd1049) (w 0x96436740ab84e6 0xf761948a44879b 0x9e05b8183004d 0x131a1efc25b0191))) (q (q (w 0xbd43a743e198ae 0xe8c10e43ff8dc2 0x173c2c6834e843b 0xe8e35a86b10c76) (w 0x10720d1c1a30b61 0x265421788d5117e 0x103602c83568807 0x106e0918bad0e21)) (q (w 0x12c439087170951 0x2e7420d87d0883b 0x107e2bf80ba8837 0x108638c83270fcd) (w 0x1ed2212c1fd1059 0x2684291442b988a 0xfac0298572886f 0x131a21cc8ab117e))))) (q (q (q (q (w 0x19a41a98351043a 0x17cc44b85eb0c62 0x167402c421d864e 0x11762cf8004888b) (w 0x17c361845f8b02 0x152428c877e88c3 0x66c06486d704ee 0x4ac196812703fa)) (q (w 0x122c1d984610d8a 0x1b6c2c589c488c3 0x18ec35585af0d8e 0x49c590866511e6) (w 0x118436383330916 0xa7c067890888c3 0xc9c47486a4819f 0x1fdc175835088cb))) (q (q (w 0x11a64f0831085d7 0x249a236c5790fed 0x4c423c446f8b3e 0x12be08482948957) (w 0x12ce12c80710049 0x1c636b80710e95 0x229225cc59f1715 0x12d225dc7a11132)) (q (w 0x7c45ae44b5800e 0x25943d044c589de 0x15e407582f68993 0x17f447085c70c42) (w 0x6ce06182a70366 0xca42de81170f85 0x45e3d687570f72 0x3c417bc9330175)))) (q (q (q (w 0x1ec43188117822e 0x1ac039806f0c46 0x8040d989bf061e 0x1d5c3dc83290612) (w 0x97e12f82630f5a 0x1ac036806f022d 0x18c44fe81610f62 0xc4431486231216)) (q (w 0x1b6194830904be 0x176c149857f01e5 0x171c2e082f10c3a 0x1bc06182a70366) (w 0x225c3118161061e 0x2944318820103f6 0x1ee4194806d06a6 0xbda036c7ad0eae))) (q (q (w 0x5843d8806b11b2 0xc24318889713fa 0x1bc036835080df 0x153c1ab406d8652) (w 0x11e42ce87b480df 0x1f0c2c585ad0a0a 0x1bc00282930196 0xa9c13185c50c32)) (q (w 0xc3c505835103f6 0x24bc35686310622 0x57c2f9889711f2 0xca43dc875700da) (w 0x2f6c208815e80db 0x19da036c32900da 0x12065c10b020a 0x6ce2c081178b3a)))))))) (q (q (q (q (q (w 0x20e2048c0911265 0x97e3ef887f12fa 0x1604131c59b0009 0x1fdc19382ea85ef) (w 0xfec36d817d02ee 0xecc06286650c76 0x31342be82f710fe 0x1e82062c2c90366)) (q (w 0x1fdc0668cbb11e2 0x1ca40b9816f02e2 0x15f41648833018a 0x164c10f8c8b1266) (w 0xb243d98581000a 0x1f7a062c57d0366 0x3162be80c508be 0x18c4319812717f1))) (q (q (w 0x167c4e283330fbe 0x1fdc0668c2316fa 0x24ac0c0817b02ea 0x142c98c8b018a) (w 0xb240d98c4d0b02 0x3162be82f710fe 0x1604175c5930009 0x32c51986768823)) (q (w 0x280226bc09d012e 0x1406285c30abe 0x137616487b30b02 0x2df43ef80e30f41) (w 0x167c3fb80cd1846 0x24ac0c0817b02ea 0x31426b883307f6 0x21fc3d98581000a)))) (q (q (q (w 0x6cc626857d05ee 0x38e16484111916 0xe2c1f2864d14c1 0xb9c20c845308a2) (w 0x24ac0658677043e 0x38c36d817f0106 0x20cc1d9806b09ba 0x160400280c509ae)) (q (w 0x15f417b887f0f66 0xb2420881b3189a 0x32e2be874f018b 0x322c626813100d9) (w 0x1416485930b3a 0x9dc36d87f70b02 0x3142be874f04f2 0x24a4143828081c7))) (q (q (w 0x16746458c4d041e 0xb24064897d0b26 0x934062874f0612 0x160400284d110fe) (w 0x134443f80e30afa 0x38e2be8581000a 0x1b6c2ce85431899 0x25f20d9c929050e)) (q (w 0xb2c0d9420f8b36 0xb242c98c8b041e 0x1d3c1848581000a 0x32412680c50afa) (w 0xe540f58a868367 0x2f6c1948c8a83d7 0x7ac41989fd0b26 0x1fdc2ce8c4d0262))))) (q (q (q (w 0x6cc13c82770db6 0x1416487b301c6 0x3142be874f0b02 0x6ce1948bda81c7) (w 0xb0c1fd818d1255 0x27f40d989290b36 0x4c42c080050db6 0x3142be874f189a)) (q (w 0xc720f5c2c91916 0x91a0c4c57d0312 0x229403582d3179a 0x19942fd85d311a6) (w 0x1604002859b0312 0xb24626813101c6 0x626062857d0e9e 0x229416982cf0991))) (w 0x6243fb83290366 0x1d3c626813103d6 0xb2464580c50afa 0x6262c080050b26)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,492781045625923436016862688577876807376910),(2,1982578),(5,1026919682631073959),(8,1026919682631073931),(10,1026919682631073939),(12,107212048482320),(15,50180385222982426264936842372453842978),(18,8782530966338704686193726175043598),(19,60150553536432805996773516),(21,1094477526070321287),(26,7464223873909382364845528995692578),(27,6161505285384316510222),(30,9298240005718076661856),(31,124257096310953),(32,2535581007247792759327058047754287),(34,1022662088029662530512739385375),(35,36558191914900458220800452084559372427),(36,130872972157190267312922638),(40,11806479219254303776797),(44,1094496220117393614),(45,1925207),(47,1581239),(48,9298212957725321977899),(49,8892321548159524642955),(50,968376736571383955),(52,8458787380978076171463203540525082),(54,450647957179637375412287520785),(55,1491059),(56,8855148803294063091727),(61,12765709902292852555850),(63,8855446074956612452486),(67,124258102993071),(68,7932924197847889485967),(72,118211392823441),(84,5111746643766496111482519551737903),(85,8892357563211104788655),(86,6899870504772298784910),(88,37782879822009044203593745),(93,14362820694),(94,16979787800),(95,56162195234510953839389655133675798553),(98,1302583),(99,52174511276858908223245567086349860904),(100,1425454),(101,450590),(102,105565331324985),(103,1094475326510293139),(104,1090003066387357903),(106,963857191877664907),(108,116010826260627),(109,14497112150),(110,1080987069696958621),(112,1771099123350428139534),(113,132503029899319),(114,1085468127255666827),(126,968361341193633816),(138,2398346975798534291481),(139,1794162),(142,747786512751789650465547075598),(149,37782879876059936313393181),(150,117570471193471488694116358),(153,32341680553021941620269073),(154,118207567044691),(158,3357676757270472679438),(160,8117553796212875042955),(162,8080642278820653785222),(166,15704965226),(167,94907429095759373452927002),(168,309519770017737200168606097422),(169,9298140911124588765262),(170,7084261361771176714269),(171,986407080079843475),(174,8855446079355061403737),(178,282282671080314557490545287182),(179,131955221250145),(180,15705055338),(181,557138303620693416452764680206),(194,1080987069697179706),(196,8892312524459340161079),(199,10552519497145680912406),(201,1080987070502649946),(204,14430101519),(205,309519165923766794971609792538),(208,9297870661063897899023),(209,37782916774041237999403034),(210,23757471843),(211,873790146729820294),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,299613830707999702000601530415),(216,155186539079191546771280519075977541050402),(217,10588994084000791715866),(218,8855455075558797426822),(219,873793445264703622),(220,777458686794466667999950790679),(221,712762),(222,12282290222),(227,8855491084563197567006),(229,1324087979945549830),(230,1085468127255675049),(234,124259243778183),(235,1753281),(236,1017922379652120710),(237,4746638510286148794877766455779342),(238,684626315781464088),(241,16107659376),(243,1053944579802652841),(244,118761685377159),(249,96722109214379864847237176),(252,2170465435547780508135207559380998),(258,4929100957977402469016370397888576),(259,8855405529915917942896),(262,9298212941231439978587),(264,1053937981860438154),(265,1053944578930204810),(266,1053944579064422538),(267,15033966688),(268,1925334),(269,8633913992795529773222),(270,47688082829932397457944366957449158682),(271,1135026960918650973),(273,8855419042361449373723),(274,123155973857376),(275,9335061360394082050091),(276,896306371543924372040243961903),(277,138554640253129),(278,27808651491859996669722653),(279,1085463728604979342),(280,708174245916458614943049252976),(282,129357461045743320324849679),(283,1558361475654434842),(284,118211392954513),(285,596756014607177867081553330315),(288,9298167939323516395550),(296,986406529786888339),(298,2914918868504595914774),(299,1008919578711826490),(302,117657408643151),(303,4746544413541805826861177466486810),(304,1597518),(305,1925234),(306,3712052368799887024581642130251802),(308,11585118260681968443421),(311,981871590654828571),(317,8855301932278463569979),(318,8670902060383414247575),(319,14430101643),(321,8929174493463661822102),(322,296760455348854359558339797077963468824607),(325,1094492920844050579),(329,11289920813158069854226),(330,932332544376094855),(334,73450324165839400142561414),(336,837769598330101906),(337,16242262243),(340,2398346971951317467174),(341,1008925627301560472),(343,932353986195079307),(344,14020966716625669070901),(345,1013429227600052344),(346,282282671080404632232341659679),(348,11806790006114720686140),(349,8892357587952935329986),(350,8043618171438351753274),(351,103916131229846),(354,10551947467966604615705),(355,86444911428943329501315163),(358,96768768483463),(360,86446239810705904330072086),(362,15771828248),(363,63475689917244338323857497),(364,601711402648727007073022558358),(366,2398346971400487780369),(371,534855082268526168386226962446),(372,1876023),(373,2072690),(377,932338592024764462),(380,968376736504135827),(382,4746638510286148821899364622655502),(383,130872714015405558066536474),(384,1017931727178743982),(385,71032767692543465094471831),(386,1441187618644942865),(389,5111746641952664552067480120713242),(390,8264843959346414444571),(394,60154584807748857885839356254906302490),(395,851283146326794409),(396,579413973687921528972961431704),(397,1080969473349263407),(405,16980418674),(410,8855085735304879267855),(411,107214665932886),(412,41875428490876228158385511652596826159),(413,113259362279521),(414,7932924206644854997131),(415,777502515631768517173306130479),(416,118211392823435),(417,837753097937174585),(418,8043708259925788049435),(419,76170591614823062465085490),(420,104576031409769848825667615),(421,65892212823396703455666190),(422,1982519),(426,100617193595030),(427,1982646),(428,36269877760486248263516184),(429,1597555),(430,7932942225441410891910),(431,13892935819),(432,73148424815414103248486557),(433,80273610948675),(441,13087719598),(442,5111746641952664570115418902642702),(447,532372856547274895651708911754),(450,55314813283370765346365466),(451,64986515114354246910296094),(454,1837515931799576582),(455,927828394523099279),(456,9298212975317508284491),(460,113813010899079),(462,1017931177355690118),(463,113261912399969),(465,115154648939325402485588016),(466,37781330205429360616488985),(467,1634856696474230806),(468,927825095786635288),(469,109413756493959),(470,12215058456),(472,307042076882487431396084695084),(475,36272091640008665855344691),(477,71032804631086303169601739),(480,10604142622),(481,11621863147636018077725),(482,113263389532298),(483,1053955576194228362),(484,1053962174002225356),(486,8043428983966091583535),(487,309517351944683001578791362589),(488,1288072926217814033),(489,4612231007314788229179),(490,7969961827574884720778),(492,1135009371148263485),(493,10551947481162623344671),(494,4612172457769041354800),(495,95665095450673),(496,1010265462141132823407404638274),(502,932356186829086859),(511,711652308370792478),(513,599231896087872331613451387074),(518,995415378846400694),(525,8043618172539943247899),(526,1139534415615557660),(527,14362820723),(528,7600923335263932358715),(530,8634004010904221769771),(531,16107618416),(532,123314123386405014953541657),(533,8043618185727237677083),(536,37782289463144991978414094),(537,8634008573885799317550),(538,1022435325195247754),(539,599231896087858823013391212738),(540,972895730905170114),(541,118761685901462),(544,3579082731498989117471),(546,133605495595214),(547,119310837670039),(554,129361814882671981649944602),(555,117661569777777),(556,123159664853081),(558,1532018),(559,1531959),(560,356564514194065579107261063184),(562,2398342472749400956954),(563,8412692696941886718105),(564,37783211921946417352228890),(566,12885844032),(567,12886433856),(580,1094475876803010707),(588,11585361481450796834863),(591,9335079443522806939842),(592,8412710713539151020189),(593,3481963),(594,118761685508231),(596,9335079445721964413122),(597,12765556771658043711519),(599,932345738851205255),(601,1072086299601892661338254336017),(602,8634008573885799587975),(604,1859771),(605,37782289463144991978414102),(606,1094495120471548054),(607,5276061569846257901590),(610,131956563452070),(615,1058442130840871051),(617,7158178974346951868550),(620,1080988167665213608),(621,96218408640561),(630,131956563714246),(635,1080988167665156142),(637,101167352119471),(638,101167352119342),(655,100616723611694),(657,1089990971088363721),(658,4612203982417885093917),(659,58639986625279972223303814),(660,1585335794821455960),(661,1013416027084431439),(668,4462605538603796465946735408185484),(672,133600864059416),(678,132506990739505),(683,940939013525403965817992208413),(693,4169256925423617753102),(697,7969961827574884679814),(698,138554908508340),(699,1080959577744744497),(707,13577348638134156230704),(725,10201489432),(729,15033327712),(730,14630674522),(734,14351864145614343323654),(735,8265127720761850642528),(736,14499438098204019736582),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(742,1089995367121346729),(743,3481969),(744,10552519497145680912398),(745,3547451),(746,68917073739274662092333259),(751,3318039),(753,3449113),(755,3318043),(759,1292601819042373720),(760,1053963823471059151),(764,16107069552),(765,3547423),(768,11585037196439035723823),(769,3187043),(770,3579082729848245289008),(771,3186983),(774,3350823),(775,1094493471136538771),(777,3481903),(779,3547439),(781,73450656243293413999018188),(783,8855279415932480438384),(785,3383611),(790,66497856824778177679360139),(791,711649014735487006),(797,3547457),(799,12765583798204147130397),(800,1058448728514674830),(802,14942313105852063088706),(803,15052993570294320398402),(805,8633913992245169733770),(806,3383631),(808,3481935),(810,3187027),(817,3514715),(824,3514721),(827,80273610948728),(832,2974017),(833,282280555275775397087943393298),(834,32342381650910976496189482),(839,118211594346631),(841,1135030266030686301),(844,3383667),(845,105565532823704),(847,11585118278274758623261),(848,968382784086392978),(850,1441187618846343197),(854,3416445),(857,4612231007314788229180),(864,4612208489316651565116),(882,684627416971264024),(901,2914918868503522131982),(920,8929061901822569136274),(937,4612208486017445355549),(940,819735405792378934),(942,837749804301860922),(943,864771402066083904),(944,104576695564619044209549341),(949,14315123807345938333762),(951,981864992377716826),(952,1008886590141939808),(957,123617277192009961460531234),(959,4612172457219889520669),(961,12765561280206010277917),(963,1135006073687965820),(969,124256626532487),(970,32340979549718945017839630),(971,1089973376687267975),(972,118761685704839),(973,29319808829428677921341469),(975,118761685434503),(976,1441220604597854264),(985,1753270),(1032,927841585306451985),(1041,9298140900131283918875),(1095,1094495120471548102),(1097,14631485530),(1098,123159127720049),(1099,3383583),(1106,1288079525166702614),(1107,10552519497145815859222),(1108,157784281120816),(1110,8264979067335235330075),(1111,133606435135689),(1112,3383599),(1117,539769061058762446553242501160),(1119,14430101706),(1122,118211392708743),(1123,123154966970481),(1124,1441214007528063023),(1125,8855419025868775497821),(1129,1288079525166702606),(1131,819734304602726454),(1132,1491031),(1136,282280554095039643588122443794),(1137,968374535870169230),(1138,13355924648406880313355),(1141,127558516924591),(1142,2398346971950243561486),(1145,3383643),(1147,2842939),(1148,3416379),(1149,2580767),(1151,1134987379708313724),(1152,139103322177693),(1154,16913186940),(1155,13825917006),(1156,100617260753046),(1158,175933739245628),(1159,15034138720),(1161,14362820666),(1162,14362591262),(1163,123709622239385),(1165,7932924192900087103622),(1167,788217356300238987),(1168,842269348257251467),(1169,14430003350),(1170,932341340804694166),(1171,16241918016),(1172,12886392896),(1173,15033876576),(1174,2398346971951317434382),(1175,3416411),(1177,14430101646),(1179,127556637876399),(1180,7637843854910089724038),(1181,100617059385486),(1182,124258706972807),(1183,113811735830667),(1186,1597606),(1187,132502896615590),(1188,2398328957551734079502),(1191,132505715417264),(1192,3383659),(1193,13892771975),(1196,7084382987553988771984),(1197,1695939),(1198,4612208486566060326968),(1201,113809588076679),(1206,12885614656),(1207,11142315338119445266446),(1208,2398346971951317467150),(1211,14362476560),(1212,1288072927291629590),(1214,1053944579064004651),(1219,8892384605702006104240),(1221,3416427),(1222,14020088508102268911676),(1224,1080969468987310097),(1225,118211393175694),(1226,8412728729038447247554),(1227,7084252354570109820987),(1229,8412710711340798935190),(1230,113813010899103),(1231,864770300876283968),(1232,8412728726839155589314),(1234,16174129201),(1236,1089990971155439762),(1241,560806112327559904653583697038207839625245),(1248,1292566082363932698),(1249,26296350451642499535708185),(1251,13356005721448725102666),(1252,8929206035155875692742),(1253,1288061931101593622),(1254,118211594543254),(1255,12765709902292852490266),(1256,7637843854910693818512),(1259,132506319249577),(1261,118761685926095),(1262,932332544376094859),(1265,2398346976348290105366),(1268,118761685901459),(1275,94904624852840169098043423),(1276,12765561280205473407007),(1277,67707778953249512037597367),(1279,118211594076231),(1280,118211594018951),(1281,972895731106177177),(1282,132506319511753),(1284,37782510941183410327478320),(1285,1441220604597854256),(1286,842273746773524627),(1287,13893165238),(1288,124259243843719),(1289,15101263965),(1290,1080977172481187894),(1292,129206509478086),(1293,129207046365389),(1294,127558517186767),(1296,157240296464398),(1298,1771099121151404851217),(1299,113812742217867),(1300,1026942225639629000),(1303,1094493471136735379),(1307,1008919578443644982),(1308,1080987069697146934),(1310,100065759207481),(1311,1441187618846277661),(1316,123615100291544634567647238),(1317,1441220604597829685),(1318,1441220608355999797),(1319,117269494144196338226946082),(1320,4611978784841981575194),(1322,8412728729037172129949),(1324,122105197422654854925770786),(1327,6899902026121131114550),(1328,226505905635416),(1330,1288079523287638030),(1334,2398346977998698528794),(1336,873796744135131270),(1337,1080987069696835680),(1338,1008925627771322553),(1339,101167352111254),(1342,1008926719497068587),(1347,124259244040358),(1349,8338896709048270700678),(1350,4612208486566060294173),(1351,15369691343),(1353,1630414672719790122),(1354,127557778923686),(1356,11806479192865622056977),(1360,13892837511),(1361,927843787484307514),(1362,1080977173152276544),(1363,927828394320977935),(1366,1080987069696950302),(1367,125907906732129),(1370,1585335794821431325),(1375,837748702038319162),(1379,810742502202261534),(1380,711647913545687070),(1381,864790096045736000),(1382,601696894284332867983982583872),(1383,842260551761551502),(1384,72844938756707060769087634),(1385,1008919579114733632),(1386,927847086019059776),(1387,711647912471945246),(1388,131949449043985),(1403,131956429406352),(1404,7932924197847889428614),(1405,968374537145409671),(1406,968383331963191431),(1411,79172891058255),(1417,927825093705531409),(1421,8892141388779454971934),(1422,932325396946477086),(1427,9298140884736309698590),(1429,6752183951195412414550),(1433,96768768655499),(1437,129203220398110),(1438,129203220455454),(1443,1135020365459718241),(1445,8892384588107202551974),(1450,16175112368),(1452,1094475325906346131),(1455,79172891189327),(1457,101167352135855),(1458,12322780866295170981919),(1461,13355924648408021327914),(1463,1058442681200779430),(1465,8892389116999019921579),(1468,8412557571359201657000),(1470,981870489063325789),(1471,702640714290946076),(1472,819723859510845494),(1473,1094495120471548039),(1474,1012654900665982928595003260938),(1475,1085463728873414798),(1477,16242204859),(1483,86869069873182),(1484,968375087236767903),(1488,1974501),(1490,32342160285471893740576790),(1492,8633913996085943459883),(1493,1441214007528095791),(1496,2914801762269296582678),(1497,27505239328232134907518990),(1500,1630414672786972714),(1501,12483190842),(1503,2398328957001978265617),(1506,122408351372412926619615298),(1508,123315045737123898500644930),(1513,7708172341677700124820318760296474),(1516,11584825526706189361181),(1525,131953610063959),(1526,4612231007314721120316),(1528,8966176083396844109958),(1531,63145348290970494991996903881989120026),(1535,103916131229862),(1539,16241590296),(1541,1744450650320982378149293051691014),(1542,4612122917624860860447),(1543,2914878330610391531537),(1546,104576695564622343550132250),(1548,9298140877039728304144),(1549,9298239962829606625341),(1550,8855419025868774957083),(1552,123314123386407213708361757),(1553,12215091228),(1555,37782879876059934434238478),(1557,8043708243427744768027),(1560,14362574876),(1562,15704342615),(1564,76167713706561583562072155),(1565,1982678),(1566,117659825176744),(1567,9664618512),(1571,32342123274879160088256529),(1573,16242032718),(1574,14631223386),(1575,118477903405421912725274630),(1576,166029410197518),(1577,1094492919233421465),(1582,1022417731935420554),(1583,15771877406),(1586,9298212975316300472413),(1589,117660630065216),(1591,1026919682966642856),(1592,1288061931101593614),(1595,1053944575439527979),(1598,777502515631912647754544775215),(1603,8855491099955487432747),(1605,16912924796),(1606,7600896314764337471503),(1613,12483739706),(1617,83568722436119),(1620,16107880560),(1624,14362984526),(1631,1134992876058189917),(1645,32342160285471891861487630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca40c6830b1255 0x166c43f897d0256 0x4c41848581000a 0x3143a780c9189a) (w 0xb24645857d1066 0x4c40d988d283d7 0x7ac2be87f70e9e 0x32404085931916)) (q (w 0x160400288330312 0x15f43a782c9189a 0x166c4c34189818a 0xb242c080050f66) (w 0x142ce818901c6 0x22bc51440e38b02 0xe541f384390be2 0x3b4452418980b2))) (q (q (w 0x6b408289cc81db 0x157c22841eb8abe 0x25c0f5420f89ce 0x24ca0f5c933013a) (w 0x164c43242778142 0x1b3c23086ba8503 0xc40568796850f 0x74c043839d005a)) (q (w 0x6b404d864a8063 0xb2e2cf83568587 0x1f0a167c3fb10c5 0x2cc08c42d38196) (w 0xbc01486408167 0x46647d8c70805f 0x283217bc2b71211 0x1cc218430b83a6)))) (q (q (q (w 0xf9e02f846e863b 0x9143c981f10409 0x8160e9805f09f6 0x104602f859b124d) (w 0x84c0db80f70d35 0x17c49340f780be 0xa2c4b687e8836f 0x6dc04f80990ebe)) (q (w 0x1c4a230c05f0f1a 0x1fe43f58047184e 0x3542c9859d088a 0x445ff82c105f6) (w 0x294599826d0b3e 0x1f9c3f78737071e 0x2b32237c05f0052 0x158410244c980be))) (q (q (w 0x11bc48482b70156 0x10443f887ef03e2 0x74c0db84c908c2 0xbf20f8c05f0f1a) (w 0x11142ce80470996 0xbec48480d5088e 0x4414c8bff0582 0x394599826d0b3e)) (q (w 0x7c449b802d014a 0xe3c39b84110fde 0x1e340e981b70992 0x2aa052c05f08c2) (w 0x3965b184fb0532 0x6dc3c687ef014a 0x11843f3899100be 0x1f9a052c05f0d8e))))) (q (q (q (q (w 0xeac53883fd06be 0x7bc0f6893716c6 0x1f943f9828d06aa 0x92449d82210d8e) (w 0x17c3c681d3014a 0x264c4ce811283e3 0x44e02b800f000e 0x17c47184450a71)) (q (w 0x154025811318d6 0xbec3fb82c117fe 0xa6448487ef01ca 0x8840f882731596) (w 0x74c05282491276 0x12e02f878d036e 0x1fdc025837f18d5 0x7c41398acb0532))) (q (q (w 0x29449d82490442 0x6dc3c681d30fca 0x1cc3f3404b80be 0x1fdc02f8c6a814b) (w 0xe5405241f180be 0x7bc08689370e6e 0x1ac124805f06aa 0x1cc39b40a583a6)) (q (w 0xdfc089810d0fce 0x2b2c14c8c531212 0x92411081f1014a 0x1b1c025806b1276) (w 0x17c3c681d30fca 0xe9c5b5404b836e 0x16744c987eb0fce 0x1f1c49d81f500ae)))) (q (q (q (w 0x10d42cf8737010a 0x39c20887f1021a 0x74c26284cd1212 0x2b2c0db829916c6) (w 0x1e3413c826b04e2 0x1fdc635804b00be 0x167c07b405780be 0xa7c484841109f6)) (q (w 0x91459981b70ebe 0x15c16681d30fca 0x12e02f878d0096 0x1bf43788a1b1341) (w 0x311c35c40578de6 0x2a8446280c90dc2 0x1bb437586e5096a 0x1bfc02f859f0516))) (q (q (w 0x1ba2052c6f70de6 0x16ac00280a50afa 0x268445f83bd0772 0x1bf437886f30e0a) (w 0x15e4002405780ae 0x44e38280a58b3e 0x1c140dbc579022d 0x8160c586b883e3)) (q (w 0x7f40958c0f0dbe 0xca416a86ff00ae 0x1b840398c268443 0x6340c086b90dbe) (w 0x18ec486426b832a 0x11dc28c86650a92 0xca4245877f024e 0xc7417280e484e3)))))) (q (q (q (q (q (w 0x1b84102813100da 0x32413886df02ea 0x169c13586ed0442 0x1bdc1d981130dd6) (w 0xb5437f805703e2 0x1b637e80bd0e0e 0x1dfc36f818b03b9 0x1c1c03687010a36)) (q (w 0x7c437b83b3017a 0xb5437f81130dd6 0x18ec15c405780ae 0x1b62c585ad0d6a) (w 0x10e205ec0570995 0x223c0c44113872a 0x7c415d89c883e3 0x7c6265844b085e))) (q (q (w 0xe4c4ca8189180d 0x15c37e84cb03e2 0xa3c5b141f18de2 0xc2c3cc86e4840b) (w 0x15c374810d1242 0xe5c589422188be 0x50c25286e484d7 0x27a4053427380ae)) (q (w 0xa3621e81e91656 0xa34374860f0699 0x3f4057827302da 0x1b92110c0570442) (w 0x9cc0b6822103d2 0x1ae2110c0fd00ae 0x2c4a110c22102fe 0x117c3744273812e)))) (q (q (q (w 0x5fc35c827306ba 0x7c43808221000e 0x8862c98706800f 0x186a139c0c50dd1) (w 0x9fe13f8059092e 0x18c44798a130f05 0x1bdc36f8267147e 0x52409d86b9080e)) (q (w 0x434471817f089a 0x1c37586ed04e6 0x1e02b81f10e02 0x1c04180970751) (w 0x29a003c1f10e02 0x1bc40f483d502fe 0x7a6119800700ae 0x3240bf89250751))) (q (q (w 0x3f40f8870103d2 0x1c07e816d000e 0x35c13586e483d3 0x7c4380844f089a) (w 0x7a4003805701fa 0x302a003c17f0d72 0xc4400e80430522 0x272c63882690087)) (q (w 0xd8426540fd8242 0x225c31180fd0dbe 0x1c1c19482b90c62 0x1bc437e86ef0dc6) (w 0x7c43808057087a 0x1ba400386e10dda 0x240207ec0050b02 0x10c18741e980ae))))) (q (q (q (q (w 0x225c31189cb18e2 0xc9c09082b90c62 0x1ba407e81e90dbe 0x1bc437786e30b02) (w 0x1bb40f88701087a 0x1bac00280070dc2 0x22940d982208087 0x1bdc37480e70262)) (q (w 0x3f65c187990f3e 0x136428d84d10dfd 0x173c12681ef0a7e 0x74c37286371666) (w 0xca41d68a2f0572 0x13d438086ed0de2 0xe4c4ca80588367 0xeb40e98937152a))) (q (q (w 0x3f437886fd0366 0x1b84375804303e2 0x2f402b86ed000e 0x9fc2b980588367) (w 0x1c1c0f4c4ad0936 0x1bc437e80bd0366 0x1b84375804301fa 0x6ce02b86ed000e)) (q (w 0x1bc437e81e90995 0x1b84375804301fa 0x7a63768057000e 0x25e437b80e70979) (w 0x229437b422187b6 0x10ec4ed80e7053a 0x18c444b82210de6 0x96c0f487071416)))) (q (q (q (w 0x1bb407e81b30dce 0x10c37580070dc2 0x10e02b81f10e02 0x263407ec5a30dfd) (w 0x39c0af85f30d5a 0x7c43808057097a 0x11fc02180070dc2 0x6cc08980588367)) (q (w 0x16638380570de2 0x3f20d9c40313b5 0x148c0d986f30336 0x1c0402b86f10dfa) (w 0x1bdc23f804303e2 0x32202cc0590e0e 0x14437f8111005e 0x1ab4318898d0572))) (q (q (w 0x34c0af85f3112e 0xe4c227844b01ce 0x16424e89950dbe 0x1c0402b86f10dfa) (w 0x1c37086ed03e2 0xbe383847f0086 0x1b8436f81230a81 0x12740c44007800e)) (q (w 0xbc603800700a3 0x1b7a003c6f10dfa 0x1bb4003833300a2 0xd8437886fd0e0e) (w 0x1c1c00383330dbe 0x1e37686f10dfa 0x1bc425484ad086d 0x167c003849b0dfa))))))) (q (q (q (q (q (q (w 0x161a003c0bd0086 0xe8c31b85ad0b9e 0x6540ee402f86a6 0x1c0f887010de6) (w 0x15c37881128087 0x120c3b540438086 0x1cc3d840518902 0x1cc41940578d86)) (q (w 0xe405b40598db6 0x24ec49987b28073 0xbe433b40b78132 0x24ec61d809f03a6) (w 0x2de05b82cb0b3e 0x13e027893b0595 0x2f6067802b0ced 0x19dc016810f0d41))) (q (q (w 0x74c05e8c3b05f2 0x13e165804f1276 0xbe433b8b8b03a9 0xb2c2cf81d31876) (w 0x21d411d8ad8817b 0x33e04286db03a6 0x2ffc18b8101060d 0x33c18f8b631212)) (q (w 0x167c49d81d31876 0x13c05b883300be 0x82c027c2cb017a 0xa6c0818908817b) (w 0xb4c04a809b0cee 0x21433b40cf82b6 0x8fc3c9408b8116 0x207402782090352)))) (q (q (q (w 0x6a205ec0bd0546 0x13c46c82090056 0x83c278402b903a 0xb4014884503aa) (w 0x8240d482430056 0xe3c40e804f017a 0xd5a014c0cf015e 0x90c2cf8c3b05f2)) (q (w 0x1b6c045804f0057 0xac05b40298052 0xa404c809f0cee 0x4c4194830e8053) (w 0x13e19483108057 0x542045c26d16dd 0xcd441740af8652 0x2f620a8004816f))) (q (q (w 0x12067c2990009 0x134400240d38ace 0x4462a782a281fb 0x12091c5650009) (w 0x106400241898abe 0x7762a785a68367 0x120f4c29f0009 0x153c3cb420f8912)) (q (w 0x8ee2a787308443 0x34211fc54f1875 0x153c62540d18a9e 0x9a62a782828487) (w 0x1732135c2d90009 0x153c4d4426d8a9e 0x9fe145800484e7 0x120f5c1eb0009))))) (q (q (q (q (w 0x153c01842818502 0xa0e5ac80048063 0x12072c0e50009 0x9ec3ed400597e2) (w 0x2b401986a084f7 0xce04d810b0012 0x297a056c3b30629 0x50c0a38af908be)) (q (w 0x2be43ac428b8066 0x41418582ca851b 0xce019845f051a 0xa2c019833d0595) (w 0x122c1968bf68067 0xf0c34f428b824e 0x4ee09d891e851f 0x131c12682ff0ce9))) (q (q (w 0x15431642918c0a 0x37e06f815880ab 0x1fc43f3812b0e25 0xa6645f80ba82b3) (w 0xa76431863f0e51 0xa7e02f806f05d5 0x332151c37d0555 0x98a155c18102f6)) (q (w 0x7bc27842b780de 0xaee13187bc83df 0xb2e3d580cd0f41 0x4f4169c45d0f51) (w 0xb66035840705ab 0x93413389870f7d 0xb6422880e71292 0x1ccc1d785d50f6a)))) (q (q (q (w 0x28640358175117e 0x33421c89a11266 0x1bc507818d0f56 0x1b0c3d787bb0f66) (w 0x178c05942678316 0x15c1e889490bea 0x1eac06681750e66 0x1ec4374818b0d86)) (q (w 0x634073845304ce 0xb52059c7b308a2 0x98c3d887bd0766 0x101c133818b00ae) (w 0x1bc05980bd0f6a 0x5d439940b38f66 0xb4a059c0b305ab 0x17ec0ba873311a6))) (q (q (w 0xe2c03783e50ca6 0x99c3d883b30166 0xb4e03982d48167 0x1ef405981170f69) (w 0x99c3d882d300de 0x1bc131818b0d86 0xb4e20687b28167 0x15a133c18704cd)) (q (w 0x5d439988d30316 0x45a16ac2670f52 0xb5616a87b500de 0x225c31881870595) (w 0xb2e0c687a905aa 0x12c40c380b30995 0x1bc22e82cb0f8a 0x38e0718c9a8167)))))) (q (q (q (q (q (w 0x2122165c41d0b75 0x49c42a42d5861a 0x3fc3b842d98e52 0xbee17287a081ff) (w 0x218a17fca190221 0x265c3fc421f843e 0x2e043a9430b87b2 0x2960528874861b)) (q (w 0xca419382cb10f1 0x138c27283810642 0x23cc356828a8597 0x138c270854c862b) (w 0x2d540bf8288862f 0x70c0df84df11d6 0x1b40d8432189c2 0x98c3c388690a36))) (q (q (w 0x1dcc43a85790656 0xb2c164880d1016 0x7140df8acb0fae 0xc8443680a50386) (w 0x137c27088eb0192 0xc8443684d907be 0x7140df8acb09be 0xc5c436406d8386)) (q (w 0x98c43440a584b6 0x20416581310f2a 0x287422e882b0fae 0x71443a8c3d0af2) (w 0x13840e181bf09be 0x23ac06480a5109a 0x2b1c56584e109be 0x7140e181bf00da)))) (q (q (q (w 0x29617487ba80db 0x11ac501406d80da 0x21d40db806c8597 0x6de50e8aae80db) (w 0x15fc41e8a8f155d 0x2e84436806d10b6 0x6dc41e42e985d6 0x137c13181b78afe)) (q (w 0x21b4036885b09c2 0x23ac05243179742 0x322190c4e109be 0xc5c43483210082) (w 0x13543eb82e90f0e 0x7140df8acb1016 0x21b4036885b0386 0x6dc22e41bf9742))) (q (q (w 0x1b442d84e109be 0x1b65d0886d037e 0x1b6036805f0149 0x2522052c3710225) (w 0xf643e341b7849a 0x2641f541bf8616 0x70e02f806e8133 0x119a0e2c06d0711)) (q (w 0x1b424f42e980da 0xc5e03689a08617 0x4200ac06d0029 0x1b4250401180da) (w 0xcae0368b788643 0xeea196c06d1335 0x1b44ca433580da 0xd360368a54867b))))) (q (q (q (q (w 0x2a1aac06d18dd 0x1b4055400b80da 0x1b603680e48157 0x206a072c77b06a1) (w 0xf5c17443578af2 0xba608988bf0a92 0x12aa052c0a513b5 0x1ea1aec36906ce)) (q (w 0x207a03dc36906ce 0xfe4403436185d6 0xe2607e83008703 0xe5e09381750e29) (w 0x29b21d1c57d1035 0xd743e443a7864e 0x198c0ba845d0e72 0x122c34388070e2a))) (q (q (w 0xd9c342850f090a 0x200c40f836906d6 0x7f4131880f022e 0x1f24131880f0f1e) (w 0x5d439c43a988ba 0xa2c1ae88070e2a 0x188c47986ad00f6 0x9341a786310c66)) (q (w 0x74c0368b4b05ca 0x11743e483290752 0xe8c3d6805f0fc6 0x203c08b8803103e) (w 0x204a03dc2eb04c6 0x1ce21a7c07b0702 0x15ec40d43a9827a 0x271c1b043ab8ffe)))) (q (q (q (w 0x204c1b58367101e 0x24cc3fd436180f6 0x25c1d4436b8756 0xda41b3836b00d6) (w 0x11743e481171006 0xd9c09e40978ff6 0x1f2408b880306d2 0x9fc1b143a988ba)) (q (w 0x1ac1d48739013a 0xeac3fd83a30f5a 0x13a04bc36b012e 0xbac49d881f03ea) (w 0x174c098805f0fc6 0x19445b2878f0cca 0x45c401835d0cc2 0xd9404b845d0f92))) (q (q (w 0x13e1d187ad06ce 0x1ec4098381012d 0x45c1cb880280f7 0x13c39c845d0f92) (w 0x98c1b0404f80f6 0x13c23c86610946 0x45c401836906ce 0xda41cb8478809f)) (q (w 0x193c497835d0e72 0x25c027806b07ca 0x45c401836706ca 0x25c1a7845d0f92) (w 0xc9c5ec404f86ae 0x25e19a88be80f7 0x1e603c812f02c1 0x4be02780e91709)))))))) (q (q (q (q (q (q (q (w 0x7f40ac82eb0ff1 0x5820acc3e30a06 0x10bc19643359152 0x27040af434f896e) (w 0x41c12843578262 0xd760c586dc84a3 0x13b21b0c2eb110d 0x24240644363872a)) (q (w 0xd9e2c087be86cb 0x45a1b4c05f084d 0x784063436b8bf2 0x18ec2e9835306a2) (w 0x5c40ba8af6818f 0x31606287be83c3 0x46c302806504f5 0xdac46587f308a6))) (q (q (w 0x15dc654885f0876 0x3d40bc87f3124a 0x3140bd816f02ee 0x5e60bd817715ee) (w 0x1f6c46582d704c9 0x221402f827b0fe6 0x217c1658ca884cb 0x35c30f813904ca)) (q (w 0x241b58179023e 0xa0a062c0c501ea 0x232c26340f583a6 0xde17280368273) (w 0x364134857700d6 0x3244e680911266 0xd9c02f87f304ee 0x6cc4e641798612)))) (q (q (q (w 0x574504417982f2 0x5c40ba857710be 0x1fcc062836b10a2 0xa2c43d426580be) (w 0x198c31186ad04c6 0x1a9422a86310c66 0xca41328725024e 0x83c07a888705ca)) (q (w 0x17c3f9857f05d6 0x5e4420836b10a2 0x5e60bc884117d6 0x57642f815d0271) (w 0x414420810317d5 0x18fa0bcc1e102f2 0x217c0ae8139026a 0x6c209cc72510a2))) (q (q (w 0x3d443d80c90aee 0x22142fc82f504c6 0xc2413d82c90ef2 0x5e4380805f0fe6) (w 0x4e40bf804f018a 0x9ec22a86630ce2 0x31402f81030fe6 0x5e439281270612)) (q (w 0x316213836b10a2 0x31606281e30fb5 0x6cc09cc46b0899 0x21020aec84101f2) (w 0x278c41780ef04fe 0xdac4288329063a 0x88c1b080c50e96 0x1d2c1b5845d0fb6))))) (q (q (q (q (w 0x1fcc0c38701018a 0xb940c586d7031a 0x1f6c11183a482f3 0x1efc175888708ba) (w 0x1d2c1b5817903c3 0x1fcc0c38701018a 0xca41b04179831a 0xb745b180c8841f)) (q (w 0xdac3ed8223041e 0x6343f980c50e96 0x7a40bc818b0dae 0x1c043f981e108ba) (w 0x1d2c1b58187031a 0xb740644179818a 0x81c0c583850dae 0x1d2c007857f1082))) (q (q (w 0x17c3f98179018a 0x1d2c3ed82230652 0x17c3f9836b018a 0x1c419a41e183c6) (w 0x1c63a580c90aee 0x165414b81e7060d 0x1fcc17280711212 0x3143a5822300be)) (q (w 0x78e007820706d6 0x29dc03882f51109 0x88c02f87f303c6 0x1c041b580c50e96) (w 0x221c2cc800f040e 0x15fc420818b03c2 0x5e41b3818702f2 0x5e61c280c880e3)))) (q (q (q (w 0xdac428815506c1 0x5740388725018a 0x17c5f541558bf2 0x5562fc815d02aa) (w 0x1d2c392876106c1 0x98c43d80c500e2 0x20bc1b588510bf2 0x39c0f4836482bb)) (q (w 0x29940af87bf0102 0x57433285fb058a 0x1d2c60e872510a2 0x1c438085f906d6) (w 0x5760aa882f018a 0x1efc08a82eb1835 0x1ea08ac7f3183a 0x23e417882ed11c2))) (q (q (w 0x270c2f989e303f6 0x9ec420823101de 0xb2422e827f0fb6 0x574131887b022a) (w 0x55438083690fe6 0x3074392886b0172 0xdac062874b00e2 0x13c0fc40718bf2)) (q (w 0x3be02789b28173 0x172208ac04f0b8d 0x13c3224155809e 0x786027876a82bb) (w 0x16f20f1c04f0c8d 0x13c2e041f9809e 0x81e0278a4883f7 0x2f120d8c04f0361)))))) (q (q (q (q (q (w 0x13c0d7420f809e 0x88e0278bc8835f 0x4b2020c04f0081 0x13c1d8412d809e) (w 0x9960278c208463 0x10a2012c04f0049 0x13c0224277809e 0xa0e02783e0808b)) (q (w 0x12ca10ec04f0439 0x13c0284297809e 0x1460ad841a809f 0x149a071c2c901c5) (w 0x3c02342c580be 0x29413989cc808f 0x1b5416e87f08597 0x96408e42d78e92))) (q (q (w 0x47606487370d7a 0x45c1df857f0531 0x48c34742998b4a 0x322c57d81d505e3) (w 0xd9e203813c863b 0xda620380bd06e9 0xdae1c888230e15 0x2d2a1bac64b0191)) (q (w 0x3221c0c1d304f2 0x117416483810672 0x2fc383438184c6 0x114c23582e50caa) (w 0x5ac036884703c2 0xfc406484430846 0x336c385813d07ee 0xe0436e81a10672)))) (q (q (q (w 0x21dc13188810722 0x208c42b87e10592 0x5ae41a875108ba 0x23920d0c6010191) (w 0x15d40694381876a 0x98c10981c10542 0xdec1b881ad05d6 0x39c1ab40d38352)) (q (w 0x15fc19b8b2b0c5e 0x16543b788ff0652 0x21c3af82150b42 0x7d42c087af00be) (w 0x1d740d4836d035a 0x21c13182148383 0xdb40d681c101a6 0xd6c22e40d38352))) (q (q (w 0x5c069c1a901a6 0x29da0d4c37f15f6 0x100402741c185ee 0x93452c84fc809f) (w 0x1fac09887c68427 0x7ee0fd8c4e842b 0x36a07fc0f901fd 0xa861bc843d0566)) (q (w 0x9ce227827308a1 0xd5217bcc190da1 0x7b6124824b03da 0x4fe20b813f08f9) (w 0x7ba124c1590fe1 0x3e40d641e583ca 0x105c082844c83df 0x80e10180c886ab))))) (q (q (q (q (w 0x13621bfc8ad1091 0x7b453b426d84da 0x3dc0f48908872f 0x31e12780c68747) (w 0x229c1ed80e702f1 0x1ca41938487043a 0x1e0442a88630fbe 0x15e4236806f10e6)) (q (w 0xe5a1d2c05102b6 0x76a1cbc1d30382 0x98c1cb838500d6 0x1b417289e301ce) (w 0xea611980510096 0x24a43e286b30f85 0x1a4c0df83a91256 0xe941f182eb01c6))) (q (q (w 0xeae17a86a48753 0x1c8c42e84870439 0x76c17e800310ce 0x17cc4c588f900a2) (w 0x17442fb861318a2 0xd4a001c0c904c6 0xa9c249815d0426 0x123c193807b05ca)) (q (w 0x1c740f9821d07e6 0x21243e887eb0f6a 0x18c462880031096 0x17dc44b88f90c26) (w 0x32404085d10be6 0x1441f180e30752 0x8bc02c4003874a 0xe2c385405980d6)))) (q (q (q (w 0x44443f80870766 0x1654057888c80f7 0x74c02c807b015f 0x27da0aec13107c6) (w 0x4c443f897d015a 0x2bc056c0c90fbe 0x17cc47c892f1316 0x574064808107b6)) (q (w 0x1bc42a88630fbe 0x6a2057c57908da 0x91407b8b2b03d2 0x1b1413c82cd1666) (w 0x1b40dd826307f6 0x10ac3e5891303a6 0x576071837f0262 0x1b1466d806b045d))) (q (q (w 0x121413183fb0fb2 0x1f4c64d87e103a6 0xca45f6892a8377 0x76e49487c31916) (w 0x21fc10f805919b5 0x3dc4ff41f387c6 0xda41b58b33048a 0xcd4218824d063a)) (q (w 0x3de17283e302b6 0x39c36a82f71749 0x1ac0398397045e 0x7cc2bd80bb01ee) (w 0x12c0368263128a 0x5740dd81db03a6 0x38c057823305d6 0x57605782ea81ef))))))) (q (q (q (q (q (q (w 0xa141fd81830d89 0x85409888230fbe 0x1f620ddc3e306fe 0xf4a0f9c7d3182a) (w 0x21743f8887f18ca 0x98c19c81f3056a 0x6ec0b085f3125e 0x3dc064808102ba)) (q (w 0xc1f1815b01c6 0x2ccc0d54003815e 0x24240e081e90156 0x6c03e816301ce) (w 0x30c4f1401b83a6 0x6c10381f9061e 0x88c30181a50702 0x188c4a883f303c2))) (q (q (w 0x213c1a88631112e 0x1db4036826305ca 0x1f4419488051096 0x6e42b8491091a) (w 0x25bc010812d0621 0x225c458862305a2 0x78445d8a4d0c62 0x25c4129824f07e6)) (q (w 0x204131884f03fa 0x1234248801b0192 0xbac42b83290d66 0x212c3b683e3189a) (w 0x21243f588550fa2 0x1ea001c0af0006 0xf8c2ca81d300b2 0x2b200dc06f0af2)))) (q (q (q (w 0x23e4497898b0b2a 0x6c06483db0be6 0x6e5dd81310af2 0x41c47684db0ced) (w 0xe1402c80e7021e 0x155c394407b83a6 0x23e449786ad0316 0xf6c16e85f3187e)) (q (w 0x2234194807b0192 0x15e411f846d00de 0x2eec00d813107c6 0x39c0db401b8006) (w 0x1b140e0821b00e6 0x61c0c583070d36 0x79c17281d30f8e 0x1f41e7871080fb))) (q (q (w 0x1f643e3806d05ca 0x1141d0838c80fb 0x194c31880eb16ca 0xa5c1828259177e) (w 0x62c37583430d8a 0x2046138711030e 0xbac3f0807d0192 0x1f6464d857b0766)) (q (w 0x1f543ad87c70fbe 0x116001801b04c6 0x12ec03ec0e70709 0x1b40b582e50652) (w 0x8cc098815b0096 0xecc1388c22815b 0x24a4645814d0166 0x98c1f182eb015a))))) (q (q (q (q (w 0xbd40c88042815b 0xce4194843105ae 0x21fc2bd80bb05d6 0x32404082b50fe2) (w 0x38c0228131015a 0x6c13183e302b6 0xc64036401b8006 0x1f40c7404383a6)) (q (w 0x39c1e8404580a2 0x62c18386cf0382 0x18c444b8045030e 0x1b417281e70f42) (w 0xbac42b832904c6 0xc42a8579189a 0x2b600d87eb0fa2 0x303c057c18b0d9d))) (q (q (w 0x32404081fd0696 0xbac42b8329015a 0x98c42787eb0fa2 0x6c00188550af2) (w 0x6e1c7823a8007 0x12ec01582e50409 0x1f445285f311f2 0x34a015c1310652)) (q (w 0x9144a282630746 0x74c0368b33059a 0xc121407d84f2 0x3de543823e815b) (w 0x2d41f5412d83a6 0x311c61f8395130e 0x3242bc823f10fe 0x2b40968bbb08da)))) (q (q (q (w 0x2742096c5950222 0x2a1c1ca8987016a 0x4b4037415d9266 0x14a43388234825b) (w 0xca422980c902a2 0x223405281310056 0x8fc23688630fbe 0x4b405681518af2)) (q (w 0x25e04b811282d7 0xc0b58261047e 0x1bc09681dd015a 0x44e0d38a86815b) (w 0xbaa096c1911945 0x54c359416b815a 0xbd42324153906a 0x20b438c800703fa))) (q (q (w 0x209c131818b0322 0x32416e86cb02a6 0xca4419802b1962 0xd1448387e7106a) (w 0x2b4001815b0f9a 0x2643ae418f82d6 0x289c3ae41a5896a 0x1a6c14441b7918a)) (q (w 0x10d417882df03ca 0x261c157893913a2 0x14a43e9815d08d6 0x6dc36282970cea) (w 0x9fc22981a50192 0x1f540ad80a5072a 0x98c3f087c70eb6 0x696056816b031e)))))) (q (q (q (q (q (w 0x24fc12684bf0c95 0x69448941b79696 0x21c04c81ac834b 0xd9c4fd4099896a) (w 0xdf41c183af00d6 0xe541e488bf07d6 0x1a6c17882de8377 0x2d414480a3086a)) (q (w 0x261c1578c5d03ca 0x98c499815d08d6 0x77613f8395014a 0xe5413f80990376) (w 0x2b40c7826302b6 0x39c0e041e1834a 0xac4a381b70f0e 0x1b402582e503ce))) (q (q (w 0x243a0dbc23303a6 0xca46068357025a 0x7f46238977120a 0x6dc0648c3512da) (w 0x98c0d281e10176 0x4b6056816b031e 0x3e407f8c3913f1 0x101c2f989cd125e)) (q (w 0x1ac04f813d11a6 0xfac15183bd075e 0xe5405283c9117e 0x93419a409f84c6) (w 0x11ac4c3806b019a 0x294131809f1266 0x2b464d89290262 0x27e096818f02d6)))) (q (q (q (w 0x27e04f812d0f65 0x101c4e68a0103dd 0xebc0358301027a 0x22fc15783eb0546) (w 0xe54052815b0792 0x2d450080a281f3 0x5744c382af0312 0x2b41ca83891266)) (q (w 0x4b40ad809f031e 0x16d404fc12d0f66 0x9fc04c40a385d6 0x98c4498099872a) (w 0xf32056c8250b6a 0x1ac3b78971118a 0x9fc06483eb055e 0x224c3f5815b072a))) (q (q (w 0x213c05680c903fa 0x215c19485b504c6 0x1f4400188250146 0x27c626809f0fd6) (w 0xe5c181893a8007 0x90c1fc85f8813f 0x28a056c5b30147 0x322051c5b30006)) (q (w 0x18c444b83db008a 0x207439483270572 0x15e44428b5f0316 0x28c0018bbb0486) (w 0x27a022c5b500de 0x1204118409f8126 0x19d434b84c7006a 0xd612d80250802))))) (q (q (q (q (w 0x18c401a83230571 0x2ecc19a889703ee 0x96c499806b11a6 0x140c463809f0192) (w 0x54422981110b52 0x218c05280d10262 0x21cc3c08855103a 0xc2bc823f0bf2)) (q (w 0xaca01acbbb008a 0x2941ca80d105fe 0xd404fc579047e 0x11b403780450006) (w 0x3240158360806b 0x2214213857d056a 0x1f6c428826310f6 0x11601a8003105e))) (q (q (w 0xa02051c3970191 0xfe440482b90652 0x95c45288970c62 0xbc404281aa81ff) (w 0x24241cb84c503d2 0xad406481d314ee 0x98c1fc885d14e6 0xb2407f80e71246)) (q (w 0x95c44a857b0176 0x4b6175883481ff 0x18c415c81518652 0x45430e415d8ffa) (w 0x27dc0d780c30526 0xe5c064825b00ee 0x740738263105a 0x188c46988a500d6)))) (q (q (q (w 0x3fc3b2815d112e 0x3fe1648257112a 0x64c07f839f1255 0x3fe0018035008a) (w 0x1c4208ac18b00a1 0x57c44b80ef0316 0xff41fa86c5022a 0x1f843ef875b0faa)) (q (w 0xd407f804505d6 0x48c09c830681df 0x70448484c503ce 0x8da091c1d314ee) (w 0xe2c3628451022a 0x194c3328b6507fa 0x324646825b004a 0xecc07780e70246))) (q (q (w 0x1f543ad89130fb2 0x98c001804502b6 0x6fa077c03501fe 0x251415c83fd06ba) (w 0x1140e9802b05d6 0xae077803501fe 0xc9c37f81870e45 0x23245d5887f05ea)) (q (w 0x18c401580c9056a 0x3fc1318045112e 0xae07782c9006a 0x32403580e7072d) (w 0xac1ed88d3114a 0x48c064402b81de 0xc4407381fd01df 0x18c444b8623114a))))))))) (q (q (q (q (q (q (q (q (w 0x32c441681510572 0xac3fe87cd068a 0x98c022800302b6 0xba015c03501fe) (w 0xca428d8b33049a 0x41c08788570ede 0x1f440e9812305d6 0x456131884f10aa)) (q (w 0x38402883fd015d 0x32412d808103fa 0x1f444278893022a 0xc022802b104a) (w 0xae01a80ff04c6 0x62c06686a50e51 0x14644b86310322 0x14407681910e09))) (q (q (w 0x14648387c316be 0x4c44f181911479 0x108c05f40af864e 0x23cc32d834913f2) (w 0x114c318820102aa 0x1a9423280e901d6 0x64406686e90996 0x1c3c3ab81310766)) (q (w 0x1b0c38780af0166 0xff4028857d0166 0x241c46c82d31936 0x98c015814d189a) (w 0xae01a804501fe 0xe5427680fd0375 0x1163ed8ca9014a 0xabc362808d0eb9)))) (q (q (q (w 0x3f404c840507d6 0x2941ca827f09da 0x98a028c7d31226 0xd8c052408d806a) (w 0x192c0c180d4815f 0x101436d8093072e 0x1ca40ad81d30132 0x225c31882b9064e)) (q (w 0x7c4644093903a 0x24c064897d04b6 0x18c415c83250646 0xb242fb88970c26) (w 0x7e40e878110e6 0x3c403b81f9009d 0xe5c05d80c90882 0x39c035801d1266))) (q (q (w 0x218c00f88a711a6 0x11402888730f02 0x56c00180350056 0x6ec05d401f811a) (w 0x144046801f0af6 0xd4001815b008a 0x594064401f8056 0x21ec499809900d6)) (q (w 0x98c16487db1952 0x724073826a808b 0xd0c2b5825b1292 0x264235806b0192) (w 0x98c48980a51266 0xca4175888c809f 0x39c1cb897c80a3 0x234c452831100d6))))) (q (q (q (q (w 0xae431888970c46 0x146098881d00a2 0x1c12d82f50669 0x264235806b0192) (w 0x15ec05d80a51266 0x114027813100a2 0xd4001801f04c6 0x1a2454940078056)) (q (w 0x24cc0358025117e 0x264064825b03fa 0x13b426680fd109e 0x214444980a5072a) (w 0x1c3b6884b0fa2 0x1e01580350006 0x109c463857d11ad 0x8e407c401f9256))) (q (q (w 0x7e62687b3003e 0x10c4012c2eb1915 0x24cc48b806b019a 0x29427680fd003e) (w 0x31343d98c9b141e 0x1c01580350006 0xad413187f0800f 0x1f1c3f582c90096)) (q (w 0x1c01a87e71252 0x1fc40cc8164803f 0x12c16480af01fa 0xac2bd80ba8057) (w 0x1fdc3e387eb006a 0x24a400f8003000e 0xb3c61f4003800e 0xe5a003c5790486)))) (q (q (q (w 0xa0a00dc1d30036 0xbb42e5801f84ee 0xd61ac802b87de 0x165c27d82fb1119) (w 0xfcc107404584f2 0x1462d08002809f 0x8fa03bc26d0191 0x444185808d940a)) (q (w 0x1ec4be84688127 0x1ca41a381210aa6 0x56c2bc823f111a 0x2eec04981bf017f) (w 0x24e23f80510006 0xdec1bc85970981 0x33404980ac819b 0x25ba049c06f0006))) (q (q (w 0x336419887f0102 0x2082046c1110119 0x1f2c40e880907a6 0x236028808c81ab) (w 0xe4c02080870191 0x21cc431887f111a 0x4442bc823f0bf2 0xc84046806f030a)) (q (w 0xc04984a701aa 0xa046c47f00a2 0x32fc43140938b2e 0x24c0df8579017e) (w 0x9a049c0511776 0x275c0438279010a 0x840fd402780ba 0x1e8406689790056)))))) (q (q (q (q (q (w 0x4a431d86170bf6 0x14642d881a30d6a 0x934129824f0a92 0x3244be808112e2) (w 0x30fc33b803b004e 0x114c1fd81570f32 0x90c11f82c9098e 0xca43c088730afe)) (q (w 0x4442cb8579111a 0x154c27d81a08043 0x282c2d782e5049a 0x18ec2e986ad0f42) (w 0x21fc01086750cd6 0x165c2bc888d0652 0x9e22482688043 0x1140b180e70035))) (q (q (w 0xf94329863b0bf6 0x164013847d075e 0x21c0e9811f0716 0xe201dc15b00f6) (w 0x504029804d0306 0xf1c0c182a28073 0x11633b813f02ae 0x44152804f14b1)) (q (w 0x103c23d81c500c6 0x93450880450072 0x2046078971187e 0x8401d80c912fa) (w 0x1e04431888d0652 0x15e411f824310e6 0x2eec08889d70b2e 0xc028808d0126)))) (q (q (q (w 0xc2cb822b06b6 0x46056806f00a2 0xfcc0f1845b0505 0x44236402187de) (w 0x19dc128823e8023 0xc14c8111127a 0x69a01cc06f00a2 0x24f414c8a8704a2)) (q (w 0x442bc8038808b 0xe6068823e8023 0x460018011022d 0x2f402284351399) (w 0x1f4064404d8532 0x1ca408c833e809f 0x2046078c3f0316 0xca401d80c912fa))) (q (q (w 0x281419e8597111a 0x90c11f811102b6 0xee2bc87df103a 0x25c419485971119) (w 0x3244be808104b6 0x1f7c01d888504da 0xc08885790486 0x45c23680510022)) (q (w 0x11411f40118006 0x144088800312b6 0x1bc00181170022 0x8b2001c003022e) (w 0x33c0f64011890e 0x43c0e88afb05c2 0x11d409a85288077 0x17cc44b892f0cd2))))) (q (q (q (q (w 0x14ac2134051890a 0x17c071857d120e 0x309c0ca805680a7 0x1ef438782eb0f8a) (w 0x14c3da87b10166 0x14e02f81c304c6 0x14c02bc1c3022d 0x122c2a9828e80a7)) (q (w 0xa2c38c40598ea6 0x38c0b3405d905a 0x18e029805f042e 0x2e9403dc4850049) (w 0x98c0b4407d80be 0x1ec43da87b700fa 0xc4a03ec05f0f52 0x840fa81550186))) (q (q (w 0x9d42e98669048e 0x1994479806b003a 0x273c66d80790d86 0x1f14242805107f6) (w 0xad41d980c905d6 0x1f0c3d982630f7a 0x14c3db807d01ce 0x1ee421587b10f6a)) (q (w 0x17c03187570f52 0x44a00ec0570386 0x3241cc83ed035a 0x6cc09e8165075e) (w 0x1ed43de806b080e 0x45c1318933139a 0x7407381d7072a 0x17c3d487af0386)))) (q (q (q (w 0x17c03d84c68043 0x92029c0a508a6 0x1c3c3de80258516 0x14c10b8267012e) (w 0x23e449786ad0cd2 0x1ed445285f3112e 0x7401087b3022e 0x17c3d487af0386)) (q (w 0x3240dc88a48043 0x19d411c85fb0ba6 0x31342618053118e 0x3f40a6857d110a) (w 0x92029c05f015e 0x17cc47c892f0d5a 0x6342358c23058e 0x3f40a68053042e))) (q (q (w 0x15f462680e3015e 0x294010815b00be 0x740e1805703ae 0x11c200ec05f1936) (w 0x2734491842d05d2 0x172010c0a5129e 0x20d4356892f11f2 0x740654025904a)) (q (w 0x9601287cc80a7 0x17622c84530149 0x2204391869f109d 0x1e60d681b480c7) (w 0x32203dc20b0191 0x8cc053407d8136 0x21e1198210810b 0x322046c24b0191))))))) (q (q (q (q (q (q (w 0x25406440938412 0x23e04780c8812b 0x24e204dc0a10191 0x8cc4ac40a18466) (w 0x2be26780c8814f 0x76205ec23313a1 0x8cc54540bf8466 0x33658d80c88187)) (q (w 0x32206acad10191 0x2ccc06440e183ce 0x3a65c380c881c7 0x322076cb990191) (w 0x73406440f1870e 0x3f60ea80c881f3 0xc0207fc1a90191 0x9f406441138466))) (q (q (w 0x2ae05580c8822b 0x32208cc23304bd 0x8bc06440318062 0x48616180c8823f) (w 0x322014c0290191 0x22c064406d80da 0x48e14880c88117 0x322019c0330191)) (q (w 0x86c06441298276 0x3d607a80c88263 0x32208ec2330239 0x10c06441358382) (w 0x4e611981dc8087 0x32209dc23306e5 0x264064401b8036 0xee01d80c88133)))) (q (q (q (w 0x14c02f82b70f79 0x114c05287b28193 0x19ac2e98314827b 0x4f455a86750cd2) (w 0xa7c3e280570f6a 0x5cc38787b70f52 0x17c029801d0e66 0x5f436188110192)) (q (w 0x17c02987330f6e 0x122c0cd4057803a 0x60439940c9824e 0x15c02f801d00a6) (w 0x14e2928058803b 0x2a9202bc1f505e5 0x7ac0894059803a 0x7400180ca827b))) (q (q (w 0x4fe0ba81588197 0x50600e800318bd 0x26c03781150145 0x1dc03741158282) (w 0x24520a0c1150222 0x98c39980998132 0x32c00e80030282 0x45c0ed87b4829b)) (q (w 0x5040a8c7a905d6 0xdd20aac0cb003a 0x56628f815786be 0x53404d843302a9) (w 0x2320a0c14104c6 0xc32046c09b02ae 0x16543da87c50816 0x25c05d82630b42))))) (q (q (q (q (w 0x2cc38787af0f52 0x1cca0aac0cb0282 0x55e065801d0006 0x122c0d1805707b9) (w 0x1f143da851b024e 0x55c03782eb022e 0x1c3c19381550f7a 0x1eac3d487bf0166)) (q (w 0x15e0a080cb003a 0x50404b805b0175 0x16e02b81bd128a 0x53203bc11100ed) (w 0x15c0de805b011a 0x1ea400e81da80af 0xebc138405b8196 0x16c05983e90e1e))) (q (q (w 0x45c17587b50f8a 0x1ea403781570136 0x15c065801d0f56 0x7400183c080af) (w 0x45408880f680b7 0x262046c057037a 0x23400e800304c6 0x26c0ac409980ae)) (q (w 0x2340de82630132 0x3ec024405780ae 0x2844a9826a811b 0x9fc4998b1d017a) (w 0x15e448a8395014a 0xf4a04cc7330e9e 0x1341758751164e 0x1d3c3998579122a)))) (q (q (q (w 0xc39a87370e76 0x4e204dc0cb003a 0x1d0c2bc8915009a 0x1ccc02b80990136) (w 0xc39d874f0196 0xafc06f404d803a 0x67434d830700ce 0x73c50c811b069e)) (q (w 0xb2c13480d901ae 0x4344e683410122 0x165400e8395014a 0x98c11f85a1009a) (w 0x4f43d94067856e 0x246026805700de 0xb2c06c841314e9 0x344502804508a2))) (q (q (w 0x20741ca80a5021a 0x19c0888579047e 0x246a04cc04d0122 0x9fc1a08933013a) (w 0x23dc14e409b821a 0x10fc02e816f18fa 0x1762bd804d00ae 0x14a450480c70ce9)) (q (w 0x2414449832900ba 0x1fdc63b82eb022e 0x243c489857b10e6 0x24404c809b0176) (w 0x15c065801d00ce 0x26c061405d809a 0x2ec499809d03d6 0x13402b85790af6)))))) (q (q (q (q (q (w 0x17404b821880cf 0xfa2048c067103a 0x18c403589511772 0xca428d8a0b12e2) (w 0x96c175809b120a 0x25e43f8885013e 0x1ca416c824d074d 0x8fc0228175130e)) (q (w 0x294204cc81d0222 0x2df416c81a3134a 0x45c48281750652 0x25c04c82eb0136) (w 0x1f0c3fb809118ee 0x7402e80670fbe 0x13602680570196 0x1e0c2d78409076d))) (q (q (w 0x15e4278063041a 0x13400e80031559 0x166026805880bb 0x18e02680cb1471) (w 0x314033c3f90485 0x13408681bd0476 0x18e02e8063047e 0x24602680cb1429)) (q (w 0x25e08681bd0475 0x19a031c0630b65 0x10943e64067809a 0x10845364099809a) (w 0x743e68c2b0132 0x19c2fc4099809a 0xca453e897080cf 0x238c035859710ca)))) (q (q (q (w 0x743f687d30b7e 0x219204dc0cb0f6e 0xc9c0298a6d044e 0x374424871f05aa) (w 0x1343e982210136 0x96c02e80cb0f6e 0x19c42f801d0fda 0x482031c41f00c6)) (q (w 0x3b405184c5012a 0x43413181bd01ea 0xee03e803a80cf 0x28c03e80951655) (w 0x10f4048810d01ea 0x32c2048c05d00c6 0x246048804d07f2 0xd9403e80950355))) (q (q (w 0x104096407d8146 0x1343e68829105a 0x20e041816c8083 0x16403182630081) (w 0x32a2020c3f90122 0x1043df806300ce 0x1f202cc05d0196 0x13457b4067821a)) (q (w 0x20e0a480828123 0x1c9204dc063022d 0x321c1d9801102e2 0x26c428826310f6) (w 0x743f980630122 0x104026882f0fb6 0x142a020c05900ba 0x219401e8a0b0d02))))) (q (q (q (q (w 0x147c12681f505d6 0x254071885d099a 0x4343b88005073a 0x3d40de807d0212) (w 0x743f688090fa6 0x1043db805d009a 0x8a2002c0630196 0xa0412d8a0b0d02)) (q (w 0x45c424826310ba 0x13441387d300c6 0x1043f6885f000a 0x126416d4005803a) (w 0x18c417281c90c46 0x96c5d581b10552 0x134551403d83fa 0x1660bf80048083))) (q (q (w 0x1763f582630491 0xba031c17f133d 0x1d441268329038e 0x6f4175807901c6) (w 0x2cf40778107021e 0x1d2c39a87370af2 0x32c3a789150e66 0xbe00e8003000a)) (q (w 0x1ef43da80c90f89 0x98c08b82eb064e 0x2cc3d8806f0e1e 0x32c00e87ab0f52) (w 0xb640bc4079809a 0x1ca42d0810d064e 0x15e403b823f0fbe 0x1401781750096)))) (q (q (q (w 0x1f4086845680ef 0x1e402c807701ea 0x1660178005009a 0x1efc03880671951) (w 0x14065802f00b2 0x1c2419381b0805f 0x1cb40c8818b07fe 0x15e412d8b971592)) (q (w 0x1d2c39a87370e7a 0x1402680cb0e9e 0x166017801d0006 0x1ed45d4812714d9) (w 0x1c3c08b8263064e 0x1ea4059806f04b6 0x19e065801d0f56 0x13400e80630fcd))) (q (q (w 0x30fa031c00500b2 0x134121817f07fa 0x1060bf804080e3 0x1402c807104c5) (w 0x140bf805880ef 0x188c0e4814e80f3 0x49c03a8631125a 0x1b544278327147e)) (q (w 0x67c15440918e46 0xf60fe825b007a 0x24401e832716fd 0x5d412d80cb0132) (w 0x115c0028117021a 0x1c4020807700f2 0x14026806700c6 0x9ea01ec059005e)))))))) (q (q (q (q (q (q (w 0x2dc643897102ea 0x17e40bf82630636 0xbc02c803d0fe6 0x16002804d003a) (w 0x207439d857b066d 0x1ebc00e802f8006 0x902002c0cb000a 0x1d4419486b3022e)) (q (w 0x1d0c39b87350e9e 0xf6175801d0006 0x13a020c18700b6 0x15e401e404f8af2) (w 0x74001818b0e9e 0x6ac17880fc807b 0x6c066838f01c6 0x40409a80a306ca))) (q (q (w 0x1ccc0de8005009a 0x11c28f401b8196 0x2ffc16080f100aa 0x3341a68135019e) (w 0x45c021822b122a 0x16c59d806d05d6 0x6f402083fb0e86 0x1af4026873d000a)) (q (w 0xc0658733007a 0x22c408e4043803a 0xffc1828b3d0c62 0x1af40218aa70082) (w 0xc39b874f007a 0x1201ec04d003a 0x1d3c56b8041809e 0x13439e80cb0e66)))) (q (q (q (w 0x2452021c01d0006 0x10c3a181910036 0x65a00dc01d0006 0x32c399874f0082) (w 0x74001803d0036 0x10608b826e8037 0xbbc26385cb04c9 0x18c41f983510b1e)) (q (w 0x188c12782530ce2 0x1041888a6d0c52 0x303c35e81910e86 0x1d3c2bc8b9703fa) (w 0x13439e87450e5a 0x1cd439b8709064e 0xc42021c01d0006 0x188c5cb81fd0082))) (q (q (w 0xffc35286310af2 0x1c24193801b0086 0x1cdc39a874f007a 0x1eaa001c01d0006) (w 0x6e065801d0096 0x28da00fc3ef003d 0x1ba01ec04d0196 0xc047811f037a)) (q (w 0x46c1834041800a 0x3b409a83550087 0x275c018810d012e 0x10401e85a10222) (w 0x14001804d003a 0x121c09381228083 0x1ba43878463064e 0x1ea43db87c30f6a))))) (q (q (q (q (w 0x5dc0b8811f037a 0xc00280cb011e 0x2dcc4eb40478036 0x5405580f909fe) (w 0xb14081813506ca 0x884002808b015e 0x10a00ac1bd0006 0x3b4013844d026a)) (q (w 0x275c2798031021a 0xf40de80150222 0x13400e8041008e 0x11b200ac0050006) (w 0xf1423e4027803a 0xd5420b82a3065a 0x4340a28083058a 0x8fc0018177009a))) (q (q (w 0xc6001806f0442 0xf6026801d15a9 0x31da020c2590da9 0xca4021cc0f0b42) (w 0x1f7c419888d0db6 0x165c01e804d0af2 0xc62d980150062 0x121c44685950231)) (q (w 0xb643948053064e 0x15e412187df10aa 0xc400a8027009a 0x562d9800302e2) (w 0x16cc00a804d0675 0x540bf8002802b 0xf60ba80028063 0x3b409a80e1060d)))) (q (q (q (w 0x7411f85a1021a 0xc00a817b00de 0x1ca41938042808f 0x20cc36d8047007a) (w 0x13401385790fbe 0x8fa013c0150062 0xc9c0bc8043821a 0x1fdc0ba82d90e52)) (q (w 0x1bc00e85790fbe 0x11e0018015004e 0x13e36283430609 0x13c03a82590119) (w 0x13e02687cd0d8a 0x223200ac03d0029 0x303c0298c770b2a 0x1b6c00a8729064e))) (q (q (w 0x1f7c3fb883310aa 0x13400e80470af2 0x2b4a00ac0270062 0xa013c04d003a) (w 0xec162403182e2 0xc08680150252 0x32c00e81508077 0x5408b4047802a)) (q (w 0x15600a826280a7 0xec487825d1961 0xc00a804d01ea 0x9a01dc0470062) (w 0x2a6402740278062 0xca40a9404f8c76 0x1343e68833106a 0x31940998c1880b3)))))) (w 0x16c3598b0680b7 0x16455f8b470652 0x5b809a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,13020643486),(2,1966266),(3,123159127916659),(5,98967590600871),(8,29319808766378283138105373),(10,13020643443),(12,107212048482320),(13,12482773038),(14,1581242),(15,123323420671525002857275417),(16,8892339568055927832726),(18,1032518163724700995380894203982),(19,1008912981642420288),(20,102813934747694),(21,479138343840596640478417246265181223534617),(23,107215270133943),(24,106665111429265),(25,118210050646062),(26,32154429981206925804014531940548238101941433204770),(27,6826047444147654483982),(28,131956563632243),(29,1008912981642420270),(30,123708078768285),(31,124257096310953),(32,8633724803120890257455),(33,100615985487987),(34,8338914727846504579255),(35,123158322954422),(36,130872972157190267312922638),(37,12281446446),(38,1695930),(39,8782743927390010415603216841826321),(40,86748360332910008484978714),(41,14698430650),(42,15772172474),(43,19084510484389784402927270248088075201310765284362881572716573),(44,9298140900129472364609),(45,623992510003897279195281629231),(46,539799891323664906846309146671),(47,1581239),(48,9298212957725321977899),(50,968376736571383955),(52,8458787380978076171463203540525082),(54,1085468677547900974),(55,1491059),(61,129205167022126),(62,7158160946752356761646),(63,8855446074956612452486),(66,7600707155339020124207),(67,1053936882281431087),(68,7932924197847889485967),(72,2609483944861292796803476380004033928295219247),(73,102815813951534),(83,7084382987553854324783),(84,5111746643766496111482519551737903),(86,131956429406323),(88,37782879822009044203593745),(89,123707273224246),(92,264949393471234821048244518918),(93,14362820694),(94,7637843851061799026735),(95,1017922379651792943),(97,8338896709048270372911),(101,1523767),(104,1080988169812959347),(105,94018043199622),(106,72844938747696012753780782),(109,14497112150),(114,1012731670813146649329471389730),(116,1085460978416599086),(122,824246152849145902),(127,64986515114352048893673518),(136,15705333875),(137,1017931727178743855),(139,1794162),(140,4746544397220274239885357900750874),(149,37782879876059936313393181),(151,15089589791725851959306),(152,8633913992795328397358),(157,13087719471),(159,37388431997794050872764018566971744303),(211,873790146729820294),(222,12282290222),(223,1135012671697158205),(225,1581171),(229,1324087979945549830),(248,1085491219684065304),(257,102815948431406),(271,1135030266030391389),(274,123155973857376),(287,1753203),(289,13825368142),(298,2914918868504595914774),(305,1925234),(313,8043748798918967836787),(321,123323420671525002857349199),(323,539789010548616072404778049552),(325,940939013525403961419945697309),(326,7932816104309470052406),(330,932332544376094855),(331,130869909614858166656557073),(336,123709488128120),(341,123707273240633),(344,14020966716625669070901),(349,100063209406518),(350,8043618171438351753274),(351,103916131229846),(364,981870488727281691),(371,534855082268526168386226962446),(373,2072690),(380,968376736504135827),(395,1013429227600052418),(405,842273747646120104),(411,107214665932886),(417,837753097937174585),(456,9298212975317508284491),(469,11806461178467112427545),(480,10604142622),(499,12550856768),(556,123159664853081),(558,1532018),(566,12885844032),(599,932345738851205255),(604,1859771),(610,131956563452070),(617,7158178974346951868550),(635,1080988167665156142),(638,101167352119342),(655,100616723611694),(741,15089887040847405711394),(751,3318039),(755,3318043),(759,1292601819042373720),(764,16107069552),(765,3547423),(771,3186983),(774,3350823),(779,3547439),(785,3383611),(797,3547457),(806,3383631),(833,282280555275775397087943393298),(841,1135030266030686301),(844,3383667),(845,105565532823704),(848,968382784086392978),(854,3416445),(857,4612231007314788229180),(864,4612208489316651565116),(973,29319808829428677921341469),(985,1753270),(1097,14631485530),(1099,3383583),(1112,3383599),(1119,14430101706),(1137,968374535870169230),(1142,2398346971950243561486),(1145,3383643),(1154,16913186940),(1161,14362820666),(1165,7932924192900087103622),(1169,14430003350),(1174,2398346971951317434382),(1177,14430101646),(1188,2398328957551734079502),(1198,4612208486566060326968),(1201,113809588076679),(1212,1288072927291629590),(1219,8892384605702006104240),(1259,132506319249577),(1262,932332544376094859),(1277,67707778953249512037597367),(1286,842273746773524627),(1296,157240296464398),(1298,1771099121151404851217),(1317,1441220604597829685),(1319,117269494144196338226946082),(1324,122105197422654854925770786),(1328,226505905635416),(1347,124259244040358),(1350,4612208486566060294173),(1383,842260551761551502),(1406,968383331963191431),(1458,12322780866295170981919),(1496,2914801762269296582678),(1513,7708172341677700124820318760296474),(1543,2914878330610391531537),(1555,37782879876059934434238478),(1560,14362574876),(1567,9664618512),(1624,14362984526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x219436880b110b9 0x98c02d87d3104e 0x134018803b004e 0x9e029801505d6) (w 0x244c22c879b1861 0x3ec086824d1126 0x1f406a8131044a 0x3d402581bd04c6)) (q (w 0xc60018005002a 0x743e3805d0fcd 0x1f8201dc015009a 0x42025c7df0d66) (w 0x1cac42b839100c2 0x215416c81188023 0x16402580110d66 0xc401d80550152))) (q (q (w 0x14c01381bf0d26 0x13400e804705d6 0x1a40954011802a 0x1f1431886330916) (w 0x49c15582eb06a2 0xc9c02987b50576 0x1ea43d880b30e1e 0x134065801d0f56)) (q (w 0x9e00880150006 0x6c3f5813f0fe1 0x13400e87c70fce 0x540088263022e) (w 0xf4008401b8006 0x15ec14580568063 0x30c431188f30d5a 0x2ec48288931226)))) (q (q (q (w 0xd4408686310c66 0x1b407a82e500fa 0x6c08b82630196 0x541758031037e) (w 0x740018027000a 0xf2c1fb86828077 0x2f4c18b8473024a 0x15bc17386650d6a)) (q (w 0xecc03a804f181e 0xaf43628343151a 0x1f4438887d90fc2 0x98c3ea87df0f9a) (w 0xbac01881bf0036 0x5fc21e803b003a 0x45c026817b021a 0x440018015004e))) (q (q (w 0x9431983aa807b 0x9602688330e32 0x1b72020c0410121 0x1040fe8c0f050e) (w 0x5ec0f8803d004a 0x45c131817f021a 0xc40df801b0022 0x9c002801505d6)) (q (w 0xe01d801d0006 0x15ec093848b0231 0x241444989131862 0xec00180bb1962) (w 0x98c08b8031037e 0x54026801d05d6 0xc01787ae8007 0xc24001c01d0196))))) (q (q (q (q (w 0x462cc8002800b 0xa00ac5a30005 0x52c001401b80f6 0x960a38002803b) (w 0xa013c1430005 0x1409b402f863e 0xc62d28002800b 0xa01dc45d0005)) (q (w 0x24c001403d8406 0x11e14d80028083 0xa025c6a10005 0x2834001404d959e) (w 0x14e1958002809f 0xa02ac0650005 0xf9c001405785f2 0xa6014800280b3))) (q (q (w 0xa019c0330005 0x12e4001405b89a6 0x176037803a8007 0x13f2030c48514c1) (w 0x6f427b84c5007e 0x8fa01fc05d0006 0x4444eb805301fe 0x6f400d803d0082)) (q (w 0xa200dc05d007e 0x17400d851f0af2 0x2e411e401b8076 0x13c01b80548053) (w 0x28840244037820e 0x17c236403d8bf6 0x94c01580e4807f 0x18c4334801f049e)))) (q (q (q (w 0x72c0ff823c8057 0x106075860d025e 0x293c30381cb0051 0xbb4525402984a6) (w 0x7c33a863b0052 0x30407582530082 0xac44b816112f2 0x7e01588b10102)) (q (w 0xab419881df0069 0xae01888548053 0x113c1c582550766 0x1e042e5828308a6) (w 0x58c44b866910e6 0xc410f40358102 0x218c01a82b10083 0x18c42f986ad111a))) (q (q (w 0x6c0408163112e 0x126028802a806b 0x7c38281010069 0x11b4164824f04a6) (w 0x218c439878100be 0x15e443f8011111a 0x6c037823f002a 0x23b40148948806b)) (q (w 0x225c33480351762 0x6c04082c902c6 0x21cc3c0805f08da 0x442bc888d10c6) (w 0x1254002402980de 0x114c0304005890a 0xecc5b282e70c9a 0x14015c02b0102)))))) (q (q (q (q (q (w 0x179c07980010046 0x7c0738a590bbe 0x21fc4398781111a 0x6060801b0592) (w 0x8f42ad850716c9 0x113c0e484070716 0x193434c82e1089a 0xb9415384530c2e)) (q (w 0x257436086b50d56 0x15b419780410b5e 0x218c00d80810002 0x6073887f111a) (w 0x204000804902c1 0x39c44688630036 0x113c1c5802a8003 0x218c02084c708a6))) (q (q (w 0x20401e8675111a 0x21fc01480e70002 0x15fc11f846d002a 0x1bc008805f0af2) (w 0xfc03740018036 0x39c0e48a24800b 0x2d941c5804b09e6 0xa5c12c8653006e)) (q (w 0x309c394818b0db6 0x223443f88550766 0x15e411f878110e6 0x540188111000a) (w 0x4400d80810002 0x61e0824300de 0x1600a81110071 0x2d405e401f8002)))) (q (q (q (w 0x1145438933130e 0x54088823f072a 0x400f806f0036 0x7e1cd82728003) (w 0x3c0bb80850099 0x1600280ac8047 0x240858afd04e5 0x22400340298062)) (q (w 0x2c15f802e800f 0x15434d89d7010e 0x3c023802300ae 0x6c08688e3000e) (w 0x1bc00a81110002 0x8fa003c23f000a 0x4240b6802d04e6 0x1bc01880070012))) (q (q (w 0x30c00d40078002 0x1ecc00a8111000e 0x2744b182948013 0x2600380010012) (w 0x2e00480430001 0x164010824d006d 0x69c00d816d00d6 0x8fc4ee805b05c6)) (q (w 0x2400280010016 0x1c00484af000e 0x7c14640058002 0x9c00e8025021a) (w 0x14003c23f0592 0x160e1806f0002 0x6c00a81110225 0x5fc042816c8013))))) (q (q (q (q (w 0x17e2005c00f020a 0x3e61f824307fa 0xb8c170869b00a5 0xccc49681c913ae) (w 0x30fc446872904b2 0x224008800f0af2 0x164005817500d6 0x8fc088810d11c6)) (q (w 0x4002801500de 0x1ecc004800b8036 0x1a6c05389868013 0x277448d805501a2) (w 0x5fc088801b021a 0x8fc0188001000a 0x2600a800b0012 0x40048029047d))) (q (q (w 0x70c002800102f6 0x14003806e800b 0x58a000c03b0002 0x3400040058bde) (w 0x261bb8000800f 0x2005c3710001 0xdec000400d86da 0x4e0098000801f)) (q (w 0x200ac0170001 0x54069401786de 0x1fa00dc013000e 0x4e0038013002a) (w 0x440085790541 0x4e009803b0afe 0x200400ac57f0075 0x44fd813a803b)))) (q (q (q (w 0x2c0078009001a 0x2e07480188013 0x5400080091001 0x114c07380048013) (w 0x4406d89231042 0x201440088090e76 0x2a002c0010062 0x4c3fe806b00e6)) (q (w 0x2e00d80070002 0x2400580150009 0xea002c0010e76 0x1440082a10af2) (w 0x2fa002c0150002 0x1c0028015066e 0xe000800d0006 0x1400180330039))) (w 0x22fc40040038002 0x5400080170006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h59 h80 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2577287 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4082,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1043,(R u40 Z2028 40),Z3493⟩,⟨⟨Z320,Z4161,Z320,Z320⟩,Z1225,Z2330,Z3801⟩,⟨Z548,Z1428,(R Z2699 u124 124),Z3936⟩,⟨(R u80 Z813 80),(R u98 Z1737 98),(R u63 (R u59 Z3031 59) 63),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z2117,Z3582⟩,⟨Z346,Z1282,Z2362,Z3856⟩,⟨Z621,Z1500,Z2762,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1800 34) 40),(R u127 (R u125 Z3164 125) 127),Z4030⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,(R u59 Z2180 59),Z3635⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),Z2381,Z3900⟩,⟨Z653,Z1541,Z2898,Z3971⟩,⟨(R u82 Z910 82),Z1894,Z3319,Z4047⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,Z1197,Z2241,Z3738⟩,⟨Z501,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R u125 Z2956 125),Z3991⟩,⟨(R u18 Z981 18),(R Z1955 u104 104),Z3432,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,Z2065,Z3500⟩,⟨⟨Z331,(R Z4165 u124 124),Z331,Z331⟩,Z1229,Z2335,Z3809⟩,⟨Z555,Z1447,(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨(R u80 Z817 80),(R u98 (R Z1745 u66 66) 98),(R u59 Z3074 59),Z4017⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),(R u34 Z2132 34),Z3595⟩,⟨Z350,(R u18 Z1293 18),Z2367,Z3868⟩,⟨Z630,Z1504,Z2778,(R Z3959 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z3177,Z4034⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4124,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3651⟩,⟨(R u1 Z424 1),Z1341,(R u80 Z2474 80),Z3905⟩,⟨Z659,Z1606,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3976⟩,⟨Z917,Z1903,Z3327,Z4051⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4144,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1210,Z2254,Z3758⟩,⟨Z513,Z1401,(R u115 Z2630 115),Z3923⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1668 1) 34),Z2965,Z3995⟩,⟨(R u82 Z999 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3451,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,Z2093,Z3538⟩,⟨Z335,Z1254,Z2343,Z3823⟩,⟨Z559,(R (R Z1471 u31 31) u61 61),(R u125 Z2731 125),Z3945⟩,⟨(R u80 Z821 80),(R u115 Z1778 115),(R Z3097 u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4111,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u98 Z2154 98),Z3614⟩,⟨(R u40 Z357 40),(R u18 Z1303 18),Z2371,Z3877⟩,⟨Z634,Z1515,Z2783,Z3963⟩,⟨(R u18 Z891 18),Z1860,(R (R Z3201 u61 61) u64 64),Z4038⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4129,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1185,(R (R Z2222 u111 111) u123 123),Z3684⟩,⟨(R u65 Z446 65),(R u59 Z1356 59),(R u115 Z2525 115),Z3909⟩,⟨Z669,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u59 Z2915 59),Z3980⟩,⟨Z960,(R u34 Z1922 34),Z3337,Z4055⟩⟩,⟨⟨⟨Z308,Z4148,Z308,Z308⟩,Z1214,(R Z2275 u124 124),Z3762⟩,⟨Z525,Z1411,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3927⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1694 65) 98),Z2978,Z4000⟩,⟨(R u82 Z1011 82),(R u40 Z2015 40),Z3460,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4098,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1081 18),Z2106,Z3553⟩,⟨Z342,Z1265,Z2357,Z3833⟩,⟨(R Z590 u16 16),Z1490,Z2753,Z3949⟩,⟨(R u80 Z825 80),(R u115 Z1791 115),(R u127 (R u125 Z3154 125) 127),Z4025⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4115,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3618⟩,⟨Z406,(R u82 Z1319 82),Z2377,Z3895⟩,⟨Z645,Z1529,Z2800,Z3967⟩,⟨(R u82 Z903 82),Z1880,Z3222,Z4042⟩⟩,⟨⟨⟨Z244,Z4133,Z244,Z244⟩,Z1190,Z2233,Z3704⟩,⟨(R u65 Z452 65),Z1381,(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z722,Z1643,Z2932,Z3984⟩,⟨Z964,(R u98 Z1938 98),Z3422,Z4060⟩⟩,⟨⟨⟨Z315,Z4152,Z315,Z315⟩,Z1218,(R (R Z2302 u47 47) u61 61),Z3773⟩,⟨Z542,Z1421,(R Z2670 u51 51),Z3931⟩,⟨(R u80 Z809 80),(R u98 Z1731 98),(R u63 (R u59 Z3019 59) 63),Z4009⟩,⟨Z1027,(R u40 Z2019 40),Z3465,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4083,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1051,(R u40 Z2029 40),Z3495⟩,⟨⟨Z328,Z4162,Z328,Z328⟩,Z1226,Z2331,Z3803⟩,⟨Z550,(R Z1443 u124 124),Z2700,Z3937⟩,⟨(R u80 Z814 80),(R u98 Z1739 98),(R u63 (R u59 Z3037 59) 63),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R u34 Z2122 34),Z3589⟩,⟨Z347,Z1286,Z2363,Z3860⟩,⟨Z622,Z1501,Z2767,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1810 34) 40),(R u127 (R u125 Z3165 125) 127),Z4031⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1167,(R u59 Z2184 59),Z3637⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),Z2435,Z3901⟩,⟨Z656,Z1549,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3972⟩,⟨(R u82 Z912 82),Z1899,Z3321,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z283,(R Z4139 u124 124),Z283,Z283⟩,Z1199,Z2242,Z3739⟩,⟨(R Z507 u66 66),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3920⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1659,(R u125 Z2957 125),Z3992⟩,⟨(R u18 Z985 18),Z1958,Z3434,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z2076,Z3505⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,Z1231,Z2339,Z3813⟩,⟨Z556,Z1455,(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R u80 Z818 80),Z1746,(R u59 Z3075 59),Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R u34 Z2137 34),Z3596⟩,⟨Z351,(R u18 Z1297 18),Z2368,Z3873⟩,⟨Z631,Z1509,Z2779,Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R (R Z3198 u61 61) u64 64),Z4035⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4125,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨(R u1 Z426 1),(R u59 Z1345 59),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3906⟩,⟨Z660,Z1617,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3977⟩,⟨(R Z941 u51 51),Z1905,Z3328,Z4052⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,Z1211,Z2256,Z3759⟩,⟨Z517,Z1404,(R u115 Z2636 115),Z3924⟩,⟨(R u80 Z755 80),(R u34 (R u1 Z1669 1) 34),Z2966,Z3996⟩,⟨(R u82 Z1000 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3452,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1074,Z2094,Z3540⟩,⟨Z336,Z1259,Z2344,Z3829⟩,⟨Z560,(R (R Z1473 u31 31) u61 61),Z2733,Z3946⟩,⟨(R u80 Z822 80),(R u115 Z1780 115),(R u127 (R u125 Z3151 125) 127),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2157 98),Z3615⟩,⟨(R u40 Z372 40),(R u18 Z1305 18),Z2374,Z3878⟩,⟨Z637,Z1516,Z2793,Z3964⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R u125 Z3208 125),Z4039⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,Z2223,Z3688⟩,⟨(R u65 Z447 65),(R u59 Z1357 59),Z2539,Z3911⟩,⟨Z670,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u59 Z2916 59),Z3981⟩,⟨(R u115 Z961 115),(R u34 Z1924 34),Z3339,Z4056⟩⟩,⟨⟨⟨Z309,(R Z4149 u124 124),Z309,Z309⟩,Z1215,(R (R Z2297 u47 47) u61 61),Z3763⟩,⟨Z536,Z1412,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3928⟩,⟨(R u80 Z806 80),(R u98 (R u65 Z1695 65) 98),Z2989,Z4002⟩,⟨Z1021,(R u40 Z2016 40),Z3462,Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4099 u124 124),Z88,Z88⟩,(R u18 Z1087 18),Z2109,Z3559⟩,⟨Z343,Z1273,Z2358,Z3849⟩,⟨(R u80 Z610 80),(R u125 Z1492 125),Z2755,Z3950⟩,⟨(R u80 Z828 80),(R u115 Z1792 115),(R u127 (R u125 Z3161 125) 127),Z4026⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),Z2166,Z3619⟩,⟨(R u1 Z408 1),(R u82 Z1322 82),Z2378,Z3896⟩,⟨Z646,Z1538,Z2804,Z3968⟩,⟨(R u82 Z906 82),Z1881,(R Z3229 u128 128),Z4043⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4134,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1191,Z2235,Z3706⟩,⟨Z459,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3916 u124 124)⟩,⟨Z724,(R u80 Z1644 80),(R Z2937 u61 61),Z3985⟩,⟨Z970,(R u98 Z1948 98),Z3424,Z4061⟩⟩,⟨⟨⟨Z317,Z4158,Z317,Z317⟩,Z1222,(R u125 Z2319 125),Z3774⟩,⟨Z544,Z1423,(R Z2671 u51 51),Z3932⟩,⟨(R u80 Z810 80),(R u98 Z1732 98),(R u63 (R u59 Z3024 59) 63),Z4010⟩,⟨Z1032,(R u40 Z2020 40),Z3467,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1052,(R u40 Z2031 40),Z3496⟩,⟨⟨Z329,(R Z4163 u124 124),Z329,Z329⟩,Z1227,Z2332,Z3806⟩,⟨Z551,(R Z1445 u124 124),Z2710,(R Z3938 u124 124)⟩,⟨(R u80 Z815 80),(R u98 Z1740 98),(R u59 (R Z3042 u51 51) 59),Z4015⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R u34 Z2125 34),Z3591⟩,⟨Z348,Z1288,Z2364,Z3861⟩,⟨Z625,Z1502,Z2768,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1811 34) 40),(R u127 (R u125 Z3166 125) 127),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4122 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),(R u59 Z2186 59),Z3639⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u40 Z2446 40),Z3902⟩,⟨Z657,Z1550,(R (R Z2907 u119 119) u128 128),Z3973⟩,⟨(R u82 Z914 82),Z1900,Z3323,Z4049⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4140,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1200,Z2250,Z3741⟩,⟨(R Z510 u66 66),Z1394,(R u98 (R u82 Z2587 82) 98),Z3921⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2958,Z3993⟩,⟨(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),Z3446,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1065,Z2088,Z3506⟩,⟨⟨Z333,(R Z4167 u124 124),Z333,Z333⟩,Z1234,Z2341,Z3814⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R u80 Z819 80),(R Z1770 u51 51),(R u59 Z3080 59),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4109,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u98 Z2145 98),Z3602⟩,⟨Z352,(R u18 Z1299 18),Z2369,Z3874⟩,⟨Z632,Z1510,Z2781,Z3961⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),Z4036⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,(R (R Z2219 u111 111) u123 123),Z3680⟩,⟨(R u65 Z440 65),(R u59 Z1350 59),Z2488,Z3907⟩,⟨Z667,(R (R Z1627 u16 16) u31 31),(R (R Z2911 u104 104) u128 128),Z3978⟩,⟨Z948,(R u40 (R u34 Z1906 34) 40),Z3331,Z4053⟩⟩,⟨⟨⟨Z302,Z4146,Z302,Z302⟩,Z1212,Z2258,Z3760⟩,⟨Z518,Z1406,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3925⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),Z2972,Z3997⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3456,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1075,Z2102,Z3542⟩,⟨Z340,Z1262,Z2345,Z3830⟩,⟨Z565,(R u125 Z1480 125),(R u125 Z2743 125),Z3947⟩,⟨(R u80 Z823 80),(R u115 Z1789 115),(R u127 (R u125 Z3152 125) 127),Z4023⟩⟩,⟨⟨⟨Z184,Z4113,Z184,Z184⟩,Z1132,(R u98 Z2158 98),Z3616⟩,⟨(R u80 Z387 80),(R u18 Z1308 18),Z2375,Z3879⟩,⟨Z638,Z1525,Z2794,Z3965⟩,⟨(R u82 Z901 82),Z1868,(R u125 Z3211 125),Z4040⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4131 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1188,Z2229,Z3697⟩,⟨(R u65 Z449 65),Z1369,Z2541,Z3913⟩,⟨(R Z694 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2922,Z3982⟩,⟨(R u115 Z962 115),(R u98 Z1936 98),Z3341,Z4057⟩⟩,⟨⟨⟨Z310,(R Z4150 u124 124),Z310,Z310⟩,Z1216,(R (R Z2299 u47 47) u61 61),Z3764⟩,⟨Z539,Z1413,Z2647,Z3929⟩,⟨(R u80 Z807 80),(R u34 (R Z1729 u2 2) 34),(R Z3013 u124 124),Z4007⟩,⟨Z1023,(R u40 Z2017 40),Z3463,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4100 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),Z2111,Z3560⟩,⟨Z344,Z1274,Z2359,Z3854⟩,⟨Z615,(R u125 Z1493 125),Z2757,Z3951⟩,⟨(R u80 Z829 80),Z1794,(R u127 (R u125 Z3162 125) 127),Z4027⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4117,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3620⟩,⟨(R u1 Z414 1),(R u82 Z1323 82),Z2379,Z3897⟩,⟨Z647,Z1539,Z2859,Z3969⟩,⟨(R u82 Z907 82),Z1882,Z3317,Z4045⟩⟩,⟨⟨⟨Z275,Z4136,Z275,Z275⟩,Z1192,Z2236,Z3733⟩,⟨Z460,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3917⟩,⟨Z735,(R u80 Z1646 80),(R u125 Z2945 125),Z3986⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z3427,Z4062⟩⟩,⟨⟨⟨Z318,Z4159,Z318,Z318⟩,Z1223,(R Z2324 u111 111),Z3799⟩,⟨Z545,Z1425,(R u115 Z2679 115),Z3933⟩,⟨(R u80 Z811 80),(R u98 Z1735 98),(R u63 (R u59 Z3025 59) 63),Z4011⟩,⟨Z1038,(R u40 Z2021 40),Z3488,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4085,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,Z2064,Z3498⟩,⟨⟨Z330,Z4164,Z330,Z330⟩,Z1228,Z2333,Z3808⟩,⟨Z554,(R Z1446 u124 124),Z2719,Z3939⟩,⟨(R u80 Z816 80),(R u98 Z1742 98),(R u59 Z3073 59),Z4016⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R u34 Z2126 34),Z3594⟩,⟨Z349,(R u18 Z1290 18),Z2365,Z3866⟩,⟨Z628,Z1503,Z2776,Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u125 Z3175 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4123,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1179 u95 95) u119 119),Z2205,Z3641⟩,⟨(R u1 Z423 1),Z1337,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3903⟩,⟨Z658,Z1551,(R (R Z2908 u104 104) u119 119),Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),Z1901,Z3325,Z4050⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4143,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1202,Z2253,Z3756⟩,⟨Z512,Z1400,(R u115 Z2623 115),Z3922⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1666 1) 34),(R Z2962 u123 123),Z3994⟩,⟨(R u82 Z998 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3447,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1071,Z2091,Z3536⟩,⟨Z334,Z1235,Z2342,Z3817⟩,⟨Z558,(R (R Z1470 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u80 Z820 80),Z1777,(R u59 Z3081 59),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4110,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u98 Z2148 98),Z3613⟩,⟨Z353,(R u18 Z1302 18),Z2370,Z3875⟩,⟨Z633,Z1513,Z2782,Z3962⟩,⟨(R u18 Z887 18),Z1852,(R (R Z3200 u61 61) u64 64),Z4037⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4128,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,(R (R Z2221 u111 111) u123 123),Z3682⟩,⟨(R u65 Z443 65),(R u59 Z1351 59),(R Z2512 u51 51),Z3908⟩,⟨Z668,(R (R Z1628 u31 31) u64 64),Z2912,(R Z3979 u124 124)⟩,⟨(R u115 Z952 115),(R u40 (R u34 Z1918 34) 40),Z3335,Z4054⟩⟩,⟨⟨⟨Z305,Z4147,Z305,Z305⟩,Z1213,(R Z2273 u124 124),Z3761⟩,⟨Z519,Z1407,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3926⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1692 65) 98),Z2977,Z3998⟩,⟨(R u82 Z1009 82),(R u40 Z2013 40),Z3458,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4097,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1077 18),Z2103,Z3543⟩,⟨Z341,Z1264,Z2356,Z3832⟩,⟨(R Z588 u16 16),(R u125 Z1482 125),(R u125 Z2744 125),Z3948⟩,⟨(R u80 Z824 80),Z1790,(R u127 (R u125 Z3153 125) 127),Z4024⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4114,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3617⟩,⟨(R Z402 u104 104),(R u82 Z1316 82),Z2376,Z3881⟩,⟨Z643,Z1528,Z2795,Z3966⟩,⟨(R u82 Z902 82),Z1874,(R u125 Z3212 125),Z4041⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1189,Z2230,Z3703⟩,⟨(R u65 Z450 65),Z1375,(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨(R Z695 u16 16),(R (R Z1632 u16 16) u64 64),(R u59 Z2928 59),Z3983⟩,⟨(R u115 Z963 115),(R u98 Z1937 98),Z3375,Z4058⟩⟩,⟨⟨⟨Z314,Z4151,Z314,Z314⟩,Z1217,(R (R Z2300 u47 47) u61 61),Z3765⟩,⟨Z541,Z1418,Z2665,Z3930⟩,⟨(R u80 Z808 80),(R u98 Z1730 98),(R Z3017 u124 124),Z4008⟩,⟨Z1025,(R u40 Z2018 40),Z3464,(R Z4077 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4101,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1095 18),Z2115,Z3561⟩,⟨Z345,Z1277,Z2361,Z3855⟩,⟨Z618,(R Z1494 u95 95),Z2761,Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u127 (R u125 Z3163 125) 127),Z4029⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4119,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1158,(R u59 Z2173 59),Z3632⟩,⟨(R u1 Z415 1),(R u82 Z1325 82),Z2380,Z3899⟩,⟨Z651,Z1540,(R (R Z2881 u55 55) u64 64),Z3970⟩,⟨(R u82 Z909 82),Z1893,Z3318,Z4046⟩⟩,⟨⟨⟨Z281,Z4137,Z281,Z281⟩,Z1196,Z2240,Z3735⟩,⟨Z491,(R Z1391 u123 123),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1649 80),(R u125 Z2955 125),Z3988⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z3428,(R Z4063 u124 124)⟩⟩,⟨⟨⟨Z319,(R Z4160 u124 124),Z319,Z319⟩,Z1224,Z2329,Z3800⟩,⟨Z547,Z1426,(R u115 Z2680 115),Z3935⟩,⟨(R u80 Z812 80),(R u98 Z1736 98),(R u63 (R u59 Z3030 59) 63),Z4012⟩,⟨Z1039,(R u40 Z2026 40),Z3489,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
