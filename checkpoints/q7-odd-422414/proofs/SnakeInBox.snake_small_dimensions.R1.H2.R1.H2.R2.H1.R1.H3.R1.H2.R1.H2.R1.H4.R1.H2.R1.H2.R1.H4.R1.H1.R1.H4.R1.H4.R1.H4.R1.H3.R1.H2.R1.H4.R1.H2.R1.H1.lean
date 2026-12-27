import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241680498) (lf 90119) (lf 90119)) (lf 88859811120682653817520134) (lf 113813212455051) (lf 16443580633)) (node (node (lf 17043571204103) (lf 868419) (lf 17043571204103) (lf 17043571204103)) (lf 96768768688270) (lf 8855446076609906966672) (lf 3260709)) (node (lf 954862087519248530) (lf 16443154581) (lf 68725987057755) (lf 3309923)) (node (lf 10478164998020038606860) (lf 1441187618913452080) (lf 15638257833) (lf 113259898847256))) (node (node (node (lf 4764803079) (lf 133052584837166) (lf 4764803079) (lf 4764803079)) (lf 12416589993) (lf 14832771277) (lf 1711436585663037500)) (node (node (lf 96217938911371) (lf 138552290541646) (lf 96217938911371) (lf 96217938911371)) (lf 62125695639569) (lf 5704933397) (lf 3359035)) (node (lf 48932092846103) (lf 11511025036863824265240) (lf 123709890863261) (lf 3441009)) (node (lf 15100797081) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 13087506460))) (node (node (node (lf 900812294115631238) (lf 105565599039546) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 114363102478478) (lf 3326211)) (node (node (lf 14026940559) (lf 15435874405) (lf 14026940559) (lf 14026940559)) (lf 132504104607889) (lf 14161600663) (lf 3227973)) (node (lf 50029725442059) (lf 1548349) (lf 15101305041) (lf 3416479)) (node (lf 1008911880251736216) (lf 127007486189767) (lf 132507057660081) (lf 13087522846))) (node (node (node (lf 13624369291) (lf 119859653066816) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 132505178595533) (lf 3211543)) (node (node (lf 14161191059) (lf 16912449642) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 1777817) (lf 3211609)) (node (lf 120407060603019) (lf 103916399599773) (lf 7047274567) (lf 119856431841296)) (node (lf 1384611) (lf 15638012103) (lf 16309313747) (lf 12886237248)))) (node (node (node (node (lf 9518817198302440800262) (lf 102266258800686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1035920284480454790) (lf 981896882577490058) (lf 16376463544)) (node (node (lf 43433863553039) (lf 16241279043) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622125) (lf 63228026200147) (lf 3211559)) (node (lf 30238650343447) (lf 3825655831) (lf 68725987057741) (lf 3342697)) (node (lf 157232243359758) (lf 12953526449) (lf 59930564976683) (lf 15369175064))) (node (node (node (lf 4764917767) (lf 548918) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 14832738445) (lf 16980549869)) (node (node (lf 113810124955783) (lf 126458467762266) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 14564368595) (lf 3522875)) (node (lf 12416393367) (lf 12953526425) (lf 9298167940976811344028) (lf 3539313)) (node (lf 10537345169) (lf 1679561) (lf 139104396091565) (lf 15369207836))) (node (node (node (lf 5033271307) (lf 119859250413626) (lf 5033271307) (lf 5033271307)) (lf 3288703019) (lf 53331750412365) (lf 3547567)) (node (node (lf 1543675923) (lf 16107044965) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 14094483606) (lf 3162439)) (node (lf 32437673615371) (lf 68723839311931) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 352291) (lf 127007486173319) (lf 132506990543024) (lf 10604027934))) (node (node (node (lf 9887797121270329483274) (lf 131954281152576) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349391) (lf 114912858284177) (lf 3391773)) (node (lf 12013756563) (lf 7852171315) (lf 1794139) (lf 3490139)) (node (lf 102815008776331) (lf 139101174472877) (lf 128108608413863) (lf 9664544784)) (node (lf 1482921) (lf 15638143177) (lf 13724904574675183108148) (lf 14630469667)))) (node (node (node (node (lf 1597575) (lf 113261375242286) (lf 1597575) (lf 1597575)) (lf 3825541159) (lf 7315497035) (lf 2072795)) (node (node (lf 43432789794823) (lf 119860592590926) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622097) (lf 16309199059) (lf 3408175)) (node (lf 10268893331) (lf 3691307031) (lf 123709890977997) (lf 3506539)) (node (lf 10671546511) (lf 680003) (lf 1630361895557480490) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 15033172022) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 44535523139599) (lf 16980484285)) (node (node (lf 7600770206283894702214) (lf 138553095848026) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751783057) (lf 16443449557) (lf 3408193)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 1585320401323098192) (lf 3211639)) (node (lf 15100780689) (lf 1876173) (lf 1080994217999302828) (lf 133051376877596))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 53331750412305) (lf 3195149)) (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 1549287205720621080) (lf 3359055)) (node (lf 50031738707979) (lf 68723839311925) (lf 860261) (lf 10939924496)) (node (lf 1400995) (lf 7047028807) (lf 7852679267) (lf 133051511095326))) (node (node (node (lf 112710479093899) (lf 13826023502) (lf 112710479093899) (lf 112710479093899)) (lf 1360112928808026126) (lf 132506252353741) (lf 3408159)) (node (lf 1220629) (lf 7852236853) (lf 1558296054712582170) (lf 3375457)) (node (lf 8043618172539944263818) (lf 9298023808194401697964) (lf 127558852591782) (lf 85772107743256)) (node (lf 1876149) (lf 58829979623499) (lf 16980549845) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 15369355310) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 14027432139) (lf 1794235)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 16309182611) (lf 3162419)) (node (lf 10671546503) (lf 35737953558569) (lf 121510733389981) (lf 3342701)) (node (lf 12953313437) (lf 1728707) (lf 68726792478797) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 868406) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 1504245711217672206) (lf 3195139)) (node (node (lf 44533509398541) (lf 15033253984) (lf 44533509398541) (lf 44533509398541)) (lf 132504104607917) (lf 9003002018649834406036) (lf 3522881)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 193520556769360) (lf 3187075)) (node (lf 15101075609) (lf 43435608825863) (lf 1657386792527921200) (lf 95668115193886))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 62128917192777) (lf 3457297)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 133602810945683) (lf 15101272265) (lf 3539279)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 1908965) (lf 105562780467216)) (node (lf 434211) (lf 5973286921) (lf 7718199347) (lf 442403))) (node (node (node (lf 774704907479523466) (lf 15033983072) (lf 774704907479523466) (lf 774704907479523466)) (lf 96218744414351) (lf 123709085524113) (lf 3522847)) (node (lf 10182981059645553156114) (lf 12685090997) (lf 990912328639266970) (lf 3514795)) (node (lf 33537051025429) (lf 1441187618913452080) (lf 16175145191) (lf 10200989720)) (node (lf 56628003282983) (lf 99739700883462732043010058) (lf 942183) (lf 1335402))))) (node (node (node (node (node (lf 155655) (lf 16912449571) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 120410416439435) (lf 16443580601)) (node (node (lf 43431850270727) (lf 1597546) (lf 43431850270727) (lf 43431850270727)) (lf 96768768655502) (lf 8855446076609906933904) (lf 3309861)) (node (lf 1237015) (lf 9002857885867424759956) (lf 53332555816989) (lf 3178857)) (node (lf 8117414155484147122316) (lf 106115557171377) (lf 16175145161) (lf 119856968712216))) (node (node (node (lf 1543626759) (lf 138550143057966) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 15906513101) (lf 1711436585662906428)) (node (node (lf 113810124955787) (lf 123159932829786) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446929) (lf 6241853525) (lf 3391803)) (node (lf 10330428896601853558792) (lf 12953526453) (lf 139103053717661) (lf 3457393)) (node (lf 12953313425) (lf 1646787) (lf 110016824868412175078228012) (lf 113260167282716))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 837765199746654370) (lf 114363102445710) (lf 3350935)) (node (node (lf 14027202705) (lf 15436914790) (lf 14027202705) (lf 14027202705)) (lf 8855234388183685070992) (lf 14497235142) (lf 3260741)) (node (lf 50031738724379) (lf 35738222026805) (lf 15101272273) (lf 3473789)) (node (lf 1008911880251703440) (lf 15503794375) (lf 132506789224625) (lf 113260301500446))) (node (node (node (lf 13624500363) (lf 123158187999296) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 114912858316945) (lf 3424537)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 15101272277) (lf 3359067)) (node (lf 120409073885339) (lf 106115557138589) (lf 7047274535) (lf 123154966773776)) (node (lf 1417379) (lf 13490512009) (lf 1099011914909499570) (lf 1597603)))) (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 1035923583015338118) (lf 981897982089117834) (lf 16376332472)) (node (node (lf 25840603750411) (lf 16241942642) (lf 25840603750411) (lf 25840603750411)) (lf 26941189365777) (lf 63228026183699) (lf 3244331)) (node (lf 30238650327059) (lf 30239992635415) (lf 68725987057693) (lf 3359083)) (node (lf 157232243326990) (lf 106115490054320) (lf 1630362445917470794) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 1597494) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 15906480269) (lf 16980549853)) (node (node (lf 113811198697607) (lf 14630600794) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783081) (lf 14832804051) (lf 3326269)) (node (lf 12416393365) (lf 12416524441) (lf 9298167940976811278492) (lf 3309941)) (node (lf 12953297049) (lf 1745097) (lf 132507057627309) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 123157785346106) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 53331750412361) (lf 3383707)) (node (node (lf 1812111379) (lf 16108003440) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 1777753) (lf 3211591)) (node (lf 50029859659787) (lf 68723570860085) (lf 1035953273856082082) (lf 83572547584016)) (node (lf 417827) (lf 15503777927) (lf 132506722107568) (lf 126454441230366))) (node (node (node (lf 9887797121271134789642) (lf 133053792796736) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899417126) (lf 132506252353743) (lf 3490077)) (node (lf 14161240211) (lf 4094107701) (lf 51133398212635) (lf 3539291)) (node (lf 120407194820747) (lf 139101174472861) (lf 127008828350631) (lf 131951059927056)) (node (lf 1876137) (lf 14564270217) (lf 16980549875) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 7315529805) (lf 2072763)) (node (node (lf 43433863667727) (lf 123159127523406) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446959) (lf 14295916691) (lf 3457327)) (node (lf 10671562903) (lf 11437233557518980268054) (lf 139103322218715) (lf 3539307)) (node (lf 87421510402190) (lf 811075) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 827446) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 1504246261309063238) (lf 1139544861982818492)) (node (node (lf 7600842263877932630150) (lf 15033213024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132504104607919) (lf 14564368533) (lf 3440961)) (node (lf 1269787) (lf 1414163272303001642) (lf 1585320401323098192) (lf 3252619)) (node (lf 15101075613) (lf 1876181) (lf 1135037413527748780) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 12483117114) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 62127843434513) (lf 3293453)) (node (node (lf 5570224147) (lf 16913309820) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 15101272277) (lf 3408207)) (node (lf 85231410240267290920763402) (lf 68723839311917) (lf 893029) (lf 95667175669776)) (node (lf 1466531) (lf 5973352521) (lf 7852679251) (lf 138549069316126))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510375) (lf 123709085556881) (lf 3440927)) (node (lf 15944596496403) (lf 12416622771) (lf 12765561280206010400794) (lf 3408225)) (node (lf 8043618171440365453450) (lf 9298010295745849426076) (lf 127008761233574) (lf 86871619387416)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 16980549813) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 126455514972206) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 14832738507) (lf 138554707230906)) (node (node (lf 113809185431687) (lf 13825294414) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672337) (lf 8929206032956583854226) (lf 3309875)) (node (lf 711652314142883974) (lf 35737953558553) (lf 139103322218709) (lf 3285391)) (node (lf 15100797085) (lf 1859779) (lf 68726792478765) (lf 10469425180))) (node (node (node (lf 13356032135) (lf 16107044918) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 114912858267791) (lf 3227907)) (node (node (lf 10035389073414974177288) (lf 131956428636256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132503030833297) (lf 14564352199) (lf 3547567)) (node (lf 50029859676187) (lf 12685107371) (lf 1585320401323098192) (lf 3219847)) (node (lf 15101075601) (lf 56630151012359) (lf 1657386792527724592) (lf 10603642910))) (node (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 53331750363153) (lf 3522833)) (node (node (lf 82814444134824463330082835) (lf 138553901154406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837768498751226002) (lf 1843417) (lf 3162451)) (node (lf 102814874558611) (lf 106115557187765) (lf 1941733) (lf 9664225296)) (node (lf 368681) (lf 7047028745) (lf 16443662563) (lf 1335350))) (node (node (node (lf 1171471) (lf 1876163) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 132505178546321) (lf 3178789)) (node (lf 99516339626131) (lf 12416622741) (lf 1810525) (lf 3539297)) (node (lf 51131384569883) (lf 175926223011896) (lf 132506789404873) (lf 102264782405656)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 942135) (lf 16107044899))))) (node (node (node (node (node (lf 286727) (lf 16912769148) (lf 286727) (lf 286727)) (lf 127005338427527) (lf 981897982156300482) (lf 15638143161)) (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (lf 96218677297294) (lf 8855446076609772716176) (lf 3326245)) (node (lf 17044108140563) (lf 3825655859) (lf 68725718605853) (lf 3211625)) (node (lf 1302559) (lf 12953559225) (lf 16175145129) (lf 123155503644696))) (node (node (node (lf 4764852231) (lf 12482723894) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 14027432077) (lf 1711436585126035516)) (node (node (lf 113811198697611) (lf 14630559834) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783085) (lf 7852466261) (lf 3473723)) (node (lf 10330573028832560988180) (lf 12416622745) (lf 139103053652125) (lf 3482023)) (node (lf 15100797073) (lf 1679555) (lf 110016824881924623227781164) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 783720904639398026) (lf 113813011087502) (lf 3482023)) (node (node (lf 7674638247921714299016) (lf 868453) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 14497235094) (lf 3293509)) (node (lf 32437673615379) (lf 35738222026797) (lf 123709823844560) (lf 3506557)) (node (lf 1008911880117485712) (lf 15503843527) (lf 132506990739664) (lf 119857371365406))) (node (node (node (lf 7453250302387237781643) (lf 126456722931776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 123709085573321) (lf 3522841)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 4094074931) (lf 15101272265) (lf 3391835)) (node (lf 102815008776339) (lf 139101174472885) (lf 128108608643271) (lf 9664503824)) (node (lf 1482915) (lf 14564335817) (lf 2007157) (lf 13825064995)))) (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1679437) (lf 15571026104)) (node (node (lf 43432789794827) (lf 16912449603) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622121) (lf 12470512450370236071954) (lf 3309867)) (node (lf 30238650327047) (lf 3691405351) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 10671579287) (lf 581699) (lf 1630362445917470762) (lf 10201415704))) (node (node (node (lf 79187223900077411688054791) (lf 13825065014) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831877675) (lf 8707854109071898132620) (lf 16980549821)) (node (node (lf 113811198828687) (lf 131956025983066) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 16443416787) (lf 3350935)) (node (lf 14563877013) (lf 864792845361676440) (lf 9298154428528259072156) (lf 3342709)) (node (lf 15100780697) (lf 1876169) (lf 139104127393965) (lf 10469851164))) (node (node (node (lf 5033287691) (lf 12483076154) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 44535523123217) (lf 3424519)) (node (node (lf 3422724115) (lf 16241279077) (lf 3422724115) (lf 3422724115)) (lf 32439284441139) (lf 53332287332377) (lf 3342663)) (node (lf 50031738740763) (lf 68723570860077) (lf 1089996469384528034) (lf 85771570872336)) (node (lf 811043) (lf 8486430125394151096454) (lf 1085497268139327664) (lf 10604068894))) (node (node (node (lf 86321394720907) (lf 138551351017536) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417102) (lf 123709085573265) (lf 3522845)) (node (lf 14161436819) (lf 7852204085) (lf 1558296054712647754) (lf 3244381)) (node (lf 120409073901723) (lf 139100905906333) (lf 127558852821190) (lf 133050571571216)) (node (lf 1482925) (lf 1663051) (lf 16443662549) (lf 15033172003)))) (node (node (node (node (lf 1335435) (lf 123156980039726) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 5436448781) (lf 1990875)) (node (node (lf 81605370723237347941498886) (lf 13825253454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688721) (lf 16309248211) (lf 3506479)) (node (lf 10268893319) (lf 1515577) (lf 123709890977949) (lf 3244397)) (node (lf 10671595673) (lf 1630403) (lf 68727060930667) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 1876022) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 1504246261309063182) (lf 3162371)) (node (node (lf 1187857) (lf 15369764960) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 16443482325) (lf 3473729)) (node (lf 17044376608787) (lf 1414163272303001626) (lf 193520556802136) (lf 3342711)) (node (lf 12953264273) (lf 1026937276964864194) (lf 1974385) (lf 10603487262))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 62128917192781) (lf 3326221)) (node (node (lf 3422773267) (lf 15435907174) (lf 3422773267) (lf 3422773267)) (lf 92487031301390908245950482) (lf 1777877) (lf 3457359)) (node (lf 87421711769747) (lf 68723839311901) (lf 958565) (lf 9664118800)) (node (lf 1859747) (lf 7047094345) (lf 7852679219) (lf 11677319203))) (node (node (node (lf 112711552868493) (lf 14631329882) (lf 112711552868493) (lf 112711552868493)) (lf 97318524510351) (lf 132505178579089) (lf 3473695)) (node (lf 29138736029715) (lf 12685058227) (lf 1558295504352788506) (lf 3473761)) (node (lf 8043618172539877081226) (lf 1581121) (lf 1908841) (lf 10200834072)) (node (lf 1368103) (lf 50033081278475) (lf 16443416757) (lf 15436374118)))) (node (node (node (node (lf 873787397950750854) (lf 11677810734) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524455) (lf 15906480331) (lf 2072701)) (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 5973385299) (lf 3359031)) (node (lf 1253401) (lf 35737953542169) (lf 123709890928797) (lf 3375473)) (node (lf 10671562897) (lf 630857) (lf 68727060930637) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 16241279030) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664843) (lf 114363102478534) (lf 3260675)) (node (node (lf 10035389090457605750796) (lf 133055940280416) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132504104607913) (lf 14564352151) (lf 3178821)) (node (lf 50029725442067) (lf 12550758555) (lf 123709890961617) (lf 3375485)) (node (lf 864778000343957648) (lf 12027736542807803314182) (lf 1657386792259289136) (lf 102265185058846))) (node (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 62128917192721) (lf 3424531)) (node (node (lf 10134659219) (lf 16107044970) (lf 10134659219) (lf 10134659219)) (lf 1089970077883973778) (lf 15101272217) (lf 3277139)) (node (lf 120407060603027) (lf 106115557187757) (lf 2007269) (lf 13087408144)) (node (lf 434221) (lf 14027399367) (lf 16443662547) (lf 12482723875))) (node (node (node (lf 17043571204107) (lf 15435874371) (lf 17043571204107) (lf 17043571204107)) (lf 96768768688294) (lf 8265082710607389065360) (lf 3195173)) (node (lf 954848893111279762) (lf 16443187381) (lf 53332555817045) (lf 3162467)) (node (lf 10478020865789331144716) (lf 175926223011888) (lf 132506789404841) (lf 105563317338136)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 843831) (lf 16107462768))))) (node (node (node (node (node (lf 548871) (lf 11677384750) (lf 548871) (lf 548871)) (lf 783718705347707014) (lf 927853687049044106) (lf 16376463576)) (node (node (lf 43432789811215) (lf 16107724912) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 1728595) (lf 3162407)) (node (lf 17044108140551) (lf 3825655847) (lf 68725987057749) (lf 3309929)) (node (lf 157232243359766) (lf 12953559217) (lf 8855486620552901755048) (lf 10201374744))) (node (node (node (lf 2617434119) (lf 12885426230) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 15906611405) (lf 14020088509751603462204)) (node (node (lf 96217938911367) (lf 15369715802) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 7852433429) (lf 3506491)) (node (lf 10330573028832560988168) (lf 12953526441) (lf 9298167940976811344076) (lf 3506545)) (node (lf 15101075615) (lf 1745091) (lf 139104396091597) (lf 123155772080156))) (node (node (node (lf 1006739467) (lf 113262180548666) (lf 1006739467) (lf 1006739467)) (lf 837764100167843978) (lf 1712209) (lf 3514795)) (node (node (lf 1204243) (lf 1876074) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 14497136790) (lf 3342661)) (node (lf 50029859659795) (lf 35738222026781) (lf 1859683) (lf 3539325)) (node (lf 319523) (lf 13893165191) (lf 132506990739632) (lf 123155906297886))) (node (node (node (lf 1155085) (lf 12885770304) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 132505178595529) (lf 3244315)) (node (node (lf 14161207443) (lf 138554706460786) (lf 14161207443) (lf 14161207443)) (lf 3557187605) (lf 15101272217) (lf 3473755)) (node (lf 120407194820755) (lf 106115557073053) (lf 128108608643239) (lf 126453501706256)) (node (lf 1417385) (lf 15638077641) (lf 68727329415221) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 13087653934) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 6241755211) (lf 2072819)) (node (node (lf 25840603750407) (lf 16913031292) (lf 25840603750407) (lf 25840603750407)) (lf 26941189333009) (lf 14698586323) (lf 3359023)) (node (lf 10256632912558071889926) (lf 3691405335) (lf 123709890978005) (lf 3457387)) (node (lf 10671579279) (lf 614467) (lf 1630362445917274154) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 14630469686) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 1695823) (lf 16980484317)) (node (node (lf 6420178585566483398790) (lf 133055537627226) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849705) (lf 14832836821) (lf 3375425)) (node (lf 14564139161) (lf 1531963) (lf 1843297) (lf 3162487)) (node (lf 12953297041) (lf 1745101) (lf 1135039063399366828) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 15369453626) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 62128917192783) (lf 3326217)) (node (node (lf 1812127763) (lf 16242221170) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 53332287234073) (lf 3162443)) (node (lf 50031738707987) (lf 68723570860061) (lf 827491) (lf 86871082516496)) (node (lf 1368227) (lf 5973286983) (lf 1990771) (lf 131951999451166))) (node (node (node (lf 112709673787531) (lf 13825065027) (lf 112709673787531) (lf 112709673787531)) (lf 1360113478899384334) (lf 132505178595473) (lf 3359007)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 1558296054712647706) (lf 3318163)) (node (lf 8043618172539944263826) (lf 7084401006900703232156) (lf 127558852821158) (lf 138548129792016)) (node (lf 1876141) (lf 50033081294923) (lf 16443662517) (lf 15033720928)))) (node (node (node (node (lf 1597579) (lf 11677769774) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 7315628109) (lf 1990843)) (node (node (lf 96216999387275) (lf 15369617486) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 14698569875) (lf 3522863)) (node (lf 10671546515) (lf 35737953558581) (lf 121510733455517) (lf 3309933)) (node (lf 10671595665) (lf 1663171) (lf 62129722712141) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 15435874358) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 1504246261309030414) (lf 3187075)) (node (node (lf 26939175854093) (lf 126458870415456) (lf 26939175854093) (lf 26939175854093)) (lf 106114751766673) (lf 16443416725) (lf 3506497)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 193520556802128) (lf 3449251)) (node (lf 15100747921) (lf 1630279) (lf 1657386792527921232) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 53331750395921) (lf 3244303)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 14564368537) (lf 3490127)) (node (lf 87421711769739) (lf 68723570810909) (lf 1876195) (lf 102264245534736)) (node (lf 368675) (lf 7047159881) (lf 64329148424243) (lf 11678277678))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 97318524477583) (lf 132506252353737) (lf 3490079)) (node (lf 46731190542357) (lf 16443154611) (lf 121510733439179) (lf 3490145)) (node (lf 1286173) (lf 1441187618913452080) (lf 13282128667113555558440) (lf 95667712540696)) (node (lf 30239724216359) (lf 58829979607051) (lf 9298262528114529304756) (lf 868387)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 13758980237) (lf 1711436585663037532)) (node (node (lf 113811198713999) (lf 133054732320846) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 7852433491) (lf 3211577)) (node (lf 31337759301653) (lf 35737953443865) (lf 139103322218701) (lf 3408241)) (node (lf 12953313433) (lf 696393) (lf 68727060930605) (lf 105563585773596))) (node (node (node (lf 9740205152083120300038) (lf 16912449590) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102815948431499) (lf 936862535504150670) (lf 3293443)) (node (node (lf 10035389090457605750792) (lf 138553498501216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030800529) (lf 14564253847) (lf 3195205)) (node (lf 32437539397643) (lf 846779546229620890) (lf 15101305049) (lf 3391869)) (node (lf 1008893188419813520) (lf 13893181639) (lf 132507057856689) (lf 105563719991326))) (node (node (node (lf 11476885643) (lf 113262583201856) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 123709085573325) (lf 3326229)) (node (node (lf 10403094675) (lf 16241279082) (lf 10403094675) (lf 10403094675)) (lf 1089973376418857106) (lf 1777865) (lf 3293523)) (node (lf 102814874558603) (lf 103916399665309) (lf 1892455) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 134706483716307) (lf 12483584058))) (node (node (node (lf 43431850270731) (lf 15436636262) (lf 43431850270731) (lf 43431850270731)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 3227941)) (node (lf 954862087250813074) (lf 16443220149) (lf 53332555817037) (lf 3195235)) (node (lf 10478164998020038606868) (lf 175926222979120) (lf 15638257865) (lf 13087473688)) (node (lf 56628003266567) (lf 120410416455883) (lf 205616325640246) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2052474c4950985 0x202a475c763052a 0x1d62476c2950546 0x23b647687530526) (w 0x130a477c3e50769 0x1d2433748f1876e 0x1aba47ac6af11e7 0x23d41be48f78e92)) (q (w 0x23ee0a6818691f3 0x1ada47ec6490d71 0x23fe33b837f0c8e 0x1a3a480c14d1095) (w 0x23cc37849038e92 0x14e4483c18b120b 0x242e48285389213 0x1d3a350c7490d41))) (q (q (w 0x61a486c7cf08ba 0x23dc347490f9216 0x244601884428d1f 0x110c489c41911dd) (w 0x245e3a4871c922b 0x246623184690769 0x19e248dc4010769 0x1ccc38a491d8c92)) (q (w 0x168e1d085a30d82 0xdfa38ac9030e39 0x1c9433a491f8526 0xd1c3d749218d26) (w 0x249622e85389247 0x1112493c14d0311 0x8c41364915922a 0x24ae3dc87bd1253)))) (q (q (q (w 0xb5433d87390d31 0xd241bc469983be 0x172c21185c6925b 0xf741f284c6925f) (w 0x24ce49081889263 0xb6a49ac1090315 0x1a84357493785e6 0xd241bd83331273)) (q (w 0x1914349826e9277 0x24fe0c58675127b 0x1bca4a0c5790b8d 0x14dc4a1c73f0e82) (w 0x201c056882c928b 0x208c050801c928f 0x1cf24a4c805111e 0x1be437b494b8c96))) (q (q (w 0x14dc4a7c6b7129b 0x1b5639286d492a3 0x1a5436bc6f90dad 0x25564a5866e92a7) (w 0x1ac24abc9050a6d 0xdf24acc73f0e82 0x256e37b86470d6e 0x25760ae81610039)) (q (w 0x1bc44afc7490dc5 0x258e32386a692c3 0x19c44b2c7410d45 0x258e4b186e892cf) (w 0x21143ef895d1091 0x21d43f5801c92bb 0x58c0ad815f0fd7 0x257c39e416392ba))))) (q (q (q (q (w 0x2014447801c90eb 0x21743f0801c92bb 0x1fbc43c801c8fc3 0x21143ef801c8fdf) (w 0x25a61e2843c8fbf 0x25ae28f851b0769 0x1ad2349c6450d25 0x2b440a493d927a)) (q (w 0x4c0b7496d9126 0x117c1da416f82e2 0x1fc63f8801c82e3 0x1d2434e496f876a) (w 0x19be48b866e8d3b 0x25c62de86490e51 0x1f6c00e46b98d72 0x192434b47db9056))) (q (q (w 0x25d611e828092e7 0x19da4bbc7410e7d 0x138430546478c8e 0x25e610f81f28cef) (w 0xe824bdc0ad0501 0x20140f9497d8d7a 0x190c342480591a6 0x17ac305464383be)) (q (w 0x15742f789788d0b 0x25e60e7860b0c1a 0x5a44bfc0a10325 0xe541cc84c89303) (w 0x192c36884369307 0x2b40c949858de2 0x2626159838a930f 0x1b424c5c9430a75)))) (q (q (q (w 0x24f41be494b9296 0x26363a486d0927b 0x1d04372498f8de2 0x236c2bc88e49323) (w 0x208c15988e49327 0x265e2f58606932b 0x10dc4ccc6d50ce9 0x10f402e80ae9337)) (q (w 0x5bc032499d8886 0x1eca0b7c41b0a22 0x215a4cfc349068e 0x208a4d0c7b1068e) (w 0x62a4d1c79906aa 0x203c00e49a591fe 0x1f9c00e47d78fae 0x90414047e790e2))) (q (q (w 0x60a4d3c0a510e3 0x1eaa1b6c52506da 0x26a642887cb0272 0x26ae2ac855d0c11) (w 0x26b61f283e90b95 0x11141f284190909 0x191439149af8886 0x22fc28288a29363)) (q (w 0xebc24249b38f4e 0x1d2438549b58756 0x26de1e484428e93 0x26e61a78231066d) (w 0x171a4ddc29106fd 0x108c2d949bd8b26 0x7ac11285cb0b8e 0x27064ac837a937f)))))) (q (q (q (q (q (w 0xdea4e1c55b0b65 0x24e419a49c58d5e 0x1ce431a49c786f6 0x77c004867b1393) (w 0x8ae11582331397 0x9c2119c2870b91 0x1a3c1be49cd8462 0x18d4004468f84da)) (q (w 0x1c2c2c746358c6e 0x1c2e4bb871e8c6f 0x110a31bc64b0c6d 0x24e41be49cf8072) (w 0x274e12a824693a3 0x1a8e35187410d21 0xdec4eac939066d 0xaf41b9838a93af))) (q (q (w 0x20921b9c1e703d2 0x66443149d98636 0x277623383b493b7 0x1e92324c6490d51) (w 0x1a8439e46a9869e 0x2786285861e93bf 0x1ad2368c9170da1 0x89c14246458c8a)) (q (w 0x19163228722922f 0x1c9438749e386fe 0x95c12e828093cb 0x27a610d828093cf) (w 0x1c324f5c2310b1d 0x17042d8470d8e82 0x1c5638a826c8b83 0x1b6a4f6c5930b89)))) (q (q (q (w 0x1b3a36dc6bd0e72 0xfe435e86cf8e72 0x11ac2a243f98742 0x207c148876a93df) (w 0x27ce133829313e3 0x18924f8c8ed13e1 0xefc26349f58b2a 0x16542dd49f789b2)) (q (w 0x27ee1e2844493f3 0x1e7a4fec5110769 0x12bc1da49ff869e 0x108449884c51403) (w 0x281605684409407 0xb22503c3bf0879 0x13641da4a0983da 0xf1c2644a0b89a6))) (q (q (w 0x8ce2c98232941b 0x17da507c4ab0769 0x2846303860d05fa 0xb124fec50f13f9) (w 0x181a162c2c703ce 0x161a163c5750bca 0x284e303860b044a 0xb2411082230c19)) (q (w 0x28561418285047a 0x11120b8c46502e1 0x25c434b4a17815a 0x192c39e86248d2f) (w 0x244e486bc8c97 0xb3c4e546bd8742 0x78400e42cf859a 0x25c623b83b483c3))))) (q (q (q (q (w 0x2726303855d1421 0x14d22a5c5570a95 0xebc295495b92b6 0x1be439345298a52) (w 0x286624a84c48a57 0x89630382250c15 0x286e40380850ea9 0x14d250ec2b10501)) (q (w 0x28860c38a1f920a 0x622511c7410ce1 0xd2419a8a2592ce 0xfbc1fa86bc944f) (w 0xf9c1ee857087eb 0x28ae4b383369453 0xdea516c4db0989 0x6c423f4a2f86aa))) (q (q (w 0x28c61d783ab0a8a 0x1b8a2d9c4270b65 0x14c2325c4ed0c96 0x113c519c435131e) (w 0x28de2ca858a946b 0xbe01783e30085 0x1b921f1c5790b95 0x13c447d86e59446)) (q (w 0x11c44b84a23829a 0xfcc09d84f092e3 0x171413085b29473 0x1c943734a3b8b96) (w 0x8f40f9470f8e1e 0x28f61028203003a 0x26b42e385ab0769 0x242e4858188947f)))) (q (q (q (w 0x61a520c08708a2 0xf142644a438272 0x291e28084f0948b 0x11024f4c9e90509) (w 0x14d2524c06100b2 0x29362778a4b92c2 0x1bda527c8ed06fd 0x263c219452b8a56)) (q (w 0x16da528c5390def 0x17f44034a53889e 0x295e227881e94ab 0x1cfc3a086f30a69) (w 0x2966280861f0e7f 0x1892363c6c70741 0x111c29b4a5b92b2 0x297e378853694bb))) (q (q (w 0x298637d88fd145d 0x1312057c1b7015d 0x10f201cc4c30072 0xd421e4a63888e) (w 0x298429a4a658882 0x299e1a7833494c3 0x130a534c6d10b6d 0x14da535c039079a)) (q (w 0x113c2dd4a6d889e 0x29c626d8a1294df 0x14da539c4db0a89 0x25143124a7592c2) (w 0x1c9437a8536928b 0x14e253bc5b70e46 0x16dc39187250dea 0x109c21185448e47))))))) (q (q (q (q (q (q (w 0x15bc10e860c94f3 0x1b041d04a7b8b02 0x29f652584ec8d83 0x29fe2db870b0c3d) (w 0xce2540c5790c0d 0x6c43a94a83829a 0x5342784a8588a6 0x1b1636283a0950f)) (q (w 0x29aa544c64506f9 0x19e40c54a8b89b6 0x14da33cc6bb0206 0x11440438435131e) (w 0x1b6e36d83a0951b 0x1ba24c2c9850a71 0x23dc37146e98df2 0xf1426146e386f6))) (q (q (w 0x2a3e4ef862291ef 0x622548c5790b89 0xedc21b4a93810e 0x2a5e18d837e952b) (w 0x266e043899b0311 0x81a2a5c1d50a95 0x73c1054207839e 0x17de2ae85f68417)) (q (w 0xb722a6c1d50a99 0xe6424d42dd83a6 0x90e0e882428937 0x912123c1d1048d) (w 0x73c104424583a2 0xb7e0e982de8413 0xb6a1e6c3950799 0xe5c20442db83a6)))) (q (q (q (w 0x16c62ad85b08813 0x1012203c397080d 0xe5c2054405872e 0x244e1cb89128817) (w 0x16ba2c3c5590b0d 0x74c49b45af8ab6 0x27c61ba89f0926f 0x8e24e9c1d113a5)) (q (w 0xe341de42398392 0xff61c783fc877b 0x15da1fdc38f07f5 0x15542f445778aa2) (w 0xb560e582d48bd3 0x16822d2c5530b49 0xe4424645a18aa6 0x8de0e48236891b))) (q (q (w 0x1522100c1c70401 0x1dc1b64549839a 0x17062ad85c086db 0x280a34cc1cb0d31) (w 0x14745184a039306 0x28f60e88a3c9463 0x8aa0b7c52102dd 0xe3c1fa422b8392)) (q (w 0x28560508a1487eb 0x2231fc63f0011 0x18e400446418c82 0x18ee31d80088c73) (w 0xb2004c63d0011 0x197406d402d8c9a 0x18f633d81de81b7 0x77a326c67d03bd))))) (q (q (q (q (w 0x1a040ef465d8cfe 0x77e34181de8cf7 0xe8233ec6bf0741 0x1cc42ff43a18d86) (w 0x1a0639a85fe8cff 0x19a22ffc72f0bfd 0x1cdc33146698e82 0xb639b802c8cc7)) (q (w 0x196206dc73701b5 0x1be433546598e4a 0x196e35d865a8cd7 0x19b2332c6bb0cc9) (w 0x1ce437e466d8d76 0x1aee39c86c88d07 0x17fa343c7390d0d 0x1cec37f45ff8e72))) (q (q (w 0x194639d86508d7f 0x193231cc73b0c71 0x1cec33e464d8e76 0x18ee399863a8cfb) (w 0x1b0232ec7330cb9 0x1c6c00446c18e66 0x19ee38d867a8013 0x194a1d0c71b0741)) (q (w 0x1bbc36f46538dde 0x18fe377863e8d87 0x193a362c6ef0d89 0x1ab432a464f8d5a) (w 0x197e356865e8cab 0x1902355c6ad0d55 0x73c00e46418d5a 0x7960f2801c839f)))) (q (q (q (w 0x720eac1d50039 0x74c00e41d183a2 0x78e0f1801c83a7 0x72356c7b70039) (w 0x200400e46c98fea 0x1bbe3fe801c8dbf 0x7237cc7970039 0x1d4400e46fd8ff2)) (q (w 0x3e00781f2803b 0x7ca00ac01503e5 0x1f8c0f940198032 0x153c1c9854883e7) (w 0x1bfe43d87f08a93 0x153238dc39b0a95 0xe6c0ea454d8aae 0x7ce43d81f283ab))) (q (q (w 0x1ab22e0c4230b81 0x21fc36446ad8f82 0x1b7e44586de8d93 0x1be2377c8870ddd) (w 0x220c37e46f98f42 0x763ae801c8dfb 0x1b4a0b7c42902dd 0x50c53347259322)) (q (w 0x1cc648e88fa8e5f 0x131407289370c15 0x178c40c83b509a6 0x17b4407854b0c2e) (w 0x12444078819076a 0x1cce4078819076a 0x1cd600a800f03a5 0x148427781430f31)))))) (q (q (q (q (q (w 0x2744405473789f6 0xa1c1c4872f069e 0x109c29085c90f32 0x284c30584710a8a) (w 0x208c40484db1032 0x178c30786170596 0x204c399880f0a96 0x13cc2c486248a97)) (q (w 0x1a844af8977066e 0x202c1be86af0d62 0xa1c1c4834f0286 0x208c30b85c91012) (w 0x109c290896b0f32 0x182c238854509f6 0x1ccc40788191426 0x152c26d8487103a))) (q (q (w 0x109c2e444f39026 0x29aa39cc3890a97 0x1a6a39dc54508be 0x128416a848d0d86) (w 0x3344af87370bfa 0x19240bf872f05ce 0x188c3a3873d0cda 0x14843cc8143069e)) (q (w 0x203c39d881309f6 0x1794399881b0b9e 0x202427985eb1046 0x163a066c4db0c2e) (w 0x19142dd42d58662 0x177406644a186fa 0x162431340cd89e6 0x26444bb833709e2)))) (q (q (q (w 0x1b940c444f392ca 0x33630a80cc8c4f 0x10e434dc9990311 0x1cde02e84088e67) (w 0x270a39dc443087a 0x1d062e285cb04c2 0x190a3a8c6e509e9 0x21d4278435386a6)) (q (w 0xd3c28281430c4a 0x1e642698a308ebb 0x202440f85950eba 0x1854409881107e6) (w 0xed430b860f1046 0x1e5e40e880f1032 0x134c3d0c5ed1501 0xed406687970f6f))) (q (q (w 0x2a223cbc80f1032 0x124447b47e38692 0x3343cb84d30fe3 0x134e4078819076a) (w 0x16ea3cbc5051471 0x296c1be47f59362 0x1ff654287988ff3 0xfb41f989691021)) (q (w 0x21ee143837c9003 0x1f5a4ccca25066d 0x274600a8019001e 0x28962ba81f50ae1) (w 0x21c34dc69b0869 0x299e00681729463 0x2a1604384530d35 0x200440e4a89829a))))) (q (q (q (q (w 0x66c54487b89533 0x16541f9875d0f32 0x117c3a9881f1022 0x208c40e847308e2) (w 0x134c30786171012 0x2a6e2bc8a3a88e3 0x172c2c982870ff1 0x1d723fcc5790b8a)) (q (w 0x2a6c3cc881f0b2a 0x208c40e88190a42 0x20242388a9914e6 0x134c066860f0c2e) (w 0x11c630a8812819b 0xeec21b40cd819a 0x122c1fa43bb8106 0x134e47e837a87eb))) (q (q (w 0x10ca54cc87509dd 0x16541f9861f1296 0x16541f9864a9297 0x2a762fd88068c97) (w 0x188a54fc5f91035 0xd3c54cc1431532 0x2a8e36a84389543 0xe063a388fd0701)) (q (w 0x188c39785d709dd 0x61c47a837a8baf 0x2a9e08184c6954b 0x1c5a554c033039d) (w 0x1f5a2d0c5a10d8a 0x1414550471780ba 0x2a864bb86208faf 0x1cba555c5950b6d)))) (q (q (q (w 0x14142ec85d3151e 0x2a3e24384c48bb3 0x2ab618a85e50c15 0x33454eca9d1041) (w 0x14140a185d6955f 0x1ae635c837e8baf 0x2ac609d850509dd 0x2742559c0350991)) (q (w 0x1b6c24649d19032 0x121c1f984ec8db7 0x2ade01283bc956b 0x131255cc1f50add) (w 0x14941da4abb8226 0x190c38c45238a46 0x1c662ca861e8a4b 0x2af61db84870985))) (q (q (w 0x39c24d4abf89da 0x15b2560c4c70986 0x13ba561c3c30af6 0xf0c2b64ac5890e) (w 0x2b2606b848c958f 0x152424686c30e01 0x291c276858b01ae 0x187c39e895f0e92)) (q (w 0xb041bf880a9597 0x2b242764acd850e 0x2adc2194ac9948e 0x2b343a94ab7886a) (w 0x2adc22384510b92 0x1bac37388fd0daa 0xe8436586dd1592 0x205c56585990cfa)))))))) (q (q (q (q (q (q (q (w 0x172a1d0c3f3101a 0x253429a45998582 0x12341cf8ab6902f 0x2431c86dd0d96) (w 0x12c0128ac981ae 0x10cc21a84f109da 0x14c4378898d12be 0x1b04376850c959b)) (q (w 0x10cc02683fc8a1b 0x113c29c404d886e 0x1b06321870887fb 0x15ba376c73f0c45) (w 0x256a567c57307c2 0x142c29a4ad1868e 0x2b561e584c695a7 0x13c256bc957030d))) (q (q (w 0x11dc5574ad985aa 0xf745604adb8a8a 0xf0c5604add8756 0x15ec3a04adf8756) (w 0x40c5474ae18752 0x190c3964ae389de 0x26f614389bc95cb 0xed2573c31506f5)) (q (w 0x182228bc5190a2e 0x188c18a8ae98bca 0x1bcc47e897706f6 0x1fe422385370df6) (w 0x197434582388ff3 0x197608c8ad48473 0x25f2345c5790ff1 0x16ea026c04d0d9e)))) (q (q (q (w 0x2512368c4350da2 0x81a3fcc50b069e 0x25162b7856d0076 0x2bae1e184df098d) (w 0xdfa576c4cb0c15 0x1ec54a4aef862a 0x244a54ac193098e 0x160c1da4af18952)) (q (w 0x137c26a83b495e7 0x2bde2bf856c95eb 0x2bba563c57f158d 0x12d45084aef91fa) (w 0x2bee2bc8a8115f3 0x23be257842111dd 0x2bf61d585831421 0xd243118aad06f5))) (q (q (w 0x2c0653d894495ff 0x15da581c34906f5 0xd241be4b058e0e 0xeac1f38a10960f) (w 0x2c2e04389a49613 0x16da586c5750ad9 0x1bd44d8861f058e 0x181a163c6f312ee)) (q (w 0xeac5574b0f8be2 0x106420d8a729623 0x2c564b184ee9627 0x202a3f1c7e30b79) (w 0xb1c29b4a4f949e 0x113c58cc595162f 0x2c762f88ac09637 0xfd23fec5050ff9))))) (q (q (q (q (w 0xd244ad43f58912 0x2c864b084f0963f 0x2c5a591c44f14e9 0x27043114b25889e) (w 0x2b342bc8a56964f 0x29543ea880d1036 0x14041f98a9d0b9e 0x182252bc81d0996)) (q (w 0x14d42f786fb15de 0xa1c15d82bf13a2 0x1d4c2cc85cb1016 0x111c2278451103e) (w 0x173c3ea880d159a 0x140452a87d5953a 0x1b8a406c3f30996 0xaec2e646e38692))) (q (q (w 0x203440e45cd8b56 0xd24345480d94ae 0x2b361f28ae094af 0x183c40a880d1045) (w 0x140458d480d953a 0x2ca652a881a95df 0x2074577881f0af2 0x113c2ca8a769657)) (q (w 0x20741f987d494ef 0xe823eac8230a02 0x133c2668acb0b26 0x14041f98a9d0b9e) (w 0xdfc4de858a8743 0x1bec37888fd0e92 0x1d042e68752937b 0x26f429b844708a2)))) (q (q (q (w 0x25144e8880b0a8e 0xe843bb832b0652 0x14041f9881b0faa 0x207c30683150bde) (w 0x2cac30385e515de 0x295454e881d1046 0x205454e880d0c1e 0x17a41cf85768743)) (q (w 0x1f5608481868b9b 0xe8654e83a108e1 0x1d4a238c44f1555 0x66c0d887b91512) (w 0x202440e852d07e6 0x3341d486170a8a 0x23a440947b989d2 0x13941f387b8901b))) (q (q (w 0x2a741d08b11019a 0x3341f084e5101a 0x206a406ca9d0742 0x252c2b68a7f0ac2) (w 0x1ee440e83dd0b2a 0x17944118b110bb6 0x334272880d0c0e 0x158640983a1153a)) (q (w 0x1ee640589a3164d 0x158440dc6151539 0x6c40dd87b88ac3 0x208c2b084530ea6) (w 0x183418a86070bca 0xe8406684e5101a 0x6cc5274561953a 0x1ee62c187408ea7)))))) (q (q (q (q (q (w 0x203c2b0881f12e2 0x3341d48b111032 0x29ca2b0c3a1153a 0xe8454e80cd07ce) (w 0x151423c8752901b 0x1ad447687f48ea7 0x15143a984790366 0x183418a881d0b2a)) (q (w 0x13ec27287fd101a 0xe8406685050f32 0x15844118813153a 0x3342728ada8ea7) (w 0x207c30a875289cb 0x2a742b084fb09ca 0xe8654e860f0742 0x2a7a272c34f0bad))) (q (q (w 0xf142b6456192d2 0x1d4e2fa860a8baf 0x1e661e38911098d 0xfee4be86cf07f5) (w 0x15d42bc8aab103d 0x1ff62f883b48d9f 0x25a43cc87170885 0x14ac2dd4717878a)) (q (w 0x1c5c07384c6901b 0x2b0238bc8f7078a 0x1102488c3ab077e 0xcc103494b80b6) (w 0x26f624384c89347 0x293e14c829f0c85 0x110252ac2e30d31 0xc9c4d14a7f87da)))) (q (q (q (w 0x111c36786090ae2 0xfb41e28801088a 0x15d414385b88d9f 0x2ca2400c6090716) (w 0xd244058ad90d9e 0x185c30a88091026 0x1cb42e646cf8b2a 0x1b3a2e6c6430e12)) (q (w 0x26c4378874912be 0x187c2f286250dea 0x20742ca86f312ee 0x1b3e41183a11022) (w 0x1cae362872b0bd1 0x2a7440a86cf0a69 0x1b3e54e860f103e 0x1c5a396c41b1401))) (q (q (w 0xe8440882c7088e 0x1c5a404c81d0b2a 0x132c40f880914ba 0x1d1a38bc3a11022) (w 0x1c5c41147318e62 0x2b942f447179652 0xbc4252872a8bd3 0x2052178c6250c3e)) (q (w 0x2a7430786cf0e2e 0x107620e85c48d9f 0x1c5e230857912d2 0x20644078af51652) (w 0x202636783a11022 0x175a405c46113b9 0x15e454088f70bbe 0xed423387b8903b))))) (q (q (q (q (w 0x202440e8b288f73 0xe844088a9d0d9e 0x119e2338a068d9f 0x24da404c4990989) (w 0x8842e5481d81ca 0x25a439b8442903f 0x10743a04737878a 0x277620d8a0e883b)) (q (w 0x204a500c3c90889 0x1b3c41185011036 0x12a424d46cf902a 0x131c07388f69027) (w 0x38c5224815878a 0xcac30640eb81d6 0xf0457b481b8b02 0x208e10d82068783))) (q (q (w 0x1b3e367860f1539 0x2494503c52b0b79 0x6c43674a0f88ba 0x2a2626d86ce94bb) (w 0x2c440b88a9d8a8a 0x20641d088110d9e 0x173c4884a9f901e 0xefc3cc899c9597)) (q (w 0x2a7c557853f0336 0x20443678b1102e2 0x297440788190742 0x14b420d856094bb) (w 0x5c4544854514ba 0x204440788191622 0xcda2b0c6cf0742 0x13dc261496392c6)))) (q (q (q (w 0x2c440b883bf087a 0x203c40c83a11022 0x2a242a286cf155e 0x203c40c8b1102e2) (w 0x1b3c2b083a11022 0x14b426c854489ef 0xe844088b1102e2 0xea452e880f1032)) (q (w 0x1b3c27b8821019a 0x13de27b88210c2a 0x2a242a28acb12d5 0x204458881711042) (w 0x13dc40788190742 0x158627b860f0d9e 0x13dc2b085131539 0x20443678b1102e2))) (q (q (w 0xe8640c880f0742 0x1e5a27bc5f30c15 0x109c2e245618c4e 0x15e42b646cf876a) (w 0x297630a8a109033 0x1e2544c3270c19 0x12c42fb405380a6 0x249254ec6090963)) (q (w 0x14e2406c45d101a 0x50c2774a9f940e 0x2b2e2ba85bc955f 0x2b6601b80e7039d) (w 0x1f6a56dc501163d 0x142c5304ae582aa 0xd54285895a94c3 0x2bde0cd879a95df))))))) (q (q (q (q (q (q (w 0xdf2588c5f9106d 0x25445834b1f868e 0x118c2044b298a02 0xd3c3124b2b888a) (w 0x2cbe1138280965b 0xf1c26384a91229 0x55c5724b31941a 0x296e52d8b0695cb)) (q (w 0x27e2599c1970f35 0x5243204b358c8a 0xbb43114b37828a 0x2c1a176c35106f6) (w 0x18fa59cc34913aa 0xed259dc1470296 0x151428ec5210a3a 0x2b462818ad0967b))) (q (q (w 0x2cfe1a1831d06f5 0x20d400c80150fb5 0xcc13b88229683 0x29362818a4c9047) (w 0x2c325a0c00f1681 0xa445944b438a8e 0x5345908530968b 0x2d1e15482809643)) (q (w 0xa125a4c0a50889 0xa125a5c9e90412 0x178a4e9c28313a6 0x80c2b74b4d85b2) (w 0x2d460568442969f 0x1f6a204c4190811 0x10d20b4c16902ca 0x20d45a04b53931e)))) (q (q (q (w 0x2d561b383631683 0x9f25abc21f0411 0xd6c5a04b598406 0x50c4dc4b5b86ba) (w 0x2d7e09d818896bb 0xd3c4dc89df13e9 0x2be657c86069373 0x131a5b0c2f705b9)) (q (w 0x9ba5b1c4c315b2 0x8c438a46978d2e 0x27541be471593f2 0x2d9640984c693ab) (w 0x110a5b3c0e503a5 0xe240e244098812 0x110c57884c696d3 0xf1c5068a1715e3))) (q (q (w 0x2db61ef83cc96d7 0x272a5b7c4c9098a 0x2cd4583424b8496 0x101c27c4b358546) (w 0x7440e78284880f 0xe541cb8a1696e3 0x2b408c8b6a96e7 0x4be0978b6896d7)) (q (w 0x11041e280631695 0x45c3f54b698886 0x87c1034b758232 0x131a5bbc56d0ae6) (w 0x2de61e38a0d0952 0x15ca351c6a30665 0xf145bb4b7b878a 0x2d965b284c896fb))))) (q (q (q (q (w 0x7e60ff81f91395 0x7fe4fc852b0a75 0x230a29dc2950ead 0x2dfe2ab85590bae) (w 0x29125c0c293152d 0x2bc61e289fb15e2 0x272a5c1c4010881 0x15c25c2c3930a9e)) (q (w 0xf842634b87878a 0xe1419643e987d2 0xe16305822505f2 0x1324262803516d9) (w 0xcc01a857296db 0x2e2e07684c49713 0x15ba53fc44714fd 0xd2c1994b8d8af2))) (q (q (w 0x3cc0bf42cd859a 0x24c3a740f3827a 0x2143af4b8f8112 0x209a5c7cb8f0f86) (w 0x22625c8c8650bfa 0x2e564168b938bfa 0x2e5e41885fd116d 0x235a5ccc4530b79)) (q (w 0x1c8a46bc83b0bfa 0x2d4c29c4723889e 0x17f44614b53889e 0x1f0c09c87a29737) (w 0x4e43d74b9d908e 0x1e9a5cfc8550f9e 0x1c8c42587c70272 0x20c25cecb9d173e)))) (q (q (q (w 0x4244d24b9f8e46 0x1eec2fe87ca9743 0x236c2fe883e9747 0x2e9e2278434974b) (w 0x2ea642f80930f7d 0x8de11b863f0d19 0x233c00a800f0dbd 0xaac152800e8d1b)) (q (w 0x5400787de9757 0x73c13e4bad909e 0x7cc00a800f03a2 0x9f402c8aa8975f) (w 0x645d64aa98502 0xcfc30b82dc975b 0x2ebe00c8bae9763 0xd54282838113e9))) (q (q (w 0x172c21189c28703 0x29c0f24bb38b8e 0x87413e4bb58142 0xedc2b94bb78442) (w 0x114422e889c9773 0x140428187b29777 0x2efe4b885ca977b 0x10ca5e0c98d0869)) (q (w 0xfcc21a4bc387e6 0x2dbe24c8b6e978b 0x29c04e80a10039 0x4640538192978f) (w 0xedc55186e69793 0x18142eb4aa389da 0x15a43034bcb902a 0x46401a8192979b)))))) (q (q (q (q (q (w 0x1e9428588b0979f 0x185c5b24bbd977a 0xcfc0728bb096cb 0x2f4e19e828497a3) (w 0x2f561d483ab0a59 0x1f324d9cbbd1365 0xe408d4bd78b2a 0x15342b74bd9898a)) (q (w 0x11e41da4bdb8c2e 0xdc141447988e6 0xea42414bdd8062 0xebc23e44818902) (w 0xa0c02d82468907 0x88410e81e7176e 0xe8c4b88ae0976f 0x50c58a43a38756))) (q (q (w 0x2c562b284c295c3 0x1f445efc5fb0f75 0x207e2c2881e97c3 0x18225f1c9710a89) (w 0x2f962f9863305f2 0x13c25f3c3f30f89 0x11ec1da4be987e6 0x2fb62bc87ca97d7)) (q (w 0x126c560800d0799 0x9b4025833697df 0x2fc611889030d42 0x1f125f9c2310b19) (w 0x16042b74bf58a02 0x2fe64b986ea97ef 0x11b6236809f0881 0x11fa5fdc03b16c5)))) (q (q (q (w 0x151423fc3ab075e 0x73a5fecaf91422 0x23820b3c16702d6 0xf84535416b87e6) (w 0xda41c54bff8986 0x16c13e4c01854a 0x146c2d886329807 0x2945b44c05875e)) (q (w 0x300e601828296d3 0x2fb63dd85fd17d9 0x2eca603c11716e1 0x2844384c098b0a) (w 0x19f4003820090e3 0x15dc38187050d0e 0x2d02003c5510426 0x20b2343c2bd0572))) (q (q (w 0xb0a605c83b089e 0x20b2606c97108f2 0xe6c2a64c0f8126 0x170613085c08a9b) (w 0x16ca56cc39915b1 0xe5c39645b38ab6 0x27761cc89dc8e5b 0x2b7239ac0190e69)) (q (w 0x137c56f4add87ca 0x2bf61d68afc9823 0x1b6a5c2c1cd1709 0x155439546db8722) (w 0xfee1c783fa8e57 0x8da5b4c00b16d1 0x79c60442378392 0x28fe0f78a3e9813))))) (q (q (q (q (w 0x7e2598c0111661 0x7cc39a41f9838e 0x244626f89108e6b 0x29725b2c61916c9) (w 0xd3c2ec4a5d8c22 0xe0615183808bb3 0x2522d8c25b0b61 0x2eb204ac63b0cae)) (q (w 0xc45594657909e 0x299e0058a669567 0x2eb601d856916ad 0x69c3aa845d1061) (w 0x11443b74c138346 0x96c1234c159142 0x1d7260bc27d1806 0x156c2e34c1987e6))) (q (q (w 0x25dc4fa4c1b8ab2 0x66c3cf4c1d8de6 0x1b063608576983f 0x1822610c54d0ad9) (w 0x114c44942ff85fe 0x2943564c238ec6 0x645b84c258156 0x7cc5d58015184f)) (q (w 0x178a5d5c2a50556 0xfcc27a4c298e36 0x30b60d388bc9857 0x1d02617c3f30b21) (w 0x21b2215c5c50856 0xd6c5d74c318a02 0xfcc5e04c3386ba 0x14862908a0a986b)))) (q (q (q (w 0x3c00a801903a9 0x640e74a0b8aae 0x17de25685f6986f 0x30e63b68453113d) (w 0xaae19382ab0715 0x29b2500c0ab1401 0x4d43204c3b9286 0x30745364c3d826e)) (q (w 0x31060838640987f 0x1c2e4fa870b13f1 0x182a621c2b50501 0x1832622c5f1095e) (w 0x1832623c3e707ca 0x160430484b18962 0x3c37e4c49864e 0x312e4638019002a))) (q (q (w 0x313600c800f03a1 0x6400a800f0fcd 0xaf41c54c4f912e 0x1b242fe87da98a3) (w 0x16fe2df860898a7 0x114404483f31465 0x14fc21e87ef0fce 0x220c3f585c30996)) (q (w 0x184427d86090c16 0x203c00e85bf0c66 0xe5400b801b072e 0x17e4364401d8022) (w 0x224423480f8dbe 0x8c403d87570882 0xce2519c26b04de 0x236411882d10286))))))))) (q (q (q (q (q (q (q (q (w 0x25942fe88510f56 0x20f2519ca330d22 0x28ce5198c559622 0x1ec04484411131) (w 0xce435286931252 0x230411582d10286 0x1eac43e876711b2 0x7f40fd81f710a2)) (q (w 0x22a2115ca3318aa 0x8ae11588af0bf2 0x1224228845b07f5 0x2abc2788533045e) (w 0x25944c8894d0672 0xfee0a186910d2a 0x1ec04484411135 0xb440fe83fb04de))) (q (q (w 0x20e445c88df1156 0x1da446a88c510a6 0x3f2115c22b0f5a 0x3c096c303025a) (w 0x8aa1fdc80f05be 0xfec063801905c2 0x1e92115c3a10996 0x62449383fb8272)) (q (w 0x183c143822a8913 0x15e42e184fb0c22 0xed420685230e5a 0x31144d586090b06) (w 0x314416082b9003a 0xe2c319860b0a7e 0x4b2115c9890c26 0x8ac009801505be)))) (q (q (q (w 0x182430585830a46 0x183c3198c451356 0xb0415c801d0c26 0x16fc4c48c510716) (w 0x17ec343401d8716 0x17ac2f980190d1a 0xae4628801d0aba 0x15d4574401d8716)) (q (w 0x183c2fd868c825b 0xd941b489ab0032 0xd941b48b41003a 0x18b4304422b803a) (w 0x76115801d0b0a 0x8ae44983f31145 0x1f6a1b4c14d07f5 0x17ec5a043fb8bf6))) (q (q (w 0x6400786df0a47 0x156c3078533802a 0x7419383230b52 0x18b61f98a228b7f) (w 0x2d04346c5fd0d91 0x1a4600e8323064e 0xc9c352c5fd1681 0x3c461801d0646)) (q (w 0x7419383230d22 0x1a445cd80148d23 0x7419183271682 0x6435288c28d23) (w 0x7419183270d22 0x1a962bc89448d23 0xc9c50582670d22 0x2eba348c01d0646))))) (q (q (q (q (w 0x1a444e882b31836 0x7600e83270646 0x227a348c2091805 0x17f446c480f8112) (w 0x1e2a46ccc550bf6 0x17f445449d18bfa 0x17e42fd88369467 0x2094118883895d3)) (q (w 0x171c2bc88d89737 0x16fc00e860f0572 0x16fe2fd882e803b 0x17ec4184c45915e) (w 0x2c0088bfa98a3 0x50c0a6879497f7 0x315e09d879c98ab 0x316641c8bc51059))) (q (q (w 0x316e1368921124d 0x5400c800f0d91 0x254c21a4c5d9186 0x21462d495384da) (w 0x205e40b869498bf 0x317a630c085124d 0x11bc2e54c5f8462 0x29b4049890698c7)) (q (w 0x3196149837c920f 0x15da633c31b06f5 0x2a22109c5630426 0xc9408d45638b02) (w 0x24fa634c0130016 0x24c0c5493f8126 0xa4404289a498d7 0x15742ac860698db)))) (q (q (q (w 0x27cc476886898df 0x20e40fe88d498e3 0x219a0fec26f1252 0x310a639c8e1125a) (w 0x258c2784c75813a 0x31de28386c492c7 0x1b1a1a8c35106a5 0x31da1a9c5090a0e)) (q (w 0x1a8c1354c778a12 0x31e638085488d47 0x11642db83d70a71 0x141c22783f898f7) (w 0x27e463d85010a12 0x25dc4d8894d13ea 0xdf435886b50d6e 0x26c4db43f98b2a))) (q (q (w 0x26de4e086208137 0x14da2d1c4170b45 0x29414049c18a02 0x190436683bc98fb) (w 0x2a8655086b098ff 0x18d24a2c21b1289 0x15e430441498292 0x2fde1018bf69903)) (q (w 0x8ce312823306f9 0x320e4a0825b1765 0x2e62642c1330325 0xa1c1404c878546) (w 0x18942c484f09913 0x12741e986da9917 0x28761138a1c991b 0x29b2647c7b712e1)))))) (q (q (q (q (q (w 0xc8c3054c918de2 0x11744e04c938bde 0x325608686349383 0xdea64bc0910c69) (w 0xf4c35e4c998612 0x11c25380c90046 0x14d429b8623082a 0x6040bf8189030e)) (q (w 0x19ac323894d0e7a 0x142c19a86a70d42 0x2b5a023c34f0272 0x14d220ac14d0a02) (w 0xcc5ab44a795da 0x23cc3578c668d7b 0x5c42a24aed8faa 0x32762818aae9937))) (q (q (w 0xcd264fc1390669 0x328e1bd8ca1860a 0x2a42652c91d1525 0xc341994ca7888e) (w 0x32a648186a104d6 0x24b418283070d45 0x1a8e1a48ca90d5e 0x17244d684270769)) (q (w 0x5160a28148935b 0x188a085c10b1929 0x164c4a041498a02 0x16e41ea8576992b) (w 0xf5612682510b76 0x172a4d6c4af1359 0x322c19b4ca988d6 0x32ae1f98a869917)))) (q (q (q (w 0x134633e86e109a1 0x163a096c12d0c41 0x8c42ca8bf107f2 0xa4c1be86af0e92) (w 0x16ac57943f98692 0x2faa2d5c5c90b96 0x2bce2d586e188ea 0x16845f5c2310665)) (q (w 0x129439581dd05d2 0x25dc31286230826 0x1abc35883d30d42 0xd241be8b2915b6) (w 0x35452a41dd8a02 0x9aa06ac3370666 0x91c13e42e99572 0x22421a43d39806))) (q (q (w 0x129629285a48827 0x14962bd847b0b95 0x27e22bdc093124d 0xfcc4f545a18546) (w 0xba611882e88b4b 0x31824f5c09318b5 0x9b250fc501143e 0x15c255cc2910112)) (q (w 0x24841384bf1876e 0x2ac14149218316 0x32be14183a0995b 0x2502658c0570305) (w 0x310a659c26304ba 0x15e441d4c438182 0x113c3b54cb5906e 0x28825ddcbbb0ebe))))) (q (q (q (q (w 0x16042b84a218276 0x14042288890996f 0xa0265cc5350a72 0x1eea65dc23b054e) (w 0x7d45f84c0f981e 0x7cc00a8c4c997b 0x17cc192860a989b 0x26ec183826e997f)) (q (w 0x2882660c8fd12e6 0x1fd433a4a218a06 0x29be1498a6e8feb 0x330e537852b14d9) (w 0x3316536852b14a5 0x37e06f84b70201 0x4062278a0714d9 0x1d8225bc3f3148d))) (q (q (w 0x1f4a503c76f0a02 0xc441374bf597ea 0x2392663c6af1206 0x22b2664c7af06aa) (w 0x1d9a665c7af0276 0x2d7a666c7550bfa 0x11445a24ccf923a 0x283a5a2c755107e)) (q (w 0x50c3d14cd18aea 0x17f44284cd39122 0x335e2bc860c99ab 0x33661cd83950ad9) (w 0x336e1bd891f1991 0x1ec266ec35106a5 0x340ba4cdf8a16 0x53441241758016)))) (q (q (q (w 0x338e2f8860a99c3 0x33961838309127d 0x328a673c661021d 0x19c447989650d5e) (w 0xe341c787329947 0x18ec333815299d3 0x1eb231dc0d702a7 0xfd4277466787e6)) (q (w 0xc9400743f589e2 0x226c2ca889c99d7 0x2b2e38e8aca99db 0x5400780190df1) (w 0x171c1318bb299df 0x238428088aa84c7 0x33ce211826499e3 0x2a1a67ac5ef0c11))) (q (q (w 0x8c45414cf78e4a 0x33e62d38a909507 0x33ee0a583f709e9 0x313267ec8750c3d) (w 0x24c44d4cff84aa 0x340e09c81889a03 0x2a12667cccf0dd5 0x1d7a682c3f30276)) (q (w 0x282a683c7c318c2 0x255c5af4d098572 0x24a444d4d0b8a06 0x8c446e4d0d908e) (w 0x249c3e94d0f90aa 0x22438a4d1190b2 0x344e44987631846 0x1ef2667cccf0f2d))))))) (q (q (q (q (q (q (w 0x215268ac8470126 0x27443bc453b8a76 0x5400787ea93a3 0x6bc5dd4d178032) (w 0x345e4538d169a33 0x2ea68dc1970eb1 0x6bc3b04d1d80d6 0x14d42808c149a3f)) (q (w 0x68c23e4d218a72 0x224404487609a47 0x349e67688a09a4b 0x34a64508ced0c49) (w 0x34ae0c486e517d1 0x1d9a39ac9ab0e69 0x32e43b04d2d835e 0x14e46908c151973))) (q (q (w 0x344668888b09a43 0x34be42c814d1161 0x1d5a698c4210a4d 0x61c0428761029a) (w 0x11443b64d338316 0x341c4484d35913e 0x24c5a94d07908e 0x216411888e09a6f)) (q (w 0x40c1db89bc9a73 0x24c2278908937b 0x34ee1f988de9213 0x312269ec91d18d5) (w 0x307429a4c4983d2 0x11445e04c1d8a16 0x12b45604bc18de2 0x131a69fc3c511ee)))) (q (q (q (w 0x3c61b4d41878a 0x224261bc01503e6 0x61c0498d15029a 0xe5c48a4d438316) (w 0x35161e289fb122b 0xaf46a3c57d1765 0xd044004d4983ce 0x25dc30f89f50bca)) (q (w 0x14d437a86f31362 0x353630a87829a97 0x212248ac9150889 0x12243ce8d4f8276) (w 0xa545074d518312 0x290c47d87a4941f 0x24ce499826c9aa7 0x22b23d4c7a919dd))) (q (q (w 0x16543fc4cef93ea 0x2b86570872e9aab 0x37a407c80f0ed9 0x2b461240df8602) (w 0x31c61338c70984b 0xe8a52ecc6f14b9 0xeb458443a3875a 0x15462a886c0875b)) (q (w 0x12922d1c5530b45 0x76c1ea44a58aa6 0xb3e0e582ce87ab 0x2bca2d5c1ef0b55) (w 0xf941d646c183de 0x26b660d89ac875b 0x10d215dc2bb0d81 0xeac24146c188a2))))) (q (q (q (q (w 0x2bce12d8c4c8907 0x22e2526c1431499 0xa543b44b098b2a 0x1eca6abc2311a1e) (w 0x14143ce4d598286 0x114c38a4d5b9092 0x35760a189b88e2b 0x22a63d581431151)) (q (w 0x22ea6afc5010a69 0xedc5534d6191d6 0x358e22e8a06954f 0x22ba6b2c07b124d) (w 0xa5438a4d678c32 0x327e1a78c9e8e2b 0x1e543e285051ab9 0x35a63e787bd0f9a))) (q (q (w 0x22843b78d051161 0x239447087b30fa6 0x35b62658a8e9ad7 0x143c28883a30769) (w 0x1a2400182008a1f 0x72e0e5864d0d32 0x72c2a7855317e5 0x9c412682e5041e)) (q (w 0x8c44948a83066e 0x19d44b2870d0d26 0x1f320e5c14d0ce2 0x25845f442019256) (w 0x83e0a1850314da 0xb9662a83690f89 0x14463e58a430f55 0x1b6062806d0381)))) (q (q (q (w 0x2dc20e0c44f1785 0x6a43b3454f96e6 0x24ae0ce87808d13 0x298a4a5c0631295) (w 0x65c3b04a6387da 0x10f6405843c9adf 0x28326b8c2311671 0x2de60068b790936)) (q (w 0x110a2a7c0ad0a9d 0x25d400a4d7380ba 0x17b453849759756 0x35de26d8c6e9aeb) (w 0x35e61cc83950985 0x17126bdc34f0f45 0xf326bec5590ab6 0x7545bd4d7f87c2))) (q (q (w 0x36061e2881516c6 0x101a6c1c48f02e1 0x18da203c01301c6 0x4a408d4637844e) (w 0x361e26d8d789b0b 0x1cde4b4841b0e6d 0x20946c4c4531669 0x20fc41688390eaa)) (q (w 0x22438a4d8b9076 0x15602a80788e2b 0x202201ec03d059d 0xa8c3854079822e) (w 0x20261aa89f48e17 0x181c18a85e5164d 0x24dc2f14d8d8c1a 0x24de2f684910c16)))))) (q (q (q (q (q (w 0x7c40f5832d1355 0x1d54643883a9b1f 0x202442c4d91905a 0x20263ce885310aa) (w 0x15bc6c9c21b1811 0x365e3528d958af2 0x136c3d084911515 0x17d4196860c9517)) (q (w 0x36665408a7b0af2 0x366e25584b50bc5 0x130a6cec2411695 0xa8c3ab4d9f87ba) (w 0xa8c18d86b89b43 0x1c2e1aa870a9b47 0x20244558d251251 0x240c4af897709de))) (q (q (w 0xdda6d2c6af0d62 0x33266d2891f1992 0x219c43689b910d1 0x31c466488410f3e) (w 0xc545d68a150742 0xf34540860b0c0e 0x12642ee81730016 0x2f5426284c7090e)) (q (w 0x66c0d281a7031a 0x4cc30b860f09f6 0x8c41a489629b4b 0x1d843b7875707e6) (w 0xe84148875f0ed2 0x20ea6d3c2870502 0x20fc41c879b1372 0x22845f488b09373)))) (q (q (q (w 0x369c6b84da991c2 0x1bf44ae81430742 0x74437c8b710fc2 0x45c08c8b750fbe) (w 0x79419646f98322 0x177401a860b044a 0x131426381930932 0x6840d281a70df2)) (q (w 0x369430b860f09f6 0x356445842258336 0x101620d84048df3 0x21643ce838110a9) (w 0xe0642488530eae 0x17f44178aaf0f35 0x1a844af83371152 0xdde4cf83770d5e))) (q (q (w 0xddc3efccd51049 0x19418a8287044e 0x29e4214860b0b92 0x29ac29684870bba) (w 0x101427d8a9b1516 0x31bc2a0860f17aa 0x10a630b8da5044a 0xa044f4825f0591)) (q (w 0x33bc455425f80ca 0x13b40a186668fc3 0x1ac44af89770fc2 0x130c243837b0d5e) (w 0x275c2b48cd30df2 0xcb410485ef0c0e 0x89c11e8979043a 0x267c0058a1504be))))) (q (q (q (q (w 0x19e0338180843b 0x89c11880650f5a 0x1eba12fc99f13ae 0x1f840a187ad13ea) (w 0x19a44bb825f0df2 0x3344f883790d62 0xe040d2899f043a 0x36243bd421d834a)) (q (w 0x1e4c3c0878f0e96 0x362c10e831b0f1a 0x101430b84fb0852 0x6843078bd5034a) (w 0x8766d28225034e 0x89c336806700c9 0xfcc5f489630dd6 0x217c4368143069e))) (q (q (w 0x2104430879f10ce 0x185c30784fb043a 0x69c1128da5080a 0x343c5cc876880cf) (w 0x1ad434789b10462 0xe044cf8cd306f2 0x3574434421d9992 0x21843cf886710da)) (q (w 0x15d4638821d1082 0x182c3038a81062a 0x33424385dd079a 0x64405084c5098e) (w 0x185c27d806700f6 0x183c5ea81a50016 0x1f82033c225034e 0x26446d480cd89de)))) (q (q (q (w 0x66c033421d92ee 0x8965d68b6280cf 0x1efa12fcc170b91 0x191c3578489125a) (w 0xe060fe86951206 0xddc1188d0117d9 0x27aa1bbc3811752 0x1f4c45088b11a72)) (q (w 0x2c21bbc7df06ee 0xaa415a81bd19d6 0xe241bb83a113a6 0x17243058287062a) (w 0x29ac53c84870bba 0x2a2c54d85850a5a 0x13ec6be8a3b044a 0x183c5ea80670c2e))) (q (q (w 0x85433d43778a82 0xbb412485550dba 0x188c24f848d160e 0xc4263438186f6) (w 0x15ec44d4035806a 0x1abc11888f31156 0x275a202c37d1672 0x6dc3c78d0f0636)) (q (w 0x26e420289f30526 0x274c1d08d6906d2 0x10a64cf8d8d044a 0x1bac51188fd1931) (w 0x22c437c8da907e6 0x1f4c41f88e11142 0x3062214c99f0852 0x217c43685558b2a)))))))) (q (q (q (q (q (q (q (w 0x21a43cf886110ce 0x1e945f487ac8ccf 0x264419b834f0f46 0xda46a9867112ca) (w 0x1e542aa87ce8cd3 0x15563e287c30f9a 0xa0408182270cd1 0x183424c8389098a)) (q (w 0x274c5fd8225039e 0xb3c39742258c2e 0x33a446288ab0f5a 0x7ec0fb8229045e) (w 0x9bc4998d0d1252 0x1a4c338896506d2 0xce2114c4890cea 0x355c13886690616))) (q (q (w 0x19d44b286930452 0x2e3c4dc84890ce2 0x15541b482250742 0x6ec6b586170c1e) (w 0x185c30784290cce 0x72406c8380844b 0x267c19b821d066a 0x23cc357897712ca)) (q (w 0x15541b484890ce2 0x36a43728d108453 0x6ec33382290df2 0x89403d80350162) (w 0x89630b860f0b9e 0x6dc48e87d50ef5 0x28e4117c7570dd6 0x1e7442a813b1a0a)))) (q (q (q (w 0x2094424884710a6 0x13ec1bb82250f7a 0x369a112c61700ce 0x1abc19b8b07044e) (w 0xc2e33888f312ca 0x5be113816f0a59 0x17742638d850c15 0x183c54d8a6b079a)) (q (w 0x183c5ea83779afa 0x4c00580670a82 0x87435843cd844a 0x87427786a88853) (w 0x1cf406646699322 0xcdc35386a10dd2 0x121c5d68917019b 0xe8408184c5098e))) (q (q (w 0xda41858b8f1aa6 0x332185c99f0aaa 0x2f6424384ab02de 0x8a46c6830b036e) (w 0x183c2e784fb133e 0x15541b480130c2e 0x300c5c783a0819b 0x2eb433883890912)) (q (w 0x131c334860b0c0e 0x2f6408d84870bba 0x2c30781b90376 0x5be2aa83690026) (w 0x199c114807b0199 0x183c2e784fb02de 0x4240db8792819b 0xfcc6828a230ede))))) (q (q (q (q (w 0x228445887b311ca 0x3343e9883f11c2 0x8ba066c60f09f6 0x215468287970276) (w 0x211c42988590f3a 0x3343de88251092 0x185c3078225079a 0x267c11940cd80ce)) (q (w 0x23cc357867112ee 0x24dc0728d9a82df 0x130c30b86070aca 0x1472112c4ab098a) (w 0x15046be8a3b0b06 0x1efa114c0cd0c1e 0x1f343e7874f1b12 0x18b4463422f8f86))) (q (q (w 0x7f2119c8a7112e 0x34cc63886750d26 0x2edc185c3a1171e 0x183430385ef065a) (w 0xf3630b83c307c2 0x2fec01889d30615 0x178408d8ac70016 0x14741e684c30932)) (q (w 0x185c27d81030466 0x6cc0d8822f035a 0x8be0338229019a 0x31bc30383e10a39) (w 0x8bc26284c70bba 0x534277422f819a 0x6c4542876e8467 0xf36043876e8617)))) (q (q (q (w 0x23941f9814d0615 0x1f4c47088a11162 0x3343078229045e 0xe8c66a422980ce) (w 0x2c2a117c84f0a3a 0x1d5c15181090636 0x6b40d888410ef6 0x8bc42a830b8366)) (q (w 0x8a43de8825108e 0x33403386170c1e 0x23ec372823280cf 0x1cac1708c4e819b) (w 0xe8426784cd0552 0x2c9c14381dd15b6 0x108421383150b92 0x1774293860b081a))) (q (q (w 0x295c2c28bff0956 0x217c3c083491b1a 0x224c44a886f1122 0x19c30785cf09f6) (w 0x2c1c5c841dd8b6a 0xfcc27686eb11fa 0x8be2288b288453 0xe8e45c88670ed2)) (q (w 0x28cc41745418452 0x172414385410aab 0x121c2558527084e 0x150654d858314d6) (w 0x65c27d8d7d1476 0x14a40cc819503ba 0x34c20eec60f00ce 0x65c0ee86698906)))))) (q (q (q (q (q (w 0x77630780670a52 0x26344af8abf1785 0x305433dca5f07e6 0x228447088bf09f6) (w 0x14a40ee81971162 0x2e4a0eec60f00ce 0x1a3e6be882d1536 0x13ec6be8a3b0a82)) (q (w 0x182a2a0c0670c1e 0x12ac2ee85270e72 0x28ec0338a9b17fe 0x19a42a0860f1afa) (w 0x316a2a0c60f00ce 0x33dc36046698462 0x22c43b783f3010e 0x22fc3e988e11142))) (q (q (w 0x19c30784fb0a82 0x17f446a454183ba 0x8a42aa46a99072 0x109c2e482870d52) (w 0x2ffc24384ab0a4e 0x19c34784fb1536 0x8a63078d7d1476 0x109e44984151121)) (q (w 0x12ac25a822514d5 0x8a4210847b0a4e 0x896033860f0a82 0x111c29382b50a95) (w 0x15ec29b84ab0742 0x40c48e86f1098a 0x2a1c51186eb12be 0x238445088b107e6)))) (q (q (q (w 0x6bc11288bf0fa6 0x14a427d81dd0a82 0x1d7a0eec60f00ce 0xdec4e0831b1256) (w 0x1d1c3a288fd129a 0x217c41683491a52 0x896449889d1122 0x22ec3b18c231669)) (q (w 0x2eec33d422990c6 0xa8c1d1447b8452 0x11ec43388dd0ed2 0x21845dd8b348747) (w 0x228c4558761115a 0x13ec11281970746 0x19c30781dd0a52 0xc240688698844b))) (q (q (w 0xcd410a829905c6 0x1924583837b11f6 0x34a43a388fd123a 0x224442f814d0692) (w 0xe8e3e18895113a 0xd24543887513e9 0x228c45c822b0f8e 0x21a223dc8631176)) (q (w 0x1bac18488fd1606 0x1f3c41d862d150e 0x12d61f9867b089e 0x12d42a0cb1b1159) (w 0x40c547821c896b 0x113c5368ad70de6 0x219c46e814d0692 0xe8c25a87cd1156))))) (q (q (q (q (w 0x89423d860f0b9e 0x87603381dd09f6 0x2394112c44f0cf5 0x22fc47088a11162) (w 0x19c27d821d096b 0x8ca10ec1dd0c1e 0x1bc4262895f090e 0x1a3e20a85370206)) (q (w 0x224c3e188911a32 0x1ec50e83a08d33 0x1d8c493857b0b1e 0x1b9c542891d13ca) (w 0x1654543814d0dd6 0x228c45c822b0f8e 0x346433d46f99176 0x13ec2a0852909f6))) (q (q (w 0x2374227868e8a83 0x1be42a087cd1156 0x14a427d81990d32 0x77410e84b50c1e) (w 0x776307806709f6 0x2ffa10ec4510cf5 0x160c1bb44b59536 0x65c33d84471476)) (q (w 0x214c10e8757109e 0x13ec4258849108e 0x19c29481dd0c2e 0x24d441243778c1e) (w 0xe843758d15123a 0xd424389d309da 0xfcc005803917f6 0x13ec42388530f7a)))) (q (q (q (w 0x12d22a0c6170ef6 0x185c4278a3b0932 0x15041bb44b58c1e 0x19ec22384b50352) (w 0x14a410e8757032e 0x212c424884710a6 0x13ec30b860f00ce 0x2a6c428421d83ba)) (q (w 0x21521bbc84f0bfa 0x211c429821d044a 0x19c0ee884b1092 0x224a033c61709f6) (w 0x14fc03341dd89b6 0x11340cb8762843b 0x1b7400483b91786 0x53c24f848d0db6))) (q (q (w 0x2fa4276862302a2 0x1ac44c6895f12ee 0x26b41438b070d5e 0x218c20684210692) (w 0x22fc45988770fda 0xfcc10e85290a4e 0x77425785cf09f6 0x228a004c60f00ce)) (q (w 0x2603380090a7e 0x19c004853f1171 0xe8415a87588013 0x1e7c3df8b5d1526) (w 0x53e62a8287160e 0x53c3d98b1f10d9 0x1bac47e891d0c92 0x53e1438c5517d2))))))) (q (q (q (q (q (q (w 0x2a4c1d082b50ec1 0xda41a4816f080a 0xa1c3e288b110c2 0xe8415a876882a3) (w 0xd240b784051526 0x53c3e688e110ce 0x1474143815118aa 0x14f426c8d7d135a)) (q (w 0x23f4583414f89f6 0x2a1c4d686eb050e 0x218c11587c70842 0x149c45f88a31172) (w 0x12bc27d8009029e 0x26307806703ba 0x22fc45c81970451 0x24307821d0a52))) (q (q (w 0x87423d88be829f 0x183c27d8009029e 0x50c1a789628013 0x14a20a8c3f3029f) (w 0x183c10e816f8332 0x14fc0b741dd8012 0x329437542258c1e 0x6bc543814d0ec6)) (q (w 0x224c45c822b0f8e 0x13ec10e85291146 0x260ee80090c1e 0x22440eecadb10bd) (w 0xa1c30784cb1142 0x2c1c54d8b90843b 0x13ec29a86fb11fa 0x149c21083b10996)))) (q (q (q (w 0x1e4a114c4af0a5e 0x163c252831f09c2 0x1d241bf8da90662 0xd141a188fd12be) (w 0x14d44ad86fb0de2 0xfcc40188e10996 0x8a447088b110da 0x16d44d68287043a)) (q (w 0x149c210840d09f6 0x2403384af0a5e 0x1cfc694421d8c1e 0x8a6450885f0692) (w 0x2b6c434844f03fd 0x127c2cd85e88663 0x189410a87fb1192 0xbb458189f50292))) (q (q (w 0x165416a43b98692 0xcc41dc886913ea 0x23f45f483f309da 0x1bc43a4895f0df6) (w 0xcc629a86f312ee 0xee643083490fc1 0x1da2202c4cb0661 0x237456d82a3032e)) (q (w 0x25dc1dc840510ce 0x101626585350de6 0x22b41dc844f1315 0x11ee1518a96889b) (w 0x65c3c9876f107e 0x14c437d88fd032a 0x1014472886d089e 0x173c27d821d0452))))) (q (q (q (q (w 0x19c29785290996 0x2282114c60f0012 0x34c1c043a38746 0x23ec1198349066e) (w 0x1f343fb8867029a 0x19244af89770662 0x1bc437988fd123a 0x2c82069c5350df6)) (q (w 0x34c2264331889e 0x1f4c1f9833081a7 0xcc647088b111ca 0x8a410e83a301a6) (w 0x132c30785cf09f6 0x5ba069c00900ce 0x34c30780090a5e 0x2a6c40b81fc82df))) (q (q (w 0xa1c15983a1171e 0x132c27d81af135a 0x149c21083b10a52 0x12bc30780090a5e) (w 0x8760b780d300ce 0x1e0421381091059 0x14a40d781ab1776 0x8a63e188a10a5e)) (q (w 0xe064568cab0f9d 0x257c1f982d517d1 0x21c49a43a38e92 0x24740d78761105e) (w 0xe8c3e287830df6 0x13841c0859513ea 0x1bcc4bb86f112be 0xe0627d84cb0a6a)))) (q (q (q (w 0x53454981af0ed1 0x24741c087cd1156 0x132c27d85350df6 0x5bc10e82290662) (w 0x24297852901a6 0x19c265860f09f6 0xeec03f81528013 0x1d5a069c4510d82)) (q (w 0x2a6c42880d3032e 0x26344af84f101ae 0x13ec29a8a7d0de2 0xfcc42187dd0996) (w 0x214c29f884b030a 0x213c477860f02ee 0x65c6d040d38c2e 0x34c42a844f03fe))) (q (q (w 0x13ec29f85291096 0x214c42480670996 0x2442c8841108e 0xe82069c6170c1e) (w 0xddc41240d78552 0x183c033884f11de 0x1e5a0a9c6170012 0x214c3ce880910ea)) (q (w 0x18dc140416f90b2 0xe8403d86f1050e 0x330c51a8a6d03fe 0x5bc290884b089e) (w 0x1ef40a988550b2a 0x132c27d884101a6 0x183c42c884f00ce 0x211c429884907e6)))))) (q (q (q (q (q (w 0x1d5a069c6170012 0x212c51a8087035e 0x54c42a84db0a52 0xfcc06982250f7a) (w 0x24424884710a6 0x183c27d80670996 0x136c29340098c2e 0x241d383a51af2)) (q (w 0x8c40a840098c1e 0x34e5e0853680cf 0x1dba0a9c5ef1501 0x5be4508c150826) (w 0x7fe19a89391605 0x87622889571525 0x1d52112c4210a95 0xedc5a14229835e))) (q (q (w 0x26c45e1858b08e2 0x1cf43a1898d0e92 0xfcc4fa8595089e 0x165467e8be88663) (w 0xe066378a1286ef 0xe8e4fa887517d1 0x8ca1d2cc3b0c45 0x42448343a79646)) (q (w 0xeee5eb87ce8763 0x2a1a202c0930741 0x2c2445d44139496 0x11362ca85a4884f) (w 0x22b224fc6510e09 0x28da252c891089e 0x15ec3e344b587e6 0xd1c4b144d99146)))) (q (q (q (w 0xd1c4e245278286 0x14f615a82828a53 0x1f3a29fc2b50a49 0x46a2a0c7c3089e) (w 0xa1c1bc454b8356 0x1696491886886f3 0x1c2a2f4c13b0fa9 0x4ec576463788a6)) (q (w 0x19ee4ac8c648ca3 0x21543de8d050ead 0x1a3e42388530f3a 0x23743e78ccb0ac1) (w 0x1a66676861e8ac3 0x351a36ec3f31519 0x20c31d46f983ce 0x10d42768be90096))) (q (q (w 0x14dc378898d12be 0x2a8a31dc3f308a2 0x1c2e26284c7090e 0x1b9e37389e50969) (w 0x163239cc44f11b9 0x1cfe450889b19da 0x15ca3a1c203196d 0x1ce23f0c3cb040a)) (q (w 0x10e621c843707e6 0x1f9a39cc427117d 0x27d23f6c15f02b6 0x9040e8467b8cf6) (w 0x12ac2578a6a83a3 0x134e18d84d28fef 0x21c3fdc2a31349 0x205e5f387cc9013))))) (q (q (q (q (w 0x1e7243ac8f518c9 0x1fdc5f748b3835e 0x2b7a3fbc00914d6 0x12c228ec51d0a42) (w 0x250464085790b52 0x148631586068963 0x2bec315c9fd0fed 0x233c26d8a7315fa)) (q (w 0xa041d047f79116 0x235603d80891193 0x1d4a48bc5851511 0x2a7448b47538646) (w 0x740f48585064e 0x1cd41ae82da922f 0x53a17ac38b05ea 0xd3c428414f8a0a))) (q (q (w 0xcc10447358f56 0xc9c1918bae8067 0x9f435e8280864f 0x21461f988388d7b) (w 0x248e0c388fb18ad 0x24ae1c589ab1865 0x3252499c0870315 0x1794306861f0712)) (q (w 0x74540857911ce 0x4ec24788ae926f 0x11a42318ad7076a 0x131c08d809b088e) (w 0x222c46788f7102a 0xf143c88be10212 0xffc4b4446991b2 0x288423188af102b)))) (q (q (q (w 0x233c23484cb15ea 0x2f8408488d91116 0x359c42b44698f22 0x113c56b81390276) (w 0x1e440848469113e 0x6d445e8be10f62 0x11a60dd81a3035e 0x215c46f834f13e9)) (q (w 0x258e308861911ce 0x1ec24bcca2504dd 0x30824c5c19912c6 0xedc4c588e30af2) (w 0x28fa4c5c8d9086e 0x24dc1598bb309aa 0x258c30888e30af2 0x222c4c5880f0742))) (q (q (w 0x1ec444f80b511b2 0x24bc69149378332 0x270445e49ab8b96 0x24740c549c5834e) (w 0x2de4018840893af 0x279600588d9078a 0x2bd42a68b6316f5 0xf1444588cf07fe)) (q (w 0x236400589e507ff 0x1db408487fa93cb 0x2ddc5a8809f17c2 0x1ec18d88e30a9a) (w 0x351448987910e2e 0x233c26a84e115ea 0x279446c83c51116 0x1ae418a860a93d7)))))))))) (q (q (q (q (w 0x2ddc02e80631912 0x238c2a685d70aea 0x1cec2238d3f1502 0xebc4f2888b1b02) (w 0x23641e289eb1582 0x222c4f58d810806 0xffa4f5c9e511b2 0xdac30d43ff8806)) (q (w 0x9dc1c5892b037e 0x2fdc5e58b51013e 0x244c2a68b7716f6 0x136c26a84e11a8a) (w 0x222c46786df1b02 0x25d21b5c3ff078a 0x2ddc5fb86df8ea6 0x1742a68af5076a))) (q (q (w 0xffc488836b0802 0x233c4f289eb10d6 0xdae46c83c51116 0xf145a4854d16f9) (w 0xffe46c800b06d6 0x2a7a488c0351b01 0x2b4410829512f2 0x25cc48e89350fa2)) (q (w 0x238c3b689250df6 0x22f421e879108c6 0x136c26a84e115ea 0xf1444588cf0996) (w 0x27ec03d8969088e 0x2442231c8d906d6 0xdac4fd846307fe 0x26921b5c8d91116)))) (q (q (q (w 0x3394149891f198e 0x1ca21ffc0930526 0x1a5c2de83111a7a 0x24c3b68c39052a) (w 0x872231c36b113e 0x186428588570272 0x342c457861111ce 0x22f45f087b1010e)) (q (w 0x67c0d5876d1872 0x335c47181b50372 0xdac44f88d90652 0x37c098469789c2) (w 0x44c0ca8a950082 0x263449987d10cba 0x1ca438e8309123a 0x30e41518c870d72))) (w 0x21ac1b5889f0eda 0x138466b88e30d2e 0x4191b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,31738066279019207557824551),(4,133605495619790),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,16980517057),(22,127242025229758921382625287),(23,109412682498185),(25,126455112851599),(26,14496686215),(28,14497235079),(30,136123914096138966376498872388426949271558),(32,40712516209268764812571208039468433463),(35,2535548817783202240660741470543901),(38,454634856505781752285016908601761049657410),(41,774704907479539853),(42,774704908217745549),(51,309517351981630540618521763869),(54,37222603098597377640259602120770150536),(60,133605159592083),(74,1582191371073917348503010435743750),(77,1040445877024596103),(87,68008497531913405362946182),(102,3394610782212584628246),(105,29319845686895725909254158),(106,52174511276858908223245567086349860904),(107,132503030833198),(109,127242468005662085500534803),(117,127007485812883),(121,85837127803408787347546131),(128,4169432588352093806640),(133,117570471175457090184601610),(150,14020354227077420752956),(151,8265118727857723637904),(162,117570471193471488694116358),(164,14020088509750865256508),(167,4612095886679368613917),(168,309517351981630540618521722909),(169,1094507216106094773),(177,707150362641645626),(179,8080547694432385982598),(180,842260551895662646),(181,1134975281925840971),(183,827020116169976890161529176111),(184,8412728724089973891266),(186,981886983952621703),(224,100949475383920686996774982),(229,47688366808428672603897123629693132814),(231,873790146729820294),(232,7158178969948368552070),(233,873796743799586950),(234,124804368777350),(238,4178651785109840634542106228514864),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(252,2089335797133173826439968242941962),(254,11142869280873679020046),(255,37781330209935160945033242),(256,91280762353413122446049294),(259,95668787273862),(260,126455112851590),(261,126455515504774),(263,34156102444244244965580829),(265,197919140020263),(270,3579082724898160984081),(274,132505983885488),(276,106113408614416),(277,8265123242997524987979),(279,309514329630133965006056062993),(281,12765561280206010277919),(283,163425616307353245215308726278),(284,2150183021712667094620374800023562),(289,102266259734699),(290,95669055742090),(291,102266125508746),(293,16616688737389691836617105506075492358),(303,8892267494516890919078),(305,1135039612819316912),(341,106115489980585),(349,1085484071449370769),(354,1080969475564880016),(355,106695673137442950270910544),(358,11585118260682304167978),(359,2028404386284037923462673126735878),(362,109411771653769707727052827),(365,102266662445202),(366,133052988022930),(367,133053390676114),(370,981871590654828571),(372,747785909949320968928634470447),(374,14020966716625669070901),(376,63140865383266934065693321275441217602),(378,7121271973201426317458),(383,127556033904821),(389,557129238521819793298523873311),(403,8412584594056276205740),(408,4685546137609459657245335354990652),(424,123617277192009961460531234),(425,123315045737123898500644930),(436,981870484633411611),(437,133054799429687),(438,9334975834338937225364),(441,76171218835662161023672476),(443,309520072839559989372977274906),(444,1441249191900184632),(448,1099010265910542536),(450,134154915651736),(464,1425454),(465,309519165923766794971609792538),(466,37783212016542352707018812),(467,279803768724232379098615734303),(470,138554707157193),(472,279803768724178321057532600345),(476,940906973449711062665287909435),(477,1080950780377014302),(478,1468229558448218118),(480,127008761307337),(486,9297807599670978142223),(489,837766299459616934),(490,13578424996245335941165),(497,132506654998704),(500,15638012054),(506,57491443542417847953778846112267059206),(508,2535581007247792759327058047754287),(509,80273610948723),(510,1585329197751664719),(511,4169319980766740209695),(514,95662813470735),(515,66499000698578074529357971),(516,8043712772873949134986),(517,119860593516682),(521,29319845736440269612998687),(522,37782510941179011878084630),(526,1135039612819472587),(531,1080987064260730976),(532,6511277477095578922831610944913434),(533,1135039612819472525),(540,100954160811876113608917006),(542,72846193301955953345216706),(550,896306371543924372040243961903),(561,599206504549996792443432198175),(563,132505044336841),(564,73147133182982142672207927),(566,1013423729169260689),(568,111225787599529900205940815),(572,8412728724089973784721),(573,11806425149669824995345),(575,1080981022584717456),(576,1080987069898670224),(577,1008923428546789520),(580,10552519480646496935950),(582,1522279351851835410),(589,1089990970819895442),(591,2957581),(592,4169450593402942357552),(594,8855419053355559501905),(595,1585401221601828956),(600,73148904457761274146980013),(602,109412398870107956041179215),(603,104576695564622343550132250),(616,30226429389155004641198104),(617,1950094376806309913),(620,708169410360627974136431861807),(626,940939013525403965817992208413),(633,8458074324795364698291946002014234),(635,139102717935797),(646,2515266406971510306941989988876316),(647,623994626103886146435678953666),(648,86446682316374402262327318),(651,8412710713539151020189),(654,599232802892935526924395495581),(656,139103791980760),(657,98967590600819),(658,1085494517279621265),(659,27808651491859996669722653),(660,1855518784564428829),(661,3023201),(665,1089996466230231208),(669,8855274904080005603375),(670,1085463728604979342),(671,1085494517279613073),(672,8855364983771751915550),(676,194621209362531),(677,7121154867514808877190),(678,1982691),(679,7637740263871517638790),(680,31738066224962816010682402),(682,15436824666),(688,39881261830077277384602241333861785614),(689,127008090103977),(699,1621353597059530792),(701,10551947481162623344671),(707,1080992019110232232),(716,1085495067505336465),(720,111225787599529898595065873),(721,307042076882487431396084695084),(722,8855301932278463569979),(725,8892285521011236274349),(727,138554573168812),(728,131957301805227),(729,138554371711148),(735,14630674522),(736,15906513073),(742,2373324205694268857368110977843234),(747,127558852821199),(748,4612203982417885093917),(756,10551947467966604615705),(763,1135041812513841332),(767,213862662848566),(787,190767348006926),(789,569521335145023207764584366274),(790,32342160285471893740576790),(794,14351864145614343323654),(795,309519165923766788373600247825),(796,14499438098204019736582),(797,145656971797817566969107077688709412519953),(798,14315123789751604543522),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,3023169),(803,3514655),(804,3547451),(805,309519165923766794971811274812),(806,14499591230488700059682),(807,3350793),(808,27505460743208612258881561),(809,3318029),(810,3350797),(811,837768498281513018),(812,3481873),(813,3547409),(814,127008089825415),(815,3350805),(817,3449113),(818,3547417),(819,623994323392716799523829579835),(820,32342123247851515010080782),(821,3514653),(822,3547421),(823,3023135),(827,16376070297),(828,238054401105934),(829,37783101309053562094321711),(830,14499591248083033849922),(831,215511930290230),(832,224308023312438),(833,3187043),(834,139104530137272),(835,1085473625149415478),(836,1035914236226486288),(837,72846303590546747498700860),(838,1035908187906162743),(839,594273485399593135286726123578),(840,8486295003659353809030),(841,3481903),(843,1089977222964330551),(844,114856808228355402682302542),(845,2951834876848101343246),(846,3383607),(848,3383611),(849,37781330205429361757511722),(850,1085494518957326504),(852,1884266),(853,3350845),(854,711649014735487006),(860,4169432579004432842800),(861,3187015),(862,1049465168827113642),(863,3219811),(864,12322861933837510909966),(865,3318099),(866,14942313105852063088706),(867,15052993570294320398402),(868,1035908187906162790),(871,596757225045801650684908077250),(872,34156139261164601313984526),(874,3481935),(875,3514703),(877,34458075586179676921987090),(878,32342344757422828875407377),(879,564565947767574861676329156747),(880,8892357580805304238225),(881,1562817794536857656),(882,2842911),(883,104878927046553096636031055),(884,3514715),(886,4612208489316651565116),(887,1080944184179867760),(891,1589814654229102662),(892,1135039612752101545),(894,80273610948714),(895,125903880405126),(901,65287528696793287098974222),(902,3416427),(903,2974043),(906,37783101309046414865981457),(907,132506654990541),(908,14020088509751939129436),(909,1884387),(913,4169450606599229603919),(914,2842959),(917,35365286459720864111280180),(918,1026942225639629000),(919,11585118278274758623261),(920,1715921489766899734),(921,2914918868503522131982),(922,8486340029207381065789),(923,1040453024588890319),(924,1135039062525976672),(925,981899081869263046),(927,109417084915114256768811050),(928,1135039612819472588),(929,127006881996969),(932,3383659),(936,1292583126337929242),(937,118761551569077),(942,4612172457219889520669),(971,104576695564619044209549341),(972,118761216139399),(976,1094507216106094805),(980,810742502202245148),(987,1094507216106168533),(988,76171218993302443176591554),(1002,1288059732078313497),(1003,4612208486017445355549),(1005,80273610948662),(1007,15436562490),(1008,127008761045127),(1009,37783101295536166142435376),(1011,927821796849270862),(1013,981864992377716826),(1014,7600900817820719300686),(1015,1008886590141939808),(1016,1094501717541298383),(1018,1292595222710714416),(1019,76171255945344532644216946),(1020,4612172460518827057181),(1021,34154552733061479466672142),(1022,9335156008563756302530),(1024,111230178284951948858630252),(1026,1135006073687965820),(1028,34155069282441684479819793),(1029,8892357580805304344770),(1030,4169450602750334599185),(1031,8929151952371149299727),(1033,1089990971155439762),(1034,1040451924406165709),(1035,981871585487577118),(1036,132506655146182),(1037,127008089907353),(1038,102266997989527),(1039,132505111306409),(1041,11879637135),(1064,50033081278518),(1080,842269899086880907),(1082,1292595219824869423),(1085,175933739245628),(1108,8486484144393913065499),(1113,869296992395149340),(1124,96768432914478),(1130,792726998207307791),(1131,16108011632),(1132,1982694),(1140,133605361385670),(1141,8264925050529462878257),(1142,864786795631353905),(1143,1026942225639678146),(1144,14497235015),(1145,3383583),(1146,2629919),(1147,127008090243279),(1148,157784281153584),(1149,1288079525166702614),(1150,3547457),(1151,157784281120816),(1152,8264979067335235330075),(1153,3383599),(1154,2892063),(1155,34155733486838173420216342),(1156,34155733468823774910734358),(1157,3579064711049407315982),(1158,8855148803293056737310),(1159,3579064711049407315990),(1160,8523368653385798639754),(1162,8412692695292820635790),(1163,133057081778345),(1164,8412670175645416308881),(1165,68916594069877852527411339),(1166,3547423),(1168,1734183115005848895502),(1169,10552375365460568563734),(1171,1288079525166702606),(1172,11142315338119512449038),(1174,11806479192865622130736),(1175,132506722082992),(1176,14027399318),(1177,1288072926217814033),(1178,1288059732078305294),(1179,517284697897535888789735245897568487079953),(1180,2629947),(1181,4611978784842518511658),(1182,2398346971951317434382),(1183,2914801762269296582678),(1184,132506990731440),(1185,3121505),(1186,8560329705971848167591),(1187,716150961068228654),(1188,76168193357941247314985006),(1189,114363102224523),(1190,3514721),(1191,2892097),(1192,176478126571600),(1193,24181431311148993462222862),(1194,3121439),(1195,157786428899408),(1196,3121473),(1197,3579082729848245289008),(1198,1134987379708313724),(1199,3383643),(1200,2892123),(1201,114856882073872445161046045),(1202,3416379),(1203,2580767),(1204,127007553347786),(1205,9335079445721964413122),(1206,8264857495984155508782),(1207,64080595611984007657504902),(1208,8892357587952331268290),(1209,3547439),(1210,68915892971990466314748043),(1211,3416445),(1213,932341891634380959),(1214,14315123807345938333762),(1215,788217356300238987),(1216,842269348257251467),(1217,1597590),(1218,3579064711052628901902),(1219,932341340804694166),(1220,1085473625686343855),(1221,517284697897535884859471750878932754882574),(1222,3383631),(1223,2892111),(1224,3416411),(1225,1135035207524417638),(1226,9298028305192797995054),(1227,139104530268376),(1228,2213875024314985824270),(1229,2951834874649078087697),(1230,62871780463815627174445190),(1231,1134992872366907451),(1232,8929061886975671803965),(1233,95668787273871),(1234,2398328957551734079502),(1235,932347939015483531),(1236,8486340030308973068315),(1237,596757224898160137502744510623),(1238,8892326058356624605360),(1239,72543814295617704243101838),(1240,3481969),(1241,1135030266030686301),(1242,1080987070167130256),(1243,4612208495362153349176),(1244,623994321104807050901956452378),(1245,1441187618644942865),(1246,5570617367),(1247,9298244482376448442537),(1248,12987070839973862924305),(1249,138554371571884),(1250,7140007401800939537316414113931281),(1251,2398346977999235465242),(1252,1135040162575352020),(1253,2028404384168011861222355525255174),(1254,11142315338119445266446),(1255,936862532081139847),(1256,15436283928),(1257,837765749099577482),(1258,2398346977998698528794),(1259,238046347968526),(1260,837705268711596057),(1261,1008893738242277440),(1262,1026942225236975816),(1263,3121467),(1264,14020088509751603503133),(1265,202864257859632),(1267,103915594293390),(1268,96218677321870),(1270,132506722107501),(1271,1085491220020134095),(1273,1080943079768596527),(1274,14020088508102268911676),(1275,123708951306390),(1276,13577366650333239574576),(1277,127007486197902),(1278,8412728729038447247554),(1279,7084252354570109820987),(1280,1040445326933483655),(1281,1026942225169916054),(1282,936862535503962271),(1283,9298140877039728304144),(1284,8855301946026721869968),(1285,124806650757288),(1286,115462613680263),(1287,4169432588351825109009),(1288,9298249011818089087188),(1291,932356186829086879),(1292,133605361385622),(1293,783705503623798799),(1295,309514329630174494103362068497),(1296,3579078226246335963158),(1297,3394610777814538117142),(1298,127006881423399),(1299,37781330205426611837419534),(1300,127007620407462),(1301,1292566082363932698),(1302,15101214870),(1303,1441220604597829661),(1304,2951834876848101343249),(1306,34155733486843123370377230),(1307,13356005721448725102666),(1309,9298244508218461757648),(1310,571997214079711165617330774162),(1312,3579064710499651502097),(1313,1288061931101593622),(1314,127007687565462),(1315,12765709902292852490266),(1316,114363102093451),(1318,3579078226249758760989),(1319,123616834470152191827386402),(1320,3579064711052628934726),(1321,13577312604388730871887),(1322,282280554205729115229634494482),(1323,72846303590546747498700859),(1324,4612208495364301086808),(1325,37782916774043986845720624),(1326,127558047432916),(1328,4612122915974116999197),(1329,113812741693515),(1330,114363102478471),(1331,981886983818403975),(1332,1508768004824694864),(1333,8486475166888452751554),(1334,1585329197751697487),(1335,111225344855148633803726895),(1336,9003092098339969966280),(1337,15101296848),(1338,190771777732688),(1339,37783101309060161311834191),(1341,127008761381033),(1342,3579082731499056414794),(1343,113808983597131),(1344,134156593717464),(1345,94904624852840169098043423),(1346,4169319985712931749905),(1347,12765561280205473407007),(1352,132506990731472),(1353,1288072926217846801),(1355,1441187618577842201),(1356,309520072064724675183499501597),(1357,9298244507668705943760),(1360,1445724207648178236),(1362,2398346976348290105366),(1363,14496096279),(1364,7158129430352400441490),(1365,13577366650333239771216),(1366,14496473145),(1368,12765709898993713274909),(1369,14094033031),(1370,12766097217358431739983),(1371,100957333674368742474727496),(1372,11142189240628413808657),(1373,118761349963929),(1374,14496194631),(1376,1089990971088339142),(1377,132506655146185),(1378,1558361475721682970),(1379,15503999177),(1380,3724379633863270596924870019535604986224394246),(1381,1855611147165237296),(1382,1135039612752437449),(1383,127008761258150),(1384,29319808829428677921341469),(1385,1585335794821431325),(1386,127008089751687),(1387,3579082725447916797974),(1388,116009685147786),(1389,37782510941183410327478320),(1390,133055538405577),(1391,1089998118048170185),(1392,37782326473739374294351901),(1393,12766119727110163742743),(1394,716158662817660982),(1395,175934276116540),(1396,1884275),(1397,15503794326),(1398,2398346975798534291481),(1399,4612122915974116933661),(1400,1040456872140914830),(1401,1067478468093370536),(1402,125358889861314),(1403,123705728876572),(1404,9298249011818089128152),(1405,76171255945347832521400536),(1407,114859759752443190873432123),(1408,1044962122311336110),(1409,1441220604597854264),(1410,1819511980663832616),(1411,1441220604597854256),(1414,127008761233513),(1415,139103791939797),(1416,15435980854),(1417,15101173963),(1418,1049465722005815506),(1419,65286606454174540853117008),(1420,65286606454173991097303120),(1422,9335156016261277352134),(1423,1441187618846277661),(1425,1562811199614845007),(1426,65286606454174540853117007),(1427,4612208486566060326968),(1428,37782510941179012280967216),(1429,65894168840374084862853258),(1430,14020088505352482938909),(1431,96768768458795),(1432,1026934524561440903),(1433,87420905635868),(1434,37783101309046965024546833),(1435,123615100291544634567647238),(1436,4611978784841981575194),(1437,122407096840658888262115334),(1438,68917073725758914401157277),(1439,1441187618846318617),(1440,98967590600758),(1441,127006881423459),(1442,5111523776171343925250159546908719),(1443,1085463729074946190),(1444,932356186829086859),(1445,1035924132972314758),(1446,9003105606938620502163),(1447,1044962122311000233),(1448,936862535235526815),(1449,4169401058206027431950),(1450,869298643206905910),(1451,128108541042822),(1452,1040428282691272873),(1453,869298644482064438),(1455,1288079523287638030),(1456,134706416214162),(1457,972886384183664778),(1458,108864201736338),(1459,873796744135131270),(1460,114363102257291),(1461,1026934526239301767),(1462,1035943376841785487),(1463,8966153560996902494342),(1464,7158124910807975280774),(1465,113812541137055),(1467,1040455772025503878),(1469,127008761307302),(1470,1040455772629483654),(1471,15369625702),(1472,11806425149669825175577),(1473,936862535705018507),(1474,29922832695026112912244742),(1475,127558852665510),(1476,127008760782983),(1477,118759269515411),(1478,132506655146150),(1479,927828394320977935),(1482,15436726350),(1483,15436873824),(1485,102258205646891),(1486,39881383643386211227351677722457473051),(1487,67704015349025832409096246),(1488,19647110851798349423779854),(1489,15436333086),(1490,16913318012),(1491,12322934001327489499150),(1492,7600923336362504347663),(1493,8412584591307564245134),(1494,15637995687),(1495,8412526042313250930856),(1496,6936818043812565958802),(1497,1135039612819210412),(1498,7158151948349799022735),(1499,102266997956777),(1500,127008760971335),(1501,1080977169931051089),(1502,1135026963334570077),(1503,72846340947976033335263408),(1505,12322906976431257542726),(1506,12322906976431257542670),(1507,788217355763310608),(1508,96217939001479),(1510,1099005317168554151),(1511,109412078534791),(1512,6936818043812565958807),(1513,842269348727054478),(1516,972892978837389458),(1517,1044962120163614886),(1518,96768768532615),(1519,10604142622),(1520,16241639454),(1521,72846193360509896266252482),(1522,1139540463667871925),(1524,12765628834750780792858),(1525,11585037196439035723823),(1526,132506788806686),(1527,599232500292505204447992463560),(1528,127558852329543),(1529,13355929156955920621615),(1530,9298140884736309698590),(1531,127008761045161),(1532,2842927),(1533,14496882823),(1534,5111766455643344563960134810321040),(1535,8597218685024296616130),(1536,1139516820946280621),(1537,96768768655499),(1538,76473561182720885484126380),(1539,58639359327890676726710406),(1540,138554639777961),(1541,1080977166776803382),(1542,4624946526731039330177480918401192),(1543,927828388281180175),(1544,133056410894537),(1545,869282146840879158),(1546,9298086833846011830353),(1547,1067455378080784550),(1549,16175112368),(1550,37783101309056312416895005),(1551,1013415479945461788),(1552,133056478109894),(1553,8265069165717538734161),(1554,932341339932188702),(1555,4624869764775942602002249773301894),(1556,1099011915177935026),(1557,12765628834200420999194),(1558,1089977223366983776),(1559,13355924648408021327914),(1560,9298023757610624966720),(1561,68915893012529460567990440),(1562,15237492540077366697998),(1563,1026919682631073959),(1564,8929151952371149840465),(1566,123615100178952994481725446),(1567,37783101309056312685486140),(1568,1012654900665982928595003260938),(1569,1085482420906836113),(1570,16242131034),(1571,14027399352),(1572,1135040162508054697),(1573,98967590600810),(1574,1026919682631098536),(1575,927840490828922958),(1576,15033327712),(1577,126453636219014),(1578,711654509138894875),(1580,12323352832794367016974),(1581,27505239328232134907518990),(1582,1035926881885814886),(1583,32342123247851515010080785),(1584,10551947470166701629457),(1585,1085495067438088337),(1586,1441214007528095791),(1587,1441187618913443865),(1588,833265447470293131),(1589,1288072927291629590),(1590,2398328957001978265617),(1591,1876184),(1592,1080969473349263407),(1593,96723363592932890121797680),(1594,1085463728873529489),(1595,122408351372412926619615298),(1596,222109000056931),(1597,13578388967448719925321),(1598,932341891634380939),(1599,252561531298705554139634548742),(1600,134156593717432),(1601,9298244508218662715563),(1602,87421241901083),(1603,13577312602188029632529),(1605,63145348290970494991996903881989120026),(1606,34458075608697675394416658),(1607,73451135912689123716636866),(1608,1855545175393927247),(1609,133605159870645),(1611,963141229284086599958348816394),(1613,68917073743777711762563266),(1614,12765583798204147130397),(1615,11585118260681968443421),(1616,11584825526706659319834),(1617,10588723865274370416666),(1619,132506990731345),(1620,1085495068646301872),(1622,932341891634348167),(1623,96768164479022),(1624,66497856824778177679360139),(1625,132506654843053),(1626,128100621664310),(1628,871575681714783856259668590680),(1629,842269349196734606),(1630,127558851551271),(1631,139102717911193),(1632,130868618297737561342353422),(1633,34156139337732942140547119),(1634,4169450606599229636687),(1635,11843057419692470886414),(1638,15436218384),(1639,37782879876059934434238478),(1640,8596691698438763839505),(1641,8043708243427744768027),(1643,132506655064248),(1644,15571148995),(1645,96723363809133160428929071),(1646,20771215915288153484462613428554760226),(1647,8928926761944420720733),(1648,837719562094108699),(1649,139102718173368),(1650,2914842299064660647967),(1651,14462490561363849658374),(1654,1080977168656080974),(1656,1135026959979126877),(1657,63173938086708093874684044),(1658,133606233538741),(1660,1139543212379734221),(1661,12765628834200420605963),(1663,1026919682966642856),(1665,1288061931101593614),(1666,34156102417216046910119953),(1667,708167596529302829302429630511),(1668,8892353066758370107560),(1669,3579078221848289452046),(1670,91281500277175285891588110),(1671,1080966172666880043),(1673,37222562414920511100912505753277169711),(1674,7600896314764337471503),(1675,981883686357368922),(1677,864778550166159376),(1678,45199187740554295826076168473851019272),(1679,981890832175677456),(1680,106394770266998495117058136),(1682,8043708236831480209423),(1683,1135039061318017102),(1684,114857251103380087652335676),(1685,32342160285471891861487630),(1686,1035934027704221712),(1687,9298140900131283918875),(1689,86446239720610822038478870),(1690,8929151952371149709393),(1691,34155733468823776722804767),(1692,1135009369000632363),(1693,1089933788093997131),(1696,127008090218646),(1697,708167596529302829295919685654),(1698,8523422702080093708430),(1700,1135039612752240809),(1701,3914960653222330725328392582561880),(1702,133600864059416),(1703,8043618117555973234715),(1704,10552519497145680912398),(1705,10552519480646496935958),(1706,37783101309056311880015901),(1707,72542412014223955658661931),(1709,8043618171438351753274),(1711,1585335794821455960),(1712,8855446057364291846193),(1713,76170370064718250629636177),(1714,1288108114616737823),(1716,594277112177051979172974813214),(1718,10067058771),(1719,981872140478005264),(1721,936862535571259531),(1722,73451099014697376670195912),(1723,1876193),(1724,1769667),(1725,7600761188634916790331),(1726,16175112400),(1727,1049465170840576134),(1728,8523368653385798598790),(1729,68917073739271363154796738),(1731,1843395),(1732,37783101309046415268732945),(1734,8560262096446395260988),(1735,15369502872),(1736,111230030769521959713120310),(1737,138554639720615),(1738,1135039612752511145),(1739,1135039612752511150),(1740,72846304045475738926186648),(1742,8486344543253510054022),(1743,118761350373577),(1744,6862837375893064073265),(1745,34155991687204313780920337),(1748,104581381537576550012780570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24741be817b030d 0x1ae4394830911fa 0x37e22785bd0202 0x142c457861111cd) (w 0xd5431141318a06 0x4dc09a8c9682f7 0xc5c0c3818b0c7a 0x8ec13241358612)) (q (w 0x4d41bd83411342 0x17cc1da853300ea 0x164c0bd88e70be2 0x24744d889770b6e) (w 0x1bec37a86f311fa 0xa6414f813114da 0x22f422780df050e 0x6a40db8be10f62))) (q (q (w 0x222c4678041033a 0x227c3ff8889119a 0x206c34b886b06d6 0x182c2f28cd711c6) (w 0x1384306857f0aea 0xc244e3404191b2 0x328c5218075861e 0x215c3d889a10272)) (q (w 0x23f458188e681bf 0x10dc1da86d906da 0x13141db83c3091e 0x233c49388af098e) (w 0xdac44f88d91116 0x4d634b886b09c2 0x8ec19f8b8b1761 0x4cc09a885706c2)))) (q (q (q (w 0x227c04384e11526 0x128c268413586d6 0x14e429b83cf081e 0x1b543788437086a) (w 0x21c09a867511e6 0x22f43b68d3517c2 0x23340d681a9032a 0x4741b5889f1112)) (q (w 0x28bc30988e6826b 0x22bc3cb88de826f 0x257c30988e70c32 0x227c06f81370d5e) (w 0x1ec434b886b06d6 0x268411d88d4826f 0xdfc1bd8437050e 0x1bec37888fd131a))) (q (q (w 0xedc22881310a6e 0x684263876d117a 0x1ec409b87d1033a 0x4a40958533026a) (w 0x233c0208315064a 0x1a5c435836b113e 0x10627088d91036 0xa4421b8cc10db1)) (q (w 0x203c45e83b708a2 0x6740d084c70eda 0x13841b5889f0226 0xdfa095c69710d6) (w 0x1a9209ac9a5198e 0xffc47181378a9a 0x104410812b17c2 0xdac44f88d91036))))) (q (q (q (q (w 0x10634b886b09c2 0x17da095caa7086d 0x5ee5408cd705fa 0x16b44a082a9026d) (w 0x17cc2f88533076a 0x236444588cf1502 0x99628a851c826f 0x10da1b6c88b119e)) (q (w 0x1b54256851591e2 0x238c33a8a8117c6 0x1db404388091266 0xdb42a281b1088e) (w 0x227c46c888b119e 0x1e4418d810906d6 0x19421b6c4db0082 0x186447388af06aa))) (q (q (w 0xdb406f87b10c26 0x239a06fc0410f22 0x2a042f884cf19ba 0x2bd41da85370a72) (w 0x172c6338423088e 0x1abc37885251282 0x23cc2bc8287051a 0x31ac47189a50eda)) (q (w 0x233c1ff809318da 0x1ffc44488cd1116 0x4241b5889f11b2 0x22f402087910636) (w 0x15346cc436d81be 0x108c57a83b50a3b 0x14fc15a89410b96 0xdd444588cf0af2)))) (q (q (q (w 0x2f841b683a10082 0x60c3d8453391b2 0x4941a080f102f2 0x1bec47e866518ce) (w 0x243c29c84250266 0x233c2658af511de 0x1e4418d81091116 0x3d409140f18082)) (q (w 0x193c5278641007e 0x24426684cf0d8e 0x253449a8539011a 0x1acc35b88f30cc6) (w 0x113c18d81090d5e 0x133c3634179853e 0x32c4e54425899a 0x494046809105de))) (q (q (w 0x1bec48e8665126a 0x496084890f0a72 0xd0c473861310ad 0xd0e527835105df) (w 0x5e46338125084a 0x22244668299053e 0x1043c8831b0ffe 0x227c06f88bd089e)) (q (w 0x143229fc40d06d6 0x30f4320861d028e 0x133426784251422 0x61c53685390996) (w 0x1adc2ba88f3129a 0x1ae404680910d5e 0x103429f89a506fe 0x222446688cf075e)))))) (q (q (q (q (q (w 0x1e4418d81090ffe 0x37c45e844f0082 0x2c12286c36b113e 0x133c19686c5041a) (w 0x14e417e8417099a 0x183430385bb14da 0x1adc2ba89b1129a 0xdd41bf86b90d6a)) (q (w 0xd0c633420d889e 0xa7c3ff8179084a 0x233c2868af5041a 0xc6c06f88bd1116) (w 0xdac44f80410f22 0x5e646688890bfa 0xd441a9859d162d 0x2adc2088a528687))) (q (q (w 0x1bc437a898d1362 0x29a455b4351889e 0xd44536840f082e 0x113c36687090aee) (w 0x319c1a182ee86a3 0xa7c1a88a4f089e 0x233c57a820d0ffe 0x37c45e88e31116)) (q (w 0x227c02087910636 0x233444485fd06d6 0xfc065812285df 0x61c04680910c82) (w 0x1acc4798663126a 0xd4432782ef0d5e 0x4243ff84cf02f2 0x143457a820d053e)))) (q (q (q (w 0x37c45e888b119e 0x227c02087910636 0x233444485fd06d6 0x134c37d403f91c6) (w 0xa7c01f8539024a 0x143457a820d0532 0x2d429988e3089e 0x2224466888b119e)) (q (w 0xdac44f85fd0ffe 0x22f402087910636 0xcb201fcbe101be 0x335c3a180cb85fa) (w 0x10dc07883b71502 0xa1c2bc86d50b96 0x24cc4d288e30cea 0x1db469a80871012))) (q (q (w 0x22f41b683a1007e 0x23641ba831b01be 0x2f84084836b113e 0x308201fc0410f22) (w 0x227c2288437076e 0x37e46c857906d6 0x1fdc0bd84470a29 0x1b5406f88bd09b6)) (q (w 0x2364043818b0cea 0x1e44084836b113e 0x310c35240df8082 0x2bd43a98af30a9a) (w 0x14944a08475076a 0x37c3b682c10b32 0x233c2bc801d122e 0x11a206fc8d91116))))) (q (q (q (q (w 0x6ec45e81af19be 0x21ac06f88e311ce 0x3c63b68be1007e 0x1ec42818611115d) (w 0x6ec0d78469117a 0xfc43580df11c6 0x3c63b680f117c2 0x2fc05d829b00d5)) (q (w 0x1b2c1de80010042 0x103c363867d0caa 0x29b40bb84cd099e 0x233445e81bf0a72) (w 0x114c05a87911112 0x46c2a687e08003 0x136c26184c701ce 0x196446c85fd0002))) (q (q (w 0xedc21a88f30de2 0x62c33a86d5086e 0x21c02087910212 0x37c47180f108a6) (w 0x227c5f0803f10d6 0x289449f400186d6 0x4410829508c6 0x19d436a8437076e)) (q (w 0x2d404384530316 0x21ac06f88e301e2 0xdac44f88d9007e 0x1043c88be10212) (w 0x123c2ba8a5c8003 0xfb402684f908e2 0x1b2c0ac8ab7077a 0x140433e87b1115e)))) (q (q (q (w 0x133c27d850b0a12 0x14e453684cb099a 0x222446686fb0e52 0x402087910bfa) (w 0xfe1b5889f089e 0x1ec415181970ed9 0x1e4418d8a2f06fe 0x2e1205dc0010082)) (q (w 0xa6c1508357027a 0x27d45f483f30b16 0x22bc46f859513f2 0x11a43b6807f126e) (w 0x257c3a489b112ee 0x14dc37886f50de6 0x21ac0cc87b10a16 0x401f88fd0176))) (q (q (w 0xfe1b5889f089e 0x142c06fc1970f61 0x2ec0d1886a81e3 0x3c429b86fb11fa) (w 0x401f80830eda 0xfe1b5889f089e 0x1844457820f01bd 0x4309885711be)) (q (w 0x21aa06fc36b113e 0x6642ba81259b46 0x83c1db87b10ada 0x237c30888af1786) (w 0x1db430988570a9a 0x113c01f88e701be 0x1e441b5889f11b2 0x2b0201fc0010082))))))) (q (q (q (q (q (q (w 0x25ac1db854508fe 0x237c4578c111786 0x227c44588cf0c22 0x69c09240df89b6) (w 0x114c06f8bfd0aea 0x227c46c88cf016a 0x4020879106d6 0xfc45e84db0b6a)) (q (w 0x2d40d2876c816b 0xfe000803f117a 0x22f43d8813114d9 0xdac44f81a5032e) (w 0xfc4c686f10002 0x83c61640b58eda 0x184446f8857115e 0x1bc44e240df8c26))) (q (q (w 0x1ec406f88e7131a 0x2d423d886b0332 0x1043c886d911fa 0xdac44f8001007e) (w 0x258c2858c2c824b 0x37c4738125115e 0x11ec43581990f62 0x1b4c47e8977016a)) (q (w 0xdac44f803f0db2 0xfe00080410f22 0x2d61f9823112a5 0x1bc44c68d3b0869) (w 0xfc44f850314da 0x68c61c81990f62 0x40d388bd06d6 0x26344bb898a81bf)))) (q (q (q (w 0x227c53686f10de6 0xdac0d18c39007e 0x4c400081a7117a 0x1ec445e80df115e) (w 0x37e0008199034e 0x1864092c1971341 0x41bd847b0eda 0x1e4406f886b0636)) (q (w 0x4c407c41798082 0xac091831305ce 0x1aec1de80030042 0x103c212897d0cbe) (w 0x13342fe8889119a 0x40c0208791099e 0x29b426583b7098e 0x37c435831b0a72))) (q (q (w 0x198c34e80410f22 0x10dc35b894d0d66 0x5e4357898d086a 0xe01f836b113e) (w 0x6943b68b0d190d 0xedc00188bd0a9a 0xdac44f88d9086e 0x37c435803f0002)) (q (w 0x1ad44d886af131a 0x69445e400382f2 0x8644f8c39089e 0x2c72015c1a50001) (w 0x10dc5fe8607076e 0x1abc35c898d0aea 0xac3b6847b0546 0x16d444f88cf09b6))))) (q (q (q (q (w 0x37c435831b007e 0x8400180410f22 0x168a015c36b0002 0xf441f9825309fa) (w 0x16ec05e89c114da 0x19644a68437086a 0x1adc35c898d1362 0x11ec15186af0d6a)) (q (w 0x2c3c47340f98636 0xedc28084cb1582 0x253421b8a6d0a72 0x227c35786b7131a) (w 0x8400188af007e 0xac45e836b0002 0x239c30981248247 0x1db418d837b0176))) (q (q (w 0x22bc01588bd01f2 0xfc06f886b0006 0x1043c880010042 0x2ee444836b113e) (w 0x13f426782990b45 0x14e435c83f30a02 0x15d421a8a5314da 0x48c4c689b1129a)) (q (w 0x2ec35786b50d6e 0xc6c01f889f1112 0x1043c880df10d6 0x40108003115e) (w 0xe01588bd06d6 0x1a9456182b31355 0x236448b85790a9a 0xc471800106d6)))) (q (q (q (w 0x32ec5d940218a5e 0x18ec3b682b5013a 0x215c2a688df0d4a 0x14043458a5706aa) (w 0xdac44f87ff1112 0x238c2bc8001030a 0x8443588d90006 0x5ec27c402b91ce)) (q (w 0x10cc29c83ed0996 0x26344a680f11a6a 0x59c27d86af0d6e 0x15bc52b8b03076e) (w 0x215c35288190fc2 0xac45786190a9a 0xdac44f888b11ce 0x84435831b0af2))) (q (q (w 0x400188e311b2 0x329a010c0410f22 0x132c57a8a510b4e 0xfcc1db81370057) (w 0x237c4578ac31032 0x233c01086110a9a 0x23641b5889f1116 0xaa010c00311c6)) (q (w 0x206453d83f3076e 0x18442a688df115e 0xdac44f888b119e 0x8400188e311b2) (w 0x15e46c98bda8057 0xac2a68d94807f 0x236400188e30042 0xcb41108bbe8043)))))) (q (q (q (q (q (w 0xae17e801d0be2 0xac50881a70a39 0x22f426d8a8119ae 0xc47185790042) (w 0x233c46c80410002 0x32f421b40039116 0x23d4581402184de 0x20f205dc9270057)) (q (w 0x15d435c40038006 0x2fc421b40df862a 0x3e62a6857281e3 0x62a091c0990885) (w 0x142c56b41258256 0x4de04984368263 0x59e22484ff0a6d 0x18320bcc4e10385))) (q (q (w 0xfa42c3420d897e 0xbbe082864085cf 0x13c01382110495 0x624137826d019e) (w 0xbac48e89730316 0x8462f88a80804f 0x92e548826107c5 0xdf210cc2190aa1)) (q (w 0x9e47e837f004e 0x2a0c13881fb059d 0xa2c14789650d26 0x318462f86710cea) (w 0x10a136c231010a 0x113c4c2404387d6 0xd0e0cb879e859f 0x32ea1a8c50109d9)))) (q (q (q (w 0x10242224353812e 0xdb6373879686d7 0x14044318505183d 0x34e22880d287d3) (w 0x12121f5cbd30325 0x1b943ea44118186 0x540078c26882f 0x22e462f87c688c7)) (q (w 0x7b460244698ec6 0x3e223ac32d070a 0x313207cc2770c1e 0x1832195c32b064a) (w 0x15e466c44d3903e 0x15c031842c8a1b 0x2a045ff86068a2b 0x265c2a68a7a8a3b))) (q (q (w 0x1d4449345258b0a 0x111c21a4533829a 0x19d427d86d50a8a 0x14fe1f981891a56) (w 0x211c2a682e91135 0x26ec35789030c26 0x1d7c14382a91022 0x313c2d482bb1282)) (q (w 0x15e466c821110be 0x2a042f585f30a4a 0x25ba15dccd7062a 0x5400785a70782) (w 0x92c5488a0b0032 0x15742f982bb1016 0x8442bc8cd90a4a 0x183c46c42bb9502))))) (q (q (q (q (w 0x7f60fe87de85d3 0x212215dc2bb05d1 0xdf21e0cd531246 0xa8c2dd45518546) (w 0x7240e685908b0f 0x16b623785c8839b 0x1f322bec57d0b95 0x1f1c3e787c5041e)) (q (w 0x193e3ca87c30f7a 0x181a17fc2f905fd 0xc1c13546518aca 0x197e47e897306fe) (w 0x4d60498ce50269 0x19961aa85050cf5 0x183234bc32319e9 0xe2a065c6070196))) (q (q (w 0xcc13e46cd8646 0x140453640338502 0x3b607682dc84fb 0x110a16ec50309e1) (w 0x364441346e59046 0x9c46ab853a8dcf 0x50c16e453b84de 0x14e432c86f485bb)) (q (w 0xf7c3964659817a 0x18aa1efc4410886 0x28c2384ca7309b6 0x237444e8bbb07e6) (w 0x14143d6472d8ed6 0x35a43e9475391c2 0x22b40a688548edb 0x170c03182808f23)))) (q (q (q (w 0x2845b485d713f6 0x9ae149826a8f63 0xa1f2c3e50909 0x16546a547d18bf2) (w 0x1fde3228a6e8fab 0x21422e87f50311 0x1fde3fb8c648feb 0x22823ffc31b1741)) (q (w 0x2a4a407c8bf174e 0x26b2408c2a311f2 0x1584456481b91de 0x208614989f88ac3) (w 0x150e2218543135d 0xe8233dc3550cf5 0x12b424d483d850a 0x2394149886c90af))) (q (q (w 0x204c42b860a90d7 0x227e2718ce29113 0x22ea457cbf50f8d 0x1b7245ecbbb1846) (w 0x6bc3d348cd8a02 0x224c03387a6919f 0x212c45188b9117e 0x165443340679366)) (q (w 0x16f42db886b0526 0x1f3c04985608b6f 0x158644e88e50f5e 0x72e0a681cb0311) (w 0x21ae0f78c8f0495 0x221a46ac453086d 0xc9c1c548df8a1a 0xa04619823b11c7)))))))) (q (q (q (q (q (q (q (w 0x23c60cc8a6691cf 0x23d601880a50fb5 0x244e22284190885 0xc0c25980dd01f9) (w 0x3f62f9836509ee 0x25cc48e84890401 0xd9615c8c4e8403 0x64a244c2b50b95)) (q (w 0x16142e544b38152 0x10bc57a82ba8be7 0x247e2ad8af2922f 0x2091c1231339) (w 0x17ec02040018bf6 0xaee00e82ba8083 0x2d8a435c50d10d5 0xcbc6ab49239af2))) (q (q (w 0x5462828150924b 0xfa271c4e3161d 0x306c40d403f8c26 0x24ae6be8a3a9037) (w 0x2be249bcd7914d5 0x35e45ff493f98de 0x258e0c28d4292a7 0x143a4b7c3ab1ae9)) (q (w 0x39c203450f8a26 0x118e0f98462880f 0x48a11cc1c90471 0x35e431541238016) (w 0x3f619180fc8c57 0xfa3fac2950fe9 0xecc4b7403f8a1a 0x12c60f684b08767)))) (q (q (q (w 0x18ea198c5010661 0x23e40c4463b8dba 0x248a148c0850522 0x2e241e2800b1a8a) (w 0x130a47ccb7d16f6 0x4e4515496f8bbe 0xda46a749799a06 0x262e3088ac0930b)) (q (w 0x6ec1e6c3cd0fa5 0x1daa4cec8bf034e 0x113c6aa49a18112 0x8ac0a68a30934b) (w 0x1cb24d5c42f1146 0x872396c8ad0f22 0x1f2c3b387ab0a16 0x29ca10ec8db1352))) (q (q (w 0x1d8a315c4db0c56 0x195436347679356 0x8b411a80f700d2 0x1a619b817f0302) (w 0x13ba07bc11f02fd 0x424417411f8c4e 0xac4058417f8f06 0x86c37c46279756)) (q (w 0x88c5ac4207840e 0x32ec1d04655969e 0x26ae59184ee8df3 0x1ef43e98b290f7d) (w 0x53442349ad8f8a 0x30aa4ddc7c31122 0x1b742aa49c5829a 0x2e545f686a9199a))))) (q (q (q (q (w 0x22e43b3884a938f 0x102a3b3c7c71126 0x4c058440b80ba 0x5ac45849cb801a) (w 0x2284472880f02d7 0x279648e8d64901f 0x28c24f5c3dd08f9 0x224c45d87631846)) (q (w 0x224c45c83f30f8e 0x2e9c61149f19146 0xc6c0154a11886a 0x5fc3c188610316) (w 0x2bb2015c82f1092 0x217c3c08a138692 0x285641689bb108e 0x1f3a50ec1090829))) (q (q (w 0x1f341a4833114ae 0x1f4c45787bd0f7e 0x28963e187c50f8e 0x1efc3e782a30e9d) (w 0x1ffc3c949ad935a 0x197c3894a2f907e 0x28e628088a09467 0x2ac251dca1310c5)) (q (w 0xd5442c4a3f890e 0x2242525c99f0f3a 0x30c44304a399472 0x16e42278d2694bf) (w 0xd2452d45b98b7a 0x29a6235894a94b7 0x12be25788ef0d9d 0x1b3e434844f10bd)))) (q (q (q (w 0x17ca535c44f10a9 0x93c31e45f3855e 0xdec10a862505da 0x92411c424f86fa) (w 0x29e619a8333009e 0xefc4058d7308cd 0x18944ef833688cf 0x39607282de93bf)) (q (w 0x24aa16fc6010bc5 0x186a2e2c5c50c5e 0x35e44b54a7b8012 0xb240d8836e9513) (w 0x18cc1c182f90c26 0x189a17cc2230c06 0x5c460682c9034e 0x3c00a81f308f2))) (q (q (w 0x227c2a282230ab2 0x156454482f909ee 0x226a007c57f0af2 0x10dc3af87c318be) (w 0x1a3c5c782010db2 0x1d844c2899a83e7 0x7cc3e288910f4a 0x6cc0d382a50742)) (q (w 0x15140618447050e 0x1d54682883883e7 0x104100c83b0f36 0x88c020882c8447) (w 0x30c0de8c4517c2 0x272c42b8bd88083 0x2eb45604223850a 0x1040d680cb0446)))))) (q (q (q (q (q (w 0x117c1d7825503ce 0x2c7a020c0c3058a 0x1e6c41286e70c8a 0x15d400185fb104e) (w 0x1040cd81a10196 0x184430981e7050e 0x117c30786330186 0x10612e82610a8a)) (q (w 0x1040f983b71581 0x184430983af08be 0x1ff2020c5450c1e 0xdaa0f9c1ef07ce) (w 0x2b741da42238016 0x1040f984e303de 0x151430786110c66 0x138a020c25d04c2))) (q (q (w 0x7bc0208be30b86 0xed2020cd790a8a 0x146c28f81ef1af2 0x21fa0f9c57f0082) (w 0x2b0212ac88b0bf2 0x7cc12a896b07c2 0x144c307851b03de 0x10602085210082)) (q (w 0x212409d8c550f39 0xc6c43041f386d2 0x338441742558f06 0x9865af882e84bb) (w 0x357a17cc4530b0d 0x1746c043698996 0xdbe3cc89690886 0x2dba1c1c6150011)))) (q (q (q (w 0x185c001445f801a 0x8da289c5fb09c7 0x50409e824904d2 0x2fa42c789f9004a) (w 0x257c3a489b11786 0x29b437886f5131a 0x1d6c3b588bd0b2a 0xfcc3b1850b085e)) (q (w 0xb742898756827b 0x5063aa83f30ec6 0x111c22589ed05e1 0x59c29a85fb0af2) (w 0x257c378873d0a6e 0x142c3b2875b0282 0x50666687550ec6 0x83c378813d1869))) (q (q (w 0x10bc3b588bd14da 0x4f60a087630a16 0x1d2c09d84170f2d 0x4f40d381b90e9e) (w 0xde44a0413d8eaa 0x1cbc3aa8ccd060a 0x1bac3b588fd0c92 0x1d745f483a30b26)) (q (w 0xd5428283f30286 0xf8a0a0c13d0eb2 0x14a211bc9410846 0x9a61a383370d42) (w 0x29421bcc14d15d9 0x24c5174417889e 0x112e3e988a110da 0x23844508a33185d))))) (q (q (q (q (w 0x342228dcd39107e 0x146c458451f9a92 0x148611886a28a37 0xa145a5803b0445) (w 0x298c4854223815a 0x1a92294c14d0a66 0x161e5c689410436 0x31fa313c22118b9)) (q (w 0x13b4012804b0916 0x257c5e2843317d2 0x297a012c3f3131a 0x27e2025c6150c1e) (w 0x1532319c86918e2 0x106c53246458c2e 0x18542a6468f8842 0x1d6e01889ce8d47))) (q (q (w 0x1d9600580a51b39 0x1004037894b00c9 0x13b2037c0991492 0x28223b5ca471592) (w 0x41c19047fd83d2 0x77c326863f0d3e 0x43a190c0d105c6 0x18e431e8661167e)) (q (w 0x20a43ec88330c6a 0x822087c297053a 0x20b45988af11812 0x289c03d808704fe) (w 0x187411382350642 0x20cc1a482910742 0x40c41487d9106a 0x18fe14b829d050e)))) (q (q (q (w 0x20c42aa85e50291 0x23640d686150cee 0x1de40be8af10f36 0x2dc08781050192) (w 0x20b403d807d0102 0x1abc39e8a930312 0x1a9c350866b0c8e 0x20d41a4863f066e)) (q (w 0x339a03ec3150206 0x3441908639063e 0x1a840c483350102 0x1abc11a822d11e6) (w 0xd2403e837d1672 0x1f641487d91066 0x20d45988af11695 0xcdc416807b044e))) (q (q (w 0x23cc3508a930312 0xd2414883a10d5e 0x1f441d40b78206 0x2dc583837b0546) (w 0x12c45d9407d8692 0x2de2e78ae90af2 0x3024019855f0cfd 0x187418a80b7044e)) (q (w 0xa74151864d1076 0xdec11682e3050e 0x1abc19b8335160e 0x61c33888f312ca) (w 0xe8441987d900fa 0x61a03ec3490522 0xd2403e8ca300ea 0x1f630a800280eb))))))) (q (q (q (q (q (q (w 0x253c58140b78bf6 0x43e30780028193 0x34743b141498bf6 0x13d42808505009e) (w 0xe7c1ed848d09da 0x1b0c3818577073a 0x92438086830ca6 0x27e42c78549042e)) (q (w 0x17f42ca8a371556 0x33c451a404f8bf6 0x1c3438e804f1172 0x1b4c4c6865b1322) (w 0x136c45e8a110db2 0xc06380790996 0x16d421784e90bf6 0xa1c565404f8c3a))) (q (q (w 0x10d45d7856f131a 0x78c0f086c908a6 0x2f1c0ea8bb5039e 0x17f4059804f0dfe) (w 0x1c2a027c983085e 0x136c0d3837f07d2 0x27e413788b9060e 0x1bc435782951382)) (q (w 0x10d436c89730e3a 0x4f40cc874c82fb 0x5f43b488210c66 0x22f209ec71d0b6a) (w 0x1d320bec44714e6 0xfa428287530b42 0x136c0d3819b0e16 0x5f421a898d0e3a)))) (q (q (q (w 0xc27480090b6a 0x78630e842f0bf6 0x1f8414080a1009d 0x163c2a38287044e) (w 0x22e439c8a3713f2 0x1b4c38685fd116e 0x4f41d0861d0e3a 0x16d40be8435131a)) (q (w 0x17ec00184e90012 0x1bc413e81e1085e 0x16d40be8435131a 0x17ec00184e90012) (w 0x2e04436404f885e 0x4cc4bf81a70742 0x68427a895d0f26 0x236c45f84870796))) (q (q (w 0x1e430784c5098e 0x4f62fd80030bfa 0x136c0f0c60f117d 0x264436c88fd027a) (w 0x16d40be84350da6 0x17ec00184e90012 0x132c5a9413d885e 0x10b42058192845b)) (q (w 0xe8414a86d10b26 0x2574099897f00e2 0xf2c1e183b509ea 0x234c5de84870922) (w 0x131426388db0ede 0x8b403c860f0e16 0x13c09e852f0902 0x1b4c4c885fd1306))))) (q (q (q (q (w 0x242da817d086a 0x10bc2fd800309d2 0x16f4109826e809f 0x11ec436413d852a) (w 0x1e4c5368bbd0332 0x1b6447e860f0ede 0x5f421a898d0de2 0xc27480090b6a)) (q (w 0x1542116c42f0bf6 0x66c42c886d133e 0x1dbc45f8617034e 0xc30785fb0006) (w 0x1b6447e822d0bf6 0x242da817d086a 0x10bc2fd800309d2 0xc1c66d8866845b))) (q (q (w 0x66c47689f904de 0xe8430e85b5034e 0xa764fc88b884df 0x16d40be826f11d6) (w 0xdfc433426f885e 0x16f42ba860d062a 0xa8c43342e393f2 0x2cbc2c743218ed2)) (q (w 0xb8c14383210b2a 0x28f2171c191034e 0xa04431839d9926 0x22d414382a30506) (w 0x22dc3f780a1053a 0x17f46bc82e30ec6 0x1b4c38685fb0006 0x1c7413781170232)))) (q (q (q (w 0x1b6447e8973131a 0x10bc2da817d086a 0x28dc5a18aaa84df 0x136c25f88b71172) (w 0x1b4c38685fd04de 0x5f421a898d0e3a 0x8b413e842f0b6a 0x2634378804f0226)) (q (w 0x242da817d086a 0x17ec00184e9085e 0x26344af876a809f 0x1bc403f822d8106) (w 0x1d5c2288d5f01a6 0x210c3ee85fb0bfa 0x5441a1407f8a02 0xad41d082310a42))) (q (q (w 0x357a137c2870582 0x8c46178711129a 0x14c214ec5470996 0x218c025875908a2) (w 0x1c4447e894d06fe 0x20c3b542e38e26 0x1bc411680d28687 0x12c3ac885b0a62)) (q (w 0x17ec00185fd10c6 0xc4c01e8126845b 0xa1426481f50206 0x2f0c03d8083076e) (w 0x1d8c3c28877086a 0x2b6c34e898d0cc6 0x8b449686af0d66 0x89c11a8a91088e)))))) (q (q (q (q (q (w 0x7342c985530b36 0xc54171858b0b22 0xacc2ed85e11902 0x136c26585fb0006) (w 0x151c1f9828709c2 0xa744ed8066807b 0x185c01e83a10a42 0x136c21785fb0006)) (q (w 0xf613784e9050e 0x7140ab8155039d 0xec25f82b30326 0x15bc2b68d971046) (w 0x15e4286826f007a 0x21b201ec4e109b6 0x26340b78995152e 0x14e437d86f111fa))) (q (q (w 0x146a041c287182a 0x21b41d08d970a8e 0x22fc04182c1056a 0xcbc1f9803d0f26) (w 0x138426d84cb0b6a 0x10bc274860f050e 0x219a01ec5fb0006 0x312a041c8b915b6)) (q (w 0x20c6a486970572 0x132c307803d11c2 0xc2bc828709b6 0x1854455403d8bf6) (w 0xad44a68cb88107 0x148458383a10d6e 0x345a093c28710c2 0x49c6a486970572)))) (q (q (q (w 0x1854451860f1162 0x132c217803d0106 0x17ec001857909b6 0x352434b8364807b) (w 0x183c45081dd0af2 0x132c44986151122 0x2bd2041c28709b6 0x49e286871716fe)) (q (w 0x225c0aac23715e9 0x552041c50d0106 0x49c041803d1836 0x14342fd80030bfa) (w 0xed42ed8ac2807b 0x2b0a041c50d046e 0x1d041da83dd12de 0x177c55d80ca82ab))) (q (q (w 0x265c0a98a810a3e 0x5be66b82210af2 0x15bc6cb82a9186d 0x54c66b822102de) (w 0x20c6378579132e 0xf43d08a8118de 0x55201ec5fb0006 0x2bd43d08a81132e)) (q (w 0x15e42868c1b046e 0x30dc5058b8c8107 0xaa42ed8d9682ab 0x265c637822102aa) (w 0x15e466b8a8102a6 0xac334886682df 0x289450a8093026a 0x17ec001844b0c2a))))) (q (q (q (q (w 0x147a015c3a1065e 0x136c143802b0d2e 0x183c2fe812709c2 0xf4041816f0af2) (w 0x15ba015c5fb0006 0x20c2bc802b128a 0x217a015c5fb0006 0x218402587590dba)) (q (w 0x4d630a837f18e6 0x4d435b894d1a41 0x53403a41358c2a 0x22fc45c876310c6) (w 0x185451281351146 0x183c2f78c81062a 0xaa41598d8f02aa 0x49c01582b5055e))) (q (q (w 0x5bc26584db09c2 0xc2fe8083050e 0xae01e832f0bf6 0x175c5bd85c30dc9) (w 0xd24651403d878a 0xc3c18481fe824f 0x4d61a4812711f6 0x2df44d180371661)) (q (w 0x244c1da416f96f6 0x73639b8008838b 0x73440588ef0fe1 0x207461441dd8012) (w 0x280c40585ed0c16 0x148443241ff91de 0xaa415c822d8742 0x9be143802b0bfa)))) (q (q (q (w 0xa76305881d0bc5 0xed462e826f0449 0x161414e85ed0bde 0x236c354871b1256) (w 0x130c26282bb077e 0x2dc00481ff085e 0xac2fe88c310fe 0xb8e2fd8003065e)) (q (w 0xe843e58a1f1999 0x74c05280a30132 0x236c1378c5d05b2 0x1aa438d860f0bc6) (w 0x7fc1ef84cb0aaa 0x136c45b881b065e 0x18042c28af50d1e 0x2dc004887f095e))) (q (q (w 0x17f446185fb0006 0x74e01582e309be 0x7fe3478af50f31 0xe841198bf903f9) (w 0x1ec05180a50f96 0x27741128441050e 0x7fc3648467076a 0x121c24c84911016)) (q (w 0x2dc2aa800903a6 0xcbc2fd800309f6 0xac2fe887f1186 0x1f2c13683a083a7) (w 0x155405180a50d52 0x1bc30a8441199a 0x17ec00184610802 0x17f401588c110fa))))))))) (q (q (q (q (q (q (q (q (w 0xa74262406f808a 0x1ee40fec4910bda 0x7fe57a82bb0e36 0xcbc2fd800300de) (w 0xac2fe887f1186 0x10bc0ff406f885e 0x9b643f88c303ff 0x2a424385290f95)) (q (w 0xf1c5988a0d00f6 0x132c2fe88c30eb6 0xb8e24c8b4c85b3 0x182216cc2d90f31) (w 0xb8c62e8585103e 0xaf4143822c8627 0x180462e892f0be6 0x183c46d83130bde))) (q (q (w 0xb64364871b0d52 0x29cc45b86150aaa 0xcbc136846103a6 0x1bc01585fb0006) (w 0x9bc2d5422d8bfa 0x183c46d846110fe 0x17f413686a9075e 0xac2fd8003065e)) (q (w 0xaf62c284d284df 0xc4c11685ef18ba 0x155416c86c904de 0x29cc45b871b0c2a) (w 0x17f4037826d08c2 0xac19785fb0006 0x17bc313406f83a6 0x254c28e860d0b96)))) (q (q (q (w 0x133c395422d90fe 0x1adc4a68535099a 0x27441bd840d164e 0xc541928349076a) (w 0x181c30588650b06 0x317417085ef1926 0x12442aa8501057a 0x21f4461822d092a)) (q (w 0x29cc45b806f10fe 0x17ec001860f11b6 0x8b601585fd03a6 0x40c08b862d0f95) (w 0xd0a136c89908be 0x65c66680d308a2 0x1b2416e80450f56 0x1bc408c898d12be))) (q (q (w 0x21f431685350f96 0x236c28084cb0fe6 0xfcc2fd80030c1e 0x17f4015806f1132) (w 0x32143e540458206 0x2db44af8a8717d2 0x9b429a80450de2 0x1aa42aa850107e6)) (q (w 0x22dc03788990c2a 0xc30788db0996 0x11601585fd0bf6 0x1aa2136c1d314e6) (w 0x226453e826f87e6 0x140424384cb00de 0x236c13684950aaa 0x8b42fd80030c1e))))) (q (q (q (q (w 0xac0e98a73116e 0x6ac10e422d8bfa 0x17f444c81b5033e 0x49c1878510843b) (w 0xcbc3d589a9008e 0x1f2c3f988c110fa 0x2a4c344426d8bfa 0x9b43e58899024e)) (q (w 0xcbc037821d10ca 0x17ec001860f11b6 0x17f40e98a73116e 0x18542aa426d8056) (w 0x1f2c136814d05b3 0xac2fd80030bfa 0xb760ca88a884db 0x23f43248ca11605))) (q (q (w 0x140416e84ef0dd6 0x2aec50c84870aaa 0x21941a4826d0226 0x1bc19784e1043a) (w 0x183c46d8a73116e 0x17f42fd800303a6 0x2534253421d8056 0xdec59386b70bca)) (q (w 0xdd41a4831b065a 0x79c0f68a73116e 0x74c116860f11b6 0x27442fe85fb0006) (w 0x1a2116c02b043a 0x114469687ab0e6a 0x14d429b8167099e 0x257c33686490de2)))) (q (q (q (w 0x21943548be90dd6 0x21f41978501045a 0x22dc03788991182 0x74c30788db14e6) (w 0x27442fe85fb0006 0x22a2136c02b043a 0x8b4432826d0332 0x236c05b85550a02)) (q (w 0x22dc2fd80030c1e 0xac2fe81d314e6 0x42431686a8845b 0x1554280822d0f96) (w 0x236c10e89d1016e 0xc53988b70c1e 0x1bc44c81d30bf6 0x24da0e9c5fd0056))) (q (q (w 0x25c423b821d8922 0x135410e422d89b6 0x183c5d2421d8756 0xb766cf893684db) (w 0x1bc44af826f09d9 0x140416e84870a6e 0x111c44c860f11b6 0xc037822d116e)) (q (w 0x21fc46181d30bf6 0x319a137c02b0bfa 0x2ad402242e18692 0x1404378895f0d52) (w 0x132c30788db0a72 0x22dc223889904de 0x230c43f81d3045a 0xc015806f0bfa)))))) (q (q (q (q (q (w 0xc01582d90bf6 0x141454c40458bf6 0x1be19787ab0e6a 0x66c43288090f95) (w 0x181c2f2806f0366 0x24c41f383150206 0x155402288d7188e 0x121c30788db1132)) (q (w 0x29cc23c8ccd05ba 0x87443f80b70012 0x17f446185fb0006 0x27441a4837883a7) (w 0x66c0d688650f96 0x29c42f2806f0366 0x29cc16e848703a6 0x236c2aa88c3008a))) (q (q (w 0xc05b80090c1e 0x1f2a037c5fd0bf6 0x74e45b8501074e 0x17f443283490749) (w 0x1554280804511ae 0x74c0cc85e5016e 0x22642aa804511ae 0x22dc05b860f11b6)) (q (w 0x17ec00185fd00de 0xb840cc886483a7 0x274453686fb11fa 0x226402288d71576) (w 0x155403788b70a02 0x17f405b860f11b6 0x17ec00181d3090e 0x9bc20a87ca84df)))) (q (q (q (w 0x74c24384c50206 0x2dc30788db0aaa 0x22dc22785fb0006 0x226402288d700de) (w 0x1cd41d241d38bfa 0x235c19785e503a6 0x22dc2808899008a 0x183c46d855500de)) (q (w 0x17f42fd8003016e 0x22a41d186a883a7 0x235c19785fd0e6a 0x2dc2aa8501008a) (w 0xa7c1828a7884df 0xdec1768c6513ea 0x11446b83491652 0x155428085fd1182))) (q (q (w 0x6643e542d9816e 0x181c4a984870466 0x257c4bb82d910ca 0x1bc437988fd0c92) (w 0x74c1378a6d0df6 0x1bc45b844f0a02 0x11446b860f11b6 0x2dc2fe88990aaa)) (q (w 0x9ba037c5fb0006 0x219450e87cb0332 0x14c437d88fd05c2 0x132c05b85550a02) (w 0x226402288d7089e 0x13844e884db116e 0x1cd2037c5fd00de 0x1bc13641d38332))))) (q (q (q (q (w 0x23ea037c5fb0006 0x74c3e5426d8212 0xb8413689f510ca 0x1bcc47e891d12ee) (w 0x274428085350df6 0x132c26d84e1116e 0x1aa405b8555065e 0x235c2fe814911b6)) (q (w 0xf9c39d41d3808a 0xe0430383a9077e 0x1bc05b804503a6 0x1b240518b8283a7) (w 0x140458b426f80f2 0x230c2238171116e 0x1c6216cc5fd10fe 0x235c45b85010e62))) (q (q (w 0x236c05b8555008a 0x1f2c0e985e50292 0x255452142e18bfa 0x2cf427d87ab0e32) (w 0x9bc3e582e11936 0x40c1df83b505b2 0x131426180390b2a 0x11446b85dd0d52)) (q (w 0x2dc2aa887f1186 0x17f40a488db00de 0xc0e985ed0bca 0x1c6435440398bf6) (w 0x140429a86f312ee 0xe426584db116e 0x52446d81d30bca 0x17f446b80b70aaa)))) (q (q (q (w 0x45c5224039808a 0x23e4037c5e103aa 0x245405480a3015a 0x1e920e9c3c516fe) (w 0xd3c21a87ad07e6 0x263440786ed0d32 0x14d437989770de2 0x30bc39f426f9366)) (q (w 0x2243b442d98462 0xb8669282d91136 0xc4e46e8a0f0ed1 0xc4c3ea82d91159) (w 0x2ef216cc6090aea 0x15c430282d90332 0xb8429d880f03ea 0x1bec4b9832f0742))) (q (q (w 0x14e43788749131a 0xa1216cc4cb117a 0x1a5c2d785670a2a 0xb643a1897503da) (w 0x151c2ed81d515ea 0x45c08c84bf0736 0xcbc30a8a7b0322 0x136c02284810c1e)) (q (w 0xc01c84d503a6 0x15b216cc5fd0bf6 0x68c16c42df85be 0x22b439787ae85b3) (w 0x19244d885b911ca 0x22f429c86fb0dea 0xbd414382b10332 0x15d42c086050596))))))) (q (q (q (q (q (q (w 0xb642b68b7705be 0x132c022860f0c2a 0xe426a81d309b6 0x12f42fe85fb0006) (w 0xb6608b8119097e 0x157417ac2db0bc5 0x45c16c81f10aae 0xcbc2fd8003097a)) (q (w 0x83c0cc87a885b3 0x231c46586151a2e 0x7c40f581ef112e 0x10dc6bd8d288627) (w 0x64c03d8343901e 0x178c1db82db01d2 0xcbc2fd80030992 0x78a074c9b3008a))) (q (q (w 0x63c5c489a312fe 0x5cc4ba8b76831f 0x30dc0c7819314ce 0x12ec2b685730b02) (w 0x18540cc89830932 0x26344bb80e8831f 0x136c29c86f10de6 0x63c30781990c2a)) (q (w 0x17f426a81d30626 0xe416c80450996 0x22f42fd8003065e 0x13540e984db0346) (w 0xc01c80450bfa 0x16543d640e98bf6 0x187c376834f0f5e 0x1ec0c981331b52)))) (q (q (q (w 0x22f44af897704de 0x14d40d186f10de6 0x17942f581991366 0x132c30a84db01d2) (w 0x13540e982d9008a 0x17ec00185fd0072 0x102c029842c81d3 0x5cc030842c80a7)) (q (w 0x14e029819300aa 0x1204029860f0b5d 0x17bc0cc82e30346 0x2bd400480e903da) (w 0x11419783130c2a 0xe426a81d309b6 0xc16c89830bfa 0x178426440538bf6))) (q (q (w 0x10dc44d40558aca 0x305c1d082e117e6 0x1d244c6832f0b26 0x3a64d9834280c3) (w 0x3a403d82e1195d 0x25dc0d1812f117a 0x1bc4379898d0e92 0x66426589b30a6a)) (q (w 0x132430483b70ad6 0x11430785e10bb6 0x17f426a81d309b6 0x14c02a86150a8e) (w 0x17ec001803905b2 0xcd40a1877080a7 0xdec18282550636 0x267c37d88fd0c92))))) (q (q (q (q (w 0x1144d986670a6a 0x136c265860f00ab 0x17ec001805309c2 0x2a4051806e81d3) (w 0x3432037c5571a8a 0xfb463882e1086a 0x279c032812f8742 0x3fc0c1837104ae)) (q (w 0xa040974065865e 0x16bc1648515085a 0x1d2403281e903da 0x1bec3788973131a) (w 0x120445e81910a72 0x1c40ab860f032e 0xcbc08c811703aa 0x138426d84cb008a))) (q (q (w 0x24074854700a6 0xe6c2ab8af50c2a 0xc01c84d500de 0x18437840658bf6) (w 0x22f42058539085a 0x65c0c982c50902 0x754038815712fe 0x13241db83cb0ad6)) (q (w 0x132c022860f0bc2 0x3a42a3805309b6 0x155c57a86150012 0xe426a806f0736) (w 0x18603285fb0006 0x14ec494830718e5 0x23f44b9874905c2 0x31c429c86fb0de2)))) (q (q (q (w 0x4be022832f117a 0x25fc1d081970c1e 0x14c26d84cb02ae 0x1bc30a80e90a8e) (w 0x17ec001803909aa 0x65c097417380ca 0x151c02984db0996 0x1354037861501d2)) (q (w 0x183c2fd80030072 0x1d7a074c5fb0006 0x22743c0885f08f6 0x1bc447e898d086e) (w 0x27445e85390df6 0x3a41d089d300f6 0x126426483b70ad6 0x1bc032817300c2))) (q (q (w 0x11419785fb0006 0x138426d84cb0072 0x1dba030c05309aa 0x2c0c1bf88e50546) (w 0x1e3459a874a80cb 0x19418d878f0f26 0xb5419840e9808a 0x21842ca83f3148e)) (q (w 0x21a4436886710be 0x23f44af874901d2 0x22f429c86fb0de2 0x3512097c039008a) (w 0x4ba0b9cb7f015a 0x5cc3078055032e 0x17ec00185fd0c2a 0x138426d84cb0072)))))) (q (q (q (q (q (w 0x152097c05309aa 0x138426d84cb032e 0x23e202ac60f00a6 0x4bc02a818f96fe) (w 0xe430a85fd09aa 0x1562fd800300c2 0x3a4436863310cd 0x1bec37a88fd1362)) (q (w 0x183c02a88bd0a72 0x18409783a1031e 0x17ec00185fd00a6 0x136c2658039008a) (w 0x218a029c4d509c2 0x1c4c47e8b81035e 0x19c38a844d0ec6 0x63c449860f117e))) (q (q (w 0x22ec26a85fd0742 0x22e42708785008a 0xcbc01c86151146 0x136c02985fb0006) (w 0x1d8c59a89da80ab 0x1e9c0cb8061917a 0x183c45f87390eba 0x228c02a81730456)) (q (w 0x17ec00185fd0c2a 0x11445d84d50072 0x15602984db1172 0x16543ae80610f4d) (w 0x8ac45180451176 0x185445c84d500de 0xc01c81e100aa 0x65c02984db0bf6)))) (q (q (q (w 0x7842ca875d0f4e 0x1bc11580451176 0x185445188b909aa 0x17ec001803900aa) (w 0x1d8a029c4db00a6 0x1560cb88bd166a 0x22ec449864b1366 0x244a030c3491146)) (q (w 0xed403080e9878a 0x22d40f088b910c6 0xf145bf81c480c3 0x35546b787a4825f) (w 0xe42278331166a 0xfcc02741c58692 0x2dc43f5807b013a 0x2ef40cc804a809f))) (q (q (w 0xc02981c5164a 0x4ba025c5950bf6 0x36040528b69136a 0x19745de8a39032e) (w 0x192403441c58a5e 0xd3c59687470cda 0x6743d18cd30f02 0x225443788bd032e)) (q (w 0x1a6223804516d2 0x11740348bc716e1 0x71458b845508b2 0x1142fe85950096) (w 0x14c03c865d1af2 0xc01c8615158e 0x4ba025c52f0bf6 0xa12034c8f70922))))) (q (q (q (q (w 0x118c065823d0ad2 0xa7455d85ef12ea 0x31bc5fb84c50986 0x324c4ba419d8142) (w 0x23f45818869038b 0x13b430586eb062a 0xfcc0ce84870bba 0x14040508069113a)) (q (w 0x17f402588ad0dde 0x1e432e8d79008a 0xc1978615158e 0x31bc01c8bf70bf6) (w 0xbec0c1404b80a6 0x6641c2832d03a7 0x1ecc0ab8071032a 0x24450860b041e))) (q (q (w 0x25240ce80690bba 0x12c47288b112ba 0x1e432e80450bfa 0xed45fb861504ce) (w 0x2b1c637832f03fa 0xc0298d790072 0xe74433404b8bf6 0xa1c5818c030502)) (q (w 0x15d437d810111fa 0x182c3038a6d062a 0x67403485dd1136 0x238467886fd0142) (w 0x1e42fe804b11ba 0x2b1c0228d790cba 0x17ec001832f0c2a 0x12e0298c6f0072)))) (q (q (q (w 0x1c63b081410e99 0xa8c190876f0ebe 0x111c0cd86670d72 0x7140308a73034a) (w 0x17f405080690012 0x7f45fb8615008a 0x35e45638c6f065e 0x182c18a84870096)) (q (w 0xc2ee86070aea 0x18602980390bf6 0x13e37e804f0fcd 0x197403c80611b02) (w 0xe430a80531af2 0x10a2030c5fb0006 0x169403281430a0a 0x69443489fb0f5e))) (q (q (w 0x69c58980a10336 0x239445d88ad0dde 0x1774305831500c2 0x11432e8079090e) (w 0xcbc0fe83b50c2a 0x35e401c8ac718de 0x12c2fd800300a6 0x67402786ee8097)) (q (w 0x197403c804b11ee 0x185402280531af2 0x17ec001832f0072 0x176c32884c28097) (w 0xe4307804b0bc2 0x12e2fd800300a6 0x13e2488b1503f9 0x1861b183670031)))))))) (q (q (q (q (w 0x15b4034c4bf0195 0x67626d883082af 0x3c20e2c3871865 0x64a078c07b04ee) (w 0x1af20f1c11911e2 0x27aa0f4c2571966 0x185c2a6856d0876 0x8ec5a380330182)) (q (w 0x172c5d9842303ce 0x9e41b541fd8b8e 0xc9a12acb7b078a 0x71401989890476) (w 0x7f460d8c090af2 0x2c34841c58c3a 0x15e40f48033048e 0x18744c482631812))) (q (q (w 0x13a40f141fd838a 0x1b8410e88d883c7 0x13a45cb8501138e 0x2f740f18b310af2) (w 0x2edc10482790022 0x1af412d85c9038a 0x7f460d83270af2 0x3fc112818283c7)) (q (w 0x5d40df848308fa 0x30400680a7195a 0xe6400d82f481ff 0x2c4230861b03fe) (w 0x306c0e284e90c3a 0x30438d81fd0646 0x6446bf84c68183 0x274c07f80c1015a)))) (q (q (w 0x96c12c85c903c6 0xc8c35e81e9047a 0xca419386050c06 0x306c27485790b06) (w 0x512060c1fd038a 0x2060c581870102 0x340a07fc2b30389 0xdaa0bacc9f12ce)) (w 0xe2c44500c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241639479),(1,1982578),(3,31738066279019207557824551),(4,133605495619790),(7,626468995098982875792393248940),(10,1026919682631073931),(12,1026919682631073939),(14,16980517057),(16,6775072593529606585026371066912782),(18,562165579976300144974562315531499812175906),(19,8782530966338704686193726175043598),(21,132506653777975),(22,127242025229758921382625287),(23,109412682498185),(25,1035924683063902376),(26,14496686215),(28,15435522103),(30,1085494518957596849),(31,132506654826665),(32,1139534415279825069),(33,977373488317800582),(34,16173719607),(35,2535548817783202240660741470543901),(37,96217938223159),(38,454634856505781752285016908601761049657410),(39,8966167085544109678778),(41,119307682406455),(42,326708294806552993308968402850947722125371),(48,8412584596254762442899),(50,96723363809126563359187000),(51,623989487689438337708596133935),(52,8560185572091470479511),(54,37222603098597377640259602120770150536),(55,73450766959787202829738143),(56,539789010548616072404778049552),(58,37782879758955349006303249),(60,133605159592083),(62,1794162),(63,30907471878496549515729067655993704503),(64,963203791195364248658964037649),(65,133606837903536),(74,1582191371073917348503010435743750),(77,1040445877024596103),(87,68008497531913405362946182),(90,264946674421302480245042307086),(91,1794103),(93,37782289463144991978414094),(96,596757527129556481169534459995),(100,1589839392301080632),(101,1044953873692033176),(102,3394610782212584628246),(105,3579082724901046591502),(106,52174511276858908223245567086349860904),(107,132503030833198),(109,127242468005662085500534803),(111,8597015966407490805808),(114,133053390676119),(116,127007486222478),(117,127007485812883),(118,133055068405939),(120,827014072463364667529470017615),(121,85837127803408787347546131),(123,703177749821813142582290751511),(124,9335092941674486554767),(126,76471679349087146746249367),(127,8892339555959957741693),(128,4169432588352093806640),(133,117570471175457090184601610),(135,2072690),(143,3394610782210705539086),(145,7674777888649368551563),(146,100955858448253203230482446),(147,10588994084000791715866),(149,12323397862743259406350),(150,14020354227077420752956),(151,69823288434587174737920102),(152,37782510891612475928821782),(154,37782289463144991911305242),(155,12322785372643577421855),(158,7464818142250168895203232654172174),(160,356564514194065579107261063184),(162,117570471193471488694116358),(164,2072631),(167,4612095886679368613917),(168,37782879876059936313393181),(169,1094507216106094773),(170,8892371100398333034664),(171,70126220951329626123337879),(177,707150362641645626),(179,1585320401255915597),(180,842260551895662646),(181,1135026961186938955),(183,8523422707027560218792),(184,8412728724089973891266),(185,69823472924549756986056806),(186,4611951758295274070030),(188,1008925626428801168),(189,9298249016766092738771),(190,1080984870673580113),(191,981868287690530839),(199,8523413692131724083302),(206,14563409974),(224,100949475383920686996774982),(226,981898531509198990),(229,2312459644815663473045342135771150),(230,1094501717876883664),(231,873790146729820294),(232,7158178969948368552070),(233,66497856887841766803456140),(234,124804368777350),(238,73451135912689123448275138),(239,14905419600110310195234),(240,133605696176224),(242,873797843311214726),(249,8043618172539943247899),(252,2089335797133173826439968242941962),(256,72541305209597127284932639),(259,9298244507665081622662),(260,126455112851590),(261,126455515504774),(262,127556704993431),(263,34156102444244244965580829),(264,1139543212379799765),(265,197919140020263),(268,31738066224965565326655522),(273,8486484172436359430303),(276,106113408614416),(277,8265123242997524987979),(278,601711705359855813339270201538),(279,309514329630133965006056062993),(281,12765561280206010277919),(283,132506654974128),(284,262473513392659557448776220682),(289,102266259734699),(290,95669055742090),(291,102266125508746),(293,132506654998701),(295,7870515857365382719099762832277538),(298,69823804992964681522307210),(302,981886976972283931),(303,8892267494516890919078),(304,10552519424569524854798),(306,73148535509391543813816477),(308,2398342472749400956954),(309,11142342363015744405542),(310,10551947470167238500377),(318,12987070839973862924367),(328,2398346971400487780369),(341,106115489980585),(349,139104395919438),(350,132505648365737),(355,106695673137442950270910544),(358,11585118260682304167978),(359,4169401058206027399182),(366,1035946675645587662),(367,73450766955283603068076210),(370,981871590654828571),(371,1080992019109970070),(372,2072806),(374,14020966716625669070901),(375,1012654900665982928595003195398),(376,63140865383266934065693321275441217602),(380,13577312604387052888081),(383,15570804917),(389,557129238521819793298523873311),(403,8412584594056276205740),(405,1026922431410167961),(408,571966081251154743316013768764),(424,12765709902292852555850),(425,842269349196734603),(436,1585386374235431003),(437,981898531508961418),(438,309519165923793816569373777949),(439,8523368653936427319490),(441,76171218835662161023672476),(443,309520072839559989372977274906),(448,1099010265910542536),(449,16309264590),(464,1425454),(465,309519165923766794971609792538),(470,138554707157193),(472,279803768724178321057532600345),(473,1094506666283245781),(476,940906973449711062665287909435),(477,1080950780377014302),(478,1468229558448218118),(480,10552519497145680912406),(486,9297870661063897899023),(489,837766299459616934),(490,13578424996245335941165),(497,132506654998704),(498,8855446081008154804368),(501,6899870504772298784910),(506,57491443542417847953778846112267059206),(508,2535581007247792759327058047754287),(509,80273610948723),(510,1585329197751664719),(511,4169319980766740209695),(514,95662813470735),(515,8117553794013985955987),(516,8043712772873949134986),(520,8855446076609772716209),(521,29319845736440269612998687),(522,37782510941179011878084630),(523,4169401058206027432006),(526,1135039612819472587),(530,123314123386405014953541657),(531,1080987064260730976),(533,1135039612819472525),(540,100954160811876113608917006),(542,72846193301955953345216706),(563,72846193301955953278075019),(564,554644895482819829831525859375),(566,1013423729169260689),(568,111225787599529900205940815),(570,42041784868920484392455008382025531544),(572,8412728724089973784721),(575,1080981022584717456),(577,1008923428546789520),(580,1085495067505189009),(589,1089990970819895442),(591,2957581),(592,4169450593402942357552),(594,8855419053355559501905),(601,932332544376094855),(602,109412398870107956041179215),(603,104576695564622343550132250),(616,30226429389155004641198104),(620,708169410360627974136431861807),(625,1532018),(626,940939013525403965817992208413),(633,8458074324795364698291946002014234),(635,139102717935797),(646,16175128771),(647,72846304054487886520344770),(649,1531959),(651,8412710713539151020189),(656,37782879758955350617096239),(657,98967590600819),(658,1139543212379799721),(659,27808651491859996669722653),(661,3023201),(665,3357676757270472679438),(669,91282754655808581957632014),(670,1085463728604979342),(671,557138303620693416452764680206),(672,8855364983771751915550),(673,8855414550312466382990),(676,194621209362531),(677,7121154867514808877190),(678,1982691),(679,7637740263871517638790),(682,15436824666),(688,623994323392716780832132300847),(689,127008090103977),(699,1621353597059530792),(701,10551947481162623344671),(702,1085494517749383337),(707,1085497268072366254),(716,1085495067505336465),(721,307042076882487431396084695084),(726,1085497266461343889),(727,138554573168812),(728,131957301805227),(729,138554371711148),(731,911200040095977512602188775471),(732,911200040096040562996972101680),(735,14630674522),(736,15906513073),(738,132506722214096),(742,2373324205694268857368110977843234),(747,127558852821199),(748,4612203982417885093917),(756,10551947467966604615705),(761,132505111224489),(763,1135041812513841332),(767,213862662848566),(789,8486529218330452672712),(790,32342160285471893740576790),(794,14351864145614343323654),(795,309519165923766788373600247825),(796,14499438098204019736582),(797,17780392065163277217908578819422519313),(798,14315123789751604543522),(800,15089733908562725388294),(801,15089887040847405711394),(802,1859771),(803,3514655),(804,3547451),(807,594278926746589211111151861790),(810,1040455770481967273),(811,837768498281513018),(812,29319698112926089977380876),(813,3547409),(814,127008089825415),(815,15975173132048042156074),(818,37783101309053012338401309),(819,623994323392716799523829579835),(821,3514653),(822,3547421),(823,3023135),(827,16376070297),(828,238054401105934),(829,37783101309053562094215197),(830,14499591248083033849922),(831,215511930290230),(832,224308023312438),(834,139104530137272),(835,1085473625149415478),(837,72846303590546747498700860),(838,1035908187906162743),(841,3481903),(843,133606233612469),(845,2951834876848101343246),(848,3383611),(849,1859803),(850,1085494518957326504),(852,1884266),(853,3350845),(854,711649014735487006),(861,3187015),(862,1049465168827113642),(863,3219811),(864,12322861933837510909966),(866,14942313105852063088706),(867,15052993570294320398402),(870,106115490029744),(871,8855365002463449587776),(874,3481935),(875,3514703),(877,34458075586179676921987090),(879,564565947767574861676329156747),(880,8892357580805304238225),(881,1562817794536857656),(883,111230030769548350676860982),(884,3514715),(886,4612208489316651565116),(891,1589814654229102662),(892,842268247806033966),(894,80273610948714),(900,69521647356563068294856898),(901,65287528696793287098974222),(902,3416427),(903,2974043),(906,37783101309046414865981457),(907,132506654990541),(908,14020088509751939129436),(909,1884387),(913,4169450606599229603919),(914,2842959),(918,594277112915047836312981479455),(921,2914918868503522131982),(924,1135039062525976672),(925,981899081869263046),(929,127006881996969),(932,3383659),(936,1292583126337929242),(937,1134992875118633051),(941,114363102060679),(942,4612172457219889520669),(946,1035941726299480203),(947,554663031657915675214938374224),(950,623994323392626708839584358430),(968,8855419042361449373723),(971,104576695564619044209549341),(976,1094507216106094805),(984,72846304045470788573454475),(987,1094507216106168533),(988,76171218993302443176591554),(1000,1982567),(1003,4612208486017445355549),(1005,80273610948662),(1007,15436562490),(1008,127008761045127),(1009,37783101295536166142435376),(1011,927821796849270862),(1013,981864992377716826),(1014,7600900817820719300686),(1015,1008886590141939808),(1018,34156139337708199907377169),(1019,34156139337725794375401519),(1020,4612172460518827057181),(1021,34154552733061479466672142),(1022,1080969475833340048),(1023,2398324453952106733582),(1024,111230178284951948858630252),(1026,1135006073687965820),(1029,8892357580805304344770),(1030,4169450602750334599185),(1031,827020117424715826828330106894),(1032,34155069282443883503108113),(1033,1089990971155439762),(1034,1040451924406165709),(1035,981871585487577118),(1036,132506655146182),(1054,93469629595694),(1064,50033081278518),(1067,1103514964244193426),(1077,1094507216106168493),(1080,842269899086880907),(1082,1292595219824869423),(1085,175933739245628),(1092,1089990970752565394),(1103,139103322153144),(1111,9298167939323516395550),(1113,869296992395149340),(1118,1080987069696835665),(1124,96768432914478),(1126,37782879903088132489469969),(1127,1008912429134643228),(1130,12322933991431280402446),(1131,16108011632),(1135,15503745136),(1137,8412584595705543647404),(1139,68915893003516213932130446),(1140,133605361385670),(1141,8264925050529462878257),(1143,1026942225639678146),(1145,3383583),(1146,7637740259473471168566),(1147,127008090243279),(1148,8523422707027896033454),(1149,1288079525166702614),(1150,3547457),(1151,157784281120816),(1152,8264979067335235330075),(1153,3383599),(1154,2892063),(1155,34155733486838173420216342),(1156,34155733468823774910734358),(1157,3579064711049407315982),(1158,8855148803293056737310),(1159,3579064711049407315990),(1160,8523368653385798639754),(1161,113813212414094),(1162,8412692695292820635790),(1163,76473450448203351489790144),(1164,8412670175645416308881),(1165,68916594069877852527411339),(1166,3547423),(1167,130304208887976),(1168,1734183115005848895502),(1169,118760544723082),(1170,8855085706165807865899),(1171,1288079525166702606),(1177,1288072926217814033),(1178,1288059732078305294),(1180,2629947),(1181,4611978784842518511658),(1182,2398346971951317434382),(1183,1135040162575392984),(1184,132506990731440),(1185,3121505),(1187,716150961068228654),(1189,114363102224523),(1190,3514721),(1192,176478126571600),(1195,157786428899408),(1196,3121473),(1197,3579082729848245289008),(1199,3383643),(1200,2892123),(1201,86446239810705904330072086),(1202,3416379),(1204,127007553347786),(1205,9335079445721964413122),(1206,8264857495984155508782),(1208,8892357587952331268290),(1209,3547439),(1211,3416445),(1212,2213875024314985848846),(1213,932341891634380959),(1214,14315123807345938333762),(1215,788217356300238987),(1216,842269348257251467),(1217,1597590),(1219,932341340804694166),(1220,1085473625686343855),(1221,1139543761128947910),(1222,3383631),(1223,2892111),(1224,3416411),(1225,1135035207524417638),(1228,2213875024314985824270),(1229,2951834874649078087697),(1230,9298028276053860540431),(1232,8855085735304879267855),(1234,37783101309056311812907037),(1235,932347939015483531),(1237,34155733486844772839186458),(1238,41875550185329618828039415127968710686),(1239,72543814295617704243101838),(1240,3481969),(1241,1135030266030686301),(1242,1080987070167130256),(1243,4612208495362153349176),(1244,623994321104807050901956452378),(1245,8043708259925788049435),(1246,5570617367),(1247,9298244482376448442537),(1248,12987070839973862924305),(1249,138554371571884),(1250,104576031409769848825667615),(1252,1135040162575352020),(1254,11142315338119445266446),(1256,15436283928),(1257,837765749099577482),(1258,2398346977998698528794),(1259,238046347968526),(1260,837705268711596057),(1263,37782916774041237999403034),(1264,14020088509751603503133),(1265,202864257859632),(1266,1950137259840200735),(1268,96218677321870),(1271,1085491220020134095),(1272,594278926746589195717049057306),(1273,1080943079768596527),(1274,14020088508102268911676),(1275,123708951306390),(1276,13577366650333239574576),(1277,127007486197902),(1278,8412728729038447247554),(1279,7084252354570109820987),(1280,1040445326933483655),(1282,936862535503962271),(1283,9298140877039728304144),(1287,4169432588351825109009),(1289,37781330205429360616488985),(1291,932356186829086879),(1293,783705503623798799),(1295,309514329630174494103362068497),(1296,3579078226246335963158),(1297,3394610777814538117142),(1300,127007620407462),(1301,1292566082363932698),(1302,15101214870),(1304,2951834876848101343249),(1307,13356005721448725102666),(1308,9298140911124588765262),(1309,4543735157975533664551676160458777),(1310,571997214079711165617330774162),(1311,12766097227253968789533),(1312,3579064710499651502097),(1313,1288061931101593622),(1314,127007687565462),(1315,12765709902292852490266),(1317,1135009371148263485),(1318,3579078226249758760989),(1319,123616834470152191827386402),(1321,13577312604388730871887),(1322,282280554205729115229634494482),(1323,72846303590546747498700859),(1324,4612208495364301086808),(1325,4612172457769041354800),(1326,127558047432916),(1328,4612122915974116999197),(1331,981886983818403975),(1332,1085491219147350155),(1333,8855274878243026100282),(1334,1585329197751697487),(1335,111225344855148633803726895),(1336,9003092098339969966280),(1337,15101296848),(1338,190771777732688),(1339,37783101309060161311834191),(1343,113808983597131),(1344,134156593717464),(1345,94904624852840169098043423),(1346,4169319985712931749905),(1352,132506990731472),(1353,1288072926217846801),(1357,9298244507668705943760),(1360,1445724207648178236),(1362,2398346976348290105366),(1364,7158129430352400441490),(1365,13577366650333239771216),(1366,14496473145),(1368,12765709898993713274909),(1369,14094033031),(1371,100957333674368742474727496),(1372,11142189240628413808657),(1373,118761349963929),(1374,14496194631),(1376,1089990971088339142),(1378,1558361475721682970),(1379,15503999177),(1382,1135039612752437449),(1383,127008761258150),(1384,29319808829428677921341469),(1385,1585335794821431325),(1386,127008089751687),(1387,3579082725447916797974),(1388,116009685147786),(1389,37782510941183410327478320),(1390,133055538405577),(1391,1089998118048170185),(1392,37782326473739374294351901),(1393,12766119727110163742743),(1394,716158662817660982),(1395,175934276116540),(1396,1884275),(1397,15503794326),(1398,2398346975798534291481),(1399,4612122915974116933661),(1400,1040456872140914830),(1402,125358889861314),(1403,123705728876572),(1405,76171255945347832521400536),(1407,114859759752443190873432123),(1408,1044962122311336110),(1409,1441220604597854264),(1411,1441220604597854256),(1416,15435980854),(1420,65286606454173991097303120),(1423,1441187618846277661),(1427,4612208486566060326968),(1428,37782510941179012280967216),(1429,65894168840374084862853258),(1430,14020088505352482938909),(1432,1026934524561440903),(1433,87420905635868),(1434,37783101309046965024546833),(1435,123615100291544634567647238),(1437,122407096840658888262115334),(1439,1441187618846318617),(1440,98967590600758),(1442,5111523776171343925250159546908719),(1444,932356186829086859),(1445,1035924132972314758),(1447,1044962122311000233),(1448,936862535235526815),(1450,869298643206905910),(1451,128108541042822),(1453,869298644482064438),(1456,134706416214162),(1458,108864201736338),(1459,873796744135131270),(1461,1026934526239301767),(1464,7158124910807975280774),(1465,113812541137055),(1467,1040455772025503878),(1469,127008761307302),(1470,1040455772629483654),(1471,15369625702),(1473,936862535705018507),(1475,127558852665510),(1476,127008760782983),(1478,132506655146150),(1479,927828394320977935),(1482,15436726350),(1483,15436873824),(1485,102258205646891),(1486,39881383643386211227351677722457473051),(1487,67704015349025832409096246),(1489,15436333086),(1490,16913318012),(1492,7600923336362504347663),(1494,15637995687),(1495,8412526042313250930856),(1496,6936818043812565958802),(1497,1135039612819210412),(1500,127008760971335),(1505,12322906976431257542726),(1506,12322906976431257542670),(1508,96217939001479),(1510,1099005317168554151),(1511,109412078534791),(1512,6936818043812565958807),(1516,972892978837389458),(1519,10604142622),(1521,72846193360509896266252482),(1522,1139540463667871925),(1524,12765628834750780792858),(1525,11585037196439035723823),(1527,599232500292505204447992463560),(1530,9298140884736309698590),(1531,127008761045161),(1533,14496882823),(1536,1139516820946280621),(1537,96768768655499),(1539,58639359327890676726710406),(1540,138554639777961),(1541,1080977166776803382),(1543,927828388281180175),(1545,869282146840879158),(1546,9298086833846011830353),(1547,1067455378080784550),(1549,16175112368),(1550,37783101309056312416895005),(1554,932341339932188702),(1557,12765628834200420999194),(1561,68915893012529460567990440),(1563,1026919682631073959),(1567,37783101309056312685486140),(1568,1012654900665982928595003260938),(1572,1135040162508054697),(1574,1026919682631098536),(1576,15033327712),(1577,126453636219014),(1580,12323352832794367016974),(1581,27505239328232134907518990),(1583,32342123247851515010080785),(1585,1085495067438088337),(1587,1441187618913443865),(1588,833265447470293131),(1589,1288072927291629590),(1591,1876184),(1592,1080969473349263407),(1594,1085463728873529489),(1595,122408351372412926619615298),(1596,222109000056931),(1597,13578388967448719925321),(1598,932341891634380939),(1599,252561531298705554139634548742),(1600,134156593717432),(1601,9298244508218662715563),(1605,63145348290970494991996903881989120026),(1606,34458075608697675394416658),(1608,1855545175393927247),(1609,133605159870645),(1613,68917073743777711762563266),(1614,12765583798204147130397),(1620,1085495068646301872),(1623,96768164479022),(1624,66497856824778177679360139),(1625,132506654843053),(1626,128100621664310),(1631,139102717911193),(1633,34156139337732942140547119),(1634,4169450606599229636687),(1638,15436218384),(1639,37782879876059934434238478),(1640,8596691698438763839505),(1643,132506655064248),(1651,14462490561363849658374),(1654,1080977168656080974),(1656,1135026959979126877),(1657,63173938086708093874684044),(1660,1139543212379734221),(1661,12765628834200420605963),(1663,1026919682966642856),(1665,1288061931101593614),(1667,708167596529302829302429630511),(1669,3579078221848289452046),(1671,1080966172666880043),(1673,37222562414920511100912505753277169711),(1674,7600896314764337471503),(1677,864778550166159376),(1679,981890832175677456),(1684,114857251103380087652335676),(1687,9298140900131283918875),(1689,86446239720610822038478870),(1691,34155733468823776722804767),(1692,1135009369000632363),(1696,127008090218646),(1698,8523422702080093708430),(1700,1135039612752240809),(1702,133600864059416),(1704,10552519497145680912398),(1706,37783101309056311880015901),(1709,8043618171438351753274),(1711,1585335794821455960),(1712,8855446057364291846193),(1713,76170370064718250629636177),(1718,10067058771),(1723,1876193),(1724,1769667),(1729,68917073739271363154796738),(1731,1843395),(1732,37783101309046415268732945),(1734,8560262096446395260988),(1739,1135039612752511150),(1744,6862837375893064073265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320a0f1c2ef0849 0x2eb422141e98af2 0x2ea0fec5cb0506 0x170400740bb810e) (w 0x3e426d84430082 0x3e2a683c50bae 0x1bac2e488fd10f5 0x1d740a184f10b26)) (q (w 0xb72020c3490a0a 0x27bc2a28be30922 0x8761d5846683ff 0x6f61598a050379) (w 0x11ac112c3c506dd 0x77647481dc84af 0x12ac0ee850f1581 0x2bea0eec5450986))) (q (q (w 0x7741e189fd039a 0x136c4e887890a8a 0x17ec3bc41dd8efe 0x25c43d082598006) (w 0x1dfc3c489d103ba 0x98e30781dd89b6 0x9be13187d10f15 0x2f8a13bc61103b9)) (q (w 0x1e2456f896b0422 0x9bc26d81dd0efe 0xa0eec26304ee 0x144c3bc42638bf6) (w 0x1484307879284df 0xc3bb82930f1a 0x7743c785fb0096 0x1de4137877b0efa)))) (q (q (q (w 0x27f421081cc84df 0x3634027857f076a 0x35320e6c34909f6 0x11e43c0874b0176) (w 0x18342f683151936 0x1dcc3bf87890c0e 0x1df43bd825904de 0x1d2a05dc4db0a8a)) (q (w 0x13c3f184790546 0x151422380bb0aea 0x1e243078793039a 0x9643bd877d0efe) (w 0x274426d81dd0f1e 0x43bc404f8c2e 0x13e027826f0177 0x2ea0e6ca3f0f05))) (q (q (w 0x2ee30b804f034e 0x4ae043812b1265 0x264426188e90399 0x2a4c4cd8671076e) (w 0x1e4c3a587730272 0x183c0dd81a70ee2 0x1dec02784db0366 0x73622387810176)) (q (w 0x5d41db898b0f25 0x1dcc09c80871336 0x69c3b8874b08fe 0x1e0426d81b30376) (w 0xc168844703ba 0x1dec0278779039a 0xe0c00040bb8176 0x136c05d8545034e))))) (q (q (q (q (w 0x2742000c04f0ef2 0x426d877f044a 0x23dc2488262809f 0x4027817113a2) (w 0x1de426d877f0f12 0x13e15a8c628003 0x2ee27e84ff12f9 0x20b20e6c6f70a61)) (q (w 0x20eec755010e 0x1a5c2a642598212 0x25e2131c5791b2e 0x11ac2204085810a) (w 0x9de0d387ba84df 0x55214ec32309ed 0x3162162c24b02a6 0xd2419a42d183ba))) (q (q (w 0x255c49942d5829a 0x268444e42d988a2 0xb8624a800285b7 0xa171c5ef0005) (w 0x173c2a642ef8bc6 0xc162f0800285eb 0xa189c5db0005 0x173c24d43218bbe)) (q (w 0xd8e2f580028687 0xa1b2c4910005 0x177400143678932 0xde62e7861a86e3) (w 0x27221c1c5ed0005 0x173c56043858b9e 0xe6e3d08002870f 0x2b7a1cec7b70005)))) (q (q (q (w 0x23a4001439f8b9e 0xe9e2e783ac874b 0x24fa1d6c5cf15b9 0x173c62443c78b9e) (w 0xf7e342800287bb 0xa1d9c3b30005 0x54c00140098012 0x1e603c800282a7)) (q (w 0x2fba0bdc5cf02f5 0x324c00143e98b9e 0x102e2e78b608803 0xa214c5cf0bed) (w 0x173c444442d8d2e 0x112e43580028877 0x215a226c5cf1025 0x173c072445f8b9e))) (q (q (w 0xb7e16f800281cb 0xa037c06f0005 0x8b400141e183c2 0x3b62e780ec845b) (w 0x3a041c0830005 0x173c132400f8b9e 0x7fe0ff800284cb 0x212a001c2c50005)) (q (w 0x17f445b802b09c6 0xfac01d8b64858b 0x163a01dc119001a 0x29c01d43eb8e1e) (w 0x306c6048c328077 0x79c4df40a78566 0xe9c056847c88c7 0x172c2e3842311ce)))))) (q (q (q (q (q (w 0x118c0d181a71836 0xe9e15980a71312 0x15e4193823b0d79 0x138c1d382b31836) (w 0x29e30980a71312 0x2b44c38765180d 0x2f0a1d3c03b16e6 0x33144c6802507a2)) (q (w 0x20fc29b85950de2 0x20b4417883b1072 0x17ec41487d91062 0x66430c89b30bf2) (w 0x184c0d381a3117a 0x1b7a012c4e3014e 0x2dc45bf812f135e 0x157c56383dd078a))) (q (q (w 0x69c08b82f50346 0x2b44c384e3074e 0x29c309802516e6 0x17ec0b440258076) (w 0x9627180250076 0x29e01d851302d1 0x6721d3c601070d 0x20c2233c70b01a6)) (q (w 0x119c280850515ee 0x20fc41c882f07e6 0x251c03d86130c32 0x64c04e875504ce) (w 0x144c3ed8117014e 0x27d441d409d8076 0x140435889770d16 0x20bc41f883106fa)))) (q (q (q (w 0x2d2c28988271072 0x184c01d82410142 0x21c41438619004a 0x32d40654467813a) (w 0x1ac44bb84db13ea 0x20fc3cd837d0a0a 0x17ec4138839105e 0x260408984670336)) (q (w 0x9430984e313d2 0x157c43882870c32 0x284120803b1696 0x32043fe4467813a) (w 0x9401d8b4b034a 0x138c20580a110e2 0xcfc0098bb105e6 0x27412084670682))) (q (q (w 0x18ec416440b814e 0x65c3fe87550f62 0x20c41aa85010f36 0x209c41c882f107e) (w 0x9419788290fb2 0x2d2c43886130c32 0x138c17a803b0142 0x29c23383411762)) (q (w 0x102c04e82410026 0x322a012c4e30bf6 0xee0a18505069e 0x27ec2a7806312f5) (w 0x3c242409d815a 0x1ec420183ad0186 0x27ec5a88913013a 0x284009800b078a))))) (q (q (q (q (w 0x20c422787f8801f 0x1d540cb81a50f36 0x9441285950546 0x7a441d40a79072) (w 0x274140882d014e 0x284009800b050e 0x8bc41840a7907e 0x1e6c0cb819b0eaa)) (q (w 0x102e01288250076 0x157c5fb8cb502ad 0x102c41786a30226 0x1abc4af86a112fe) (w 0xd241be86b112ee 0x20e44168025104a 0x102e2da883f014e 0x11ac4178b291061))) (q (q (w 0x27ec5a88403088e 0x20fc050840b078a 0x20ec01280a7104a 0x20941ba861d166a) (w 0x1d5441c8447004a 0x2741e28b510186 0x3a050c00b0026 0x28441f810f05ea)) (q (w 0x1b9c1a38b328143 0xdd4357871d06fa 0x20c2053c025104a 0x1b9c2de81a5089e) (w 0x14e2061c83b105a 0x20c45e18ab7079e 0x1aec0cb819b117a 0xd141a3863d0f36)))) (q (q (q (w 0xdfc59f837d063e 0x1ca439388fd129a 0xfcc053898d0186 0x2fdc0ab882f0aea) (w 0x20b417a88390c22 0x20cc41280a10ef2 0xdd42af85fb0fb2 0x2864bf8113004a)) (q (w 0x2eca053c05f1961 0x2c1598c0316ae 0x44e17a8d968187 0x7a207dc0fb0305) (w 0x16bc0abcb8d04e6 0x96c1218ae905ea 0x169c57a8a80863f 0x18a400b8ae90ab6))) (q (q (w 0x17ec0ee4375863e 0x2e74205c7671216 0x3144bf88bd0c9e 0x132c02184bf014e) (w 0x1824303832b05f6 0x2c2c9855b0ada 0x184402d805700be 0x2fdc48f86290c62)) (q (w 0x90c1398ae905ea 0xc7c3178a7304b6 0x10e1ba85b10846 0x17ec4168b9f1969) (w 0xe1c233c4cb018b 0x164c5398043175a 0xebc211862f0abe 0xc7c30883750b62))))))) (q (q (q (q (q (q (w 0x119c14e404395d2 0x29cc2b7855f0b26 0xdd42d884230c5e 0xbd45fb891f0086) (w 0x96c121831f15d2 0x132c65f8bd8853b 0x28441340c5818a 0x29cc14e80c50bf6)) (q (w 0x10c60b856f050e 0xbd42c98bf7123e 0x90c02f8ae90abe 0xd0c211862f04b6) (w 0x18441ba85b1075e 0x238a021c013063e 0x15bc13986310ab6 0x96c1218ae905ea))) (q (q (w 0x22f40f9840a8143 0x169c211806d0c9e 0x12fc0178af512fe 0x181c19584cb09b6) (w 0x184402d82fb014e 0x2d3c2b686290c5e 0x4c00b855b147a 0x2ba42b782730142)) (q (w 0x96c121863105ea 0xc7c021857500be 0x18a402185750c12 0x44c574402f863e) (w 0xbc30985af0482 0x55c122402f84b6 0x184c2d78ae905ea 0xbe12d802f048e)))) (q (q (q (w 0x74a021c4871389 0x1b62bc8c8105fe 0x20c4143822f0ea9 0x1c244138c170a7a) (w 0x1e6c03680c30412 0x20fc41c882d02a2 0x16cc113855b008a 0x15c02f80170016)) (q (w 0xb8c1d4824700b6 0x138c12185f3123e 0x43c2d789c30846 0x212a02bc02f04b6) (w 0x132c15a807f14e6 0x20940a981e907e6 0x1f7c429884710b2 0x17cc48f85b300ae))) (q (q (w 0x270c21184e30486 0xbc12d810f0b5e 0x2124022882e80af 0x1f408785af00ae) (w 0xbe12d802f09c6 0x252c1238ae909c5 0x96c01789c308c2 0x186427182f504aa)) (q (w 0x11844a58247048a 0x15e017825b1386 0x91c00b801d122d 0x156c02b86130b4e) (w 0x91a02bc02f04b6 0x16bc21186131296 0x96c01780570b62 0x15e0dc8258805f))))) (q (q (q (q (w 0x20ba02dc61307a5 0x209202fc6110292 0x704416406d8bf6 0x20ba03fc8391076) (w 0x257c55880a18c32 0x2b4c37686f10ba6 0x184c41f83550a16 0x943dd879b0996)) (q (w 0x2ba2053c4db1062 0x30e1aa850b0d16 0xc8c0df82b10715 0x186403d8260818b) (w 0x2d0411d82a50502 0xf7448e8b5b018a 0x20fc5698ae90df6 0x132c05388270c26))) (q (q (w 0x943dd84e10f36 0x20b2053c4db1062 0x1c640c785d1096a 0x17e4574883905ea) (w 0x98c34340c58142 0x20ec0618237104e 0x20d44158af5014e 0x20c4309883f15d2)) (q (w 0x25dc062879b09b6 0x2b4c37886f30e92 0x20c4309883f0a16 0x1e6c26584d509b6) (w 0x161c57440a7814e 0x31641f82f50b4e 0x2b440dfc611105d 0x132c062883b0526)))) (q (q (q (w 0x29c41f88250f36 0x6fa062c19d0742 0x290a0dfc79b0a06 0x17a07bc13901ee) (w 0x5cc41681c1841e 0xdec41d80f70f76 0x23f448e866d046e 0x1bec57485f9050e)) (q (w 0x1de40df853512b6 0x1e6c1a384cb09c2 0x20e41d780a7104a 0x31641f80c5033a) (w 0x3de415883515e9 0xa644fa813f0471 0x25dc19983350526 0x179c2ea883b0c92))) (q (q (w 0x85406186fb0de6 0x29845778ad30dda 0xd1c26588330a16 0x31405388250f36) (w 0x3072061c19d01ee 0x132c308883f069e 0x136c41880a7104a 0x365a062c8390f36)) (q (w 0x4fe00e82370566 0x3e407e8c01175d 0x63c07286050b02 0x20fc1e285d71a8a) (w 0x121c2ec882d148a 0x3144178a4d041e 0x20e417a813f1076 0x47405388250996)))))) (q (q (q (q (q (w 0x2bd43cd84db1062 0x209c26a88351056 0x29e2fc8ae90186 0x29e05384e10ef1) (w 0x5c205ac0b51071 0x1f441740c386ca 0x181c15180de818b 0x326c256883b0c16)) (q (w 0x20ac41a88f704ae 0x4aa06fca73088e 0x1b9a072c8f3131a 0x2eca07cc5750af2) (w 0xdfc151883b0a4a 0x32c18a81e70442 0x1abc38e80f90c1a 0x6b406f882d01ca))) (q (q (w 0x1d540d98447104e 0x20d40d8826514e6 0x136c0cd87bb1056 0xd2455040df95d2) (w 0xd8c41f8595160e 0x53406240fd8bca 0x676087883e827f 0x6cc413813f00ea)) (q (w 0x1d5406f819b0f76 0x138c41288390362 0xaa4352413f81be 0x31f20dfc1e71282) (w 0x18746cb41d3847a 0x20fa0f4c2f51076 0x263c62c422f8c22 0x20b422880890a72)))) (q (q (q (w 0xbd4574855f031e 0x2ba211cc3af100e 0x113c41d85a71522 0x111c07b84db1062) (w 0x17e40c78ae88487 0xebc122c2f5031f 0x20b412bc0f704ab 0x2f7a121c83f0486)) (q (w 0x954416857b032e 0x90c29c86fb123a 0x8bc41782390eaa 0x136c41884cb104a) (w 0x184c07b80a7100e 0x2ba40f4822f907e 0x303c149802683d3 0x6bc0cb88270f76))) (q (q (w 0x10bc41487d91066 0x8e626583fd0df6 0x124035849f0279 0x2fc36083db0b3e) (w 0xa544068089017a 0x26c411c8755141e 0x1bd44b9865b131a 0x113c1fe86fb0de2)) (q (w 0x20c405381770996 0x201c07b840d09b6 0x95c41681e9045e 0x1ae2ba8aaa8093) (w 0x20ec4d885d708ba 0x3fc57486f5105a 0x18644178d5f119a 0x20fc418883905ea))))) (q (q (q (q (w 0x2f60d787550c26 0x2fe2ba84711969 0x28207fc2b5046d 0x15d42b683b700fe) (w 0x20e417a85950e46 0x20ec1fe86f1131a 0x20fc57480ff105a 0x351457440a18c26)) (q (w 0x2f40e180a1013e 0x20c405388350996 0x12407b83af09b6 0x1d52050c4e10f76) (w 0x113c228883b01fe 0x5843ed40bd905a 0x26f420b413d82ba 0xff4378895f09ea))) (q (q (w 0x20ec227890f10a2 0x351441681dd01fe 0x5341d7883500f6 0x1eec050882515d2) (w 0x132c26d883101ee 0x27c6a240ff8092 0x113c22e882d0eaa 0x357c41f8cf91076)) (q (w 0x242c47984470de2 0x53457480ff124e 0x136c41888350996 0x1eec02480f7075e) (w 0x2f207fc0a1104a 0x209a05ec447102a 0x20fc14382b3160e 0x12407b8611046e)))) (q (q (q (w 0x5de4fc883882c3 0x18142b683b711a9 0xe2c17a875503ba 0x29c1ee8b55035e) (w 0x4b20e1c83b105a 0x1bd44d884710b2a 0xc5441c86f312ee 0x70c41383491606)) (q (w 0x1eec41f8177050e 0x1bd44d886f1131a 0x58441d8815105a 0x2f429c86fb11fa) (w 0x20c426580f70092 0x3fc4178ae909b6 0x20bc30880a1104a 0x1ac41d40a181fe))) (q (q (w 0x13e425d88190ada 0x20e417a87e1027a 0x1bd44d880a70a32 0x3dc02480bd0a72) (w 0x20fc26d88310996 0x2ba405084190c22 0x1ae07f882f01ee 0x113426483cb15d1)) (q (w 0x3408c8bc902b2 0x286053804900d6 0x64c25f82f50ad9 0x19641298218817b) (w 0xa8c17c83d106fe 0x10dc11b883b0dce 0x3e405e807b01e2 0x23f44c689b1167e)))))))) (q (q (q (q (q (q (q (w 0x14e437d86f10dea 0x2ba40b9882d08a2 0x20c43ec84cb0bf2 0x1de40128825075e) (w 0x136c07b804909c2 0x65c3aa80a115ca 0x1ac0538199104e 0x264c24488e48093)) (q (w 0x552050c447182a 0xaa466b8a8105fa 0x27fc43640bd855e 0x1cf457f40f19496) (w 0x25dc01d40f791fa 0x1abc57340ff92be 0x5660a48834825b 0x132c1db844f0399))) (q (q (w 0x225c28083f31196 0x231c0158c6f0ada 0x230c5bf884f114e 0x17ec2fe84e300fa) (w 0x201441a85590aae 0x7c40f781eb02b2 0xac6bb88b48057 0x87448d843c8057)) (q (w 0x246421f41598056 0x5343a841618132 0xac0b0417391f6 0x3c4525884082c3) (w 0x1d8c503853681e3 0x14dc066884a82ef 0x7362fd883e8387 0x2b640f4cb7b15d1)))) (q (q (q (w 0x7be17082f503d7 0x13040f78b49031d 0x63e17082f5091e 0xbd40c7840303d5) (w 0x28a4097418f85c2 0xdbc2af8ad91222 0x7ae1cc84c1097a 0x4bc1f383050bad)) (q (w 0x4be1cc83650abe 0x4bc612830516f9 0x39c1b281eb0016 0x2e8c26084bd06de) (w 0x2162097cbdf0732 0x20920f7c8b102e6 0x7c62fd882f02e6 0xf45a489a707da))) (q (q (w 0x248c57482f516fa 0x8765be820a807b 0xd4c00a8c690ced 0xdc10e87650406) (w 0x11141f681f10056 0x1cec01e89b50132 0x40c49180370236 0x39c22f812f090e)) (q (w 0x13041c383af05ea 0xbd40f4818f097a 0x155201ec4e3006f 0x2d2204cc7df019a) (w 0x34cc27683a107da 0x1bec378891d12be 0xd2c31e40cd8386 0x27d404082170536))))) (q (q (q (q (w 0x26c44bb8aab13f2 0x1bd43798d2f123a 0x14dc56b810f0df6 0x228c3b08849115a) (w 0x21cc3f488a51156 0xdbc2238919019a 0xd940ac84870132 0x2182040c02b0732)) (q (w 0x22c45038b350356 0xdbc08789191366 0x228c4248555115a 0xe641b281591156) (w 0x39c005811b0102 0x63c0978037007a 0xac08184bd0982 0x22ec47584688133))) (q (q (w 0xce41868754819b 0x70e2de8925052a 0x20ec46e830d1505 0x7d45c385750386) (w 0x5344fd807b0a76 0x70c0878ba48387 0x2d241d080cd0a02 0xfb44b289b10d26)) (q (w 0x23ec0b986710cea 0x70e0878858819b 0x5820f4c84b0a02 0x7a40b980cd07da) (w 0xd940ac84870132 0xdc01e80810732 0x12f4260818f025e 0x14045d240998206)))) (q (q (q (w 0x155401c810f1062 0x26422382250fbe 0xdc01e83990102 0x12f4260818f025e) (w 0xe43ef403d8206 0x314c018836a8103 0x7ac0c784c101ce 0xde01b8365007a)) (q (w 0xc4488868d11e9 0xf625e80e70732 0xdac04ccd830885 0x13041cc803d019b) (w 0x26201ec02b006e 0x33204cc02b0732 0x46a066c02b0732 0xf40668031015e))) (q (q (w 0xc601b84c101ce 0xf601884c10245 0x123c1b281290875 0xdc1cc803d02e2) (w 0x39c018800b0236 0x4a433b403d8056 0x2942218171095a 0xc4005811b007a)) (q (w 0x39c1cc84c1006e 0x3c1bc40318056 0x285c03182f51696 0x94260848f16e2) (w 0xe640b880e70232 0xd940158031015a 0x3e015839902e2 0xde01583990185)))))) (q (q (q (q (q (w 0x46417a8b7d0701 0x12a4256846b08ca 0x3c018839902e2 0x14b2007c02b006e) (w 0x2641a1841b021e 0x66c0c884ab087e 0x39c25e84c10a8a 0x21b2007c00f0062)) (q (w 0x219c43488411aaa 0x27201bc79f10c6 0x175c5be83e70822 0x27e429589c0807b) (w 0x100c0f58ae880c7 0x1e9a04cc2e1091e 0x181a04ec1990eba 0x244c22183b507ce))) (q (q (w 0xe1c1b883990322 0xac01884bd0982 0x2a0401e40998132 0xd9417a8ae9044a) (w 0xe6404c83af095a 0xc408c800f01ce 0x644222400f897a 0x3e018800f0982)) (q (w 0x2e94018c45d00c5 0x235c3548555199a 0x135c48a403d972e 0x20fa031c02b097e) (w 0x20c44178825082a 0x1c6c17740998f76 0x30e005854a815f 0x25aa066c02b0769)))) (q (q (q (w 0xac4b840e78056 0x4a601589148247 0x2a6a097c02b14e1 0xac00c41598056) (w 0x5601580148033 0x2bd20b0c02b0f71 0xac47741718056 0x6460158516831f)) (q (w 0x2cc20f4c02b16d5 0xac57841eb8056 0x7d6015847883e3 0x313210bc02b1015) (w 0xac4fe421d8056 0x8e6015832a845f 0xc9a121c02b0dc1 0xac67f42538056))) (q (q (w 0x95e0158c3684ab 0x18aa12dc02b11f1 0xac0b742618056 0x556015815482df) (w 0x8b2030c02b00c1 0xac0ff422d8056 0xe015800283ff 0x782015c02b0179)) (q (w 0x17ec03e88a3013a 0x27641880251096 0xfcc115896d13f5 0xb1439c809d07da) (w 0x2e5c03e810f1146 0x20c413388b90bf6 0x2e5c2fd8082813b 0x20c205ec2b31062))))) (q (q (q (q (w 0x27944fd42638a26 0x1d7459683ed0e8e 0x99645187a71366 0x94c4b4807719e5) (w 0x200411383ed0712 0x151c189858d146e 0xd9c2648b6705be 0x24443f7817100c2)) (q (w 0x1d0c43c80a50156 0x3c47b4061878a 0x26c403081f10a86 0x9b433886750e1a) (w 0x9940d581af0f0a 0x43c03e84271146 0x17ec5cb81e1078a 0x22ec3e388311172))) (q (q (w 0x27405e82631096 0x1d7446789f080c3 0x109c451822b029a 0x22e43e381e100fa) (w 0x98c42580610bf6 0x18605e809d1062 0x1de47b800f1a81 0x27628980451085)) (q (w 0x1c5c05ec17100ed 0xe441c7835083c3 0x98e26d807684a7 0x21cc51b870f04a5) (w 0x43c03e8881111a 0x2744428393071e 0x28dc44042538bf6 0x111c21986d30e1a)))) (q (q (q (w 0xe3c1c6800914e6 0x21bc04e88850726 0x136c087888d00ee 0x21dc2fe887d0bf6) (w 0x20a42fd807d04a6 0x94e1b48afe813b 0x63e03b818f12d1 0x52e046814b0311)) (q (w 0x99604e81051881 0x31fa14ac1f514e5 0x33c01483d100a2 0x34dc48482cf1216) (w 0xa604e844f0126 0x1012028c8ff0311 0x1ec3f386ad16e2 0xa765158186819f))) (q (q (w 0x1dea152c90d1359 0x23f456d837f13b2 0x33c2154cd5f0df6 0x120c1c242af821e) (w 0x10244fd42c587c6 0xb86270807685bf 0x20ea177c5fb1075 0x85406a42fd816e)) (q (w 0x23f4324837d06f6 0xc7e02980788627 0xc8e44e8bc511b9 0xc7e41d85fb063d) (w 0xc9e28089511605 0x20ec18f851310a9 0xd9c26e84c4863f 0x1e4450941118222))))))) (q (q (q (q (q (q (w 0x2394271832b90aa 0x1e3c434883b021e 0x1f3c17e81ad0366 0xd0e41d85fb063e) (w 0x2392088c2ef0221 0x43c46e889d0f2e 0x264446b84db00ee 0x22b441d85e90ce2)) (q (w 0x52c13243518f1e 0x4441a84353830e 0xc7c3e783430f5e 0x1902088c2ef05fa) (w 0x27436242fd813a 0xd0e04e897c863f 0x19f21a8c09d0d8d 0x27431a4355813a))) (q (q (w 0xda604e863886c7 0x132178c09d05e1 0x27459d404d813a 0xdbe04e8b3686d7) (w 0x31da0fcc09d03f1 0x2741fc4375813a 0x11e04e80468703 0x512085c09d0215)) (q (w 0x2742d14145813a 0x9e04e80268713 0x13421c5c09d0849 0x27404a438d813a) (w 0x2ee04e80ba812b 0x7ca04ec09d03c5 0x4c06141e3830a 0x7ce103820a8187)))) (q (q (q (w 0x8b2103c5b50b6d 0x1134522420b88d6 0x79c104422d80ee 0xe3e574807c8413) (w 0x294201839193f6 0x20fc59a8754814b 0x20ec41c8827104a 0x20fc6aa88308727)) (q (w 0xe6641c88250f36 0x9120c7c18f15d1 0x29603e80a5091e 0x1f4052818f09f1) (w 0xdca00bc403002e 0x1641c840a588c6 0x7aa00bc403002e 0xc7c38340598156))) (q (q (w 0x15e401582c48157 0x8541248a54831f 0x9261b1863c848b 0xb162808957124d) (w 0x826123820913a5 0x45608a84e115a9 0xff417583d70431 0x1abc378837d06fe)) (q (w 0x8dc0b88a808433 0x42e08580ba848f 0x20b2175c1ab0f45 0xafc2be431f8bf6) (w 0x1aac0ec8358857f 0x140427f838b013a 0x1aec1a141d9820e 0x10dc21a83bd07de))))) (q (q (q (q (w 0x76429b86f1131a 0x4841bf837b0532 0x52c493818b020e 0x133c26688fd123a) (w 0x294a083c44f1a16 0xa7c14c85770712 0x16ec128821883b3 0x1abc0ec837d0b7a)) (q (w 0x6241de88f3000a 0x140427586bb0e0a 0x59c29b834306aa 0x1ca421b8435178a) (w 0x133408386d90df6 0x16ea002c44f099e 0x1b643948bc30712 0x48447d8358820f))) (q (q (w 0x24741be837f063a 0x61a083c10711fa 0x15dc0a385bd0cde 0x75c0ed826505fa) (w 0x1aac38283bd020e 0x2ec1c583550d76 0x1334280850309fe 0x244046844f099e)) (q (w 0x25841fa4107800a 0x36c33941218a6e 0x129421b40db81ea 0x53442040f58872) (w 0xda4673416790c2 0x75e2708cbe8313 0x18e0f8806300ed 0x13220ecc3c30199)))) (q (q (q (w 0x9520edc4c7089a 0x94614182850442 0x57624b815d09f1 0x148212acc750741) (w 0x22bc27642658526 0xfcc3698991138a 0xe0c05742839786 0x3c26140af86ca)) (q (w 0xe82007c9f7077e 0x190c1a84285813e 0xd0e15a83a085fb 0x2c04d83c91655) (w 0x3942858c908137 0x6d40d587690f5a 0x238444d88dd089e 0xca41ef807719ae))) (q (q (w 0x20e42fd86a909c2 0x274a1acc19f0f9a 0x2e0058bfb006a 0x226a01ac0b71071) (w 0x111c22783ed12d2 0x237408484151446 0x33c402580450f9a 0x138c087885311c2)) (q (w 0xd445585fb0d52 0xda61ac878d1072 0x14e42238815055d 0x62c47986f10a6a) (w 0xbd403787cd0212 0x1354489825b00f6 0x1dc1e280bd0996 0xd643c688391106)))))) (q (q (q (q (q (w 0x1da21b9c6a906d2 0xabc1d8437b8346 0xdcc44d83690742 0xd643c68839006a) (w 0x114271885286b3 0xdea1c4c8390bf6 0x144c41c437b8112 0xdee1bd889a8717)) (q (w 0xedc261830516ed 0x1bc44c6837b0872 0x14c157865d0a6e 0xd643e6838b10a6) (w 0x1aa41c488dd089e 0xda41d088390bf6 0xd445583731136 0x8ee11d83a0806b))) (q (q (w 0x357a157c34506f9 0xd445c40c98192 0xd6648088a2868b 0x9c2027c579009d) (w 0x20ea0e4c1c9038e 0x20943cd8839134a 0x10c2624271905a 0x214a021c0491072)) (q (w 0x2dea1b9c84b096e 0x3c4552437b839e 0x8642de438983c6 0x4c08d4219889e) (w 0x26c0f8806305be 0x142429b4063813e 0x1c7410c409b8892 0x61a10cc6af055e)))) (q (q (q (w 0x4340c542af824e 0xb7e2818526821b 0x5340a288a50c79 0xe2e2c989b6828b) (w 0x20bc41c8c2b1059 0x2c1c06882448723 0x1abc16a83371606 0xd2433888f312ca)) (q (w 0x35b46af40d1829a 0x23cc4c886f109de 0x288a122c5010ce2 0xea6280841514fe) (w 0x22843b78d2f1481 0x84406643b1917e 0x95a108c50d02e2 0x108410d8be5037e))) (q (q (w 0x84411b8cf90b4e 0xde45c68579158e 0x256c03341bf85ea 0xa108c9b301e2) (w 0x6140bc8003857a 0x341c095817682f3 0x1adc479898d129a 0xac1bf83a10d5e)) (q (w 0xc540c28083050e 0x5e4223810f19ae 0x2334429412b837e 0x2c1c3ab8849108e) (w 0x1bec11b88fd050e 0x2b341d88539019a 0x120c3b3812b0996 0x6140878179088e))))) (q (q (q (q (w 0x303a095c1bf0a1a 0x4cc0288d15008a 0x171421582110306 0x1824087831505f6) (w 0x132c1d082e305fe 0xc14382b502aa 0x61412583e3057e 0x14609581bf0af2)) (q (w 0x14412184d50735 0x14628681bf0256 0x17ec37a89b101f1 0x39438e412b8a6e) (w 0x17ec07c8755105a 0x20b412e899a82f3 0xedc2fd81bf8eaa 0x5e430385f1070e))) (q (q (w 0x1220bcc051117a 0x5e60bc82118bf6 0x9e4b981c9004d 0x22fc45d83491021) (w 0x212c44983590ec6 0x20bc16288248393 0x7242fd883f03ba 0x5e602888bd02f2)) (q (w 0x302a0e4c0bb0a69 0x144628821b8bf6 0x92e2fd825c8487 0x293c24582d301b5) (w 0xd4404e836306a6 0x48408384ff0176 0x14266808d0122 0x214434d4005899e)))) (q (q (q (w 0xe341e7807e813b 0x19d427e84ff0daa 0x9fa06dc8fb15ae 0x31c2b487db047a) (w 0x36c0818189098e 0x27403d808d0122 0x75c08a8523054e 0x17ec3ec80050ef2)) (q (w 0x20ca002c5810abe 0x257c02141078bf6 0x243c2fd86f10206 0x16fc08380050a72) (w 0x117a002c06d0496 0x40c0c484c5018e 0x10c06d890e8087 0x47404e808d0122))) (q (q (w 0x1f6441786070196 0xab402d40438bf6 0x41c02181e70406 0xbbc002806d0496) (w 0xc7c02881790486 0x20bc05a8824800b 0xa4c18f80930bf6 0xbbc62880050742)) (q (w 0x1610880510486 0x2b12021c29f06fd 0x12437884c512be 0x10542fd85370206) (w 0x51202dc14d0a02 0x16c2df408d862e 0x314410d806d039a 0x211a002c051000a))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c523405b94d6 0x249c47d84310612 0x53422788e5024e 0x34a44ac8b02813b) (w 0x53409388fb0612 0x27451c88a10692 0x27660584a500b6 0x93a021c3190085)) (q (w 0xd8c38381df07aa 0x2d60a382ed06d6 0xdca06dc0910219 0x52c02180db016a) (w 0x24744af89b112ee 0x1bc437a86f311fa 0x209428085370df6 0x1f7442c884710aa))) (q (q (w 0x20e2021c55f109a 0x20ec1a485010746 0x2d60a6883f105a 0x41e19383090829) (w 0x5ac0f78abd0865 0x243c33a84cb0daa 0x436083814d11f6 0x131c24383b70505)) (q (w 0x23843c984e1098a 0x61408681030212 0x2d408388a1020e 0x10e087809d0086) (w 0x2d629b89430771 0x31ec048802d0e41 0xe340a283cf07b2 0x2c0c6338317060e)))) (q (q (q (w 0xdbc1a8402d8692 0x23cc4d880db18f6 0x14e401686af0d6a 0x2c0c06d808c805b) (w 0xb437d88fd123a 0x2d42848507055e 0x1654250829f0532 0x22b445287e91156)) (q (w 0x9ea016c8490692 0x17941138097179a 0xa1c4db893b0fd6 0x1d84184830f06ce) (w 0x131426384a10742 0x16541c08b3515aa 0x40c0bf88ab09c2 0x22b441788a5005a))) (q (q (w 0x224445888490692 0x14087809d0086 0x4d4418402d80a2 0x212c4518359117e) (w 0x16002810f005a 0x263437d891d0249 0x14574402d8de2 0x257c26580f68087)) (q (w 0x140452384130dd6 0x1aa45ca8ba507e6 0x155408787df029a 0x145cb80050086) (w 0x5c421484c4800b 0x12021c237048e 0x9c39440518c22 0xa4c3f185bd11a2))))) (q (q (q (q (w 0x19e426240278126 0xb3c21b84cb0db2 0xedc1d2408d889e 0x25042d48b408123) (w 0x335c01580cb064a 0x25e2bc80490a4a 0xc542f2838b1281 0x335c540802b0692)) (q (w 0x17ec04ec049107e 0x1b603686110226 0x260c6bc84e10235 0xe3a00dc0110036) (w 0x862036c00500da 0x1a05ac2a301ca 0x167453683d70a0e 0x1fdc0168029127a))) (q (q (w 0xd2404980270526 0x101c0d4811a800f 0x644066848f098a 0x2c0c5568620804f) (w 0x1ca438f88fd12ee 0xd241c2857508e2 0xe6401383af0b2a 0xbd456387e11072)) (q (w 0x2d43aa80070742 0x12441f883b1816 0x1441688250fb2 0x6c2af805100da) (w 0x141c785fb030a 0x9e03e8004800f 0x15c1e04029800e 0x6ec0ee40518366)))) (q (q (q (w 0x1e6c087883f199e 0x20bc416813f1072 0x14142ea8ae080af 0x5f40df406d8fae) (w 0x20fc0dd801d01ce 0x131c24383b700da 0x20bc41584db098a 0x2d641280df0f36)) (q (w 0x6fc23f83b7070d 0x74073817d14e6 0x25dc272883f0376 0xf0433889651322) (w 0x1e6c1cf80b50206 0x136c415882f104a 0x46a05ac5fb01be 0x36e26384c306ce))) (q (q (w 0x1d843b481411339 0x3de21b899b0e9a 0x130c1828bfb0ae5 0x14bc07b83b701b6) (w 0x29cc2238185021e 0x6ec0dc81b303c6 0x19d436a84db0012 0x1e8a07bc0b500a2)) (q (w 0x228401dc89b0076 0x6cc08780f71122 0x19c44bb899112ca 0x1e7207bc0b500a2) (w 0x211c42988590f2e 0x19c44c880f71092 0x2d4028810f0366 0x1f4028c0b500ae)))))) (q (q (q (q (q (w 0x20e205ac5fb00af 0x29cc223869b0b12 0xa74311862109f6 0x4e40ba834f0baa) (w 0x10da07bc0df0f36 0x13ec0bd83b702fa 0x40c31184c5098e 0x5d41a780f70baa)) (q (w 0x25dc36a8611107e 0x77454986710cea 0x1e6c0dd81390eaa 0x37c26d882d104a) (w 0x1460288057016a 0x15e0f189b315ad 0x23541db81ab01b5 0xb433a81770daa))) (q (q (w 0x1d8205ac1850316 0x2d404383cd082a 0x61445e872d00ae 0x18b425240b580c2) (w 0x2d40d789b300ae 0x15e005806106d2 0x5dc01a87150e59 0xd60c288bd0ece)) (q (w 0x26cc03389070ac1 0x203c01a81af030a 0x19d447986d50de2 0x15c1d08c6b0126) (w 0x51201ac04500a2 0xce45f582cd069a 0xc340fd81f7101e 0x24844b286d5038e)))) (q (q (q (w 0x24c11886710cea 0x129202bc04518d6 0x203c033c5391abe 0x19d447986d50de2) (w 0x347c1e040b58316 0x19c05040db91f6 0x23cc378853907fa 0x18405a808701b6)) (q (w 0x157c1a280570742 0xd4265804500a2 0x14d467682f0806b 0x19c447989770de2) (w 0x1054280845508b2 0x224c450889d11f6 0x14401a8891112a 0x3d426c4035808a))) (q (q (w 0x273434a86470dae 0x249a02bc1850126 0x1e4c03d814d048a 0x15a4194825102fe) (w 0x1841b886070c16 0x131c1db80570742 0xd140818401098a 0x2fa44b083fc80af)) (q (w 0x1e4c3c7814d0a02 0x132c270817f0f0a 0xbaa02bc34500ae 0x1f944508781008e) (w 0xc3c02b88951126 0x11401a81090622 0x215201ac10f00a2 0xadc041805b1632))))) (q (q (q (q (w 0x11e20085630cae 0x11c2658a211165 0x211c16c8757068a 0x43c42c88490a02) (w 0x1d5a02bc0511096 0x1dec46684e1008e 0x140402b8109068a 0x212c424884710b2)) (q (w 0xd601a810f00a2 0x111c60584cb0005 0x20c441f80991abe 0x1bc40c2810f105e) (w 0x209441788fb11e6 0x1d540da8778808f 0x20fc12288cd06a6 0x157c340810f1072))) (q (q (w 0x1f6412e882d105e 0xd402381031062 0x11e2fd803580a2 0x5ec28089ab1075) (w 0x15e2438049107e 0x20bc1c8872500fd 0x121c1db8057003a 0x20b441784c5098e)) (q (w 0x16643aa40578092 0x111c60584510af2 0x6bc168405b905a 0x16c56b85030f36) (w 0x40c47d86750daa 0x20bc12e882500ae 0x14401a80471062 0x131c24781d8806b)))) (q (q (q (w 0x2dc01a4047898a 0xac4072875480af 0x15a42388c030e3a 0x297441f8575196a) (w 0x19e2af86111072 0x297441c80bf107d 0x4dc4c6871d0c22 0x125c3ed80670742)) (q (w 0x131c26283af076e 0x20ac2af8ad5008e 0x40c033c05b105a 0x1444188049006a) (w 0x4e4098407f80ae 0x101c20f8182810f 0x30c3ed80dd02ba 0x1e6c09e8b550322))) (q (q (w 0x2c41f8ac7010e 0x20ac0c2861105ea 0x1242b1805b104a 0xef400f811a8017) (w 0xe3424b86cb023a 0xf3c20784c306aa 0x128c09b8435076e 0x19d429b85390daa)) (q (w 0xe846078c6b005a 0x157c0c280670016 0x124419882d006a 0x15c028883100b6) (w 0x2e01a807d00fe 0x1dea00fc1d506f5 0x138403d817f124e 0x40c084807703e2))))))) (q (q (q (q (q (q (w 0x1460248076806b 0x16e00580578bf6 0xe845008b49003d 0xd9c29981cb07da) (w 0x20bc41c807b090e 0xf1403e81f1148a 0x16c005855f0206 0x1f2033c8251056)) (q (w 0x1bc40e4407f80b6 0x243c2ff88f308b2 0x1c5c41888fb1076 0x132c26d882f04ba) (w 0x19c03b807d017a 0x157c4158833104a 0x42a033c05b0016 0x242c08f8cfb08b2))) (q (q (w 0x19c40a684871322 0xd143c387750f1e 0x42401a817f148a 0x132c03f80670206) (w 0x1c5c03b84e109b6 0x6c05e891300f6 0xd600583c5030a 0x116451b837518f1)) (q (w 0x21e45288ad1162 0x2acc36d80c7003d 0x2344472848708b2 0x21c6af84fd02e6) (w 0x43c1f6805d068a 0x14e429a844712d2 0x19c4479870d0de2 0x16c2af80350316)))) (q (q (q (w 0x1dc26d84cb00fe 0x244c03d8717081a 0xf140c2801b017a 0xc344e6401f8016) (w 0xd1403083a11506 0x19c433a89650d26 0x136c00f88a3124e 0x2f4489807b00ee)) (q (w 0x1fc1e281850036 0x70a00fc00b00ce 0x24d447986f11abe 0x7c424884b0ef6) (w 0x136c270891300f6 0xf1400d80bd0996 0x16c033807f00ee 0xf92005c1850016))) (q (q (w 0x1dc4fd8969013e 0x26444b2803a803f 0x5fc4eb403592ee 0x242c29c814d0df6) (w 0x16e28681e08077 0xe3a02ec00b15d1 0x1fd411440678016 0x20fc28085951372)) (q (w 0x20bc41883a1068a 0x43c41d806704ba 0x1fe005808100ba 0x16414081d30411) (w 0xf40ee8b41050e 0x1e6c17381af085a 0x17e41a0834f0556 0x914493807b106e))))) (q (q (q (q (w 0x18441f825d0016 0xf6033882f00fe 0x89c5ca80591695 0x1ec01e89df187e) (w 0x2c12e8245124e 0x20bc03f80610a02 0xd1441f859500ce 0xbc46af403d9076)) (q (w 0x116422a89770de2 0x61c04c867111e6 0x14042ca803d0206 0x1841a28185107e) (w 0x20bc41d883300fe 0x20dc2fc806704ba 0x20dc2fc810f0016 0xf600580810016))) (q (q (w 0x97202cc00b0101 0xbc2e3407f80fa 0x302441f80330182 0x16403e882f003a) (w 0xf4159800b00ba 0x11bc04f81fc805f 0x2c1c7825c80bb 0x116c17e408780b2)) (q (w 0xa3c24e834b08ae 0x47c4cc82c50516 0x1d5450d8c5f143e 0x1f6441983a10462) (w 0xfac52340938a02 0x16b4220859307da 0x26603d8c0f08de 0x273406c83f703f1)))) (q (q (q (w 0x26443498339148e 0x19d4126834b12ca 0x316c08f89990ce2 0x24c1608099124e) (w 0x74417883f0a02 0x20dc4198087071e 0xbc1d0823100b2 0xf40058185068a)) (q (w 0x1f7a017c00b172e 0x6cc017c02f0016 0x7f413c86bc807b 0x2c159825f1952) (w 0xf02043c02f08d6 0x1cf4338895f15c6 0x14141a7871909e6 0x4bc3cd8ba50bca))) (q (q (w 0x136c2aa800f021e 0x20446b87df0d52 0x78c005802f15d2 0x20b2049c067007a) (w 0x6ec02c882f0402 0x19c01e8093005e 0x224401a88a08127 0x77426d853e806b)) (q (w 0x26641c882f105a 0x21400e834f1749 0x20943cd87551736 0x2c04383a100b2) (w 0xbc0dd803d0126 0x2c02c80988017 0x19c01e81e30376 0x27043e9400b805e)))))) (q (q (q (q (q (w 0xbe3e2874f0f9e 0xf61c7805100f9 0x211a02cc6bb156d 0x142c5964035806a) (w 0x132c56940678b2a 0x111c2a0894d044a 0x1f040338d550e8a 0xb1c01740678f9e)) (q (w 0x1f4c3e7807d17ea 0xd2c2e6402f921a 0x1f145fa8a5913ea 0x26c44bb8aab00fa) (w 0x1bd437982a10536 0xbc2658539101a 0x1e540d7874f121a 0x1f3c3e983bb00ce))) (q (q (w 0x2c3e487b50f7a 0x1c543d1402f8abe 0x14c02580770742 0x19e3ce87b30e9a) (w 0xa8414d83570b99 0x2aac4fc89e113ea 0x1bd437989b112ee 0x1654285845d0a6e)) (q (w 0x21343ee88590eae 0x83c03e88b0810b 0x1dc45e8d551142 0x157c033808500a6) (w 0x20401781a30332 0x2162fd83450292 0x21e0a8807d1159 0x1dc1d0889d0462)))) (q (q (q (w 0x1ebc47280530096 0xbc0cc808510aa 0xd142fd81490102 0x344c0298076805f) (w 0x35840408149117e 0x22ec03081a30742 0xd1401787c71096 0x294019402f8016)) (q (w 0x89c11883a10566 0x18600e802e8067 0x10b404182b902a9 0x1846a485790bf6) (w 0xe82017c081005e 0x99c0594061840a 0x24e12083a0810b 0xe8204cc2790741))) (q (q (w 0x9d41d0409f815a 0x29613983a08143 0x2c02056c2670585 0x2d2c1d040b384ce) (w 0x2de0f483a0816b 0xe8205fc26716ed 0x11b41d040c19552 0x31e13386a48187)) (q (w 0xe8206dc2671b2d 0x1f841d040df97ee 0x3d6133825a81cb 0xe8207bc26703e5) (w 0x99c2c341038caa 0x42e133816e820f 0xe82025c04b0741 0x6f41d0410d8446))))) (q (q (q (q (w 0x4560e883a08227 0xe82015c02b0741 0x941d0411d82ae 0x47e0c783a0804b) (w 0xe82027c04f0741 0x1741d041218412 0x18e03183a080bb 0xe8200fc01f0741)) (q (w 0x2741d04097812e 0x4960178838813b 0x43a01ec02f0079 0xbc174805180a2) (w 0x1e6c6098d548263 0x323429b41358332 0x25340798c9d15a6 0xfc4353866b0dd2))) (q (q (w 0x2ba4019814f066e 0xd3c0cf87791066 0x6643cd81430a16 0x49441f81351076) (w 0x209400587bb1062 0x132c03b4033805e 0x1bcc32480fe81e7 0x3cc56986fb0de2)) (q (w 0x20fc01e882f0066 0x1e6c41888250262 0xbc00587bb0332 0x31c08f4033824a) (w 0x1f46a482f5014e 0x184441f8271071e 0x1eec0d180330332 0xf601788310016)))) (q (q (q (w 0x140c053ca7517d1 0x114401e882f0286 0x1d540928033105a 0x20c40cc81a30f36) (w 0x2c01788250f76 0xce0408263005f 0x1f43e288170eb9 0xeec0d987950bf6)) (q (w 0x2c3de87c30fa6 0x69c01781490066 0x10b40aa4033805e 0x35242fd85790896) (w 0xbc0198081003a 0xce2ec806c803b 0x2c017801d04ed 0x760cd80f08017))) (q (q (w 0x2534357873d04a5 0x172017c6a70d42 0x299c259403d8686 0xe5c00f405d8eb6) (w 0xa943e3401f817a 0x140452b406d8016 0x1174142875881e7 0x21a443084150752)) (q (w 0x212a07fc86310da 0x47e00588410052 0x1ffa092c2db0645 0x1dec03d82851b42) (w 0xf1427084d50252 0x2c420811f00ee 0x7a094c7df10aa 0x7e04f83c51226)))))))) (q (q (q (q (q (w 0xcc4098c07d1091 0xbe418d89e2826b 0x6543ab877b0546 0x211c09a80f1032e) (w 0x212c09487bd003e 0x165400588410bf6 0x214c42a814910b2 0x356c1d1401f8fbe)) (q (w 0x2c18580f103c6 0x4a6424885910a6 0x1d5c0338d5b0c6d 0x4a43de81a50336) (w 0x7c131807d108e 0x17ec0a488590fbe 0x2154005884110a6 0x13841548848803f))) (q (q (w 0x1dc033c07d0996 0xa4c2fd8081023e 0x7c0a488591096 0x47e005884110aa) (w 0x1dc1d7806f01e9 0x1404098406f817a 0x1f7c03788471986 0x21642ca811f0f7a)) (q (w 0x21142fd884b0292 0x2154005884110a6 0x7425040f5803e 0x29cc1ff84470f7a) (w 0x1f41318009108e 0x52442c85950102 0x17ec00f829301ea 0x2154005884110a6)))) (q (q (q (w 0x114c2c48434803b 0x7e55c82f90112 0x3fa07ac00b0051 0xb8403e877d0212) (w 0x59c28080a681ff 0x217c367807d10c2 0x20402587bf01fe 0x21b4433801d0bf6)) (q (w 0x29e00588630292 0x21846af890504d9 0xb8403e84cb0efa 0xb1443040ff80ee) (w 0x3fc3678ba900fa 0x218c0538081030a 0x17ec00e814910da 0x346c01b40ff8016))) (q (q (w 0x1bc42f86cf0e2a 0x17ec04080ff0f7e 0x219c434885d003a 0x2c431814910da) (w 0x1fec3b74037814e 0x18c18d810900f6 0xf143c9807d1226 0x1f4c01482e1017a)) (q (w 0x104a053c01b0016 0x358c4b4876107da 0x1ec01d844708ba 0x1f448980630996) (w 0xb8405e83c500ee 0x5242fd800b0052 0x12c00d8081006e 0x18c036403b803a))))) (q (q (q (q (w 0x5242fd83c500fa 0x18e00e804b0102 0x1f0c61f807d115d 0xd2401d87cd00c6) (w 0xdc0a485fb014e 0xee00e804b0102 0x1e3c031c07d0655 0x23943e7802905c2)) (q (w 0x2c040804b0076 0xdc0a4801d0bf6 0x1f41ac8a3a8077 0x17ec00582e10f0a) (w 0x9c0a488bf003a 0xec02580390f8e 0xdc00e85fb0016 0x244c03d87fe8077))) (q (q (w 0x2f41e287930fa6 0x1b644782e100de 0x128c13580ab0425 0x29b42cb890307ae) (w 0x16e4537821907fa 0x1bec394806d1142 0x200c4688d390cbe 0x52400e85fb11c2)) (q (w 0xdc14980810abe 0x9b4455406d8076 0x1bc3c687cd00fa 0x132053c88305c2) (w 0xf5c2838cf10122 0x29b404d80531652 0x16e43e6844f07fa 0x253405380f51136)))) (q (q (q (w 0x2314479898d1362 0x148435786b50d6e 0x17ec149806d160e 0xec01b8149003a) (w 0x18c3e7404d8102 0x17ec170806f0f1e 0x5244728887006e 0x65c04387ae80c7)) (q (w 0x18c44e80f50f9e 0x2374687852113e6 0x17ec040804d11ca 0xec01b8149003a) (w 0x22e413288be809b 0x7401d804d1176 0x1d6201bc0370292 0x217c0d883f3150a))) (w 0x98c43081670cce 0x12c01c87bf00fa 0x2c43488670292 0xee01b801d0bf6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100739608),(1,1085494518286516338),(2,67707889606682459985420319),(3,554659404363947973620892442655),(4,121510666289266),(5,1581242),(7,123709555335369),(10,98967590600843),(11,14698537099),(12,98967590600851),(13,1597598),(14,131953878057015),(15,7464753769368126177029977337618449),(16,6775072593529606585026371066912782),(18,12550660142),(19,67707446821770992806273055),(20,67707446821770991665422367),(21,1085494518286262318),(22,13024374137544222433294),(23,95207520417570222393270331),(24,37783101309056312618123281),(25,563013181447299101),(26,126039814835736222025089102),(27,131956429242423),(28,15435522103),(29,1080966169445720110),(30,132505043869742),(31,132506654826665),(32,596749967690269139898234003485),(33,623994626103732999306316267635),(34,16173719607),(35,8523382169133154582678),(36,14563565622),(37,87415134281774),(39,1085494517682020398),(40,139103724757046),(41,119307682406455),(42,326708294806552993308968402850947722125371),(43,15503843443),(44,117580358841975072979763272),(45,16175128783),(46,65894131946879341313622151),(47,2072666),(48,127004801294382),(50,96723363809126563359187000),(51,537322196712666601678428389424),(52,8560185572091470479511),(53,119307615756342),(56,539789010548616072404778049552),(58,37782879758955349006303249),(59,15503917263),(60,118757927313522),(62,1794162),(63,837732206477828123),(64,15436562487),(65,132506654736498),(66,7600707155339020124207),(70,63472774930821289292849166),(73,102815813951534),(74,193132550029904561722414415878),(75,76473450461705898060857390),(76,94019452526638),(78,623994626103377151705982877742),(79,113810124955694),(80,97318255845422),(82,97318256042030),(86,8855234387083904811055),(87,126458132840562),(89,1044962122311335983),(90,1035921382314131502),(91,113810124890158),(93,14315123814493904920648),(94,127007486214338),(95,1040455772025176111),(96,7158129427602614665262),(97,1013423729169014830),(98,7651147830),(99,1085494518957277231),(100,37782510941183410327478328),(101,1044953873692033176),(102,116561924391106),(103,62266837758503016538882063),(104,47688589932264868859384327930470719511),(105,3579082724901046591502),(106,52174511276858908223245567086349860904),(107,132503030833198),(109,1135039612752511023),(111,127008760995886),(114,127008760717358),(115,1139534415615557826),(116,127007486222478),(117,127007485812883),(118,116010557792371),(120,1135012671697158205),(121,72846303590546747431591995),(123,1135039608456790063),(124,111229772627729009230348342),(125,66497856869814173953056908),(126,606625077805141433188625072176),(128,4169432588352093806640),(129,1040455770146414638),(131,1085497268072366127),(133,1040455772629434415),(134,8486484172436023795758),(135,2072690),(136,131956496031856),(137,4888575760105759737251390198775854),(138,7158178967747667476526),(142,9298244507668571316270),(144,69520097586830208366854190),(145,1085491219483205826),(146,827016489392518039676532686895),(147,10588994084000791715866),(149,4726373428215752962925994680483920),(150,226511810994236),(151,1099010265910616264),(159,15100780598),(164,2072631),(169,1085494518286295154),(170,1085494515870302376),(172,1135039612752470224),(176,9298244497221936054466),(177,707150362641645626),(179,8043645209524696244251),(180,842260551895662646),(181,1135026961186938955),(184,14564294850),(190,1080984870673580113),(206,8322433078),(224,76468727536724445403504669),(226,981898531509198990),(231,873790146729820294),(237,981893580485443699),(242,873797843311214726),(245,113809520967815),(250,1013426478418247825),(255,72846267147486191104311410),(256,72541305209597127284932639),(259,111230473428312291529064495),(261,8892366595151384559730),(262,127556704993431),(263,34156102444244244965580829),(267,1085484072456282306),(268,8356632561984554134951846989922338),(270,98967590625448),(277,8265123242997524987979),(278,8523377660582100615283),(279,1013431426891710658),(281,12765561280206010277919),(284,101716369694873),(285,102815948431406),(292,247603725516224686323537100806),(298,1085460979356147758),(300,1013393482733314071),(302,981886976972283931),(304,1035951623313670344),(305,15503990991),(306,37783101309038718284652591),(308,2398342472749400956954),(310,10551947470167238500377),(311,1085491219147604110),(312,72543150073191419804917814),(318,12987070839973862924367),(322,113809185431598),(328,2398346971400487780369),(330,1013430876666085521),(334,2213875024314985824278),(349,139104395919438),(362,94905288935630121780789279),(366,1035946675645587662),(367,29319808766378283138105373),(368,15503843481),(370,981871590654828571),(372,2072806),(378,1859699),(393,8782565638935674197615565276020778),(400,134705409843314),(403,37782510941179012280967224),(434,14295916658),(438,309519165923793816569373777949),(443,309520072839559989372977274906),(448,309519165923802827066224107567),(449,16443416690),(450,1135034663943438451),(451,981903480251269235),(452,5111707020012651605529463437385750),(455,1884379),(457,76171181937670411292114998),(462,1085494518890537074),(467,9039954054691853746291),(468,512550097742866670766921080854),(470,119860794826867),(473,1080990369507352690),(483,1135034664279015539),(494,1135034112643768435),(500,569518312498392242719450267763),(509,80273610948723),(515,8117553794013985955987),(526,1135039612819472587),(570,42041784868920484392455008382025531544),(575,1080981022584717456),(625,1532018),(656,37782879758955350617096239),(657,98967590600819),(658,1139543212379799721),(671,557138303620693416452764680206),(676,194621209362531),(682,15436824666),(747,127558852821199),(802,1859771),(804,3547451),(818,37783101309053012338401309),(819,623994323392716799523829579835),(822,3547421),(829,37783101309053562094215197),(831,215511930290230),(854,711649014735487006),(863,3219811),(870,106115490029744),(892,842268247806033966),(894,80273610948714),(921,2914918868503522131982),(924,1135039062525976672),(937,1134992875118633051),(942,4612172457219889520669),(950,623994323392626708839584358430),(1005,80273610948662),(1014,7600900817820719300686),(1032,34155069282443883503108113),(1054,93469629595694),(1082,1292595219824869423),(1103,139103322153144),(1124,96768432914478),(1135,15503745136),(1145,3383583),(1150,3547457),(1153,3383599),(1169,118760544723082),(1171,1288079525166702606),(1177,1288072926217814033),(1180,2629947),(1189,114363102224523),(1199,3383643),(1201,86446239810705904330072086),(1222,3383631),(1228,2213875024314985824270),(1240,3481969),(1245,8043708259925788049435),(1258,2398346977998698528794),(1263,37782916774041237999403034),(1274,14020088508102268911676),(1302,15101214870),(1304,2951834876848101343249),(1325,4612172457769041354800),(1332,1085491219147350155),(1337,15101296848),(1339,37783101309060161311834191),(1344,134156593717464),(1372,11142189240628413808657),(1373,118761349963929),(1379,15503999177),(1383,127008761258150),(1389,37782510941183410327478320),(1396,1884275),(1397,15503794326),(1398,2398346975798534291481),(1416,15435980854),(1423,1441187618846277661),(1427,4612208486566060326968),(1428,37782510941179012280967216),(1434,37783101309046965024546833),(1442,5111523776171343925250159546908719),(1469,127008761307302),(1473,936862535705018507),(1476,127008760782983),(1478,132506655146150),(1479,927828394320977935),(1485,102258205646891),(1492,7600923336362504347663),(1496,6936818043812565958802),(1497,1135039612819210412),(1500,127008760971335),(1511,109412078534791),(1512,6936818043812565958807),(1516,972892978837389458),(1519,10604142622),(1524,12765628834750780792858),(1525,11585037196439035723823),(1541,1080977166776803382),(1543,927828388281180175),(1592,1080969473349263407),(1620,1085495068646301872),(1623,96768164479022),(1625,132506654843053),(1626,128100621664310),(1639,37782879876059934434238478),(1640,8596691698438763839505),(1643,132506655064248),(1665,1288061931101593614),(1687,9298140900131283918875),(1704,10552519497145680912398),(1731,1843395),(1732,37783101309046415268732945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x22843b7816b1461 0x24e4032404d8fa6 0x18e1878309066a 0x1f343a78b350f9d) (w 0x49c031818700db 0x6b407882e5009a 0x52401d800b036e 0x136c2a284470096)) (q (w 0xe403e82630012 0x18e2fd8037003a 0x1363e98d2f0099 0x9b44dd89330ec1) (w 0x1abc479825915da 0x18c000831b00ca 0x1514223804d0692 0x1f4131800909b6))) (q (q (w 0x12c2fd80370072 0x1b401d801d0292 0x12c0a4803b009a 0x2426d8545088e) (w 0x7401c807d04c6 0x2f6201dc5fb006e 0xd9425c8a2d01ba 0x18c01d81f50706)) (q (w 0x98c26d80090a8a 0x12c01c8d8700fa 0xee01b801d0bf6 0x199c17281271aa1) (w 0x6b45c7804d0eda 0x43c01d800b036e 0x98c0048a73088e 0x17ec00e803900fa)))) (q (q (q (w 0x2ea429f404b806e 0x1efc430816710be 0x192026c00b10ce 0xe2447981b10d5e) (w 0x43c005825912c6 0x98c26d804d0636 0x17ec00e803900fa 0xdc02580010076)) (q (w 0x1f3413287d28097 0x43c026804b0f9e 0xe403e826309b6 0xec01b801d0bf6) (w 0x238400f876e8097 0x2c9c3a988aa803f 0x181c2f2801f0a42 0x263448182070aea))) (q (q (w 0xdf435a89b10d5e 0x7c09288ac803f 0x1abc358898d006a 0x3c4333837d0636) (w 0x40d2819b18e2 0x2453981a1088e 0x14c087807d04c6 0x2c01d804b0072)) (q (w 0x601b801d0bf6 0x31c2d381710a49 0x114420401d820e 0xaa00fc0010016) (w 0x212c041828700ce 0x2040a4804510b2 0xd62fd801f0002 0x8841908abb0659))))) (q (q (q (q (w 0x20c66b8a8102a6 0xa414387bd00ce 0x2164425805b0106 0xbd400f800b008a) (w 0x524000803501b6 0x564539401f8102 0x5242fd839d0246 0x404085b511be)) (q (w 0x48405a4001803e 0xb5406c8232803f 0x8c324895f012a 0x249c3a3873d046a) (w 0x1d406889f513be 0x20bc12e83a90a02 0x10bc41c838f0b2a 0x20ec41987d915d2))) (q (q (w 0x20fc1a487bb1062 0x2c413882505d2 0x2ca406240238002 0xa143aa82a308ba) (w 0x20c4174883f0046 0x2c41388251076 0x352011cae90002 0xc4c3a34029844e)) (q (w 0x140452d86250532 0x89c41f83490b2a 0x20bc086810f1072 0x20cc41d883100fa) (w 0x40058827104a 0x15c011c02315d2 0xde07480bc806b 0xe4a01ac035021d)))) (q (q (q (w 0x20ec005875508ba 0xa1401b40398002 0x20ac41880350072 0x30a011c0010046) (w 0x15543ae875507da 0x20fc2ca8075071e 0x4fc3cd8139021e 0x209441d883915d2)) (q (w 0x4011800b104e 0xa8c2ca8a5a806b 0x20bc3aa883f0a0a 0x1eec03e81a5021e) (w 0x20e43cd8ae9006a 0x209c412883b027e 0x98c01180010016 0x1fc03a40238046))) (q (q (w 0x1d54574810f107e 0x2c4138023007a 0xd60008839104a 0xb2c4a580af042d) (w 0xbc05b8333003e 0xd24417882b0a02 0x2c4138825107e 0x1f4086809f044e)) (q (w 0xd43dd8ae9021e 0x7a01dc0230002 0x11ac09f8a6900ba 0x1f4086803b1062) (w 0xd43dd809f15d2 0x15c00fc0230002 0x31201dc10f006b 0xec01ec83f01e6)))))) (q (q (q (q (q (w 0x7c41288270046 0xee0058001006a 0xc20e84e70225 0x11ac09f8ca9021e) (w 0x32d4027803b1062 0x157c00080230b6a 0x10200fc035003e 0x4fc137879b07da)) (q (w 0xba441f402388d6 0xe0441f80510002 0x20cc41288271072 0x7c000883b0016) (w 0x4e45cd89d4806b 0x20c409f879b068e 0x209c41d8293006a 0x7c00087bb104a))) (q (q (w 0xbc19b40358016 0xd24417825d0a02 0x2c44087883f00fa 0x2e6c412800b104e) (w 0x36a01dc001003e 0x11602482f50576 0xec022810f0079 0x2c413801f085e)) (q (w 0x92201dc001104a 0x23c0458105063a 0xa741348289051a 0x1de45cd89d51332) (w 0x4e41488755036e 0x20c409f879b068e 0x20cc3dd80350076 0x2c41388250fb2)))) (q (q (q (w 0x7aa01ac01f0002 0x67201dc0a90232 0x20c441d88390702 0x2c41388251066) (w 0xf6574801f0002 0x20e41c08051107d 0x209441988311076 0xf4000800b104e)) (q (w 0x124087403d803e 0x116000842f0576 0x2bc0b082171705 0xbc5748beb0596) (w 0x28c00b882f0a02 0x20fc1a488391056 0xbc06a401780b6 0x2b6c28082150512))) (q (q (w 0x1f4265882f0192 0x5c3ed8ae900f2 0xd24419805b0076 0x20c45cd8045107e) (w 0x40058827104a 0x5e01e8035003e 0x3f426d800f025d 0x209441d88390526)) (q (w 0x7c000800b104e 0x8a007cae9002e 0x20bc3ed883f0146 0x1f401d80790576) (w 0x2c413882509b6 0x5c01a842f0002 0x5c1318ae9001e 0x209c01387ba801f))))) (q (q (q (q (w 0x1eec0038830802f 0x3c000800b104e 0x40058016803f 0x209a00bc01f001e) (w 0x16200fc0010016 0x4ac10c80bb131a 0x1de406582a3099e 0x1e6c0cb81950eaa)) (q (w 0x2094005820f07e6 0x3c41688330fb2 0x9c2011c0010092 0x441f8039032e) (w 0x3342013c017001e 0x6543aa80cb0546 0x83c011879b032e 0x17e406f802700be))) (q (q (w 0x124412800b15d2 0x302c41c82f5105a 0x5c00f883b001e 0x441840238002) (w 0x1e6a011c023006b 0x2ae43aa81970382 0x240c5cd8839004e 0x1f6441285f90432)) (q (w 0x8c149882d002e 0x20ec0058827001e 0x9a011c0350002 0x1e9a013c023021e) (w 0x1ce4115875d00aa 0x228c08788bf1172 0x218c425807d1176 0x9c00b800f0016)))) (q (q (q (w 0x2414a40178046 0x362403840238766 0x8c0be8392804f 0x2c4158009021e) (w 0x2ba400780170002 0x11cc5394023871e 0xd65758047045e 0x46c5398473080d)) (q (w 0xd60db8035045e 0x7d444f85f108e9 0x20fc0db80e714e6 0x2b1c01a882f0066) (w 0x12417a80df01ca 0x2094011800f0016 0x400b813f0f36 0x20fc2a4836c8067))) (q (q (w 0x157c33f810f0d7e 0x1f4417813f0f36 0x20443aa80331072 0x1eec3cd83470272) (w 0x209c412813f105a 0x5c00780010016 0x21d468140338046 0x1eec607879b068e)) (q (w 0x2c4138825027e 0x5c019800f0002 0xcc000883a8067 0x37c07c80ca8067) (w 0x2c7c35a82f51362 0x20943aa879b0546 0x3c000800b104e 0x8c0d281a10336))))))) (q (q (q (q (q (q (w 0xd600b84db0066 0x26344d880f90041 0x2c7c35786b51206 0x1d543cd84530112) (w 0x2c4138825105a 0x31c40cd800f0002 0xcc00b800b034a 0xca010c0350046)) (q (w 0x1f2011c017034a 0x9c41f40338042 0x209409f882d1072 0x3c000800b104e) (w 0x8c0108033021e 0x361c000883b002e 0x1c03e4017802e 0x400580051062))) (q (q (w 0x7fa002c01f001e 0x20dc2fc807d0012 0x1400b800f0002 0x43dd800509b6) (w 0x40058096800f 0x2744124009802e 0x2400f80170002 0x335c479812c8013)) (q (w 0x1e6c02483471a06 0x209c412813f181e 0x5c00780010016 0x7e00380050012) (w 0xe7409184db0005 0x5c0038005003e 0x2ba2001c0010f76 0xbd405940058012)))) (q (q (q (w 0x5c00080490af2 0x1f4002c00515d2 0xa5c01488c8800f 0x2ca403d8287042a) (w 0x1d5422880d3064e 0x14041a4802f032e 0x20e408783f3107e 0x2c41380050006)) (q (w 0x3c4168833104a 0x4003882f1062 0x43c0cb8b448013 0x2c41380050006) (w 0x20c4007882d104a 0x240008007105e 0x14dc05c87548013 0x1bc412a837d0302))) (q (q (w 0x89c5cd88fd0cda 0x2fa416f86eb12be 0x140c0a1883907e6 0x1e6c1a38007105e) (w 0xc00b88310012 0x20b4412800b104e 0x82a004c001001e 0x20fa00fc123073a)) (q (w 0x2c413810f0082 0xc0cd879b104a 0x1c417883907e6 0x7c000800f105a) (w 0xe00b80050012 0x600180011055 0x184c0004003865e 0x1e16b8000800b))))) (q (q (q (q (w 0x2004c35b0001 0x5b4000400b86be 0x5e0af8000801f 0x200fc33d0001) (w 0x56c000402182ca 0x9e19f80008047 0x2014c6190001 0xcec000402f89c6)) (q (w 0xd611d80008067 0x201cc0930001 0x8fc000403b86ba 0x1061b08000807b) (w 0x2001c00302c5 0x2f44000404582d2 0x12e5d88000808f 0x2026c6450001))) (q (q (w 0x1fb4000404f8df2 0xfe01f800080a3 0x2029c1150001 0x2ba40174001804a) (w 0x5c01181e4804b 0xeb41f482dc80ab 0x15c256812e80af 0x15e26d83ad05ba)) (q (w 0xeac1e383e1070d 0x136c02b826114e6 0x2dec04c81c480af 0x9417a8029078a) (w 0x1804070830280b3 0x15b400384c70992 0xd417a80df043a 0x3ba02dc0250066)))) (q (q (q (w 0x182430683010976 0x874003805b0ad2 0xd401282f501be 0xa41d3856c80b7) (w 0xbd406f821d0bea 0x83202ec035004a 0x374181805d0ad2 0x874019800700b6)) (q (w 0xd401282f501be 0x15b430284c680b7 0x15a425d838480bb 0x176077849300ba) (w 0x17e2b686051245 0x17402f856900d1 0xe402d823905f6 0xcc3668007000a))) (q (q (w 0x9417a80df043a 0x29dc4164007806a 0x20ec41c883f1062 0x1cc07d84fb0bf6) (w 0x37c10e80050362 0x16e01a802505ea 0x20bc3cd8ccf1059 0x17ec5ef8839107e)) (q (w 0x17e2fd806a80bb 0x20ec416808d1061 0x3342fd8bdf0926 0x2c402e81b100b6) (w 0x32bc2ba83b700f6 0x1c2b78acf0ae6 0xe4014803300b2 0x9417a8053000a)))))) (q (q (q (q (q (w 0x1c0508036800f 0x14040804033804a 0x20fc417882d1062 0xde14385fb1076) (w 0xe60d881b30591 0x4ec02cc5d106ed 0x1e6c416836d0a0a 0x16e41c883f105e)) (q (w 0x44401c85fb17be 0x15d40198029006e 0x1400380a50ade 0x9417a80df00a6) (w 0x3940124007806a 0x1312003c00705ea 0x7c003403380be 0x8b4170811a800f))) (q (q (w 0x9402f8076803f 0xde02f860a806b 0xe602580410a45 0x9c02380ed0065) (w 0x40c01c80190082 0x66003802505ea 0x804667807b009d 0x20fc417879b105a)) (q (w 0x17ec5ef85231072 0x6417a81030067 0xa40038025000a 0xbcc01b4019806a) (w 0x64005802705ee 0x16c41d400b800e 0xd400585fb17be 0x7a005c0050052)))) (q (q (q (w 0x2c012802901d6 0xfcc5dc87328033 0x73c35686fd019e 0x8c00b800300a2) (w 0x40c0198133004a 0x64012800505ea 0xe003800b0052 0x20b4282805906d9)) (q (w 0x20e441f882f0f36 0x1542fd8bdf1076 0x4cc00c80290006 0x2e22001c0050016) (w 0xc030883d009a 0xe0178025000e 0x10c02380e30181 0xfc0aa8cb301ae))) (q (q (w 0x1401782f5023a 0x17c0154007804a 0x15e400381ed1766 0x940028003005e) (w 0x2436640038002 0x175c10f810a800f 0xb413e400996f6 0x1e6c09f88311816)) (q (w 0x20ec014882f199e 0x20e4416883f0092 0xc60782f501b6 0x142fd87bb15d2) (w 0x2ba42fd804900ee 0x5e2fd80448017 0x63401081db0796 0x7e1e581da8033))))) (q (q (q (q (w 0x19ea00cc00f0031 0x20fc41d88390a16 0x17ec41888270f36 0x140058003032e) (w 0x64c08b83fa8047 0x960058003010a 0x1d5441c8031105d 0x17ec418883f1076)) (q (w 0xc63880050052 0x6457440238046 0xc00e80da8033 0x8c17a8ae9003b) (w 0x4645e781da8047 0x7a006c029001a 0x2ba408c8021001e 0x2b4003821c801f))) (q (q (w 0x12a00fc03d07ba 0x52010c1ed0076 0x7c01080ad000e 0x140d1802507ba) (w 0x74011800b0006 0x212003cae905ea 0x4c08b81930346 0x8c0058003000e)) (q (w 0x1c006800a800f 0x4e0058017000f 0x4c005800f000d 0xbd40048ae8800f) (w 0x1e00380098006 0x29ca007c00b034a 0x136c1e3838508fe 0x20fc3328cb48027)))) (q (q (q (w 0x209c3cd882f1072 0x15c2af80130bf6 0x4e00380030052 0x4c07b8b8d15d1) (w 0x14007800305ea 0x24003800b0336 0x2a001c00b001a 0x640018007034e)) (q (w 0x44001c02f0016 0x1e1ca8002800b 0x2fa004c01b0005 0x40268007000a) (w 0x17e401740018012 0x1800110fe 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h59 h80 h91 h107 h117 h124 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4012,(R u1 Z8 1),(R u1 Z8 1)⟩,Z941,Z1882,(R u124 Z3111 124)⟩,⟨⟨Z305,(R Z4093 u117 117),Z305,Z305⟩,(R (R Z1179 u95 95) u119 119),Z2061,Z3493⟩,⟨(R Z510 u66 66),(R u82 Z1334 82),Z2332,Z3773⟩,⟨(R Z695 u16 16),(R (R Z1632 u16 16) u64 64),(R u124 Z2682 124),Z3928⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4031,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1007 82),(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z340,Z4113,Z340,Z340⟩,Z1201,(R u34 Z2126 34),Z3589⟩,⟨Z575,(R Z1418 u60 60),Z2370,Z3828⟩,⟨(R u80 Z810 80),(R u34 (R Z1729 u2 2) 34),Z2776,Z3948⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,(R (R Z2008 u111 111) u119 119),Z3327⟩,⟨⟨(R u80 Z388 80),Z4141,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1228,(R u107 Z2211 107),Z3635⟩,⟨Z627,Z1500,(R u80 Z2476 80),Z3875⟩,⟨(R u80 Z826 80),Z1778,Z2901,Z3968⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4069,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2040,Z3424⟩,⟨⟨(R u65 Z441 65),(R Z4161 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u124 (R u107 Z2259 107) 124),Z3726⟩,⟨Z653,Z1534,(R u59 Z2602 59),Z3908⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R u125 Z2955 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4018,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z967 u91 91),(R Z1903 u117 117),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z310,Z4097,Z310,Z310⟩,Z1184,Z2070,Z3500⟩,⟨Z518,(R u59 Z1351 59),Z2343,Z3800⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u80 Z1649 80),Z2710,Z3933⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4036 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u98 Z1949 98),(R u125 Z3208 125)⟩,⟨⟨Z344,Z4127,Z344,Z344⟩,Z1212,(R u98 Z2145 98),Z3596⟩,⟨(R u80 Z597 80),(R u124 Z1439 124),Z2378,Z3832⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),Z2794,Z3954⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4055,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1077 18),Z2013,Z3339⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1234,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3642⟩,⟨Z632,Z1504,Z2512,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,(R (R Z2909 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4075,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1132,Z2044,Z3452⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),Z2276,Z3739⟩,⟨Z658,Z1541,Z2630,(R Z3913 u117 117)⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R Z2989 u60 60),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z972 18),(R u34 Z1911 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z318,Z4104,Z318,Z318⟩,Z1190,(R u107 Z2093 107),Z3538⟩,⟨(R u107 Z542 107),(R u59 Z1361 59),Z2357,Z3808⟩,⟨(R u80 Z755 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4041 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z1962,(R u125 Z3212 125)⟩,⟨⟨Z348,Z4132,Z348,Z348⟩,Z1216,(R u98 Z2157 98),Z3615⟩,⟨Z615,Z1455,(R (R Z2456 u47 47) u64 64),Z3852⟩,⟨(R u80 Z818 80),(R u98 Z1740 98),(R Z2802 u117 117),Z3958⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),Z2020,Z3373⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,(R (R Z2247 u43 43) u60 60),Z3680⟩,⟨Z638,Z1513,(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u59 Z2914 59),Z3978⟩⟩,⟨⟨⟨Z282,Z4080,Z282,Z282⟩,(R (R Z1155 u31 31) u55 55),Z2051,Z3462⟩,⟨Z459,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3758⟩,⟨Z668,Z1548,(R (R Z2645 u119 119) u123 123),Z3918⟩,⟨(R u82 Z914 82),Z1860,(R u124 Z3003 124),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),(R u98 Z1932 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,Z1197,(R u107 Z2106 107),Z3553⟩,⟨(R u107 Z556 107),Z1399,Z2364,Z3817⟩,⟨(R u80 Z806 80),(R u98 (R u65 Z1694 65) 98),Z2761,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4045 u91 91) u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R (R Z1984 u47 47) u55 55),Z3319⟩,⟨⟨Z369,(R Z4136 u117 117),Z369,Z369⟩,Z1223,Z2166,Z3619⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3866⟩,⟨(R u80 Z822 80),Z1753,(R (R Z2881 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),Z2028,Z3395⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1271,(R u107 Z2254 107),Z3688⟩,⟨Z648,Z1525,(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨(R u18 Z887 18),(R u34 Z1814 34),(R u59 Z2928 59),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4086,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1167,Z2055,Z3467⟩,⟨(R Z484 u2 2),(R u82 Z1325 82),(R Z2324 u111 111),Z3763⟩,⟨Z677,(R (R Z1628 u31 31) u64 64),(R u124 Z2678 124),(R Z3923 u91 91)⟩,⟨Z924,Z1874,(R u63 (R u59 Z3029 59) 63),(R Z4008 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,Z1893,(R u124 Z3112 124)⟩,⟨⟨Z307,(R Z4094 u117 117),Z307,Z307⟩,(R (R Z1180 u95 95) u119 119),Z2062,Z3495⟩,⟨Z512,Z1337,Z2333,Z3793⟩,⟨Z722,Z1643,(R u124 Z2690 124),Z3930⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4033,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z341,Z4124,Z341,Z341⟩,Z1202,(R u34 Z2128 34),Z3591⟩,⟨(R Z586 u16 16),(R u124 Z1433 124),Z2374,Z3829⟩,⟨(R u80 Z811 80),(R u98 Z1730 98),Z2778,Z3949⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1071 u117 117),(R (R Z2009 u111 111) u119 119),Z3328⟩,⟨⟨(R u80 Z399 80),Z4142,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1231,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3637⟩,⟨Z628,Z1501,(R u80 Z2479 80),Z3877⟩,⟨(R u80 Z828 80),(R u107 Z1780 107),Z2904,Z3969⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4070,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2041,Z3434⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R u124 Z2261 124),Z3733⟩,⟨Z654,Z1538,(R u59 Z2603 59),Z3909⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R Z2962 u123 123),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z969 u91 91),(R Z1904 u117 117),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨Z314,Z4098,Z314,Z314⟩,Z1185,Z2083,Z3521⟩,⟨Z524,Z1355,Z2345,Z3801⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4037 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u98 Z1950 98),(R u125 Z3209 125)⟩,⟨⟨Z345,(R Z4128 u117 117),Z345,Z345⟩,Z1213,(R u98 Z2148 98),Z3604⟩,⟨(R u80 Z603 80),(R u124 Z1440 124),Z2379,Z3848⟩,⟨(R u80 Z815 80),(R u98 Z1736 98),Z2795,Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2016,Z3341⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2223,Z3644⟩,⟨Z633,Z1507,(R Z2537 u117 117),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1792 107),(R (R Z2910 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4076,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2045,Z3456⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),Z2285,Z3741⟩,⟨Z659,Z1542,Z2636,Z3914⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R u124 Z2992 124),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z320,Z4105,Z320,Z320⟩,Z1191,(R u107 Z2094 107),Z3540⟩,⟨(R u107 Z545 107),(R Z1362 u31 31),Z2358,Z3809⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2753,Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R (R Z1979 u47 47) u55 55),(R Z3229 u128 128)⟩,⟨⟨Z349,Z4133,Z349,Z349⟩,Z1217,(R u98 Z2158 98),Z3616⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),(R (R Z2457 u16 16) u47 47),Z3854⟩,⟨(R u80 Z819 80),(R u98 Z1742 98),(R Z2804 u117 117),Z3960⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4060 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),Z2021,Z3378⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,(R u107 Z2250 107),Z3682⟩,⟨Z639,Z1515,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R u59 Z2915 59),Z3980⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1156,Z2052,Z3463⟩,⟨Z460,(R u82 Z1316 82),(R Z2301 u61 61),Z3759⟩,⟨Z669,Z1551,(R (R Z2646 u119 119) u123 123),Z3919⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,(R u124 Z3004 124),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z997 82),(R u98 Z1936 98),(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z333,(R Z4109 u117 117),Z333,Z333⟩,Z1198,Z2115,Z3560⟩,⟨(R Z559 u91 91),Z1400,Z2367,Z3823⟩,⟨(R u80 Z807 80),(R u98 (R u65 Z1695 65) 98),Z2762,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,Z1991,Z3321⟩,⟨⟨(R Z375 u16 16),Z4137,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1224,(R u107 Z2198 107),Z3620⟩,⟨Z622,(R u125 Z1482 125),(R (R Z2461 u16 16) u64 64),Z3868⟩,⟨(R u80 Z823 80),Z1765,(R (R Z2883 u55 55) u64 64),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4065,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2029,Z3399⟩,⟨⟨Z429,Z4157,Z429,Z429⟩,(R Z1282 u91 91),(R u124 (R u107 Z2255 107) 124),Z3697⟩,⟨Z650,Z1527,(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),(R u125 Z2943 125),(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z300,Z4090,Z300,Z300⟩,(R Z1176 u95 95),Z2056,Z3488⟩,⟨Z491,(R u82 Z1328 82),Z2329,Z3764⟩,⟨Z681,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2679,Z3924⟩,⟨Z934,Z1875,(R u63 (R u59 Z3031 59) 63),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4016,(R u1 Z10 1),(R u1 Z10 1)⟩,Z962,(R Z1899 u117 117),(R u124 Z3117 124)⟩,⟨⟨Z308,Z4095,Z308,Z308⟩,(R (R Z1181 u95 95) u119 119),Z2063,Z3496⟩,⟨Z513,(R u59 Z1345 59),Z2339,Z3794⟩,⟨Z724,(R u80 Z1644 80),(R u124 Z2691 124),Z3931⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4034 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z342,Z4125,Z342,Z342⟩,Z1210,(R u34 Z2131 34),Z3594⟩,⟨(R Z588 u16 16),(R u124 Z1436 124),Z2375,Z3830⟩,⟨(R u80 Z812 80),(R u98 Z1731 98),Z2779,Z3951⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,(R Z1072 u117 117),(R (R Z2010 u111 111) u119 119),Z3335⟩,⟨⟨Z402,(R Z4143 u117 117),Z402,Z402⟩,Z1232,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3639⟩,⟨Z630,Z1502,(R (R Z2482 u111 111) u128 128),Z3878⟩,⟨(R u80 Z829 80),(R u107 Z1789 107),(R (R Z2906 u119 119) u128 128),Z3971⟩⟩,⟨⟨⟨Z244,Z4073,Z244,Z244⟩,Z1126,Z2042,Z3439⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1293 18),(R u124 Z2266 124),Z3735⟩,⟨Z656,Z1539,Z2623,Z3910⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2965,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1905,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨⟨Z315,Z4101,Z315,Z315⟩,Z1187,(R Z2088 u43 43),Z3524⟩,⟨Z529,(R u59 Z1356 59),Z2354,Z3803⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z113,(R Z4038 u91 91),Z113,Z113⟩,Z1032,Z1955,(R u125 Z3210 125)⟩,⟨⟨Z346,Z4129,Z346,Z346⟩,Z1214,(R u98 Z2151 98),Z3613⟩,⟨(R u80 Z604 80),(R Z1441 u91 91),Z2380,Z3849⟩,⟨(R u80 Z816 80),(R u98 Z1737 98),Z2799,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4057,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2018,Z3343⟩,⟨⟨(R u1 Z414 1),Z4147,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1236,Z2236,Z3651⟩,⟨Z634,Z1509,(R Z2539 u117 117),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z1795,(R Z2911 u128 128),(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z275,Z4078,Z275,Z275⟩,(R (R Z1153 u31 31) u55 55),Z2046,Z3458⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3745⟩,⟨Z660,Z1546,(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R u82 Z910 82),Z1852,(R u124 Z2994 124),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4025,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),(R u34 Z1918 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z323,Z4106,Z323,Z323⟩,Z1192,(R u107 Z2102 107),Z3542⟩,⟨(R u107 Z547 107),Z1394,Z2359,Z3813⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1689 65) 98),Z2755,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4043 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R (R Z1982 u47 47) u55 55),Z3317⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,Z1218,(R u98 Z2160 98),Z3617⟩,⟨Z619,(R (R Z1470 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3857⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),Z2859,Z3961⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z2025,Z3380⟩,⟨⟨(R u1 Z423 1),(R Z4153 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1259,(R u124 (R u107 Z2252 107) 124),Z3684⟩,⟨Z645,Z1516,(R u34 (R u18 Z2561 18) 34),(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R u59 Z2916 59),Z3981⟩⟩,⟨⟨⟨Z289,Z4084,Z289,Z289⟩,Z1158,Z2053,Z3464⟩,⟨Z462,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨Z670,Z1606,Z2647,Z3920⟩,⟨Z917,Z1867,(R u124 Z3007 124),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4029 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z998 82),(R u98 Z1937 98),Z3177⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,Z1199,(R u34 Z2119 34),Z3572⟩,⟨Z565,Z1406,Z2368,Z3826⟩,⟨(R u80 Z808 80),(R u34 Z1719 34),Z2767,Z3945⟩⟩,⟨⟨⟨Z158,(R Z4047 u91 91),Z158,Z158⟩,Z1052,(R (R Z2005 u111 111) u119 119),Z3323⟩,⟨⟨(R Z377 u16 16),Z4138,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1226,(R u107 Z2200 107),Z3632⟩,⟨Z625,(R u125 Z1493 125),Z2472,Z3873⟩,⟨(R u80 Z824 80),(R Z1770 u43 43),(R (R Z2884 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2031,Z3405⟩,⟨⟨(R u65 Z434 65),(R Z4158 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1285 u91 91),(R u107 Z2256 107),Z3703⟩,⟨Z651,Z1528,(R u98 (R u82 Z2587 82) 98),Z3905⟩,⟨(R u18 Z894 18),(R u98 Z1826 98),(R u125 Z2944 125),Z3985⟩⟩,⟨⟨⟨Z302,Z4091,Z302,Z302⟩,(R (R Z1177 u95 95) u119 119),Z2059,Z3489⟩,⟨(R Z507 u66 66),(R u82 Z1329 82),Z2330,Z3765⟩,⟨(R Z692 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2680,Z3925⟩,⟨Z935,Z1877,(R u63 (R u59 Z3036 59) 63),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4017 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z964 u91 91),(R Z1901 u117 117),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z309,Z4096,Z309,Z309⟩,Z1182,Z2064,Z3498⟩,⟨Z517,(R u59 Z1350 59),Z2341,Z3799⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1646 80),Z2696,Z3932⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4035 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u98 Z1948 98),(R Z3202 u61 61)⟩,⟨⟨Z343,Z4126,Z343,Z343⟩,Z1211,(R u34 Z2137 34),Z3595⟩,⟨(R Z590 u16 16),(R u124 Z1438 124),Z2376,Z3831⟩,⟨(R u80 Z813 80),(R u98 Z1732 98),Z2793,Z3952⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4053,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1074 u117 117),Z2011,Z3337⟩,⟨⟨Z406,(R Z4144 u117 117),Z406,Z406⟩,Z1233,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3641⟩,⟨Z631,Z1503,Z2488,Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1790 107),(R (R Z2907 u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨Z247,(R Z4074 u117 117),Z247,Z247⟩,Z1129,Z2043,Z3445⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1296 18),(R u124 Z2268 124),Z3738⟩,⟨Z657,Z1540,Z2624,Z3912⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2972,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R u34 Z1910 34),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z317,Z4102,Z317,Z317⟩,Z1188,(R u107 Z2091 107),Z3536⟩,⟨(R Z536 u43 43),(R u59 Z1357 59),Z2356,Z3806⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z1958,(R u125 Z3211 125)⟩,⟨⟨Z347,Z4130,Z347,Z347⟩,Z1215,(R u98 Z2154 98),Z3614⟩,⟨(R u80 Z610 80),Z1447,Z2435,Z3850⟩,⟨(R u80 Z817 80),(R u98 Z1739 98),(R Z2801 u117 117),Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4058,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2019,Z3359⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2241,Z3661⟩,⟨Z637,Z1510,(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2912,Z3977⟩⟩,⟨⟨⟨Z277,Z4079,Z277,Z277⟩,(R (R Z1154 u31 31) u55 55),Z2047,Z3460⟩,⟨Z455,(R u18 Z1305 18),(R (R Z2299 u47 47) u61 61),Z3756⟩,⟨Z667,Z1547,(R (R Z2642 u119 119) u123 123),Z3917⟩,⟨(R u82 Z912 82),Z1854,(R u124 Z2995 124),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),(R u34 Z1922 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z329,Z4107,Z329,Z329⟩,Z1196,(R u107 Z2103 107),Z3543⟩,⟨(R u107 Z551 107),Z1395,Z2362,Z3816⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1692 65) 98),Z2756,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,(R (R Z1983 u47 47) u55 55),Z3318⟩,⟨⟨Z356,Z4135,Z356,Z356⟩,Z1222,(R u98 Z2163 98),Z3618⟩,⟨Z620,(R (R Z1471 u31 31) u61 61),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3861⟩,⟨(R u80 Z821 80),Z1746,(R (R Z2880 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),Z2026,Z3385⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,(R u107 Z2253 107),Z3686⟩,⟨Z646,Z1519,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R u18 Z886 18),(R u34 Z1813 34),Z2922,Z3982⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,Z1161,Z2054,Z3465⟩,⟨Z472,(R u82 Z1323 82),Z2307,Z3762⟩,⟨Z671,(R (R Z1627 u16 16) u31 31),(R Z2671 u60 60),Z3922⟩,⟨Z922,Z1872,Z3016,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z336,Z4111,Z336,Z336⟩,Z1200,(R u34 Z2125 34),Z3582⟩,⟨Z568,Z1411,Z2369,Z3827⟩,⟨(R u80 Z809 80),(R u34 Z1720 34),Z2768,Z3946⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4049 u91 91),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1057,(R Z2006 u111 111),Z3325⟩,⟨⟨(R Z378 u16 16),Z4140,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1227,(R u107 Z2205 107),Z3633⟩,⟨Z626,(R Z1494 u95 95),(R u80 Z2474 80),Z3874⟩,⟨(R u80 Z825 80),(R u107 Z1777 107),Z2898,Z3966⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4067,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2039,Z3420⟩,⟨⟨(R u65 Z437 65),(R Z4159 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1287 u91 91),(R u124 (R u107 Z2257 107) 124),Z3704⟩,⟨Z652,Z1532,Z2594,Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2946,Z3986⟩⟩,⟨⟨⟨Z304,Z4092,Z304,Z304⟩,(R Z1178 u119 119),Z2060,Z3491⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),Z2331,Z3767⟩,⟨(R Z694 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u124 Z2681 124),Z3927⟩,⟨Z936,Z1880,(R (R u59 (R Z3042 u43 43) 59) u60 60),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
