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
private def s2574784 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10201374744) (lf 155655) (lf 155655)) (lf 1417385) (lf 13893181639) (lf 1135039063399366828)) (node (node (lf 112710479093899) (lf 16912769148) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 113813078204559) (lf 1711436585663037532)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 16443416787) (lf 3162419)) (node (lf 120409073901723) (lf 68723570860085) (lf 193520556769360) (lf 3457387))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (lf 15503581351) (lf 7047028745) (lf 1990771)) (node (node (lf 96216999387275) (lf 12482797626) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688270) (lf 53331750395921) (lf 3416479)) (node (node (lf 17044108140551) (lf 133055940280416) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 50033349713947) (lf 3506497)) (node (lf 157232243359758) (lf 106115557073053) (lf 7047274595) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (lf 12416589993) (lf 99740291233316286277107722) (lf 16309182643)) (node (node (lf 7600770206283894702214) (lf 123158187999296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 3277079)) (node (node (lf 48932092846103) (lf 16107044970) (lf 48932092846103) (lf 48932092846103)) (lf 1405154423310975000) (lf 53332555816989) (lf 3457359)) (node (lf 15100797073) (lf 106115557171377) (lf 62129454243881) (lf 3383707))) (node (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 14832738507) (lf 25099649126)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 16309199059) (lf 3260709)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 121510733389981) (lf 3244381)) (node (lf 319523) (lf 630857) (lf 1630361895557480490) (lf 9664544784)))) (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 13893165191) (lf 1657386792527921232)) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 114363102445710) (lf 16980549853)) (node (node (lf 1220629) (lf 14630559834) (lf 1220629) (lf 1220629)) (lf 7852171315) (lf 1098999269653364884) (lf 3211577)) (node (lf 8043618171440365453450) (lf 35738221912093) (lf 106994141352965631956762658) (lf 3309933))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 15638077641) (lf 64329148555315)) (node (node (lf 113809185431687) (lf 123157785346106) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622125) (lf 62128917192721) (lf 3383707)) (node (node (lf 10268893331) (lf 868453) (lf 10268893331) (lf 10268893331)) (lf 12416606375) (lf 12765561280206010400794) (lf 3195205)) (node (lf 10671579279) (lf 139100905906333) (lf 6913024039) (lf 3277175))) (node (node (node (lf 900812294115631238) (lf 10604068894) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 927853687049044106) (lf 68727329415221)) (node (node (lf 1187857) (lf 12885770304) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 132505178546321) (lf 3391773)) (node (node (lf 10330573028832560988168) (lf 138554572243056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12953526441) (lf 68725987057749) (lf 3162451)) (node (lf 15100780697) (lf 1597507) (lf 132506789404841) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 15906611405) (lf 1999032)) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497287824) (lf 16309182611) (lf 3211559)) (node (lf 87421711769747) (lf 12685107379) (lf 123709890863261) (lf 3473761)) (node (lf 1368227) (lf 1679555) (lf 62129722712109) (lf 85772107743256)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (lf 56628003266567) (lf 5973286983) (lf 132507057856721)) (node (node (lf 43433863553039) (lf 11677769774) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 62127843434573) (lf 1139544861982818492)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 4094074901) (lf 14094483606) (lf 3522875)) (node (lf 10478020865789331144716) (lf 106115557187765) (lf 860261) (lf 3408241))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 50033081294923) (lf 7718199347)) (node (node (lf 96217938911371) (lf 12483117114) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622097) (lf 114912858316945) (lf 3326221)) (node (node (lf 10671546515) (lf 16241279077) (lf 10671546515) (lf 10671546515)) (lf 12349489318) (lf 121510733439131) (lf 3342661)) (node (lf 10671595673) (lf 9298023808194401632412) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 1812045835) (lf 11678277678) (lf 1812045835) (lf 1812045835)) (lf 32438747488267) (lf 5436448843) (lf 16443662549)) (node (node (lf 10035389090457605750792) (lf 13825065027) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607919) (lf 8855378520966094717072) (lf 3408159)) (node (lf 17044376608787) (lf 1515673) (lf 68725987057693) (lf 3178841)) (node (lf 12953264273) (lf 811075) (lf 16175145129) (lf 9664225296))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 1695823) (lf 2072795)) (node (node (lf 3422773267) (lf 16912449603) (lf 3422773267) (lf 3422773267)) (lf 11289920812058490978322) (lf 7852433491) (lf 3309867)) (node (lf 102814874558611) (lf 12550824091) (lf 9298167940976811344076) (lf 3195235)) (node (lf 368675) (lf 1876169) (lf 110016382146554406048989228) (lf 95667712540696)))) (node (node (node (node (lf 1597587) (lf 10469531676) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 7047094345) (lf 132506990739632)) (node (node (lf 43432789794823) (lf 131953073193006) (lf 43432789794823) (lf 43432789794823)) (lf 97318524477583) (lf 62128917192783) (lf 3260675)) (node (node (lf 954862087250813074) (lf 15369764960) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 53332287234073) (lf 3375425)) (node (lf 14832345243) (lf 103916399665309) (lf 1908965) (lf 3539313))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 50033081278475) (lf 16443662515)) (node (node (lf 113810124955783) (lf 12885450816) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 132506252353743) (lf 3522833)) (node (node (lf 1302679) (lf 15435907174) (lf 1302679) (lf 1302679)) (lf 11946737814) (lf 1810525) (lf 3162443)) (node (lf 10671562897) (lf 1441187618913452080) (lf 127558852591782) (lf 3416479))) (node (node (node (lf 2885902347) (lf 12886237248) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 7315529805) (lf 16980549813)) (node (node (lf 11879456911) (lf 15033172035) (lf 11879456911) (lf 11879456911)) (lf 132503030833297) (lf 50033483997203) (lf 3522847)) (node (lf 32437539397651) (lf 12416524441) (lf 123709890977997) (lf 3391835)) (node (lf 1008893188419813520) (lf 1859779) (lf 58830516477995) (lf 123154966773776))) (node (node (node (lf 86321394720907) (lf 16107462768) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 1504245711217672206) (lf 1794235)) (node (node (lf 12013707411) (lf 13825253454) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 5973385237) (lf 3457327)) (node (lf 102815008776339) (lf 35738222026805) (lf 1843297) (lf 3309929)) (node (lf 10773348927599370633250) (lf 1630279) (lf 139104396091565) (lf 13087473688))))) (node (node (node (node (node (lf 286727) (lf 15369175064) (lf 286727) (lf 286727)) (lf 1482921) (lf 127007486189767) (lf 1080994217999302828)) (node (node (lf 95118293082253) (lf 102266258800686) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 114363102478534) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 133054732320846) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 14295916693) (lf 3277107)) (node (lf 8043492070650799079562) (lf 68723570860077) (lf 15101305041) (lf 3506539))) (node (node (node (lf 2617368583) (lf 15369207836) (lf 2617368583) (lf 2617368583)) (lf 127005338427527) (lf 14027399367) (lf 7852679267)) (node (node (lf 113809185431691) (lf 13087752250) (lf 113809185431691) (lf 113809185431691)) (lf 96768768655502) (lf 62128917192777) (lf 3482023)) (node (node (lf 1252013892092182534) (lf 138553498501216) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 16443220149) (lf 1558296054712647754) (lf 3522881)) (node (lf 157232243326990) (lf 139101174472877) (lf 7047274567) (lf 3162487))) (node (node (node (lf 40133852274697) (lf 10604027934) (lf 40133852274697) (lf 40133852274697)) (lf 15637815465) (lf 120410416455883) (lf 1099011914909499570)) (node (node (lf 7600842263877932630150) (lf 12885729344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106114751783085) (lf 132505178579089) (lf 3424537)) (node (node (lf 48932092846089) (lf 16241279082) (lf 48932092846089) (lf 48932092846089)) (lf 12953526453) (lf 68725718605909) (lf 3490127)) (node (lf 15101075615) (lf 12953559217) (lf 13282128667113555558440) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 14630469667) (lf 11476770955) (lf 11476770955)) (lf 837765199746654370) (lf 15906480331) (lf 16443580601)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 14295916691) (lf 3309861)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 139103322218709) (lf 3318163)) (node (lf 352291) (lf 696397) (lf 1941613) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 15503777927) (lf 1657386792527921200)) (node (node (lf 43431850270727) (lf 113261375242286) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 113813011087502) (lf 16980549821)) (node (node (lf 29138736029715) (lf 15369715802) (lf 29138736029715) (lf 29138736029715)) (lf 4094107701) (lf 14161600663) (lf 3359035)) (node (lf 8043618172539877081226) (lf 68723839311917) (lf 1035953273856082082) (lf 3342701))) (node (node (node (lf 4765048839) (lf 133051376877596) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 14027399305) (lf 64329148424243)) (node (node (lf 96217938927759) (lf 12483076154) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688749) (lf 101553901283135817486237712) (lf 3178761)) (node (node (lf 10671562903) (lf 1876074) (lf 10671562903) (lf 10671562903)) (lf 12416606359) (lf 1558295504352788506) (lf 3227973)) (node (lf 10671546511) (lf 7084401006900703232156) (lf 6912794663) (lf 3309943))) (node (node (node (lf 900812294652502150) (lf 131951999451166) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400875) (lf 981896882577490058) (lf 13724904574675183108148)) (node (node (lf 44531361898509) (lf 131954281152576) (lf 44531361898509) (lf 44531361898509)) (lf 97318524493969) (lf 132506252353681) (lf 3490077)) (node (node (lf 10330573028832560971784) (lf 138554706460786) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12953526425) (lf 53332555767837) (lf 3277139)) (node (lf 12953297041) (lf 581699) (lf 15638257865) (lf 95667175669776))) (node (node (node (lf 13624270987) (lf 1335397) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 14832738445) (lf 16376463544)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 8855301943827363070096) (lf 8929206032956583854226) (lf 3309863)) (node (lf 87421711769739) (lf 12685107371) (lf 139103322218653) (lf 3490145)) (node (lf 1400995) (lf 1745091) (lf 68727060930637) (lf 86871619387416)))) (node (node (node (node (lf 1335435) (lf 95667980976156) (lf 1335435) (lf 1335435)) (lf 10846892702916925472774) (lf 7047028807) (lf 132507057856689)) (node (node (lf 25840603750411) (lf 15369355310) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 53331750412361) (lf 3162371)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 7852236853) (lf 1622166) (lf 3277117)) (node (lf 10478164998020038606868) (lf 106115557187757) (lf 893029) (lf 3457393))) (node (node (node (lf 10134610055) (lf 95668115193886) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 58829174317131) (lf 13651113095330339110962)) (node (node (lf 113810124955787) (lf 131953878499386) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446959) (lf 123709085573321) (lf 3375377)) (node (node (lf 1237139) (lf 16242221170) (lf 1237139) (lf 1237139)) (lf 12349489302) (lf 14698569931) (lf 3162439)) (node (lf 10671595665) (lf 9298010295745849426076) (lf 127558852821190) (lf 3219847))) (node (node (node (lf 1812062219) (lf 12482723875) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 6241755211) (lf 16443662517)) (node (node (lf 10035389090457605734408) (lf 13826023502) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030849681) (lf 8855446076609772716176) (lf 3440927)) (node (lf 17044376608779) (lf 12953526453) (lf 68725718556701) (lf 3211609)) (node (lf 15100747921) (lf 1630403) (lf 15638012073) (lf 13087408144))) (node (node (node (lf 7453250302387237781643) (lf 868387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 1504246261309063238) (lf 2072763)) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (lf 12550840499) (lf 5704933397) (lf 3326251)) (node (lf 120407060603027) (lf 12550758555) (lf 9298167940976811344028) (lf 3359079)) (node (lf 434211) (lf 1745101) (lf 110016824868412175078228012) (lf 102264782405656)))) (node (node (node (node (lf 873787397950750854) (lf 13087506460) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766215) (lf 5436416009) (lf 132506990543024)) (node (node (lf 43433863536647) (lf 133052584837166) (lf 43433863536647) (lf 43433863536647)) (lf 96218744414351) (lf 53331750412305) (lf 3293443)) (node (node (lf 954862087519248530) (lf 126458870415456) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 1549287205720621080) (lf 3408193)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 1941733) (lf 3391859))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 58829979607051) (lf 134706483716307)) (node (node (lf 113811198697607) (lf 13087801408) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 123709085573265) (lf 3424531)) (node (node (lf 1237127) (lf 131956831289446) (lf 1237127) (lf 1237127)) (lf 1515577) (lf 53332555817045) (lf 3195211)) (node (lf 12953313433) (lf 175926223011896) (lf 127008761233574) (lf 3473789))) (node (node (node (lf 5033385995) (lf 1335363) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 5436448781) (lf 16443416757)) (node (node (lf 14026940559) (lf 15033983072) (lf 14026940559) (lf 14026940559)) (lf 106114751733905) (lf 63228026183699) (lf 3178789)) (node (lf 50031738724379) (lf 1531963) (lf 139103322218715) (lf 3473755)) (node (lf 1008911880251736216) (lf 598083) (lf 1630362445917470794) (lf 9664503824))) (node (node (node (lf 95117487743115) (lf 16241279011) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 114912858300615) (lf 138554707230906)) (node (node (lf 14161191059) (lf 15369617486) (lf 14161191059) (lf 14161191059)) (lf 16308986035) (lf 6241820693) (lf 3506479)) (node (lf 120407194820755) (lf 35738222026797) (lf 53332555800657) (lf 3342697)) (node (lf 1384611) (lf 56630151028807) (lf 132507057627309) (lf 113259898847256))))) (node (node (node (node (node (lf 548871) (lf 126454038577176) (lf 548871) (lf 548871)) (lf 1876137) (lf 15503794375) (lf 1135037413527748780)) (node (node (lf 112711552868493) (lf 105564793733166) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 936862535504150670) (lf 1711436585662906428)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 16443482325) (lf 3309875)) (node (lf 8043618172539944263826) (lf 68723570860061) (lf 15101296848) (lf 3539307))) (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 15503515783) (lf 15638012103) (lf 7852679251)) (node (node (lf 87420906365063) (lf 113262180548666) (lf 87420906365063) (lf 87420906365063)) (lf 96218677297294) (lf 53331750363153) (lf 3514795)) (node (node (lf 87421443301523) (lf 15435874405) (lf 87421443301523) (lf 87421443301523)) (lf 16443154581) (lf 1558296054712647706) (lf 3547567)) (node (lf 1288046537603203086) (lf 139101174472861) (lf 7047274535) (lf 3211639))) (node (node (node (lf 9740205152083120300038) (lf 15369224222) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524425) (lf 113813212455051) (lf 2007157)) (node (node (lf 7600842271574581174410) (lf 15369502784) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524526737) (lf 132506252353737) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 16912449642) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12416622745) (lf 68725718605901) (lf 3539279)) (node (lf 10537345169) (lf 12953526449) (lf 16175145191) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 14631067738) (lf 13624254603) (lf 13624254603)) (lf 783720904639398026) (lf 14832771277) (lf 1999080)) (node (node (lf 1543675923) (lf 868419) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 16309248211) (lf 3326245)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 123709890928797) (lf 3375457)) (node (lf 417827) (lf 11953940565911115726914) (lf 68727060930667) (lf 133050571571216)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 8486430125394151096454) (lf 1657386792527724592)) (node (node (lf 25840603766799) (lf 119858445107246) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 1712209) (lf 16980484317)) (node (node (lf 46730922074131) (lf 126458467762266) (lf 46730922074131) (lf 46730922074131)) (lf 3825639445) (lf 1720518) (lf 3391803)) (node (lf 1286173) (lf 68723839311901) (lf 1089996469384528034) (lf 3285391))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 15638012041) (lf 7718330451)) (node (node (lf 113810124972175) (lf 15369453626) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 123709085573325) (lf 3293449)) (node (node (lf 1253527) (lf 16107044965) (lf 1253527) (lf 1253527)) (lf 12416508055) (lf 121510733439179) (lf 3260741)) (node (lf 87421577519247) (lf 9298023808194401697964) (lf 13208337187768711561254) (lf 3342711))) (node (node (node (lf 1138699) (lf 133051511095326) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 981897982089117834) (lf 13724936101521842143284)) (node (node (lf 44533509398541) (lf 133053792796736) (lf 44533509398541) (lf 44533509398541)) (lf 132503030849705) (lf 8855446076609906966728) (lf 3522845)) (node (lf 828746454143238280) (lf 1581241) (lf 68725987057741) (lf 3293523)) (node (lf 15100780689) (lf 614467) (lf 15638257833) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 1876131) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 15906480269) (lf 1900728)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 1744981) (lf 3326247)) (node (lf 102815008792731) (lf 102816351084699) (lf 139103053717661) (lf 3514795)) (node (lf 1466531) (lf 1679561) (lf 68727060930605) (lf 10200834072)))) (node (node (node (node (lf 1597579) (lf 102265050841116) (lf 1597579) (lf 1597579)) (lf 10847144904496058220550) (lf 4899528713) (lf 132506789224625)) (node (node (lf 43432789794827) (lf 126455514972206) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 62127843434569) (lf 3187075)) (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 14094483606) (lf 3326269)) (node (lf 10478164998020038606860) (lf 106115557187741) (lf 958565) (lf 3482023))) (node (node (node (lf 11208351879) (lf 102265185058846) (lf 11208351879) (lf 11208351879)) (lf 3825541129) (lf 58829979623499) (lf 16443662563)) (node (node (lf 113811198697611) (lf 133053390143546) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 132505178595529) (lf 3457297)) (node (node (lf 10671546503) (lf 16912449637) (lf 10671546503) (lf 10671546503)) (lf 101167016493206) (lf 14698569883) (lf 3260743)) (node (lf 12953313437) (lf 1581121) (lf 127558852821158) (lf 3375485))) (node (node (node (lf 2885804043) (lf 12483584058) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 7315497035) (lf 134706483601589)) (node (node (lf 9731956877) (lf 14630469699) (lf 9731956877) (lf 9731956877)) (lf 106114751766673) (lf 1728595) (lf 3473695)) (node (lf 32437673631771) (lf 12416622745) (lf 105181121517887267174711324) (lf 3277145)) (node (lf 15101075601) (lf 1663171) (lf 8855486620552901755048) (lf 113259361976336))) (node (node (node (lf 1155085) (lf 1335402) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 1504246261309063182) (lf 1990875)) (node (node (lf 82814444134824463330082835) (lf 119860592590926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 6241853525) (lf 3359023)) (node (lf 102814874558603) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3178857)) (node (lf 368681) (lf 1876181) (lf 110016824881924623227781164) (lf 105563317338136)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 15503532199) (lf 7047159881) (lf 132506722107568)) (node (node (lf 43433863667727) (lf 138550143057966) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 62127843434513) (lf 3326211)) (node (node (lf 1237015) (lf 15033253984) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 1794139) (lf 3440961)) (node (lf 1302559) (lf 106115557138589) (lf 2007269) (lf 3228021))) (node (node (node (lf 13356032135) (lf 113260301500446) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 99739700883462732043010058) (lf 134706483585203)) (node (node (lf 113811198828687) (lf 113262583201856) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 132505178595473) (lf 3162391)) (node (node (lf 1253401) (lf 133056342933606) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 53332555817037) (lf 3359055)) (node (lf 15100797081) (lf 175926223011888) (lf 1908841) (lf 3506557))) (node (node (node (lf 5033517067) (lf 1597603) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 7315628109) (lf 9298262528114529304756)) (node (node (lf 114910844559501) (lf 1597541) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607913) (lf 12470512450370236071954) (lf 3195173)) (node (lf 32437673615379) (lf 33539064422427) (lf 123709890977949) (lf 3490139)) (node (lf 1008911880251703440) (lf 630851) (lf 1630362445917470762) (lf 15369109520))) (node (node (node (lf 112709673787531) (lf 16241680498) (lf 112709673787531) (lf 112709673787531)) (lf 11611234445) (lf 114912858300559) (lf 2072701)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (lf 16308920467) (lf 7852433429) (lf 3522863)) (node (lf 102815008776331) (lf 35738222026781) (lf 193520556802136) (lf 3359083)) (node (lf 1417379) (lf 56630151012359) (lf 139104127393965) (lf 119856968712216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201415704) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 15503843527) (lf 1974385)) (node (node (lf 112711552966797) (lf 11677491246) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 114363102478478) (lf 1711436585126035516)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 3557187605) (lf 16443416725) (lf 3326259)) (node (lf 8043618172539944263818) (lf 68723839311925) (lf 1859683) (lf 3244397))) (node (node (node (lf 2617434119) (lf 10469851164) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 13490512009) (lf 7852679219)) (node (node (lf 96216999387271) (lf 119859250413626) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 62127843385361) (lf 3547567)) (node (node (lf 10268893331) (lf 15436914790) (lf 10268893331) (lf 10268893331)) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3178821)) (node (lf 10671579287) (lf 139100905971869) (lf 6913024071) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 126454441230366) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 120410416439435) (lf 68727329415253)) (node (node (lf 7600842271574581174406) (lf 126456722931776) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132503030849709) (lf 123709085524113) (lf 3277083)) (node (node (lf 10330573028832560988180) (lf 133057014022256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1515701) (lf 68725718605853) (lf 3211601)) (node (lf 12953297049) (lf 106115490054320) (lf 132506789404873) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 15033172003) (lf 10403045515) (lf 10403045515)) (lf 837764100167843978) (lf 15906513101) (lf 16376463544)) (node (node (lf 1812111379) (lf 1597546) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 14698569875) (lf 3162407)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 139103322218701) (lf 3408225)) (node (lf 811043) (lf 1646787) (lf 62129722712141) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 1646665) (lf 1657386792259289136)) (node (node (lf 43432789811215) (lf 123156980039726) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 53331750412365) (lf 139104664395965)) (node (node (lf 29139004497941) (lf 14630600794) (lf 29139004497941) (lf 29139004497941)) (lf 7852204085) (lf 1720470) (lf 3506491)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 827491) (lf 3375473))) (node (node (node (lf 11208302727) (lf 10603487262) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 1663051) (lf 7718330419)) (node (node (lf 113811198713999) (lf 126456320278586) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688745) (lf 132505178595533) (lf 3293453)) (node (node (lf 10671546515) (lf 16108003440) (lf 10671546515) (lf 10671546515)) (lf 12013854871) (lf 14832853203) (lf 3293509)) (node (lf 87421510402190) (lf 9298023808194401697948) (lf 128108608643271) (lf 3449251))) (node (node (node (lf 1006739467) (lf 138549069316126) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 1679437) (lf 16980549875)) (node (node (lf 10035389090457605750796) (lf 138551351017536) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751783057) (lf 8265082710607389065360) (lf 3359007)) (node (lf 1269787) (lf 1515689) (lf 53332555702301) (lf 3342675)) (node (lf 15101075613) (lf 680003) (lf 16175145161) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 15435874339) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 8707854109071898132620) (lf 2072819)) (node (node (lf 5570224147) (lf 16241942642) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 5973385299) (lf 3162411)) (node (lf 120407194837147) (lf 12550824107) (lf 139103053652125) (lf 3539297)) (node (lf 1859747) (lf 1745097) (lf 68726792233005) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (lf 11745435815) (lf 5973352521) (lf 132506990739664)) (node (node (lf 25840603750407) (lf 11677810734) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510375) (lf 44535523123217) (lf 3195139)) (node (node (lf 810733705035423890) (lf 15033213024) (lf 810733705035423890) (lf 810733705035423890)) (lf 12685058227) (lf 53332287332377) (lf 3350935)) (node (lf 10478164998020038557708) (lf 139101174472891) (lf 1876195) (lf 3506545))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 58829979639883) (lf 16443662547)) (node (node (lf 96217938911367) (lf 138550948364346) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 114912858284177) (lf 3490065)) (node (node (lf 10671546503) (lf 16913309820) (lf 10671546503) (lf 10671546503)) (lf 12349390998) (lf 990912328639266970) (lf 3342663)) (node (lf 15100797085) (lf 35738222010417) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 5033287691) (lf 12885426211) (lf 5033287691) (lf 5033287691)) (lf 90067113590792198824411146) (lf 6241787981) (lf 16980549845)) (node (node (lf 114908697059465) (lf 14631329882) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607917) (lf 63228026200147) (lf 3490079)) (node (lf 50029859676187) (lf 12953526441) (lf 123709890978005) (lf 3359067)) (node (lf 864778000343957648) (lf 1728707) (lf 59930564976683) (lf 119856431841296))) (node (node (node (lf 9887797121270329483274) (lf 16107044899) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315365933) (lf 1504246261309030414) (lf 1990843)) (node (node (lf 10134659219) (lf 123159127523406) (lf 10134659219) (lf 10134659219)) (lf 16308936883) (lf 7852466261) (lf 3408175)) (node (lf 120407060603019) (lf 1548349) (lf 9298154428528259072156) (lf 3211625)) (node (lf 434217) (lf 1026937276964864194) (lf 139104396091597) (lf 10201096216)))) (node (node (node (node (lf 1543577607) (lf 119857237147676) (lf 1543577607) (lf 1543577607)) (lf 11745419399) (lf 5973286921) (lf 1085497268139327664)) (node (node (lf 87420906365067) (lf 105565599039546) (lf 87420906365067) (lf 87420906365067)) (lf 96768768688294) (lf 62128917192781) (lf 3350935)) (node (node (lf 17044108140563) (lf 131956428636256) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 51133398212635) (lf 3473729)) (node (lf 157232243359766) (lf 139101174472885) (lf 1892455) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 119857371365406) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 99740291179273090748661770) (lf 16309313715)) (node (node (lf 6420178585566483398790) (lf 119859653066816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 132506252353741) (lf 3211543)) (node (node (lf 48929945346057) (lf 138553901154406) (lf 48929945346057) (lf 48929945346057)) (lf 35737953443865) (lf 68725987057755) (lf 3408207)) (node (lf 12953313425) (lf 175926222979120) (lf 62129454243913) (lf 3539325))) (node (node (node (lf 9597722763) (lf 13825064995) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 14027432139) (lf 942183)) (node (node (lf 14027202705) (lf 1876163) (lf 14027202705) (lf 14027202705)) (lf 132503030800529) (lf 14698586323) (lf 3227941)) (node (lf 50029859659795) (lf 32439015923739) (lf 121510733455517) (lf 3539291)) (node (lf 1008911880117485712) (lf 696387) (lf 1630362445917274154) (lf 126453501706256))) (node (node (node (lf 95118293049483) (lf 16912449571) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 114912858267791) (lf 68726792364093)) (node (node (lf 12013723795) (lf 13825294414) (lf 12013723795) (lf 12013723795)) (lf 8929061900174174208146) (lf 14832804051) (lf 3211569)) (node (lf 120407194820747) (lf 68723839311931) (lf 193520556802128) (lf 3391851)) (node (lf 1482915) (lf 12027736542807803314182) (lf 1135039063399366860) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223a4a6c4e50a19 0x17ca4a7c7d9056a 0xafc44249518b26 0xacc3e74953856a) (w 0x11ca4a9c9530f96 0x108c24349558932 0x1f043b949578916 0x25663e086ce8ee7)) (q (w 0x1f0438c495b8e32 0x257e4ad83bc92bb 0x121a4b0c165033d 0x1c8a4b1c0af0962) (w 0x259e1df89658d4e 0x1b5c1df86a50e41 0x25ae0b288a892d3 0x22ba4b6c7c10de9))) (q (q (w 0x1d924b7c90d02ca 0x25ce0d1897192b2 0x25c42c049758b02 0x1c2e3e0870a92ef) (w 0x25e649d84a90fbd 0x25ee42584a90f8d 0x7e439787630dc5 0xcca4bfc3e512fb)) (q (w 0x25dc0cf49818476 0x1bd64ae86f49307 0x12224c2c33b0665 0x1f043c749878066) (w 0x12c425b83f69313 0x263622283f69317 0x1e1a4c7c6a70db1 0xf942f9872b0f4e)))) (q (q (q (w 0x1e5c3b686b68be7 0x26464b6878e8d6f 0x20a24c9c2b3077d 0x1b524cac9110a82) (w 0x20a24cbc6f90f2a 0x474199499986fa 0x267625485809337 0xa424cfc1650341)) (q (w 0x20cc41a89a184a6 0x2696203890c9347 0xbc436d87b10e01 0x4e40d7470183f2) (w 0x26a61bf83b8934f 0x144a4d5c02f0095 0x12bc1fb49ad8846 0x6824d7c423081a))) (q (q (w 0x1c2c38c49b1932e 0xdfc1dd83611367 0x1a8c37c8292936b 0x26e60d186d5136f) (w 0x16d24ddc5c50c31 0x231c2e289bd8442 0x68a4dfc8cb110a 0x15fa4e0c3bd12b6)) (q (w 0x1ee43b349c392e6 0x271e2bf89c58f6e 0x1daa4e4c6a90f69 0x273639089cb8eda) (w 0x27461de89cf8afe 0x1d0a3a0c7950e81 0x275637d89d38eda 0x1b3a4ebc29308ee))))) (q (q (q (q (w 0x25c42bf49d99392 0x1edc3dc871a93b7 0x1a943b5857e93bb 0x1a9439083bc93bf) (w 0x1f043ab49e18ed6 0x1c3a4f2c76513c7 0x1ee438649e78d4a 0x1d724f5c6d113d3)) (q (w 0x219400d49e793ce 0x278c3da486591ae 0x2204479801a93db 0x22ec42c801a93df) (w 0x21a446d801a90b3 0x228c42a801a90d3 0x27c6203848290ab 0x27ce2b3856307ed))) (q (q (w 0x20f24fac221053d 0x1a8c37c49f788ee 0x26de4db871e93f3 0x6160c380110309) (w 0x6a0c3c4ad07ed 0xd8a436c3f710da 0x262436749fb85da 0x183c35387988d9f)) (q (w 0x1bf2391c72313fb 0x97415049ff8d4e 0x280e11083389403 0x1b5a3dbc7b90f6d) (w 0x8fc10546d78d4a 0x1c243d986dc940b 0xd441994a0783f2 0x282e05e82a09413)))) (q (q (q (w 0x82a506c72707c9 0x1b92440c9371102 0x25f234fc1f90d3e 0x19a2186c3e5061a) (w 0x194c50246e58c9e 0x7a4334866d0b3a 0xa4c4b68764926f 0x2816273850e92fb)) (q (w 0xce2507c0b310b1 0x2192508c1e903da 0x284e0c0817d02f2 0x5f450ac0b1035d) (w 0x283e50788bc942f 0x28661e983d70a29 0x286e354873d08ed 0x286c3b24a1d8e32))) (q (q (w 0x288605e81ae943f 0x1cf2511c2d1078d 0x26dc1de49c99392 0x289e3e0873c944b) (w 0x1ee43ac4a298eca 0xfdc25f85849457 0x19b432b85cf13e6 0x17144a44a2d8cd2)) (q (w 0x101c2444a2f927e 0x28ce32786649463 0x11dc51ac7410da9 0x1d0c0d189f6946f) (w 0x1bec35186a50daa 0x1ac05f46a58df2 0x1ca37cc4890906 0x6162308559030a)))))) (q (q (q (q (q (w 0xa923a1c2210b71 0xdf441649f78442 0xdf44124a3986fe 0xdf445a4a3b915e) (w 0xe3444e4a3d9056 0xf642dd4a3f9026 0x25a40d14a4187a6 0x281e50383409487)) (q (w 0x214642888890035 0x284650c8a110035 0x218646988610035 0x241a18cc3190235) (w 0xa82522c82102ae 0x292605a8a4784c2 0x292e2b783a90335 0xfdc4d785fb0c2d))) (q (q (w 0x293e271850e949b 0xbfa113c1e9044d 0xa8a528c31b0c72 0x2092529c2170592) (w 0x2956457884702aa 0x295e2cc859d0ccd 0x1e4a52cc2f90665 0x29763078a5b8d46)) (q (w 0x20844918547120d 0xfbc1f984d294bf 0x1f063e0877c89a7 0x29861c2825306c9) (w 0xefa531c2b1077d 0x26243be4a65936e 0x299e2ee860b0efb 0xeea534c24105c1)))) (q (q (q (w 0x166c3024a6b93ba 0xeec4d9836294db 0x29c63d8869294df 0x29ce0fc80070db6) (w 0x1e6a53ac24d04aa 0x94c14a479b8f72 0xa4437a83bc94ef 0x1a54349800694f3)) (q (w 0x1a563db87908d27 0xef253dc17b10d1 0x9e41334a7d9366 0x1c343dc86f694ff) (w 0x26ce4d983649503 0xb74541c3b3078d 0x2a1e1008203150b 0x1c42544c4b507ed))) (q (q (w 0x1c2c3da46a78d4e 0x1cf64c4873c8e23 0x1a8e3c986a30e3d 0xa823c0c7950f01) (w 0xa824c4c27b0502 0x94c2ef4a8b8472 0x1dfe3dc877e951b 0x1a841bb870d06c9)) (q (w 0x1c364c882908d43 0x1d2639387b10e91 0x1c9c39cc7b10e71 0x161221ec3e5087a) (w 0x2f442849918972 0xac43f14a8f8172 0xa341598a919132 0x2a464a98a909527))))) (q (q (q (q (w 0x144a54ac5e50d0d 0x11ec2894a978802 0x143c1fb84ff0b0a 0x17943064a99952e) (w 0x26064c082269537 0xfda54ec4070915 0x15641fb4a9f8802 0x2a8e2ab85849543)) (q (w 0x121a552c385102d 0x10042414aa7817a 0x22f405c8a0e9553 0x283e10382ea8173) (w 0x227a29ac535035d 0x13fc1fb4aab84a6 0x19b4190865c955b 0x155c5504aaf8cca))) (q (q (w 0xba410082e69543 0x16f4322866485cf 0x2ac62de866c85d3 0x91c2ea4ab38676) (w 0x61a55ac6650cd2 0x2f424541878966 0x2ae625c8482956f 0x89a37ec9fd0df9)) (q (w 0x260419c49fd8476 0x1fe43f7801a9577 0x1aa43da86868fdf 0x1c53887268d53) (w 0x7ec00d472787ca 0x29c626283f683f7 0x2af6332859d155d 0xd8a55fc2fb0671)))) (q (q (q (w 0x165c2c54ac18d4e 0x27864f0857c8b17 0x15ce2b983f30ae9 0x143a2bac76d0f2d) (w 0x91c3344ac389ca 0xb3c1504ac58cca 0x2b264b8857c958f 0x1b42565c2f50665)) (q (w 0x27ac0d04acd8f72 0x10c421c8726959f 0x10a421185b895a3 0x2b564f5836495a7) (w 0x134256bc38d0775 0xfcc1f78585039a 0x1816234860495b3 0x176a354c6a90ead))) (q (q (w 0x109c0254adb8bca 0x91612280318062 0x1d62213c5c50c39 0x149c4b08759959a) (w 0x12fc5384acd82ca 0x10dc0ab852694e3 0x185c142860495bb 0x25dc0d04adf8c3a)) (q (w 0x2b860aa819e92ef 0x149a571c4070a29 0x2a2c1524ae58a7e 0x1bc03384869517) (w 0x14944f2857c95cf 0x2bae4a983be95d3 0x18222bac5750ed5 0x11ca3b5c5bf0946))))))) (q (q (q (q (q (q (w 0x1822576c5811452 0x17242da4aef8932 0x8e41134af1843a 0x1cc639883e495e7) (w 0x68a57ac9dd0d0d 0x18443324af78112 0x2bee3b2857e95f3 0x2bf63b7896515ad)) (q (w 0x2bfe286803b0a1d 0x15f2580c48d0905 0xe141b14afd95fa 0x255439e86089607) (w 0x10342864b058932 0x12642bf4b0795fe 0x2c2e24c860c9613 0x2c3640981b31065))) (q (q (w 0xcc41998039044d 0x2c464f2857e961f 0x15fa4e3c9c70d0d 0x2c4e3c987950ed2) (w 0x1da42c04b158c12 0x1e4e30487930f2a 0x119c2c24b17891a 0x7544424b1988d2)) (q (w 0x90419b4b1b8f96 0x2c7e1a48330963b 0x19b2590c1010665 0x1734591c5b50476) (w 0x1cae39583e4964b 0x2c9e30486950d01 0xd9a594c5c50cc9 0x28fc4424b2b82ca)))) (q (q (q (w 0x1752596c1b70386 0x7343e54b2f847e 0x4740d14b31893a 0x2cd60b285269667) (w 0xef2397c72f07c9 0x1b640d14b378d46 0x15fa36cc725023a 0x23c23a8b399452)) (q (w 0x1d241f24b3b8936 0x287e50f85808e93 0x1d5a3aec76d0eb9 0x53c292475792ba) (w 0x2cf6203850c92bb 0x185a59fc7110d09 0x23c0d04b418b8a 0x2d161fc84769687))) (q (q (w 0x28de0478a370341 0x26aa5a3c34d0cd1 0x3e418c49ab847a 0x162e0f7858a8633) (w 0x197217fc1ed05fd 0x7bc2c6465d8b3a 0x13ae1eb84ea8b1b 0x99a131c1eb04c5)) (q (w 0x7ac132426783d6 0x10361e9840c84cb 0x180a225c3d50895 0xf5422446038b36) (w 0x11361ea844c8893 0x17fa2eac5990ba9 0x166c30045ff8b36 0x29460f68a508c03))))) (q (q (q (q (w 0x2a3a548c3b51521 0x7ac53f4a8f8166 0xffe1e583fe94ff 0x10fa220c3cd0881) (w 0x78c12c443f879a 0x170e2c885c284b3 0x192a326c5950c99 0x794178464b8b2a)) (q (w 0x84e0f0821285e3 0x17c22fac5930be9 0xf3c26e45f18b26 0x95e0f1825689bb) (w 0x162210ac1e10429 0x4a4527458983ce 0x292e0438a4a8253 0x1c024d7c3d3135d))) (q (q (w 0x159456c470183ca 0x6162b4818495b3 0x2b4253ac1e314e9 0x295c5164ad1879a) (w 0x2a6650c8a98945b 0x1a526c2091499 0x1a74003469b8d36 0x1a5e34b80068d3b)) (q (w 0x3d2003c699000d 0x1b6c0fc40f58d76 0x1aee36e81f88d33 0x7e236dc6df03f1) (w 0x1b8c0fc46dd8dc2 0x1b7e39483e483f3 0x19821f2c72d07c9 0x1e9433046e18f52)))) (q (q (q (w 0x1ca63d586608dc7 0x1982396c7ad0cc1 0x1ee436446618f46 0x1b0e3d786c28d93) (w 0x1ad207ac7af01e9 0x1db436546b58f2a 0x1ae639286b88d97 0x1b32362c7250d89)) (q (w 0x1ec439946cd8e4a 0x1af63d886bc8e4b 0x1bba373c7b10dcd 0x1ec433046ef8f62) (w 0x1cce3d987708cc3 0x1a5a39dc7b30e75 0x1ecc35d46978f66 0x1b7e3d986de8d77))) (q (q (w 0x1b6a3b6c7a70f39 0x1e9c39546db8f4e 0x1cd63c687348e57 0x1b72003c78d000d) (w 0x1e341f246dd8f1a 0x1ab63b186ac87cb 0x1d32357c7630d5d 0x1d8c34d474d8ec6)) (q (w 0x1cbe3b1872e8d37 0x1bb2358c7170d61 0x1c5c37946ed8e2e 0x1c1e38b87068de7) (w 0x1a7238ac7170e29 0x7a400d469d8e2e 0x7fe0ff801a83d3 0x6a0f7c1ef0035)))))) (q (q (q (q (q (w 0x7b400d41eb83d6 0x7f60fe801a83db 0x6a38bc85b0035 0x20c400d476390d6) (w 0x1e36438801a8ee3 0x6a3cac87d0035 0x204400d479d90f2 0x1e9643a801a8f47)) (q (w 0x82a00dc7c90035 0x4c105400d801a 0x5e00b820a8027 0x1622105c85d0415) (w 0x162a2c4c58f07a2 0x165c2c647a787b2 0x7be1ec81ee8b1b 0x1d8a38bc3c90e2d))) (q (q (w 0x237c105476391ba 0x1dc641d87708417 0x1e523c6c8e30f19 0x23ac3ce479591de) (w 0x1e8e40d87a28f3b 0x6a3d2c8e70f49 0x11ac0c2401b8fa6 0x11ae1e98a4c830b)) (q (w 0xd8a3d4ca2b0e7d 0x56c58147ab93d2 0x1ebe4c789608f5b 0x1ec6287832b0cd1) (w 0x22242c587b38c86 0x222444983f70ca2 0x222444983f709c2 0x1f2638886828f73)))) (q (q (q (w 0xce2017c02f044d 0x340f64811806a 0xdf41dd481b8026 0x14940ad88129063) (w 0x221242dc5390ad2 0xf143d6838514fa 0x15a430d8813054e 0x19a425f858508d2)) (q (w 0x22744418893156a 0x190c337867705da 0x22343dc88890b16 0x14a42eb868690bb) (w 0x1c2c4f187b706ca 0x22141de87190e36 0xa9c1e2838502b6 0x227433b861b1106))) (q (q (w 0x11a42b489f31026 0x19a425f85850a72 0x1ee44448893156a 0x223442e84d5112e) (w 0x11a6234861a8a53 0x12b458343c5878a 0x1d34382485d8b0a 0x216c27982f109ba)) (q (w 0x1eb418380e913c6 0x1ed436686a70326 0x56c1c286850f7e 0x223429c85691026) (w 0x1ee4310888910ba 0x14a4327889d0c8a 0x2aea074c6771106 0x1832183c00b0202))))) (q (q (q (q (w 0xdfc279c3bd0d46 0x3a2366c88512a6 0x682074c5290c6e 0x83419b45298eb2) (w 0x3a633a80e88e9b 0x6823d5c7ab0da1 0x216e23c87b9946a 0x1f2c409808f02ae)) (q (w 0x112a42ec1d5039e 0x1224241886b80d6 0x18741428a6c90e3 0x1d6429548758c2e) (w 0x12ec4a9860c90f3 0xe2c34f487d891a 0x1a1c4f6852691bb 0x237e1c2854702b6))) (q (q (w 0x179446f8ad91025 0x222c21b88831132 0x19bc44e8675111a 0x222444983f70cee) (w 0x19445944a4d912e 0xfdc0748a4d14fb 0x2cda526c8891126 0x254c43e8b0386fe)) (q (w 0x2cf259bc4bb110a 0x3a45268b4989c2 0x2936444889307ee 0x18325a5c54715b9) (w 0x1eec24e8b4d94b6 0x70434387cb12a6 0x2cb633e81c3165a 0x1a1c047838d1635)))) (q (q (q (w 0x278c4c787b50342 0x20cc0ab8add0ebe 0x204c29c85e5165a 0x1aa456e4b1b8ad2) (w 0x19f44098a3f0a8e 0x2cb657a83bc8d53 0x1a0a598cb311025 0x1aa44424b4f8d2a)) (q (w 0xdfc4af46a99066 0x10dc4f8888a96a3 0x2b3c1b24b53885e 0x5c0068850959f) (w 0x1ee423a4b558026 0x6225abc08f0f73 0x12743dc4b598016 0x2d760b28b5b811e))) (q (q (w 0xcca5a9cb53112d 0x20ca5afc2fd025e 0x237c40981b716ba 0x226444585e5086e) (w 0x130425f84ad0f96 0x19dc441889d112e 0x2b7a5b0ca4d0cde 0xbb44c24b638b8a)) (q (w 0x178c1538b2c930b 0x2cb62e286170c3a 0x204c44c85e511bd 0x225c449856916c6) (w 0x2d845a98585113a 0x3a433786771106 0x8e419840e9949a 0x2d4e33a888c949b)))))))) (q (q (q (q (q (q (q (w 0x1edc34240e981d2 0x2b4626d8ad096c3 0x14925b2c3f908e5 0x27242394b6793da) (w 0x27262f284370d02 0x186a5b4cb610da1 0x197c44a4b6b8bc6 0x1a125b7cb2916db)) (q (w 0x2d9e1c2815b16ce 0xeea5b8c74108f1 0x2dd60cf8b7392b6 0x2dde304873d08e5) (w 0x1aa60e081d50d51 0x10dc5bb849d0f96 0x2cf444588970bca 0x16f44498899156a))) (q (q (w 0x2dbc28683f90cca 0x15942b1889d09fe 0x3a444d8557111a 0x222444983f70a0a) (w 0x2dee0cf883296f3 0x7a25bec11d0a25 0xbb44cd4b7f806a 0x1de639787789703)) (q (w 0x2e0e2f8872f0f11 0x2d0a5c2c06b10a1 0x1f2c409883302aa 0x2e1e0ea81cf0386) (w 0x25fa5b3c54716cd 0x21422f5c5ed0bd6 0x1a0a2f6c17f02f6 0x17943044b898f6e)))) (q (q (q (w 0x189459f87ac9717 0x1aa259fc5470c62 0x22642688ad90bca 0xfdc5bc85851116) (w 0x143a354c8891126 0x1aa444b4b8d89aa 0x2e3e32286688d53 0xcb42874b918676)) (q (w 0x19b45cac5b51727 0x2ca42e28501172f 0x1aa42c6865f112a 0x224c1fb80e91136) (w 0x18c429546a99112 0x1c6438589e306c6 0x22140ab837d0776 0x7040ea88131066))) (q (q (w 0x3a444d84d115b2 0x19cc4418b790b0a 0xcec4458897086e 0x1aa444e86570cd2) (w 0x2dbc444889307ee 0x226c354889d0cae 0x222444983f701d2 0x16f43228b268d53)) (q (w 0x204c33686690a8e 0x2e3a5b7c1cf069a 0x140459e4b99869a 0xcec44a86691737) (w 0x1e644b283bf0cbe 0x2dbc442895310fa 0x12ec24688970bca 0x1c8c1df487d9132))))) (q (q (q (q (w 0xd3444289530e47 0x19a4332833b0b7a 0x226443e889d0cae 0x226c35489910976) (w 0x2de42c2848d01d2 0x1aa6444889307ee 0xd8c43ec6270d05 0x67c36889e90f6e)) (q (w 0xe3426f850f023a 0x204c419888502aa 0x2b642f281c103aa 0x3a444d889909a2) (w 0xfdc33c88830b0a 0x22745bc88891126 0x1aa444688970ce2 0x137c2e28b9696df))) (q (q (w 0x226c5b7865f112a 0x22342c6889307ee 0x2dbe44480e90d52 0x16f43228b4f0c11) (w 0x204c3368669070a 0x179459b81cf069a 0x22745b789911132 0x19e433888971106)) (q (w 0x161424686a9111a 0x151c29246a996f2 0x41c1834b3782ae 0x14525b7c4eb060f) (w 0x9bc2fa4b79806e 0x224c5aa4b978bb6 0x1d263a484dc96ab 0x16d2012c02507fd)))) (q (q (q (w 0x15bc1fb4b9d841a 0x25943a2456d8ada 0x2e7e16c8b548adf 0x14325d0c5e50d01) (w 0x2e8e29183f909aa 0x144c286810109d5 0x10142e385b2974b 0x2ea620285b2974f)) (q (w 0x2eae30d84290c31 0x2eb620582250b75 0x9623a802508e5 0x11ca5d7c12d0a25) (w 0x1a725d8c45708a6 0x11dc23980570042 0x1cac3b085549767 0x11cc02b84408aab))) (q (q (w 0x12642c0405788ee 0x117422985da8883 0x2ed634f877a8ec3 0x16d25dbc3190299) (w 0x27825dcc5bb084a 0x102c2894bbb86fa 0x2efe4ed819e977b 0x16ca5e0c1030665)) (q (w 0x12fc3544bc387f2 0x2e925e2c585098a 0x2e925e3c3ef0846 0x21d25e4c3ef080a) (w 0xcc22e3c3ed0b8e 0xcec1dd4bcb85f6 0x15842af83f6979b 0xcec32286668abf)))))) (q (q (q (q (q (w 0x25943db83bb0d0a 0x12342bf876f0ece 0x4dc5de4561965a 0x2f3e2128aae965b) (w 0x170a2b0c5c50ac1 0x1cf430647798ef2 0xd341e34bd188ea 0x2f561f98aae97a7)) (q (w 0x133a5ebc5c510ea 0x4e40d780db17aa 0xf42f68bd70846 0x224c2e285b50b66) (w 0x17b6444858d08e2 0x1b360da81b30d99 0x271a5eac9c50d0d 0x204a4e3c551070a))) (q (q (w 0x12642f289c70d9a 0x225c44785ed1132 0x2db433c8883113a 0x17b6419888d1136) (w 0xce419b831505fd 0x2f5e09a82250d9b 0x17b62f686711119 0x2d125ecc4050a25)) (q (w 0x2f6e0d785130112 0x185c1208b9f099d 0x173c1fb4b9f8c32 0x2f7e2e585b297bb) (w 0x2ef25d4c5cb1751 0x14145574be18276 0x2f962e28b2917c7 0x2f9e1f785cf155d)))) (q (q (q (w 0xeea5f4c5cb155d 0x2e461bf86851722 0x2e4a5f5c65d0cd1 0x2abc33685b509be) (w 0x68a5f6c5c51727 0x23c5f7c0d1027e 0x72c3f882a70f96 0xdfc44281c7078e)) (q (w 0x19a4322868306ee 0x1edc3cc86b9131e 0xdfc1dd4bf18f22 0xcec1a6888517e7) (w 0x2fc63cc896517e2 0x183420e82330ef1 0x19e44418bf10c12 0x15442a4854d1026))) (q (q (w 0x221c448857f0b02 0x8ce44e84990b3e 0x1de628985b1066d 0x296c30485bd1725) (w 0x226424c82330ed2 0x22642f2889317da 0x8ce44e889317da 0x8ca5c9c37f0779)) (q (w 0x2db444b88890b1a 0x17b4447888d1136 0x144c19685b68467 0x223433882328bdb) (w 0x19641a386668467 0xfbc2148aae97db 0x22144a98b9297e3 0x1e644b2898f170e))))) (q (q (q (q (w 0x130455785bd0c12 0x2fc444186a907e6 0x123444b85e50cf2 0x224c5e285851132) (w 0x2e1e44e888d0466 0x2fa444a865f1135 0x2e1c2ab85590d52 0x8ce4498233111a)) (q (w 0x95e34c86ef04ad 0x8ce44686710465 0x25525c3c5bd0b65 0x14845fac50d07f2) (w 0xbe419c452189aa 0x14042d8851097ef 0x4b43368669066e 0xba4304451186a2))) (q (q (w 0x1edc3b48a5b0d02 0xd1c33442e98ece 0x2fee191865c97f3 0x19b25fec6570cc9) (w 0x30062e68bff869e 0x1aa2601c27905c1 0x1612602c3ef07e6 0x1492603c45f08c2)) (q (w 0x2c0c3074c0993ce 0x1754101865c9607 0x2bae57588849817 0x1e3c31187c115b5) (w 0x12642f28609164e 0x197c44a85c51132 0x225c21b889b0b7a 0x277a606c2330a7e)))) (q (q (q (w 0x18743de89df891a 0x178c2ff82850d02 0x1794174857e8bff 0x2e7c44c87bd8932) (w 0x196c6008b550bfe 0x22541f783f30c8a 0x197c55786650cda 0x225c44d84711126)) (q (w 0x227460682330a7e 0xea45aa45ff911e 0x1fc3014b9f874e 0x138c1f988510336) (w 0x14345d28be10a06 0x176c316852b029e 0xfe43c789e30f82 0x14742f18b050c12))) (q (q (w 0x197c44a8897086e 0x303644c84991136 0xcdc198813314a1 0x195c3318ba50b62) (w 0x2e7c60686730d22 0x147429c85411026 0x22542e685c50b7a 0x148a5cfc89b0cbe)) (q (w 0x2ce458885270a42 0x226424c8b9f0a43 0x226c32f88950b8a 0x223c1198897086e) (w 0x12345b24b9f8bfe 0x292a5b2c6170b66 0x143c275810501f6 0x2f241fb85b5065a))))))) (q (q (q (q (q (q (w 0x195c32c8c0116aa 0x197c332866d112a 0x226c44985411026 0x22242c682330a3a) (w 0x30365cf85ff111e 0x185c5b2848d1671 0x19646008b550bfa 0x224c332865707ee)) (q (w 0x126429045fd9112 0x14745e485fd1132 0x225c21b88890b1a 0x2e7c2ff888f0466) (w 0x148644d8b6d181a 0x2dda2fec5471661 0x2e942c283f9091a 0x171444c85e51636))) (q (q (w 0x2fa455786a90b7a 0x225c21b851d1126 0x22742908c050466 0x20ca2ffc89b16da) (w 0x183c4a981c310ba 0xfe42398a270f1e 0x16145d2848d0982 0x172c44c86a913e6)) (q (w 0x224c44485bd0b8a 0x8cc44b84370a3a 0x21762ff8521180a 0x254c4b3c9670e89) (w 0x1234260889908e6 0x22141fc8585178a 0xd342f686a913e6 0x2174336833b1792)))) (q (q (q (w 0x22242c6851d1126 0x14841198897086e 0x8ce44d8b6d0bfe 0x2dea26bc4d715a1) (w 0x2782290c11d0272 0x194c5fc45ed86fe 0x186c16c87ca8bff 0x1a1242ec48d0936)) (q (w 0xb6430f4ad194d6 0x158258dc5fb0c3f 0x14fc3de4b3186fe 0x1d9c42e857e9673) (w 0x148c1fb8a2b0bf6 0x222458384d509c2 0x17fc5aa84711126 0x22642e285d10b9e))) (q (q (w 0x225c21b82331672 0x179458a485d8a7e 0x19dc4414b158932 0xd344428ad106fe) (w 0x199433686450676 0x227442e853f0466 0x217644782330cde 0x19a259cc9cb0f05)) (q (w 0x21745a94b5586a2 0x12645c5485d8466 0x2d961c383ba96a7 0x7344198b5d0f95) (w 0x225c2bb8437036e 0xfb433b85851106 0x22325aec51d01d2 0x10a45ae4b7b929a))))) (q (q (q (q (w 0x8cc42e8c0501d2 0x2174074842516f6 0xe4c1e34b7b8466 0x2c9c2d18894973f) (w 0x108c2f289c90b66 0x301431a8b5d112e 0x2dec3328645113a 0x272642e823301d2)) (q (w 0x22325aec74508ed 0x28fc56849c99392 0x19d41194a3f910a 0x75451f49c99392) (w 0x272424e87cb039a 0xcec3328645113a 0x272642e8b7b0cda 0x21d251fc1cf15d5))) (q (q (w 0x22645388aeb8b9e 0x301444988891392 0x217411980e907da 0x3a421485849393) (w 0x28fa5bdc85d0466 0x2d3251fc585098e 0x131c0e7871f12a6 0x225c2f28585147e)) (q (w 0x17f45bd866d0676 0x3a42a388130a72 0x2274446823310ba 0x2f1444c86751392) (w 0x217411989c90a72 0x2c32119c2330cde 0x2db22fec16502b6 0x101c2d9485d93e2)))) (q (q (q (w 0xcb42c685ba9393 0x2e9428985010cd2 0x197c44a8b3d080e 0x19a251fc89b1112) (w 0x1aec37f4b0d8cb6 0x261c28942c18582 0x195c55a46ff8812 0x14041fb498787de)) (q (w 0x2a40518850969b 0x283439c843e96db 0x17442e28226887f 0x2dee32b83f68e73) (w 0x28fa5e2c2bb0d3d 0x2fa6119888b0a3a 0x122c24680891385 0x4e422388330906))) (q (q (w 0x139c2898851023a 0x225459e840717c2 0x2234119888b0cbe 0x270e44d888f17d2) (w 0x27c437f8b850911 0x15d43064b85880e 0x2e14080851297d3 0x2e925c2cb3d080e)) (q (w 0x121a606c3ef0802 0x4cc5714c0f80d2 0xae415e869e9823 0x305618187009827) (w 0xe1444281cb1025 0x305e33b888306fe 0x1e7c3254c198f96 0x3064343479f8e5e)))))) (q (q (q (q (q (w 0x1d9c17487b70952 0x149260cc8970bca 0x263c4f18521171a 0x17f434387bf0f6a) (w 0x15fc25487cb182e 0x19d444686771106 0x226460c88970bca 0x13dc3cf4521913a)) (q (w 0x109424143138626 0x17f6099850e89ef 0xc4c3404c1789d2 0x260455f43138d0e) (w 0x270c290888e9303 0x185a290c9c30cde 0x12bc5444c1988c6 0x2cf431d89c89513))) (q (q (w 0x1eca60dc5c51652 0x2baa3d9c4e10ca2 0x267a575c3f7096a 0x22405988331592) (w 0x111433a8487111a 0x2bac25786ff10a2 0x19dc441858b0f66 0x223c4498889182e)) (q (w 0x222c4e185211836 0x12d45544c1d8466 0x307e274850e9553 0xc4c07985d706cd) (w 0x15fc27784170e92 0x1edc3b285250a4e 0x1b444ac89e91456 0x2cc4198165133e)))) (q (q (q (w 0x19d4243888d0112 0x220c5758445089e 0x305c33b87b310a2 0x188444388911126) (w 0x225c60d88890b16 0x8cc44586ff113a 0x12bc3d98aea90a3 0x222460d858b10a2)) (q (w 0x3074119888b1126 0x148629089c3111e 0x14822c5c2410c39 0x1222290c9c30cde) (w 0x214620389f110d6 0x21d2435c40110e1 0x118455648719832 0x16f458b8b849107))) (q (q (w 0x263c57b48919392 0x14cc08e87990916 0x15ec28685130c12 0x101c4e488910b7a) (w 0x8cc4458521111e 0x22642f2865f112a 0x148429f888d112e 0x17144e44891911e)) (q (w 0x14da44ac65f112a 0x222a240c5150902 0x16344488233112a 0x224644e889b1112) (w 0x2a3c09884e70901 0x2244419816f134e 0x222c29c85511026 0x148429f888d0466))))) (q (q (q (q (w 0x223433a888f113a 0x223c290889d0a7e 0x144c0808b3c8903 0x28fc4454521880e) (w 0x120433888138466 0x100e2018bde911b 0x223e2e6834f0ccd 0x1206240866f1119)) (q (w 0x2674446c5750c1d 0x13a428648918952 0x73424048958802 0x22660c38584912f) (w 0x8cc4458481180a 0x303244ec8891126 0x1bfc37c49c38c42 0x15a435481b70802))) (q (q (w 0x12046028187113a 0x222444982331116 0x118442e4897912e 0x61c2c288970aee) (w 0x222c4448893180a 0xd9242ec4810466 0x14b4286489d93ce 0x30140c384010906)) (q (w 0x222444982331116 0x161424085590d52 0x22244498c05030e 0x120442e82331116) (w 0x61c2bb85848d53 0x224c119888b180a 0x3a41f688971112 0x19d424086a91136)))) (q (q (q (w 0x204a074c6a91136 0x1612354c0e90cde 0x3a435488138ab6 0x222c2408c05030e) (w 0x3a644988890466 0x2d2a119c6590cd1 0x19d455744818a52 0x217615383c68d53)) (q (w 0x22262548be91339 0x1492449c88d0b01 0x16f4307489782b6 0xe408081e8947f) (w 0x2ab62048512951f 0xc322f6c53f0bd9 0x8c4139845b09f2 0x2bf2139c1950326))) (q (q (w 0x15444f0430d8aa2 0xdf41de44f9871a 0x289c5a2851295ef 0x14fc4e78b9295fb) (w 0x2d1657a8b92962f 0xa425c2c6a31535 0x58434e4bdf8dea 0xc3c3424be982ba)) (q (w 0x1a62602c3870776 0x2e4a60cc2a9055a 0x146a60dc37f1366 0x58c34d4c1d8242) (w 0x15941fb4c2182be 0x30962c28c238ad2 0xeea5ddc5411775 0x7e2613c379067a))))))))) (q (q (q (q (q (q (q (q (w 0x19b2614c2a9055a 0xc601882450492 0xade39882b71789 0xa8a5c3c587170d) (w 0xac458b4bc5814e 0x30b616382a09857 0x1c02617c0b50915 0x29fc1524c3181e6)) (q (w 0x8642da4a7f8546 0x30d622f844a9867 0xa7a514ca2908e9 0x56c53042198432) (w 0x30e60ab81a0986f 0xe1453087111529 0x102405484889877 0x2f8e5f186648813))) (q (q (w 0x302e5578c0b1569 0x144a61ec5e30c19 0xa4a61fc50d151e 0x94c38646fd8dfa) (w 0x117c267470d9536 0x26ce4d983bc9883 0x1222621c0ff03d9 0x1b453f4c35986a)) (q (w 0x311e1368a72988b 0x312615f8b851725 0xcda224c4490a6d 0x7a41524c4b8442) (w 0xf5455b4c4d83d6 0x4dc5564ab787a6 0x31465408364989f 0x29ea629c2531239)))) (q (q (q (w 0x314c4544a7b82fe 0x2a041b04c558cf2 0x315e09887ee9503 0xcca62cc4070b75) (w 0x89c101823b05fe 0x83c5394c5b8d9a 0x154461d4a738422 0x317e15a87cc98bb)) (q (w 0x16f43228b4f0c15 0x1a625a7c66d0cd2 0x27244934c618dde 0x144a4e4c5970b32) (w 0x1bd41474c63880e 0x319622284868deb 0x16e2633c2d7173d 0x10942894c69880e))) (q (q (w 0x1a3e3478bfa98d7 0x31b662d80350d99 0x16ea540ca810529 0x143a637c035006e) (w 0x26b44354c71820e 0x4d4621486b87da 0x16d2639c3370662 0x8e45414c758b8a)) (q (w 0x4d411382030402 0x4a541c3330662 0x14143344c778516 0x31ee2e7861698f3) (w 0x31f6048809d0f8d 0x31f441e808d0fa9 0x31fe24e860e98fb 0x16023c9c4990f25))))) (q (q (q (q (w 0x2072514c4991452 0x3206452883d02aa 0x22cc42581551051 0x321624c84749907) (w 0x20da643c2b31179 0x2332644c8bd013a 0x1e52645c7e5059e 0x32364998013001a)) (q (w 0x323e16482c30019 0x324616482c31919 0x324e16482c31035 0x215264ac27b04cd) (w 0x325e4568013001a 0xa7a64cc7a908e9 0x4c00681eb03d2 0x19c5bf4c9b8416))) (q (q (w 0x1d925bfc2a1053e 0x5c64b4afd95fa 0x326e00b8c9a992f 0x14c629884ff09d5) (w 0x211400680130ee1 0x327e39e8474993b 0x327642280171939 0x34009801710b1)) (q (w 0x2dc42c4ca1918a 0x18742338a6c9947 0x2dc0ff4ca58c32 0x2c465141ff8162) (w 0x5e40be88589947 0x90411d829e994f 0x311662282a49953 0x32ae24d84a91201)))) (q (q (q (w 0x32b629f85411059 0x1872589cb130c1d 0x14dc33d4caf94e2 0x22a42a088149963) (w 0x32d651384749967 0x11d265bc43708e5 0xf42894cb9886e 0x4dc05b81ae9977)) (q (w 0xfe45b8875a997b 0x4e45084b718a46 0x330610f8338997f 0x2842661c4e307ed) (w 0x331609c809f014a 0x144c663c037035d 0x332e06181ae9993 0x4dc6634ccd9886))) (q (q (w 0x207c2a88914998f 0x1b9c3ba4cad995a 0xa92668c215199f 0xb24105437386e6) (w 0xfb41f7857699a7 0x297e6568a5e99ab 0xa8a656c5e51091 0x1dc266bcc6f0446)) (q (w 0x16d266cc0a70142 0xfda66dc6770b1a 0xa8a66ec4c1098e 0x327266fc0330072) (w 0x19b2670c2cd058e 0x19a432e83ef165e 0x33961f984ce99c7 0x2a605180a90ee1)))))) (q (q (q (q (q (w 0x339e16c82df1939 0x171a674c397078d 0x171e1f783e714e2 0x1432604c15b1811) (w 0x197c42645af8b5e 0x33b62e88bfe99d7 0x16122c5c5d10b15 0x19645fc4cef94e2)) (q (w 0x33c66768c9d17f3 0x33ce423866f19d5 0x20fa67ac65f108d 0x10dc2934cf7886e) (w 0x33ee26483f699f3 0xd94419824b13e9 0x1a9c0ad8385186e 0x14040c349f58f7e))) (q (q (w 0x2e94005840c99fb 0x7dc1784cff89d6 0x1a6c3758705042a 0xd841b2802301e2) (w 0x25b4385828f0522 0x7de12983b90e32 0x1c2c148805306c9 0x7dc38c805392da)) (q (w 0x14a0fbc2530772 0x94c2ee405384a6 0x1c1629f883e8773 0x121a680c06f0315) (w 0xec2681c4bb015e 0x14321d7c3af040e 0x203a1d8c5d5084a 0x10dc42088df184a)))) (q (q (q (w 0x1234422883b16a6 0x20d2682c5e50c12 0x19d441f867713ea 0x2bc4c449f59092) (w 0xacc15f88330f8e 0x27d440783a1106e 0x20d41408d05107a 0x212433a883f0cee)) (q (w 0xec42e587bb14b6 0x212c2f28b4f0d06 0x212410085bd06ee 0x186c5448b068763) (w 0x18dc1d88bab0b8a 0x1914422883b0ca2 0x1a2c4278281050e 0xd345cf43b18cc6))) (q (q (w 0x15b41d486909067 0x341601e8c3e93eb 0xbfa683c34d0cd9 0xc6c31e8d09820e) (w 0x175430a82a09a17 0x296c63f4d0d8852 0xfbc1f984d09a1f 0x2abc689c5851a23)) (q (w 0x10dc4a24d1597c6 0x346618d83309a2f 0x1dc268dcd0b0665 0x10945834d1d8266) (w 0xe8c1e34d1f8a1a 0x1a414f4d218586 0xcc407f82fe9a47 0x348c1514d25866e))))) (q (q (q (q (w 0x12e42658c7c9a47 0x34941b483309a4f 0x5f40bc8a109a53 0x3292695c139134e) (w 0x10943364d2d8ba2 0x4bc52c4d2f8a1a 0x34c60588a4694b3 0x1b9c36f80050429)) (q (w 0x8bc2e187750eee 0x196c1fb40058b22 0x29c466e82e49a67 0xbb432283269a6b) (w 0x64c1b186850212 0xe1436489e90f6e 0x27461be89d08213 0x2a3a2c6c3d90b19))) (q (q (w 0x14143474a8f87ae 0x14c608285308d1f 0x2cba302c59b0c09 0x2bc5b64b2f8b32) (w 0x220e1eb888296db 0x2c6a054c0ad0151 0x5c40d4b1b8986 0x34de25a8c7a9037)) (q (w 0x2f9a660c13b1981 0xf3c3a44be787e2 0x261e1fa89868e93 0x1e7a5ebc00b17ad) (w 0xf3421f479f8b2a 0x27d610489f4887f 0x17aa696c2011a59 0x78453945eb8b26)))) (q (q (q (w 0x31400480c694e7 0x31e105881a818b 0x2cfa354c6710d51 0x9fc301481b870a) (w 0x325e4568c96967f 0x1b325bcc03316f1 0xe345684d39843e 0x325664a829c9a77)) (q (w 0x2d6269ec27712fd 0xe7c1e34b598012 0x1f9a69fcc9b0686 0x99a6a0c9050936) (w 0x350e14f8d2304fe 0xf1a6a2c675107d 0x10dc46f43438686 0x5400c88589a8f))) (q (q (w 0x352e0978aca9a93 0x353617f800b044d 0x18626a7c3171a52 0x144a6a8c5990b36) (w 0xcc19b4d53881a 0x355e3db8a949aab 0x6dc40b4d598ece 0x4bc17e83389ab7)) (q (w 0x7f26afcca31abb 0xbdc17e8ca104ba 0x17942ee4d499a92 0x358e0368b7e9ac3) (w 0x359642081d50f8d 0xfcc27f84d10b09 0x22c0684d6787de 0x2ed65da85c28117))))))) (q (q (q (q (q (q (w 0x35a6639821f03d1 0x35ae09781351899 0x23da6b6c3230ccd 0x1dc26b7c7d9093a) (w 0xcca6b8c0bb016a 0x31326b9c6670636 0x323c0098d75802e 0x35de16182c90416)) (q (w 0x28625e0c12f1781 0x10dc2954d798272 0x35f621b85e09af7 0x233a32ac6550c85) (w 0x3f40c14d7f8a7e 0x348c01980c09b03 0x10b40254d838546 0x12f425c81d89b0b))) (q (q (w 0x362605780e09b0f 0x362e1c983911935 0xcca6c6c2d71065 0x72c4074d8f825a) (w 0x1ade35b80d09b23 0x7ba6c9c5471049 0x165c0068013002e 0x365617980c68b2f)) (q (w 0x4c6cbc01703d1 0xb0c5cf4d998416 0x3676280865c9b37 0x367e3f2849d1205) (w 0xf1a389c6dd0e25 0x302a6d0c3570592 0x10a427b4da38a0a 0xf424444f78baa)))) (q (q (q (w 0x369e2728afe9b4b 0x54e0a981510d39 0x1a726accd591611 0x1a5454d4da98242) (w 0xb4c1504695952a 0xe6417983749b57 0xb5416d8d949b5b 0x36c60b883749b5f)) (q (w 0xcca6d9c03b066d 0x36d601c821b1b2a 0x1dc26dbcc130e61 0x127454d4db980ce) (w 0x34766608d1c9b77 0x19b26aac0351aa9 0xbcc32e4dbd8852 0x87c1524dbf85f6))) (q (q (w 0x370e0ba8dac9b83 0xbe41ba80fd0665 0x36e60198db89b8b 0x1f1a6e3c12d0fd5) (w 0x4cc1994dc9856a 0x373611083309b97 0xccc19b821d1b29 0x37462e88d069b9f)) (q (w 0xd5e1ab85cd0cd9 0x374e32e850115fd 0x315a6eac1c10f85 0x5c3f74c57826e) (w 0x200c00688030026 0x296c2d18c7e9baf 0x267c0b286d5146e 0x7aa6ecc08f093a))))) (q (q (q (q (w 0x21826edc017001a 0x23ec00b8013001a 0x377e16e83c69bbb 0x1e546f0c65f0f19) (w 0x379632f890c9bc7 0x267c6f3c155103d 0x197c4574de98342 0x37b60f483309bd7)) (q (w 0x4c00682d70416 0x167432c80c7002e 0xf1c16b8ddf0cd2 0x5c0068dec9bbf) (w 0x82c52b8013018e 0x377c1cf83a31bdf 0x174434586669be3 0x241a6efcdf11bbe))) (q (q (w 0x11da6f8c8f7086e 0x197c49c4df38b56 0x379a6fbc9431beb 0xd346ef4de782ca) (w 0x37e621b8acc9bbf 0x240a6fdc24b053d 0x344344dfd8122 0x34126ffc013002e)) (q (w 0x38060048d05801e 0x380e0ad8165101d 0x38161488997133d 0x37fa703c0130035) (w 0x343c64dff9232 0x38264938013002e 0x11d2646c0171919 0x38124eac29113aa)))) (q (q (q (w 0x4e41994e0b811a 0x383e046899e9c1b 0x2532705c2531c15 0x2744b94e11884a) (w 0x27423c49739612 0xa3c02a8c469c27 0xacc1de4e158526 0x169411785c29c2f)) (q (w 0x386e1a683309c33 0x26e270ec09d11ed 0x2740d14e1f813a 0xac40468a429c43) (w 0x192c38387a09c47 0x122325c30905e2 0x199206bc42b01ae 0x31da383c59d0b32))) (q (q (w 0x232a3d0c06900be 0x232263bca9312a6 0x26a2712c9451352 0x17941dc49a995ea) (w 0x34c452c8d6895eb 0x34c644e852694b3 0x6824fdc9fb0671 0x15243974e27811a)) (q (w 0x23761c388dc9c53 0x1cc2715c05504b1 0xa4a716c54d0a92 0x38a2715c28f1c56) (w 0x18846924e298a9a 0xa4401182149c5f 0x10742c04e31851e 0x10f2719c4a30c12)))))) (q (q (q (q (q (w 0x14fc2a685490932 0x272c54a8a9b1c66 0x1c7c39087b714b6 0x10f62f283bd0e36) (w 0x38c271ac42f1669 0x67a71bc6990dce 0x22453c4e39823a 0x29ae53586829c77)) (q (w 0x291a2f9c45d0be5 0x14fc2bf4e3d8142 0x390605a82a09c7f 0x1cde34e873707fd) (w 0x28c721c447090d 0x391e0b086929c8b 0x3292724c5c50ccd 0x186a725c9bb04fe))) (q (q (w 0xafc63f4e4d8996 0x394615382a09c9f 0x394e27784170e91 0x29c2563c24b158d) (w 0x27ac0d24e5594fa 0xd4c33441a586ca 0x12a471f4e578ca6 0x8420b87269cb3)) (q (w 0x116c02784fd01ca 0x67c2be857f0d0a 0x1ed40ca81930342 0x1c2c36586d71396) (w 0x5542a883630e1e 0x14fc5df404f870a 0xc5451140e582ca 0x10ac30e4195862e)))) (q (q (q (w 0x127c6db442b885a 0x13f63ac8adc88b7 0xd8a365c541112d 0x173c6574db782aa) (w 0x396e2a089d0995f 0x1a12723c15d1c8d 0x195c5444e5d8a7e 0x398615382929cbf)) (q (w 0x398e04b80930d35 0x2cd2732c9970521 0xf943704e67886e 0x1b7c3a9851a9cd3) (w 0x14c21e85de8ea7 0x1c643e082530bca 0x14e1bf82b3077a 0x186c30e85fb17b9))) (q (q (w 0x2f762618cfa887b 0x94c1b04cfb887a 0xd840788c149cd7 0x337c6214e6d86ca) (w 0x88462583311a46 0x39c65ce828e9cdf 0x39ce334831b19c5 0x1c2c4b08b8106c5)) (q (w 0x5941de871912b2 0x348c133829e9703 0x2c8e1238b229ceb 0x19b273bc43713a9) (w 0xcc273cc3510b96 0x267a73dc317063a 0xc0c6184e7d813a 0x2a3621b8a8c9863))))) (q (q (q (q (w 0x39c273fc2171a49 0x16843054e7184a6 0x3a0e2d282929d03 0x31461298c511341) (w 0x2b2629f8ac91c1d 0x3a1615880910521 0xa522dcc3f90b71 0x26e2743c1a3132e)) (q (w 0x3a2e1588e89811a 0x29e2746c2a301d1 0x12843984e8f8562 0x1c4e389838e9d23) (w 0x2702749c0b51515 0xe3440e4e95811a 0x3a6622783f69d2f 0x3a6e14382811375))) (q (q (w 0x3a5274ec0bb0549 0x10b40244e958562 0x1f5424c87e29d3f 0x25c6104cab9956) (w 0x3a8e2828dbe9d43 0x39da752c68f0cd1 0xb7c30e4e778122 0xa82753c4bd0ba2)) (q (w 0x3aae12d8ea9858a 0x19b2756c20d0b71 0xcfc0fc4eaf8b8a 0xb2c10b82a29d63) (w 0x82c0098dda9d67 0x19641aa86689bb7 0x11c1ac814c86ab 0x46e08d814c808f)))) (q (q (q (w 0x1afa1acc6a30c15 0x31a351c1230d2e 0x323275ac2d905be 0x24453c4c8d9266) (w 0xacc5854eb78562 0x3ae632f87949617 0x3aee45e80910f9d 0x2c2275eccf51099)) (q (w 0x322275fcb0b0aea 0x22345844ec18566 0x14fc3eb488d8932 0x11942674ec38fce) (w 0x1c16382884e9d8b 0x3b1e414838d1291 0x3b2641481571221 0x3b2e58489cd1325))) (q (q (w 0x150427ec4fd1871 0x153c2a587309d9b 0x3b3e4c78c388a97 0x2b82615c49b1855) (w 0x20724cdc2ed1336 0x3492768c8f502b6 0xcec19b4ed3843a 0xa4c1df820d1dab)) (q (w 0x1a4c11a86989daf 0xf641e985b2846b 0x16ce6ca8b0e87b3 0x381e00680171c0d) (w 0x19a2699cd330cd1 0xac47054ed98cae 0x37b60f68dec9db7 0x48a76ec0090819)))))))) (q (q (q (q (q (q (q (w 0x10dc12c46bf8d7e 0x3b866df86689dbf 0x135e29384d70a49 0x3b8e00a80190f19) (w 0x3b961cd83991939 0x3b9e47f85e51201 0x1e8a774c78f147d 0x3bae009800d002e)) (q (w 0x4c00680170f39 0xbe11e802e9ddb 0x3bbe4a2853f121d 0x205a595c2531655) (w 0xa1c30c4ef18a82 0x58c21d852a9de7 0x3bd613c8dda8877 0x1d7a77bc1550341))) (q (q (w 0x27461c4ef99d9e 0x10dc0ab8b5a9df7 0x20f470787d49dfb 0x15044ed8c389dff) (w 0x37266e4884a9e03 0x3c0e45982531281 0x1f843f3870d0fc5 0x2443864f058f9a)) (q (w 0x3c1e47b87d91ade 0x363a5a5cef91695 0xb925dbc12d176e 0x20d277cc203040e) (w 0x212a784c8a5013a 0x3c2e41a884f0e1a 0x22ca540c2531501 0x15444b94c5f98be)))) (q (q (q (w 0x240415a87d49e1b 0x3c462a88b089e1f 0xe140d181550f55 0x37664a78dd88f57) (w 0x2192789c11d15c1 0x3c5600b8013001a 0x15f2776c92f1dd9 0x197c4814f17932a)) (q (w 0x32aa78dc8fd1e33 0x242c78a4f1d8396 0x263c35c8bee9e2b 0x3c7e32f88c697df) (w 0x3c86463865f1199 0x1f3a703c7dd1c0d 0x15444824f238366 0x2340d14f25903a))) (q (q (w 0x25242a888289e4f 0xa2614480e09e53 0x3c463f48f111011 0x341a6c3cd870c35) (w 0x3bec4824f2b8486 0x1140a24efb905a 0x3cbe77389049e5b 0x1a1a798ce7b1a49)) (q (w 0x33e2799c9051dce 0x31a79ac1a10eb2 0x2746404f3794ae 0x1c3279cc1a3033e) (w 0x3cee04684a9056a 0xecc1e382db03b1 0x25ca16dc2010406 0xa0c0cd4f3d8a7e))))) (q (q (q (q (w 0x3cfe0ec83a1078e 0x21727a0c637168d 0x31f40ec89b90742 0x14342d88d0690bb) (w 0x2d1a7a0cf411c36 0x3d067a08f438c72 0x3bce16b8ef3078d 0xa341a68f43161d)) (q (w 0x342c3334f459e82 0x3d2616e8d2c9e8f 0x245216dc1cb05b5 0x186a7a5c8b702ca) (w 0x53c0cd4f4d88c6 0x3d4623285709e9f 0x3827a9c2450a25 0x24dc58f4f5580f6))) (q (q (w 0x24de7a183490402 0x2343eb81650f99 0x3d1258fc1a3033e 0x3cf43ce4937926e) (w 0x3cf64f7886510c2 0xb940ec839d0685 0x171468342e5840e 0x94c04e8e869e8b)) (q (w 0x3d5e42a88610f4a 0xa34172885d0025 0x320461d881c90bb 0x229448289011e4a) (w 0x250478688269e4b 0x2d1a786c94511fe 0x3d6e1a18f598646 0x3c0c1298b53116d)))) (q (q (q (w 0x1b5452d89f9052a 0x16f4792809d0346 0x21740e58f0d1a0e 0x15e46e58f451eae) (w 0xd341468b0f14ae 0x47470d8039041a 0x134c32e8b4690bb 0xb9601c86f905ca)) (q (w 0x134e2a881551875 0x27bc3ce87a50f46 0x28c54e4c3b90aa 0xb940e58c3b088e) (w 0x21746e58f45080e 0x386c58780390cf6 0x24dc09e8579051a 0xc6c5a3485d869a))) (q (q (w 0x217407f8c3b85fe 0x163462c485d926e 0x3c960bb85369e1b 0x3d5e481849b0fc9) (w 0xa3439c800b1875 0x3d762d885129877 0xcdc6838c3b1ce6 0x30ee1a68a570666)) (q (w 0x3bfe4528eff11e9 0x3d7e459899f1221 0x2512514c09d1451 0x30ea7b0c8b704a6) (w 0x284242ec93710ba 0x316a61dc6cd044a 0x36963668c6d1b4a 0xc1c366803d18b5)))))) (q (q (q (q (q (w 0x3b4e1018ed29ec7 0x80c692823f1949 0xd2416e89370402 0x8146714f6590ba) (w 0x80c6928ed31eca 0x217642e8349126e 0x3d9662d83070a1d 0xd3452b8d8d0b65)) (q (w 0x21741468f450b67 0x27424c89749ecf 0x36546d7883292eb 0x17541f78bea9ed3) (w 0xd3458782f31a0e 0x3dae32f893a97d7 0x126c65a4f6d928e 0x16c45d24cb58eca))) (q (q (w 0x4c70d865b1edf 0x19a46838a571b2a 0x5d40cd4f71869a 0xa0c282850703b2) (w 0xe4c419865d05aa 0x4cc79e8f71040e 0x15e408e867917c2 0x3cfa79ec34d0cd2)) (q (w 0xdc47518dbf0a0e 0x3cf41998dcf1ed2 0x15e41a68a570cd2 0x217449b813d1e7b) (w 0x14045d24f3f9ece 0x19e47b4c407167a 0xd347b9c6691ee3 0x2fac42e89371e7e)))) (q (q (q (w 0x217449b828d1ece 0xf1a79fcdd110bb 0x3cac6718f679a52 0xd5c1a482050406) (w 0x81649b885d1e7e 0x365a42ec09d1501 0x24de009820b001a 0x23d20d2c11d0349)) (q (w 0x67c04e8f0902ca 0x8e41e34d978346 0x81279fc331161e 0x3dbc6924f758cde) (w 0x19a432c86570ce2 0x8141a68f6f9a0e 0x2c17f4f779eea 0x349411f8227161e))) (q (q (w 0x3de668386690cb2 0x3dd4102828d069a 0x1a2c5e94f759eee 0x32cc4534f778472) (w 0x8143398f749967 0x271c6c88dc8840b 0x364642585e51536 0x21227bac5bd1a0d)) (q (w 0x126442788351b22 0x296c102883d1096 0x342c5834d918ed2 0x17442e785c5161e) (w 0x31f478588489ef7 0x20f442584991b92 0x212c6c88b089e17 0xd3468386691ef6))))) (q (q (q (q (w 0x81441e828d1076 0x203c0e58f0a9b23 0x3dec4278d910aa2 0x20ec1a68d070cd2) (w 0x21226c8c205051a 0x2942785c7b7152a 0x17445878d0b0bfa 0xd343348d071e8a)) (q (w 0x27c425882e49ef7 0x137c2998e1b07ee 0x3da459e8a510a26 0xd5c2e58f41080e) (w 0xd343348d070a42 0x39646a242e59ef6 0x1e5c32f89cb109a 0x37243e384a90c1e))) (q (q (w 0x212c68385bd109e 0x364417288471ef6 0x15e409e88451076 0x34ba1abc205051a) (w 0xb6c58785d51a16 0x19a47bd82e506ae 0x15e4146834d1a0e 0x81441d8845027a)) (q (w 0x19bc7b742db9b22 0x814679834d05b6 0x19e438242db85b6 0xb96322884f0d02) (w 0x296c5a98f711079 0x212c2f282e50f76 0x341c33485bd0b8a 0xb6c33b884f1092)))) (q (q (q (w 0x37442d942e5840a 0x21341728cf486af 0xd3410282db0cee 0x1fa2102c2db0ce6) (w 0x3cec3e184d30396 0x1fcc40688071012 0xb9633a87fc85b7 0x2b2a269c157114d)) (q (w 0x1a841e34acb824e 0x382c70782a70da2 0x143a350c16504a6 0x33ce0968d8f0c82) (w 0x351636889e914c1 0x364677c832317a5 0xa346c885110cb9 0x8147a282db0cd2))) (q (q (w 0x81416d81d11e82 0x197c40541d19e8a 0x289c6f9829285b7 0x14463cc878f13fe) (w 0x2f4a6e4c2b518fe 0x8041218f3b8766 0x295c6718d249edf 0x3dee096850e9ee3)) (q (w 0x2eda7bec03d044d 0x143c19b84e1047a 0x266c027423d825a 0x1fdc3f688010fd2) (w 0x2c3c6a68d249337 0x1f0c35082e49a9b 0x72c10288070fe6 0x266c0aa8d448d43))))))) (q (q (q (q (q (q (w 0x1a8416d499b8fd2 0x203440388051336 0x1a860e882050fe6 0x342c334499b838e) (w 0x3dee5878f7b1a8b 0x7460e8828d0d42 0x8e47bfc12d066d 0x80c10083b3078e)) (q (w 0x7464cd86a103a2 0x1faa350c4a91535 0x266e0e88205038e 0x1de609687790cd9) (w 0x3e060e882050fd6 0xa344cd823d1ef5 0x7447c082050fd6 0x7447c0884719d6))) (q (q (w 0x8f66ef81d1869a 0x341a4cdc66f03a1 0x834149896d1dd2 0x266c254808d1a4a) (w 0x72c15387c31df2 0x20243f5828d078e 0x7441d281c7047a 0x2d1a11ec34d040a)) (q (w 0x76416a8dd70cb2 0x8f40e88579078e 0x202c32f88051da6 0x375a11ec99b040a) (w 0x3b4c11e83a3073e 0x202c0e8865f100a 0x8f61a682051336 0x1de216ac2b51121)))) (q (q (q (w 0x258440f43a38696 0xe8c11e43a595c2 0x22441a58f789123 0x266c11e81d1051a) (w 0x19745cd8f3c83a3 0x72c77c8f2b0cd2 0x3d141a68395078e 0x8f60e8828d0cee)) (q (w 0x1fec788849905d1 0x201c7a288090bca 0x203411e87e90aa2 0x19dc1a68f73040a) (w 0x19dc16d423d83a2 0x744102823d100a 0x74216dc3a3047b 0x338c7bf42e98cee))) (q (q (w 0x295c1ab8beb0406 0xba40e8834b051a 0x16d211ec2db047a 0xa4216dc21d0486) (w 0x208c77542e99362 0x8f433981d0872b 0x197c3bc8846847b 0x1fac1a58677109a)) (q (w 0x74611e81d1040a 0x2445404205836a 0x6d47a18a82847b 0xd2e0e88f41051a) (w 0x37b21d1c2011509 0x14d2411c3d5088e 0x19ec09c850f18da 0x6d45438d4d1a96))))) (q (q (q (q (w 0x3d141a581d1051a 0x224654a89108a6b 0xf1a4cdc5e5138d 0x3dc45418ef9062e) (w 0x16c4280850c9363 0x19a46c88d250cba 0xd2c29a828d1a0e 0x14d41a582051362)) (q (w 0x1eb2102c1d1051a 0x6fc102434b9812 0x332a102c34d03a2 0x2f5c61d8521020a) (w 0xd5a29ac1390a1e 0x37f43f247ad9e8a 0x2a0605981ae9363 0x35a541c2491b09))) (q (q (w 0x2f46b8402d805a 0x2a161468c7681af 0x315a604c1ad1b71 0x1c1c354412b8256) (w 0x171e1f885c68d53 0x347261dc3471ae5 0xfc45f84c578272 0x2ed62c88bb497e3)) (q (w 0x2e0a12bc1e304ad 0xfbc6574b838b26 0x17ce2c985f298ef 0x33ea21ec2090879) (w 0x295c6714caf8412 0x33ae52b8e7299c7 0x26a2604c0fd1811 0xf9c63b49a986fe)))) (q (q (q (w 0x32be16c8cae98ef 0x339267dc49b08e9 0x1eb41024ce587de 0x32ec69547ad851a) (w 0x338a68ec1390352 0xcdc1798d071eba 0x7441a681390666 0x81433b87ad040a)) (q (w 0x1eb613f8dda840b 0xe7e1cf8ef90685 0x40c0838ae31999 0x143a571c2ff0022) (w 0x3532666c3331a12 0x2c57186691eee 0xccc6bc867305fe 0xe7c09c834d066e))) (q (q (w 0xa3433781bf1bbe 0x24720e8c1d1040a 0x72c3ec42058bca 0x3c0c15a87e0873f) (w 0x56c4164ae384a6 0x20ac0468c389a13 0x30e642687e51226 0x352e1c983911919)) (q (w 0x24326b8c49d0e19 0x7b26b9c82502b6 0x29047374d8585f2 0x10ac0244db98442) (w 0x88431f83308857 0x39ce29f857c9bfb 0x2df2774cd6709d5 0x16fc4bf4b7d87f2)))))) (q (q (q (q (q (w 0x2d0c3f1497f8b82 0x70c0ea884b1906 0x39fe1018e7e9dd7 0xe861d082c3078d) (w 0x35c277cc6791225 0x4243684d71856a 0x36de1c28db68213 0x2472788c08d05d1)) (q (w 0xfda783c8a91e0e 0x155e2ab85590b8e 0xe8e10183490745 0x1c0437480010429) (w 0xee2000c1e50d76 0x8ac000858f0b26 0xd9414a8271060a 0x27e412989a11656))) (q (q (w 0x1b4436a89e90efe 0xd2473f400182ca 0x8ae2748c1083cb 0x541ea80bf0915) (w 0x2122138c00f07a6 0x293458743059346 0x2c244f28cf88693 0x20fa1dcc15b0a82)) (q (w 0x3baa2acce031bce 0x2b84412458f839e 0x473e45c7908e 0xbe46e549a3813a) (w 0x304612d8dda949b 0x39bc17c82f31925 0x267a775c2210662 0x348a4b8ce5912e2)))) (q (q (q (w 0xbf46e54f3d842e 0x28160998a049e87 0x3dce070807903b5 0x3b061478ec10529) (w 0x2aea4c0c2fb1301 0x1b327bbc2f90266 0x31327bcc339020e 0x5b43d14f7b956e)) (q (w 0x1bd41de4f7f82f2 0x3e060bd8cbe8deb 0x149c29284f1087d 0x3e0e05889a6887f) (w 0x22fa7c2c13317ed 0x16944eb4ef19de2 0x3e1e6e489d78b46 0x25fa7c4c2ed1575))) (q (q (w 0xef4307837b06f2 0x256438c86d514b6 0x3e2e0978a2092ff 0x66a3d4c7a9196d) (w 0xfbc6a94f8d8a0e 0x1c46074d5389d6 0x7160e2880a981f 0x4a7c7c0a11b55)) (q (w 0x354c2874f91858e 0x3e4e05989a69aa7 0x2c0279ec2cd1e79 0x85c14f4b01885e) (w 0x137c5444f95859a 0x2c827cbc3d7090e 0x2d47cb4107820e 0x3e661838c5a9643))))) (q (q (q (q (w 0x3e027cdca890905 0x12f47224f8182fe 0xeec4c283629c8b 0x29fa4c2c7210e1e) (w 0x19d433c86cd0066 0x39aa7cec00b0012 0x2ec53f4f9f85da 0x9046084fa1843e)) (q (w 0xce2608c2a3054a 0x2f47bd4fa386e2 0x386c66a8b2e9ef7 0x12227d2c1cf1a0e) (w 0x28040094fa780d6 0xbdc32a4a019aee 0x3ea63288ab48cab 0x143a7d5c1190335))) (q (q (w 0x3ebe0c38fad89c2 0x2a5c00c8cc30a1d 0xf4c1ea84829987 0xf5c1e9850c9f63) (w 0x13465f884d09f67 0x3d525f8c19b03ad 0xd445db4f5585b2 0x16642cd8616976f)) (q (w 0xc6618c83349f6b 0x26de4c982b3136d 0x148461f81ef18b1 0xacc3054fb7880e) (w 0x19042d883389f73 0x14da7ddc50f0a26 0x3b4a7deca7f00da 0x3f42244ed39646)))) (q (q (q (w 0xa9c6fd44498022 0x3efe15f87229bf7 0x2142296c52d0909 0x2ad2428c9f108c2) (w 0x12746244da39b46 0x35c60488d709f83 0x1a527e1c131183d 0x355c38d4695857e)) (q (w 0x3f161c68a949aaf 0x199419d864515a1 0x14b42864fc78cda 0x22cc7e288b68a5b) (w 0x2c1a7e2c8151162 0x190a7e4ca7d09c2 0x1e727e5c4ff0a0a 0x2ad27e6c17902fa))) (q (q (w 0x1c1c27f8505167a 0x3f46225848a9f9f 0x1a527e9c4230a19 0x23ac1fb4695871a) (w 0xacc3914fd5925e 0x3eee7dd86649faf 0x6240048fd9881a 0x143c28984e90c6e)) (q (w 0x19bc0db81a719aa 0xdfc69841a78cee 0x24547b08e7689d3 0x39de4a287e7120a) (w 0x24523d4c7a919f1 0x3f6e4a2890519f2 0x4e460b8cc91421 0x342448a41a7834e)))))))))) (q (q (q (q (q (q (w 0x3f7614182ea9a13 0x3f62448c891121d 0x4e428785130c6e 0x19bc66a81a70012) (w 0x3f662928890834f 0x3f7e3db8a2b1fb6 0x1b720d3c1b7034d 0x9ac2ca874b0462)) (q (w 0x13c426e8b93180a 0x144a278c3bb0d0a 0x351a36ec0370066 0x22f4467874b8bca) (w 0x232c40b88bf1192 0x203c3a5884a9a8f 0x1d2e41f883d1092 0xd8c0f180f309e1))) (q (q (w 0x27a451c83651fbe 0x1b444ac87190f6e 0x1d2c6f38de909e3 0x92c0c285769fc3) (w 0x1d743da8fd89fc7 0x3f8c1b2870f0e16 0x21927ecc4d509fe 0x1dc43d288611bf2)) (q (w 0xce27f1c11d0276 0x28443208fe59c02 0x3f8e60b8fe30a1e 0x32bc5a3812d03ad) (w 0x103400986370a26 0x2d8c2ff85d1160e 0x3ed456f80091f92 0x33547e4c5830cde)))) (q (q (q (w 0x14e40d38fe30cde 0x4747ec850e9fcf 0x3f8404484f1074a 0x19bc31085391472) (w 0x13c63a58de70cee 0x3d045a386391f49 0x3f8c33784f11a8e 0x280c20644f18a72)) (q (w 0x143c28980e90c82 0x2b344c7811d1df6 0x34247ed84370ebe 0x213c4a28905122a) (w 0x3f8c0048fe709e2 0x19bc66a81a70a72 0x190409d8fe489e3 0x2d8c7e48b0710aa))) (q (q (w 0x22b460b85830cde 0x2e64340474b8cee 0x22cc7e285e5113e 0x2b744f187b50e96) (w 0x229445888b7102a 0x14e42788835114e 0x19bc66a81a70cee 0x2b7c2e78c2289e3)) (q (w 0x20da3a5c5831f6a 0x212442587c71f82 0x5942924add907a 0x7345ad87e69a13) (w 0x24544a4843702ca 0x351e4278945120a 0x1d664b087591a11 0x24ac3ee8fc11189))))) (q (q (q (q (w 0x1f766128fd511f6 0x1f5c4888fc1117d 0xcec5c048fb921e 0x22f41bf82bf1352) (w 0x3b9c48088f50faa 0x1f8415f8e249257 0x10dc38c88c91282 0xcec4b08acd12b2)) (q (w 0x26a62878d2f023a 0x1d64332811d18d5 0x19bc4d484d50c6e 0x2b743ee892b11f6) (w 0x14e42c181cf039a 0x13c43a585690aca 0x1d2c6a3866f034e 0x15a627881a70cde))) (q (q (w 0x159453885cf15bd 0x2a6a2b2c8ad1846 0x23c24e874b993e 0x73444f87cd057e) (w 0x10dc2b288b3039e 0x229c45288b1116e 0x69c2788569106a 0x10320d3c6770cde)) (q (w 0x4e44d385130dba 0x2b7c5b185cf09e3 0x69c2b981991f6a 0x33947a841998cde) (w 0x15cc0d981990acb 0x7a20ccc66f034e 0x13c419c816b1c02 0x2e8c65b45698272)))) (q (q (q (w 0x2bec21b8a2713c6 0x7741a88cf28fbb 0x19a247dc1a70332 0x13fc31b8571078a) (w 0x2b7c0d38b631a3e 0x159447d866f1f6a 0x1ea21e2c66f034e 0x13fc657456582ca)) (q (w 0x17442ff8d1f0026 0x2b7c29c8fe316c6 0x6641e2866f1f6a 0x14145948b068333) (w 0x1194264857109fe 0xf140d3866f0332 0xfb47dd85688333 0x13fc32086370ae2))) (q (q (w 0x15cc7e181390a1e 0x1c021e2c1a70cde 0xae4181c30301da 0xeec4b083630462) (w 0x25944c786a71726 0x5941bf8f330f7e 0x23e448088f5117a 0x27b454a4569907a)) (q (w 0x37c4420837f166a 0x230448f8907123a 0x1ea63de89108ae3 0x4743dec75d1309) (w 0x37e459a837f11f7 0x126442588cb02ca 0x2f52495c4370fba 0x22fc58485e506fe)))))) (q (q (q (w 0x3f7a495c92b1222 0x2efc3b3811d171a 0x5941bf84991612 0x212448788c91282) (w 0x19bc31085691256 0x66429c83c50ae2 0x12643ee43c5834e 0x241448a89490ad3)) (q (w 0xf142b8c923128a 0x66433781a70a72 0x278c26a8d08878b 0x15fc08e87650a1e) (w 0x23d478e892b81ca 0x3a24d4c8f7107a 0x39f42ef8089158e 0x263c3c087d9133e))) (q (q (w 0x5943af875b16b6 0x37c442085e5166a 0x2b1e48f8907123a 0x15cc29c8f1d0fb9) (w 0x24aa3d4c5390f52 0x212448789410932 0x6d44d48ac70f52 0x15c433785730a72)) (w 0x69c29c8199078a 0x1998cde 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(2,3874275668825586860071),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,100957333674368742474727496),(22,114910240563337),(23,126455515504777),(24,13355909257),(35,761192459732680849),(39,2535548817783202240660741470543901),(41,2535581007247792759327058047754287),(43,827043686533867342118183862342),(69,82209907568657337390530567),(84,932325396946477086),(92,7084265876919165763648),(98,927837191354318991),(99,1026919683100868776),(107,932341339932188702),(114,37782510941179011878084630),(116,1425454),(122,127242468005662085500534803),(131,14161477779),(132,5821517077320066701284382999814170),(141,524942193886234021699280584840),(148,14295441555),(149,87421308977176),(169,123615100178952994481725446),(194,557139818393957665187208216715),(195,8412728724089973891266),(202,1085473625216540847),(204,8966113035201084407867),(210,45639163565476566330982414),(211,8966131051249666736322),(226,1089957431218159640),(232,12952805423),(242,1089977225179422889),(244,873790146729820294),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(251,155186539809360769894013406616960666820642),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,7158151948349799022735),(258,1008875043591921760),(261,107214464712872),(265,1324083581899038726),(266,1324114368224616454),(268,1040428282691272873),(275,1035923583082487942),(277,133606166618259),(281,16980050101),(282,16616688727486171559200521059907477510),(286,264943046905883796468719206417),(290,109413823348873),(299,247605539200129040543652315146),(300,10994736881380184383498),(305,102266259734699),(306,95669055742090),(307,102266125508746),(312,932352336927637648),(313,25942769225122153660684405521167855167062856146970),(324,71636529450430093679771784),(347,16617053857906804223007045228454756369),(352,2271877479334687806636249575604240),(362,4169432588351825109009),(365,127008761061545),(370,133600864059416),(371,1080969475564880016),(372,1771099123350428139534),(376,1378164161628233746),(383,1089973376486105234),(385,34458075464564892649193495),(386,91280762353413122446049294),(387,126457998590099),(390,4612122915974116999197),(393,63140865383266934065693321275441217602),(396,7822248240854221373589),(417,106115490029744),(420,1035929081311797422),(421,37782326473739374294351901),(426,16980025497),(427,1085493966987026606),(428,1445717610041507888),(441,842269348727054478),(458,810742502202245148),(463,1008912429939949584),(464,869295894897729693),(465,9298244486775166017692),(466,10552519480646496935958),(471,1135012671898730652),(472,74055672618458488430116894),(476,34156102444244244965580829),(492,15571148995),(498,14794739153262386675778),(511,1468229558448218118),(513,127008761307337),(516,114363102011527),(518,1035941177416278150),(531,132506654998704),(533,8892123369431062618246),(541,12765628834200420605963),(542,8892285521011236274349),(543,470970237928200221631537325737655631298570),(544,1585329197751664719),(548,66499000698578074529357971),(549,119860459298954),(550,119860593516682),(557,153824247165813226898073070772647151149090),(564,1085489020191482032),(565,596757225119548087985425981574),(576,309517351944682982885281710094),(616,76171255940832136789590160),(617,8043618117555973234715),(619,57491443542417847953778846112267059206),(622,1522279351851835410),(628,309512818472836928721450778650),(629,1089990970819895442),(632,1035941177415950490),(633,4169450593402942357552),(635,8855486620551492485288),(636,4612122915974116933661),(638,32342160285471891861512206),(648,111527207249060129654824974),(656,15503843475),(660,190767348006926),(662,8154447283261118398606),(664,133055739748507),(666,73148535320212317756588170),(677,123314123386407213708361757),(682,2515266406971510306941989988876316),(683,623994626103886146435678953666),(684,981871590654828571),(687,8412710713539151020189),(688,72846303590546747498700860),(690,264946977058590268120166260767),(692,4169446099150976016463),(694,9335079443521531822237),(695,2744641),(698,3023201),(708,194621209362531),(709,132505111306409),(710,1982691),(711,86447051553017398089875535),(715,124806650757288),(727,128108608643282),(729,8892366577557721956520),(732,127558852329543),(737,1621353597059530792),(739,86446682316374402262327318),(746,1080992019110232232),(757,2535581007851665260734022372622370),(758,37782510941183410327478320),(760,13429734148749316948012),(761,307042076882487431396084695084),(762,13429788193594314162220),(766,1720467),(767,1990837),(768,138554573168812),(769,131957301805228),(770,138554371711148),(783,8892393620597372199057),(805,526983834202693650),(806,1675407238955171892),(810,1094498968560877749),(814,1135041812513849524),(816,26106282086),(839,134706416558269),(841,14351864145614343323654),(842,309519165923766788923356061713),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,111225787599529899735777297),(849,19948530510337430280814598),(850,91583731605979254606708750),(851,3547451),(852,15571050708),(854,3318025),(855,3318029),(856,3350797),(858,3481873),(859,13614057440757258764296),(860,3547409),(861,14499591230488700059682),(862,3186967),(863,1765424249612419078),(865,3449113),(866,3547417),(868,3416349),(869,12765583798204147130397),(870,1089973375546343570),(871,3023135),(875,3514655),(876,238054401105934),(877,14647165183078376472610),(878,1171591),(879,14499591248083033849922),(880,26844479590),(881,26307608678),(882,16980533432),(883,3186983),(886,3350823),(887,3186987),(889,3350827),(890,2398346971951317467174),(892,62871780463815627174445190),(894,34155991687194967395319822),(895,13960339591),(896,34458075442046894512341010),(898,9298140884736309698590),(899,229),(901,3383611),(902,309519165923712734181814820878),(904,3121467),(905,2515266397298923014271456770277404),(906,3350845),(907,80273610948675),(913,4169432579004432842800),(914,3187015),(915,2028448957264014187361744988487686),(916,27112915046),(917,14647165200672710262850),(918,27381350502),(919,14942313105852063088706),(920,15052993570294320398402),(921,3219811),(922,3285319),(923,252561531298705554139634548742),(924,1085495614979235974),(925,3219787),(926,3023183),(928,3481935),(929,127558852591791),(932,34458075586179676921987090),(933,309519165923712745178675937294),(934,12349259815),(937,30226429389155004641198104),(939,2842945),(940,3394610782212584628246),(942,3514715),(944,1630361895557636173),(945,80273610948709),(949,13577312604388663763017),(950,3252597),(952,711649014735487006),(953,3383655),(956,15503655065),(958,3023211),(959,3416427),(960,3481963),(966,1035908187906162790),(969,4169450606599229603919),(970,1089951383434608754),(973,3416435),(974,1080944184179867760),(975,35365286459720864111280180),(976,584376614251204040031361687691),(977,702641815480746012),(978,80273610948714),(979,1884387),(981,37781108803954885181751310),(982,1067478468093370536),(983,1950108670390165526),(984,16376283315),(985,16309305557),(987,3416445),(988,2951834876848101343246),(990,12802715962836689313818),(992,3383659),(996,1418702609883955260),(1006,3948040131521341423695),(1015,684627416971264024),(1032,97866602373255),(1033,139103322202320),(1037,4612203982417885093917),(1041,8080606261020428746886),(1048,1441187618846343197),(1049,106115422879917),(1064,1040453024588890319),(1066,837749804301860922),(1068,864771402066083904),(1069,2914918868503522131982),(1070,264943046905883796468719206431),(1072,927821796849270862),(1074,981864992377716826),(1076,1008886590141939808),(1077,119860660609174),(1078,64080595611984007657504902),(1080,1135039612819472587),(1082,1135039612819472588),(1084,1292583126337929242),(1086,14020088509201847386163),(1088,1135006073687965820),(1089,1026942225236975816),(1092,4169450602750334599185),(1094,4169432588352093806640),(1095,16376455337),(1096,114856808282398596600119356),(1097,4169432588351825379376),(1098,133604555956371),(1099,12765561280206010277917),(1100,8412728728488221728962),(1102,1562782060006162458),(1134,123617277192009961460531234),(1135,4612172457219889520669),(1149,12802333154119516373015),(1179,1026919682631073959),(1190,16309248198),(1191,8264925050529462878257),(1192,13429788191944845393964),(1193,864786795631353905),(1194,12322934001327489499206),(1195,113813011112078),(1196,3383583),(1197,2629919),(1198,1558330689396105298),(1199,157784281153584),(1200,1288079525166702614),(1201,932357836364963985),(1202,3547457),(1203,184172560187440),(1204,157784281120816),(1205,8264979067335235330075),(1206,3383599),(1207,8486484160886587252763),(1208,309519165554827392302383767566),(1209,34155733486838173420216342),(1210,34155733468823774910734358),(1211,3579064711049407315982),(1212,8855473062466563088465),(1213,8855148803293056737310),(1214,1589797059895279630),(1215,3200310760734831579685125968665060945470816290),(1216,8966153550553152667782),(1217,3579064711049407315990),(1218,15791088502777636675610),(1219,139104328925397),(1220,103915594293390),(1221,8412670175645416308881),(1222,68916594069877852527411339),(1223,3547423),(1224,132506252443855),(1225,1441214007528063023),(1226,8855419025868775497821),(1227,2482463),(1228,8855139778499468304443),(1229,37783101309056311880015901),(1230,1585329197751664657),(1231,1288079525166702606),(1232,11142315338119512449038),(1233,282282671486287056044932063263),(1234,981898531575742554),(1235,10671571086),(1237,109962371203209),(1238,14027399318),(1239,72846267160992591470190726),(1240,8929151952371149299727),(1241,2398346977998698528794),(1242,4611978784842518511658),(1243,4169256925423617753102),(1244,1771099121151404851214),(1245,132506990731440),(1246,127558852821167),(1247,8338793074024669249582),(1248,2398346971950243561486),(1249,119860660609139),(1250,3121505),(1251,4612172460518827057181),(1252,15369625702),(1253,3514721),(1254,2892097),(1255,176478126571600),(1256,29319845686888028321480733),(1257,3514703),(1258,24181431311148993462222862),(1259,31738103154494604124217358),(1260,3121439),(1261,157786428899408),(1262,3121473),(1263,235859270705244),(1264,3579082729848245289008),(1265,3383643),(1266,2892123),(1267,2842939),(1268,3416379),(1269,2580767),(1270,3121499),(1271,1134987379708313724),(1272,127007553347786),(1273,9335079445721964413122),(1274,76473561164692741804105885),(1275,127005338452110),(1276,3481903),(1277,11585302958295141015578),(1278,1035929630799093894),(1279,3547439),(1280,68915892971990466314748043),(1281,127005539819670),(1282,1794195),(1283,30225248653401504820248600),(1284,11946631318),(1285,932341891634380959),(1286,14315123807345938333762),(1287,8855301946026721869968),(1288,82473171107974),(1289,842260551895662682),(1290,788217356300238987),(1291,842269348257251467),(1292,1597590),(1293,1860030631871299598),(1294,1445699466153213966),(1295,3579064711052628901902),(1296,932341340804694166),(1297,1085473625686343855),(1298,2398346971951317434382),(1299,3383631),(1300,34155733468823776722804767),(1301,3416411),(1302,1139543211976966328),(1303,1135035207524417638),(1304,127007553347726),(1305,16980533480),(1306,2744607),(1307,2951834874649078087697),(1308,1134992872366907451),(1309,8486340029205837258813),(1310,8929061886975671803965),(1311,1657452763560935472),(1312,15503745190),(1313,2398328957551734079502),(1314,8265123215508995563547),(1315,842269899086741643),(1316,932347939015483531),(1317,9334975834338937225364),(1318,12550865043),(1319,14295416979),(1320,134702658117778),(1321,106114617516174),(1322,8486340030308973068315),(1323,1876152),(1324,7158178974896506658975),(1325,3481969),(1326,1914091971019407408),(1327,1135030266030686301),(1328,94905289007684416478355482),(1329,1441187618644942865),(1330,2398328957552807952398),(1331,34156139382775536758947882),(1332,7084382987553988771984),(1333,4612208495362153349176),(1334,138554371571884),(1335,2398346977999235465242),(1336,8892357587952331268290),(1337,2089335797133173826439968242941962),(1338,2170465435547780508135207559380998),(1339,11142315338119445266446),(1340,2398346971951317467150),(1341,8265127720761850642528),(1342,133606837903573),(1343,837765749099577482),(1344,932332544376094859),(1345,128103306305670),(1346,1080969473349263407),(1347,76171218835662161023672476),(1348,8892357580805304344770),(1349,96218677321870),(1350,109411771653779054783848495),(1351,116009685147786),(1352,1080959577744744497),(1353,1080943079768596527),(1354,14020088508102268911676),(1355,13893181590),(1356,8412728721340859244694),(1357,13577366650333239574576),(1358,127007486197902),(1359,8412670174545703395522),(1360,8412728729038447247554),(1361,123709756711120),(1362,7084252354570109820987),(1363,936862535503962271),(1364,132505044336841),(1365,7084387452663326171179),(1366,13892763783),(1367,1135040162575450324),(1368,1507433),(1369,860217),(1370,1099010265910640840),(1371,113812541137055),(1372,1085491219147604166),(1373,1035925782508257414),(1374,138554707345620),(1375,133603213492374),(1376,1950091627960090650),(1377,16309248150),(1378,1999017),(1380,309514329630174494103362068497),(1381,101167217713299),(1382,3394610777814538117142),(1383,2213875024314985824270),(1384,4612208486566060326968),(1385,127007620407462),(1386,1292566082363932698),(1387,1441220604597829661),(1388,1080987619922919581),(1389,13356005721448725102666),(1391,9298244508218461757648),(1392,1288061931101593622),(1393,72542412014223955658661931),(1394,12765709902292852490266),(1395,114363102093451),(1396,3579082731499056414746),(1397,76171218993302443176591554),(1398,3579064711052628934726),(1399,13577312604388730871887),(1400,132506655146153),(1401,1035925232752582790),(1402,109412398870107956040917039),(1403,1441187618846277661),(1404,134156593766609),(1406,1589853137203224590),(1407,1720455),(1408,113812741693515),(1409,37783101295536166142435376),(1410,34156139369260888311283782),(1411,1035943376842195138),(1412,1585329197751697487),(1413,111225344855148633803726895),(1414,14295695541),(1415,1035929081311772840),(1416,190771777732688),(1417,4169432588352093814832),(1418,37783101309060161311834191),(1419,37782510941179012280967216),(1420,15906644173),(1421,1085495067303846033),(1422,97318121816214),(1423,86446239720610822038478870),(1424,596756015787895603983505809547),(1425,127008761127081),(1426,15503999145),(1427,37783212016548400826384464),(1428,16376537319),(1429,94904624852840169098043423),(1430,15503450247),(1431,1080992019110232231),(1432,72846303590546747498700859),(1433,157240296464398),(1434,12765561280205473407007),(1435,12765709898993713274909),(1436,2974049),(1437,3579082724901046706193),(1438,15503868111),(1439,131957301805227),(1440,132506990731472),(1441,1288072926217846801),(1442,37782916774043986845720624),(1443,1999041),(1444,133606166667471),(1445,37782879876059934434238478),(1446,9039931532844889342146),(1447,6788964831208191524912),(1448,1292601816894627888),(1449,111225787599529900205940815),(1450,1999001),(1451,2951834876848101343249),(1452,981886983818403975),(1453,4169319985712931749905),(1454,1945599024791339022),(1455,133603012108435),(1456,1878069771875614780),(1457,9298244507668705943760),(1458,1441220604597829685),(1459,4612208486017445355549),(1460,1292601820317450300),(1461,132505111232621),(1462,932325396946477102),(1463,8929260079450714431662),(1464,60147454136610015368790030),(1465,157784281153592),(1466,2398346976348290105366),(1467,34156139369251542462447686),(1468,14094033031),(1469,9335156008563756302530),(1470,581655),(1471,7158129430352400441490),(1472,55613945302461322262609951),(1473,277331515939597768003812868140),(1474,11843372707404541722672),(1475,127006881423459),(1476,1878069771875745852),(1477,13577366650333239771216),(1478,1228883),(1479,1507445),(1480,14020966716625669070907),(1481,1441220604597854256),(1482,1044962122311286969),(1483,7383693401798483610300883088785451),(1484,1581173),(1485,134705678295247),(1486,127558852821031),(1487,869297544769175725),(1488,14020088509751939129436),(1490,133055538430150),(1491,132506655146185),(1492,15503999177),(1493,132506990485680),(1494,15503999111),(1495,1622169),(1496,1504253408134668358),(1497,8296332496021207130562548075782162),(1498,31738066224962816010682402),(1499,116558702780552),(1500,127008761258150),(1501,29319808829428677921341469),(1502,15503376519),(1503,3579082725447916797974),(1504,101165741334675),(1505,127558852821063),(1506,792729752825897095),(1507,133055538405577),(1508,133056410894537),(1509,133603213639846),(1510,175934276116540),(1511,9298249009617991966919),(1512,34156139261164601313984526),(1513,12953551024),(1515,1089998115900219527),(1516,15503794326),(1517,12323141198251194712143),(1518,8892357580805304238225),(1519,1445681871819456526),(1520,1892487),(1521,1135040162575450333),(1522,9298249016766092837085),(1523,138554707419337),(1524,123615100291544634567647238),(1525,623994928667391433024531185832),(1526,16980443317),(1527,1072082975572320985181528924174),(1528,4462605538603796465946735408185484),(1529,1441220604597854264),(1530,12323370859288645460042),(1531,102815478497427),(1532,2072757),(1533,1135041812513849533),(1534,16980443349),(1535,1900713),(1536,1892521),(1537,7084346957107501006992),(1538,14020966716625669070901),(1539,15101173963),(1540,85222285762590),(1541,76171255940843683138142408),(1542,133055538389193),(1543,114363102224523),(1544,68915671633582329186009230),(1545,123616834470152191827386402),(1546,34458075464564892649193490),(1547,1990803),(1548,117269494144196338226946082),(1549,4611978784841981575194),(1550,103970904385645182523203591),(1551,16308682899),(1552,122407096840658888262115334),(1553,8412728729037172129949),(1554,8412728721890346549405),(1555,1441187618846318617),(1556,122105197422654854925770786),(1557,309514329630133965006056054801),(1558,1085463729074946190),(1559,932356186829086859),(1560,34458075581661781965504552),(1561,1044962122311000233),(1562,8043712772873949134986),(1563,94905289007702009469853725),(1564,708174850526816272957429399599),(1565,15570739350),(1566,1657454962584191024),(1567,108864671637642),(1568,8265082710607321956496),(1569,873796744135131270),(1570,837765749099683982),(1571,16616688737389691836617105506075492358),(1572,37783101309046965024546833),(1573,127005942472854),(1574,7158124910807975280774),(1575,13892837511),(1576,32340979549718945017839630),(1577,1008859097048932395),(1578,1008926719497068587),(1579,801736951073947678),(1580,127008761307302),(1581,73148498426724169733521542),(1582,309519165923789295375412863002),(1583,8855274904080005603375),(1584,11031603344631304355874),(1585,15503843478),(1586,936862535705018507),(1587,1085473625619234989),(1588,127558852665510),(1589,15638012054),(1590,73148498426724169733521551),(1591,127008760782983),(1592,12013715603),(1593,873799493921005706),(1594,132506655146150),(1595,1085492869622997168),(1596,14832804024),(1597,132506990543049),(1598,927828394320977935),(1599,13577312602188029493265),(1600,7600896314770914394139),(1601,8855274911783164182555),(1602,12322934001327489499150),(1603,7600923311624432263215),(1604,7600923336362504347663),(1605,8929021365024385925136),(1606,1089970077414260850),(1607,8412584591307564245127),(1608,73147133340642768407642226),(1609,564559297937638673671957897362),(1610,57128607958316401283940490),(1611,837768498281513018),(1612,1562793056464879630),(1613,8412526042313250930856),(1614,810742502202261534),(1616,864790096045736000),(1617,7084337941660231131200),(1618,1135039612819210412),(1619,7084391984856363483200),(1620,101716571013289),(1621,1080977169931051089),(1622,711637468185468958),(1623,1085484071449370769),(1624,76171255850760693729411226),(1625,8265123232005697019962),(1626,13023838208638473871374),(1627,12322906976431257542726),(1628,12322906976431257542670),(1629,11208409223),(1630,96217939001479),(1631,87420973432966),(1632,11946811527),(1633,1026934528185385107),(1634,87420973490319),(1635,109412078534791),(1636,87421510402183),(1637,510083890325488161882828259462),(1638,1089973376754548886),(1639,2957607),(1640,1625855543258439686),(1641,7195099482442733838508),(1642,1135028616763613340),(1643,1040455770549117063),(1644,6457072074813548388382),(1645,1044962120163614886),(1646,8412728724089973784721),(1647,96768768532615),(1648,8892141388779454971934),(1649,76171255940843680185090215),(1650,1008923428546789520),(1651,8892141388778314014750),(1652,1139516821147680944),(1653,76171255940843680185082023),(1654,1974441),(1655,8892357587952868163778),(1656,1139543208419901470),(1658,126454441336862),(1659,8043492043707663343646),(1660,12765628834750780792858),(1661,12322861933837510909966),(1662,74055119180119577168830658),(1663,73148498570860252624437448),(1664,8043694749126906568850),(1665,1013423729169260689),(1666,11208310919),(1667,1900737),(1668,12765561280206010277919),(1669,134704335896755),(1670,70428415436174596618125454),(1671,15680241426590918377489),(1672,1080981022584717456),(1673,8855450586257318068368),(1674,623994928667400459467789811856),(1675,1134975281925840971),(1676,134702523916454),(1677,1103497919666258070),(1678,102815545680027),(1679,1049465171109068994),(1680,1139516820946280621),(1681,96768768655499),(1682,1089973376754548902),(1683,8892344068353730928655),(1684,1089975026021990566),(1685,102815008669830),(1686,138554639777961),(1687,14094508216),(1688,27808651491857247890653210),(1689,8412634141899722522805),(1690,4624946526731039330177480918401192),(1691,132506990534857),(1692,8929061897423448850567),(1693,4612208486566060294173),(1694,18112759891526742782501747786997104674),(1695,76472970675214403706912936),(1696,9298086833846011830353),(1697,1067455378080784550),(1698,116010960486579),(1700,601696894136758918143689146432),(1701,8929093430319905046642),(1702,73148498426729669305155752),(1703,599232499222458924788706820264),(1704,16175112368),(1705,73148498570856949995421830),(1706,12349202567),(1707,11843372707404541820988),(1708,37783101309056312685486140),(1709,1013415479945461788),(1710,133601804148883),(1711,73449327879534231757643840),(1712,13356005721448725102634),(1713,7158129430351393734795),(1714,869281595943796752),(1715,8855450582408893153424),(1716,7158165459148681134218),(1717,7158124917955404873866),(1718,127556033904821),(1719,8265069165717538734161),(1720,37783101309046414865981457),(1721,8486484144393913065499),(1722,4624869764775942602002249773301894),(1723,8412584591307564245134),(1724,1597599),(1725,12765628834200420999194),(1726,13355924648408021327914),(1727,9298023757610624966720),(1728,8043492070650799120522),(1729,62266173752288553118916752),(1730,873801144060690566),(1731,72846488427326089177825432),(1732,62871780364736984255660168),(1733,68915893012529460567990440),(1734,132504104689837),(1735,12349489305),(1736,9039985566143269421200),(1737,8486204904174586142811),(1738,1026923531391565992),(1739,708167596529302829295919685654),(1740,8412526040113757872262),(1741,869297544769167533),(1742,1135041812513841332),(1743,8929151952371149840465),(1744,106115489980585),(1745,76171255940843683138216136),(1746,599232499923529776281020448914),(1747,16309248135),(1748,1012654900665982928595003260938),(1749,1085463728873414798),(1750,842272647530389658),(1751,8412584595155989176465),(1752,6936818042713054355603),(1753,109413756354695),(1754,8412557571908487667847),(1755,11585118260681968443421),(1756,127005942481071),(1757,111225787599529898527817745),(1758,14027399352),(1759,1135041810500378803),(1760,96218677100679),(1761,842272647530389643),(1762,846779546632274067),(1763,86871552278552),(1764,279805884750195533073965260814),(1765,12349489299),(1766,127005942497455),(1767,8523422685585539956886),(1768,16174817449),(1769,1135041812513587335),(1770,1013397337533513744),(1771,810742502202212376),(1772,304921914391015973691520382862811044503569),(1773,1026919682631098536),(1774,927840490828922958),(1775,16980517057),(1776,1035908187906162803),(1777,1089997563459879046),(1778,126458467868762),(1779,981870484633411611),(1780,10552519480646496935950),(1781,126456320385082),(1782,873799492578656390),(1783,101167150760104),(1784,8265123242997524987979),(1785,12322888955985366671374),(1786,15435980906),(1787,16242229354),(1788,32342160285471893740576790),(1789,96218407903275),(1790,1094501718279258287),(1791,1008905284121591904),(1792,1368199),(1793,711654509138894875),(1794,27505239328232134907518990),(1795,810742502202146832),(1796,1035926881885814886),(1797,32342123247851515010080785),(1798,12349489311),(1799,10551947470166701629457),(1800,133606300934345),(1801,12322780866295170981919),(1802,3367548648892260790728930442054176270729756678),(1803,1441214007528095791),(1804,197919140020263),(1805,12953469094),(1806,8265069139324829949967),(1807,2914801762269296582678),(1808,1288072927291629590),(1809,2398328957001978265617),(1811,1288055334031802385),(1812,122408351372412926619615298),(1813,747805852612901954708832616486),(1814,123315045737123898500644930),(1815,837770697841623155),(1816,91284746525813397331984424),(1817,13578388967448719925321),(1818,12766061180315008196639),(1819,50180425894263872336332128754988285986),(1820,157240296464410),(1821,5276061572045281288234),(1822,842269899086766219),(1823,1585335794821455952),(1824,932341891634380939),(1825,986402681496125579),(1826,1085487920612253835),(1827,117570471193471488694116358),(1828,134156593717432),(1829,9298244508218662715563),(1830,1085497267669303441),(1831,13577312602188029632529),(1832,96218677100593),(1833,34458075608697675394416658),(1834,73451135912689123716636866),(1835,16309035189),(1836,12987070839973862924305),(1837,29319808793399880902377501),(1838,14020088509750865256508),(1839,76473598080714281529761986),(1840,1360184397399375886),(1841,122406174417886809864421391),(1842,1292559484488859662),(1843,104576031414278396255363103),(1844,34458149445214115553935426),(1845,11585037196439035723823),(1846,6368958896100940945220405467365416),(1847,1040438178899951791),(1848,747785909949320968928634470447),(1849,1585335794821455960),(1850,837766299459616934),(1851,5111707024243891920169907224182831),(1852,15503794329),(1853,12685058214),(1854,10551947481162623344671),(1855,1089973376754507945),(1856,13577312604388663779376),(1857,11142306355109513519118),(1858,11142189240628413808657),(1859,1734183115005848895502),(1860,1771099121151404851217),(1861,2398288419657529606161),(1862,96768164479022),(1863,2398346971401225904142),(1864,1010189298781407367250458460177),(1865,932341341543014539),(1866,2398346971400487747601),(1867,7600761188634916823101),(1868,1026937276696379469),(1869,132506654843053),(1870,932341341542989959),(1871,1049431081818857606),(1872,1002758937318736161087940681743),(1873,1135041811104358579),(1874,133055739568312),(1875,132505044066449),(1876,788225053955334286),(1877,842269349196734606),(1878,127558851551271),(1879,16175128760),(1880,1000285777286411091199117246489),(1881,96218610016398),(1882,8892357563211104788625),(1883,2914878330610391531537),(1884,1089951383434608743),(1885,7600923328665922953231),(1886,133056343293982),(1887,34156139337732942140547119),(1888,747778050492341194612722188326),(1889,9298140877039728304144),(1890,8265136755452319170704),(1891,9298239962829606625341),(1892,8855419025868774957083),(1893,34155733486838174628380719),(1894,32342344752912628957028366),(1895,1950108668511100942),(1896,8043708243427744768027),(1897,1089998118584795305),(1898,11141300281),(1899,96725208078166536000757774),(1900,16980287672),(1901,32342123274879160088256529),(1902,1035941177416278155),(1903,737839769391406242160554893322),(1904,1135023666880774323),(1905,126456924520550),(1906,6973711525362110013470),(1907,1080977168656080974),(1908,599235522865317664702025842832),(1909,69823878671846889527640239),(1910,1080962878159519856),(1911,1135026959979126877),(1912,8043645193034236928064),(1913,1085495066498629805),(1914,1026919682966642856),(1915,1288061931101593614),(1916,133053457252442),(1918,34156102417216046910119953),(1919,708167596529302829302429630511),(1920,3579078221848289452046),(1921,1080966172666880043),(1922,5111761487559441564054505501360142),(1923,4543769838734523589023009973076015),(1924,7600896314764337471503),(1925,126036346428964465684217886),(1926,133056410804390),(1927,8855364976073895190575),(1928,1771099123350428139537),(1929,1288112510515535901),(1930,981883686357368922),(1931,106394327545113236149641304),(1932,133054732230734),(1933,133056343687246),(1935,126456723038272),(1936,133056343572544),(1937,864778550166159376),(1938,8117553796212875042955),(1939,1288055334031769617),(1940,9298239962829606887517),(1941,12953460905),(1942,46528334626506628647457288874960748550),(1943,1135039061318017102),(1944,1089975026156241062),(1945,114857251103380087652335676),(1946,32342160285471891861487630),(1947,828761299496566952),(1948,708163969013848120570935500822),(1949,76169447916702588443394204),(1950,132502896582795),(1951,8486371572000918749358),(1953,16308961427),(1954,16175128769),(1955,1044951124510441651),(1956,138554639917225),(1957,9298140900131283918875),(1958,1085481873164558512),(1959,8117414155483744403483),(1961,101715027345545),(1962,72845455256518530608226440),(1963,8929151952371149709393),(1964,12953559221),(1965,12953493680),(1966,128108608151702),(1967,86447051521488347440865294),(1968,1135009369000632363),(1969,73148498539327906729279638),(1970,8929260061855977750662),(1971,8929093427570656280742),(1972,1103514965116666063),(1973,131956831314032),(1974,133057014972528),(1975,76170923687756981402411164),(1976,76171255940843680319340724),(1977,37222603098597377640259602120770150536),(1978,1581161),(1979,1035930730310557830),(1980,1089987120783999126),(1981,7637740263871517638790),(1982,1035937327380496551),(1983,6899798441129537486876),(1984,120407194820742),(1985,96217939001483),(1986,12550717587),(1987,279805581670185881383974608910),(1988,1035923581874257971),(1989,932341340804694163),(1990,74054823978158554413744268),(1991,1085463728873414795),(1992,72846193157824270782759051),(1993,113810125045899),(1994,132502896591017),(1995,72846193333483350095642766),(1996,73148498539320759098196102),(1997,72846193301955953345216706),(1998,120408268652679),(1999,11585361481450796834863),(2000,932347389192257671),(2001,102815478538390),(2003,936862535571259531),(2004,8966198610192550764744),(2005,4462655056206179551408873255616652),(2006,16309198998),(2007,73450656270311162935525526),(2008,13960339651),(2009,195),(2010,16175112400),(2011,1040445326396309638),(2012,13577312604388730609711),(2014,4462672394016633341968360865579150),(2015,4169432579004432842769),(2017,16308756627),(2019,1044903839201239100),(2021,1094498969097773234),(2022,8855279415932480438384),(2023,1080985420899672264),(2024,8043712773423704948874),(2025,14094573769),(2026,1080980472493310064),(2027,4169432579004432842799),(2030,8855301943827094438029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574784,get4 s2574784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x325a1e2c49b0fb9 0x347c27f85ff195e 0x123456f8b630ba2 0xf143e688ad0fba) (w 0x22a445388a51162 0x69c0cc86770a72 0x15a445943c58cde 0x229c45288b1078a)) (q (w 0x14e40d381991152 0x1d5c67c41998cee 0x56c1c28d30834f 0xdfc44843c5886e) (w 0x399c4254569917e 0xb1c07445719222 0x6667d981988ae7 0x3ada3d4c2530789))) (q (q (w 0x3ada448c25306fe 0x32d42bf48ad84a6 0x26a624d80911257 0x39da563c6531651) (w 0xd6c6a087e70562 0x1c644ac8e7c95bb 0x276c5a14afb81d2 0x11942344b638936)) (q (w 0x59444e8d0888d3 0x2e8e1598b92913b 0x176c5a983f9170d 0x289c3e08a5b196e) (w 0x179424c87b50f76 0x1f7a3ddc437152a 0xd446c74b87857e 0x327e3838ab497ab)))) (q (q (q (w 0x27b654a89ed19f1 0x212a65ac9cb1611 0x2740744cad995a 0x1c642d18a1a99e7) (w 0x2cd65888b349437 0x247a6a0ccc101d1 0x12644884205840a 0x37643ec4d4791ea)) (q (w 0x15c44a04dd98396 0x389621b8ada8ae3 0x399e4838e7d1081 0x4e40c48edd0a25) (w 0xdf44c24e7789e2 0x56c1be8d309dbb 0x23d4365881c9df7 0x20f424c884a9e3b))) (q (q (w 0x2dce5b98ae09e83 0x24124ccc9991195 0x127434a4e979d2e 0x3d464ee8e168d2b) (w 0x22cc41a8efd0f99 0x3bf645288b1102a 0x25044258ec90901 0x3e9677386808903)) (q (w 0x306259dc4371675 0x88c5e24fbb980a 0xb6416f8c968447 0x144c26a8b70978b) (w 0x12644a04b718a1e 0x32d665a87829f83 0x241447f8ee70bb9 0x11dc21b8fc09f8b))))) (q (q (q (q (w 0x38944254fc188f2 0x248a7e4c84f1092 0x3d4454a4fd9840a 0x3f6e13081ea9ea3) (w 0x264a7efc4ff160d 0x31f41484fe18e32 0x3e1e24e8f869fc7 0x2bf27f2c505193d)) (q (w 0x12644b98b09023a 0x205c27e88c895fb 0x23c15f8a4289fb 0x1c76361871c9fcf) (w 0x20f267bccf71091 0x148a7f4c8bd1486 0x1b9264cc4371932 0x3f7c67f4bcd979a))) (q (q (w 0x308a7f5c199160e 0x4cc0f54fed9792 0x29ba7f7c3391982 0x312c19c833b05da) (w 0xcc6e04a6f8442 0x3fc634486649b83 0x2f947f5caa11fd5 0x23bc499858517ce)) (q (w 0x1a441d38c8c9fe7 0x23bc5628af913ea 0x3fd615080e8958b 0x2c327fbc0890122) (w 0xbdc79b435386a6 0x36ce01e8db29ff3 0x22ba7fdc0a303ad 0x2c3a7fec825070a)))) (q (q (q (w 0x16122d9c5b31a9e 0xc6c6a64d4f9542 0xd347a28b47161e 0x3a9675285849fff) (w 0x346e1a68d1b168d 0x3ecc67784690aed 0x400604781a28aef 0x183c30682771769)) (q (w 0x401677c88b4a007 0x23bc2c68c3f18b1 0x2802803c447080e 0x1b747db500986a6) (w 0x4036338894aa017 0x15042a8900f9226 0x404e1c68684a023 0x252a80ac25b0515))) (q (q (w 0x2df423b50178ce6 0x3abc1908d9c96fb 0x15747f650199652 0x406e47789331fdb) (w 0x407628b85190e61 0x252c80fc6731169 0x408e3388912a043 0x40962a881b31055)) (q (w 0x409e21b825313a9 0x367c24c81c11241 0x3ab423b50299206 0x3ab64b68a270526) (w 0x19b480c858d1729 0x17e45a04b958b8a 0x33b432b8c8d14e2 0x17145ca8bed1652)))))) (q (q (q (q (q (w 0x27ca815c8ef1266 0x17e4499858518f6 0x23bc5168347191a 0x39dc0eb502d99da) (w 0x19c42718ac50ce6 0x29c42c18b070cae 0x40b425c84cb098a 0x24cc6ef8a2d06a2)) (q (w 0x2fca516d02b11de 0x177a562c99f12b6 0x19fc1c382bb04ae 0xeec1df8a630876) (w 0x1cfc4b28a2b0efe 0x10dc64c84750e8a 0x24c44a1808f158a 0x39dc68e8fa284af))) (q (q (w 0x213409c81b709e2 0xd1c646826904ae 0x2d1c33488cd0676 0x137c27185011226) (w 0x2c1c48187e509aa 0x123425c84cb14e2 0x252c67688ef1266 0x95e8158a2d17ce)) (q (w 0x220c27f8aa716dd 0x3b3a15dc1390a1e 0x2cdc243875f0112 0x3ffa553c4d51106) (w 0x3fec59bcced06ae 0x149c2178487016a 0x67c3ca86d11456 0x143c08e8133025a)))) (q (q (q (w 0xaec4268157154e 0x14e4550882b1226 0x3fcc2c28c250dfe 0x28b44a58be704ae) (w 0x95e47789332056 0x140410182490235 0x143c334866d0baa 0x4b41a88011152e)) (q (w 0x46e36e81d7017e 0x293c60685671815 0x161450281331986 0x24cc05184bb0f2a) (w 0x3d9a15dc6dd04ae 0x17545978a2d8486 0x1972553cd07069a 0xfbc2598c0d1026))) (q (q (w 0x46c5a38d91154e 0x302c34485848237 0x30341f984ad156a 0x1e5450281331986) (w 0x24cc15d811b016a 0x2d1a08dc6dd04ae 0x27c40eb81870a02 0x144c03580a3025a)) (q (w 0x46c2038b3d2016 0x75a08dc8ef1266 0x4b425d8f69168e 0x2a746318489200e) (w 0x13da15dc11b080e 0xd346838ce3145a 0x1434096847b03ae 0x261c32d85010a1e))))) (q (q (q (q (w 0x24cc2598187156a 0x28b615d825711de 0x23bc49989f31b45 0x10042968c0c954f) (w 0x28b2296c585154e 0x46c15d852d0976 0x2d4445a411b84ae 0xaee0a78175033e)) (q (w 0x17042df833d0bd5 0x1c64307860d077e 0x14b636a895914b6 0x1cc74982831919) (w 0x2340748a4904c2 0x14b44b081a3116a 0x1e5479289130576 0x474099847f08f6))) (q (q (w 0x252c6e9850f0a1a 0x13b44c3865b0a02 0x12cc0c38583156a 0x23b44778933091a) (w 0xafc0e4880b10f6 0x7343f281cf119a 0xaee49e8257128e 0x1614612855d1819)) (q (w 0x1c8a23dc8ef1266 0x19a4332833b0b7a 0xaec59e85010967 0xafc23d848d030e) (w 0x73c0e688cd0fca 0x251c47789330236 0x3a208dc84d04ae 0xcec15382bb9cde)))) (q (q (q (w 0xa9c15a82ba88f7 0x14b633c88b48577 0xef470b847b0775 0x8b41858a0688f7) (w 0xa4c1de83bf04ee 0x296c4fc87190c16 0x17ae15986d512b2 0xc2c1c4833f0d3d)) (q (w 0xba21c4c9c11486 0x1a741fc885b00ba 0x48408f851302a6 0x17604e8389023a) (w 0x2a842de85eb1871 0x39e41a881d30cda 0x406c415805d1016 0x23b449888ef1266))) (q (q (w 0x46c481809d10f6 0x1cb412b89470566 0x5321c4c84d0b3e 0x12468885b10632) (w 0xd440e9866d0a26 0x1744058e79025a 0x21ec47689311056 0x251c159811b1206)) (q (w 0x2f842cf872d04ae 0xe242c2884d1802 0x38c413683bc8093 0xcfc4b289ff0d3e) (w 0x393c3918799067a 0x2eca0e9c6ed0566 0x47c513851307f2 0xefc7118719023a))))))) (q (q (q (q (q (q (w 0x74c2de866d0676 0x7240e6880b0fca 0xe242c2848d0092 0x23b449882b30e5a) (w 0x213412b894710f6 0x1262cf811b1206 0x40020e9c58d1379 0x263c6258319823a)) (q (w 0x393c39187990676 0x1f946cf81d30b7a 0x240c4268257128e 0xe2602480e90236) (w 0x4cc1628d9514a1 0x312c73786690662 0x31c22f5cc010442 0x1e547f78a078266))) (q (q (w 0x28b64778d23053e 0x17ac16283471919 0x300451682a70712 0x884477893317c2) (w 0x19a2024c04901d2 0x1b521c4c3471a32 0x199c0d185bd1a1e 0xa9c645831b011e)) (q (w 0x39bc6928e1b023a 0x24cc77582211896 0x17ae466834d11de 0x8344c78319066d) (w 0x27463f86fd0f32 0xaec333cf750633 0x7543f28d9f11de 0x240c1a685eb1136)))) (q (q (q (w 0x233412b89470236 0x1752024c84d0092 0x2fec6de839703ca 0x2d1c683834d1d4a) (w 0x10a4297858483cb 0x95c0f28da10baa 0xd3408384eb1a0e 0xc620f2cb470a02)) (q (w 0x75415387e51b3e 0x213412b894717a6 0x226c2de834d1206 0x46c6838d1f03ca) (w 0x1f9218cc04911de 0x3a940ea848d1b92 0x79444d809d0632 0xd3468385bd1a3e))) (q (q (w 0x213412b894711de 0x12449e811b1206 0x19643398d2483cb 0x24cc6de8c0b165e) (w 0x2e9218cc66d0cd2 0x2a9c1cbc4250a5e 0x347c28083190b0a 0x95c47786690cda)) (q (w 0x347a2f5c0490236 0xfbc08d88ef072e 0xe5e12b8049154e 0xe5c332868917c5) (w 0x4747f343979266 0x131e26389ad0fca 0xafc1df8a1b0e45 0x140466e87e5011e))))) (q (q (q (q (w 0x12342638b07156a 0x17ac19d83970b0a 0x12449e81e5119a 0x24cc426811b1206) (w 0x12612b894711de 0xf427581810d99 0x61c278840d020a 0x24cc4d68ab50a02)) (q (w 0x143c289825711de 0x259a08dc0490272 0x19b415f8bdb0676 0x23343f28d9f1206) (w 0x70c0e08a9718d6 0x46c2c28aa70a62 0x95c4a381390a1e 0x3b54391411b8092))) (q (q (w 0x28720f2c5bd0b62 0xcec44d83bf1362 0xafc0f2866d03a6 0x240c81488cd0fca) (w 0xfe420381c30382 0x95c4a381390a26 0x1c8a024c11b0092 0x1bf208dc2bf0676)) (q (w 0x312c106889b1362 0x1f9415f811b066e 0x26c4149411b9b3e 0x74e10682211136) (w 0x240c4d885b908ed 0x296c72785bd03a6 0x1c6438f896d144e 0x1f9415f8d9f1206)))) (q (q (q (w 0x95e2c685ba83cb 0x2a721cbc6d71309 0x28c24444c7888e 0x17ae5be81a28a63) (w 0x240a4b3c959144e 0x286e044809d1462 0xd4412282891919 0x144c2808669068e)) (q (w 0x402459b42898a1e 0x4cc54187951ee6 0xa2409c812d0276 0x124477893307ee) (w 0x17442e785c50c36 0xc6c5ea42898c3a 0xd1c1c486691356 0x17ec0708c8d143b))) (q (q (w 0x173c30d828908da 0x76a144c61d0ba2 0xbd46e5446d8336 0x2846e581e89463) (w 0xe2433487390636 0x310c5874aa7868e 0x2c1c28780af0146 0x2ad636e86691b3a)) (q (w 0x11b2527c133149d 0x3f7c68f850306a2 0x33143ca80a300ce 0xa1c5e98ab5149e) (w 0x2a9c646843d0bf2 0x174414480d50dba 0x186c30e85c50b9e 0x2332236c04911de)))))) (q (q (q (q (q (w 0x12449081d10566 0x1a2c344819a954f 0x3c043328aaf1056 0x244c635810501f6) (w 0x2814527840d0a1e 0x88461f84990266 0x28b442689030f2a 0x1b7405580af0142)) (q (w 0x23bc499808901aa 0x38206ac0491242 0xd441228c8d04fa 0x4cc2878107068e) (w 0x9164778795187e 0x287413ec42d0cd9 0x18c64680e1068e 0xa8c700824504ba))) (q (q (w 0x251c06a8eb30542 0x2a9c07480d588da 0x76a122c46d128e 0x1d22216c0e10106) (w 0x4e4287446d89de 0x2b9c7c944ef89aa 0x287637f87950e93 0x1d942bf848d1eae)) (q (w 0x2484277852513c6 0x183a516c0c90092 0x1b54557ca5b1562 0x11743064ab5833e) (w 0x127c3b2878f0afe 0x9c0758122966f 0x2d460d182930342 0x140c33580470ba9)))) (q (q (q (w 0x240c20083f70a02 0x2d44046809d0fca 0x113c59b895912da 0x1af433083e50b3e) (w 0x143c28987510eaa 0x4f41a8812d0a36 0x23b449888ef1266 0x181c0248921109a)) (q (w 0x2ab609d8aac808f 0xcdc5a8cb2f0cd9 0x19cc6ce8c9e96df 0xa3455d82f31767) (w 0x10042878c63155a 0x213404e89030a26 0xa342878c631f32 0x213404e8903155a))) (q (q (w 0x1694581900c987f 0x127c039824b051e 0x28343968079088e 0x391c5f4882b1226) (w 0x23b44988ae112c2 0x1f9404b808910f6 0x53c04e8903011a 0x744466811d033e)) (q (w 0x3be264cc0491242 0x1e5c4e5857f0a7a 0x330e0248921093e 0x330c30685e71285) (w 0x330e0248921093e 0x2834349815f1df1 0x1e5464c88b51986 0x30fc08e8133033e))))) (q (q (q (q (w 0x23b4498895912da 0x24c04b860710f6 0x213404e8903155a 0x9dc558860a987f) (w 0xcec19e833f03f2 0x2cdc4c98e170e5e 0x23b449887190f1e 0x24840e888cd10f6)) (q (w 0x127c52e4c998092 0x1dd4506871f1c32 0x50402c8693077e 0x684148811f0242) (w 0x25b461f81a30526 0x11c4058c9912b2 0x233443d88ed1262 0x124490884d03a2))) (q (q (w 0x140474c83e4808f 0x19a428785cf0eaa 0xd44096866d0a36 0x173c5a64a5d827a) (w 0x15fa5a6c66d0cd2 0x330e29e852308a2 0x240c04e848f12cd 0x244c26f83f70802)) (q (w 0x1c844f189cb1986 0x2d3419d83bf0e32 0x23344778933089e 0x144c024892103a2) (w 0x1552687c50f09aa 0x100433e890300ba 0x744466887b17ce 0x1cc428980491242)))) (q (q (q (w 0x367e47689311a1e 0x31b26d0c09d08ed 0xfdc2218f970cf2 0x137c477828d1b3e) (w 0x244c50289330a1e 0x2345f7876e9b3f 0x39146cf87e50afe 0x24844898a050f2a)) (q (w 0x23bc0248a5d1016 0x1cbc394859f1266 0x213402389471a1e 0x367e55688ed1262) (w 0x1dbc4b28ed5077d 0x36f602489210afe 0x1a44280866308d5 0xd1c64685f90752))) (q (q (w 0x14fc415894b066e 0x367c6de85390a82 0x240c55682270802 0x23341468a271b42) (w 0x33b4024892103a2 0x167c28983f90a1e 0x251c687872f0e52 0x23b4498884d008e)) (q (w 0x19641348c8c88d7 0x2374334869f1296 0xef419d833d067e 0x367e43d8931077e) (w 0x198c6ce85f90c2d 0x19c461c4dbd891a 0x20ac02e84ab0192 0x24c447785f913ea)))))))) (q (q (q (q (q (q (q (w 0x1c644ac887b11da 0x23344268ced1b3e 0x173c024892103a2 0x1a4a02ec9470cca) (w 0xa4408f812104aa 0xa4261cc08d1c46 0x12ac04e84790bae 0x252c18985f11872)) (q (w 0x32341348dbd00ba 0x3df419b833b068e 0x289c23587b70af6 0x367c38c871b12da) (w 0x1e2439487470b3e 0x1cbc50686df0e62 0x143c28983f91a1e 0x21340e888cd10f6))) (q (q (w 0x29744058ced1242 0x1241468047128e 0x24cc477893111da 0x240c25e828880bb) (w 0x1f94044809d05b2 0xd1c7118a43191a 0x24840e888cd0676 0x3232235c11d0092)) (q (w 0x111416c83f70cb6 0x240c25e84871ee6 0x23bc4998089013a 0xb647b944ab909a) (w 0x196c25e80a3191a 0x113c5a683f71a3e 0x256438c8d9f0e62 0x23bc49984ab0346)))) (q (q (q (w 0x74446688ed1262 0x33b40248921109a 0x173c3348eaf1016 0x367c74845f18cda) (w 0x256435a871901a2 0x388c0d181430daa 0x2a0c2f887e5011a 0x4cc3ca846b0cda)) (q (w 0x233402e811d0276 0x33b4490884d03a2 0x11c4a38a5d1016 0x23bc49888ed0092) (w 0x14f42bf40479266 0x367c28d405d891e 0x24c41f287310eaa 0xb1c52445f191da))) (q (q (w 0x374c3ca8d1f191a 0x2e4c45a8a4d0cb6 0x2d341fb86571296 0x19a42e785f1089e) (w 0xefc19d8eaf0cda 0x1a4a2f8c8ef1266 0xf945068755183a 0x250c489843b1986)) (q (w 0x21ec47689310cf2 0x135442680491242 0x1e5221dc11d0a1e 0x28144998aad1642) (w 0x87c5f3840c8e8f 0x19c429987470442 0x22d47bc899f1226 0x47428785130876))))) (q (q (q (q (w 0x21340d081a301d6 0x25644f189cb0877 0x3a42f887190e42 0x363c0ec4533808e) (w 0x186c02780db05da 0x26241d082871056 0x352c19188b5191a 0x2d1c51182d11296)) (q (w 0x14cc4668ddf069a 0x248443d88ed1262 0x11c074884d0092 0x14ce25480d0809f) (w 0x20ac1cd80832029 0x1cc47238153116a 0x18342f1845d141a 0x21ec47689310afe))) (q (q (w 0x20e16280491242 0x2bc7238eab1169 0x126424f8903141a 0x68429987e50106) (w 0x256452d86b51396 0x1c7c3908121027e 0x290c646880b0e32 0xcec1a38351077e)) (q (w 0x248443d88ed1262 0xc6c6ce40838092 0x237209fc3330a1e 0x17543364153867e) (w 0x1ca4244859f0802 0x127c481872f015e 0x23b4498848d0932 0x14ce0248921128e)))) (q (q (q (w 0x296c59b8d3d0c19 0x1b544ac833d067e 0x17c60d18a431382 0x17c40a08ab10e45) (w 0x248443d88ed1262 0x13c4a380830092 0x1d1e426804701d2 0x1d1c25485330fc9)) (q (w 0x251c04180491242 0x213402380e9009e 0xfdc280866a8a67 0x143c28984010baa) (w 0x48c01484771206 0x289c0d181a101d6 0x113c24f8b3712b2 0x1d5462586bd07ca))) (q (q (w 0x202c28d812d0ea2 0x23bc49980830a66 0x12449088ed1262 0x3a40278947109a) (w 0x34846464083808e 0x312c1998ceb0636 0x24840e880e9066e 0x3521f2c34d0092)) (q (w 0x123425487e51916 0x68c36a8a5b0c1e 0x74407483e5023a 0x2d1c30380491242) (w 0x146e4668d070b7a 0x34846748e7f1919 0x12449081d101d2 0x36745248d1e8a67)))))) (q (q (q (q (q (w 0x1e5464885331ee2 0x3a4477813b0266 0xd34024892103a2 0xf92299cd07168e) (w 0x7440748337042e 0xf961a680491242 0x23bc2998c911cdd 0x12449081d101d2)) (q (w 0x2d1c1f28133069a 0x23c24489028a67 0xa9c64582990a36 0x2cbc5e98319084a) (w 0xe2419183530442 0x4e442685330406 0x24840e880e907ca 0x2d1c1a686070092))) (q (q (w 0x323218cc8cd1a0e 0x2f4c6e8827b1eb2 0x3a418c894705a2 0x2334024892103a2) (w 0x7647c781e886a7 0xccc6c78dcb0272 0xf9610f839d032a 0x1d9c3db8b990d09)) (q (w 0x186c808848d0afe 0x32341d082871056 0x352c798835307ca 0x37445e9894b06ee) (w 0x251c168834d1bbe 0x23340e880e90632 0xc66024892111de 0xd4e52c81391999)))) (q (q (q (w 0x354a1f2c1070a1d 0xbfc524851b8cf2 0x87c19983e503d2 0x772299c8ef1cde) (w 0x4b409981e91f1e 0xed402483530a66 0xd4e10f88ef0632 0x145c22982b7009d)) (q (w 0x11dc2c0857f07f6 0x25643a0876519f6 0x4b40d1880b0daa 0x21ec4768931023a) (w 0x24f418c80491242 0xc6c334404f909a 0x13c299c333056f 0x2d43f28f571206))) (q (q (w 0x24840f481ff1f1e 0x85c4778e6f0092 0xc041508089043e 0x7fe1a98a3106a6) (w 0x2b821a9c9cb1309 0x20ac80881550212 0x252c1fb84690336 0xc8c32c83250cb6)) (q (w 0x47433686690b9e 0x269c42682b70666 0x984031806d116a 0x24844998a3103d2) (w 0xa6c10f88ef0092 0x4cc1f2410983fe 0x323412e81e90d7b 0x85c10f81ff0212))))) (q (q (q (q (w 0x4cc3ca410991de 0x348c19b8d5503ff 0x1602084c1090546 0x1ad43b280d10286) (w 0x1b544ac82bf1fce 0x68c3f28f571206 0x248404480a1016a 0x1d823a3c3190092)) (q (w 0x25fa3a8cbb10b4e 0x15fc3a8901d1826 0x25643bf87410eca 0x126428b86d10daa) (w 0x11cc2d18aee8ea3 0x1e0c3e089d30f1e 0x1cc42f384330bbe 0x68c0cf809917d2))) (q (q (w 0x145c28c84990ea2 0x1d4627b866c8867 0x23b449884331206 0xc64024892110f6) (w 0x1c41258947127a 0x1c43a844338602 0x1d1c69182170542 0x4ec0998795128e)) (q (w 0x4e4426812d1016 0x23bc7378109023a 0xd841bf900c8eab 0x264003870305e2) (w 0x263c35389130346 0x260c3b7816502ba 0x1d5448184990b02 0x250c64683010866)))) (q (q (q (w 0x92c130825d116a 0x23b469182170542 0x1e543a3804d10f6 0x248418c813b0266) (w 0x2134096880b0092 0x4744778e6f0272 0x1332084c109128e 0xadc17f443388be)) (q (w 0x440848333099b 0x4428d4755948e 0x443aa80b5099a 0x87c4778e6f0666) (w 0x7a228dc109066e 0x23bc10f851b07ca 0x396a084c109066e 0x5ac573882b091a))) (q (q (w 0x3e043ca89131aa6 0x34ac4d388b51782 0xcdc625821f0532 0xa9c18c80491242) (w 0x2a721f2c1090272 0x2d44fb851b80e2 0xa9413084cc8eab 0x133605a80110662)) (q (w 0x121c14180dd05d5 0x30345a840dd80e6 0xc641da80dd1046 0x85c05a80110012) (w 0x34ca06ec109052e 0x24cc4118445181a 0x1d86008800911de 0x121c3c4cd0d0cd9))))))) (q (q (q (q (q (q (w 0x2d41638c8d0ec2 0x1d542668297042e 0x1bc3a847618212 0x133410b876101ba) (w 0x4ec0ff406f8eaa 0xbfa037c06f01bb 0x1d1c4fb82610712 0x8841988eaf128e)) (q (w 0x4b44058011109a 0x7fe1f2811d01ba 0x1ab4266c0e71e59 0x9dc2df81f90d36) (w 0x183c185833f0132 0xefc0d190010c1a 0x263c3628a5b077a 0x16043b7876912ca))) (q (q (w 0x19a23a3c4991306 0x20ac03c819b064a 0x67c1bb818f029e 0x25944c78c8d077a) (w 0x1f943cc8539058a 0x90c047860f111a 0x146433685f10b7a 0x24c424c87470a2e)) (q (w 0x424153887b11da 0x1244908319109a 0x4b4405804d1206 0xf9408e806f01ba) (w 0x13a0c7c1ff127a 0x3d5c646808f0602 0xb4c16382cd0fca 0x240c0ff818f128e)))) (q (q (q (w 0xf94426810900de 0x3232027c0491242 0x85c19982c7056e 0x1be0278109066e) (w 0x1c7a0c7c04f0a65 0x19cc67541ff955e 0x63c199801105fe 0x13c625806f066e)) (q (w 0x53413e856c856f 0x2e4c0cd81dd1296 0x40c07c88b5147a 0xef415b81e9149a) (w 0xa0c3f284a903fe 0x63c64682c50502 0x85c10f806f128e 0xf9402783370666))) (q (q (w 0x23bc4998109054e 0xc641da80491242 0xca47bc850e809f 0xce2037c04f0656) (w 0x293c4d740f981ba 0xb1c2fc861b0a26 0x42663585d48207 0x20ac51e87bd0d95)) (q (w 0xfdc5108a4b1c06 0x32344778933081a 0x124490834f068e 0x87c11088b50632) (w 0x1f920c7c04f065a 0x259406a8d9f057e 0x2bb429e8745203a 0x126421b87dd196e))))) (q (q (q (q (w 0x63c4d684011206 0xfe426a810501f6 0x24c428989870a1e 0x24841a8880b11da) (w 0x250c4a383190092 0x87c08186711226 0xcb44998347191a 0x356027834f0442)) (q (w 0x20ac08280fb0335 0x15fc29c90110a1e 0x1f9439084a91396 0xa9c1628283077e) (w 0x124490833b01aa 0xcb408189470632 0xd1c6468221043e 0x7a4499804f069e))) (q (q (w 0x23bc03780f9043e 0x199430d810880df 0x40442bf868b091a 0xea441582870502) (w 0x272c1a78347191a 0xcec1bb83bb0e42 0xc640248921009e 0x13c0378221065a)) (q (w 0x1bc140827b053e 0x13c1a78347191a 0x2840ee406f8ce6 0xd4418c83b50092) (w 0x13aa06ac0b1009e 0xb1c196850f130e 0x32344fb82a1054a 0x19c4027834f068e)))) (q (q (q (w 0x1bc12e801101aa 0x13c1a78347191a 0x32c4d3808280df 0x65c0a78077019a) (w 0x1e7c358810f0326 0x1a1c2bf8459203a 0x1c8436487b71396 0x146428b8ad10e36)) (q (w 0xe34186855115ae 0x12449088ed1262 0x30b44a340cb8632 0x3aa43f240cd8952) (w 0x9740248921019a 0x13c1a78347191a 0x464140819a81ab 0x143419684df053a))) (q (q (w 0x1fc12e80110a26 0xfbc5e740fb82ee 0x1cc22380fb081a 0x14e429f891302ee) (w 0x12449089330afe 0x32c415807f0012 0x252c026825d13ee 0xd44405826900de)) (q (w 0xd3c1a38c8d0676 0xefa065c0d5009e 0x1dbc4b280d59ca2 0x97418c833b0196) (w 0x13c1a78347191a 0x28405881dc8197 0x13c1a883b50196 0x1a72065c3190092)))))) (q (q (q (q (q (w 0x146471680fb823e 0x15fc0d081a300b6 0x3d5c42684750b02 0x2ec05b80a71206) (w 0x21ec4768931003a 0x256404480491242 0x1c844e58719144e 0x10ec15f8946803b)) (q (w 0x248428c85170106 0x202c1a783190092 0x278c4ac804f06a2 0x20e39089cb0e32) (w 0x251c1638a4f0879 0x20c2c0899d091a 0xd3c1a38c8d11de 0x2240248921009e))) (q (q (w 0x1f943ca87211396 0x240c7ab8bda8107 0x24840418f8b025e 0x1e5438c8a270092) (w 0x38b402d869c814f 0xc4a081c57f08ea 0x1264247894716d6 0x1464081848d0af6)) (q (w 0x202c43d88ed1262 0x124490804f06a2 0x244a081c06f1296 0x15f429f810f940a) (w 0x6840d181210206 0x2ac1628903109a 0xd3c1a38c8d015e 0x256404480491242)))) (q (q (q (w 0x1c6c3db8719144e 0x1e5407187211396 0x202c037894b003a 0x40e065804f06a2) (w 0x5ec7ab8a5f0afd 0x20c05380bd02d2 0x272c00e87950206 0x13c1a8880b0e42)) (q (w 0x1bc4a580491242 0xbe46d8401d8196 0x1e5401a829e8107 0x22d41bb825b0106) (w 0x2fcc1dd82a71056 0xcec00e83bf15ae 0x13c1a78347191a 0x32c037894b0632))) (q (q (w 0x251c7ab8b84803b 0xa9c16382c5077e 0x96c1508e9d1286 0xd3c1a38c8d0676) (w 0xc640248921009e 0x87c00e806f1296 0xd1c17f80f88107 0x20c3ca821f009e)) (q (w 0x250a041c0cb0f2a 0xb143f280cd1536 0xd1c64682a1054e 0x124490804f069e) (w 0x296c00e806f1296 0x30b44a380d50e3e 0xd3c1a38c8d0676 0x29e00e8319009e))))) (q (q (q (q (w 0x269c4268165021d 0x1c643858365029e 0x96c45a837f17e6 0x7404180a70496) (w 0x323419d806f1296 0xc64027834f068e 0x13e1208e7e803b 0x47409c8a431099)) (q (w 0x39940d1406f8632 0x2132053c08d0107 0x34941b680a7134e 0x29a460183310406) (w 0x226c18c83b50fca 0x9e4153824b003a 0xd1c68c8e488197 0x2c3c1798262819b))) (q (q (w 0x323417180cd068e 0x9e400e8319076a 0xa442d586a481ab 0x240c04e8e1f0932) (w 0x7444d80491242 0x37c24340f9909a 0x24f406e807101f2 0x3e6153824b023a)) (q (w 0x251c07c858d05b5 0x47406580d505be 0x22404140cb8272 0xa9c09c884d0196) (w 0x92c08e801d1136 0x35603480dc8197 0x3e649987ad1375 0x2bc2081c4771205)))) (q (q (q (w 0x32c06680f90b1a 0x178c2ee894281f3 0x12f4081410f8496 0x16a4087861b091a) (w 0x251c07c893d0b56 0xa441588aa70fca 0x1b543bf89f90e82 0xc640d18e870da2)) (q (w 0x92c08e801d1136 0x16fc30740cb8196 0x272c3b28797187e 0x3e600e889b154e) (w 0x3e42c08519008d 0xfdc55384ed01f3 0x123425e84b1128e 0x1c44058c0f12ae))) (q (q (w 0x24cc49e80dd025a 0x1f94024892111de 0x226c04e8903011a 0x372081c84d003a) (w 0x27448181030a36 0x213406a80cb0207 0x32e09c801d1136 0x213474380890205)) (q (w 0x226c065820d0272 0x32e125811d003a 0xa3a06ac1391099 0x308455a4103845a) (w 0x163462c832d0e52 0x167c54e84471226 0x37408e887b11da 0x27448180970112))))))))) (q (q (q (q (q (q (q (q (w 0x226c4a38aa701aa 0x3e449e410f803a 0xfdc55384ed021e 0x12f425b84b1128e) (w 0x24844778933091a 0x4b4405819d0092 0x7444d809d1206 0x145c02340f981aa)) (q (w 0x226c02489210a32 0x544389410f803a 0xc2c70a826d06ba 0xefc1de828f1536) (w 0x17044b289ff14b6 0x224c3b787690b4a 0x398a0a8c5811306 0x63e04b86ad099a))) (q (q (w 0x7e41bd838b2041 0x67c185833f031e 0x263c36283bf077a 0x21ec476893112ca) (w 0x47400e889b0632 0x4b4405810f0192 0x17720c7c0d5033a 0x64e12685e91d02)) (q (w 0x24c46108e29201d 0x1c9a0cbc87b11da 0x51a073c4fb01ce 0x3ac20ffc9930e3a) (w 0x65c07381ff067a 0xc6443d88ed1262 0x25c06e804d023a 0x43c0c7876f0afa)))) (q (q (q (w 0x202c00e889b154e 0x248406a819d025a 0x4340a240e78092 0x1ab4731872f008a) (w 0xefc19e833f03f2 0x1b4c4ac86c30e32 0x1e640c980e7033e 0x128c24f818f0f0a)) (q (w 0x24c4553810f02a2 0x124490887b11da 0x3240ce811d0632 0x250c04b812d1016) (w 0x39e06a801d1136 0x12ac153846b0cd1 0x3a9c606804b1ee6 0x24f407389471c8a))) (q (q (w 0x67418c83b50092 0x224096813b01ba 0x7444d809d1206 0x3e450d80f901aa) (w 0x39e06a801d1136 0x30a207cc5171cd1 0x403a086c1470622 0x152480741458a76)) (q (w 0x25643b2857d0a76 0x35408e80e70346 0x20a0a3c0491242 0x30a40fc89c104da) (w 0xeea0a8c33d067e 0x24c40a8806f021a 0x7444d831910f6 0x1b4c361812d1016))))) (q (q (q (q (w 0x39c0d189590e32 0x252a037c0d5023a 0x14fc1fb86690cae 0x39142438913088a) (w 0x5244a380a30676 0x124c20d84a31206 0x51c037872f081e 0x16042be848d08ae)) (q (w 0x23b449888ef1266 0x202c06e80491242 0x1d9436986c3025a 0x47407381a312b2) (w 0x38b4342406f81aa 0x113c1fb86571296 0x1a7c39785cf0c8a 0x5441db866d0cd2))) (q (q (w 0x23bc499833b067a 0x1edc43d88ed1262 0x47407381a30da2 0x12449085170a32) (w 0x251c18c82a9055a 0x202c037810f154e 0x226c06a819d025a 0x2a0c7b9410d803a)) (q (w 0x123c48180a30c3a 0xed40248921091a 0x391448141478632 0x14f4229891308ea) (w 0x12449081470afe 0x1b543a0813b01ba 0x39c0d189590eca 0x2a9c4a382a7023a)))) (q (q (q (w 0x4b4405806f021e 0x7444d80d5033a 0x17e403d828a828f 0x2374180894b191a) (w 0xddc0a3901d0d3e 0x251c676810d0776 0xa9c55382ad0552 0x256438c806f021e)) (q (w 0x4b440580e70346 0x21ec476893101ba 0x226c18c80491242 0x674065811d003a) (w 0x14ec811406f81aa 0x38a40a287308197 0x43c2c0857d094a 0x2484476812d1016))) (q (q (w 0x7e434f819d0092 0x388c4dc822d0616 0xac4053826d10f6 0x1d9449883191d2a) (w 0x1f9404681a312b2 0x47400e889b00de 0x11c2c040dd81aa 0x3741f083e30942)) (q (w 0x2340d189590eca 0x67403787e50562 0x124490811d01aa 0x11e00e889b0632) (w 0x9d400fc01f0469 0x3440d080eb00a2 0xc2c04681a3019e 0x9c1168c4680a3)))))) (q (q (q (q (q (w 0xa4c14880eb00b2 0x263c4ff81a30342 0x47c1a0406f8616 0x1a6435d86930e12) (w 0x35643d88ed1262 0x226c136874d051d 0x250a06ec047003a 0x39e00e889b04a6)) (q (w 0x3df42d8867310e1 0x122407388b5066e 0x8a4116828f090e 0x27fc023801d1136) (w 0xc644b283bf0676 0x391c610900481cf 0x1a640fc8983021b 0x12f406e80e701aa))) (q (q (w 0x25c04e80931206 0x1443f2806f0112 0xefc1de833b0616 0xc6443d88ed1262) (w 0x27fc4b2801d1136 0x16043b786b9131e 0xa22028c0491242 0x10247bb87950146)) (q (w 0xac43f284bd054e 0x51e18c801d1136 0x12f40a4c2a70489 0x7444d82b10fca) (w 0x105402241518632 0xcf41dd83110296 0x1aac60c86c10246 0xa402d8693000e)))) (q (q (q (w 0x368423a81a101d6 0x544481809d1c42 0x289c02882b1055a 0x1d944b2898f0d8a) (w 0x23b449885810ede 0xc64024892110f6 0xcda022c01d1136 0x1744028c5131efa)) (q (w 0x12340a441238cda 0x12449080451eae 0x1a7c06587308293 0xef418580491242) (w 0x23b443d8319077e 0xd5440540cb9262 0xc64114833f191a 0x32c1bd901e8297))) (q (q (w 0xc641df83bd0296 0x152c29d81668197 0x1c34e86c70e62 0x2684075802700b2) (w 0x38840d082930522 0x32c38c895912da 0x23b449885f91286 0x274024892110f6)) (q (w 0x1a72065c01d1136 0xa44075802700b2 0x25b471081a10526 0x14b20a5c09d12b2) (w 0x244c0a587191726 0x32c4a58e2d0a7e 0xc6443d88ed1262 0x123c249801d1136))))) (q (q (q (q (w 0x12449080451206 0xcfc0e240cb8292 0x24c427c88dd1056 0xef4024892110f6) (w 0x29420b3c319077e 0x186c1998eb505ea 0x38b20c7c6910ce6 0xddc0c7894b02ce)) (q (w 0x24cc1df83bd0676 0x12449088ed1262 0x59e29c80470632 0x52c3988e2d0289) (w 0x24c406581670e32 0x3d5c246887b11da 0x123c249801d1136 0x12449080451206))) (q (q (w 0x1bc1df40cb8292 0x15f44f0876f12ca 0x240c04e81490196 0x248443d88ed1262) (w 0x7444d83190092 0x7e4086819e8197 0x24c07380d50d32 0x1bc06e8089012e)) (q (w 0x27841df833b0616 0x25944ff898f02a2 0x23b4498857d0ede 0xc64024892110f6) (w 0x114246801d1136 0xcec75740d58196 0x3d9206ec319077e 0x11c00e86730dfe)))) (q (q (q (w 0x14fc5c9900481cf 0x248406e80e71296 0x11424683190092 0x37642680d50196) (w 0x250c0058f891cd5 0x19e445a837f1b4a 0x124490853f1226 0x11c00e889b0632)) (q (w 0x39c4a5410d8e16 0x2c9464640e7821a 0x17142fc8bed0b1a 0x834786410d9682) (w 0x7444d8a1b0526 0x37438c896d01ce 0x3540658045091a 0x21340658151109a))) (q (q (w 0x43c0a38f62808b 0x89c19b83511016 0x144c287840719da 0x114023801d155a) (w 0x3562e7861c8197 0xc421686dd081a 0xcdc1a38351191a 0xed402485131efa)) (q (w 0x1f941538ced008e 0xc6400e889b0562 0xd4402840318196 0x33b4018810f1016) (w 0xc60228047003a 0x11c287810d2031 0x1bc3a240318062 0x1c646d083bf077a))))))) (q (q (q (q (q (q (w 0x24c4289896707f2 0x11c18c887b11da 0x213400e889b013a 0x1d9471f8912808b) (w 0x2484287896709be 0x226c04e80470092 0x195c5944051803a 0x27d4780882a81bb)) (q (w 0xd1c3388c8d1226 0x23bc32b866915f2 0x33b424680491242 0x39c028894a81cf) (w 0xac43f284c917ba 0x274018848d008a 0x24cc42680cb1206 0x7444d831911de))) (q (q (w 0x14943ab8ad68063 0x6bc0d9814f1056 0x14fc0238319198a 0x2872028c0491242) (w 0x53c4d384f108fe 0x14fc02887e5145a 0x137c5a689130676 0x24cc289850f149e)) (q (w 0x11c024892111de 0xfcc1f7803109de 0x14480c850e80a3 0x2e52028c67d008e) (w 0x19e427540e78cfa 0x144c2878f63060e 0x11c00e805101ce 0x143c3398f6280a3)))) (q (q (q (w 0x39e023801d0a26 0x2f7427580110a69 0x23bc499810d01ba 0x19c4023850f003a) (w 0x1444a580e70ce6 0xa1421340318062 0x15442b040519682 0x2e4c4a840e7871a)) (q (w 0x1e1c1f0810d84a6 0x1b6c5da8e37116a 0xc2c11b82771b9e 0x27fc1df83bd0676) (w 0xb54444876f12ca 0x21ec4988933133a 0x11c18c80491242 0x226c0188947154e))) (q (q (w 0x318a087c59f003a 0x1d40694145808e 0x400c12584210516 0xc2c11b83771c6e) (w 0x1ae452d83bf077a 0x1da42f1896513fe 0x267416a88890ede 0x400a03ac2690952)) (q (w 0x107411b896d0f1e 0x21ec19b811b03a6 0xc2c19d859f008e 0x5140f283bd077e) (w 0x12449087e50952 0x226c0188947154e 0x43a069c319003a 0x1f9417380d300ea))))) (q (q (q (q (w 0x124490887b1262 0x251c5538319076a 0x167c00e889b0062 0x38ac2f2901680eb) (w 0x7444d8aa706b6 0x1e2c08688b50e9a 0x1a6434f83e10dde 0x8dc13b8e372006)) (q (w 0xef4306833b0616 0x25944ff8a5b077e 0x224c2c0876f0ed2 0x124490887b1262) (w 0x251c55380470632 0x34e00e889b0062 0x240a087c2371769 0x167c0698499028a))) (q (q (w 0x1244908031128e 0x40e0818e3681a7 0x240a08dc20d14c9 0x1154012414598c6) (w 0x32642a78a271d7e 0x202c28c851701f2 0x1cd40d981b91056 0xc6447689310dc2)) (q (w 0x2a9c02280750b3e 0x1264069801d1136 0xc44a380491242 0x3d8a012c047028a) (w 0x2dbc1a3850f1766 0x11c01285130802 0xef2022c031003a 0x1be4b283bf00de)))) (q (q (q (w 0x1d64b289ff1dad 0x19b42128b2f066d 0x3e61a880d38a26 0x175c28b90250be5) (w 0x2c2c2c089b1109a 0x299414789551b42 0x25b45138a5b1396 0x1c842df85a504d2)) (q (w 0x1c8c64687190e3e 0xd1c1a789931d96 0x144c1fc80d30676 0x226c553831911da) (w 0x1144818499127a 0x3e440589471242 0x740238031004a 0x2c4616401d8092))) (q (q (w 0xc60088d62804b 0x385a022c499143d 0x14fc2914047871a 0x34e4088aba8093) (w 0x7b20a2c0a11d55 0x122a0a3ce9d016a 0x1cf423b4149986a 0x23042a38d5a82a3)) (q (w 0xd3c19941678a7e 0x64e24d892a831f 0x6ba0cbc2210b75 0x12e402841c586e6) (w 0x4dc68e833683a7 0x7fe59c8e2483cb 0x1f8a11ac3f91b41 0xa4c0744245811e)))))) (q (q (q (q (q (w 0x4c0068d74849b 0xa264fa81de84fb 0x19b2148c08918a1 0x2d403942b78b16) (w 0xb562238ae7181e 0xf62171c14f1441 0x9bc1b243018b8a 0xfe423c430d84ee)) (q (w 0x198c69243118b76 0x2d042ce8a708633 0x28cc2c68b24864b 0x28d423c43418ba2) (w 0x27d432b8cae86ab 0x21e44cf435d8bf2 0x374192436d82ca 0x123423a43259652))) (q (q (w 0x1b5429c87410b0a 0xdce21b81a11e6a 0x23fa1dacaf90d21 0x19cc452858d1ce2) (w 0x222c531871912da 0x26ec3ea82a7058e 0x22f46ee85f9195e 0xd042e283d901ba)) (q (w 0xcec594864f0cb2 0x100c43643b79d5e 0x5c009800d0bee 0x2a240288b410b2e) (w 0xd042ce8659076e 0x2ca406e85c507b2 0x323432f8e088683 0x17e42c58659076f)))) (q (q (q (w 0x28cc30b866d0cca 0xf8632f8c8c87b3 0x17e41f1ce090cde 0xf8a1f2c3d90ba2) (w 0x11ba1f1c3d90ba2 0x195c1fb84450d12 0x29544ac8e268807 0x197c38c88470fbe)) (q (w 0x19cc19d80cb077e 0xa9c201866913ea 0xb1c074828305b2 0x7f43a4861b0cde) (w 0xf642e783e507c6 0x32e3378f211f6a 0x32c183c3070bf9 0xf9430d83e3058e))) (q (q (w 0x390a065cbf90dfe 0xd0406543d98166 0x197c49040cb9f62 0x272c2bf83e39236) (w 0xeec79043e58e42 0x123433783e50807 0xddc1a080cb0972 0x105676c8a888813)) (q (w 0x32841de82a71aa2 0x82420a441b86ee 0x15fc3b789650836 0x105220dcfb3091a) (w 0x102419d841b1232 0x10260658fb30972 0x230445488311041 0x28f432f8a3a882b))))) (q (q (q (q (w 0xf9419d84031e42 0x19bc32b86730cd2 0x12e424682091512 0xdf45e643e59f66) (w 0x25943398c9707c2 0x37fc1ca857f0ede 0x12341f28ca11c12 0x195c1da43958972)) (q (w 0x1c1c25a8a890ada 0x32c7d98409072a 0xe565fc8ced0682 0x2aea1f0c59d1cbd) (w 0x2241768aad185a 0xe946f48363023a 0xf966f389590e16 0x100e20a83bb1de1))) (q (q (w 0xf9613d837707c9 0x203c4208541107d 0x32cc201871907ca 0x19bc33983b70752) (w 0xddc25c8ced0ce2 0xed4334831d0676 0xe5429c8fb307c2 0x326a1cac0cb0682)) (q (w 0x247e843b58512 0x1b321dbc739007a 0x32fa1f2c00b026a 0xa240094403949e) (w 0x33b41db83e50806 0x19a41a883470cca 0x34c14480c687cb 0x2a241da83e50272)))) (q (q (q (w 0x12bc25a84b9097a 0x1c1c33786710ce6 0x199430a8af919da 0x3ecc3348351068e) (w 0xa247d983e08513 0x32e1a080cb072a 0x32c47e866f1e31 0x4b462542898682)) (q (w 0xed615f860c8683 0x3021f0c96508f5 0xf9652982171a46 0x186a201c4370e95) (w 0x172430e4409897a 0x106e19d8eca882b 0x212c41f83b91091 0x203c41e88351082))) (q (q (w 0x235c1dc87a28843 0x234c46d88e71146 0x35b221dc01911d6 0x2745ef4453863a) (w 0x2c22235c2b31326 0x12a42bf44a18a7e 0x12ae2de8e4e894b 0x1a82258c5410a4d)) (q (w 0xe6464d44b5857e 0x2b8c62f44cd8736 0x1cc2276c293052a 0x12c2277c4950922) (w 0x3fac2c244b182b6 0x32ac21b8b5689f3 0x13ee3f189411202 0x149e11086771ed9)))))))) (q (q (q (w 0x14b60b881750f39 0x3bb2299c527066d 0xc7414f8ca90502 0x289c1888f6c8a6b) (w 0x16344888719086e 0x232c33c83bf1282 0x2d41538c931202 0x23ac152829f0112)) (q (w 0xcec0088abf125e 0x984299833905e6 0x31bc4fb43118a4e 0x2afc2c68f6d0a97) (w 0x14cc1a78eed04b6 0xc4417c879d05e6 0xc4629383390a4e 0x14ce1a3834f1dd9))) (q (q (w 0x6b429680671b01 0x304429a8dc106ea 0xcac196892f0cf2 0x14cc12d82070622) (w 0x4cc09d879c835b 0xc42299c3110a5b 0xd5480045358272 0x244448087e3086e)) (q (w 0x22405a80a107f2 0x3db44fb85bb0cf2 0xc4408e89410b1a 0x14d4425853304c2) (w 0x6b629381ad1796 0xc4648881651165 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(2,3874275668825586860071),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1982578),(15,16616688727486171559200523809223426057),(18,8892118868581959327883),(22,114910240563337),(23,126455515504777),(24,873795096478441611),(34,4169401058206027399182),(35,11806479219254303776797),(36,12765709902292852555850),(39,1089973376284745897),(40,132506654998701),(41,2535581007247792759327058047754287),(43,827043686533867342118183862342),(46,1585320401255915597),(55,8782530966338704686193726175043598),(58,15975555943513926787086),(65,1771099123350428106766),(69,82209907568657337390530567),(83,1771099123350428106769),(84,932325396946477086),(92,7084265876919165763648),(98,927837191354318991),(99,1026919683100868776),(101,1139543210768990286),(102,132506654777510),(105,1035925782508257423),(106,132505111437488),(107,932341339932188702),(110,139104396042453),(114,37782510941179011878084630),(115,8892371043767913291805),(116,1425454),(122,127242468005662085500534803),(124,131956831625366),(125,1012654900665982928595003195398),(129,50180425894265383641185104880162127906),(131,14161477779),(132,1080992019109970070),(134,60486364449180741304786930597185814571),(135,31738066224965565326655522),(141,6161505285384316510222),(145,1085493966382940310),(148,14295441555),(149,87421308977176),(159,1135041812513620118),(162,842269349196734603),(163,512565815771121345115649622159),(164,981898531508961418),(165,1022662088029662530512739385375),(168,1661872248266997774),(169,1012672734756945604285812719641),(179,7084265865370938335296),(194,557139818393957665187208216715),(195,8412728724089973891266),(199,11946762390),(201,3579082724901046591502),(202,1085473625216540847),(203,127008761233583),(204,133605495619790),(210,45639163565476566330982414),(211,11843291631065303212058),(214,131953946124400),(226,6899870504772298784910),(232,12952805423),(233,1085494518890487981),(242,842274296059617415),(244,873790146729820294),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(251,155186539809360769894013406616960666820642),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,106692315775975040398090319),(258,1080987064260730976),(261,107214464712872),(265,1324083581899038726),(266,1324114368224616454),(268,1040428282691272873),(273,1040428282691068039),(275,1035923583082487942),(277,133606166618259),(281,16980050101),(282,12323321301549594304543),(286,264943046905883796468719206417),(290,8855085735304879136783),(294,1360182748199043086),(299,133056410730662),(300,10994736881380184383498),(305,102266259734699),(306,95669055742090),(307,102266125508746),(312,932352336927637648),(313,25942769225122153660684405521167855167062856146970),(318,68915929865478614002499726),(324,139104395722830),(328,43223045924703183296651290),(347,132506722107561),(349,8523269561544176181265),(352,2271877479334687806636249575604240),(362,8080610766818475344011),(365,127008761061545),(369,932341340804661275),(370,133600864059416),(371,1080969475564880016),(372,1771099123350428139534),(376,1378164161628233746),(383,1089973376486105234),(384,16175128771),(385,34458075464564892649193495),(386,91280762353413122446049294),(387,15436464275),(390,1414190210337841178),(392,8855419042361449373723),(393,63140865383266934065693321275441217602),(396,9039994595333092311206),(402,9335137998565105475778),(416,127005942472857),(417,106115490029744),(420,1035929081311797422),(421,37782326473739374294351901),(425,13024076891721203933210),(427,1085493966987026606),(428,1445717610041507888),(430,76473450322095413017157777),(438,3357676757270472679438),(441,68006025366425663801868302),(452,1482918),(458,9335137982619569078350),(459,10589106673991543119898),(463,1008912429939949584),(464,869295894897729693),(465,9298244486775166017692),(466,10552519480646496935958),(471,1135012671898730652),(472,74055672618458488430116894),(474,13577312604387119996945),(475,596757526908258618072899051662),(476,34156102444244244965580829),(482,309517351981630540618521722909),(492,986402681496264843),(496,15975920806006606012476),(497,133056343834720),(498,510089633350415215916007686278),(511,1468229558448218118),(513,309519165923762285324668370958),(516,1085497266461343889),(518,1035941177416278150),(522,1085494517749383337),(525,55916988558237004380774447),(528,594278926746589211111151861790),(531,132506654998704),(533,8892123369431062618246),(534,37222603098597378193688949778312970376),(537,8855446076609906958536),(541,4868332967908058857970345861791878),(542,8892285521011236274349),(543,470970237928200221631537325737655631298570),(544,1585329197751664719),(548,66499000698578074529357971),(549,119860459298954),(550,119860593516682),(553,15570804917),(557,153824247165813226898073070772647151149090),(564,132505983885488),(565,34155069282441685553725471),(566,34458075608697675058839570),(573,11806956645348247347260),(576,39881261830077277384602241333861785614),(592,12987070839973862924367),(594,1585329197751697425),(597,13577853039091116417041),(600,12765583798203610259485),(601,1098940436854612016),(602,111225787599529899735916561),(611,1040451924338524299),(614,68915745429563624255717533),(616,76171255940832136789590160),(617,8043618117555973234715),(619,57491443542417847953778846112267059206),(622,1522279351851835410),(628,309512818472836928721450778650),(629,1089990970819895442),(630,91282754655808581957632014),(631,123314603015258981840576578),(632,1035941177415950490),(633,4169450593402942357552),(635,8855486620551492485288),(636,69521647356563068294856898),(637,594273483849859435073114464282),(638,475416126587161776662729973774),(648,111527207249060129654824974),(653,1040445324852838539),(656,15503843475),(660,190767348006926),(662,131951529902192),(664,936862535235281035),(677,1040455770481967239),(682,2515266406971510306941989988876316),(683,623994626103886146435678953666),(684,981871590654828571),(687,8412710713539151020189),(688,72846303590546747498700860),(690,264946977058590268120166260767),(692,940906973449711062665287909435),(694,9335079443521531822237),(695,2744641),(696,856727050778152074437991194683),(697,132503030833198),(698,3023201),(699,623994625993192167345644503196),(708,194621209362531),(710,1982691),(711,86447051553017398089875535),(715,124806650757288),(727,128108608643282),(729,599235825281127407009626701992),(732,127558852329543),(737,1621353597059530792),(739,86446682316374402262327318),(746,1080992019110232232),(757,12323713114717175406606),(758,37782510941183410327478320),(761,307042076882487431396084695084),(762,13429788193594314162220),(767,1990837),(768,138554573168812),(769,131957301805228),(770,138554371711148),(783,8892393620597372199057),(805,526983834202693650),(806,1675407238955171892),(810,1094498968560877749),(814,1135041812513849524),(816,26106282086),(819,3914960649594335650738812085329937),(839,134706416558269),(841,14351864145614343323654),(842,309519165923766788373600247825),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(849,19948530510337430280814598),(851,3547451),(852,15571050708),(855,3318029),(858,3481873),(859,13614057440757258764296),(860,3547409),(862,1507475),(863,1765424249612419078),(868,3416349),(869,12765583798204147130397),(870,1089973375546343570),(871,3023135),(875,3514655),(876,238054401105934),(877,14647165183078376472610),(878,1171591),(879,14499591248083033849922),(881,26307608678),(882,16980533432),(883,3186983),(886,3350823),(887,3186987),(889,3350827),(890,2398346971951317467174),(892,62871780463815627174445190),(894,34155991687194967395319822),(895,13960339591),(896,34458075442046894512341010),(898,9298140884736309698590),(899,229),(901,3383611),(902,309519165923712734181814820878),(904,3121467),(905,2515266397298923014271456770277404),(906,3350845),(907,80273610948675),(913,4169432579004432842800),(914,3187015),(917,14647165200672710262850),(918,27381350502),(920,15052993570294320398402),(921,3219811),(923,252561531298705554139634548742),(924,1085495614979235974),(925,3219787),(926,3023183),(928,3481935),(929,127558852591791),(937,30226429389155004641198104),(939,2842945),(940,3394610782212584628246),(942,3514715),(945,80273610948709),(949,13577312604388663763017),(950,3252597),(952,711649014735487006),(953,3383655),(956,15503655065),(958,3023211),(959,3416427),(960,3481963),(964,69520946195622538251665550),(966,1035908187906162790),(969,4169450606599229603919),(973,3416435),(974,1080944184179867760),(975,35365286459720864111280180),(976,584376614251204040031361687691),(977,702641815480746012),(978,80273610948714),(979,1884387),(980,309517351981630540618521763869),(981,37781108803954885181751310),(982,1067478468093370536),(983,1950108670390165526),(984,16376283315),(985,16309305557),(987,3416445),(988,2951834876848101343246),(989,4685546137609459657245335354990652),(990,12802715962836689313818),(992,3383659),(996,1418702609883955260),(1015,684627416971264024),(1033,139103322202320),(1037,4612203982417885093917),(1041,8080606261020428746886),(1048,1441187618846343197),(1049,106115422879917),(1064,1040453024588890319),(1066,837749804301860922),(1068,864771402066083904),(1069,2914918868503522131982),(1070,264943046905883796468719206431),(1072,927821796849270862),(1074,981864992377716826),(1076,1008886590141939808),(1077,119860660609174),(1080,1135039612819472587),(1082,1135039612819472588),(1084,1292583126337929242),(1086,14020088509201847386163),(1088,1135006073687965820),(1089,1026942225236975816),(1092,4169450602750334599185),(1094,4169432588352093806640),(1095,16376455337),(1096,37782879822009044203593745),(1097,4169432588351825379376),(1098,133604555956371),(1099,12765561280206010277917),(1100,8412728728488221728962),(1102,27808651527886044909617183),(1110,32341680553021941620269073),(1134,123617277192009961460531234),(1135,4612172457219889520669),(1149,12802333154119516373015),(1179,1026919682631073959),(1190,16309248198),(1191,8264925050529462878257),(1193,864786795631353905),(1194,12322934001327489499206),(1195,113813011112078),(1196,3383583),(1197,2629919),(1198,1558330689396105298),(1199,157784281153584),(1200,1288079525166702614),(1201,932357836364963985),(1202,3547457),(1204,157784281120816),(1205,8264979067335235330075),(1206,3383599),(1207,8486484160886587252763),(1208,309519165554827392302383767566),(1209,34155733486838173420216342),(1210,34155733468823774910734358),(1211,3579064711049407315982),(1212,8855473062466563088465),(1213,8855148803293056737310),(1214,1589797059895279630),(1216,8966153550553152667782),(1217,3579064711049407315990),(1218,15791088502777636675610),(1219,139104328925397),(1220,103915594293390),(1221,8412670175645416308881),(1222,68916594069877852527411339),(1223,3547423),(1224,132506252443855),(1225,1441214007528063023),(1226,8855419025868775497821),(1227,2482463),(1228,8855301932278463569979),(1229,37783101309056311880015901),(1231,1288079525166702606),(1232,11142315338119512449038),(1233,282282671486287056044932063263),(1234,981898531575742554),(1235,10671571086),(1236,3579082724901046837265),(1237,109962371203209),(1238,14027399318),(1239,72846267160992591470190726),(1241,2398346977998698528794),(1242,4611978784842518511658),(1243,4169256925423617753102),(1244,1771099121151404851214),(1245,132506990731440),(1246,127558852821167),(1247,8338793074024669249582),(1248,2398346971950243561486),(1249,119860660609139),(1250,3121505),(1251,4612172460518827057181),(1252,15369625702),(1253,3514721),(1254,2892097),(1255,176478126571600),(1256,29319845686888028321480733),(1257,3514703),(1258,24181431311148993462222862),(1259,31738103154494604124217358),(1260,3121439),(1261,157786428899408),(1262,3121473),(1263,235859270705244),(1264,3579082729848245289008),(1265,3383643),(1266,2892123),(1267,2842939),(1268,3416379),(1269,2580767),(1270,309519165923766794971609792538),(1271,1134987379708313724),(1272,127007553347786),(1273,9335079445721964413122),(1274,76473561164692741804105885),(1275,127005338452110),(1276,3481903),(1277,11585302958295141015578),(1278,1035929630799093894),(1279,3547439),(1280,68915892971990466314748043),(1281,127005539819670),(1282,1794195),(1283,1466515),(1284,11946631318),(1285,932341891634380959),(1286,14315123807345938333762),(1287,8855301946026721869968),(1288,82473171107974),(1289,842260551895662682),(1290,788217356300238987),(1291,842269348257251467),(1292,1597590),(1296,932341340804694166),(1297,1085473625686343855),(1298,2398346971951317434382),(1299,3383631),(1300,34155733468823776722804767),(1301,3416411),(1303,1135035207524417638),(1304,12349513875),(1305,16980533480),(1306,2744607),(1307,2951834874649078087697),(1308,1134992872366907451),(1309,8486340029205837258813),(1311,1657452763560935472),(1312,15503745190),(1313,2398328957551734079502),(1314,8265123215508995563547),(1316,932347939015483531),(1318,12550865043),(1319,1745043),(1320,134702658117778),(1321,106114617516174),(1322,8486340030308973068315),(1323,1876152),(1325,3481969),(1327,1135030266030686301),(1328,94905289007684416478355482),(1329,1441187618644942865),(1330,2398328957552807952398),(1331,34156139382775536758947882),(1333,4612208495362153349176),(1334,138554371571884),(1335,69821923118746315442839578),(1336,8892357587952331268290),(1337,2089335797133173826439968242941962),(1338,2170465435547780508135207559380998),(1339,11142315338119445266446),(1340,2398346971951317467150),(1341,8265127720761850642528),(1342,133606837903573),(1343,837765749099577482),(1344,932332544376094859),(1345,128103306305670),(1346,1080969473349263407),(1347,76171218835662161023672476),(1348,8892357580805304344770),(1349,96218677321870),(1350,109411771653779054783848495),(1351,116009685147786),(1352,1080959577744744497),(1353,1080943079768596527),(1354,14020088508102268911676),(1355,13893181590),(1356,8412728721340859244694),(1357,13577366650333239574576),(1358,127007486197902),(1359,8412670174545703395522),(1360,8412728729038447247554),(1361,123709756711120),(1362,7084252354570109820987),(1364,132505044336841),(1365,7084387452663326171179),(1366,1695879),(1368,1507433),(1369,860217),(1371,113812541137055),(1372,1085491219147604166),(1373,1035925782508257414),(1374,138554707345620),(1375,133603213492374),(1376,1950091627960090650),(1377,16309248150),(1378,37782289463144991978414094),(1379,133606837903541),(1380,309514329630174494103362068497),(1381,101167217713299),(1382,3394610777814538117142),(1383,2213875024314985824270),(1384,4612208486566060326968),(1385,127007620407462),(1386,1292566082363932698),(1387,1441220604597829661),(1388,1080987619922919581),(1389,13356005721448725102666),(1390,5111707024242342303580878660919343),(1391,9298244508218461757648),(1392,1288061931101593622),(1394,12765709902292852490266),(1395,114363102093451),(1396,3579082731499056414746),(1397,76171218993302443176591554),(1398,3579064711052628934726),(1399,13577312604388730871887),(1400,132506655146153),(1401,1035925232752582790),(1402,109412398870107956040917039),(1403,1441187618846277661),(1404,134156593766609),(1405,11843593371689775751199),(1406,34155733486838173420216334),(1407,1720455),(1408,113812741693515),(1409,37783101295536166142435376),(1410,34156139369260888311283782),(1411,1035943376842195138),(1412,1585329197751697487),(1413,111225344855148633803726895),(1414,14295695541),(1415,1035929081311772840),(1416,190771777732688),(1417,4169432588352093814832),(1418,37783101309060161311834191),(1419,37782510941179012280967216),(1420,15906644173),(1421,1085495067303846033),(1422,97318121816214),(1423,86446239720610822038478870),(1425,127008761127081),(1426,15503999145),(1427,37783212016548400826384464),(1428,16376537319),(1429,94904624852840169098043423),(1430,15503450247),(1431,1080992019110232231),(1432,72846303590546747498700859),(1433,157240296464398),(1434,29319845736435871566487583),(1435,1855545175393804336),(1437,32342344757422828875407377),(1438,15503868111),(1439,131957301805227),(1440,132506990731472),(1441,1288072926217846801),(1442,37782916774043986845720624),(1443,1999041),(1444,133606166667471),(1445,37782879876059934434238478),(1446,8892357580255212880056),(1447,6788964831208191524912),(1449,111225787599529900205940815),(1450,1999001),(1451,2951834876848101343249),(1452,981886983818403975),(1453,4169319985712931749905),(1454,1945599024791339022),(1455,133603012108435),(1456,1878069771875614780),(1457,3579082724898160984081),(1458,1441220604597829685),(1459,4612208486017445355549),(1460,1292601820317450300),(1462,932325396946477102),(1464,5534437603311664840718),(1465,19647258443769735656218646),(1466,2398346976348290105366),(1467,34156139369251542462447686),(1468,14094033031),(1469,9335156008563756302530),(1470,1504246261308645390),(1471,7158129430352400441490),(1472,55613945302461322262609951),(1473,277331515939597768003812868140),(1475,8486150854381987700785),(1476,1878069771875745852),(1477,13577366650333239771216),(1478,1228883),(1479,1507445),(1480,14020966716625669070907),(1481,1441220604597854256),(1482,138554707419367),(1483,7383693401798483610300883088785451),(1485,134705678295247),(1486,127558852821031),(1487,869297544769175725),(1488,14020088509751939129436),(1489,11806479219254303875119),(1490,133055538430150),(1491,132506655146185),(1492,15503999177),(1493,132506990485680),(1494,15503999111),(1495,1622169),(1499,116558702780552),(1500,127008761258150),(1501,29319808829428677921341469),(1502,15503376519),(1503,3579082725447916797974),(1505,127558852821063),(1506,8892168412026620747834),(1507,133055538405577),(1508,133056410894537),(1512,34156139261164601313984526),(1513,12953551024),(1514,1458329),(1515,1089998115900219527),(1516,15503794326),(1517,12323141198251194712143),(1518,8892357580805304238225),(1520,1892487),(1521,1135040162575450333),(1522,9298249016766092837085),(1523,138554707419337),(1524,123615100291544634567647238),(1525,623994928667391433024531185832),(1526,16980443317),(1527,1072082975572320985181528924174),(1528,4462605538603796465946735408185484),(1529,1441220604597854264),(1530,12323370859288645460042),(1531,102815478497427),(1532,2072757),(1533,1135041812513849533),(1534,16980443349),(1535,1900713),(1536,1892521),(1538,14020966716625669070901),(1539,15101173963),(1540,85222285762590),(1541,76171255940843683138142408),(1542,133055538389193),(1543,114363102224523),(1545,123616834470152191827386402),(1546,34458075464564892649193490),(1547,1990803),(1548,117269494144196338226946082),(1549,4611978784841981575194),(1551,16308682899),(1552,122407096840658888262115334),(1553,8412728729037172129949),(1554,8412728721890346549405),(1555,1441187618846318617),(1556,122105197422654854925770786),(1557,309514329630133965006056054801),(1558,1085463729074946190),(1559,932356186829086859),(1560,34458075581661781965504552),(1561,1044962122311000233),(1563,94905289007702009469853725),(1565,15570739350),(1566,1657454962584191024),(1568,8265082710607321956496),(1569,873796744135131270),(1570,837765749099683982),(1572,37783101309046965024546833),(1573,127005942472854),(1574,7158124910807975280774),(1575,13892837511),(1577,1008859097048932395),(1578,1008926719497068587),(1579,801736951073947678),(1580,127008761307302),(1581,73148498426724169733521542),(1582,309519165923789295375412863002),(1583,8855274904080005603375),(1584,11031603344631304355874),(1585,15503843478),(1586,936862535705018507),(1587,1085473625619234989),(1588,127558852665510),(1590,73148498426724169733521551),(1591,127008760782983),(1592,12013715603),(1593,873799493921005706),(1594,132506655146150),(1595,1085492869622997168),(1596,14832804024),(1597,132506990543049),(1598,927828394320977935),(1599,13577312602188029493265),(1600,7600896314770914394139),(1601,8855274911783164182555),(1602,12322934001327489499150),(1603,7600923311624432263215),(1604,7600923336362504347663),(1607,8412584591307564245127),(1609,564559297937638673671957897362),(1610,57128607958316401283940490),(1613,8412526042313250930856),(1614,810742502202261534),(1615,134156526600392),(1616,864790096045736000),(1617,7084337941660231131200),(1618,1135039612819210412),(1619,7084391984856363483200),(1621,1080977169931051089),(1622,1080950780377014302),(1623,1085484071449370769),(1624,76171255850760693729411226),(1626,1634868793652772943),(1627,12322906976431257542726),(1628,12322906976431257542670),(1629,11208409223),(1630,96217939001479),(1631,87420973432966),(1632,11946811527),(1634,87420973490319),(1635,109412078534791),(1636,87421510402183),(1637,510083890325488161882828259462),(1638,1089973376754548886),(1639,2957607),(1640,1625855543258439686),(1641,7195099482442733838508),(1642,1135028616763613340),(1643,1040455770549117063),(1644,6457072074813548388382),(1645,1044962120163614886),(1646,8412728724089973784721),(1647,96768768532615),(1648,8892141388779454971934),(1649,76171255940843680185090215),(1650,1008923428546789520),(1651,8892141388778314014750),(1653,76171255940843680185082023),(1654,1974441),(1655,8892357587952868163778),(1656,1139543208419901470),(1657,95662813470735),(1658,126454441336862),(1659,981871585487577118),(1660,12765628834750780792858),(1661,12322861933837510909966),(1662,74055119180119577168830658),(1663,73148498570860252624437448),(1664,8043694749126906568850),(1665,1013423729169260689),(1666,11208310919),(1667,1900737),(1668,12765561280206010277919),(1669,134704335896755),(1672,1080981022584717456),(1673,8855450586257318068368),(1674,623994928667400459467789811856),(1675,1134975281925840971),(1677,116011430264982),(1679,1049465171109068994),(1680,1139516820946280621),(1681,96768768655499),(1682,1089973376754548902),(1683,8892344068353730928655),(1684,1089975026021990566),(1685,102815008669830),(1686,138554639777961),(1687,14094508216),(1688,27808651491857247890653210),(1690,4624946526731039330177480918401192),(1691,132506990534857),(1692,8929061897423448850567),(1693,4612208486566060294173),(1695,76472970675214403706912936),(1696,11946483758),(1697,1067455378080784550),(1698,116010960486579),(1699,8855419053355559501905),(1700,601696894136758918143689146432),(1702,73148498426729669305155752),(1703,8412728727938197422274),(1704,16175112368),(1705,73148498570856949995421830),(1706,12349202567),(1707,11843372707404541820988),(1708,37783101309056312685486140),(1710,133601804148883),(1711,73449327879534231757643840),(1712,13356005721448725102634),(1714,869281595943796752),(1715,8855450582408893153424),(1716,7158165459148681134218),(1717,7158124917955404873866),(1719,8265069165717538734161),(1720,37783101309046414865981457),(1721,8486484144393913065499),(1723,8412584591307564245134),(1724,1597599),(1725,12765628834200420999194),(1726,13355924648408021327914),(1727,9298023757610624966720),(1729,62266173752288553118916752),(1730,873801144060690566),(1731,72846488427326089177825432),(1732,62871780364736984255660168),(1733,68915893012529460567990440),(1734,132504104689837),(1736,9039985566143269421200),(1737,8486204904174586142811),(1738,1026923531391565992),(1739,708167596529302829295919685654),(1740,8412526040113757872262),(1741,869297544769167533),(1742,1135041812513841332),(1744,12322785372643577421855),(1745,76171255940843683138216136),(1746,599232499923529776281020448914),(1747,16309248135),(1748,1012654900665982928595003260938),(1749,1085463728873414798),(1750,842272647530389658),(1751,8412584595155989176465),(1753,13356171399),(1754,8412557571908487667847),(1755,11585118260681968443421),(1756,127005942481071),(1757,111225787599529898527817745),(1759,1135041810500378803),(1761,842272647530389643),(1762,846779546632274067),(1763,86871552278552),(1764,279805884750195533073965260814),(1765,12349489299),(1766,127005942497455),(1767,8523422685585539956886),(1768,16174817449),(1770,1013397337533513744),(1771,810742502202212376),(1772,304925071916087192722298581565389291347999),(1773,1026919682631098536),(1774,927840490828922958),(1775,16980517057),(1776,1035908187906162803),(1777,1089997563459879046),(1778,126458467868762),(1779,981870484633411611),(1780,10552519480646496935950),(1781,126456320385082),(1782,873799492578656390),(1783,101167150760104),(1784,8265123242997524987979),(1785,12322888955985366671374),(1786,15435980906),(1787,16242229354),(1788,32342160285471893740576790),(1789,96218407903275),(1790,1094501718279258287),(1791,1008905284121591904),(1793,711654509138894875),(1794,27505239328232134907518990),(1795,810742502202146832),(1796,1035926881885814886),(1797,32342123247851515010080785),(1798,12349489311),(1799,10551947470166701629457),(1800,133606300934345),(1801,12322780866295170981919),(1803,1441214007528095791),(1804,197919140020263),(1805,12953469094),(1806,8265069139324829949967),(1807,2914801762269296582678),(1808,1288072927291629590),(1809,2398328957001978265617),(1810,109412398870107956041179215),(1814,123315045737123898500644930),(1815,837770697841623155),(1816,91284746525813397331984424),(1817,13578388967448719925321),(1818,12766061180315008196639),(1819,50180425894263872336332128754988285986),(1820,157240296464410),(1821,5276061572045281288234),(1822,842269899086766219),(1824,932341891634380939),(1826,1085487920612253835),(1827,117570471193471488694116358),(1828,134156593717432),(1829,9298244508218662715563),(1830,1085497267669303441),(1833,34458075608697675394416658),(1834,73451135912689123716636866),(1835,16309035189),(1836,12987070839973862924305),(1838,14020088509750865256508),(1840,1360184397399375886),(1841,122406174417886809864421391),(1843,708169410360627974136431861807),(1845,11585037196439035723823),(1846,6368958896100940945220405467365416),(1849,1585335794821455960),(1850,837766299459616934),(1853,12685058214),(1854,10551947481162623344671),(1855,1089973376754507945),(1857,11142306355109513519118),(1858,11142189240628413808657),(1859,1734183115005848895502),(1860,1771099121151404851217),(1861,2398288419657529606161),(1862,96768164479022),(1863,2398346971401225904142),(1865,932341341543014539),(1866,2398346971400487747601),(1867,9298086840439994327101),(1869,132506654843053),(1871,1049431081818857606),(1872,1002758937318736161087940681743),(1873,1135041811104358579),(1877,842269349196734606),(1878,1022608598670017849016742961166),(1879,16175128760),(1881,96218610016398),(1882,8892357563211104788625),(1883,2914878330610391531537),(1884,1089951383434608743),(1885,7600923328665922953231),(1886,133056343293982),(1887,34156139337732942140547119),(1888,747778050492341194612722188326),(1889,9298140877039728304144),(1890,8265136755452319170704),(1891,9298239962829606625341),(1892,8855419025868774957083),(1894,32342344752912628957028366),(1896,8043708243427744768027),(1897,1089998118584795305),(1900,16980287672),(1901,32342123274879160088256529),(1902,15791088502777569320986),(1903,737839769391406242160554893322),(1904,1135023666880774323),(1905,126456924520550),(1906,6973711525362110013470),(1907,1080977168656080974),(1908,599235522865317664702025842832),(1911,1135026959979126877),(1912,8043645193034236928064),(1913,1085495066498629805),(1914,1026919682966642856),(1915,1288061931101593614),(1917,27808651491859996669722653),(1918,594273485399593135286726123578),(1919,708167596529302829302429630511),(1920,3579078221848289452046),(1921,1080966172666880043),(1922,5111761487559441564054505501360142),(1923,4543769838734523589023009973076015),(1924,7600896314764337471503),(1925,126036346428964465684217886),(1926,133056410804390),(1927,8855364976073895190575),(1928,1771099123350428139537),(1929,1288112510515535901),(1930,981883686357368922),(1931,106394327545113236149641304),(1933,133056343687246),(1934,856720401243413320762238025787),(1935,126456723038272),(1936,133056343572544),(1937,864778550166159376),(1938,8117553796212875042955),(1939,1288055334031769617),(1940,9298239962829606887517),(1941,12953460905),(1943,1135039061318017102),(1944,1089975026156241062),(1945,114857251103380087652335676),(1946,32342160285471891861487630),(1947,828761299496566952),(1948,708163969013848120570935500822),(1949,76169447916702588443394204),(1950,132502896582795),(1951,8486371572000918749358),(1952,8855364983771751915550),(1953,16308961427),(1954,16175128769),(1955,1044951124510441651),(1956,138554639917225),(1957,9298140900131283918875),(1958,1085481873164558512),(1959,8117414155483744403483),(1960,37783101309053562094321711),(1961,101715027345545),(1962,72845455256518530608226440),(1964,12953559221),(1965,12953493680),(1966,128108608151702),(1967,86447051521488347440865294),(1968,1135009369000632363),(1969,73148498539327906729279638),(1973,131956831314032),(1974,133057014972528),(1975,76170923687756981402411164),(1976,76171255940843680319340724),(1979,1035930730310557830),(1980,1089987120783999126),(1981,7637740263871517638790),(1982,1035937327380496551),(1983,6899798441129537486876),(1984,120407194820742),(1985,96217939001483),(1986,12550717587),(1987,34155954789203220348674062),(1990,74054823978158554413744268),(1991,1085463728873414795),(1992,72846193157824270782759051),(1994,132502896591017),(1996,73148498539320759098196102),(1997,72846193301955953345216706),(1998,120408268652679),(1999,11585361481450796834863),(2000,932347389192257671),(2002,114856808228355402682302542),(2003,936862535571259531),(2004,8966198610192550764744),(2005,4462655056206179551408873255616652),(2006,16309198998),(2007,73450656270311162935525526),(2008,13960339651),(2009,195),(2010,16175112400),(2011,1040445326396309638),(2012,13577312604388730609711),(2013,64475265903537215234865257121279500322),(2014,4462672394016633341968360865579150),(2015,4169432579004432842769),(2016,100954160811876113608917006),(2017,16308756627),(2018,109417084915114256768811050),(2019,1044903839201239100),(2020,896344759624399818668859056158),(2021,1094498969097773234),(2022,8855279415932480438384),(2023,1080985420899672264),(2025,14094573769),(2026,1080980472493310064),(2027,4169432579004432842799),(2028,1135039062525976672),(2029,7158178969948368552070),(2030,8855301943827094438029),(2032,1855545173246148655),(2033,91281500151110780208930858),(2034,1080990369238917320),(2035,34155069282441684479819793),(2036,510089330454440614311525269518),(2037,69521647356570215120437442),(2038,73148535509391543813816477),(2039,7158138437551722381450),(2040,16980443357),(2042,96768432914478),(2043,792726998207307791),(2044,1094475876534681768),(2046,8486340029207381065789),(2048,1288072926217814033),(2053,1040445326396350602),(2057,14020088509750529499165),(2060,1135040163179454675),(2062,123314123386405014953541657),(2067,264946674421302480245042307086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36da1aac2b3051d 0x85c6c5452793d6 0x112e338844a8a67 0xf341e885db11c9) (w 0x153e32f801c8a6b 0x5945668b01177d 0x248c64289048af7 0xafc4af8b428b17)) (q (w 0x90c1b483c68b3b 0x2faa2e4cd070656 0x3143398d9d167a 0x2e7c6cd8c671b5e) (w 0xbec5a385c9018e 0x3161958a5705e6 0x36fc6ce83ef160d 0xbcc69182430cd6))) (q (q (w 0xcbc05a80150656 0x7722e4cc0105f6 0xd0605080b10682 0x19b42ea83ef1dc1) (w 0x3cda2f8c32b0bd3 0xd042f8829f058e 0xcbc19582f30b92 0x31605880c504c2)) (q (w 0xa7c1a0c2c7018d 0x36fa2e4c2f31f2a 0x17243348ea31a26 0xcbc130832b14ae) (w 0x31605080b5018a 0xbec75c8a411dc5 0x17c617c81ed065e 0x37222fbca851fc5)))) (q (q (q (w 0x120448845fd893a 0xef44ee8e5c8903 0x212c5a9884e8c9f 0x2a6a335c849107a) (w 0x4ec2f846898566 0x151c6568b268be3 0x20fc425884f101e 0x213c656860a8d43)) (q (w 0x261c0c346a59096 0xcac7578ebc8d57 0x9842e446ad85f6 0x1f7c1c68e948d63) (w 0x1aee463893f104a 0x38216cc2d90a9e 0x1ec02580a3097a 0x153c35d812d1a3e))) (q (q (w 0x4743348d9d05b2 0x173c35680150012 0x3a433685d1018e 0xbcc3398eaf06ae) (w 0xcac52b86b105f6 0x36fa03dc32f0be2 0xb663348ea31f1a 0x34a403d835780fe)) (q (w 0x19b42e880c706e2 0x295c17982fb0ce6 0x4e419785f10656 0x1ab615280e880f7) (w 0x17c4130832f0549 0x1ac433980c48d63 0x140427546b18be2 0x1ac635880e88d83))))) (q (q (q (q (w 0x27dc14e82430bd1 0xcbc195866d018a 0x3162f8826100f6 0x24344238ecd1049) (w 0x2442361c54f1bee 0x1b1642589411e6a 0x210448e8f35120d 0x2102363c6c5111a)) (q (w 0x1b1c04e884b111a 0xa2e12f828a8d8f 0x10343348d9d0a19 0x17c400485cd0ba6) (w 0x19cc179832b0cda 0x2bf452245d385f6 0x3d0435046e19d92 0xf1c46446a19082))) (q (q (w 0xa9c15989731be2 0x1b8436386c510b6 0x27640cf46c5813a 0x207448281571f4a) (w 0x297c35086c511ea 0xfe433486790c8a 0x19b42dd85bd023a 0x5d41ab46a18b1a)) (q (w 0x174c06385e90d42 0x17c419782f305f6 0xcac52b813900f6 0xef20bac6730d62) (w 0x182c1abc8cb1d8e 0x1b544ac8a5b0e32 0x22f474b8b4e8ba7 0x174c7108901120a)))) (q (q (q (w 0x1a867108f2e8ba7 0xd5c307848d0b09 0x1b544ac8a5b0e32 0xd5e08e85d30d42) (w 0x1614286848d0469 0x47471086d50e82 0x174e6438900846b 0x19b42de8357046a)) (q (w 0x161211ac6691b3a 0x1ec1e38daf09a2 0x36fc1f98ea314ae 0xcac17d81750cd2) (w 0xacc6568b4e86af 0x20dc407884f071a 0x1ec35882351096 0x4e40ba86691d46))) (q (q (w 0xd5c19582fb05e6 0xcac3348dbf15b2 0x5d6339817500f6 0x5d211ac6c10cd1) (w 0x1c14420417586d2 0x388451a8e1286af 0x32ac6b7891e89a3 0x10ce21484328d43)) (q (w 0xf1c1218f0d0bd1 0x1ec17d866d06d2 0x19cc195832f02ea 0x211c16c86ba8d63) (w 0x28c1b4854f18b2 0xcbc08e806700be 0x1ac4074832b0be2 0x5d417d858d0272)))))) (q (q (q (q (q (w 0x243216cc673018a 0x92c6108073088e 0x1f7c71b81f900f2 0x20941c3838b029e) (w 0xef40cf8f27012e 0x27fc4c7806f008e 0x1794305879912ca 0x238443789250566)) (q (w 0x37dc463893f108e 0x17a4114854f1eda 0x19b42de85f1023a 0x4e435880e90656) (w 0x19cc062817505f6 0xcbc78682d900f6 0x19b20bac2fb02ea 0x1b0c48d42d98ba2))) (q (q (w 0x373c67545f18a9e 0x31c1a78ced066e 0x31e0ba82f305f6 0x247417dc4370f71) (w 0x14fc59d46b191ee 0x1f644a78e888d77 0x1f6411e891c8d87 0x1ea4410423d9152)) (q (w 0x241c48e892311ee 0x1202362ca5f1152 0x2524414884b013a 0x40d044819202) (w 0x256471c400182ca 0x1b8616280e88d8f 0x1c261048e5500a1 0x43a38ec49d08ed)))) (q (q (q (w 0x19b2393c60b0832 0x37c573472986a2 0x3034605472f8062 0x85c6ca47358442) (w 0x1d1e19b83331b36 0x3cdc690863919d5 0x19a462582170636 0x1d261a683370666)) (q (w 0x4e433a83a51079 0x191434187bf131e 0x24141bb8ee70cd2 0xe846dc83c71ee2) (w 0xd3410382c31a42 0xe964528749023a 0x23f46ee86530a9d 0xd3411082170cd2))) (q (q (w 0xe24649474b874a 0x234c1a68a570e9b 0x23d23a8ce1b01fe 0x23dc65580e50cea) (w 0x72c0da81cf107a 0x19bc45289050766 0x1d441e38e7b1e62 0x4741a683a50e96)) (q (w 0x85c73a43a58e92 0x3ecc0f4474b9936 0x2d4197834d1b96 0x1d2c13d8989053e) (w 0xf1c66f8a570bfe 0xc8c7b84751869a 0xf1c3a886690d16 0x13da3a8c34d1b72))))) (q (q (q (q (w 0x372c68387351046 0x8843348f710cb6 0xd3452b8039065e 0xe2469244f78592) (w 0x13de1a684f70e6b 0x35da39ac34d0e69 0x1cd433482990cb2 0x13de1a68a5709ee)) (q (w 0x19a414c86531aed 0xb0c27b8ff91c36 0x1d241d287510592 0x122a1d2c34d14ae) (w 0x122227bc3d307aa 0xfda22fc48b08be 0x172c2d8845f1736 0x253a329cb471a0e))) (q (q (w 0x194a39ac1bf0386 0x194e1a684f714ae 0x194c587823f0cd9 0x2102329c32f069a) (w 0x247c36187498272 0xecc0e7811d01d2 0x2c3c334868b0402 0x3a40e8834d1e7e)) (q (w 0x2102345c32f041a 0x1b0e48f894f1372 0x19a44f88cfd1679 0x2fc00a806b0d86) (w 0x4741a68a570356 0x1d460448039041a 0x3cfc33483230d15 0x3a40e8834d0ea2)))) (q (q (q (w 0x4cc434468b865e 0x1a2c05181d103aa 0x194e07480390ca6 0x213a293c52715c1) (w 0x1a2e7b087e7014e 0x1d461a68a510cd1 0x194c70d875581fe 0x1d8668d850e8ca7)) (q (w 0x94c47f46538ca6 0x320463e82e90f17 0x22940e781c3107a 0x194c78781d111ee) (w 0x23dc0ea83a501d2 0xe9407481d10ca6 0xbb408e8526874b 0x194e1a68e1b066e))) (q (q (w 0xd3470d8755066d 0x392430a8da48eab 0xbd417b831b1876 0xd2217ac34d065e) (w 0xd3417a83499e8a 0xc8c7248b0e85eb 0xd3417a8bd3062e 0xe474d8d9885eb)) (q (w 0xeda3cac333161e 0x186c6aa8675095e 0x3a6c14387390b66 0x2f4c3ca8f371de6) (w 0x24da1dbc34d14ae 0xd3452b83b705ae 0x3d241d2875505ea 0x55478842f5874a))))))) (q (q (q (q (q (q (w 0x263c6f48304876f 0x377c17a430593fe 0x377c1d242f5874a 0x27a453088fe8b67) (w 0x320463e8ef70da2 0x73c0e1881d107a 0x3a42d9890503aa 0x23da2d9c2f5114a)) (q (w 0x3a417a85b303a2 0x34243158e5c85eb 0x28ac3db83630b67 0x267c0b286d113d2) (w 0x1234780462b8a7e 0x262440e861b0112 0x17fc64d83a1050e 0x23dc6a888f50cf6))) (q (q (w 0xb441a68bd31bbe 0x3c6a3aac3a505ea 0xd346dc87550cea 0x1d561d282f505a2) (w 0x326c6b4827b0049 0x20f478d85ff16be 0x2f4c4698d510eaa 0xbd4168834d1b72)) (q (w 0xb446ef8d2d074a 0x3d6a3aac3a505ea 0xe9417a87a985a2 0x14dc328867a8fbb) (w 0xc40358b47169a 0x30453884bf0b06 0x326c14389890c36 0x20f4329821f0fba)))) (q (q (q (w 0x73c0e1881d0746 0x377c5e981d5120a 0xbd41688d51069a 0x1d5445288d3074a) (w 0x1d566908d3e8747 0x236c46b811d0af5 0x18e454483331146 0x19ec52f83b10ca2)) (q (w 0x2dfc07e814c8763 0x1a3c29b83eb0a0e 0xec433a8d9d0cba 0x10ac23e847f168e) (w 0x2bc05d861b1b0e 0x9ec4c482871416 0x1ea464d83a11de6 0xd345118d510eaa))) (q (q (w 0x8043a540fd85a2 0xb446a880fd0406 0x3544101874a81fb 0x3d6464d43b185a2) (w 0x12e430d82870762 0xe8c1a68a2301fa 0xe9417a82d11aa2 0x3cfc79585e881fb)) (q (w 0x341a17ac34d17a6 0xe446ff8331047e 0x8fe1a6839306d2 0x371411a8d2f1815) (w 0x196432d82970cf2 0x36641c883431cae 0x85c334821f0442 0x366c3a381750662))))) (q (q (q (q (w 0x2cba1c9c34d14ae 0x5d419883a38b62 0x2d1c09f850d1a5e 0xd3452682350cda) (w 0x4fe07e86790ce6 0x386c1d2c175066d 0x19dc09f43b1869a 0x288c1a4413f81fa)) (q (w 0x37446cc83910686 0xec46c680c71b6a 0x3f41a68a571bbe 0xec55f40fd827e) (w 0xe94198403b807a 0xd0e2e8861c827f 0x4fa1d2c1811979 0x32a1f5c21b069e))) (q (q (w 0x166c3d640cb88e2 0x15ee29886f88857 0x3dfa347c2b31e05 0x377c14446f982fa) (w 0xfc61f88c768e8f 0x3dda3aac3451595 0x5401847a98016 0x9612e80248063)) (q (w 0xf12384c3010e11 0xfbc7e743c58a8e 0xc9618083248f5b 0x2c1a3eecfb515bd) (w 0x1c1c5f147e59f66 0x20467d98d1e9017 0x365a411c19d1e71 0xfbc7d4482b833a)))) (q (q (q (w 0x155e2ad855690db 0x112243dc21f1f39 0x82c13e44498202 0x222e1eb8b4c84fb) (w 0x15ea397c0150e5d 0x1c1c605457b8012 0x22d63838da29137 0x3faa086c26f0219)) (q (w 0x165421f48e79f66 0x17f604885fc887f 0x3e21fac3f510d9 0xb241f240f9825a) (w 0xf9629f87ba8593 0x234158895f0341 0x29e15880a68f77 0x1432436c5c51949))) (q (q (w 0x56c410463b8c76 0x3bdc0aa8ad491db 0x134e6f384d29207 0xe8a489c34d1bdd) (w 0x19c45d243a3884a 0x2fe43728d250746 0x24661a68ed90cda 0x3b22490c0910fc5)) (q (w 0x23c2c781a10cf2 0x212c07e81d50fc6 0x395c7b7492b8386 0x3444214889b0baa) (w 0xd3433680fd08e2 0x2d0c29c8b68925f 0x295442385851ffa 0x153a498c93f0fbe)))))) (q (q (q (q (q (w 0x73c6f389338cea 0x25340cc8584927b 0x24f451b854f07f2 0x24f607e8471093a) (w 0x250e66a8e110a9d 0x1f9c3298585165e 0xd34336893d0f8a 0x2d1c322892f1262)) (q (w 0x3f40e181d5039e 0x20442978cd49263 0x24c441d858509f2 0xd34336847114ae) (w 0x70c0ea81cf125e 0x250c27c452f81fa 0x295c683892f0b0a 0x11c40e781d5069a))) (q (q (w 0x228c457892f81fa 0x24bc49d452f8a5e 0xd92297c52f11d6 0x8844f480e91e06) (w 0x320c1c286530da2 0x22cc2c789491096 0x73c0e180fd1052 0x32b4341458f8a5e)) (q (w 0x4004407884f070a 0x1e643c8898f0f6e 0x47432285bd18fe 0x1d845a3866d0576) (w 0x70c1a680fd1f66 0x24be2c7852f039e 0xaec24e866701d1 0x14bc1a6858f1146)))) (q (q (q (w 0xaee07e81c3106a 0x312c6dc80ff0e99 0x228c15d82211b9a 0x14bc1a68a57125e) (w 0x1b544fc84ec8577 0x8840748c7d1dee 0x1f9c6b28653041a 0x14bc15d87c50f9a)) (q (w 0x70c2bc80fd08e2 0x1f5a15dc1cf03aa 0x3f43f08b4b0cf2 0x35943e58c7d0fce) (w 0x15e407e84710f8a 0x8840e781d50386 0x13b61a682bb027e 0x1b5c3c78c7f1255))) (q (q (w 0x73c14986fb12da 0x341c2de84ed041a 0x4fc11080e918fa 0x70c0ea834d0576) (w 0x244a276c0fd08e2 0x14be4198bd30722 0x87429782a709d9 0x13b61a682bb027e)) (q (w 0x13b415d839305e9 0x15e633b8ce28727 0x4fc27683930722 0x19cc15dc34d0576) (w 0xe4448c82ba8723 0xe4633989188577 0x3df431e832f0a29 0x81c1008ce3161e))))) (q (q (q (q (w 0xe4e1a686690722 0xd345878ff919d5 0x37641d944ed8722 0x2d7c42086771152) (w 0x86c6718bd310d2 0xe4c27682030472 0x246c48f834d01fa 0xaec1c880e903a2)) (q (w 0x80c33a8ce28437 0x14521c9c34d0722 0x3df419785e91a16 0x86c4838393161e) (w 0x3a40e8834d0cd2 0x310a10dc2bb0722 0x86c70d83370276 0x3a40e888db069a))) (q (q (w 0x35c41cf421b8576 0x2743d58821123a 0xbb4454811d1082 0x386c1d8833718e6) (w 0x236c48f834d01fa 0xaec07481d11246 0xe8c28a43938722 0xd34083832f1a0e)) (q (w 0xe4c11288691b96 0xd3407481d10436 0x355453f421b8576 0x312c1d88a411886) (w 0xe4e1a682211b9a 0xe441a683891ee1 0xe7e1d8821b0726 0x323c276cc9517a5)))) (q (q (q (w 0xec41a68a571aaa 0x145610d839f1cae 0x334a276c3b109d9 0x72c3d1458f8586) (w 0x13b40d589c70182 0x1e9424c85e50b1e 0x21a44f788550f3a 0xe7c72b85151bda)) (q (w 0x386c1d8833701fe 0xe441a680fd08e2 0x37b207fc21b0576 0x19d4199843b0266) (w 0x1d2c67183a10c72 0xa645e9852f0646 0x3f4238839114ae 0x3fc334821f042e))) (q (q (w 0x86c15d8393069a 0xb0c4c48bd2873f 0x3fc10b8e571226 0x226a1cfc39f0436) (w 0x196c6e581e907ce 0xe441cf8ce319d6 0x87c1c9834d0cd2 0x143a07fc21b01fe)) (q (w 0xd3409c83331a8a 0x37c40b28b568437 0x19d41c9c471120e 0x35bc420854f123a) (w 0x247c3ec88a91236 0x86c07e84710576 0x22245f78798873f 0x20141e382a71536)))))))) (q (q (q (q (q (q (q (w 0x179441281c7073a 0x3dc42a7893f1336 0x11c4655834d0cea 0x3f40478391073e) (w 0x71c4998938838f 0xf1e08e8760838f 0x3f43a2898f2002 0x16f45a989148877)) (q (w 0x1294777866d086e 0x1b544ac8a5b0eca 0x32143b0811d0346 0xe7c1a681c70876) (w 0x71e07e808f0722 0x13b6488831109f5 0x71c07e839f08e2 0x71e0e3893b1266))) (q (q (w 0x39227dc9330fbd 0x1f9c27d87d7078e 0x3f42388cab038e 0x32da0e3c391073e) (w 0x296c33588490b46 0x15fc3b28769144e 0x3f42388705107e 0x24cc42343c78722)) (q (w 0x71c42383c709f7 0x11c41cf8cab0436 0x10dc45341c781fa 0x10ec33a8c851162) (w 0x22bc459839f0a9e 0x20d407e87cd011e 0x26020e3c21b038e 0x31f467186c3023a)))) (q (q (q (w 0x11c40748d9103a2 0x241c882bb01fa 0x4fc334820d01fe 0x2c9a10dc34d038e) (w 0x22344918d6f040a 0x19e452f866d0b7a 0x244c2978dc3054e 0x9840d68d9b042e)) (q (w 0x11c407f83910436 0x19a432282bb01fa 0x86e1a681c7027e 0x85c1ba83c30a5d) (w 0xe4450b8261018a 0x3fc0be834d027e 0x3146c88578818b 0x71c09f86690436))) (q (q (w 0x8fa062c391069a 0xe4407482f503a2 0xb3c29741c78576 0xd3409f81c7042e) (w 0xc8c50041c7818a 0x28452b8669042e 0xd341678bd301fe 0x9741d9421b818a)) (q (w 0x72c10d8e7b053a 0xe4416780a117a6 0x86e0e380c501fe 0x72c6b285271041) (w 0xcdc0df82ed023a 0x22a4064834d1c36 0x8040e58f3a847f 0x8fc1138af30406))))) (q (q (q (q (w 0x86c07481d11246 0xe4415d80c5038e 0x8fa062c0ff0012 0x253c78341c78762) (w 0x247c49181c70437 0x3f423880e903a2 0x71e1d883910576 0x386c0e3874d1b71)) (q (w 0x4400a834d14ae 0x86a07fc0c501fe 0x248c48f80fd08e2 0x3fc11080e903a2) (w 0x71e15d8391018a 0x5642a986290c95 0x39ac57a8a950d06 0x27a43bf87b714c2))) (q (q (w 0x2744204159870a 0x1bdc14782950e6a 0x81448e825302b2 0x22a40e381cb1042) (w 0x248c48f80fd041a 0x3fc11080e903a2 0x5661c882bb018a 0x2745a58679120d)) (q (w 0x74448e892301fa 0xaec1c8822101d2 0x71e0ac80c501fe 0x35bc6f8809117a1) (w 0x11c40df86790fb2 0x248c102891f01fa 0x88407481d1123a 0x14bc15382bb0722)))) (q (q (q (w 0x56406280ff043a 0x1e3c6b78a9a840b 0xa4c410896d0396 0x814420809d038e) (w 0x564297891d054e 0x3a40e8891f1246 0x3fc106821d0442 0x11c415d8391018a)) (q (w 0xa9c65240c581fa 0x1ce409c88411c3e 0x8346da80fd051a 0x31c199811d027e) (w 0x295c0628ddf1b1a 0x14cc51140ff869a 0x4fc0628a5705a2 0x74407f4159869a))) (q (q (w 0x21b207fc15901d2 0x34b43ca41599d36 0xccc01c873908a6 0x2f4c0628ddf14ae) (w 0x21744544039869a 0x8f448e81bf1082 0xa3407e803905da 0x8340e88bd306ee)) (q (w 0xd341a4403981fe 0x39241f141c7818a 0xd340e38ff90636 0xb5c16e8913051a) (w 0xe60e88039018a 0xd3416b82dd1ff1 0x38843a44205818a 0xddc735870f0dae)))))) (q (q (q (q (q (w 0x386c176820517a6 0x22a41a68337023a 0x3f40e8803901fe 0x349406683e2840b) (w 0x31407f834d040a 0x246a01cc1d10072 0xe448e40cd8cbe 0xbf4658403983a2)) (q (w 0x762083c1e9020e 0x36c0168ce5176e 0xe844c482870c36 0x288c07e84710402) (w 0xd3401c80e905a2 0x3d641d9402d818a 0xe40748a231bbe 0xb4062834d01fe))) (q (q (w 0xe74164891283a3 0x11c46aa81d10396 0xe40748a2301fa 0x72e016834d018a) (w 0xa845298f591bb5 0x288c52b802d0396 0x31401c80e905a2 0x654706402d869a)) (q (w 0x295c15089891bb6 0xb40da8a871446 0x3fc01c80e905a2 0x72e062834d1bbe) (w 0x133c1f48469020d 0xa1c30d8bab1882 0xccc19b81951226 0x35540d581a90162)))) (q (q (q (w 0x6fc0da8a870396 0x3a41688a23005a 0x3f423880ff0072 0xb60628ddf069a) (w 0x13e458384bf1115 0x36e40e180c1002a 0x11c416881d507e2 0xb40628a5701fa)) (q (w 0x71a01cc34d1aaa 0xe2207ec0c505a2 0xb7416b8913065e 0x1d8207fc0fd018a) (w 0xb5c07e80ff018e 0x3141a68ddf14ae 0x31401c8c2c81fb 0xe607e8bd304f6))) (q (q (w 0xd3452b8d8d018d 0x1612063c0c51bbe 0xbf43a840ff91ce 0xe41a68a871a9a) (w 0xc5c0e780c70766 0xb407e8bd31bbe 0x31c1d98e9b018a 0x73c0628ddf062e)) (q (w 0xb607e8bd3005a 0x174448983230cd1 0x3f45e980c51a0e 0xe458740c7869a) (w 0xb40ac80c70402 0x3146ef80fd17a6 0xbf4528402d869a 0x80458782071a9a))))) (q (q (q (q (w 0x2c3c1b486691d36 0x1f6201cce9b0402 0x3ecc54440c58726 0x18dc3f240c78c36) (w 0x19a432880c70cd2 0xa1c5d58e9b0412 0x372c6f140c78502 0x1ec14f821f01fb)) (q (w 0x19e411a8b0680f7 0x1ec00a80111492 0xe4140827b1756 0x1ee0638e9b050e) (w 0x1ee03d83690665 0x31c03d82071999 0x1034445850c820f 0xa220acc4b9097e))) (q (q (w 0x33945fd83a90be2 0x41c09c81590cd2 0x186c6168089018e 0xa1c5d5802d0412) (w 0xa0413d829f043e 0x3f20acce9b0072 0xcbc10f81590142 0x9ec6168107053e)) (q (w 0x3a6c1408039018e 0x11c41ca867a81fb 0x1ec016813901fa 0x77207ec0c7020e) (w 0x102405a8de3024e 0x566016861b0972 0x19c46728bfb0cd1 0x642af8448832b)))) (q (q (q (w 0x65405084c31bc6 0xa0430d8bab0412 0x3a6c13d8287185a 0x1ac4458536832b) (w 0x132c2ae80c10062 0x19c41d78195097e 0x30b4140861b0412 0x87c0ac827b050e)) (q (w 0x31c083807b053e 0xa1c01c8c2d0502 0xb407e8e9b04f6 0x7f2018c1070272) (w 0x13f201cc13b0266 0x22fc46088bd1de2 0x31e294852480f7 0x3f66bb82cf0181))) (q (q (w 0x41e61982430431 0x1f5a0acceab01d1 0x1f343e787e7162e 0x213c58b8836832b) (w 0x22920d4c83f106a 0x6d641e88f502ca 0x2c720dfc1651af5 0x19c0c541c78472)) (q (w 0x251421b836c8317 0x24144278915116e 0x247406288a88397 0x302062c84111ee) (w 0xa920e8c00b0022 0x22463e80e904b6 0x76668b891483ab 0x2240ea809d02b1))))))) (q (q (q (q (q (q (w 0x25240ec858a83ab 0x1ac44834201920a 0x2a1417442059082 0x92c7fb421998fa) (w 0x8e624680508437 0x8f6368877f1af9 0x6563ec8cab0329 0x35f211fc7af0f09)) (q (w 0x20fc41a884904a6 0xafc3e3427b907a 0x6a4144c8371096 0xa7670e88408353) (w 0x240215dc53f1209 0x22da164c84b013a 0xb3e51c8815071a 0x62e02f818b0335))) (q (q (w 0x22fa15dc2bb11e9 0x3cf47c842d79afe 0x4ec1978c431a46 0xbd6166834085bb) (w 0x3cba0a3c1470549 0xc5e307860b0932 0x2162191c37f1689 0x3a2197c17f02f6)) (q (w 0x126445e43418566 0x126445943499196 0xd0e1668342869b 0x15f42c084931c59) (w 0xe4609c8dc6870b 0x2aa2139c41704e5 0xe762008a891f4e 0xe7e343871106c9)))) (q (q (q (w 0x339c1d0cbd503ad 0x197c42685ff184a 0xb4423883b108a 0x1c643858e6a8753) (w 0xea41de80e905da 0x212430d82a719c2 0x19dc41a837f0bfe 0x33d4426866f109e)) (q (w 0x16121d4c02d106e 0x1ec21d7c6130fba 0x10f427f8fcb0a0a 0xebc6968c9d0b0a) (w 0x213433785ff0752 0xea63d3883b19ea 0x34dc575868d0b09 0x16121d7c3ed07de))) (q (q (w 0x2d040288cf10c0a 0x21141d783a90763 0x1a343ee43a99076 0x173c27c43af8c2e) (w 0xea41d88585075e 0x19ea1d4c83b108a 0x94c74743af8332 0x35c05480e90f8e)) (q (w 0x19bc42743b18112 0x1c0c17883090d0a 0xd841b280f1000e 0x1c6c011870b0f6e) (w 0xef453c86f50e32 0x20bc41c82530562 0x32b2003c8490c42 0x19547e5850f05ba))))) (q (q (q (q (w 0x1e9c44182a70646 0x1004150884f07ee 0x303c3378445080e 0x1c07484870912) (w 0xec441d88450f8e 0x14e40268849182e 0x10044f98c23059e 0x20d401688370af6)) (q (w 0x20ec42281870cee 0x2ab43b880a901ae 0x118454f4007982e 0x21140c384870912) (w 0xb3c1d840a99076 0x19dc60b8837106a 0x308c4f98849005a 0x211441d8aa10332))) (q (q (w 0x2a63d680a88543 0x2a415083ef000d 0xb469d8836800f 0x19b4332833b0c8a) (w 0x15744278e11101e 0x1c0cc855b1542 0x1e29c883b108a 0x17143848bff1939)) (q (w 0x1c6a054c007158e 0x2f94425847b1e16 0x20dc1c685390152 0x213c611880f005a) (w 0x3af4422883b13e6 0x1c2c183a88153 0x2c6430140a98152 0xb767d989f28543)))) (q (q (q (w 0x19cc17581cd0755 0x198c34883c1063a 0x70c07e42f18486 0x33740c38d3505d6) (w 0x166400680130416 0x8cc76c85850486 0x17142cc82dd05e2 0x382c47f400d8b96)) (q (w 0x1d1423b87d5107a 0x3f677e8c7d060a 0x207c3eb84d3146d 0x3a407e883f11ea) (w 0xa9c0e781c30586 0x3f62c280df091a 0x26f20e7ccff160d 0x16340e782210632))) (q (q (w 0x81c1f984ad07da 0x19c433980df05ce 0xa142c2866f0d22 0x409c41f40df8502) (w 0xfe45d241cf9092 0xfcc25680df01fa 0x161433786710ce6 0x8242148b7a81bf)) (q (w 0x8245e383f681fb 0x1a4406f80fd17fa 0xa142c2866f0ce2 0x18545fe40df8502) (w 0x161410480df19de 0x3ecc1fb40df9f66 0x37c2b185670412 0x197c47140fd8b96)))))) (q (q (q (q (q (w 0x2e92161c8ef0417 0x3f416189f3084a 0x156c33785630412 0x37e06f8ff101be) (w 0x229c0ab8e031029 0xdf445e40fd9bce 0x2a140374209903a 0x232c43b892d11d2)) (q (w 0xb7636387188587 0x1832178c49d0769 0x1ac7db43058566 0xc2637f89f10912) (w 0x232c3e78a851b75 0x15fc139857c8633 0x1c643b283bd0776 0xdf436889590d92))) (q (q (w 0xea633a819884e7 0x2f9a1d5c6770039 0x11642ed43b18c42 0x119c21343b388a2) (w 0x2a2406a43b59376 0x1adc30743c187ee 0x43a1e1c41d083e 0x273423d43c78b4a)) (q (w 0x107e5738a8087c7 0x1dfc291862d1af9 0x22f437b84371456 0x233c290829502ce) (w 0x27f407488c90ce6 0x29347c2820d0536 0x22ec125806903d6 0x10a60d786dd0112)))) (q (q (q (w 0x3a6c46083e51195 0x148445e80c30382 0xddc00881391576 0xf941108f2087cb) (w 0x19e465088cf117e 0x8ec1ba831d0ce6 0x19dc4648a4d05f2 0x2dc218ec9a7006a)) (q (w 0x232445f843702ce 0x22433988cf0cf2 0xc7405cc0b90272 0x2fdc05c4167934e) (w 0x2e609c89a702ce 0x2e42148679117d 0x2e609c8677119a 0x24fc1c68f511271))) (q (q (w 0x15742ad8539104a 0x24ec2e78fc682cf 0x24fc412838d02ce 0x238c2ad855d1542) (w 0x3a7a0b3c539124e 0x19bc16b42498492 0x59429542d78cea 0xac4046806e863b)) (q (w 0x24fc1c6882487cb 0x1f8c046884a8853 0x112619d813e8877 0x246c4578053127d) (w 0x2582228c8e1124a 0x34e2229cbf312b6 0x247d044598016 0x12b6159889288c3))))) (q (q (q (q (w 0xa7a269cf7d0a25 0x13f610f825b058e 0x111403e8c0f00e5 0x3a203ec0a315ce) (w 0x197c41245158162 0x14a61018a0e8a4f 0x14be4258c49106d 0x2fca299c6750039)) (q (w 0x69c56b4553939a 0x158e337801c834f 0x159e24685850d41 0x15e63f082bf1191) (w 0xfdc211863b174d 0x29f45948a3310ea 0x17141808d51076a 0x24dc2cb8c74876b))) (q (q (w 0x160e22f83f68af7 0x2a222c5c8510331 0x163e0cc858b1692 0x1f9215bc5d1056d) (w 0x29c4262859789c2 0x165e1f78596898b 0x1f0a2cccfd30fc9 0x14c42c45d19892)) (q (w 0x1e743b187170f4a 0x31243ec45db93de 0x160a2f4c1b30d42 0x2cf427084071392) (w 0x13842d787b28b07 0x17c613089f68b5f 0x22a301c73d18fd 0x35f4439403f807e)))) (q (q (q (w 0x1292045c1e303ce 0xbfa0f3c2b512fa 0x89c503831b027e 0xc6e7578b0f0cd2) (w 0xe2c0758163003d 0x68c0d080d1180a 0x1ae43db8a63077a 0x1dbc3b38965131e)) (q (w 0x234158853f0afe 0x129618a8a02803f 0x52624580710291 0x392a07dc0fb2039) (w 0x8845fb46058b8a 0x2e4c3ab8ae48c27 0x18a60478ac48c2f 0x3606f82a10019))) (q (q (w 0x2e60168ca70171 0xa7c66b82471a91 0xa86110802d1b72 0x99c0fe8c4318e1) (w 0x163445d806918de 0x8841c44639805a 0xa8c77a802d110a 0x8844628ed30c72)) (q (w 0xdbc01688850b1a 0x3bd46918fee8c73 0x88446288bb068e 0x163431c8dcd1646) (w 0x1c7231cc02d110a 0x22f43e786038c06 0x4cc42c80b50142 0x26f42de859f137e))))))))) (q (q (q (q (q (q (q (q (w 0x16342a5819707f2 0xa7c15389f70112 0xb444282210c72 0x180c62c88bc8a97) (w 0xbd416288cb0f9e 0x312c50183151942 0x41c04482a70a96 0xfe431c89f7053e)) (q (w 0x16344de81970b7a 0xb44428221118a 0x152e33788ce820f 0x2ec05a8c1710b1) (w 0x18e60168885020e 0x22fc0c58b4b102d 0x19bc33a83a9119e 0x19dc0098e7b063e))) (q (q (w 0x7440608d23058e 0xcc45e88c5106e 0xb46af4033805a 0xbd431f82a08c77) (w 0x91c0198a03062a 0x18ec31c88c9118a 0xb44428221020e 0x62c677807a8067)) (q (w 0x142c1d486750a12 0x39ec190831f1406 0xb1c33b801305ee 0xdc0608f3d1a46) (w 0x231445d80330e86 0x41c31d81d1106e 0xb431c88850442 0x36e417b82f48067)))) (q (q (q (w 0x2314019807b9b9a 0xce0168107110a 0x152c6b0877d1715 0xdc2c387430b7a) (w 0x348c125885919ae 0x23244428221053e 0xde01688cb020e 0x289c65c894d117d)) (q (w 0x31fc301878f07f2 0x1f3c465849d0b7a 0x1e3c54d854a8183 0x1d0c1fc871d144e) (w 0x41c46482a70182 0xcc465849d110a 0xb43e78639117a 0x41c31d81d1006e))) (q (q (w 0x232c24e88850442 0x1f3c31c88bd0066 0x9046fe4033805a 0x9e408382eb05b6) (w 0x88401982a313ee 0x2fc201bc02d110a 0x146c01689a70752 0xc7c73d806d00c6)) (q (w 0x3284462807b068a 0x27dc13c8037059a 0x41c11080330546 0xbdc7f7802d110a) (w 0x9e401b82cd1942 0x22ec01989f70546 0xb408388850442 0x101c04788bc8067))))) (q (q (q (q (w 0x90c09c8743106e 0x224151802d038e 0x23c41b40378442 0x3fbc28d8139117a) (w 0xdc65082f71406 0x2244fb82a304f2 0x88445d87cf0066 0xce083802d110a)) (q (w 0x41c17b83471b99 0x221416282cb1942 0x3fba01bc033005a 0x348c111885905fa) (w 0x41c0198037053e 0xb445d88850442 0xde74d83ac8067 0x161467784e10b31))) (q (q (w 0xe743f740639322 0xfbc1ce407b912a 0x200c031854e8183 0x2f9a083c8050ff2) (w 0x200c08388e70752 0xfbc03d8be6820f 0x75a03dc7f91006 0x2fa0c5c0b3005a)) (q (w 0x1fbc7e181d705a2 0x301c24380d90316 0x264461183f70aee 0x12e437f807b1a9e) (w 0x1ee40181070ff2 0x19a419587a71f95 0x1ec27f85050a1e 0x20142a781071322)))) (q (q (q (w 0x41e203830880f7 0x2e920c5c94d0b1d 0x143427f818b0aae 0x162c5f2418b8b0a) (w 0x16140c584051542 0x62e3fc807b1006 0x1ea111c2ed1b99 0x62c5388a7d172a)) (q (w 0x1ee3fc880300f6 0x153c402418b8cde 0x1ea123c18b0487 0x37467742798ce2) (w 0x1fe44018bc913e6 0x62c13c824700f6 0x184c5f087ee80f7 0xe9401d8ee88317))) (q (q (w 0x144c03d87ef189e 0x4e40e08a170a1e 0x91c60b854e848f 0x4e450b818b100a) (w 0x153c01d85128317 0x5e43f78b2d100a 0x14843d4403b8256 0x91e36e8a110186)) (q (w 0x4ac064803b035e 0x1b743f7403b8316 0xee01d8dd484f3 0x2f6a150c66f1019) (w 0xbf603a82d18e8a 0x6ac05987fb093a 0x5f43fa82b30112 0x240e087c31a56)))))) (q (q (q (q (q (w 0x20240c587f10076 0x175c403403b80f6 0x14e42c2848d09e6 0x26cc4f1852b112e) (w 0xafc57b837d0e32 0x1f0c26a87fd0fd2 0x143c0a7817f02d6 0x1fd409c89a70382)) (q (w 0x1ec404803b0fe6 0x6ae09c82fc8317 0x1fec3f88a91093a 0x2cc05880670f86) (w 0x20240c58089013e 0x30a058c7f500f6 0x143c7b1900b0382 0xec3fc86dd0a26))) (q (q (w 0x62e14680b10256 0x2f6a13ccfc304f1 0x1fa457b8719144e 0x1f0c3fd81b7093a) (w 0x62c07481c11442 0x1fd403d880904f2 0x2c4095803b0fe6 0x1ec40482bf134e)) (q (w 0x90a0c5cdd50fea 0x1fbc0c48b2d1b4e 0x4ac0db850f020a 0xee0c5803b0162) (w 0x8402a82ef0d45 0x3bdc6db802186ca 0x345202ac15515c2 0x16f455e86651736)))) (q (q (q (w 0x161415f848d1606 0x1fa40e68fed0f86 0x1c644ac870b00aa 0x1fb4406837f08f6) (w 0x20243fc88030fee 0xec3f587f500f6 0x15600e865f100a 0x1aa43f88e0b0ff9)) (q (w 0x183c2de8bfd137a 0x202415f803b0fd6 0x36e2058c7f500f6 0xf941df80e90676) (w 0x1634058879912ca 0x161415f848d100e 0x1fb40e6856b0f86 0x1ec40488010fee))) (q (q (w 0x37c01d87eb0fea 0x2c66008bf91bae 0x2b8477b802106c5 0x11ec38c89590e16) (w 0x2c43f4837d02aa 0x1fb432f880500aa 0x1ec40487f90fee 0x7401d87eb0fea)) (q (w 0x11942c540218fe6 0x16bc2e583f71542 0x1561bf85391f8e 0x1fec3e1862905c9) (w 0x194419d889919ba 0x1fe440186650cda 0x1fcc010803b0fd6 0x1f0a058c5850fea))))) (q (q (q (q (w 0x16bc5818cdd057e 0x161424680b10b7a 0x200c337880d00aa 0x843f987f50ff2) (w 0x342202ac07b1012 0x143c26a85850a72 0x25843e1811d0976 0xec3f587fd1c1e)) (q (w 0x19d44f189590fe6 0xcec37240b18042 0x1c645c983bf101a 0x1fcc3fa82b30162) (w 0x2c603d88090042 0x226429c8b910541 0x200c38c87b507ea 0x1fcc3fa807b0ff2))) (q (q (w 0x121a095c0550042 0x19d405a87fd1c6a 0x14e437f8c170fde 0x200c1fa8899030e) (w 0x1fcc01d87eb0ff2 0x3a402a807b0042 0x2c609589e30162 0x20342468cdd0ba1)) (q (w 0x201c1d4866f0b0a 0x1fe440183f50162 0x1ec40487f30fea 0x201a010c02100aa) (w 0x8202ac7b7152a 0x15438d40b18cee 0x14e440487f908f6 0x1fd403d8243101a)))) (q (q (q (w 0x3fb412140558162 0x1541c687e90162 0x1fd43fc8803101a 0x8202ac0210ce6) (w 0x88409f412b8ce6 0xf941df80e90676 0xafc54d879912ca 0xacc2f880e88317)) (q (w 0x293c1c687ef09e6 0x73466e80db0fd2 0x201c2f2818b0f86 0x2c42a7880517c2) (w 0x1fdc3f68585091a 0x1fd43fc88031002 0x2024010803b0fd6 0x154095880d00f6))) (q (q (w 0x23c5be90008043 0x15601680208077 0x283203dc53f09d1 0x143a058c53b0a7a) (w 0x234481412b9a16 0x90e25c84868317 0xf4c1ea8ab911a5 0xf5c1f387e484f3)) (q (w 0x6647088aa08543 0xc2633b854e85cb 0x7218ac6a10e45 0x2b1c2bd431f983e) (w 0x14bc41a434580a2 0x213a1cec84f0f8e 0xdfc1b143a5995a 0x157c79243d582ca))))))) (q (q (q (q (q (q (w 0x266c41243e7888e 0x22bc49f893907ce 0x262c26f86790ce2 0x246c2438957091a) (w 0x28c49388e31a06 0x1196722893b088e 0x22bc49d8c5d1271 0x13a6338893f0cf2)) (q (w 0x13a448d84bb1545 0x119623280e91c8a 0x72274c9211201 0x188417f44e589ca) (w 0xbde17b801c85ff 0x1972282c6430039 0x18842c6451b8c42 0x152e31a801c8a5f))) (q (q (w 0x72275c62109d5 0x18f400e44e189c2 0x155e320801c8a9f 0x19ea2bbc6370039) (w 0x194400e45878c42 0x16363108abc8b17 0x722c7c6211749 0x18845f245af94fa)) (q (w 0x17c63108bc88ba3 0x2f1a314c62117ad 0x305c00e46358c42 0x17fe2ff801c8c6f) (w 0x1b3231cc62118b5 0x188444d463b8c42 0x18fe3108c6c8c7b 0x338a320c6211015)))) (q (q (q (w 0x1b9400e46438c42 0x194e3108f1a8ca3 0x7232ac6211cfd 0x18847cc43f587ea) (w 0x199e7a1801c8cbb 0x72335c6211ef1 0x18846a9466f9f5e 0x19de3108ed28ceb)) (q (w 0x22d20ccc1990039 0x188480c467b8c42 0x13e310804e8d0b 0x72346c62119fd) (w 0x18846ce46a39466 0x1ade563801c8d63 0x7211ac6210469 0x188478646c38e12))) (q (q (w 0x1b0631086c08d8f 0x72115c22b0039 0xea400e4007800e 0xb5e16b801c8753) (w 0x1162262c4c50039 0x160c00e44598c42 0xc6e310831a8b07 0x72366cac30039)) (q (w 0xed400e46e59f5a 0x165e2cb801c876b 0x3fb237fcd5d0039 0x18c00e47038c42) (w 0x95e310825680c7 0x72172c2e50039 0x254c126401d868a 0xd164cc88b2849b))))) (q (q (q (q (w 0x2444487825306a9 0x2cac4644621914e 0x1c2645f8837113e 0x1c3e1a8877901f1) (w 0x19a45ea812d0255 0x197c18f412b86a2 0x31c450147119236 0x1c4609787110e6b)) (q (w 0x71609b8cbb0389 0x71239ecd6709d5 0x5f465f41c5816e 0x148a3a1c1c502f2) (w 0x278c21b84cd1b26 0x1c644868927127e 0xeec32f8df50ca6 0x13541ba867306ee))) (q (q (w 0xcec28782990536 0x2fdc1d58217140a 0x293405c861305f2 0x32fc09881af1442) (w 0x3e0a0e2c743038a 0x4a0e2c1c50e86 0x285214cc2cb058a 0x28540f442f982d6)) (q (w 0x177a3a1ccbd1432 0x22bc4238437047e 0xd8211fc65f121a 0x188e31786230f92) (w 0x1a9c3da887d06c1 0x188c2ee87850f82 0x19c4457893f06fe 0x197c01688c70cf2)))) (q (q (q (w 0x8fc08e867486c3 0x24008806d1f06 0x92c329826704c6 0x148c3128680847f) (w 0x119c27c891b0a7e 0x19cc536893f07da 0x1f043ae87b5047e 0x243421b85df0f06)) (q (w 0x166c32f88e306c2 0x178c125865304fe 0x92e34687e4847f 0x10aa11fc23f1be9) (w 0x14bc11086770712 0x18121b0c27f04c6 0x8fa1f6cc75052e 0xd1c18d436186c2))) (q (q (w 0x1804578842b15e2 0x241b0867304c2 0x98611f852f04fe 0x8fc29783ed04c9) (w 0x98413386730c02 0xf1440b423f84fe 0x10aa130c8c9117a 0x180423383430bfe)) (q (w 0xeac2b1826314da 0x3fba11fc27f047e 0x99c1b783e90536 0x303c1328463090e) (w 0x9fc11f8a6d095e 0x98c6ef80ca84c7 0x303c13340cb847e 0x2cfc30084670ce6)))))) (q (q (q (q (q (w 0x32e13f823f0196 0x3a211fc6730255 0xb411088bf0c42 0x1c9c3064263841a) (w 0x99e32f856284cb 0x3fbc432803918e1 0x9fe46b829f1a46 0xa9c162800d0629)) (q (w 0x102c4d285bd04fe 0x19dc1a38f150b6a 0x244401688bf0676 0x158c29785bb0ce6) (w 0x363388267121a 0x4e413fc66b0a1d 0x3a4129846b107e 0x16ec4d288f5001a))) (q (q (w 0x22fc48888a7121e 0x19cc133890d0676 0x19c401685630a5e 0x25b47f080e8801b) (w 0xcec00682630442 0xb445f89110ce6 0x363388267121a 0x195c33683a30b1d)) (q (w 0x207c2f1856d0d22 0xddc1bd837d04ca 0x1ff44c98e17184e 0x1e3c1598ba90256) (w 0x8844b680e90e32 0x242c2b1852f04c6 0x229c48888d710c6 0x243401688bf0ce6)))) (q (q (q (w 0x98e006867104ce 0x3413183891c5d 0x116a006c5630ce6 0xb446342638946) (w 0xa041d642678cbe 0x35616980d48503 0xc8a162c091204d 0xea18ac2a70bc6)) (q (w 0x66218dc959144e 0x16bc03143618aba 0x1c621d6c36119de 0x132430f43c58636) (w 0x17e41ae83e98b9e 0xfb612e8e4086bb 0xd62205c8ed120d 0x1c4a1acce170566))) (q (q (w 0x12b413b82370616 0x126458589931c2e 0x1da452d876f12ca 0xc842bd42378882) (w 0xb341638eaf1652 0xb3c55288ce8857 0x119e3da8b9088b7 0x9bc12c44c992ca)) (q (w 0x157609d845889f3 0x161405480c1000d 0x2ab43b881870e0e 0x197c38383d70202) (w 0xf5c0c38107108e 0xa2425940078e0e 0x212c2c2848d0976 0x1c28084ff1322))))) (q (q (q (q (w 0x19a2003c02d106e 0x211c144c6c7065a 0xa2464f44b38cbe 0x138428084b28adb) (w 0xb400381dc8967 0x26347cd459b825a 0x14c2060c7070182 0xe72298c7071316)) (q (w 0xeac298897b0ac6 0x210422384eb1092 0x12cc060802d000e 0x142c0808aad0ee2) (w 0x262c242400787ae 0x12cc003859b0146 0xf5c556850b0ee2 0x27ba003c7070202))) (q (q (w 0x3e6c2b1852d1746 0x1c641d584e110aa 0x1e340d189590cbe 0x28c5b688591f6e) (w 0xf5c08e848b0112 0x1c1c556802d0202 0x182c2f282588183 0x22bc34c85a50dde)) (q (w 0xe760f08b931156 0x9b41ce86510d15 0xcec185804d045a 0x385c05f89b90106) (w 0x296c1468a931326 0x68c4ac87190daa 0xbac14f426d8112 0x2a3c0f581fb0072)))) (q (q (q (w 0xb408083d7016a 0x158c7b041fb955a 0x230445f889f01ca 0x12340c3826d0106) (w 0x224556802d023a 0x120c38383ab1f36 0x9b6074802d12a6 0xdfc19d86511291)) (q (w 0x232c45989c11486 0x2a14044811d04da 0xeac7cd802d01d2 0x28fc634426d8e0e) (w 0x8347818a5b073b 0x68c4dc80830daa 0x13941368107091a 0x2a14044811d0756))) (q (q (w 0x30401681fb01d2 0x1c1c1eb8f9b000e 0x22bc1298df4820f 0x290c224826d8cbe) (w 0x83432f8257118e 0x41c01689b90106 0x3e6c0fd80e9150a 0x30401683d7023a)) (q (w 0x41e3838089000e 0xb44e0837717e1 0x7ee08e8007025a 0x7ec465839d118d) (w 0x1b5452d802d1572 0x3a44dc820d0346 0x30bc033805f0cbe 0x1c060850309fe)))))))) (q (q (q (q (q (q (w 0x41c270811d0112 0x4b4016848d03ba 0x41e24180070182 0x41c5428ab903b9) (w 0x4b40168c2f01d2 0x290a083c0070182 0x37b414f833b054e 0x2a3c0f58859017e)) (q (w 0x4740448107017f 0x2ab4016810107ae 0x227a060c0070182 0x30424541078612) (w 0x7ae0b288788183 0x7ee3eb87cd163e 0x6c3ef84470612 0x26844574257885e))) (q (q (w 0x183a184cdf50cbe 0x2a242078f03078e 0xf5c18484e107ee 0x4fc38381e3091a) (w 0xcec0538e89041a 0x27e452d8e230616 0x1b5435a80cf04ea 0xac4246808d1e4e)) (q (w 0x29e26a82571d2a 0x23445f836d020d 0x21643e788c7088e 0x10bc01684d5014e) (w 0xeac3608288814f 0x22fc046836d113e 0x111c21784d50f9e 0x117c01680a71f6e)))) (q (q (q (w 0x47408080070912 0x33e0608aad07ae 0x167c3638ad30b05 0x7ec11a83aa820f) (w 0x41c1068e8b065a 0x29c7db8447019e 0x122421784d507ae 0x1c55680c108be)) (q (w 0x2582053c11d0202 0x3a4c3c440cf83d6 0x27dc152832d0912 0x2ab41eb8c4d00e2) (w 0x30405380e90202 0x22403580be814f 0x4041eb811d014e 0x3045568007005a))) (q (q (w 0x138423183c0814f 0xacc3ce865f0c36 0x11f45b68a43054e 0x1c1c3c683d70112) (w 0x262c32f84e0817f 0xf5c7db878d0912 0x2fc3838101155a 0xf5c08e88591f6e)) (q (w 0x2ab4003802d0202 0x1e19d80a70182 0x41c05fc501193d 0x12244c584bd096e) (w 0x29c051832d07ae 0x15b2003c707000e 0x12f425b84e10a02 0x28c1eb84891316))))) (q (q (q (q (w 0x1c6f68707014e 0x142c08083d7155a 0x116c167889e800f 0x1f64761857e814f) (w 0x40619d82348183 0x41e48a80cf116d 0x233a003c139000d 0x2324465889f1336)) (q (w 0xcc20f5c8171182 0x15d472c41fb8676 0x141212bc4a91536 0x1c1c1fb42758f4e) (w 0xb3e38389ae8513 0x2a62184c70713e5 0x1c1c0c3439d8e0e 0xf063838a70830f))) (q (q (w 0x4a00bc707002d 0x1c1c57540138e0e 0xf5e38385d0878f 0x30921fbc7070abd) (w 0x1c1c66e44498e0e 0x117e3838cee88b7 0x326a231c7071511 0x1c1c6ca447d8e0e)) (q (w 0x12163838db48907 0x376a244c7070f41 0x1c1c337448b8e0e 0x12de3838eb48967) (w 0x308a275c7071541 0x1c1c5ee44ff8e0e 0x9f6383827c8a07 0x3bd2266c7070999)))) (q (q (q (w 0x1c1c4c545318e0e 0x15b6383874a8abf 0x17222bac707126d 0x1c1c35545838e0e) (w 0x3fe38380fe8b37 0xbd22dac7071a9d 0x1c1c2bd42f58e0e 0x172638388988af7)) (q (w 0x18a262c7070989 0x1c1c17240638e0e 0x1746383870285cb 0xf9a00ec7070039) (w 0x1c1c14c43e78e0e 0xeb638383ac8533 0xeea215c7070855 0x121409f45dd91ba))) (q (q (w 0x2282242c207068e 0x178412985df8ce6 0x1bdc3bf8adb11e2 0x177a30fc3d1079a) (w 0x122efc61f1342 0x1f043c7860b0b4a 0x177c47885e515b6 0xf441e6861f0526)) (q (w 0xf6e1ef83db07ba 0x177e59e800718c5 0xc761e783cd0639 0x1261e783cd0091) (w 0xc7429582e31071 0x23c2171c3cf079a 0x7043e8461f8ac6 0x188e0e088388c43)))))) (q (q (q (q (w 0x19460ad81b71031 0x1882311c6230fa1 0x18863a08473093a 0xf8656d83e10f09) (w 0x2364024853f1621 0x15ec00e86c3091a 0x1adc3518ced11e2 0x19be29988d50b8a)) (q (w 0x1ed41d58b911141 0x14fc3af89e312ca 0x22e42b188f10092 0x236429988d5005a) (w 0x1d7c4f184c88cef 0xf3403185390a46 0xb445c83cf0792 0x19dc337853311aa))) (q (q (w 0xeac450856311e2 0x2cc1b688388993 0x23541e783cd0112 0x23441d588a10a66) (w 0x53c4d388388cdf 0x1e0c3ae852b063a 0x94c38b85e10cde 0xf441e688e50c6e)) (q (w 0x23541d588a1079e 0x19be4688aad0a66 0x53c3ae8edd1031 0x4e47c182e305f2) (w 0xeac450802d1172 0xb8e468853311aa 0xf344728adb0c3d 0x1e0426488e907a2)))) (q (q (w 0xb8c41c831d0eb6 0x14cc46a83ab1142 0x18dc38b866f110e 0x1612171c8d1155a) (w 0x11cc46c848d0332 0xc743ad874112aa 0x14cc46a83cd0796 0xb8c23883ab1142)) (q (w 0x269a337c4c911d2 0x1cfc515852b029e 0xf341e588d912aa 0xb8c29988d5079e) (w 0x19bc41c84c911d2 0xcef 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049010348046),(2,3874275668825586860071),(3,14161666199),(6,16980508762),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,1085494517749317746),(15,170157800778035604002412226907182364614673),(16,123707944271896),(18,1085463729074856075),(22,193),(23,126455515504777),(24,132503836229805),(25,15502671918),(27,76171219006802245734318260),(28,106664238964874),(29,12323713114717175406609),(31,82209907568657337927475207),(34,4169401058206027399182),(35,11806479219254303776797),(36,1558314197057232963),(39,837766849215406195),(40,132506654998701),(41,2535581007247792759327058047754287),(42,15100739608),(43,827043686533867342118183862342),(46,1585320401255915597),(49,8892366595152122757234),(55,8782530966338704686193726175043598),(58,15975555943513926787086),(61,309514329630111447007919161370),(62,936862535705043083),(65,1771099123350428106766),(69,199017712181283),(83,1135012671697158205),(84,1013431425616298014),(88,117269494288334069109948482),(92,102815008604224),(95,1080990368702030024),(96,106394770294026689950908432),(98,554663031657915675214938374224),(99,3394610782210705539086),(101,1941675),(102,126458870521952),(103,3357676757270472679446),(105,1035925782508257423),(106,1085481872895893649),(107,932341339932188702),(110,139104396042453),(111,139103321858221),(114,37782510941179011878084630),(115,8892371043767913291805),(116,1425454),(122,127242468005662085500534803),(124,16108011673),(125,136129065463146919049809389030130734678022),(126,8043618172539943247899),(127,1035951623313670344),(128,981900727042334777),(129,50180425894265383641185104880162127906),(131,623987673119747942697870286870),(132,1080992019109970070),(134,7383589410300383460056998363914283),(135,31738066224965565326655522),(141,6161505285384316510222),(145,1085493966382940310),(148,14295441555),(149,1523865),(159,12550865062),(162,842269349196734603),(163,62569069307998211073687698),(164,981898531509198990),(165,1022662088029662530512739385375),(168,1661872248266997774),(169,1012672734756945604285812719641),(172,842268247806033966),(179,69521536658090267861590063),(186,12550824087),(194,557139818393957665187208216715),(195,1013426478418354370),(197,18136064221712409658892305),(199,11946762390),(201,3579082724901046591502),(202,41875550200192758055314381945004490768),(203,127008761233583),(204,121510666289266),(210,45639163565476566330982414),(211,2535566147433517388750229428477978),(212,41875550185329618828039415127968710686),(213,393711479088640962542587731982),(214,131953946124400),(218,8043708259925788049435),(223,104576031409769848825667615),(226,12550791327),(227,11879653526),(229,623987673857896970607947038734),(231,4421956506829909576182367955173390),(232,927828394523099279),(233,1085494518890487981),(234,510087819850964791080725504015),(236,1135026961186938955),(242,842274296059617415),(243,34155733486820580630077454),(244,873790146729820294),(245,623994323614014674715026260032),(246,873796743799586950),(247,124804368777350),(251,155186539809360769894013406616960666820642),(252,14905419600110310195234),(253,11946737721),(254,873793445264703622),(255,106692315775975040398090319),(256,827020117424715826828330106894),(258,554663031657789540336215998478),(260,7600923335263932358715),(261,15436636275),(265,1324083581899038726),(266,1324114368224616454),(268,4868288394206855639594279035461658),(269,792676968012324879),(273,127005942472755),(275,1035923583082487942),(277,127007485747314),(281,16980050101),(282,981900729592725619),(283,168798831366707087146609887580291774824476),(284,132506654711889),(286,10588913037351588585514),(287,2072729),(289,1085491219147604110),(290,8855085735304879136783),(291,6899865992375571701898),(292,128102769434758),(293,8486484175187219120243),(294,91280983714334314741415950),(299,37783101309056312618123281),(300,10994736881380184383498),(304,510089330380865326441701007402),(305,18777373921608059924054163248659177506),(306,7464206541237453734074509424951330),(307,15435980864),(310,1035930176594501675),(312,932352336927637648),(313,47688082829932397457944366957449158682),(314,1099004767009914994),(316,132506252238926),(317,896334482500680631084009250846),(318,810744151738220686),(319,102265722683507),(320,9298023808194401697969),(324,116561924391106),(325,71333560175304735051579531),(328,43223045924703183296651290),(332,810745251450986635),(334,8265069173412978876431),(336,15436726467),(347,16174940329),(349,9298140911124588765262),(352,2271877479334687806636249575604240),(353,1072128616654514500039738646542),(354,264946674421302480245042307089),(356,8855364983772758269967),(359,8892366588004559020166),(360,15938703036698266828879),(362,8080610766818475344011),(363,864753807128240192),(364,16174743721),(365,127008761061545),(366,176481749950490),(369,7651049539),(370,8597196169774670299250),(371,1080969475564880016),(372,1771099123350428139534),(376,13577312604387052888081),(378,1085466478256726191),(379,12148170866),(380,788217356501565579),(381,32342123342444148541308942),(382,3225284457850385564952777376260110),(383,837768498751094899),(384,16175128771),(385,34458075464564892649193495),(386,13577312604387119996975),(387,15436464275),(388,1139534415615557826),(390,1414190210337841178),(392,8855419042361449373723),(393,63140865383266934065693321275441217602),(394,8744553896798023327803),(395,911200040096040562996972101680),(396,7464521003396424265348751385165871),(397,1860030631870980113),(398,1558295503346032671),(399,10067533938),(401,4612172457769041354800),(402,1139543212715466977),(407,8080538682834816122944),(416,95665095450673),(417,132505111224489),(418,8855301948774091194429),(420,8855365002463449587776),(421,37782326473739374294351901),(422,8855274878243026100282),(425,13024076891721203933210),(426,11142342363015744405542),(427,9298167939323516395550),(428,4169450606597081890863),(430,9335137975471468421265),(432,1013431426018943090),(438,3357676757270472679438),(441,68006025366425663801868302),(450,1010265462141132823407404638274),(452,1482918),(456,10133684248),(457,4543799525417410410648927822143505),(458,9335137982619569078350),(459,10589106673991543119898),(462,1013423729303707798),(463,37782916774041237999403034),(464,864788995594485904),(465,131957033328807),(466,1135039058096791582),(468,14832746610),(469,1532018),(470,8892344066706880307314),(471,1135028616763654330),(472,138554639982707),(473,1630361895557537869),(474,132506654736498),(475,17833426938439130755080209),(476,34156102444244244965580829),(480,1085491219483205826),(481,34155438284886500071055374),(482,1445699466152894481),(483,9298244497221936054466),(490,94905288935630121780789279),(491,1135039612752470131),(492,986402681496264843),(493,4169446082655348449294),(496,4685716976961879904535337140494396),(497,13024441754213077753916),(498,1072086299601892661338254336017),(499,66196437188766992375718027),(500,1085497266058666129),(501,12550742151),(502,932341891634405515),(504,132506252288176),(506,131956832116850),(507,995415927595483293),(511,1468229558448218118),(513,309519165923762285324668370958),(516,1085497266461343889),(517,8265123215508995792923),(518,1035941177416278150),(522,1085494517749383337),(525,55916988558237004380774447),(527,936862532618076299),(528,594278926746589211111151861790),(531,132506654998704),(532,9298194926832661831741),(533,132506654744751),(534,37222603098597378193688949778312970376),(537,8855486617253091852491),(541,8855148803294063091727),(542,8892285521011236274349),(543,57491484122092335728539755907505143818),(544,1585329197751664719),(548,1013424278791012509),(549,139101912785034),(550,119860593516682),(552,5111736740245000817941403268554799),(553,37782289463144991978414102),(556,837765748025778291),(557,1013426478418247825),(559,1085491220020101314),(560,113811937157255),(561,1085484072456282306),(562,4665496490960028693692161791860762),(563,15201558337343080374331),(564,132505983885488),(565,34155069282441685553725471),(566,34458075608697675058839570),(573,11806956645348247347260),(574,810744701695393960),(576,623994323392716780832132300847),(577,102816351092904),(578,12550840455),(580,71333560143779537324466315),(581,98967590625448),(592,12987070839973862924367),(594,1040433230896291990),(597,13577853039091116417041),(598,34155991763778153507987503),(600,12765583798203610259485),(601,8301976199303892484210),(602,111225787599529899735916561),(603,1085466478256726161),(610,72846267147480143119270002),(611,1040451924338524299),(612,16174170179),(614,6973711529761297465501),(616,2914918868504595914774),(617,1035923583082487958),(619,57491443542417847953778846112267059206),(622,1522279351851835410),(624,14295916658),(626,14698569842),(628,8855364976076176875535),(629,1013431426891710658),(630,594277112915047836312981479455),(631,123314603015258981840576578),(632,1035941177415950490),(633,4169450593402942357552),(635,13893132430),(636,10994750418568285085706),(637,126458535329822),(638,1085470326278955143),(639,1013431425616593053),(641,1085484072456175761),(642,1099002567986659442),(648,111527207249060129654824974),(650,87420772114478),(653,1135041810500321395),(656,15503843475),(659,126454307119132),(660,1080969475833340048),(662,131951529902192),(663,1859699),(664,98967926169768),(665,1794162),(666,24294293571),(677,16443531378),(679,134704335839346),(681,1589839392301080632),(682,2515266406971510306941989988876316),(683,14161436786),(684,981871590654828571),(686,102266326540403),(687,954878033860771985),(688,72846303590546747498700860),(689,2072690),(690,264946977058590268120166260767),(691,1080984870673580113),(692,940906973449711062665287909435),(694,837768498550005932),(695,2744641),(696,856727050778152074437991194683),(697,132503030833198),(698,98967590600871),(699,16443400306),(700,864770300876505137),(701,1085494515870302376),(705,8892172915076358291622),(707,138553096355955),(708,194621209362531),(709,16443416690),(710,138554036093043),(711,119860996128883),(715,126458133069938),(716,126457931768014),(717,76473413563732299265728706),(718,34155069282443883503108113),(727,132506655039602),(729,517286689366230118061172669833153459150879),(730,1013430326641885378),(732,127558852329543),(737,1621353597059530792),(739,86446682316374402262327318),(740,1013430876666192066),(744,8523409193479026483315),(745,8855365002462174257199),(746,1080992019110232232),(749,5111761489372904341708804844904495),(750,1012731670813146649329471389730),(751,1892559),(756,326708294806552993308968402850947722125371),(757,12323713114717175406606),(758,37782510941183410327478320),(760,127008224387187),(761,307042076882487431396084695084),(762,13429788193594314162220),(763,747788326878469900157426458666),(766,4169432591649756012561),(767,1482866),(768,138554573168812),(769,34155991682703462462791694),(770,1135039612752101547),(777,1040434330005061779),(779,309514329630111447007919210522),(783,8322433091),(784,1052317041336500122188539019331),(785,123699554664464),(788,1040433779175383155),(789,309519770017737200168606097422),(794,119860794826867),(795,1204338),(796,69520097600345405832347763),(797,837760800223543411),(798,9298240003518248845427),(799,69520097600345405832421491),(800,138554036166771),(801,76171182108806100037197939),(805,526983834202693650),(806,1675407238955171892),(807,37783211944481458322112560),(808,8301750955542325977115),(809,126457662562382),(810,837770697506103411),(814,69521019991605481246343283),(816,26106282086),(819,12349235314),(821,950361787097858163),(823,7650959391),(826,69521278336081311319507059),(827,123154832703555),(829,9298240003518852825203),(834,1135039612752388211),(836,111225787599529898595065903),(838,69521278363136448215449715),(839,8855274860648692310059),(841,14351864145614343323654),(842,309519165923766788373600247825),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,1080987069696835665),(850,111230473644509812654211102),(851,3547451),(852,15571050708),(854,93469629595694),(855,3318029),(856,1135041810433212531),(858,3481873),(859,132506654777458),(860,3547409),(861,37782879903088132489469969),(862,1507475),(863,1765424249612419078),(864,1103501769634365555),(865,1085494518890209394),(866,623989487689438337708596133935),(867,127007485902963),(868,3416349),(869,12765583798204147130397),(870,14698070130),(871,3023135),(875,3514655),(876,238054401105934),(877,14647165183078376472610),(878,1171591),(879,14499591248083033849922),(880,97318390079534),(881,26307608678),(882,14295416946),(883,3186983),(886,3350823),(889,3350827),(890,2398346971951317467174),(892,842260551895662620),(894,34155991687194967395319822),(895,91270136619122),(896,34458075442046894512341010),(898,9298140884736309698590),(900,777492238212775290627544203311),(901,3383611),(902,309519165923712734181814820878),(903,1966233),(904,1008902534469935200),(906,3350845),(907,80273610948675),(910,12322933991431280402446),(913,4169432579004432842800),(914,3187015),(916,1900697),(917,14647165200672710262850),(918,27381350502),(919,932341340536184971),(920,15052993570294320398402),(921,3219811),(922,127005338288275),(923,252561531298705554139634548742),(924,1085495614979235974),(925,3219787),(926,594279228978066643760893263987),(928,3481935),(929,6457112614357624340626),(931,16980516942),(937,30226429389155004641198104),(938,12147957907),(940,3394610782212584628246),(942,3514715),(949,13577312604388663763017),(950,3252597),(952,711649014735487006),(953,3383655),(956,15503655065),(959,3416427),(960,3481963),(965,927784408151613483),(966,1035908187906162790),(969,4169450606599229603919),(973,3416435),(974,1080944184179867760),(975,35365286459720864111280180),(977,702641815480746012),(978,80273610948714),(979,1884387),(980,126456387977363),(987,3416445),(988,2951834876848101343246),(989,2398346971400487780369),(990,12802715962836689313818),(992,3383659),(1006,1135039612819579088),(1010,126457931743432),(1032,128108541395150),(1033,139103322202320),(1037,4612203982417885093917),(1041,86445796998759650079006742),(1045,86446239810705904330072086),(1048,1441187618846343197),(1066,837749804301860922),(1068,864771402066083904),(1069,2914918868503522131982),(1072,927821796849270862),(1074,981864992377716826),(1076,1008886590141939808),(1077,119860660609174),(1080,1135039612819472587),(1085,14698274951),(1088,1135006073687965820),(1095,16376455337),(1096,37782879822009044203593745),(1097,4169432588351825379376),(1102,27808651527886044909617183),(1110,32341680553021941620269073),(1134,123617277192009961460531234),(1135,4612172457219889520669),(1149,12802333154119516373015),(1177,1794151),(1194,12322934001327489499206),(1195,113813011112078),(1196,3383583),(1198,1558330689396105298),(1200,1288079525166702614),(1201,932357836364963985),(1202,3547457),(1204,157784281120816),(1205,8264979067335235330075),(1206,3383599),(1207,8486484160886587252763),(1208,309519165554827392302383767566),(1210,34155733468823774910734358),(1211,3579064711049407315982),(1212,8855473062466563088465),(1213,8855148803293056737310),(1217,3579064711049407315990),(1218,15791088502777636675610),(1219,139104328925397),(1223,3547423),(1225,1441214007528063023),(1226,8855419025868775497821),(1227,2482463),(1228,8855301932278463569979),(1231,1288079525166702606),(1232,11142315338119512449038),(1233,282282671486287056044932063263),(1235,10671571086),(1236,3579082724901046837265),(1237,109962371203209),(1238,14027399318),(1241,2398346977998698528794),(1242,4611978784842518511658),(1243,4169256925423617753102),(1244,1771099121151404851214),(1245,132506990731440),(1246,127558852821167),(1248,2398346971950243561486),(1249,119860660609139),(1250,3121505),(1253,3514721),(1255,176478126571600),(1256,29319845686888028321480733),(1257,3514703),(1258,24181431311148993462222862),(1259,31738103154494604124217358),(1261,157786428899408),(1263,235859270705244),(1264,3579082729848245289008),(1265,3383643),(1266,2892123),(1267,2842939),(1268,3416379),(1270,309519165923766794971609792538),(1271,1134987379708313724),(1274,76473561164692741804105885),(1275,127005338452110),(1276,3481903),(1277,11585302958295141015578),(1279,3547439),(1281,127005539819670),(1282,1794195),(1283,1466515),(1284,11946631318),(1286,14315123807345938333762),(1288,82473171107974),(1289,842260551895662682),(1296,932341340804694166),(1298,2398346971951317434382),(1299,3383631),(1300,34155733468823776722804767),(1301,3416411),(1303,1135035207524417638),(1304,12349513875),(1306,2744607),(1307,2951834874649078087697),(1309,8486340029205837258813),(1313,2398328957551734079502),(1316,932347939015483531),(1318,12550865043),(1319,1745043),(1322,8486340030308973068315),(1325,3481969),(1327,1135030266030686301),(1328,94905289007684416478355482),(1330,2398328957552807952398),(1331,34156139382775536758947882),(1333,4612208495362153349176),(1335,69821923118746315442839578),(1337,2089335797133173826439968242941962),(1338,2170465435547780508135207559380998),(1339,11142315338119445266446),(1340,2398346971951317467150),(1341,8265127720761850642528),(1343,837765749099577482),(1344,932332544376094859),(1345,128103306305670),(1346,1080969473349263407),(1349,96218677321870),(1350,109411771653779054783848495),(1352,1080959577744744497),(1353,1080943079768596527),(1354,14020088508102268911676),(1355,13893181590),(1358,127007486197902),(1364,132505044336841),(1365,7084387452663326171179),(1366,1695879),(1368,1507433),(1369,860217),(1371,113812541137055),(1373,1035925782508257414),(1376,1950091627960090650),(1378,37782289463144991978414094),(1380,309514329630174494103362068497),(1382,3394610777814538117142),(1383,2213875024314985824270),(1384,4612208486566060326968),(1386,1292566082363932698),(1390,5111707024242342303580878660919343),(1394,12765709902292852490266),(1396,3579082731499056414746),(1398,3579064711052628934726),(1399,13577312604388730871887),(1400,132506655146153),(1403,1441187618846277661),(1404,134156593766609),(1405,11843593371689775751199),(1407,1720455),(1409,37783101295536166142435376),(1410,34156139369260888311283782),(1412,1585329197751697487),(1413,111225344855148633803726895),(1414,14295695541),(1415,1035929081311772840),(1416,190771777732688),(1417,4169432588352093814832),(1418,37783101309060161311834191),(1419,37782510941179012280967216),(1420,15906644173),(1421,1085495067303846033),(1423,86446239720610822038478870),(1426,15503999145),(1428,16376537319),(1429,94904624852840169098043423),(1430,15503450247),(1431,1080992019110232231),(1432,72846303590546747498700859),(1433,157240296464398),(1434,29319845736435871566487583),(1435,1855545175393804336),(1441,1288072926217846801),(1445,37782879876059934434238478),(1450,1999001),(1451,2951834876848101343249),(1452,981886983818403975),(1453,4169319985712931749905),(1454,1945599024791339022),(1456,1878069771875614780),(1457,3579082724898160984081),(1458,1441220604597829685),(1459,4612208486017445355549),(1464,5534437603311664840718),(1465,19647258443769735656218646),(1466,2398346976348290105366),(1467,34156139369251542462447686),(1468,14094033031),(1472,55613945302461322262609951),(1473,277331515939597768003812868140),(1475,8486150854381987700785),(1476,1878069771875745852),(1477,13577366650333239771216),(1478,1228883),(1479,1507445),(1481,1441220604597854256),(1483,7383693401798483610300883088785451),(1486,127558852821031),(1488,14020088509751939129436),(1492,15503999177),(1494,15503999111),(1495,1622169),(1500,127008761258150),(1501,29319808829428677921341469),(1502,15503376519),(1503,3579082725447916797974),(1505,127558852821063),(1506,8892168412026620747834),(1514,1458329),(1516,15503794326),(1517,12323141198251194712143),(1520,1892487),(1524,123615100291544634567647238),(1526,16980443317),(1529,1441220604597854264),(1530,12323370859288645460042),(1531,102815478497427),(1532,2072757),(1536,1892521),(1538,14020966716625669070901),(1539,15101173963),(1540,85222285762590),(1543,114363102224523),(1545,123616834470152191827386402),(1546,34458075464564892649193490),(1548,117269494144196338226946082),(1549,4611978784841981575194),(1552,122407096840658888262115334),(1555,1441187618846318617),(1556,122105197422654854925770786),(1557,309514329630133965006056054801),(1558,1085463729074946190),(1560,34458075581661781965504552),(1563,94905289007702009469853725),(1565,15570739350),(1566,1657454962584191024),(1569,873796744135131270),(1570,837765749099683982),(1572,37783101309046965024546833),(1573,127005942472854),(1574,7158124910807975280774),(1577,1008859097048932395),(1578,1008926719497068587),(1579,801736951073947678),(1583,8855274904080005603375),(1584,11031603344631304355874),(1585,15503843478),(1586,936862535705018507),(1592,12013715603),(1594,132506655146150),(1596,14832804024),(1597,132506990543049),(1598,927828394320977935),(1599,13577312602188029493265),(1601,8855274911783164182555),(1604,7600923336362504347663),(1614,810742502202261534),(1615,134156526600392),(1617,7084337941660231131200),(1619,7084391984856363483200),(1622,1080950780377014302),(1623,1085484071449370769),(1626,1634868793652772943),(1627,12322906976431257542726),(1628,12322906976431257542670),(1629,11208409223),(1630,96217939001479),(1631,87420973432966),(1632,11946811527),(1634,87420973490319),(1635,109412078534791),(1636,87421510402183),(1637,510083890325488161882828259462),(1639,2957607),(1640,1625855543258439686),(1644,6457072074813548388382),(1645,1044962120163614886),(1648,8892141388779454971934),(1650,1008923428546789520),(1651,8892141388778314014750),(1654,1974441),(1656,1139543208419901470),(1657,95662813470735),(1658,126454441336862),(1659,981871585487577118),(1660,12765628834750780792858),(1661,12322861933837510909966),(1664,8043694749126906568850),(1666,11208310919),(1668,12765561280206010277919),(1669,134704335896755),(1681,96768768655499),(1683,8892344068353730928655),(1685,102815008669830),(1686,138554639777961),(1687,14094508216),(1688,27808651491857247890653210),(1696,11946483758),(1697,1067455378080784550),(1699,8855419053355559501905),(1707,11843372707404541820988),(1708,37783101309056312685486140),(1716,7158165459148681134218),(1717,7158124917955404873866),(1720,37783101309046414865981457),(1721,8486484144393913065499),(1724,1597599),(1726,13355924648408021327914),(1729,62266173752288553118916752),(1730,873801144060690566),(1732,62871780364736984255660168),(1744,12322785372643577421855),(1748,1012654900665982928595003260938),(1749,1085463728873414798),(1750,842272647530389658),(1753,13356171399),(1761,842272647530389643),(1774,927840490828922958),(1776,1035908187906162803),(1778,126458467868762),(1781,126456320385082),(1782,873799492578656390),(1784,8265123242997524987979),(1785,12322888955985366671374),(1786,15435980906),(1788,32342160285471893740576790),(1789,96218407903275),(1791,1008905284121591904),(1794,27505239328232134907518990),(1795,810742502202146832),(1796,1035926881885814886),(1799,10551947470166701629457),(1801,12322780866295170981919),(1803,1441214007528095791),(1804,197919140020263),(1807,2914801762269296582678),(1808,1288072927291629590),(1809,2398328957001978265617),(1810,109412398870107956041179215),(1814,123315045737123898500644930),(1815,837770697841623155),(1816,91284746525813397331984424),(1817,13578388967448719925321),(1820,157240296464410),(1821,5276061572045281288234),(1822,842269899086766219),(1824,932341891634380939),(1826,1085487920612253835),(1827,117570471193471488694116358),(1830,1085497267669303441),(1833,34458075608697675394416658),(1836,12987070839973862924305),(1838,14020088509750865256508),(1840,1360184397399375886),(1841,122406174417886809864421391),(1843,708169410360627974136431861807),(1845,11585037196439035723823),(1846,6368958896100940945220405467365416),(1849,1585335794821455960),(1850,837766299459616934),(1854,10551947481162623344671),(1857,11142306355109513519118),(1858,11142189240628413808657),(1859,1734183115005848895502),(1862,96768164479022),(1867,9298086840439994327101),(1869,132506654843053),(1872,1002758937318736161087940681743),(1878,1022608598670017849016742961166),(1879,16175128760),(1881,96218610016398),(1883,2914878330610391531537),(1885,7600923328665922953231),(1887,34156139337732942140547119),(1888,747778050492341194612722188326),(1889,9298140877039728304144),(1890,8265136755452319170704),(1891,9298239962829606625341),(1892,8855419025868774957083),(1896,8043708243427744768027),(1901,32342123274879160088256529),(1903,737839769391406242160554893322),(1906,6973711525362110013470),(1907,1080977168656080974),(1911,1135026959979126877),(1912,8043645193034236928064),(1915,1288061931101593614),(1917,27808651491859996669722653),(1919,708167596529302829302429630511),(1920,3579078221848289452046),(1921,1080966172666880043),(1922,5111761487559441564054505501360142),(1924,7600896314764337471503),(1929,1288112510515535901),(1930,981883686357368922),(1931,106394327545113236149641304),(1934,856720401243413320762238025787),(1935,126456723038272),(1937,864778550166159376),(1940,9298239962829606887517),(1943,1135039061318017102),(1945,114857251103380087652335676),(1946,32342160285471891861487630),(1950,132502896582795),(1955,1044951124510441651),(1957,9298140900131283918875),(1958,1085481873164558512),(1959,8117414155483744403483),(1960,37783101309053562094321711),(1961,101715027345545),(1962,72845455256518530608226440),(1966,128108608151702),(1967,86447051521488347440865294),(1968,1135009369000632363),(1973,131956831314032),(1981,7637740263871517638790),(1984,120407194820742),(1985,96217939001483),(1986,12550717587),(1987,34155954789203220348674062),(1991,1085463728873414795),(1999,11585361481450796834863),(2005,4462655056206179551408873255616652),(2008,13960339651),(2009,195),(2012,13577312604388730609711),(2013,64475265903537215234865257121279500322),(2014,4462672394016633341968360865579150),(2015,4169432579004432842769),(2016,100954160811876113608917006),(2018,109417084915114256768811050),(2020,896344759624399818668859056158),(2022,8855279415932480438384),(2026,1080980472493310064),(2027,4169432579004432842799),(2028,1135039062525976672),(2029,7158178969948368552070),(2030,8855301943827094438029),(2034,1080990369238917320),(2035,34155069282441684479819793),(2036,510089330454440614311525269518),(2042,96768432914478),(2048,1288072926217814033),(2057,14020088509750529499165),(2062,123314123386405014953541657),(2067,264946674421302480245042307086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2284299865111a9 0x19dc33788390756 0x14ac310875a8d17 0x19bc41c86770d16) (w 0x23541e783cd0796 0x132447482e30a66 0xf3c328852a8993 0x1cfc515831d1072)) (q (w 0xb8c264808908f2 0x14cc46a83cd0796 0x187a18ec3ab1142 0x28ac18e88d90092) (w 0x132404484790e7e 0xf2c29988d505c6 0x50c1df4049879a 0xb445c82bf01a2))) (q (q (w 0x11e43a286b912ca 0x18ca0a1c3cd0796 0x309c1af876d0c9a 0x19cc2fa88a10f0e) (w 0x14ac29a85e104de 0xf741e883cd11aa 0xb445c83df079e 0x19c4472867d0092)) (q (w 0x28ac3a289650286 0x11e439f879b0efe 0x6aa0a1c3cd0796 0x1c5c7c188870562) (w 0x23c429f88d509ce 0x2bb428786dd0286 0x6cc3e8849b0326 0x269c0d880890fee)))) (q (q (q (w 0xb445c83cd0796 0x32ec38b41438272 0x5b40b581690c76 0x50e0a181390092) (w 0x234432f85df11c1 0x50e46c80490286 0x1d45f080891a55 0xf2c4aa82b30e8a)) (q (w 0x4e401688b9079a 0x19b20c9c1c5110e 0x23a42e28cdb0652 0xbfa0d5c3c90326) (w 0x4e42e28c3b18e2 0x15bc23d42e38092 0xdf417188e912aa 0xf2c46881ab1142))) (q (q (w 0x197c47083c9079a 0xb445c81431032 0x2384631804911b2 0x6ae09c80490cbe) (w 0x2382171c13918c5 0x124171831d8cbe 0xf3e32f804886bf 0x23a433980e711e1)) (q (w 0x39e01688b90326 0x2554239823911d1 0x22844188719144e 0x23841a3857501ce) (w 0x8ec1af88d1079e 0x6ac19983390676 0x20641e683cb0272 0x236401688b90286))))) (q (q (q (q (w 0x50e18e804881cf 0xacc1ed41938bbe 0x26ea0d5c02d1172 0x31d42f1820d1cc2) (w 0x27fc3bf88e90a6a 0x2743a2873f0356 0x14bc0c988d11c26 0x1241e683cb11ca)) (q (w 0x39e0a180e71072 0x1e3c2f08dfb0c1d 0x126439f8a270efe 0x101c47488d112aa) (w 0xf441e683cb18ea 0x16f40cb822111b2 0x221c024852f137a 0x39e472814301ce))) (q (q (w 0x1f4447484cb084d 0x1d415382b10566 0x50e01680e71172 0x11e43a284d1023a) (w 0x50a0d5c3cd0796 0x1d140d588390272 0x50e1e683cb08f2 0x50c04e80910c45)) (q (w 0x177c468414381ce 0x12418e88870286 0x1f420d5c1c50287 0xa9c15f82a301b6) (w 0x1234717833b0e46 0xc2447485850712 0x26f45dc8c750b7a 0xb445c83c90a5e)))) (q (q (q (w 0x50c11080e70092 0x31d41f088e881b7 0xf241e688e50a5e 0x12401688b907a2) (w 0xdfc11cc1430442 0xb445c80db11e2 0x36e024831d1142 0xa9c2e885670805)) (q (w 0x23a440c81d5028a 0x17141c680131a46 0x1c5c600838911aa 0x23c466d88e50472) (w 0x3e145f088390cf2 0x238411081ab0ce6 0xb445c83c90cbe 0x36c0a180e70092))) (q (q (w 0x122a024c19311a2 0x68206dc48507d6 0x36a2073c09502c6 0x35f20a1c049023e) (w 0x1d043c08e130b4e 0x23020a2c4370eb6 0x22ec1308ae5075a 0x233a0c9c83702ca)) (q (w 0x94c0c981ab8ac6 0x75622d85848327 0x2b946b888c10f9e 0x232c2b18597119e) (w 0x5940a281990326 0x147423888bb106e 0x10dc1298f1f118e 0x9846b88f22828b)))))) (q (q (q (q (q (w 0x3c7c0d5825308e2 0x158a0c9c8cb028a 0x14fc4d442399e3e 0x6cc46087cf0477) (w 0x98423888bb075a 0x11c40c98239119e 0x51421b82531e3e 0x64e281861a828b)) (q (w 0x11c412982610355 0x104c02d87368357 0x1144bb80eb0052 0x126404e8a2912ea) (w 0x25a40d0405b8092 0x9860d688b28473 0x67a052c0a5035d 0x25ec0d4431d95aa))) (q (q (w 0xd7e0b2831c8353 0x4400581b31995 0x67a1c6c12f02d2 0xeb602481a31d42) (w 0x3a21e4c2c70879 0x41428743cb9406 0xeec1188e6c879b 0xf3e4b286a7077a)) (q (w 0xf464808cb91281 0xf6e0928c6301f1 0xd140ad82ed1581 0x6b41308a090ede) (w 0xf6c35080c30afe 0x6bc48f8829132a 0x6ec0de81b10372 0x281448880110016)))) (q (q (q (w 0x49428741b9824a 0x1bfa092c1b9020a 0x273c5f941b98442 0x318c7b541bb8a7e) (w 0x46e19d811a837b 0x6f609881bd0c6d 0x9fa130c12f063d 0xe341308f6b0442)) (q (w 0xc7e0de812f06b6 0x244448f8b8d0d95 0x30c4d343db9052 0x143c7b5810514de) (w 0x6f4008800b0c6e 0x232c0ad835b068a 0x4bc4888829005a 0x3ada0deca05063e))) (q (q (w 0x7040de43dd9e06 0xd144c2875d07b6 0xd6c016812f1196 0x244418f882902b6) (w 0x19cc76341bd940a 0x3b7a18fc1bd1166 0x40745b886f30872 0x272c14a8f1700ba)) (q (w 0xeec38c872112da 0x2b44ca8901063e 0x299454282a90366 0x3e1405c833b041a) (w 0x3a4044802d149a 0x2c09881c5035e 0x20245028911125a 0x6f44598179024a))))) (q (q (q (q (w 0x91a005c049123e 0x4c40e281af0382 0x6f445981790022 0x1eec074400b8016) (w 0x73453787e3015b 0x212c0088f6b0a5a 0xb446586370016 0x212c459831106fe)) (q (w 0xb44658a050016 0x2a4421d8a64824b 0x2934106833b039a 0x4940d680e91f0a) (w 0x49601688cb0016 0x3a4548843b0471 0xcec39a81799096 0x212c188802d1196))) (q (q (w 0x442968a050016 0x1a4c2b3803e837b 0x86434c86b504a2 0xcfc36a837b1202) (w 0x383c3dd85df0616 0x312c0748a9102f2 0x24b443b80e3037a 0x22cc01688cb1222)) (q (w 0x2814005884b0622 0x4429687e31012 0x15ac31b8f6b0092 0x73409289490ce6) (w 0x148424040e38392 0x28140d680e90f52 0x28142c341258016 0x3daa092c0e3024a)))) (q (q (q (w 0x281400c83090be2 0x293c0ea8125824a 0x2c0eb41798032 0x6f60bc802d01c6) (w 0x1614480848d146d 0x4a409283f90b92 0x5e43f181bd0a26 0x3b2400880190a5a)) (q (w 0x2814005884b01c6 0x10dc5cb8d7c81c7 0x67c0738142824b 0x38e07186368253) (w 0x1a6a0bcc04914e9 0x12434e41bd8092 0x86602485548393 0x2832123c0490e55))) (q (q (w 0x12439842518092 0xf6e02486de863f 0x1a5a1efc0490d25 0x12418943e18092) (w 0xfae024879e8627 0x2fa221cc0491841 0x124539443b8092 0x7de02481f688e7)) (q (w 0x38b223cc0491705 0x12402944818092 0x12160248e6280a7 0x17ca264c0491c8d) (w 0x12403745218092 0x14ae024901c80df 0x1d4a0a5c0490295 0x12427745358092))))))) (q (q (q (q (q (q (w 0x98e024826289df 0x9ca1c2c0490709 0x12400f42738092 0xf9602483e4803f) (w 0x3ea058c0490161 0x2d43ce40498092 0x3f60ce80fc81f7 0x13122aac4b90b35)) (q (w 0x3d4445844c58972 0x15be44f88b3116e 0x21243f087bb1191 0x197404082d48b37) (w 0x1c26f828908c6 0x14cc00a800907ce 0x2b2040c4471552 0x121c4238a55016a))) (q (q (w 0x171a056c44707b2 0x4e42bf876f131e 0x137c2a8850f023a 0x123425c84631236) (w 0xdfc0408825015a 0x22bc46387df127e 0x14cc01680150cbe 0x20633c85df1c8a)) (q (w 0x2b64d98a9d04d9 0xb42238837106a 0x5fc033814f0a66 0x1eec05687cc82ff) (w 0x19c0a78533088e 0x2b60168a8502fe 0x62c1ecc2531191 0x2b444f87cf102e)))) (q (q (q (w 0x29c0408a8502fe 0x312449f40ad805a 0x3dac32f8df50fbe 0xb542468f1f1bd6) (w 0x14cc05680e913ee 0x19c036802d0102 0x197c23240ad80c2 0x27dc4ab82890a4e)) (q (w 0x14cc223801512c6 0x5fe033806d029e 0x22bc49f82b31835 0x197c54e8f6b04da) (w 0x14cc033814f088e 0x2b40bf80e90102 0x197c54e88c6815b 0x14cc22380ad02ff))) (q (q (w 0x211a056c067005a 0x9b20c5c65f0bbe 0x9b62998a790bbe 0x1f3c40b83d9076d) (w 0x62c016826d113e 0x2cc05a80e9150a 0x20429980890146 0x1eea059c02d014e)) (q (w 0x269c3ef884714aa 0x29c0bf865f153a 0xbac691417f805a 0x27dc1108b2504ba) (w 0x13c175426d805a 0xd1c33642d5805a 0x348c2b68b2f05d7 0x390216ac25d05aa))))) (q (q (q (q (w 0xb540398a8b1fba 0xb4223895704da 0x3a2136c5330a5e 0x14cc223826d02fe) (w 0x5fe05680b30102 0x14da136c0b3098d 0x121c2af84df1fca 0x204223826d12ae)) (q (w 0x5fc00a80ad0166 0x88426f863c815b 0x255c1f380070cd6 0x14cc2238015016a) (w 0x1432040c0ad0102 0x2ce00a83e70802 0x2405980070cb9 0x2b404085df0a66))) (q (q (w 0x203a040c6710cf2 0x11e41b884f008e 0x155c0048b7914fd 0x72a056ccc1043e) (w 0x216a059c4d509ca 0x144a0bfc1d91e96 0x155c28741cb8276 0x72c01e813b0672)) (q (w 0x144c27082ce8397 0x1864331865f0a0a 0xcb43d3893f0c36 0xa7c1948c2d006a) (w 0xd1c1a78881058e 0x138457c843c806b 0xd4196850f0aee 0xd616388f3053e)))) (q (q (q (w 0xd412e863713dd 0xd60e5834f1102 0x117c21e8d2f099d 0xea42cb85fb0166) (w 0x3e3c1f684890112 0x9741638031185a 0x37b479e8013004a 0x72c2ff80350cce)) (q (w 0x2c3a018c8f30756 0x19b433488111a16 0x275c307403599da 0x5ac05340b38a22) (w 0x9ac60a41cb82fa 0x27403742318462 0x1a1a12ec0e90566 0x2322135c383061a))) (q (q (w 0xcec4c9426d9556 0x14fc4ed899e858f 0xc36499878c85ab 0x1104185841d021d) (w 0x1c643b283bd077e 0x3abc1908b28821f 0xea62528c4a8643 0xcec4fb80890471)) (q (w 0x13c1538e2f0a62 0x128c058404f8442 0xb7e16f8414876f 0x12438a81f3071d) (w 0x48429f853d0a56 0x10c4392825083e7 0x289c23b847507fe 0xae40f9857f0eca)))))) (q (q (q (q (q (w 0x4840a083bf0776 0x263c073899f0346 0x3c0428c851712ca 0x148457741f38932) (w 0xf6615e82b90b86 0x183c3068277021d 0xc38c83d9077a 0x1ddc0d083ff12b2)) (q (w 0xf6c29f851f0e4a 0x32e402e857f04a2 0x1dbc3cc847708ea 0x146428b81f30e8a) (w 0x148430640038932 0x1763a28799196e 0xcf40a08961071d 0x25944c783bd077e))) (q (q (w 0x1b3c0cf405d80ba 0x7242e1815f0c1e 0x1740f881f50286 0x1c9438a877707fe) (w 0x14f4058852b07b6 0x146428b853f0a82 0xc04c80950932 0x15fc4f284d680bb)) (q (w 0x42c07a86d283e3 0x42e08f81bc81eb 0x2c2c28b85190a41 0x1dbc3cc84410afe) (w 0x126404e82b300de 0x3f046a3847683e7 0x22fc0b2889e84ef 0xf661f086be871f)))) (q (q (q (w 0xa2202ac0550ffd 0x29fc07443e7880a 0xa941208530880b 0x5cc29b42418546) (w 0x6ac464417389ce 0xa962af84868547 0x9d220aca351b41 0x143213ac4e10b16)) (q (w 0x2a5c2008007800e 0x2be05780e88863 0xd4433683a30c75 0x1de2223c12d175e) (w 0xb4c074446586a2 0x131e1fc8512894b 0x66a102c29d0409 0x12c08c80e100ce))) (q (q (w 0x143a267c0090022 0x30a2272c4e70262 0x4744c244e78872 0x96e12d80e88a0b) (w 0xef227ec4fd01d1 0x154c739451186f6 0x14861538e748a3f 0x12b2298c5db01d1)) (q (w 0x30b407445538b7a 0x15de4b589068aaf 0x17862bb8c1b1245 0xa522f9ca050f39) (w 0x29ba2fac1e303c2 0x247c1be847b05ba 0x90462542dd9042 0x22fc73e88bc8c33))))) (q (q (q (q (w 0xa5434782928c3f 0x8841d486188c43 0x186608e8a6e8753 0x88a0e8c1d10c75) (w 0x27a422983d50676 0xdfc30c89610da2 0x1866074822382ca 0x9c67d884bd04e1)) (q (w 0x7bc05a814913ed 0x101c1158461032e 0x1264087860e8293 0x3a404483a8821f) (w 0x167c21b89a30f72 0xea4074422b82ca 0x188e2b18904880f 0x18ce044811d0751))) (q (q (w 0x164e2c885930c15 0xea205dc0bb01f5 0x15fa07dc22103a2 0xe120e8c48f0a9a) (w 0xcf434f83a98a56 0x30a4512464d83a2 0x194619f833d042a 0x74432ec0490709)) (q (w 0x19445f987211396 0x50c1f081bd0dd2 0x43a1f0c37f0242 0x43e38c85110f1e) (w 0x2414288c37f0f75 0x65c07446518faa 0x142e285866a8ccf 0x1c643b2864d17e5)))) (q (q (q (w 0x27dc0388a7e8cdf 0x29bc1398f1280e3 0x19de1bf81550aa2 0x1a1e0f0835510ed) (w 0x3bea22cc45901d1 0x14f418f468b8a82 0x1edc2d983d48d1f 0x1c6438d870b13c6)) (q (w 0x7343ef45b386fe 0xecc2f386088d27 0x18262f18a6a8767 0x22fa085c1210215) (w 0x13fa34bc8cf0ce2 0x12a47df44ff8862 0xcdc17b82408d33 0x4ee09d821f1982))) (q (q (w 0xbde159809d0165 0x1d3a09dc13b01d1 0x3a226ec4dd0392 0x3b4118446188c2) (w 0xf541b28bf31726 0x1b444ac89e90e32 0x1b42118c16506fe 0xb4c204469b9712)) (q (w 0x9ce13981a08813 0x77234eca970511 0x1a8e2e2819d0e52 0x14416f8bed0af5) (w 0x37428146ab8b8a 0x5fa06ec3010d56 0x28920bfc905013a 0x3742c346ab86fe)))))))) (q (q (q (q (q (q (q (w 0xadc00e46a38d46 0x3bfc01d80c0803b 0x1c844ac8a271396 0x10ac1df80e90e32) (w 0xcec0ce83b5054e 0x7424685631d5e 0x1adc2bd40c18d46 0x304351805105be)) (q (w 0x29c2b086c4856f 0x16bc28142df94be 0xc0435180c1056e 0x163c2d88e2e8183) (w 0x19a41198657056f 0x2fe411082408467 0x5943dc80890857 0x1f343eb87d5086e))) (q (q (w 0x1c8c34c8a910af2 0x13b42de82330676 0x474285850e8467 0x31f44db8a43041a) (w 0x6744de80e91522 0x195c297858f0676 0x13b4119866d0cca 0x304350819d018a)) (q (w 0x27fc2fa806e818b 0xcec39183108467 0xa9c2948e2f009e 0x67411080fb1b06) (w 0x21dc496801e81f7 0xaea00fc9111292 0x183c589878f0636 0x3a45488195003e)))) (q (q (q (w 0x3ec276c0c10d42 0x16f406280c10d42 0x247c1bf859c81f7 0x23dc2bb87d91246) (w 0x31407d85299152 0x5044dc40fb8182 0x13d4002853514ca 0x16042bf845d083a)) (q (w 0x7c3b78799060a 0x31f40ca85910466 0x6740748a9109da 0x30435085290b3e) (w 0x13b629789bc803f 0x7e06280fb003e 0x14b401c84991bb9 0x10ac28580a10a1e))) (q (q (w 0x8842978e2f032e 0x2caa062cfb317f2 0x1b441b689e90c62 0x25041648e7d086e) (w 0x3ee0ce89011166 0x27d432b8663056d 0x224104842d050a 0x23fc12982e91366)) (q (w 0xacc45281b51bba 0x172c246819d0932 0x3145f08a8301d2 0x7c5fc84650b9a) (w 0x3a407d8fb30182 0x7c0608d47018a 0x198c4fa42858b9a 0xb740278e2f1a86))))) (q (q (q (q (w 0x37fc45485cb0442 0x1e1c086404f8b9a 0xcf438c860b0db6 0x8e44ac8799067e) (w 0x399c15982e900de 0x9a402780e9053a 0x2fe42328dff00aa 0x3ecc2e685bd033a)) (q (w 0x23dc48b88671152 0x247c248891f0aee 0x13e060828511ee 0x15f207dc0fb1a8d) (w 0x47c02483df0162 0x25c4ac89cb12c2 0x8e438c87210126 0x229442f81b50ff6))) (q (q (w 0x128c159899311f2 0x3a407d819d0932 0x30042328d47018a 0xa741598238818b) (w 0x15dc48f84ed01d2 0x7c060819d018a 0xa24227866d0676 0x199432b85f11f66)) (q (w 0x1484521404f809e 0x284287811d0072 0x16ec285833b0112 0x8842978e2f0482) (w 0xc11b40399f66 0x22ac42988b30fe6 0x3f5c1e840c5813a 0x163c32b86690676)))) (q (q (q (w 0x1b543a0847707f2 0x167c78080c51cfa 0x31604e84650cfa 0x7cc0a082530105) (w 0x9a42568fd70566 0x242478a87fd1222 0x27406288a710c6 0x11945fc8c010cfa)) (q (w 0x2c4c34f868e818b 0x146428b833f067a 0x12b47eb82b304d2 0x240442f87fb1bba) (w 0x300406288f511f2 0x3d7a062c46517f2 0x1d144b2898f1326 0x160207dc09d1b42))) (q (q (w 0x25644e5882b0092 0x1c643908093012e 0x1fec15989930472 0x3ec480885f036a) (w 0x163c14483f9089e 0x19b4332833b0cae 0x67406285910b7a 0x3162328fb30be2)) (q (w 0x3a406285770409 0x3160ce8bf90072 0x304c26d82ef01e9 0xc7c02483df0252) (w 0x7c402e853d0162 0xc28b80950132 0x13c06240038a32 0x18aa00fc0c1003e)))))) (q (q (q (q (q (w 0x22cc1bf822319e6 0x11ea027c4991292 0x241415d837f0b66 0x17648088d3114a) (w 0x11ea027cd47009e 0x247c1bf822315f6 0x236c47b89071246 0x2e2c45840c59152)) (q (w 0x97427680f58b7a 0x15fc3b7876914b6 0x229c45b88b30a7e 0x33ca07dc8ab10a6) (w 0x2524086c2d50446 0x18cc4bb41419222 0x119440641f19306 0x24d443f81f10006))) (q (q (w 0x7c60b2859f0446 0x2c5c4ac887f021d 0x7c407482b31cfa 0x2640d141f18b3e) (w 0x7ce0b0843b0286 0x14ac0f98e3914dd 0x242443184650ffa 0x2c0c2098480840b)) (q (w 0x3a4159814b1b42 0x16042bf81d1040a 0x1c844ac8a271396 0x24541bf847b0e32) (w 0x7c446b88631212 0x23d207dc0fb0282 0x31402780fb00ba 0x229200fc0c1003e)))) (q (q (q (w 0x268c4a0404f869a 0x24044a4822301d2 0x14c47f405d8b3e 0x23e4482822301d2) (w 0x351c027805d0932 0x1f0471288b081f7 0x15fc39987650b12 0x2294459853f0dc6)) (q (w 0x2c20a0c59f116e 0x2efc40689350a32 0x47409680e51306 0x4344a240b182ca) (w 0x167c33080b10456 0x88c1a08b168163 0x4340588904821b 0x15a02ec14100ba))) (q (q (w 0xf6c208841d1716 0x7442a486e30e76 0x296c4e585810afe 0x1c6438f8721144e) (w 0x2454488837f08f6 0x229c46b890911ea 0x167c06280fb00ba 0x7e060801f0ac6)) (q (w 0x15e2bf89c50ad1 0x1dfc12387870249 0x33c368853b0c5a 0x17621b8961159a) (w 0x144c06a855d0819 0x59479a809d01d2 0x6fc31681248163 0x2012060ca2b0efe))))) (q (q (q (q (w 0x30436881290256 0x14ec123831f0f0e 0x1f7c02e811d0162 0x197c6fa892510de) (w 0x124c24d81650c0e 0x1a4202ec48d091e 0x11f40658659074e 0x3a41698eb31b56)) (q (w 0x22404e882506ba 0x1ee429c85410fbe 0x238c21b8b3516ae 0x1740b2865f1bea) (w 0x17633e8deb0ca6 0x161a058c3471461 0x32bc23e405d80ba 0xf7c7dd40c18686))) (q (q (w 0xff43db87191372 0x134436889590b56 0x4745b840c59056 0x3cd40b1815f018a) (w 0x10dc06080e91e12 0x1f342ff88b1178a 0x22ac451848d0936 0x14fc45288af10a6)) (q (w 0x6742b18597116e 0x6841fe84e6818b 0x6747848da100de 0x263c45288531156) (w 0x140c16980c081ab 0x17fc45886bb0f9a 0x1edc60280d501d2 0x1d943b38965144e)))) (q (q (q (w 0x165c062857f0ede 0x14fc45288af1146 0x8f2062c563116e 0x3d840bf8e7d0b4e) (w 0x24144a2803101d2 0xf2206ac563127e 0x3ee1a18e070fa6 0x3ec1698fb30181)) (q (w 0x9ac32640c18bfe 0x27a43db8765067e 0x4ac4398929100e 0x2b1479a86d112b2) (w 0x304074809d1cfa 0x3ee29f816516c6 0x234c1a183c91bb9 0x135408e850e821b))) (q (q (w 0x94c44e835f024b 0x3ec47f810d01d2 0x3ee2ff853f06fe 0x15fc086c11d06a5) (w 0x165c07d848d01ca 0x59406a837f0a7e 0x17600f805d018a 0x31602e801f1bc9)) (q (w 0x8cc51287451be5 0x126c06040d5813a 0x140c06040fb891a 0x50646b87d70253) (w 0x5040b1c0c903b9 0x48a0a0c19d0256 0xcec32687fd025a 0x1972091c90910c6))))))) (q (q (q (q (q (q (w 0x58410883d90876 0x20ac0d08a7701da 0x26d438c895912da 0x1dbc0e8812317e6) (w 0x29e415682a9079e 0x504074809d04a6 0x2424431890d0b2e 0x158c48a837f11ea)) (q (w 0x7c062890f114e 0x103c206405d80ba 0x31602485130a6a 0x3dac43782b3021d) (w 0x48e73e89590cbe 0x1264584810d01c9 0x258409281be81cb 0x163a086c95913c6))) (q (q (w 0x14d4207840d130e 0x4343b284410006 0x10dc59a853b0a7a 0x37d4492886f0932) (w 0xe0b2865f1ed6 0x126421b853f1669 0x3dac6fa8003127e 0x15743298deb0cbe)) (q (w 0x3a409186528007 0x17400f8deb0006 0x17aa001c01f1bca 0x1d94513876f131e) (w 0x3c2415980b28247 0x49645988a5033a 0x2c542bf85a103fd 0x22c42b188b70a7e)))) (q (q (q (w 0x22bc45288b3009e 0x13543a08bf48283 0x41e4b081070daa 0x1104083811d0189) (w 0x21fc49a810d0eca 0x14f404a8099015a 0x126459a87b90a76 0x5944a281d91292)) (q (w 0x15c447d8df8818b 0x3940b2819d1282 0x158c062837f0a7e 0x24e2062c14102ca) (w 0x18847e085ab1346 0x27436a89f90e82 0x50406280e91cfa 0x258418183d4818b))) (q (q (w 0x25944c786a717e6 0xc8c3df82bd0572 0xaec1bf8ee7152a 0x23fc48088f9120a) (w 0x7c0a080c50ac6 0xfaa062c00300ba 0x1a0c7198bf3061e 0x25643db8a5b0e32)) (q (w 0x68c09186d10daa 0x17642d640e586fe 0x1e643c783cf0ee6 0xfec3b5821316ee) (w 0x6f412886eb0b7e 0xae415e82f70992 0x41e0ae816109e6 0x1e3c0908e330a69))))) (q (q (q (q (w 0x11451380e50246 0x11604c83fd04ee 0x1d94096864d0ff9 0x67c5ba8959072e) (w 0x3961bf890910c6 0xd442078db30819 0x12428987fd0a6a 0x6844e580950882)) (q (w 0x39408e8397130a 0xaf415c8045020e 0x17942a6854909e6 0x158c48a837f00ae) (w 0x351c47a8911114e 0x243c48688631212 0x7c02e8003018a 0xc7c24b83928007))) (q (q (w 0x93c5c0869f0582 0xcf419f85450a86 0x114c6fc831d0676 0xdfc483891710ce) (w 0x2d0c09487d8808b 0x4ac3ff80450462 0x245c46d88a9051a 0x181c48e8577120e)) (q (w 0x94c118835e808b 0xdfc02280e91cce 0x6742cb85631246 0x241c47b89171152) (w 0xaf46184045923a 0x93c4f48b8107aa 0xc7406786d10676 0x15e1bf896108a6)))) (q (q (q (w 0x2640df80ef09b9 0x26144cf80e70eba 0x150c02b811d0462 0x158c491837f13da) (w 0x241c47b891710ce 0x334022891f1be2 0xc4548577123a 0x1ac42874003803e)) (q (w 0x116196801f9652 0x31d433882eb0cda 0x14cc02ec5c50a5e 0x3d41fc8150812b) (w 0x1e6204cc9bd032e 0x3a4159868900de 0x26642988ab0132 0x1b458a85390a6d))) (q (q (w 0x1c453f85bd0a16 0x8844de819713ee 0x2640448f0901d2 0x22c42978671116e) (w 0x13c45988a5033a 0xc2998003012a 0x17602e8002809f 0x31d475783210089)) (q (w 0x20a2036c52f008b 0x266641809584e6 0xf8a062c6710005 0x14e41fb8b09014e) (w 0x24d41198798819f 0x2741598b030c1e 0x14dc044807081cb 0xa9c0bb83f71382)))))) (q (q (q (q (q (w 0x19dc691811d1052 0x28bc3ce863b06fe 0x167c5028877125a 0x143a073c2210b96) (w 0x126423b87450db2 0x27dc0388fbc81eb 0x39c06780f50112 0x15740cb83f90a16)) (q (w 0x1c62e5852f0442 0x67429c83f70131 0x25204cc92d10ee 0x21dc0ce8c831e52) (w 0x2eb42f94095925a 0xa1c10384ce819f 0x137c7ea846f0c02 0x5dc070806b0a6e))) (q (q (w 0x1ae004804b00f2 0xf8203cc50b0b75 0x83474380e7823e 0x1ac219853700f2) (w 0x1340bb812b1012 0x2a1404c8095019e 0x3c0c1bf8a79054e 0x167c43b892d145e)) (q (w 0x2742e5852f164a 0x174062807101d2 0x392035c003009e 0x1c4074806b0932) (w 0x17402780030b7a 0x2564337406b818a 0x39c15682a91c42 0x20241bf804d14f2)))) (q (q (q (w 0x24b47818949019e 0x274297859f10ee 0x1d145e18da080e3 0xacc07285910466) (w 0x1ca404e80710932 0x1c629789bd01d2 0x5400c81970a61 0x1c4035800f07a6)) (q (w 0x13c00180c50a5e 0x1924131400f80ba 0x1a0c5c583170a92 0x1edc52d85bd1e66) (w 0x3a438d871f137a 0xdfc02985e508f6 0x14bc47f8671120a 0x217c469890111f2))) (q (q (w 0x13c001805d001e 0x9ca007c0030a66 0x2494437882514aa 0x32c0c9404f833a) (w 0x1f7c3c68f8f05a6 0x1c626f87e480d7 0x13e02785511049 0x674038816300d5)) (q (w 0x28142ae812b0cbe 0xc00786710762 0x38241a3803480d7 0x1f7c1538caf1a5a) (w 0x94c1bf8eb714f2 0x1c432f8df5127e 0x1ac074809d0762 0xc00786711bd6))))) (q (q (q (q (w 0x256038863c80d7 0x2014324833d14d5 0x103c24084471826 0x17942798d59012a) (w 0x2494338893f06fe 0x37d47b5849910de 0x195204aca050cbe 0x2546f54099869e)) (q (w 0x194c035800f0006 0x3e007820b001e 0x173c63d83150c39 0x14ca035c53907ee) (w 0x13ba007c003001e 0x19245c5860b1826 0x26f434185bd0c8e 0x219c48e852f1fb2))) (q (q (w 0x1c6c3db88f7122e 0xdfc23d871f14b6 0x22a400186711246 0x3c46d805d123e) (w 0xacc4d0891c812b 0x25b404a80e9053a 0x248c1bf847b0e32 0x67402e891f0ce2)) (q (w 0x3c46d88a90006 0xc299800f019a 0x151c313834a8007 0x39cc6a3400f96ce) (w 0x137c1f3405d8b02 0x16e204ac50f0a26 0x31fc38e820d0b7a 0x22cc62f87cd0526)))) (q (q (q (w 0x1004003869c818b 0x396445940078512 0x33e45387cd116e 0x17f415a80911d05) (w 0x16142e787dc81cb 0x3a2073c4b90b6a 0x87c07440f5842e 0x2de05b80e8820f)) (q (w 0x3a2061c28d0185 0xb34074410d853e 0x50614682e08253 0x3a20a8c22101d1) (w 0xa6c07440ab8156 0x2d605a80e882bb 0x3a205ec0bd01d1 0xb2c07440a18142))) (q (q (w 0x58e14682e682c3 0x3a20bbc29701d1 0xa34113417f9492 0x65e14686388327) (w 0x3a20cec28d1575 0xa3431f41f1989a 0x81655b80e883ff 0x3a2103cce101d1)) (q (w 0x348c07442119946 0x35e06b80e88427 0x3a210bca2101d1 0x35ac074421f9ad2) (w 0x88e14687388443 0x3a2113cd8901d1 0x315c074422b937a 0x8de43d80e88463))))))))) (q (q (q (q (q (q (q (q (w 0x3a211ecf8301d1 0xa3401742479e7a 0x34e14680d2805f 0x3a2128c28d060d) (w 0x94074425d84fa 0x98e26680e8804b 0x3a20d6c1ad01d1 0x15b407442738e5e)) (q (w 0xa162c180e884fb 0x3a2143ce3d01d1 0x33640744147828e 0xa5e17a80e88527) (w 0x3a214dc28d09a5 0x184c074429d997a 0x936146824c853f 0x3a215acfdb01d1))) (q (q (w 0xa6407442b78e86 0xae61f680e88533 0x3a215ec71101d1 0x71407442cb9ef6) (w 0xb3617c80e8838b 0xe32169cc4501d1 0x6e407442dd851a 0xc601880e88373)) (q (w 0xd2056c0ad01d1 0x9040744035851a 0xb8627680e88483 0x3a201cc03901d1) (w 0xa3413840fb81f6 0x2ee05d80e884e3 0x3a204cc09901d1 0x360c07440c18182)))) (q (q (q (w 0x5260a480e8851b 0x3a2173c55d01d1 0x2c4467c40e98812 0x3e40d800e85eb) (w 0xa2217bc6e5000d 0x119a17cc9c3130e 0xc4a181c70b0e32 0x1c4144430788f2)) (q (w 0xc242c240718762 0x227c00188348613 0x5ec10b430f805a 0xb40d4884082f7) (w 0xc5629f8b308353 0x1a1a190c51d0019 0xe2c13241e383c6 0x175c23a43418bca))) (q (q (w 0x3a141788091093a 0x35c479181ea85e3 0x3564299835683d7 0x1f9c0ec8b568687) (w 0x213c7a5884f120a 0x22f464483728697 0x232441b88bf071e 0x15cc21e434d805a)) (q (w 0xd76221848686a7 0x7be0f781e918e9 0x5a416581070809 0x5a61668217017a) (w 0x7742af86e1044d 0x4ac02583f3010e 0x2ab401689c305f2 0x38240ed86710132))))) (q (q (q (q (w 0x2fe432f823f11c6 0x7c2043c099005a 0x2ab40edc081140a 0x312210bc58711c6) (w 0x85c05787df12f2 0x22bc463893f1236 0x21c6fa8f6b0cbe 0x2141134087805a)) (q (w 0x12c0ef86e10abe 0x4ac4e1816907e6 0x2ab4016813905f2 0x2f45fc825d040a) (w 0x7c210bc6710132 0x2f4040822102f6 0x85c2c3817b840a 0x1f32043caad010e))) (q (q (w 0x85e153829904ae 0x229a110c2b904f9 0x22cc45b88a9042e 0x274441642179162) (w 0x454003422794be 0x2cd429c819b03ba 0x10bc6808065088a 0x2cbc7a34007805a)) (q (w 0xd4409683370a1e 0x255c0ee806597aa 0x1f9c2548227000e 0x13dc01688cf122a) (w 0x1f3c12b88be800f 0x12d43eb41159192 0x105c21f4227921e 0x193c1918a9508aa)))) (q (q (q (w 0x59430b85ed162e 0x1edc52d82270a7e 0x1c6438d871f13c6 0x1c08a8b9306fe) (w 0x6a40268471005a 0x306c2eb8322800f 0x2524188853f0c2e 0x1c46589411222)) (q (w 0x152003c1a9005a 0x150c18f8b750286 0x129c19d835108ae 0xdfc5c084f30646) (w 0x3f6449185770fb2 0x247c4338917120e 0x6a410b80071182 0x88415382810532))) (q (q (w 0xb431b81f1009a 0x14cc2ff84f70ac6 0x2152003c087155a 0x25c400d40558c6e) (w 0x2ec43289ef10d2 0x18dc05a80af0112 0x2d429981a900aa 0x2ab42b18007015e)) (q (w 0x1940ef4007810e 0xb2c0b4886b04e6 0xb431b8139134e 0x1c556817b017a) (w 0x5443634007810e 0x522032c00700ab 0x1c03280878a66 0x270c527863c800f)))))) (q (q (q (q (q (w 0x112c06f822080cb 0x155412e8487180e 0x2ee27b800717f2 0x13dc05d81db0b0d) (w 0xc2205dc09908c2 0x2f67d989c30aaa 0x378206fc0070ce2 0x37c2c38a05016a)) (q (w 0x61205dc4610176 0x17240c38289181e 0x18dc1fa843103e2 0x13dc00380bb08c2) (w 0x7a40fd8ac481bf 0x21544f7885903da 0x3ecc31b886501ae 0x14cc2b18461005a))) (q (q (w 0x37c06bc0b50112 0x12cc20f40df8176 0x81431b81390596 0x1c23080bb01be) (w 0x2c3414440078bbe 0x293c14440bb8762 0x44c0a640df8762 0x49c336851b0492)) (q (w 0x44e1a88b550eaa 0x1c08ac02d0729 0x44c0ee412788e2 0x20406f81f08227) (w 0x118400381270b0e 0x524257835c8293 0x52600381270b0e 0x161c04084611bc1)))) (q (q (q (w 0xb4089414d824e 0x11840a480af029a 0x641864113824e 0x161c04084610226) (w 0x9e40734019824e 0x11c409385870032 0x1d1c2c34019800e 0x11c400c8aad02f6)) (q (w 0x15cc1104019800e 0x1e00382470026 0x35c27b863703e1 0x6455685ff000e) (w 0x1c0438055000f 0x2940d98b58800f 0xb41364019826a 0x14fc181836480ab))) (q (q (w 0x296029893e810f 0x35e6fa865f08a1 0x17cc00382670642 0x1602089c081155a) (w 0x18c41ef8ae9076e 0x2584595811f0092 0x1c844ac870b1396 0xbbc59540498e32)) (q (w 0x7e437b848513d2 0x1244c9833f0206 0x25c049837906f6 0x3814402844f1366) (w 0x249448d890d12de 0x94c07c82f910de 0x3dac6fa865f0566 0x44c1338deb000e))))) (q (q (q (q (w 0x35c7b5404999ea 0x12206bc00704ce 0x14cc024c0d70416 0x3e6024856281af) (w 0xa3c24282af03f1 0x1c22081c47314ee 0x3bc0768d0913ce 0x44e01688bf113e)) (q (w 0x1b4407989e90e11 0x227c089819f0eb2 0x3ce01688bf071e 0x15f43b5843508d9) (w 0x272c3c7852515ca 0x1bdc37d896d1456 0xe0c1c080f30206 0x233c2f2853f073e))) (q (q (w 0x18dc42c804d01f2 0x154460838f117e 0x230c46588c71192 0x2ab4016889f10ae) (w 0x44e02480d7000e 0xd542d285a914cd 0xc4c2be41278566 0x127c4e587b70293)) (q (w 0x2c4c3cb87910946 0x3bc292414d8c16 0x12144ac89e3075a 0x522077c0970872) (w 0x5263b287b5166e 0x5244b680ef0c41 0x16942e085bf03f2 0x15bc1c58387029a)))) (q (q (q (w 0x158c45b85e50a7e 0x22bc45488a70566 0x214c45588b11166 0x10fa077c007005a) (w 0x193c251849f13c6 0x2c5c02681650e32 0x3bbc4878b9306fe 0x52648e89450f4a)) (q (w 0x1b9417b84450549 0x342200ac015025a 0xc7c515853b09b2 0x224c0cf84a30da2) (w 0x54406852b023e 0x179c2d2820f0d3e 0x13409383550206 0xba4044893510fe))) (q (q (w 0x3b6c3f382b304a6 0x1c041148192802b 0x474076833b066a 0xd9c4b0899305da) (w 0x25b44f486d70e32 0xdec00a86f70df6 0x24d448a89b306f2 0x94c1598aad1e96)) (q (w 0x193c4844015800e 0x54029837f0b2a 0xacc556802d0bb6 0x29200ac637000e) (w 0x94c2f08015124a 0xacc07c86370292 0x3bc556800708e2 0x5602480d70226))))))) (q (q (q (q (q (q (w 0x2524043c37f010d 0x3c0c48883110ac6 0x44c0778015123e 0x56024800701ae) (w 0x21240298563109d 0x210c41b884b1082 0x12400a80a5906a 0x562ef8007005a)) (q (w 0x21a2024c30b0681 0xc8405e40d78bb6 0x3daa076c5df002a 0x28146f040ef8bbe) (w 0x24fa07ccaad0102 0x256438c865f1726 0x143c08e8b1e8207 0x327c2c285010976))) (q (q (w 0x1c4e1867b0c7a 0x3e413382b30206 0x3b400a80071bd6 0x14cc076c5df01de) (w 0x13fc053839e81df 0x17941fa85c90a72 0x232402a88cf071e 0xb444f88bb1196)) (q (w 0x540768563000e 0x2d847b040f981de 0x15bc70b89b30e36 0x13fc32280a701fa) (w 0x10c42e48c9f0a72 0xacc01683f51f66 0x540768563000e 0x404a081c0f901de)))) (q (q (q (w 0x14e441487b50c8a 0x17240e6870b193e 0xfd43f183650862 0x24444a48edb06fe) (w 0x22cc78189410622 0x3bc07c810311d6 0x540768563000e 0x3b60c580158bbe)) (q (w 0x169410a8ccf1c31 0x1bd411784190046 0xdfc1ac84f314f2 0x3b42b1884f195a) (w 0x212c42482b304a6 0xb400a8835106e 0x11c408a4015800e 0x1ac0b94023802a))) (q (q (w 0x110c2438089009e 0x231c3c680df095e 0x197c457893f1236 0x9c4556802d0102) (w 0x13e0118015000e 0x246c4868253010d 0x37d4457893f12de 0x8c02782670cbe)) (q (w 0x11c41ca4023800e 0x8e2ef8022809f 0x9d4270832b0a1d 0x1ae1e3858b0cd2) (w 0x12bc03e812b03b9 0xb431b885500d6 0x1c1388563155a 0x1f9a043c0150046))))) (q (q (q (q (w 0x27bc4a28edb00fa 0x31a076c8cf122a 0x23456482d51ca6 0x14fc03e80f30f9e) (w 0x23041c788bf10b2 0x12bc076844f1186 0x14cc043863700d6 0x54011856304e2)) (q (w 0x31e0168007155a 0x1f5c153808d14f1 0x3c54129807d087a 0x12bc1f9890f10ca) (w 0x1e9403e859a81df 0xa9c7a6848681e7 0x94c5678c1b0112 0x3e61bf84af01e6))) (q (q (w 0x3e40b28ced01dd 0x12bc07680c706fe 0x17fc043863700d6 0x2ab401685630a66) (w 0x8c00a800704e2 0x21e67a80238bbe 0x1f1c24382b11c75 0x118c3b8807d088a)) (q (w 0xbb413a863700d6 0xd5c1bf83031cd6 0x21c2b1884f0a66 0x9c4556884904a6) (w 0x20dc41a8015000e 0x8e2ef8023005a 0x11c42da87470761 0x3640a040878972)))) (q (q (q (w 0x21c429782db0486 0x17140e98427009e 0x31e1388086809f 0xec400784491049) (w 0x37ac32f890d127e 0x31c25c8271017a 0x13c00380150046 0x8c25c8007005a)) (q (w 0x1eec3e6404f802a 0x215405380fd00fa 0x18dc03584310892 0x12e4556802d113e) (w 0x13c2b1802301ce 0x1f600a800704e2 0x90c153829101e5 0x301c23480a701fa))) (q (q (w 0x161403584310892 0x158c073807d0c6e 0x1c1388aad005a 0x13c00a80230972) (w 0x2bc42a5888e80fb 0x74c35b80bd8af6 0x54011804f00fa 0x161421880a8809f)) (q (w 0x8c00a84b9009e 0x65c503819c802b 0x2ab400a80070272 0x1ac257841e8047) (w 0x4e431b8d79197e 0xc040f7404f955a 0x6742a78c9e80d7 0x2ab409c84310a1e)))))) (q (q (q (q (q (w 0x1e00a80070046 0x1c0118563009d 0x3c7a003c5df002a 0x22fa00ac02d0066) (w 0x1c45e838f05f6 0xe0434d4023805a 0x50c34f81a30c92 0x14ac09181d0809f)) (q (w 0x16e02d879280fb 0x1fd4026804f00f9 0x28143878be101ae 0x1c3415782ab00b6) (w 0x8c33888cf0bca 0x54644865f118e 0x22f446088c90692 0x215c46188cb106e))) (q (q (w 0x13e003830f005a 0x16e2878c430461 0x198c58285e313e9 0x327471784370842) (w 0x16f4006867107f2 0xb843338ba90712 0x20ec32f884702a2 0x264424884b107a)) (q (w 0x1c02780031082 0x16a03ec52f005a 0x16e0a882e700f2 0x197c42381510426) (w 0x32b41bf84f3054e 0xc3c297807d109e 0x210441e84991076 0x1c02780031096)))) (q (q (q (w 0xcfc718407d805a 0x14ac00286ed1fae 0x154c15985170a32 0x2a341fc85e70b6e) (w 0x834338883f196e 0x289c3e087eb1d82 0x211c087870f12da 0xacc029884f0cbe)) (q (w 0x212424c807d04a6 0x210c41e884b1082 0xc3c0278003105e 0x13e003802d0a5e) (w 0x14fc58a85a30ac9 0x158c4678533117e 0x23241a48033118e 0x227c46588bd1182))) (q (q (w 0x13c003802d0006 0x213c1bf834280fb 0x212c42088490ac6 0x1f441a8837107a) (w 0x1f60278007005a 0xd2464485330045 0xb400188c11192 0x29403e804f000e)) (q (w 0x13e016804f00fa 0x289c0d98b87021d 0xee44378cb70a4e 0x1f609c890d098e) (w 0x4e45028f81056d 0x37d403e88ae814b 0x2ac35086530cbe 0x29433a8105134e))))) (q (q (q (q (w 0x1c00a850f0cd6 0x56027813905ce 0x540a880790a1d 0x56297804f0272) (w 0x18ec0a880a50ce9 0x1f600382e70272 0x5602780150016 0x13c00a82bd00f9)) (q (w 0x2a1475d89d4802b 0xee421b88170366 0x232402a8671117e 0x1c1a488bd113e) (w 0x7ac46440a5805a 0x22f41a480a5119e 0x1c00a802d113e 0x32ec31d40a5809e))) (q (q (w 0x2a609c8251032e 0x13d422e867f0431 0x15fc30683c3031a 0x3c140ef8a250b02) (w 0x18ec662820d0d42 0x1ca42c9851d005a 0x1e643b783170b7a 0x269c338808900ea)) (q (w 0x2a431481391f02 0x1c05282b3009e 0x2e7451240c7802a 0x16f406382dd014e) (w 0x1e64338852f062e 0x3e044d3808900ea 0x2a431482b3005a 0x4e400a8007014a)))) (q (q (q (w 0x1e2c45240c7809e 0x150441340d7800e 0x35c24c8b09196e 0x272c4d3835502d6) (w 0x1c84044896d144e 0xcec4c989b70e32 0xbac17f800d0666 0x144c10683f90746)) (q (w 0x18a409c863b197e 0x35c10489b2801b 0x1c01688a51da2 0x39e09c83cc81b3) (w 0x39c4d3808905f9 0x3416e80d90932 0x361598139000e 0x2292076c07516b9))) (q (q (w 0x143c58484d51e3a 0x1c6439089e31396 0xb452f80a71c2e 0x3b415d40ef800e) (w 0xfe44d3808903ce 0x1a840ca820d02d6 0x6cc31d8cbf0a26 0x31c00680ef05ba)) (q (w 0x29415980a90c52 0x1c00a802d0272 0x2a1403a400d809e 0x29609c8089198a) (w 0x2522063c00d1ed5 0x33143388a850d56 0x232c7c089a70112 0x3ce00588b3005a)))))))) (q (q (q (q (q (w 0x1844c289df01c1 0x269c4cc8995029e 0xa9c5498cc50366 0x3e609c800b1196) (w 0x240435084e901d9 0x1d7428c84d68207 0x28944c28bbb0136 0x26644148995029e)) (q (w 0x40c66281b3134e 0x1ca440489ab01f2 0x244428983f90746 0x18a45ec879d01e6) (w 0x4e431d820d018e 0x232c4968877002a 0x13c00588b3005a 0x3600680071202))) (q (q (w 0x248c1bf8c5514f1 0x29ec4d380890ce2 0x26e01688c11152 0x1a843ec809101d9) (w 0x31e48f82b311ee 0x102c1be8c531365 0xfe406340ed9042 0x26c07681b30a26)) (q (w 0x4e432f891b0c52 0xacc02780071152 0x3448f802d1182 0x4ec65f400d802a) (w 0x4e431b8211059a 0x4ec1974015805a 0x3431b8211134e 0x1b2a04dc04f005a)))) (q (q (q (w 0x2c2426a876513c6 0x26c45f8ef10a1e 0x13c09c8015102e 0xb400388bd113e) (w 0x2dc09d4015801a 0x13544ae823c8137 0x31e09c850f1422 0x2c243b289e30136)) (q (w 0x229445b88a70a7e 0x23d204dc261000e 0x1d744e580c71612 0x72c0a78a5f130a) (w 0xb4508823d059a 0x26c0568139000e 0x5413085330ac6 0x7b200ac04f001a))) (q (q (w 0x101c1e580b70a2a 0x2a1475d90268137 0x14cc45f81ab0366 0x227c45e83491192) (w 0x188a056c007005a 0x229447c88ff00a6 0x2c5c1134053800e 0x1dbc3cc8201019e)) (q (w 0x65404880750e8a 0x12642b180ef0366 0xacc09c853300a6 0x54027802d015a) (w 0x26a00ac00d000e 0x2406340538272 0xcec3b2821f13c6 0x26e29f81bb0afe))))) (q (q (q (q (w 0x20a40a787bd0961 0x1a8405581b3134e 0x10dc4a4837f0136 0x4e429989110ac6) (w 0x232c480800b11d6 0x3402788b3005a 0x26e00a8941000e 0x1a8454284e9204d)) (q (w 0x10dc34588290366 0x14cc48889411e06 0x2404459802d1196 0x13c00a800d000e) (w 0x17a441040158136 0x24747ec8df111be 0x247c48385631246 0xb446088a90a66))) (q (q (w 0x3400a804f000e 0x1c2c7cf8330801b 0x1bd438c833b041a 0x94c1598e1703ee) (w 0x13e502807c802b 0x103421188130b19 0x143c084851309be 0x1dc08881908137)) (q (w 0x18bc1d9840f063e 0xd8c35785bd0baa 0x296c0fc869f0cda 0xcfc36489e90efe) (w 0x1b54127833b067a 0x171c18e8b750da2 0x73452a8a3b104a 0xb446388470192)))) (q (q (w 0x34492886f115e 0x296c255866c80ef 0x40047f386d50676 0x24e402680770fbe) (w 0x211c46388fd0f1a 0x8404d811d0cbe 0x2640168a05088e 0x26e006800705ce)) (q (w 0x15ac6848a3b0f79 0x108c2c685850a72 0x144c26a84e30d1a 0x1c28781090cea) (w 0x22bc01688c7001a 0x55c96f121a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671486287045049010348046),(1,8265069192110716493855),(2,3874275668825586860071),(3,1695930),(5,131952066846832),(6,16107962554),(7,563013181447299101),(9,98967590600843),(10,2312474501607698027521446108323874),(11,98967590600851),(12,981886984019648647),(13,657604719695413264),(14,132506654998642),(15,9298244507665484136563),(16,123707944271896),(17,65893319839721854863663118),(18,1085462628623540270),(22,193),(23,126455045496879),(24,9298244507111969931310),(25,15502671918),(26,8892366584704480509999),(27,76171219006802245734318260),(28,571984519841938718967707582495),(29,12323713114717175406609),(31,82209907568657337927475207),(34,1135039612752511091),(35,792357794553540476388529004574),(36,61147023387113378019977310188389924898),(39,986390583646773294),(40,132506654998701),(41,1040438177221984302),(42,102258876735531),(43,1393951762444995800190362774246325678791409686),(45,571996609616828359555783442462),(46,106394327545140724812750936),(49,8892366595152122757234),(50,76171182108824793546645619),(53,1085494513588322438),(54,138554640228467),(55,1072086299564922611997169934350),(56,623994626066952115445111996531),(58,15975555943513926787086),(59,21925089398859372776786003897570735019784092696586),(60,8523413691580558917747),(61,309514329630111447007919161370),(62,837756951664156718),(64,14698537099),(65,1771099123350428106766),(67,8892344073854578606195),(69,199017712181283),(74,1040451924137623702),(76,102265923723310),(77,594280740172122033813736792110),(80,79724190720046),(82,1072128616654582072732289605679),(83,1135012671697158205),(84,1035930179547848751),(85,39881505367554394449131222174360453151),(87,113809185431598),(88,1482899),(89,34155954793723862473629710),(90,113809051181102),(91,87420772081710),(92,102815008604224),(93,76171218885206154971357299),(94,1085494515870302322),(95,1080990368702030024),(96,8892285521005866500112),(97,7600707155339020124207),(98,500951145502327419799771526750386715484174),(101,1941675),(102,126458870521952),(105,1035925780897587247),(106,2089335801365410400344740660109343),(107,102259816259627),(108,65893320060397137160437807),(109,102815881322631),(110,139104396042385),(111,9298244492823016661107),(113,131956496031856),(114,11142342383908612857873),(115,10671579283),(116,1085497266461089838),(122,11342766126),(125,72845602564732349896581166),(126,981886983817388059),(127,1035951623313670344),(128,981900727042334777),(129,39881383643375330378268132719074869295),(131,11208286254),(133,14942015839136175546378),(134,96768433111086),(141,6826047444147654483982),(145,1589814654228750350),(146,4868288392391437480103747749535775),(148,132503030800430),(149,1523865),(159,12550865062),(160,7084346956007787855919),(161,15089589791725851959306),(162,569510450458629531428922548271),(163,62569069307995462026018862),(165,124836680667673518697365535),(168,15503515694),(169,1012672734756945604285812719641),(172,842268247806033966),(174,94019452526638),(176,97318121644078),(177,1080969475564634159),(179,69521536658090267861590063),(186,12550824087),(187,97318256042030),(188,264949393471234821048244518918),(191,932347939015188526),(199,11946762390),(201,1035920284480225327),(203,69520097492256814946738223),(204,121510666289266),(206,1035925780897513519),(210,45639163565476566330982414),(211,2535566147433517388750229428477978),(214,131953945608238),(218,8043708259925788049435),(220,1040418934962929710),(221,37782510941179012280967224),(222,1823976541990764550),(223,104576031409769848825667615),(226,12550660142),(227,11879653526),(228,1841990940500246534),(231,4421956506829909576182367955173390),(232,1585335794821357645),(234,1013430876666085521),(236,1135026961186938955),(241,1360219033223684131),(242,842274296059617415),(244,873790146729820294),(246,873796743799586950),(249,1012721393246394805571377389593),(253,11946737721),(254,873793445264703622),(255,69520097492256815550717999),(259,8892141388778313203742),(264,7084265876919165648942),(265,96768164454446),(266,1324114368224616454),(269,792676968012324879),(273,1085495614509203503),(277,127558852821038),(281,130869909614858717284786190),(282,981900729592725619),(283,14697947182),(284,2398328957551734112270),(285,37782510941178463129034769),(288,833264898251276334),(290,8855085735304879136783),(291,132502493683758),(293,8486484175187219120243),(294,91280983579209279060885518),(296,15436242991),(299,37783101309056312618123281),(300,10994736881380184383498),(301,102815948431406),(304,10671513714),(305,6973711529760827613230),(306,7464206541237453734074509424951330),(307,15435980864),(309,114859537981668596111482906),(315,827016489835519112375316299790),(317,896334482500680631084009250846),(318,837768498549981230),(319,102265722683507),(322,8892172915076022714414),(323,842269897073451054),(324,116561924391106),(325,71333560175304735051579531),(326,62266173711751757956251694),(329,5829828732562004361246),(331,1085466478256726062),(333,1035920284480356399),(334,87421510279214),(335,1040434328327315502),(336,15436726467),(337,475416127398818515905950474287),(346,7158178967747667476526),(349,9298140911124588765262),(352,2271877479334687806636249575604240),(353,1072128616654514500039738646542),(354,264946674421302480245042307089),(355,1441253593167962159),(356,8855364983772758269967),(358,716158662482157614),(359,8892366588004559020166),(360,15938703036698266828879),(361,837760800559054894),(362,37782510941179011878084622),(363,864753807128240192),(364,16174743721),(366,927828944950026287),(367,2810221965602572478357066892271083688162762799),(368,127558851911726),(369,15503843487),(370,8597196169774670299250),(371,102263642021934),(376,7464753769368126177029977337618449),(378,32342344757422828942909466),(384,16175128771),(385,1418702608272990267),(386,13577312604387119996975),(387,4237311747848049698407693203666397393345642540),(391,1008919578712195130),(392,8855419042361449373723),(394,72846303590546747431591995),(395,911200040096040562996972101680),(396,7464521003396424265348751385165871),(397,1860030631870980113),(401,4612172457769041354800),(402,1139543212715466977),(418,8855301948774091194429),(420,8855365002463449587776),(421,623987673857896970609289560144),(422,68010121061582816865157167),(425,8892285521011236249646),(427,9298167939323516395550),(432,1013431426018943090),(441,68006025366425663801868302),(450,123323420671525002857349199),(452,1482918),(455,8043645209524696244251),(456,10133684248),(462,1013423729303707798),(464,864788995594485904),(465,131957033328807),(466,1135039058096791582),(468,1010265462141132823406800633881),(469,1532018),(471,1135028616763654330),(472,138554639982707),(474,132506654736498),(480,1085491219483205826),(482,1445699466152894481),(487,1072090532096639916701118726186),(491,1135039612752470131),(494,594267438040021104827860115473),(498,130869909614858166656557073),(500,1085497266058666129),(501,4317051569790144544820),(504,132506252288176),(506,131956832116850),(511,1468229558448218118),(513,309519165923762285324668370958),(518,1035941177416278150),(522,10588791429714879569951),(525,55916988558237004380774447),(531,132506654998704),(532,9298194926832661831741),(540,14942272545964605792262),(548,1013424278791012509),(550,119860593516682),(556,837752003123634222),(557,1013426478418247825),(559,1085491220020101314),(562,1892505),(564,132505983885488),(565,34155069282441685553725471),(573,11806956645348247347260),(577,102816351092904),(580,71333560143779537324466315),(581,98967590625448),(592,12987070839973862924367),(594,132503030603822),(603,1085466478256726161),(610,8892366595151384559730),(612,14351832620417824284678),(624,14295916658),(626,14698143891),(629,1013431426891710658),(632,1035941177415950490),(633,4169450593402942357552),(636,10994750418568285085706),(637,126458535329822),(638,1085470326144426030),(641,1085484072456175761),(642,15790705694060463734807),(648,37781330205424962569977873),(655,37782510941183410327478328),(661,15052993577442018426905),(663,1859699),(665,1794162),(683,1085462629361762350),(684,981871590654828571),(689,2072690),(691,1080984870673580113),(697,132503030833198),(698,98967590600871),(701,1085494515870302376),(708,194621209362531),(709,16443416690),(711,119860996128883),(713,202317723639856),(715,126458133069938),(716,126457931768014),(718,34155069282443883503108113),(727,132506655039602),(737,1621353597059530792),(744,8523409193479026483315),(745,8855365002462174257199),(746,1080992019110232232),(750,1012731670813146649329471389730),(751,1892559),(758,37782510941183410327478320),(763,747788326878469900157426458666),(767,1482866),(769,34155991682703462462791694),(770,1135039612752101547),(772,8744319704667785756728),(780,69820078178626566405603359),(783,708167596529329799217442840607),(788,1040433779175383155),(794,119860794826867),(795,1204338),(797,837760800223543411),(798,9298240003518248845427),(800,138554036166771),(801,76171182108806100037197939),(805,526983834202693650),(806,479138343840596640478417246265181223534617),(807,37783211944481458322112560),(808,5111677294940614014476529269202970),(809,126457662562382),(819,127008761233454),(826,69521278336081311319507059),(829,9298240003518852825203),(834,1135039612752388211),(836,111225787599529898595065903),(837,29319808766378283138105373),(838,69521278363136448215449715),(841,1035951619890266128),(842,309519165923766788373600247825),(843,105561438502976),(847,15089887040847405711394),(848,1080987069696835665),(850,111230473644509812654211102),(852,15571050708),(854,93469629595694),(859,132506654777458),(861,37782879903088132489469969),(862,1507475),(864,1103501769634365555),(865,1085494518890209394),(866,623989487689438337708596133935),(870,14698070130),(875,3514655),(878,1171591),(880,97318390079534),(881,26307608678),(883,3186983),(886,3350823),(890,2398346971951317467174),(892,842260551895662620),(894,34155991687194967395319822),(898,9298140884736309698590),(901,3383611),(910,12322933991431280402446),(914,3187015),(916,1900697),(918,27381350502),(921,3219811),(926,594279228978066643760893263987),(942,3514715),(952,711649014735487006),(966,1035908187906162790),(974,1080944184179867760),(977,702641815480746012),(978,80273610948714),(987,3416445),(992,3383659),(1010,126457931743432),(1032,128108541395150),(1041,86445796998759650079006742),(1066,837749804301860922),(1072,927821796849270862),(1096,37782879822009044203593745),(1110,32341680553021941620269073),(1134,123617277192009961460531234),(1177,1794151),(1196,3383583),(1202,3547457),(1206,3383599),(1207,8486484160886587252763),(1218,15791088502777636675610),(1219,139104328925397),(1223,3547423),(1225,1441214007528063023),(1227,2482463),(1232,11142315338119512449038),(1235,10671571086),(1236,3579082724901046837265),(1238,14027399318),(1241,2398346977998698528794),(1243,4169256925423617753102),(1248,2398346971950243561486),(1249,119860660609139),(1253,3514721),(1257,3514703),(1264,3579082729848245289008),(1265,3383643),(1268,3416379),(1271,1134987379708313724),(1276,3481903),(1277,11585302958295141015578),(1279,3547439),(1283,1466515),(1288,82473171107974),(1289,842260551895662682),(1298,2398346971951317434382),(1299,3383631),(1307,2951834874649078087697),(1309,8486340029205837258813),(1313,2398328957551734079502),(1319,1745043),(1325,3481969),(1327,1135030266030686301),(1328,94905289007684416478355482),(1330,2398328957552807952398),(1333,4612208495362153349176),(1344,932332544376094859),(1346,1080969473349263407),(1366,1695879),(1368,1507433),(1369,860217),(1383,2213875024314985824270),(1384,4612208486566060326968),(1390,5111707024242342303580878660919343),(1403,1441187618846277661),(1407,1720455),(1412,1585329197751697487),(1419,37782510941179012280967216),(1420,15906644173),(1421,1085495067303846033),(1428,16376537319),(1430,15503450247),(1433,157240296464398),(1445,37782879876059934434238478),(1452,981886983818403975),(1453,4169319985712931749905),(1457,3579082724898160984081),(1458,1441220604597829685),(1464,5534437603311664840718),(1465,19647258443769735656218646),(1479,1507445),(1481,1441220604597854256),(1488,14020088509751939129436),(1492,15503999177),(1502,15503376519),(1506,8892168412026620747834),(1514,1458329),(1516,15503794326),(1517,12323141198251194712143),(1520,1892487),(1526,16980443317),(1531,102815478497427),(1532,2072757),(1536,1892521),(1540,85222285762590),(1548,117269494144196338226946082),(1556,122105197422654854925770786),(1557,309514329630133965006056054801),(1563,94905289007702009469853725),(1565,15570739350),(1566,1657454962584191024),(1572,37783101309046965024546833),(1584,11031603344631304355874),(1586,936862535705018507),(1594,132506655146150),(1596,14832804024),(1598,927828394320977935),(1599,13577312602188029493265),(1601,8855274911783164182555),(1604,7600923336362504347663),(1614,810742502202261534),(1615,134156526600392),(1619,7084391984856363483200),(1626,1634868793652772943),(1628,12322906976431257542670),(1631,87420973432966),(1634,87420973490319),(1635,109412078534791),(1636,87421510402183),(1640,1625855543258439686),(1650,1008923428546789520),(1651,8892141388778314014750),(1654,1974441),(1656,1139543208419901470),(1658,126454441336862),(1659,981871585487577118),(1661,12322861933837510909966),(1666,11208310919),(1683,8892344068353730928655),(1688,27808651491857247890653210),(1696,11946483758),(1707,11843372707404541820988),(1720,37783101309046414865981457),(1721,8486484144393913065499),(1730,873801144060690566),(1750,842272647530389658),(1761,842272647530389643),(1782,873799492578656390),(1786,15435980906),(1796,1035926881885814886),(1803,1441214007528095791),(1804,197919140020263),(1807,2914801762269296582678),(1808,1288072927291629590),(1809,2398328957001978265617),(1810,109412398870107956041179215),(1815,837770697841623155),(1817,13578388967448719925321),(1830,1085497267669303441),(1838,14020088509750865256508),(1845,11585037196439035723823),(1846,6368958896100940945220405467365416),(1854,10551947481162623344671),(1862,96768164479022),(1867,9298086840439994327101),(1869,132506654843053),(1878,1022608598670017849016742961166),(1879,16175128760),(1883,2914878330610391531537),(1885,7600923328665922953231),(1887,34156139337732942140547119),(1889,9298140877039728304144),(1890,8265136755452319170704),(1906,6973711525362110013470),(1911,1135026959979126877),(1915,1288061931101593614),(1921,1080966172666880043),(1924,7600896314764337471503),(1935,126456723038272),(1943,1135039061318017102),(1959,8117414155483744403483),(1961,101715027345545),(1962,72845455256518530608226440),(1966,128108608151702),(1968,1135009369000632363),(1973,131956831314032),(1987,34155954789203220348674062),(2005,4462655056206179551408873255616652),(2009,195),(2012,13577312604388730609711),(2018,109417084915114256768811050),(2020,896344759624399818668859056158),(2022,8855279415932480438384),(2027,4169432579004432842799),(2028,1135039062525976672),(2036,510089330454440614311525269518),(2042,96768432914478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdfc412859d0d25 0x2d6c3ef40ad801e 0x13449c843700ee 0x4cc096878d0042) (w 0x24344b780ab023a 0x26c32f884711fa 0x1c04c802d05ce 0x13c03bcf6b001a)) (q (w 0x26e09a8458809f 0x261424e89d317b5 0x35cc51d87df020a 0x4e40db81c10a1e) (w 0x231c45788fd00fa 0x34016804f0cbe 0x13e7b58077000e 0x6640ea40778a66))) (q (q (w 0x23c01140ab87ea 0x20dc45e87cf1192 0x100a011c007005a 0x1f3445882bf011e) (w 0x1c41a88a5114e 0x1f5462488fe818f 0x1d7428280568193 0x1f840b281bf086e)) (q (w 0xdfc3e387d70fb6 0x2e4c1e2884880af 0x32402b82bf1892 0x166426a8023018e) (w 0x158c2c285670696 0x1c0cc82a10156 0x15e03b804f001a 0x23ac055824506e5)))) (q (q (q (w 0x250418889111202 0x1c00680571096 0x32fa02bc077009e 0x6dc0c480cf853a) (w 0x3b6006805700ee 0x161428989ad0819 0x24077c1990272 0x13c03b8057000e)) (q (w 0x18dc0764057801a 0x205a027c04f00ae 0x227c41b8c891dee 0x19b202bc007005a) (w 0xc6c2de8719058e 0x116c3cc87df0c1e 0xacc24684df0466 0x59c2c28599013a))) (q (q (w 0x194c42388c7124a 0x34016865f1ed6 0x49203bc04f000e 0x229445787cd093a) (w 0x13c00388b3106a 0x3ce2cc858481db 0x20da03bc0770a65 0x1c016889f0c3e)) (q (w 0x2ac07287ce81f3 0x3e432f86d513f2 0xb446588bd118e 0x1dc0278007001a) (w 0x2044212868c81cb 0xcec4c3866d0b1e 0x2b404e8239127e 0x22bc486896f0566))))) (q (q (q (q (w 0x1c32f8f6b0ca6 0x3b2056c00d009e 0x1dc00680070156 0x1c05540ed81ca) (w 0x1dc07280ad001a 0x1c0da86508213 0x1f7c288893e821f 0x158c08780b312de)) (q (w 0x2b407681990ace 0xb4542807701ca 0x1c027810918fa 0x25241bf80d4821f) (w 0x158c49689011276 0x1c0cc8567021e 0x1dc07280ad01da 0xb40278109150a))) (q (q (w 0x159c63e80b2815b 0x197c15981990156 0x2b4423883d1096 0x1c006807701ca) (w 0x1de00382a1009e 0x18ea055c00d0382 0x9442898675007a 0x1da056c0070272)) (q (w 0x3e1a059c00d036e 0x22f446387cf1d76 0xb454280071196 0x331c0db8b5881ab) (w 0x4e4366851301de 0x3342072c0070cbe 0x104c0158e19045e 0x289c52d871d18fe)))) (q (q (q (w 0x385c51287190e3e 0xb454280b31476 0x2ac3ef809101aa 0x3403b80e511fa) (w 0x39449d804f000e 0x902015c077001a 0x38bc01c805b0142 0x29c2b1852f0712)) (q (w 0xcc0a8802d039a 0x22c201cc02b001a 0x14a027c7cd05e2 0x8344fd405b8372) (w 0x24438c8a250e16 0x243c1be8af702b6 0x1bd203bc8270fc2 0x94c159801503c2))) (q (q (w 0x207c24e82c4802b 0x1dc00a837d0f8a 0x4e40db82b301b2 0xac2cf800d0a66) (w 0x13ac2608584802b 0x1e8a03bcbd9012a 0x284149885516e6 0xcc00681cd0072)) (q (w 0x180c3e340398056 0xa341538a431fd2 0x143c08e81330072 0x199c03c85bd07f2) (w 0x904044852f0456 0xb9c1c48e2f0676 0xcc0a88007005a 0x162c28440398056)))))) (q (q (q (q (q (w 0x161408b845b09c2 0x66431b812b0bfe 0xe429981cd000e 0x18643eb4079801a) (w 0x20fa04ac0330076 0x289c3e080951f92 0x32423d871912b2 0xd2c2c480c706fe)) (q (w 0x66437185670e66 0x14cc019859f000e 0x1e401580390ac6 0xdcc53086968073) (w 0x1b440aa89e91192 0x22f46448057102e 0x1c016889f106e 0x208c1d24057839a))) (q (q (w 0x385c279871912b2 0x16142468671014e 0xb403b84eb023a 0x340e6802b000e) (w 0xdca03cc0390566 0x3c2445388b101fa 0x243a04ac007106a 0x94c4ac88491cfa)) (q (w 0xacc70b89b30e32 0x207c04e83728143 0x2841be880f104e 0x1e406c80950ab2) (w 0x15c159852f1752 0x3401c802b039a 0x13241ff8a3680af 0x1042e187750e4a)))) (q (q (q (w 0x34401f8c7f0086 0x127418d86b30f1e 0x215c41b88bd0f9e 0xfe003802d113e) (w 0x1e6401d89970189 0x1f34037849d0e8a 0x214c4558835114a 0x31f40168a850056)) (q (w 0x2acc3074041800e 0x10e38c878f1326 0x21243f0831b11fd 0x159c021896d1342) (w 0xfc02081d70ba2 0x8402b8a8518fa 0x167c003802d08ca 0x8600680390056))) (q (q (w 0x9ec0a580d71f89 0x10c4b687c103c6 0x16142c482b3091a 0x158c0cc8733069a) (w 0x1c29986e30e5a 0x3401c802b0b3e 0x446440218042 0x227c41b8c89117e)) (q (w 0x902000c007005a 0x270401cce2f0112 0x84c1bf8389054e 0x18ec3ce8949023a) (w 0x232c29982370ce2 0x212c07188b3005a 0xac006802102a2 0xe2401c8372807f))))) (q (q (q (q (w 0x18644a485631282 0x54401f89110622 0xb4465800d0056 0x212c00389011166) (w 0xd140d240398042 0xb40e680771906 0x212c459802b001a 0x8478180070592)) (q (w 0x1b5c01d403f8072 0xb0c2fb87450df6 0x1614246803f0fc6 0x3c0c2978ba909d6) (w 0x2404006802b005a 0x8401c82c91096 0x734641403b800e 0xdfc75b8acf0fc6))) (q (q (w 0xec2b18f031292 0x22cc01688cb001a 0xe4164884b1202 0x250201dc0070042) (w 0xec488831106e6 0x240442580390592 0x8600680070042 0xac09c815104fd)) (q (w 0xe8c35440398042 0x143c289863b09be 0xee01084e50272 0xfe00681c10041) (w 0x4408280c3134d 0xfc09c850f0e7a 0x1c59680390076 0xe6010800d0056)))) (q (q (q (w 0x1f3c4648d71119d 0x1c016889f117a 0x1c02788a48077 0x340db80208083) (w 0x296c00a80408087 0x1c6438f896d144e 0xec02180a71c2e 0xe402d802d0ac6)) (q (w 0x56010803f0056 0x3407180530055 0xf72015c021002a 0x232c00681b7068a) (w 0x840038901005a 0xac00a803f0fc6 0xb4001400d9f66 0x6640314003800e))) (q (q (w 0xa6c19b40158a66 0x302010c35105b2 0xe3c5b180230a06 0x165c29982d701f6) (w 0x22f446088c70cbe 0xc0068007005a 0xe62e786408057 0x161407f83610ad6)) (q (w 0x393201dc00d000e 0x75c03884a51632 0x34003802d0ce2 0x1c425f803a807f) (w 0x340038671007e 0x1061b98938807f 0x10e0e687df011e 0x382425285f91c99))))))) (q (q (q (q (q (q (w 0x3c49f8bf903ae 0x24344b78043104a 0x194c32f88af007e 0x33b40958007005a) (w 0x1c00a800d0056 0x231a007c02b001a 0xae001802d1266 0x123c2498517060d)) (q (w 0x1edc3b2857d04d6 0x51429f82d513d2 0xe3c45f86d112b2 0x158c467802b01f2) (w 0x227c00686070cbe 0x322446088bd1186 0xc463812b0fea 0xae0168007001e))) (q (q (w 0x117c07f855b0071 0x3400384df0782 0xe40b380f28073 0xe601688c7000e) (w 0xe4486896f0081 0x1c329865f013a 0x1c007800d002a 0x86c67d400f8056)) (q (w 0xcf416083cf144e 0x9a43b78765067e 0xdfc2bf81bb162e 0x3ec41f820704fa) (w 0x33dc2ff80310e0a 0x197c2b185970a66 0x210c41788350c0e 0x1c41e802d106e)))) (q (q (q (w 0x3409587eb108e 0xebc0314015801e 0x3400385330ac6 0x54420865f0057) (w 0x8200ac00f108e 0x13ea018c7eb0722 0x17bc1f54039801e 0xc8c32785190a2e)) (q (w 0xfe1bf82a913c2 0x2b44020c5170c95 0x39b2021c37f0a3e 0x10c19f833d007e) (w 0x94c7358d3101e2 0x1c14181884919ee 0x213c1bf8039107e 0x20d4420865f0ac6))) (q (q (w 0x20f401688371086 0x540188847000e 0x182201cc00d001e 0x19941f4833b0c8a) (w 0x32741bf81d70cda 0x213c07f803b05ca 0x158c26280630bfe 0x4f401c8ced19ea)) (q (w 0x3400380150062 0x3c0168837106a 0x342e282e0801f 0x126c3388022802b) (w 0x22f400680dd0f9e 0x3c01680071182 0xc60e883a88047 0x1b5c4e581a103e6))))) (q (q (q (q (w 0x31d410682950df6 0x1ca43fa852f00aa 0x23046448023119e 0xb442b88c3117a) (w 0x54187800d0b8a 0x8e0018007001e 0x201cc0030065 0xe400185330b3e)) (q (w 0x15ea000c00f0046 0x2fb467683250bf2 0x3d3c51b40038b8a 0x1ac01b83f900fe) (w 0x15ec28687cf03ae 0x132c5278507068e 0x2ca46768685091a 0x2f842c2845f1d5e))) (q (q (w 0xc2e2872907ae 0x1c45e800d0002 0x1f52011c00f005a 0xfe471181a3082a) (w 0xcec287850d023a 0x1a1424684cb1a4e 0x1c1eb85851d5e 0x3c0008003002a)) (q (w 0x72011c023001a 0x401185af0782 0x73a000c00d001e 0x31f424682b10ce2) (w 0x33c406e80510f8e 0xb441b8835001a 0x540368007107a 0x76000800f001a)))) (q (q (q (w 0x81c2b186050219 0x20fa011c6b702a2 0x132c4208533062a 0x3adc3e38ce7084e) (w 0x94c2b1884f06fe 0x7442486b70046 0x441a8837107a 0x34003802d001e)) (q (w 0xd4c16785128003 0x143c05884e3002e 0x26400a813900fa 0x3e000800d0136) (w 0x3a6c6728ec51f55 0x30ec02f857b00a2 0x17145ec821d035e 0x32fc0cb863b02d6))) (q (q (w 0xb7400681b30272 0x40db81b1000e 0x5bc0564015801e 0x18a409a81ff035e) (w 0x1c00782dd002a 0x2a400740158002 0xb40ef400f8002 0xc342850e803b)) (q (w 0x30ec06e801e8007 0x3c00685c50272 0xc00e401f8002 0x409c812b003e) (w 0xe0078015001a 0x6cc000400f8a66 0x760018562802b 0x22dc3e684370475)))))) (q (q (q (q (q (w 0x3b0a00fc8a71162 0x2472011ceef115a 0x23dc49187d91122 0x22f415188be8073) (w 0xee003802d113e 0x24540ec8f610d15 0x53c17a403f905a 0x165c10881af01f6)) (q (w 0xb5c45f82610272 0x1c45e80330a66 0x3400180011192 0xb5c4d44043805a) (w 0xec21b81b30f9e 0x2324021800f117e 0x1c01688bd1182 0xb4a01dc0010006))) (q (q (w 0x32fc06780b7020e 0xb34021c6370002 0x13e00080030272 0x3c2b181b3003d) (w 0x229445480030002 0x102029c04f000e 0xd942f6864f01e2 0x1fec18182b11cd6)) (q (w 0x23fc06b82bb0faa 0x7456e837f11ea 0x1c001800f009e 0x269a020c03b00a6) (w 0x39ac0a782ed01a6 0x1f5c21b830300f6 0xdfc09c8eb70fc2 0x243c61587e080ab)))) (q (q (q (w 0x8c02ac05504a6 0xec56e837f0082 0x3c003801d00a6 0x409c80210366) (w 0x6cc01c800d009e 0x13c00e80530076 0x2842011c001000e 0x66c0b58039977a)) (q (w 0xa0c0288ce50232 0xed409581c70282 0xb401b81390332 0x3400185ff003a) (w 0x13c16e8023002a 0x560078001000e 0x8e01282470025 0x17fc01180030085))) (q (q (w 0x8e00680010006 0x1840708f530069 0x2f142818a11134e 0x229400f8019198a) (w 0x3c00e86c50bfe 0x9840038597002a 0x409c80210006 0x30da00fc00d0046)) (q (w 0x241447a88ff0606 0xbc19b4025903a 0x18425b80e11ea6 0x140c508819d134e) (w 0xfc02a8019198a 0x984010801f004a 0x17fc01d81390b2e 0x1c01186c514be))))) (q (q (q (q (w 0x400a800f003a 0x2412000c00d0006 0x416f88b7007e 0x5400e80230d8a) (w 0x1c016803b001e 0xc0158001801a 0x3c36180bc801f 0x3400180010bfe)) (q (w 0xe0e080c28003 0xc0400382a10001 0xd6c000c00d0002 0x363398000800f) (w 0x2007c2f30001 0xdc400040158732 0x760c080008033 0x200fc17d0001))) (q (q (w 0x5c4000402382da 0xae1ba8000804b 0x2017c00704b1 0xeac00040358cf2) (w 0xee1b58000806f 0x201fc25b0001 0xda4000404186de 0x13e12f80008087)) (q (w 0x2028c39b0001 0x5fc00040539426 0x15e653800080ab 0x202dcbf70001) (w 0x36b400040618906 0x1b66e1800080c7 0x2038c1590001 0x1be400040779dca)))) (q (q (q (w 0x1ee7e6800080f3 0x203ec1e50001 0x6b4000408f84c6 0x26609f8000812b) (w 0x204dc1750001 0xa2c00040a1850a 0x2a61438000814f 0x2055c4fd0001)) (q (w 0xa7c00040ad8172 0x2de15a80008167 0x2003c00709f1 0x361400040b9838a) (w 0x606d8000817b 0x3061a780f50131 0x31636e8d051d19 0x3504062812900c1))) (q (q (w 0xef2004c0ab0012 0x1b415384291aae 0x2c46f680b700aa 0x3449f8aad068e) (w 0x1c202ac02d118e 0xafc12b406d815e 0x154704806d0fbe 0x243449f88c70a7e)) (q (w 0x304016865f1bea 0x3fd202ac095001a 0x129405780e90196 0xfcc257835280db) (w 0x2ec2578c6480e3 0x1ab42ab8575068e 0x2ae05a800d0182 0xfc0ae83890915)))))))) (q (q (q (q (q (q (q (w 0x2ac3c640af8182 0x1c470440b5816e 0x2d2038c0b101be 0x15432f8071155a) (w 0x33401a800d0182 0xfc00080b680ab 0x278c31685228003 0x2c2465a87651c4a)) (q (w 0x243449f84370a7e 0x3432f86531bea 0x1c602a8035012a 0x17ec042846908dd) (w 0x2c406f80170986 0x1294054844d0f1a 0x243449f86bb0fbe 0x194c6fa8009108e))) (q (q (w 0xd4038800d0cbe 0xdc06680550182 0x1cf428740178172 0x18d4346859880ab) (w 0x1c631a8599017e 0xfbc32084250b1d 0x1c603880ff0b0a 0x902042c4450739)) (q (w 0x143c286832d08fe 0x1b042c2866d0cb6 0x327c33d85d50c7a 0x30401b80651386) (w 0x19601a8017001a 0xfc05b80b10915 0xe8204ac0c1155a 0x270c0558449017a)))) (q (q (q (w 0x1b425c8aad005a 0xdc00b8087012a 0x1b84030406580ca 0x41c05e406d82c2) (w 0x1b603680a9021a 0x1c601a800d00e1 0x21e0328017006e 0x186c193865b0781)) (q (w 0x264199817701ee 0x32c020803b068e 0x5c01f80010916 0x185404740018182) (w 0x132c28081d70cca 0x2f5407f87e50496 0xdc032802d0762 0x5c01a800d0182))) (q (q (w 0xee04380010056 0x18441448c790b09 0x19b40fe84890bf6 0x41c19483f11fea) (w 0x28414b80610086 0x401d800f140e 0x3e00b80870182 0x41411a832d0a25)) (q (w 0xee1d887e5081a 0xec1b980890d59 0x194c0048847121a 0xd4032865f1bea) (w 0x21c01b8001001a 0x2e400b800f029e 0x14400a85748003 0x51c02a81dc8013))))) (q (q (q (q (w 0xb4059833900da 0x2bc01b803506a2 0x54404c83470482 0x270403b400f8002) (w 0x47404d802b06ee 0xa9c0448033001e 0x90405780c1021a 0x40a88099068e)) (q (w 0xce403681d6801f 0x296c3528a43023a 0x16f400783bf0e3e 0x3401b852f0456) (w 0xd4419d8033005a 0x2bc08682a70112 0x54404c83470482 0x1b743b8400f8002))) (q (q (w 0xcc01280890472 0x2bc08682a70676 0x9040078067029e 0x40a88099068e) (w 0x2cc01a8182802b 0x19c00a82391812 0xcec019800f029e 0x2bc08682a70112)) (q (w 0x54404c83470482 0x15cc2bd400f8002 0x904057810d001e 0x5440608099068e) (w 0x1a000c0b90002 0x3ab2003c26f18c2 0x264c7eb87190b7a 0x1c132400f8566)))) (q (q (q (w 0x8540fa802e800f 0x1640de86eb0de2 0xacc23589b70472 0x5e0bc8294802b) (w 0x4cc02d811b0d79 0xe2c1168006804b 0x387c0418a43070e 0xacc03787991382)) (q (w 0x9c00a4007813a 0x27411c8a6501d6 0x31f412640158566 0x404c81cd041a) (w 0xd445f4027805a 0xd2409184a1005f 0x27401688cf1182 0x83455886fc8067))) (q (q (w 0x1264007833b0132 0x26da007c2b3013a 0xee1598a250092 0x1dec19d88dd14d5) (w 0x386411780990c8e 0x124401d820d000a 0x1e641828fb9092a 0x3f6448e89230466)) (q (w 0xacc0078867122e 0x3e04e859f0066 0x1432385490d01 0xc14719803b093e) (w 0x1dbc3cc87bf062e 0x57c29240058466 0x14ac5d081c90c4a 0xd447a805d0576)))))) (q (q (q (q (q (w 0x16f424f87290ff6 0x1e643df8317060a 0x25c049875f0ede 0x23e447b8f2f000a) (w 0xb445e85d311fe 0xce2cf885f120a 0xd415d8b8f1741 0xcec02487910f6e)) (q (w 0xcc4b2847b1326 0x22f4482885f0b3e 0x23dc000802d0ba6 0x34000800f11fe) (w 0x246c2f28004801f 0x197c4378925127e 0x194c159809d1bea 0x4016800f1e3e))) (q (q (w 0x16c404c4005801a 0x202428983510e52 0x247c49683850a56 0x3c0968808801f) (w 0x74449683850a56 0x3974488400f923e 0x237434f80350c92 0x24b43b787bf001e)) (q (w 0xaa448f894910ee 0x401688cb055a 0x9dc01484388067 0x1d9451380351222) (w 0xe1c46e8c29001e 0x263c1dd81a30342 0x21dc496803312ca 0xab448f89491202)))) (q (q (q (w 0xa6000802d1196 0xce394812d1eb9 0x1dbc4c7810b0345 0x202419e864d1852) (w 0x8943ce804d0066 0xa419d80990d7a 0x24b400082a9055a 0x232c4a4890110ee)) (q (w 0x2022014c91f005a 0xcec19f80990066 0x1c641de83bf11ba 0x8cc3b7800f0296) (w 0x21dc49680010052 0xb446589491202 0x3400282c91ed6 0x2d2c01740058002))) (q (q (w 0x404e81cd102e 0x127418d400f9192 0x3c18c87cf0f1e 0x2324000800d119e) (w 0x20b2007c005005a 0xdcc24681570892 0xd40ec891508ea 0x24d44a282330e8a)) (q (w 0x143a014c001013a 0x1c08e80150202 0x1612003c7a5009a 0x3ee424685bd0c82) (w 0x1c2f280158d12 0x2741198799006a 0x1e00082b30052 0xa64c78b3300e9))))) (q (q (q (q (w 0xd4003808b10c5 0x14bc5d4802517c2 0x1e642c987850b3e 0x4159809d0052) (w 0x1e002800d001e 0x11ec3ea81cd1d2d 0x543cc896507ca 0x241445e88ff1e5e)) (q (w 0x3400388f910be 0x1c40028001005a 0x1d1465c4007800a 0x17441618567001f) (w 0x24445a58829039a 0xb40068949006a 0x3dac4a089010002 0x400280070592))) (q (q (w 0x3afc01a8356800b 0x2104006884f0bca 0xb441b8849107a 0x1e00080051096) (w 0x11c4c9833b004d 0x543cc896513fe 0x2124006884f0bca 0x14425802d106e)) (q (w 0x112002c0070002 0x1e002852f001a 0xaa4156864d0bb9 0x54c1de40258062) (w 0xc40128027877e 0x20144ac87190eca 0x27408e812d0346 0x92017c92510de)))) (q (q (q (w 0xa52012c7190eca 0x1bb40a1821504aa 0x85400b40338242 0x5e1568c190dce) (w 0x259400b833d16c9 0xab401980310ede 0x68471080eb0242 0x25b404e802512b2)) (q (w 0x1c640134017804a 0xa43b780310296 0xbc0108805002e 0x21bc492893f1236) (w 0x194c04e8df50cbe 0xf94007401784ce 0x132c01a87df121a 0x21bc49280ff091a))) (q (q (w 0x99c6fa865f0762 0x5c3298001013a 0x140008007001a 0x140038cf4800b) (w 0xb42ef88c6800b 0xca401540078cbe 0x5e2ef8004801f 0x14fc5d08645193d)) (q (w 0x1edc52d80151236 0x24fc2f2871b0e3e 0x80c0c940159276 0x264c19d80990c86) (w 0x1c006893b002a 0x2044e1890d1bea 0x197c00082510f1a 0x5600b8005155a))))))) (q (q (q (q (q (w 0x772010c4bd1ea9 0x209403f8073010a 0x8e408e814f02ae 0x843ef82b11c46) (w 0x13c040890d005a 0x9655682510f1a 0x209423f844903b9 0x8e408e81570a26)) (q (w 0x28c3ef82b11c46 0xd44704804b004a 0xb419d834f068e 0x9443c68081121a) (w 0x19b2012caad0002 0x1f7a013c0990446 0x12c044808d0042 0xd1c1a880251c12))) (q (q (w 0x270c00a8027069e 0x5c128878d0102 0x2ab4000865f000e 0x5c67a4005800a) (w 0xacc0054005800a 0x22409c8075014a 0x29c61e8102800f 0x4c289805107f2)) (q (w 0x1e6423281df00c6 0x1c0b18a850d42 0x32fc04f806900be 0x300409c89a7015a) (w 0xcec4db80ac800f 0x269c199820d0112 0x281c005812f00b6 0x140008b2d000e)))) (q (q (q (w 0x269c05282d0800f 0x246c24c82510272 0x1c3298f6b118e 0x1e00280010cbe) (w 0x2e00281390071 0x231c48d841b00f9 0x284400586531ed6 0x39c52f865f0272)) (q (w 0x1c00f801d0046 0x1e0028001001a 0x2a0465f82e304a1 0x1455680010272) (w 0x32fa009c0070017 0x4c00ac01f01ce 0x1e0028007155a 0x19b2009c1371991))) (q (q (w 0x1a40ef8009001e 0x30042328c750b8a 0x269c33a8cbf198a 0x2c6c2bd40098272) (w 0x37c061818f0b8a 0x4450382510162 0x4e400380010012 0x342978005134e)) (q (w 0x2c0028013006a 0xf400c8338800f 0x39c00f8cbf0a26 0x24fa004c0050272) (w 0x37d44868825034e 0x1a007c65f0ca6 0x704003c02d0012 0xc0d74009800a))))) (q (q (q (w 0x1cf2001c0110262 0xec42784011806a 0x4e428780110d0a 0xc00689a7198a) (w 0x2c0008005000e 0x1a52001c0050026 0x6c4f7807b0a8e 0x1e402b87a510c2)) (q (w 0x2bfc073801f00a6 0xc00e80e70e7a 0x3a005c007000a 0x27bc0fd806b0a8e) (w 0x1e402b81ed03d2 0x39c00f814f00a6 0x8c006800b003a 0x3e00480050006))) (q (q (w 0x2dc2008c22518e9 0x24fc21b80910a8e 0x37d448688250fbe 0x4d4008865f0ca6) (w 0x24006800b001e 0x14001801d0046 0xa000c0010a5e 0x2001c005002a)) (q (w 0x600280070386 0xdc0008aad0005 0x1f66 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h59 h80 h91 h107 h108 h117 h124 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2574784 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),(R u107 Z1777 107),(R Z2801 u117 117)⟩,⟨⟨Z282,Z4016,Z282,Z282⟩,(R u82 Z1113 82),Z1997,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u98 Z2151 98),Z3553⟩,⟨Z660,Z1507,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3806⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3952,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z961 91),(R u34 Z1815 34),Z2912⟩,⟨⟨Z329,Z4051,Z329,Z329⟩,(R (R Z1179 u95 95) u119 119),Z2026,Z3331⟩,⟨⟨Z517,Z4138,Z517,Z517⟩,(R u82 Z1329 82),Z2294,Z3618⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1540,(R u59 Z2596 59),Z3849⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,(R u82 Z1007 82),Z1877,(R u125 Z2957 125)⟩,⟨⟨Z348,Z4070,Z348,Z348⟩,Z1205,Z2052,Z3427⟩,⟨⟨Z575,(R Z4158 u117 117),Z575,Z575⟩,(R (R Z1418 u27 27) u60 60),Z2333,Z3684⟩,⟨(R u80 Z812 80),Z1643,Z2654,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,(R u98 Z1936 98),(R (R u59 (R (R Z3042 u27 27) u43 43) 59) u60 60)⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,Z1229,(R u107 Z2093 107),Z3493⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),Z2364,Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u107 Z1790 107),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z300,Z4021,Z300,Z300⟩,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),(R u125 Z3209 125)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u18 Z1297 18),(R Z2166 u108 108),Z3582⟩,⟨Z669,Z1514,Z2512,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u98 Z1837 98),Z2921⟩,⟨⟨Z333,Z4056,Z333,Z333⟩,Z1184,Z2031,Z3341⟩,⟨⟨(R u107 Z542 107),(R Z4143 u117 117),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u91 Z1369 91),(R Z2301 u61 61),Z3633⟩,⟨(R u80 Z752 80),Z1546,(R u59 Z2609 59),Z3855⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3976 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),(R Z1901 u117 117),Z2972⟩,⟨⟨Z353,(R Z4074 u117 117),Z353,Z353⟩,Z1213,Z2056,Z3452⟩,⟨⟨(R Z590 u16 16),Z4164,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u91 Z1425 91),Z2341,Z3697⟩,⟨(R u80 Z816 80),Z1659,Z2680,Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4000,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,(R u98 Z1948 98),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1233,(R u107 Z2106 107),Z3500⟩,⟨Z645,(R u125 Z1480 125),Z2370,Z3761⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1731 98),Z2757,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3942,(R u65 Z28 65),(R u65 Z28 65)⟩,Z936,(R u34 Z1801 34),Z2897⟩,⟨⟨Z310,Z4026,Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),Z2014,(R Z3229 u128 128)⟩,⟨⟨Z472,Z4129,Z472,Z472⟩,(R u18 Z1305 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3596⟩,⟨(R Z692 u16 16),Z1527,(R u34 (R u18 Z2557 18) 34),Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z1854,(R u59 Z2928 59)⟩,⟨⟨Z340,(R Z4060 u117 117),Z340,Z340⟩,Z1190,Z2041,Z3380⟩,⟨⟨(R u107 Z551 107),Z4147,(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2309,Z3641⟩,⟨(R u80 Z804 80),Z1550,Z2630,Z3866⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3982,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1037,(R u34 Z1906 34),(R u124 Z2994 124)⟩,⟨⟨(R Z378 u16 16),Z4079,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1217,Z2060,Z3462⟩,⟨Z619,(R u124 (R u91 Z1430 91) 124),Z2345,Z3725⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1669 1) 34),(R u124 Z2691 124),Z3904⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z1958,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4101,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1259 u27 27),(R u34 Z2125 34),Z3524⟩,⟨Z650,(R u125 Z1492 125),Z2376,Z3767⟩,⟨(R u18 Z886 18),(R u98 Z1737 98),Z2776,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z318,Z4030,Z318,Z318⟩,Z1161,Z2019,Z3323⟩,⟨⟨(R Z509 u66 66),Z4134,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),Z2241,Z3614⟩,⟨(R u80 Z701 80),Z1532,(R u98 (R u82 Z2583 82) 98),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1867,(R u125 Z2945 125)⟩,⟨⟨Z344,Z4065,Z344,Z344⟩,Z1197,Z2045,Z3399⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4153 u117 117),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2329,Z3661⟩,⟨(R u80 Z808 80),(R (R Z1628 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3988,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,(R u34 Z1917 34),(R u124 Z3004 124)⟩,⟨⟨(R u80 Z387 80),Z4085,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1224,Z2071,Z3467⟩,⟨Z624,(R u124 Z1440 124),Z2357,Z3735⟩,⟨(R u80 Z825 80),(R u98 (R u65 Z1695 65) 98),Z2719,Z3909⟩⟩,⟨⟨⟨Z275,Z4010,Z275,Z275⟩,(R u82 Z1103 82),(R (R Z1984 u47 47) u55 55),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u91 Z1273 91),(R u34 Z2132 34),Z3540⟩,⟨Z656,Z1501,Z2435,Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2794,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3933,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z907 82),Z1778,(R Z2802 u117 117)⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4111,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R u98 Z2152 98),Z3559⟩,⟨Z666,Z1509,(R u80 Z2476 80),Z3808⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3954,(R u1 Z100 1),(R u1 Z100 1)⟩,Z962,(R u98 Z1826 98),(R u59 Z2914 59)⟩,⟨⟨Z330,Z4052,Z330,Z330⟩,(R (R Z1180 u95 95) u119 119),Z2028,Z3335⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4140,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u82 Z1332 82),(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1541,(R u59 Z2602 59),Z3850⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,(R u82 Z1009 82),Z1880,(R Z2962 u123 123)⟩,⟨⟨Z349,Z4071,Z349,Z349⟩,Z1210,Z2053,Z3434⟩,⟨⟨Z585,(R Z4159 u117 117),Z585,Z585⟩,(R u91 Z1421 91),Z2335,Z3686⟩,⟨(R u80 Z813 80),(R u80 Z1646 80),(R Z2671 u60 60),Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3997,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1071 u117 117),(R u98 Z1937 98),(R u124 Z3112 124)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,Z1230,(R u107 Z2094 107),Z3495⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),Z2367,Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1723 34),Z2753,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),(R u107 Z1792 107),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z307,Z4022,Z307,Z307⟩,Z1126,(R (R Z2010 u111 111) u119 119),(R u125 Z3210 125)⟩,⟨⟨Z462,Z4126,Z462,Z462⟩,(R u18 Z1299 18),(R u107 Z2211 107),Z3589⟩,⟨Z670,Z1515,(R Z2537 u117 117),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u98 Z1838 98),Z2922⟩,⟨⟨Z334,Z4057,Z334,Z334⟩,Z1186,Z2034,Z3351⟩,⟨⟨(R u107 Z545 107),(R Z4144 u117 117),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u91 Z1370 91),(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨(R u80 Z755 80),Z1547,(R u59 Z2614 59),Z3856⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3977,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1023,(R Z1903 u117 117),(R Z2989 u60 60)⟩,⟨⟨Z357,Z4075,Z357,Z357⟩,Z1214,Z2057,Z3456⟩,⟨⟨(R Z591 u16 16),Z4166,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u91 Z1426 91),Z2342,Z3703⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1663 1) 34),(R u124 Z2681 124),Z3900⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4003,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),(R u98 Z1949 98),(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1234,Z2115,Z3505⟩,⟨Z646,(R u125 Z1482 125),Z2371,Z3762⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1732 98),Z2767,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3943,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z938 u27 27),(R u34 Z1802 34),Z2898⟩,⟨⟨Z314,Z4027,Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),Z2016,Z3317⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,(R u18 Z1306 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3602⟩,⟨(R Z694 u16 16),Z1528,(R u34 (R u18 Z2560 18) 34),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3963,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),Z1855,(R Z2937 u61 61)⟩,⟨⟨Z341,Z4061,Z341,Z341⟩,Z1191,Z2042,Z3392⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4148,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u125 Z2319 125),Z3642⟩,⟨(R u80 Z805 80),Z1551,(R (R Z2641 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3985,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,(R u34 Z1910 34),(R u124 Z2995 124)⟩,⟨⟨(R Z379 u16 16),Z4080,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1218,Z2063,Z3463⟩,⟨Z620,(R u124 Z1433 124),Z2348,Z3726⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1689 65) 98),(R u124 Z2693 124),Z3905⟩⟩,⟨⟨⟨Z244,(R Z4007 u117 117),Z244,Z244⟩,(R u18 Z1088 18),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4102,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u91 Z1262 91),(R u34 Z2126 34),Z3525⟩,⟨Z651,(R u125 Z1493 125),Z2378,Z3784⟩,⟨(R u18 Z887 18),(R u98 Z1739 98),Z2778,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3948,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u91 Z951 91),(R u34 Z1812 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z319,Z4031,Z319,Z319⟩,Z1167,Z2020,Z3325⟩,⟨⟨(R Z510 u66 66),Z4135,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),(R (R Z2247 u43 43) u60 60),Z3615⟩,⟨Z722,Z1534,(R u98 (R u82 Z2586 82) 98),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3968,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1872,Z2946⟩,⟨⟨Z345,Z4066,Z345,Z345⟩,Z1199,Z2046,Z3405⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4154,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1394,Z2330,Z3663⟩,⟨(R u80 Z809 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3877⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3991,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R u34 Z1918 34),(R u124 Z3007 124)⟩,⟨⟨(R u80 Z388 80),Z4086,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1225,Z2083,Z3488⟩,⟨Z628,Z1447,Z2358,Z3738⟩,⟨(R u80 Z826 80),(R u34 Z1714 34),(R (R Z2721 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨Z276,Z4011,Z276,Z276⟩,(R u82 Z1107 82),Z1985,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1274 91),(R u34 Z2135 34),Z3542⟩,⟨Z657,Z1502,Z2446,Z3800⟩,⟨(R u82 Z901 82),Z1752,Z2795,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3934,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z909 82),(R u107 Z1780 107),(R Z2804 u117 117)⟩,⟨⟨Z289,Z4019,Z289,Z289⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3560⟩,⟨Z667,Z1510,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3809⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z963 91),(R u98 Z1828 98),(R u59 Z2915 59)⟩,⟨⟨Z331,Z4053,Z331,Z331⟩,(R (R Z1181 u95 95) u119 119),Z2029,Z3337⟩,⟨⟨Z539,Z4141,Z539,Z539⟩,(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨(R (R Z750 u31 31) u47 47),Z1542,(R u59 Z2603 59),Z3852⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3974,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1010 82),Z1882,Z2965⟩,⟨⟨Z350,Z4072,Z350,Z350⟩,Z1211,Z2054,Z3439⟩,⟨⟨(R Z587 u16 16),(R Z4161 u117 117),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u91 Z1423 91),Z2337,Z3688⟩,⟨(R u80 Z814 80),(R u80 Z1649 80),(R u124 Z2678 124),Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3998,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u117 117),(R u98 Z1942 98),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4093 u117 117),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,(R u107 Z2102 107),Z3496⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),Z2368,Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2755,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z1795,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z308,Z4024,Z308,Z308⟩,Z1129,Z2011,(R u125 Z3211 125)⟩,⟨⟨Z463,Z4127,Z463,Z463⟩,(R u18 Z1302 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3591⟩,⟨Z671,Z1516,(R Z2539 u117 117),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),(R u98 Z1841 98),(R u59 Z2926 59)⟩,⟨⟨Z335,Z4058,Z335,Z335⟩,Z1187,Z2039,Z3357⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4145,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u91 Z1375 91),Z2307,Z3637⟩,⟨Z761,Z1548,(R Z2617 u55 55),Z3857⟩⟩,⟨⟨⟨Z194,Z3978,Z194,Z194⟩,Z1027,(R Z1904 u117 117),(R Z2991 u60 60)⟩,⟨⟨Z369,Z4076,Z369,Z369⟩,Z1215,Z2058,Z3458⟩,⟨(R Z615 u108 108),(R u124 (R u91 Z1427 91) 124),Z2343,Z3704⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1666 1) 34),(R u124 Z2682 124),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4004,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u98 Z1950 98),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2117,Z3506⟩,⟨Z647,Z1490,Z2374,Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),Z2768,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3945,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z941 u27 27),(R u34 Z1803 34),Z2904⟩,⟨⟨Z315,Z4028,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),Z2017,Z3318⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,(R u82 Z1316 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3604⟩,⟨(R Z695 u16 16),Z1529,(R u34 (R u18 Z2561 18) 34),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z984 18),Z1860,(R u125 Z2943 125)⟩,⟨⟨Z342,Z4062,Z342,Z342⟩,Z1192,Z2043,Z3395⟩,⟨⟨(R u91 Z555 91),Z4151,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 Z1391 91) u123 123),(R u125 Z2321 125),Z3647⟩,⟨(R u80 Z806 80),Z1606,(R (R Z2642 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3986,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R u34 Z1911 34),Z3001⟩,⟨⟨(R u80 Z381 80),Z4083,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1222,Z2064,Z3464⟩,⟨Z621,(R u124 Z1436 124),Z2354,Z3729⟩,⟨(R u80 Z823 80),(R u98 (R u65 Z1692 65) 98),Z2696,Z3906⟩⟩,⟨⟨⟨Z247,(R Z4008 u117 117),Z247,Z247⟩,(R u18 Z1093 18),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z429,Z4104,Z429,Z429⟩,(R u91 Z1264 91),(R u34 Z2128 34),Z3536⟩,⟨Z652,(R Z1494 u95 95),Z2379,Z3793⟩,⟨(R u18 Z890 18),(R u98 Z1742 98),Z2779,Z3925⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u91 Z952 91),(R u34 Z1813 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z320,Z4033,Z320,Z320⟩,(R Z1176 u95 95),Z2021,Z3327⟩,⟨⟨Z512,(R Z4136 u117 117),Z512,Z512⟩,(R u82 Z1325 82),Z2276,Z3616⟩,⟨Z724,Z1538,(R u98 (R u82 Z2587 82) 98),Z3845⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3969,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z1874,Z2948⟩,⟨⟨Z346,Z4067,Z346,Z346⟩,Z1200,Z2047,Z3422⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1406,Z2331,Z3680⟩,⟨(R u80 Z810 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2647,Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3992,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1052,(R u34 Z1922 34),Z3016⟩,⟨⟨Z395,Z4089,Z395,Z395⟩,Z1226,(R Z2088 u43 43),Z3489⟩,⟨Z630,Z1455,Z2359,Z3739⟩,⟨(R u80 Z828 80),(R u34 Z1715 34),(R (R Z2722 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨Z277,Z4012,Z277,Z277⟩,(R u82 Z1108 82),Z1988,Z3177⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1277 91),(R u34 Z2137 34),Z3543⟩,⟨Z658,Z1503,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3801⟩,⟨(R u82 Z902 82),Z1765,Z2799,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3935 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R u107 Z1789 107),Z2859⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1296 18),(R u98 Z2163 98),Z3561⟩,⟨Z668,Z1513,Z2488,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3956 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z966,(R u98 Z1829 98),(R u59 Z2916 59)⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,Z1182,Z2030,Z3339⟩,⟨⟨(R u91 Z541 91),Z4142,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1337,(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨(R u80 Z751 80),Z1545,(R u59 Z2608 59),Z3854⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,(R u82 Z1011 82),Z1893,Z2971⟩,⟨⟨Z351,Z4073,Z351,Z351⟩,Z1212,Z2055,Z3446⟩,⟨⟨(R Z588 u16 16),Z4162,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u124 (R u91 Z1424 91) 124),Z2339,Z3690⟩,⟨(R u80 Z815 80),(R (R Z1654 u95 95) u128 128),Z2679,Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3999,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1074 u117 117),(R u98 Z1943 98),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4094 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1232,(R u107 Z2103 107),Z3498⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),Z2369,Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1730 98),Z2756,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1799,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z309,Z4025,Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),Z2013,Z3222⟩,⟨⟨Z471,(R Z4128 u117 117),Z471,Z471⟩,(R u18 Z1303 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3595⟩,⟨Z681,Z1525,(R u34 (R u18 Z2551 18) 34),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3961,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),Z1852,(R u59 Z2927 59)⟩,⟨⟨Z336,Z4059,Z336,Z336⟩,Z1189,Z2040,Z3378⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1381 91),(R u125 Z2308 125),Z3639⟩,⟨(R (R Z776 u95 95) u111 111),Z1549,Z2623,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3980,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,Z1905,(R u124 Z2992 124)⟩,⟨⟨(R Z377 u16 16),Z4078,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1216,Z2059,Z3460⟩,⟨Z618,(R u124 (R u91 Z1429 91) 124),Z2344,Z3706⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1668 1) 34),(R u124 Z2690 124),Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4005,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),Z1955,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,(R u34 Z2119 34),Z3517⟩,⟨Z648,(R u125 Z1491 125),Z2375,Z3764⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),Z2773,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z948 91),(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z317,(R Z4029 u117 117),Z317,Z317⟩,Z1156,Z2018,Z3319⟩,⟨⟨(R Z506 u66 66),Z4133,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1319 82),Z2236,Z3613⟩,⟨(R Z697 u16 16),Z1530,(R u98 (R u82 Z2577 82) 98),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3966,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1866,(R u125 Z2944 125)⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,Z1196,Z2044,Z3397⟩,⟨⟨(R u107 Z556 107),Z4152,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2324 u111 111),Z3651⟩,⟨(R u80 Z807 80),Z1617,(R Z2644 u123 123),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3987,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1044,(R u34 Z1916 34),(R u124 Z3003 124)⟩,⟨⟨Z386,Z4084,Z386,Z386⟩,Z1223,Z2070,Z3465⟩,⟨Z622,(R u124 Z1438 124),Z2356,Z3733⟩,⟨(R u80 Z824 80),(R u98 (R u65 Z1694 65) 98),Z2710,Z3908⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4009,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1094 18),(R (R Z1983 u47 47) u55 55),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4105,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1265 91),(R u34 Z2131 34),Z3538⟩,⟨Z653,Z1500,Z2380,Z3794⟩,⟨(R u18 Z891 18),(R u98 (R Z1745 u66 66) 98),Z2793,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3951,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z960 91),(R u34 Z1814 34),(R Z2911 u128 128)⟩,⟨⟨Z328,Z4050,Z328,Z328⟩,(R (R Z1177 u95 95) u119 119),Z2025,Z3328⟩,⟨⟨Z513,Z4137,Z513,Z513⟩,(R u82 Z1328 82),Z2285,Z3617⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1539,Z2594,Z3848⟩⟩,⟨⟨⟨Z146,Z3971,Z146,Z146⟩,(R u82 Z1000 82),Z1875,(R u125 Z2956 125)⟩,⟨⟨Z347,Z4069,Z347,Z347⟩,Z1202,Z2051,Z3424⟩,⟨⟨Z574,Z4157,Z574,Z574⟩,Z1411,Z2332,Z3682⟩,⟨(R u80 Z811 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2653,Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3993,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,(R u98 Z1932 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u80 Z399 80),Z4090,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1227,(R u107 Z2091 107),Z3491⟩,⟨Z631,Z1464,Z2362,Z3741⟩,⟨(R u80 Z829 80),(R u34 Z1716 34),(R (R Z2724 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z281,Z4015,Z281,Z281⟩,(R u82 Z1109 82),Z1991,Z3197⟩,⟨⟨(R u65 Z446 65),(R Z4109 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1286,(R u98 Z2148 98),Z3546⟩,⟨Z659,Z1504,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3803⟩,⟨(R u82 Z903 82),(R Z1770 u43 43),(R Z2800 u117 117),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
