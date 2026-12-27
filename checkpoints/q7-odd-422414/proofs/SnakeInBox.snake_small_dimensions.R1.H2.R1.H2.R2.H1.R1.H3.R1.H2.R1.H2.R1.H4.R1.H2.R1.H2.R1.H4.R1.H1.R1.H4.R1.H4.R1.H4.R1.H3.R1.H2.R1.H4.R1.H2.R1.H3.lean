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
private def s2577926 : Store4 := (node (node (node (node (node (lf 155655) (lf 783720904639398026) (lf 12470512450370236071954) (lf 3318163)) (node (lf 43432789794827) (lf 8855301943827497320592) (lf 6912794663) (lf 14630469656)) (node (lf 10671546503) (lf 35738222026781) (lf 134706483585203) (lf 16241680498)) (node (lf 319523) (lf 1663051) (lf 3408159) (lf 15369617486))) (node (node (lf 2617434119) (lf 15906250925) (lf 14832853203) (lf 3244397)) (node (lf 96217938911367) (lf 7852171315) (lf 16175145129) (lf 113260167282716)) (node (lf 50029859659787) (lf 106115557138589) (lf 2007225) (lf 138550143057966)) (node (lf 1876141) (lf 14027432139) (lf 3244331) (lf 15435874400))) (node (node (lf 2885787659) (lf 96768768655502) (lf 68725987057693) (lf 3375485)) (node (lf 14027202705) (lf 12349489318) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 102815008776331) (lf 581699) (lf 16980549821) (lf 113262583201856)) (node (lf 8486285992611741450374) (lf 114912858267791) (lf 3506491) (lf 131956831289446))) (node (node (lf 9887797121270329483274) (lf 132503030849709) (lf 1089996469384528034) (lf 119856431841296)) (node (lf 14161240211) (lf 1531963) (lf 132506990739664) (lf 1335363)) (node (lf 157232243359766) (lf 15302492354) (lf 3178761) (lf 1876035)) (node (lf 15637881001) (lf 62128917192781) (lf 3211591) (lf 15637881001)))) (node (node (node (lf 1204359) (lf 4094009387) (lf 1089990970752647314) (lf 3490145)) (node (lf 87420906365067) (lf 63225878437907) (lf 127558852821190) (lf 868376)) (node (lf 1261038683667218452) (lf 68723570860061) (lf 1099011914909499570) (lf 105564793733166)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 3522847) (lf 133054732320846))) (node (node (lf 10134610055) (lf 26941189349391) (lf 1810525) (lf 3408241)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 58830516477995) (lf 126454307012636)) (node (lf 85231410240267290920763402) (lf 139101174472861) (lf 2072795) (lf 113262180548666)) (node (lf 56628003282983) (lf 14832771277) (lf 3440943) (lf 16912449632))) (node (node (lf 5033385995) (lf 35737416622121) (lf 139103053766813) (lf 3539325)) (node (lf 1812127763) (lf 11946737814) (lf 132507057627309) (lf 15369224222)) (node (lf 8043492070650799079562) (lf 1630403) (lf 3187075) (lf 15369502784)) (node (lf 7046766631) (lf 114363102478478) (lf 3375425) (lf 16241279082))) (node (node (lf 112709673787531) (lf 106114751783057) (lf 893029) (lf 9664544784)) (node (lf 10182981059645553156114) (lf 1414163272302936090) (lf 1085497268139327664) (lf 14630469667)) (node (lf 10671546511) (lf 56630151012359) (lf 3244301) (lf 15436636262)) (node (lf 58827026571307) (lf 62128917192721) (lf 3359055) (lf 58827026571307)))) (node (node (node (lf 1335435) (lf 7315365933) (lf 1630359) (lf 3359079)) (node (lf 96216999387271) (lf 16308936883) (lf 127008761233574) (lf 86871887822876)) (node (lf 17044376608787) (lf 95509714816837451367415836) (lf 13724904574675183108148) (lf 119858445107246)) (node (lf 434217) (lf 120410282221707) (lf 3260709) (lf 15369715802))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 53332555816989) (lf 3539313)) (node (lf 1187857) (lf 12685090997) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 102815008792731) (lf 9298010295745849426076) (lf 1794235) (lf 15369453626)) (node (lf 11745435815) (lf 14832738445) (lf 3211569) (lf 1876074))) (node (node (lf 10403045515) (lf 62126769446959) (lf 193520556802128) (lf 86871082516496)) (node (lf 5570256915) (lf 1405154423310975000) (lf 1135037413527748780) (lf 133051511095326)) (node (lf 51131384569883) (lf 598083) (lf 3293443) (lf 133053792796736)) (node (lf 7046897705) (lf 53331750412365) (lf 3506497) (lf 138554706460786))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 1941733) (lf 10469212184)) (node (lf 1237015) (lf 12685107371) (lf 7852679219) (lf 1335397)) (node (lf 12953313437) (lf 13893165191) (lf 3277079) (lf 16107724912)) (node (lf 58827831861259) (lf 132505178579089) (lf 3539279) (lf 58827831861259)))) (node (node (node (lf 873787397950750854) (lf 11611234445) (lf 1558296054712647754) (lf 3359083)) (node (lf 113811198713999) (lf 8929061900174174208146) (lf 13282128667113555558440) (lf 102265050841116)) (node (lf 50031738724379) (lf 139101174472891) (lf 1135041812513980596) (lf 126455514972206)) (node (lf 1417385) (lf 1679437) (lf 3211559) (lf 133055537627226))) (node (node (lf 11275411590) (lf 96218744414351) (lf 68725987057749) (lf 3309943)) (node (lf 9731956877) (lf 12416606375) (lf 62129722712109) (lf 102265185058846)) (node (lf 102814874558603) (lf 175926222979120) (lf 1711436585663037532) (lf 133053390143546)) (node (lf 11745419399) (lf 1504246261309063238) (lf 3326259) (lf 16242221170))) (node (node (lf 13624369291) (lf 62126769446929) (lf 193520556802128) (lf 105562780467216)) (node (lf 10403111059) (lf 1581241) (lf 1657386792527724592) (lf 12482723875)) (node (lf 12684861581) (lf 696393) (lf 3482023) (lf 14630469699)) (node (lf 15637749927) (lf 44535523123217) (lf 3195205) (lf 15637749927))) (node (node (lf 25840603766799) (lf 132503030800529) (lf 7047274567) (lf 12482723864)) (node (lf 10671546515) (lf 846779546229620890) (lf 7718330419) (lf 1335402)) (node (lf 10604478608) (lf 7047028807) (lf 3244315) (lf 16913031292)) (node (lf 96218878664843) (lf 1728595) (lf 3359067) (lf 96218878664843))))) (node (node (node (node (lf 548871) (lf 837764100167843978) (lf 16309248211) (lf 3375457)) (node (lf 25840603750407) (lf 8855301943827497287824) (lf 13208337187768711561254) (lf 786456)) (node (lf 1302679) (lf 68723839311931) (lf 16309313715) (lf 16912449571)) (node (lf 352291) (lf 58829979639883) (lf 3440927) (lf 126457662455886))) (node (node (lf 4764917767) (lf 15906349229) (lf 14698569931) (lf 3342701)) (node (lf 113810124955783) (lf 4094107701) (lf 1080992019110461608) (lf 119857237147676)) (node (lf 50031738740763) (lf 139101174472885) (lf 1908921) (lf 105565599039546)) (node (lf 1876149) (lf 14832738507) (lf 3309867) (lf 868448))) (node (node (lf 1812062219) (lf 96218677297294) (lf 68725718556701) (lf 3391869)) (node (lf 7674638247921714299016) (lf 12349489302) (lf 110016824881924623227781164) (lf 119857371365406)) (node (lf 120407194820747) (lf 614467) (lf 16980484317) (lf 119859653066816)) (node (lf 1384489) (lf 113813078204559) (lf 3522875) (lf 133056342933606))) (node (node (lf 9887797121271134789642) (lf 106114751783081) (lf 1876069) (lf 9664462864)) (node (lf 14161436819) (lf 33539064422427) (lf 132506990739632) (lf 1597603)) (node (lf 157232243359758) (lf 1630279) (lf 3211529) (lf 1597541)) (node (lf 15637749897) (lf 53331750395921) (lf 3342663) (lf 15637749897)))) (node (node (node (lf 1335431) (lf 7315234859) (lf 7852433491) (lf 3514795)) (node (lf 96216999387275) (lf 11289920812058490978322) (lf 127558852821158) (lf 16107044888)) (node (lf 1261038683667218440) (lf 68723839311925) (lf 2007157) (lf 11677491246)) (node (lf 1400995) (lf 99740291233316286277107722) (lf 3178789) (lf 138552290541646))) (node (node (lf 11208351879) (lf 1360113478899417126) (lf 53332555817045) (lf 3457393)) (node (lf 7600770206283894702214) (lf 12685058227) (lf 1630362445917470794) (lf 10469851164)) (node (lf 85232590957988797898440714) (lf 139100905971869) (lf 2072763) (lf 119859250413626)) (node (lf 56628003266567) (lf 15906513101) (lf 3457327) (lf 15435874405))) (node (node (lf 9597722763) (lf 26941189333009) (lf 139103053652125) (lf 3383707)) (node (lf 3422740499) (lf 1515577) (lf 139104127393965) (lf 126454441230366)) (node (lf 8043618171440365453450) (lf 1663171) (lf 3195139) (lf 126456722931776)) (node (lf 3825606697) (lf 114363102445710) (lf 3408193) (lf 16912449642))) (node (node (lf 112710479093899) (lf 132504104607919) (lf 958565) (lf 131951059927056)) (node (lf 99516339626131) (lf 1414162721943142426) (lf 1990771) (lf 14631067738)) (node (lf 87421577519247) (lf 12027628456416746422278) (lf 3457297) (lf 868419)) (node (lf 58827831877675) (lf 132505178595533) (lf 3408207) (lf 58827831877675)))) (node (node (node (lf 1597579) (lf 7315234829) (lf 14161600663) (lf 3178857)) (node (lf 113809185431687) (lf 12550824083) (lf 1908841) (lf 10469269532)) (node (lf 32437673631771) (lf 106115557187765) (lf 16980549875) (lf 11677728814)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 3309861) (lf 126458467762266))) (node (node (lf 13356032135) (lf 97318524510375) (lf 68725718605909) (lf 3342709)) (node (lf 10035389090457605750796) (lf 12416622741) (lf 1941613) (lf 10603487262)) (node (lf 120407194837147) (lf 1581121) (lf 138554707230906) (lf 126456320278586)) (node (lf 127005338443943) (lf 15906480269) (lf 3162419) (lf 16107044965))) (node (node (lf 11476787339) (lf 62125695688721) (lf 23623114844) (lf 10939924496)) (node (lf 5570453523) (lf 12953526453) (lf 1974385) (lf 138549069316126)) (node (lf 10478164998020038606860) (lf 630851) (lf 3326211) (lf 138551351017536)) (node (lf 11879653543) (lf 62127843434573) (lf 3522881) (lf 11879653543))) (node (node (lf 1171471) (lf 132503030833297) (lf 2007269) (lf 10603446296)) (node (lf 17044108140563) (lf 12550824107) (lf 64329148555315) (lf 15435874339)) (node (lf 12953313425) (lf 127007486173319) (lf 3375385) (lf 16241279043)) (node (lf 90067113590792198824411146) (lf 131955422773452) (lf 3162451) (lf 90067113590792198824411146)))) (node (node (node (lf 1543577607) (lf 15906218155) (lf 1558296054712647706) (lf 3391851)) (node (lf 96217938911371) (lf 1482805) (lf 16175145191) (lf 105563585773596)) (node (lf 32437673615379) (lf 103916399665309) (lf 942183) (lf 11677810734)) (node (lf 1482921) (lf 6241755211) (lf 3309863) (lf 138553095848026))) (node (node (lf 11275468937) (lf 792729753094504590) (lf 53332555767837) (lf 3449251)) (node (lf 11879456911) (lf 12416606359) (lf 68726792478765) (lf 105563719991326)) (node (lf 120407060603019) (lf 12953559217) (lf 1711436585663037500) (lf 138550948364346)) (node (lf 15503581351) (lf 1504246261309063182) (lf 3211577) (lf 16912449637))) (node (node (lf 13624500363) (lf 91882494582086001678942224) (lf 1859683) (lf 9664225296)) (node (lf 12013723795) (lf 1515689) (lf 1657386792259289136) (lf 12483584058)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 3514795) (lf 14631329882)) (node (lf 12416589993) (lf 62128917192783) (lf 3227973) (lf 12416589993))) (node (node (lf 43432789811215) (lf 132504104607889) (lf 7047274535) (lf 12885426200)) (node (lf 10671546515) (lf 1548349) (lf 7718199347) (lf 16107044899)) (node (lf 12886196380) (lf 4899528713) (lf 3277083) (lf 119860592590926)) (node (lf 102815948431499) (lf 63228026200147) (lf 3391835) (lf 102815948431499))))) (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 14698569875) (lf 3408225)) (node (lf 43432789794823) (lf 8855301943827363070096) (lf 128108608643239) (lf 1875992)) (node (lf 1237127) (lf 68723570860085) (lf 16309182643) (lf 16912769148)) (node (lf 417827) (lf 58829174300683) (lf 3473695) (lf 13825294414))) (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 14698569883) (lf 3285391)) (node (lf 113811198697607) (lf 7852204085) (lf 59930565173291) (lf 10469769244)) (node (lf 50031738707987) (lf 106115557073053) (lf 16376463544) (lf 12482797626)) (node (lf 1026919682631073954) (lf 15906480331) (lf 3359023) (lf 16107044960))) (node (node (lf 2885804043) (lf 1450033) (lf 139103053766861) (lf 3416479)) (node (lf 1204243) (lf 101167016493206) (lf 139104396091597) (lf 10603986974)) (node (lf 120409073901723) (lf 680003) (lf 1139544861982818492) (lf 12885688384)) (node (lf 3288670247) (lf 114363102478534) (lf 3277117) (lf 138553901154406))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 827491) (lf 15369109520)) (node (lf 46730922074131) (lf 1414163272303001642) (lf 132506990543024) (lf 13825064995)) (node (lf 157232243326990) (lf 56630151028807) (lf 3293449) (lf 1876163)) (node (lf 1400875) (lf 62128917192777) (lf 3162443) (lf 1400875)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 1728711) (lf 3539297)) (node (lf 113809185431691) (lf 12550840499) (lf 1044962122311188646) (lf 16241279000)) (node (lf 1261038683667202056) (lf 68723839311917) (lf 68727329415253) (lf 13087653934)) (node (lf 1466531) (lf 120410416455883) (lf 3195173) (lf 14630518874))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 53332555817037) (lf 3482023)) (node (lf 7600842263877932630150) (lf 12148170901) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 87421711769747) (lf 139100905906333) (lf 1990875) (lf 12483035194)) (node (lf 10846892702916925472774) (lf 14027432077) (lf 3506479) (lf 15436914790))) (node (node (lf 10403029131) (lf 62125695688745) (lf 138553297944780) (lf 9663873040)) (node (lf 5570224147) (lf 35737953542169) (lf 1135039063399366828) (lf 10604068894)) (node (lf 8043618172539877081226) (lf 1728707) (lf 3227907) (lf 12885770304)) (node (lf 7046832169) (lf 113813011087502) (lf 3440961) (lf 133057014022256))) (node (node (lf 112710479126669) (lf 132503030849681) (lf 1876195) (lf 133050571571216)) (node (lf 10470203538) (lf 103916399648939) (lf 7852679267) (lf 786467)) (node (lf 87421510402190) (lf 12027736542807803314182) (lf 3522833) (lf 1597546)) (node (lf 58827831894059) (lf 114912858316945) (lf 3457359) (lf 58827831894059)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 14094483606) (lf 3211625)) (node (lf 96217938927759) (lf 16308986035) (lf 62129454243913) (lf 10940022812)) (node (lf 50029859676187) (lf 106115557187757) (lf 16443662517) (lf 11677769774)) (node (lf 1417379) (lf 981896882577490058) (lf 3326245) (lf 14630600794))) (node (node (lf 7305658333200028598407) (lf 97318524510351) (lf 68725718605901) (lf 3211639)) (node (lf 10035389090457605750792) (lf 16443220149) (lf 68727060930667) (lf 10940039198)) (node (lf 102814874558611) (lf 175926223011896) (lf 2072701) (lf 12483117114)) (node (lf 11342766215) (lf 8707854109071898132620) (lf 3277107) (lf 16108003440))) (node (node (lf 13624270987) (lf 62126769446957) (lf 193520556802128) (lf 95667175669776)) (node (lf 12013707411) (lf 1515701) (lf 1657386792527921232) (lf 11677319203)) (node (lf 14832345243) (lf 696387) (lf 3350935) (lf 13825065027)) (node (lf 12416524455) (lf 53331750412361) (lf 3547567) (lf 12416524455))) (node (node (lf 43431850270731) (lf 106114751733905) (lf 1892455) (lf 1335320)) (node (lf 17044108140551) (lf 12550824091) (lf 64329148424243) (lf 15436374118)) (node (lf 12953297041) (lf 15503777927) (lf 3424537) (lf 16241942642)) (node (lf 90068884532266470469812234) (lf 114912791199888) (lf 3277139) (lf 90068884532266470469812234)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 1558296054712582170) (lf 3506539)) (node (lf 113810124955787) (lf 3825639475) (lf 132506789404841) (lf 10469531676)) (node (lf 50029859659795) (lf 103916399599773) (lf 25099649126) (lf 131953073193006)) (node (lf 1876137) (lf 6241787981) (lf 3326247) (lf 827488))) (node (node (lf 1138699) (lf 96768768688294) (lf 68725987057741) (lf 3187075)) (node (lf 14026940559) (lf 12416508055) (lf 68727060930637) (lf 10603749406)) (node (lf 102815008776339) (lf 106115490054320) (lf 1711436585662906428) (lf 12885450816)) (node (lf 127005338427527) (lf 1504246261309030414) (lf 3359035) (lf 16913309820))) (node (node (lf 7453250302387237781643) (lf 106114751783085) (lf 106994141352965631956762658) (lf 13087408144)) (node (lf 14161207443) (lf 12953526453) (lf 132507057856689) (lf 12885426211)) (node (lf 8117414155484147122316) (lf 1679555) (lf 3547567) (lf 786499)) (node (lf 15637815465) (lf 53331750412305) (lf 3293509) (lf 15637815465))) (node (node (lf 43433863553039) (lf 7084346957107568115856) (lf 6913024071) (lf 1597464)) (node (lf 1237139) (lf 35738222026805) (lf 16443662563) (lf 16107462768)) (node (lf 12886196368) (lf 7047094345) (lf 3522845) (lf 13825212494)) (node (lf 102816082649227) (lf 50033483997203) (lf 3490139) (lf 102816082649227))))) (node (node (node (node (lf 1138823) (lf 3288703019) (lf 16309182611) (lf 3473761)) (node (lf 43433863667727) (lf 1466419) (lf 128108608413863) (lf 15435874328)) (node (lf 1261021641035644936) (lf 68723570860077) (lf 133605898215603) (lf 102266258800686)) (node (lf 811043) (lf 99739700883462732043010058) (lf 3490079) (lf 131955220676686))) (node (node (lf 13355786375) (lf 1433647) (lf 990912328639266970) (lf 3375473)) (node (lf 113811198828687) (lf 4094074901) (lf 59930564976683) (lf 15369207836)) (node (lf 50031738707979) (lf 139101174472877) (lf 2072819) (lf 13087752250)) (node (lf 1368103) (lf 13758980237) (lf 3408175) (lf 16241279072))) (node (node (lf 2885902347) (lf 35737416622125) (lf 121510733389981) (lf 3473789)) (node (lf 1812111379) (lf 12349390998) (lf 139104396091565) (lf 10604027934)) (node (lf 120409073868947) (lf 811075) (lf 3162371) (lf 12885729344)) (node (lf 3825541159) (lf 936862535504150670) (lf 3350935) (lf 16107044970))) (node (node (lf 95117487743115) (lf 132503030849705) (lf 860261) (lf 126453501706256)) (node (lf 46732801155093) (lf 1414163272303001626) (lf 132506722107568) (lf 13825761358)) (node (lf 10671579279) (lf 43435608825863) (lf 3178765) (lf 15435874371)) (node (lf 32438747504683) (lf 53331750363153) (lf 3342667) (lf 32438747504683)))) (node (node (node (lf 1204363) (lf 4094009357) (lf 1728663) (lf 3195235)) (node (lf 87420906365063) (lf 12148170899) (lf 127558852591782) (lf 16912449560)) (node (lf 1269787) (lf 68723839311901) (lf 68727329415221) (lf 113261375242286)) (node (lf 1859747) (lf 113813212455051) (lf 3227941) (lf 14630559834))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 68725987057755) (lf 3506545)) (node (lf 7600842271574514024582) (lf 16443154611) (lf 1630362445917274154) (lf 133051376877596)) (node (lf 87421711769739) (lf 9298023808194401697964) (lf 1990843) (lf 12483076154)) (node (lf 10847144904496058220550) (lf 15906611405) (lf 3522863) (lf 868453))) (node (node (lf 11476770955) (lf 35737416622097) (lf 138553297944732) (lf 85771570872336)) (node (lf 3422773267) (lf 35737953443865) (lf 1080994217999302828) (lf 131951999451166)) (node (lf 1286173) (lf 1859779) (lf 3260675) (lf 131954281152576)) (node (lf 3825541129) (lf 1712209) (lf 3473729) (lf 138554572243056))) (node (node (lf 112711552868493) (lf 106114751766673) (lf 1908965) (lf 138548129792016)) (node (lf 12080816274) (lf 12685107379) (lf 7852679251) (lf 1335392)) (node (lf 10671595665) (lf 15503843527) (lf 3277077) (lf 16107044931)) (node (lf 58827026554891) (lf 132505178595473) (lf 3490127) (lf 58827026554891)))) (node (node (node (lf 1597587) (lf 12684992683) (lf 1794139) (lf 3342697)) (node (lf 113810124972175) (lf 16308920467) (lf 62129454243881) (lf 95667980976156)) (node (lf 32437539397651) (lf 106115557187741) (lf 16980549813) (lf 15369355310)) (node (lf 1482915) (lf 981897982089117834) (lf 3162407) (lf 131956025983066))) (node (node (lf 9740205152083120300038) (lf 97318524477583) (lf 68725718605853) (lf 3252619)) (node (lf 10035389090457605734408) (lf 9002857885867424759956) (lf 62129722712141) (lf 95668115193886)) (node (lf 120407060603027) (lf 175926223011888) (lf 68726792364093) (lf 131953878499386)) (node (lf 15503532199) (lf 1695823) (lf 3309875) (lf 16241279077))) (node (node (lf 11476885643) (lf 62126769446953) (lf 23623114832) (lf 102264245534736)) (node (lf 14161191059) (lf 12953526441) (lf 1657386792527921200) (lf 11678277678)) (node (lf 14832345237) (lf 630857) (lf 3416479) (lf 13826023502)) (node (lf 11342766217) (lf 62127843434569) (lf 3178821) (lf 11342766217))) (node (node (lf 43431850270727) (lf 132504104607913) (lf 7047274595) (lf 11677319192)) (node (lf 1252013892092182534) (lf 12550758555) (lf 7718330451) (lf 868387)) (node (lf 105563720745104) (lf 1035941177349128326) (lf 3522841) (lf 16912449603)) (node (lf 102816082665643) (lf 131955422757008) (lf 3342675) (lf 102816082665643)))) (node (node (node (lf 4764852231) (lf 11879686285) (lf 1558295504352788506) (lf 3539307)) (node (lf 113811198697611) (lf 4094074931) (lf 15638257833) (lf 13087506460)) (node (lf 32437673615371) (lf 139100906021037) (lf 2007273) (lf 133052584837166)) (node (lf 1482925) (lf 7315496973) (lf 3162411) (lf 1876064))) (node (node (lf 1812045835) (lf 96768768688270) (lf 53332555702301) (lf 3219847)) (node (lf 114910844559497) (lf 12013854871) (lf 68727060930605) (lf 13087522846)) (node (lf 120407194820755) (lf 1597507) (lf 1711436585126035516) (lf 13087801408)) (node (lf 15503515783) (lf 1504245711217672206) (lf 3391803) (lf 15435907174))) (node (node (lf 1155085) (lf 97318524526737) (lf 1035953273856082082) (lf 113259361976336)) (node (lf 12013756563) (lf 12953526441) (lf 132506789224625) (lf 12886237248)) (node (lf 1302559) (lf 1876173) (lf 3383707) (lf 1597536)) (node (lf 12416524425) (lf 62127843434513) (lf 3342661) (lf 12416524425))) (node (node (lf 25840603750411) (lf 8855234388183685070992) (lf 6913024039) (lf 13825064984)) (node (lf 10671546503) (lf 35738222026797) (lf 16443662515) (lf 16241279011)) (node (lf 12886179984) (lf 7047028745) (lf 3359007) (lf 13825253454)) (node (lf 837765199746654370) (lf 63228026183699) (lf 3539291) (lf 837765199746654370))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e33182530e25 0x1c22260c4690981 0x19623eac25304b2 0x1f563ea865504a2) (w 0x18423ebc3db0771 0x192c2bf46118c96 0x17223ecc5c90aff 0x1f6419b47db8c96)) (q (w 0x1f7e09181608fbb 0x1f8604c83ed0791 0xce43f1c55d0ba5 0xce42ad85d08fcb) (w 0x48c39647e78b0e 0x1fae32585a48fd3 0x1fb63c981230e65 0x5943f7c57f0c05))) (q (q (w 0x115a3f9c4570fe3 0x192c2de47f58fde 0xba43fbc6030b7b 0x1f041f486668ff3) (w 0x1b3c1f486508ff7 0x1ffe0ea82c28ffb 0x1692400c7f502c1 0xb2c16145a58fb6)) (q (w 0x200e1d083608fb7 0x192c31348058796 0x20261f68360900f 0x1622405c38f06c1) (w 0x1fac31345898aba 0x203e1288338901b 0x20463cb84310d59 0x204e2d5862d0b09)))) (q (q (q (w 0xb0a40ac3010d59 0xfa422b481781e2 0x206e09181629033 0x8b2402c8050799) (w 0x18f42d9481d83da 0x16ce0c9828b0b16 0xf1240fc10302d9 0xeac2714821871e)) (q (w 0x9401c482389ce 0x209e1f58360904b 0x1722414c81302c5 0x16ac117482b8b7a) (w 0x20be2c2882d8ab2 0x126c271483182ca 0x20d60dd848a9067 0x20de19b87d902c9))) (q (q (w 0x20e632186450c09 0x182c304483b88aa 0x115441fc5d1107b 0x17b2421c3371083) (w 0x182c2f745ed8c5a 0x8bc1de85ef8b5a 0x211e3f78454908b 0x212632186450b95)) (q (w 0x212e2ad860908a9 0x18242ad85d1066d 0x17e632585f8909b 0x156c2e0484f8c06) (w 0x214e32285be90a3 0x21442fe48558b02 0x1d6c375801890a3 0x215e2fc86408dd7))))) (q (q (q (q (w 0x216638287790031 0x1b7e39f86df0031 0x1bbe377875f0031 0x1b6e39386db0031) (w 0x16aa42dc36f0789 0x20b42e745ab8ab2 0x1df40538712905b 0x136c2ae863090bb)) (q (w 0x15742d745d38ba6 0x217e0fc823e8b5f 0xd82430c1bb0591 0x19143214445888a) (w 0x156e2ad858690c7 0xd6a2c3c0a7047d 0x1c140d248658bae 0x15542ca47058f7a))) (q (q (w 0x1fac30145558326 0x27436f4595845e 0x6240c682c890cf 0x21ae26284e090d3) (w 0x504436c09b02d9 0x219e433874090df 0x21c61a4834d0829 0x180c2af85e90779)) (q (w 0x21d6053816c90e7 0xcda43bc26b0679 0x192c2f44879905a 0x17ea43ec60310f7) (w 0x126c3e7487f8c8a 0xdbc1e548818f8a 0x22162f685849107 0x1540544887877a)))) (q (q (q (w 0x123a444c3cb078a 0x6ec121488b8376 0xc0c18086b0911b 0x1ccc18086a8911f) (w 0x1abc18087389123 0xd241a784909127 0x225e3f38164912b 0x1b5e36b870d0031)) (q (w 0x21a643888690031 0x1b9e3ab86e70031 0x27c44cc1fd047d 0x227613088229137) (w 0x227e225832d02b9 0xa620e0c1890381 0x902450c2af09fe 0x1aa2451c1b104c6))) (q (q (w 0x229639986cb0226 0x229e23784730a49 0xfda454c2930585 0x22ae1e583cd0742) (w 0x1e32456c5590c55 0x22be35287a9086e 0xf2a325c64b0c31 0x7b417448b186e6)) (q (w 0x93c19c48b38612 0x22de4168338916b 0x186245cc80d09ad 0x12b426b88bb900e) (w 0x22fe4248334917b 0x1162460c47109a1 0x20ac17344598fee 0x18f42a348c3866a)))))) (q (q (q (q (q (w 0x23160c980050b16 0x8c2463c1e903de 0x169419b48c983da 0x151c00248cb845a) (w 0x186425745478a92 0x186643186288a93 0x14ea2a4c55f0a91 0x4fc377455f8a16)) (q (w 0x233610a82028c53 0x16fc467c6450b4d 0x20ae41582e891a3 0x9dc469c3310679) (w 0x235e0cc819b11ab 0x19022aec55d0b85 0x201c2f445c38b7a 0x18ac2ac85ce8bd3))) (q (q (w 0x201e45c822c8ab3 0x22e610b821d047d 0x186a46cc1d3047d 0x16fc17448db8c8a) (w 0xb922abc55705f6 0x203411645bf8aba 0x186e467861a901b 0x17ce2eb863d0be5)) (q (w 0x175c2f2c63d0bc9 0x19aa1c3c35b070e 0x9442ebc71d049e 0x1f542eb48cf844e) (w 0x237625a853e8baf 0x70246fc4b509b1 0xdbc1e647ff8ffe 0x238e184869a91c3)))) (q (q (q (w 0x239601780330829 0x219a473c3a906c1 0x8fa433c7410146 0xdc420a48e980ae) (w 0x23b614382c891d7 0x1c8a477c42502d9 0x66414048f183da 0x29c1e642818506)) (q (w 0x23ce0ea81c08507 0x6247ac7ff0591 0xb2233ac67d0cea 0x11b422f467d852a) (w 0x2136426845288bf 0x18ba47bc0590799 0xec406148f98c16 0x1fbc22948fb8752))) (q (q (w 0xb0a47fc16111fb 0x19142c04901851e 0x241642a81629207 0xcd2483c85505d1) (w 0xebc2684909861e 0xeec43e845089a3 0x12aa486c3db1217 0x9c01c490f896a)) (q (w 0x244e24d84e69223 0x1f7c2fdc9030bf5 0x1072481c123083a 0x134248ac383022a) (w 0x134627384e10442 0x138c48bc4c906c1 0x246e3fa81629233 0x105248ec11302c1))))) (q (q (q (q (w 0x10bc20e491f86de 0x236646c82429243 0x248e1e5802b1111 0x16602c80510791) (w 0x106c492c84f08a5 0x182647c8608924f 0x23e624a83e509a9 0x24a622b887d0771)) (q (w 0x24ae0db849d0915 0x702496c3db0e39 0x1814229492f83a6 0x1352321c6430c8a) (w 0xd6a322c4530c12 0x212429f45df8bbe 0x18343f189089263 0x24d61e783c49267))) (q (q (w 0x24de1e4802d0789 0x1152499c93308a5 0xf6c26c493987b6 0xb0c01781c09277) (w 0x213c22a493d8582 0x250641d853e927f 0x18ac316860708a9 0x18b430384569287)) (q (w 0xf3c315c4d50c56 0x251e0ed82c6928b 0xb0a4a4c2d70581 0x6dc245494b81ba) (w 0xd6a4a7c49f129b 0x249420c45db8bb6 0x135430c853892a3 0xdce1b984908c33)))) (q (q (q (w 0xbaa4a9c5210585 0x76425149558246 0x2566078816492af 0xd6a4adc1230839) (w 0x156419b45dd8bba 0xf7403d890a92bb 0x17ce2f9835a92bf 0x17f2439c87308ad)) (q (w 0x1fdc17545fd8c16 0x1fde087841a8c17 0x58a4b0c49b09c1 0x221c0b1496380f6) (w 0x75c412488780f6 0x117e0c7845e904b 0x146214cc18d0531 0x63c230451988e6))) (q (q (w 0xd361a6840888c3 0x80a0ffc18b03fd 0x62c10042038316 0xdde1a483768403) (w 0x133a1cac34b0729 0xd2c1cb440988e2 0x133e1a58802872f 0x1332251c46f0945)) (q (w 0x63445044cd88e2 0x175e19985d69007 0xdb2450c18b1199 0xd0c1c5436d8682) (w 0xe261a183888717 0x12620fac18303e9 0x11ac288449988ce 0xa2e0c2828a8a23))))))) (q (q (q (q (q (q (w 0x130a0d6c1810359 0xd1420044c388d2 0x7ce0c181f28803 0xdaa0d7c181035d) (w 0x61c22e436b8682 0x1176038889e830f 0x231a2d9c1850b65 0x1544002489f8306)) (q (w 0x154e2a980048aa3 0x122a5c54b0009 0x153c002454d8a9a 0x153e2c58192800b) (w 0x64a2c5c58d0325 0x16440c9458d8b1e 0x64e2c981928b1f 0x14721adc5d906b5))) (q (q (w 0x18e428e45918c6a 0x15d631d85748a3b 0x15b22b5c62d0ad5 0x17542bb456d8baa) (w 0x15f62ea857c8aef 0x167a2c9c63d0b2d 0x18fc30745978c7a 0x152e31f854a8b3f)) (q (w 0xd6a2c5c63f0b15 0x18dc2a6435b8c7e 0x163631b858c8a9b 0x122eac6370bb5) (w 0x18942c740058c4a 0x159630085648b1f 0x17722a8c6010aa1 0x171c2ce45d98c02)))) (q (q (q (w 0x16e62e385b88b3b 0x622a9c5c70aa5 0x65c00c41898312 0x63e0c78018832f) (w 0x620c5c18b0031 0x65400c418d831a 0x171e3708018832b 0x622edc6f10031)) (q (w 0x1bd400c45dd8d6a 0x183e38080188c03 0x62312c6fd0031 0x1be400c462d8d2a) (w 0x6632980188c6b 0x692005c00b0349 0x540d240118022 0x69637181a4802b))) (q (q (w 0x61e2328347030d 0x118231bc34f08bd 0xd3c0c7446188da 0x171e19f85c6831f) (w 0x6922edc7630bb5 0x1afc2ee41a58eca 0x18063b486008bbb 0x1892307c7750c1d)) (q (w 0x1a7c31646258ee2 0x18d63b686348c5b 0x17aa00cc65d0031 0x214c173463990fe) (w 0x18f62c487de8c77 0x70231fc5c30a75 0xac1644025804a 0x44005818c8ca7))))) (q (q (q (q (w 0x1a7e18083348d2b 0x23d235ac3af09c9 0x12ba06ec00901ba 0x156426c46e185c6) (w 0x15442db46e3866e 0x69c16345b78516 0x18ee31d85808de3 0xefc37ac88502c5)) (q (w 0x1bf602a83948df3 0x138427382211181 0x1d8e2fd841e8e03 0x10723b2c30d0aa9) (w 0x10dc08c853f10ae 0xc0c4ae48c78612 0x257621b8914919b 0x1c3a4b2c931066d))) (q (q (w 0x259e1c0838310b6 0x1b5a482c90505d1 0x25a600880150016 0x1ec37ac6f50775) (w 0x25b6004814a92d7 0x25be14b80f90585 0x1f6a4b8c49b09a1 0x9144b247db850e)) (q (w 0x126c27084e70966 0x3f408286d692cb 0xb024bac41512e7 0x14b4388497783a6) (w 0x1dc1b483bc92f3 0x25f628d871892f7 0xcd24bfc1030d6d 0xee24c0c1610fb2)))) (q (q (q (w 0x6224c1c4d50bd2 0xa1c40b49858056 0x262625a84d4930f 0x14ea2e9c5d30671) (w 0x38c06e498b89e2 0x2636016841481bb 0x263e255820b0985 0x17444c8c83d08ad)) (q (w 0x25a638b89689327 0xdb22f9c5f30801 0x69c2454995803e 0x112e2258360932f) (w 0x188a4ccc7e30be1 0xe0c494499b8aaa 0xdd40df8490933b 0xeec4ca83b8933f))) (q (q (w 0x268613d84e6932b 0x26524d1c83d08a5 0x17d42f0840106b2 0x7c06880050a96) (w 0xeec20e84190086 0x180c43d85f90772 0x4ec36b435988a2 0x26961ed8456932b)) (q (w 0x14f24d3c5550c2d 0x20fc22949a98c86 0x26b615789689357 0x21324d7c10f1001) (w 0x110422949b18602 0x26d6259862a9367 0xb0a4dbc84702c1 0xd8c24449b981be)))))) (q (q (q (q (q (w 0x26f614a82c09377 0xd824dfc5550c65 0x142c29249c1888e 0xcd429e82cb1387) (w 0x183430287e310c6 0x126c4b283cf08aa 0xeec2f484d892cb 0x271e16c833c938b)) (q (w 0x1c041d2840d084d 0x118424d848909c2 0x110418489409393 0xb1c15482989283) (w 0x3fc0df89cb8592 0x273e2948710939b 0xf6c4e8c9710e39 0x1a5a4e9c717079e))) (q (q (w 0xe140f989411382 0x163448784ad0b42 0x734106850f09da 0x135426c85390a7e) (w 0x1c5438b870d096a 0x22b4301864b0daa 0x115430288630c0e 0xb2c19c41cd8852)) (q (w 0xc0c19a43858fc6 0x275624382c68b43 0x1a5c4cac1371329 0x114c1e784411392) (w 0x2726390870d08ae 0xb0a4ebc303066d 0xb641388525135a 0x18343f189d70e12)))) (q (q (q (w 0x208c38382451392 0xdd4208894f0a62 0x1c5c24d848906c2 0x26b638684610e42) (w 0x24a41c08995084d 0x12241b1840d06ea 0x13544a084930d2e 0x181c29888ad0e0e)) (q (w 0x1c741ed84b508ae 0x1c6c3868461135a 0x1c4438f897d0e42 0x265638885290e26) (w 0x26b628b82d50a49 0x27424e4c5510b35 0x1c8438d89d3039a 0x25f4386871711ce))) (q (q (w 0x1c344ca84450e3e 0x73638987110e2e 0xb22222c4930911 0x233426d49958526) (w 0x2746325890e919b 0x135430c862709da 0x126c38e83db096a 0x1c7c249851b0e32)) (q (w 0x734217871b0706 0x18661e7884a89ab 0x212e195832d12d1 0x7ce35b812303e5) (w 0x42c08382a301d1 0x3c408186b7022a 0x42e4ea841481d3 0x15bc432837b01d1))))) (q (q (q (q (w 0x142a384150a7a 0xfe427783fb07fe 0x10641b1801f0086 0x218c1dc83bb1242) (w 0x18142bb887b0bf2 0x1c54228860d0c06 0x3a621786d50e16 0x1c1c208828d0585)) (q (w 0x213418182d50912 0x91413c896908c2 0x1c2438684e704e6 0xf7438e86551342) (w 0x1c7a2b7c3cf07b6 0xc0c42640e981d2 0x24861c1871a8e2b 0x1354217856f01d2))) (q (q (w 0x1c5c1b083990cee 0x7ca074c1cd0e1a 0x105425885a30206 0xfe41ff84f70aa2) (w 0x10641b1801f0086 0x17e432583b9083a 0x114425c860310f6 0x1b54385890d0c8a)) (q (w 0x26d42a2401f87b6 0x10a421886971096 0x1c741ed871b003e 0x124c28f849b093e) (w 0x1c4c0748721039a 0xd8c494401f8e3e 0x21ac38e41f38912 0x11840f983cf07b6)))) (q (q (q (w 0x1c4c0748721003e 0x7e386871706c2 0x7a074c84f0839 0x1c7c4be81cd1242) (w 0x7361e784e4803f 0xf7427282730ca9 0x126c49641f3879e 0x1b54385871906b2)) (q (w 0x135625a864487ff 0x25fc20a456f87b6 0xee420e83630246 0x1144301887b0bf2) (w 0xa444b484c903e6 0x7ce29787070a12 0x14142d1c40f0585 0x117c0f9c1f30c8b))) (q (q (w 0x1c341b083ff08ea 0xe0c00f84eb0e2e 0x1c74250851f0a46 0x1c6c21784930ade) (w 0x18341c2852487ff 0x9e44b484530a2a 0x139c384824504e6 0xf7438e86551342)) (q (w 0x1c2c1ac83cf07b6 0xd6600f84eb0daa 0x114423b89d10c05 0x7ca1c2c3db0ade) (w 0x9dc16c89690a2a 0x91438a870904e2 0x7c29788230e0e 0x10bc386871706c2)))))))) (q (q (q (q (q (q (q (w 0x10bc1ac83850e3a 0x9cc27441f38706 0x117c0f943858992 0xe0c386835908ea) (w 0x7ce1ff842f0e36 0x1c821acc30312c9 0x7c293871303e6 0xffe41e861c83e7)) (q (w 0x7e00f81f312f1 0xcd20f9c3db1311 0xc5419e44e98616 0x19de14a893c8cab) (w 0xf1236ac5f10779 0x38c36b486b8702 0x25cc0df891f0586 0x1c641b788210922))) (q (q (w 0x13dc48749218a36 0x126c4b3871d0832 0x180c38c85f90c96 0x128a496c4530a36) (w 0x24b438f496783ba 0x24b6388871b0e42 0xf3c1f584d50e39 0x1c5c3868361125a)) (q (w 0x124c390801f0e1e 0xf3c26a492d8e36 0x1c6424d885b0e3a 0x1c341b0838d0a36) (w 0x124c00f870f0e2e 0x1c84389871b125a 0xdbc24444d58e3e 0x7c387897d125b)))) (q (q (q (w 0x135438f870d08c2 0xb9c27d892689ab 0x157434b87070232 0x183417d884b0a56) (w 0x239c1d584510a8a 0x127c2308921079e 0x7c387851b0e32 0xd8438f84d50e26)) (q (w 0x147c291870d0e2e 0x1c64230892c92d3 0x25ce386871f0a36 0x273c00f870f12d2) (w 0x162c2d844d589aa 0x17941c4425b84b6 0x126c0e0438990ca 0x3ac15b45b18942))) (q (q (w 0x179630484d881d7 0x5e24b4c0530791 0x3f448f49798206 0x216c1c6836092fb) (w 0x15524bfc7170e1a 0x16ca4d0c25504ae 0x91426b49b5853a 0x273e292833d0926)) (q (w 0x1c1c181870905b2 0x22b417d84b50a5e 0x14e4285853f0c0e 0x1c6c25a860510c6) (w 0x135438984530e42 0x274626a85270e3a 0x14424e9c3a306c1 0x1ffc33e49bf937e))))) (q (q (q (q (w 0x27661d284e093ab 0x276e1f5849b10b6 0x1ada410c82112e9 0xf24039809d1036) (w 0x254c28446b7871e 0xdc420886d7052e 0x1c3438b83611042 0x103443584188daf)) (q (w 0x117c35b86d707f2 0x1c5c1b0852d0e22 0x276c29787070e1a 0x183430185890bf2) (w 0x1c341b083eb08a6 0x1c4c00f870f0e2e 0x183222fc9d109aa 0x1bf41e544d58fca))) (q (q (w 0x1c0235bc36f10b6 0x25144bf46d793b2 0x1c3c389892d0926 0x12d428d8719003e) (w 0x10bc388871b0e3a 0x24b237ec71308be 0x146c38c87018936 0x10541e184268e0f)) (q (w 0x7c383870e8787 0x1c7c38684610dfa 0x10bc388852d0e42 0x1bf6389845f0e42) (w 0x24821b9c1bf06e5 0x212c23085450756 0xd84291851f093e 0x1c3428d871912e6)))) (q (q (q (w 0x7c387871f0e2e 0x10c434b86fd0852 0x14a4389845f0e22 0x7c4462401f8dfa) (w 0x1bf4293801e83e3 0x117e30484da803f 0xba234bc3e91032 0xa1c16046fd90a2)) (q (w 0xd841d784e08e0f 0x1c4624d84888e1f 0x1492389c2450679 0x179440c47178a32) (w 0x11044d445e587d2 0x117e22f84568e33 0x5b238dc1190835 0x10bc38a471d8202))) (q (q (w 0x1c86217884c8e2b 0xcda410c4411265 0x21044eb484b8602 0xc2429f486b885e) (w 0x24ce1b888049243 0x237a498c93113ad 0x47c2a945598ab2 0xa9429e49458236)) (q (w 0x153a152c30b066a 0x275a4a9c2470492 0x15424b9c3031056 0x26c24bac11d0242) (w 0xb3419a497f8862 0x9240c949b185fa 0x10c449349d1848e 0x111622d844493b3)))))) (q (q (q (q (q (w 0x21aa4eec0910481 0x3a422849df849e 0x98411f40e98246 0x278604f83cc88a3) (w 0x90a4f1c0d30b65 0x122a450c2411142 0xe841ca49e58366 0x27a643e83ba93cf)) (q (w 0x13920d9c1b30479 0x94c11649eb843a 0x27be08c88b293db 0xea4f8c11502c5) (w 0x170c46e403b83be 0xf1a4f9c3091166 0xf2a4fac3710126 0x109a4fbc3710126))) (q (q (w 0xf141e688e700a2 0x12cc26c49f98726 0x237c0f6880c93f7 0x27f61d083f4901b) (w 0x632415c82b066d 0x279c1e549ff81b6 0x280602b88a093cf 0x1052267c4cf0795)) (q (w 0x28162028a0386ee 0x275a503c2091189 0xb1a504c2590ab2 0x6241214a0b8376) (w 0xd2c1414a0d8316 0x7b43d142838692 0x18a60a18628941f 0x28462988a0f0e59)))) (q (q (q (w 0x1242468c8d105c9 0xa641614a1386de 0x272c0e0819b03aa 0x285e1a68414942b) (w 0x23160d581a91189 0x27ca4a1c94311bd 0x16bc1154a198882 0x11bc49687ac9437)) (q (w 0x133c4704a1d88da 0x169411544cf86de 0x287e1c783c88b4b 0x182510c2710ca9) (w 0x1ab2030c54d0ad2 0xb41bb45698612 0xac4e54a23882a 0x23441184a25942a))) (q (q (w 0xac016849091a3 0xb940d38706944f 0x1c1e2d7855d0456 0xb1c16080ff13fd) (w 0x28ae24d848a9453 0x234e0cc81d311a5 0xb0407f81c10336 0x69c4764a2d8586)) (q (w 0x28be112801091db 0x1942403c251100d 0x197a518c07d010e 0x28c651886c100f2) (w 0x18aa519c3df09b5 0x27a422b462b87b6 0x1a8251ac3db13d3 0x28de39486c10226))))) (q (q (q (q (w 0x1cdc36781130d59 0x28ee1ed83ba9473 0x1aea51ec2510e81 0x1d4251fc741010e) (w 0x183a520c66d04d2 0x290e3dc80110016 0x2916131825d0015 0x291e131825d0d29)) (q (w 0x1b6a524c2170405 0x292e39880110016 0x2c0c581890479 0x2612526c1a50022) (w 0x261611f823d00a2 0x2932525c0151495 0x442ee4a4d802a 0x1b2400a86c90016))) (q (q (w 0x4400a86de949f 0x1b7a528c7490016 0xeac4604a538142 0x8f252ac4e309ce) (w 0x2840cb42f185e2 0x26c5294a578136 0x4f40a086de94a7 0x76c0ea823c94b3)) (q (w 0x2806500824294b7 0x29761ee83e90f0d 0x297e21784310d61 0x1cb40a0813d0ddd) (w 0x288c0dd80ac94c3 0x2996213853294c7 0x1a6201dc03b0069 0xeea533c72d0862)))) (q (q (q (w 0xe0c1dc4a6990f6 0x29b62038a0294d7 0x5b2537c34d11c9 0x21a2538c1010142) (w 0x6e41644a738206 0x29de291892c94eb 0x40c044808f10d1 0x29ee4e0815c94f3)) (q (w 0x5b253ec02d02d9 0x2a064ff8a7f815a 0x1e6a53ec10114f9 0x297e52f86a30882) (w 0x90a50bc52f142d 0x98c0d242f785ee 0x22be52f88ae9507 0x90252fc4b50d99))) (q (q (w 0x122a542ca27037a 0x902543c52f08c2 0x293a544c029005e 0x1492545c26704c2) (w 0x2a3e28c8a8d92ae 0x2a4604680930bb9 0x1b42549c3190679 0x1b2c2938a958a36)) (q (w 0x149254cc49b152f 0x13141b04a9b8562 0x138435f86c9153b 0x2a6435f86c911ce) (w 0x2a8628d86ca953f 0x149c36884610916 0x138a551c6bf03a6 0x1b2435f8aa3153a))))))) (q (q (q (q (q (q (w 0x1512551ca99149e 0x2a8c54e85171536 0x1b2435f8a99153e 0x2a6e1c186c29533) (w 0x1f9254fc3830839 0x10c17447e5848a 0x7b43f585bd045a 0x2a960f684ac9547)) (q (w 0x1952553c42f0d85 0xcb42a24aa985b2 0x38c14c4aab8896 0x2abe1578501155b) (w 0x2ac625184df047d 0x2ace09f81430311 0xb0255ac3830f95 0x3f42ee4ab7855e))) (q (q (w 0x974193833c9573 0x2af6029823c9577 0xb1c16080db0531 0xc941908a4e957f) (w 0x2af655e82409583 0x2b0e13b8271149d 0x2b1655f82ef0581 0x207c0a0813d10d1)) (q (w 0x128452a4ac78206 0x22a607c88a89593 0x6ba565c09b1131 0x18542c9835b0006) (w 0x119c0e484990c26 0xd6e18088428007 0x255a230c34f08c1 0xd2c4e9461588de)))) (q (q (q (w 0x255e04b8a909087 0x1a521c2c3f10709 0x41453a4695802a 0x17ce1a285f293a7) (w 0xe224e6c0091399 0x229c54643898686 0x2a360d08aaa94eb 0x2462548c1991591)) (q (w 0x4c4fc49198342 0x24ce006893293f3 0x298a462c1811189 0x69434a4a638056) (w 0x285e2988a168d2b 0x292a204c21b0811 0xa44c64a4b8e62 0x2aae0dc89ca931b))) (q (q (w 0x25b2524ca490475 0x11044d1496d800e 0xb4c191833c9593 0x1e2c1ee866e959b) (w 0x2af410d8202959f 0xb4c19e4ad1847a 0x4c00b86de85a7 0x240607c890095a7)) (q (w 0x70256ac3f91405 0x2b1456bc2990012 0x11c42714ac58556 0xaac1614ad988de) (w 0x2b7601482c695b7 0x181456fc86311b9 0x2b8e0dd8a7495c3 0x2b9607c82970591))))) (q (q (q (q (w 0x7e40ca4ae794a6 0x2b4c148829714a2 0x2b4e25a84ac832b 0x2672574cae3058d) (w 0x15c4c24aeb87b6 0x269e4d38498930b 0x622576c4610911 0x2832577ca290372)) (q (w 0x1492578c0f901fe 0xf7c3be4af3856a 0x27c2ee4af58cc6 0xabc1614af7814a) (w 0x545064af98a4a 0x694522801115f7 0x26e257ec25d04c6 0x2bc443a89b981f2))) (q (q (w 0x2bfe14180a715de 0x1792580c0f902d9 0x40c4384b03896a 0x107e1c1841e960b) (w 0x1d4a583c3830961 0x3640a44b09885e 0x2c2e1f781788293 0x2932586c0990185)) (q (w 0x2aa2587c3150626 0x5d43484b1184e2 0x19dc0e989bc9627 0x2c5621b86a88cef) (w 0x2c0088015031d 0xa3434a4b1788da 0x2c6e00a81889633 0x195258ec1a50022)))) (q (q (q (w 0x163c2e2465584ba 0xb7c131833c963f 0x2c8e01983ca9643 0x154a592cae11271) (w 0x9b411f4b2781ea 0xc6c14682f89653 0x2cb60ba86509657 0xb1a597c13505f1)) (q (w 0xbc16140318062 0xb0a598c295137a 0x2cce01781b51632 0x177a59ac60911bd) (w 0x274c55c4b379342 0x2b760158adc9573 0x2ce614a828d0a31 0x2caa59dc1b90485))) (q (q (w 0x3641614b3d8272 0x194206cc29305f2 0x3f41614b3f84a6 0x2d0e0dd82c09683) (w 0xb0c16381b71631 0x2d1e2508716968b 0x1c5a5a4c105058d 0x282a16fc2df093e)) (q (w 0x5433a4b4b8206 0x1a1400586850022 0x4400586348ceb 0x28ca5a6c7b1002a) (w 0x161444388ad08f2 0x1ec1ef881b0246 0x54005818a910f 0x4400586e6969f)))))) (q (q (q (q (q (w 0xcf25a8c781002a 0x13742924b5384ee 0x1f41c1890a89bb 0xf1437786e707ba) (w 0x14943b686eb09be 0x13742a285290852 0x5c1a5870d0032 0x1c3600683490026)) (q (w 0x242e307851b0c01 0x1e4a5aac28f0581 0x16c45aa4b578a36 0x5e25acc009002a) (w 0x44c3514b5b9452 0x20bc5aec1631036 0x2d7e28d8732905f 0x2a64518882f0e72))) (q (q (w 0x2d6c0d3802f02da 0x9ec122893715ba 0x2d640a5890b04e2 0x126c26f85290a4e) (w 0x229c292844b1086 0x2d4c13d82710e1a 0x14ac19e8545003e 0x25e450a414b90ee)) (q (w 0x112c0a58007001e 0x151445385250936 0x9ec386852b0a4e 0xcf426e8877067a) (w 0x13760c482c08297 0x440058271034a 0x11cc28b8695002a 0xcf41388b530296)))) (q (q (q (w 0x1c3624989c28297 0x1a5400a800b09b9 0x20be0d288a70022 0x210e0a58323064e) (w 0x52c25085410a49 0x144c292414b9086 0x1df41c1878c9087 0x25e624083bc926f)) (q (w 0x1f244e1c51b0f7d 0x2d6616c814a96a7 0x8f25adc3831205 0x1f43c44b6183ca) (w 0x1bbc21886ea96c7 0x4400a800b0c5a 0x5400586ee96cb 0x48c3484b678022))) (q (q (w 0x204c40d4b698232 0x4400c4b6b845a 0x2d9e3cf8b6696db 0x4400a800b0c01) (w 0x545214b6f8f5a 0x8b42f783ba9487 0x2dc603c8b6a8bdf 0x206a5b9c1030585)) (q (w 0x7b45b84b7580f2 0x24e404387f096e3 0x198c127833696ef 0x2dee04383be96f3) (w 0x8bc1158045140d 0x2dfe128833696fb 0x2e0623d81c90931 0x1df25c1c2d90581))))) (q (q (q (q (w 0x21c4184b85810e 0x2e260438164970f 0x2e2e1278079112d 0xa2c28885b90c65) (w 0x12c51745118542 0x1f543a745b980a6 0x12d45524633919e 0x2b2c4548aee8fab)) (q (w 0x28be04a8b289153 0x176237ec6fd0839 0xc2c3b24acb8872 0x11602281f48ecb) (w 0x7d621e84390bbd 0x1161158045045d 0x2afa565c43d1595 0x740d74b8d89d6))) (q (q (w 0x115a5c7c22b045a 0xf6c1c34b9187ca 0x2e44217843d0872 0x22b441e88dd11be) (w 0x172c2e785d110c6 0x164c5c74387866e 0x232a5cac54f1727 0x22fc29d4b9780e6)) (q (w 0x2e660458898917f 0x8fa5cdc42f08a9 0x178c1b64b9d813e 0xe4c1e4436d8aa6) (w 0x151a5cfc08d0bc7 0x126c2924ba1823e 0x20cc10d8a549747 0x2e9e122823e974b)))) (q (q (q (w 0x129e29f84a70839 0x17025cdc3e91735 0x44c22082e71346 0x10bc4db4ba98612) (w 0xaa443b49b78246 0xf8459b4bab8556 0x24562fd8914966f 0xb9a38dc4310e35)) (q (w 0x10c41ad4bad8226 0x7c60f581f086b7 0x2ebe2e084311345 0xd825d8c58912c5) (w 0x2e825d9c4e5075e 0x10bc29e4ba18236 0x2ede122822e976b 0x2ee6041807f0aa1))) (q (q (w 0x256a5ddc8130459 0xe1c2574bbd8706 0x192c0f684b51546 0xc0c12883370b92) (w 0x245e48b84e4870f 0x245c551c3f106c1 0x2f060f682e4977f 0xba417280cf1369)) (q (w 0x2af454489fe9787 0x2a260dd8a0b0582 0x2f1653a82af151d 0x16f43ef898705cd) (w 0x48c19b85c90afe 0x2af4101823c930f 0x259e4b38842978f 0x25325e4c4a31359))))))))) (q (q (q (q (q (q (q (q (w 0x266c261494d83c2 0x266e1c185ee8987 0xb025e5c0211741 0x206a5e6c2ab0562) (w 0xa744f14bcf810e 0x2f460d88abe93c7 0x2dd25e9c47709ad 0x1825eac42f11fa)) (q (w 0x3d41cf80410426 0x54c174853f01e6 0x15f42ae8863123a 0xc2430686050b12) (w 0x9ac49e40418226 0x123a030c2d90936 0x204c118415386c6 0x1e4418421382ca))) (q (q (w 0x15f63ec8162873f 0xc425ebc241003d 0xfa43e74b1f963e 0x2f6e03c883697b3) (w 0x2f76111821d1065 0x2f6a5efc0a50485 0xf6c3354bdb849e 0x199a52eca5d0cbe)) (q (w 0x23fa5f0c78307ba 0x20c4ba48ff822a 0x10bc1ee877a97c7 0x266a5f2c45308ae) (w 0x9e4273499b80fa 0x8fa5f3c3ef0942 0x2fae0fb8be984be 0x2e8a0a9c1a702a5)))) (q (q (q (w 0x6c41204bed9672 0x445a74bef84ca 0x9e434a4b4f834a 0x10c447f4bf184e6) (w 0x290e3dc8a4291ff 0x286e0d38a1b0c19 0x2fce127807d1195 0x24ea4d5c4291355)) (q (w 0x146c307493b84a2 0x1d0403e865897eb 0x24ec304893897ef 0x2fe61288a3e9277) (w 0x2fee337842f0cc1 0x1b4a5fec3a907e9 0xc3c3e74aa7954e 0x20fc4074bff8d5a))) (q (q (w 0x24544f84c019272 0x177a601c431122b 0x27c221dc43f0876 0xf744ef443f8b12) (w 0xa1c40b891c980b 0x301e2498696902f 0x30263bd81190d41 0xb1a605c1b7157d)) (q (w 0x8bc19c81a70596 0xcdc11482e8981b 0x153a114c5d10b82 0x12220e7c547039e) (w 0x24f2607c34f0692 0x545b64c119632 0x93c5b84b6d8016 0x13760c684dc9827))))) (q (q (q (q (w 0x4a62a685790251 0x5c300454d81a2 0x12d43c345798026 0x543124c158f0a) (w 0x9260bc0110016 0x10bc3ca402583ae 0x145429241d78f96 0x25560f689549833)) (q (w 0x138a60dc4310d35 0x8545a74c1d8446 0x30860898162983f 0x27c221fc43f0bfd) (w 0x19a24f8c431108e 0x1b3a611c65703da 0x20743c24b3f967e 0x7b43e34c258e52))) (q (q (w 0x206c3694c278e6e 0x1f44064c298e76 0x30ae3be866315ea 0x16fa21fc43f12b9) (w 0x9fa4aec60d03da 0x1b32616c19b033e 0x1ae2617c785170e 0x2342618c729010e)) (q (w 0x11045bb48d183da 0x594089863a96ef 0x1f4c443463b8612 0x30ce078891c910f) (w 0x54008800b0dd5 0x305e3da8c16986b 0x21c1ed81131235 0x19c4345867f0cf2)))) (q (q (q (w 0x30e64088452986f 0x30ee3c1851b0f11 0x1d2a61ac7911869 0x146c3a84c3d8a36) (w 0x19945b64c3f8e96 0x2db60b786588ccb 0x310635084410f15 0x1ab2621c07902c9)) (q (w 0x102622c7cf0882 0x2f3c350878b0dca 0x1392020c60d0b12 0x2ed46144c479616) (w 0x1834302858910c6 0x7744de87169853 0x312616b819b03a6 0x1e2a625c037020d))) (q (q (w 0x2f3455f4c4d982a 0x1e2c60a853e989f 0x314e1c1874c98a3 0x31560b185fb153d) (w 0x2cb262bc8a70d29 0x29743f94b2d87d2 0x94c5814c599462 0x10bc5fd81d70f2e)) (q (w 0xcc5014c5b8a6a 0x28da62ec2c7082a 0x317e0b28161010e 0xfa4630c2531019) (w 0x9d40bc4c6380f2 0x6640cd8331067a 0x3196251852484eb 0x10bc4814c6785b2)))))) (q (q (q (q (q (w 0x240e61a87051496 0x121629284850a11 0x5e441883250e25 0x147c24447139462) (w 0x121427e841118d3 0x121632282c31706 0xafc27ec4110921 0x31b6243841498d7)) (q (w 0x13fc2928c6b0215 0x42e32284850a06 0x12161388c1d0679 0x1c9a322c2d90215) (w 0x2efc19f875b0082 0x22bc0bc84530162 0x319c138833d064a 0x24f414884ff18ae))) (q (q (w 0x14b411382d9114e 0xb5c08540418c8a 0x7645578524983b 0x31ae16182c718ba) (w 0x3164637c2771521 0x9d40ba8c6b01e2 0x9d260ecc1d05ae 0x3074020427582ea)) (q (w 0x2fec62d8bd88083 0x19a25ecc45708a6 0x1e4330865712aa 0x18342c4855d02ca) (w 0x48c3cd4bfb97b2 0x88c6234c1d8e76 0x319c13889c7064a 0x24f4148869509fe)))) (q (q (q (w 0x316e11388a70216 0x102635c3a509c9 0x94c4a14c5b98b6 0x31ce087815c98e3) (w 0x316a033c0670185 0x1cc3f84c5b85b2 0x2a444558bd90fe3 0x3c44a481d30822)) (q (w 0xa1c6378bfa9293 0x10429680f11292 0x10662d82d704ea 0x6dc63784ff14e9) (w 0xb5c02082c3058e 0x4140c7404198b6 0x14bc020494981fa 0x5e419082d28083))) (q (q (w 0xd825ecc19f04fe 0xd3e38089db069e 0x84a5fdc4110e21 0x1b9c31a81ed010e) (w 0x1c4c00846e78db6 0x1a82389c22717b2 0x1e1c6208a3713e6 0x2e1c51bc7290f16)) (q (w 0x2ddc3554c2f985e 0x2dde3e587850f8e 0xed421383cf135d 0x23ec3f88452935f) (w 0xe4403489af0852 0x67c266840f06c2 0x1cea3f8c01301e2 0x8c461381ed03e6))))) (q (q (q (q (w 0x5942c288ad0b56 0x1c5c2498a37010e 0x30bc1228b770fe2 0x2fec373871302ea) (w 0x24f44538b410072 0x11840d382d9044e 0x3c45c1802f0a66 0x62420789f88dcf)) (q (w 0xbc44483f706ba 0x110408989f28e27 0x189431a862d0fe3 0x238247dc6db10b2) (w 0x5d447d8393011a 0x2d045fd836f0e26 0xbc23085330dce 0x1041138b83127a))) (q (q (w 0x308a373c2d9114e 0x3094116845707ba 0x16142bf85ab0c06 0x137c4448a3102ca) (w 0x10442488c6704f6 0x14941228461020a 0xa6415582af138e 0xb6437380db057e)) (q (w 0x1b9e0788041044e 0x109a389c4611425 0x38c20a48fb8276 0x2f6438b8299090e) (w 0xb1c16188a7178a 0x2be438b49af85b2 0xf7433649f985b2 0x146c5f04a378f12)))) (q (q (q (w 0x16b441e8457146e 0x137c4918a31045e 0xaac4e3824504f6 0x16c400480330532) (w 0x2dde0d382270936 0x13344e380c10769 0x21a4034819f0556 0x108c21083610532)) (q (w 0xb0c438841501c6 0x6fc243853305b2 0x27e45bb8bc5135e 0xb6445382c3058e) (w 0x21c51a4421844e 0x1cec0f687ca8847 0x1043738420935f 0x28945918a148843))) (q (q (w 0x66c60546e79396 0x2afc0ec8a549647 0x9dc02081990336 0x2a3a5bbc42105ae) (w 0x2afc5918b77033a 0x108416b80410336 0x2fb45fd82c28843 0x1042308b7785b2)) (q (w 0x2c446084be18842 0x2f845f6c2d9114e 0x1fca5f0c421044e 0x30460438c0b87b6) (w 0x21c35081150ef5 0x18342c4816502c2 0x5d429888af08a6 0x285a611c0f118b2))))))) (q (q (q (q (q (q (w 0xb0c16384870526 0x31ca612c2d913f2 0x200407783a9075a 0x5e41e783f7062e) (w 0xd821d6cbd91246 0xf2c1e683ed0696 0x18342c4816500e6 0xeb40ba88af08a6)) (q (w 0x14c41b78a1301fa 0x118461280f11846 0xeb611382d9114e 0xeb21f6c3830f91) (w 0xfde5f084210082 0xa34491c4a30e2d 0x89c611c2d9127a 0x10840208be107ee))) (q (q (w 0xb5c0cd8b4687ef 0xb7e0cd82de97c3 0x1f34612c51b0f81 0x2b865708452985f) (w 0x1f243578c5b8882 0x316c3544c738fa2 0x31cc28d87c50f7e 0x271c17d8317185e)) (q (w 0xfdc5f082df1892 0x29a2020c0410842 0x23421fbc60307ba 0x2c58d4421810e) (w 0x2002534c011034a 0x2d6402041cd839a 0x1dec47f86a09637 0x1dea47fc81107b6)))) (q (q (q (w 0x5840438c310246 0xc9c5b24c4982ca 0x144c53a4b658652 0x24f40e9833c8a27) (w 0x149c0204c5b8582 0x115c29488fe98e7 0x317c2bf860308a6 0x1040788c5902ea)) (q (w 0x5d40764c5f9636 0x3b61918bd9056e 0x180c4e38b6508a5 0x594418857f048a) (w 0x31a407684cf00e6 0x3f450981a7057e 0x14a407888a706de 0xb645918461044e))) (q (q (w 0x31cc58d804118be 0x114c47f845681db 0x31240ba857f0c06 0x38c1a648ff98b2) (w 0x1174137817896cb 0x150406f80d5138e 0x26b429282990d2a 0x2d9420a8361090e)) (q (w 0xb1c1618b230a52 0x31cc0208871114e 0x3172076c2d901da 0x23fc07882c316ca) (w 0x2c6c02082d90a52 0xa6247fc0ed18e6 0x2d9649e8c670a2e 0x31660e98541138d))))) (q (q (q (q (w 0x2d940cd8abf14ea 0x2ebc5e04b6581fa 0x1ce43cc86af175f 0x1aa45d7879298bf) (w 0x2d4c62f851b0e66 0x74c4e382fb0652 0x2abc47581c10a52 0xb0c163828714ea)) (q (w 0x1caa5b2c22716ca 0xb645b24a6794ce 0x10463980ed11fe 0x106020852b1636) (w 0x2f043488ac90b81 0x2b0c4e382fb1582 0x89c49e82870522 0x2f92076c6cd05b2))) (q (q (w 0x1b0c17d850b1852 0x271c29286511462 0x9dc25082750a5a 0x1b4c35c864501da) (w 0x2fea47fc04105b2 0x126c4fc8ac188c2 0x23fc3688aa11593 0x2c4c59f48ff8082)) (q (w 0x1b3c25a88df1282 0x2c6e24987169627 0x1b4c35c8b130d99 0x10436086cf07b6) (w 0xf6c22b8607115a 0x10436088ff0d9e 0x1b4c63780ec91ff 0x1b241a786cb152a)))) (q (q (q (w 0x3b647f80410d72 0x27bc5898b2d0d21 0x1834303855d115a 0x1b343618aa708a6) (w 0xd3e36786d30a5a 0x19445ec8b1b0d2d 0x1b3c16c8227167e 0x237436646c98082)) (q (w 0xc24229860510c6 0x1b240ba86910882 0x1b4c35c834f1646 0x10407686cf05b2) (w 0x2cfc2f28650869f 0x257422946c98d9e 0x1a4414384410612 0x1b2413a8175127a))) (q (q (w 0x1ae43698227096a 0x10407686cf05b2 0x3b602086cd069e 0x2f6440c8a1b157d) (w 0x1b3c1138b3f0ca2 0x114c27d860a84eb 0x1a445b48431124e 0x14a4361827502ea)) (q (w 0x1ae436681ed0296 0x149c59180410da2 0x10454b82d901da 0xbec4e740ed81da) (w 0x218c29c88dd0a16 0x114c3038605115a 0x12d40ba86910882 0x2ddc36784b50d92)))))) (q (q (q (q (q (w 0x1b3429784610da6 0x2fb20a5c04101da 0x52c550427597c2 0x104076852f0da2) (w 0x106076852b05b2 0x19343f881750ce1 0x1a24076c68b18c6 0x1a020a5c6790d1e)) (q (w 0x9ec296864d17aa 0x3b6344833d01da 0x10bc09187f908a5 0x182e2968680869f) (w 0x7b407682fb069e 0x10433c868f0d12 0x2064129859481db 0x454395434f80f2))) (q (q (w 0x4560b18b5d0d32 0x1c4424d841113f1 0x52c0768ac88d93 0x155c19e40ed8082) (w 0x2dc45ba82450b02 0x22ca0a5c12303da 0x271a2abc58110a6 0x1a323f8cc2d056a)) (q (w 0x11ec34b47f98a36 0x25e411748ff869e 0x18c431385af10f6 0x286e19889c692f3) (w 0x2a564538a8f157d 0x2ea254bc0330381 0x2afa40bc671102e 0x182a56bc93d15ae)))) (q (q (q (w 0x1a2433c864d0296 0x155a0a5c1750082 0x155e33888170226 0x1a1c2ab814b0ff1) (w 0x10433c868f0d12 0xfa446f40ed81da 0x155e02086728297 0x2d64076c2d901da)) (q (w 0x19c629380ec8c17 0x19c455f81a7069d 0xcf40ba864d185a 0x182c3458673044e) (w 0xb6402080ed0652 0x2ec2678c368653 0x19cc342833d02f2 0x146c343860b0652))) (q (q (w 0xca633880410d1a 0xca419383230ce9 0x3b428d86871646 0xb6402086710d1a) (w 0xca6129869681db 0xd3e48e87df0d45 0x1184364894f0759 0x1fe21d6c0ed0a5e)) (q (w 0x1041d686870a5e 0x774245404181da 0x20a411643ad836e 0x10429580ec8c17) (w 0x3b60b880418aae 0x209a2abc07d11a1 0x13940818c5d10e2 0x9c44e382230a0a))))) (q (q (q (q (w 0x28b414888a718ae 0x104322822702e2 0x19340cc88d48c9b 0x19140b88a2d0522) (w 0x1372322c041044e 0x1372326c34b0726 0xf241e2809d0692 0x1914564464d8c9a)) (q (w 0x1b9c07f864c8ce3 0x317451288ee8c9b 0x137c299864d0206 0xcf415789010a4a) (w 0x28b446b8ad70556 0x1914020822702e2 0x1c3438c46458ce2 0x1aac184825309b6))) (q (q (w 0x1cd43e587c70cd2 0x1ab403e8c608c9b 0x29742208c410c9e 0x1c1c46f85688ce3) (w 0x92c2d9456983da 0xa84067866b0976 0xba446e853f08d6 0xcf417d853d1782)) (q (w 0x7b43388569048a 0x92e2ae8a5d09d6 0x1a6439b844118e1 0x92e52e824b0cae) (w 0x1e2c3e7807d13d9 0x1934125866f135e 0x18142d788ad10c6 0x297422b860d0c0e)))) (q (q (q (w 0x19a41f4864c8497 0xfa435642a18f8e 0x23743cb45698c9e 0x19c625a89408c9b) (w 0x2abc47588d30381 0x92c08182c714ea 0x3b451682910c8a 0x42e020810b044e)) (q (w 0x92e38b87f10a49 0x193e32783290d59 0x2f0446e84f10f99 0x22b443182a10a7a) (w 0x183430386050aba 0xa86220830908a6 0x19d633783290f9d 0xa8432b83290e6d))) (q (q (w 0x92c249864f0cea 0x42c32280ed044e 0x13740df8a2881db 0x1040b980ec8217) (w 0xa8604e84ce81db 0x9d2076c2d901d9 0x2d8c33642759592 0x193e04e816c8c8b)) (q (w 0x2bda0f1c1e30071 0x89c3194675814e 0x19e616a8af88c67 0x182342c1031571) (w 0x2d645f040618942 0x1b261588ada8d2f 0x130a386c467134d 0x68448b44c388d2)))))))) (q (q (q (q (q (q (q (w 0x1fe60d08bbe8e33 0x2a3a40bc2d90e2d 0x229c5e248d3914e 0x23be56c8bb291ab) (w 0xeea3fcc2730ff1 0x14bc13a490187ba 0x2b1a13ac22701da 0x245e0b3814514de)) (q (w 0x92c4698487142d 0xb0c163828d0526 0x89c16c81730206 0x92e13a80ed0082) (w 0x92a13ac34d1319 0x2d3a076c0ed0a5e 0x4644ec424b8436 0xc8c61682d2934f))) (q (q (w 0x38c48f8a808647 0x276614c800f01be 0x27b61618aad18b9 0x276453a8c5915ad) (w 0x2c1429582990012 0x40c16c82c70586 0x149c0b98b590646 0x10602080ed044e)) (q (w 0x198a4ecc4b50f45 0x14b44574a2d82ea 0xc541898a4294df 0x66c0ee88169503) (w 0x20361ef880c951f 0x2ab60dd88951511 0x140c1604ab9803e 0x10bc2294ac98376)))) (q (q (q (w 0x2bde045823a95b7 0xcf257cc19b17a1 0x1e62589c32504ba 0x94c4064b1b8a62) (w 0x2cb616b8b22901b 0x1e8c0898a6f13e5 0x27ce352872d0d8a 0x1e92537c3091759)) (q (w 0x1e8a4f9c7a913e6 0x2a225aec72d1856 0x6ba5b1c2d704c6 0x162c2d985990002) (w 0x11a45524001830a 0xa7c0e2800108ca 0x25541748231041a 0x236c2d581ed103a))) (q (q (w 0x48c2c0858510a6 0x61616b8af88003 0xf320e2c40712f9 0xd24009834b0152) (w 0x25dc49e420d801a 0x24e44278a9e853f 0x2f3a16bc1190862 0x2d02427c0870002)) (q (w 0x7dc5a749778526 0xa4c1468a4692fb 0x2d960dd82c11512 0x1fbe5cd87ef1035) (w 0x2d025b4c1b11579 0x5640614b77852e 0x8ac5fc823082b3 0x275614a89d4975b))))) (q (q (q (q (w 0x2ebe14980fd11e9 0x2ece21786431769 0x2efe16480e31395 0x28323ffc7ff1329) (w 0x2540bf4bc58506 0x16962d2833697a3 0xe225ecc13f14e5 0xe2620e841b0816)) (q (w 0x26525f0c09b103d 0x306c3a14be581fa 0x11e423d884497f3 0x2fee14388f4908b) (w 0x25a231cc63914d5 0x22c594496980b6 0x1ffe14987fe9837 0x2da2614c34d1405))) (q (q (w 0xe0449a4b6984ce 0x99c0d8823c926b 0x252e071894a9857 0xf1261bc0dd1429) (w 0x1f943064c41904e 0x2f660a18bd88fcb 0xb9a5cfc3ef173d 0x17442e083350fb6)) (q (w 0x6e405288a08fb7 0x90c0ed897c98b3 0xd34475497d8482 0x2413a4c5f8012) (w 0x123c29182c484eb 0x2f12283ca130a0e 0x217c0084bc5814e 0x3bc0ae485f95fa)))) (q (q (q (w 0xd241a583c498c3 0x5de0ae8176878b 0x1382033c27300cd 0x2812631c46f08e2) (w 0x9444164a0581fa 0x94426b482d901e 0x228402b842698cf 0x2c8e4a68b2298d3)) (q (w 0x15225b0c24516c1 0x1294115454983ca 0x216c1d186b6894b 0x1ade03e880c8747) (w 0xf32406cadf0b95 0x96432b4adf872a 0x1ed43b8836098e3 0x174e12885d298e7))) (q (q (w 0x266a63ac3030df9 0x19bc3c5879b135e 0x18e454f499b8f96 0x1e2c54f879a8c73) (w 0x87c1424c778f96 0x1936326879498f3 0x163a568cad109c9 0x81c23585f50396)) (q (w 0x102c20089d7054a 0x106a63dc3350a7a 0x1f7c2fd8c7d8246 0x30d40f68b6a8bf7) (w 0x9dc1228ac3169a 0x18e609186389587 0x1e943318af51411 0x32c2d94b4d8e8a)))))) (q (q (q (q (q (w 0x72c12a829d853a 0x275c19a87df05ce 0x19243f185890aba 0x1d04091830318a2) (w 0x1b043bf87870ef6 0x256c42b88dc986b 0x1e8c49b86c50606 0x31fe3a287a50f1a)) (q (w 0x3c4640c5fd0fb5 0xf640b786629907 0x17d4002836714d6 0x49420584010be6) (w 0x2a7c20c853d024e 0x172c43d85f910c6 0x23bc12289d70b92 0x1d141cc83a90606))) (q (q (w 0x1ea43ce875d0dda 0x10a41c1844f089a 0x1e34293877d09d6 0x1f8c4eb41258f46) (w 0x256c47785ff048a 0x1d1449b86c50752 0x11343d4878d0f46 0x4962938429024a)) (q (w 0x1ea43d1816f1699 0x49e0928527089e 0x4940938c7f0f51 0x1bf2092c5270852) (w 0x49e1c181190612 0xd9e2938171089d 0x2ec42ff453d824a 0x5d44ad81230cc6)))) (q (q (q (w 0x1df43d189370d8a 0x149c214844f0f1a 0x1d02092c53d024a 0x14f63c5877b0e2a) (w 0x31722f9c2450a4e 0xfe44b885230206 0x1d0c3a683830832 0x180c3f185f913ae)) (q (w 0x134421484530c1a 0x17d622683a906be 0x12bc26182cf0d1d 0x192c19c8c7705c6) (w 0xbfc17e87e30bf2 0x114c426860d0c06 0x1d4c1c187030f96 0x17d4261c7cb0f36))) (q (q (w 0x134c47782450be6 0x11341d483990852 0x31422f9c527024a 0x1e2c3a083030c86) (w 0x1d3c1ed89428beb 0x12ec4df45ff8e2a 0x72c37d87b30816 0x168446e8bb50a7e)) (q (w 0x1b8225dc303054a 0x12ec3a788dd096a 0x2a7c1c184190bfe 0x192c2fc860d0fc6) (w 0x114c30288630c06 0x1d0c181864c8977 0x9640b786688bff 0x12ec3a687c70e2a))))) (q (q (q (q (w 0x114c30288630bfe 0x17fc1ed883a8c87 0x55440f464d8f2e 0x1f3c1c1890d00e6) (w 0x17d432187cb0f36 0x113c27584290be6 0x1aea0aac527024a 0x275c3a1874d177a)) (q (w 0x183430187e30bf2 0x149c122853d08a6 0x23bc122853d0986 0xea41cc842909a6) (w 0x5542938125089a 0x14f661a878a8987 0xc0c17480cd18f5 0x1d3409187df18fa))) (q (q (w 0x218c25d86cd0dee 0x1f8c2c4855d0bf2 0x114c30686030c0a 0x17ce1ed80e88977) (w 0x17ca25dc4bb0c99 0x1e6c3e786d30706 0x14f425d85f38f96 0x13ac21481550986)) (q (w 0xd9c0aac1250a4e 0x55c14882b68977 0x2b0c19085230a3e 0x9c4135801f1462) (w 0x113c0ba84d111de 0x149c22683a906be 0x271a0abc4bb02aa 0x22b426c82b7848a)))) (q (q (q (w 0x56c0ba860714ba 0x3054227842908a6 0x1b3a261c7870f16 0x237a29ec797177a) (w 0x56c0ba8a5d056e 0x17e429e8607115a 0x56e21484530c06 0x48c4b181750cd1)) (q (w 0x16240ad86cd0f2a 0x17cc21484530c1a 0x55425d81570986 0x149c2148125089e) (w 0x25ec03a8128824b 0x195a03ac3dd1202 0x25c4399807502de 0x21ec2fc841d01a2))) (q (q (w 0x10a422989510c06 0x57c1c187250db2 0x149c0a787350e5a 0x1d6297873111ce) (w 0xf6c4a1816f18e1 0x113c39680750e6e 0x1ca439a872b0852 0x149c092873b0e46)) (q (w 0x98400f40758a5e 0xa44624890301a3 0x18dc62e850901e2 0xce416589710a3e) (w 0x18341fc87e30b12 0x914396845312a2 0x10a426888ef03ba 0x1cac1c1873111ce))))))) (q (q (q (q (q (q (w 0x149c39187290e6a 0x14bc03a81250d72 0x9142a4823e80eb 0x250c00f80730c06) (w 0xf6c49d890d1272 0x1d439b84b50e5a 0x149c39d84290e46 0x1ca439a872b0706)) (q (w 0x114a03ac52f024a 0x1ec396890110fa 0x10a4477827b0cae 0x1cac1c1873111ce) (w 0x1d41b386b90e6a 0x4a6092852f0e52 0x243403d81750cad 0x4a439b844f0e5a))) (q (q (w 0xe0c03a83670d72 0x49439587290e6a 0x1d629785270852 0x149c03a835d0899) (w 0x4960f6812680eb 0x4a60f6830317e5 0xf7403e83f708a9 0x19bc127899a829f)) (q (w 0x2f3a0aac2e1159e 0x55e00f85c90afe 0x56e1ee884712c5 0x7a15bc3a90d69) (w 0xd8c2224367870e 0x22b453584ab03e6 0x1904323887b0c96 0xe0c46e84b507b6)))) (q (q (q (w 0x237442b8a9e8753 0x111641e893887ef 0x7a226ca5f0d9d 0x274c00f444f810e) (w 0x130e492895a8977 0x1e5a2a4c9d90f49 0x198a2f9c77b07b6 0x1f1a2fac175110e)) (q (w 0xe0c487453d8a7a 0x1e345e786c48c87 0x46418086fc8c8f 0x1ad640a874e8c9b) (w 0x257a370c84916fd 0xa944a946fd8706 0x10c03b854c902b 0x17e41dd8419153e))) (q (q (w 0xf7422a860310f6 0x6f44ee40778706 0x9cc13c8a4a837b 0x20ee1ed87c68a9b) (w 0x20ea222c4450c39 0x20ee1df83bd0706 0x237242bc5490f51 0x4c438e46e18dc2)) (q (w 0x21f60fe818a8e3b 0x1b32443c5c9101d 0x2f440b649039536 0x24960ed8966921b) (w 0xb244e980fd0315 0xb2c14388c29287 0x230e0dd8a0b0592 0x7a4adc0291675))))) (q (q (q (q (w 0x257e039807d047e 0x14224b8c29118ad 0xcc01845a38b46 0x1cd448a86988063) (w 0x24f248ac72b0e52 0x5924bdcbed158a 0x844386499b80f6 0x1ce24dfc4db09b2)) (q (w 0x14a43e849d99636 0x1104525c79913bb 0x16244cd4a5f8862 0x2b0e29587d09537) (w 0x1e62562c52b0e71 0x7b42f74b3b8a52 0x54c1de4b4d8706 0x54e3f5887b045e))) (q (q (w 0x2ec640d87d90b41 0x9145deca89003d 0x94c5de4bd18596 0x224c4c34bbd848a) (w 0x14a429587990e72 0x31c62988738986b 0xcd263bcac31125 0x2f4619b8b7f17a2)) (q (w 0x169263dc4610921 0x15f44254c7f834e 0x2341e5457d8226 0xcd44848c769097) (w 0x220c3c44c778d5e 0xd82642c073010e 0x2d22643c7750f72 0x290c16a81e3104a)))) (q (q (q (w 0x321c1d984c90186 0x78e27384a109ca 0xab4028815d02f5 0xb040818197138e) (w 0x2b741638b55179a 0x2d261478b408767 0xecc2d8808b0312 0x148c3fc8add1486)) (q (w 0x139c250877511de 0x1d4205cc1e30172 0xece3d3804104a2 0x290c30780fd0cf1) (w 0x128c061806f00d2 0x9040dd81b9104a 0xfb43cc48ef97de 0xef41b18415080a))) (q (q (w 0x3f422b860310f6 0x1e2430783db146a 0x1cc04c808b0122 0xecc00f836111de) (w 0x1dd43dc80b90f9a 0x10bc56140b98f4e 0x22c41c9860e87db 0x21c1de48b18792)) (q (w 0x28d6167876491df 0xabc643cabb1485 0xb1c50582c311aa 0xb643d38041003e) (w 0xabc60385249913 0xb041228a41157e 0x1ee40dd8a8916ca 0x1e9c020801f0eea)))))) (q (q (q (q (q (w 0x18325b2c75105b2 0x22ac40c87891536 0x2e0c1348a41046e 0x7c15a82af138e) (w 0x1e9c26987510082 0x290464385189483 0x3c408184110da2 0x2d9425185251912)) (q (w 0x134c3d38041003e 0x5e2520c75105b2 0x4144ff82ed15ee 0xb1c16083170206) (w 0x6c41318af91642 0x7c3ba82d91482 0xbb63d387510082 0x40c0bc83f103c5))) (q (q (w 0xc845d582c306c2 0x1ee411c82171486 0x1a5c5408c4f0eea 0xbb43e6826b138e) (w 0xb643d38041003e 0x306c0c441e38ea2 0xb0c5a0810302f2 0xc5e0dc83211756)) (q (w 0x209c0bc816913d9 0x2c4c11184e5017a 0x78c11f83171486 0x271c5448a81189e) (w 0x1f3413582d90d2e 0x1d44020801f05da 0x78e3d387750f72 0x29c454810313d9)))) (q (q (q (w 0xf0438c42ed9512 0xc5e4a58c5d082a 0x226c454c5311851 0xb0c18b81890532) (w 0x8fc0d88a430372 0x5f218bc7751512 0x3f40c48a419836 0x78c19982ed062e)) (q (w 0xbb611f81b90eea 0x1b443d380f10fe5 0x62452b8a40862f 0x6e43ba81e30666) (w 0xbb45a482ed047e 0x1fce41e87da85db 0x224c52f811308a6 0xd8415b815d0d5e))) (q (q (w 0x1ee415f82ab055a 0x1e9c0f187390eea 0x48c26281cc855b 0xadc21387990a66) (w 0x1dd43dc8361081e 0xb0c07887a70e72 0x16c40f86d1055a 0x6240fe804f00ae)) (q (w 0x8e40dc87751692 0x2ea43e841cd85da 0x147c0ae85450d5e 0xa1c40f86d111ce) (w 0x6245a080df01aa 0x7e427284e30e72 0x92c0fb8219042e 0xbb411c81cd1486))))) (q (q (q (q (w 0x1e9c3dc81b10372 0x3f430741cd8eea 0x2af41638add055b 0x1fd20e6c1cd0482) (w 0x22c04f8165146e 0xf32176c7a700e6 0x8fc02d87f58822 0x41407e860f05da)) (q (w 0x290607881030da2 0xa2c172830313b9 0x59404280050b6a 0x46c2c4855d0f32) (w 0x115c400860d0246 0xa6c520878907b6 0x7f40fc87391486 0x2af40d8823f03ca))) (q (q (w 0xbb401e86ff0ee6 0x78c08280fd0c1e 0x3c408186d10f4e 0xfca145c1cd0f9a) (w 0xabc53a429b8742 0x7341f9c29905db 0x2a2414582c3058e 0x16d644c800f0eea)) (q (w 0x27c1f9800f1151 0xb0c0e6800f0b6a 0xb1c0dc87751512 0x73454a43f38516) (w 0xfcc0c4828f12ee 0x1dd454482c30372 0x30d22dac28b058e 0x19b41b0825908ba)))) (q (q (q (w 0x7343e687b90132 0x290c06a80df03c6 0x6e41f98189051e 0xb1c0d887750586) (w 0xa3c4f685b50516 0xfcc0c489770586 0x2a2414582c70372 0x2c3433645b58eea)) (q (w 0x1e9c22b8819079e 0x224c53d87989133 0x157417582e50246 0x105448888990c1a) (w 0x22e40f2821913da 0x1ce452185b5047e 0x252c06f828f01aa 0x1ee41f9818912ee))) (q (q (w 0x6c40e687cd03c6 0xb0c14382c70372 0x7363ba8a890516 0x2bfc05388e910e9) (w 0x30a45ec8be087e7 0xfcc501894b0c1e 0xb1c0dc81cd0da2 0x7363ba8a890516)) (q (w 0x16435783cf06b5 0x183c3cc8c29025e 0x207c39c89b917b2 0x282c0dc8237158e) (w 0x9140f187a7058e 0x2382145c1cd0206 0x1ee4405435b80b6 0xfce04f87f50eea)))))))))) (q (q (q (q (w 0xfcc156c1050559 0x13f623084fc87e7 0x31c62545b58376 0x64c2a885650feb) (w 0xb3c0428211092a 0x266c26c84db0546 0x22b419b833902ca 0x181c3f185890aee)) (q (w 0xf6c40084570c1a 0x91437f87730f6e 0x1e9c0f186d1039a 0xab4346803d0f12) (w 0x1f0c14580f107e6 0x1ec18b48a98b6a 0x1f34136866d146e 0x7341f987891152))) (q (q (w 0xc5e3d3828b0da2 0xa2c199826d02f9 0xb1a1f9c1cd03c6 0xc5c1618a0b05da) (w 0x97c0be42ed87e6 0xb1c0d882ed1486 0xccc0e6828b062e 0xab416441cd83c6)) (q (w 0xbb629184e28517 0x2a342a289ab18ed 0x290c16587750a42 0x1e9c0e682db05aa) (w 0x132c1b0431783c6 0xb6c16a8a43062e 0xc5e3dc8775039a 0x19b42e883e91321)))) (q (q (w 0x1abc52f845287e7 0xb6c16a8a43065a 0xbec19a85d1107a 0x78c3d381cd0596) (w 0xfcc3e64317862e 0x914130825f0672 0xb5452182cb047e 0x78c3d381cd05b6)) (w 0x65b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,3874275668825586860071),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,1425454),(18,126455515504777),(24,13356171399),(29,59848654113911427862478983),(32,12952805423),(34,747805852612901954708832616486),(44,114363102093451),(48,1085495616254394545),(51,72845455256518530608226440),(58,133605495619790),(59,145656971797817566969107077688709412519953),(92,8929160977164671008817),(104,132503030833198),(108,846779546632274067),(110,126457998590099),(116,29319845736435871566487583),(117,73751411801025943633633427),(118,138551417905199),(133,8523269561547263983754),(138,10552519497145680912398),(146,309517351981630540618521763869),(147,309517351981630540618521722909),(148,37782879822009044203593745),(164,8043492070650799120522),(165,111225787599529899735777297),(167,3579082724901046837265),(169,1022608598670017849016742961166),(170,5111707024242342303580878660919343),(171,11843593371689775751199),(172,62871116281940435107168392),(173,3579082724898160984081),(187,544751652661596248284245131404),(194,1089977225179422889),(195,194621209362531),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(201,14905419600110310195234),(202,601696894136758918143689146432),(203,873797843311214726),(210,107214464712872),(214,1324083581899038726),(215,1324114368224616454),(217,1040428282691272873),(222,1040428282691068039),(224,1035923583082487942),(226,133606166618259),(230,133053256425586),(231,16616688727486171559200521059907477510),(235,1135026959979126877),(241,16241279040),(248,17780452848009533727295386665674227718),(249,111225787599529900205940815),(250,123315045737123898500644930),(255,102266259734699),(256,95669055742090),(257,102266125508746),(262,932352336927637648),(265,1734183115005848895502),(276,129357461045743320324849679),(293,1067478468093370536),(301,2271877479334687806636249575604240),(314,133055537864839),(320,1080969475564880016),(321,113812541137055),(325,1089968977499734130),(332,1089973376486105234),(333,131955422773451),(334,34458075464564892649193495),(335,1035929081311797422),(336,1040456872140988555),(338,14020966716625669070901),(342,133051041529970),(347,132505983885488),(361,106115490029744),(363,34156102444244244965580829),(367,1135040162508054697),(374,132506990354608),(376,851283145722814630),(379,842269348727054478),(395,139104462692466),(401,9335133471322622247056),(404,508963939007455249),(406,1089967328500760690),(422,133055538421906),(423,10552519480646496935958),(428,72846303590546747498700859),(429,1040445324852838539),(435,3529448790201314456593888015032379),(437,1468216364308684806),(438,252561531298705554139634548742),(441,127008761307271),(443,126457663250566),(450,1085495067303846033),(451,2535581007247792759327058047754287),(452,470970237928200221631537325737655631298570),(453,12175328519691929477130),(458,119860459298954),(459,119860593516682),(463,1771099121151404851217),(465,1040453024588890319),(468,4685546137609459657245335354990652),(470,127008761061545),(473,1089933789570146351),(481,66499000698578620929720463),(482,13960339651),(502,8929066367484414369883),(507,309519165923766794971609792538),(511,2974049),(512,1522279351851835410),(516,131957301805227),(527,12765628834200420999194),(528,264943046905883796468719206431),(529,4169401053257889341471),(541,123314123386407213708361757),(543,37782879876059934434238478),(546,1634868793652772943),(549,1139536064882950301),(550,1080950780377014302),(551,95662813470735),(552,1085463729074946190),(556,173179591688272),(558,9334975834338937225364),(559,508963939007725616),(560,1982691),(578,1085495066498629805),(588,1621353597059530792),(593,131957033582760),(594,91277921253052160548397094),(595,7708172341677700124820318760296474),(605,11946483758),(608,13429788191944845393964),(609,3579082731498116702239),(614,138554573168812),(615,127008895525006),(616,9298244508218461757648),(618,194068164837424),(622,873799492578656390),(628,1441220604597829685),(638,133056410468503),(643,73450766887724110293811350),(648,526983834202693650),(649,9335147007963316027559),(652,138554908754100),(654,27112915046),(670,856727050778152074437991194683),(675,14351864145614343323654),(676,131949784834144),(677,14499438098204019736582),(678,8892168412026620747834),(679,14315123789751604543522),(680,14942159955973048975366),(681,15089733908562725388294),(682,15089887040847405711394),(683,264943046905883796468719206417),(684,11843372707404541722672),(685,3514655),(686,3547451),(687,1711502556964683836),(690,3318025),(692,8855139796093801996316),(693,3481873),(694,3547409),(695,37783101309060161311834191),(698,3449113),(699,3547417),(700,126456924520550),(702,2398342468350616248334),(703,3383583),(707,932341891634380959),(708,3547423),(709,14499591230488700059682),(710,14647165183078376472610),(711,14794739135668052885538),(712,26307608678),(713,3186983),(714,1589797059895279630),(715,3186987),(718,3350823),(719,3219811),(720,1441220604597854264),(721,1099011914909286578),(722,2398346971951317467174),(725,3481903),(727,3547439),(728,1085495614979235974),(729,34458075442046894512341010),(730,133056410542231),(731,282270278151781429998077952006),(732,584376614251204040031361687691),(734,3383611),(735,1950091627960090666),(737,3121467),(739,80273610948675),(745,4169432579004432842799),(746,14647165200672710262850),(747,1080959577744744497),(748,14942313105852063088706),(749,80273610948709),(750,711649014735487006),(751,15052993570294320398402),(753,986402681496125579),(754,508966138030718993),(756,3023183),(758,3481935),(759,24181431311148993462222862),(761,8855419053355559501905),(762,32071154926329459114933306524973883423),(764,3383643),(765,3394610782212584628246),(766,3514715),(767,940906973449711062665287909435),(768,1035908187906162790),(772,3023201),(773,1771099123350428139534),(775,1089951383434608754),(776,3383655),(778,131957033582759),(780,235859270705244),(781,2973999),(786,1080944184179867760),(788,986375739971518560),(789,508966138500882511),(790,702641815480746012),(793,1080969473349263407),(794,80273610948714),(795,1884387),(796,264946977058590268120166260767),(797,37781108803954885181751310),(798,1950108670390165526),(799,1418702609883955260),(801,109412398870107956041179215),(802,8929151952371149299727),(803,86446239594483646340751407),(805,3383659),(806,27808651491859996669722653),(807,932332544376094859),(809,97866602373255),(810,869297544769167533),(818,810742502202146832),(824,37783101309056311880015901),(826,932341339932188702),(827,8966153550553823977646),(828,15570739350),(830,133603213492374),(834,801736951073947678),(842,1026919683100868776),(843,133057081778345),(847,1441187618846343197),(858,8855301932278463569979),(859,37783101309046414865981457),(868,12685058198),(874,1945599024791339022),(875,1135039612819472587),(877,837749804301860922),(879,864771402066083904),(880,37783101309053562094321711),(881,4169450593402942357552),(883,599232499923529776281020448914),(885,981864992377716826),(887,80273610948704),(888,12349259815),(890,2951834876848101343246),(892,2914918868503522131982),(894,32342344757422828875407377),(896,132506655146191),(898,1135006073687965820),(899,130873008645351149733797930),(902,31738066224962816010682402),(903,8892375604000712163522),(904,132506655146182),(905,133056410804390),(906,4612122917623384465456),(907,1135040162575089844),(908,1085481872426139821),(909,12765583798204147130397),(910,842260552029945991),(912,4612122917623384473648),(945,1292583126337929242),(946,123617277192009961460531234),(1001,783705507583754289),(1002,109412398870107956040917039),(1003,12322934001327489499206),(1004,2629919),(1005,15791088502777636675610),(1006,157784281153584),(1007,1288079525166702614),(1008,932357836364963985),(1009,3547457),(1010,194075681103928),(1011,157784281120816),(1012,837722313356206107),(1013,3383599),(1014,8486484160886587252763),(1015,309519165554827392302383767566),(1016,9039985566143269421200),(1017,13024076891721203933210),(1018,46528334586882875504152857128275673094),(1019,1558330689396105298),(1020,132504171683985),(1021,8855473062466563088465),(1022,8855148803293056737310),(1023,8486344542704291176582),(1024,436893146400636950),(1025,134702658117778),(1026,1026934527783092366),(1027,34156139369243293977493518),(1028,1026935627898699921),(1029,1026934528118636683),(1030,11843372707404541820988),(1031,1441214007528063023),(1032,8855419025868775497821),(1033,2482463),(1034,64475265903537215234865257121279500322),(1035,1135040162575163572),(1036,193521630584849),(1037,1288079525166702606),(1038,11142315338119512449038),(1039,10671571086),(1040,563003284097794077),(1041,132506722082992),(1042,1368201),(1043,1085492868549304514),(1044,166578092195854),(1045,2398346977998698528794),(1046,4169256925423617753102),(1047,101167150760104),(1048,1771099121151404851214),(1049,132506990731440),(1050,127558852821167),(1051,2398346971950243561486),(1052,3121505),(1053,100954160811876113608917006),(1054,3514721),(1055,2892097),(1056,176478126571600),(1057,139104530268344),(1058,31738103154494604124217358),(1059,157786428899408),(1060,3121473),(1061,936862535235281035),(1062,436899745752383536),(1063,282282671486287056044932063263),(1064,2842939),(1065,3416379),(1066,2580767),(1067,138554572120160),(1068,1134987379708313724),(1069,127007553347786),(1070,716150962276384814),(1071,68915892971990466314748043),(1072,127005539819670),(1073,3416445),(1074,14315123807345938333762),(1075,7084265876919165763648),(1076,82473171107974),(1077,37782510941179012280967216),(1078,788217356300238987),(1079,842269348257251467),(1080,1597590),(1081,436893149622222862),(1082,932341340804694166),(1083,1085473625686343855),(1084,2398346971951317434382),(1085,3383631),(1086,7158178969948368552070),(1087,3416411),(1088,1135035207524417638),(1089,127007553347726),(1090,2744607),(1091,1855545173246148655),(1092,62871780463815627174445190),(1093,127558852591791),(1094,127005338452110),(1095,1134992872366907451),(1096,8486340029205837258813),(1097,8929061886975671803965),(1098,15503745190),(1099,2398328957551734079502),(1100,7140007406032807320460398913536113),(1101,932347939015483531),(1102,1085495067303862445),(1103,2170465435547780508135207559380998),(1104,837765749099577482),(1105,106114617516174),(1106,8486340030308973068315),(1107,1876152),(1109,1080977723311128718),(1110,3481969),(1111,138553096110173),(1112,599232802560817564702544609394),(1113,94905289007684416478355482),(1114,1441187618644942865),(1115,2398328957552807952398),(1116,103915594293390),(1117,3023211),(1118,34156139382775536758947882),(1119,4612208495362153349176),(1120,138554371571884),(1121,69821923118746315442839578),(1122,2089335797133173826439968242941962),(1123,4612172457219889520669),(1124,11142315338119445266446),(1125,2398346971951317467150),(1126,37783101295536166142435376),(1127,1080943079768596527),(1128,32340979549720044529565710),(1129,76171255940843680185090215),(1130,76171255940843680185082023),(1131,76171218835662161023672476),(1132,96218677321870),(1133,3416427),(1134,14020088508102268911676),(1135,13577366650333239574576),(1136,127007486197902),(1137,7084252354570109820987),(1138,14094229639),(1139,125359158337730),(1141,115462613680263),(1142,10066747431),(1143,12322785372643577421855),(1144,7084387452663326171179),(1145,1035929630799093894),(1146,1035925782508257414),(1147,932353984919879819),(1148,13577312604388663763017),(1149,8117553796212875042955),(1150,19261038684),(1151,34155954870268013641457681),(1152,12322861933837510909966),(1153,981871585487577118),(1154,2213875024314985824270),(1155,1292566082363932698),(1156,1441220604597829661),(1157,1089997563459879046),(1158,7084337941660902310038),(1159,13356005721448725102666),(1161,132506654998704),(1162,539804123671027360801765974030),(1163,8929066396625633763474),(1164,1085495066565673133),(1165,436893146400636942),(1166,1288061931101593622),(1167,127007687565462),(1168,14020088505352482938909),(1169,76171255940843680185090216),(1170,9335147007963315970217),(1171,436899747497394202),(1172,436893149622255686),(1173,132506655146153),(1174,127558852821199),(1175,1035925232752582790),(1176,37782916774043986845720624),(1177,125358218264711),(1178,113812741693515),(1179,981897975645864011),(1180,1585329197751697487),(1181,34156139337732942140547119),(1182,1035929081311772840),(1183,190771777732688),(1184,4612172460518827057181),(1185,7158138437551722381450),(1186,123615100291544634567647238),(1187,97318121816214),(1188,15234949258),(1189,14161477779),(1190,127008761127081),(1191,15503999145),(1192,436899747497394250),(1193,117269494144196338226946082),(1194,94904624852840169098043423),(1195,932325396946477086),(1196,157240296464398),(1197,96218677174407),(1198,13023883234188380749871),(1199,792726998207307791),(1200,132506990731472),(1201,1288072926217846801),(1202,72846303590546747498700860),(1203,9335147007963316027569),(1204,114363102224523),(1205,2951834876848101343249),(1206,981886983818403975),(1207,133603012108435),(1208,1094475876534681768),(1209,4611978784841981575194),(1210,122407096840658888262115334),(1211,12550865043),(1212,111527207249060129654824974),(1213,599235825281127407009626701992),(1214,68915671633582329186009230),(1215,3579078213603831447581),(1216,2398346976348290105366),(1217,34156139369251542462447686),(1218,7158129430351393734795),(1219,55613945302461322262609951),(1220,13577366650333239771216),(1221,14020088509201847386163),(1222,14094033031),(1223,7383693401798483610300883088785451),(1224,28790497360),(1225,21542740048),(1226,102815478497427),(1227,127558852821031),(1228,2744641),(1229,1288072926217814033),(1230,3948040130970847404102),(1231,15503999111),(1232,123616834470152191827386402),(1233,28790497372),(1234,193521630584911),(1235,436899197137412125),(1236,563013731606036540),(1238,16980443317),(1239,1135009369000632363),(1240,1441187618846318617),(1241,193522435891229),(1242,34458075464564892649193490),(1243,37782510941179011878084630),(1244,101165741334675),(1245,127558852821063),(1246,133603213639846),(1247,61146779970955291979548794257175543842),(1248,1026942225773772957),(1249,15435980906),(1250,34156139261164601313984526),(1251,12953551024),(1252,10883876259756947619846),(1253,1089973375546343570),(1254,1089998115900219527),(1255,111230178284951948858630252),(1256,122105197422654854925770786),(1257,11946811527),(1258,8966153550553152667782),(1259,1441220604597854256),(1260,133048558108730),(1261,132506654990541),(1263,309514329630138468605683425297),(1264,932356186829086859),(1265,34458075581661781965504552),(1266,1044962122311000233),(1267,8043712772873949134986),(1268,436893149622255630),(1269,1085497266528559277),(1271,94905289007702009469853725),(1272,3579078221848289452046),(1273,623995230898648159054686060591),(1274,936862535503716487),(1275,114363102011527),(1276,1135040162575163542),(1277,1657454962584191024),(1278,114912791191696),(1279,873796744135131270),(1280,837765749099683982),(1281,1035943376841785478),(1282,1035948324644085894),(1283,16616688737389691836617105506075492358),(1284,37783101309046965024546833),(1285,127005942472854),(1286,7158124910807975280774),(1287,52780517941291),(1288,120402966077483),(1289,127008761307302),(1290,73148498426724169733521542),(1291,108864201736338),(1292,309519165923789295375412863002),(1293,76169447916702588443394204),(1294,15369625702),(1295,936862535705018507),(1296,1085473625619234989),(1297,1035943376841785487),(1298,73148498426724169733521551),(1299,127008760782983),(1300,873799493921005706),(1301,132506655146150),(1302,106113408958480),(1303,1085463728873529489),(1304,927828394320977935),(1305,13577312602188029493265),(1306,1012672734756945604285812719641),(1307,8929151952371149709393),(1308,8855274911783164182555),(1309,12322934001327489499150),(1310,7600923311624432263215),(1311,7600923336362504347663),(1313,1089970077414260850),(1314,8412584591307564245127),(1315,564559297937638673671957897362),(1316,57128607958316401283940490),(1317,133049229394010),(1318,8412526042313250930856),(1319,810742502202261534),(1320,864790096045736000),(1321,7084337941660231131200),(1322,1135039612819210412),(1324,7084391984856363483200),(1325,101716571013289),(1326,1080977169931051089),(1328,716157561896435770),(1329,63476206340510010815144074),(1330,76171255850760693729411226),(1331,981886983817895994),(1332,1026919682631073959),(1333,12322906976431257542726),(1334,8966153560996902494342),(1335,11585118260681968443421),(1336,96217939001479),(1337,87420973432966),(1338,1099010265910280359),(1339,127008761307321),(1340,87420973490319),(1342,109412078534791),(1343,510083890325488161882828259462),(1345,7195099482442733838508),(1346,1040455770549117063),(1347,1044962120163614886),(1349,8892141388779454971934),(1350,9335151509361504133277),(1351,1135040159957786793),(1352,138554639777961),(1353,1139516821147680944),(1354,76171255940843680319340724),(1355,1035937327380496551),(1356,1139543208419901470),(1358,1139543212782551234),(1359,12765628834750780792858),(1360,126454441336862),(1361,1085492868549197969),(1362,13355929156955920621615),(1363,9298140884736309698590),(1364,106115422879917),(1365,8929061897423448850567),(1366,127005942481071),(1367,134704335896755),(1368,70428415436174596618125454),(1369,8080547694432385982598),(1370,1134975281925840971),(1371,134702523916454),(1372,127005942480942),(1373,1139516820946280621),(1374,96768768655499),(1375,1089973376754548902),(1376,133057082089623),(1377,133053457334386),(1378,139104462192698),(1379,102815008669830),(1380,1094501718279258287),(1381,122408351372412926619615298),(1382,139101174407344),(1383,9298086833846011830353),(1384,8892267494516890919078),(1385,13356005721448725102634),(1386,1035941174060302419),(1387,73148498426729669305155752),(1388,16175112368),(1389,193522435891291),(1390,12349202567),(1391,8043712773423704948874),(1392,4612194984015663169596),(1393,1099010262823198887),(1394,133601804148883),(1395,73449327879534231757643840),(1396,1099010262823198870),(1397,4169446099150908809286),(1398,133056478109894),(1399,7158165459148681134218),(1400,7158124917955404873866),(1401,127556033904821),(1402,927820695659610193),(1404,1089973376754507945),(1405,4624869764775942602002249773301894),(1406,8412584591307564245134),(1407,932346289680801930),(1408,87421510377614),(1409,4612194984015662809105),(1410,1597599),(1411,13355924648408021327914),(1412,9298023757610624966720),(1413,1085482423054221468),(1414,62871780364736984255660168),(1415,68915893012529460567990440),(1416,132504104689837),(1417,869295894897729693),(1418,8486204904174586142811),(1419,124806650757288),(1420,1026923531391565992),(1421,133053457252442),(1422,8412526040113757872262),(1423,2515266397298923014271456770277404),(1424,106115489980585),(1425,1089998118584795305),(1426,37783101309056312685486140),(1427,1012654900665982928595003260938),(1428,1085463728873414798),(1429,842272647530389658),(1430,1089998116370202793),(1431,6936818042713054355603),(1432,133603213639815),(1433,8412557571908487667847),(1434,13023964328121953026096),(1435,153824247165813226898073070772647151149090),(1436,138554908303539),(1437,139104462192730),(1438,842272647530389643),(1439,8855148803289835233310),(1440,12349489299),(1441,127005942497455),(1442,8523422685585539956886),(1443,9298249016762938327209),(1444,12349513875),(1445,127005942472863),(1446,264946674421302480245042307086),(1447,1026919682631098536),(1448,927840490828922958),(1449,16242229354),(1450,101167217819795),(1451,126458467868762),(1452,16980517057),(1453,32342160285471893740576790),(1454,510087516549414058825685008431),(1455,126456320385082),(1456,96218407903275),(1457,1040438179503923369),(1459,98967590600800),(1460,132502896582795),(1461,27505239328232134907518990),(1462,864778550166159376),(1463,1035926881885814886),(1464,32342123247851515010080785),(1465,12349489311),(1466,10551947470166701629457),(1467,16308961427),(1468,11806564778301375086639),(1469,12322780866295170981919),(1470,3367548648892260790728930442054176270729756678),(1471,1441214007528095791),(1472,197919140020263),(1473,12953469094),(1474,927794302950825999),(1475,2914801762269296582678),(1476,1288072927291629590),(1477,2398328957001978265617),(1478,837770697841623155),(1479,91284746525813397331984424),(1480,193521630584905),(1481,117579178250336761234669608),(1482,50180425894263872336332128754988285986),(1483,5276061572045281288234),(1484,842269899086766219),(1485,12987070839973862924305),(1486,932341891634380939),(1487,1085487920612253835),(1488,117570471193471488694116358),(1489,134156593717432),(1490,9298244508218662715563),(1491,96218677100593),(1493,1085473625216540847),(1494,747778050492341194612722188326),(1495,1035930730310557830),(1496,37782289463144991978414094),(1497,563013731606028348),(1498,14020088509750865256508),(1499,1360184397399375886),(1500,122406174417886809864421391),(1501,1292559484488859662),(1502,8523269561544176181265),(1503,1089987120783999126),(1504,11585037196439035723823),(1505,6368958896100940945220405467365416),(1506,7637740263871517638790),(1507,837766299459616934),(1508,1139542662556590248),(1509,963137300016940955029874106391),(1510,12685058214),(1511,10551947481162623344671),(1512,11806956645348247347260),(1513,13577312604388663779376),(1514,37782510941167466200686609),(1515,96768164479022),(1516,120407194820742),(1517,2398346971400487747601),(1518,132506654843053),(1519,932341341542989959),(1520,96217939001483),(1521,1002758937318736161087940681743),(1522,12550717587),(1523,132505044066449),(1524,788225053955334286),(1525,842269349196734606),(1526,8892366577557721956520),(1527,96218610016398),(1528,8892357563211104788625),(1529,2914878330610391531537),(1530,1089951383434608743),(1531,7600923328665922953231),(1532,8043645193034236928064),(1533,1035923581874257971),(1534,121510062309520),(1535,9298239962829606625341),(1536,34155733486838174628380719),(1537,32342344752912628957028366),(1538,309514329630133965006056054801),(1540,8043708243427744768027),(1541,4169401053255003455502),(1542,96725208078166536000757774),(1543,15571148995),(1544,4169401053256077271062),(1545,32342123274879160088256529),(1546,1080977168656080974),(1547,1080962878159519856),(1548,133606233538741),(1549,1085463728873414795),(1550,9298140900131283918875),(1551,1026919682966642856),(1552,1288061931101593614),(1553,623994928667391433024531185832),(1554,131956831314032),(1555,1080966172666880043),(1556,73148498570856949995421830),(1557,132502896591017),(1558,1080963428250927248),(1559,133057014972528),(1560,7600896314764337471503),(1561,1288112510515535901),(1563,73148498539320759098196102),(1564,12987588811659330584673),(1565,133056343687246),(1566,126456723038272),(1567,133056343572544),(1568,8892357578056055439554),(1569,1288055334031769617),(1570,9298239962829606887517),(1571,8892393606851329245340),(1572,708167596529302829295919685654),(1574,1135039061318017102),(1575,1089975026156241062),(1576,114857251103380087652335676),(1577,864741161536413760),(1578,32342160285471891861487630),(1579,828761299496566952),(1580,932347389192257671),(1581,8486371572000918749358),(1583,1089990970483851399),(1584,66497856865310574325678220),(1585,16175112400),(1586,1099010265910280360),(1587,13577312604388730609711),(1588,4462672394016633341968360865579150),(1589,1085481873164558512),(1590,1049465720864563350),(1591,138554639917225),(1592,133055604736058),(1593,16107798640),(1594,309512818472836928721450778650),(1596,8855301943827094438029),(1597,133056410730662),(1598,12765561280206010277919),(1599,6161505287583339765802),(1600,12802715962836689313818),(1601,12802333154119516373015),(1602,73148535419258516692787215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfce1f484510f99 0x1e9c1f98be90cd9 0xb6c16a8a4303f2 0x115c3d343f3839a) (w 0x2e9c19c43f387e6 0xb2c1f9860d0fc6 0xb5452181f903c6 0x5f21f9c1cd05b6)) (q (w 0xfcc454c08b0136 0x115a1f9c1e30666 0x1e9c0528091146e 0x1c62048c5d1107a) (w 0xf3c3e688e984c2 0x290c3ba84571032 0x1e9c0e682db05aa 0x244633685d1107a))) (q (q (w 0x14743cc84751409 0x114c1ea8acb085e 0x1edc04c878908ae 0x174441e87a70ee6) (w 0xc5c3e880910c1e 0x2cba048c91107e6 0xac11e49118526 0xbec0fb89110c1e)) (q (w 0xcd412286af0e72 0x24419c89090b42 0xb6c16a8a430596 0xc5c3e881e3039a) (w 0x28dc2ac409187e6 0x98412f83390f9a 0x8fc5ef87c9048a 0xb5452182cb03ee)))) (q (q (q (w 0x78c3d381cd05b6 0x6e404883170fa2 0xb5414c828a8ab3 0x156430781b9039a) (w 0xcb22acc3f30c1e 0x24643e6432d8122 0x281401c85231132 0x207c36881230f32)) (q (w 0xa1c087828b0376 0x16f441e82e505d2 0xc0c2d085c90ba2 0x8540fb82190e72) (w 0x1564004832d03ca 0xc5c3e883f30122 0xb5452182cb0eea 0x2460f181cd05b6))) (q (q (w 0x1b420e6c1db15f1 0x78c0788103112e 0xa2e5dd81648433 0x2adc5d1431780f2) (w 0x40c368432d85aa 0x15660e3822a87e7 0x1e243ba87b91011 0xfcc048871f010e)) (q (w 0xb8c0888b1e912f 0x237c1518b7d0412 0x22b419c83370456 0x11ec24b87e30b5e) (w 0x200422f860d0c0e 0x1fd45dc411188ae 0x12b2171c0830aca 0x7a60f484b917a6))))) (q (q (q (q (w 0x1e2403984110795 0xfcc048871f010e 0xa9c4e844b9912e 0x10ac52547f58212) (w 0x10ac21c8a4a912f 0x5942bf860308a6 0x1e9c1f980f10972 0x20dc104828a9133)) (q (w 0xb3416789d10326 0x8643fa83348517 0x78c37f87b70516 0x15d434680910e3e) (w 0x5942bf85c90b06 0x8661f980f10972 0xf543c484111095 0xe7444c82190bb2))) (q (q (w 0x1edc22b8453079e 0x180c15687a70ee6 0x3c425c81650afe 0x10ac59d421987e6) (w 0x2b2c44b85de8517 0x1dcc22b845307ce 0xa8c0c985550f4e 0x1bfc5c58831038e)) (q (w 0x2f6c12783170412 0x15fc30187b703c6 0x864336807902ca 0xfcc07880910e3e) (w 0xab41f18456855b 0x1e40b2857f0c06 0x3c41f982190cda 0x866048871f0f4e)))) (q (q (q (w 0xfc107801b039d 0x2cc05a81630192 0x6e151807902ca 0x11c01081c7140d) (w 0x58c117822d0192 0xa8c2c485af02ca 0x16ec07982d0816b 0x1edc2a7858b0a8e)) (q (w 0x8aa0e7c6ff0ee6 0x24438f82090de2 0x7b43e4420f8432 0x1b5a156c0910e3e) (w 0xb1c54b84870a56 0xf241e582ad0e72 0x1c7c0e181c70456 0xb2c2d782190122))) (q (q (w 0x71e0f187e30672 0xb465d0897513b1 0x73c2a781931002 0x1e241f7820f038e) (w 0x1cc041808700fe 0xa8c00d866d016a 0x1edc19c83370596 0x1c7c0f186ff0ee6)) (q (w 0x16242d787e30122 0x1e9c22b860d0ada 0x2e612280b88037 0x1c7c127866d07de) (w 0x247a1cec1e30122 0xdec01b43e3880a 0xb3419a82a7021a 0x15844a9857101ee)))))) (q (q (q (q (q (w 0x8c0248547000a 0x23bc1dd81630192 0xe743c480871712 0x21ec00d824f0492) (w 0x180c3f185890aee 0x1dcc3db84570c1a 0x1c7c0f187a70dfe 0xf3c05c401b8122)) (q (w 0x2e63d3801b146e 0x1e9c2aa828b0bbd 0x78c19c83370546 0x3de3db87730dfe) (w 0xa2e0f182cf0d19 0xa2c07b82ff1589 0x3de0f18339066e 0x177c21d842b0255))) (q (q (w 0x1600285530af6 0x20740648021008e 0x2e240b1822f045a 0x3dc2e4857f0fd6) (w 0x1bfc3b987b70f92 0x24438f80870f4e 0x84023855281ef 0x58c117822d0192)) (q (w 0x21c2bf87eb1712 0x17244eb8c708043 0x7d421787990042 0x1dcc3db80f70fa2) (w 0x24438f81e30dfe 0x6c3c483d107aa 0xce2023c0b90f4e 0x213430687e3016a)))) (q (q (q (w 0x21c05c804708a6 0x1bfc3b987b70f12 0x24438f81e30f4e 0x64c1688160808f) (w 0x1fc0e381cf0a9e 0x2d410780730106 0x213419c82cb0546 0x1f8c2d78589073a)) (q (w 0x1dcc3db84530c1a 0x1c7c0f187a70dfe 0x11c00d83cf0122 0x138428f85448173) (w 0x3de3ba87b9153a 0x1f4421789d713b1 0x1e9c19b82fb01ee 0x10a400d83cf03c6))) (q (q (w 0x2f02095c6d10172 0x1b9c3e4800917f6 0x1e6429887390606 0x1c7c0f187a7085e) (w 0x71e2de82190122 0x290a145c4c713d5 0x86427084a10d92 0x1f4407b8a9d0516)) (q (w 0x10a43ba87b9038e 0x11844a78a4281ef 0x258424d84c7135a 0x8bc0d38712838f) (w 0x3dc048871f190a 0xf3c09585c90fd6 0x1b4405c80470036 0x6e3688047073a))))) (q (q (q (q (w 0x11e4b082211225 0x103406e8a170dcd 0x20f407b84528173 0x1ce42d085c90ba2) (w 0x78c3dc8775104e 0x27430740f78f4e 0x86404887ff158e 0x28a42d885248257)) (q (w 0x3c14782cb0a32 0x23d409586e701ee 0x1ee441380b911d6 0x6c10c80910eea) (w 0x37450140b98a6a 0x26cc35740dd8012 0xd343ed8133107a 0x272c0b688e5021e))) (q (q (w 0x1ce41818a15144a 0x2e406e81e30f4e 0x3de04882190036 0x28dc16589931169) (w 0x1e9c53c8add0cda 0x6c048871f03c6 0xb1c16588208257 0x5b438e89170d5e)) (q (w 0x8640f187a70256 0xddc50b412b8036 0x2e406e80f70256 0x285205cc2190122) (w 0x3de10c80910a56 0xd32095c0b91585 0x4ac4e588e50a52 0x2e43e8821901ee)))) (q (q (q (w 0x12842918ad681ef 0x23d4413828f09c2 0x3dc00487ff01ba 0xd8405c87d1098a) (w 0x86404887750f72 0x1e643228b4c8173 0x14a41e78aa30f92 0x1c7c3ba87b9038e)) (q (w 0x264207bc7890122 0x275c56585d107aa 0x1e2407b87d106b2 0x147441189db048a) (w 0x1dd43dc849b06c2 0x78c3d387730f6e 0x3de39c80b908ea 0x4ae187844112c9))) (q (q (w 0x71e05c81e30f4e 0x1e643c4842f00ed 0xd8429889db0f92 0x71c357816f0cda) (w 0x3dc170852b0fa2 0x1bfc3b987750f72 0x2e400d815f0f4e 0x7b44eb84c08037)) (q (w 0x1ce4310835700ef 0x2d142c6870d172a 0xb2c15181d10422 0x1f8c2d78339066e) (w 0x206419485e50c1a 0x1e9c37f87b70f72 0x1f341d9821903c6 0x11d4048871f0036))))))) (q (q (q (q (q (q (w 0x89402f80b68173 0x2e544df81e506fe 0xcdc15181d105f6 0x16bc2b688ad0672) (w 0x183430384b30fc6 0xfa440c83290bca 0x19b414080b9040a 0xccc3d386ff0f6e)) (q (w 0x6c3e683b303c6 0x17e23a80910e3e 0xb8402284b51585 0x1bc4048871f0766) (w 0x165c31180770e72 0x26fc2a7855506ae 0xa8c0e88211172a 0xce419b84d90596))) (q (q (w 0x181c3f185af115a 0x1edc22f84570c1a 0x8640f187a70dfe 0x1c7c00d87cd0766) (w 0x12d43e840458122 0x6c3e6852b0f92 0x2e60e8870c816f 0xa8c10780b709ae)) (q (w 0x1c7c1d986ff0596 0x11d402283e50122 0x2de00d87cd0f4e 0x36445883ed0f31) (w 0x1cc26740f78f4e 0x1ee40e4822f038f 0x1141ed87890766 0x1c7c00d87cd08ea)))) (q (q (q (w 0x2b0a145c7a70122 0x1bfc145870d0616 0x1f3423a804507ca 0xa9e3d381e30036) (w 0x184a168c5371585 0xa9c24c82091726 0x114c16884d70516 0x2dc40785d1107a)) (q (w 0x24438f83b303c6 0x1e9c23a804507ca 0x3da05bc01b0f9a 0x8bc115807303ca) (w 0x114c16582c7034e 0x18bc3f1883d0672 0x8640f180b70c62 0xf3c048871f0766))) (q (q (w 0x11d402283db0f12 0xbec00d87cd0f4e 0x744102870c816f 0xb2c15184d7168a) (w 0x189c229833905a2 0x16b43f5883d0b92 0x78c37f87b9016e 0x24438f83b30432)) (q (w 0x1e9c23a804507ca 0x1b4205bc01b0f9a 0x1ce43e4895502de 0x14a41618799050e) (w 0x214c2e483390596 0x8640f185a70fd6 0x1c7c00d87cd0766 0x207202fc05f0122))))) (q (q (q (q (w 0x1ee402f87c9038e 0x1e24048871f0766 0x1e9c23a804507b6 0x1f44449801b0f9a) (w 0x78c05b87390606 0x17e2ac8b94808b 0x10c067801d0b6d 0xba417285a51196)) (q (w 0xecc37f8773055a 0x78c5bf85c90b7a 0x24438f801b0f9a 0x33c00e89c8816f) (w 0x16944658b8f0086 0x64415682e905ca 0xecc37f8773016e 0x2dfc2e485bd0fd6))) (q (q (w 0x1c7c00d87cd03c6 0x10bc58d401d8122 0x7439c852b0fa2 0x78c3d38045109a) (w 0x1c7c00d87cd0766 0x22da00ec4750122 0x2d419b4043834e 0x582022c7e30672)) (q (w 0x73c2d68ba10ab6 0x7b417f822b0a9e 0x78c37f87730f6e 0x1c7c00d87cd0766) (w 0xb8c0b040b58122 0x64c0e783e5016f 0x20f431381e908ae 0x1fac46d85750ab6)))) (q (q (q (w 0x1edc2d385a90b5a 0x1f0c47f86ff0ee6 0x6c3e683b3003a 0x1c7c03f80830f4e) (w 0x78c16782cd0122 0x5440fa8b1e819f 0x15fc306816108a6 0x39408385730aee)) (q (w 0x4441f285df006e 0x15540c981cf0aca 0x2d4067820f16fa 0xb3416782c7034e) (w 0x1edc19c83370596 0x8640f186ff0ee6 0x1f2403f80830732 0xecc3e1868d11fe))) (q (q (w 0x24438f801b0f9a 0x1dd43dc83610f4e 0x73c05b40b5803a 0x1edc16682cf0326) (w 0x23fc0f186ff0ee6 0x1f341d9801d0f86 0x1fc04187a70036 0x43205bc0910e3e)) (q (w 0x158c2ef803701ce 0x2ee42a585530326 0x58201bc07f0106 0x31e0798109018e) (w 0xdac24184a509ad 0xdc2f084970352 0xf9405b80c70a96 0x22b441e81e908ae)))))) (q (q (q (q (q (w 0x1fac308864b0aea 0x17342e785d10afe 0x1fc3e480b50b92 0x1dcc3db88ff0106) (w 0x1f341d987a70dfe 0x1f0c048871f0036 0xd841cc868d076e 0xde00e87750f72)) (q (w 0x1e645ec838d13e9 0x19b40b786af0862 0x115c2298819079e 0x2d600d87cd0f4e) (w 0x185448b86790531 0xb2c16382c31372 0x2d430687e30672 0x1cc01b86d1103e))) (q (q (w 0x1f341d9821903c6 0xd84048871f0036 0xde00e87750f72 0x2de3f185af1819) (w 0xd8404b80b5103d 0x206433687750f72 0xecc01b80b70c1a 0x78c048871f0432)) (q (w 0x2d63d3801b0f9a 0xcdc168847b09ad 0x16ac2e48739045e 0x182c2c2857f03da) (w 0x1f341d981e302c6 0x1f0c048871f0036 0x47c0e740c7803a 0x7d4418831101ea)))) (q (q (q (w 0x163c2aa81a70b8a 0xb341678151058e 0x1edc19c83370596 0xf9434686ff0ee6) (w 0x1f0c30f81e908ae 0x1b4400e87c9018e 0x1e9c3068453016a 0x1f341d980b70c62)) (q (w 0x24438f82190036 0x12067c03703c6 0x207407a80f303de 0x15fc3f58165045a) (w 0x1f2406380cf0b92 0x1a3437f87730f6e 0x1dd43dc83610732 0x115c1f284530c62))) (q (q (w 0xecc01b80b70c1a 0x78c048871f0432 0x1b443d3801b0f9a 0x183422b4005816a) (w 0x1b440438045006f 0x78c37f87730f6e 0x1e241ed871f0766 0x6c3e687a7000a)) (q (w 0x245c44940b58122 0xb2c40f82c702de 0xce419b80730c8a 0x115c30687e3016e) (w 0x1e241ed80b501ba 0x1f341d9801d000a 0x1c7c0f187a70036 0x1142002c2190122))))) (q (q (q (q (w 0x3c4c2401b8136 0x2461ed8872803b 0x106205ac30f16fd 0x194c47a40c7885e) (w 0x39604f818c819f 0xef2073c9e70799 0xc7448840f78bd2 0x4262178744820f)) (q (w 0x1242086c2db0585 0xbdc0b641118376 0x2cc448b82c682a3 0x15ba0c8c101027a) (w 0x190a0e3c5250926 0x2c57d41cf87fe 0x2dc4362400b8022 0x1720e8c6630f46))) (q (q (w 0xe4c02c8969013e 0x7a624d8c0e83c7 0x826108820b05d1 0x83e2488363077d) (w 0x1f0450585231069 0x8b644283be8433 0xa2e09187631035 0x178a153c51b16dd)) (q (w 0x146c3d342ad813a 0x11cc41342d18f42 0xcc0038ade85c7 0x3fc4e542f78b62) (w 0x2af405543118012 0x139a199c8a30362 0xb2c6004357893a 0xdde533891486d7)))) (q (q (q (w 0x1c9c3ad82d70c59 0x1dc43ab875f0eda 0xac4579437b802e 0xb7616e8c1886ff) (w 0x10721cec3e908a9 0x9640a543b38862 0xeee28c8ba28297 0xefe18e831b1499)) (q (w 0xf9e1eb83d30bbd 0x181a1d9c1190765 0x2ce05984570ad6 0x1e1c52e838312d5) (w 0x30ba1f6c66b0f8e 0x18921f9c1bb0a5e 0xb1a09ac1350272 0x87460b43ff87e6))) (q (q (w 0x1076158823d14b6 0xe0c43d820f185d 0x1f1c23087970b92 0x1e1c3a785310672) (w 0x1cc04f8245148e 0x1ed43b88243047a 0xa34165800f0cfa 0xfcc0fe83ff0592)) (q (w 0x30bc513888c841f 0x305c0fb867d08c2 0x189414683ff05b6 0xb241f9820f0526) (w 0xb6c60b420f87e6 0x1440a443ff85aa 0x256c17c816b026a 0x1ed4298897d083a)))))))) (q (q (q (q (q (q (q (w 0x67c10782bb057a 0x189209ac3ff03ee 0x83c0a4c0fd020a 0xffe081820e82d7) (w 0x19ac1c1822d1335 0x22c1b187970f0e 0x12442988073013e 0x1f1c2308c2f111a)) (q (w 0x5ac0fe820f01e2 0x4d44de83ff0d9e 0x48c39b413587e6 0x944115416b8f2e) (w 0x8b642a8a6e841f 0x2ac21f9c1b1161d 0x207c053805900ae 0x66c05382d515fe))) (q (q (w 0xd1c255876a87ff 0x146c002441d8686 0x14940cd84a28877 0x28ec3c54499952a) (w 0x22c485449d8f52 0x7c07682d0894b 0x104463d8c2281db 0x1a5432a8a210a56)) (q (w 0x229c15f828d052a 0x14ac16f44ab8576 0xb7c29580ec85bf 0x2c82076c2950956) (w 0x12ac076826305e2 0x12940be40ed857e 0xa5449142df8052 0x3b445442f1851a)))) (q (q (q (w 0x12ae1308694894b 0x12e61468c2b047a 0xa545fa88950af1 0x1306149818d057e) (w 0x2fb228ec0410ddd 0x21245da45378d2e 0x7cc369454f866e 0x7ce36686c10d9e)) (q (w 0x13022acc25111bd 0x7f425c44c1820a 0x1a543fc817c8973 0x1c5c1dd84a10a6e) (w 0x4c14682950a56 0x130415d88a70972 0xbc21ddc103057e 0x1294446823b03ba))) (q (q (w 0xaec14682950e2e 0x13040fe83bb057e 0x1b2c60186a8894b 0x12e621d8b530f26) (w 0x2d4c61781c70f89 0xbc20e3c2d10876 0xeec15f81dd0922 0xa3415d82950e2e)) (q (w 0x7ee0fd82248a6f 0x127c0e3c1c71875 0xebc29b81fb0d2a 0x2ce41b084110762) (w 0x229c26080130852 0xeec14682bb0e2e 0x89614a852b08c2 0xebe146829318c1))))) (q (q (q (q (w 0x4e41d7806b06c1 0x130411288a70026 0x14640e341398576 0x127c09c8531115e) (w 0xa3415d87170776 0xbc209cc2950a56 0xafc14a813909fa 0x4e629582bb0776)) (q (w 0x4e20e3ca3d0f0d 0x2a9c362413985de 0x2e244428b7a844b 0x297457a87a4875f) (w 0x11541288b348763 0x30bc3d0874b0f8a 0x1fec217843b16a6 0x10ec3e287930f42))) (q (q (w 0xafc04685311426 0x1184076801f0982 0x14ac2528139052a 0xe4c3c945198776) (w 0x1940f2897500ba 0x43c3338b950326 0x20c354830b061a 0x2d419b81611886)) (q (w 0x1f8c2d78589008a 0x94425a84d70c62 0x1b2c3b386f30f56 0x30bc5a9874b0f8a) (w 0x3c417881c30876 0xaec38b84930982 0x40c076801f051a 0x14ac2528139052a)))) (q (q (q (w 0xafc38985190776 0x2d1a05ac2950272 0x12e43d040ed85b6 0x2d1446a41398876) (w 0x1a5416d80ed058e 0x3b605a828d052a 0x1e8c14ac3830de9 0x10bc37e42bb8efa)) (q (w 0x74c4928abe8973 0x144c02082d08983 0x198c3e9839e8a27 0x198c2ab87a2873f) (w 0x7443c645198e5a 0x1df409286a48a6f 0x1cb43c687a30f52 0x40b14125915e))) (q (q (w 0x97c00f40018246 0x15861ef83bc8aaf 0x2e626b837d0171 0xdf616a85151745) (w 0x158e14885150b45 0x147c2d1456585aa 0x15b60f487708ad7 0x7600e80c100b1)) (q (w 0x8dc13484111155 0x19540d88b188ae3 0x23522b9c2c70586 0xabc62b8abb09fe) (w 0xb0c5748a0b0362 0x1b022bac2d9058e 0x8ec03981690c76 0x15de0788287057e)))))) (q (q (q (q (q (w 0x40c296834f0d81 0x142c29d86490b12 0x30542bb8b8315c6 0x1e2c35082fb042e) (w 0x2c4c556833d152a 0xb640cf825d1576 0xd3e394857501e2 0x1e0c5a885150875)) (q (w 0xb640dd81b115c6 0x31ec251450b869e 0x25c415784110a4a 0xb644538263148e) (w 0x15de5c180db0eae 0x29744db852d0ef5 0x5d40b886c10efa 0x149c394878b0662))) (q (q (w 0x15dc19e8bcd189e 0x3c416c834f0a16 0x6c45e3434f8aea 0x2640bc450b949a) (w 0x2c4c10b88b90b0e 0x229c31b85650a16 0x15de16c833d155a 0x2b8c2a082b51529)) (q (w 0x2ab419e8577189e 0xdbc455457785b2 0x15e401480e48af3 0x36c1578499112a) (w 0xb642b88b83157e 0x284c25140e584d2 0x118416c8abf135a 0x8dc28b8afc8933)))) (q (q (q (w 0x229c072849915c6 0x2bf2072c26305b2 0x2e0c57182370a2a 0x98c12e80e512e2) (w 0x229c2ba834f0aee 0xd2c1e640e585b2 0xe841e5434f8692 0x121c4554499879a)) (q (w 0xa7a28ac2d90a4a 0xafc16c88a7099e 0x15de0b987d28aeb 0x15e616c88a7099d) (w 0x1cb43d287d30a6d 0x1c5c0ba81710a5a 0x6640ec85410662 0xcf42bc893d14ea))) (q (q (w 0x7c02082d90aea 0x1fc428a4537857e 0x229c40488828a2b 0x70428a834f05b2) (w 0x145601785370336 0xe7c29bc1030d89 0x104078801f0f4a 0x1b121cfc1a7003e)) (q (w 0x15063d287d31062 0x1cc0d380f102d2 0x10407e86ee8aeb 0xbc28a839f011a) (w 0x23428e439f803e 0x27ca28ac0db0052 0xb6455f81750a4e 0x149426784a28a3b))))) (q (q (q (q (w 0x229c28e819b055e 0x14565c1851505b2 0x1cb417d8bc10f45 0x1040b985148a3b) (w 0x19242af89ce8a2b 0x215c18487070c62 0x1b140b886a50f52 0x1e943d181ed062e)) (q (w 0x10416c872d0cc6 0x2472292c9c7048a 0x149c292422d845a 0xb644e38c2d157e) (w 0x7c1cf851501e2 0x1ea445788dc8a4b 0x1b140b885270a5a 0x7b42de83170c82))) (q (q (w 0x1e943e987a30a3a 0xbec627872d0cc6 0x3c402082d90a4a 0xe7c28a8b83050e) (w 0x14a43d44317803e 0xbac18481190f1a 0x8ac2d3885305ca 0x10435287a303da)) (q (w 0x69c3e98171073f 0xc5c1618287058e 0x1043d2872d05b2 0x315a28ac173003e) (w 0x2b5a28ec1d304de 0x58c03984cf13e6 0x1ea453785c10ab6 0xa1c00f8c57064e)))) (q (q (q (w 0x1b1435281130586 0x210c21d45258e5a 0x6dc0ec83310f42 0x147419e85250332) (w 0x5d428a82c7114e 0x10416c83170586 0x9141cf451d803e 0x5d428e82ab138e)) (q (w 0xb0c14382c7034e 0x10439682d9062e 0xf8c14c439f803e 0x10ec4e387a1185a) (w 0x1e8c46882fb0a5a 0x16b42ad8b750f1a 0x198c3e98079045e 0x1e9428a86c5073e))) (q (q (w 0xb0c0d382870e5a 0x10416c8317058e 0x7b43c24317803e 0x10418b877c873f) (w 0x271a072c0e5003e 0x2e0a18bc32704de 0xb7614882dd0c2a 0x88c1928103188d)) (q (w 0xb6462b8271138e 0xc9414882d0864b 0xb1c06d88031746 0x39402082d91706) (w 0x2e8c26f86e6864b 0xa3c14882af0cf2 0x222226fc2d9057e 0x229c41381030822))))))) (q (q (q (q (q (q (w 0xa7c017856d05b2 0x134c13d84df0586 0x2e8c49e427b85b2 0x9ec4e382ab056a) (w 0x2f7458e427b85b2 0xaae161893d005e 0x2b7429683eb05ed 0x88c2d8897b09ca)) (q (w 0xaac62b848517ba 0xbde16c88a7138e 0x229c17b827114d1 0x7c192827b05b2) (w 0x2d640728c6f01ca 0x1043be427b81ca 0x2ed213dc01f04f6 0xb9c17bcc7d09ea))) (q (q (w 0x1604429887f10c6 0xc96217881b0246 0x139403983cf13e1 0x2c4c11188b90d42) (w 0x1dec2998565149a 0x271c5ac877d15b2 0x9ac16c8aad0c6e 0x30ea242c0e504f6)) (q (w 0xb6455684850a5a 0x1216072827b04d6 0x293457782170035 0x1b0461d856512de) (w 0x1d5c56c8637090a 0x9ac16c8aad138e 0x2d6454880e504f6 0x1216072827b04d6)))) (q (q (q (w 0x2c2c0bc80990795 0xc8416183ff0822 0x2ab443b8bab06fe 0x311a1ffc26b05b2) (w 0x2c4c10b82230b0e 0x21dc56c83ff149a 0x142a1ffc26b05b2 0x2b641ff819b0332)) (q (w 0x39413d848504d6 0xbc213dc52b01cb 0x271c62d8677151e 0x76440b43ff85b2) (w 0xbbc1898b670582 0x76629782d9062a 0x9fc05d80c11105 0x121c47b818884ff))) (q (q (w 0x205c2ba80d905f2 0x9fc0cf826f042a 0xb6416082c3037e 0x3664e38a8f07fe) (w 0x27e4163834d18d9 0xffc06c80b50526 0x1df4297853103b2 0xb6400f80410ebe)) (q (w 0x30ea06cc0e504f6 0xc4c16982dd0ae2 0x6c40dc81bb163a 0x19542b980ed0582) (w 0x9ec16c88a701b2 0x121c30a40d981ca 0x2d605a82c684df 0x39213dc2d91706))))) (q (q (q (q (w 0x2b0414f427f8a5e 0x2c7418982d310ee 0x2ccc161827f0d2e 0x2d6413d8b1101da) (w 0x36407282d9114e 0x3961c683c681b3 0x139a05ac0b50581 0x11c4125427f8942)) (q (w 0xb0642588888497 0x2eba169c251184d 0x2450243158012 0x6e0fc801a878f) (w 0x1342093c437024d 0x77c01c443798c6 0x12160af8c4883bf 0x72005c1a50015))) (q (q (w 0xc640ec401d8026 0x76600382c0834b 0x1da160c507123d 0x148c2b540778416) (w 0xc6623583888417 0xb0206ec0fd01b9 0x98c19942c186de 0xcce21783a884c7)) (q (w 0x1e412787dd02c5 0xea640489f68713 0x241a243c1190d49 0x1302250cc210226) (w 0x2cb2260c19b05b2 0x134616c849f1086 0x130226fc2d9105d 0x149c55f44c189a2)))) (q (q (q (w 0x1f433144f585b2 0x36455d8317003e 0x1f4335450785b2 0x137c29381848a2b) (w 0x13d228ec2d91576 0xa4427e44f584f6 0xb1c5c1819b1792 0x14b421d452585b2)) (q (w 0x271c18984de8abf 0x14bc46943139552 0x137c55d8ad68ad7 0xb644b384c11792) (w 0x6ec29284de8adb 0x144c27a45259576 0xc9c26f84d1003e 0xb645498acd138e))) (q (q (w 0xb645668a930a3a 0x130416c8524864f 0x2daa268c3270ada 0x1b143c68087141e) (w 0x91419181730a52 0x10439680d9064e 0x1e32191c4d1003e 0x2bd42838b4d0a52)) (q (w 0xc8c26f83170f46 0x7c02087a50e5a 0x3641db84c109a2 0xc5e2958327048a) (w 0x2a5c28082bf0829 0x67c0cc88d3127a 0xc8e16c8a75062e 0xb6449e897111a9)))))) (q (q (q (q (q (w 0x17d41984327862e 0x25bc362852f0e5a 0x6d446989c70dde 0xc8c193819b03a6) (w 0x1e843d282d901b2 0x6d618b801f0082 0xc5c0cd852d11a5 0x2abc20a432385b2)) (q (w 0x24f454b82bf05e2 0x29d40da878d0646 0xc5c00f804105b2 0xb1c08289fe836b) (w 0x1d7c16c81b51706 0x28b20dac01f0082 0x18ec35287a30d6e 0x1cb407886c5010e))) (q (q (w 0x9ec1638a29050e 0x1e9416c80d91706 0x7c02087a90ebe 0x9bc20a42f1862e) (w 0xc5c15f829713f2 0x1bbc5a082d91296 0x1040da82f1037e 0x22820dac2d9003e)) (q (w 0x9ec44a89ff15ba 0xb640dd8b431416 0x6141578c6485e3 0xbc418b82d9152a) (w 0x61613d8b83036a 0x2914191ca49138d 0x9ec16c88a715ba 0x6d4178818505ba)))) (q (q (q (w 0xc8e13d8322864f 0x18b2260c25d1505 0x5a44a080ab02ea 0xf6c25a84c10646) (w 0x216436d86250c6a 0xb7419384dd0dde 0x9ec16380db030a 0xb6406c83b71706)) (q (w 0x36e0da82f1062e 0xb0c1bd80fd09b9 0x234c58984ff0a5a 0x271c18982b50a16) (w 0xedc18b88a7046e 0x29d40dc81b101b2 0x6d417882d901b6 0x97445c89c6830b))) (q (q (w 0x36c0d882dd09be 0x6160c281b505e2 0x189431a8b030031 0x9a45a086ef10b2) (w 0x235415a833d048a 0x29d418b818511a6 0x36c0dc82f105b2 0x2abc53a40db836a)) (q (w 0x40c16182c71406 0x1c16c80d9076e 0x48c4b5418581b6 0x6d61db878d126e) (w 0x1b1421d87a30a5a 0x198c39687a115ea 0x61406c83b70f4a 0xbc630189a485bb))))) (q (q (q (q (w 0x2ba2191c0d910f6 0xedc1618a03155e 0x36c00382d901b2 0xcf62bf82f0864f) (w 0x7c19380f11815 0x36403d82dd0082 0x1e5c0b583ec86f7 0xdec06c82dd076e)) (q (w 0xdee1bd87c10abe 0xc9a1f6c55f0ccd 0xfb433089b701e2 0xedc52e837b0cde) (w 0xb74020801f01b2 0x11e45354327862e 0x21ec45681f30d9a 0x1b0c22a86030c0e))) (q (q (w 0xc5c06c83b7154e 0xdee2af86ca83e7 0x61419386cb03e6 0x3641db82dd14ba) (w 0x1cd41c1872a83e7 0x10ec191852d1476 0x1ec399873705ba 0x7cc35c80d90cae)) (q (w 0x3c44ea4185830a 0x10451888d30a82 0x3641db801f0fe2 0x69c06d8007062e) (w 0xb640c280b514ea 0x137c59e817883e7 0x7cc0fe86550362 0xb640c280b501b6)))) (q (q (q (w 0xbe419d831283e7 0x21bc0fe84a50362 0x50416c80b5062e 0x1fc42b541fd81b6) (w 0x2d453a81f303fa 0x61618b82d9030a 0x7c1ff80410349 0x9a418941a5862e)) (q (w 0xb6405a81a50362 0xad442f41a5830a 0x22c4538a750362 0xb6413489c701b6) (w 0x7e419841f3830a 0x5d40f98bcd0476 0xc5c134808b138e 0x7ce0d2818501b6))) (q (q (w 0x5d4362822d0d49 0xb1c0b9828701e2 0x7f639682d91706 0x66c0cc81751435) (w 0x1ea40fe81c1125e 0x6940f9801f0082 0x36c0038317030a 0x69613d81fc830b)) (q (w 0x6940f9c7d316b9 0x7c02087a50f52 0x9ec18b80d9076e 0x9744b884fc834b) (w 0xb1c0d28aad16c6 0x36c00982d91706 0xedc0f940db830a 0x1043d487a501b2))))))))) (q (q (q (q (q (q (q (q (w 0x61406d81bb003e 0x13cc28841a5862e 0x237429d81170886 0x218c4598bc10faa) (w 0x45e184885311b6 0x8c42bb80870d89 0x7b408b85a70456 0x5d435285490f46)) (q (w 0x3640d3872d034a 0x7c02087a90f4a 0xc5c0c280db0376 0x10fc298878c822f) (w 0x1e8c3d480d9010e 0xc5c0dd801f0082 0x69608b818501b6 0x2bd449b807d1389))) (q (q (w 0xedc0b985310cc6 0x1ea42a487a501b2 0x6ec00f80410f46 0x6dc1898245062e) (w 0x7ce08b818501b6 0x5d43138af511bd 0x69411786a50fd6 0x9140f986c5010e)) (q (w 0x1ea408b83130f46 0x6ec00f80410f4a 0x61406d81a7036e 0x36e06c83b7062e) (w 0x1b145c3824514a9 0x36411385b10206 0x3c405a81a71666 0x2d6458880ed0586)))) (q (q (q (w 0x3b616c88a701b6 0x229c13583f310ed 0x45e16c80b501b6 0x45c00f804101d9) (w 0xdfc54882aa81db 0x229c161802f0b62 0xb644e380db16b2 0x1b14210872c805f)) (q (w 0xa1c28c87a302e6 0xbec11380d9005e 0x3b40d38041138e 0xdf42088aec805f) (w 0xb64161829f00c2 0x36c138827709be 0xabc5d182d080c3 0x89c16c806112e2))) (q (q (w 0x36c138827709be 0x25c2017c041005e 0x36c16c827104ee 0x156c5c4853680c3) (w 0x271c17d8bc10b82 0x3c45c1828700c2 0x3b439682d9058e 0x18606c8041005e)) (q (w 0x18455f832d05a1 0xbc06d80ed05b2 0x146c3d0402f8082 0x10401787a280c3) (w 0x1e842b1843a805f 0x36c1358aad0c6e 0x10616c802f003e 0x6244a5829714c9))))) (q (q (q (q (w 0x6c0b382c3022f 0x8f456e875f02d2 0xfd415b89fd042e 0x22e411184e5017a) (w 0x2d64548804109be 0x3641db82d910ee 0x3b4017801f04d6 0x139405e817901b6)) (q (w 0x137c58988b90446 0x21dc5ac8a910082 0x36c017801f04d6 0x2f40bc404185b2) (w 0x2c4c45c822309ca 0xbc00f826b10ee 0x18b205ec0db05b2 0x180c5a088591366))) (q (q (w 0x2d6434281650afe 0x10406d802f003e 0xb0c0788add00e6 0x2eac0bc808b05b2) (w 0x7c43b8b590662 0x36c16c80ed005e 0x98c26f4041817a 0x2b7402081750642)) (q (w 0x7c43b80d9076e 0x2f416c80db005e 0xd841f880c28083 0x5e41018013009e) (w 0x6e45a783210072 0x104120823f1146 0x9ac43b88a7017a 0x36c076802f003e)))) (q (q (q (w 0x2eac5b9404185b2 0x229c11f88b9169e 0x1040b888d710ee 0x3b4017801f04d6) (w 0x2f606d82d916b2 0xfd41ae82b7022d 0x137c11184e513fa 0x26c16182c71756)) (q (w 0x2f456e816902ce 0x1040b9817111ae 0xbc00f826b10ee 0xb6406c83b701da) (w 0x2b6a017c0db16b2 0x1d143a6872312ba 0x2de2020c7530e86 0x16f441e85c908ae))) (q (q (w 0x277c3ca40bd8b82 0x2f043e586690f46 0x1cac127872081b3 0x364396873b0cae) (w 0x14b402087f9017a 0x13941e7828705f6 0x2b5c00f8223043a 0x2f740cc893d033e)) (q (w 0x10bc22c4041805e 0x14b43b6875b1782 0x1043bc875f0e4e 0xbec0cf8ad7003e) (w 0x2f740cc893d050e 0x88c10e84e5079e 0x2f740cc893d05de 0xc7c2938ad68083)))))) (q (q (q (q (q (w 0x2f740cc819f0082 0x6e45ee8a028083 0x2f610e8217047a 0x141405e809f10d1) (w 0x18dc10582bf052e 0x8f40dc84e317ba 0x88c020821708a2 0x2d0448540bd843a)) (q (w 0xeec11e81b901b3 0x14c409c8c3a81b7 0x1cc06d889b0036 0x6641df821708a2) (w 0x2f74020821d0342 0xbbc16140db817a 0xfac05540db81b6 0x11440d0836107e2))) (q (q (w 0x8f40dc822309ca 0x5c020821d042e 0x67c1618299001e 0x298a076c0bd01b6) (w 0x8f40768a2f10ea 0x874020821708a2 0xa6406f894b001e 0x2f416180db033e)) (q (w 0x36400782de81b7 0x8f415f81b9005e 0x10422880bd01b6 0x40c10e8bdd042e) (w 0x7740d9404181b6 0x2fac00f40bd93ca 0x19bc435866081b3 0x1aea06dc6570cb2)))) (q (q (q (w 0x1b0c35c86d310d6 0x1dec091872881db 0x48c20f41178d82 0x5a60e989468273) (w 0xa2a0a6c0510299 0x1e6c39d87cb0706 0x2aa0b8c78b0da6 0x1e6a0b9c009001e)) (q (w 0x1f3c24e8175956a 0xaec3c641798f16 0x7944af41858d8a 0x6961e780468333) (w 0x6ce2c088db160d 0x36e3318a5d01b5 0x19420e9c63d0c3d 0x7ce35d86cf04b2))) (q (q (w 0x2e1436240ed81da 0x85e217878a83fb 0x87636780870f0d 0x223c34c830f0e75) (w 0x12c0a6815c845b 0x85e10b877a829b 0x12aa11dcb090e85 0xf6c626425d84ce)) (q (w 0x24c2131c4db09ae 0x4fc36f42698606 0x239c387426b8286 0x9de128801e84e3) (w 0x9ee3a783db0e81 0x9fa14fc3db0e6d 0xf540fa427f84ce 0xba20fac45308ae))))) (q (q (q (q (w 0x10da155c53f0b86 0x1422157c4e10a86 0x18dc14b8b770a42 0x1b0a15ac407038a) (w 0x1da215dc6cd169a 0xc043a042d18a36 0x94426c42d98d42 0xb7e301845285bb)) (q (w 0x29b2177c52d00e9 0x14bc00243098012 0x20cc1d589128627 0x15f40178744862f) (w 0x1a94362825300f2 0x26cc3e7431f8f4a 0x246c2bf83e90c06 0xc8603c81131842))) (q (q (w 0x1b4c367844d0bc9 0xc860588321167e 0x8bc0b28bcb0acd 0x16bc2c4803f00c6) (w 0x12fc25e80b31236 0x94c2f280790c1a 0x1ac434e86931032 0xc8435685690d22)) (q (w 0x24a201fc0b1063e 0x20fc5e8406387b6 0xc7e02c864e8167 0x236c20c84f7160d) (w 0x1d042d3838310fe 0x1d4c53b82310212 0x7c3a684610a56 0x2f940d3823911e6)))) (q (q (q (w 0x794029818b12ee 0x13ac13a80730e7e 0x1d3a0c5c16d082e 0x1d045ee87450666) (w 0xbec08188f514ee 0xc840dd8c3e8643 0x14c452887530e86 0x75417c82b10a56)) (q (w 0x11843a689770526 0xae40f802b0a5e 0xe0c084814f0e89 0x1d4c298874d0e86) (w 0x294c00f88670a56 0xac084ca790cb2 0x2654084402b903e 0xae081881f0056))) (q (q (w 0xac0c585310e85 0xae081852f0ea2 0x48c14589351235 0x14b4293823a8213) (w 0x1f1418786a88317 0xac629784608477 0x1f120e8c1d10e59 0x1eac3d08733070e)) (q (w 0x14b4230430f8ece 0xb0462f432186e6 0xdcc0df80071292 0x1f643ef42c18642) (w 0x2455543218b42 0x27dc051817c8647 0xc9e0178c631266 0x2b6422b82cb0fc9))))))) (q (q (q (q (q (q (w 0xd843a4879f114e 0xfac1e7802f001a 0x28c4554327864e 0x5f2196c371064e) (w 0xcce1968331805e 0x1eb41b0880901c9 0x4141b88c5f0876 0xccc04982c1001a)) (q (w 0x17441e7899081cb 0x1ed41ca880f13ea 0x100c1d4800706be 0xb2c072810511d6) (w 0x3961998327001a 0x229a049c0931265 0x396199809301ca 0x22ac01a80bf0795))) (q (q (w 0x6e4120810506e2 0x24a01ac327014a 0xd400f80e50f3e 0x14bc19681d08127) (w 0x944004834d0f1a 0x7c19380e50f4a 0x24c08288eb006a 0x414475843b0806)) (q (w 0x7c07282c10f42 0x42435d4035806a 0x1d2449980730146 0x1d0c47583f906e2) (w 0x10ec29784030e46 0xbc160874b0e8a 0xd601a810511d6 0x117a049c00718b1)))) (q (q (q (w 0x98411e40bf84a2 0x172072c1b903ee 0x1641c7806912d2 0x26c00f4059811a) (w 0x203c41f89a480d3 0x74629680048213 0x1682160c097099d 0x149c0024327907e)) (q (w 0x2b6418b8360865b 0x28aa19dc1e90667 0x19ba1b8ca69162e 0x168419c87cf04b2) (w 0x18d41c386de86ff 0x216431285db0b8e 0xec45048662872b 0x287440243a982de))) (q (q (w 0x17a451943bb86de 0xbac47682308797 0x16042c288530b56 0x16541ce43ed82c6) (w 0xaa4430439d84a6 0xf3402d80e687e7 0xf3624d8ba481cf 0x12221ffc1bb1329)) (q (w 0xf06489849b0782 0xae0178a590055 0x8f454281e10329 0x6560dd802f155a) (w 0x20d411a85231559 0x8d6017870908c2 0x101e01785b50e11 0x8d4450800f1396))))) (q (q (q (q (w 0xbcc01787090376 0x307c55e8942846b 0x6ec3a4873f05aa 0x118411a8b43129a) (w 0x158211ac02f0e12 0x284c3a043cb8796 0x97c3a786590796 0x21841548a5104ba)) (q (w 0x1cc12284071416 0x8d4446823d017a 0x20d4088849306c6 0x1c240dd874908c2) (w 0x149c3a940bd805e 0xf2e2968742846b 0x29404f82b50dbd 0x101e0178709017a))) (q (q (w 0x1d0c0a6843f0d35 0x149c29682ef0ea6 0x14bc0088bcd0566 0x5cc0558abd04c2) (w 0xa43a087490d76 0xbc5734029805e 0x9742818194829b 0x78401488610552)) (q (w 0x534203874d0e92 0xbc38481bb017a 0xa4420888608053 0x2da455e82610022) (w 0xa4445802d0156 0x6ec05e814d0e92 0xa601784070e12 0x2d0c556829104b9)))) (q (q (q (w 0x1c243a480290157 0x2622014c02f017a 0x124c11a8ad31176 0x2a14016845b1116) (w 0x8f455e81e50dbe 0x2f43a687090376 0x8d20cac02f0e9e 0x158443d862711be)) (q (w 0x914291888b06c6 0xf7c38480bd0e9a 0x101c3a080290e9e 0x5cc0ca802f0cb2) (w 0x1c240dd80bd029a 0x1d04014874f07be 0x5360178659080e 0x12d44e28c530795))) (q (q (w 0x1d3c3a685270ea6 0x1d3c1ef814d177a 0x1cfc20387410052 0xa60178659017a) (w 0xa141d681db1591 0x9044468215017a 0xbc38481bb0052 0x207c1778176829b)) (q (w 0x15c027835b005e 0x1d2405582b3179a 0x8540a6826714a2 0x6ec0148241111a) (w 0x250c0178709017a 0x5341338a510522 0xa44468241042a 0x2f438481bb0e7e)))))) (q (q (q (q (q (w 0x1ec3a04029805e 0x40c44586bb06de 0x904017816903ba 0x1aea027c1bb00e6) (w 0xd6c081874100f6 0x294414888611286 0x22341208215009e 0x1cfc32c802900e6)) (q (w 0x2f401787090376 0xa4416a8b428053 0x97c1328a51017a 0x13e014802f0e12) (w 0x6f436f82971285 0xa4027823d157a 0x1cfc38481bb017a 0x3f436f4029805e))) (q (q (w 0xcba027c02f020a 0xa1c5a140ab97ba 0x5362178c74817b 0x5ce215842d10c9) (w 0x12820bbca2302d9 0x14ac398407980f2 0x6f61848004832b 0x776091830305cd)) (q (w 0x7861c989c111f5 0x1211ac5150f0d 0x13ac14c423d8806 0xa46148800484bb) (w 0x1214cc4eb08c1 0x13ac29942a98a0a 0xa5e14b80048567 0x2732177c96f0009)))) (q (q (q (w 0x13ac50a430989d6 0xd6e27589ca865f 0x234a1d6c4eb1449 0x13ac61d43cb89d6) (w 0x100e2758af887bf 0x12203c4eb186d 0x13ac13a441f96ee 0x10862758bbe84eb)) (q (w 0x2c8a216c4eb1851 0x1d4002443789d6 0xc46275831080eb 0x120e6c4eb0399) (w 0x13ac38b437d86fa 0xd36275834c8877 0x1221fc4eb0e25 0x71400244438aca))) (q (q (w 0x82e1058004838b 0x1215ac2b50009 0x13ac191418b8316 0x1657280048647) (w 0x83a22cc6b50e6d 0x1cac3cb879503da 0x1c8c4aa874c88b7 0xbba230c7430d76)) (q (w 0x1bbc07c8a0b00c2 0x5b204dc0a10136 0xbbe07c82c901be 0x146c24ec2b50379) (w 0xbbc0dd87a101f2 0x1e8428d81bc85df 0x7dc083890c8943 0x24017872d14c2))))) (q (q (q (q (w 0x26642b0410781f2 0x117444e87a506fe 0x2434291836106c6 0x37c07180d5082a) (w 0x3e400b84a110c2 0x89c42e80a700e6 0xbc3a282cb0cc6 0xb6c16a8015020e)) (q (w 0xbbc04a809b0f3e 0x41e00b83608137 0x285a0fbc0a7099d 0x40400481510066) (w 0x50453941518142 0x1062177c151027a 0x17e41c183bf162a 0x17243c987ad0f8a))) (q (q (w 0xcd428d89c307be 0xfe417c852b05f6 0xb2c0bb82370472 0x265418981b1078e) (w 0x25dc01583ff0526 0x29cc07d816d10ea 0x2f820a8c2ef02a2 0x420a8c15105de)) (q (w 0x21b20bbc26504be 0x21b40c4425f825e 0x12ba132ca7110e2 0x1ccc365838303a6) (w 0xb920e9c51b0f26 0xbbe27c84ed0c7e 0x1574320898b05c9 0xbbc256861f0c96)))) (q (q (q (w 0x14a439987c50606 0x146c017874b0a62 0x74c078842c85cb 0x1c007805717c2) (w 0x7941ef820303fe 0x1064277853883a7 0x14ac3e287a1085e 0x192c2fe864103a6)) (q (w 0x1e4c1c184af0c3a 0xf7c10d851b05ca 0x74e4e184b303ca 0x6ec088841106b5) (w 0x86c0ff800f0532 0xb96208867883cb 0x8ce51582330799 0x1c420f2c1e503a5))) (q (q (w 0x24ac125849b05ca 0x86c0f2852b099a 0x8020f2c1d30532 0x13340e982990466) (w 0x86c0f282030a56 0x1d04093869a83a7 0x18dc22141278e9a 0x9fc12581e586fa)) (q (w 0x7fc46084cd0756 0x86c0e98313065a 0xd7411c894283a7 0xe941e4820305e6) (w 0x23041f589690402 0xd820ffc21b03a6 0x14ac26282030026 0x7fe10d847103fe)))))))) (q (q (q (q (q (w 0xeac29589690405 0x74c0ff8409099a 0x116c00f41d38436 0x69c01781bb0e86) (w 0x2e605c84d883ff 0xcb2100c19b1791 0x148c24542038a36 0xcb414c82030f26)) (q (w 0x221c00f421b8a52 0x86c0ff81bb0fd6 0x1d0c3cb852b0596 0x14a41018793005e) (w 0x1dec4d2878c8437 0x112c2a2851f125a 0xc0405c86a30966 0x2dfc4d882fb05fe))) (q (q (w 0x189c1288681101e 0x1fac00f883d0b92 0xa640ff81bb0b5a 0x1d6c3748791065a) (w 0x1d0c295872b0f2e 0x14a41018793005e 0x8ce20882c683ff 0x1e4c10d81ff0922)) (q (w 0xcb414c85290406 0x5fc04b881e83ff 0x132c54680df1406 0x2dbc164835b0842) (w 0xb6c188810306c2 0x1eb43b4802f0402 0x1484196852b0a36 0x8e61f28b368437)))) (q (q (q (w 0x1f82125c4cb1519 0x130c00f86670702 0x10c412882590f06 0x92c354897f05ae) (w 0xd8410082db16de 0x1da43e086cb0f42 0x80c3d687bf0e66 0x86c295852103fe)) (q (w 0x146c017874a8407 0x80e19682030437 0xcb429582011719 0x148c11942038406) (w 0xa64101848b0922 0x7e45ce4203865a 0xbbe243878c8467 0xbce26283eb09c9))) (q (q (w 0x1bac36d881b0ce9 0x238c3a9431180e6 0x30413e435d845a 0x11b441a82a68183) (w 0x68c0d0819d08de 0x91426a8ada854f 0x11c428d87ad1066 0x674382879f14a2)) (q (w 0x14c43c881a30342 0xdfc16588a686ff 0x157c50e437f8626 0x9b41fa886b0f22) (w 0x138456c83cf048a 0x2944238846f06be 0x6840ce87050f3e 0xdfe1bf87310346))))) (q (q (q (w 0x11bc27080c115b1 0xdfc0d0819d08e2 0x1eb463f848a8183 0x7b456c82450a36) (w 0x11bc236801f0f62 0x6840d1819d14a2 0xfd428d8a1c86ff 0xdfc2708ad904da)) (q (w 0xd7e238846f06be 0x12243c083631339 0x11b428d87ad143a 0x1ec43c883cf08de) (w 0x15143538449055e 0x11cc1af82fb0602 0x674528847108de 0x3043cf81a10346))) (q (q (w 0x3040ca80c1065a 0xabe08283228183 0x12243c0836315d5 0x11b428d87ad143a) (w 0x3043da879f08de 0x30419681ff0f62 0x1e442178ae086bf 0x3043da879f03a2)) (q (w 0x29441af87050606 0x1cc40d081a3033a 0x1ec41b382a70f62 0x118c398835f0e0a) (w 0x68c0ce8a510ec2 0x3043da879f0342 0x6bf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049010348046),(1,3874275668825586860071),(2,91270136619122),(5,8412526041763293757582),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1085463729074856075),(14,932341340536184971),(15,1425454),(16,1022662088029662530512739385375),(18,126455515504777),(20,15502671918),(21,102815008604224),(23,193),(24,13356171399),(26,1695879),(27,28991823952),(29,59848654113911427862478983),(31,76171181784531525582577681),(32,132503836229805),(33,6161505285384316510222),(34,8782530966338704686193726175043598),(35,132506654998701),(39,10134569024),(44,936862535705043083),(47,50180425894265383641185104880162127906),(48,15435980896),(49,508960089509019718),(51,72845455256518530608226440),(52,87420772114478),(58,121510666289266),(59,7383589410300383460056998363914283),(60,18136064221712409658892305),(72,508960089508986894),(73,113811937157255),(77,96217938944096),(85,76171219006802245734318260),(89,13024441754213077753916),(90,12550865062),(91,15975555943513926787086),(92,7464206541237453734074509424951330),(94,127005942472755),(95,4169432588351288385583),(96,16175112384),(99,12765709902292852555850),(103,1035925782508257423),(104,132503030833198),(108,842268247806033966),(109,5111761497233136021715709961043984),(110,126457663045779),(114,1085470326278955143),(115,981898531509198990),(116,29319845736435871566487583),(117,73751411801025943633633427),(118,41875550185329618828039415127968710686),(123,1661872248266997774),(131,15302492307),(132,4169401053257285435439),(133,8523269561547263983754),(134,11946762390),(136,127008761233583),(138,10552519497145680912398),(139,8043708259925788049435),(146,76170370343981563660468271),(147,510089330380865326441701007402),(148,37782879822009044203593745),(149,8892371043767913291805),(154,131953946124400),(156,104576031409769848825667615),(164,131951529902192),(165,111225787599529899735916561),(166,309514329630111447007919161370),(167,3579082724901046837265),(168,12550791327),(169,1022608598670017849016742961166),(170,5111707024242342303580878660919343),(171,11843593371689775751199),(172,62871116281940435107168392),(173,3579082724898160984081),(180,11879653526),(181,8855419042361449373723),(184,623987673857896970607947038734),(185,117269494288334069109948482),(186,1135026961186938955),(187,8412526042863006523531),(188,100954604177818456863768590),(194,65894057939177181408346126),(195,194621209362531),(196,873790146729820294),(197,864753807128240192),(198,873796743799586950),(199,124804368777350),(200,842274296059617415),(201,14905419600110310195234),(202,16980418618),(203,873797843311214726),(204,792676968012324879),(210,132506654711889),(214,1324083581899038726),(215,1324114368224616454),(217,10588913037351588585514),(218,539774199436235684743534075921),(222,1035941174060408946),(224,1035923583082487942),(226,127007485747314),(227,8855365002462174257199),(230,837766849215406195),(231,106692315775975040398090319),(232,1794162),(233,1941675),(235,1135026959979126877),(236,7674777888649368551563),(238,94905288935630121780789279),(239,12416262278),(240,68916852337807881963544715),(241,8080610766818475344011),(242,16174719090),(244,16175128771),(248,17780452848009533727295386665674227718),(249,8855301933380122583070),(250,123323420671525002857275458),(251,1040456872141119647),(253,71333560175304735051579531),(254,927828391099752463),(255,16980508762),(256,139104328925365),(257,16980508838),(260,1414190210337841178),(261,128108272697458),(262,932352336927637648),(263,11142342363015744405542),(265,1734183115005848895502),(267,9298140911124588765262),(268,8855455065113705185382),(269,15435980864),(270,8855364983772758269967),(274,1135026963468754974),(276,129357461045743320324849679),(278,1135009371148263485),(281,932341891634405515),(282,8855364976076176875535),(284,18777373921608059924054163248659177506),(285,9298194926832661831741),(286,14698569842),(293,9335151492319073902749),(301,2271877479334687806636249575604240),(302,837768498751094899),(303,788217356501565579),(305,911200040096040562996972101680),(306,6457112614357624340626),(308,4612172457769041354800),(309,8080538682834816122944),(311,131957033328807),(312,1085495068847743170),(314,119856365101171),(315,95665095450673),(317,8855365002463449587776),(319,132505111224489),(320,1080969475564880016),(321,113812541137055),(325,3357676757270472679438),(328,12148170866),(330,32342123342444148541308942),(331,12013690994),(332,1859699),(333,131955422773451),(334,34458075464564892649193495),(335,8855274878243026100282),(336,1040456872140988555),(338,14020966716625669070901),(339,15369363571),(340,14161436786),(341,37782916774041237999403034),(342,986402681496264843),(343,102266326540403),(344,1859771),(345,138553096355955),(346,13892739186),(347,132505983885488),(349,4421956506829909576182367955173390),(352,1040456872140988561),(360,15436636275),(361,8855274860648692310059),(363,34156102444244244965580829),(364,7600923335263932358715),(366,13577312604387119996975),(367,27649646684),(369,1103514413884367042),(370,15570886837),(374,132506990354608),(375,981870487116668955),(376,226506979418191),(377,1139543210769096880),(379,517286689366230118061172669833153459150879),(388,1040433779175383155),(391,623991299897157260735268003887),(392,5801308951070280309111458366570630),(393,1532018),(394,126456387977363),(395,132506654974128),(396,57491484122092335728539755907505143818),(399,936862532618076299),(400,37782289463144991978414102),(401,837765748025778291),(402,309519770017737200168606097422),(403,1589839392301080632),(404,508963939007455249),(406,2072690),(407,69520097600345405832347763),(408,1294480),(409,132506654884016),(413,16175128752),(414,157787502682191),(422,119860928594035),(423,13893132430),(427,1085494517749383337),(428,72846303590546747498700859),(429,837760800223543411),(430,9298023806543120015419),(431,15369502906),(437,55916988558237004380774447),(438,252561531298705554139634548742),(440,8892371100398333034664),(441,127008761307271),(443,65894058065310954847199246),(445,126458535329822),(446,132506654777458),(450,1085495067303846033),(451,2535581007247792759327058047754287),(452,2398346971400487780369),(453,12175328519691929477130),(458,5111761489372904341708804844904495),(459,119860593516682),(462,34155733486820580630077454),(463,927784408151613483),(465,1040453024588890319),(468,39881018443638215874587330570799816763),(470,69520097600345405832421491),(471,2914918868504595914774),(472,131955220938833),(473,12765583798203610259485),(477,1040445326396342374),(480,8892371099300633378959),(481,66499000698578620929720463),(482,13960339651),(483,126458535723155),(485,76171182108806100037197939),(495,126457662562382),(497,1040451924338589843),(499,123314603015258981840576578),(502,45336895163041566089756686),(505,1040433230896291990),(507,309519165923766794971609792538),(512,1522279351851835410),(513,837770697506103411),(515,69521019991605481246343283),(526,24294293571),(527,12349235314),(528,950361787097858163),(529,4169401053257889341471),(534,69521278336081311319507059),(539,1040455771220156531),(541,1135034661795692659),(543,127007485902963),(545,15168086130),(546,1634868793652772943),(550,1080950780377014302),(551,95662813470735),(552,1085463729074946190),(556,8855301948774091194429),(558,9334975834338937225364),(559,508963939007725616),(560,777492238212775290627544203311),(578,86446239810705904330072086),(588,113813212414094),(590,126453904728178),(593,131957033582760),(595,7708172341677700124820318760296474),(604,37782879903088132489469969),(605,11946483758),(609,3579082731498116702239),(614,138554573168812),(615,127008895525006),(622,873799492578656390),(628,1441220604597829685),(645,8412553066110105542828),(648,526983834202693650),(670,856727050778152074437991194683),(675,14351864145614343323654),(677,14499438098204019736582),(678,8892168412026620747834),(679,37783211944481458322112560),(680,14942159955973048975366),(681,15089733908562725388294),(682,15089887040847405711394),(683,97318390079534),(684,111225787599529898595065903),(685,3514655),(686,3547451),(687,1794151),(695,37783101309060161311834191),(703,3383583),(708,3547423),(710,14647165183078376472610),(712,26307608678),(713,3186983),(718,3350823),(719,3219811),(720,1441220604597854264),(722,2398346971951317467174),(725,3481903),(727,3547439),(728,1085495614979235974),(729,34458075442046894512341010),(732,584376614251204040031361687691),(734,3383611),(735,1950091627960090666),(739,80273610948675),(745,4169432579004432842799),(746,14647165200672710262850),(747,1080959577744744497),(748,14942313105852063088706),(749,80273610948709),(750,711649014735487006),(751,15052993570294320398402),(758,3481935),(759,24181431311148993462222862),(761,8855419053355559501905),(764,3383643),(765,3394610782212584628246),(766,3514715),(767,940906973449711062665287909435),(768,1035908187906162790),(772,3023201),(773,1771099123350428139534),(776,3383655),(778,131957033582759),(780,235859270705244),(781,2973999),(786,1080944184179867760),(788,986375739971518560),(789,508966138500882511),(793,1080969473349263407),(794,80273610948714),(795,1884387),(796,264946977058590268120166260767),(801,109412398870107956041179215),(803,86446239594483646340751407),(805,3383659),(806,27808651491859996669722653),(807,932332544376094859),(818,810742502202146832),(824,37783101309056311880015901),(826,932341339932188702),(828,15570739350),(847,1441187618846343197),(858,8855301932278463569979),(859,37783101309046414865981457),(874,1945599024791339022),(877,837749804301860922),(879,864771402066083904),(880,37783101309053562094321711),(881,4169450593402942357552),(885,981864992377716826),(887,80273610948704),(890,2951834876848101343246),(892,2914918868503522131982),(896,132506655146191),(898,1135006073687965820),(904,132506655146182),(906,4612122917623384465456),(908,1085481872426139821),(909,12765583798204147130397),(945,1292583126337929242),(946,123617277192009961460531234),(1003,12322934001327489499206),(1005,15791088502777636675610),(1007,1288079525166702614),(1008,932357836364963985),(1009,3547457),(1011,157784281120816),(1012,837722313356206107),(1013,3383599),(1014,8486484160886587252763),(1015,309519165554827392302383767566),(1017,13024076891721203933210),(1019,1558330689396105298),(1020,132504171683985),(1021,8855473062466563088465),(1022,8855148803293056737310),(1024,436893146400636950),(1027,34156139369243293977493518),(1028,1026935627898699921),(1029,1026934528118636683),(1030,11843372707404541820988),(1031,1441214007528063023),(1032,8855419025868775497821),(1033,2482463),(1034,64475265903537215234865257121279500322),(1036,193521630584849),(1037,1288079525166702606),(1038,11142315338119512449038),(1039,10671571086),(1041,132506722082992),(1042,1368201),(1043,1085492868549304514),(1044,166578092195854),(1045,2398346977998698528794),(1046,4169256925423617753102),(1048,1771099121151404851214),(1049,132506990731440),(1050,127558852821167),(1051,2398346971950243561486),(1052,3121505),(1053,100954160811876113608917006),(1054,3514721),(1056,176478126571600),(1058,31738103154494604124217358),(1059,157786428899408),(1062,436899745752383536),(1063,282282671486287056044932063263),(1064,2842939),(1065,3416379),(1067,138554572120160),(1068,1134987379708313724),(1069,127007553347786),(1072,127005539819670),(1073,3416445),(1074,14315123807345938333762),(1076,82473171107974),(1077,37782510941179012280967216),(1080,1597590),(1082,932341340804694166),(1084,2398346971951317434382),(1085,3383631),(1086,7158178969948368552070),(1087,3416411),(1088,1135035207524417638),(1094,127005338452110),(1096,8486340029205837258813),(1101,932347939015483531),(1103,2170465435547780508135207559380998),(1104,837765749099577482),(1106,8486340030308973068315),(1110,3481969),(1111,138553096110173),(1115,2398328957552807952398),(1118,34156139382775536758947882),(1119,4612208495362153349176),(1121,69821923118746315442839578),(1122,2089335797133173826439968242941962),(1123,4612172457219889520669),(1124,11142315338119445266446),(1125,2398346971951317467150),(1126,37783101295536166142435376),(1127,1080943079768596527),(1132,96218677321870),(1133,3416427),(1134,14020088508102268911676),(1135,13577366650333239574576),(1136,127007486197902),(1138,14094229639),(1140,1085481872426131629),(1143,12322785372643577421855),(1144,7084387452663326171179),(1146,1035925782508257414),(1148,13577312604388663763017),(1149,8117553796212875042955),(1150,19261038684),(1152,12322861933837510909966),(1153,981871585487577118),(1154,2213875024314985824270),(1155,1292566082363932698),(1158,7084337941660902310038),(1159,13356005721448725102666),(1165,436893146400636942),(1167,127007687565462),(1168,14020088505352482938909),(1171,436899747497394202),(1172,436893149622255686),(1174,127558852821199),(1179,981897975645864011),(1180,1585329197751697487),(1181,34156139337732942140547119),(1183,190771777732688),(1186,123615100291544634567647238),(1189,14161477779),(1191,15503999145),(1192,436899747497394250),(1193,117269494144196338226946082),(1194,94904624852840169098043423),(1195,932325396946477086),(1196,157240296464398),(1201,1288072926217846801),(1202,72846303590546747498700860),(1205,2951834876848101343249),(1206,981886983818403975),(1209,4611978784841981575194),(1210,122407096840658888262115334),(1211,12550865043),(1212,111527207249060129654824974),(1215,3579078213603831447581),(1216,2398346976348290105366),(1217,34156139369251542462447686),(1219,55613945302461322262609951),(1220,13577366650333239771216),(1222,14094033031),(1223,7383693401798483610300883088785451),(1225,21542740048),(1226,102815478497427),(1227,127558852821031),(1228,2744641),(1231,15503999111),(1232,123616834470152191827386402),(1233,28790497372),(1234,193521630584911),(1235,436899197137412125),(1236,563013731606036540),(1238,16980443317),(1239,1135009369000632363),(1240,1441187618846318617),(1241,193522435891229),(1242,34458075464564892649193490),(1243,37782510941179011878084630),(1244,101165741334675),(1245,127558852821063),(1248,1026942225773772957),(1249,15435980906),(1256,122105197422654854925770786),(1257,11946811527),(1259,1441220604597854256),(1261,132506654990541),(1264,932356186829086859),(1265,34458075581661781965504552),(1268,436893149622255630),(1271,94905289007702009469853725),(1277,1657454962584191024),(1280,837765749099683982),(1281,1035943376841785478),(1284,37783101309046965024546833),(1285,127005942472854),(1286,7158124910807975280774),(1287,52780517941291),(1288,120402966077483),(1289,127008761307302),(1291,108864201736338),(1292,309519165923789295375412863002),(1295,936862535705018507),(1297,1035943376841785487),(1301,132506655146150),(1304,927828394320977935),(1306,1012672734756945604285812719641),(1308,8855274911783164182555),(1309,12322934001327489499150),(1311,7600923336362504347663),(1318,8412526042313250930856),(1319,810742502202261534),(1320,864790096045736000),(1321,7084337941660231131200),(1332,1026919682631073959),(1333,12322906976431257542726),(1336,96217939001479),(1337,87420973432966),(1339,127008761307321),(1340,87420973490319),(1342,109412078534791),(1343,510083890325488161882828259462),(1347,1044962120163614886),(1349,8892141388779454971934),(1352,138554639777961),(1356,1139543208419901470),(1359,12765628834750780792858),(1360,126454441336862),(1361,1085492868549197969),(1362,13355929156955920621615),(1363,9298140884736309698590),(1369,8080547694432385982598),(1372,127005942480942),(1374,96768768655499),(1383,9298086833846011830353),(1384,8892267494516890919078),(1386,1035941174060302419),(1389,193522435891291),(1399,7158165459148681134218),(1400,7158124917955404873866),(1408,87421510377614),(1410,1597599),(1411,13355924648408021327914),(1414,62871780364736984255660168),(1420,1026923531391565992),(1426,37783101309056312685486140),(1427,1012654900665982928595003260938),(1428,1085463728873414798),(1429,842272647530389658),(1438,842272647530389643),(1444,12349513875),(1445,127005942472863),(1446,264946674421302480245042307086),(1448,927840490828922958),(1450,101167217819795),(1451,126458467868762),(1453,32342160285471893740576790),(1455,126456320385082),(1456,96218407903275),(1460,132502896582795),(1461,27505239328232134907518990),(1462,864778550166159376),(1463,1035926881885814886),(1469,12322780866295170981919),(1471,1441214007528095791),(1472,197919140020263),(1476,1288072927291629590),(1478,837770697841623155),(1480,193521630584905),(1483,5276061572045281288234),(1484,842269899086766219),(1485,12987070839973862924305),(1486,932341891634380939),(1487,1085487920612253835),(1488,117570471193471488694116358),(1494,747778050492341194612722188326),(1496,37782289463144991978414094),(1497,563013731606028348),(1498,14020088509750865256508),(1499,1360184397399375886),(1500,122406174417886809864421391),(1504,11585037196439035723823),(1505,6368958896100940945220405467365416),(1506,7637740263871517638790),(1511,10551947481162623344671),(1512,11806956645348247347260),(1514,37782510941167466200686609),(1515,96768164479022),(1516,120407194820742),(1518,132506654843053),(1520,96217939001483),(1521,1002758937318736161087940681743),(1522,12550717587),(1523,132505044066449),(1527,96218610016398),(1528,8892357563211104788625),(1529,2914878330610391531537),(1531,7600923328665922953231),(1532,8043645193034236928064),(1534,121510062309520),(1535,9298239962829606625341),(1538,309514329630133965006056054801),(1540,8043708243427744768027),(1544,4169401053256077271062),(1545,32342123274879160088256529),(1546,1080977168656080974),(1547,1080962878159519856),(1549,1085463728873414795),(1550,9298140900131283918875),(1551,1026919682966642856),(1554,131956831314032),(1555,1080966172666880043),(1560,7600896314764337471503),(1561,1288112510515535901),(1564,12987588811659330584673),(1566,126456723038272),(1568,8892357578056055439554),(1570,9298239962829606887517),(1576,114857251103380087652335676),(1578,32342160285471891861487630),(1584,66497856865310574325678220),(1587,13577312604388730609711),(1588,4462672394016633341968360865579150),(1589,1085481873164558512),(1593,16107798640),(1596,8855301943827094438029),(1598,12765561280206010277919),(1600,12802715962836689313818),(1601,12802333154119516373015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b42ac81950f79 0xf6c3d889a50c0e 0x146c3d6892d0f02 0x1e7c237846d0626) (w 0x674528835f05c2 0x3043da81a10346 0xa9c18940c1803e 0x306017835f0182)) (q (w 0x656060880b1881 0x146c39981ed1385 0x1f7c0918762833b 0x196401f87228343) (w 0xd741168722807f 0x1c8c33887528347 0x1a6c3a2874d0e9e 0x237c3048b9a845b))) (q (q (w 0x3041b042a787d2 0x56060801486bb 0x2702008c0c10021 0x304267435f8182) (w 0xd9e060882686c3 0x2c621bfc0c11499 0x3042dc43ab8182 0xa8606082a0877f)) (q (w 0x2a8a1e6c0c117e1 0x30400543e98182 0xffe0608c1e8017 0x142a204c0c11011) (w 0x30453444498182 0x9c606082708897 0xb021b8c0c106e1 0x3040f042c18182)))) (q (q (q (w 0x41e060810683c3 0x5da0fbc0c103ed 0x1d9419a40c18182 0x116e295872482ef) (w 0x243c3bb84b103da 0xd1c1a185a711b6 0x118c40e845a88c7 0x135c23d800288b7)) (q (w 0x12d4487864b0c4e 0x118c117845b0eee 0xd441a983470686 0x276c1ae435186aa) (w 0xd141a180c686a7 0xd163018ada818f 0xcb43bb80c70bf2 0x31e3ae81d10eb2))) (q (q (w 0x5bc32d83dd1251 0x23921aac3430682 0xd6c2e3845b869a 0x4cc098812f025a) (w 0x1dba231c103018e 0x1d9c08389db1032 0x93c05b860d0a36 0x274051870b0b8e)) (q (w 0x1cf41aa8755014e 0x207c03980c7005e 0x40c231816f0cb6 0xd0403141078eba) (w 0xae421d40638686 0x1dbc24d852b150e 0x31c19f828d00c6 0x2b405d8316851b))))) (q (q (q (q (w 0x37c40f890d06ba 0x126c33c825d001e 0x40c083802f067e 0x2f4205dc0c70612) (w 0x2ec3b787d71332 0x1d5414687250602 0x1d9c19f83430682 0x1cf4083869d0a36)) (q (w 0x2ee063875d005e 0x247c15080e30b8d 0x146c3b380bb006a 0x22da05dc103018e) (w 0x1c2c039865b049e 0x1cf443083610582 0x69c16182cb005e 0x1d9a071c1030592))) (q (q (w 0x31c071828d8a36 0xc5e28d80c681c7 0x1dbc295812b0eed 0x18e017873d00c6) (w 0x1f5c1dc81a50edd 0x1c9434f85c910f6 0x1d9c16a844b00c6 0x7540718755062e)) (q (w 0x2ec16182c90596 0x1a741a183410206 0x1d74017873d020e 0x2ee14680c680c7) (w 0xbc39e825106a1 0x38c380876e81c7 0x2ec3b5836100e6 0x20ca083c0c70532)))) (q (q (q (w 0x28ac25981a7176e 0x16bc46d876f083a 0x21c2f885eb01c6 0xa64083875516f6) (w 0x31c1a183410ed6 0x18e05d80630d7a 0x189c2588b6109b5 0xf6c2f5887b11b6)) (q (w 0xdbc3b787550fae 0xd1c1a183411456 0x124c08881bb0eba 0x1c2c0638299106a) (w 0x18e3b580bb00c6 0x206040812102c5 0x2ee03180f3164d 0x53a063c32d0ea5))) (q (q (w 0xfa427240e3885e 0x7b409380c6820f 0xb6c21d40c7876e 0x1241b64127893e) (w 0x246c064802306f2 0x21c2118c110122 0x58a024c06307b6 0x23c0b6412b8fce)) (q (w 0x6964838160811f 0x692076c7fd01d9 0x3f41f141d58246 0x240b78a7e851b) (w 0xc5e07c812d001e 0x18c0b28be302c1 0xd0623a83ba867f 0x7a1a1cb551719)))))) (q (q (q (q (q (w 0x72c0f8434790c2 0x1a7c19b89b105d2 0x7c603187e30aba 0x31121a8c55f0f81) (w 0x18341aac4530a52 0xbc3a7845903e2 0x1ecc37d80c501ea 0x1ab40a38737021e)) (q (w 0x51e09f86cf026e 0x5842bf860306a9 0x4dc08787c7028e 0x1a2c3d2813f0d9e) (w 0x309c04383ec828f 0x1e1c14c8219003e 0x7442028149123e 0x7c623a8737001e))) (q (q (w 0xcdc19a81cb1785 0x232a1aac7e30aba 0x30c6138087048a 0xe400f80af0762) (w 0xe8421b82191252 0x109c14c8381074e 0x1e943c383630606 0x247c20a87cf06be)) (q (w 0x5243a7852906ba 0x28e40e8802f080a 0x5c004873703e2 0xd4423a8147001e) (w 0x13c42df40af82be 0x31144d989a90c1a 0x7c18b8c270d5a 0x247c10c83030f4a)))) (q (q (q (w 0x101414c87cf0e9e 0x7440ff802f0206 0x11d420b80af0d9e 0x2be298873706a2) (w 0x1682002c1bb0009 0x2b6a0a3c42f1082 0x7dc6124149907a 0x10e165804283e3)) (q (w 0x252c21085d700e6 0x309448f82c106c2 0xbc3a781f1003e 0x7c607d82b505c2) (w 0x7de07c80050379 0xd74290824b0f9d 0xb5416d8147182e 0x7dc6128b4b0596))) (q (q (w 0x2bc3cb8017062e 0xec43d2802f0e9e 0x1e920f8c1f102de 0x11643ed883d1872) (w 0xb8401780f90e9e 0x1e5c0f886ad0232 0x14ac5ff4119815e 0x30e20f8c1190e6e)) (q (w 0x7c419a85d1107a 0x69c45b863302de 0x25dc5f2802b0596 0x5b400f8073005e) (w 0x2bc00480fb02a2 0x1e9408c8737027a 0xc0c189873681f7 0x7a08cc02f0e9e))))) (q (q (q (q (w 0x263c58341f18712 0x20405d41f78706 0x3f40de421982c2 0x46608c87ce8497) (w 0x102c2ae851105cd 0x2b6c5d989270c1a 0xcb43e78119085e 0x1e5c06283130e6e)) (q (w 0x227a062c7a5015e 0x18c2a8411980c6 0xb8603185528583 0x17621a8c0630ba9) (w 0x18c432436d80c6 0xe0603185de86f3 0x152a1d0c0630a8d 0x18c4ba43a780c6))) (q (q (w 0xeee03189448773 0xe1a1f6c0631189 0x18c5dc438780c6 0x10760318ba08817) (w 0x82022c0630089 0x18c1f3402180c6 0x8e6031823887cf 0x5ca0fac06303e9)) (q (w 0x27c312406380c6 0x108e1a6891e82e7 0x1cdc39d86e10e69 0xe243a644378e46) (w 0x65222cc6cd0cd2 0x78a0cac01306de 0xd741b3840700d6 0x4c00381e1081e)))) (q (q (q (w 0x27c0f8406b83a2 0xab41e486cb114a 0xc0c03583670726 0x1ccc3a586670f8a) (w 0x74401780130a36 0x1ae2988195173e 0x65641588e10339 0xbc1c986bb0d72)) (q (w 0x50c028810f03a2 0xe240ca86568287 0x14408781d10726 0x65601786330286) (w 0x1a6c03c81ed0e99 0x50c0ca87230cb2 0xbc0d1806b0c66 0x199c50487c480f3))) (q (q (w 0x2d7c612851b1386 0x22340f183cf187a 0x1ac0e88079003e 0x1340288057005e) (w 0x4c3f0835c80f3 0x9444b941438726 0x30940ce87330f8a 0x43c1c9851b11c2)) (q (w 0x7c03581d100a2 0x1d2a03cc0790286 0x1e40a1c51b11c2 0x14401781d10726) (w 0x6740d3843e80f3 0xfc0e888791196 0x27404f801f0c66 0x68c0358073011a))))))) (q (q (q (q (q (q (w 0x22941c4403f805e 0x238440f86670d96 0xbc0d181430a36 0x7e41428abc8287) (w 0xbc44681bb129e 0xbc0e68284832b 0x112430a82e4833b 0x6760fc819d157a)) (q (w 0x17446c8c791739 0xe4c4f08195033a 0x1760e88299005e 0xe4c02e8143003d) (w 0x1e401f806b03a2 0x1ae20483c880bb 0x174009803f0726 0x278420681e0807f))) (q (q (w 0x17601f83930026 0x101a03cc01303c1 0x7440038079081e 0x23404e817c80f3) (w 0xfc02e807911c2 0x14a4298802f0726 0x1a94490872c807f 0x228202ec8570f52)) (q (w 0x6e41548007131a 0x8f40b8407993a6 0x307437c414387f2 0x1f44f4417182ea) (w 0x5bc3378acf02ea 0x21c0a141958f16 0x269c35881950da6 0x8f400f87a90f36)))) (q (q (q (w 0x105439d807907f2 0xd43c581050626 0xf3c49487a88287 0x208c382822109c2) (w 0x74433c82db02ea 0xd743c581050062 0x6561b18779006a 0x50c0ca85230061)) (q (w 0x1c1413082ec8063 0xd720a1c2d505b6 0x1c143bc81430992 0xfd438c414385b6) (w 0x306c11983bf0992 0x7e4130804108a2 0x107c26e8b690022 0x1de401881e50286))) (q (q (w 0x25e442284da8063 0x50409781a28083 0x72c10389b48287 0x67607c849c832b) (w 0x7c12880870089 0xc1c104853e8397 0x786478874c839b 0x78e21788471035)) (q (w 0x282a0f8c55f0c01 0xf94031420787e6 0x88613c83568413 0xef211ec0f30581) (w 0x1c8a130c83b0be6 0x105213cc7430246 0x228400f4285869a 0x90c0ed83fe8553))))) (q (q (q (q (w 0x4dc21341db8482 0x31c3a64137880a 0x90e438835c8483 0x7a04cc099003d) (w 0x7f40c242ad84da 0x30c028815c830b 0x1c007803901de 0xbb61dc89d080a3)) (q (w 0x2b6a072c0e5003d 0xe5400f4327864e 0xd5e24980be869b 0x1e321c4c27f003d) (w 0x25cc3d443938fd2 0x2bc31243bd8726 0x60c0c08230877f 0x60e0ed8a0a8303))) (q (q (w 0xfce3a18bcf0e81 0xb4e11882d3045d 0x60e0dd82070305 0x2f2103c0f11185) (w 0x214c19081dd0596 0xc0c10387df0b02 0x20f411440bd8246 0x8a60c48a12840f)) (q (w 0x8361e283ef0419 0x63c04f80e71119 0xdbc0e280930222 0xf16039891a81cf) (w 0x60a1ffc08d0c49 0x213c37a801f00e6 0x101609184750706 0xdb2206c183003d)))) (q (q (q (w 0x1e2a1b6c1930856 0x3c40c1441f865a 0x2940b9418380e6 0xb342aa81f4814b) (w 0x6bc4e8887882e7 0x7d2228c2cf059a 0x11442d085d1107a 0x2ec1d382c10b32)) (q (w 0xf121d3c30301ea 0x104c21043c5879e 0x180c0b985a08827 0x16c45044518b92) (w 0x23f4619405b911a 0xc0c08984411186 0x284c14681888227 0x1372146c373007e))) (q (q (w 0x186c46443438686 0xc8e191801e86e7 0x772231c4310c99 0x16f42fc886305ee) (w 0xbde18185c90b96 0x76a11ec0f50479 0x6e44e982c70522 0x21c02041db820a)) (q (w 0x76c00f404184a2 0x100417085f683b7 0x24e049801e8523 0x16844eb80cb0329) (w 0x214c2e481dd05d2 0x48c18185810afe 0xb8647e8162832b 0xdc2200c15f02f9)))))) (q (q (q (q (q (w 0x126c0238221135a 0x5c2236c1e907d2 0x21e20b8c78b010e 0x11b4159446f8606) (w 0xdf41b844718802 0x100423880470442 0x68c4b281248443 0xfa4110437d915e)) (q (w 0x112110c1e90802 0x20d20c0c5af0302 0x13ec4aa44018532 0xe0c2c0828b10a6) (w 0x1cdc3e3821d179e 0x1da145c15f0f0e 0x80a238c58d0c42 0x11c405c42038376))) (q (q (w 0x17240f382cf059a 0x15fc305812b115a 0x206c1e982510b0a 0x1e341c987a50d06) (w 0x1cb4376879d0efa 0xa2c2f9447183fa 0xe8403184528517 0x15fc41e87df01e6)) (q (w 0x17242e8807f0106 0x1b9408b867f0256 0x944407877f0e52 0x18e0af83db07ca) (w 0x20ac42681e706d9 0xfec21589268257 0x4ac17f85550702 0x19fc03182cf059a)))) (q (q (q (w 0x1dfc39486e5022e 0xf6c1f083e504a2 0x11c42f9828b02be 0x11d40af8203003e) (w 0xe4c0c240638442 0x5ac10e891a822f 0x188c03b412b82be 0x1b9433f80bb00be)) (q (w 0x604618808700fe 0xb7423382a30422 0x94405f880f16fe 0x21c41ae83990256) (w 0x1624456848501e2 0x183430387e30b5e 0x7c08b815f08ae 0x18c23a815f0406))) (q (q (w 0x113c19240638442 0x1f3c39b8303017a 0xbdc5e8407787b6 0x1ca43c582170606) (w 0x1dc05fc7870eae 0x55c5e840778be6 0x1ea43d28303017a 0x1cb43af877d0f1a)) (q (w 0x124c4c48734822f 0x22b40e584010257 0x10bc22a860d0c0e 0x1b64395873b0e6e) (w 0x2f422741578e5e 0x1e5c3e7818583c6 0x20040c1891a8397 0xcf45e741838246))))) (q (q (q (q (w 0x5920c1c183003e 0x47c1dd80bb010a 0xc0c4c98bd083c7 0x60c3ad879b03cf) (w 0x1dea0abc1570396 0x45c03b8157017e 0x1ca2031c22100c6 0x213c3e34077853e)) (q (w 0x1e1c3e780bd003e 0xe1c3c240bf88ea 0x1dfc3c580bd003e 0x17cc03b80bf07b6) (w 0x192c321873482af 0x11542cf8603030e 0x1ca439b842f0b22 0x20020c1c4750e76))) (q (q (w 0x1f2a0c3c12301e2 0x6160c38405030a 0x2f605e827710d5 0x2fc05e81850f15) (w 0x79c3cb40bd8306 0x2f4395875b0f36 0x18c196811702ae 0x20e42ff40638442)) (q (w 0xe0c26140bd88aa 0x4e427b81f6817f 0x1a1a08bc87f11b6 0x188408b85810432) (w 0x2fc21583510702 0x146c4e187ab0de6 0xf441ea812309a6 0x145c1958544817f)))) (q (q (q (w 0x2fbc594837f03a6 0x1aa43fc801f04da 0x10c43338073010e 0x3a44b586f50852) (w 0x146c4e187690706 0x2d7c1ef80bf0246 0xb545a440bf8a6a 0x2fe05f82b281d3)) (q (w 0x45e13f87f906fd 0x172441883a11029 0x15fc240836910c6 0x55e24283af0b02) (w 0x288c20a802702b1 0x1b41fc815d1406 0x6f41ae895101de 0x48408e815701e2))) (q (q (w 0x30c41bb8c55021e 0x15341c18117003e 0xf7432b81e50e6a 0x1b643978727079e) (w 0x1cec21787290e66 0x9e0af832d00ea 0x1140b1836905d9 0x1cbc0af8c3111de)) (q (w 0x4762c487290db2 0x195c1f4826d022d 0x7c0f287350972 0x21ec43182a5023a) (w 0x183430186050fc6 0x1ccc393802708aa 0xcb439d842f0e52 0x2f3c23e81b2804f)))))))) (q (q (q (q (q (q (q (w 0xc400f89af02e2 0xcb43e2878b0f96 0x199432e88e8823b 0xafc105412184fe) (w 0x45c2738ad110e2 0x45e0f2812104da 0x180c16781cd02e5 0x1ebc344885310c6)) (q (w 0x31542c0857f0dee 0x7c0438bcf1762 0x10bc091815b022e 0x9fc4748b508243) (w 0x5242e041578eae 0x7b40acc2e90293 0x4843c28157003e 0x4860f283030246))) (q (q (w 0x11540abc0f10fe5 0x18dc09083cf136e 0x48c08e8303085e 0x9e03180bf004e) (w 0x2fe013806316ad 0x4761e783dd022d 0x1984090c3e9022d 0x2c40be41718eb6)) (q (w 0x5c60af81710163 0x1ba40c1c1730d01 0xeec0fa41858f1e 0x1fac0b188c90356) (w 0x6142d085c90afe 0x92412383550c1a 0x7c04381ed1196 0x1e3c374879302e2)))) (q (q (q (w 0xcb43cd83030ef6 0x2fc3ca86370e56 0x3092013c02700c6 0x2fe5e7857f05e2) (w 0xf6c49c8157136d 0x4e40788ad482af 0xbc42bf85f90fbe 0x2d7c61289c302e3)) (q (w 0xf7a0c2c2af07be 0x2d7c0c2801f017e 0x18c5ab802700c6 0x115423b81ce817f) (w 0xcb439d842f0ade 0x1ca439b80770e6a 0x1e40b841858e66 0x2d6a0b8c7cb0f9e))) (q (q (w 0x57c3e3853d1906 0xc0c21781570246 0x614091832d02e2 0x120442787be82af) (w 0x16ac2f682d31076 0x7c5e780870b0a 0x7720abc18502ae 0x15742d087df053a)) (q (w 0x95c12a87e30b12 0x305446e82690c92 0x1dfc3c582170606 0x55c19687850f0e) (w 0x2fc0138063030a 0x1844254848282af 0x260c318862706aa 0x12541b288f9035a))))) (q (q (q (q (w 0x107416083790b36 0x1b8c12a82570082 0x242020c11b023e 0x60a08dc08506d2) (w 0x5844c0857f0c06 0x5c6181878f0dd2 0x1f6c0c1c83d1349 0x46c020817101e2)) (q (w 0x10e4371825704aa 0xc0c05e84b5087a 0x1e5c395832d0f36 0x1ba43c785f30ef6) (w 0x2fc0ab87950f26 0x6d2013c063004e 0x155412d838107b2 0x10d421981eb130e))) (q (q (w 0x69416582cd059e 0x1e74376832116b6 0x198a020c3030f1a 0x1040ca89630242) (w 0x1d7c39682270d06 0x1e8c1c9878d0f3a 0x6540ea404189a6 0x10400f864703da)) (q (w 0x57c19687a90606 0x1e343be879d0e5a 0x278a020c7a30c6e 0x214c4c381dd04ae) (w 0x6842c082cb03d6 0xc0c3ef8321034a 0x4e40668290817b 0x206c04085fd010a)))) (q (q (q (w 0x2f407881950fb6 0x1ea418183f70866 0x1df43ce86ed065a 0x1043d289370f1a) (w 0x1cb41c987a300c2 0x602013c063004e 0x23bc2f88333048a 0xb942258047079e)) (q (w 0x20d400f894f1456 0x126c14c848906c6 0x20d400f8c310083 0x1cbc393815f0532) (w 0x18e0e8849b0e52 0x444095836301ed 0x1143184081906a 0x20400f82510ab2))) (q (q (w 0x109a022c6d90e5e 0x104c02b856f0852 0x223402d88a10926 0x7c0dd88350222) (w 0x1cec02280731862 0x57c39a82990a52 0x18c03b87370e52 0x11601381d1004e)) (q (w 0x11a43d783731549 0x7c043804108ca 0xa645158835034e 0x10602281e90936) (w 0x169402bc2450665 0x69c00f81ed00c7 0xa643c28a2b106a 0x126c294878b0606)))))) (q (q (q (q (q (w 0x114013804103d2 0x1de51c82e08083 0x2ca040c529004d 0x10a41af89390346) (w 0x1eec0c08630810b 0x21c12888cd09b6 0x109c039805a8167 0x91409d835f106e)) (q (w 0x44c55e80f10d5a 0x2204312835b0606 0x2be0dd8475015e 0x1cc446805b18d1) (w 0x104c05780850122 0x6ec157811106c6 0xd7c03b405b8532 0xb8203bc15f0852))) (q (q (w 0x2160af8a39188a 0x142048c99f077d 0xed42668223033e 0x194061805518e6) (w 0x1242028c0070072 0x3cc1d340558826 0x1540d3821300cb 0x1a2c028829b084e)) (q (w 0x214048803d0276 0x232c122863300ee 0x1ecc4408c270606 0xa644a784750df6) (w 0x20402d801f010e 0x14601380450082 0x7c02883db0165 0x114013849300b6)))) (q (q (q (w 0x1142028c0810082 0x9241238b890afe 0xc0c01e88cb00ca 0x309c3e780910d16) (w 0xa6423a86fb0f66 0x26ec4774055810e 0x2cc23381810be2 0x21c02a83db04a2)) (q (w 0x15614c8835003e 0x4c00b81110699 0x154028800d0692 0x11401380810532) (w 0x143c11c40518082 0x14ec4c482630872 0x218c456849318a2 0x7c2e585cf106a))) (q (q (w 0xc0c1c384b517a2 0xa643c285290f16 0x1b943ab87870efe 0x114013804100a2) (w 0xb82020c02703a2 0x41a022c15f114a 0x180460d826d03a6 0x110435440518cce)) (q (w 0x2c40284045808a 0xf1c157851b02be 0x30a028c0270082 0x1561d6835b004a) (w 0x4140cb840f11f5 0x2a4402a8b6f074a 0xfa403687f9020e 0x232c1af8667048a))))) (q (q (q (q (w 0x7b4181804517e6 0xf1c28d89c30f8a 0x14400f808706ba 0x9c020852916be) (w 0x7e433c800a80a3 0x8fc213840f0946 0x4ec1ae839117de 0x9141af80558116)) (q (w 0x11450486e30cce 0x14a43e28303096a 0x18044e18c2507b6 0x16e1e3851b055e) (w 0x152032c2db0805 0x1b8c3548429048a 0xc0c25a8671164a 0x1ec33385290f8a))) (q (q (w 0xabc30089c300b6 0x146c01383c716be 0x1440208c2507b6 0x47c1cd838a80ab) (w 0x207451d85e71272 0x21ec010860d02c6 0xbc40c0857f0fd6 0x15400f808704a2)) (q (w 0x146c61287ab0de6 0x1040288b5f082e 0xb4402083df004e 0x10601381d10082) (w 0x232a028c49b0801 0x7f43d181ed00ae 0x1ea41818051003e 0x1cb4013815f0a52)))) (q (q (q (w 0xf9a028c0410ebe 0x143c4c484d71342 0x20d429d84930a1a 0x1bb43d1829910ae) (w 0x172c431877d0f3a 0xc0c5e885cf115a 0x1cb401385290f52 0x1043af80510f4a)) (q (w 0x94440e87a280ab 0x1fac02a801f03fa 0x1ea41818bd10b92 0x57c02887a50a52) (w 0x1043af872d004e 0x9c0e8804100c2 0x115c56d85f2804f 0x21c40c7822880a3))) (q (q (w 0xd4a02ac03f07c6 0x2e6c39b405783d2 0x16e39586570e76 0x195c03bc253054d) (w 0x6c400f40818e56 0x22e0dc801e810b 0x2b2048c0a1003d 0x89c05440a1844e)) (q (w 0x2b6133801e8153 0x7a057c22704f9 0x25400f40b18376 0x2ce11b801e812b) (w 0x7a04fc09f003d 0x89c14040a7814e 0x2fe44d801e817b 0xcba07bc2270381))))))) (q (q (q (q (q (q (w 0x89c47a4105844e 0x446506801e820f 0x7a089c2270759 0x2a2c00f411b8506) (w 0x486529801e823f 0x7a095c675003d 0x2bbc00f413990ea 0x55e578801e8277)) (q (w 0x7a0afc2270b61 0x20d400f4171961a 0x61e5a5801e830b 0x101a0c7c2270629) (w 0x2f8400f4197844e 0x6865b4801e833f 0x7a012c2270049 0x89c06741ab921a))) (q (q (w 0x37611380dc819f 0x7a005c00b003d 0x4d400f401b8036 0x7600e801e826b) (w 0x7620d6c449003d 0x2e6400f41b1844e 0x6d6538801e8367 0x7a0dcc87d003d)) (q (w 0x30400f41bb84ca 0x6f6119801e8183 0x7a0e0c311003d 0x2f1400f409b8136) (w 0x5460a8801e8397 0x7a0e6c25f003d 0x89c18b41cf9402 0x16002801e83a7)))) (q (q (q (w 0x7a018c031003d 0x80c00f407980f2 0x766200801e83ab 0x83208ec11d003d) (w 0x29400f41dd844e 0x196032801e814b 0x7a08bc117003d 0xabc00f40e781ce)) (q (w 0x79e49f8a9e803f 0xbc39180270d71 0x4fe09f813883d7 0x3b601780ed0d89) (w 0x7fa0fbc42f06b1 0xc3405c41f9882e 0x2db411640b9896a 0x74411241fd8d6e))) (q (q (w 0x34438c4203964a 0x8361c683c88417 0x4b40e5808b0551 0x4e60e68139014e) (w 0x5f4204855702e1 0xbc1ae803900e2 0x2dbc0bd8065006a 0xbc100851b0ed2)) (q (w 0x2824333407180ca 0xe341e4806b079e 0x1f14159876906ba 0x1ae017874b0e66) (w 0x26433387fb1411 0x1d2c3e287a100d6 0x270c612851b0e66 0x5c2035c02f00e2))))) (q (q (q (q (w 0x5fc2ab840900de 0x40c1ae81390072 0x2c08d8035005e 0x1c603280a70402) (w 0xfc0ab813f0221 0x1c4159811b014e 0x6b2035c03500d6 0x52c3304071837a)) (q (w 0x304198413f8f2a 0xd3c15a811100e2 0x1ac31b80350886 0x52e15a86da8183) (w 0x216437787ef0031 0x26403980a50dd6 0x3b40a582b5013e 0x30404c809f03a2))) (q (q (w 0x660358035065a 0x72c09c801d02fd 0xbc15a8103103e 0x1ac00c8035014e) (w 0x76058843e8033 0x744073406b8032 0x6600c806b014b 0x2c1c780e910d1)) (q (w 0x126410583c90822 0x24c00c835d07d6 0x2cc29183428017 0x131417983eb09c2) (w 0x24c005809f06ba 0x1ae168801900ca 0xacc1ae83eb0419 0xcc2060c01900d6)))) (q (q (q (w 0x7c2060c0c10132 0xfc04980c1002e 0x2a035c06b0566 0x1ac053811b00ca) (w 0x4406880708017 0x442035c0190342 0x692038c34f056a 0x10bc43f8863094e)) (q (w 0x16040ca83030246 0x1bbc36f88590dd6 0x4ac0e085db0db6 0x24e196802f0c6a) (w 0xd9c10583890029 0x1c404981e5002e 0xd40e881e500d6 0x74005c0190016))) (q (q (w 0x25b2005c00b014a 0x6607f808f02de 0x207c08380df0209 0xa5c083401d8206) (w 0xbc0f0406b81f2 0xd84051886880e3 0x23e08182b50542 0xc3a049c3870f89)) (q (w 0x86c0fc89c30a36 0xfc01a83bf0016 0x249c10484568147 0x255407984fb0742) (w 0x15fc2de883d0fbe 0x2552052c5c90ba2 0x169c20588530512 0x203c167805f0326)))))) (q (q (q (q (q (w 0x1fc17e82ff014a 0x2dac343882b0106 0x1eac3d087930fda 0x146c12881ed0de6) (w 0x2d7c0058c251386 0x17e55080a30436 0x17c196407f83a2 0x102c12681928147)) (q (w 0x2961f688c90456 0x32c63e885108c1 0xbc3a18723019a 0x34c4298460814f) (w 0x29c0b085fb0b02 0xbc3a182790e46 0x2944d185ac814f 0xaac1838305014e))) (q (q (w 0x28c3a984b5085e 0x1d0c15a86df007a 0x1d34038874504f2 0x1b743a3874f0e96) (w 0x2c01a802f0e46 0x22f2053c05f00fe 0x944107847b08fe 0x135c4d1862e8183)) (q (w 0xcfc066841a81a3 0xee4205857f0bf2 0xb7c3f582d30106 0x34423d84970326) (w 0x10bc21b830d0616 0x944196873b096a 0x1cdc399872d0e56 0xbc36c872f0e6a)))) (q (q (q (w 0x17e418c40838016 0x17242a783e507c2 0xc0c435803d0246 0x18d40eb879513ae) (w 0x31f2066c7a30f96 0xe0443f842b07fa 0x117c0b083e50b02 0x6a42aa868f01e6)) (q (w 0x83c05284b708f6 0x1eec381803d0182 0x3da052c25103da 0xb2c16285b30386) (w 0x203c14380f10196 0x156c2e482eb0fbe 0x169c2d687eb10a6 0x20ac17e82ff014a))) (q (q (w 0xd460e87bb0f36 0x29600581ed04a2 0xc0c235854f0f1d 0xbc1ca80a5070e) (w 0xad40058251006a 0x2943d58092814b 0xad406681ed077a 0x2c1db82510146)) (q (w 0x1fc0538083006a 0xc0c0ac409380be 0x5ac19687cf0147 0x24c3d28c270f2e) (w 0x2c03f80a70106 0xcb4369407f80be 0x1b3c36286cd070e 0x20e35c86c70d76))))) (q (q (q (q (w 0x2c017805f00fe 0x58c40988c880bf 0x284c0398279034e 0x2c14c8341051a) (w 0xbc3a6873f0e46 0x24e039834080ff 0x1fc0e887430002 0xbc391873f0e9a)) (q (w 0x1fe02f84750016 0x572052c2a30171 0xbec054842900da 0xd7400780d708a6) (w 0x5ac08a839317a2 0x1544388423123e 0x58c0b2810f01e2 0x1fac2ad883d0b92))) (q (q (w 0x69c03982d30b5a 0xd414c8a1306c2 0x15602f807f0016 0x23436d406d865a) (w 0x1cec04081c50682 0x1cd439681d100da 0x15402f80350e4e 0xf140d840818016)) (q (w 0x1bba053c36f0682 0x1e3c1c340a9872a 0xef40538123183a 0x33405481ed0026) (w 0x94401a83b7005e 0x20403681d10016 0x71402f807f00aa 0x29a036c05500be)))) (q (q (q (w 0x1dc4005803f02d6 0xefc0b580c480ff 0x1b43d2807f0c4a 0x15602f803500aa) (w 0xf3c25983a30a89 0x169422f880705f6 0x69c249851f00e6 0x284c4968341051a)) (q (w 0xcb412886bf0532 0x1b341c381ed0da6 0x1b1c35d86cf0d8a 0xbc02f80550d72) (w 0xa3c07540558016 0x18045b782fb1122 0x1fe441585230a3e 0x9142708be700b2))) (q (q (w 0xbcc1f584c50cce 0x1e4c0f6835d1826 0x146c4e187ed0e96 0xd40178b5f0a52) (w 0x17e02a800b03ba 0x1cc022835f026d 0xd741f5838d0792 0x146c3e287a10c02)) (q (w 0x2c0ee8035007e 0x28a022c05f00aa 0x1fb43d0879303da 0x146c4e187330f8a) (w 0x2c02f80450436 0x2f741718544808b 0x17e22584c7008e 0x11602a80570089))))))))) (q (q (q (q (q (q (q (q (w 0xfac036c05902f9 0xbc15a86db06ba 0x11400581dd006a 0x164337407f80aa) (w 0x1e6c42c87cb1826 0x2f5432c40818ea6 0x1d143a186df00b2 0xad41ae83eb0102)) (q (w 0xcb40ee81d100fe 0x2c01a8055008a 0x16422c40a3805e 0x31ac1e440a78c6a) (w 0x24144b98073048a 0xc0c1f580a703da 0x48c03686ea814f 0xfac04080a3014e))) (q (q (w 0x74403f82b506ba 0x77401a802f065a 0x11602280550016 0x93c5cb406d9542) (w 0x1641c786510792 0xad41ae83670bba 0x1b419686d30606 0x77401a86cd03da)) (q (w 0x1aec35c80550016 0x15402b8045005e 0x2dc3fd8036808b 0x40c00e8073012e) (w 0x30943d0874b04a2 0x114005802f0a36 0x286434d4055806a 0x1964327816f021e)))) (q (q (q (w 0x1dc15a810314e6 0x1d143a981d10e86 0xbc391874f0e9a 0xcb401a80450016) (w 0x10bc21b405980aa 0xfc40f872b0286 0x1cb439d86db013a 0xd4022800b005e)) (q (w 0x172036c055065a 0x20f42de864108a6 0xa1c3ed88af05ce 0x41c087812f0286) (w 0x27402c8103103e 0x1b4054803f008a 0x2c01a8055065a 0x15401a806b005e))) (q (q (w 0x247a02ac0450016 0x40c21140598206 0x11402a832d0a52 0xbc05486da80bb) (w 0x154022805d0542 0x252a02ec0350016 0x23c02c829914ee 0x11402a805d00b3)) (q (w 0x11740b480ae80ab 0x35406f82f302fe 0x4140838243012e 0x2c0178103003a) (w 0x154022832d006a 0x26b4138805e80bb 0x126c0f48a2b129e 0x154196829900ba))))) (q (q (q (q (w 0xf0c223817e80bb 0x2c140cb809706ba 0xbc081801d17b2 0xacc02280350016) (w 0x11c057401d80ba 0x2c041b380970782 0x28ac4a78ab30312 0xacc01f801d03d2)) (q (w 0xd4005802f0532 0x2e02e804500aa 0x29cc1ae83eb063d 0xd408182b5160a) (w 0x2e02280550016 0x7601780291879 0x1d0413c82950e85 0x18aa022c02f0016))) (q (q (w 0x1d4c024c4b50092 0x28fc28d80450a52 0x1d143a6827b003a 0x1b743a786bb0e82) (w 0x1b2a00ec00b005e 0x74013851b03aa 0x2ae202ac02f0016 0x146c36581850a46)) (q (w 0x113418186e3048a 0x7ac14c80550da6 0x1b3c36286c107b6 0xbc005801d004e) (w 0xd8c1ab848c80ab 0x69c29486c314d6 0xbc43f5887b175a 0xe1c369851b0d96)))) (q (q (q (w 0x1b341ed805503da 0x1b1c36086cf0d8a 0xa640f5801d004e 0x18e200ec00b005e) (w 0x1d0c217856f08f2 0x1d2c196875303a2 0x1d143a6827b0052 0x9c391874f0e82)) (q (w 0x15600e800b005e 0xcb436983030405 0x1b0436786c50d9a 0xbc02a86b90d76) (w 0x11202ac01d0016 0x1d3413d8a3f03a2 0x2c01780270e8a 0x1540418055003a))) (q (q (w 0x27a200ec02f003a 0xe0c070881f00e6 0x40c5018793085a 0xf1c5ec81ba80ab) (w 0x1544e1405d8206 0x2541d883df0a36 0x17421680e1103e 0x7c0058a030842)) (q (w 0x61202ac01d0206 0x1540c3805f8a46 0x10b202ac299003a 0x40c1ad80b100ba) (w 0x26c00fc00b003e 0x17ba02ac01d00aa 0x1a6c0b7863317ee 0x14a43a182d70706)))))) (q (q (q (q (q (w 0x1d04391874d00e2 0x176017800b04f6 0x1743a981fd0e99 0xbc391874104f6) (w 0x17600e800b00aa 0x8bc4d28891040d 0xa1408787eb0266 0xcc40f82f1034e)) (q (w 0x44c1ef873306b6 0x40c00580dd020a 0x115a035c2510a36 0x2dc3068a790762) (w 0x40c5ec881f00e6 0x94400e806b0612 0x1b602a800b00ba 0x74c0d1899710f1))) (q (q (w 0xa64131849300da 0x1cc05b86310a52 0x9440178bd9103e 0x2c02e806b0612) (w 0x1b600e810300aa 0x1de005839f0e51 0x24e453584310d55 0x83c097807707b6)) (q (w 0x1fac43d883d103e 0x20b42e485d100e6 0x7fc16182cb101e 0xd8c13782e504ba) (w 0xd6c5398285034e 0x20aa03fc3090206 0x1ca4604807705b2 0x42203bc00b005e)))) (q (q (q (w 0x2692040c9b90596 0x207c03980b70c1a 0x1fc0e980770102 0x1de12881030016) (w 0x213203fc0b70da9 0x94401788af0346 0xe7403f82168103 0x4bc1b1881f00e6)) (q (w 0xa141d880db034e 0x74c0b7835b14e6 0xc2403680770102 0x40c02e825100d6) (w 0x740058055005e 0x29e431980b680bb 0x3092035c10300e6 0x11bc3e7406d80ba))) (q (q (w 0x1cc53c85290c66 0xbc3a78bd9103e 0x30a03bc0fb0e6e 0x43c02687db0c32) (w 0x5bc40f86b51022 0x1d3c12288cf14f2 0x1fa041c10301f6 0x23e3c383b1046a)) (q (w 0x23c0b7897f0d59 0xa141b188250106 0xc2431280770f2e 0x40c1ad81a700da) (w 0x1cdc017874f00aa 0x174005801d01f6 0xc0c50888ca80bb 0x207c03985290f52))))) (q (q (q (q (w 0xbc3a2872d0c52 0x198c03e807e80db 0x1e94128877d0762 0xc04507882a80ef) (w 0x1da041c6a505de 0x74c0b7828506c6 0x1e84184806d0106 0x2c39681030a36)) (q (w 0xbc3a28251003a 0x15602a805d0f4a 0x4840e681db14e5 0x40c00580290496) (w 0x76c135405d805e 0x1541258121103e 0x74017800b0052 0x180c2fc871a80db))) (q (q (w 0x2fe4501893907f2 0x1a6c036874312da 0x92c090881f00ba 0x1d04391801d0206) (w 0x15401780290016 0x1b604881da80bb 0x21a41fc87f7033d 0x1b403bc1031406)) (q (w 0x10bc49c86030bf2 0x2c394873b0e56 0x24e43bd406d833a 0x1f6c2fe883d00ee) (w 0x7340a1810f115e 0x2c0178869033e 0xcb403680790206 0x15402e819d03a2)))) (q (q (q (w 0x1a4434405d803a 0x174002840d0122 0x17600e80550206 0xd1c04880690319) (w 0x2fdc5a64069881a 0x1d0c063816f0c66 0x1d0413d874d03a2 0x1b6005802f0e46)) (q (w 0x1dfc3c28387083d 0x4fa03cc00b0e52 0x18c40bc805b10d6 0x1f405b85f10c1a) (w 0xcb4040816f01b6 0x40c0e8807907b6 0x74017806d04a2 0x16e02a800b00ba))) (q (q (w 0x1da02ec10300d1 0x180c09d85f9000e 0x10bc0a384550596 0x43c64083b280d3) (w 0x2540b7881f0d5a 0x1f3c18180690762 0x7443cb832d0706 0x1e1c07d87710206)) (q (w 0x7439b802f0e9e 0x16c3e3800b00aa 0x7407d877100ba 0x8d45a6405d80b6) (w 0x1ab40b783b10c66 0x1f1c613838308c6 0xbc3a781d10f2e 0x15400587870e6e))))))) (q (q (q (q (q (q (w 0x16e02e801d00b6 0x24dc46383a90d49 0xcb43d487a310ae 0x1cb40e887a50f1a) (w 0x74005802f0e8a 0xc8a00ec05500b6 0x1ec022405581fe 0x1aec3a086590e9a)) (q (w 0x29ca022c00b005e 0xfcc35d405b836a 0x176005802f0e46 0xa14216803306b5) (w 0x1a6005810301ba 0x28fc3a180010e99 0x2c01787230d76 0x2c01780268003))) (q (q (w 0x1141f48116804f 0x18dc08e827902b6 0x1d2c28d81d10316 0x2c01787410e8a) (w 0x1d2a036c027003a 0x1de013802f0abe 0x1743a1857f0689 0x146c196875300ee)) (q (w 0x1b4013874b0e8a 0x664480405d805e 0xb3412d835510f6 0x8143068603059e) (w 0xc0c22a814710d6 0x474361811f035a 0x240c0f28031154e 0x146c19681d10c6e)))) (q (q (q (w 0x1b1c35986b909a6 0x2c360802f0d76 0x17400e86730d96 0xdea018c05d0d8a) (w 0x91c426406d80ba 0xc9c1678bc30606 0x2a9c0a486cd03da 0x1b4c181806d0d86)) (q (w 0x1ae4362851b065a 0x1b2c01786bb0d8e 0xc602e80310ce6 0x17600e849b03b1) (w 0x19641ee85290089 0x1d143a0801d08da 0x116018802f0016 0x20f40b181e303e9))) (q (q (w 0x69c11885ad0ab6 0x19ec14c80711456 0x1d1451f80450ea6 0xbc36e87470e82) (w 0xc402e81eb003a 0xa2022c0270016 0x11d4000406d804e 0x114036802703a2)) (q (w 0x14a415d40018062 0x194451883cf049e 0x7454c846d008e 0x1b0401786bb0d72) (w 0x69c03140278016 0x1b3414c81ed1456 0x17401386d30606 0x1aec35c8031003a))))) (q (q (q (q (w 0x1b0a013c001005e 0x1b4c36281d103ee 0x1ae435d8027065a 0x7401780310002) (w 0xfd429188228003 0x5440f80b30416 0x3a4096894b0842 0x2c081801f1406)) (q (w 0x7402a806500ba 0x3182013c00102de 0xdc40238bdd17fa 0x6dc0b686790096) (w 0x4141ad812f0936 0x740b7810314e6 0x9c000800b03a6 0x5b409980688063))) (q (q (w 0xc418480ff0226 0x4005802703a6 0x280c07081aa804f 0x2c0178103003e) (w 0x174000802700aa 0x2394212881e803f 0x374082835b0226 0x7c00580690206)) (q (w 0xbc0bf401f8002 0x49c13983708063 0x40c33c846d0666 0x400f801d0936) (w 0x74400fc0270062 0xc60b78000804f 0x38a022c01f0659 0x1cd439d86570706)))) (q (q (q (w 0x4a43d140558e56 0x1763be87a90cc6 0x1c8c3a082410e85 0x118a031c00b005e) (w 0x1ac43cd8175135e 0x47408781e680cb 0x674081812102da 0x7440c586370e86)) (q (w 0x1d3400587410052 0xbc00e801f0002 0x19640c5814e8053 0x1d0c031838302de) (w 0x1d143a68029004e 0x7c005802f0e82 0x22c0e740298002 0x4539805b0122))) (q (q (w 0x16c002824a80b7 0x7c0058103039a 0x5bc02a40638002 0x7c0008027065a) (w 0x18c00587290e5a 0x197c127871480d3 0x18c02281550ef6 0xa4034800b004e)) (q (w 0xa1c067881e80db 0x5240a68bc1021e 0x2fcc33486610706 0x19a2038c3030206) (w 0x1c40f68795180a 0xa40aa806d00e3 0x9c005804500d2 0x174031800102de)))))) (q (q (q (q (q (w 0x114034802902de 0x176000800b00c6 0x42c1ba81bf0075 0x5740b3812f10d2) (w 0x5a4057821f01de 0x2ac08180750676 0x7c0f28045005e 0x74c02e8031003a)) (q (w 0x9c000800b00c6 0x6c0d080108063 0x40ce805a8037 0x7c0f2801b003e) (w 0x16a01dc01d0002 0x79400d803b000a 0x1600e801f0002 0x207c1fc810f124d))) (q (q (w 0x15400c8a791406 0x49445787290e56 0x2c0188027008a 0x4081801f033a) (w 0x5244f7401b800a 0x1a843c5877b0f0a 0x77c01282c68077 0x207c02683cd0186)) (q (w 0x29e41f48869020e 0xec03280710032 0xa4081819d0036 0x2c002812503ca) (w 0x40188027008a 0x1e2a000c01d003e 0x41be873b00ca 0xc40228005024a)))) (q (q (q (w 0x2c0178029004e 0x10435f4001803a 0x1d7c017873f0016 0x4c0068a730002) (w 0x14ac000c001002e 0x2e18d8000800b 0x200cc2f50001 0x504000401b828a)) (q (w 0x7e0988000803b 0x2012c13d0001 0x14c4000402785f2 0xc618980008053) (w 0x201dc2930001 0x2fc0004041863a 0x13650b8000808b 0x202ac9950001))) (q (q (w 0x2cac000405b8756 0x18e158800080bb 0x2032cb3d0001 0x63c000406981b2) (w 0x1c64bb800080db 0x203ac1910001 0x2d40004077826a 0x1ee0fd800080f3)) (q (w 0x203ec1b30001 0xac000408181ca 0x20e0dc80008057 0x1e2000c1510001) (w 0x2f5a042c2db010a 0x22e004827508b6 0x12ec04580ad00b5 0x203419b405b8102))))) (q (q (q (q (w 0x11403282450476 0xb5407484dd0106 0x1d2c00287c5006a 0x2640344045805e) (w 0x199c12c82a680cb 0x10bc0228b6f00ca 0x270c3c987c50e96 0x14042802f0a36)) (q (w 0xfac105404580ee 0xd741f58a1e80cb 0x2dba034c601013e 0x196074835d00ca) (w 0x146c032803500d1 0x1840148085008a 0x17e427b8418808b 0x24e422286030c86))) (q (q (w 0x1e4c3e28383085e 0x1428d83df1386 0x196022802900ee 0x132403782b70769) (w 0x3a41ae801507e2 0xab403e83970c02 0x1e4c3e284b90cce 0xf7c4e1805b0d96)) (q (w 0xa403280050a36 0xc40308045010a 0x2c22540018002 0xa9c328400b8082) (w 0x7cc36286cd0d86 0x17a00ac6cf0da6 0x2c403c80310532 0x54a000c001008b)))) (q (q (q (w 0x203c2e985c90926 0x464118405b84a2 0xb6c0db807880bf 0x154021807080c3) (w 0x1243a2404381fa 0xbc3a986dd0e9a 0x60c2d6404988ea 0xb2c03c81a7045e)) (q (w 0x94404383db00b6 0x21e4052882c80b7 0x1d9445f406584a2 0x1e428686170596) (w 0x69c0018b810392 0x319c1eb83d300ca 0x1ea40c0863105ba 0x1bb43ce88570f46))) (q (q (w 0x11d4024825100b6 0x10e429c4049810e 0x1941f080030a1a 0x192413182dd1722) (w 0xe0c0860d0c62 0x1834028c02900a1 0x142032c78b0efa 0x203c052862f107a)) (q (w 0x11d403287e317a2 0x71c3a0878b0dca 0x1e143be8001005e 0x12600280010092) (w 0x1f143d084b50005 0x270c28d86f30f56 0x30f41ef8251010e 0x14000802f0092)))))))) (q (q (q (q (q (w 0x1e943d981f48007 0x143c5da87968093 0x1243b285550052 0x1bec3d9860d0c92) (w 0x92412387a50f9e 0x146000802f0e9e 0x1e5c13080230771 0x124301887b0052)) (q (w 0x58c185876513a2 0x1f8c2c4833502ca 0x1e1c37d87b300a2 0x1d3c12487a50f9e) (w 0x592011c001005e 0x27443068589047a 0xf434582cd02e6 0x1e403881bf0c4a))) (q (q (w 0x91c12480230596 0x1e1c37d87b30002 0x1e94017874f0f9e 0x1d94167868a8047) (w 0x842e483370672 0x8c0c0860d0092 0x1e1c37d87b30002 0x3094017874f0f9e)) (q (w 0x40028003043a 0x16244ac80b68007 0x24ec01482248047 0x1b1400286d3096a) (w 0xbc35d86cd0d82 0xe00080030d9e 0x9c117810f1051 0x91413982151462)))) (q (q (q (w 0x10ec5ee82b90666 0x1c440d382e506e2 0x1424d8a2b00c2 0xf600080030532) (w 0x91c124817302ed 0x28d419b404983ea 0x180c02440518672 0x7bc11840498b92)) (q (w 0x3d42ce80bb035e 0x164c0d7805e80cb 0x13a202fc24912a6 0x18343f1805f059a) (w 0x3d4124806503ea 0x15fc0b18b890192 0x1243f580870092 0x842e480508093))) (q (q (w 0x124011860d03ea 0x1eac3e287a10d0e 0x21c4e1851b0de6 0xf4002821b07be) (w 0x28c403f40218002 0xccc1e7824504e6 0x10ec52782bd008e 0x1c44245836305ca)) (q (w 0x1aec24d806100c6 0x401086c1005e 0x845508003000a 0x1b7c04686588007) (w 0x148c24980710652 0xd0449687450e9e 0xbc000874b00ae 0x20c2010c51b006a))))) (q (q (q (q (w 0x10c0d3842301e2 0x8e000828d1426 0xa64010800104a2 0x18cc03883fe807b) (w 0xd0449680230a46 0xd40178001007a 0x9a011c2990042 0x24c01140278572)) (q (w 0x8e00180570006 0x174441e8adb0f41 0x66c07b403d8f8a 0x203c16580790796) (w 0x8400287c1007a 0x180401f87930532 0xd428d800100da 0x19a010c0230006))) (q (q (w 0x1804017817d07de 0x5f201ec03500da 0x2dbc01c803d011a 0x180401782db05aa) (w 0xe601a800100da 0x57c07b819b0875 0x84002803900f2 0xd4000851b0046)) (q (w 0x1c44ab40218006 0xd0400280150a46 0x84017828d125a 0xa00ac0030532) (w 0x84550801500ae 0x561ba82848007 0x2dc035825101f5 0x23a010c0730206)))) (q (q (w 0x1041b1807b13f6 0x5fc02e8011009a 0x2f431983b10c62 0x224029804b0042) (w 0x40c40f802b14e6 0x20b4015401180c2 0xb0c0d380730596 0x3ec07c8055103e)) (q (w 0x123a008c0110076 0x42c40f802d0a46 0x440038009037e 0xda003c0030002) (w 0xf6c036881f00d6 0xf7c612874b0f42 0xc000851b000e 0xf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589294),(1,13020414067),(2,253),(3,8855365003569337155699),(5,103915124482205),(10,8523377629245750698099),(12,1466523),(13,14698143899),(14,10671579275),(15,10671595675),(18,10671579283),(19,846778446181097626),(20,219),(23,193),(24,114),(26,1695879),(29,1466515),(34,1892398),(39,10134569024),(44,127007485845651),(45,69819635483798092124643359),(48,1892521),(49,227),(54,15436242991),(58,101165741334663),(80,7600707155339020124207),(116,1482899),(134,11946762390),(238,1085481322737287215),(244,16175128771),(322,981893580485443699),(332,1859699),(427,8596691698438227107887),(430,1671362),(437,55916988558237004380774447),(440,1085494515870302376),(450,1085495067303846033),(495,126457662562382),(534,69521278336081311319507059),(541,1135034661795692659),(786,1080944184179867760),(807,932332544376094859),(828,15570739350),(1039,10671571086),(1069,127007553347786),(1076,82473171107974),(1080,1597590),(1111,138553096110173),(1174,127558852821199),(1301,132506655146150),(1337,87420973432966),(1340,87420973490319),(1342,109412078534791),(1554,131956831314032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xc081801510d1 0x1e841b580748023 0x441ef8c250e96 0x22bc28d810310d2) (w 0x7400d801f004a 0xc0008005000e 0x29cc02c806c800f 0xd400081030c9e)) (q (w 0x5600380118006 0x5400e802514e5 0x1e0018007006a 0x240808a7d0509) (w 0x2c013843a8013 0x126c029817f0cf2 0x29cc53c80611456 0x2e081881f085a))) (q (q (w 0x43424d838506e1 0x1b4074835d0142 0x4005800f0076 0xc40f8103000e) (w 0x2401480050532 0x600880030052 0xa1401980190591 0x9400e8a730036)) (q (w 0xbc00080030206 0xe00680018062 0x2002c0130001 0xd2c0004007802e) (w 0xbc02d873e8013 0x1afc31287570ebe 0xc00280070002 0x1c0018a73008a)))) (q (q (w 0x146c018400b800a 0x2c007c769001b 0x7a4000400b8002 0x2e000800b001e) (w 0x4600581dd0001 0x24b41e78357009d 0x34438876910b6 0x1400886250ebe)) (q (w 0x400480630016 0xc5398003000e 0x3a001c005000e 0x18001008a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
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
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1072 u117 117),(R Z2088 u43 43),Z3756⟩,⟨Z315,Z1232,(R u59 Z2614 59),(R Z3930 u76 76)⟩,⟨(R u107 Z556 107),Z1503,Z2948,Z4012⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3462,Z4107⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1115 82),(R u125 Z2308 125),Z3813⟩,⟨Z343,(R u18 Z1297 18),(R u124 Z2691 124),Z3949⟩,⟨Z633,Z1538,(R u124 (R u108 Z3113 108) 124),Z4033⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z3521,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1180 u95 95) u119 119),Z2345,Z3873⟩,⟨(R u80 Z399 80),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2778,Z3969⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),(R u125 Z3210 125),Z4067⟩,⟨Z966,Z1991,Z3595,Z4154⟩⟩,⟨⟨(R Z270 u2 2),Z1212,(R Z2539 u117 117),Z3908⟩,⟨(R u65 Z450 65),Z1447,(R (R Z2906 u119 119) u128 128),Z3991⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106),Z3351,Z4088⟩,⟨(R u82 Z1011 82),Z2025,Z3644,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1081 18),(R Z2115 u106 106),Z3762⟩,⟨Z328,Z1254,(R (R Z2641 u119 119) u123 123),(R (R Z3935 u76 76) u117 117)⟩,⟨(R (R Z588 u16 16) u44 44),Z1510,(R Z2962 u123 123),Z4019⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z3467,Z4111⟩⟩,⟨⟨(R u65 Z125 65),Z1132,Z2329,Z3827⟩,⟨Z347,(R u82 Z1316 82),Z2719,Z3955⟩,⟨Z639,Z1542,(R u127 (R u125 Z3153 125) 127),Z4053⟩,⟨Z924,(R u98 Z1942 98),Z3539,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1187,Z2365,Z3879⟩,⟨(R u1 Z417 1),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2795,Z3974⟩,⟨Z666,(R u98 (R u65 Z1689 65) 98),Z3318,Z4072⟩,⟨(R u18 Z974 18),(R (R Z2008 u111 111) u119 119),Z3614,(R Z4159 u117 117)⟩⟩,⟨⟨Z277,Z1216,(R u34 (R u18 Z2560 18) 34),(R Z3913 u117 117)⟩,⟨(R Z484 u2 2),(R (R Z1471 u31 31) u61 61),(R Z2911 u128 128),Z3997⟩,⟨(R u80 Z755 80),Z1765,Z3375,Z4092⟩,⟨Z1027,Z2031,Z3680,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1094 18),(R u108 (R u107 Z2205 107) 108),Z3784⟩,⟨Z332,(R u91 Z1265 91),(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨Z619,Z1525,(R Z2989 u60 60),Z4024⟩,⟨(R u18 Z891 18),Z1887,Z3493,Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u55 55),Z2333,Z3832⟩,⟨Z353,(R u82 Z1325 82),(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨Z647,Z1551,(R u127 (R u125 Z3166 125) 127),Z4058⟩,⟨(R u91 Z948 91),(R u98 Z1949 98),Z3546,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3897⟩,⟨(R u1 Z424 1),(R (R Z1418 u27 27) u60 60),(R Z2804 u117 117),Z3978⟩,⟨Z681,(R u34 Z1714 34),Z3325,Z4076⟩,⟨(R u18 Z985 18),Z2013,Z3618,Z4166⟩⟩,⟨⟨Z293,Z1223,(R u98 (R u82 Z2586 82) 98),(R Z3918 u76 76)⟩,⟨Z512,(R u125 Z1482 125),(R u59 Z2916 59),Z4003⟩,⟨(R u80 Z806 80),(R u107 Z1790 107),Z3427,Z4096⟩,⟨Z1043,Z2053,Z3688,Z1043⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1108 82),(R (R Z2297 u47 47) u61 61),Z3801⟩,⟨Z336,Z1286,(R Z2671 u60 60),Z3945⟩,⟨Z628,Z1530,(R Z3016 u106 106),Z4028⟩,⟨(R u82 Z906 82),Z1905,Z3500,Z4130⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1167,Z2341,Z3856⟩,⟨(R u80 Z381 80),(R u91 Z1369 91),Z2757,Z3965⟩,⟨Z652,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3198 u61 61) u64 64),Z4062⟩,⟨(R u91 Z960 91),(R (R Z1979 u47 47) u55 55),Z3561,Z4148⟩⟩,⟨⟨(R u65 Z238 65),Z1202,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3903⟩,⟨(R u65 Z443 65),(R u124 (R u91 Z1427 91) 124),(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨(R u80 Z711 80),(R u34 Z1720 34),Z3335,Z4083⟩,⟨(R u82 Z1000 82),Z2018,Z3633,(R u82 Z1000 82)⟩⟩,⟨⟨Z308,Z1227,(R u59 Z2602 59),(R Z3924 u76 76)⟩,⟨(R u91 Z550 91),(R Z1494 u95 95),(R u59 Z2927 59),(R Z4008 u117 117)⟩,⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R u34 Z1802 34),Z3445,Z4102⟩,⟨Z1052,Z2064,Z3733,Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1074 u117 117),(R u107 Z2102 107),Z3758⟩,⟨Z317,Z1233,(R Z2617 u55 55),(R (R Z3931 u76 76) u112 112)⟩,⟨(R u107 (R u91 Z557 91) 107),Z1504,(R u125 Z2956 125),Z4015⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z3463,Z4108⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R u125 Z2319 125),Z3817⟩,⟨Z344,(R u18 Z1299 18),(R Z2696 u100 100),Z3951⟩,⟨Z634,Z1539,(R u124 (R u108 Z3117 108) 124),Z4050⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z3524,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1181 u95 95) u119 119),Z2348,Z3874⟩,⟨Z402,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2779,Z3971⟩,⟨Z659,(R u34 (R u1 Z1666 1) 34),(R u125 Z3211 125),Z4069⟩,⟨Z970,Z1997,Z3596,Z4155⟩⟩,⟨⟨(R Z272 u2 2),Z1213,Z2541,(R Z3909 u112 112)⟩,⟨(R u65 Z452 65),Z1455,(R (R Z2907 u119 119) u128 128),Z3992⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1746,Z3352,Z4089⟩,⟨(R u82 Z1012 82),Z2026,Z3651,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1083 18),(R u34 Z2125 34),Z3763⟩,⟨Z329,(R Z1259 u27 27),(R (R Z2642 u119 119) u123 123),(R Z3936 u76 76)⟩,⟨(R (R Z590 u16 16) u44 44),Z1513,Z2965,Z4020⟩,⟨(R u82 (R u65 Z862 65) 82),Z1877,Z3488,Z4113⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),Z2330,Z3829⟩,⟨Z348,(R u82 Z1319 82),(R (R Z2721 u55 55) u61 61),(R Z3956 u117 117)⟩,⟨Z643,Z1545,(R u127 (R u125 Z3154 125) 127),Z4055⟩,⟨Z936,(R u98 Z1943 98),Z3540,Z4141⟩⟩,⟨⟨(R u65 Z221 65),Z1188,Z2375,Z3881⟩,⟨(R u1 Z420 1),Z1394,Z2799,Z3975⟩,⟨Z669,(R u98 (R u65 Z1692 65) 98),Z3319,Z4073⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3615,(R Z4161 u117 117)⟩⟩,⟨⟨Z282,Z1217,(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨Z491,(R (R Z1473 u31 31) u61 61),Z2912,Z3998⟩,⟨Z761,(R Z1768 u43 43),Z3395,(R Z4093 u117 117)⟩,⟨Z1032,Z2040,Z3682,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1095 18),(R u107 Z2211 107),Z3793⟩,⟨Z333,(R u91 Z1273 91),Z2647,Z3941⟩,⟨Z621,Z1527,(R u124 Z2992 124),(R Z4025 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,Z3495,Z4127⟩⟩,⟨⟨(R u65 Z130 65),Z1156,Z2335,Z3849⟩,⟨(R Z377 u16 16),(R u82 Z1328 82),Z2753,Z3961⟩,⟨Z648,Z1606,(R u125 (R Z3175 u117 117) 125),Z4059⟩,⟨Z950,(R u98 Z1950 98),Z3553,Z4145⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3899⟩,⟨(R u1 Z426 1),(R u91 Z1421 91),Z2859,Z3980⟩,⟨(R Z695 u16 16),(R u34 Z1715 34),Z3327,Z4078⟩,⟨(R u82 Z997 82),Z2014,Z3619,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1224,(R u98 (R u82 Z2587 82) 98),(R Z3919 u76 76)⟩,⟨Z513,(R u125 Z1491 125),Z2921,Z4005⟩,⟨(R u80 Z811 80),Z1791,Z3432,Z4097⟩,⟨Z1044,(R (R Z2058 u100 100) u112 112),Z3697,Z1044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1109 82),(R (R Z2299 u47 47) u61 61),Z3803⟩,⟨Z340,Z1288,(R u124 Z2678 124),Z3946⟩,⟨Z630,Z1532,(R u63 (R u59 Z3029 59) 63),(R Z4029 u117 117)⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z3505,Z4132⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),(R Z1176 u95 95),Z2342,Z3861⟩,⟨(R u80 Z387 80),(R u91 Z1370 91),Z2762,Z3966⟩,⟨Z653,(R u80 Z1646 80),(R (R Z3199 u61 61) u64 64),Z4064⟩,⟨(R u91 Z961 91),(R (R Z1982 u47 47) u55 55),Z3582,Z4151⟩⟩,⟨⟨(R u65 Z239 65),Z1205,Z2488,Z3904⟩,⟨(R u65 Z446 65),(R u124 (R u91 Z1429 91) 124),(R (R Z2884 u55 55) u64 64),Z3986⟩,⟨(R u80 Z713 80),(R u34 (R Z1729 u2 2) 34),Z3337,Z4084⟩,⟨(R u82 Z1007 82),Z2019,Z3635,(R u82 Z1007 82)⟩⟩,⟨⟨Z309,Z1228,(R u59 Z2603 59),(R Z3925 u76 76)⟩,⟨(R u107 Z551 107),Z1500,(R u59 Z2928 59),Z4009⟩,⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R u34 Z1803 34),Z3446,Z4104⟩,⟨Z1057,Z2070,Z3735,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,(R u107 Z2103 107),Z3759⟩,⟨Z318,Z1234,Z2624,(R Z3933 u76 76)⟩,⟨(R u107 (R u91 Z558 91) 107),Z1507,(R u125 Z2957 125),Z4016⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z3464,(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),Z1126,(R u125 Z2321 125),Z3823⟩,⟨Z345,(R u18 Z1303 18),Z2707,(R Z3952 u112 112)⟩,⟨Z637,Z1540,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4051⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3536,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1182,Z2363,Z3875⟩,⟨Z406,(R (R u91 Z1391 91) u123 123),Z2793,(R Z3972 u112 112)⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),(R Z3229 u128 128),(R Z4070 u112 112)⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),Z3602,Z4157⟩⟩,⟨⟨Z275,Z1214,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z463,(R (R Z1469 u31 31) u61 61),(R (R Z2909 u119 119) u128 128),Z3993⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1752,Z3357,Z4090⟩,⟨Z1023,Z2028,Z3661,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1087 18),(R u108 (R u107 Z2198 107) 108),Z3764⟩,⟨Z330,(R u91 Z1262 91),(R Z2644 u123 123),(R Z3937 u76 76)⟩,⟨(R (R Z591 u16 16) u44 44),Z1515,Z2971,Z4021⟩,⟨(R u82 (R u65 Z864 65) 82),Z1880,Z3489,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),Z2331,Z3830⟩,⟨Z349,(R u82 Z1322 82),(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨Z645,Z1546,(R u127 (R u125 Z3162 125) 127),(R Z4056 u112 112)⟩,⟨(R Z938 u27 27),(R u98 Z1944 98),Z3542,Z4142⟩⟩,⟨⟨(R u65 Z225 65),Z1189,(R (R Z2376 u106 106) u112 112),(R Z3895 u76 76)⟩,⟨(R u1 Z421 1),Z1406,(R Z2801 u117 117),(R Z3976 u117 117)⟩,⟨Z670,(R u98 (R u65 Z1694 65) 98),Z3321,(R Z4074 u117 117)⟩,⟨(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z3616,Z4162⟩⟩,⟨⟨Z288,Z1218,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨(R (R (R Z507 u66 66) u76 76) u106 106),Z1478,(R u59 Z2914 59),(R Z3999 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1770 u43 43),Z3399,(R Z4094 u117 117)⟩,⟨Z1038,Z2041,Z3684,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3794⟩,⟨Z334,(R u91 Z1274 91),Z2653,Z3942⟩,⟨Z622,Z1528,(R u124 Z2995 124),Z4026⟩,⟨(R u82 Z902 82),(R Z1903 u117 117),Z3496,(R Z4128 u117 117)⟩⟩,⟨⟨Z139,Z1158,Z2337,Z3852⟩,⟨(R Z378 u16 16),(R u82 Z1332 82),Z2755,Z3962⟩,⟨Z650,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3177,(R Z4060 u117 117)⟩,⟨(R u91 Z951 91),Z1955,Z3559,Z4146⟩⟩,⟨⟨(R u65 Z233 65),Z1197,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3900⟩,⟨(R u65 Z440 65),(R u124 (R u91 Z1424 91) 124),(R (R Z2880 u55 55) u64 64),Z3981⟩,⟨(R u80 Z701 80),(R u34 Z1716 34),Z3328,Z4079⟩,⟨(R u82 Z998 82),Z2016,Z3620,(R u82 Z998 82)⟩⟩,⟨⟨Z304,Z1225,Z2594,(R Z3921 u76 76)⟩,⟨Z517,(R u125 Z1492 125),Z2922,Z4006⟩,⟨(R u80 Z817 80),(R u107 Z1792 107),Z3434,Z4098⟩,⟨Z1048,(R (R Z2059 u100 100) u112 112),Z3703,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R (R Z2300 u47 47) u61 61),Z3808⟩,⟨Z341,(R u18 Z1290 18),Z2680,Z3947⟩,⟨Z631,Z1534,(R (R u59 (R (R Z3042 u27 27) u43 43) 59) u60 60),Z4030⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3506,(R Z4133 u112 112)⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),Z2343,Z3866⟩,⟨(R u80 Z388 80),(R u91 Z1375 91),Z2767,Z3967⟩,⟨Z656,(R (R Z1654 u95 95) u128 128),(R (R Z3200 u61 61) u64 64),Z4065⟩,⟨Z962,(R (R Z1983 u47 47) u55 55),Z3589,Z4152⟩⟩,⟨⟨Z244,Z1210,Z2512,Z3905⟩,⟨(R u65 Z447 65),(R u124 Z1433 124),Z2898,Z3987⟩,⟨Z722,(R u98 Z1731 98),Z3339,(R Z4085 u112 112)⟩,⟨(R u82 Z1009 82),Z2020,Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨Z310,Z1229,(R u59 Z2608 59),(R Z3927 u76 76)⟩,⟨(R u107 (R u91 Z554 91) 107),Z1501,(R u125 Z2943 125),Z4010⟩,⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R u34 Z1811 34),Z3458,(R Z4105 u112 112)⟩,⟨Z1063,Z2071,Z3739,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1077 18),(R u107 Z2106 107),Z3761⟩,⟨Z320,Z1235,Z2630,(R Z3934 u76 76)⟩,⟨(R (R Z587 u16 16) u44 44),Z1509,Z2958,Z4018⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z3465,Z4110⟩⟩,⟨⟨(R u65 Z118 65),Z1129,(R Z2324 u111 111),Z3826⟩,⟨Z346,(R u18 Z1305 18),Z2710,Z3954⟩,⟨Z638,Z1541,(R u127 (R u125 Z3151 125) 127),Z4052⟩,⟨Z917,(R u98 Z1938 98),Z3538,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1184,Z2364,Z3877⟩,⟨(R u1 Z411 1),(R (R (R u91 Z1392 91) u95 95) u123 123),Z2794,Z3973⟩,⟨Z663,(R u34 (R u1 Z1669 1) 34),Z3317,Z4071⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),Z3613,(R Z4158 u117 117)⟩⟩,⟨⟨Z276,Z1215,(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨Z475,(R (R Z1470 u31 31) u61 61),(R (R Z2910 u119 119) u128 128),Z3994⟩,⟨(R u80 Z752 80),Z1753,Z3372,Z4091⟩,⟨Z1025,Z2029,Z3670,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1093 18),(R u108 (R u107 Z2200 107) 108),Z3767⟩,⟨Z331,(R u91 Z1264 91),(R (R Z2645 u119 119) u123 123),(R Z3939 u76 76)⟩,⟨Z618,Z1516,Z2972,Z4022⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,Z3491,Z4125⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),Z2332,Z3831⟩,⟨Z352,(R u82 Z1323 82),(R (R Z2724 u55 55) u61 61),Z3958⟩,⟨Z646,Z1548,(R u127 (R u125 Z3163 125) 127),Z4057⟩,⟨(R Z941 u27 27),(R u98 Z1948 98),Z3543,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),Z1190,(R (R Z2378 u106 106) u112 112),Z3896⟩,⟨(R u1 Z423 1),Z1411,(R Z2802 u117 117),Z3977⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),Z3323,Z4075⟩,⟨(R u18 Z984 18),Z2011,Z3617,Z4164⟩⟩,⟨⟨Z289,Z1222,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u125 Z1480 125),(R u59 Z2915 59),(R Z4000 u112 112)⟩,⟨(R u80 Z805 80),(R u107 Z1789 107),Z3417,Z4095⟩,⟨Z1039,Z2047,Z3686,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1107 82),Z2276,Z3800⟩,⟨Z335,(R u91 Z1277 91),Z2654,Z3943⟩,⟨Z624,Z1529,(R u124 Z3004 124),Z4027⟩,⟨(R u82 Z903 82),(R Z1904 u117 117),Z3498,Z4129⟩⟩,⟨⟨(R Z164 u2 2),Z1161,Z2339,Z3854⟩,⟨(R Z379 u16 16),Z1337,Z2756,Z3963⟩,⟨Z651,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3197,Z4061⟩,⟨(R u91 Z952 91),Z1958,Z3560,Z4147⟩⟩,⟨⟨(R u65 Z237 65),Z1200,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3902⟩,⟨(R u65 Z441 65),(R u91 Z1425 91),(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨(R u80 Z710 80),(R u34 Z1719 34),Z3331,Z4080⟩,⟨(R u82 Z999 82),Z2017,Z3632,(R u82 Z999 82)⟩⟩,⟨⟨Z307,Z1226,(R u59 Z2596 59),(R Z3922 u76 76)⟩,⟨(R (R Z536 u27 27) u43 43),(R u125 Z1493 125),(R u59 Z2926 59),(R Z4007 u117 117)⟩,⟨(R u80 (R Z824 u76 76) 80),(R Z1795 u100 100),Z3439,Z4101⟩,⟨Z1051,(R (R Z2063 u100 100) u112 112),Z3706,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1114 82),(R (R Z2302 u47 47) u61 61),Z3809⟩,⟨Z342,(R u18 Z1293 18),(R u124 Z2682 124),Z3948⟩,⟨Z632,Z1535,(R u124 (R u108 Z3111 108) 124),Z4031⟩,⟨(R u82 Z910 82),(R u34 Z1924 34),Z3517,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1179 u95 95) u119 119),Z2344,Z3868⟩,⟨Z398,(R u91 Z1381 91),Z2768,Z3968⟩,⟨Z657,Z1659,(R (R Z3201 u61 61) u64 64),Z4066⟩,⟨(R u91 Z963 91),(R (R Z1984 u47 47) u55 55),Z3591,(R Z4153 u117 117)⟩⟩,⟨⟨Z247,Z1211,(R Z2537 u117 117),Z3906⟩,⟨(R u65 Z449 65),(R u124 Z1438 124),Z2904,Z3988⟩,⟨Z724,(R u98 Z1740 98),Z3341,(R Z4086 u112 112)⟩,⟨(R u82 Z1010 82),Z2021,Z3641,(R u82 Z1010 82)⟩⟩,⟨⟨Z314,Z1231,(R u59 Z2609 59),(R Z3928 u76 76)⟩,⟨(R u91 Z555 91),Z1502,(R u125 Z2945 125),Z4011⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R u34 Z1815 34),Z3460,Z4106⟩,⟨(R Z1071 u117 117),Z2083,Z3741,(R Z1071 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
