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
private def s2577287 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469699) (lf 155655) (lf 155655)) (lf 123708011454623) (lf 15638012103) (lf 3162371)) (node (lf 43432789794827) (lf 129204361715851) (lf 14564368595) (lf 3277139)) (node (lf 47832447000599) (lf 32439284424723) (lf 139103322218709) (lf 85772107743256)) (node (lf 8043618171440365453450) (lf 68723570860077) (lf 132507057873069) (lf 1335397))) (node (node (node (lf 10134560903) (lf 13825253454) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 129206509461643) (lf 3522845)) (node (lf 113811198697607) (lf 15906218125) (lf 118211661586583) (lf 3342691)) (node (lf 1253401) (lf 12416622771) (lf 123709823844512) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 7852679251) (lf 119858445107246))) (node (node (node (lf 1006739467) (lf 15369715802) (lf 1006739467) (lf 1006739467)) (lf 1876149) (lf 1062970472097464460) (lf 3359023)) (node (lf 1543675923) (lf 35737416622125) (lf 14564384969) (lf 3309941)) (node (lf 7969822190145161576596) (lf 3691405335) (lf 15638225095) (lf 131951865233436)) (node (lf 87971601760398) (lf 106115221553312) (lf 16980549813) (lf 827446))) (node (node (node (lf 95117487743115) (lf 16912449637) (lf 95117487743115) (lf 95117487743115)) (lf 11879653513) (lf 63228026216531) (lf 3350935)) (node (lf 7748434236364146507923) (lf 132503030849705) (lf 121510733439179) (lf 86871082516496)) (node (lf 87421711769747) (lf 1531963) (lf 1925227) (lf 133051511095326)) (node (lf 35736342732817) (lf 1876173) (lf 2072795) (lf 133053390143546)))) (node (node (node (node (lf 1335431) (lf 1597541) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 15638012041) (lf 3293443)) (node (lf 96216999387275) (lf 7315234859) (lf 16443449557) (lf 3473755)) (node (lf 47832447049751) (lf 133602810945683) (lf 139103322218653) (lf 95667712540696)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 139104127393965) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 1400995) (lf 1679437) (lf 3490079)) (node (lf 7600842263877932630150) (lf 1360113478899417102) (lf 118761685827734) (lf 3457387)) (node (lf 119307280507029) (lf 12685090997) (lf 1859683) (lf 10940022812)) (node (lf 8117414157133615890572) (lf 1581121) (lf 16443662563) (lf 128654538260526))) (node (node (node (lf 10403029131) (lf 138553095848026) (lf 10403029131) (lf 10403029131)) (lf 30239724199943) (lf 13893189830) (lf 3522863)) (node (lf 3422773267) (lf 35737416622097) (lf 123709622493337) (lf 3252619)) (node (lf 32437673631771) (lf 35737953558553) (lf 15571108006) (lf 95668115193886)) (node (lf 18144022470673) (lf 680003) (lf 942135) (lf 16241279030))) (node (node (node (lf 95118293082253) (lf 138554169589866) (lf 95118293082253) (lf 95118293082253)) (lf 15637749897) (lf 133605092925651) (lf 3522881)) (node (lf 86321931657363) (lf 106114751766673) (lf 68725987057755) (lf 102264245534736)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 1630362445917274154) (lf 1335350)) (node (lf 53328528744465) (lf 43435608825863) (lf 1990843) (lf 117660629778496)))) (node (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (lf 123705863905425) (lf 58829979639883) (lf 3514795)) (node (lf 96217938927759) (lf 11879686315) (lf 9003002018649834406036) (lf 3375457)) (node (lf 87421443301511) (lf 1482805) (lf 9298167940976811344028) (lf 13087473688)) (node (lf 121506572230805) (lf 103916399599773) (lf 1657386792527921200) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 14362124374) (lf 84122371432583) (lf 84122371432583)) (lf 10773348927599370633250) (lf 6241755149) (lf 3227941)) (node (lf 97316511015049) (lf 97318524510351) (lf 53332287332377) (lf 3342701)) (node (lf 119309428007063) (lf 16443220149) (lf 827491) (lf 105563585773596)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 1099011914909499570) (lf 12482723894))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 783718705347707014) (lf 5302198289) (lf 3326259)) (node (lf 10403094675) (lf 62126769446957) (lf 15101272217) (lf 3375485)) (node (lf 32437539397643) (lf 106115288703129) (lf 1908841) (lf 13087522846)) (node (lf 35736342749209) (lf 1728707) (lf 16443449529) (lf 13087752250))) (node (node (lf 918828891648401546) (lf 32438747488267) (lf 133605092909203) (lf 3293509)) (node (lf 954848893111279762) (lf 132504104607913) (lf 68725987057741) (lf 117657408552976)) (node (lf 120409073885339) (lf 12550758555) (lf 1941613) (lf 1597603)) (node (lf 88521357631633) (lf 118210990497927) (lf 1135040162709586106) (lf 128655746220096)))) (node (node (node (node (lf 1543626759) (lf 16913031292) (lf 1543626759) (lf 1543626759)) (lf 8264866511433774596240) (lf 129206509478091) (lf 3211543)) (node (lf 113810124955787) (lf 11879686285) (lf 5839151127) (lf 3539297)) (node (lf 118208171532423) (lf 4094107701) (lf 6510288929) (lf 123155503644696)) (node (lf 121506572181645) (lf 139101174472877) (lf 16175136944) (lf 11677491246))) (node (node (node (lf 110511187435657) (lf 133055269191766) (lf 110511187435657) (lf 110511187435657)) (lf 1417385) (lf 13758980237) (lf 3211559)) (node (lf 792721505079378060) (lf 96768768688270) (lf 119311441764505) (lf 3457393)) (node (lf 101715631349897) (lf 3825655847) (lf 1876195) (lf 119857237147676)) (node (lf 720663361889681550) (lf 869298094524989600) (lf 16980549875) (lf 13825065014))) (node (node (node (lf 7453250302387237781643) (lf 15705350250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 7584096333) (lf 3391803)) (node (lf 14161207443) (lf 97318524526737) (lf 1558296054712647754) (lf 3539325)) (node (lf 50029859659787) (lf 12953526441) (lf 1908937) (lf 123155906297886)) (node (lf 53330676293663) (lf 1745091) (lf 16376332472) (lf 123157785346106))) (node (node (lf 25840603766799) (lf 102816082665643) (lf 7852433491) (lf 3359055)) (node (lf 17044108140563) (lf 8855234388183685070992) (lf 139103322218715) (lf 128652524994576)) (node (lf 120407194820747) (lf 35738222026797) (lf 110016382146554406048989228) (lf 14362632278)) (node (lf 106113677910169) (lf 14430036103) (lf 1711436585662906428) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 13490512009) (lf 3187075)) (node (lf 25840603750407) (lf 8633913990596238000266) (lf 14832804051) (lf 3293523)) (node (lf 30238650327059) (lf 63225878470707) (lf 123709890928797) (lf 86871619387416)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 139104396091597) (lf 1876131))) (node (node (node (lf 13355786375) (lf 15369617486) (lf 13355786375) (lf 13355786375)) (lf 417827) (lf 8634058124478226456770) (lf 3359007)) (node (lf 113811198828687) (lf 1433647) (lf 118761685926086) (lf 3342697)) (node (lf 31337759301653) (lf 12685058227) (lf 15101296800) (lf 133051108442136)) (node (lf 8117414157133615939732) (lf 9298023808194401697948) (lf 7852679219) (lf 123156980039726))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 1026919682631073954) (lf 1695823) (lf 3408175)) (node (lf 1812127763) (lf 62125695688749) (lf 119311441666201) (lf 3342709)) (node (lf 7969822190145161576584) (lf 3691307031) (lf 15638225063) (lf 133051376877596)) (node (lf 87421510402190) (lf 1597507) (lf 16443416757) (lf 1876022))) (node (node (node (lf 112709673787531) (lf 16913309820) (lf 112709673787531) (lf 112709673787531)) (lf 15637815465) (lf 50033618214931) (lf 3375425)) (node (lf 15944596496403) (lf 106114751783057) (lf 1810525) (lf 10939924496)) (node (lf 87421711769739) (lf 33539064487963) (lf 59930564976683) (lf 138549069316126)) (node (lf 53328528777233) (lf 1876181) (lf 2072763) (lf 138550948364346)))) (node (node (node (node (lf 1597575) (lf 1876163) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 1044953874296258696) (lf 3326211)) (node (lf 113809185431691) (lf 4094042157) (lf 14564368533) (lf 3490139)) (node (lf 84023517546404981246148614) (lf 837768498751226002) (lf 139103053717661) (lf 10200989720)) (node (lf 121506840682651) (lf 106115557187757) (lf 9298240007368016167084) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 1466531) (lf 6241755211) (lf 3522847)) (node (lf 1187857) (lf 1360113478899384334) (lf 118211594469526) (lf 3506539)) (node (lf 101715631349911) (lf 12416622741) (lf 13060808269526108487714) (lf 95667980976156)) (node (lf 1302559) (lf 11806208974138999439392) (lf 16443662547) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 15033213024) (lf 13624254603) (lf 13624254603)) (lf 10846928731713944436742) (lf 13893189774) (lf 3162419)) (node (lf 5570256915) (lf 62126769446959) (lf 14564368537) (lf 3342711)) (node (lf 50029859676187) (lf 35737953542169) (lf 127558517047462) (lf 10603642910)) (node (lf 35736342749213) (lf 811075) (lf 712759) (lf 16912449590))) (node (node (node (lf 112710479126669) (lf 133057014022256) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 118211795902611) (lf 3547567)) (node (lf 99516339626131) (lf 132504104607917) (lf 53332555816989) (lf 105562780467216)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 1630361895557480490) (lf 12483584058)) (node (lf 53330676293657) (lf 118211393167559) (lf 1925339) (lf 119859653066816)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 58829979607051) (lf 3547567)) (node (lf 113810124972175) (lf 12684992683) (lf 1761367) (lf 3408225)) (node (lf 118208171548823) (lf 3825639475) (lf 9298167940976811278492) (lf 113259898847256)) (node (lf 103914386186381) (lf 106115557138589) (lf 16175169768) (lf 11677384750))) (node (node (node (lf 92919001325703) (lf 15369683030) (lf 92919001325703) (lf 92919001325703)) (lf 1384611) (lf 7315496973) (lf 3260709)) (node (lf 97316510998665) (lf 97318524477583) (lf 53332287234073) (lf 3285391)) (node (lf 101715094446217) (lf 16443154581) (lf 860261) (lf 13087506460)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 2007157) (lf 12885426230))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 3288670247) (lf 7584096335) (lf 3408183)) (node (lf 14161191059) (lf 35737416572945) (lf 14564270233) (lf 3391869)) (node (lf 50031738724379) (lf 12953526453) (lf 1621353596925313064) (lf 113260301500446)) (node (lf 53328528793625) (lf 1859779) (lf 15638143161) (lf 113262180548666))) (node (node (lf 1171471) (lf 58827831894059) (lf 8929206034056162730178) (lf 3342661)) (node (lf 954862087250813074) (lf 132503030800529) (lf 68725987057693) (lf 119856431841296)) (node (lf 102815008776339) (lf 846779546229620890) (lf 68727060930667) (lf 13825064995)) (node (lf 106113677910173) (lf 14430101703) (lf 2072701) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 8265006124671624741008) (lf 113813212455051) (lf 3375389)) (node (lf 113811198697611) (lf 15906250925) (lf 119311441748167) (lf 3162467)) (node (lf 711652314142883974) (lf 7852204085) (lf 1585320401323098144) (lf 10201374744)) (node (lf 121508719730837) (lf 139101174472861) (lf 132506990739632) (lf 13087653934))) (node (node (node (lf 756688309946753158) (lf 138552827412566) (lf 756688309946753158) (lf 756688309946753158)) (lf 1482921) (lf 15906611405) (lf 3309863)) (node (lf 792721505079378056) (lf 96768768655502) (lf 123709622509769) (lf 3482023)) (node (lf 119309428007049) (lf 3825655831) (lf 1908965) (lf 123155772080156)) (node (lf 720663361889681550) (lf 106115490054320) (lf 16443662549) (lf 14362001462))) (node (node (node (lf 1155085) (lf 16107044965) (lf 1155085) (lf 1155085)) (lf 12416524455) (lf 7584096329) (lf 3473723)) (node (lf 12013756563) (lf 132503030849709) (lf 1558296054712647706) (lf 3383707)) (node (lf 50031738740763) (lf 12953526425) (lf 1908905) (lf 15369224222)) (node (lf 18143888220177) (lf 1679561) (lf 15571026104) (lf 15369453626))) (node (node (lf 43432789811215) (lf 96218878664843) (lf 7852466261) (lf 3457359)) (node (lf 17044108140551) (lf 8855301943827363070096) (lf 123709890977949) (lf 131951059927056)) (node (lf 120409073901723) (lf 35738222026781) (lf 110016824881924623227781164) (lf 14631067738)) (node (lf 123705863954585) (lf 7896134315035445444742) (lf 1711436585126035516) (lf 13826023502))))) (node (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 15638143177) (lf 3195139)) (node (lf 43433863667727) (lf 3288703019) (lf 16443416787) (lf 3359067)) (node (lf 47830836371475) (lf 92487031301390908245950482) (lf 139103322218701) (lf 10200834072)) (node (lf 1286173) (lf 68723839311925) (lf 139104396091565) (lf 15704342563))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 811043) (lf 8634058123378647646346) (lf 3408159)) (node (lf 6420178585566483398790) (lf 26941189316623) (lf 972895731106496662) (lf 3359083)) (node (lf 84122774184073) (lf 12148170901) (lf 15101264032) (lf 138548666662936)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 64329148424243) (lf 11677769774))) (node (node (node (lf 2885902347) (lf 131956025983066) (lf 2885902347) (lf 2885902347)) (lf 1368103) (lf 5302214671) (lf 3457327)) (node (lf 3422740499) (lf 35737416622121) (lf 14564384921) (lf 3162487)) (node (lf 7969822190145161560200) (lf 11437233557518980268054) (lf 15637995687) (lf 138548935098396)) (node (lf 1318945) (lf 581699) (lf 9298262528114529304756) (lf 15704342582))) (node (node (node (lf 95118293049483) (lf 131957099724906) (lf 95118293049483) (lf 95118293049483)) (lf 12416524425) (lf 102158438002440724053245970) (lf 3408193)) (node (lf 29139004497941) (lf 132504104607919) (lf 53332555817045) (lf 95667175669776)) (node (lf 102815008792731) (lf 33539064422427) (lf 1630362445917470794) (lf 11678277678)) (node (lf 53330676293661) (lf 1026937276964864194) (lf 1990891) (lf 13087801408)))) (node (node (node (node (lf 1204363) (lf 15704342595) (lf 1204363) (lf 1204363)) (lf 123708011454621) (lf 1663051) (lf 3350935)) (node (lf 87420906365063) (lf 7315234829) (lf 16443482325) (lf 3539291)) (node (lf 87421443301523) (lf 1089970077883973778) (lf 139103053652125) (lf 102264782405656)) (node (lf 86322065875085) (lf 106115557187741) (lf 9298226494919463764140) (lf 16241680498))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 1859747) (lf 893005) (lf 3178789)) (node (lf 97316511015053) (lf 1360112928808026126) (lf 1777753) (lf 3539307)) (node (lf 101715094462601) (lf 16443187381) (lf 16309379299) (lf 10469425180)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 134706483716307) (lf 133052584837166))) (node (node (node (lf 10403045515) (lf 15369764960) (lf 10403045515) (lf 10403045515)) (lf 11745435815) (lf 13893157006) (lf 3277107)) (node (lf 5570453523) (lf 62125695688721) (lf 15101272265) (lf 3187075)) (node (lf 32437539397651) (lf 35737953443865) (lf 15570878630) (lf 102265185058846)) (node (lf 53328528793629) (lf 1630403) (lf 205616325509174) (lf 105565599039546))) (node (node (node (lf 112711552966797) (lf 138554572243056) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 133605361377491) (lf 3178821)) (node (lf 99516339658901) (lf 132503030833297) (lf 68725718605853) (lf 13087408144)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 15906726115) (lf 12886237248)) (node (lf 53330676293649) (lf 13893181639) (lf 1925307) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 99739700883462732043010058) (lf 3383707)) (node (lf 113811198713999) (lf 15906218155) (lf 5973401683) (lf 3490145)) (node (lf 118207768879239) (lf 4094074931) (lf 9298154428528259072156) (lf 117657945423896)) (node (lf 121506572230797) (lf 139101174472885) (lf 132506990739632) (lf 102266258800686))) (node (node (node (lf 110511187370119) (lf 128657222615126) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 14832738507) (lf 3309861)) (node (lf 6493974569610265067656) (lf 96218744414351) (lf 123709622509781) (lf 3375473)) (node (lf 119307280490633) (lf 9002857885867424759956) (lf 893029) (lf 113260167282716)) (node (lf 88521357615255) (lf 11806208974138999439392) (lf 68727329415221) (lf 548918))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 3825541159) (lf 6510206993) (lf 3211577)) (node (lf 10403111059) (lf 62126769446929) (lf 8265118743802991411352) (lf 3416479)) (node (lf 32437673615379) (lf 12416622745) (lf 1974505) (lf 117658348077086)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 16376463576) (lf 117660227125306))) (node (node (lf 17043571204107) (lf 58827831861259) (lf 8043744303020015894674) (lf 3162443)) (node (lf 954862087519248530) (lf 132504104607889) (lf 123709890978005) (lf 123154966773776)) (node (lf 120407194820755) (lf 1548349) (lf 68726792478797) (lf 13825761358)) (node (lf 123705863954589) (lf 118211393151111) (lf 1711436585663037532) (lf 133053792796736)))) (node (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 8265006124671490523280) (lf 129207314800843) (lf 3391773)) (node (lf 96217938911367) (lf 12684992653) (lf 119311441748119) (lf 3195235)) (node (lf 963853893275631750) (lf 7852236853) (lf 123709890961569) (lf 15369175064)) (node (lf 121508719730829) (lf 139100905971869) (lf 1990771) (lf 113261375242286))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876137) (lf 14832738445) (lf 3244331)) (node (lf 792721505079361672) (lf 96218677297294) (lf 15101272279) (lf 3539313)) (node (lf 6789122479188201341064) (lf 30239992635415) (lf 1941733) (lf 15369207836)) (node (lf 87971601793174) (lf 106115490054304) (lf 16443662517) (lf 14630469686))) (node (node (node (lf 9887797121270329483274) (lf 16108003440) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637749927) (lf 7584096273) (lf 3506491)) (node (lf 14161240211) (lf 106114751783081) (lf 1558296054712582170) (lf 83572547584016)) (node (lf 50031738707987) (lf 12416524441) (lf 16175145161) (lf 128653464518686)) (node (lf 35736342732825) (lf 1745097) (lf 2072819) (lf 128655343566906))) (node (node (lf 43433863553039) (lf 102816082649227) (lf 7852499029) (lf 3490127)) (node (lf 30238650343447) (lf 1466419) (lf 121510733455517) (lf 133050571571216)) (node (lf 8043618172539944263826) (lf 68723839311931) (lf 139104396091627) (lf 15033172003)) (node (lf 106113677910161) (lf 729161) (lf 16980484317) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 14564270217) (lf 3260675)) (node (lf 87420906365067) (lf 4094009387) (lf 14832836821) (lf 3391835)) (node (lf 30238650327047) (lf 102816485367955) (lf 123709890863261) (lf 10939990040)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 132507057627309) (lf 15704809578))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 8634058124478159274122) (lf 3473695)) (node (lf 7600770206283894702214) (lf 1360113478899417126) (lf 118761685926038) (lf 3391851)) (node (lf 101715094462613) (lf 16443154611) (lf 123709823844512) (lf 86871887822876)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 7718199347) (lf 15369355310))) (node (node (node (lf 9597722763) (lf 133055537627226) (lf 9597722763) (lf 9597722763)) (lf 30239724216359) (lf 1504245711217672206) (lf 3506479)) (node (lf 5570224147) (lf 62125695688745) (lf 15101272277) (lf 3211639)) (node (lf 1269787) (lf 1515577) (lf 15571108038) (lf 10940039198)) (node (lf 18144022470681) (lf 614467) (lf 942167) (lf 16107044918))) (node (node (node (lf 112710479093899) (lf 133056611369066) (lf 112710479093899) (lf 112710479093899)) (lf 15637881001) (lf 120410953392339) (lf 3506497)) (node (lf 46731190542357) (lf 132503030849681) (lf 53332555817037) (lf 9664118800)) (node (lf 120407194837147) (lf 1414163272303001642) (lf 1630362445917470762) (lf 442403)) (node (lf 35736342700049) (lf 1630279) (lf 1990875) (lf 113262583201856)))) (node (node (node (node (lf 1335435) (lf 15705071722) (lf 1335435) (lf 1335435)) (lf 106113677861009) (lf 58829979623499) (lf 3482023)) (node (lf 113809185431687) (lf 90673421238059478307651596) (lf 14832803989) (lf 3318163)) (node (lf 118207768879251) (lf 1089973376418857106) (lf 9298167940976811344076) (lf 105563317338136)) (node (lf 103914386186389) (lf 103916399665309) (lf 1974385) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 434217) (lf 630797) (lf 3195173)) (node (lf 88520417992841) (lf 97318524510375) (lf 53332287348761) (lf 3260781)) (node (lf 119307280507017) (lf 12685058197) (lf 8929278099347788546210) (lf 102265050841116)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 16309313747) (lf 138550143057966))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 11745419399) (lf 113813011087502) (lf 3309875)) (node (lf 10134659219) (lf 35737416605713) (lf 123709622395033) (lf 3219847)) (node (lf 50029725442067) (lf 11511025036863824265240) (lf 15168225446) (lf 105563719991326)) (node (lf 18144022437905) (lf 1663171) (lf 16443580633) (lf 12482797626))) (node (node (node (lf 774704907479523466) (lf 138554706460786) (lf 774704907479523466) (lf 774704907479523466)) (lf 58827831877675) (lf 120410953375891) (lf 3260741)) (node (lf 117108525703317) (lf 106114751733905) (lf 68725987057749) (lf 113259361976336)) (node (lf 120407060603019) (lf 12685107371) (lf 130307900137643) (lf 1335363)) (node (lf 88521357631641) (lf 14430052551) (lf 1794235) (lf 15369502784)))) (node (node (node (node (lf 873787397950750854) (lf 16912449603) (lf 873787397950750854) (lf 873787397950750854)) (lf 7084274890716363292816) (lf 120410416455883) (lf 3326221)) (node (lf 96217938911371) (lf 12685025453) (lf 5973401623) (lf 3514795)) (node (lf 118208171532435) (lf 7852171315) (lf 1843297) (lf 119856968712216)) (node (lf 103914386137229) (lf 106115557073053) (lf 16175169712) (lf 105564793733166))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 1482915) (lf 15906480331) (lf 3326245)) (node (lf 720655664502898824) (lf 96768768688294) (lf 14564384981) (lf 3408241)) (node (lf 119309428007061) (lf 3825655859) (lf 958565) (lf 117658213859356)) (node (lf 88521357582479) (lf 106115288670369) (lf 13724904574675183108148) (lf 1597494))) (node (node (node (lf 13624500363) (lf 15704342629) (lf 13624500363) (lf 13624500363)) (lf 3825606697) (lf 7583948817) (lf 3359035)) (node (lf 12013723795) (lf 106114751783085) (lf 1794139) (lf 3506557)) (node (lf 32437673615371) (lf 106115288604825) (lf 16175145161) (lf 119857371365406)) (node (lf 53328528793617) (lf 1679555) (lf 16376463544) (lf 119859250413626))) (node (node (lf 17043571204103) (lf 90068884478223274941366282) (lf 8929206032956583854226) (lf 3293515)) (node (lf 1237015) (lf 7084346957107568115856) (lf 123709890977997) (lf 15369109520)) (node (lf 102815008776331) (lf 35738222026805) (lf 68726792478765) (lf 14362001443)) (node (lf 88521357598865) (lf 13893165191) (lf 1711436585663037500) (lf 138551351017536)))) (node (node (node (node (lf 9597689991) (lf 123159127523406) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 120410416439435) (lf 3490077)) (node (lf 113810124955783) (lf 15906349229) (lf 119311441649815) (lf 3309923)) (node (lf 963857191810515078) (lf 7852171285) (lf 15101296856) (lf 128653061865496)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 7852679267) (lf 117659421818926))) (node (node (node (lf 900812294652502150) (lf 14630559834) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482925) (lf 15906480269) (lf 3375405)) (node (lf 1204243) (lf 1450033) (lf 123709622509721) (lf 3277173)) (node (lf 7969714099905612644488) (lf 3691405351) (lf 2007269) (lf 128653330300956)) (node (lf 87971601793166) (lf 106115489988768) (lf 16980549845) (lf 15033172022))) (node (node (node (lf 86321394720907) (lf 16242221170) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 1728595) (lf 3522875)) (node (lf 14161436819) (lf 97318524493969) (lf 1558295504352788506) (lf 85771570872336)) (node (lf 50031738707979) (lf 864792845361676440) (lf 16175145129) (lf 131951999451166)) (node (lf 53328528777241) (lf 1745101) (lf 2072811) (lf 131953878499386))) (node (node (lf 25840603750411) (lf 129205167055019) (lf 7852433429) (lf 3162451)) (node (lf 47830836387863) (lf 32439284441139) (lf 121510733389981) (lf 138548129792016)) (node (lf 8043618172539944263818) (lf 68723570860085) (lf 132507057873101) (lf 15033720928)) (node (lf 123705863954577) (lf 14564270279) (lf 139104664527037) (lf 14362894422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5a438c46d0945 0x1baa439c2cd05aa 0x21ce43986e50596 0x198c311c6db0c45) (w 0x198a43bc1ad10eb 0x21d41d848798db6 0x21f60ad81ac90f7 0x19a243fc0950895)) (q (w 0x184433346698c26 0x1132440c6290766 0x56c3ec4883804a 0x221e2968546910b) (w 0x1902444c4c307c9 0x188c348488b8db6 0x223e039844a911b 0x1b8232bc6db0cad))) (q (q (w 0x224e3af889188ba 0x1122320c8790c81 0x144226489587e6 0x2266026844a912f) (w 0xaf2315c6130c55 0xb2c1d9489b84fe 0x191435d8626913b 0x22861bd8740913f)) (q (w 0x764451c15b035d 0x229e13982a8914b 0x22a60ec81d50de9 0x192a455c1ff0381) (w 0x8c4182862d0d9a 0x22b61be83ac8c97 0x6c2457c89f035d 0xc2a458c1d301fa)))) (q (q (q (w 0x195c33148b38642 0x22de10081c0916b 0x1a4a45cc4cf0a49 0x149245dc6d30daa) (w 0x44c0e048bd89a2 0x1e7c08981bc917f 0x28c40d48c18e92 0x230e0de81bf0226)) (q (w 0x5a462c0a3037d 0x1ee2463c7ff0ef2 0x5a464c7930146 0x1e4440c87af012e) (w 0x1a5634b86949197 0x1aec33d48cd8cce 0x233e17883c08cf7 0x199233ec6970cf9))) (q (q (w 0x5a468c6d30daa 0x1a12469c16b02de 0x235e34888d58db6 0x196246cc6110cb9) (w 0x237631288db8daa 0x1f5a46cc8d90d15 0x234e3e8876b11a6 0x1dee401877b002d)) (q (w 0x234c0b8816902da 0x200e46a86d082e3 0x234e3c88819002d 0x1db63f2876d002d) (w 0x1dfe3bf8807002d 0x1dae3e8876b002d 0xef41e08297074d 0x141428083e491bf))))) (q (q (q (q (w 0x222625c88888a03 0x1e8a322c60f0c89 0x5f2470c81f0146 0x5a0bec17f001a) (w 0x1e0e1f2817f8f06 0x238e3f485cb0f65 0x23963a585cb0ea9 0x1da63db8769002d)) (q (w 0xae2324c6130c91 0xb5c1df48e784f6 0x1f2a475c39911d3 0x1b5436948ed8b96) (w 0x184630886288da7 0x90a314c4c50bb1 0x2640df48ef84ba 0x1ebc16b824291e3))) (q (q (w 0xae2479c8630f22 0xb743d748f58146 0x1de412148f391e6 0x19b41ea47799066) (w 0x218c3c8824291ef 0x8c430686368f23 0x18de04b81be8c1b 0x5cc431c10d0379)) (q (w 0x14fc2de88ee91f3 0x23be11385d90bb6 0x70a466c8cd0761 0x12aa47dc177012e) (w 0x70a47ec3cd07a2 0x236c32948ff8146 0x24060ba81bc8ca7 0x1a1a33cc6db0cf1)))) (q (q (q (w 0x140428f49038daa 0x241e2aa886c920b 0x136a484c3f30899 0x16e42ea446188c2) (w 0x243633d86269217 0xefa487c555106d 0x244e1cc891185d6 0xcbc247819b01e9)) (q (w 0x112402880a4922b 0x33c48a40a5889a 0x13dc0be8058922f 0xdec3a24919886a) (w 0xdec3f0491b86fa 0xe1c3d7491d8e86 0x22040d8491f8e56 0x1d943cd80169243))) (q (q (w 0x1fec3ba80169247 0x249613e82b88eeb 0x249e155889f0361 0x24a625c846b094d) (w 0x24ae29d853f0bad 0x1ae2496c4050b31 0x13b441e460f8c1e 0x1a9235cc73b10aa)) (q (w 0xfdc22646a58db6 0xe0c139836a87ef 0x24be2b885968db7 0x1292498c3f50899) (w 0x97c17b446788ce 0xf341e784489267 0x24de46883ae926b 0x6f249cc6a50da1)))))) (q (q (q (q (q (w 0x99c205493b82c2 0x24fe19483a6927b 0x5a4a0c45d106d 0x20da4a1c119022e) (w 0x14f42c649458b2e 0x252645a8368928f 0x1b34300494b875e 0x8c4001862d129b)) (q (w 0x254615f8596929f 0x4f24a9c2730559 0x122c07a49558162 0x2566203803c92af) (w 0x256e15486410761 0x180630186010005 0x1662301c6d30d6d 0xa44141495d85ca))) (q (q (w 0x196436a864292bf 0x258645a83ae8cb3 0x1ec245ac8b506d5 0x184c32f49638692) (w 0x197e1c187388c27 0x7024b2c6570da1 0x115c4284967813e 0x25ae22e86ee92d3)) (q (w 0xaf24b6c45d104d 0x11743af496f84d6 0x25064a086f092e3 0x25ae40f896b104d) (w 0x12924b9c3eb0891 0x25d600a8889021e 0x196c4bbc6bb0d51 0xa4c14b82b892f3)))) (q (q (q (w 0x25f612c82b892f7 0x15a24bfc30306d1 0x25e41b5498184e6 0x1b5435349798ad2) (w 0x19b4366867e8d4f 0x19b436686748cff 0x6f233ac3d5082a 0x13e428f49838402)) (q (w 0x261e20380bc930b 0x26263d582c90df5 0x26224c5c2a30596 0x15cc2fd498990e6) (w 0x263e1f9844e931b 0x1cc24c8c4f707c9 0x121c1f249938706 0x265e051844a932b))) (q (q (w 0xbea4ccc1750385 0x12ec1f2499b847e 0xfd425544b5896a 0x267e26683e4933b) (w 0xf924a8c57112a1 0xcb42e249a18906 0x26424d1c5d50bb6 0x98c2ed49a589ea)) (q (w 0x9ec17d825f134f 0x113a4d4c2bb057a 0x1c1c00b49ab8146 0x12f429247078e22) (w 0xf0419483be935b 0x185436885fa935f 0x26c601f80b68c2b 0x26ce04380b905de))))) (q (q (q (q (w 0xf54001894d0cd9 0xc2c19183bc8cdb 0xc044a7494d9166 0xe5c0cf49b585fe) (w 0x8cc00b49b780ca 0x175429f89a28467 0x26ee04381be9373 0x26f60df80d5116d)) (q (w 0x26fe1e082970779 0x1cda4e0c457106d 0x6fa4e1c82d02a6 0xfea4e2c08703fe) (w 0x233428d49c787fe 0x14441ef8512919b 0x144e23684a68a23 0x17624e4c1fb11f1))) (q (q (w 0xae24e5c5d504ce 0x223428d49cd85c6 0x3fc0d649cf835a 0x274e36a862493a3) (w 0xda44eac8dd035d 0x148a4ebc37d03aa 0x23741b549d9842a 0x277625e84a693b7)) (q (w 0x16324efc387075d 0x1854342458d8876 0x127c248461589b2 0x15cc2b244918942) (w 0x8c201803e93c3 0x16624f2c26513c7 0x8141de49e78aaa 0x1a1e4e9868693d3)))) (q (q (q (w 0x274e0ad84dd10fa 0x132626784c907c9 0x1372263c4c7133d 0x16324cfc4110296) (w 0x27ae2cc85930536 0x1aa635486bb0d11 0x16c235dc1490359 0x1c024f6c5d50a82)) (q (w 0xfa4f7c6dd0392 0x27c605e80b9003e 0x13724f9c3f30955 0x25f415e49f589d2) (w 0x113401380a492fb 0x226602a8898814b 0x136c46bc8d70a35 0x27e60fb81c093ef))) (q (q (w 0x1eaa4fdc167037d 0x58c39549fd88a6 0x27fe0e981df0e92 0x1c22500c39b0779) (w 0x19cc1ea4a0383a6 0x281604c844a8ce7 0x1492503c8d10bf5 0x22340d64a098422)) (q (w 0x1a6433489de9417 0x283e0e281be941b 0x2846251802d094d 0xef2509c38306d1) (w 0x7142914a158426 0x286617883ba942f 0x176a50dc4bd0a3d 0x28762ad854904b6))))))) (q (q (q (q (q (q (w 0xfea50fc5cb0f25 0x28862a38549005e 0x1d22511c5550ba9 0x250c0878a039406) (w 0x28963cd8765002e 0x1372513c15b06d9 0x19c41ea4a2982b6 0x28ae10085248ce3)) (q (w 0x7040b0808d002d 0x1cac37281631286 0x7940f688c10e92 0x1e6c3b281c503b2) (w 0x19fc1ea47658926 0x1a2e34b868a8cff 0x1a161d788790d09 0x113243cca0d0a35))) (q (q (w 0xfcc2514943813e 0x28b64b285f8941b 0x6ba517c5550b25 0xd241d94a3180f6) (w 0x94611382509467 0x171223ac3d108e9 0x8b429745c58a7e 0xfee1e683fa8a5f)) (q (w 0x11da186c22b0619 0x8a4141447787a2 0x11ce1e884728507 0xc2a187c22b061d) (w 0xf3c212430b8456 0x108e1e78422884b 0x162a213c3cf084d 0x8ac459458b8a7a)))) (q (q (q (w 0x26261d489889167 0x271a4afc22912bd 0x88413b49c7879a 0x10561e3841484ef) (w 0x16da299c5330aa5 0x88c18245538a6e 0x15ee29a857a860b 0x11922bcc5350af1)) (q (w 0x87c12544658792 0x896112852a8497 0x2532295c10f1251 0x88c32545b78456) (w 0x246628389188c97 0x21f2494c0971351 0x1824001494d839e 0x182e30580028c13))) (q (q (w 0xa302c6050005 0x18b411840038c0e 0x18b631782308c0f 0x8c2317c6310461) (w 0x18d411846318c66 0xa3e31f828e8463 0x17321eac66f07a9 0x1b2c2e646338d8e)) (q (w 0x173636285cc8c6b 0x187a30ec6d50c39 0x19ac310461f8d2e 0x18fe366869a8c43) (w 0x1a722e6c6cd0b99 0x1b3c302466b8d9e 0x18b6367862c8c0b 0x1aba317c6c90c5d))))) (q (q (q (q (w 0x1acc001466f8d66 0x18c635986308007 0x19da1eac6b307a9 0x1a3c34146778d1e) (w 0x182634786088d07 0x185a338c68f0ce1 0x198432846178cc2 0x182e330860a8ca3)) (q (w 0x5a113c227002d 0x8b400b4237846e 0x8a61148016845b 0x5a115c22b002d) (w 0x1dbc00b4235846a 0x1a3e3c080168cc3 0x5a34bc747002d 0x1e2c00b469b8f1a))) (q (q (w 0x1abe39480168d3b 0x5a359c787002d 0x2412140178dc6 0x3e00782428013) (w 0x90a009c0130485 0xf2c11242438ee2 0x202c0bf42258a62 0x14be29c852e82ff)) (q (w 0x1982116c3d30459 0x202434743c38786 0x90e40582428cc3 0x1a6a347c7510d2d) (w 0x204c34e4697902a 0x1a7639986ae8d37 0x5a357c80f0d65 0x10f448c40178dda)))) (q (q (q (w 0x1b1646d83688d67 0x2532363c1531425 0x8aa364c6bd0c56 0x2742365c00f0012) (w 0x7d4384874902b6 0x148a366c1c5040e 0xdec1d746cf89c6 0x1b8e1b285688dab)) (q (w 0x1892394c687035d 0x24340d746c58d8a 0x51c0df4733888e 0x10923a3c4dd00e6) (w 0x1134224876f80a2 0x1e06263851e8ee3 0x164c2cc829b128d 0x1e2e34384de8f0f))) (q (q (w 0x1eaa3c6c40d0895 0x1b442fd85731446 0xe0c0a984dd11aa 0x121c281848d0e56) (w 0x2026208879509c6 0x54c2fd880309b9 0x274a405c38309da 0x1d2438484ed01fe)) (q (w 0x83410082130e56 0x16ec511490d838a 0x6fc02381a09233 0xe5c1df494782c6) (w 0x1e744048780929b 0x1e9c1f285e50f52 0x17a42ee87af0f36 0x11223c0c5e70f42)))))) (q (q (q (q (q (w 0x184c36382fd13da 0x1eac2b985fb0db2 0x24643d4840d0706 0x1ebc241848d09c6) (w 0x1e5a404c5030e56 0x71448682bf0762 0x1eac33485250b2e 0x13742b885730d1a)) (q (w 0x54c3cf88091016 0x120c3958a0d0706 0x1ebc3d484e30a06 0x17943c084c70a3e) (w 0x17743cd87a707ca 0x179c3d085e90f2a 0x2026276899e8f03 0xec2052c0a50a99))) (q (q (w 0x36423a4919940e 0x141c10585229353 0x180e30185f693a3 0x103420888950f39) (w 0x284e15f83b093db 0x248a4eac9d506d5 0x28d600780130012 0x27aa51bc0070301)) (q (w 0x287c3cf4a398aaa 0x149451ec4bd1477 0x1ea44f68a3a947f 0x15c415f89189483) (w 0x24662aa85930b32 0x1cac3d585731015 0x1ea43d385071472 0x15cc3d54a438f5e)))) (q (q (q (w 0xdf4276880b1232 0xd2c1a6864a948b 0xebc13784630692 0x198c1b5836909be) (w 0x188c0ad88db1206 0x7d436687490c4a 0x1e5c1be8a450e56 0x13443cf8709121a)) (q (w 0x2904521851f1436 0x1ebc3ca8a3f038a 0x16743d285dd0bd2 0x118e3c085e50f52) (w 0x118c366c5e70f41 0x1cae1fc84aa88c7 0x136a3c0c375077d 0x104430a490d9006))) (q (q (w 0x171c3cf46158ae6 0x290634384da947f 0xe0c0a9890d0bf1 0x19ee33d8446921b) (w 0xed636c86690769 0x17e436385a509b5 0x6b443a83ae8b4b 0x1eb42e487929487)) (q (w 0x89a523c463148b 0x1444914a49804e 0x292e04681c09247 0xbe2486c4ed1219) (w 0xbe61e083bd052e 0xefa526c6d30bed 0x1b1a527c2eb0716 0x13b42d385a1145a))))) (q (q (q (q (w 0x294622f84a68b4f 0x294e1a385b30bb1 0x169627681530b49 0x29560a584ed09b5) (w 0x6a40d280d101e5 0x296601484aa94af 0x233251ac7a71469 0x19fc2324a5b83ca)) (q (w 0x297608984a68cff 0x142e285850d07c9 0x1ac2286c2690285 0x7ac1d746b18c1a) (w 0x29862b985f494bf 0x11da3b2c7650e11 0x298e25484a301b2 0x29961f785570a8d))) (q (q (w 0x1d92533c2f5077d 0xfbc2a3476583d6 0x29ae065846494d3 0x1a7a536c1130951) (w 0x32c11284650d06 0x1a944fa84d90aca 0x32e2fa86d111aa 0xafc17a83b30f2d)) (q (w 0x1a342cb86e50cd2 0x136228cc51908aa 0x1a0428c89f514d6 0x1e94065857507aa) (w 0x16621eac4110f32 0x8241df451985ea 0x1a0e1c9800e8aeb 0x289408c81151405)))) (q (q (q (w 0x1a8e30686a28f33 0x1e962fc88bb0a35 0x22ee2a784010a91 0x12a2501c37b14b5) (w 0x8342914a2587f2 0x29be37184dc94d7 0xef40a189170289 0xf741f78a62922f)) (q (w 0x155e2ab878694e3 0x29040d64a7387b6 0x183630686c29483 0xf9253ac347075d) (w 0x9da27ec4ff09fa 0x289213bc62f0c7a 0x7a4372462f8232 0x6fc3cc8709010e))) (q (q (w 0x1e7c3a481bd1182 0xbc128463d838a 0x12a2460c5490a8e 0xeca512c3ef0982) (w 0x15fc2c94a77868e 0x130425b83e494f3 0x29f62ac854694f7 0x2882534c55914d1)) (q (w 0x29da53fc54707fe 0x132c1f24a778cd2 0xd6c1e044cb89a6 0x2a0624689a289a7) (w 0xef2541c5551446 0xd6c2ed4a8586b6 0x2a261be83ae950f 0x942545c37d0761)))))))) (q (q (q (q (q (q (q (w 0x12a42a5802b04b6 0x24822a5c3ef0bb6 0x12f451f4a8d80f6 0x2a4612f8598951f) (w 0x16062c98581146a 0x157c2ca825f0bb5 0xf74523457d8afa 0x2a56271851e9527)) (q (w 0x241254bc4351435 0x15544fe490594e2 0x2a661be88cc93fb 0x17e254dc5e51489) (w 0x10144434937926e 0x15642ea43ff87fe 0x1a6453b85d6880b 0x7ac51a851b0b7a))) (q (q (w 0x1e5c15f82ed05e6 0x1eac37285190b32 0x221e522845308aa 0x166a342c37d0d09) (w 0x1c2253bc58705da 0x13a425684c5110e 0xdf448c4a9d93fa 0x1ebc54e8a3a953f)) (q (w 0x17745224a9d8f46 0x28d254eca9d1543 0x1e1c2c9835d0b0e 0x1ebc27488870e12) (w 0x32c2b883d48b0f 0x29142ce84b30962 0x1b92065c4e90822 0x28d422a878714ee)))) (q (q (q (w 0x161c065870906ba 0x176c1a385bd0926 0x17542d984530f56 0x29143d487af13fa) (w 0x27f42ea40cb9476 0x291454e80cb0b72 0x6b2065ca9b0f46 0x5bc0d043d581fa)) (q (w 0x291406586cc8963 0x32c2ac84628197 0x247c49b44b3948a 0x71410582150f2e) (w 0x1ebc22b86e50a4a 0x176c1a385d50b66 0x32c23184cd0966 0x160453944b3948a))) (q (q (w 0x15742ea85db0b7a 0x118c26684b30f56 0x133454a80cb148a 0x12ce0658a4508c6) (w 0x133425985b90809 0x32e52280cb08c6 0x1692202c4190891 0x105c44a44b38706)) (q (w 0x16061f985468abb 0x27fc04987990381 0x7a43a4863d0dca 0x6fa2c3c1c503a6) (w 0x124c2c345a58126 0x18f62e185d88b0f 0x1b361fa88830951 0x225436689230899))))) (q (q (q (q (w 0x36425446e587e6 0x1b9650683f30dca 0x1d261ee83eb14c5 0xfcc226802704a1) (w 0xc4c325479984ba 0x1e844f68a6e910f 0x15cc2f485e70f2a 0x17ec34886a511aa)) (q (w 0x1ea42b986930da6 0x154a3cac7af1476 0x28d2360c6710d82 0xef414b82630b7a) (w 0xd6c1e08a870bb2 0x1d943848797098a 0x1e7450f879f0b0e 0x27a22c3c1c50196))) (q (q (w 0x161c28d476586b6 0x29143d18a9b0f2a 0x161e52285dd0f56 0x28ea3cac4351329) (w 0x32c3ce84ad0dca 0x183630685528dcb 0x17d418e847b0d81 0x1b942c3431d8bf6)) (q (w 0x10de21b859288f7 0x29ec2c3c555112a 0x32c3ce87a70f36 0x1602372c47b1476) (w 0x15545118a0d0b5a 0x155e2ab83e48f2f 0x291423d86e50f2d 0x129a23dc0cb0f3a)))) (q (q (q (w 0x11ec51d46e588e2 0x22543b7844c88f7 0x1540df476f87e6 0x1ea6191830a8f2f) (w 0xefa21bc4370f0d 0x10d44d047ab83e6 0x16043cc854e923f 0x32c3ce879987e6)) (q (w 0x1e842f5852f147e 0x1e6c3d1847b09d2 0x1e842f387af0f5a 0x1e8c23d87af09d2) (w 0x1e86240847688f7 0xfcc25480d91419 0x37406a89f28f47 0x156c1ae85da8f5f))) (q (q (w 0x26861f68a7c9247 0x11ea4f6c25904a1 0x2224536447b9542 0x14944e884c693fb) (w 0x11ec105879b0f4e 0xfac23884a293ff 0x28ee547847a943f 0x11ec28f8a3d08f5)) (q (w 0x29162638524947b 0x28f4283879b0f4e 0x1564052479b88f6 0x291c3cd81f507da) (w 0x27fc065879d08f6 0x145421a8894814b 0x2a4c51d851f014a 0x1e6e23d80cb0f3a)))))) (q (q (q (q (q (w 0x28fa3d3c8d906d5 0x1384251479b8f36 0x32c3ce83eb0892 0x147c51f847b148e) (w 0x32e23d879b1476 0x2a4c28a84cd0a3d 0x1eb423183db014a 0x1eb42f3847b0196)) (q (w 0x1762052caa10196 0x12341f240cb8b82 0x148c266850088f7 0x1ca4404448d8a4a) (w 0xf9421d859289c3 0x1e761ac85da8f37 0x17123d6c04700dd 0x24c0e044898912))) (q (q (w 0x28ee0a984da93ff 0x28f601580d9044d 0x1b9a51fc4550f71 0x13a454c4a4788ba) (w 0x29be22987b894db 0x1f1a53bc1610ed1 0x12fc2544a7d88ae 0x2a4e22b86e6951f)) (q (w 0x11543df4a958f72 0x2a6e22e87c69533 0x2a763e384530f7d 0x233243cc4f310f1) (w 0x1b9a550c38709e6 0x24c5234aa388aa 0x23240488aa2954b 0x103444a4aa78f26)))) (q (q (q (w 0x2a965528a6e9553 0x8a2555c37b0761 0xe0c2fd4aad80a6 0x2ac613582b8955f) (w 0x29da559ca6f0f8d 0x281c5454a7782c6 0x2ade52387c6956b 0x182a551c1f11545)) (q (w 0x17e255cc15502ae 0xe161c283af0636 0x2aee1be88b51515 0x140e283850307c9) (w 0x1da2501c4eb1405 0x2af63e18013001e 0x27b601382b313d9 0x2af255fc4eb13ed))) (q (q (w 0x148c3df4abd8012 0x264624389909583 0x257e15d895f0579 0x131a184c3090b61) (w 0x9342a44ac394f2 0x2b1e0fa81be958b 0x28c2264ac982ca 0x26a624089a89597)) (q (w 0x2b360bb81730ed1 0xf0255ec7c31579 0x2b461778acf86ae 0xef244cc8990ed1) (w 0x2532569c39306a2 0x2744264494d85d2 0x2b5e0b481a295ab 0x278a56cc3930779))))) (q (q (q (q (w 0x278e05b80b904c2 0x2b6e1cb83931579 0x6a256bc0eb15ad 0x1da256ec1a501a2) (w 0x12a256fc08f0116 0xf02570c1c10052 0x93415b4ae383fa 0xe2c1c48abc95cb)) (q (w 0x2ba60a986da95cf 0x2262575ca930f8d 0xd5c55e489981aa 0x52c0d74aed86a2) (w 0xd24262871895df 0x2bce0f1872695e3 0xe0c36d89651319 0x2a0654085d492cb))) (q (q (w 0x25c637089710eb1 0x12a257ac3270619 0x266251ec4a3147a 0x22d41d84999822e) (w 0x2be63d084a895ef 0x8aa57dc1190efd 0x14c4af422b81ae 0x45c4804afd857a)) (q (w 0x2bfe22b86f49203 0x2572143c287129d 0x89c15e494f8aaa 0xf3c4d5495d8452) (w 0x28c4984b01879a 0x46408b877a9263 0x153c12e82509607 0x7ac38b42518a8e)))) (q (q (q (w 0x2bc657887be84bb 0xfd44ce84810951 0x2c1632c83668903 0x1c1a583c1170379) (w 0x153a584c715022e 0x5e40df4b0b87e6 0x2c3e1f98250961b 0x164257ccaf90955)) (q (w 0x17642a885b30c06 0x14ec2c046038bb6 0xb2c5194b118a72 0x190632082a69467) (w 0x17e2589c40d0ad5 0xa42a74a5394a6 0x25441d84027804e 0x2c562aa854892a3))) (q (q (w 0xbfe17f837f06cd 0x61a58bc163037d 0x1ba2071c14f01c6 0x114c3f3414f88ae) (w 0x2c6e22a86fa9633 0x2c7603e80850dc1 0x2c743a980790ddd 0x2c7e57f881e963b)) (q (w 0x1baa590c4530fe5 0x2c8e3f6874f03ae 0x2c963a984530eb1 0x1ee2593c4531045) (w 0x172c4174a9d953a 0x2cae279851a9653 0x20ea596c0fd1241 0x2ca43df48ed91da))))))) (q (q (q (q (q (q (w 0x2c96592875e9653 0x1d7c597c4530ea5 0x3c00486969663 0xb5c0044b3390be) (w 0x243b54b3585ba 0x70259bc7db001e 0x218a59cc111013a 0x89c15b417582ea)) (q (w 0x90c00780090452 0x2cf6229869a9677 0x114c42e4b3f8eea 0x1345244b419046) (w 0x2cda524c2b9056e 0x17a41864b378026 0x114c3e94b4386e6 0x2cee0098b3a968b))) (q (q (w 0x1a3a5a3c4570ea5 0x4c3ad8009001e 0xed44c64b498eb6 0xed61c381e109da) (w 0x1db25a5c4570dc1 0x11543f64b4d813a 0x27411b4b4f8dd6 0x25c5a64b51812e)) (q (w 0x2d4e22a86ea969b 0x1f9a5aac8bb07f5 0x96c15b4b5396a6 0x7dc5254b5784be) (w 0x2d6e1f3854e96b3 0x209a5aec035027d 0x11544144b5f88aa 0x25b622a896c96c3)))) (q (q (q (w 0x2d8e27484eb0e89 0x1f640bb81730efd 0x2d9e22e86e896cb 0x20745b4c4531089) (w 0x2a6625e8a9896d7 0x14925b6c161160d 0x5cc5834b6f896a 0x24404b8016960f)) (q (w 0x2c643f94b71813a 0x2dce22986fa9633 0x13641f3867b0d11 0x1e8c2e985808cf7) (w 0x46401481c296eb 0x1ce4279884896ef 0x115440e4b6396c6 0x2be62f48af896f3))) (q (q (w 0x2dee1b980d71685 0x4f25bec5250f7d 0x444019814312ae 0x2dfe1b882bc92af) (w 0x1c4a5c0c4570e25 0x15442a44b8388aa 0x2e1e130813c970b 0x67c0d1843d00e1)) (q (w 0x2e2657f885080e3 0x11543784b8b903e 0x2dce5b986ee971b 0x2e3e5c5896d92da) (w 0xf761ed83dd0a29 0x148a35ccb630d71 0x14a45c24b6387ba 0x2e461ac83c0970b))))) (q (q (q (q (w 0x46a5c9c5730eb9 0x1522508c4a71422 0x2e562f685e90a5e 0x2e5e012802b0575) (w 0x14925ccc4c70bb1 0x13c1414b9b838a 0x96c11c8b570576 0xe409f423984be)) (q (w 0x2e7610a852496af 0x16625cfc5550b29 0xb842cc4ba18abe 0x1d2c2e487609747) (w 0x2e9e2088756974b 0xc125d4c41109b9 0x18ec327824b045e 0xdac00d80c90c12))) (q (q (w 0x195c15382a906ce 0x9cc1d686631116 0xaa4021836a845f 0x198c021c88b0cae) (w 0x8be13983ad045e 0x159a021c2730085 0x13a43ab456784e6 0x2eb62ad85489757)) (q (w 0xfee1fd800708e9 0xe925d7c0550305 0x28f21d1c3a3047e 0x2d1c3af43a5805e) (w 0x2ec62298720968f 0x2ece16b83990775 0x1d7a5dac04f056d 0xe4c5a44bb788a6)))) (q (q (q (w 0x26c4844bb9872e 0x2ed65da82ba9777 0x2d225dec4c90a49 0x2d225dfc2f105d6) (w 0x25725e0c35906a6 0x71c1ea4bc3822e 0x249604b892487ab 0x2f161ad838d0779)) (q (w 0x1d625e3c4030079 0x22a645486e103da 0x2f2617882eb1579 0x2f2455e82e9156d) (w 0x2f2c1778a469797 0x2af25e5cbc90f8e 0x2ef25e6c2e905de 0x2143dc4bcf8a0e))) (q (q (w 0x264625d899097a3 0x2f4e08681110ed1 0x14ba5eac1ff0a45 0x12744d4452f87a6) (w 0x163629e858c9353 0x2b4a454c8a91645 0x83c5684ad3840a 0x1e561e7879495a3)) (q (w 0x2f1248fc3d1123d 0xe3c56b4b23840a 0x1b2e00986ca95af 0x29c25acc11116b1) (w 0xf2433f4bc58982 0x1b0629b86c08cff 0x255a550c1e51541 0x144d949578476)))))) (q (q (q (q (q (w 0x1b2e12186ca9367 0x2be23a4c4c10e91 0x1c4ab4af98bde 0x26ce0fe89b292af) (w 0xed22d3c3830b4d 0x1f6c59b43b585aa 0x29660128a58966f 0x7025ebc2e70b31)) (q (w 0x5840384bd98056 0x1c6006839301d6 0x1bfa51bc005146d 0xa0a5edc82b08aa) (w 0xae42b78057052a 0x202a02bc0a3132e 0x14f42ca42958822 0x1b4c4c6456f8a76))) (q (q (w 0x2d2a5efc69317bb 0x1cc25f0c759042a 0x2d1c3704be383be 0x2f862298be0968f) (w 0x22425f2c7950a45 0x7cc50048918412 0x14ce35185329403 0x175a351c1f315b1)) (q (w 0x2444554ad98662 0x2f9e009895c9157 0xb741218b35001e 0x2d542a74b3585ae) (w 0x2fa6208856a96ab 0x2fae2c9843f0f0d 0x2cea2c6c58d0b2d 0x12d25f6c38b0712)))) (q (q (q (w 0x115c4144bef8a0e 0x4c1164bf18dfa 0x2fce29c8009001e 0x17125fac013044d) (w 0x17b43e245c5890a 0x3ec3054bf78ae6 0x2fe617382b88c17 0x2e825fdc5ed0a5d)) (q (w 0x12242ed4bfd85e2 0x12261ac855b0bae 0x2ffe1ab82130781 0x2fca600c3590bad) (w 0x30062eb8c0106a6 0x1492601c40d132d 0x4645844c0583ea 0x4c3834b098926))) (q (q (w 0x1c74004871d001e 0x3c00486ae980f 0x8a2604c8590026 0x1dd2605c0130012) (w 0x208c009800f0012 0x303e0a48738981b 0x175a608c1af1146 0x15544604c138aaa)) (q (w 0x2ccc2e48bc8982b 0x14fc2dc85c10026 0xeec1758a191826 0x17742e48b329433) (w 0xe541cc892b0026 0xe541cc8abd1432 0x14f42c94b339432 0x17fc2cd4c178a76))))) (q (q (q (q (w 0xbc450c855f0bae 0x9cc4bc459b9666 0x207c208883c8bff 0x28660ad8c0e92f3) (w 0x1a5c599c5c91579 0x303e00780130012 0xd4c2c2853d0bba 0x274a29ec59b06b2)) (q (w 0xa8c60a4c198822 0x166c1a9835917e6 0xb942b78b3a9837 0xd641a98c1b146a) (w 0x3f438a459b8b36 0x194c1b64a358212 0x1ec413987c48ca7 0x166c17585969837))) (q (q (w 0x17243df453d8a7a 0x4c004877e8b37 0x77c36e4c1d801e 0x2c1d24c1f83c6) (w 0x56c39343a5800a 0x52c3974c2182a6 0x1c2c07f87ba9847 0x74c37a40ff946a)) (q (w 0x227c4514a35839e 0x3c00b4c258552 0x30764268c1c984f 0xefa614c14907a9) (w 0x940de4c2b83fa 0x30be16583b0985b 0x30c61a481d1075d 0x249a3cec55b0f39)))) (q (q (q (w 0x19443614927810a 0x194618b83050aa6 0x1b0e2e485cb1071 0x1752619c1fb1179) (w 0x1fca29dc53f0a76 0x22b2439c98b10e6 0x15cc2b34a07940e 0x141c3ff84c8986b)) (q (w 0x30de25f88330e6e 0x2fe261cc2e3077d 0xba41df4c3b8122 0x22e60fd88b8987b) (w 0x2e261fc7a709b9 0x6ba150c2a10536 0x6fa620c15b00f2 0x13bc3384c438402))) (q (q (w 0x31160b188c68ce3 0x31140df4c479672 0x19c62788670988b 0x892582cb05054d) (w 0x114c33a4c498d3e 0x116c27484f109de 0xec433286d3131a 0x13c602f819e89df)) (q (w 0xfda33ac16110c5 0x2440df408f811e 0xa0614082b89897 0x2302526ca4d0cc9) (w 0x58c4dd4c4d84b2 0x31464cb881a989f 0x2eb20abc1570c01 0x25442fd4bad849a))))))))) (q (q (q (q (q (q (q (q (w 0x20dc487859892a3 0x315636187ba98a7 0x149262bc571145d 0x71445e4ad595aa) (w 0x316661883af0e2a 0x316e3788ad50e6d 0x7440ea81cb0e2a 0x2f7441b4c5d838a)) (q (w 0x13a41d789190cca 0x317443e4bdd83b2 0x188c32b83690682 0x2f744178c590cc6) (w 0xdf43dd87ff1066 0x316c4174bdd82b6 0x7140ec81d50396 0x21f262cc7ff1066))) (q (q (w 0x316419d83370d8a 0x56c5ee83490e2a 0x179c2f2882d106a 0x1d543f4837d0f76) (w 0x74462c871497bb 0x1eec5ee86c298b3 0x2b1c4e14bdd8faa 0x7bc4614c5b828e)) (q (w 0x27d2461c1471386 0xda432e868b1806 0x20da461c82d1186 0x19d439b4c039232) (w 0x231c0f381e10e2a 0x24404e80970de2 0x14c4634c5d838a 0x31862298c0298bf)))) (q (q (q (w 0x318e08681610371 0x3186274837d18c1 0x206c41780911719 0xae45cb8c5e971b) (w 0xacc2a64b9781aa 0x115c48788370b32 0x206c208844707ce 0x1cc04880a30de2)) (q (w 0x300a62fc679105a 0x1372601c4e9131a 0x4722b1c5fb0ac6 0x6fc29080d509a2) (w 0x13b439b81f50382 0xaf4127856309c6 0x20bc62d836b04d6 0x23543698c5f1806))) (q (q (w 0xebc33186650cae 0x230a62dc82d06fa 0x20bc630881b066e 0x316c1a487151866) (w 0x20b43f4837d0f76 0x30ce2f288350bce 0x78438a8c470e6d 0x7040df80d503ce)) (q (w 0x20ba623cc5d038a 0x281c27184e90a46 0xe8a503c57306fa 0x2ce419a88c702c6) (w 0x180c2de87150252 0x15cc50383470692 0xb6416f88370ef2 0xafc62386f105ce))))) (q (q (q (q (w 0x7040df80d5172e 0x20d461981c518ba 0x1eec2f385e5105a 0x1f543f4837d0be6) (w 0x230c40d42df97ba 0x1eec16f86c28747 0x230e13589cc85bf 0x8140398b35077d)) (q (w 0x273607f88a315a6 0x21f2503c3970ef1 0xdb24e6c833139a 0xb8c4a043018602) (w 0x1cc5584b9785ca 0x1de2558c1af06d6 0xefc1e0839706ae 0x29aa619c20515a6))) (q (q (w 0x29ae0a4873709f6 0x10b41fe847f0d81 0x146c2fd81870bf2 0x184c558442d89e6) (w 0x16cc51146c18c56 0x26342fc84ad106e 0x1b0434c86d90a36 0x2ac60ad84e9172e)) (q (w 0x1c5407f86c90b21 0x180c2eb84d10aa2 0x1de42b985bd06a6 0xb8c16b88370de2) (w 0x180e15f82e505ba 0xefc4d78b91140d 0x314a62dc20d0d93 0x316c39b84ed131a)))) (q (q (q (w 0x20bc30186c10db2 0x20b40ad88351562 0x20da301c5e50bce 0xc742b88573145e) (w 0x27d428d840f07fa 0x103e41887fd09d2 0xb7416b83530ef1 0x20bc10683bf077a)) (q (w 0x240c3698691081e 0x1cdc4e686250c46 0x56c30183750706 0x179c2f2882d106a) (w 0x1d5416f87d50b3a 0xb7416b87788c07 0x20ba360cc3315a6 0xe4c50349cd88ba))) (q (q (w 0x1eec30186c2940f 0x1cdc36087148c07 0x6ca558c1cd03a6 0x317e1b58c3391ba) (w 0x72438a8ad30e6d 0xb5c3788779039e 0x134a632c2dd05c6 0x180c6328c67838a)) (q (w 0x20b2634c2df0eaa 0x317a535c15b14d6 0xadc15d826b00e6 0x1cdc503825b14d6) (w 0x31a438a80ff038e 0xf04558882f0faa 0x1d5463283bf06ea 0xade30181c505be)))))) (q (q (q (q (q (w 0x22e440d8795132d 0x115c41785230a4a 0xadc41981f9172e 0xb8c37882e5106e) (w 0x115c40d460385be 0x16f41a985d8972f 0x474015895e98d3 0x2d4462188b702c6)) (q (w 0x3142038c20100e2 0x1cdc405840d0822 0x20d42b989cd00e2 0x180c2f385e5105a) (w 0x1bc415b87d50ffe 0xb7416b877905c6 0x1b0c16f82e5106e 0x273441b40718f76))) (q (q (w 0x206c02b85968c07 0x1bc44e68455106e 0x15e10081fd105e 0x273603882b705be) (w 0x2354368898d1289 0x28c40d841109ba 0x270c14f897b09da 0x8e450387790e6e)) (q (w 0x179c2f2882d106a 0x26bc36183750faa 0x1c44e683bf0782 0x1c615b82df0f76) (w 0xeba083c1070c01 0x25c11542b78676 0xb7e59c81bd037e 0x179c4168c610745)))) (q (q (q (w 0xe8e3f4837d05fa 0x300c4a2c5e51069 0x199436985e7105a 0xe8c38a834914be) (w 0xe8e3f4837d0f76 0x14c3318a130571 0xc2c463865716a2 0x2ce40a380db06d2)) (q (w 0xbf43ff81fb05be 0x1f543f4837d00e2 0x179c4e149cd97ba 0x35c04e811c94bf) (w 0x297c0fa81bd037e 0x198c32b8369028e 0x273438a8349075e 0xbf43dd83a3105e))) (q (q (w 0x1f543f4837d00e2 0x58c11543a397ba 0xb7e16f8b390382 0x1cdc38a86f10122) (w 0x1ffc0f281eb03da 0x7145ee87e900e2 0x26344a249cd8746 0x2fe4416883709da)) (q (w 0x8ac39b805302f2 0x7043ff8b3905be 0x51c1b486570da2 0x2e6216fc2fd037e) (w 0x1c540ee873713a2 0xc2c459832705be 0x311c0df86f101b6 0x7144e6882f18ba))))) (q (q (q (q (w 0x1c43ff88330746 0x2f743ea87e906fa 0x19b216fc7bb0d86 0x11fc060801907fa) (w 0x146c2fc842f0082 0x6240c381af035a 0x187c30886950da2 0x13cc1b4865d0cae)) (q (w 0x15d200cc3830292 0x1a44207404185c6 0x189431189030da6 0x20d4416815b10fa) (w 0x3fc2ce85e50bce 0x2ac400c87370d82 0x1ddc3ea807105fa 0x1d5416f87fd1062))) (q (q (w 0x6b2060c7bb0d86 0x1de21d1ca6b0d8a 0xef416e82d70642 0xdd41d143fd877e) (w 0x1b0410680ff07fa 0xb7c03882fd0faa 0x103e060882f0eaa 0xe9c16b82930571)) (q (w 0x1cc10983fd0646 0x17cc1d181af01fe 0x1844060882f05be 0x1d540a483690cba) (w 0x1f5420787370706 0x20b217ec07105fa 0x134c38a43a38bce 0x319462d8737038e)))) (q (q (q (w 0x30441782fd038a 0x2e32060c2df0eaa 0x260c0dc82fd91fe 0xe4c18580d701b6) (w 0xb7c03881f307fa 0xb94301440f8182 0x61c072842c885f 0x195c30f86950da2)) (q (w 0x10bc02b40e58cba 0xb7c10081fd0de2 0x260c17e40578182 0xa4c06b80db0572) (w 0xc8c1d3830b05ae 0x1c42f9805707fa 0x15e20780c105be 0x15e02b85dd1075))) (q (q (w 0x1482038c299033d 0x15c62a40c18992 0xa4e0a4836880af 0xb7e1d7833706d1) (w 0x2b3a17ec3511429 0x18ac51843fd83f2 0xa9c19f8366881f 0x10be1398944885b)) (q (w 0x15d615f82cb18a5 0x1b0a301c57f145d 0x10b230fc7bb0bca 0x2c12336c88b0cae) (w 0x198c45683370672 0x15d4360c37d0cda 0x1f5430f883504e6 0x20ec02b879f0f76))))))) (q (q (q (q (q (q (w 0x10ec1f245758fd2 0xe8a30fc597125a 0x190c46d836b02b6 0x1b1661a8c528747) (w 0x196c3508977044a 0xcfc62f83671572 0xab415f82490686 0x1ddc3fe83a30552)) (q (w 0x10521d1c59d1076 0x13a420ac69f0cee 0x15a44c682250856 0x195c4bb86d1186a) (w 0xb1c4da83670cb6 0xafc62985730586 0xb0e3bb88310ffa 0x10c427484150449))) (q (q (w 0xa3c2fd85670ad2 0x14ca147c6d10aee 0x15cc2c8831108b6 0xbbc17488370ef2) (w 0x10563bb883105ea 0x15cc61a8b850b21 0x25dc147841518a6 0x10b412282470cb6)) (q (w 0x19b435a859d054e 0x894589844a848b 0x1a9c1b58ab90d42 0xb0c122864311b6) (w 0x21403c881b0de2 0xe8c039807f0106 0x1ddc3fe85e5106a 0x1f5441d80570f3e)))) (q (q (q (w 0x9163dd859d0aea 0xdb20aac15502ad 0x91c30381551866 0x55e1248343067e) (w 0x6ce1b183410365 0x184445887650e29 0x1ff40ab82ad0c8e 0x1eec3cf87771062)) (q (w 0x1cdc1bf838106ea 0x194c1a2428f8706 0x3fc30389b502aa 0x314c1a3835b058e) (w 0x1ff415382bf0772 0xb0e3dd87771062 0x183c4bb84150d89 0x554112836d0cb6))) (q (q (w 0x91c15286070c7e 0x1ddc41887fd067e 0xa9603c86f10106 0xb1e41b82f518a5) (w 0x1a843048ab90601 0xb1c61a82250d3e 0xb0c32188db0d4e 0x1e43788209054a)) (q (w 0x20d4147807f0106 0xe041bf87370bca 0x1ff412283750706 0x15c3cf87bb0eee) (w 0x16742ba87d51076 0x15c3cf87d5085e 0x1d543dd86c3105e 0x40e0818106848b))))) (q (q (q (q (w 0x196c1a186450559 0xdb2083c36b18be 0x191c46d86110366 0xdfc0ab82ad0c86) (w 0x131a083c1070702 0x14942258523086a 0x1e440d86f1042a 0x1ff40838073010a)) (q (w 0x1ffc3bb88331062 0x10bc3aa8a6b0f76 0x15d4122883b0f3e 0x1eec36187d500ae) (w 0x55e1a983bc820f 0xbc41758a070ef2 0x13a44c688370d92 0x297a0d9c82d1386))) (q (q (w 0xafc336424583e6 0x270c0d986c90da2 0x1eec12288350bce 0xbac17489408367) (w 0xef41a983590ef2 0x6cc147c375077e 0x9142f2883504e6 0x41c02b879f0faa)) (q (w 0x6ce41d882f0aea 0x2512072c4f301c9 0x1c541c180e50db6 0x7140f981f90e6e) (w 0x17e2072c59d0ffa 0x3004460424589d2 0x243c5cf82f105d6 0x26342d98571106e)))) (q (q (q (w 0xaa2152c5f90bf6 0x27ec3648073057e 0x13a4279882d0e6e 0x1b442f28835054a) (w 0xdac32d86570c8a 0xa3c3cf842f0f3e 0x1e7c3ea81b301ca 0x15d4083883b00ae)) (q (w 0x3963dd86c3105e 0x6ce29184f71489 0x2d2147c5071489 0x47414e86f10042) (w 0x22dc4de893f059a 0xefc26983c118a6 0xab415f807318b6 0x20d41398201054e))) (q (q (w 0x41c07285750bca 0x8602b879f0faa 0x1b44152c6cf0549 0x1b4c15242c38cae) (w 0xd9c19f80210c86 0x9cc100883b0586 0x15d43dd85e5106a 0x1e7c3ea810701ca)) (q (w 0xa3c291402180ae 0x841c1873700af 0x1f5441d87ff1066 0x41c07285750402) (w 0x1eec36185dd18aa 0x39607f87548043 0x15a083c4870c3d 0x854246428f83ea)))))) (q (q (q (q (q (w 0xb0e2b1836a854b 0x2a7a163c4111451 0x13bc2b4430189d2 0x1a9413985730086) (w 0xdf416583b10cc6 0xd1613983668087 0xdac1b380c9110d 0xd8e049844a8193)) (q (w 0x228a1bfc6b10af5 0x82c02b43a3810a 0x10ae2088980882b 0xdaa216c2110a45) (w 0x10be13988a70cb2 0xab2218c1e10e6d 0x292225c1b1113e 0x1264505448d8576))) (q (q (w 0x2902277c9f70a36 0x12562778495092e 0x219224bc45310d5 0x14ce41284ef88a6) (w 0x279a2b1c2f31741 0xa5c5cf457585ce 0x2464435457b853e 0x172c3df460f88a6)) (q (w 0x18fe2aa87c68c3f 0x1bf2204c4090079 0x273a329c82908aa 0x13a45bc46598296) (w 0x19b62e587c68cb7 0xae232dc65b0a35 0x20aa16cc27905b2 0x1a7e436867788a6)))) (q (q (q (w 0x1c0a350cbd10e95 0x40624980ff0202 0x302a358c0850361 0x1962362c243001e) (w 0x1f4375465989d6 0x13a437946c98fce 0x2eac3b146cf8dfe 0x222c1a182aa8db7)) (q (w 0xe1c43647778cc6 0x52c422479f8e82 0x15542ed47d58e82 0x20c63158aee905b) (w 0x1cd224ac15b0929 0x151a41dc81d02a6 0x5a443c3d3079a 0x172c3b4489f88aa))) (q (q (w 0x240098c26921f 0x140038182925b 0x250614f8440927f 0x6824a2c15b0f61) (w 0x2b745d7498180d6 0x13a424a49c38882 0x273615f89e6892b 0x249e19c833b124d)) (q (w 0xecc3bbc7771241 0x198c53a49cf924e 0x236c33182de93ef 0x1cca16fc6250c46) (w 0x6921e2c3c5078e 0x104439f49c39386 0x7940f686de940f 0x285622987de9417))))) (q (q (q (q (w 0x29061aa85bd0bb1 0x1f1c52fc5cb106d 0x44404681b894d7 0x20942b988268373) (w 0x24009869c94eb 0x28543e94ab1801e 0x24009869a9573 0x13a44214acf801e)) (q (w 0x114c4144b0590d2 0x2d4622987749627 0x175a5bcc583145d 0x7343984b858b7a) (w 0x289e1398a26971b 0x165232cc1cd0cb1 0x104c26f4b99853e 0x200c2fa441382b2))) (q (q (w 0xa4614886c489bf 0x6ba2fac5c90e95 0x14f453e4bab8292 0x20c43464baf8dce) (w 0x1d4c62086ee9063 0x2f761758bf297a3 0x300e0e681d70dbd 0x302e3e988a71049)) (q (w 0x309e3ef827310c9 0x30ce3f188a30ec5 0x24007889f1819 0x20c4404489f8026) (w 0x300c57986e09063 0x1f4c042874c95e7 0x31060e686ba986b 0x20ac43684570dfd)))) (q (q (q (w 0x31460e4873a988f 0xef261ec38b1879 0x7ac3f94c539772 0x74c3874c558e42) (w 0x7ac3814c5b83b2 0x243bd4c5d83b2 0x1d7a62fc013001e 0x73438048919122)) (q (w 0x77c3934c6183a6 0x2b3a630cc610e06 0x31962298acf90ba 0x317a635c20912d9) (w 0xba46154c5f9082 0x1c540f486f098db 0x31c637b892c98df 0x307c38081e90dbd))) (q (q (w 0x301c0ef8ab0983f 0xe661cc8c6c98e7 0x31d628d84e917b5 0x31de17482f5159d) (w 0x31e617782091721 0x31ee0eb81e90e05 0x31ec37081d30db9 0x207403e86f298f7)) (q (w 0x1c4c0ef873480fb 0x1c840ef874098fb 0x1cf2640c45318ff 0x31ce6398c0703be) (w 0x320e4158a750bf5 0x67c0d2848f01e5 0xba4175896c891f 0x1b2e49586ca990b)))))))) (q (q (q (q (q (q (q (w 0x317a643c209137d 0x1b3a644c3970726 0x941fb4c8b88ba 0x323e28c86fc991b) (w 0x2f6c32dc65b0de5 0x30cc4244c7598ea 0xe5c1db80709867 0x2536104894c80e3)) (q (w 0xfc4f284070951 0x32461e78894807f 0x1102341c3970d05 0x9cc4344c938b16) (w 0x8ec2444c958fc6 0x13cc5ef851a8913 0x90c0048bf497bf 0x56c40e4bf5801e))) (q (q (w 0x6c40d68085186a 0xb424f89c6992f 0x32662f38716938f 0x300c37b8ad31259) (w 0x114c41246f783ae 0x1aec43e8738925b 0x22be45782a89807 0x211239ec73d1561)) (q (w 0x21c5864ab1931a 0xa86150858a961b 0xefa3cbc0870f2d 0x2e641df4c9b990a) (w 0x11b452c4b9985d6 0x24461cb8910993b 0x21ca64fc1630379 0x44c58448738546)))) (q (q (q (w 0x31de1778c769613 0x313a631c1ef18c5 0x80c56a4c4f83e2 0xdfe29a837e95ab) (w 0x26d200cc1cd0031 0x7e445f49b58446 0x26f610089bc9943 0x21e2083c56f020d)) (q (w 0xf7c3b8487983ca 0x328e1c58c6c8ee3 0x213a55fc153157d 0x2ba43ab4ca58ae6) (w 0x329e2f485e70e9a 0x32a636e8b810e41 0x9cc61382cd0df1 0x32ae627877e859b))) (q (q (w 0x1cba656c1530e89 0x1b7a657c7d709da 0x27bc3814cb1839e 0x1d8c0e3874493df) (w 0x1d7c0e387409967 0x32de1c98c1c996b 0x32c64f781c71961 0x1b724d9c0631365)) (q (w 0x54c4b24cb99702 0x14944c389f09977 0x1bd46288758930f 0x13a428d49f195e6) (w 0x1e06171878095e7 0x1c82474c39711d1 0x32cc3924c51996a 0x32d60e3873a9967))))) (q (q (q (q (w 0x228a65ec4570df1 0xe0c1494cbf80e6 0x1d5c2768cba8527 0x1d7c3a6875d0e4e) (w 0x29462568a509983 0x330e03989091639 0x149429182f5020d 0x13dc2ab4cc39986)) (q (w 0x2f4227ac5eb09ea 0x18442068411112a 0x3084276865d187e 0x1d5c1398383194e) (w 0x1d3439387630eba 0x18e4000824a8aaf 0x6111862d0c96 0x429885350acd))) (q (q (w 0xab4145831504a6 0x9cc4538a2706d6 0x15e4337864c8003 0x9b4219831f060a) (w 0x61c07185fb0bf2 0xa4c276836b0312 0x21a439f871f0706 0x1a9c322800081c7)) (q (w 0x56c312862711b6 0x1a6c5a8877e8003 0x1c9c0ed86e08447 0xeea129ccb113de) (w 0x114c38c428b85c6 0x308450c8756862b 0x21400083a2863f 0x22604482808003)))) (q (q (q (w 0xa0662d8c5d0e9d 0x2dc2219c1e90dd5 0x1c32298cb4d03da 0x23e229ac7cd03d6) (w 0x2444fc456783ee 0x18e6627869a8af3 0x13c2326cb0112b9 0x19041d844f18406)) (q (w 0x10ce219870e8c83 0x19be07482030279 0x67a4f7cb8d0e9d 0x76439349f98406) (w 0x1d4a4f7c9ef03ca 0x4f2580c7e703b2 0x1a3a4acc14112b2 0x274a5a6c76d03b2))) (q (q (w 0x7ac36e478d8f1a 0x78c3754b5183da 0x2aea5c6ca0b0e62 0x105c2634bd184e6) (w 0x120423b899c994f 0x78434e4477800e 0x1936051864c8903 0x239e59a88e7001d)) (q (w 0x128a4cec4bd0a75 0xdaa1e6c3d1079a 0xf3c6534b358c26 0x28f41168b0a994f) (w 0x12d2658c3f30f46 0x1caa662c3cf0832 0x404072472b81ee 0x40625e83cc81cb)))))) (q (q (q (q (q (w 0x1dbe44a84350edd 0x1ba663ca950f8d 0x464525406f8092 0x332608985789497) (w 0x332e0ee81e70dbd 0x259a372c1170dc9 0xe1c4c64ccd8222 0xd1c2d98936999f)) (q (w 0x24aa49bc5db0baa 0x8f6120823d06be 0x1f8a668c55514fd 0x1cbc3ee87df199e) (w 0x2e8612c8ba0999f 0x3054669c5550a92 0x335e0fd852099ab 0x15542e1835f0bb5))) (q (q (w 0x148266cca23143a 0x47445b4cdb8402 0x46457048b7937a 0x2b8616a86e8937b) (w 0x229a66ec1771389 0x136c667884300fa 0x199444588d50da6 0x1e7c1d5407d8cc6)) (q (w 0x1fca03ec07d113a 0x1cc43f887f712ca 0x294439807d0f9a 0x17541a385451252) (w 0x16ac0c08a230bb2 0x129c254845f08e2 0x7d40ff8201036a 0x17742718525038a)))) (q (q (q (w 0x6d60a385e90bca 0x1044139837d187d 0x1be437986ff0dd2 0xae405282c90dde) (w 0x25943e343ab857e 0x1e7e3e587c50e5a 0x21a44158ba91091 0x2941d58bd09117)) (q (w 0x1db435788d302a6 0x1dac114869d12ba 0x6dc08b81191606 0x8dc1af4b03838a) (w 0x16ac01485d91396 0x129c25481c308e2 0x7ec0ff82011606 0x17942ee84e30a4a))) (q (q (w 0x272e60281b50bd2 0x108a581ccad1091 0xed43ef4423886a 0x1f7437487e30e5e) (w 0x179451c43b58fae 0xbea5e8c53b0bba 0x16415c897d0532 0x25864b0836a995b)) (q (w 0x281a558cab11085 0x1b4c55884d902a6 0xebc331866511aa 0x20ec58184a308be) (w 0x16f42ea89610a8a 0x9ec477825b06be 0x246c4948cad04d6 0x16e02d818891df))))) (q (q (q (q (w 0x9ac13980590e7e 0x1d02494c91b12c2 0x2ac40a9873f131a 0x187436989291606) (w 0x118c4c483ad0cca 0xed44e2891b11de 0x115c36e48ef938a 0x23bc1a48ca89253)) (q (w 0x17a42718bd1198e 0xf744e285e50846 0x8040fd81c50bba 0x162477c1b51396) (w 0x1a34135862100b6 0xe0c2088ba9187e 0x1fc43f387f702a6 0x23bc3e687eb0e62))) (q (q (w 0x108c2f485dd09c6 0x7144e581b50bca 0x32f461340598402 0x246c41d895b04e6) (w 0x1fca02dc07d076a 0x1cc43f887f71976 0x21cc02d87cd0fd6 0x16ac2ec8a23068e)) (q (w 0x25c253846308be 0x138c02c8073036e 0xf744e285e90bca 0x272c10081c50bba) (w 0x2ac202cc525036a 0x240c445805b89b6 0x301402c407d8da6 0x6d62a28a3c80b3)))) (q (q (q (w 0x17940dbcc171471 0x95c31843b58bba 0xe1414285370d02 0x17e423c84651516) (w 0x942544285875e 0xe8c41240298052 0x198c13986231086 0x25821eec3b11576)) (q (w 0x8443908c270692 0x1e7c1ee898b0596 0x257c0528cc11432 0x246c0e28937036a) (w 0x274c33482b68847 0x2c0c44584110d1a 0x1f2c434882b1092 0x71448d84230ec6))) (q (q (w 0x108e2b98294856f 0x1fac3f887e70fee 0x1cfa231c7f30e62 0xe0c39a87391752) (w 0x189446d890306d6 0x1d7a439ca191806 0x1d4c3ae87270846 0x9ac43948ef8eae)) (q (w 0xedc25382b901ee 0x6d411385db08e2 0x17a42f2895f074a 0x26d436341b5838a) (w 0xf1442b88430e7e 0x924123826d04e2 0xaac4578c0b114e 0x191431288db1432))))))) (q (q (q (q (q (q (w 0xdb2136cc110c4e 0xb341568873067a 0x189c46d864504da 0x2c743cf8c110c4a) (w 0x23bc50c81b5014a 0x17a40e285e50bba 0xadc2318215188e 0x6d62f485e50bba)) (q (w 0xda411080cd0509 0x236c48d836b00fa 0x189431186630da6 0x3364778a191822) (w 0x2c0c44586871865 0x29c10a8463019a 0x124c0da80730052 0x7142f285dd0b3a))) (q (q (w 0xf5438641b58bd2 0x1ba434682110c56 0x52c22b899f04e3 0x1f4c3ee872f0fbe) (w 0x6d43a687b10fae 0x1642f284e3076a 0x9ac1d541b58bd2 0x236c331836b1516)) (q (w 0x1452156c6250c46 0x199215bc26b0d66 0x136c32f42cd80fa 0x16a03ec90300fa) (w 0x197432b868b0da2 0x15144b7805b86d6 0x3dc25384a908be 0xab458e8c03014a)))) (q (q (q (w 0xab648d88ef1432 0x117c24182b700b5 0x24dc15682111422 0x138c249891b019a) (w 0x17a40e285dd0b3a 0x17944778a19001a 0x2ed458e80a480b7 0x151431283b71822)) (q (w 0x12a403e85d90baa 0x284408d845f0b56 0x7142ee8213042a 0x23bc50c800d000a) (w 0x1cc02d407d8bca 0x124c03e8463019a 0x17942ee859d09c6 0x844392405b838a))) (q (q (w 0x115c4e986ff01fa 0x20ac424886d0822 0x16c3b187cb10d2 0x7142f285dd09c6) (w 0x20240a5827080b7 0x1f8c39787df08ae 0x1ec43eb87d30fba 0x6d41da805b0e9a)) (q (w 0x1642f485e50bba 0x1b4c48d895080b7 0x1f631186630c4a 0x29413980e31085) (w 0x108c38b40cd9432 0x71c628871f0e26 0x16c29240e391de 0x6d6539850280b7))))) (q (q (q (q (w 0x16c2f285dd182e 0x208c60c885884e3 0x16bc53442ad9082 0xab428183ef0946) (w 0x82c5a384e301ee 0x16413881c500b6 0x100428140598bca 0x12a42d5853b0baa)) (q (w 0x16602d8059094e 0x1492138c15b09b5 0x1f6c0da405980b2 0x3f41a48a8c836b) (w 0x1f3438686e905aa 0x71410682070416 0x1494105814e855b 0x1643e981b50fbe))) (q (q (w 0x17a42f285dd00b6 0x23543a3844680b3 0xbd42c6405b8cf2 0x9cc36041b59222) (w 0xcf65ed8854856f 0x55a1d2c2731849 0x28d43ac43ab8726 0x30721dbcc7b0e32)) (q (w 0x2b4c5df83c58dee 0x207a200c2f1076e 0x7643f8458d9602 0x7643f5465f909e) (w 0x177410481b48cf3 0x332438941b58bca 0xebc22e83490dde 0x10c36c80a50cd2)))) (q (q (q (w 0x1f9c3dc837d1906 0x20843fc8825104e 0x114c3bf4687903e 0x7c462789bd0d36) (w 0x1bba343c687171e 0x1a2e40f87e703da 0x26f45c78c4f0445 0x2e3a360c1c50d67)) (q (w 0x1b0434346f7989e 0x14442f284e30dca 0x1a1e02c85dd076a 0xc4c19d80c50c95) (w 0x21f41b4825705a2 0x18ac3098a8b075e 0xdf464186d90cd2 0x209c40e87e702b6))) (q (q (w 0x2632325c7531042 0x1d641be8a291006 0x214441e884f12f2 0x2a243f946c18fda) (w 0x28a4346833b0cd2 0x114c3af87c71832 0x192c2778b690822 0x179436085dd0b3a)) (q (w 0x2c840ec8bb68e8f 0x19e633c87569083 0x163232fc65f0eb9 0x1a1c36087471082) (w 0x1641da85e509c6 0x1d1e229886c8d0f 0x1a1c34fc69f10a9 0x1a1e1da85dd00b2)))))) (q (q (q (q (q (w 0x207c3ba8c4f12d9 0x1dfc6278afe90af 0x18e44b6485990a2 0x1aca31cc85908a6) (w 0x3032359c6e503e6 0x2534104879d0756 0x292439c81f12da 0xe8c2b480731186)) (q (w 0x18ac4bb86f51146 0x28a4346868908ae 0x213c4bc87590ae6 0x2e2461c851107a) (w 0x1cc052843d05c6 0x120c45183a30a1e 0x3dc34684a70c56 0x1d7c1048c191452))) (q (q (w 0x138c208845312da 0x230c2778b690a22 0x179427186b310e6 0x215a359c5dd0a22) (w 0x245a439c6e5137a 0x2534606803706ae 0x75c38986ef15a6 0x207c439875303a6)) (q (w 0x7a43904873838a 0x313c0de86fb0226 0x245e0e2869b02c6 0x71437289bd0c71) (w 0x2c7c3c080a48c73 0x25dc368842b131a 0x15cc514868911aa 0x20f442789790eb2)))) (q (q (q (w 0x31dc269478190a2 0x75c39086fb15a6 0x114c0e2875f03a6 0x21cc31c878112a3) (w 0x179427186b3038a 0x1a1c34f85dd0a22 0xed62ee8059076a 0x177431cc7db1471)) (q (w 0x1a1e2f483b50bca 0x17942ee85e90c71 0x1f4c3438a148c73 0x17a402c83b50fb2) (w 0xed625e881e80b3 0x1bd2343c4bd00b1 0xfa402d845103e2 0x119433f86810006))) (q (q (w 0x17e40af815d08f2 0x23543698ba909b2 0xafc54586630cca 0x1fb4214837d020e) (w 0x215442588050efa 0x104434385110a1e 0x121c2ce84e30926 0xe2ee8059076a)) (q (w 0x16400184bd1079 0x179425e884e8007 0x1baa001c0590006 0x2ba451880a505ce) (w 0xafc54587310e9e 0x2aac3fb405b9842 0x18ac309805b0e8a 0x30845d4868d0cd2))))) (q (q (q (q (w 0xb9c379405b857e 0x1f41ee8a31014a 0x21243f58a1906fa 0x1be20aec2bf0eae) (w 0xf7451880a505ce 0x21a43f8837d00fa 0x574610805b0eba 0x305c0838503057e)) (q (w 0x2a2a02dc4e30976 0x41c34682bf0cd2 0x1fb44bc87591452 0x16c42a883d109e) (w 0x1641da84e30006 0x2a22001c5dd0bca 0x2bc4544405b91a2 0xdf44c686d90cd2))) (q (q (w 0x215442787ed10a2 0x179402c84e30d0e 0x2152001c0030bba 0x77439a407d8d82) (w 0x12fc25d85030e26 0x57640f88230fce 0x1774343884d1471 0x1fbc281415f8bca)) (q (w 0x312c05243b588c6 0x1a945d4842b028e 0x15cc4c686d111aa 0x1fb44288b8b06fa) (w 0x12f442a883d109e 0x17942ee84e302be 0x164001815d038a 0x10446108c3e82bf)))) (q (q (q (w 0x1d5c0e5873887bb 0x1d3a1eec91b07ba 0xfa6398870f038e 0x1cfa1eec27307b9) (w 0xfa41ee875d0396 0x140c12982e7014a 0x12fc25d8c17020e 0x9cc05243dd89c6)) (q (w 0x41c61f82e708a3 0x1d64454837d02b6 0x20f442787ed12f2 0x57427183dd10aa) (w 0xf760e8870082bb 0x38e65980e311de 0x140c3ad81d10e39 0x12fc25d83b501c6))) (q (q (w 0xc0af815d00fa 0x1642f285dd09c6 0x54c1c18c3e8007 0x174c351407d8822) (w 0x41c1788c1d01c7 0x21340f9891113d6 0x17942ee86870a22 0x30aa0aec00300b2)) (q (w 0x2c7c052837505c6 0x25dc368842b131a 0x15cc40f868911aa 0x45c08c885882bf) (w 0x57c5d48147037a 0x207c427885103e6 0x12f42888855107a 0x17942ee84e302ba)))))))))) (q (q (q (q (w 0x3320aec00300b2 0x236c3698c9504da 0x286431288af0c3a 0x29466185571822) (w 0x140c15f82f505ca 0x12ec28e8c17020e 0x17942ee859d097e 0x57400180590bd2)) (q (w 0x103c34640cd8b1e 0x6d4514815b0dea 0x207c42789790eb2 0x138c0668511107a) (w 0x57400185e50bba 0x2154461881e819b 0x177427180cd097a 0x57400180590bca))) (q (q (w 0x140c17a8252819b 0x12fc25d8c17020e 0x2444200810682bf 0x17740af8511036a) (w 0x1e0440f415f838a 0x7140af84bd10aa 0x138c001815d019a 0xe02c85e50bba)) (q (w 0x145c28783e11471 0x2ea43f540cd890e 0x10bc321837d1206 0x2d6437c415d914e) (w 0x5743f886af03da 0x58c0b08531014a 0x7040de8073028e 0x1faa0aec1c50226)))) (q (q (q (w 0x7ac38f415f84ba 0x1314392425d8fe2 0xd942b4837f069a 0x235435283b31116) (w 0x1a441bc83770cd2 0x12b428d88cd0d32 0x332136c78f10d2 0x177400180590bca)) (q (w 0x6f40b08856819b 0x313c3898b0916b2 0x146c0e2868b03d6 0xdf464186d70d2a) (w 0xd9628b882b0fce 0x18321bbca6d1641 0x1e2442d84790aee 0x263412285fb04ae))) (q (w 0x9161be83851512 0x1fcc4c685730dc5 0x104426c8377048a 0x235434c86691752) (w 0x1a4c36986910d4a 0x2458a36 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459641490674747247342876098591),(1,601705660287977325182843617339),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,2535548817783202240660741470543901),(16,14362820694),(19,15167774855),(20,118761685377159),(31,64986588856281901023961222),(32,869298093920854161),(33,20771479611373918284407259527203119136),(43,1026944423119028381),(44,73450397984372782437875906),(45,14056981969858187427872),(55,774704908217745549),(56,58337496888945382551404692),(62,309517351981630540618521722909),(68,1058442681200550027),(71,13892722823),(82,1425454),(96,68917073743771113484451993),(100,52174511276858908223245567086349860904),(101,139102717935797),(102,601711705027769378518465003579),(113,8597160125582810538141),(114,963857191876878359),(127,117657944973335),(128,15101255875),(129,117570471175457090184601610),(131,1085489020795371696),(167,837748703112060986),(170,117570471193471488694116358),(171,106115490029728),(174,175119503522740922497835999479358599875058460474605601),(175,8043645190835213647905),(184,707150362641645626),(186,986376289995923603),(190,981886983952629915),(191,125903880405126),(217,1026944424797028512),(218,8966203108842026541201),(219,138554640253149),(220,5903674260600472608903),(273,8855446074956612452486),(274,23757471843),(275,873790146729820294),(276,873792345753075846),(277,873796744135131270),(278,124804368777350),(279,155186539079191546771280519075977541050402),(280,14905419600110310195234),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(284,1053944579802652841),(286,15369502872),(289,107214464712872),(290,2676350781452969951506841121774445380592164896),(293,1324087979945549830),(296,124258102919302),(297,711654513233231905),(302,8633941001194523336737),(310,12656071677512589657757257496745337687226847362253788933390368),(312,12765561280206010277919),(315,2150183021712667094620374800023562),(320,864778000075071521),(321,1053944578930204810),(322,284378989985798848779419333305396402693291713761640466),(323,16616688737389691836617105506075492358),(325,869298094524981393),(327,1026944423119020189),(328,1026919682966642856),(329,11585118260681968443421),(330,37782916841612276182507549),(336,76171182140358783877128334),(338,9335079445720152416401),(342,4564002723181297032928555589623839),(347,37782879758955350617096239),(353,63145348290970494991996903881989120026),(355,104576031414278396255363103),(358,53340385092371818682350289003013963802),(364,842269349196734606),(367,86742825904327642453377050),(380,72542670448848202592682128),(382,1013416031648391321),(383,11585118260682304167978),(384,72842392754699031160512544),(386,11289920813158069854226),(388,9003105606938620502163),(389,102266662445202),(390,133052988022930),(391,133053390676114),(394,1008889886998650904),(398,63140865383266934065693321275441217602),(399,981871590654828571),(414,1135030265225281660),(418,11585037196439035723823),(433,113813010768017),(434,23021327195925567255521937205200835312938553819195),(450,114859759342597481028821024),(460,1139516820207952017),(465,86441553765684210439553055),(466,264946673646399610962649014286),(469,106115020095645),(475,1008893188151312417),(481,80273610948675),(482,4543737650481146651058823999266847),(486,14497276099),(490,10551785325185745502233),(494,5756068733877083168796),(500,7084261378817700397089),(507,13892698247),(509,65894353330339971014918343),(510,869291496448450713),(511,133606435135689),(514,129206509478086),(516,1049431081818857606),(521,12765628834200420605963),(522,1026944423119003793),(529,37783101309053013278023709),(530,1053962173263995018),(531,1053962173398212746),(533,109411771653779054783848495),(534,123709823328401),(536,7895909072372920229905),(537,7084234350619175419937),(539,1135039612953886923),(549,14206428078128464511811598),(552,95664692748331),(560,12765664863547799822362),(561,5111761502069282085085689812615227),(563,8080646800016091431062),(569,1089990970954121427),(570,981902380739747986),(571,8929206034605582499975),(573,9039931538342447481026),(576,47153494035810481221148689),(580,138554707026089),(582,96768164479022),(583,465519862336850895076083253388),(584,73752592532275843088703636),(586,37782510941182860168790047),(587,1090003058870198351),(600,66499000473371151367766155),(601,940939013525403965817992208413),(602,8412728726839155589314),(611,1026944424662892738),(612,8412728726838417309849),(613,1026940025743884441),(617,106114684551321),(623,1562817797959811164),(624,2535566147130843000300927109513230),(631,1080992560543703119),(632,56825306493165181198278795),(634,76171218993309590941819074),(638,8412710713539151020189),(640,9335079445721964413122),(641,8412728729037172129949),(645,9335079443521531822237),(646,70427898814747242860322966),(648,1135030266232520860),(649,1094495120471548054),(652,132506721984657),(661,118211795427475),(663,16242262243),(664,58034896418080613427060769),(665,1080992567254663265),(666,7084387477404552478753),(669,1876184),(670,16980517057),(677,8560307182478703534254),(681,1675403390463148084),(686,120410953343181),(689,16174620817),(691,842260551761551505),(695,16175112368),(698,16174669969),(700,788217356233130129),(701,16174784685),(702,1139543212648235177),(704,127558517186767),(707,132505581248717),(709,1135039063399415980),(710,8265069192108837552161),(717,15033327712),(722,932333094467485841),(723,4612203982417885093917),(731,869296994677686418),(738,1135041812513841332),(742,213862662717494),(762,10604142622),(767,32644945066126123295170586),(768,14351864145614343323654),(769,16175161549),(770,14499438098204019736582),(771,14315123789751604543522),(772,14942159955973048975366),(773,1012654900665982928595003260938),(775,4908652643551490529405791514361888),(776,3514655),(777,3547451),(778,309519165923766794971811274812),(779,3350797),(783,15033172055),(784,3547421),(785,3383583),(788,134154848501913),(789,3547423),(790,14499591230488700059682),(791,118761685508231),(792,14794739135668052885538),(793,215511930159158),(794,224308023181366),(795,788217906391629963),(796,133606837821498),(798,118761551495349),(799,15637282870),(800,19647258394225192691089440),(802,3481903),(804,3547439),(805,23021327195926065716020356245241204277404448022560),(806,7637740263871517638790),(808,4317051569788667977746),(809,1089984369185931361),(811,3383611),(812,3579078226246335963158),(813,7139947984607509350479205094850592),(815,8634085138376321482785),(816,80273610948709),(820,3547457),(821,3219811),(822,16107044951),(823,55616380669045303061651592),(824,122408351372412926619615298),(825,15052993570294320398402),(826,720663362091032723),(827,1135020364117450849),(828,8043645194133748531233),(829,60147454136610015368790030),(830,3514703),(831,282280555275775397087943393298),(833,8412584596254762442891),(834,12802603372845937917984),(839,711649014735487006),(842,3514721),(843,1089951383434608754),(845,1080944184179867760),(846,702641815480746012),(847,1135039062526771324),(848,927828388281180175),(849,869295895300268189),(850,3383659),(851,3416427),(852,2974043),(855,1053922586415644778),(856,10551893420373096783894),(860,1135030266030686301),(861,10551803340134145040406),(865,16242098231),(866,1026919682631098536),(867,11585118278274758623261),(868,7600923328665922953231),(869,828761299496566952),(870,118761685901447),(871,9298140877039728304144),(873,3416445),(874,11806208973589243494429),(877,9298140884736309698590),(882,1094493471136538771),(891,8855446074957485023371),(899,684627416971264024),(916,1562766664964194318),(917,118211593953303),(921,23879015370781403396653070),(926,810742502202245148),(931,1135039055814991951),(932,1089990971021189321),(946,106115489833113),(948,80273610948662),(949,837749804301860922),(950,864771402066083904),(951,1053963823471059151),(952,1053962173868007622),(954,927821796849270862),(955,6510814431904284138174343830298638),(956,963869287847886934),(957,981864992377716826),(959,1008886590141939808),(961,64080595611984007657504902),(963,1135039612953886924),(965,1292583126337929242),(966,512550096525354522710328467478),(968,1135006073687965820),(970,1026942225639629000),(971,914318695957930123),(972,124259244040366),(973,72846340947973834312057026),(974,14497095849),(975,5111761502066994175337067939487770),(976,1089990971155439762),(977,118761685901459),(978,37783211944482009621430304),(979,1562782060006162458),(980,103916332540050),(981,869298093987979421),(982,774704907479539853),(983,118211392790675),(1002,8855419025868774957083),(1025,3121499),(1028,104576695564619044209549341),(1029,4612172457219889520669),(1046,16175005880),(1048,309517351944682983435171766286),(1053,8043708243427744768027),(1056,8855301933376968712225),(1073,720663361889706131),(1080,1094495120471548102),(1082,2629919),(1083,1445673074652561430),(1084,4612122915974116999197),(1085,1292568831210160160),(1086,10551947470165694996502),(1087,113813010899089),(1088,1292568830941724704),(1089,113812742267015),(1090,8264979067335235330075),(1091,1900739),(1092,8412692696941886718105),(1094,2892063),(1095,13893189647),(1096,72542670345256614331424798),(1097,1080950781651984414),(1098,14430101706),(1099,113813078196363),(1100,932330345151381558),(1101,1058448728514674830),(1102,11806425149669892284448),(1103,68916372587334733495664737),(1104,8855139778499468304443),(1105,10551947470165694996494),(1106,86441775180659589822799886),(1107,11142315338119512449038),(1108,1008911880251637793),(1109,1013406134097330321),(1110,11806479192865622130736),(1112,10551974489564368805902),(1113,102266997989522),(1114,1445688469694529562),(1115,68009973429068588223938694),(1116,123708548309145),(1117,15168250022),(1118,15100805273),(1119,968361891486441614),(1120,127558516850856),(1122,932341340871843994),(1123,963850593868234838),(1124,716150961068228654),(1125,76168193357941247314985006),(1126,29319845722916825407553568),(1127,1085473625417785504),(1128,3121473),(1129,1134987379708313724),(1130,3383643),(1131,1562802403186245664),(1132,2842939),(1133,3416379),(1134,2580767),(1135,76169447916704787734986908),(1136,8264857495984155508782),(1137,14362869824),(1138,14362591262),(1139,68915892971990466314748043),(1140,869290946961080477),(1141,1139516820342284448),(1142,16913186940),(1144,932333094467485835),(1145,9298028306845622304814),(1146,932341891634380959),(1147,14315123807345938333762),(1148,842261101920067731),(1149,842269348257251467),(1150,14430003350),(1151,932341340804694166),(1152,986406526632845459),(1153,3416411),(1154,626470808303217831553005183170),(1155,138554102481008),(1156,14430101646),(1157,139104530268376),(1158,4612208486017445355549),(1159,80273610948695),(1160,1085473624679514269),(1161,1139543209829310624),(1162,121508719665298),(1163,4868310667153887880185421817978913),(1164,8891893644063322636320),(1165,1134992872366907451),(1166,8929061886975671803965),(1167,1026942225236975816),(1168,19647110820264355939139598),(1169,14496899225),(1170,842269899086880907),(1171,23878388113937700028153887),(1172,684626315781464088),(1173,1876152),(1174,1053955570086527073),(1175,16174678125),(1176,968387731083485319),(1177,7084382987553988771984),(1178,1695939),(1179,70125667094088869978013728),(1180,3121515),(1181,720663362091008147),(1182,7969898772231695442056),(1183,981886983952621703),(1184,8117490741419173060748),(1185,113812742332551),(1186,837719562094108699),(1187,8117288055794293702795),(1188,1445688469694595098),(1189,19647258443769736931311642),(1190,106114483200145),(1191,16174817455),(1192,72542670331745261666820129),(1193,11142315338119445266446),(1194,455615435328185125307208048783),(1195,55616823422433217888854151),(1196,455612715245090992391564951686),(1197,19647258394225192691040270),(1198,7158124910807975280774),(1201,837705268711596057),(1202,309519165923766777377276010522),(1203,932333094467453063),(1204,1080987062314328081),(1205,1080987069696835662),(1206,131955220938849),(1208,1080987066475610142),(1209,118211393175753),(1210,68916704763853643288092819),(1211,3481963),(1212,8265123242997524987979),(1213,103915594293390),(1214,96218677321870),(1215,11585073225236054728730),(1216,66498483964537087903039633),(1217,1013416029702013078),(1218,139103322202328),(1219,68008571363929545369591948),(1220,1080959577744744497),(1221,1080943079768596527),(1222,14020088508102268911676),(1223,118211393175694),(1224,68917073748282960992985282),(1225,7084252354570109820987),(1226,8412710712439907877058),(1227,113813010899103),(1228,986406526565638286),(1229,8855301946026721869968),(1230,15369773271),(1232,15168299209),(1233,9298249011818089087188),(1234,8412728729038447247554),(1235,118759605280937),(1236,119861331779735),(1237,932356186829086879),(1238,15101255840),(1239,106115020226720),(1240,495226796502218654839527800966),(1241,61964827822161378482987147),(1243,58337054090517623562469515),(1244,1135040162575352020),(1245,720663361889640587),(1247,106115221528736),(1248,1080981564085100561),(1249,39216688545571643131650155491791970444),(1250,1013397337668722827),(1251,119310837670039),(1252,1013412731167121555),(1254,1974321),(1255,195614173281016867888986054670),(1256,123708816728209),(1257,27808651491856696322809878),(1258,18136064199188913963876366),(1259,309504657042854804172140847118),(1260,123709823656081),(1261,1292566082363932698),(1262,123709488251030),(1263,11806479192865420607517),(1264,13356005721448725102666),(1265,7342524800849396482188),(1266,109413823348873),(1267,1974448),(1268,869298094524833945),(1269,9298244509318241878237),(1270,11879637135),(1271,864778000343506977),(1272,1008893188419747873),(1273,118211594543254),(1274,12765709902292852490266),(1275,1855584755664781344),(1276,56825306493165181198278796),(1277,986376289995956366),(1278,68916704736828746720600217),(1279,932333094467453073),(1280,1139516820946149533),(1281,29319808829428677921341469),(1282,113813010768011),(1284,123709554892945),(1285,702640713217089569),(1286,118761685926095),(1287,87421510336545),(1289,1441249191900184608),(1290,1080966171660509242),(1291,15101296673),(1292,981870484633411611),(1293,15101296855),(1294,15168372905),(1295,8966090515553747280019),(1296,8560307181378587918530),(1297,16376537304),(1298,14430052502),(1299,94904624852840169098043423),(1300,12765561280205473407007),(1301,123709555220639),(1302,1418702609883824188),(1303,1974508),(1304,10551893412126692425745),(1305,96718234826095207838384153),(1307,981886983818403975),(1309,12765561280206010277917),(1310,7969961822627082592394),(1311,113256207663121),(1312,133605159772313),(1313,19647258430245742634549270),(1314,1026944423790395552),(1315,79172421296182),(1316,7158129430352400441490),(1317,968361891486376071),(1318,1445724207648178236),(1319,1085473625619144864),(1320,118207567044691),(1321,14020498342264422498361),(1322,12765709898993713274909),(1323,544757697290793403921059741836),(1324,118211594018951),(1325,29319845722916825407553565),(1326,972895731106177177),(1327,131955757547575),(1328,14020088509751939129436),(1329,8929206035155875692742),(1330,132506319511753),(1331,1085473625686147217),(1332,15168364745),(1333,16107880560),(1334,309514329630174497402702397472),(1335,113257281757238),(1336,1089990971088363721),(1337,138554640253129),(1338,8855491110951476633678),(1339,716158662817660982),(1340,132506923630797),(1341,1026940026482163906),(1342,131946697375761),(1343,8560307183028392280258),(1344,9298249011818089128152),(1345,9298249016765891453144),(1346,106115489857689),(1347,127557845917849),(1348,11806479192865622130720),(1349,11806479192865622065184),(1351,1013428126947156118),(1352,132506721919145),(1353,79172421148726),(1354,113259362263094),(1355,123709488210123),(1356,977399321941426193),(1357,131947905335313),(1358,131956429406262),(1359,8891893644063322628128),(1360,4612122915974116933661),(1361,5940567750393400516662),(1362,716150963417391158),(1363,716150962343297070),(1364,14430101579),(1366,873792346357121158),(1367,14020088505352482938909),(1368,940906974040123966614305194044),(1369,131955220553782),(1370,309517654212968340240143351840),(1371,131951059804214),(1372,1080977172749623354),(1373,37781330205425513064038426),(1374,98967590600758),(1375,29319808829438023770046493),(1376,120957017260086),(1377,72846451646456524242100418),(1378,127558516859049),(1379,1013397337870123150),(1380,1013412731167154318),(1381,113812742463647),(1382,842260551895662646),(1383,1080962878159519856),(1384,106114214731921),(1385,106115020071065),(1386,8412728714190879137937),(1387,8117409665079062012051),(1388,127556033904821),(1389,869298643206905910),(1390,8117414157133615882380),(1391,932325396946477110),(1392,6862837375893064073265),(1393,869295894964723857),(1394,96768768688297),(1395,869298644482064438),(1397,131951059656758),(1398,869296444452053046),(1399,10551947455322220896270),(1401,12987070831177367224352),(1402,134706416214162),(1403,19647258443765338347929626),(1404,968382784086392978),(1405,67707778714526292569571424),(1406,8633913992245169840270),(1410,9298212975316300472413),(1411,968376734960574611),(1412,968361341193633816),(1413,124259244040358),(1414,986376289995858059),(1415,1017931727178678406),(1416,15369691343),(1417,1089984367172657249),(1418,16175087782),(1419,720663362090942603),(1420,1080977173152276544),(1421,1080943082923106383),(1423,1008919575893254240),(1425,106115422724249),(1426,1080987069696950302),(1427,125907906732129),(1428,15034138720),(1429,12987070831177165439005),(1430,160949132097932079029763121166),(1431,927828392241012766),(1432,1080977170870575134),(1433,98967590600819),(1434,1950091627960025114),(1435,837768498281513018),(1436,788217906391621767),(1437,8412526042313250930856),(1438,8855094756801476567119),(1439,8855364977177434046561),(1440,131956764950625),(1441,6936818043812565958802),(1442,927843785403801658),(1444,810742502202261534),(1445,711647913545687070),(1446,58034269170230913495998497),(1447,1008911879311581248),(1448,684626314707607585),(1449,927847086019059776),(1450,1017931177355690118),(1451,65289410570967669760229521),(1452,87421443252359),(1453,15167963207),(1454,65289410570967669760229511),(1455,1080977167783567377),(1456,1089984367172526097),(1457,9298172442926029996188),(1458,8264857502583775559738),(1459,837748703112208442),(1460,1080983763846643791),(1461,1080983771161567322),(1462,968361891486474387),(1463,8412728725738905682080),(1464,788217355763310608),(1465,1080977169931051024),(1466,1017931727178768531),(1467,968383331963191431),(1468,16980517069),(1469,6936818043812565958807),(1470,118757994004534),(1471,842269348727054478),(1472,927825093705531409),(1473,927825092631789585),(1474,133606233538741),(1475,55617118610871343442477204),(1476,1080987065535692879),(1477,1080987069696835680),(1478,864776900026572833),(1479,131956429406352),(1480,106114684625056),(1481,8633787863964255625246),(1482,127556369473702),(1483,963883577538953233),(1484,1085495066498539680),(1485,15101263905),(1486,123709555220625),(1487,16175169712),(1488,16174620839),(1489,132506721837225),(1490,16241639454),(1491,8043492043707663343646),(1492,12765628834750780792858),(1493,10551803340134145040398),(1494,15168037033),(1495,1139516818261139510),(1496,1080947479962837016),(1497,1139516820946280621),(1500,7121294485151041167390),(1501,118211392954507),(1502,8412728719690920362137),(1504,869296444452093982),(1505,532372856252041408883350126726),(1506,133055538454729),(1507,896308694488260742),(1508,1085473625149415478),(1509,869293696008069174),(1510,869293696008462390),(1511,68917073748269213271957657),(1513,716156463526002742),(1514,123709823377553),(1515,132506721837201),(1516,752189109372567687),(1517,1135020365459718241),(1518,8892353066758370107560),(1519,309519165923789311319203905565),(1520,7121168378860896116766),(1521,7084252339176946802713),(1522,8412728726838350250144),(1523,4624869764775942602002249773301894),(1524,13355924648408021327914),(1525,1135039612953886861),(1526,68915893012529460567990440),(1527,68917073748281861346967709),(1528,1089984369185931377),(1529,124806650757288),(1530,1026919682631073959),(1531,842241857379213366),(1532,1085463728873414798),(1533,16242204859),(1534,16174817449),(1535,1013416030842986649),(1536,1099005867662516396),(1537,86446239585456102966550550),(1539,810742502202212376),(1540,1053941280395296874),(1542,927840490828922958),(1543,1089996466230231208),(1545,16376537272),(1546,132506319175848),(1547,1974501),(1548,264946977058585753522872246294),(1549,1053944571010342955),(1550,1008905284121591904),(1551,702645114417979425),(1552,711654509138894875),(1553,6862891406993494630427),(1555,8855491099955487432747),(1556,10551803352778528759833),(1557,869298093987979409),(1558,720663361889624199),(1559,11806425149670160719904),(1560,11806208974138932191257),(1562,7600896314764337471503),(1563,8302030247994227081244),(1564,869298093920878737),(1565,1085463728873529489),(1566,869297544030847121),(1568,10551974491763392094230),(1569,1013416029702013070),(1570,529886699713699103678827380822),(1572,27112915043),(1573,788217906391629969),(1574,1044959370243588263),(1575,87421711687819),(1577,58337459954917691727519774),(1578,8855301930079440609313),(1579,1974381),(1580,963817603619627039),(1581,864774697848676383),(1582,711652310518341665),(1583,981883686357368922),(1584,711654513232846881),(1585,716158662683549838),(1586,8855247897882786537551),(1587,106114684493857),(1588,133605159870645),(1589,8855365003017500991585),(1590,869298093786652817),(1591,7895891089862395871265),(1592,810742502202146832),(1593,54408008319310178454085665),(1594,871585958027251671998940250144),(1595,869293696008462448),(1596,106114214764689),(1598,7600761203479598972961),(1599,8855139800492855271457),(1600,8855139800491848491041),(1601,940910601039015841510602686524),(1602,927847637990088801),(1603,869295894763380881),(1604,8043649714780571410522),(1605,9298140877040802078813),(1606,13892771975),(1607,8929309626741921038352),(1608,14430101699),(1609,623994323983075667427231891596),(1610,9298212957725321977899),(1611,5801308950768048777592174132060182),(1612,133600864059416),(1613,7600927856462121926753),(1614,1094495120403849351),(1615,720663362091008139),(1616,968380033428299918),(1617,869297544030838929),(1618,8634085101539662078048),(1619,8412728727938801459403),(1621,67705712670180088998838368),(1623,8043618171438351753274),(1624,7969961827574884679814),(1626,8264843959342521901081),(1627,67706967192906584519057504),(1628,927825095786635288),(1631,10552181674940316254239),(1634,71032804631086303169601739),(1636,968370137823649937),(1637,702640711069343769),(1638,932333094467477639),(1640,8892348576355164209346),(1641,16175087785),(1642,16175087790),(1643,1013430876934234265),(1644,8892348575805341171864),(1645,1013430876934512799),(1646,1013412731167056011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577287,get4 s2577287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdde3f5837d1561 0x2e21bcc4ad0489 0x29437c809103e2 0x29b416582d5057e) (w 0xddc1bc87f110ca 0x12b428d86930da6 0x1fcc5ac898886ef 0x58422989170a62)) (q (w 0x44c0ae81c1037a 0x114c62a415d838a 0xd943a3837702ba 0x17942ce84e3019a) (w 0x143c21e8511095a 0xc02c84870a2e 0x1634536415d8bba 0x145c415881d0fce))) (q (q (w 0x1fc4163874e86cb 0x19a446a8a8b0fd6 0xdde28d86990d22 0x17941bb84c50501) (w 0x177425682bf06ca 0x10440ec826c86ef 0x21a442487f70ec6 0x41c15f836506ee)) (q (w 0x12b42f284e30b1e 0x121c28b850f0852 0x5742ee800300b2 0x20ac2c6864a84db) (w 0xdac063828486cb 0x56c43e827106fa 0x9143ae87850fe2 0x18ac30988d50da6)))) (q (q (q (w 0x1a6434886930cd2 0x1d1c5b488410a36 0x124c0ae826d06ca 0x17942ee859d09c6) (w 0xc28b8059095a 0x98c071889e818f 0x6d44f581071222 0x121c28783e10bca)) (q (w 0x177428b851103e6 0x32141a98c0c81c7 0xdd41de83bf04be 0x146c34986d31906) (w 0x5761a986a2820f 0x25340ae8c791819 0x131438981e90dde 0x7cc25684e3020e))) (q (q (w 0x57463c8ace836b 0x6d4229896d129a 0x145c28885e501c6 0x31c02c85dd0006) (w 0x138c635810681c7 0x41e28b8511095a 0x303401b82ef0179 0x1bbc389894d15a6)) (q (w 0x41c0e281d703a6 0x143c21e85110ea6 0x1d7a083c4870a2e 0x23542298845058e) (w 0x138c256851b0d22 0xb8c10480b8836b 0x28c405280730df2 0x210c0ad83a31146))))) (q (q (q (q (w 0x1a6431581b50eba 0x254425684e30a36 0x31c07180cd020e 0x145c288850f087a) (w 0x121c2f285dd0006 0x18e450a400380b2 0x1f4c02c84bd0fb2 0x1f92001c5e90006)) (q (w 0x12f4287405983a2 0xc1ec83d7079a 0x9cc03e40038bba 0x30c407e8876818f) (w 0x38e2de8a22819b 0x2d4438c81e70de9 0x6d61788b90820f 0x9c2122c6791079))) (q (q (w 0x3072136c15b0f4e 0xeac60e4285935e 0xd960da8911058f 0x2ea21bbc0d71165) (w 0x2ea21bcc57309be 0x1b621bfc98d1006 0x2e4c3af43ab966a 0xf661068056876b)) (q (w 0x10061ac89a71721 0x21421eec1cb07b9 0x7cc1b2440f994a 0x10ae2b9842a86cb) (w 0x1d62217c41113c1 0x28a21d1c83d0746 0x213a232c1d911ae 0x72c3ac425d84ba)))) (q (q (q (w 0x11e64f787ed0e76 0x12ee074810f027d 0x10ce08384330fd9 0x1fca1d6c2bf0759) (w 0xbbc5c844df9142 0x1c0c0ee87268a1f 0x14921eec3e907ba 0x52c1ea43e9897e)) (q (w 0x14760a580cc87ab 0x13822abc8d1185d 0x1386432875f0faa 0x129c254845f0cf5) (w 0x1a244bb842e8ad3 0x13be20884ee8aef 0x18361fc824f0a9d 0x2152223c4ef088d))) (q (q (w 0x5a43ba44ef881e 0x155c4c6461d82da 0x18e613e82288aaf 0x2482321c1ff0a49) (w 0x7643a5464b85aa 0x7f45c446798f7e 0x7f44b581fd12da 0x1a065d3875c8cf7)) (q (w 0x30ba343c16d033d 0x2fbc538468990ea 0x2a0c50d468b8a06 0x1a8e42f8839097a) (w 0x1d2a31ec3530c79 0xc2a072c0ff01ca 0xeec19186cb0716 0xc8e46c8a3a81ff)))))) (q (q (q (q (q (w 0x1ace0d6887d1845 0x1b061dd892b17d9 0x1e8c254808f0235 0x211a365c6c307e6) (w 0x12b453d86590aba 0x1b0c40a885f0d96 0x2c4c3918ba501fa 0x82410788530e86)) (q (w 0x11da365c21503fa 0x28f458544779106 0x105c20e8a7b0a5e 0x10761f9881510be) (w 0x1b0c1f9800508ee 0x1bf407e864a88ef 0x9445658095174a 0x7ac1a4886b0a5e))) (q (q (w 0x1c8c2c3841900e6 0x131453d88531212 0xfcc40a885f097a 0x298a325c4770d86) (w 0x32c421083f30ee2 0x1b0c23b88150c96 0x20543258cb1083e 0x1072325c4770d86)) (q (w 0xe6c2f8441d883e 0xf041dd86c10432 0x2dd456580950566 0x14bc1288b0b175a) (w 0x131453d89090832 0x217c34b8cb1097a 0x1b0620e83f3102a 0x9445d6863d11cd)))) (q (q (q (w 0x1442978a7b07ca 0x1d2436084210836 0x11dc32587f5083a 0x1b0c1f9881510be) (w 0x11de0148cb0883b 0x1076361841d1129 0x249c16587771139 0x2fc231ec0850596)) (q (w 0x1494429464b883a 0x83c371c4530d83 0x21ac20e88290c96 0x1b0c262835b105a) (w 0xbe405884d28e73 0x44c0fc8ca10286 0x21aa39fc35b098a 0x1b0c262882d0c96))) (q (q (w 0x1d161c385f88c97 0x8443a3c45310a5 0x21ac20e88290c96 0x192e36184c5105a) (w 0x1d261a0833b1295 0x24740a482df0d76 0x214a3adc7e10e86 0x107410382030ca6)) (q (w 0x277c2f1886e8ee3 0x211c40488668eef 0x178c43785ef0bda 0x1d6c3bb866311aa) (w 0x1ce43fa841d1052 0x115442947778e86 0x1d840fb81fb0dfa 0x192c1a387710eee))))) (q (q (q (q (w 0x7de0e2841d1052 0x288c416832d0b89 0x20a436184c5092e 0x131425385f3083a) (w 0x183c41441fb8d86 0x19425845c5883a 0x13cc2748743108e 0x19434344b189c6)) (q (w 0xe1c1be87430fc2 0x303c25885c506ea 0x217c1aa835d024e 0x1a5c0fb87390fea) (w 0x1b0c0fd8115021e 0x7ee02f81a080cb 0x1314032882d092d 0x1b0420e88290d86))) (q (q (w 0x1960fb86c3098a 0x12c653485df0a5d 0xb6c2ef852f1829 0x303c1f28589173e) (w 0x217c51185c10b7e 0x248c24b8589902a 0x194437852510a6 0x20a436184c503ee)) (q (w 0x19443784b1083a 0x13434b40658d86 0x18bc0e081bd01ba 0x13140fb811314ba) (w 0x2b543a141f78d86 0x7540e588530dfa 0x1940fb8ba503b2 0x205442f87390fea)))) (q (q (q (w 0x7de27d868a80cb 0x12f428f881510be 0xe1c28e44b18d86 0x178c2f7886f108e) (w 0x744258875b0e86 0x2482258c0650e46 0x18f4042886b139a 0xd2407e841d1052)) (q (w 0x1476032872303a2 0x14742e2c5750149 0x10744148497174a 0x125e5d284b110a6) (w 0x194a28ec32d06bd 0x10742588853092e 0x10745b04497974a 0x12c435188528963))) (q (q (w 0x155429e8c8f0b96 0x12c4371886a8963 0x1b2c3fa841d1052 0x125c3fa84b110d6) (w 0x12f43a345f38dfa 0x107441486c30be6 0x125c3fa84b110d6 0x1fd4258886b08ae)) (q (w 0x125e20e8829092e 0x1d0c42381f113f5 0x190a2f9c4f309d2 0x114c429860f897a) (w 0x107424b882917e2 0x12c4435463d8d86 0x2f5c37e44b18c7a 0x17b42978c1508aa))))))) (q (q (q (q (q (q (w 0x20a42748a9f0fc2 0x18f44358555083a 0x1c8c25887f503d6 0x17ca325c86f00ca) (w 0x305454f86530122 0x17ac2f7852f0fc2 0x1074437864b108e 0x21ac25887f503d6)) (q (w 0x19439184970c7a 0x17ce5bc8a7a883b 0x177c2978a650b12 0x21ac40a885f083a) (w 0x287220ec6c30c7a 0x217c2ef852f0be6 0x1b0c31e886b102a 0x2e845ca4589883a))) (q (q (w 0x14bc66945f38aaa 0x2a7c27488470bd6 0x162443785f30fc2 0x12c43fa81eb083a) (w 0x21ac0328723102a 0x2a441af441d8c7a 0x2e7a258c32d0a7a 0x336412f852f0ada)) (q (w 0x268c291820106be 0x20b419684b11506 0x107442984bd1446 0x125c31e886b0aaa) (w 0x19642f86c300ca 0x153a20ec8751511 0x95414344b18a5e 0xaa40618045003a)))) (q (q (q (w 0x19240d881af0556 0x288a00ec3190c56 0xa6c4f340458b7e 0x7c40de40c3945e) (w 0x13cc48c428782ca 0x741d842a9870e 0x1f2200ec6690766 0x65405b406580ca)) (q (w 0xaae5e78522832b 0x4d60d081350179 0xc6602f81630341 0x30ba2b6c2110181) (w 0x7e40de4589870e 0x17ce27484d88b7f 0x202231ec29d0179 0x2dfc0e145778aee))) (q (q (w 0x46408b876c8c97 0x1a1e54885da8ca7 0x288a31ec2970c79 0x2f9a345c5551586) (w 0x12c234bc00f0012 0x1b12159c2b30bba 0x221a258c35d06aa 0xf343ff46a38aaa)) (q (w 0x15544438a208d83 0x28742be852e8d97 0x30322bec55f1216 0x288c2e0857d0186) (w 0x160c4d087828dc7 0x2fcc009800f0012 0x170437180c3145e 0x1554443857d0a7e))))) (q (q (q (q (w 0x1f5a371ca23008a 0x332359cc030d66 0x12640d640cd83a2 0xe3c21887e88933) (w 0x159c46344318712 0x1d522b3cb59189e 0x337446346fd98b2 0x20bc3aa89c916b2)) (q (w 0x1c542b387548e47 0x159e41781eb03b2 0x841c4c38902ad 0x143c3bc4739838a) (w 0x7140108c3d0e72 0x72c39187148e73 0x1fa401081dd03ca 0x131c32147238e72))) (q (q (w 0x1cdc41987ff13a2 0x141c4c047438e46 0x1fa43a186fc8e8f 0x1c8c39b85670e72) (w 0x159e39c80210fd2 0x1d540e28c631889 0x1bc40f1873703ae 0x1bf62b3882f18de)) (q (w 0x84391c38d1685 0x1bf4463804d009e 0x75c3aa867515a6 0x7b43f481e30e6e) (w 0x159c4178c6f0de2 0x59401046fd838a 0x1d5437e81110b7e 0x31bc0eb87e90e6e)))) (q (q (q (w 0x1bc441781ed03c6 0x30dc29146fd8ace 0x14940c286fd038a 0x27020c2c6fd038a) (w 0xbf41ab877905d6 0x159c37883bf077a 0xbf60e2881b0dfa 0xe2c3bc835712ad)) (q (w 0x333401082fd0862 0x7840e487e90eaa 0x1bc40e281850e6e 0x30b456441858ace) (w 0x1cdc3aa802102ca 0x61438a81db039e 0x1bf42b386f1038a 0x5945bd81bc830b))) (q (q (w 0x76c0e787370eaa 0xd6c1a987150522 0x842b386f11066 0x7141df83bd04be) (w 0x6fc04c8b9685fb 0x231c1788177106e 0x1d5438a88f917fe 0x1cdc3bc81c903b6)) (q (w 0xbf41c684310716 0x159c37881c50042 0x1cda0c2c1850dfa 0x79c0f087150556) (w 0x1bc437e81850fd2 0x20cc3ff81c50ace 0xbf607481a0830b 0x10c641a85cb0f89)))))) (q (q (q (q (q (w 0x17522b3c32915b1 0xce415346f18a82 0xa9e33486490766 0x155a19cc085139d) (w 0x2e1237ec38709da 0x17a4361473786a6 0x176a361c0210f76 0xeea28ec5d50a3a)) (q (w 0x37c18643bb86a6 0xc362678a0881bf 0xaaa267c42d0a02 0x24c22642ab840e) (w 0x1d0e53b81bc8e73 0xea3aacbd30379 0x96c057801f0272 0x176c205854d089a))) (q (q (w 0x13342ac83ed0a4a 0xee0e586d4803f 0x2be422815b0fbd 0xa4a09ccc5b0fd9) (w 0xc0c61481cb91ba 0xc0e04a890884b7 0x2cb2205c20316ad 0x101c4ca454d8692)) (q (w 0x65236ac13d0282 0x83c05e418b8316 0xb5443d8a30832b 0x138627088448eb7) (w 0x1c643ac81d10271 0x171c03241398502 0x1d861c385568503 0x2e236dc6db0eb1)))) (q (q (q (w 0xba41e0406180c2 0x207c063873a8ee3 0x1f6441e884f10aa 0x17a414040c78d72) (w 0x1de649a87fa8eef 0x1d043af808509c1 0x2952270c82710da 0x2354311814b0932)) (q (w 0x12642f283b48933 0x198c33286d30bf6 0x17ea140c4ed0502 0x1d3c1c3828118ae) (w 0x198c33284990da6 0x124c472428189da 0x1afc3b386308efb 0xa3423f85370aa6))) (q (q (w 0x61c3a283850bf6 0x126430d86d10312 0x171c2e5877d0296 0xe1c1d8825709da) (w 0x172c14087b313be 0x172c3bb87b08503 0xe1617183c0851b 0x28c46280d50381)) (q (w 0x72e0e586ba88ff 0x3c224cc1fd13fd 0x32c19a848b019e 0x3032065c5c1072a) (w 0x157c5d140f185d6 0xbbc1ab83b88917 0x125e2e484968a6f 0xc6229bc20f0a6d))))) (q (q (q (q (w 0x7bc33a431983e2 0x170610587468aa7 0x1f230dc3cd1479 0x1a8c345407d89da) (w 0x84610888bc8c63 0x27aa2a6c1d10a99 0x221c53f468b982e 0x1d1629d8a808d7f)) (q (w 0x325a01fc265007d 0x13e427a47478356 0x1a5e121869689eb 0x32a110c22104ed) (w 0x1a8c66840cb86a6 0xb2443d81ae84ef 0xd44004477780f2 0x214052477d86ae))) (q (q (w 0x1e0e47a80a48f03 0x8342904785857e 0x1e3e0a9873a8f13 0x1e8e16b897b077d) (w 0x2f823d3c047091d 0x14d43ec47bb8402 0x31c22984e08a6b 0x318465a871889c3)) (q (w 0x17430b86728f93 0x624137827501ce 0x61a02ec36b030e 0x1ca426d40e78246) (w 0x1c5c07e87bc8247 0x5f402481a8830f 0x98c572417d8306 0xb640524189958a)))) (q (q (q (w 0x20740ad87d285b3 0x1340c146178ea6 0x1ca602884268ce7 0x1f560e281a508f1) (w 0x10723edc62b197d 0x1c5c3f581b10692 0x10763de87d7030e 0x1c4c066c37d0199)) (q (w 0x1ee430b87d30fce 0x114c54f875e8c2f 0x1d8c36d874d0e9e 0x1f8609c87530eb2) (w 0x12ea337c10f0cdd 0x153439247e99112 0xa9c35647ef8f96 0x1fd6274882a854f))) (q (q (w 0x1f8a3fdc0cd0fd9 0x200e48d872f070e 0x20720bec17d0345 0x2b4c4f847f58fea) (w 0x206e1be8ab4902b 0x2d8c1b18be50a49 0x7c23d851e86c7 0x155453c86311586)) (q (w 0x121e243879a88f7 0x1cec3f681e10de9 0x225c4b94631971a 0xc940cf43eb87d6) (w 0xeac2fd432586e6 0x1e6e4e88b6e8757 0x16c206bc0d7061d 0x17f4345430f8b9e)))))))) (q (q (q (q (q (q (q (w 0x121c54145938b26 0x225423945fd8aaa 0x11ce4d28483123e 0x1a2e0a1832b027d) (w 0x1f5c0a58c210e5d 0x2b4412148239432 0x20a62e380208487 0x1faa417cbcd0dcd)) (q (w 0x110241ac7170692 0x7543ad483980a2 0x1ecc0ea86e68eb7 0x211e4a287bc9083) (w 0x29c2425caef0f79 0x14465844b5896a 0x214e3668895089a 0x19242bc5e70005))) (q (q (w 0x216e2e488598bd2 0x15c4405485f8dce 0x29437d82e50b2e 0xe0c0a9827306fe) (w 0x104442f86e900fa 0xeb45cf485f89da 0x184c36386e7066e 0x15c434686fb0cd2)) (q (w 0x54c4058ba906fe 0x1bac1c384ed0822 0x22d401d43ad90be 0x12e4253403b86f6) (w 0x2143f744b988d2 0x1fbe3b1882b0fee 0x20ac0f582a717d1 0x1c9464a87cb10d2)))) (q (q (q (w 0x217e5fe8bdc854f 0x14d2153c2a71091 0x1c3a29ac3b3115a 0x219e380871903ca) (w 0x3072435c1dd0e75 0xdaa437c329053e 0x4345564873945a 0x15e46258c3b1672)) (q (w 0xc3618689a4821b 0x2c545cf82591829 0x9a6134840890eb 0x692204c8410e95) (w 0x3402f80f3065e 0xb2403c801c81e7 0x1e62f48bfa803b 0x2e6a164c63d0741))) (q (q (w 0xcbe23c83dd097e 0x2a2211dc23b1335 0x3ec1a748419292 0x8c431686090caa) (w 0x17da07dc0c50626 0x1804303831b125e 0x1ed43b387c106fa 0x8c616782d3057e)) (q (w 0x41418dc9090041 0x1ee436881058462 0x1cc03d80770cae 0x9d407d89d706d2) (w 0x1d9c3e0837d06c2 0x8c616782d30f6a 0x1cc03a80770209 0x1b4451881af0f72))))) (q (q (q (q (w 0xdac32e86570c22 0x4161be83610462 0x186418285c70215 0x1824302834d0c9e) (w 0x1dc062831301f6 0x188c32b81af06d2 0x2aec331827504de 0x1f041be81050762)) (q (w 0x2af207dc7b50ece 0x15c42ca82db05c2 0x155418883170bee 0x41618d85c7060a) (w 0x17dc2d1847d0ca1 0x4143e38573131a 0x1dc06286090c9e 0xda43dc807300ea))) (q (q (w 0x195c3698a31035e 0xd8433186650c46 0x1d9c1be8777014a 0x3ec3e340758f6a) (w 0x1d454583af05aa 0x279c3e3407586fa 0x198c54582bf05aa 0x1d603a81ad0c46)) (q (w 0x1d416f87490359 0x179c032407586fa 0x6ea062c5c900ef 0x242207dc163010e) (w 0x179403241058126 0x192118c5c90217 0x9d62e4826f8bba 0x2e3a167c1130b7d)))) (q (q (q (w 0x7a400b42d39436 0xc1608b81191612 0x110c001858f05a5 0x1942e586c309ae) (w 0xcac0d443118b92 0x159c2de81f11826 0x2fcc5f5807d0e62 0x29466a8273056e)) (q (w 0xbcc17a82ed05ce 0x135c00182bf0aaa 0x1942e586c30886 0x57442f42ed8b92) (w 0x229c57986c9183e 0x1ab435586490d2a 0x110c13982b717d2 0x172c36184c5095a))) (q (q (w 0xbce29482ed057e 0x1ab43348535169d 0xc4c62b85648627 0xb942d48c13068e) (w 0x12f42e480650bd2 0xafc2e586c3098a 0x1fb2189c5290822 0xadc17980c706ca)) (q (w 0x1942f48313014a 0x1b0c25e84430b92 0xbb426b82bf0b96 0x58c0b0822685e7) (w 0xb940e181c1043a 0x33544f6802f138e 0xbb417985490a8e 0x12f422185550d46)))))) (q (q (q (q (q (w 0x8762e586c3098a 0x29466a8529054d 0x2f6c17a82e70fee 0xd842b0821d10aa) (w 0x177415f84c5097a 0x1724032844309ae 0x21a210ec5cb0d86 0x29b43f842a78bca)) (q (w 0x302212ec84f04ba 0x9745fe873705d6 0x12b42ee821d054e 0x179415f84c5097a) (w 0x1b0c2e480650aaa 0x179c421421d8b96 0xb9c34a865a84bb 0xadc54580a50cce))) (q (q (w 0x57e15f87eb02be 0x2ff439b82eb18bd 0x20f42ee884902be 0x110c10e825d0bce) (w 0x179426284bd095a 0x1b0c2e480650aaa 0x1cdc078415f8b96 0x29b2078c55517fa)) (q (w 0x20ac07887e703d6 0x1c4c2f3881d0bba 0x131425e84ad103e 0x2c4453d40f1857e) (w 0x279a10ec6a30b0e 0x57c4f340f181e2 0x172c361821d01e2 0x1472078c5c900ca)))) (q (q (q (w 0x288c42f85ad14ba 0x20b412f855501c6 0x335416d8bf482bf 0x20b412f815f0a92) (w 0x279c29d855501c6 0x1942e586c301e2 0x2fcc58a40f18b92 0x16a466a415f97ea)) (q (w 0x14ec12f815f05b6 0x9764168a2301c6 0xce420e83a50fe1 0x179c3f08617010a) (w 0x172403281390fde 0x217a153c0a506c2 0xafc29682a70e6e 0x177410e84c5097a))) (q (q (w 0x3c44f3825d0aaa 0x172c36185c900ca 0xa9c6268548854f 0x16c2153c9e70aaa) (w 0x2d4a175c5470936 0x1a5463a42ed8766 0xbb62f382ed0cce 0x1bd43f6815b00e9)) (q (w 0xbb441e8855109e 0xbac29685e70fc2 0x16f460983470642 0xedc11e815f0bba) (w 0xb9c17082db05ca 0x12f4262821d054e 0x279c15f825d095a 0x1942e586c30aaa))))) (q (q (q (q (w 0x3c607883610b92 0x210210ec37d05bd 0x87443e83410676 0xffc3ca423d86fa) (w 0xfcc22488530ede 0xddc2d8425d8006 0x16ec25382a78bb2 0x11c418442df88d2)) (q (w 0xbb62af868685d7 0x27ca179c0fd10f9 0xc262d7822d022e 0x27c04c80a30f32) (w 0x2e3a189c3f3089a 0xc4c25e831781e2 0x172c36185c900ca 0xc3e18785468637))) (q (q (w 0x8b418d89b314f5 0x46426284c107a6 0xc6e2e586c3022e 0x174c07f82e3171d) (w 0x151c128830f0ab6 0xc4c25e80f10636 0x127c24e85c900ca 0x172c36181170232)) (q (w 0x14fc18585b081ff 0x45c07f82410a72 0x1942e586c3093a 0x89a07fc3610b92) (w 0x16c424d854f004e 0x7040b181610616 0x90647e81f3037a 0x60423880db0b61)))) (q (q (q (w 0x36e0de81c1009a 0x12f41b082410cf6 0x3fc07883130bce 0x172c36185c900ca) (w 0xd8433d88de8483 0xe5c0c98c928637 0x6f40e083bd0e52 0x16e42e8831b03e6)) (q (w 0x23f453d84bd0482 0x17945a085e70006 0x1b0c18980ff01e2 0x64e2e480650b96) (w 0x90639487ad0881 0x1bc0c080550881 0x162a037c2410386 0x36c0fe806f0bba))) (q (q (w 0x8fc2de815d05d6 0x179c53d80030326 0x179407883611682 0x19407f88fd0626) (w 0x1be2e586c30b92 0x36e2a085af0955 0x19ec4b6863d1935 0x12ac2eb8c0113ca)) (q (w 0x12f407885af0b52 0x1bc06d8313098a 0x1b0c2e4806501fe 0x54c380406f8b96) (w 0xcdc41a834906d2 0x1a643348613075e 0x1ae4231851b1236 0x12b42ee80db81e2))))))) (q (q (q (q (q (q (w 0x172c36184c5097a 0x1724032852d00de 0x27c04c830881ff 0x1bdc11641939212) (w 0x3c408c81170483 0x64c2f380ff097a 0x172403285cb0d86 0x12ac1fc824085d7)) (q (w 0x3fc25e80f10b5e 0x172c36181930bce 0x90617585c900ca 0x2e3c07dc1f101f5) (w 0x179c07f84bd01e2 0x1942e586c30326 0xe82175c2eb0b92 0x6840d280eb1282))) (q (q (w 0xd8418b81f100d6 0x109c001806f097a 0x3fc0b0852d05d6 0xf4c29c8a7b0bce) (w 0x172c36182410326 0x1942ee85c900ca 0x2445c740eb8b92 0x21b416a86fe81ff)) (q (w 0x36a120ca890766 0x12b40e1899902c2 0x179403784c5097a 0x11c408b89f30bba) (w 0x172403285cb0d86 0x11c408b89f301fe 0x12f407885c900ca 0x242207fc5cb0d86)))) (q (q (q (w 0x313c59f42d58146 0x17942ee80db062e 0x183407f85e705aa 0x12b407885c900ca) (w 0x172c36184c5097a 0x1db207fc0eb00de 0x19841e186af0086 0x271c49d88d30d36)) (q (w 0x7c46278a4b04a2 0x12f425680f101b6 0x1bc2e586c3098a 0x179407f80a501d6) (w 0x179c07f87990bba 0x1b0c2e4806501d6 0x3fc3cc8b8f0b96 0x1b0c25e80f101d6))) (q (q (w 0x31e460e406f8b96 0x1fb406dc15d129a 0x1bd435686691466 0x215406384570856) (w 0x2943cc881f0bba 0x131438c80f110a2 0xd842f3883d109e 0x12f403785c900ca)) (q (w 0x702075c5cb0d86 0x2440f88c4f1786 0x1cec175cb8f01ff 0x177442a84ef1016) (w 0x3ac30682d512f2 0x172403285e7107a 0x12f4427880701e2 0x3ae03785cb0d86))))) (q (q (q (q (w 0xc5a184c5dd10a9 0x172403280eb0326 0xc4e2e586c3097a 0xc4c0f88a4b01fd) (w 0xc242b9880b0e76 0x64c4bc80f110a2 0x3ac2f3883d109e 0x1bc2e48065100e)) (q (w 0xc4e2e586c3097a 0x115c06380db0de9 0x1fb440f83610bba 0x15ac35686691466) (w 0x25e418980a504e6 0x3ac29481930bce 0x21442e48065109e 0x1bc262871901e2))) (q (q (w 0x17942e586c3097a 0x1ae2037c5c900ca 0x214440f861505d6 0x1fb4484837d107a) (w 0xc4206dc309109e 0x3ae4ae877b0122 0x32c2175c1f3162d 0xc4631787f51776)) (q (w 0x1b64310861300b9 0x20ec3898383155e 0x2e3c6278cc90e6a 0x1b0c5dd88210ff2) (w 0x257202ec0f10b96 0x116c22e805d16e2 0x15cc229831108b2 0x1bc372862f0d82)))) (q (q (q (w 0x1b0c2e480650bce 0xaf202ec5170b96 0x1a5c28e827b0a8a 0xa9c52e85bd11ce) (w 0x14ec5d684a70946 0x31a4473427b812e 0x19a454487f3054f 0x13642ec868d068e)) (q (w 0x104413d845f0b56 0x13a404b8909104e 0x3c402e88450d36 0xd842f386e50c5e) (w 0x1b0c5d685c900ca 0x176037853b0b96 0x21b446589090ced 0x1b9431780f100ba))) (q (q (w 0x172c361806f0546 0x24b202ec5c900ca 0x219435780971212 0x18bc37285e500ba) (w 0x1b0c2e4806501e2 0x1b7a02ec06f0b96 0x36a188c6f3075a 0x242400182a71436)) (q (w 0x3c431785e5012e 0x1b0429d8bad0bce 0x1724032845f00ba 0x36e03785cb0d86) (w 0x32c4075c0eb0ee9 0x1b0431786e501b6 0x172403285e700de 0xb3206dc5cb0d86)))))) (q (q (q (q (q (w 0x137c120815309da 0x7fc3f9898f0e82 0x28ac54b809703ea 0x2144422869b0a4a) (w 0x17641a380db10da 0x1b942f2845f0b56 0xf942f380f10c5e 0x29a429d836105be)) (q (w 0x172c361806f0d82 0x17602e85c900ca 0x283413d80eb0d35 0x1b0431786e500ba) (w 0xd842f380f100de 0x172c36185c900ca 0x16a437884a280bb 0x1bc2ee805d0b5e))) (q (q (w 0x172c36185c900ca 0x21c0fe806080bb 0xe4c1cb801280c3 0x3ae4e3851c81b7) (w 0x53a120c1ff1895 0x7cc51b414f83fe 0x9ee08c81c10386 0x26bc52782671675)) (q (w 0x1e6a133c56f0782 0x9841e0420b8416 0x504203803d054f 0x27c13d42cd827a) (w 0xc4e0cc814485bf 0x18da09ac2030269 0x9444d431782c6 0x23745d5402b8056)))) (q (q (q (w 0x84c5de42938526 0xcde2bd83a08637 0x1b7219cc7a7037d 0x19a450943498416) (w 0x13742b8868d0b2e 0xdf4276880b02a6 0x287c1f58706869f 0xb944cb821686cb)) (q (w 0xdde1f9885286d7 0x298a1d2c87104b9 0x128c24183a509ea 0x97454143a58a3e) (w 0x147c1d283ef134a 0xe9638884bd0e3a 0x13e400186cd06c9 0x1c741d2851f0a02))) (q (q (w 0x26121b2c4bd0e22 0x24121d6c3a5097a 0x12f41d287110e3a 0x1c2a1b2c365075a) (w 0xfd45c043a590b6 0xadc2ee8724875b 0x1c2416585e50e3e 0x1c842e4805d00ca)) (q (w 0xe94386870f06ca 0x1c921e1ca0f0e16 0x1774389871f0846 0xd94390898f0bca) (w 0x19438087170e1a 0x5e402a81630b92 0xe961d2870b0786 0xe9404380991971))))) (q (q (q (q (w 0x2a21d2c3650e42 0xa40de847703fe 0xe9458484bd0e22 0x23fc65c41ff8546) (w 0x1c840ff80a50482 0x70c1d28b0906ca 0x1c1a0ffc3a51612 0x12a425380dd075a)) (q (w 0x12f458483650e42 0x183c36e81ff074a 0x1942e4870a83ff 0xf740ea8348874b) (w 0x1c0c38787110e3a 0x269412e434983fe 0xdf427189370ab2 0x1c742ee87250a3e))) (q (q (w 0xd24386870f0e22 0x2a221a4c4bd074a 0x1c7a1d2c37d14a6 0x1b4c4c683ad8bda) (w 0x3dc1ee81ad0c4a 0x1c8425e851309f6 0xd240ff870306ca 0xddc00143c389c6)) (q (w 0x1c9425e87110786 0xf4e2398a0c8787 0xeb21f5c4970e15 0x29c41e9871306fe) (w 0x1c8425e87110e3a 0x1c5c271834906ca 0x2921d6c3c30e4a 0x162438f811b0056)))) (q (q (q (w 0x188c3698663131a 0x3dc06c81ad0c4a 0xf741f784a90946 0xeb427d89a50e02) (w 0x1c8425e87110e3a 0x7fc381870f06ca 0xae39284e30692 0x32621d6c1ff07d5)) (q (w 0x7fc38187010296 0x97627d825c8787 0x1c7401583ad0786 0x974380402b8e22) (w 0x1c94387802b070e 0x1c040fb87110e3a 0x1c74392802b070e 0x12d2015c70f0e22))) (q (q (w 0x1c7438885010a0a 0xd242f4802b09f2 0x854494402b9436 0x1c8425e87130a4a) (w 0xdda015c02b06ca 0xae01584bd0e22 0x23da10ac5cb0e29 0x1c1a12ec4e509ce)) (q (w 0xd266278a4b16da 0x852079c0f30631 0x31740e2870b0692 0x41c38c83a910ce) (w 0xc660788bb0842b 0x1c4a1b2cc79180d 0x1c64385898f0632 0x6fc0bb870d0f2e))))))))) (q (q (q (q (q (q (q (q (w 0xc665258707010e 0x1c4c5d880f10e15 0x45c38681c10126 0x7146308319160e) (w 0x1ec3dc43198e32 0x13444c343a98dce 0x1cdc29743ad8a4a 0x16621e1c55519aa)) (q (w 0x115c417426784ce 0x1b0c2e587c70f72 0x172c36143d38712 0xf841f1851487d7) (w 0x57a1b1c36313b2 0x1c3a1f0c0c301c6 0x7a438343e3842a 0x114c2ba87c687eb))) (q (q (w 0x134a203c7b907ff 0x74436e441d85c6 0x75438141d18dc2 0x99a0e8c1d103ce) (w 0x12f451541d585ca 0x108e236806484cf 0x192224c5bd00c9 0x167429744638b62)) (q (w 0x11ce2d4806488db 0x19223ec5ad00c9 0x11c4032446988d2 0x120e2d5806488e3) (w 0x26e224bc59d0be1 0x167453144b58b3a 0x135e2ce8a7089a7 0x1d1226cc59d1789)))) (q (q (q (w 0x167424444dd8b3a 0xe00180648913 0x192071c0e300c9 0x31a403244df8dca) (w 0x13d62ce8af489cf 0x1e8227cc73700c9 0x167406b44fb8b3a 0x144e42b806481af)) (q (w 0x19228ac59d0bf9 0x64c032430f861e 0xc2618480648327 0x37a25cc4b900c9) (w 0x327403240df8b3a 0x7de2ce81f68a5b 0x1921f0c3e100c9 0xc3421640659482))) (q (q (w 0x3c442c87d8861b 0x7145b6873a8a5f 0x13bc3ec806f1016 0x14bc137830910b2) (w 0x9ea29cc4df0216 0x7cc18b427b813a 0x192c0178af88a77 0xbe04e8119000e)) (q (w 0x253c1338c4b171d 0xb544a782670cf6 0xbc2e48acc84cf 0x2b32133c85904ce) (w 0x15a229fc02f10b6 0x7d439645419532 0x150427484ed0f7e 0x1f2c3e287bd0822))))) (q (q (q (q (w 0x1cc2f185ed0bde 0x24437382a31192 0x286a2a0c53f0386 0x45c2a0454989c6) (w 0xbc42d8769160e 0x24644c687c6805f 0xec427486650da6 0x1f143de87cb0f7e)) (q (w 0x18dc0e2885b0f66 0x14fc13385e30bda 0xbc49282bf0bde 0x263431f851c8a83) (w 0x13b433286d3097a 0x1ef43e5872d0762 0x2b1c2e487b30f8a 0x71447d81130a82))) (q (q (w 0x21642f6897d0c6e 0xafc2f782670bc6 0x25c13e853f124a 0x304c11d4541805e) (w 0x13d449282670482 0x345a1832110b2 0x9f42a0837506e6 0x28fa11dc53f005e)) (q (w 0x1cb462786e71776 0x1ecc3e587bf070e 0xbc2a085e304ce 0xbe42c85c90476) (w 0x54c27683830585 0x99e19186c68477 0x26c2161c1ff10cd 0x1240298b6312fa)))) (q (q (q (w 0x1cec0488b0d1896 0x77466581eb0d3a 0x44c08b81c50586 0x40407f42c38232) (w 0x79c0f580170efe 0x46416183171612 0x1c1a07fc1c5022e 0x5fc0f3877f0556)) (q (w 0x7145b68b710a62 0x2dc20bfc09d012e 0x12fc25380dd0902 0x5fc3188ccb03fe) (w 0x7040488097013a 0x71407f88fd037a 0x5fe18a872081ff 0x6920f3c6d30bf5))) (q (q (w 0x8520c1cadd0306 0x292c65541ff83d6 0x77c2e4872c8587 0x145c1378c1f0632) (w 0x37426284a6862b 0x44c2df804d0302 0xc542f085e31942 0x1cb40e6874b1052)) (q (w 0x1da218ac5e304de 0x1b9c5b68c4f1496 0x7140e981e90e96 0x1c2c5698bca8647) (w 0x120419188288903 0x178c18a839b077e 0x1d0a18ac1c504de 0x1cb46278b5917a6)))))) (q (q (q (q (q (w 0x7fc0f286790dce 0x71418a87b303da 0x225455943158a2e 0x12062f787bc8647) (w 0x1a442d088d514aa 0xe1c2798b2b0f4a 0x1cb425685e30f96 0xbc3a584c50f92)) (q (w 0x8621c3c4bd0f7e 0x8661c483530516 0xae42f780731095 0x86455e827905ae) (w 0x1a64244862b15ce 0x1ecc2f187cb1656 0x1f2439684ad070e 0x1efc017874b098a))) (q (q (w 0x10bc3dc4219897a 0x11b453087990b3e 0xa2e24085ed0f8a 0x1ecc5e485ed0785) (w 0x8643e382a913ce 0x1efc0ef85e30f96 0x1cb4262870b097a 0x1a4c35286d30516)) (q (w 0x1f2c2798b2b0d22 0x1c2c3df81df0bc6 0x1cb425684c5097a 0x160c43a42198432) (w 0x1ef2145c7cb08da 0xb2c50183878bc2 0x1cb4256828b0f8e 0x29410c87cb0f62)))) (q (q (q (w 0x10be25e87be8517 0xa2e3e585df0516 0xe1e39684eb070d 0x39e0a480e71881) (w 0x39c3a582d514dd 0x18844f383af0f8e 0x1a6415f86690c56 0x1c2c1c3851b14b6)) (q (w 0xdec25681e5098a 0x10bc10c87b10e5a 0x29ea073c7cb0516 0x882145c7b70f86) (w 0xb2c168898d02a2 0x184c369836706d2 0x1a4c2da85a30f8e 0x1e9412b82a90d32))) (q (q (w 0x13cc43c8aa11656 0xdec25687c103ca 0x39c10c87b10e5a 0x2f7a073c42f0516) (w 0x12b42f087cb0706 0x1efc0ef82190f62 0xa2e3e2872d097a 0xaa64f382e519a9)) (q (w 0xacc0658bb31675 0x1e6406b85d30ab6 0x1f2c1f985811212 0x117c2d387b913e6) (w 0xa2c3de8abf08a6 0x12b423682a90f8e 0x77c09082190f62 0x1f0c39684bd0f7e))))) (q (q (q (q (w 0x177c065c0e70f66 0x39e2f587bc81af 0x184c46a86d30966 0x2cac34c86910d26) (w 0x77c06580d70f96 0x8643d8872d095a 0x1c2a065c4bd0f7e 0x1da2065c0cb098a)) (q (w 0x2d6406bc175161a 0x4863a5870b0dce 0x1b0a0bac4cf0dcd 0x32e06582198b8e) (w 0x862145c4bd0431 0x18343b442b3898a 0x17b40d4846d00ce 0x1ee21b3cad70666))) (q (q (w 0x10e40a388951462 0x2a6a1b4c1a90346 0xd9c1b4832b1826 0x1f04373801d014a) (w 0x1ecc31587b50ece 0x1cac3b4401d8712 0x6940a3816d035a 0x2b5c27d801d00d6)) (q (w 0x2bcc34c862b0196 0x17bc3de87cb14f6 0x1edc14587bf095a 0x2254169401d8f86) (w 0x10e421f806b145e 0x29ec065801d14ae 0x178c25b87c30f6e 0x1c2c2e386c303a6)))) (q (q (q (w 0x1f1a00ec28b0f7e 0x17ec3d9891917ee 0x1b4c2748375071a 0xc8a1b3caf30d26) (w 0xd9c00e84350a2a 0x178c3e58a7b0982 0x1c2c0e985c70d86 0x1f0c2f787bd0566)) (q (w 0x1efc06584ad0f6e 0x12aa00ec74b0516 0xea407b845f13c6 0x228c43e827100e6) (w 0x10d421e87bd112a 0x23542628a7b09fe 0x1a6434880210c56 0x32c256851b0b8e))) (q (q (w 0x1ec43a5828b0f7e 0x1f0c3db84e3003a 0x1c2c54287b28647 0x6521b3c1d303b2) (w 0xe4c56d8bcd006e 0x1c2c3d986e7033a 0x74c0ec81d706ce 0xa2c3df80cb0646)) (q (w 0x2b6c615419d8e96 0x7ac3a587b318f2 0x1ac0ca432383a6 0xdc3db87c30996) (w 0xd9e1ad83b915b6 0xd9c0a281970329 0x7343968adb006e 0xd6c1dc8ae30e96))))))) (q (q (q (q (q (q (w 0x77c3df4367838a 0x1f0c28585010e5a 0xfb439c43698f6e 0x299c3e384530f72) (w 0x1ecc373872d0736 0x7ac0f481df0e96 0xda61b481c503a6 0x76c3d982a50dcd)) (q (w 0x1efc284872d03ba 0x1edc3e1870b06d2 0xef41ca8bcc86d3 0xe1e1cc8aed15c6) (w 0x78c3df85050635 0x1edc3e183870dce 0x1efa1c3c369038a 0x7940f0817582ea))) (q (q (w 0x5d20f0c7b70f86 0x1edc3e181cd0392 0x5d41c3874a82eb 0x5d61b481e10f66) (w 0x280457689131535 0x75c0f6874b0f66 0x14243df8369038a 0x62a0f0c1750e5a)) (q (w 0x2f4a0c5c1b9011a 0xe1e0dd80b700be 0x29dc1c380870ea9 0x1edc28580390316) (w 0x1a40ca418b8f86 0xef41a88aed179a 0x62c33c87b30736 0x14240f086e70072)))) (q (q (q (w 0xda40ba872d0a16 0x5d60e287b70f86 0x1efa0c5cbd50f7d 0x5d40e28523062a) (w 0x1ecc0f68ac082eb 0x1c2c174836683c3 0x1cb40f186e703be 0x2bb44aa8ae2862b)) (q (w 0x16fc0e080d1062a 0x7145ac8bd30ed2 0x78c37381df0e16 0x1cb43df81cd0e96) (w 0x2f342e384e6862b 0x2e405b86c3025e 0x21c0318ca10382 0x1b9c0e6874b062a))) (q (q (w 0x1efc0ef870b03c6 0x18e0e2872d142e 0x1e7c08580cb0bb1 0x2b9c19887b102a6) (w 0xb8c5768793077a 0xbd417482ef179a 0x35c3de872d02ea 0x13cc1b381c516b2)) (q (w 0x5d43e5842d0f7e 0x77c0c540d78e5a 0x35e39680d70e16 0x1c2c3df84c919ad) (w 0x35c37381db03c6 0x18c39687b70f86 0x1efc2b686e681af 0x71c0e681c90e16))))) (q (q (q (q (w 0x1f0c03180d70e96 0x482031c72d0f6e 0x14440ef81e3039a 0x18c0ba81c50f7e) (w 0x4ec05e40d78e5a 0x42c3cf41218782 0xf4c3c987b102a6 0x1ef427182f505c6)) (q (w 0xd8c515828b0006 0x7140ba806309ee 0xeb209dc72d01ae 0x71421e813b1722) (w 0x1f0c52280d700c6 0x18e06b81c50f6e 0x76c09dc8bd0e15 0x1cb406b80630dce))) (q (q (w 0x149406b4063838a 0x71c38584d1038a 0x35c39680630e96 0x35e5e680bc80c7) (w 0x1efc0e281dd0275 0x1cb403187b303ca 0x1324189852680c7 0x62e5698bcc8277)) (q (w 0x4f45e986790f66 0x1eca0e3c063038a 0x6345e683870cf2 0x17c09d81c701da) (w 0x1f0c05b80bb00d6 0x2ee03181c50f6e 0x1da43d981b90cf1 0x65c0c680e90772)))) (q (q (q (w 0x71e031805f038a 0x1da20e4c3931799 0x1da20eec087011a 0x79602680d5004a) (w 0x27e2189c5c10991 0x18c0e280bd0392 0xee456880da8393 0x19e43d981c9015a)) (q (w 0x2f4c3b480d50626 0x51403187b70f86 0x2ec0e2813d004a 0x6840ce85128393) (w 0x17c045804d023e 0x940e4800d010e 0x18c0e28145027a 0x2b5433c419d8176))) (q (q (w 0x1f0c5e687b30393 0x71a189c0630f6e 0x1f0c05e806b0276 0x67403181c50f6e) (w 0x18c07683128277 0x67407481dd0276 0x35a05dc0630176 0xb2209dc1c506a2)) (q (w 0xa1c0b089f90652 0x1f0c0e481370262 0x18c0ba81c50f6e 0x15a098c7b30176) (w 0x18c0e287b70f86 0x19e40ee80b6833b 0x1ecc0e28131033a 0x4c403584ca8263)))))) (q (q (q (q (q (w 0x4c603187b70f86 0x4c457680690275 0x1da2098c0bb00c6 0x4fc074818d0372) (w 0x17c09881c517a6 0x2bb43d981c900c6 0x18c3db87c300d2 0xa5c1d0413b8176)) (q (w 0x2d40f2819e831b 0xd441ab8bcd15b6 0x2d60938063038a 0x2f4c0dcc0570cf1) (w 0x18c0e287b70f86 0x2ec09d80b50f66 0x71c04381b8838f 0x18c0e287b70f86))) (q (q (w 0x2ec09d80b50f66 0x2d609d81c5016e 0x2ee0e2813b016d 0x1f0c05d81dd0371) (w 0x2d409f80e90f6e 0x2ee0318131038a 0x1a2c05d80d70f65 0x714098813b016a)) (q (w 0x77453b8862816b 0x1efc1b387b30cf2 0x2c40188063038a 0x1edc3e18ad5016a) (w 0x1edc56a40b180c6 0x6fa05dc7c300c6 0x2b6c3d9867914ee 0xdc0188063038a)))) (q (q (q (w 0x35e05d80b1016a 0x6ec09284f117a5 0xc403181c514ee 0x4c606b80b1016a) (w 0x19e43d9812d0779 0x35c0e280bb0262 0x62c05c413b816a 0x19e43d981c50162)) (q (w 0x2c603180bb0262 0x1ac0348aed0da9 0x7143db87c30162 0x4c433c87b300c6) (w 0xee2058c13b0176 0x7140768133179a 0x2bb41dc413380c6 0x2c40d480690166))) (q (q (w 0x4c433c87b30266 0x71405a80bb01ae 0x2f4c09e40b180c6 0x2ce1fe894704c2) (w 0x2cc3a581d71581 0x18c0e283bd15b6 0x1efa059c0b10dce 0x1eac3a581d70182)) (q (w 0xe5c0d4829900da 0x1edc3e180b315da 0x2c43738063038a 0x2c437381c503c2) (w 0x1efc45c85028167 0x1f0c3d9840903da 0x2c437380630f6e 0x141c18d40b58166))))) (q (q (q (q (w 0x29dc47887688177 0x154c0e280c1999a 0x2ec3df81d70e96 0x1b9c3e187b70166) (w 0x28fc05a80630162 0x2cc05a80bb0f7e 0x1b9c3e187b700c6 0x149c5c740b38162)) (q (w 0x1eac09b8bc9016b 0x63c07680b1077a 0x7140de80b30322 0x6440f0806317a6) (w 0x1b9c0e28bd3037a 0x2ee03180b30162 0x2df206bc2ab0f7d 0x4a405886e703da))) (q (q (w 0x58c0e280b3037a 0xbc453e413180c6 0x1ecc1de83c115b6 0x58c0de81270262) (w 0x1b9c03181c50176 0x2ee3dc80b30162 0x2ec3a581d701ad 0x1b9c3e187b700c6)) (q (w 0x2f3c50b40bb8162 0x18c0e287b70f86 0x75c060874a81af 0x3a405d80d70f7e) (w 0x71405886e70166 0x42c3e240b180c6 0x1b9c5e683228167 0x1efc0f587b303d2)))) (q (q (q (w 0x18c058870b033a 0x1d2c1c987aa8177 0x18c0f581d30f66 0x18e05d80b10e16) (w 0x6fc0e083f71131 0x7142298aa50f72 0xbd43e381d30e96 0x7ac3d981e90dce)) (q (w 0x1efc03180b10e16 0x7140ab4063833a 0x1f0c20a40b18726 0x1dc3de40bb8f6e) (w 0x1edc3e1828e8183 0x1b0c0fb8a1a81af 0x4c63db87c30b8e 0x1f2a099c15b0181))) (q (q (w 0x4cc03a813784de 0x1edc3e183d90f66 0x4c406b874b00c6 0x42c3e280bb0dce) (w 0x147205dc1310f62 0x2ea06bc59904be 0x20f205dc13110b2 0x543f441338f1e)) (q (w 0x55e2e581848277 0x6161a88357001d 0x62e3bf81d7002d 0x1db20cec3531839) (w 0x6e65b68c4f1496 0x18a0ddc11715f5 0x7ac43541c78b92 0x7245f187ec8393)))))))) (q (q (q (q (q (q (w 0x31843ac41c987c6 0x2c34480877e83af 0x78c39e41dd9496 0x9d40ba41e198e2) (w 0x78e1ca8c1c82eb 0x7962368cd50f8d 0x1edc2e38a7b0d85 0x11b43cc41f78f86)) (q (w 0xa3e44a81f70832 0x7dc3e3860303c9 0x171c14786c283cb 0xa2c3df81e514de) (w 0x1efc4a78a9a83cb 0x101a147c2090dce 0x1354147821b0606 0xf6c14587bf0196))) (q (q (w 0xacc0f281f707be 0x1f1c2ba86e6851f 0xaae3dc845308aa 0xea200ec28f0039) (w 0x1cc48487b907fe 0xa2c3df874b0432 0xc0c373428f83ca 0x1f1c229845d0f72)) (q (w 0x1a4457987cb16f2 0x12b414788a30c46 0x7dc14587bf00c6 0x743d8874b03ca) (w 0x1574155401d8432 0x7dc0f2828b0f7e 0x7610c801d0f7a 0x24c40e08aa30f71)))) (q (q (q (w 0x743df809d0232 0xa3e065828b03ca 0x1ee40e1849f1595 0x7c43738455154e) (w 0xa2c0f282a30f7e 0x32c00e828f14ee 0xc5c5b687688557 0x74065828f0556)) (q (w 0x29dc0e1428f83ca 0xc5c59c8aa717a6 0x32c14784d503de 0xf7c1ed828b0f7e) (w 0x79400e82a303ee 0x274298877e83cb 0xbd4640409d812e 0x2f5c43641f7935e))) (q (q (w 0x1db2147cbdb120e 0xaae00b877f03da 0x57a019c0330279 0xb6c4168a23065a) (w 0x264c3fb42b385c2 0x13b423042c99006 0x19a436883a485b7 0x13b416d868d11aa)) (q (w 0x2354369823a85b7 0x20cc5888b2685e3 0x305c42e87c30b96 0xc561c683be8627) (w 0x1f0c2e5899d1065 0x1dfa189c313109a 0xf441bb431b969a 0x22a21b1c49d0647))))) (q (q (q (q (w 0x56c3c543678a4a 0x149409c436990fa 0x12c02a81a0870f 0x7ee10181fa8097) (w 0x80e06c8c8d023d 0xb2616488030f99 0x1a3a101c3630405 0x12c23c43998316)) (q (w 0x250c101404b838a 0xd8c06c811d005a 0xf7c20b8474823b 0x364210890e86c7) (w 0x47408986c30222 0x4ac2ec43a18406 0x11d424289a9037e 0xd8c21280550132))) (q (q (w 0x364101811d0226 0x107c48740558742 0x44c08886c300aa 0x15610180d9023a) (w 0x446227802504a1 0x1da208ec1ef062d 0xb436185cb140a 0x15410180d90942)) (q (w 0x9404c822c805b 0x26ac06c8111089e 0xb61018055005a 0xc4c4a68ad3001d) (w 0x26604c82ea80ab 0x1408f802d1419 0x222420d8894805b 0x46c08f8011005a)))) (q (q (q (w 0x2da016c313000a 0x8145c7804d00ce 0xc4c0088889097e 0x44625f8b8e81b3) (w 0x444095c2ef0329 0x67c1c98397001e 0x4bc444806701b2 0x81408f80110252)) (q (w 0xc4c01680050236 0x4b410282a680cf 0x1a0a06cc0050236 0x47e4f481118626) (w 0x1408d812d01b2 0x5144db818481b3 0x1408d820501b2 0x26fa06cc31300ce))) (q (q (w 0x98c5434129840a 0x8141dc8129001e 0x364076812700ce 0x49e18980050236) (w 0xb403382050169 0x3640cd80050236 0x4440cb812b024e 0x46c06c8125024e)) (q (w 0xa9c0a240d9800a 0xe5c088818f030a 0x2d2093c313040a 0xee413081450322) (w 0x2d610283570a6e 0x19c1028525171d 0x4a6002811b005a 0x4a2095c3130415)))))) (q (q (q (q (q (w 0x36409380b500aa 0x1408d802d00ce 0x8141ab88ce805b 0x47c488818480ab) (w 0x46c102802d00aa 0x8d2002c313000a 0xf92016c115079a 0xc4c28040558626)) (q (w 0x2d6189888880cf 0x131a06cc31312e9 0xc4c009411f8626 0x3e189800e8027) (w 0x29ea004c3130011 0xc4c27e41278626 0x4b61898ac28253 0x1e52097c31313f9))) (q (q (w 0xc4c59d41458626 0x15e18980568323 0x329a0cac3130d89 0xc4c662419b8626) (w 0x80e18988e683df 0x2fba105c3131349 0xc4c28142518626 0xbae18984b084c7)) (q (w 0xa4218bc31316dd 0xc4c36a42918626 0xe86189841486c7 0x121a1d2c3130ef9) (w 0xc4c23d43ad8626 0x57e189815e87a7 0x6ca06dc31301b5 0xc4c15241b38626)))) (q (q (q (w 0xc36189830c854b 0xf621edc31307c1 0xc4c09d43d98626 0x61618981848277) (w 0xaca1f0c3131321 0x3c43df42b38626 0x8e40c843138fb2 0x165a1f1c9af0782)) (q (w 0x1e8c14143e590de 0x14ec39d42b98572 0xc2429c880b0efe 0x172403b827b107a) (w 0x172c361802f0fb2 0x23844c7427b8f7e 0x9ec206841112f2 0x9bc41e852f09de))) (q (q (w 0x17242e586c300ee 0x9ee3df82a3109e 0xf041de82dd03c5 0xb7465b41e39766) (w 0xfb647483c1077a 0x23a41f682390339 0x21643ec823b0e76 0x1b4c2e48077107a)) (q (w 0x1ad435b861311aa 0x21543df884f0d7a 0x8ec03b883c833b 0x189446d89030da6) (w 0xe2c3ec825b1852 0xb5c47483bf0e76 0xd6c1ac8719183a 0x13e212dc7bf06a6))))) (q (w 0x164460e85510b92 0xf0415f82dd05ae 0x2154277819d04b6 0x214413d87590f7e) (w 0x19d909e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459641490674747247342876098591),(1,995415378846400626),(2,7121154867514808877195),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,2535548817783202240660741470543901),(14,119307615756342),(15,15101190345),(16,14362820694),(19,15167774855),(20,118761685377159),(21,123709487775768),(22,65289927138348528850583690),(23,118210050777247),(25,55616823422429918951276679),(29,19647221536763092773609498),(31,7932933201199121899654),(32,869298093920854161),(33,20771479611373918284407259527203119136),(34,139104395919573),(37,554663636010172039685301428257),(42,116561924391106),(43,123708078555293),(44,878307482668359705),(45,14056981969858187427872),(46,788217349924118560),(48,7121235941104731431051),(49,442401),(50,118759403757682),(51,1139534415615557826),(55,977368534273679392),(56,58337496888945382551404692),(58,309517350985362219609727647761),(59,1794162),(60,1859771),(62,37782879876059936313393181),(68,1058442681200550027),(71,13892722823),(76,932351236409368715),(78,67706930236360894014677025),(82,1425454),(87,8855419042361449373723),(88,106115020070945),(89,7651278902),(90,977399330331181209),(93,15100780598),(96,7651147830),(97,1974445),(98,1794103),(99,5111746643766496111482519551737903),(100,52174511276858908223245567086349860904),(101,119307481538614),(102,37781330205429360616488985),(107,8892375597401696051352),(108,7933045819780329840787),(109,869298643206906003),(111,116010557792371),(113,132505648144498),(114,117658348617751),(115,15771320374),(117,70125298492528750706753687),(120,16173719607),(121,4462655047742924050855373231497355),(125,716158662482206859),(127,76170259600460679507091489),(128,15101255875),(129,117570471175457090184601610),(130,118211392823441),(131,1008889889078911009),(133,1925234),(134,72844938756699913473695889),(136,869298643206905995),(142,788217356501590155),(143,123709622419650),(144,65591346950027590231007372),(145,27808651527870649867649038),(147,119311441690818),(148,995415927595483293),(149,1013428126678753425),(150,8892389116998886039746),(151,7933018794883762348185),(152,123705595158582),(153,8265123215508995792923),(154,544759208005242478348265988236),(155,8322433078),(156,1008911880251703329),(157,64987289796530653948436616),(162,121510599155912),(167,68008940267285269795430458),(170,117570471193471488694116358),(171,14361747489),(174,106115020087453),(175,132503232151720),(184,707150362641645626),(186,2072609),(190,4462669911486872350414054800654482),(191,1080987066072424472),(193,4462669911486872350414054800588938),(194,869296444452053131),(195,981868287690530839),(196,124256559382697),(197,67705232996282978609143839),(198,9298023808194401697969),(200,810744701695393960),(201,1022435326805926002),(202,98967590625448),(205,1013430327245922507),(206,623994323983093675226859569248),(217,123709756555424),(218,132504104542368),(219,138554640253149),(220,64986847074673984699244608),(221,8265109706363072757856),(227,942113),(228,1008911880117485601),(229,37781108803955435071840278),(232,711652313672458273),(234,1085473625619161248),(235,8264852999535111446558),(238,67707926540685410053529696),(240,54408008319310177917214753),(241,76472823101266212076912736),(242,14563565622),(243,1878069771338743868),(247,8670983143871089336523),(251,3914953236161782552844361813057569),(253,66496713050082214595928203),(255,1008889885924794401),(257,7121253956603356496011),(261,1013431426891710658),(264,15100747921),(266,1008889883777048600),(268,1753203),(270,86745039536134485736423450),(272,262473513392659557448776220682),(273,8855446074956612452486),(274,23757471843),(275,873790146729820294),(276,873792345753075846),(277,873796744135131270),(278,124804368777350),(279,155186539079191546771280519075977541050402),(280,1925175),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(284,1053944579802652841),(285,940939013525403961419945697309),(286,309512515282083773737479692314),(288,1013406134097363089),(289,7195099482442398113937),(290,8265123235304366096417),(293,1324087979945549830),(296,8302030247998388715677),(297,711654513233231905),(302,117269494288334069109948482),(305,1013431425616593053),(307,37782326473739374294351901),(308,128102769434758),(310,27808651527886044909617183),(311,2072690),(312,12765561280206010277919),(314,2072631),(315,1085491769574605006),(317,8634085138927218581600),(320,58034269075629479643316253),(321,1053944578930204810),(322,67706967134359789363265632),(323,842260552030011537),(325,15101272179),(326,712762),(327,9298086850888442183777),(328,98967926169768),(329,37781108803955435071840270),(330,37782916841612276182507549),(336,76171182140358783877128334),(338,1139534413803561105),(339,869295894494969993),(340,16175087809),(341,67706930105748257946779681),(342,4564002723181297032928555589623839),(345,132505648111791),(347,37782879758955350617096239),(348,579414275919335899682846130314),(353,554662123266328911722218397792),(355,67706967116343191293632608),(356,1135012671697158205),(358,477900471655506295856448012422),(359,968380033428308121),(361,1080984871278067856),(362,118211392954527),(364,842268247806033966),(365,35891691472146900335265715313484996634),(367,65894390201300223350005895),(373,101716369694873),(374,16175005865),(376,1032566825940000646801157218333),(377,86441553675610017862246425),(380,72542670448848202592682128),(382,66496823744058005826723980),(383,11585118260682304167978),(384,72842392754699031160512544),(385,118211392954513),(386,64985629549024475609833505),(388,123153624744032),(389,102266662445202),(390,1013430325701976209),(391,8338905717897866657906),(392,539789010548616072404778049552),(393,132506185056352),(394,869297544232173725),(395,1013428127350145184),(396,67707778701016043375304728),(397,67706930159792552986853409),(398,63140865383266934065693321275441217602),(399,981871590654828571),(401,118761685934287),(402,465521978731857021866966466700),(407,968379483605401633),(411,9298244486225611669684),(412,3813538712263556332951467646402699),(414,1135030265225281660),(418,11585037196439035723823),(420,64985666478548567813398552),(423,596724881225056973188738842653),(433,547231159739103878495264227476),(434,58337312398977850890395672),(435,7969858218942516035617),(436,27506087995559712257204246),(437,4888573282713601545764418247393424),(443,118761685901506),(444,309520072839559989372977274906),(447,309519165923766794971609792538),(450,869295894897623185),(451,7969858218942516101153),(452,106115422920864),(460,67705675727151245697269793),(464,123708078530705),(465,5801323809674264364125649811922976),(466,869296444452053127),(468,927820691699654671),(469,37782916774041237999403034),(470,8892375600152152965314),(474,8855491084563197567006),(475,1008893188151312417),(477,106115490029744),(481,1085496166010233006),(482,4543737650481146651058823999266847),(486,14497276099),(489,1085496717913743554),(490,10551947467966604615705),(492,123708078825629),(493,132505648038002),(494,864778000343957537),(496,8302030249098034733250),(497,70729281728434558066852000),(498,72846045624408475866300512),(500,123709487841433),(501,1753143),(506,45944568216195854193926161),(509,65894353330339971014918343),(510,869291496448450713),(512,118760209195168),(514,129206509478086),(517,65289410557456870878118033),(519,8855491120847081283680),(521,12765628834200420605963),(526,869290946088607889),(529,120410953375858),(531,1053962173398212746),(533,896306371543924372040243961903),(536,15705227370),(537,1008911879848984609),(539,1135039612953886923),(547,827016490425324027076103684110),(548,16443154546),(549,14206428078128464511811598),(552,95664692748331),(561,1099002567986659442),(562,240188176272918688670088126495),(563,8080646800016091431062),(564,118211795902578),(566,15705333875),(568,118211661160562),(569,16443531378),(571,7969961827574884720778),(572,1008911880251736097),(574,134705409843314),(575,932341340871843987),(577,16443400306),(580,138551418495091),(581,16174669993),(582,96768164479022),(583,465519862336850895076083253388),(584,73752592532275843088703636),(586,37782510941182860168790047),(587,1135035763589070963),(588,932351236409311377),(601,940939013525403965817992208413),(602,1135034663943438451),(604,968391028141899890),(605,65289927079803932852248712),(617,8043753311868605218931),(619,981903480452620403),(620,119861197480051),(622,1135034664279015539),(623,972895727683526770),(624,2810220604971565293022556269624551931526897696),(627,118760209293426),(636,127556302315634),(637,981904029939548275),(646,70427898814747242860322966),(647,106114214789265),(652,132506721984657),(654,1044953873692033176),(661,118211795427475),(662,986406525491798130),(665,1080992567254663265),(666,6490925728341436600939762757861424),(667,869298093518168209),(670,16980517057),(676,15101255773),(677,8560307182478703534254),(678,2398324453952106733582),(683,309519165923766780676683456544),(686,120410953343181),(689,16174620817),(691,15570804917),(699,309519165923793816569373777949),(700,788217356233130129),(702,139104395919529),(707,132505581248717),(709,1135039063399415980),(710,8265069192108837552161),(713,132506856521949),(717,15033327712),(722,932333094467485841),(723,4612203982417885093917),(731,869296994677686418),(738,16174424110),(742,213862662717494),(761,12765709902292852555850),(762,10604142622),(767,32644945066126123295170586),(768,14351864145614343323654),(771,14315123789751604543522),(772,14942159955973048975366),(773,1012654900665982928595003260938),(774,124259243778183),(776,3514655),(777,3547451),(781,972895730300936330),(782,7600900817820719300686),(783,15033172055),(785,3383583),(788,134154848501913),(789,3547423),(791,118761685508231),(792,1008911880117420065),(793,215511930159158),(794,224308023181366),(796,7158178969948368552070),(798,851275448067432584),(799,15637282870),(800,19647258394225192691089440),(801,123709554942097),(802,3481903),(806,7637740263871517638790),(809,7932964730244871307328),(812,3579078226246335963158),(815,8634085138376321482785),(820,3547457),(821,3219811),(822,16107044951),(823,64986551913254707258335368),(824,122408351372412926619615298),(825,8043618172539877081231),(826,720663362091032723),(827,1135020364117450849),(830,3514703),(831,282280555275775397087943393298),(832,8634058098081557733406),(834,12802603372845937917984),(836,10588940040805330313248),(837,7969808679346279465096),(839,711649014735487006),(842,3514721),(846,702641815480746012),(847,1135039062526771324),(848,927828388281180175),(849,1974467),(851,3416427),(852,2974043),(855,1053922586415644778),(856,10551893420373096783894),(857,86446239720617418101612566),(860,1135030266030686301),(861,10551803340134145040406),(863,1044959372928270542),(864,14497112150),(865,1753174),(869,1085491769373212872),(871,9298140877039728304144),(873,3416445),(877,9298167939323516395550),(881,139104395919438),(894,309519165923762277076183547933),(913,58337570689430827004280978),(921,23879015370781403396653070),(926,810742502202245148),(927,72543482146119842459279513),(931,708167596529302768272017711126),(941,34155069282443883503108113),(944,309519165923766780675810918429),(946,106115489833113),(948,80273610948662),(949,837749804301860922),(950,864771402066083904),(951,1053963823471059151),(952,869295894763405457),(954,927821796849270862),(955,19647258389713345988214801),(956,1597518),(957,981864992377716826),(959,1008886590141939808),(960,95662813470735),(961,932341891298746414),(962,932338592024764462),(963,1135039612953886924),(964,1013430876934512797),(966,512550096525354522710328467478),(968,1135006073687965820),(972,124259244040366),(974,14497095849),(975,5111761502066994175337067939487770),(977,869290946961080462),(980,103916332540050),(981,869298093987979421),(983,118211392790675),(989,8301904116415650717726),(996,8264852999535111446559),(1002,554663635604325655665584472097),(1005,15975524432610924429343),(1018,9298140911124588765262),(1021,4543735157975533664551676160458777),(1028,104576695564619044209549341),(1029,4612172457219889520669),(1034,67706967156870089911959585),(1037,37782916774043986778521632),(1041,8043618172539943247899),(1044,14362820723),(1046,16175005880),(1048,309517351944682983435171766286),(1052,8707854107418469433483),(1059,981886976972283931),(1068,1532018),(1069,1531959),(1081,37783211921946417352228890),(1086,10551947470165694996502),(1087,113813010899089),(1088,1292568830941724704),(1090,8264979067335235330075),(1091,1900739),(1094,2892063),(1095,13893189647),(1096,72542670345256614331424798),(1097,1080950781651984414),(1098,14430101706),(1105,10551947470165694996494),(1106,86441775180659589822799886),(1108,1008911880251637793),(1109,1013406134097330321),(1112,10551974489564368805902),(1115,68009973429068588223938694),(1117,15168250022),(1118,15100805273),(1119,968361891486441614),(1120,127558516850856),(1122,932341340871843994),(1126,29319845722916825407553568),(1129,1134987379708313724),(1130,3383643),(1133,3416379),(1137,14362869824),(1138,14362591262),(1140,869290946961080477),(1141,1139516820342284448),(1142,16913186940),(1145,9298028306845622304814),(1150,14430003350),(1153,3416411),(1156,14430101646),(1158,4612208486017445355549),(1160,1085473624679514269),(1162,121508719665298),(1169,14496899225),(1174,1053955570086527073),(1177,7084382987553988771984),(1180,3121515),(1182,7969898772231695442056),(1183,981886983952621703),(1190,106114483200145),(1191,16174817455),(1193,11142315338119445266446),(1196,455612715245090992391564951686),(1197,19647258394225192691040270),(1198,7158124910807975280774),(1201,837705268711596057),(1202,309519165923766777377276010522),(1203,932333094467453063),(1204,1080987062314328081),(1208,1080987066475610142),(1212,8265123242997524987979),(1215,11585073225236054728730),(1216,66498483964537087903039633),(1217,1013416029702013078),(1221,1080943079768596527),(1222,14020088508102268911676),(1223,118211393175694),(1236,119861331779735),(1238,15101255840),(1239,106115020226720),(1245,720663361889640587),(1249,39216688545571643131650155491791970444),(1250,1013397337668722827),(1251,119310837670039),(1257,27808651491856696322809878),(1258,18136064199188913963876366),(1260,123709823656081),(1261,1292566082363932698),(1262,123709488251030),(1264,13356005721448725102666),(1267,1974448),(1268,869298094524833945),(1272,1008893188419747873),(1273,118211594543254),(1274,12765709902292852490266),(1275,1855584755664781344),(1285,702640713217089569),(1286,118761685926095),(1293,15101296855),(1297,16376537304),(1298,14430052502),(1299,94904624852840169098043423),(1303,1974508),(1304,10551893412126692425745),(1307,981886983818403975),(1311,113256207663121),(1313,19647258430245742634549270),(1315,79172421296182),(1316,7158129430352400441490),(1317,968361891486376071),(1318,1445724207648178236),(1319,1085473625619144864),(1320,118207567044691),(1323,544757697290793403921059741836),(1324,118211594018951),(1326,972895731106177177),(1327,131955757547575),(1331,1085473625686147217),(1332,15168364745),(1333,16107880560),(1334,309514329630174497402702397472),(1337,138554640253129),(1338,8855491110951476633678),(1339,716158662817660982),(1347,127557845917849),(1349,11806479192865622065184),(1351,1013428126947156118),(1353,79172421148726),(1354,113259362263094),(1358,131956429406262),(1364,14430101579),(1367,14020088505352482938909),(1369,131955220553782),(1371,131951059804214),(1372,1080977172749623354),(1374,98967590600758),(1382,842260551895662646),(1383,1080962878159519856),(1384,106114214731921),(1385,106115020071065),(1391,932325396946477110),(1392,6862837375893064073265),(1393,869295894964723857),(1397,131951059656758),(1401,12987070831177367224352),(1403,19647258443765338347929626),(1406,8633913992245169840270),(1410,9298212975316300472413),(1411,968376734960574611),(1413,124259244040358),(1415,1017931727178678406),(1418,16175087782),(1419,720663362090942603),(1420,1080977173152276544),(1421,1080943082923106383),(1423,1008919575893254240),(1425,106115422724249),(1426,1080987069696950302),(1428,15034138720),(1429,12987070831177165439005),(1431,927828392241012766),(1432,1080977170870575134),(1433,98967590600819),(1435,837768498281513018),(1436,788217906391621767),(1438,8855094756801476567119),(1439,8855364977177434046561),(1441,6936818043812565958802),(1442,927843785403801658),(1444,810742502202261534),(1445,711647913545687070),(1450,1017931177355690118),(1453,15167963207),(1454,65289410570967669760229511),(1455,1080977167783567377),(1458,8264857502583775559738),(1459,837748703112208442),(1461,1080983771161567322),(1462,968361891486474387),(1465,1080977169931051024),(1467,968383331963191431),(1468,16980517069),(1469,6936818043812565958807),(1473,927825092631789585),(1475,55617118610871343442477204),(1477,1080987069696835680),(1479,131956429406352),(1480,106114684625056),(1484,1085495066498539680),(1485,15101263905),(1486,123709555220625),(1487,16175169712),(1493,10551803340134145040398),(1494,15168037033),(1495,1139516818261139510),(1500,7121294485151041167390),(1504,869296444452093982),(1507,896308694488260742),(1514,123709823377553),(1515,132506721837201),(1516,752189109372567687),(1525,1135039612953886861),(1529,124806650757288),(1532,1085463728873414798),(1534,16174817449),(1540,1053941280395296874),(1542,927840490828922958),(1545,16376537272),(1546,132506319175848),(1548,264946977058585753522872246294),(1549,1053944571010342955),(1550,1008905284121591904),(1551,702645114417979425),(1555,8855491099955487432747),(1562,7600896314764337471503),(1564,869298093920878737),(1565,1085463728873529489),(1569,1013416029702013070),(1572,27112915043),(1573,788217906391629969),(1575,87421711687819),(1577,58337459954917691727519774),(1583,981883686357368922),(1584,711654513232846881),(1586,8855247897882786537551),(1587,106114684493857),(1590,869298093786652817),(1592,810742502202146832),(1593,54408008319310178454085665),(1595,869293696008462448),(1596,106114214764689),(1598,7600761203479598972961),(1599,8855139800492855271457),(1601,940910601039015841510602686524),(1603,869295894763380881),(1604,8043649714780571410522),(1605,9298140877040802078813),(1608,14430101699),(1615,720663362091008139),(1617,869297544030838929),(1623,8043618171438351753274),(1642,16175087790),(1645,1013430876934512799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac1a983591839 0xf920cec19d03c6 0xefc1e081d50472 0x1efa0cec19d05ca) (w 0x1f6c4c741d590b6 0x202c557840d0db2 0x78e41e873b0d72 0xc3c2948aa913c1)) (q (w 0x1dfc23884ab0456 0x201c04d80a108ee 0x1894353890907e6 0x78c102871905e6) (w 0x9bc03b840f107a 0x1efc42785c90612 0x1f6442881c50eb2 0x9ec0ce894f03aa))) (q (q (w 0x82439d409b9652 0x20f44bc880b1716 0x213c1848077081e 0x7543ec809b0b92) (w 0x26e4a7819d0f7e 0x2832050c8e907c5 0x3c43e7419d8646 0x49c0ce41d590b6)) (q (w 0x17ca115c58703c7 0x67212dc3c9078e 0x1aa412d427b897a 0x203440b880113c2) (w 0xf1c085826f00ee 0x17240ea88110796 0x96e0018a1a83ab 0x1ff416bc4bd033a)))) (q (q (q (w 0x75440285c90b96 0xaea0eac5c900ee 0x7543da42dd85c2 0xb860e289ac83ab) (w 0xfea0f7c1ef1129 0x5640d743098936 0x3e430541598102 0x93416e432383aa)) (q (w 0x6be44081ae849b 0x1dd4347895d0f01 0x276c35942dd80e6 0x6b218fc361063e) (w 0x73c3a7435993b6 0x7460e8870f0dd6 0x1663a880590e21 0x201c3f281ed0dd9))) (q (q (w 0xecc4b1870c83db 0x2bcc34c866914da 0x83e107841c8717 0x5021d9c4c50339) (w 0x12fc10384bb04ca 0x17243e3426581d2 0xf1e06287c68783 0xec41d782570191)) (q (w 0x20da064c6690c26 0x95e2e5806f09be 0x17241d8c4c509bd 0x95a1e4c7c714d6) (w 0x7c462543cb8b92 0xf960e28b6c87c7 0x172c2e4883704ae 0x11c44ee42578f8e))))) (q (q (q (q (w 0x297c08b87c70b92 0x31fc1e543ed8f8e 0x95c3e383ed10a2 0x216c3ef42578792) (w 0x129a12bc7c704ae 0x20dc0878471097e 0xf2e00a80568793 0x2be3ef80af0199)) (q (w 0x1f1c137886d10b2 0x81c10687210fe6 0x95c3af83c70796 0x94429140cd8782) (w 0x84c45e42078a4a 0xf0433683c8841b 0x209c404886c8427 0x42c0ce826f10ca))) (q (q (w 0x240c2e58837097a 0x21143e383d50c4a 0x56419142518e42 0x84c1284159835a) (w 0x95c3af80cd0e82 0x1252066c3c1078e 0x75430441ad83b2 0x9460ea86008427)) (q (w 0x8ba12bc1d50639 0x754338422f83aa 0x10e0ea8042863b 0x40a00cc1d50031) (w 0x7540aa410383aa 0x7560ea825c82ab 0x208a12ec1ab0f91 0x3400243238356)))) (q (q (q (w 0x75e12e81d6800b 0xce20ffc51703fd 0x13ec4f9425d801a 0x155c3ee4339833a) (w 0xf063e687df0fc6 0xf1e2e3827b0041 0x30e44d780a1074d 0x7140e043a785c6)) (q (w 0x23b407f805c8793 0x5dc3f187f70f96 0x150c4d4830e81ff 0xf2415e85b70a8a) (w 0x172427c84e7038a 0xa8c07f88f300ba 0x5e40298097001a 0x25e3e581770fc6))) (q (q (w 0x14c00688191491 0xacc4f34053812e 0x3fe1fa8016812f 0x181a0bbc9af0321) (w 0x2f64326417984a2 0x1f340ec874c84a3 0x173c2e586c083b3 0xa0c11f830b08c6)) (q (w 0x1da4116810b110e 0x1eda11fc22907a2 0x8a611f82290b92 0x23f41e684bf0235) (w 0x1da442d8228847f 0x40c0ea4229802a 0xa0e2238b6a8207 0xc2e08a80310d15)))))) (q (q (q (q (q (w 0x292c46984e90ef5 0xc3e5b686cf189e 0xf2e00b830512cd 0xf461db894d1781) (w 0x314a1c2c3850149 0xedc63083d118f2 0x74c28b81c507a3 0x2db404c83ca87ab)) (q (w 0xf5408281c5183e 0xe24639410583d2 0x714287872f1946 0x2cdc0b287228713) (w 0x5745b6894d032a 0x71428781df0712 0x1eac056848e8713 0x263449c842a815b))) (q (q (w 0x3c40858acf0d5e 0x172403b877b061e 0x2b41ba839b11a6 0x25340df83e3014a) (w 0x2db4627815d0a1e 0x3c463240ad9496 0x2534606830f82ba 0x143c082806302ba)) (q (w 0x18f21c4c389038a 0x18434e8117007e 0x1cf463682e915c6 0x31f42878a4b03ee) (w 0xe240ef81c5020a 0x70458b8304807f 0x6d463841df838a 0x4140ae8b731222)))) (q (q (q (w 0x7140f4803f183e 0x145c0e281d307a2 0xd940588c60807f 0x145c01f8c61076e) (w 0x318428b83b7129a 0x145c18c8c1e8163 0x26404f80fe820b 0xd2436e81df1706)) (q (w 0xfc058810516da 0xac38c403f838a 0x27e5b682c28057 0x2640dd89670efd) (w 0xc4c4b4409996da 0x27c37a81650163 0xfc0e28099103e 0x27c05886f481ff))) (q (q (w 0xfc0e28099103e 0xe341928b428133 0x6ec02780470132 0x2db407f81bd037e) (w 0x1dfa023c03f038a 0xd845838b651376 0x42c427404f9496 0x1cec27685c912ca)) (q (w 0x2663ec8133107a 0x18c04c817510a9 0x1bd40e28a6710a2 0xfc015873b03b6) (w 0x71405c82e3014a 0xac39d81db0dea 0x22404d40ff807e 0x77407f408985c6))))) (q (q (q (q (w 0x21c0df8049009e 0x1cec0ed86f5038a 0x3fe01f802b008e 0x307404c839510a9) (w 0xbd417782e910a2 0x22405280ff0172 0x18c04381bf0092 0x76c37a804f03ba)) (q (w 0xfc01580470e76 0x9bc0634089838a 0x24405285c90216 0x2240dd81c10932) (w 0x76c37a81dd009e 0x18c0e280470e76 0x18a023c03f0056 0xc2914089818a))) (q (q (w 0x7144d680468123 0x1d440e786ec808f 0x7144a682848133 0x7145c840ff807e) (w 0x5411f40ff81fe 0x11c07f812b0016 0x5408d88fc81ff 0xba4163812b0016)) (q (w 0xfc0e280ff05de 0xb840eb40ff808e 0xc5a07fc04701fe 0xac04c81c50a0e) (w 0x3fc1db8253007e 0x3fc1db8523008e 0xfa4015c1c5008e 0x2534121403f838a)))) (q (q (q (w 0x14119404795a6 0x65c09a4099822a 0x4f40c78143122a 0xdc1ab866f0132) (w 0xac02382ef0a6e 0xe5c3c84047838a 0x114460440ff8726 0x184c4bf810b074e)) (q (w 0x56c138826d0d1a 0x319c0154105966e 0x4d63b2802a8267 0x16cc604827310e5) (w 0x41422f84630216 0x317c0ad84e9038e 0x2cdc5f98c1d0112 0x2ee406d87a901fe))) (q (q (w 0xdd41c6839b0726 0xb8c17480a5026a 0x18c0e280470266 0x73460e4047807e) (w 0xaa07fc73d1692 0x7143b8410586b6 0x2b4407f4105820a 0x11c01f802b020a)) (q (w 0xd441988628808f 0xd441de802b008e 0x11e0e2802b008e 0x18c26285c900c9) (w 0x11c40a40ff8056 0x1d42082c02b007e 0x2c00880150316 0xe9401980088267))))))) (q (q (q (q (q (q (w 0x141cc4033822a 0x11c4f8802b021e 0xf145dc4135807e 0x5964f8839706ae) (w 0xcc49f82990629 0x4f413083b882eb 0x2f1c06c418b86ae 0x62c009806d0276)) (q (w 0x5d409a839901ba 0x7140d181a90092 0xfc02389f10056 0xd5c1534049820a) (w 0x27c402480db01b3 0x714015803f008e 0x4440c282a681b7 0xe5c01980db0732))) (q (q (w 0xfc02389f10092 0x36e0e2802b020a 0x4d406d81650279 0x71402483970066) (w 0xfc02389f10056 0x5ac1cc4049820a 0xb3206dc9f102de 0xe5c019813502ca)) (q (w 0x11c4f8802b038a 0x15209dc105007e 0x4fc01a802308ce 0x454019806d016a) (w 0x4ec0d181a901b6 0x27c401581c50092 0x41401f80470266 0x130c08a8b5c806b)))) (q (q (q (w 0xe6403881848093 0x100c252846f077e 0x36c1b1813f02ca 0x13fc2618049026a) (w 0x27c401581c50252 0x41401f80470266 0x100c254406d806a 0x36401e40718986)) (q (w 0x11c01581c500e2 0x2254001403d826a 0x5140368071838e 0xf401a813f0986) (w 0xd601581c5026a 0xa640cf8b23127d 0x414019839700da 0xfc02389f1038a))) (q (q (w 0xe5c1df802b006a 0x27c408280350066 0xfc023802b038a 0x240078398806b) (w 0x1b61f78054807b 0x2a1c1ad80990a19 0x8c1344099898a 0xb2011c1430952)) (q (w 0x26401e8023000a 0x714262835b150e 0xd407481050266 0xfc02389f10056) (w 0xff41ab8b86800b 0x602016c0d10026 0xd6525876b061e 0x8b41198c150e7d))))) (q (q (q (q (w 0x292c167804d005a 0x44c2bc88bf11fa 0x8d409084de807b 0xf463682e9053a) (w 0x292c47e82cf009a 0x60201ec113117e 0xfa45c78911149e 0x13401e852d000e)) (q (w 0x22fc0898967059e 0x3d40c789e8807f 0x1c01f8033074a 0xce08984b9059e) (w 0xfe4f4818f12b1 0x8cc3bf81e106b6 0xb3c45f804d005a 0x44c47e803d07d2))) (q (q (w 0x71401580050066 0xb41d88234805b 0x71445f804d0066 0x1408988fd059e) (w 0x18c2e480ff0056 0xae2628028800b 0xb625484fb0955 0x4640e2802b0381)) (q (w 0x10cc1f085228057 0x140e283c9011a 0xb4317802b0016 0xf6003811907f2) (w 0x292c4b380910865 0xac08c8005038a 0x4641fc84ab0846 0xfc449e402b807a)))) (q (q (q (w 0x1ac03480550012 0xa405b40098016 0x7141b381c50062 0x7141c3802b000a) (w 0xe1a014c02b000a 0xf60158005038a 0x149c13181990091 0x3bc00440478016)) (q (w 0xc41858143027e 0xf408a80471152 0xac00281c50052 0x2429284788013) (w 0x260158005038a 0x22014c1d90fb1 0x4ac0e84009898a 0x2409c803187ba))) (q (q (w 0x26015800b000a 0xaec15e825f0521 0x694076818c8057 0x297201ec05f03f6) (w 0x60406e81c9098a 0x7140de8089000a 0x11e00281c90226 0x44c02380870381)) (q (w 0x140e281c90c62 0x11c0e2809e808f 0x8542e484b88093 0x140e281b903d6) (w 0x136024804700c6 0x1408981ff0ca5 0x2360ff81b880d3 0x313c02480690099)))))) (q (q (q (q (q (w 0x313c0344049808e 0x13404983c8809b 0x2460b180f2809b 0x244049c1c70005) (w 0x1a60e2811300d2 0x11c00281c50119 0x2460b082fc811b 0x109c22080f10b15)) (q (w 0x8d4031810b04de 0x714035809107ae 0x2242e4800901f6 0x1ac048876b00c6) (w 0x13400480fb038a 0x2442e480028123 0x1340348063011a 0x23602380890092))) (q (q (w 0x7fc47e806d025d 0x2400283e50eda 0x124026806901f6 0x27c04680470112) (w 0xaaa024c047038a 0x327c002800907ca 0x142198113038a 0x11e17080470092)) (q (w 0xada024cc3b0149 0xe74007404d8596 0x11a42514069873e 0x23604a80a480db) (w 0xc609c80590061 0x129c02a80dd1301 0x16608780e90a56 0x2f405b86730079)))) (q (q (q (w 0x10d4038403d80be 0x14ac00a808900aa 0x246261840a80e3 0x24403884c500b1) (w 0x3a40878015038a 0x2a3c5e384ba80b3 0x16445484bf04ca 0x11c0048005038a)) (q (w 0x11c002832f021e 0x2240ce809280b3 0x1b6248806c80e3 0xa842ff82e70149) (w 0x1b402a84410ae2 0x104419883290282 0xa5c32f8069001e 0x2e408580370072))) (q (q (w 0x51c3398375016e 0x7140d0804b02fa 0x91401484930d82 0x17c0ce858d0112) (w 0x11e400480590636 0x140238b9b1152 0xf2014c1c700e2 0x714092806304ea)) (q (w 0x2402c831b0112 0x11e401480711152 0xf602380051736 0xdc05e825f0285) (w 0xa7c41c80b88097 0x12c034800f031a 0xf425483ef00aa 0x17c24986c1038a))))) (q (q (q (q (w 0x22a400480590636 0xa407780ed00e2 0x11c0028b9b08f2 0x15414d89c2807b) (w 0x2e401b8039001e 0xf43ea8673016e 0x1c401480ed01de 0x11e4454831b00be)) (q (w 0x71424986c11736 0x11c0448009000a 0x11c01884c500b2 0x160e38859000a) (w 0x7c4583885b0ed1 0x2662782870232 0x2c3a007cc790069 0xd2014c22d0c9a))) (q (q (w 0x172463c80ad00ee 0x1dd43b481130156 0x292c5b6876b0052 0xc64a68c4f03e2) (w 0x12640b3800f0ee9 0x1da44a68031037a 0x7c45258b6d189e 0xa65258028801f)) (q (w 0x1dd43b580f11679 0x313c5b687690052 0x7c404f81f11496 0x1bc3dc40098012) (w 0x1421840298fa6 0x67441685328063 0xd621884c506b6 0x209201bc0c50f89)))) (q (q (q (w 0x274c229840d112a 0x3c43ae886501fa 0x9bc3ee8b0500ba 0x210c2e4843110b2) (w 0x1c7c3e28031006e 0x9bc5824037806a 0x188c348851b0aba 0x64c3ae80fd0362)) (q (w 0x11343cc807308da 0x6741f981e3095a 0x1c7c3e28031101e 0xc62188037006a) (w 0x21941e18c7713cd 0x209422a84530df2 0x972018c0370062 0xd60f9811102c6))) (q (q (w 0xe6416832d1445 0xa3201ec2790149 0xc44274047892a 0x12e109863a8063) (w 0x8202cc8851079 0x7bc1bb405f8b96 0x1b61138b0a80d3 0x92a038c19d0041)) (q (w 0x20fc303404b8096 0xeba044c15b02aa 0x2bca048c571149a 0x240c34884db14a2) (w 0x24e27486250c46 0x20b204cc4e90f19 0x49c04bc0971266 0x30c4f38a2f0afe)))))))) (q (q (q (q (q (q (q (w 0x2ae2e380210d46 0x15fc0af81270071 0x1a8c0618a2f0ac6 0xe605585c70042) (w 0x1a8c093804500a9 0x279a022ca6916f2 0x1560618277012e 0x11b402a8045092d)) (q (w 0xb9c60a40458072 0x31a02ac9e70ac6 0x25e35c82c9119a 0xe423680550089) (w 0x11617683da8073 0x199435c82c903cd 0xd1c19585350352 0x15622485670bae))) (q (q (w 0x295c24580970149 0x86c02a833702be 0xafc5f581b70186 0xf7c517857113ce) (w 0x1554137810b0f0e 0x175a02ac045095a 0x1b2a055c44906aa 0x57c1ae8c1308e6)) (q (w 0xcf402a84c50156 0x6ac0618a73008a 0xe4137810b0aaa 0x30d407886a080ab) (w 0x25c0d38147035e 0xd1c195859317d6 0x11242b385d704de 0xb9c0af84ad014a)))) (q (q (q (w 0x279c2b18045057e 0x42c2aa81ab0186 0x146a01cc0550072 0x1724559405583aa) (w 0xe4055c59b012f 0xcec34289f4815b 0x874452887d088a 0x2d60ad845310da)) (q (w 0x42c19d805b1905 0xdf40ad821d10fa 0x2ae405a87f51056 0x2b41378ab316d6) (w 0x8f43df40398072 0x1f6441e805910aa 0xe6056826f0072 0x1ec202dc4c10a95))) (q (q (w 0x161455e40ad8b92 0xacc28e8355173e 0x15540f2857d105a 0x16cc0488b9e816b) (w 0x288c159837d068e 0x2460f287cb105a 0x11b466a40b78b92 0x2b42f080b70bd6)) (q (w 0xf34262811a815b 0x2de005801511fa 0x25e04b80ad0071 0x25c01cc0770071) (w 0x13b42d18266812f 0x19c16940ad921a 0x2e63e582a50a7a 0xa2c253845f015a))))) (q (q (q (q (w 0x4c439687bd0f6e 0x2f63d885c70042 0x240c36984b30171 0x3dc359862511b6) (w 0x171c01084d7017a 0x1edc3de87b10e5a 0x2e62e481310516 0x2e42e5825b0041)) (q (w 0xea45fc87c6817b 0x20c4135837f00e6 0x1f2c03e838309da 0x1cb400080a504de) (w 0x211c3d880bb0f8a 0x42c05e87bd0f72 0x172405cc0770172 0x168c2a485f8817b))) (q (q (w 0x4c439682930706 0xa2c5ce8bae81a3 0x36406887ca81b3 0x189436985c70042) (w 0x52437383a91462 0x1ee43d8872d173a 0x2e405e81310516 0x1ae460c8b6a8173)) (q (w 0x2e3c1718191129a 0x138201bc09b006e 0x10ac62f40bd8356 0x2f44a68c09159e) (w 0x1894353869f171e 0x139c01b80a50d62 0x42c3ce80f10172 0xbfc1c08088806f)))) (q (q (q (w 0x91c34f836d068a 0x236c10f833f0492 0x21413986250896 0x2daa044c0f10d62) (w 0x1a4434f80bd95e6 0x322206cc1b10c46 0x1acc379804118f2 0x2f4147404190fa)) (q (w 0x104311869108a6 0x29404d80d900f6 0x3c405c80310112 0xde01b84ad0216) (w 0x146c12b810b14e9 0x189431186d30d22 0x21f4274845908b6 0x208440f882b104e))) (q (q (w 0x3c405c8037103a 0x19f414183a2806f 0x2144a986470c22 0x24c45140418356) (w 0x61c392807302b6 0x17642a2835b0056 0x29404d84830baa 0x129c25483e70082)) (q (w 0xae01880f709ce 0xae01584c502fd 0x30341028c870045 0x248c1ad8735150e) (w 0x1c4c00c84c500ca 0x208440f87731056 0x3f41a183410056 0x3c401b80f70216)))))) (q (q (q (q (q (w 0x2ae200cc26f0172 0x1e7459b82e913ce 0xb8c050402389ce 0x8243158747014a) (w 0x1964579872f0d32 0x11543748023095a 0x9bc3f187d70fa6 0xae08580b90fb2)) (q (w 0x115426280230dd1 0x1f4c01580fd0e1a 0x17c00c80b90fb2 0x2acc25680448033) (w 0x1ef43df87cb15e6 0x21f4311869104de 0x1c2a011c7b10f7a 0x2940ac86e7041e))) (q (q (w 0x1f2c000809308aa 0x42c31a826f0f8a 0x211c3dc87bd0926 0x4da000c7670f62) (w 0x4010802b892a 0x3dc3d887bd0f7e 0x172405c80190046 0x155428c86e68003)) (q (w 0x1efc3dc8ab308aa 0x1dc05c80010033 0x2e400c40018b92 0x8b403640018002) (w 0x61c451870c8033 0x67448484c500e6 0x8e08480fd0042 0xde0f2819d1051)))) (q (q (q (w 0x19600080418b92 0xac3df406d80ee 0x39403687bd041a 0x1ec403281ab0042) (w 0x1f1c56f8a4680f7 0x12f42c384710f7e 0x6740f1890913e6 0x19400080f700f6)) (q (w 0xac3d8407b8f6e 0x4da015c7bd0042 0x42c39687c50476 0x1b4c01587bf07b2) (w 0x21f431288db1206 0x1edc032806d0f7a 0x152015c07b0f62 0x1734311845b0d22))) (q (q (w 0x161c3df887d0f8e 0x78c25684bd0f7a 0xac249819d00ee 0x1edc3e087b100f6) (w 0x17c015c0650002 0x104c22d810280ab 0x56c22f89030246 0x1c6c38287210c4a)) (q (w 0x8c0c389f30062 0x19407b810b01fa 0x131425e806d0056 0x11340398587033a) (w 0xfcc0d580b703c6 0x3122011c00100aa 0x212422d89e1063a 0x6203dc83f108a))))) (q (q (q (q (w 0x116c52c867f017e 0xda4430886d08be 0xc403d8af309ca 0x1014137840d00a2) (w 0x1a9c348851b112a 0x8c0d886250c46 0x12b4249806d00ca 0x161c214819d097a)) (q (w 0x2dc0f1844d00e6 0x402a83f30356 0x289c19f89528033 0x1914018809b014a) (w 0x228c312862711b6 0x67425e8019107a 0x1b41f9844d00e6 0x19402a810b0056))) (q (q (w 0x9bc3f140198002 0x22c4311869115e6 0x643eb87d90e1a 0x12f4262844d00e6) (w 0x1540ce83f3095a 0x4032802b00da 0x6623682a88003 0x82a011c6a30455)) (q (w 0xae5ce89d9099a 0x18c028c00502ad 0xb8c15c40018002 0xca41014055812a) (w 0x25402a8c390472 0x2bf202ac0a5070a 0x2314051847f04a2 0xb7c0c98b0e80cb)))) (q (q (q (w 0x22c3b7818280db 0x224c1f9844d00d6 0x8ec2fd872706ea 0x1a4c30988d50da6) (w 0x2bcc1da86990d22 0x1d643ab87630db6 0x12b401880010e9a 0xb54036406b833a)) (q (w 0x9bc2ae806b00db 0x8408581e30046 0x5da035c5cb0b92 0x28c17287a3049a) (w 0x21601b807680f7 0x54c3cf408980d6 0x154523408b8e5a 0x23c53b40558546))) (q (q (w 0x22c22e86e70b4a 0x1f2c2748055014a 0x1f1c01b826f0216 0x43a587bf0f62) (w 0x1ac01b40558f7a 0x15545cc8abc811f 0x23c0858bfd0786 0x1d2c044805500f6)) (q (w 0x2c9202ac00100d6 0x159c1de406b8002 0x15545cc815f06a6 0xcc01f407b836a) (w 0x5741ad82cf0226 0x1bbc17480608067 0x18bc606877508ba 0xa4273840109be))))))) (q (q (q (q (q (q (w 0xa62e58021104e 0xce26284010065 0x1bc22b862f002d 0xd42e5802116ce) (w 0x1e740378b66802f 0x2db4007815d002e 0xcc58d85cb0042 0x3e2e58021001e)) (q (w 0x1d0402e845100f9 0x114c3ef886d108a 0x3140358029001e 0x8c401885c900aa) (w 0x77402f400f84ea 0x31c04f8020802f 0x2c437a80170c3e 0x1d6404d881f014a))) (q (q (w 0x1540008275001e 0x2a72007c07b0462 0x3e03d800f00aa 0x1f442e5806f0d81) (w 0x5e000800f0ea2 0x2aba014c8910e4d 0x2caa019c57309e6 0x2cc434a8377095a)) (q (w 0x1d7c3a880330dae 0x1d343b188e50052 0x6745c740298002 0x172c0108b6700de) (w 0x9d400b802903fa 0x2d7a019c2310062 0x1f7c37d806f033a 0x7f42e580210066)))) (q (q (q (w 0xc400b82750052 0x1bc03840298462 0x21440fe8b1f0b96 0x401487590fb2) (w 0x30c0af4017802e 0x642aa84f90053 0x8c400b803197fa 0x12f40018cda802f)) (q (w 0x310c51b88b68067 0xfe13f80a4806b 0x2a202ac24f0149 0xa8c17b405f8546) (w 0x1ae15e80a480c3 0x292037c27d0149 0x28c0524071856a 0x23e15880a48113))) (q (q (w 0x24ca049c2af0149 0xa8c17c40958546 0x27e15188c08137 0x292050c95d0149) (w 0x21fc05240a39672 0x2c645580a48153 0x29205cc2a319a9 0x2eb405240bd97ae)) (q (w 0x31e30680a4817f 0x29206cc2a30f31 0x17405240db8312 0x37608680a480bb) (w 0x292074c2410149 0x18e405240ed86d6 0x3ce08e80a481df 0x29207ac2b30149))))) (q (q (q (q (w 0xbc05240fb85aa 0x27604e80a4805f 0x16a029c0530149 0xc0c052405b8546) (w 0x19603280a481ff 0x29205ac0b50149 0x4411440918122 0x14400b40a58016)) (q (w 0x40e01b810a802f 0x1efc51f80170f8a 0x1edc00781fd0dce 0x5c000874b00c6) (w 0xde01b826e820b 0x5c0424109802e 0x12bc0ce86c2810b 0x184c178410d895a))) (q (q (w 0x2cac34c86910d26 0x1f2c04287bd021a 0x1cb43df87b10212 0x3c0fc870b03e6) (w 0x43a580630f6e 0x1b9c51f8105002e 0x1d2c3df800f03fa 0x400b87b700c6)) (q (w 0x3c13d88e4801f 0x1b41f540178002 0x5e00b80c50b92 0x2240328b170069) (w 0x2d2a01ac00f0402 0x172c3ff40658056 0x15c393406d8202 0x1943ab86811016)))) (q (q (q (w 0x1eec3b183b50ebe 0x43a687530ebe 0x3c13a8231002e 0x172401983ea80cb) (w 0x3140078065002e 0x3c03682310062 0xc60658524802f 0x2a4a019c2010176)) (q (w 0xdfa015c7b70056 0x13b4045406589da 0xc4085406d8f7a 0x43a582010176) (w 0x2b2018c017001e 0x1b401a40858b4e 0x2ec39681b304f6 0x9bc3e587b7041a))) (q (q (w 0xc403d87b10066 0x43a5800f0402 0xa543de4035802e 0x15cc01a87b90056) (w 0x1f14019826f0f96 0x80403d87c70062 0x1ec405d874b0e5a 0x6000800f002e)) (q (w 0x282c33a809d0141 0x7ac10a80dd0146 0x9ac3c2400f838a 0x29402481ec802f) (w 0x19d4318400f801e 0x71405180dd0efe 0x7d402b402b900e 0xce033851e8063)))))) (q (q (q (q (q (w 0x1baa01acc9103c5 0x1fac04c845d011a 0x1263f687f70fe6 0x43e680970fb1) (w 0xce25e803280af 0x1cc0468ae10a99 0xfcc262844d0e1a 0x43e68057033a)) (q (w 0x1b62e586c30fbe 0x1b43a680fb1689 0x172c36187df0fb2 0xc8c657837e80db) (w 0x1f7400082ad0592 0x1ee3eb87e30462 0x148403d814f0e99 0x12f403b87d30006))) (q (q (w 0x172c361806d04f6 0xe3ef85c904ea 0x12b4262838b0fad 0x1b0c0f1819d0aba) (w 0xb2c3e880570b96 0xc13a87e30fb2 0x15e00087cd0fbe 0x2d14036c19301b1)) (q (w 0x15c3a685cb0d86 0xc3ef85c90fb2 0x1b0c03b82d68007 0x172400180578b96) (w 0x404b400380a2 0x136026885480f7 0x157438780fd0091 0x1d3c58c80350766)))) (q (q (q (w 0x9d4001805d11c6 0x238a01ac0010fda 0x401a8005800a 0x2bcc44682f2806b) (w 0x1574256870f0fd6 0x1f940f1819d0766 0x1fdc3f688e31632 0x126000800304ea)) (q (w 0x1243a7806d1631 0x43f685c911c6 0x160008005006a 0x2254379840d08c9) (w 0x3fc256845d1916 0x25c0f1819d0aba 0x2dc00282750002 0xc02e85cb0d86))) (q (q (w 0x1b0c07f8970806b 0x2cbc001805d0b96 0xd6001805d006a 0x1c84024c55d015d) (w 0x1d7c04b83b303c6 0x1b0c05b803510da 0xc000805d0b96 0x1fea01ac00504ea)) (q (w 0x78c38c855d00b2 0x201c00180010766 0x1d6401c827510aa 0xd430f86c300ba) (w 0x1400185c90002 0x1134039854c806b 0x1b41f987250ec6 0x9d42e486770766))))) (q (q (q (q (w 0x1b0c01a80050596 0xbcc42140398b96 0x78c38f875d0aba 0x24b440783b300da) (w 0x2a2c15b86630c46 0xb2c2e586c30072 0xd400280030b92 0x1243af40398462)) (q (w 0xecc03681e30e42 0x21b440980050b92 0x1dc422404984ea 0x1d7c004874100fa) (w 0x1b0c024882700f6 0x309c15b898b0b96 0x172401c886d10ca 0xd400282750006))) (q (q (w 0x13442740398462 0x8c401a803910a2 0x14400282750006 0x162e480568007) (w 0x3c43e640038006 0x1f5a01ac0030002 0x12b4262838b00ee 0x279c15f80f50073)) (q (w 0x3c436187e30fb2 0xd400182750b96 0x3c01540498b92 0x41c31888a901e6) (w 0xc00080490b8a 0x29741af400f806a 0x288c071825f08fa 0x1d3401c89e7105a)))) (q (q (q (w 0x8c4f38097057e 0x3c436187e30fb2 0x11b401a80010b96 0x9d4001800f0172) (w 0xe00280510462 0x2ada002c04104dd 0x11c060400f8006 0x3c04689090042)) (q (w 0x1043df80050f96 0x9ac064400f8006 0x1b6415f82d10f06 0x15cc274898d1036) (w 0x1dc3e587bd06fa 0x1f14007874b04de 0x1f043e387bf0216 0xc00087b30f62))) (q (q (w 0x3e00180630082 0x1ef43e5815305b5 0x42c2f585df03ca 0x43d980690042) (w 0x2ec39687b70f62 0x147a011c003001e 0x1ef4054819b0416 0x1f2c03a82810dce)) (q (w 0x7c010804104de 0x1edc3a5814904f6 0x1ecc00780bb0e5a 0x8c3e287b10002) (w 0x5c40d402b8006 0x15cc0a984ed0756 0x9bc03b87cb0f7a 0x8c3e2802b0082))))))))) (q (q (q (q (q (q (q (w 0x1f1c05d872d06f6 0xc00087b30f62 0x3e0018063001e 0x3c2ef80910215) (w 0xc3d880010f66 0x1f2c18080c0802f 0x1ecc00780050047 0x400180410f62)) (q (w 0x148c26880ec8057 0x9bc0db8045086e 0xac3df80bb0b32 0x3c2c7863f0b8a) (w 0x18c02080170006 0xc081400f8006 0x10c01b87ca802f 0x1ecc00b802b8f8a))) (q (q (w 0x403187c10f62 0xd600780030f8e 0x52457b81031835 0x1efc05d872d06f6) (w 0x1ecc3e382cb006a 0xc3a580630f62 0x1ef201ac001001e 0x17ac01087cb035a)) (q (w 0x42c0f2819d0dc6 0x1ec400087b30886 0x11b405c40378006 0xe413780228073) (w 0x43d9800f006e 0x8e00180630f62 0x8c3df87b707a5 0xd2c0bc40378006)))) (q (q (q (w 0xb14041807f01f2 0x27541ac803b0582 0x1c2c01b8c1b15ee 0x5243bb86e70422) (w 0x1efc05d872d06f6 0x18c3a580350046 0x1ecc3d887670f82 0x8e00780030002)) (q (w 0xafc21b888f12b5 0xd61be855513ce 0x1f043df802b0f8d 0xc00087b30f62) (w 0x39a00bc00f002e 0x1ecc2ef87cb0602 0xae00187b10002 0x306c00280350f95))) (q (q (w 0x1ecc3d887bf0056 0x5c00780030002 0x12a00bc3c7000b 0x5340a882550036) (w 0x2bdc4ad8641045e 0xb2c1bd8c1b0f8a 0x1f1c05d872d0216 0x43d987b10ece)) (q (w 0x5c002800f0006 0x9642398b148037 0x2f5404a80611826 0x279c00b8045075a) (w 0x6c3bc85550186 0x110c0008005003e 0xc0318023001e 0x3e04b87be800b))))) (q (q (q (q (w 0x2aca00bc55900b5 0x1efa00dc0050006 0xc4200dc01b0006 0x82c50d401f88ae) (w 0x882015ca250047 0x3441a682890102 0xd2c2d186d30bee 0x290c1ac81cb0c4a)) (q (w 0x1f2c01580f70d76 0x1f04186870b0bbe 0x1ecc1bd80050f72 0x2ec39681490002) (w 0x8400187b10e96 0x1f2a015c5610b8e 0x135c019c0850066 0x1cb43d8802b0f7a))) (q (q (w 0x8400181e50176 0xcc3de402b8b8e 0xac2368a690046 0x1cb43d885c70042) (w 0xae001801b0176 0x19ac3e582250aed 0x1cb4249863304de 0xa0409b40338176)) (q (w 0x1dc3de80330042 0x1b9c015810b0f8a 0x1cb41bd81490eb6 0x1ec405d87b90e96) (w 0x1400180010f66 0x1a245d5402b8036 0x1d2c350872d06f6 0x43d987b10176)))) (q (q (q (w 0x6c01580050006 0x413782c88057 0xac00187c68067 0x5e00b80228057) (w 0x190c00280031529 0x6c2e38021097a 0x19439640218056 0xb243dc87bd0166)) (q (w 0x51c06a818100a6 0x2c4074807704de 0x8e00280030002 0x190c266820b17a9) (w 0x6c321802a806b 0xf0404587bc806f 0x2f5401984e300ce 0xd40858037099a))) (q (q (w 0xc00083a10046 0x8e010802b0036 0x1f2a015c02100ed 0x2ec3dc80b3003e) (w 0x9bc00280030f62 0x6c01180210056 0xc3db80030f8e 0x1eca00dc00300c6)) (q (w 0x2d200fc0030002 0x8600d80030002 0x140018001001d 0x2443d8400f803e) (w 0x8400f801b0006 0x20b431189f6803f 0x1cb40f2837b1756 0x1ecc3d880bb0d42)))))) (q (q (q (q (q (w 0x6c00280030002 0x85a00fc00f003e 0xc00080bd0176 0x10ec29184d10aaa) (w 0x6c022811f145e 0x1f2c1be831e8043 0x2ec07280771836 0xc00087b30f62)) (q (w 0x1344096826f0042 0x3c00f8045097a 0xc3a5801b0aaa 0xa2007c00300c6) (w 0x20b4511832d1246 0x35c00d800303ca 0x6c0008555105a 0x1dc00fc00303ca))) (q (q (w 0x8e00f810a8043 0x6c13783010f95 0x1ec400087b3003e 0x843de87bf00c6) (w 0xd3c3e540298006 0x1ec400087b304de 0x3c018872d00c6 0x1ef401187c50822)) (q (w 0xc00287b90042 0x1a8c00d801f0052 0xe1b080018036 0x2002c5e30001) (w 0xe3c000400f860e 0x7e2f680008037 0x2010c03f0001 0x5b4000402382f6)))) (q (q (q (w 0xae1b880008053 0x2018c1730001 0xdcc000403382d2 0xde2f78000806b) (w 0x201cc8590001 0xf4000403b86de 0xfe0378000807b 0x5c2020c3910001)) (q (w 0x2b3400040038006 0x1165bd80008087 0x2023cb430001 0xb640004049960e) (w 0x13630e80008097 0x2028c0ef0001 0x1e4000402f805e 0x6027800080a7))) (q (q (w 0x13e0148033046d 0xfcc58580710899 0x166063821880af 0x8423680570431) (w 0x173c069833480af 0x86400784a90956 0x11b405f81950a8e 0x16e01d803d0042)) (q (w 0xccc35f849b01c1 0x16c2a285d70bb6 0x11b405f8195001e 0x86202dc03d0042) (w 0xdc2a385cf09a6 0x11b405f81950b86 0x176a02ec03d0042 0xcd402e8545138e))))) (q (q (q (q (w 0xec007805b019e 0xf423680bf032a 0x12a202dc02100ae 0x12d202ec5470ba6) (w 0x11ac02e85450612 0x186a02ec4d901c2 0x3aa030c5470ba6 0x1b0c02e80610a8a)) (q (w 0x16c175832b0b8e 0xdc0078005007e 0x2fc0ca803b0776 0x15c01e802108da) (w 0xee1d080aa801f 0x1ef439688310f71 0x17242fa87c50f96 0xdc01080050076))) (q (q (w 0x172400e403b80e6 0x123401d80a6803b 0x14401f8057001e 0x23c4848218801f) (w 0x1e2417d403b801e 0xde201fc12b04c6 0x13b40a580578b3e 0x1ef439687b90aee)) (q (w 0x17d402dc7c50f96 0x33425e803f0b92 0xec5aa80370156 0x1400780931176) (w 0x8423680bf00a2 0x11b402c400f807a 0x71c00740218042 0x46a007c02b0042)))) (q (q (q (w 0x672010c3390766 0x1762015c219003a 0x104599403b803a 0x74253403d808e) (w 0xd402280df0432 0x36c01e80130082 0x4e007801f08da 0x2bac41880730095)) (q (w 0x1f2c3de872d0f72 0x17242fa8b330f8a 0x7c23680db007b 0xdc00780050026) (w 0xc8401d40138056 0x4c00d8035064e 0x16c3e34013801e 0x7c00985c90bea))) (q (q (w 0x4e00280370056 0xdc10c87af0041 0x2d6c399401b8026 0x1a3c35782dd0822) (w 0xa4001804d044e 0x36c01e81470066 0x6c002801f08da 0xe0078013006e)) (q (w 0x1ee427680570aed 0x1f143e587bd0e5a 0x7c2e485f50f8e 0x6c01b8003009e) (w 0xe0028013028e 0x1540358053004d 0x4c0e380028027 0x3d2001c039001e))))))) (q (q (q (q (q (w 0xe42aa8599003a 0xbc10c40038006 0x862001c0390006 0x5c361400f833a) (w 0xc55987bf0b8e 0x2ec54e401388da 0x4c3de88310e5a 0x7c3e287b90f96)) (q (w 0x1a8400f846d0172 0x142e4874b0006 0x3e2e481e5001e 0x3a009c4dd1435) (w 0xfe4016400f838e 0x1f142798760802f 0x1ecc39687cb0f8e 0x2400f85c90f7e))) (q (q (w 0x1400780030d86 0x672004cb8f0b8e 0x171c2e486c303ca 0x172402140098012) (w 0x260e380088037 0x5e0118031002d 0x11b400ec0b90005 0xb2004c009003e)) (q (w 0xdc003811916ee 0x5e08c8016800f 0x40df8087167d 0x240078b8f03fa) (w 0x600f846d003a 0x1240e181fd00bd 0xc000800d022e 0x610c8009001e)))) (q (q (q (w 0x8640008007001d 0x1e007801b0003 0x1c00780170001 0x11b406c40018432) (w 0x8640008003003e 0x1e25e80128003 0x1f143e586fd0c7d 0x17243d9872d0f7a)) (q (w 0x40018037000e 0x81a003c005003e 0x4007800703ea 0x17243b440078432) (w 0x944e28219022e 0x400789831886 0x26c2e985248013 0x140018489013e))) (q (q (w 0x64000800f0402 0x600f800908da 0x600081c7000d 0x172436180170085) (w 0xe400780010b8e 0x2001c00b0003 0x5400040058022 0x261e78000800f)) (q (w 0xc00280070445 0x408087fe8007 0xe00180390b8e 0x2002c5c70071) (w 0x1ffa001c0030d46 0x40048003112a 0xa 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h40 h59 h91 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have good : Claims4 f s2577287 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4083,(R u1 Z9 1),(R u1 Z9 1)⟩,Z813,(R u98 Z1828 98),Z3317⟩,⟨Z315,Z1065,(R u98 Z2145 98),Z3703⟩,⟨Z522,Z1247,Z2367,Z3918⟩,⟨Z669,Z1509,Z2783,Z4003⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4106,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),Z1894,Z3458⟩,⟨Z345,(R u82 Z1121 82),Z2211,Z3774⟩,⟨Z565,(R u82 Z1316 82),(R (R Z2484 u111 111) u128 128),Z3936⟩,⟨Z719,Z1548,(R u59 Z2915 59),Z4024⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4126,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z914 82),(R Z1955 u104 104),Z3536⟩,⟨(R u1 Z408 1),Z1184,(R u124 Z2257 124),Z3848⟩,⟨Z614,(R u59 Z1357 59),(R u115 Z2623 115),Z3957⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),(R u124 Z3004 124),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z276,Z4151,Z276,Z276⟩,(R u82 Z1008 82),Z2076,Z3613⟩,⟨Z455,Z1215,Z2307,Z3897⟩,⟨Z645,Z1447,Z2700,Z3978⟩,⟨Z791,(R u98 Z1740 98),(R u127 (R u125 Z3153 125) 127),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,(R u98 Z1841 98),Z3325⟩,⟨Z329,(R u18 Z1083 18),(R u98 Z2157 98),Z3738⟩,⟨Z531,Z1271,Z2371,Z3922⟩,⟨Z695,Z1527,Z2799,Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z862 65) 82),Z1905,Z3465⟩,⟨Z349,(R (R Z1153 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3806⟩,⟨Z595,(R u82 Z1325 82),Z2488,Z3942⟩,⟨Z723,Z1606,(R u125 Z2943 125),Z4029⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4132,(R u65 Z225 65),(R u65 Z225 65)⟩,Z934,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3543⟩,⟨(R u1 Z423 1),Z1190,Z2262,Z3854⟩,⟨Z621,Z1400,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3963⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3031 59) 63),(R Z4047 u91 91)⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R u82 Z1012 82),Z2093,Z3619⟩,⟨Z486,Z1222,Z2332,Z3902⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R Z3984 u91 91)⟩,⟨Z795,Z1753,(R u127 (R u125 Z3163 125) 127),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,Z821,Z1866,Z3337⟩,⟨Z334,(R u82 Z1103 82),Z2166,Z3758⟩,⟨Z543,Z1288,Z2378,Z3927⟩,⟨Z704,Z1534,(R (R Z2881 u55 55) u64 64),Z4016⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),Z3491⟩,⟨Z385,Z1158,Z2236,Z3817⟩,⟨Z601,(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3946⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R Z2962 u123 123),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z964 u91 91),(R u40 Z2018 40),Z3561⟩,⟨(R u65 Z437 65),Z1197,(R u124 Z2268 124),Z3873⟩,⟨Z626,Z1432,Z2647,Z3968⟩,⟨Z783,(R u98 (R u65 Z1694 65) 98),(R u124 Z3113 124),Z4052⟩⟩,⟨⟨(R Z296 u66 66),Z1037,Z2106,Z3639⟩,⟨(R Z507 u66 66),Z1226,Z2343,Z3907⟩,⟨Z654,(R u125 Z1493 125),Z2753,Z3992⟩,⟨Z805,Z1781,(R u125 Z3175 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4102,(R u1 Z99 1),(R u1 Z99 1)⟩,Z825,Z1881,Z3424⟩,⟨Z341,(R u82 Z1114 82),(R u59 Z2186 59),Z3764⟩,⟨Z556,(R u18 Z1299 18),(R u40 Z2453 40),Z3931⟩,⟨Z715,Z1541,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4020⟩⟩,⟨⟨⟨Z185,Z4121,Z185,Z185⟩,(R u82 Z906 82),(R u98 Z1938 98),Z3500⟩,⟨(R Z403 u104 104),(R (R Z1179 u95 95) u119 119),Z2253,Z3829⟩,⟨Z608,(R u59 Z1350 59),(R u98 (R u82 Z2577 82) 98),Z3951⟩,⟨(R Z771 u95 95),(R Z1653 u95 95),(R u124 Z2992 124),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z244,Z4144,Z244,Z244⟩,(R u82 Z997 82),(R u40 Z2025 40),Z3591⟩,⟨(R u65 Z447 65),Z1211,(R (R Z2297 u47 47) u61 61),Z3879⟩,⟨Z633,(R u124 Z1438 124),(R u124 (R u115 Z2681 115) 124),Z3972⟩,⟨Z787,(R u98 Z1732 98),(R (R u124 (R Z3120 u123 123) 124) u128 128),Z4056⟩⟩,⟨⟨Z308,Z1051,(R u34 Z2125 34),Z3680⟩,⟨Z513,Z1231,Z2358,Z3913⟩,⟨Z659,Z1502,Z2776,Z3996⟩,⟨Z809,(R u115 Z1792 115),(R (R Z3200 u61 61) u64 64),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,(R u98 Z1829 98),Z3318⟩,⟨Z317,Z1074,(R u98 Z2148 98),Z3704⟩,⟨Z524,Z1248,Z2368,Z3919⟩,⟨Z670,Z1510,Z2793,Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z838 1) 18),Z1899,Z3460⟩,⟨Z346,Z1129,(R (R Z2217 u111 111) u123 123),Z3800⟩,⟨Z568,(R u82 Z1319 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3937⟩,⟨Z720,Z1549,(R u59 Z2916 59),Z4025⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R Z916 u66 66) 82),Z1958,Z3538⟩,⟨(R u1 Z417 1),Z1186,Z2258,Z3849⟩,⟨Z616,(R u59 Z1361 59),(R u115 Z2624 115),Z3958⟩,⟨(R (R Z776 u95 95) u111 111),Z1659,(R u124 Z3007 124),(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z277,Z4152,Z277,Z277⟩,(R u82 Z1009 82),Z2077,Z3614⟩,⟨Z460,Z1216,Z2329,Z3899⟩,⟨Z646,Z1453,Z2710,Z3980⟩,⟨Z792,(R u98 Z1742 98),(R u127 (R u125 Z3154 125) 127),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,(R Z1850 u104 104),Z3327⟩,⟨Z330,(R u18 Z1087 18),(R u98 Z2158 98),Z3739⟩,⟨Z536,(R Z1282 u91 91),Z2374,(R Z3923 u91 91)⟩,⟨Z701,Z1528,Z2801,Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z3467⟩,⟨Z353,(R (R Z1154 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3808⟩,⟨Z597,(R u82 Z1328 82),(R Z2512 u51 51),Z3943⟩,⟨Z724,(R Z1627 u31 31),(R u125 Z2944 125),Z4030⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4133,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z941 u51 51),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3553⟩,⟨(R u1 Z424 1),Z1191,(R u124 Z2265 124),Z3857⟩,⟨Z622,Z1406,(R (R u115 Z2644 115) u123 123),(R Z3964 u91 91)⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),(R u63 (R u59 Z3037 59) 63),(R Z4049 u91 91)⟩⟩,⟨⟨⟨Z288,Z4162,Z288,Z288⟩,Z1023,Z2094,Z3620⟩,⟨Z491,Z1223,Z2333,Z3903⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3986⟩,⟨Z796,Z1777,(R u127 (R u125 Z3164 125) 127),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,Z822,Z1872,Z3339⟩,⟨Z335,(R u82 Z1107 82),Z2170,Z3759⟩,⟨Z545,(R u18 Z1290 18),Z2379,Z3928⟩,⟨Z705,Z1538,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z175,Z4117,Z175,Z175⟩,(R u82 Z901 82),(R u34 Z1924 34),Z3493⟩,⟨Z391,Z1161,Z2241,Z3823⟩,⟨Z605,(R u82 Z1334 82),(R u34 (R u18 Z2557 18) 34),Z3948⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2965,(R Z4035 u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z971 18),(R u40 Z2019 40),Z3574⟩,⟨(R u65 Z441 65),Z1199,(R u124 Z2269 124),Z3874⟩,⟨Z628,(R u124 Z1433 124),(R (R Z2671 u51 51) u60 60),Z3969⟩,⟨Z784,(R u98 (R u65 Z1695 65) 98),(R u124 Z3117 124),Z4053⟩⟩,⟨⟨Z300,Z1038,Z2111,Z3641⟩,⟨(R Z509 u66 66),Z1227,Z2345,Z3908⟩,⟨Z656,(R Z1494 u95 95),Z2755,Z3993⟩,⟨Z806,(R u115 Z1789 115),Z3177,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,Z828,Z1882,Z3451⟩,⟨Z342,(R u82 Z1115 82),Z2198,Z3765⟩,⟨(R Z559 u91 91),(R u18 Z1303 18),(R (R Z2458 u47 47) u64 64),Z3932⟩,⟨Z716,Z1542,(R (R Z2911 u104 104) u128 128),Z4021⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4123,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z907 82),(R u98 Z1948 98),Z3505⟩,⟨(R Z404 u104 104),(R (R Z1180 u95 95) u119 119),Z2254,Z3830⟩,⟨Z611,(R u59 Z1351 59),(R u98 (R u82 Z2583 82) 98),Z3952⟩,⟨(R Z772 u111 111),(R (R Z1654 u95 95) u128 128),(R u124 Z2994 124),(R Z4039 u91 91)⟩⟩,⟨⟨⟨Z247,Z4145,Z247,Z247⟩,(R u82 Z998 82),(R u40 Z2028 40),Z3594⟩,⟨(R u65 Z449 65),Z1212,(R (R Z2299 u47 47) u61 61),Z3881⟩,⟨Z634,(R u124 Z1439 124),(R u124 (R u115 Z2682 115) 124),Z3974⟩,⟨Z788,(R u98 Z1735 98),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z4058⟩⟩,⟨⟨Z309,Z1052,(R u34 Z2131 34),Z3684⟩,⟨Z517,Z1234,Z2359,Z3914⟩,⟨Z660,Z1503,Z2779,Z3998⟩,⟨Z810,Z1794,(R (R Z3201 u61 61) u64 64),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4085,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,(R u98 Z1839 98),Z3319⟩,⟨Z320,(R u18 Z1077 18),(R u98 Z2151 98),Z3733⟩,⟨Z525,Z1259,Z2369,Z3920⟩,⟨Z671,Z1513,Z2794,Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z840 1) 18),Z1903,Z3462⟩,⟨Z347,Z1135,(R Z2218 u111 111),Z3801⟩,⟨Z593,(R u82 Z1322 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3939⟩,⟨Z721,Z1550,Z2922,Z4026⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4129,(R u1 Z211 1),(R u1 Z211 1)⟩,Z917,(R u40 Z1962 40),Z3540⟩,⟨(R u1 Z420 1),Z1187,(R u124 Z2259 124),Z3850⟩,⟨Z617,(R Z1362 u31 31),(R u115 Z2630 115),Z3960⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z3016,(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z281,Z4158,Z281,Z281⟩,(R u82 Z1010 82),Z2088,Z3615⟩,⟨Z471,Z1217,Z2330,Z3900⟩,⟨Z647,Z1455,(R (R Z2721 u55 55) u61 61),Z3982⟩,⟨Z793,(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3161 125) 127),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,Z819,Z1852,Z3328⟩,⟨Z331,(R u18 Z1095 18),(R u98 Z2160 98),Z3741⟩,⟨Z539,(R Z1285 u91 91),Z2375,Z3924⟩,⟨Z702,Z1529,Z2804,Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1917 34) 40),Z3488⟩,⟨Z382,(R (R Z1155 u31 31) u55 55),Z2223,Z3809⟩,⟨Z599,(R u82 Z1329 82),(R u115 Z2525 115),(R Z3944 u91 91)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2946,Z4031⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4134,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u115 Z950 115),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3559⟩,⟨(R u1 Z426 1),Z1192,(R u124 Z2266 124),Z3866⟩,⟨Z624,Z1411,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3965⟩,⟨Z781,(R u98 (R u65 Z1689 65) 98),(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4050⟩⟩,⟨⟨⟨Z293,Z4164,Z293,Z293⟩,Z1025,Z2102,Z3632⟩,⟨Z497,Z1224,Z2339,Z3905⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),(R u125 Z2731 125),Z3988⟩,⟨Z797,(R u115 Z1778 115),(R u127 (R u125 Z3165 125) 127),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,Z823,Z1874,Z3341⟩,⟨Z336,(R u82 Z1109 82),(R u59 Z2173 59),Z3762⟩,⟨Z547,(R u18 Z1293 18),Z2380,Z3929⟩,⟨Z706,Z1539,(R (R Z2907 u119 119) u128 128),Z4018⟩⟩,⟨⟨⟨Z176,Z4119,Z176,Z176⟩,(R u82 Z902 82),(R u98 Z1936 98),Z3495⟩,⟨Z400,Z1167,Z2250,Z3826⟩,⟨Z606,Z1337,(R u34 (R u18 Z2560 18) 34),Z3949⟩,⟨Z751,(R Z1632 u64 64),Z2972,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z972 18),(R u40 Z2020 40),Z3582⟩,⟨(R u65 Z443 65),Z1202,Z2271,Z3875⟩,⟨Z630,(R u124 Z1436 124),(R u124 (R u115 Z2678 115) 124),Z3970⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4054⟩⟩,⟨⟨Z302,Z1043,Z2112,Z3661⟩,⟨(R Z510 u66 66),Z1228,Z2356,Z3909⟩,⟨Z657,Z1500,Z2761,Z3994⟩,⟨Z807,Z1790,(R (R Z3198 u61 61) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z829,Z1892,Z3452⟩,⟨Z343,(R u82 Z1119 82),Z2200,Z3767⟩,⟨(R Z562 u91 91),(R u18 Z1306 18),Z2474,Z3933⟩,⟨Z717,Z1545,Z2912,Z4022⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z909 82),(R u98 Z1949 98),Z3521⟩,⟨(R Z405 u104 104),(R (R Z1181 u95 95) u119 119),(R u124 Z2255 124),Z3832⟩,⟨Z612,Z1355,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),(R u124 Z2995 124),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4146,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1000 82),(R u40 Z2031 40),Z3595⟩,⟨(R u65 Z450 65),Z1213,(R (R Z2300 u47 47) u61 61),Z3895⟩,⟨Z637,(R u124 Z1440 124),(R u124 Z2690 124),Z3976⟩,⟨Z789,(R u98 Z1736 98),(R u127 (R u125 Z3151 125) 127),Z4060⟩⟩,⟨⟨Z310,Z1063,(R u34 Z2134 34),Z3686⟩,⟨Z518,Z1235,Z2362,Z3915⟩,⟨Z667,Z1504,Z2781,Z3999⟩,⟨Z811,(R u40 (R u34 Z1810 34) 40),(R u125 Z3211 125),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R u98 Z1840 98),Z3323⟩,⟨Z328,(R u18 Z1081 18),(R u98 Z2154 98),Z3735⟩,⟨Z529,Z1267,Z2370,Z3921⟩,⟨Z694,Z1516,Z2795,Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z859 65) 82),Z1904,Z3464⟩,⟨Z348,(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3803⟩,⟨Z594,(R u82 Z1323 82),(R (R Z2487 u104 104) u128 128),Z3940⟩,⟨Z722,Z1551,(R u59 Z2928 59),Z4027⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,Z922,(R (R Z1984 u47 47) u55 55),Z3542⟩,⟨(R u1 Z421 1),Z1189,(R u124 Z2261 124),Z3852⟩,⟨Z618,Z1394,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3962⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3030 59) 63),(R Z4046 u91 91)⟩⟩,⟨⟨⟨Z282,Z4159,Z282,Z282⟩,(R u82 Z1011 82),Z2091,Z3618⟩,⟨Z472,Z1218,Z2331,(R Z3901 u91 91)⟩,⟨Z648,(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R Z3983 u91 91)⟩,⟨Z794,Z1746,(R u127 (R u125 Z3162 125) 127),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,Z820,Z1860,Z3335⟩,⟨Z333,Z1100,(R u98 Z2161 98),Z3756⟩,⟨Z542,(R Z1287 u91 91),Z2376,Z3925⟩,⟨Z703,Z1532,Z2859,Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z891 18),(R u40 (R u34 Z1918 34) 40),Z3489⟩,⟨Z384,Z1156,Z2230,Z3814⟩,⟨Z600,(R u82 Z1331 82),Z2539,Z3945⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u125 Z2955 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u115 Z962 115),(R (R Z2010 u111 111) u119 119),Z3560⟩,⟨(R u65 Z434 65),Z1196,Z2267,Z3868⟩,⟨Z625,(R Z1418 u60 60),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3966⟩,⟨Z782,(R u98 (R u65 Z1692 65) 98),(R u124 Z3111 124),Z4051⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4166,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1032,Z2103,Z3637⟩,⟨Z498,Z1225,Z2341,Z3906⟩,⟨Z653,(R u125 Z1482 125),Z2736,Z3991⟩,⟨Z804,(R u115 Z1780 115),(R u127 (R u125 Z3166 125) 127),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4101,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z824,Z1880,Z3380⟩,⟨Z340,(R u82 Z1113 82),(R u59 Z2180 59),Z3763⟩,⟨Z551,(R u18 Z1297 18),Z2435,Z3930⟩,⟨Z714,Z1540,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4019⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,(R u82 Z903 82),(R u98 Z1937 98),Z3496⟩,⟨(R Z401 u104 104),(R (R Z1177 u95 95) u119 119),(R u124 Z2252 124),Z3827⟩,⟨Z607,(R u59 Z1345 59),(R u34 (R u18 Z2561 18) 34),Z3950⟩,⟨Z755,Z1649,(R Z2989 u60 60),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4143,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z981 18),(R u40 Z2021 40),Z3589⟩,⟨(R u65 Z446 65),Z1210,Z2276,Z3878⟩,⟨Z632,Z1437,(R u115 Z2679 115),Z3971⟩,⟨Z786,(R u98 Z1731 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4055⟩⟩,⟨⟨Z305,Z1046,Z2115,Z3668⟩,⟨Z512,Z1229,Z2357,Z3911⟩,⟨Z658,Z1501,Z2762,Z3995⟩,⟨Z808,(R u115 Z1791 115),(R (R Z3199 u61 61) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4105,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),Z1893,Z3456⟩,⟨Z344,(R u82 Z1120 82),Z2205,Z3773⟩,⟨(R Z564 u91 91),(R u18 Z1308 18),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3935⟩,⟨Z718,Z1546,(R u59 Z2914 59),Z4023⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4125,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z910 82),(R u98 Z1950 98),Z3527⟩,⟨Z406,Z1182,Z2256,Z3847⟩,⟨Z613,(R u59 Z1356 59),(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),(R u124 Z3003 124),(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z275,Z4148,Z275,Z275⟩,(R u82 Z1007 82),Z2064,Z3596⟩,⟨(R u65 Z452 65),Z1214,(R (R Z2302 u47 47) u61 61),Z3896⟩,⟨Z638,(R Z1441 u91 91),(R u124 Z2691 124),Z3977⟩,⟨Z790,(R u98 Z1739 98),(R u127 (R u125 Z3152 125) 127),Z4061⟩⟩,⟨⟨Z314,Z1064,(R u34 Z2137 34),Z3697⟩,⟨Z519,Z1236,Z2364,Z3917⟩,⟨Z668,Z1507,Z2782,Z4000⟩,⟨Z812,(R u98 Z1827 98),Z3221,Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
