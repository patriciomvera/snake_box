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
private def s2577287 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (lf 35736342700049) (lf 139100905906333) (lf 15638225063)) (node (node (lf 25839664226311) (lf 10940039198) (lf 25839664226311) (lf 25839664226311)) (lf 3288670217) (lf 99739700883462732043010058) (lf 7852679219)) (node (node (lf 10182981059645553156114) (lf 12483076154) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737416622121) (lf 8929206032956583854226) (lf 3260675)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 101167016493206) (lf 1558295504352788506) (lf 3547567))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (lf 123705863938201) (lf 581699) (lf 16175145129)) (node (node (lf 96217938927759) (lf 11678277678) (lf 96217938927759) (lf 96217938927759)) (lf 32438747488267) (lf 893005) (lf 2007157)) (node (node (lf 10268893331) (lf 133053792796736) (lf 10268893331) (lf 10268893331)) (lf 106114751766673) (lf 14564368533) (lf 3522841)) (node (node (lf 8043618172539877081226) (lf 138554706460786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12416524441) (lf 53332555767837) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 1745097) (lf 62129722712141)) (node (node (lf 1187857) (lf 1876003) (lf 1187857) (lf 1187857)) (lf 4094009387) (lf 113813011087502) (lf 16376463576)) (node (node (lf 1253401) (lf 16107724912) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 118761685827734) (lf 3326245)) (node (lf 17044242358287) (lf 1414162721943142426) (lf 123709890863261) (lf 3539297))) (node (node (node (lf 11476787339) (lf 86871887822876) (lf 11476787339) (lf 11476787339)) (lf 1026919682631073954) (lf 13893165191) (lf 139104127393965)) (node (node (lf 3422773267) (lf 117659421818926) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 1728595) (lf 1135040162709586106)) (node (node (lf 17044376608787) (lf 14362124374) (lf 17044376608787) (lf 17044376608787)) (lf 7852236853) (lf 14564384969) (lf 3326259)) (node (lf 18144022470681) (lf 68723839311917) (lf 15101264032) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 88521357631641) (lf 1441187618913452080) (lf 15571108006)) (node (node (lf 25840603750411) (lf 10603749406) (lf 25840603750411) (lf 25840603750411)) (lf 12416524455) (lf 129206509478091) (lf 7718330419)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 7852433491) (lf 3416479)) (node (node (lf 102814874558603) (lf 15705350250) (lf 102814874558603) (lf 102814874558603)) (lf 12349390998) (lf 14698569931) (lf 3293509))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 106113677861009) (lf 1630403) (lf 1630362445917470762)) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (lf 102816082665643) (lf 15906480331) (lf 16980549875)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 1761367) (lf 3522845)) (node (lf 85837127663781805736280076) (lf 12953526453) (lf 68725718556701) (lf 3277145))) (node (node (node (lf 900812294652502150) (lf 10201096216) (lf 900812294652502150) (lf 900812294652502150)) (lf 1859747) (lf 1876181) (lf 110016382146554406048989228)) (node (node (lf 720655664502898824) (lf 15704809578) (lf 720655664502898824) (lf 720655664502898824)) (lf 3288702989) (lf 7583948873) (lf 15571026104)) (node (node (lf 119307817394327) (lf 16913031292) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 48934106603545) (lf 3162411)) (node (lf 1288046537603203086) (lf 12550824091) (lf 9298167940976811344076) (lf 3178857))) (node (node (node (lf 13624500363) (lf 105563585773596) (lf 13624500363) (lf 13624500363)) (lf 11745435815) (lf 729161) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 15369355310) (lf 10403094675) (lf 10403094675)) (lf 1360113478899417102) (lf 63228026216531) (lf 1711436585663037500)) (node (node (lf 32437539397651) (lf 133055269191766) (lf 32437539397651) (lf 32437539397651)) (lf 16443154611) (lf 123709622493337) (lf 3473723)) (node (lf 18144022437905) (lf 106115557187757) (lf 16309379299) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 106115557171377) (lf 1908841)) (node (node (lf 43433863667727) (lf 119857371365406) (lf 43433863667727) (lf 43433863667727)) (lf 11879653513) (lf 120410416439435) (lf 16443662515)) (node (node (lf 1237015) (lf 113262583201856) (lf 1237015) (lf 1237015)) (lf 97318524526737) (lf 6241820693) (lf 3383707)) (node (node (lf 102815008776331) (lf 16242221170) (lf 102815008776331) (lf 102815008776331)) (lf 35737953443865) (lf 53332555817037) (lf 3244363))) (node (node (node (lf 11208417415) (lf 15369109520) (lf 11208417415) (lf 11208417415)) (lf 7084274890716363292816) (lf 598083) (lf 130307900334283)) (node (node (lf 113811198697607) (lf 13825064995) (lf 113811198697607) (lf 113811198697607)) (lf 102816082649227) (lf 15906480269) (lf 16980549813)) (node (node (lf 10671546515) (lf 15033172035) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497320616) (lf 5839151127) (lf 3473695)) (node (lf 121508719730829) (lf 12953526425) (lf 123709890977949) (lf 3490139))) (node (node (node (lf 2885804043) (lf 119856968712216) (lf 2885804043) (lf 2885804043)) (lf 1417379) (lf 47834057990151) (lf 132507057873101)) (node (node (lf 792721505079361672) (lf 16241680498) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879686315) (lf 7583948817) (lf 2072795)) (node (node (lf 101715631349897) (lf 13825253454) (lf 101715631349897) (lf 101715631349897)) (lf 3825639475) (lf 53332287234073) (lf 3359023)) (node (lf 87421577519247) (lf 35738222026805) (lf 1843297) (lf 3359083))) (node (node (node (lf 95117487743115) (lf 117658213859356) (lf 95117487743115) (lf 95117487743115)) (lf 1433767) (lf 15638143177) (lf 16175169768)) (node (node (lf 12013723795) (lf 138550143057966) (lf 12013723795) (lf 12013723795)) (lf 96218744414351) (lf 120410953392339) (lf 16980549821)) (node (node (lf 50029859659795) (lf 15369715802) (lf 50029859659795) (lf 50029859659795)) (lf 12685058197) (lf 15101272217) (lf 3309885)) (node (lf 53328528793617) (lf 103916399599773) (lf 860261) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (lf 123705863954577) (lf 106115490054304) (lf 16175145129)) (node (node (lf 113809185431691) (lf 128653464518686) (lf 113809185431691) (lf 113809185431691)) (lf 8560118009301034123400) (lf 1679437) (lf 16309313715)) (node (node (lf 47830836387863) (lf 12885729344) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 16443416787) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 133056611369066) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1515701) (lf 68725718605901) (lf 3457359))) (node (node (node (lf 13745036271623) (lf 138548129792016) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671490523280) (lf 1646787) (lf 129207851638955)) (node (node (lf 7600842263877932630150) (lf 14630469667) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8633859947400709554314) (lf 13893189830) (lf 25099649110)) (node (node (lf 118208171532423) (lf 1876163) (lf 118208171532423) (lf 118208171532423)) (lf 8855301943827363070096) (lf 119311441649815) (lf 3195173)) (node (lf 8117414157133615939724) (lf 11584825526706189451290) (lf 121510733389981) (lf 3408225))) (node (node (node (lf 9597722763) (lf 128653061865496) (lf 9597722763) (lf 9597722763)) (lf 1876137) (lf 14430052551) (lf 130307900154029)) (node (node (lf 3422724115) (lf 105564793733166) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 7584096329) (lf 1990843)) (node (node (lf 7969822190145161576596) (lf 133054732320846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094107701) (lf 119311441764505) (lf 3522863)) (node (lf 87971601793166) (lf 68723570860085) (lf 15101296856) (lf 3506539))) (node (node (node (lf 95118293082253) (lf 128653330300956) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 1663051) (lf 132506990739632)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (lf 96768768655502) (lf 133605092909203) (lf 3162371)) (node (node (lf 50031738707987) (lf 138553095848026) (lf 50031738707987) (lf 50031738707987)) (lf 12416606375) (lf 51133398278219) (lf 3440961)) (node (lf 53328528777241) (lf 106115557073053) (lf 1908965) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 53328528744465) (lf 9298023808194401697964) (lf 15637995687)) (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (lf 7046897705) (lf 99740291179273090748661770) (lf 64329148555315)) (node (node (lf 86321931657363) (lf 15369453626) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 1744981) (lf 3293443)) (node (node (lf 120407194837147) (lf 133055940280416) (lf 120407194837147) (lf 120407194837147)) (lf 12349489318) (lf 121510733439179) (lf 3178821))) (node (node (node (lf 2617434119) (lf 9664225296) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 614467) (lf 1925227)) (node (node (lf 113810124972175) (lf 12482723875) (lf 113810124972175) (lf 113810124972175)) (lf 58827831894059) (lf 630797) (lf 68727329415253)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 16443482325) (lf 3375389)) (node (lf 1286173) (lf 1515689) (lf 68725987057741) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 95667712540696) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 1876169) (lf 62129722712109)) (node (node (lf 82208726765350394861289480) (lf 1335397) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3020251149) (lf 6510207053) (lf 16376463544)) (node (node (lf 84628054252200188107210772) (lf 16241279043) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148170899) (lf 118211594469526) (lf 3162407)) (node (lf 1288047087694594070) (lf 103916399648939) (lf 139103322218653) (lf 3260771))) (node (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (lf 1368103) (lf 14430036103) (lf 9298240007368016167116)) (node (node (lf 5570256915) (lf 119858445107246) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486540) (lf 50033618231379) (lf 2072701)) (node (node (lf 17044376608779) (lf 15369683030) (lf 17044376608779) (lf 17044376608779)) (lf 7852171285) (lf 119311441666201) (lf 3211577)) (node (lf 18144022470673) (lf 68723839311901) (lf 123709823844512) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 1441187618913452064) (lf 127558517047462)) (node (node (lf 25840603750407) (lf 13087522846) (lf 25840603750407) (lf 25840603750407)) (lf 11342766217) (lf 113813212455051) (lf 7718199347)) (node (node (lf 954848893111279762) (lf 138550948364346) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 7852466261) (lf 3482023)) (node (node (lf 120407060603019) (lf 16107044965) (lf 120407060603019) (lf 120407060603019)) (lf 11946737814) (lf 990912328639266970) (lf 3342661))) (node (node (node (lf 10134610055) (lf 119856431841296) (lf 10134610055) (lf 10134610055)) (lf 123705863905425) (lf 1663171) (lf 1630362445917274154)) (node (node (lf 113811198697611) (lf 1597475) (lf 113811198697611) (lf 113811198697611)) (lf 96218878664843) (lf 13758980237) (lf 16443662549)) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (lf 132503030800529) (lf 5973401683) (lf 3359007)) (node (lf 103914386186389) (lf 12416622745) (lf 123709890978005) (lf 3359067))) (node (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (lf 368681) (lf 1026937276964864194) (lf 110016824868412175078228012)) (node (node (lf 792713258540826760) (lf 16107044899) (lf 792713258540826760) (lf 792713258540826760)) (lf 7315267629) (lf 5302198289) (lf 134155989614776)) (node (node (lf 119309428007063) (lf 117661569302606) (lf 119309428007063) (lf 119309428007063)) (lf 16308986035) (lf 53332287348809) (lf 3244331)) (node (lf 88521357615255) (lf 12550758555) (lf 9298167940976811344028) (lf 3211625))) (node (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11342766215) (lf 860233) (lf 9298240007367613317292)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 1360113478899384334) (lf 50033618214931) (lf 1711436585662906428)) (node (node (lf 50029725442067) (lf 138552827412566) (lf 50029725442067) (lf 50029725442067)) (lf 12685090997) (lf 14564368537) (lf 3506491)) (node (lf 35736342749209) (lf 106115557187741) (lf 8929278099347788546210) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 83572547584016) (lf 1335435) (lf 1335435)) (lf 106113677910169) (lf 106115557105825) (lf 1621353596925313064)) (node (node (lf 81605370651179753903570950) (lf 123155906297886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637815465) (lf 129206509461643) (lf 134706483716275)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849709) (lf 7852433429) (lf 3293453)) (node (node (lf 120407194820747) (lf 16912449637) (lf 120407194820747) (lf 120407194820747)) (lf 1405154423310975000) (lf 68725987057755) (lf 3342667))) (node (node (node (lf 13355901063) (lf 128652524994576) (lf 13355901063) (lf 13355901063)) (lf 8264866511433774596240) (lf 630851) (lf 15906726091)) (node (node (lf 113811198828687) (lf 13825761358) (lf 113811198828687) (lf 113811198828687)) (lf 129205167055019) (lf 1062970472097464460) (lf 16443416757)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 8855234388183685070992) (lf 12617969311018801217558) (lf 3490079)) (node (lf 6936696433977169445004) (lf 12416524441) (lf 139103053766869) (lf 3539291))) (node (node (node (lf 5033287691) (lf 123155503644696) (lf 5033287691) (lf 5033287691)) (lf 1482915) (lf 12027628456416746422278) (lf 132507057873069)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 7584096333) (lf 2072763)) (node (node (lf 119309428072601) (lf 15369617486) (lf 119309428072601) (lf 119309428072601)) (lf 4094074931) (lf 12691760790363645214744) (lf 3408175)) (node (lf 720663361889681550) (lf 35738222026797) (lf 6510321753) (lf 3391851))) (node (node (node (lf 112709673787531) (lf 119857237147676) (lf 112709673787531) (lf 112709673787531)) (lf 11745419399) (lf 14564270217) (lf 132506990739632)) (node (node (lf 14161207443) (lf 105565599039546) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 118211795902611) (lf 139104664527069)) (node (node (lf 32437673615371) (lf 128657491050586) (lf 32437673615371) (lf 32437673615371)) (lf 16443220149) (lf 14564270233) (lf 3350935)) (node (lf 53330676293663) (lf 139100906021021) (lf 893029) (lf 3277173)))) (node (node (node (node (lf 873787397950750854) (lf 10939924496) (lf 873787397950750854) (lf 873787397950750854)) (lf 123708011454623) (lf 106115489988768) (lf 1908937)) (node (node (lf 87420906365063) (lf 131951999451166) (lf 87420906365063) (lf 87420906365063)) (lf 1400875) (lf 630859) (lf 16309182643)) (node (node (lf 47830433718279) (lf 15369502784) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783057) (lf 14295916693) (lf 3211543)) (node (node (lf 8043618172539944263826) (lf 138554169589866) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12953526441) (lf 51133398229021) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 319523) (lf 1679555) (lf 1062978719843958954)) (node (node (lf 7600842271574581174410) (lf 14631067738) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8633913990596238000266) (lf 113813011087502) (lf 16443580633)) (node (node (lf 14429708439) (lf 15704342595) (lf 14429708439) (lf 14429708439)) (lf 1466419) (lf 118211661586583) (lf 3227941)) (node (lf 8117414155484147122316) (lf 1414163272303001642) (lf 139103322218709) (lf 3473761))) (node (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (lf 1482925) (lf 118210990497927) (lf 139104396091597)) (node (node (lf 1812127763) (lf 11677491246) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 6510157841) (lf 1925339)) (node (node (lf 7969822190145161576584) (lf 138552290541646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639445) (lf 123709622509769) (lf 3162419)) (node (lf 87971601760398) (lf 68723570860061) (lf 123709823844512) (lf 3539307))) (node (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 2751782921) (lf 50033081294923) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218677297294) (lf 8929206034056162730178) (lf 3187075)) (node (node (lf 50031738707979) (lf 15033213024) (lf 50031738707979) (lf 50031738707979)) (lf 12416606359) (lf 1558296054712647754) (lf 3473729)) (node (lf 35736342732817) (lf 139101174472877) (lf 1941733) (lf 3277175))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (lf 53330676293657) (lf 9298010295745849426076) (lf 15235342503)) (node (node (lf 43432789811215) (lf 102265185058846) (lf 43432789811215) (lf 43432789811215)) (lf 7046766601) (lf 99740291233316286277107722) (lf 64329148424243)) (node (node (lf 117108257235091) (lf 128655343566906) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 5973385299) (lf 3326211)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 12349489302) (lf 14832853203) (lf 3195205))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (lf 123705863938193) (lf 680003) (lf 59930564976683)) (node (node (lf 113811198713999) (lf 12483584058) (lf 113811198713999) (lf 113811198713999)) (lf 58827831861259) (lf 7315496973) (lf 68727329415221)) (node (node (lf 87421443301511) (lf 13825065027) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 14832803989) (lf 3391773)) (node (lf 51131384569883) (lf 1515673) (lf 53332555702301) (lf 3473751))) (node (node (node (lf 756688309946753158) (lf 102264782405656) (lf 756688309946753158) (lf 756688309946753158)) (lf 1400995) (lf 1745101) (lf 68726792478765)) (node (node (lf 88520417992841) (lf 1876131) (lf 88520417992841) (lf 88520417992841)) (lf 7315234859) (lf 7583948877) (lf 16376332472)) (node (node (lf 84628054252200188107210760) (lf 16241942642) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16308936883) (lf 1777753) (lf 3211559)) (node (lf 1288047087694594062) (lf 12685107379) (lf 139103053717661) (lf 3309923))) (node (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (lf 1324080283297005574) (lf 7896134315035445444742) (lf 9298240007368016167084)) (node (node (lf 5570453523) (lf 123156980039726) (lf 5570453523) (lf 5570453523)) (lf 1433647) (lf 47834460741651) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 128657222615126) (lf 32437673631771) (lf 32437673631771)) (lf 12416622771) (lf 14564384921) (lf 3359035)) (node (lf 35736342749213) (lf 95509714816837451367415836) (lf 1859683) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 1441187618913386528) (lf 15570878630)) (node (node (lf 43432789794823) (lf 113260301500446) (lf 43432789794823) (lf 43432789794823)) (lf 15637749927) (lf 120410282221707) (lf 16443662563)) (node (node (lf 954862087250813074) (lf 12885450816) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446929) (lf 5973385237) (lf 3514795)) (node (node (lf 102815008776339) (lf 16108003440) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 1810525) (lf 3293511))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 123708011454617) (lf 1728707) (lf 1630361895557480490)) (node (node (lf 96217938911367) (lf 1335363) (lf 96217938911367) (lf 96217938911367)) (lf 129204361732267) (lf 15906611405) (lf 16443662517)) (node (node (lf 118207768879239) (lf 14630469699) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607889) (lf 5973401623) (lf 3408159)) (node (lf 121506572181645) (lf 106115288604825) (lf 123709890977997) (lf 3391835))) (node (node (node (lf 1006739467) (lf 113259898847256) (lf 1006739467) (lf 1006739467)) (lf 434217) (lf 1630279) (lf 110016824881924623227781164)) (node (node (lf 792721505079378060) (lf 16107462768) (lf 792721505079378060) (lf 792721505079378060)) (lf 7315365933) (lf 7584096335) (lf 2072819)) (node (node (lf 119307817394325) (lf 119860592590926) (lf 119307817394325) (lf 119307817394325)) (lf 16308920467) (lf 53332287348761) (lf 3309867)) (node (lf 88521357615247) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3309929))) (node (node (node (lf 9887797121271134789642) (lf 13087506460) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1384615) (lf 14564270279) (lf 1974385)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 1360112928808026126) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (lf 12416622741) (lf 15101272265) (lf 3522875)) (node (lf 53328528793625) (lf 139101174472891) (lf 1876069) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 85771570872336) (lf 1597579) (lf 1597579)) (lf 123705863954585) (lf 869298094524989600) (lf 1974505)) (node (node (lf 87420906365067) (lf 10604027934) (lf 87420906365067) (lf 87420906365067)) (lf 15637881001) (lf 129207314768011) (lf 134706483585203)) (node (node (lf 47830433718291) (lf 119859653066816) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 14564368595) (lf 3244303)) (node (node (lf 120409073901723) (lf 16913309820) (lf 120409073901723) (lf 120409073901723)) (lf 12953526453) (lf 53332555816989) (lf 3359055))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624773784) (lf 696387) (lf 15772442827)) (node (node (lf 6420178585566483398790) (lf 14362001443) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361715851) (lf 1695823) (lf 9298262528114529304756)) (node (node (lf 14429642899) (lf 1876035) (lf 14429642899) (lf 14429642899)) (lf 8855301943827497320592) (lf 119311441748167) (lf 3522847)) (node (lf 8117288054694580748428) (lf 1531963) (lf 121510733455517) (lf 3318163))) (node (node (node (lf 2885902347) (lf 10201374744) (lf 2885902347) (lf 2885902347)) (lf 1417385) (lf 118211393167559) (lf 139104127639757)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (lf 11611234445) (lf 6510190609) (lf 1990891)) (node (node (lf 6789122479188201341064) (lf 128656685744206) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187605) (lf 123709622509781) (lf 3457327)) (node (lf 720663361889681550) (lf 35738222026781) (lf 1585320401323098144) (lf 3441003))) (node (node (node (lf 95118293049483) (lf 123155772080156) (lf 95118293049483) (lf 95118293049483)) (lf 1368199) (lf 15638012041) (lf 16175169712)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 96768768688294) (lf 133605361377491) (lf 139104664527037)) (node (node (lf 50029859659787) (lf 131956025983066) (lf 50029859659787) (lf 50029859659787)) (lf 16443154581) (lf 8265118743802991411352) (lf 3375425)) (node (lf 18143888220177) (lf 106115557138589) (lf 958565) (lf 3309941)))) (node (node (node (node (lf 1006706695) (lf 95667175669776) (lf 1006706695) (lf 1006706695)) (lf 88521223381137) (lf 106115221553312) (lf 1908905)) (node (node (lf 96216999387271) (lf 133051511095326) (lf 96216999387271) (lf 96216999387271)) (lf 32438747504683) (lf 6241755211) (lf 133605898215603)) (node (node (lf 10256777027746147745798) (lf 128655746220096) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 132504104607919) (lf 14832836821) (lf 3375385)) (node (node (lf 8043618172539944263818) (lf 133057014022256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953526425) (lf 68725718605853) (lf 3162451))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 352291) (lf 1745091) (lf 1941613)) (node (node (lf 7600842271574581174406) (lf 15033172003) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1417261) (lf 13893189774) (lf 16443580601)) (node (node (lf 14429642887) (lf 15705071722) (lf 14429642887) (lf 14429642887)) (lf 63225878437907) (lf 118761685926086) (lf 3260709)) (node (lf 8117414157133615890572) (lf 1414163272303001626) (lf 123709890928797) (lf 3490145))) (node (node (node (lf 13624254603) (lf 133051108442136) (lf 13624254603) (lf 13624254603)) (lf 1876141) (lf 14430101703) (lf 139104396091565)) (node (node (lf 3422740499) (lf 13087653934) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 7583899665) (lf 1925307)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7852204085) (lf 15101272279) (lf 3277107)) (node (lf 87421510402190) (lf 68723839311925) (lf 123709823844512) (lf 3244397))) (node (node (node (lf 112711552966797) (lf 133051376877596) (lf 112711552966797) (lf 112711552966797)) (lf 7046766631) (lf 58829979639883) (lf 7852679267)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 87421711769747) (lf 15369764960) (lf 87421711769747) (lf 87421711769747)) (lf 12416508055) (lf 1558296054712647706) (lf 3506497)) (node (lf 53328528777233) (lf 139101174472861) (lf 2007269) (lf 3309943))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375485) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293649) (lf 1581121) (lf 15571108038)) (node (node (lf 43433863553039) (lf 105563719991326) (lf 43433863553039) (lf 43433863553039)) (lf 11879653543) (lf 120410416455883) (lf 7718330451)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688721) (lf 6241820755) (lf 3350935)) (node (node (lf 120407060603027) (lf 15704342629) (lf 120407060603027) (lf 120407060603027)) (lf 101167016493206) (lf 121510733439131) (lf 3260741))) (node (node (node (lf 9597689991) (lf 113259361976336) (lf 9597689991) (lf 9597689991)) (lf 123708011454621) (lf 811075) (lf 1630362445917470794)) (node (node (lf 96217938911371) (lf 12885426211) (lf 96217938911371) (lf 96217938911371)) (lf 90068884532266470469812234) (lf 14832738507) (lf 13724904574675183108148)) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (lf 106114751733905) (lf 16443416725) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 106115288703129) (lf 68725987057693) (lf 3539287))) (node (node (node (lf 900812294115631238) (lf 105563317338136) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466531) (lf 1876173) (lf 68727060930637)) (node (node (lf 97317584773263) (lf 15704342563) (lf 97317584773263) (lf 97317584773263)) (lf 4094042157) (lf 6510207049) (lf 134155989614776)) (node (node (lf 84628054252200188107194376) (lf 16912449603) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 102816485367955) (lf 53332287348821) (lf 3309863)) (node (lf 1288047087694561294) (lf 12550824107) (lf 139103053652125) (lf 3342691))) (node (node (node (lf 13624369291) (lf 102265050841116) (lf 13624369291) (lf 13624369291)) (lf 11745435815) (lf 1646665) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 11677769774) (lf 10134659219) (lf 10134659219)) (lf 1360113478899417126) (lf 63228026200147) (lf 1711436585663037532)) (node (node (lf 50029859676187) (lf 131955757547606) (lf 50029859676187) (lf 50029859676187)) (lf 12685058227) (lf 15101272277) (lf 3391803)) (node (lf 53328528793629) (lf 106115557187765) (lf 13060808269526108487714) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (lf 123705863954589) (lf 1441187618644951072) (lf 15168225446)) (node (node (lf 43433863536647) (lf 117658348077086) (lf 43433863536647) (lf 43433863536647)) (lf 12416589993) (lf 129207314800843) (lf 16443662547)) (node (node (lf 954862087519248530) (lf 13087801408) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783085) (lf 7852499029) (lf 3547567)) (node (node (lf 120407194820755) (lf 16241279077) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 53332555817045) (lf 3162443))) (node (node (node (lf 13355835527) (lf 9664503824) (lf 13355835527) (lf 13355835527)) (lf 123708011454609) (lf 1859779) (lf 15906726115)) (node (node (lf 113810124955783) (lf 1597603) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 14832738445) (lf 16980549845)) (node (node (lf 14429659287) (lf 14631329882) (lf 14429659287) (lf 14429659287)) (lf 7084346957107568115856) (lf 5839151175) (lf 3440927)) (node (lf 121508719730837) (lf 12953526441) (lf 139103322218715) (lf 3473755))) (node (node (node (lf 1812062219) (lf 117657945423896) (lf 1812062219) (lf 1812062219)) (lf 10773348927599370633250) (lf 43435608825863) (lf 139104396091627)) (node (node (lf 792721505079378056) (lf 16241279011) (lf 792721505079378056) (lf 792721505079378056)) (lf 7315234829) (lf 6510206993) (lf 2072811)) (node (node (lf 101715094446217) (lf 123159127523406) (lf 101715094446217) (lf 101715094446217)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3326251)) (node (lf 88521357582479) (lf 1548349) (lf 9298154428528259072156) (lf 3342697))) (node (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (lf 11745419399) (lf 15638012103) (lf 1657386792527921200)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 97318524510351) (lf 102158438002440724053245970) (lf 16980549869)) (node (node (lf 32437673615379) (lf 14630559834) (lf 32437673615379) (lf 32437673615379)) (lf 16443187381) (lf 123709622395033) (lf 3277117)) (node (lf 35736342749201) (lf 103916399665309) (lf 827491) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 86871082516496) (lf 1335443) (lf 1335443)) (lf 106113677910161) (lf 106115490054320) (lf 16175145161)) (node (node (lf 96216999387275) (lf 15369224222) (lf 96216999387275) (lf 96216999387275)) (lf 15637749897) (lf 8634058123378647646346) (lf 16309313747)) (node (node (lf 17044108140551) (lf 123158187999296) (lf 17044108140551) (lf 17044108140551)) (lf 97318524493969) (lf 14832804051) (lf 3457297)) (node (node (lf 120409073868947) (lf 131957099724906) (lf 120409073868947) (lf 120409073868947)) (lf 12416622745) (lf 68725718605909) (lf 3408207))) (node (node (node (lf 7305658333200028598407) (lf 133050571571216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8265006124671624741008) (lf 11953940565911115726914) (lf 15772442795)) (node (node (lf 7600770206283894702214) (lf 14362632278) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 6862972516324592599178) (lf 1504245711217672206) (lf 942167)) (node (node (lf 10671546503) (lf 1597541) (lf 10671546503) (lf 10671546503)) (lf 8855301943827497287824) (lf 119311441748119) (lf 3178789)) (node (lf 8117414157133615939732) (lf 33539064422427) (lf 139103053766861) (lf 3375457))) (node (node (node (lf 5033517067) (lf 15369175064) (lf 5033517067) (lf 5033517067)) (lf 1482921) (lf 13893181639) (lf 139104127639725)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 7583932433) (lf 1990875)) (node (node (lf 7969714099905612644488) (lf 131955220676686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7852171315) (lf 14564384981) (lf 3506479)) (node (lf 87971601793174) (lf 68723839311931) (lf 123709890961569) (lf 3457387))) (node (node (node (lf 112710479093899) (lf 15369207836) (lf 112710479093899) (lf 112710479093899)) (lf 3288670247) (lf 1044953874296258696) (lf 16175136944)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 96768768688270) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 9002857885867424759956) (lf 1794139) (lf 3408193)) (node (lf 35736342732825) (lf 139101174472885) (lf 1876195) (lf 3342709)))) (node (node (node (node (lf 1543626759) (lf 102264245534736) (lf 1543626759) (lf 1543626759)) (lf 106113677893785) (lf 1597507) (lf 16175145161)) (node (node (lf 113809185431687) (lf 138549069316126) (lf 113809185431687) (lf 113809185431687)) (lf 58827831877675) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 87421443301523) (lf 131954281152576) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849681) (lf 16443449557) (lf 3424537)) (node (node (lf 8043618171440365453450) (lf 138554572243056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1581241) (lf 68725987057749) (lf 3277139))) (node (node (node (lf 110511187370119) (lf 10200834072) (lf 110511187370119) (lf 110511187370119)) (lf 417827) (lf 1679561) (lf 68727060930667)) (node (node (lf 7600842271574514024582) (lf 15033720928) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3288703019) (lf 13893157006) (lf 15638143161)) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11289920812058490978322) (lf 118761685926038) (lf 3309861)) (node (lf 1302559) (lf 1414163272302936090) (lf 139103322218701) (lf 3514795))) (node (node (node (lf 10403045515) (lf 138548666662936) (lf 10403045515) (lf 10403045515)) (lf 1876149) (lf 118211393151111) (lf 132507057627309)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 12684992653) (lf 7584096273) (lf 1794235)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 4094074901) (lf 123709622509721) (lf 3309875)) (node (lf 1318945) (lf 35738221912093) (lf 15101296800) (lf 3260781))) (node (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (lf 3825606697) (lf 50033081278475) (lf 7852679251)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 8929188018558074372242) (lf 3227907)) (node (node (lf 87421711769739) (lf 128657893703776) (lf 87421711769739) (lf 87421711769739)) (lf 12013854871) (lf 1558296054712582170) (lf 3522881)) (node (lf 53330676293661) (lf 139100905971869) (lf 15638225095) (lf 3342711))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23924d1c4f50a79 0x192a4d2c82d060e 0xc3446c464b8be6 0xc1441049a7860e) (w 0x1caa4d4c9a7103a 0x26b63ba89ab9022 0x1dd24d7c0610979 0x26b420649b19022)) (q (w 0x26d60bb81c29367 0x1dfa4dbc0a50979 0x1c343be477f8e1e 0x12fa4dcc733081e) (w 0x5dc47f49bb8056 0x26fe2f48606937b 0x1d424e0c5630895 0x26ac3db49c39022))) (q (q (w 0x12f24e3c1c7138b 0x20443b249c980fe 0x205a4e5c7b70ecb 0x1cfa4e6c89b09be) (w 0x273e12787890f6a 0x26c43a849d1886e 0x274e1c683848ea3 0x20ca4eac45d0971)) (q (w 0x18c25f49d789be 0x276e02f84bc93b3 0x1cd24eec4890979 0xacc17d47358e1e) (w 0x278626f897493bf 0x103a4f1c9c30fcd 0x165443d49e5860a 0x1fb439849e792ea)))) (q (q (q (w 0xf5443d49e98eaa 0x27b6088838493d7 0xb8a4f7c1770389 0x2ac04c8059066e) (w 0x27c6009826100c2 0x20b24f9c2a305d1 0x20a24fac1f303de 0x11744ae49f788ba)) (q (w 0x27ee10c81da93f3 0xcfc39b88030eb5 0x4ec0ee475b849e 0x27fe24584b893fb) (w 0x122500c3d70811 0x27a40e24a038052 0x281e3b28774940b 0x19c2504c21b03b5))) (q (q (w 0x9c43044a0b8c9e 0x247c46c8615141b 0x28462b286c8941f 0x284e20689ad038d) (w 0x10dc38c87e50f0d 0x202440587b88e33 0x285e2b885e0942b 0x238450cc12903ad)) (q (w 0x49c0eb4a1b9106 0x287e05981d8943b 0x288649588b70035 0x1ef2511c711100d) (w 0x28963be87bd8f7e 0x1b2a3ccc7ed0f31 0x17e42fe83b10ae2 0x289e194841c8d97))))) (q (q (q (q (w 0x1dda395ca230e55 0x1eaa511c8091016 0x28ae3db8a299022 0x1d9a516c70d0ed5) (w 0x28c63968a2f9016 0x6a516ca2d0f61 0x201a45dc92f1176 0x252400d4a339452)) (q (w 0x22a400d4a3591aa 0x24cc00d48a9921e 0x229400d48bf917e 0xb6420248a591ee) (w 0x28e620c841d146f 0x28ee2df85bb0895 0xbd22acc5591381 0x16bc2ef49c184e2))) (q (q (w 0x1d563858754947b 0x66a51fc77b05d6 0x6a0cdc19d0022 0xef20cec44b118a) (w 0x20043d148c58676 0x1e8640887a08f47 0x29061ce812702a9 0xe2a3acc70f0eb1)) (q (w 0x16dc2254a4384e2 0x20264058808948b 0x1b12523c70d0e65 0x201439c4a498aca) (w 0x762525c24f0ec6 0xc3c1304a4d8152 0xbac3868756949f 0x22dc130470d8e66)))) (q (q (q (w 0x1e0c21b473392c6 0x265446a8260916f 0x93c383874091ab 0x10dc1ad89ce8e0f) (w 0x1d0608f81d686b7 0x1aa436249cf831a 0x293e18a8a4e94a3 0x1eda529c2131481)) (q (w 0x28942064a559386 0x295e27b853e944b 0xe2a52cc0a91151 0x22ea52dc243048e) (w 0x29760ca8191031a 0x297e0c880a703b9 0x150a52cca591221 0x772530c429085a))) (q (q (w 0x1adc4904a638166 0x1adc4c14a659226 0xc7420b4a6792be 0x29ae51f840c94d3) (w 0x1e52536c18f03ad 0x202c3d647959022 0x29c651d85d894df 0x12fa539c615133d)) (q (w 0x1aa43604a7588ba 0x29e63cc873094ef 0x98253dc61512cd 0x1b1436483730526) (w 0xc8c20d4a7d85b2 0x90c123838294ff 0x15c43658a7d1503 0xe741168419083a)))))) (q (q (q (q (q (w 0x14940d7810e8d97 0x18c05a41af86e2 0x112a53ec4bf0972 0x177c25c842b094e) (w 0x2a161b383829507 0x17740d7c0e7035d 0x1aa543c15d02b6 0x66e25385ad0336)) (q (w 0x2a041388a85149d 0x3a40d5810e949f 0x2a1c0eb852106e2 0x8b420c81271482) (w 0x9c4306410f873a 0x2a0613882fa9483 0x2a1605584bd00d2 0x2a1e1eb83d510fd))) (q (q (w 0x2a2643e83d51211 0x23c2545c2b105f5 0x183a546c86507c6 0x2a22547c429085e) (w 0x2a1c43886cd0d6e 0x71a548c3d5076a 0x292c1c94a939372 0x228446e801a9497)) (q (w 0x298452d801a952b 0x249c459801a94b7 0x21d40b3896c9167 0x2a6615882f6952f) (w 0x2a6e17589e9038d 0x2a762e384010375 0x14fa54fc65f0ce1 0x1a441a74aa189e6)))) (q (q (q (w 0x17f43614aa386d2 0xd241c24aa58bf2 0x11c433b4aa78242 0x2aae38587ea9553) (w 0x21d44c2859d12d9 0x204640887d0955b 0xefa557c461097d 0x103a558c3db0546)) (q (w 0x278c3374ab3947e 0x2ad631e867493c7 0x4a455bc20903ad 0x1f464d887d09573) (w 0x20aa4d8c28f065d 0x10ac25c4abb89be 0x288c2054abd8852 0x2b0614a8476957f))) (q (q (w 0x6a561c4df12cd 0x19a2562c1390266 0xcc25f4ac78bf6 0x102c50383bc9593) (w 0x2b3640186f89597 0x2b3e12780070e6e 0xbb2568c2fd0ce9 0x11cc0234ad38546)) (q (w 0xba43a8840c95ab 0x1bec37c800695af 0x1bee40487e88df3 0xb9a56cc6a10dd1) (w 0x63c45f4adb8eaa 0x2b7e16882ba95bb 0x1d9c570c80b0ea5 0x281e50383be95c7))))) (q (q (q (q (w 0x1db2572c405082d 0x18f4376470f8e1e 0x2b9e3b288068edb 0x209a574c0af03b5) (w 0x137c4ab4aeb89be 0x1fac385877a95db 0x1fae26f885a8e17 0x226a577c4bd1295)) (q (w 0x2b0c4144af189be 0x19403081d89587 0x2bd626f882895e7 0x255a2d9c5b31489) (w 0xba2522c94f15d6 0x115425c49e393c6 0x2bde3f687d695d7 0xa8c3154af98ed2))) (q (q (w 0x18ac57c83be95f7 0x2bf640587d295f3 0x1c241e78767077d 0x1d9e38783ba8e13) (w 0x1f4a57fc6170ce1 0xbf433b47d395c2 0x1e0c401879c95c3 0x1e3e401878e8f3b)) (q (w 0x2c0621b84810f06 0x1762581c21b03ad 0x2cc54a4b058b5e 0xc0c41a4b07815e) (w 0xb941828b0991da 0x2c264d48b089617 0x112a586c63f0dd9 0x150c29f84550aaa)))) (q (q (q (w 0x156c22a8540961f 0x145428b85d89623 0x2c56268891e9627 0x112a58bc45d0981) (w 0xf6c4344b198b5a 0xc401a85429637 0x2c7e28e844a963b 0x2962590c0b30979)) (q (w 0x208252cc911015e 0xce2591c91f09a2 0x156c2254b2584b6 0x117c2a145558aaa) (w 0x2ca610785de964f 0x2b42595c56d0895 0xcec1c54ad18c7a 0x2cbe15188f2965b))) (q (q (w 0x1ad2598c5170895 0x2cce36086c906de 0xcd259ac5ab1631 0x1b2219ac33704aa) (w 0xad417d43378c22 0x2ce605984c0966f 0x210642588410035 0x1bb259dc55d0bc1)) (q (w 0x322388c711100e 0x25406683270092 0x1c5668782967b 0x17f45994783886e) (w 0x2540ec4acd8d82 0x107416c8418967f 0x2d0e17e86789683 0x2d165a082930665))))))) (q (q (q (q (q (q (w 0x2d1e4ae816d10e1 0x2d2604a821903b1 0x17525a5c46d08c9 0x11142e64a25944a) (w 0x19c26045cb8b96 0x2d361a5838a8b9b 0x273a5a7c4f50a7d 0x123c25c4b51842a)) (q (w 0x2d5618d82f696a7 0x70c5abc9c50ba9 0x2d6e08c81c296b3 0x1cb25aec3430709) (w 0x28c40e24b5f9016 0xf5c0f783bd16c3 0x2d9611785de96c7 0x11ee23d847f0f05))) (q (q (w 0x5945ad8a31077d 0x2da62ae853e96cf 0x19a25b5c3e30815 0x1c443d54669895a) (w 0x1eae31f86268e23 0x10625b6c6150ced 0x2d7c3d64b6f843e 0x5dc2bf89b50f5b)) (q (w 0x13ac271878296bf 0x15bc2b4844a96e3 0x2cae2b38b2a8ad3 0x2dce23e81670afd) (w 0x19dc33882dd0cd1 0x1f5c3f687ae96eb 0x14023ebc62d0af6 0x70a5bbc6db0daa)))) (q (q (q (w 0x17fc34f4b7982ca 0x78c41d4b7b8d82 0x9c0244b7d9026 0x150a5bfc0d1019a) (w 0x164c2bf4b8188ba 0x12fc0168a7c9707 0x276e03389da970b 0x28ae2be8a2b0ba9)) (q (w 0x120c38287730f25 0x8440ed4b87800e 0x7625c5c0a31713 0x8440e94b8d8306) (w 0x13344764b8f812a 0x220c0bf88649723 0x18225c9c1ed03f2 0x10625cac26d0c32))) (q (q (w 0x7b44214b9787fa 0x1e2e3c584369733 0x1bb25cdc0a903b9 0x8142058b9d9446) (w 0x148c2ec4b9f87ae 0x2e8e11585e09743 0x12e24e2c9c50385 0xef25d2c4bd005e)) (q (w 0x8b420c4ba787b6 0x2eae0ef85de9753 0x17625d6c329082d 0x8544414baf8aba) (w 0x2ece1d288429763 0x20725dac4ad0bb1 0x2ec44214bb789a2 0x2ee614783889763))))) (q (q (q (q (w 0xe125ddc39b0705 0xa243644bbd81e6 0x18225dfc61d0c12 0x2f0e30e8bc184da) (w 0x10da5d9c54d1765 0x2f163f2878709a6 0x181c304803508c9 0x2f26230860e978f)) (q (w 0xe225e5c6150d81 0x2e644414bcd873e 0x6c56281231733 0xf025e7c8dd1142) (w 0xe7c46c4bd182ee 0x2f560bb857e97a7 0x6a3c4c789086d 0x2b140ed817d0136))) (q (q (w 0x220c432881d02fe 0x7cc0ff82071436 0x14a446e88a103be 0x1e763ce84369143) (w 0x1ec2562c56b0d89 0x272c1e047b18f7e 0x177c28e85e09397 0x2f6622e853c97af)) (q (w 0x19c25edcae70dd5 0x8bc40e4bdd8c2a 0x2140e24bdf91b2 0x2f8e1cf86c497c3) (w 0xd3a501c28b1405 0x10b427e434f848e 0x1ad62fe86b489fb 0x11922f5c2490bd5)))) (q (q (q (w 0x10b428044658852 0xade12282b68a03 0xae215dc2450575 0x10b427d42b9848a) (w 0x13fe21684fe89f7 0x199a24bc42b092d 0x17ec33546678bf6 0x198e2fd86628cd7)) (q (w 0x2a8a332c5fb0cc9 0x101c5844aa3848e 0x2c1e0548b069613 0x2d2a56fc24515bd) (w 0x10b45bb4b4b8852 0x1216211848496ef 0x1202241c4230905 0x8f415344818846))) (q (q (w 0x184e2f88612854f 0xcfa353c5f50d4d 0x17cc326433f847e 0x19262f986488c9b) (w 0x992277c42509dd 0x108422942658476 0x179e12085e688a7 0x2cda54ec07d1539)) (q (w 0x8fc3ad4be5814e 0x10462088a4e8eb7 0x2e1a527c5bd0bb1 0x17040cd4b878846) (w 0x2c3e5308b0e8337 0x2dc223dc42308f5 0x1c0c0034b71884a 0x1c1638280068e07)))))) (q (q (q (q (q (w 0x1a37ec6fd000d 0x1c0400346ff8dfe 0x1c0639b824e800f 0x93a39bc739049d) (w 0x1cf412747398e76 0x93e39f824e8e77 0x10da39ec785086d 0x1fec35c44378f0e)) (q (w 0x1e163fe86b88e7f 0x1c9235cc7ff0d71 0x200438f47259016 0x1c5e3f687168e3f) (w 0x1c82393c7bf0e4d 0x1e0439447218f02 0x1d0e40187428e53 0x1bf23a4c8030e91))) (q (q (w 0x201439b46fd900a 0x1cf6402873c8e6f 0x1ce237fc7f90dfd 0x1f943e147398ff2) (w 0x1e1e3f287de8f03 0x1cea003c7e5000d 0x1f9421b473b8fca 0x1c4e3da8712886f)) (q (w 0x1c0a3c6c7b50f19 0x1ed43c447038f6a 0x1d3e3b9874e8f13 0x1c123b0c7730ec1) (w 0x90c00d47058ee6 0x94e129801a8487 0x6a124c2490035 0x91c00d4245848a)))) (q (q (q (w 0x946128801a848f 0x6a3b9c8ad0035 0x220400d47b59186 0x1f0e468801a8f7f) (w 0x6a3efc8cd0035 0x232400d47e590c6 0x6e40d801a8fdb 0x982006c00d04c1)) (q (w 0x5c13040138026 0x9864578260802f 0x179e2f784270bcd 0x9222f5c5f70bd5) (w 0x107c3b94249885e 0x1ed649b87b48ee7 0x1efa130c93904c1 0x25143e147bf9116))) (q (q (w 0x1f7e4a087de8f87 0x1fb23f2c86d0fc9 0x209400d47ed927a 0x66e257819a8037) (w 0xef23fcc1e116cd 0x5b45d347fb945e 0x4c00682468ffb 0x220c0bb8b5a8fff)) (q (w 0x77c110820f1086 0x200e2c685de9003 0x18aa402c3d50815 0x1eb40e2480b876e) (w 0xcfc381875e9037 0x2206131838890c7 0x7123fdc7fb0e59 0x762456c4b714f2))))) (q (q (q (q (w 0x22be2bf807f02be 0x12e424bc063092d 0x2cac2ec48c3897e 0x19dc16e8ac69193) (w 0x1eb42c048cd8ce2 0x24de1f0870691a3 0x1bb431f8bcb11d9 0x5b42bf8a29100e)) (q (w 0x16f4291886507b6 0x11f446b858d0a3a 0x1bb4519857e958f 0x2d9e1ed859d02da) (w 0x210c2ce811916bd 0x86c11688651106 0x2f2a5d3c1df044e 0x1640da4be78d56))) (q (q (w 0x106a5f4c17f03b2 0x2b1c4644beb87f2 0x112c36a88eb11be 0x1b3447888dd11d2) (w 0x232636b88e30db2 0x1ff419d8b7b0971 0x18fc376880f0e1e 0x23ac23c83db11da)) (q (w 0x145c291858d17ce 0x2b1e2de886511e2 0x2e9c17e840d11b1 0x1dfc2f0867503be) (w 0x18f431f87b311da 0x23845638b670afe 0x21945ec83db02da 0x23ac2c685bd0a2e)))) (q (q (q (w 0x1cac3764ac791e2 0x2cac56385d896f7 0x23a422586d51192 0x1b6446b86cd11ba) (w 0x2dca464c6d711c6 0x8645db4ac78b3a 0xf8c5ef4bb78bc2 0x201c0e286ed010a)) (q (w 0x2dcc3d98a290e6a 0x18fc5db888302ce 0x21942c685e103be 0x1c445b94bb78b82) (w 0x1b8c4328a8d0b3a 0x2f7e5c2860c8e23 0x13f25f6cb9d0819 0x8942ef4bef81e6))) (q (q (w 0x1bec3744bf18b82 0x220c38888d88df7 0x11f44ea88de8e23 0x9fc3ad4bf388f2) (w 0x2fde1ab833e97eb 0x2a525b0cb61077d 0x4c5fcc017001a 0xeb41d3832317f7)) (q (w 0x2ff647484190836 0xe125ffc16716b5 0x2dea600c34d0262 0x7843fc81c50c4a) (w 0xe7c6004c0387b6 0x301e30a8b74980b 0x301446c89a70819 0x28c583881d03ea)))))))) (q (q (q (q (q (q (q (w 0x12f403f8c031106 0x1dfc0b6847d11be 0xf6c31f86ed101e 0x23b431f8b67134f) (w 0x210c4708865180e 0x15742c684a70b82 0x23a42f085df0ae2 0x2ec2583c8f111d6)) (q (w 0x203c39a89a7038a 0x5b41ed863f0dda 0x1704603886511da 0x77c47888e90b1a) (w 0x1fc5f988e1160e 0x23ac23e88df097a 0xcec4e94bb188f2 0x2d8c205813f180b))) (q (q (w 0x2d446c801107ae 0x21945f88227103a 0x1dd429985791806 0x71439789ab0f46) (w 0x77c44181770232 0x15e6421807f11c2 0x19dc31e82fd17d9 0x23b25b1c6150ce2)) (q (w 0xf5c2ce8b63134e 0x86c10788d910ca 0x15142b888430af2 0x2e942268bb10bb2) (w 0x237c47084bd0972 0x23ac23c847d17e6 0x15e658381df11e2 0x2194476863f16cd)))) (q (q (q (w 0x23ac47485c1180e 0x18fc47649a791e2 0xf5c2ce8b6716c6 0xe3c1c8875a9763) (w 0x1604205829f09d6 0x29bc3ba83bf077a 0x1cb44d58177145e 0x219410788011106)) (q (w 0x2e9c46c83d71762 0x2ebc2b888e11086 0x77c2bc89a70bb2 0x1b6447888d7160e) (w 0x23ac33d88e70d9a 0x2a522bcc8c90daa 0x23b2400c135027a 0x1b5c47148c98ce2))) (q (q (w 0x150a2bcc57911cf 0xf3c20d49a788c6 0x11ee276847a960f 0x15f2276ca330af9) (w 0x1adc4704ba78f62 0x2fb63d6857c9763 0xf6c0b684ed0dd5 0x2fce3cc84b689db)) (q (w 0x15e4601cbb111dd 0x1ff4342857c9813 0x26b42054c0b8dd6 0x7dc607c1c3181b) (w 0xe7c441884311b2 0xf6c0b6813b074a 0x3046088838d11ae 0x207410c822f0e21))))) (q (q (q (q (w 0x23ac31f84d10bc2 0x2f6446f8c110dba 0x14fc362886511da 0x23c428b8c091796) (w 0x16ac47185bd0b76 0x23a4225851d0a46 0x27b22ddc5d911ba 0x18c54a47118676)) (q (w 0x302604d81da93db 0x13b2608c49f170d 0xfd45fc44ed8b3a 0x107420c832705b2) (w 0xb641994bf991d2 0x2a52609c41d0832 0x1ba260ac193031e 0x159c2dd4c179012))) (q (q (w 0x16ee46e88e90896 0x1a2c33f8bdb0ff9 0x138429f4bdb8b3a 0x306e35086c49833) (w 0x306a60ec37d0a7d 0x2f6c2768c1f873e 0x3086113886507b6 0x302e2ce816d1815)) (q (w 0x308e0b3859d0af9 0x432612c39d16dd 0x309e0de81b901d2 0x2fea614c1c91105) (w 0x7fc5124bfb91d2 0x1e763ce84ee9857 0x14fa616c2630c11 0x171c2254c2f8252)))) (q (q (q (w 0x1c1c3f145c58b8a 0x1f8e102840a8b8f 0x210a618c63f0dcd 0x3cc28048a19142) (w 0x1922619c5410a7a 0xcb420d4c358fba 0x228610288a0986f 0x19da61cc4590c0d)) (q (w 0x9b41c44c3b865a 0x30fe0c58a94987b 0x3106111832d0839 0x2f3c09c812d1731) (w 0x269e09e89a69733 0x17525e7c7070f9d 0x310e3758a15942a 0xa62622c36917f5))) (q (q (w 0x11bc30442998082 0x1cd40e14c478c1e 0xf546154c498222 0x313623185409897) (w 0xe12505c4711415 0x6bc0ae4c4f81ea 0x176a0aec41902b6 0x116461941af8abe)) (q (w 0x185c46645db8882 0xe0a628c43f0c2f 0x2fb40e14c538696 0x315638387f697db) (w 0x112a62bc6b711dd 0x313262cc5b90b6a 0x80c40e4c5b8272 0x7645cc8843012a)))))) (q (q (q (q (q (w 0x238444181d71436 0x193c5ee4a1b83be 0x238a62fcb9118bb 0xe7c20b4c618db6) (w 0x2ccc29a858a98c7 0x23345e384450952 0x18543038c510ce2 0xd460a85358bd6)) (q (w 0x23a430a86090c0e 0x2e4446e85eb096a 0x318444188e311ca 0xe241b2834e982b) (w 0x4dc13a8c658716 0x305436888e298cf 0x133460388ec982b 0x15842a04c6991d2))) (q (q (w 0xe342074c6b88b2 0x30543688c6898db 0x305647188e518c2 0x112a637c6510ce1) (w 0x155c2254c718c3e 0x186c3034c738ac2 0x30e630d8c3898eb 0x2f1a63bc13d1899)) (q (w 0x31b263cc60708da 0x15ac2254c6d8efe 0xec420e456b8ae6 0x31f62918b3298f7) (w 0x2cca63fc6151796 0x2cca640c4410c3e 0xec43644c838c36 0x18242788c1c990b)))) (q (q (q (w 0x32045998bc70d92 0xf5c2054c1d8c2a 0x15043018388990f 0x237460e8b909913) (w 0x30fa60ec4b511d2 0x169c29a8865030e 0x23c447488dd0baa 0x30fe1eb840c8a6b)) (q (w 0xc8c3618c450709 0x1dfc61f88d9073e 0x235c17e85350f82 0x7b45e186df0cee) (w 0x159423185391086 0x12d430a8c790c0e 0x17ac60e854511e2 0x238c4728b9111ba))) (q (q (w 0x182a29acc61182a 0x14d260ac54106fa 0x1b0a29ac8e30da2 0x1d1a60ec6b10732) (w 0x30543644c458e06 0x2384639861b08b2 0x31a42d985b70d6e 0x237463085eb0a6a)) (q (w 0x239447188ef11d2 0x16ce03f80ca8a6b 0x16ea2dbc5d90a69 0x16dc2d585ad1906) (w 0x2c14474853511c6 0x2ec22dbc8e30a6a 0x14d42db8c158aba 0xa3c33b453591de))))) (q (q (q (q (w 0x19c43298bfb0b6f 0x31a61a4838a98c3 0x1ad2645c3990d89 0x2efc5fd4c8d86e6) (w 0x19c43178653177f 0x18545e58b330d66 0x323e4728b9111d2 0x323e6478c5f11c9)) (q (w 0x1874648c3a30d91 0x3256020815a9927 0x325e22084450b75 0x2eba64cc58d0bb1) (w 0x28b42be4c9b894e 0x220c0b38bdb077e 0x20742e0821910ca 0x23bc29a84d1175e))) (q (q (w 0xa6c61088d907ae 0x326436e863b11ae 0x178447888ef0bfe 0x2ed464d861511da) (w 0x15dc619846f0b76 0x325c4748b330a6a 0x30866478c5711c2 0x2384538c5db14e1)) (q (w 0x323c6108c571937 0x14d42bb88e911ba 0x315e30a8b909843 0x323e33182dd0ced) (w 0x323c64ec6711721 0x11143598c9317f6 0x315c4748b330d82 0x2392647cc2111ca)))) (q (q (q (w 0x19745df4c9f98ae 0x23742f58c9d1722 0x1b0435888e51842 0x2eba5c8cc8f193e) (w 0x23b435b88e1176e 0x320c59985bb0c2a 0x308447588ef11d2 0x23c45c88c970a6a)) (q (w 0x23a435b8c9a9667 0x14d446e857711de 0x11ea599cb331722 0x18041c4447b89ce) (w 0x14e41a083849723 0xf5c1cc860711ae 0xcac5fd85eb144a 0x19dc192865105fa))) (q (q (w 0x23a463985450ce2 0x30ec46c820511ba 0x23b440e85651086 0x28925dbc4cd099e) (w 0x315c5db4bbf87ae 0x14d42c986b711c2 0x2e4229acb3311de 0x317c4784b918d7e)) (q (w 0x19844644bb78a6a 0x30745e18bfb099a 0x2ccc47488dd18e6 0x14d662b853511e2) (w 0x315c59984b518f1 0x14d45db88dd0bd6 0x239446e8bb70bd6 0x14d64778b33182a))))))) (q (q (q (q (q (q (w 0x1baa464c6ad1915 0x11c44df4abf957e 0x186c36049bf88da 0x2ede29b83849667) (w 0x1ab43e08c6d0d85 0xcac1028bfb0baa 0x19dc46c82fd064a 0x133c476881d1876)) (q (w 0x19e2610c535099a 0x210a61dc65f064a 0x164c2a285651842 0xf5c5b14c2198ae) (w 0x2364421820516c7 0x235c361839f074a 0x164c29a86d90d1a 0x315c26688ed18f2))) (q (q (w 0x12d447288f11842 0x1b3429a4c2191ba 0x1b6446b4c219842 0x23641028abf07ae) (w 0xe341d2839f1086 0x14d436086c90d42 0x317e4788c570b26 0x317c3548c570d81)) (q (w 0x239c47285351842 0x186c2bc48e78a6a 0x105a610c53511ce 0x2a3455f4c5787d2) (w 0x77c112822f11b2 0x23c4268881d0bc2 0x1b241c686c10d42 0x239c2bc856d1842)))) (q (q (q (w 0x31846284a8d8a6a 0x187c36086c90d5a 0x15e42b68a8d11da 0x15b464c88e70a6a) (w 0x2a3647385350af2 0x15b454686a91665 0x14d629a88e70af2 0x1174473c4890971)) (q (w 0x1adc4708c73151b 0x237c47788e911ba 0xf6c6054b338a6a 0x28c10581d89817) (w 0x5b444188651843 0x2a5262fc15f02ee 0x9d45c0838501f2 0x11744ff860f1002))) (q (q (w 0x237c46e89ff8bd6 0x23a446e8c730a6a 0x23bc5d88b330d7e 0x20745f48bf898c3) (w 0x148444188d910ca 0x8140fc82030a3a 0x2394421857503da 0x11743034be983be)) (q (w 0x28c5cc81da97f3 0x220c50d881d1726 0x220e0ef81ed0406 0x14d446f8bf91761) (w 0x2e4e05181d89437 0x2ccc2f58a1b11dd 0x27fa50dcc6111ba 0x2a342f549ff8d9e))))) (q (q (q (q (w 0x23744748c7317f2 0x220e29488829667 0x183c2f584930971 0x146440086c506fa) (w 0x2f6422e8c330a82 0x23bc46e86b711c2 0x117c4dd85409003 0x2e6628c844a9377)) (q (w 0x120e45b878f0905 0x14d446f85771001 0x124425c478f9436 0x31dc27b8a9518c3) (w 0x1adc4708bd908ba 0x238c477853511be 0x1b223c7ca1b0f1e 0x27b425f4c83874a))) (q (q (w 0x27b622e89d51376 0x11744f680f30a81 0x115461949ed97b2 0x4440e34c8b8882) (w 0x13c409a8b80991f 0x1244016844b152a 0x275425f8471090e 0x117447488dd13da)) (q (w 0x41608280fa9937 0xc2e184830b0e0d 0x1e3a64ec3510eb5 0xbf43374c9f8daa) (w 0x1b0c20b86111943 0x329611184189947 0xf6c46c8865073e 0xf3c36c88d707ae)))) (q (q (q (w 0x1bb426f881d10cb 0x23ac31f87b91012 0xe7c20c4ca791e2 0x1fc0518c289953) (w 0x15fc2988479097a 0x201c39a8a290afa 0x317c43286ed101e 0x1b5c47186d911ae)) (q (w 0x1a9a432c53511be 0x21923fac7890fea 0x30a647688eb0c7e 0xb6414986ad17f5) (w 0x107464286c50832 0x210c46c85650762 0x30a447088831142 0x20740ef853511be))) (q (q (w 0x327c65385d509be 0x23b43c788e511e2 0x12fa441c78f0d9a 0x129c58f48a180fe) (w 0x137c432881c963f 0x238436a88eb0c7e 0x237c2a288ed13da 0x1a9a432c8f10a6a)) (q (w 0x142c3fa48eb98aa 0x124c25e436186c2 0x13e409a853e8a17 0x1bb41b086e691db) (w 0x1e3c43288e486c3 0x27b446f48659106 0x238444185450a6a 0x1aa436288e51766)))))) (q (q (q (q (q (w 0x220c2a2878f10ca 0x220e254867090cb 0x31cc4f6c61513aa 0x14d446f88e911ba) (w 0xf3c0a48bfc9767 0x1a443758575070a 0xe7c36186a10d56 0x1ee44048b6311b2)) (q (w 0x2ff630a88e50baa 0x210c5f4820517a5 0xb745fd484391ca 0x1ab434686711786) (w 0x210c1d286c30cee 0x185436a8c5117fa 0x23c45d986d911ae 0x112a421c8650f1e))) (q (q (w 0x13e429f46178c2e 0x185c54f8bfa91af 0x2f9c64988c90daa 0x2a7e47488dd0c2a) (w 0x210e432878f1086 0x1e3c4218545153d 0x1e3e3c786cd10ca 0x11744ea8497097d)) (q (w 0x210e03381d8892f 0x2332432c3730831 0x11bc46648839106 0x10fc36b86d51186) (w 0x2cc62538b30953f 0x11745fc8c9b0c1d 0x238c5d8853511be 0x2ece472878f0b26)))) (q (q (q (w 0x2eca5e9c61517f1 0x164c47186db0bd6 0x23bc46e88e50f1e 0x164c47186d711e2) (w 0x1e3e472878f11e2 0x27fa471c2751791 0x20045998c730d7e 0x1402400c8e911ba)) (q (w 0x3cc5ec48e58a2a 0x2e02478c45d0a82 0x23824ffc0f701de 0x14d446f878f1002) (w 0x1b22400c8ef0d6e 0x31d2599c61d0766 0xa945674bb388ae 0x2004368878e854b))) (q (q (w 0x1b0a3c7c78f0d9a 0x2caa400c61d0746 0x237447485e117e2 0x14f25e4c78f044a) (w 0x1e3a5f4c45509f2 0x15b42bc4bfb982a 0x17643c78bfb11de 0x75a60ac78f17fb)) (q (w 0x2cac2f04c298262 0x170446e88e918ab 0x238262fc78f182a 0x31d633d86b71916) (w 0x83c22b861b17bd 0x30542e085bb18be 0x2f2429a88df0f1e 0x173c25389d49793))))) (q (q (q (q (w 0x325c5fd85d91792 0x2f7e3c7853511be 0x2ec260aca2d077d 0x160c29e4bdf97be) (w 0x14d446f84550972 0x2ec43c785ad0b76 0x1e3c5ef8bfb0bb2 0x173c2b685d88b07)) (q (w 0x15e421f8bc9192e 0x1b5c3c7858311de 0x14f22bcc58311de 0xe0a2c1c4f508aa) (w 0x282c46145bb8676 0x28ea505c43f08da 0x23bc50d85d918ea 0x2374474853511be))) (q (q (w 0x15e4366878f0af2 0x14d42d78bfc8a6b 0x1b1229ac78f0af2 0x1ac437b45798d62) (w 0x2376291844a8f1f 0x17842ef856d1475 0x206e40d8ac691bf 0x23a622584ad0ce1)) (q (w 0x1b2250dc6150c0d 0x18ec3704bb1875e 0x2f7e17e84169793 0x1b0c5fdc51f0d69) (w 0x169c0fe8c4297fb 0x31d609381da98bf 0x1e2a642c0a303b5 0x5b42be4c8b89a6)))) (q (q (q (w 0xc40798242992f 0x326e13982f881e7 0xd6a5dfc593177d 0x9fc16484a30a1a) (w 0x2892164c1a9034e 0x10321adc3e30b4e 0xf6c3764c9f87aa 0x32ae14d82f6994f)) (q (w 0xba2656cb9d187d 0x5cc3824caf8ea2 0xd74375416f82de 0x30fa658c3dd0816) (w 0x1c0a659c3d7140e 0x112a65ac17102ea 0x176465bc5c10b7a 0x312e2ca8c4a9973))) (q (q (w 0x32ee1e8838f0815 0x32f617f8301049d 0xbe265fc5951455 0x2ac2604cc1813a) (w 0x331628a84fc9987 0xbea58cc51d1631 0x2caa663c2f915be 0x9a43044cc998de)) (q (w 0x333610781d89997 0x10725f7c51517dd 0x1062667c327075a 0x2faa1d3c3f5074e) (w 0x2fc42b44beb8642 0x334e1fa841899a3 0x3a60dc80e90379 0x34414b847516fd))))))))) (q (q (q (q (q (q (q (q (w 0x76c017854099ab 0x336610b841c99af 0x2ac266dc26905e9 0xc8405a4cdd82da) (w 0x337e008800b061e 0x2c32670c1670389 0x2b9e1ed8ab115ce 0x1b02671c26305d5)) (q (w 0x276c2c54c7d98fa 0x205c578889299cb 0x14f4079854099cf 0x33a6189867481e7) (w 0x1502675ca070819 0x3c41234ced91ca 0xbec0328cc699df 0x29b60998a6c99e3))) (q (q (w 0x85c679c4d11059 0x33de1608ace99eb 0xbea67cc2710711 0x2ce267dc2450486) (w 0x214259cc4290856 0xa8c4bf4cfd840a 0x340636a897e99ff 0x340e1ea81fb0819)) (q (w 0x117c59385150a81 0x2b760c98adc9a0b 0x1b7c36d8cff11fd 0x342657183ba9a0f) (w 0x75a3e9c7d30c55 0x4cc4204d0b8266 0x11743074d0d909e 0x34460c981d89a1f)))) (q (q (q (w 0x150a689c4590895 0x169c5734d1599da 0x3466183881e9a2f 0x184435086fb0cdd) (w 0x1c0237dc6c90d8a 0x17e45fc47498e92 0x1d441734d1b8bee 0x34761918c568ea3)) (q (w 0xbb268fc45d0c19 0xbc3074d099a12 0x3e429f4d21805a 0x4dc0988a209a47) (w 0x16ea693c1dd1a4b 0x16ee17383bb04c6 0x33ba694c7590e1e 0x34ae1c48383026e))) (q (q (w 0x34b6466846f097d 0x1822568cad10819 0x98c1734d2f8c2a 0x98c5964d3185fa) (w 0x12f42458b2a965b 0x34d60bf81d89a67 0x3fe0b580ff034d 0x23e40b5c4d1103d)) (q (w 0x278e18289e29a6f 0x245c69cc4cd1221 0x21c04888169a77 0x223404188269a7b) (w 0x133448b4d3d9a7a 0x3506679894e9a7f 0x2a4a6a1c4cd123d 0x34ec48f4d45860a))))) (q (q (q (q (w 0x221c0f888209a77 0x13344494d47922e 0x254a6a5c88d1a93 0x13344af4d4d899a) (w 0x22340b2886e9a9f 0x59443d4d5191f2 0x17526a9c9071136 0xa3c3614d558b4e)) (q (w 0x352e6a5889a9aaf 0x35664b384cd1295 0x221a6adc3051221 0x24826aec9110122) (w 0x1f0a6afc8370636 0x35864c88013001a 0x358e18a830f0ffd 0x240c009800d1149))) (q (q (w 0x91412182f49acb 0x359e1308013001a 0x35a645984cd0fbd 0x207a6a4cd491135) (w 0x5c6b24d6b899e 0x359e00b8d669acb 0x14026b6c4d11119 0x1efa2c3c5870a2e)) (q (w 0x5c44b800d0026 0x134440b4d6f912e 0x35ce00b88a89ae3 0x20846bac4d11221) (w 0x35e626f89169aef 0x246c00680131ae5 0x29c05688a89ae7 0x6340c888a89af7)))) (q (q (q (w 0x35fe26788209afb 0x119201bc461006d 0x35e44104d81988e 0x360e2f4860e9af3) (w 0x247a6c2c5e90c11 0xa2417a4d8789be 0x8446044d89851e 0xfe01f81569b17)) (q (w 0x331a6c6c0f50715 0x33a26c7c2fb055a 0x133c5764ce98cba 0x21ec26f881495db) (w 0x164c2ca887e9b23 0x207c26f88fe9b27 0x6440c688be9b2b 0x137c40f4d9791fe))) (q (q (w 0x25d26cdc9071b33 0x367e4a68d9d899a 0x342a6d0c64f0ce5 0x15542f04da382fa) (w 0x342e0c68d0a9b4b 0x2b405080a70035 0x2c7401a8cec9b4f 0x34e669c891e9b53)) (q (w 0x265a6d5c4cd1069 0x2fcc3d74dad89be 0x296a5f9c57b089a 0x9bc1c54daf8276) (w 0x23c435f8bf89b63 0x36d6279844a9b67 0x296a6dbc6030d81 0x36e609d80950136)))))) (q (q (q (q (q (w 0x33b60178ced134d 0x36ee0c8819514b6 0x7726dec5cb0965 0x37066778dbf8172) (w 0x364c43985a712f1 0x370e267894c9b27 0x26746e2c4df106d 0x345636c8d149b8f)) (q (w 0x1f226e4c6dd0571 0x137c4094dcb8e86 0xf2e1e582fa9b9b 0x18226e7c4d11099) (w 0x361c4104dd18c22 0x374e67989809b0f 0x36ac4134dd5929e 0x36ae6ea8aed95da))) (q (q (w 0x110621f84410b9d 0x177a556cd931559 0xebc20e44418882 0x375e31f88989b27) (w 0x1efa64dcd211935 0x18226ecc09d012e 0x376e36e86d90bd6 0x3776015803105f1)) (q (w 0x377e18c83131add 0x1efa6f0c1df0bc1 0xaea6f1c099013e 0x36246f2c2f900c2) (w 0x379e147828904aa 0x37a6192832b1add 0x105a6f5c04302ad 0x18543394ded87da)))) (q (q (q (w 0x16de31085b69bdf 0x16dc36186f30ce1 0x188433b45b78c42 0x37c618c86768de7) (w 0x2f2a6f9c6211921 0x37d66f98d6f0d62 0x35ba6fbc36b0d85 0x16de30a8c1d0b6e)) (q (w 0x19c433b86ef1aad 0x1bda377c6151ade 0x22726abc6b11bee 0x223c3668df78d6e) (w 0x355c32d8c731bf3 0x37d430a85b70dde 0x22422dbc8971116 0x11f42bf46ef88fa))) (q (q (w 0x994126833e9aaf 0x38438187470ebe 0xba41dd83bf0042 0x1dd44e1876505ce) (w 0xefa3afc2a30812 0x270c3b282e9009e 0x10243af87751beb 0xa8c6fa475f8546)) (q (w 0x37ee15186289beb 0x315a6fec5931121 0x100437b4dff873e 0xe7c1c14e018b8a) (w 0x381601a80f29c07 0x1b22703c2e10ce9 0x36346144e09873e 0x3e41a74d8d8262))))) (q (q (q (q (w 0x90a34ac3690d2a 0x252a705c18f0326 0xe0a706c84d0a9a 0x1a541c24e0f86d2) (w 0x38461cf8be30a7e 0x226a709ca5b1441 0x4d43df4e159ada 0x16b4246858a9c2f)) (q (w 0x25fc2a688589c33 0x21742a689829c37 0x387e266885a9c3b 0x388618783fb082d) (w 0x226a711c06105e9 0x3c41a74e25899a 0x35ba713c3890706 0xbe2714c3f907ea))) (q (q (w 0x15a42f04e239c46 0xca41918d6e9c57 0x389c1e283829c5b 0xa4c14682f89c5f) (w 0x6440c68e129c63 0x34b2719c13b13fa 0xec45d44d2d887e 0x36b66d688329753)) (q (w 0x204a71ac5450d91 0x15d436047eb8fd6 0x110c2fe84490bf2 0x1cf400282649c6f) (w 0x184c3e487cb0e86 0x1062002c5f104fa 0xec61d8873d87d6 0x27d440b82071125)))) (q (q (q (w 0x38e62d885de93eb 0x3f419d86a106ed 0x20240d383bd0dd6 0x3f61ed8725145e) (w 0x177a71dc55b1631 0x10bc2f54e3d8432 0x14de29b8bee8bd7 0x19a22c3c0f70b0d)) (q (w 0x4ec69246698bf6 0x27d64fa8d4697df 0x333a1d3c21f074d 0x10ac58f4ccf8452) (w 0x2cc62168b30963f 0xec2692c0a31bc5 0x5c3ff43b1843e 0x351e0928d8a8fff))) (q (q (w 0x32026c5c13d1b61 0x7845ff4c818886 0x349e4fe8d2697ff 0x319a3cec4250f39) (w 0x17d43fa4c678016 0x120e21184828feb 0x38021adc1ff06b5 0x2459e4db184ba)) (q (w 0x2ec00480bc967b 0x2f613087fe8177 0x2cf23ffc6df1a29 0xf6c5ed4b3d842e) (w 0x26140f3887e97b7 0x35964818d649a2b 0x17526f1c26f18c9 0x105a700c5a70f7a))))))) (q (q (q (q (q (q (w 0x20e271fc39507ee 0xaea720c95b099e 0x390e17a8e2305ae 0x2d9a722c395082d) (w 0x644544e4788fa 0x4c45ae4e49802a 0x392e1b3838496bb 0x39362fc85fb0ce5)) (q (w 0xe22727ce430ce9 0x5f46144e518056 0x4c41a6838a9ca7 0x94272bcd7b1cab) (w 0xd141a68d730556 0x18fc3144e499c92 0x4c13082429cb3 0x39760fc88689cb7))) (q (q (w 0x205a72fc6370bd5 0x2bb46a04e159c2a 0x224c11788169cc3 0x399658f85de9cc7) (w 0x30a25aecb5d002d 0x20aa733c131189e 0x8345cb4e698b2a 0x2f3e5e78612972f)) (q (w 0x389a735c5eb0c0d 0x8346694e6d850e 0x39c602d8b3c9cdf 0x39ce695826f0485) (w 0x39d6098813719f5 0x27ea73bc3730d85 0x2ac3df49fb8142 0x2c45644e798162)))) (q (q (q (w 0x39f667783829cf7 0x39fe36183690709 0xe0a740c3450bd5 0x3a161a28e8384e2) (w 0x183a67dc01719f5 0x4c46274d819b02 0x39cc73a8a63189f 0xce2743cb390166)) (q (w 0x4c40ee4e899786 0x28845f78a609d17 0x1adc4af4e8d801e 0x3a4623e85809d1f) (w 0x18b2749c63d15fd 0x12c44664e9588fa 0x3bc0cc4e978ce2 0x388c01580b69d33))) (q (q (w 0x19a433a4e9b85f2 0x3a7615682f48cd3 0x3a7e6118a330dd5 0x2f8a23ac4750091) (w 0xc8c6ff4ea18aae 0x3bc6e483cc9d47 0x4bc1c24dc98022 0x3a9e2e085549d4b)) (q (w 0x3aa641b84d112b1 0x5c1244eab933a 0x3ab62fb800d0026 0x90a757c3410179) (w 0x9840098eb1802e 0x3ad61878c569d67 0x205275bc5190d69 0x35b440b4eb989a2))))) (q (q (q (q (w 0x3aee3a7878a9adb 0x5860b181610e09 0x35ba0b1c1170e09 0x10741f483e7064e) (w 0xc9c7574ebd8832 0x6141e64ebf8642 0x3b0e01983889d83 0xc41358eaf0709)) (q (w 0x3b1636e85ea84d7 0x1efa763c539027d 0x13143c54ec980be 0x385e6c58e169d97) (w 0x4fa728c02d1ca1 0x1ad2766c55d0ae2 0xbea767c34b0682 0x3bc1c24ed184de))) (q (q (w 0x3b22769c349079a 0xc1c40b4ec98056 0x3b5e09a83849dab 0xe141c4826d1d5d) (w 0xf0e1e184169db3 0x382276dc6b7111d 0xca43794bfd97fa 0x3b7e36a88989dbb)) (q (w 0x2fec3644ee1913a 0x3b9630e8ee38d86 0xa440ae43af875e 0x8b6116841d0bba) (w 0x3ab2773c13b19f1 0x3432774c3990746 0x2102686c5290272 0x2102775c131026e)))) (q (q (q (w 0x3442b8013002e 0x343f64eed90ae 0x3bbe4c480170026 0x3bc600b800d0489) (w 0x5c009800d1165 0xd0c1c14ef392a6 0x3bde0b288729deb 0x1b0a77cc1c513de)) (q (w 0x1f4c4f94efb8c2a 0x90c1c147d38546 0x3419182611dfb 0x1ac405e80170026) (w 0xc8c5d68efb0bfa 0x3477e4bad882e 0x2a9400980bd002e 0xfdc1fd8eff84c2))) (q (q (w 0x17ec3384f01975a 0x59443c46718bf2 0x1b0c37a86789e07 0x3c041948bad0c42) (w 0x2eb635486c28deb 0x25b257cc2a315f1 0x3bda780c94f08fa 0xe7c37a4ef782ee)) (q (w 0x3c1e23e8b5e9e0b 0x1f9445f85951175 0x3c260098017001a 0x4c00b800d117d) (w 0x7f40fc88129e17 0x240078e049e1b 0x5b40bb88609c0b 0x221408c88fa9e1f)))))) (q (q (q (q (q (w 0x7b44164f11908a 0x27a44f74f1383d2 0x4c00d4f1585d2 0x3c2e4be8f0a9e2f) (w 0x358278cc3f70831 0x20c44c4d61802e 0x31e278dc2a31066 0x20c78a4f1d8a72)) (q (w 0x3c8635b894a9e3f 0x170c2ec4f2392b2 0x3c9e04884b69e4b 0x1032794c2170835) (w 0x9f43094f2b860a 0x2ec630e8bb09e5b 0x2a6a797c091129d 0x19442b54f318122))) (q (q (w 0x2a4a799c6c917ba 0x1fda79ac3030106 0xd5c19f86a70ec2 0x1d8610a8a1686af) (w 0x17f62fe85f90d81 0x1fde58589a9123d 0xcc25cecb9d1401 0x18fc6fd4f37851e)) (q (w 0x170449585689e73 0x15a62af896310e2 0x3a7e1f1859d1d3d 0x106a79dce231a55) (w 0x30542bf4f3d8642 0x2316462838a982b 0x3cfe0bb80830389 0x3c7a7a0c21b03b1)))) (q (q (q (w 0x27244f74f1f8546 0x11e423e8a471296 0x3d0e1df8c150ed6 0x19227a2c083111d) (w 0x2fbc0eb4f478fc2 0x3d2e2cf87889e93 0x288249bc3dd126d 0x3d3e0ec8f4d82fe)) (q (w 0x3d4618883170e65 0x3d4e2d1859f0f15 0xe227a5c5a31e95 0x389a7aac2750256) (w 0xa0c5e74f578cf6 0x9927acc66f09b2 0x3d6e17382e90042 0x30827aec0a515e9))) (q (q (w 0x13345804f5f8302 0x13642c985a30b3e 0x10343bb8809161a 0x19fc071879c9603) (w 0x2e0c2bd86eb0a12 0x252c247895d0b26 0x11e44b084d9099a 0x1ddc40487751452)) (q (w 0x1d060be87409707 0x1c047b0c7431eb5 0x3d9608881c29ec7 0x331a6a7cd4f1295) (w 0x2840ec4f67950a 0x322e1858c8a9ed3 0x360254cc0971531 0x305c3bb4f6b9a42))))) (q (q (q (q (w 0x3db60bf8b3e982f 0x30d27b7c5710d89 0x5944384c358e72 0x2b4656886ec9ee3) (w 0x3dce4b38a7b0ced 0x3dd618c83130e65 0x17827bbc63d17b9 0x13344b34cd199a2)) (q (w 0x20a466888709ef3 0x7cc0f781e512be 0x213c495896303be 0x1b6c4ae4f7b83d6) (w 0x57c6668b469efb 0x47c0be81d29eff 0x1bb4312857e9f03 0x2d5614d8b549f07))) (q (q (w 0x32aa7c2c3f90e65 0x32ae0e283bf00fe 0x32aa7c3c3730809 0x3e127c4c7350e1e) (w 0x28c40e44f8587ea 0x252a7c6c3bf1f17 0x1b544b24f8f89a2 0x1e0a7c9cb0d1f23)) (q (w 0x144c06a801f08d2 0x175437584a3009a 0x6a40d381c50386 0x1c9c52387bd100e) (w 0x169c1de876b0eca 0x2572026c3db02ca 0x100439947278dae 0x1d9465543ff87fe)))) (q (q (q (w 0xa456a4cab9356 0xdac1b8815902aa 0x2b563d68b728053 0x1cca7cac595192d) (w 0x5941de4f978cba 0x3e6e30e8bac9f33 0xa927cec5210379 0x36846f342a5853e)) (q (w 0x2f826d0cf97052a 0xfec3994de78e6a 0x1a847bb86e89f2f 0x3d327cfc9671df6) (w 0x20a46108d4702fa 0x8141038871109e 0xc147b94f4d83fe 0x19445ee4fa185fa))) (q (q (w 0x259c53d8f329f47 0x112a799c92b12c6 0x2aa633a8aa9095a 0x12b42578cd50cf1) (w 0x17842ef8b2b0ae2 0xc0c4b388290432 0x24ac4b182fd060a 0x335631f866e8cf3)) (q (w 0x1baa7d2c3a90831 0x16b462a4fa78b26 0x170462a4fa98bbe 0x21c47d5c5df0b83) (w 0x3e5e1fb8f969f5b 0x1c0a7d7c2fd05d5 0x184a7d8c08b0112 0xb1c166866f08d6)))))))) (q (q (q (q (q (q (q (w 0x2aa628e8aa89f67 0x21c47dac20f1f55 0x24ac4b183d51f6f 0x3eee4f482e89f73) (w 0x74c5c7809b1441 0x3ef67c183be83a7 0x1d945148fbf9012 0x3d0a7e0c7750eee)) (q (w 0x3e243d9880f1f06 0x5dc7e08c3f05fa 0x1b5c4b2895d0b26 0x23ec4b583d70daa) (w 0x2f527a1c95f03e6 0xc7c33a4f8388fa 0x259c267863d1052 0x1ddc40484cd0dda))) (q (q (w 0xe641d187329f13 0x10de21b873e9f87 0x2d8a39fcf43111d 0x257c0f98f438b26) (w 0x23ec4b5888f0e4e 0x37d4580862a8e4f 0x1dd440882a30c7e 0x2c061eb8305081a)) (q (w 0x1c9c4b38f919f22 0x23ec4b589611252 0x23844af888f03e6 0x3e8461f47278e7e) (w 0x3e8607283568e7f 0x19d433b865f18e1 0x31c615183ba8cbf 0x257c36b8f4312b9)))) (q (q (q (w 0x32727e2c8fb12d6 0x32761df83bb01c2 0x74c0bf8d471441 0x20a41d281271802) (w 0x8141038871109e 0x3f140e9c1df03fe 0x3e4a7e2c72712be 0x1cca7c9c7771012)) (q (w 0x369c13382f70556 0x3a146008f3b1ce6 0x30fc1c682fd061a 0xf5c4958f930816) (w 0x164c7e2896711f6 0x257c39386d712ba 0x3e444704e7392d6 0x23ec4b089291ce6))) (q (q (w 0x3f144b3896b12be 0x74e4af872703a6 0x1c9e3bb88091f3d 0xbf4189840d1f86) (w 0x19b447d896b07ae 0x39ce33688e11ee6 0x27044af831115e9 0x259c4708fc3055a)) (q (w 0x4444da49c19ce6 0x1fc14d8a809f23 0xcec50983bb1f27 0x9c467c83830222) (w 0xf5c20687750eca 0x28827e2c8fb12d6 0x389c7118ef51bba 0x3f1417e827119f2))))) (q (q (q (q (w 0x270647081d31382 0x82c18880790199 0x302c41488710142 0x1d94514880909be) (w 0x3f0c20587750eee 0x25a447d83d7071a 0x3f164b5895f03a6 0x252c59084931d0d)) (q (w 0x23ec1eb840d1f12 0x257c36d895d0b26 0x9c479d4b2192d6 0x25747e28b2105fa) (w 0x24ac4e0888f0db6 0x2706739896711c2 0x1a94308830b0cdd 0x1ba426c8a0d0f16))) (q (q (w 0x202455585a30b3e 0x213c3bb877b173e 0x24a41c683a50816 0x23ec1eb88b512c2) (w 0x184450645a392d2 0x10343bd8aab0cde 0x17ac47088fb07ae 0x27044b2863f03a6)) (q (w 0x2c86739896712d6 0xe0c7118ddd19dd 0x168c5cfc27119f2 0x17ac470895f1256) (w 0x27044b2863f03a6 0x259c59082fd12d6 0x16345b145a39ce6 0x57c0b288710372)))) (q (q (q (w 0x20a411b8083038a 0x3f0c19282d905b6 0x26ac44785a3074a 0xf5c17e840d0eea) (w 0x3e7c48988fb12d6 0xbf420687771012 0x244c47d896b07ae 0x2e1a4e0cf7312ce)) (q (w 0x22c04480dd09a6 0x26d45ea84cd077a 0x26ac2c9817713de 0x10343ba8a290eca) (w 0x188c7be83d7060a 0x22d447d895f12d6 0x223c48985a31382 0x2c8604188289383))) (q (q (w 0x270c17e832513e6 0x3f0c20587751ee6 0x23ec4b583d7071a 0x1c9c2064ddd92ce) (w 0xbf47b9472787ae 0x25ac6ee87271ce7 0x2c042d188fb12ca 0x24a444789c112ca)) (q (w 0x25ac4af88fb12c2 0x12f2393c9130b46 0x2e0c41489c18146 0x133426984df1296) (w 0x2d8c4b38305081a 0xf5c36d895d0b26 0x23ec4b585a312be 0x29ec61682e69707)))))) (q (q (q (q (q (w 0xf5c20687751386 0x74c2f5896b1ce6 0x23ec5c189650546 0x2e0c4b28b010b46) (w 0x258449485a30e4e 0x244c4b5895f11f6 0x1c9e1d28f328b47 0x17ac53d8c790d91)) (q (w 0x13341d2892b0e4e 0x223c4278f4d1296 0x74c2d181f3040a 0xefa0e9c95f1226) (w 0x5dc4f785a39f26 0x26d438883bc8e4f 0x10343ba89ab0eca 0x368433a471182ee))) (q (q (w 0x30725c1c3991eea 0x2e7c4b38f7514f6 0x74c4b38b831256 0x36867a88af49707) (w 0x3d746c04ddd9d0a 0xbe436685eb1a42 0x36861cc82711b42 0xcc2328a8519dd)) (q (w 0x37742f58c470c1e 0x9c467c8b9f0706 0x23845c186cf1b42 0x2e0e0e9895f1256) (w 0x74a5e0c2951781 0x171c3264da18d9e 0x17ac33d86b88b8f 0x8407086090e0a)))) (q (q (q (w 0xb9c1df83bb04c6 0x1dd44e187651bea 0x1936151840d15ae 0x37bc32e86f30e65) (w 0x22d4494864d05fa 0x259430a8c1d11f6 0x39ce32e8bdc9bbb 0x1b342f58bc30e66)) (q (w 0x317630a8c1d18ba 0x1334438816d0901 0x19bc1ff862d0c82 0x1e14308861d0d12) (w 0x1c0c37f87910c9a 0xefc1dd802101c2 0x20446fa8aab05ce 0x1dd43bd89c30eca))) (q (q (w 0x24a41e7840d15ae 0x25941518305116a 0x1d942dd43ff91f6 0xc1420687751386) (w 0x3f0c47d89650546 0x12a403f8aee8b77 0x18f433389e3099a 0x184430d85c50dee)) (q (w 0x2f0c3998c1d0d62 0xf5443886cd0bd6 0xa8c49589630b76 0x31744b383ff12ca) (w 0x12022ddc8fb12be 0x1a24049862d02ee 0x1bfc3c287150f22 0x190426684df0e06))))) (q (q (q (q (w 0xeec337802101c2 0x37d455582e7077e 0x18444e187651022 0x2b5c32687750ef6) (w 0x24e1518305081a 0x87424580e91441 0x171403e88290966 0x31e42ba844b09be)) (q (w 0x1b0c36486af08da 0x270c3ba840f071a 0x181c131827505ce 0x257c49589630c12) (w 0x3a662e8967060a 0x1fc0518f15111d 0x137c4a58829097e 0x389c4ae8603099a))) (q (q (w 0x186c6d886bd0da2 0xc144af892b01d2 0x1b3412d8c5d12ce 0x3d6420740e991f6) (w 0x12064e187750fce 0x19bc3f88c6d1c4d 0xb9c13186090c22 0x17ac074863d0902)) (q (w 0xf541e888710d9a 0x16ec12d82bd0126 0x36844b282a307fe 0x2e0c62e8967060a) (w 0x23ec45a89611252 0x24e0e9891312be 0x76c6a3805f1441 0x20a40938e53143a)))) (q (q (q (w 0x21c4102884f040e 0x7cc44781df03fe 0x15cc36440e992be 0x24a0e9c3a50c36) (w 0xe0a049c91301d2 0x2e7a074c36706d6 0xffe20582fd071a 0xe2a240c3d7187e)) (q (w 0x2d2441445738d32 0x75c56b8bef0606 0x223c7bf820f00fe 0x1b5c4ae8b4702ee) (w 0x244c47d83d70126 0x2f9451045bb82be 0x223c1078e5318ce 0x2574605872710e2))) (q (q (w 0x1d9451488090db6 0x12043ba87771356 0x24ac36a896904e2 0x23ec4b583d70126) (w 0x2444f746419226 0x3f0c3298bdc8ccf 0x258c30a8cc90d92 0x3eaa37fc0931256)) (q (w 0x1c9e4148715844a 0x1e4649589631e7e 0x21c43c88fb5111d 0x258c36d895d1816) (w 0x202451487651256 0x26ac36a89690eee 0x24c1828c3f0eea 0x190447086ff12ce))))))) (q (q (q (q (q (q (w 0x190647d891312d6 0x1ba47ba863f12cd 0x37438883570732 0x165c4da83bd05fa) (w 0x26ac3b28cab1012 0xf5c3ba87771f82 0x24ac24088fb02ee 0x259448988fb12d6)) (q (w 0x3d2237fc67b0c82 0x2d1c7bf820f014e 0x3eda577c8fb02be 0x24ac4b18fc10b3a) (w 0x223c577848107ae 0x24c49586e10dfe 0x259448988fb12d6 0x1db237fc95d0c82))) (q (q (w 0x1e4443886750b3a 0xc14523880712ce 0x32cc3b5876505fa 0x1db61eb8177077e) (w 0x19e465985bb0dc1 0x2384151876d111e 0x244c47d895d0dfe 0x19044b2896b0126)) (q (w 0x19bc18687268b77 0x28343088a7b0c7e 0x24ac4b1877b1556 0x2594489896b0126) (w 0x19042dd86d70bd6 0x24ac0b288710902 0x238448988fb12d6 0x1d942d181c48dff)))) (q (q (q (w 0x12022d1c8fb1356 0x24ac37f85a30eea 0x244c47d896b07ae 0x328417c45a391c2) (w 0x184453d80b30c7e 0x9c46338a0d1b02 0x25944b5877b1556 0x223c24086410bd6)) (q (w 0x24ac47086d70b46 0x16ec48988fb12d6 0x37bc17e864c8903 0x3ce431e896714f6) (w 0xeec34086890dd2 0x1ddc3b288111012 0xf5c45a89290eea 0x1cfc4b288fb0546))) (q (q (w 0x244c47d896b12d2 0x16ec24086d70c82 0x31922d1c6cf0903 0x1fc0888cc70022) (w 0x2a022ddc9ef136a 0xefc6c0829b0166 0x223c7dc8aef18ce 0x1b342f582710b76)) (q (w 0x23ec3b289ab1226 0x24c240895d0d9e 0x1e4454883be8b77 0xa8c3b289ab02ee) (w 0xefc03f8f7e8c83 0x223c33c8fb913e6 0x25743b289c30c82 0x244c2dd88e10546))))) (q (q (q (q (w 0x1204367896511f6 0x16ee24086d10126 0xffe49583ff0819 0xe3431e878f1c4d) (w 0x1bda320c40f0cde 0xbf45cf8e430d7a 0x28343088a7b0c82 0xf5443885c304e2)) (q (w 0x244c49583ff079e 0x17ac47d87e70126 0x1dd42d184810d9a 0x37744b343ff8b76) (w 0x12ca320c40d060a 0x1ac4225873300fa 0x24ac4b186f70d5e 0x18f44a58bb30b86))) (q (q (w 0x37ec5e1847908fa 0xf0434586890b02 0x1cb45178a6f15fa 0x21c4447879102ee) (w 0x19041e783d51f72 0x24c48989690bd6 0x2384151848112ba 0x168c4b288fb07fe)) (q (w 0x120436685bb0eea 0x2bea03ec4810da2 0x99c71343ff88fa 0x168e59585dc8903) (w 0xefa2ddc22b0bbd 0x190615189f315c6 0x1d8442781f71f59 0x223c0ef892b12c6)))) (q (q (q (w 0x1f404989131ef6 0x95c014838080fb 0x2d5c79f402986ce 0x3cf439940938b26) (w 0x1f41ca839b1f0a 0x10741938f848703 0xe0603e83810832 0xe6c3998f971e79)) (q (w 0x3e5a326c07d072a 0x193420c841d064e 0x1adc3e1464d80fa 0x1a2626f899e8cf3) (w 0xbb237fc4d30fe9 0x2a6a393c1c713d2 0x26b40e2473f8106 0x1e3e17c85348edb))) (q (q (w 0x28ac2ea85311389 0x14ac2968bec8f23 0x33e429a47918f22 0x27160418a1291c3) (w 0x21ba548c4cd1339 0x13344cb4ae387c6 0x1bca57dc95515df 0x151462f46f38656)) (q (w 0xb646f74b838d42 0x1adc43e4c5d85c2 0x31b605882fa98bf 0x308a4e2c3031389) (w 0x1adc4ce4ca194de 0x256426788369957 0x2d660b38b589b43 0x3b3a6eec61d0c19)))))) (q (q (q (q (q (w 0x164c6e14df58a46 0x11c42ba4dc38baa 0x1b14361851d1d0b 0x3cce77d89749d0f) (w 0xaa479dc31105ed 0x267c266895a9e93 0x387e70f884c9e9b 0x3bec364851f1d9d)) (q (w 0x4fc1c44f518c2a 0x3d7604881c69eb3 0x99c17c4f738232 0x4c7784f75862e) (w 0xeac3624ef184c2 0x59c3c84f7f8d62 0x128e2518b869f13 0x1c6a385c70b0cdd))) (q (q (w 0x2d6208ec11d0dfa 0x134c3c1471b8b2a 0x35864c88d6096b3 0x3e4e181808715ad) (w 0x25d27cfc3051ab9 0x20aa7dac99f0b26 0x227a7dbc8390b26 0xf8c4cf4dfd9bfa)) (q (w 0x59c4ba4fb990f6 0x2b546704fc190f6 0x16942d0878a95ab 0x169630a86c88b43) (w 0x1e427e1c73519c1 0x3e24433479182ee 0x20ac7db87909f8b 0x25340b6886e9f8f)))) (q (q (q (w 0x3f2e1368e269f93 0x103c131838d0711 0x10a43034fcd85d6 0x2dc42994fcf885e) (w 0x25dc7c4887c9fa3 0x21f27e9c6b71f13 0xda7eac9770b2a 0xf4095809f04ea)) (q (w 0x27e03c81b8806f 0x2bb27ebc4cf0035 0x53c0684fd9896a 0x3400b8f16829f) (w 0x3f6e16b8dee9e2f 0x27a7eec6af0d89 0x164c3c8409f8802 0x16d408481b48803))) (q (q (w 0x3f7e1818f1e8b6b 0x3bf27cdcf9b1f95 0xa2c1c44efd848e 0x3f8617e8b6c8517) (w 0xbb264ac3a11929 0x3a927f1c23d0476 0x3d4a7f2c397068a 0x11f41534fe7898e)) (q (w 0x7fc10388149fd3 0x2a4654889589fd7 0x15f27f6c4cd120d 0x1b1223dc57f08f6) (w 0x35ba7f7c3ab0d5a 0x255a7f8c3f107de 0x1cca7f9c9550c7e 0x5c3f24ff587de))))) (q (q (q (q (w 0x23e27fbc013001a 0x317c4384ff99fda 0x2e3e0bf8b8e98bf 0x4c00680170fbd) (w 0x262c49f89d09ff7 0x164c4b949d19196 0xb7c0da4ffd9336 0x13344ac4fff8806)) (q (w 0x400e3568efaa003 0x2f72802c4cd1165 0xa2c0ad465b8cb6 0x401e35686c28517) (w 0x1b0a804c6b71225 0x79c434500b8d26 0x2f461518bd0a01b 0x1c6a807c59510d1))) (q (q (w 0x34fc48f501183ce 0x19ce1708672a027 0x3bc280ac1891151 0x5940e2501785a2) (w 0x3f0e7e187b2a033 0x241444c8f3f1065 0x223479f8826a037 0x2440f38ef8a03b)) (q (w 0x23f44a6889110e6 0x79c0f88814a03f 0x3b5676a889aa043 0x1d6439a82eb038a) (w 0x407e670901ea047 0x265a68acd15113d 0x227a812c9070546 0x3bca813c90b13de)))) (q (q (q (w 0x5c00680131fae 0x3f0e7e18ac69faf 0x40a612b825b0665 0x3cc2815c3691df5) (w 0x255444c887903ce 0x23e40488884a05b 0x34261518d08a05f 0x209a68ccd19120d)) (q (w 0x2de2818c957060e 0x407c433503383ce 0x134441c501f9df2 0x353e6a78966a06b) (w 0x59417589e90391 0x59440a50378122 0x40e66a98307103e 0x23ea81dcf311125))) (q (q (w 0x406c4b94f719ee2 0x40f61f48f3ca037 0x40ca7e2c7911f89 0x7c4049503f8222) (w 0x216c102891e8127 0x7cc0f68846a083 0x7cc102883ca087 0x411e35b8dc6a08b)) (q (w 0x5c009800d1175 0x7b40f3883aa093 0x20f40fc8860a097 0xcb4119504da096) (w 0x3fea827c419082e 0x88c5764ffb931a 0x41264b89048a0a3 0xef2829c3990af1)))))))))) (q (q (q (q (q (w 0x20a25a3c8fb168e 0x3c5a82ac84f0406 0x80c40a50579062 0x207a786cf0d1076) (w 0x256a82cc1c70106 0x204a82dc86f0b4e 0x41760bb8f3f16b6 0x416282fc083038d)) (q (w 0x4166294905d1e22 0x21ea82ec6151c11 0x3ed2830c99f0b4e 0x25aa7dacfb709be) (w 0x3fea831c85f0a9a 0x417a832c321065a 0x20c409505f8232 0x88c6c9506796b6))) (q (q (w 0x88c20e5069864e 0xa4c6298bfca0d7 0x41b61cd8257050e 0x21fc4ad809119c1) (w 0x7c4101883ca0df 0x205c0f68812a0e3 0xe6c5135073a0e2 0x41d62668ef2944f)) (q (w 0x133483bcff312b5 0x7e443d50798cde 0x3a4713507b90b6 0x41fe5868904a0fb) (w 0x42064ad8ff30dd9 0x3f41c2872d1ec9 0x3a4c2ba40fd82ca 0x1b24350851f0dce)))) (q (q (q (w 0x355a749c6151df6 0x4323d6c1c50f5a 0x14960d981b90a4a 0x2d5e2c98b571369) (w 0x420e190832315d9 0x421635b86d71139 0x3824843c6b30ae9 0x314477d861517fa)) (q (w 0x2f2844c6d70db6 0xc8420a508b954a 0xfe41fa8d60882b 0x1b5c82382230832) (w 0x1b5c62f508d8d6e 0x14a42e89089211a 0x3ce2846c5a70282 0x1b6c3e389990bce))) (q (q (w 0x250c467899d02de 0xe7c84647c79212 0x423e1118b40a11b 0x1adc84486d70f8d) (w 0x71c045839f0a52 0x5042e8811916b6 0x1edc40887c10e6a 0x1f1e842908d0baa)) (q (w 0x41340f68e291951 0x1f1e0a087c703be 0x421635b86d71341 0x31e470447c78f8e) (w 0x1854846c68d2113 0xe7c49789771e66 0x1cd47b950918cda 0x1e442ea88f90f82))))) (q (q (q (q (w 0x3672849c1ed0b26 0x14a4849894d2122 0x15d470450918d6e 0x3ccc30a8a9f0d56) (w 0x3cce336839f12ee 0x31043e0873520b1 0x3ccc2c98fc50baa 0xe7c35b85290ba2)) (q (w 0xfe41fa90489e67 0x88c26f8fb6a127 0x2ab44ba90931952 0x241a84ac5d10b26) (w 0x32a284bc9750f22 0x3f1c43982232126 0x41fa7e3c7912066 0x32a41e789090daa))) (q (q (w 0x23f440f8fc50446 0x71c04190971f8e 0x1f043dc87351012 0x424479990950baa) (w 0x1f1c35b81190282 0x34c46314fc783da 0xefc19d83cf0706 0x28bc3aa82a317a2)) (q (w 0x1b5439687311ffa 0x26843c889b502ee 0xe7c7e3890b12f2 0x4640f687c70d6e) (w 0x23e45ab894c8f8f 0x15d422b8b8496af 0x38241b486b30706 0x3bec30a8c4117fa)))) (q (q (q (w 0x1b5c5fe4d31873e 0x3f1e1cd82570c42 0x2b96193906915c9 0x95412b8fc715da) (w 0xac5574fc78736 0xe0c078813f2067 0x5047e3826d0712 0x1b8c3e3839b0a52)) (q (w 0x27847db4fc78a9a 0x20aa4f0c6e30b26 0x1cd40e390590106 0x5044f085d50f82) (w 0x2b9408c854d03da 0xe6c7e390911e66 0x1b8c3e3825704aa 0x27862a681ed0282))) (q (w 0x317c572c3fd1949 0x1b344bb90470e36 0x14a40f6839f0dea 0x1b4435b81190a9a) (w 0x3e3c54d0f8e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,472924145463132199),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(20,57128534193849857373028496),(27,113809722318983),(31,65289410570967669760229511),(38,20771215915279992755492794126762762269),(62,117660630597718),(73,309514329630174494103362068497),(79,76472675437228434505547921),(93,927837191354318991),(94,1026919683100868776),(116,12685058214),(121,7969961822627082592394),(126,31240590312500690952978364753428865053),(127,703177750965524787600633831443),(130,64383048328715367900954771),(135,1013416029702004872),(142,212945635287595744712930181126),(167,55919313131750608111542412),(174,66801121396443998319747208),(176,123615100178952994481725446),(177,1012654900665982928595003260938),(181,837748703112060986),(183,123615100291544634567647238),(205,557139818393957665187208216715),(206,64080595611984007657504902),(215,1013430876867133593),(233,1646745),(278,8302007716804031750297),(289,873790146729820294),(290,873792345753075846),(291,873796743799586950),(292,124804368777350),(295,14905419600110310195234),(296,873793445264703622),(297,873797843311214726),(304,107214464712872),(306,161630893957126),(309,8412557571908487667847),(325,7969822195093433688214),(332,70124486732194071539032209),(338,17780452848009533727295386665674227718),(339,10994736881380184383498),(347,837765199746654346),(348,1053937981860438154),(349,1053944578930204810),(356,25942769225122153478127861994331950864809295323162),(389,123616834470152191827386402),(410,1080969475564880016),(411,14497022057),(415,1378164161628233746),(423,1089973376486105234),(427,526983834202693650),(429,4612122915974116933661),(432,63140865383266934065693321275441217602),(448,7896044221049846505558),(467,106115020071065),(471,1135040159957811369),(472,106115422724249),(481,7121285486749288890539),(485,842269348727054478),(511,109411771653779054783848495),(512,37782510941182860168790047),(520,1026926830597578927),(522,7121289990348513476753),(539,34458075595187425932542018),(544,9298172442926029996188),(553,1468216364308684806),(562,963883583378350214),(570,1049431082355728518),(573,57491443542417847953778846112267059206),(576,8929061902373264679081),(577,262473514573395310948597170186),(578,12175328519691929477130),(587,1053962174002225356),(593,262466865149147846887761592326),(630,4612208486017445355549),(631,12470512451469814947858),(637,1089990970954121427),(638,981902380739747986),(639,1089988771796639890),(640,1089990970819895442),(645,129206508961931),(658,465519862336850895076083253388),(666,1425454),(667,119861331779735),(682,8412728726839155589314),(684,8412692696941886718105),(692,8302030247994227081244),(693,1026940025743884441),(697,133605897846934),(700,139102717935797),(705,8966104026902922125513),(707,133055739748507),(720,123314123386407213708361757),(721,8412728728487684751520),(722,16175005880),(729,792713258406576143),(730,66196547657538609962229900),(731,1139543208419901470),(733,123709823328401),(736,8412728729036769198237),(738,9335079443521531822237),(739,2515296122368525333366585419956258),(741,1135030266232520860),(742,932353984919879819),(749,1089990971088363721),(755,23757471843),(757,16242262243),(766,1876184),(777,197919140020264),(779,76171219020332837369381058),(800,32340979549718945017839630),(804,13429734148749316948012),(805,13429788191944845393964),(806,9335016373882610393174),(813,16980517069),(815,8892357580804297457837),(817,1135039063399416012),(818,1135039063399415980),(819,86441553765684210439553055),(820,9298244509317503254700),(821,1135039063399170220),(824,1974501),(825,1085495066230128813),(828,1089951383434608727),(836,1135039055814991889),(842,134704335896755),(851,1675403390463148084),(858,1135041812513849524),(860,27381350486),(869,15101075609),(887,8043492043707663343646),(889,16174620817),(890,139104395731128),(892,14351864145614343323654),(893,65288783224021183625658416),(894,14499438098204019736582),(895,289712427748039057264408543284),(896,14315123789751604543522),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,1878104952422088730),(901,1445717610041507888),(902,1292559484488826894),(903,3547451),(904,455589439917763151975300726815),(905,3318029),(906,1026944423119003793),(907,3481873),(908,10219946622982417875010),(909,29319808829410534100279318),(911,3449113),(912,3547417),(914,3416349),(915,14206428078128464511811598),(916,3547421),(917,3121439),(921,963869287847886934),(922,3547423),(923,14499591230488700059682),(924,14647165183078376472610),(925,14794739135668052885538),(926,869297544769044637),(927,14508844000472858901004305),(928,720663362091032723),(929,3186983),(932,11031603344631304355874),(935,3350827),(936,1445681871819456550),(938,3481903),(940,3547439),(941,34458075442046894512341010),(943,18943669321190374361728578988364128290),(944,15100797081),(946,3383611),(947,1950091627960090666),(950,1445673074652561422),(953,80273610948675),(959,3547457),(960,3285347),(961,2028448957264014187361744988487686),(962,27112915030),(963,3285357),(964,14942313105852063088706),(965,15052993570294320398402),(966,3318087),(967,96768164479022),(968,29319845736439718850330655),(970,3383631),(972,3481935),(974,282280555275775397087943393298),(976,3383639),(977,3449175),(981,13356005721448725102666),(982,264946977058585738679398121486),(984,3514715),(986,80273610948709),(990,3514721),(991,711649014735487006),(993,1089951383434608754),(995,3914965617980100585122795293499417),(1000,2974017),(1001,32644945066125572801159182),(1003,32342381650910976496189482),(1007,1080944184179867760),(1009,11806353092076122865689),(1010,702641815480746012),(1013,1080947483117101080),(1014,1053922586415644778),(1018,35365286459720864111280180),(1019,8855301942176215605295),(1020,26296350451642499535708185),(1021,1292566082363998234),(1022,11585118278274758623261),(1023,968382784086392978),(1024,1999017),(1025,15100805213),(1026,11806208973589243494429),(1028,3416445),(1029,109411771653769707727052827),(1032,3383659),(1037,2535566147130843000300927109513230),(1056,684627416971264024),(1057,914318695957905547),(1073,282270278151781429998077952006),(1074,1103488023927365792),(1088,12349259815),(1089,1135039612953886923),(1104,13893156879),(1106,837749804301860922),(1108,864771402066083904),(1110,23879015370781403396653070),(1111,104577987070891935062900751),(1113,927821796849270862),(1115,14315123807345938333762),(1117,981864992377716826),(1119,1008886590141939808),(1121,1053962173465329862),(1122,11585302958295141015578),(1124,16309223605),(1126,1135039612953886924),(1128,1292583126337929242),(1130,1135006073687965820),(1131,1094493471136465043),(1134,9039931538342447481026),(1135,1139536065151385760),(1136,12349259822),(1137,15168299143),(1138,1089990971155439762),(1139,129206509478086),(1140,72846340947973834312057026),(1141,289712427268365146958739079202),(1142,133605160050835),(1144,118761685901459),(1179,123617277192009961460531234),(1233,1094495120471548102),(1234,8264925050529462878257),(1235,14430126215),(1236,864786795631353905),(1237,3383583),(1238,2629919),(1239,113813010866315),(1240,7084382987553988771984),(1241,1292568831210160160),(1242,10551947470165694996502),(1243,113813010899089),(1244,1292568830941724704),(1245,118761685901447),(1246,8264979067335235330075),(1247,133606435135689),(1248,113813010768017),(1249,3383599),(1250,19647258389713345988182033),(1251,1589788262728384526),(1252,13893189647),(1253,1589803107410591770),(1254,1080950781651984414),(1255,842261101920067731),(1256,594245071879327059109264850984),(1257,11946606649),(1258,14430101706),(1259,1053921485226066017),(1260,113813078196363),(1261,13892804747),(1262,129206509478030),(1263,1058448728514674830),(1264,3914965614956568550977357526327321),(1265,34156139369243293977493518),(1266,11806425149669892284448),(1267,8855419025868775497821),(1268,2482463),(1269,8855139778499468304443),(1270,132505581248717),(1271,10551947470165694996494),(1272,39881627086777164891029225775240962187),(1273,11142315338119512449038),(1274,1008911880251637793),(1275,932354533937037328),(1276,981898531575644246),(1277,1013406134097330321),(1278,118208171557006),(1279,118211392790675),(1280,11806479192865622130736),(1281,109962371203209),(1282,1364608281359892494),(1283,1445688469694529562),(1284,1013416029701980302),(1285,9335137988668561154249),(1286,15571108015),(1287,1017919076418715694),(1288,127557778735257),(1289,19647258394216945615552526),(1290,1715924790516842528),(1291,15100805273),(1292,968361891486449817),(1293,16175087814),(1294,87971601793177),(1295,932341340871843994),(1296,963850593868234838),(1297,3121473),(1298,29319845722916825407553568),(1299,132504104542368),(1300,3383643),(1301,29319845736440270149648410),(1302,2842939),(1303,3416379),(1304,2580767),(1305,3121499),(1306,1134987379708313724),(1307,9298010295745849467036),(1308,76169447916704787734986908),(1309,9335079445721964413122),(1310,139103322202272),(1311,1445681871819423758),(1312,15570878639),(1313,11946811542),(1314,1080987069696835662),(1315,3514655),(1316,134154848501913),(1317,30225248653401504820248600),(1318,932333094467485835),(1319,123709555384477),(1320,139104530137272),(1321,869282149525782664),(1322,2892079),(1323,986407080079573139),(1324,7084265876919165763648),(1325,968356393055764614),(1326,842260551895662682),(1327,842269348257251467),(1328,14430003350),(1329,932341340804694166),(1330,133055269830720),(1331,133055941099616),(1332,1085473625686343855),(1333,19647258394225192422604814),(1334,986406526632845459),(1335,3416411),(1336,626470808303217831553005183170),(1337,138554102481008),(1338,14430101646),(1339,139104530268376),(1340,2744607),(1341,128107466850390),(1342,7637843854910089724038),(1343,1085473625686253728),(1344,11745443982),(1345,68917073707743966135894176),(1346,13892968587),(1347,1134992872366907451),(1348,8929061886975671803965),(1349,842269348726947979),(1350,129207046365389),(1351,1597606),(1352,1090003065044353121),(1353,19647110820264355939139598),(1354,783706608773414958),(1355,8265123215508995563547),(1356,842269899086766219),(1357,14508844000472858901004302),(1358,9334975834338937225364),(1359,1135040712935071945),(1360,972895731307430035),(1361,134702658117778),(1362,1876152),(1363,102816686481555),(1364,8892357585753643434160),(1365,3481969),(1366,1135030266030686301),(1367,13892698247),(1368,94905289007684416478355482),(1369,19647110820272602746191886),(1370,16174678125),(1371,716158662750707862),(1372,968361341596418201),(1373,981863891188064346),(1374,1695939),(1375,37783211921949166198521888),(1376,7969898772231695442056),(1377,1080981567977562198),(1378,134154714284185),(1379,104576695564619044209549341),(1380,113809588076679),(1381,19647258443769736931311642),(1382,1135040162575352020),(1383,2028404384168011861222355525255174),(1384,940931152814351823320633540640),(1385,11142315338119445266446),(1386,264946977058585738679398146062),(1387,19647258394225192691040270),(1388,1711502556964683836),(1389,1914056233065988134),(1390,8265127720761850642528),(1391,1053944579265749130),(1392,16175136817),(1393,7600761188634916823101),(1394,1139516820946133137),(1395,309519165923766777377276010522),(1396,932333094467453063),(1397,118211393175753),(1398,131955220938849),(1399,1080992560543703119),(1400,1080950778497318929),(1401,94018982895755),(1402,963849492678582358),(1403,3481963),(1404,32644945066126123295170586),(1405,1080992567254663265),(1406,3416427),(1407,16175169737),(1408,20771479611373918284407259527203119136),(1409,1013416029702013078),(1410,139103322202328),(1411,106114684551229),(1412,1080959577744744497),(1413,1080943079768596527),(1414,14020088508102268911676),(1415,68917073721256414755258518),(1416,1013428127551529110),(1417,15101239507),(1418,1080969468987310097),(1419,118211393175694),(1420,68917073748282960992862402),(1421,7084252354570109820987),(1422,118211594215559),(1423,1026942225639629000),(1424,7895855029176183808015),(1425,1080969473349509184),(1426,8855301946026721869968),(1427,968389382498336903),(1428,123709823377565),(1429,1026944424662892738),(1430,10066747431),(1431,7084387452663326171179),(1432,1026942225236975816),(1433,14496899225),(1434,8412728729038447247554),(1435,1058442130840731787),(1436,113812541137055),(1437,15101255840),(1438,60453412140099823989784715),(1439,720663361889640587),(1440,106115221528736),(1441,132506990739505),(1442,594281645907247056202786668688),(1443,777492239024432028772729323570),(1444,1013397337668722827),(1445,977398780709625990),(1446,133603213492374),(1447,1094495120471548054),(1448,1013412731167121555),(1449,129207314800838),(1450,869290945081884715),(1451,36225641522068786905825204900550926358),(1452,18777373921608059592012752877174996998),(1453,10551929440923711389721),(1454,8412544054512267288723),(1455,27808651491856696322809878),(1456,18136064199188913963876366),(1457,8891893644063322628128),(1458,123709823656081),(1459,4612172457219889520669),(1460,123709488251030),(1461,11806479192865420607517),(1462,1974448),(1463,869298094524833945),(1464,2028466291749516060052333485178886),(1465,104576031414278396255133725),(1466,9298244509318241878237),(1467,129206845071506),(1468,10551803340134145040406),(1469,1292601819780579388),(1470,5756068777307792465944),(1471,60452784991338113027678348),(1472,118211594543254),(1473,74054712901327310658183185),(1474,7637843854910693818512),(1475,262466865186225991416331452422),(1476,716156463458951310),(1477,932332544308986001),(1478,986376289995956366),(1479,5866771764703841624203),(1480,128108340125846),(1481,932333094467485841),(1482,16175087785),(1483,1139516820946149533),(1484,9039931532844889342146),(1485,932332544376094859),(1486,309517654212968340240143417392),(1487,106664977367215),(1488,134705275666645),(1489,123709554892945),(1490,13893189767),(1491,1932094823784398874),(1492,123708011675801),(1493,15101296673),(1494,139104530268344),(1495,15101296855),(1496,14497095849),(1497,15168299209),(1498,130307229155533),(1499,977399330800861362),(1500,97318121816214),(1501,106114818842790),(1502,116010826219667),(1503,309514329630174497402702397472),(1504,15168118953),(1505,1851561),(1506,121198982830940527811690562),(1507,8560307181378587918530),(1508,623994928519799479781247369386),(1509,16376537304),(1510,12953370774),(1511,31737992437986521172475938),(1512,94904624852840169098043423),(1513,132506319511759),(1514,12765561280205473407007),(1515,15101239456),(1516,118761685926095),(1517,4612203982417885093917),(1518,1974508),(1519,106115490054193),(1520,10551893412126692425745),(1521,16376332481),(1522,1058442130840871051),(1523,133606837780693),(1524,8966090515553747280019),(1525,869289846577012881),(1526,27808651527870649867649046),(1527,87421308977238),(1528,123708816728209),(1529,60147454136610015368790030),(1530,282280554205720108030715330578),(1531,1378165815056424978),(1532,127558517186767),(1533,1135041812513890484),(1534,9298249011815740014772),(1535,10551947485558790660121),(1536,133603012108435),(1537,133055269683246),(1538,10066796595),(1539,1135039612953854173),(1540,720663361621205127),(1541,940939013525403965817992208413),(1542,1292568831210225696),(1543,19647258430245742634549270),(1544,269902967976462551764787347462),(1545,72542670448848202592682128),(1546,27808651491857247890653210),(1547,1445724207648178236),(1548,118761685434451),(1549,14497022069),(1550,16980443317),(1551,14497095797),(1552,932332544577454225),(1553,12765709898993713274909),(1554,106115489833113),(1555,544757697290793403921059741836),(1556,87971601793171),(1557,29319845722916825407553565),(1558,15571107879),(1559,972895731106177177),(1560,14020088509751939129436),(1561,8929206035155875692742),(1562,2271899778577775211286597128749090),(1563,1085473625686147217),(1564,15168364745),(1565,1085495067303846033),(1566,12349415574),(1567,11806479192865622065184),(1568,1085473625417687185),(1569,37783211944482009621430304),(1570,10883876259756947619846),(1571,15168250022),(1572,1950141653927059482),(1573,29319808829428677921341469),(1574,118761685434503),(1575,101165741334675),(1576,138554640253129),(1577,133603213639846),(1578,1026944423790395552),(1579,869297544769175725),(1580,8412710713539151020189),(1581,118761685508231),(1582,16174784685),(1583,133055269535772),(1584,120410416398475),(1585,12953551024),(1586,1089973375546343570),(1587,133053390512263),(1588,102815478497427),(1589,14430052502),(1590,932341341542989959),(1591,132506923630797),(1592,11585037196439035723823),(1593,1026940026482163906),(1594,87971601784974),(1595,14497276039),(1596,8560307183028392280258),(1597,106114684551321),(1598,9298249011818089128152),(1599,9298249016765891453144),(1600,1135040163179331785),(1601,15571026073),(1602,932333094467453073),(1603,11806479192865622130720),(1604,1049457474863038614),(1605,18777373921608059592012769921887248418),(1606,1135041812513849533),(1607,1288112508703596558),(1608,15571026089),(1609,1769641),(1610,7969754636150751019153),(1611,12765561280206010277917),(1612,15101263965),(1613,124256626532487),(1614,6368958896100940945220405467365416),(1615,11806208973588706623517),(1616,15385147557460469604381),(1617,111230178284951948858630252),(1619,14020088505352482938909),(1620,12953551008),(1621,133057014005847),(1622,309517654212968340240143351840),(1623,1445681871819456526),(1624,114859759342597481028821024),(1625,37781330205425513064038426),(1626,122407096840658888262115334),(1627,8412728729037172129949),(1628,8412728726288393060509),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1631,29319808829438021958082586),(1632,792729752825897095),(1633,932356186829086859),(1634,981904030141407378),(1635,8633913992245169733770),(1636,72846451646456524242100418),(1637,127558516859049),(1638,1013397337870123150),(1639,106114214731921),(1640,68917073626653331433922705),(1641,869295895300276381),(1642,13577366650333239771184),(1643,7969961801734012715143),(1644,869295894964723857),(1645,96768768688297),(1646,94905289007702009469853725),(1647,7121240444704291709071),(1648,10551947455322220896270),(1649,1360178899908419598),(1650,8117553796213210955915),(1651,1080987066475610142),(1652,139104395583661),(1653,19647258443765338347929626),(1654,73148055835457595490033799),(1655,873796744135131270),(1656,8633913992245169840270),(1657,1008885488952279119),(1658,67706967066798644435615823),(1659,16616688737389691836617105506075492358),(1660,12349464726),(1661,4624869764775942602002249773301894),(1662,8043465016613079097377),(1663,8634085085593119088683),(1664,133605696028768),(1665,11806208973588706598929),(1666,968391031765778567),(1667,1008926719497068587),(1668,32340979549720044529565710),(1669,968376734960574611),(1670,7932816107608877383704),(1671,124259244040358),(1672,986376289995833483),(1673,8412683688093364576450),(1674,9298167906338033598497),(1675,309519165923789295375412863002),(1676,8855274904080005603375),(1677,15369691343),(1678,1085473625619234989),(1679,127557778923686),(1680,15167774855),(1681,972895729025728659),(1682,932325396946477086),(1683,716157012677836886),(1684,130873008645351149733797930),(1685,873799493921005706),(1686,9298244509316563935374),(1687,16175087782),(1688,343044839891793841179058537708811004911768),(1689,68917073730261963869634699),(1690,720663362090942603),(1691,927843787484307514),(1692,1080977173152276544),(1693,1080987069697228864),(1694,927828394320977935),(1695,1008911877231206464),(1696,1008919575893254240),(1697,1080969470195392576),(1698,279794095989311702883513843726),(1699,87421443252359),(1700,1080987066475077662),(1701,1080987069696950302),(1702,125907906732129),(1703,1080987070234214486),(1704,7600896314770914394139),(1705,8855274911783164182555),(1706,12987070831177165439005),(1707,12765628834750780792858),(1708,1080981572138311766),(1709,7600923311624432263215),(1710,7600923336362504347663),(1711,8929021365024385925136),(1712,1089970077414260850),(1713,564559297937638673671957897362),(1714,837768498281513018),(1715,8412526042313250930856),(1716,8855364977177434046561),(1717,837748702038319162),(1718,927828394321518622),(1719,810742502202261534),(1720,711647913545687070),(1721,864790096045736000),(1722,927847083938414609),(1723,927847086019190848),(1724,1008911879311859776),(1725,7084337941660231131200),(1726,7084391984856363483200),(1727,864770299802542144),(1728,1017931177355690118),(1729,133606434980006),(1730,133606435258534),(1731,1080969473349656640),(1732,101716571013289),(1733,118209446797447),(1734,91270203826323),(1735,6862977020473640075402),(1736,1080949682140356636),(1737,106114684625056),(1738,1008908580776976442),(1739,8264857502583775559738),(1740,837748703112208442),(1741,1080966174814773306),(1742,1080983763846643791),(1743,1080983771161567322),(1744,1089984369185931361),(1745,968361891486474387),(1746,8412728725738905682080),(1747,788217355763310608),(1748,73148055835466941607329927),(1749,131956429406352),(1750,1080992563093913697),(1751,968361340858089606),(1752,76473561164692741804105885),(1753,1017931727178768531),(1754,68916704768357243050016915),(1755,134154915733671),(1756,968361340858146959),(1757,599227965676726780499659473039),(1758,623993114688312164124611281036),(1759,510083890325488161882828259462),(1760,4178656753193337445729113929236614),(1761,871575681714698272472981307409),(1762,1089950282312196193),(1763,1090003060883603553),(1764,56826413405907541311021203),(1765,2957607),(1766,684626315781611544),(1767,927825093705531409),(1768,15167963241),(1769,1080987065535692879),(1770,1080987069696835680),(1771,8633787863964255625246),(1772,6457072074813548388382),(1773,127556369473702),(1774,13288939686),(1775,8892141388779454971934),(1776,15101263905),(1777,8929061897423448850567),(1778,70729023428980979902275750),(1779,15975236169797300600849),(1780,8892141388778314014750),(1781,65289410570967669760229521),(1782,1139516821147680944),(1783,16175169712),(1784,132506721837225),(1785,16175005865),(1786,1135041811104358579),(1787,133051510874142),(1788,139102583504926),(1789,13355929156955920621615),(1790,9298140884736309698590),(1791,106115422879917),(1792,15827869418528436387869),(1793,12953469094),(1794,118761685573767),(1795,132503836164269),(1796,15571026113),(1797,8080547694432385982598),(1798,7896134288640320413774),(1799,134702523916454),(1800,972895729965547670),(1801,675620217716523094),(1802,1080977170870960158),(1803,64986330633393365083832350),(1804,8302021236950171861131),(1805,8634085116382599127127),(1806,8929233021562488823895),(1807,1080977170467921944),(1808,1139516820946280621),(1809,96768768655499),(1810,1080950778497720350),(1811,1089973376754548902),(1812,7121294485151041167390),(1813,8412728719690920362137),(1814,8892199937224012447774),(1815,1089975026021990566),(1816,128104850071694),(1817,7932942212246130442326),(1818,15570763865),(1819,125909115519128),(1820,123709756276893),(1821,68917073748282960992985282),(1822,123709823377553),(1823,139101174407344),(1824,1135020365459718241),(1825,8744810635517526139046),(1826,106115490029744),(1827,37782916841612276182507549),(1828,601696894136758918143689146432),(1829,103916198338710),(1830,16175112368),(1831,8892384588107202551974),(1832,12349202567),(1833,87971601817747),(1834,133601804148883),(1835,73449327879534231757643840),(1836,13356005721448725102634),(1837,68915413320611904489668742),(1838,7084252339176946802713),(1839,16242204843),(1840,1080987069696835697),(1841,7121168378859754864656),(1842,8412728726838350250144),(1843,101165808476307),(1844,8043428987816261165072),(1845,133056612335814),(1846,8929061902373264695465),(1847,869295895300268189),(1848,60453412140101473727029387),(1849,16980517037),(1850,7158124917955404873866),(1851,127556033904821),(1852,7637740263321761865758),(1853,113811198763143),(1854,7158165454200341872774),(1855,127555698335894),(1856,128658095644851),(1857,12349489327),(1858,8597191663976556691608),(1859,9003020035797189853336),(1860,8855455074461366452368),(1861,87421510377614),(1862,878289348310679638),(1863,123159664549984),(1864,12765628834200420999194),(1865,940907275902626006838518194268),(1866,13355924648408021327914),(1867,1135039612953886861),(1868,8043492070650799120522),(1869,62266173752288553118916752),(1870,1058442681200779430),(1871,37783211917454912755327005),(1872,134154848739521),(1873,132504104689837),(1874,118209849475225),(1875,68917073748281861346967709),(1876,1089984369185931377),(1877,1090003065044598898),(1878,124806650757288),(1879,1026923531391565992),(1880,564559297457987292910505246854),(1881,8412526040113757872262),(1882,869297544769167533),(1883,1135041812513841332),(1884,702640714290946076),(1885,11031603362225638146114),(1886,58337570707439728022659102),(1887,8412584595155989176465),(1888,6936818042713054355603),(1889,109413756354695),(1890,16242204859),(1891,65591568229887283272237190),(1892,5829869268257387700254),(1893,123314603015258981706301506),(1894,8302012201159990853766),(1895,1135041810500378803),(1896,96218677100679),(1897,846779546632274067),(1898,8855148803289835233310),(1899,118209849475219),(1900,1026923531727110294),(1901,117658348314654),(1902,16174817449),(1903,133601266843678),(1904,86869069873182),(1905,1135040162575089844),(1906,1135040159353831593),(1907,118209849450655),(1908,15235227820),(1909,716155913770188824),(1910,810742502202212376),(1911,1053941280395296874),(1912,1026919682631098536),(1913,927840490828922958),(1914,101167217819795),(1915,981870484633411611),(1916,86446239585456102966550542),(1917,16376537272),(1918,873799492578656390),(1919,101167150760104),(1920,8265123242997524987979),(1921,8633778846316015902747),(1922,16980517057),(1923,264946977058585753522872246294),(1924,564568365803622983227350941789),(1925,1008905284121591904),(1926,702645114417979425),(1927,711654509138894875),(1928,7896044219949998620695),(1929,1008885483583037465),(1930,225322920576877649162462814222),(1931,8412526040113757683728),(1932,1139516820946329760),(1933,70727990267133884027461647),(1934,70126036443364191043600535),(1935,264946673646399610962649014289),(1936,117661569540174),(1937,133055269945422),(1938,139103322177693),(1939,12322780866295170981919),(1940,869298093987979409),(1941,11806425149670160719904),(1942,197919140020263),(1943,8265069139324829949967),(1944,23878056036510077672480790),(1946,19647110815760756311769105),(1947,8855301948225745174700),(1948,109412398870107956040917039),(1949,788225053955334286),(1950,869298093786661009),(1951,86441553675605619815735313),(1952,1013416029702013070),(1953,72842392754699031160512544),(1954,7895918079570966880271),(1955,14905473674646081077292),(1956,842269349196734606),(1957,122408351372412926619615298),(1958,1135039061318140001),(1959,529886699713699103678827380822),(1960,1135039609799377075),(1961,123315045737123898500644930),(1962,12349284487),(1963,837770697841623155),(1964,64684320498886195725615238),(1965,11143157505202449629224),(1966,10551893420373096783894),(1967,932347937874485393),(1968,14352927002824930574376),(1969,6125535304028468298201679662481442),(1970,1288112508703596570),(1971,8634008573885262643342),(1972,788217906391629969),(1973,1017931177355690127),(1974,720663362090967179),(1975,134155519590553),(1976,7896044218846057586715),(1977,86441406191725022686732313),(1978,96218610016398),(1979,1974381),(1980,1080981564823355471),(1981,963817603619627039),(1982,129206978297942),(1983,139102717911193),(1984,5903674262249740066958),(1985,104576031414278396255363103),(1986,7896075762190894997590),(1987,9298262498974652268700),(1988,4908882913093145927914181649235999),(1989,1418650926796947470),(1990,18136064199188363872485390),(1991,963883577538953233),(1992,10552217703737335218207),(1993,23878683284360327426474001),(1994,12765583798204147130397),(1995,9335016377732847435862),(1996,11584825526706189361181),(1997,1139512972655624361),(1998,66498926925102680015872140),(1999,62266763971508573785415695),(2000,526983834202955827),(2001,16175161549),(2002,106115490029728),(2003,14020088509750865256508),(2004,1026944424797028512),(2005,1026944423119028381),(2006,68917073716744015879782428),(2007,1360184397399375886),(2008,122406174417886809864421391),(2009,13578424996242584346664),(2010,9298239996916614832221),(2012,9298239962829606625341),(2013,1292559484488859662),(2014,63145348290970494991996903881989120026),(2015,69293027771475730904177011535785713690),(2016,8855419025868774957083),(2017,309517351944682983435171766286),(2018,460560846300209164299276648479),(2020,8043708243427744768027),(2021,1089973376754548905),(2022,792372904576340262918207832078),(2023,1900739),(2024,3813563557017258452111071658619218261641871366),(2025,599228871227114101085806264351),(2026,8929206002163747922013),(2027,68916372587334733495664737),(2028,131951059804239),(2029,132502963724459),(2030,139102718173368),(2031,264946673867810079443064709137),(2032,1974321),(2033,166029410197518),(2034,133605092663449),(2035,123315045737123898500702274),(2036,737839769391406242160554893322),(2037,702640713217089569),(2038,1080966171660509242),(2039,133605159772313),(2040,6973711525362110013470),(2041,8855491110951476633678),(2042,64684505060910222651138134),(2043,8412526040113757782044),(2044,1080977172749623354),(2045,1080962878159519856),(2046,9298212975316300472413),(2047,41875144472763757057525538908229812372),(2048,1089984367172657249),(2049,133606837518517),(2050,7600716159789227188321),(2051,133606233538741),(2052,117660630016064),(2053,1094502268035072179),(2054,7084252339176946802719),(2055,7084252339178893434944),(2056,3579078226246335963158),(2057,1080987068756779072),(2058,58035339130936131205513280),(2059,1026919682966642856),(2060,10551803340134145040398),(2061,5801348568476083368658189708288032),(2062,5801279225698446264863704062746656),(2063,389319253399075680964821144243586019352590),(2064,702640713216827423),(2065,8782877617357913024862267493269518),(2066,8855491099955487432747),(2067,708177871660773671217211375630),(2068,1080963428250927248),(2069,132503500660915),(2070,38884097444323345958835446234615169046),(2071,7600896314764337471503),(2072,8855364976073895190575),(2073,13892771975),(2074,1134986279256989775),(2075,195612359634028520365793452054),(2076,4868238866329340970683740094455835),(2077,4543650969287522827644421900861462),(2078,869297544030847121),(2079,10552217707035870093341),(2080,8855301930079440609313),(2081,864774697848676383),(2082,711652310518341665),(2083,1090003060883464279),(2084,981883686357368922),(2085,702645111263338527),(2086,711654513232846881),(2087,596754805902741702082668232856),(2088,8855365003017500991585),(2089,16980312245),(2090,7895891089862395871265),(2091,810742502202146832),(2093,9298086840441269624910),(2094,16175005889),(2095,86441406047601588206510097),(2096,9298239962829606887517),(2097,9298122867041077305433),(2098,7121253957702868148336),(2099,5801145523940859948134735706013711),(2100,106114214764689),(2101,869295894964707473),(2102,1135013221520253097),(2103,5801393130689613225708247631265823),(2104,711652310518079505),(2105,711652313672720417),(2106,7600869300870537158753),(2107,9298240005716868702286),(2108,7464550728467797728579036809797680),(2109,8855139800492855271457),(2110,1089975026156241062),(2112,940910601039015841510602686524),(2113,927847637990088801),(2114,138553162956887),(2115,74054971570139839136702616),(2116,8560307181378587869377),(2117,828761299496566952),(2118,74055672613968634912981185),(2119,869295894763380881),(2123,4868318102952712447199711118753823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577287,get4 s2577287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb419d8a2f17a1 0x1b544da83831336 0x42144d0897904da 0x1adc08c81ed1216) (w 0x95c7e54ca58736 0xe6c65286cd1e67 0x411a3e3c9e10f8e 0x20246548e930446)) (q (w 0x17547c487b907d6 0x268436f89770b26 0x5042e8839f0db2 0x1adc2a6852903da) (w 0x1f1e3e386d30f8e 0x2ff41b98d31209d 0x27861cf8efb0c2a 0x13420b83f910e1))) (q (q (w 0x24a44b088fb0646 0x3296399896b116a 0x71c0e180911aa1 0xe0611183809a63) (w 0x106420b83270465 0x95612a8257080a 0xfe420b82db0375 0x25e27dbc2331f13)) (q (w 0x2edc5f14fc7a04e 0x1a7a5dbc68f0d36 0x2f7a7e5c6c30c02 0x34f41198a9b07f2) (w 0x181a5efc2e51826 0x3822813c53d0d76 0x1a3481385390c06 0x2edc1c28e031f96)))) (q (q (q (w 0x416629c860ea09f 0x180c2a1507f86fe 0x1b0c83f8389210b 0x413c34c869117c6) (w 0x19cc20b4bb7976e 0x41ac12a46738646 0x15443ce4255864e 0x15f42ea80e50a9e)) (q (w 0x28bc53787b717a2 0x2d7c39689ab0936 0x5dc2c981ed136a 0x259c8478af4a09f) (w 0x2f40268ca510e2 0x4441c2833b068a 0x23ec36a8965209e 0x22d4494896112c6))) (q (q (w 0x19ec0f6895d12d6 0x3ed67da85d4994b 0x20ac40f8bd11065 0x1cd438781c70106) (w 0x25e2827cfb50f82 0x396a835c90b02ee 0x423c111841907ea 0x41fe45081c69cb7)) (q (w 0x1f1c36b8bb71949 0x424604c84be994b 0x32925f5c22317d5 0x1fc4e34ca5873e) (w 0x424e1368bba938f 0x413c2a2869117c5 0x1b54849833b1dba 0x5dc40f504f8222))))) (q (q (q (q (w 0x71c0e180831056 0x1b5c0f6904ea127 0x504652839b04aa 0x32941cd8c3d0ba2) (w 0x4d409e8248987b 0x30f636c8c3c994b 0x133430184b91295 0x3a4c2ea89671c6a)) (q (w 0x2d7c40487b708f2 0x26d42c9872d1356 0x17444b588fb12ba 0x3cc45ab895a9d27) (w 0xdcc2a28c6305fa 0x185477d8bfd1c12 0xfd4722504f873e 0x96c60983330466))) (q (q (w 0x13642a78482a12b 0x255c5af8b5709a6 0x23e44a6895112b6 0x1a047d34b5783da) (w 0x1cb41ed804d1012 0x24fc465898b10f6 0x267c4ba899d120e 0x2d5c04884cd203e)) (q (w 0x2d5e0f685d1155a 0x12c5ab8e5b15d9 0x30f40f6904f1ad2 0x2d5e131839f154a) (w 0x27b4704842f18e5 0x275280fc61517a6 0x2752827c2430856 0x3b5c5ab904f0926)))) (q (q (q (w 0x50431186db1d26 0xe7c70187c703da 0x356430a908896af 0x14e47044e939256) (w 0x1c9a827c6151436 0x22cc3f682a30122 0x2f7c0095089914a 0x21ba5efc2e5212a)) (q (w 0x255c82d8d5115ce 0x3cc482dc8f912b6 0x1334812502da05a 0x71c398875505da) (w 0x396c57d905b0122 0x3b5c827908917be 0xe7c55285d11d26 0x380c01885eb04c6))) (q (q (w 0x3dc468b4afb8222 0x137c414838110e2 0x23ec4b289e112ce 0x2f7e2e882e512d6) (w 0x2b9a68bc03114f9 0x1f947b8c5a702ca 0x229451a87df0fda 0x124404c8b16a0b7)) (q (w 0x117468b8e5b20b6 0x2bec5ef8ed7209e 0xc45ab85eb0dc2 0x7b40a082e51c06) (w 0x2a940888c3d0f8e 0x24c7be4afb873e 0x13443882231052 0x22d4494896111f6)))))) (q (q (q (q (q (w 0x88c6de4b5792d6 0x18d4317909500e6 0x183c77d825318e6 0x2f8c1cf8aa5151e) (w 0x2d5c09e85390db6 0x2f8c2a285d105ca 0x88c30a90949a2f 0x258447d804d10e2)) (q (w 0xb944b588b51252 0x17ac82c839f0ba2 0x32a45f186c31a2e 0xdfc1a7836706d2) (w 0xe7c57d833b01e2 0x30f43e381ed0282 0x345e2c489d495f7 0xe7c1b3861517f9))) (q (q (w 0xc8c81580bc9b7b 0xe145528dbd18c6 0x148c35a4dbd873e 0x3e47c485431d0e) (w 0xd3c30180f501d6 0x42541198bfd2116 0xe7c1c483851826 0x155c5bb85429efb)) (q (w 0x2f8c301854516ae 0xda41a18e7f1952 0xe1419d838906ce 0x1344384b57873e) (w 0x22d4494896111f6 0x423c07c854312d6 0x2ff4845834f0c06 0xb946de8f7d16ae)))) (q (q (q (w 0xe1419d83890ba2 0x39fc5fe4b57873e 0x19942594b77873e 0xd3c709807304b6) (w 0x3e42c4858518e6 0xe1453085430a82 0x3a4a2c2c6e1073e 0x9d4301858517be)) (q (w 0x17ac5bb86151efa 0xe7c552838916ae 0x2e022c2c5d105ca 0x2bec2c2458989ee) (w 0x5040f687c7187a 0x242c151899a95f7 0xe6c61e8f3296af 0x413c2ba4afb95f6))) (q (q (w 0xe14704851f08da 0x3d4430a8efb1436 0x1b742f58bdf873e 0x50457d8c3d1b7b) (w 0x3afc6ff4e938ba2 0x59c4a64f519d5e 0x71c0e1809110de 0x2ab42ea87c10e6a)) (q (w 0x3d447018e5b0dbe 0x2bb46ac813d026a 0xe7c55285d10222 0x3d443ff8ac29efb) (w 0xe141c486030692 0x2b0e1cf8aa516ee 0x32a40e382231641 0x21c43e083eb0e6a))))) (q (q (q (q (w 0x25742c9871b0baa 0x1cd483f4b2192d6 0x396c55685d50f82 0x343c09e8135170a) (w 0x3df436f8b2108ba 0x1b742f58ac30222 0x1744172839f154a 0x30f43e381ed1643)) (q (w 0x38ba7bece9315f6 0xca420b825704da 0x95c1d74e2f8736 0x3df661e8f7d075f) (w 0x30ca7bccf791c19 0x380c3598f898c06 0x38245528eaf0026 0x6ea82cc39f0d8a))) (q (q (w 0x148c29382330312 0x1ad4654832105b6 0x416412d83e91bfe 0x3de463b81351ad2) (w 0x151436285d10dbe 0x149c7db4d69873e 0xf246fa8ecf1826 0x35a41c28ed91ea2)) (q (w 0xb941cf8aa50d8a 0x30f40a085450ba2 0x3a4c3e38f7d15f6 0x5d404587049ad3) (w 0x1e2c0e181c702e2 0x1b9c40784d30e6a 0x25744b3863f0b26 0x22d4494896112ca)))) (q (q (q (w 0x1464619417592d6 0x29f27bcc45d17b2 0xe1413a86031ea2 0x3de40ba81110712) (w 0x1b1436e86a10dbe 0xb941cf8aa51c12 0x3d4622e854082eb 0x30f40f681751ad1)) (q (w 0x15442a7854515f6 0x2bee74987c71efa 0x3df457d85451761 0x9840068eb095f7) (w 0x3c1457d4c3d8026 0x253438d886e9ad3 0x3c22749c9e7099a 0x2bea758c3fd07f6))) (q (q (w 0x1b447494f098d9a 0x34c44d587b70baa 0xe7c0888aed15ca 0x3a4e6b48afb03da) (w 0x21c478f8ae51051 0x2574631871b05fa 0x3df647d89651f2e 0x3ede28085371fb9)) (q (w 0x42541bb8ae50215 0x3ac42ea410b87ee 0x26ac17e87b718c6 0x29d403f81c71536) (w 0x2f6481385570216 0x343c131837f1f6e 0x2a947be845d026a 0xb9436881110ba2))))))) (q (q (q (q (q (q (w 0xe7c79986cf0bd6 0x1f1c0f681411d26 0x42e7848d6915f6 0x3e434a8ea10a01) (w 0x2a74190823286ef 0x3d40758c631952 0x1b0c1a780bd0de2 0x150c6398603183a)) (q (w 0x3ccc36883770a7e 0x29845528389070a 0x1da417e8ada9ad3 0x25745e88c630546) (w 0x35a447d8f9712ca 0xcec79986d10d9e 0x2b6e1c48263070a 0x5042e8810b073e))) (q (q (w 0x42e57d8f090f8e 0x30cc17e8f311c19 0x444131860318c6 0x1b4456d8e270de2) (w 0x382436286b10d5e 0x7b40a085450ba2 0x3c7c4144adb873e 0x1ccc63182fd0642)) (q (w 0x1bc447d896512ba 0x1b3c36286b11ef2 0xe7c2a28f330da2 0x1f1c0f6810b15b6) (w 0x32a085cf0915f6 0x1b4c08546f180b6 0x423477d410b95f6 0x42c445839f0c2a)))) (q (q (q (w 0x1f1e0858df70a52 0x1daa56dc39f176d 0x2b6c4474afb9c02 0x370a6b4c10b0f8e) (w 0x205c69e82eb14aa 0xbf419682630db6 0x413c33b860d0bd6 0x18547048b770a72)) (q (w 0x1f1c4478d69113e 0x42c4468e250216 0x30dc1cd8e288f8f 0x41a47144a559882) (w 0x29547124c379952 0x77c8269071102e 0x42c44681410f8e 0x29561118c368f8f))) (q (q (w 0x151470486151c49 0x1f1e085888d0f8e 0x41c461bca55102d 0x2a7c4f04c41a09a) (w 0x407c704851f0aea 0x27861cf86151df6 0x225c0a085d105ca 0x30da54fc7c70216)) (q (w 0x1c3c66e886109be 0x22446fe85d50f82 0x227c36a86d71132 0x42c4e64c379136) (w 0x226436d88909ad3 0x28a44048b0d1816 0x1f043db87b90e1e 0x21842d383db0baa))))) (q (q (q (q (w 0x30dc44e8d6914aa 0x2a7c44d889f110a 0x345c5ec4a9f8216 0xe7c3628bb71ef2) (w 0x2a7c2a2854d111e 0x1f1c08581411882 0x175434589ca8f8f 0x218478785951456)) (q (w 0x1b4444889cd15ca 0x226415186f51882 0x42c44e88850d9e 0xe7c0a087c70d9a) (w 0x1abc7c48e268deb 0x1b1444786d10d62 0x1bd42a2854d1c12 0xe7c3e3810b0d9a))) (q (q (w 0x1f1e2e88bde8deb 0x2c3435083cf1945 0x1ee455588090dce 0x21842d385d50f76) (w 0x226c4e6863f14aa 0x17ac44f81410f8e 0x1bd436e88990db2 0x1b7c7bc47c78216)) (q (w 0x185444d84cd111a 0x15344478e090d8a 0x1bd436c87c70a8a 0x1cf4826410b8216) (w 0x1bd40a0810b03be 0x42e37a86d3073e 0x23546b284010e65 0x3b7433986ad2092)))) (q (q (q (w 0x2b6c30a8efb0dae 0xd142d380fc8ce7 0xc841118eed1076 0x3bb207ecc631952) (w 0x3dc441d908f07ea 0x216c26f881301fa 0x42c422885f10b2 0xf6c041864081fb)) (q (w 0x265c6a9887b106a 0x205237ac99f120e 0x1cf626f881f1ee2 0x1cf43e3c4df1071) (w 0xbf411486f513ae 0x1bd65b78c631952 0x272e1d383f91ff5 0x354c43d8afb1561))) (q (q (w 0x267c48389971396 0xe9c1fc8eee9397 0xe1439a903e93af 0x1342ea833b0f82) (w 0x261c4eb88790b4e 0x24144cd893b118e 0x5c1218e02930f 0x98405e800d13af)) (q (w 0x29561d383f90026 0x3f2c09086d71989 0xd1435680e9070a 0x190254fcfe51192) (w 0x20e40b28083060e 0x1cf639e890b10fe 0x101416c8c7b0452 0x272c4c38a55153e)))))) (q (q (q (q (q (w 0x2a9407e86f5079e 0x2d2a07ec6730daa 0x1b0a339c0330a72 0x18747018afb8d22) (w 0xfd48264b4b84da 0x2a7c2024bdf9dda 0x107416c8bdf14aa 0x2d2c55281df1952)) (q (w 0x42c5a580fd186f 0x3106049885081fb 0x2f7a662c6d710a1 0xb642e8881304aa) (w 0x9560ef8419083a 0x408441883a71e2d 0x13443d4bdf83e2 0x241c49f88cb1316))) (q (q (w 0x310442f4d17933e 0xcb40a48813108a 0x2ddc1b98c631952 0x185477d8e0917fa) (w 0x161462487c09883 0x5dc12a87910baa 0x217c42885930126 0x2052049c10b108a)) (q (w 0x208c4178819009a 0x345c26f8839103e 0x424c08883850676 0x2ab42ea87c10e6a) (w 0x17441728c13043e 0x71c4508d3084ab 0x1b0c39a81110c06 0xdcc07487c1070a)))) (q (q (q (w 0x2ab420285d506ce 0x32a420e8a5505b2 0x2a942e882550452 0x1b6c0858c410126) (w 0x317a12ac0fd1e66 0xb647fb83671d4a 0x79c654841d14aa 0x2a94049825503be)) (q (w 0x24e36d80fd1e66 0x3be4433816711f9 0x3c745bb4255838a 0x286c30a89e11c12) (w 0xb9442588570b0b 0x52465448198bd6 0x38245fe8b7706e6 0x20644f0c6151df6))) (q (q (w 0x24c07e810b0ba2 0x88c6698eec9033 0x3dc4409883b211e 0x217c42d885909be) (w 0x29545b74c41908a 0x31843704c49954a 0x444090902d20b6 0x9d436183850c06)) (q (w 0x3a41b9836704c6 0x107417e8321080a 0x261c4e5873d0452 0x310462486f5079e) (w 0x3ccc08580931032 0x159462f46f581fa 0x18fc1e782fd0df6 0x106420e887b10f2))))) (q (q (q (q (w 0x1bd40ef81e71a2a 0x206462085d11892 0x42c07e8f330126 0x1cb438484168127) (w 0x7c478f8f3f05fa 0x257447d81770546 0x417207ec9651052 0x3bb237ac0930a8a)) (q (w 0x1fac847822310ca 0x151436a8f330d8a 0x1c2608586f50126 0x14341b186810fe9) (w 0x1c9440481a70dd6 0x70c39684d309b2 0x13419d83850222 0x20ec2d3816507b6))) (q (q (w 0x217c42d87092096 0x215441f8849108a 0x13637a80930216 0x143636a8f331891) (w 0x1c26814837318c5 0x389c3018b8515d9 0x1b5439ec2e50e12 0x1bd42a286c51c12)) (q (w 0xb647c347eb8126 0x20661148c7b1952 0x14342a286c50fd6 0x425a026c093009a) (w 0x17445568fc51576 0x2ec46208c490dae 0x13437a80930a8a 0x29ea286c10b186e)))) (q (q (q (w 0x2edc704850d15ea 0x1012286c0930a8a 0x31ec65487eb8642 0x3124464850d0452) (w 0x24c2a28bb11882 0x1436085804d0dea 0x1514704873d0d89 0x206428686f50126)) (q (w 0x2ec43628c411892 0x1bd404985450216 0xa4c63d404d809a 0xe9c5fe821f1892) (w 0x38b419389cc8127 0xe9c5b7841d1c52 0x134085883d043e 0x41745c18efa8a1b))) (q (q (w 0x1faa37ac81715e2 0x8a46548c7b153e 0x221443083db0dea 0x42c41e850d113e) (w 0x3224508450d809a 0x1cf62b286f5825e 0x20f4286889d1db6 0x1361cf804d0216)) (q (w 0x2b946e6450d9e0a 0x3094085850d10b6 0x37323f5c04d07fa 0xe541cd8eed17d6) (w 0x3094286885b0fd6 0x1fae026810b07fa 0x387a40cc6cd0099 0x105c11980c714ea)))))))) (q (q (q (q (q (q (q (w 0x14343f585d10832 0x42c42e86b7109e 0xfdc77642339032 0x134799823307f6) (w 0x8ce1cf810b1032 0x21dc1fb83271fed 0x408420c841d1682 0x25da286c1df03ce)) (q (w 0x21567e986b70b2a 0x215407e82290c99 0xe74368873d18be 0x1adc54840fd8d9e) (w 0x2de44da887290cb 0x8cc40c80fc930f 0x134286804d0fd6 0x3f6119839d0fd6))) (q (q (w 0x8cc1ce873d1bf1 0x387a026c0fd009a 0x212c42b85eb0b0a 0x1b7417285d10db2) (w 0x1b1207ec10b009a 0x2f0c59085451ef2 0xe7c42780fd0dbe 0x215c36e85eb0b0a)) (q (w 0x42c02686d91096 0x217435b82e50ba2 0x3f6085804d0db2 0x8ce1ce86d913c1) (w 0xe7439e88651ab1 0x2b0c088871a8a1b 0x5d4282857c8b0b 0x1b9c40384691452)))) (q (q (q (w 0x16142a286c50d42 0x25944ae863f02ce 0x2ab442a896b12ce 0x317c28686df1786) (w 0xec436e85eb0ba2 0x8cc1ce873d009a 0x3f602680fd0db2 0x77c82583eb1951)) (q (w 0xfa48368ff682eb 0x2a946548c7b07ce 0x79c0ba839d0762 0x3f602680fd03be) (w 0x5d613682930c11 0x10521d8ca0505d1 0x1b4c02643eb87d2 0x8cc41e40fd81fa))) (q (q (w 0x2bc407e804d0216 0x3af2119c0fd102e 0x8ca1cec39d0452 0x3f441e839d0da6) (w 0x15d2026c10b009a 0x3bec56d8c510d56 0x3f62e886d520ba 0x11b457f862f1435)) (q (w 0x2ddc28f813b0aea 0x42e82e86151df6 0x8ce21584931df9 0x21c44b58c0b12b9) (w 0x42a1cec8fb12d2 0x42e2e8804d01fa 0x105628f85390ae9 0x3bec50d8c5116ee))))) (q (q (q (q (w 0x42c2f5905d0c2a 0x5d207ec5d101fa 0x9b420e8bbb0d32 0x83417280fd1826) (w 0x15344b3410b809a 0x2c344ba450590b6 0x366c66e83db0a1b 0x20e22c2c70f1b22)) (q (w 0x36b42c2862f8d12 0x3ed43e087b91012 0x2bb22c2c5d1155a 0x386c4b24689897e) (w 0x73c30186888e37 0x1b1434883850706 0x1b5c2c285451c6a 0x1b540268b4b1826))) (q (q (w 0x42c78682e501fa 0x16160bf8a4c8217 0x1a46422854d11f5 0x1fae41d854d10e1) (w 0x304a15bcaf3056d 0x834737841d1cda 0x42c07e804d05ca 0x1c3c823839c9033)) (q (w 0x20243db8a290f82 0x174455685d50f72 0x2ddc1bb9084873b 0xdde09d83850712) (w 0x1ff45a3854d10a1 0x1a240e783850676 0xf6c375880f0e1e 0x389c30187eb0d22)))) (q (q (q (w 0x38d436286a10e12 0xddc1ce854520c6 0x3ccc6098f0d009a 0x2ab417280fd0216) (w 0xdde36d88190ba2 0xe765fe87090d85 0x31c458686811339 0x1c3c4048dad0dd6)) (q (w 0xf6c2ea87c10f72 0x36443178d9b0b4e 0x204c2a688288d13 0x1464813850509be) (w 0x1c2471386b50c06 0xe7434485450d8a 0xddc2f58f0d05ca 0x3f608580fd1032))) (q (q (w 0x76c0bf8e511df9 0x2a4576410b83ae 0x4ec530810a86ef 0x4dc77e46899ca6) (w 0x982085cc010216 0x42c20e8e6f064e 0x42e10b908f1eda 0x1b0c7e585151d09)) (q (w 0xe1409d83451192 0x10141a280e906e6 0x174420c841d0642 0x13407e810b042e) (w 0x1fae04a8d108a2b 0x206677e82751a55 0x3022421c0951085 0x1adc1c04855826e)))))) (q (q (q (q (q (w 0x21547b687c30d12 0x13407e82171ca6 0x210c5e446898a2a 0x111477e866b0fd6) (w 0x186c3008575087a 0x392c36286c30276 0x101415b80e906e6 0x32a420e8321065a)) (q (w 0x1a2410b8e6710aa 0x174402680fd0a2a 0x4ec0ed40fd85ca 0xa1c63d45159b72) (w 0xa2c02346899892 0x1a2451b404782b6 0xe241a28ca918f6 0xa2e1098127070a))) (q (q (w 0x106420e8029146d 0x49c109828b0126 0x42c36b819e8053 0x19e470940939802) (w 0x75c0ed805f1cce 0x17c0148d470126 0x84c09381d703b6 0x29d2014c04d01fa)) (q (w 0x27fc52d40938152 0x29fa07ec05f0172 0x5fc0eb410b87f2 0x75c07e81da8517) (w 0x2a3c12840fd8276 0xa233cc13106fa 0x1adc5f74029873e 0x772344c1310f86)))) (q (q (q (w 0x9d4690838b0792 0xa5e14b84749087 0x1fda23ac0b31cf1 0x74476447f785ca) (w 0x272e0948d0c90cb 0x41924e6c1271dd5 0xe0403e49ff864e 0x28de00a8e8c8703)) (q (w 0x3e02526c5291c65 0x82c7b64a7f8412 0x2a7e1cc8e7e9523 0x8b255dc0f11b91) (w 0x4ec70b422d875a 0x2b961b58e4a9587 0x30d2578c5f1179d 0x8746684af38be6))) (q (q (w 0x27160f789c495eb 0x3e6a57fc1ef1e69 0x40e476a4b218746 0x171e2f985c69683) (w 0x3eca33cc1370cf1 0x97432f4b478496 0x2d2e1cf8bfc8cbf 0x28da432c0ef10c9)) (q (w 0xf5c5ce4a378032 0x2c8612b8b209707 0x197a554ce4d1551 0x27846de4b9d864a) (w 0xa42e886d9073e 0x75c6dd81da93c3 0x4dc3444bb79a16 0x2eee65589668d13))))) (q (q (q (q (w 0x9125e4c4df0035 0x20ca5e7c1370262 0x137c3378bfd8c7e 0x1eec5558bbb186b) (w 0x2ff261bc5d50c5e 0x1fa440486e709be 0x14145f186a1186a 0x77c61b854520c6)) (q (w 0x1b7436c8213042e 0xa436f8aad13c2 0x2ff62e8804d041a 0x315c63183e70025) (w 0x38dc3448bfd05fa 0x1b742f58bc30426 0xa436c839d0c22 0x13410b89e10ba2))) (q (q (w 0xddc3ef468985ca 0x18bc3dd8aab186a 0x1114461462f8baa 0x2f8c26686b51c1a) (w 0xbf431785450a0a 0xd041a4860318ae 0xe141c488431db2 0xe74308868903ba)) (q (w 0x84c10b81df1c6e 0x278436c86dd0bd6 0xa436f8aad05ca 0x18be2e8804d041a) (w 0x18bc0e583c90709 0x18be1cf8029009a 0xb941ce8b450839 0x20621cec62f13c2)))) (q (q (q (w 0x41b413086898026 0x32a4733841d07ce 0x1341ce83eb154a 0xa436c862f0052) (w 0xddc121439d873e 0xe241c283491ca2 0x27f42948a370276 0x36a45264377842e)) (q (w 0xddc09d81cd032a 0x4ec1c483850692 0x2784014804d073e 0x4ec0148bb7073a) (w 0xa436c804d073a 0x73616b8ef08053 0xa216bc4df1cd1 0x5b465f43778da6))) (q (q (w 0xfae1cf8f32873b 0x18be1308b5d0d11 0x1b0c36486af0ae9 0x175416b89e68d13) (w 0x1fc17587570f7a 0x1b443448603097e 0x174462f8aed1766 0x17ac1098217172e)) (q (w 0xbf471382631e0a 0xfac31783fb082e 0xe7c0268aa506ee 0x1adc41442d78052) (w 0xb5c28284df106e 0xa47828213042e 0x40a472242d7809a 0x1b3c16b468987ee))))))) (q (q (q (q (q (q (w 0x13417282170d12 0x18ba16bc0291e0a 0xfdc1fd8e27050e 0xe7c5528ca9083a) (w 0x18bc0ef82d68c5f 0xb5e014804d06ee 0x364a1bbc2d10571 0xe5478c462f864e)) (q (w 0xa436682d69087 0x3e45c08dc085af 0x2c1a7801101ea 0x14a451b86d3069e) (w 0x1a2409d839f070a 0xb9436682171e0a 0x278602682d70052 0x17c7338e5114b5))) (q (q (w 0x28de09d81d703b6 0x13416b89e1073e 0x278631f897e85af 0x1b5c4428cdd1121) (w 0x3e3c4b34b458db2 0x2e5e367897e96bb 0x2de25aecb5d1051 0x1b5c5564bb78232)) (q (w 0x30d61ed87f897fb 0x417261bcdf50bb1 0x312630a8c419992 0x20ca630cdf7111d) (w 0x32fe1519025060e 0x304a40cce671031 0x2a4445f4cd19e66 0x344609b8ae89a1b)))) (q (q (q (w 0x219a68bc16d10fd 0x2052698c8fd0b3a 0x78c6704d5983d2 0x20dc4bb887d0106) (w 0x2df441e4d69913a 0x227c0f0887e96fb 0x226c0f0887a9b23 0xfa41f38d609b27)) (q (w 0x36a60f08b789b37 0x38aa6d6cf331ac1 0x35626ddc5bb0b5a 0x299a6accb7d03c2) (w 0x4c4eb4dbd85ae 0x41b4130908b001a 0xb641cf8aa507ce 0x95c1498b4a93af))) (q (q (w 0x370e1b98efa9b83 0x373c4094dc9873e 0x37de0b68ae69b9b 0x4c00b82431b01) (w 0x91a700c261001a 0x2edc43d4e0d8692 0x2e7a70bc85b1136 0x142a70dc271151e)) (q (w 0x1a641c14e1f8156 0x241a715c2711c53 0x175270bc9671c2e 0xc6c5834e338b26) (w 0x364e6c9885a960f 0x20e271acd9110bd 0xbf4183841d045e 0x354c5f088349c6f))))) (q (q (q (q (w 0x77c10d822f1136 0x120612b84809c8b 0x25fc0b28bfd15cd 0x2ff643a88ff1126) (w 0x37da725c3db1f31 0x226443088910b3a 0x78443e4df7910a 0x37dc44d4e6990ba)) (q (w 0x26145fe89809bef 0xe6c18a8b9e97fb 0x1cb45ed8ca09cdb 0x151460c4ca1838a) (w 0x334e1ca8cd29833 0x39e603f8a751a79 0x17842ef832d1551 0x16b430b4e799cf2))) (q (q (w 0x407230bc6db0b56 0x291c23c847d13aa 0x3c3c2ce876b182a 0x224415183db168a) (w 0x2214430889f1132 0x1d140018264968b 0xe11f87370eb6 0xc2f785f31bf5)) (q (w 0xbb4163835304ee 0xa8c4f98bd1077e 0x19243c3875c847f 0xa742528363067e) (w 0x69c07f86ed0dd6 0x392c2ce83bf0352 0x266c43c885907b6 0x2bf43aa823e84ef)))) (q (q (q (w 0x5dc3968731145e 0xe540e68674847f 0xbd45478e6d173e 0xd4e18e8e4d04e2) (w 0x22fa2f7c6b712cd 0x205a324c7df200a 0x35645be886103ea 0x1e1e6f282f48ceb)) (q (w 0x2df67878ef71121 0x199a6acc2271c89 0x3cf26f2c091047e 0xd2476b4dfb87f6) (w 0x39361548ef09c8b 0x2e7c1a483411ac5 0x388a73fc2710706 0x4d452b4e8584ce))) (q (q (w 0x410c822888694af 0x3a4e10188209d1b 0x3a861738f9f05d9 0x369e6bd82071b4d) (w 0x3ac647982051089 0x273a75ec20b1851 0x2845c449cf8422 0x164c50a8fa69713)) (q (w 0xe2c07c8c64942b 0x3bae04c850a9d93 0x8e2776ca910fbd 0x61480a4eef8142) (w 0x35f444381e710d2 0x6340c087e49e13 0x1d463a8840c9e1b 0x552749ce93108d)))))) (q (q (q (q (q (w 0x221a0aac103043a 0x2fbc52d4f17a01a 0x49c41d4f19831e 0x14242414f1d82fe) (w 0x31a279ac57f0afa 0x403c48a4f3d826a 0x7fc0f988609edb 0x7cc4464f179e2e)) (q (w 0x3a444884f719222 0x1efa748c91d122a 0x3c240c28f7983e6 0x3de44544f7d9e2e) (w 0x3e0602180c89ef3 0x6ea7c3c0a713f9 0x82450e4f898a4e 0x26be03489ae8413))) (q (q (w 0x2ef2742c3191d09 0x64c78c4bbd81f2 0x8144094f198a52 0x7fc7864f8f840e) (w 0x3df2784cf090322 0x1f927becf170312 0x7f44104f9783fe 0x246a7cdcfeb10d2)) (q (w 0xef27cfc89703e6 0x1df43b5840b180a 0x31940158cc6980b 0x2436b86df0db6) (w 0x2d4c2f54fb38016 0x3ed610781da96a7 0x2caa7dbc33b18e1 0x2c46634487890e)))) (q (q (q (w 0xa3c7264fc584de 0x2c9a726c2f905f6 0x2c9e0058d050a02 0xe1a676c00b19d9) (w 0x343c34e860d0d7e 0x3d064ed8f409a0b 0x2c4400c8db5161d 0x2c462ae85fc961f)) (q (w 0x36d621684290a79 0xefa672c49119c9 0xc1451f4fcb8e1e 0x13fc6724a3f93ca) (w 0x17ac50680b50022 0x121e215848689ff 0x343a285c0a90a15 0x117447880f30492))) (q (q (w 0x3396182866e81e7 0x150434d86030715 0x2f047994fd38a7e 0x3f628a80fc9e67) (w 0x3f9621584890aa9 0x125a7f5c55d1b69 0x204a253c9d5094e 0x4e46044ff783f6)) (q (w 0x7dc10088149813 0x235e09988d6a00b 0x216a7fbcff71075 0x2c32806c8350402) (w 0x36d4689500f87c6 0x1a8455f4d139346 0x405636486c1071a 0x241280ec61518f1))))) (q (q (q (q (w 0x403c485501f8c7e 0x40864338905120e 0x409e0c681910fbd 0x112a66bc13919ad) (w 0x2d22816c98d1282 0x2a0429a50398322 0x3fde8028ff6a07f 0x411e42281f710cd)) (q (w 0x266c4ad8d5712f1 0x345e68b8978a097 0x204a286c50d12e5 0x3f4c360504d89a2) (w 0x413e09d853f0d1e 0x412c82cc57d0a19 0x301a82dc80914de 0x1b3436a90658ce2))) (q (q (w 0x1e7c13f873aa0db 0x30fc65882bf0bea 0x102c375850909de 0xbc0158540857f) (w 0x25cc3338954a0e3 0x32cc3ba82a31356 0x18fc723507f881a 0x247448889231c8f)) (q (w 0x421648f8869122a 0x22644308e471135 0xafa844c891111a 0x416c1de823d01ca) (w 0x20245178a87077e 0x39639689ab0eea 0x416e8448ef71df2 0x66e14d819b0b9d)))) (q (q (q (w 0x1d943d8880720b1 0x145c0cd83bf0ed6 0x3c1c45d419b89c2 0x4f43df87ed1166) (w 0x38141c545cf8222 0x173c29f8e130d36 0x173e47686d50a52 0x1cb44048a8715a1)) (q (w 0x25ca568c9ab0eea 0x3bdc29a82a304ee 0x4440cd853e84ef 0x416c03f80e5130e) (w 0x19ec2c68529150e 0x422477b86d90d9a 0x2b6c84240e58daa 0x173c36a86cd01ca))) (q (q (w 0x290a072c58d03be 0x41bc29f85350d36 0x1ecc5af87350222 0x25e468b904b08fa) (w 0x39444f899b12b6 0x413c36a858d20da 0x3f4a072c1df0d9a 0x2dd436c88851eca)) (q (w 0x240c0ef86d50d9a 0x307c373419b8db2 0x241c810863f11e6 0x28a439a88070336) (w 0x219c0b38b730f66 0x23f447c89051216 0x1b542c680e5110a 0x396366904f0db2))))))))) (q (q (q (q (q (q (q (q (w 0x66e0f781e51029 0x21644268e4710a1 0x173e84481e11b26 0x32da072c0e50bc1) (w 0x1b34338898798a2 0x262256dc0e50daa 0x2d7e4b889531e0e 0x116429e86971871)) (q (w 0x16340888b5f196e 0x77c07282251c2a 0x1a5e36a904f15b6 0x17f4360846f196d) (w 0x1a5c29f85410d1e 0x5dc2be468f81ca 0x1a3e34785e08d2f 0x5aa4c3c903130d))) (q (q (w 0x261c48385e1044a 0x1b34072868f11f2 0x12da072c6d90daa 0x1a3e3ca8a29115e) (w 0x19a6085832d0cd1 0x224a457ce411309 0x261e83988531e26 0xe9c7168bdf1e15)) (q (w 0x32256dc329130e 0x3dc44a74b5f852e 0x25fc0f9891c96e7 0x307e0f9891497bf) (w 0x1b5436682230cd1 0x244410388268cd3 0x2a443244e15929e 0x36aa716ccd71b56)))) (q (q (q (w 0xe2c70282431522 0x235c09d853f0d36 0x394366906d0b96 0xd4406e875a8d37) (w 0x26d41de827f0612 0x1cd43878c3f0816 0xf5c840880f0efe 0x255c4a6891102ee)) (q (w 0x2c3206ec88d12a2 0x224c1eb8bd51466 0x26044b6897f1e02 0x1ec46024309922e) (w 0x3c1c5ea83d70222 0x133444d891f02ee 0x3745778d9d08fa 0x1b5418486cd0cf6))) (q (q (w 0x350c0f98e249c0b 0x307e60f88909c4b 0x2dca5efcbdf1131 0x1a6c1848e051c4a) (w 0x39483686d50b1a 0x3816266899e8d37 0x1a6c720cf4d1309 0x1a6e83686cd01ca)) (q (w 0x253c4598a9115d9 0x22fc5488cf29c8f 0x3bb45764f139302 0x38b27a6cf13099a) (w 0x3bca716c8d7041a 0x2fac1118bb119a6 0x14d25d8c94f15da 0x199c315807f16aa))))) (q (q (q (q (w 0x1cd457b882d13de 0x2f543d987af09a2 0x25fc78088930c7e 0x3325aac98112da) (w 0x1fc29a84af0636 0x145c4f786670b92 0x4443d9853f0e6a 0x226c1118f0717aa)) (q (w 0x163423e84cd15da 0x2d545778d9d0b96 0x1b542c68e2d1762 0x391a5d8c6cd0b96) (w 0x572716c8d719ae 0x2fac7798041075a 0x7c44268827074e 0x253c716888d03da))) (q (q (w 0x80c42d415d83be 0x2a440eb88350252 0xeb60ef87df02fe 0x77c46b8cd71e99) (w 0x3504583853491af 0x2bdc40383ff161a 0x18fc5ea87af1452 0x25b44bf8f011126)) (q (w 0x27fc63d4b079302 0x7c442d8835074e 0x13340ef889b03da 0x57446b8b0713ff) (w 0x1b542c68bb103be 0x1a6c72086cd0b96 0x57636680e520da 0x1b3434dc903180d)))) (q (q (q (w 0x235e36c815d0daa 0x1b5436686d90d35 0x23e446b8fec8d37 0x1b64072815d11fe) (w 0x5762ae894e81cb 0x20b246bc55d01c9 0x113c34784cb0416 0x13bc3ce879f000e)) (q (w 0x1bac0bd81790a12 0x28a44048d570af6 0xbf461f87750eee 0x245c24c83d71552) (w 0x26144bd8931117a 0x11f446b85cb0b92 0x147433d858d0a52 0x5e636680e502ba))) (q (q (w 0x3940bc855d12d9 0x1b542ae897e82f3 0x20820bcc0e502f2 0x33745f08535063e) (w 0xbf461f8869110e 0x327c491417b9e1e 0x1cd4387817b10fe 0x3c3c6ab87b30efe)) (q (w 0xc7c415417b85fa 0x2b4483f8be10a6a 0x25e448a8ef707ae 0x20ca227c2fd1122) (w 0x41fc5f08535063e 0x266c48e83d715a2 0x113c787817b1132 0x19c45548cb705fa)))))) (q (q (q (q (q (w 0x30fa0bdc58d0ab6 0x2aa43d982fd0efe 0x245c780889317aa 0x5ec4c2896d12fe) (w 0x3940ae858d02f2 0x28da0aec6cd0daa 0x203c3bf8c87071a 0x260410583d7161a)) (q (w 0x26144bf8dd5122e 0x1b542c688d70b96 0x26120bcc15d0d9a 0x5e446b817b8612) (w 0x1b54366858d02ba 0x21340fb886e82bb 0x24442af855b196e 0x21e20bcc94f12a6))) (q (q (w 0x301a184c85903ee 0x1b5436688d712fa 0x421448d8cb6889f 0x57c7b485348997) (w 0x28a44088d5707fe 0xf5c31f8b0d100e 0x25fc48b89811baa 0x113c2ae898512da)) (q (w 0x77c36a86cd0b1a 0x113e072815d02f2 0x13be23e8f0f1829 0x13bc44881e510e5) (w 0x78444344ef950e 0x13ba347c869108e 0x79443c44ef8546 0x14d434784ef1132)))) (q (q (q (w 0x2aa465b8675063e 0x16342af855b0ce2 0xc7c151853489df 0xf5c0bb8aa9182a) (w 0x245c780889313ea 0x13bc4c2896d12fe 0x20ea0bcc1790b1a 0x173c84484ef83d6)) (q (w 0x7ac42b45cf9c6a 0x132c2e78cb7112e 0x5e40bd855f0ab6 0x1b342c6815d089e) (w 0x30520aec0e50daa 0x11f40bcc16d07b6 0x113e35f8e6e82f7 0x2dd455483291e16))) (q (q (w 0x172c4be820d0216 0x39436a86cd11ae 0xc6c79444cb82ba 0x2c346a08535079e) (w 0x28a457b880707fe 0x173e31f894f0f5e 0x75c09981391e25 0x8342e78d5702be)) (q (w 0x25b44a7897f1302 0x132c2ae85cb130a 0x39436a86cd0b1a 0x202413b44cb82ba) (w 0x1cb41d88725145e 0x39e45a28ef91dee 0xbf4196831d0a6a 0x175c3388aa9196e))))) (q (q (q (q (w 0x1b3433d855f0ab6 0x57407286d90daa 0x1eca13bc66d0996 0x2f540bb882d1bce) (w 0x25fc78088930cd2 0x9dc2e5896d129e 0x57436a86cd0b1a 0x2d544a742778996)) (q (w 0x163413b855d130a 0x57407286d50d9a 0xcb433a42778996 0x156c3388aa9196e) (w 0x2b6c55445cf8abe 0x173c2e586690216 0x253a2e7c1df0d9a 0x173c2ae8985160e))) (q (q (w 0x574265827703be 0x39436a86cd0b1a 0x17242238c0682bb 0x245213bc51d0ba2) (w 0x1d4c1eb8a6f1aae 0x20ca265c9f30c82 0x24743f682071a8e 0x5f46d385350996)) (q (w 0x75c03f815f02fe 0x132e0ef812903b6 0x217a2e7ccfd1229 0x18ac2e383910aca) (w 0x2044207904b076e 0xf4c1e8877f1452 0x175451287c10f6e 0x171e469899b0a8a)))) (q (q (q (w 0x57407286d504ed 0x5f472342778d9a 0x21344e58d4703ae 0x77c70a82051522) (w 0x420440687bd0baa 0x17444ad891107ae 0x19065df8d428baf 0x262c284864511d5)) (q (w 0x3e9c376827f1196 0xf5c6588c87161a 0x2c3431f880a8f3b 0x15ec320879d123e) (w 0x1f043bf8d5708fa 0x20243db88111452 0x1432320c5d50f72 0x1902286c91507ae))) (q (q (w 0x82c066479d8a8a 0xbf429a88330142 0x265c5df8305061a 0x2024286879d123a) (w 0x14362a285d50f72 0x369c48f8d471611 0x75c0be84cd075a 0x77c09484cb03b6)) (q (w 0xeb42669040875b 0x9dc2eb8e050a1a 0x151436a867b0b1a 0x17442e484af0b96) (w 0x1b340ae80e50a3a 0x24445b98bbe875b 0x132e2e8895b129a 0x245448e8f83110d))))))) (q (q (q (q (q (q (w 0x1edc3bf8a29187e 0x3a32286c5d50f82 0x132c36a850d0aca 0x1436366854505fa) (w 0x227c23e81f30b8d 0x14344cd89791246 0x19b455482fd0996 0x12642a286d50b1a)) (q (w 0x39428e85d10b92 0x132e1d686cd02ba 0x3764ad8b7301b9 0xf5c1df80df057d) (w 0x24740bb89b50d2e 0x20243208899118e 0x1dfc39a870f1452 0x17543e087b70f72))) (q (q (w 0x3747028d9d1c4a 0x163429483ad0996 0x151436a86cd0cf6 0x3760ae85d101ca) (w 0x42c149844f1fad 0x1b543348b751552 0x83428e85c9088e 0x42e36685d10b96)) (q (w 0xa3c84183a91de5 0x42041e784190836 0xafe2ea87b91012 0x3bca1d4c3a91cdd) (w 0x209c5f583a920d2 0xafc2b2884d0406 0xeb610685450b1a 0x2fac1d490691ff5)))) (q (q (q (w 0x42c1d684cd15da 0x5742e885cb0daa 0x42e06e80e50d9a 0x15142c69051057d) (w 0x34215fc5d10b96 0xe9c7798041064e 0x7b4413884d17d6 0x223415f81df03e2)) (q (w 0x17442e484af0b96 0x3e0c44d42bf8a3a 0x1edc51484cd12ea 0xea62c685450baa) (w 0x20cc18d82230199 0x27bc5f0853500fe 0x22644b981770cce 0x17543e087350752))) (q (q (w 0xafc4ff85450b1a 0x12bc06e810b04ee 0x5742e885cb0b92 0x39428e86d50d9a) (w 0x23fc34d8fec81bb 0x37447c80e50aba 0xc4c29a40dd8db2 0x42e26688fe81cb)) (q (w 0x17220aec1eb121d 0x10f421d8db50aba 0x5ea06ec6cd01ba 0x28c477c42778546) (w 0xafe77b80911562 0x20b21d4c6ad1795 0xeb67c788530402 0x199a20dcc1f12d9))))) (q (q (q (q (w 0x10ee29a87751356 0x247a21ec4cd12d9 0xe94752444f9af2 0x2c345198d56895f) (w 0x14367e5880e8997 0x3eaa2e3cdd71135 0xe9c46a45c9844e 0x79427743a7999e)) (q (w 0x172e4f0898089df 0xffa2ebce530a29 0x11f43d543ff8c7e 0x25b433388928c83) (w 0x5b41ea8c148cd3 0x25347ca886e8d37 0x21d40f288928f3b 0xbe23cfcf17122e))) (q (q (w 0x48c0ab47b9863e 0xad429a480b8206 0x235e1828408901b 0x245a475cc0d16f1) (w 0x247a4f0c3ad1d26 0x2e7c29a49eb93d6 0x20f40fb886093ff 0x256a277c68f09de)) (q (w 0x157c2f0468f95c6 0x2aa65118f2a9467 0x265c44d8fc11035 0x2b467f986e69037) (w 0x3592139c2731981 0x2fca56dc3250656 0x2b8e29f854109c2 0x2102583c1811571)))) (q (q (q (w 0x11f45774b459522 0x9a61348ddc95df 0x2612577caef096d 0x2aa45864b558b96) (w 0x2ec615882449553 0x24725eacd3d05d1 0x178256ac86915aa 0xc345494be18432)) (q (w 0x205a606c08517e7 0x226260fc86103f6 0x3bbc0ee46ef8dde 0x2a4c4464c9f83ae) (w 0x14dc1c24cc19222 0x66e0cd8c1e8a6f 0x307e65b8ea70bb5 0xe2c6c581350489))) (q (q (w 0xe3419d8aca999f 0x2b2e1388cf90716 0x21a266bc02b1da1 0xd148454cfd841e) (w 0x14de29b869e9a87 0x3b0a0bcc59d02f1 0x5b460a4d79806a 0x367659a85d8982b)) (q (w 0x20a2516ca2d192d 0x2140e34dd79e8a 0x33b60158cec9bbb 0x1baa6f3d07101e5) (w 0x13344c14e0587c6 0x389636989a09c2b 0x2f2c2d2836f1d6d 0x38d603781b49c5b)))))) (q (q (q (q (q (w 0x264460fc5b1183d 0x15443c54e41928a 0x82c5c64e478a9e 0x169c2c9887d12ee) (w 0x39be2ae8be0971b 0x256475484cd1306 0x264463f85d89cf3 0x89c27f8d689d27)) (q (w 0x1d5c1978a470436 0x177c03f82eb018e 0x2e9447784bd04c6 0x18245ca82fd05ba) (w 0x301c4418a0d203a 0x159c2f5867717ba 0x2644749855d1992 0x358227fc615128a))) (q (q (w 0x196c5958df31ce6 0x264430a84ff183a 0x26b464344ff928a 0x18c4ea4ba593de) (w 0x15744a28c079bce 0x1dd461f4e7394ea 0xbf44ff4e939356 0x284c7958ea5871a)) (q (w 0x392a753c3e316d6 0x366c375890906ae 0x248465483af079e 0x308c27184eb1d4e) (w 0x28bc53788090eea 0x2ffc03f872d1356 0x39a425e89770232 0x21f458f8b1910ba)))) (q (q (q (w 0x26842c6856d0ae2 0x237c2ef85e11f56 0x13fc4ce89451322 0xbf418389fe89d7) (w 0x41f467188ee93ff 0x25146318b9f1b36 0x98c7ac4b19873e 0x23bc19982eb19be)) (q (w 0x25144ce883713fe 0x380a66fce5100fe 0x2ac67c827119de 0x1cc43aa8b1919be) (w 0x46403f8e51038e 0x27fc44e896910ba 0x25144ce839f106e 0x242414d8c3499bf))) (q (q (w 0x25144c88e7f1502 0x18fc4cc4c3592d2 0x184471386dd0cde 0xe7c4ce90291696) (w 0x2aac3aa8b191342 0x2a6c0e382630e62 0x337c61a88ef0106 0x217408c89a1075e)) (q (w 0x20dc4ff889d12d2 0x2c664a2899d073e 0x30d629a82711ecd 0xfac4cc8cdf1e3e) (w 0x1b4c36789771212 0x20dc4ff8b190da2 0x2514365839f045e 0x13ac0ef84ff133a))))) (q (q (q (q (w 0x27fe44e8e7312d2 0x25dc4848a890e21 0x2422388c6d10da6 0x2a044d583c716f2) (w 0x284c206807f0eea 0xbf438889a107c6 0x9c45cf81110706 0x1c4643e894519f2)) (q (w 0x2edc4bb86df1211 0x36746b44b1997fe 0x21740e985710456 0x26443ba89ab1632) (w 0x77c38888ef128a 0x2274739896909d6 0x1c4643e89ff1242 0x2ffe1f18e251511))) (q (q (w 0x2c6442e4cdf90fa 0x1dd438889ab074a 0x39cc4b484eb03be 0x102a388c87d113a) (w 0x2c662068f2b1d4a 0x27fc4908cdf0e22 0x13fc4ce894510fa 0x39cc4b484eb03be)) (q (w 0x397c7444711913a 0x2a0417c89ff85a2 0x284c29a807f04e2 0x3b4c7134ce3938a) (w 0x2a4c3e1838d1dea 0x31b4540807f0156 0x1afc2ec4d9b84e2 0x2ecc5068b9f196e)))) (q (q (q (w 0x26446cd8e5f13fe 0xc3467183cf128a 0x13fc4908837133a 0x30c26b806c9b37) (w 0x1c4c13280010072 0xb04380824f0e86 0x1cc438b875505d2 0x71c54d83590722)) (q (w 0x366c477808315fe 0x20dc08c830d19c6 0x884112892110ba 0x77c38881a3044e) (w 0x263c739896909d6 0x227427f899d119e 0x1b627f8eaa8073 0x2ffc50940c38072))) (q (q (w 0x89442e887d0232 0x2440ef80c30456 0xc1444e803912b2 0x13ae4b484ff133a) (w 0x189429984e30909 0x184c3c5866f0a92 0x114425b84c9098a 0x1f3c3a182650002)) (q (w 0xb0438387010f26 0x2aac3aa879905d2 0x1cc413c83590f46 0x3cc45098a930e5e) (w 0xc1404881191ee6 0x9e41ac8a4a88a3 0xbac206840f059a 0x2aac3aa87750cde)))))))) (q (q (q (q (q (q (w 0x121618287311356 0x112c35a85bf0bc5 0x4440ac852706ea 0x1b2430884851eba) (w 0x74c1d285711ede 0x25144c8845110ba 0x26744678943131e 0xe44ac809109fe)) (q (w 0x5662758969113a 0x74c2b88cb70bc5 0x79442e887d0a4f 0x25144c8815903d6) (w 0x21f20acc4eb113a 0x77c0f285dd1c82 0x152659d815889d7 0xd641ef83910e0d))) (q (q (w 0xec21efca131526 0x1c1422688ad00ae 0x45c089854102c2 0x15e04883df0222) (w 0x2cd430884851ad1 0x74c1d2822b1422 0x390443e805710ba 0x250c4c789451322)) (q (w 0xe44ac8091119e 0x1ae427f899d060a 0x5642ae84eb0a52 0x5645d78549113a) (w 0xc447578aa280af 0x2e7c3628383026a 0x566649827119f2 0x1f0c66781351a45)))) (q (q (q (w 0x5864a28e2305ea 0x56418883991ac1 0x31dc64981610186 0x9c44a289910aba) (w 0x1b12061c0570a6a 0x17aa0acc3991c1e 0x9cc17a8d81055a 0x18dc30741618622)) (q (w 0x2466b803315be 0xe0c2b88341027e 0x3bd40ac8cf9173e 0x14d413889450732) (w 0x2e7a1efc0c300ae 0x5846b083a3062e 0x11920b0c271128a 0x9a42b68cf90066))) (q (q (w 0x3602134cc930746 0x389c1688cd71d8a 0x13ae1388cf9173e 0xe94606811910b9) (w 0x9a46b084eb071a 0x25a41ef8161106e 0x13fc4ce89450186 0x14d401c8959113a)) (q (w 0xc446b040c380ae 0x15c45998b9f02b2 0x7bc42e8837074a 0x14d413880c303d6) (w 0x15e44e894500ae 0x25145cf84d11abd 0x2672061c921073e 0x39a479843df89a2))))) (q (q (q (q (w 0xbf41318ae50222 0x32a420e8cd301d2 0xe7c1ef8837045e 0x248436580c311de) (w 0x256427f899d00ae 0x3582061c89d0072 0x18bc654841d05b2 0x275a1efc39f045e)) (q (w 0xe7c2098cd107da 0x30c1ef8ea887db 0x13fc4ce80571242 0x117473c40398072) (w 0x26742ae813b0a82 0x1b202bc03909fe 0x2062061c03917c2 0xe7c5818a0900be))) (q (q (w 0x98c53544138436 0x7dc3e183e31b1a 0x1fc04a83051342 0x76c47788df10fa) (w 0x8644fd885517e2 0x2174209892100da 0x264406185711656 0xe427f899d128a)) (q (w 0x3fc27183568187 0x26842ce8e05192e 0xefc15189990d9e 0x28a43928809077a) (w 0x3cac3ba87770eca 0x24245448a8111de 0x644032897703ee 0x2543f5887d02be)))) (q (q (q (w 0x267410c8a911692 0x1f0c02b896909fe 0x49c42e81370262 0x30c03680ff8072) (w 0x15262208b3c80db 0xf7c3f5805b07ee 0x10441f68a911692 0x86c1cf8ca9083a)) (q (w 0x49c3e1806d1242 0x264406181370262 0x3d02036c03909fe 0x86c1cf88190152) (w 0x3fc0ed40c3928a 0x30c49082190146 0x1f0a07fc03900da 0x76409b813113b6))) (q (q (w 0xf7e01c806d03b6 0x98c8028cdf14d5 0xe946c68e5310ba 0x2bc47788190f86) (w 0xf7c03f80b30152 0x3fc41b830d128a 0xe403680c31242 0x25da1efc4ff133a)) (q (w 0x26640b683ed8db6 0xcec484875f077a 0xe241c58c69071a 0x23bc3e18a6b04c6) (w 0x2cc05481cf015e 0x1d94467894300fe 0xfde0ef840d0eea 0x167455f875d17ed)))))) (q (q (q (q (w 0x1b3c04089a1000e 0x98c4cc82a105d6 0xe2c3af83bd077e 0x3d41c6890912ee) (w 0x57c627818d031e 0x250c069813103ba 0x1dd43b289c3119e 0x337c1fb81df081a)) (q (w 0xc341ef820f10fa 0x24844ce80ff106e 0xe403684ff0186 0x18962f5860e8103) (w 0x9d423086b98dba 0x2422388cc670e03 0x14d40af818d1596 0x77c098808103ba))) (q (q (w 0x83c43e8cdf07ee 0x3fc41b830d07be 0x13fc0618921133a 0x2a02040c03900da) (w 0x1c4e1388e2313fe 0xa8c32183911939 0x19bc28589990ebe 0x190e4678943131e)) (q (w 0x1c44040850b0f85 0x1d4238bc03900da 0x266430482a304c6 0x190c30887170bd6) (w 0x1dd43b2821510ba 0x77c206877b1556 0x2043e1871311de 0x21f466f83f70e22)))) (w 0x20dc18683df041e 0x30c07f8921133a 0x20627f803900da 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458075442046894512341031),(2,472924145463132199),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(20,138551417905199),(27,113809722318983),(28,133056007749746),(31,65289410570967669760229511),(35,534850550051387489403358281862),(38,106113476075567),(43,133056008216690),(54,133056008142962),(62,117660630597718),(64,133056007389243),(73,118211392823435),(79,76472675437228434505547921),(93,927837191354318991),(94,1026919683100868776),(97,8929237555403988131954),(110,1094496220117393614),(114,132503030833198),(116,12685058214),(121,7969961827574884679814),(126,7932883666001871388806),(127,133056007643250),(130,64383048328715367900954771),(133,1008908578696323130),(135,1013416029702004872),(142,212945635287595744712930181126),(167,55919313131750608111542412),(170,55616380669045303061651592),(172,14496997542),(174,878307482668359705),(176,73147908220989103787876466),(177,1012654900665982928595003260938),(181,837748703112060986),(183,123615100291544634567647238),(186,15168053417),(188,4612095886679368613917),(189,309517351981630540618521722909),(205,711654512695713825),(206,64080595611984007657504902),(215,1013430876867133593),(230,1067478468093370536),(233,1646745),(260,87421711761561),(278,1013428676367556761),(281,8670902071379134398598),(287,710612040883680386502258581518),(289,873790146729820294),(290,873792345753075846),(291,873796743799586950),(292,124804368777350),(295,14905419600110310195234),(296,873793445264703622),(297,873797843311214726),(298,86446239720617418101612558),(304,107214464712872),(306,161630893957126),(308,1013427577728393385),(309,8412557571908487667847),(313,96768768483463),(315,309517351981630540618521763869),(325,720663362091008139),(331,128103306305670),(332,70124486732194071539032209),(338,17780452848009533727295386665674227718),(339,10994736881380184383498),(347,6862972516324592582815),(348,1053937981860438154),(349,1053944578930204810),(351,36224627250554478699085940083839459357),(356,25942769225122153478127861994331950864809295323162),(363,12952805423),(388,8633778871607937736737),(389,123616834470152191827386402),(410,1080969475564880016),(411,14497022057),(415,1378164161628233746),(423,1089973376486105234),(425,16174817455),(427,526983834202693650),(429,4612122915974116933661),(432,63140865383266934065693321275441217602),(443,1053939631262097546),(448,963872585375948886),(462,29319808829438023770046493),(467,76169447853639547732762748),(468,133606837780661),(470,1008889889078911009),(471,138554707026089),(472,14508844018487257410519054),(481,7121285486749288890539),(485,842269348727054478),(495,133056007766130),(501,133053860495529),(502,133056678477914),(511,896306371543924372040243961903),(512,37782510941182860168790047),(520,1026926830597578927),(521,1013416581739569302),(522,74054971570132142487961751),(525,8265123235304366096417),(539,34458075595187425932542018),(541,97022716900882642953830431),(542,1008926170882457679),(544,9298172442926029996188),(551,1080987068757311552),(552,153824246962976746927433349173097615581209),(553,1468216364308684806),(562,963883583378350214),(570,932341339932188702),(573,57491443542417847953778846112267059206),(576,1089973376754507945),(577,262473514573395310948597170186),(578,47688346518590823294319864693911650318),(579,8412728727938801459403),(587,1053962174002225356),(593,262466865149147846887761592326),(595,1053963823471059151),(599,14429864089),(613,309519165923766794971609792538),(629,599227664146405793575218831533),(630,4612208486017445355549),(631,864778000343957537),(637,1089990970954121427),(638,981902380739747986),(639,133057082040434),(640,1089990970819895442),(642,8855401009271242760281),(645,129206509101195),(646,1715904447336759322),(650,968361891486384273),(658,465519862336850895076083253388),(659,8412728714191080497305),(666,1425454),(667,73753441132045579616452786),(676,343042014815730608744134884917125695242379),(682,8412728726839155589314),(684,8412692696941886718105),(692,8302030247994227081244),(693,1026940025743884441),(697,133605897846934),(700,139102717935797),(705,8966104026902922125513),(706,932333094467510411),(707,133055739748507),(708,986406529786888339),(720,123314123386407213708361757),(721,8412728728487684751520),(722,16175005880),(729,792713258406576143),(730,66196547657538609962229900),(731,1139543208419901470),(733,123709823328401),(736,8412728729036769198237),(738,9335079443521531822237),(739,8855491084563197567006),(740,1026944423119298717),(741,8855491120847081283680),(742,932353984919879819),(743,8043645190835213647905),(747,968361891486474385),(749,1089990971088363721),(755,23757471843),(757,16242262243),(759,131955757572208),(766,1876184),(777,197919140020264),(779,76171218993309590941819074),(786,133056612057254),(791,106114214789265),(800,109412398870107956041179215),(804,8855446074956612452486),(805,13429788191944845393964),(806,9335016373882610393174),(813,16980517069),(815,1085484071449395373),(817,1135039063399416012),(818,1135039063399415980),(819,86441553765684210439553055),(820,5801323809674264364125649811922976),(821,1135039063399170220),(824,1974501),(825,119310837670039),(826,711654513233231905),(828,833261049490890890),(836,9335133471322622247056),(839,9298086840439994327101),(840,7896044216647773003834),(842,134704335896755),(843,12765561280206010277919),(845,27808651491859996669722653),(851,1675403390463148084),(858,1135041812513849524),(860,133054196048038),(869,15101075609),(887,8634058098081557733406),(888,6493952051612128206984),(889,16174620817),(890,118761685713049),(892,14351864145614343323654),(893,65288783224021183625658416),(894,14499438098204019736582),(895,289712427748039057264408543284),(896,133054800027783),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(900,9039985566143269421200),(901,1445717610041507888),(902,1292559484488826894),(903,3547451),(906,1026944423119003793),(908,10219946622982417875010),(909,8634085150470546735193),(911,3449113),(912,3547417),(914,3416349),(915,14206428078128464511811598),(916,3547421),(917,3121439),(921,963869287847886934),(922,3547423),(923,14499591230488700059682),(924,14647165183078376472610),(925,14794739135668052885538),(926,14429913241),(927,14508844000472858901004305),(928,720663362091032723),(932,11031603344631304355874),(935,3350827),(936,19647258394225192691089440),(938,3481903),(940,3547439),(941,34458075442046894512341010),(943,18943669321190374361728578988364128290),(944,15100797081),(946,3383611),(947,1950091627960090666),(950,1445673074652561422),(953,80273610948675),(959,3547457),(960,3285347),(961,2028448957264014187361744988487686),(962,27112915030),(963,8633913992795529773222),(964,14942313105852063088706),(965,15052993570294320398402),(966,3318087),(967,96768164479022),(968,29319845736439718850330655),(970,3383631),(972,3481935),(974,856720401243413320762238025787),(975,1008911880251736097),(976,3383639),(977,3449175),(981,13356005721448725102666),(982,264946977058585738679398121486),(984,3514715),(986,80273610948709),(988,1085463728604979342),(990,3514721),(991,711649014735487006),(993,1089951383434608754),(995,1134986279256989793),(1000,2974017),(1001,32644945066125572801159182),(1003,32342381650910976496189482),(1007,1080944184179867760),(1009,11806353092076122865689),(1010,702641815480746012),(1013,986376289995858059),(1014,1053922586415644778),(1018,35365286459720864111280180),(1019,1080969473349263407),(1020,26296350451642499535708185),(1021,1292566082363998234),(1022,11585118278274758623261),(1023,968382784086392978),(1024,1999017),(1025,15100805213),(1026,11806208973589243494429),(1028,3416445),(1029,65289927079803932852248712),(1030,129204093018158),(1032,3383659),(1036,873799493518352522),(1037,2676407964343780667517497733288232014229774350),(1056,684627416971264024),(1057,139101174407328),(1066,87971601719431),(1073,282270278151781429998077952006),(1074,85222285762590),(1088,12349259815),(1089,1135039612953886923),(1104,13893156879),(1106,837749804301860922),(1108,864771402066083904),(1111,1135030265225281660),(1113,927821796849270862),(1115,14315123807345938333762),(1117,981864992377716826),(1119,1008886590141939808),(1121,1053962173465329862),(1122,11585302958295141015578),(1124,16309223605),(1126,1135039612953886924),(1128,1292583126337929242),(1130,1135006073687965820),(1131,11806425149670160793647),(1134,9039931538342447481026),(1135,1139536065151385760),(1136,12349259822),(1137,15168299143),(1138,1089990971155439762),(1139,129206509478086),(1140,72846340947973834312057026),(1141,160950341171361675045633237014),(1142,133605160050835),(1144,118761685901459),(1179,123617277192009961460531234),(1219,1008893188151312417),(1233,1094495120471548102),(1234,8264925050529462878257),(1235,14430126215),(1236,864786795631353905),(1237,3383583),(1238,2629919),(1239,13892935819),(1240,7084382987553988771984),(1241,1292568831210160160),(1242,10551947470165694996502),(1243,113813010899089),(1244,1292568830941724704),(1245,118761685901447),(1246,8264979067335235330075),(1247,133606435135689),(1248,113813010768017),(1249,3383599),(1250,2398346971400487747601),(1251,1589849285690908694),(1252,13893189647),(1253,968361341193633816),(1254,87421308977176),(1255,842260551761551505),(1256,594245071879327059109264850984),(1257,11946606649),(1258,14430101706),(1259,1135013221654552753),(1260,113813078196363),(1261,13892804747),(1262,129206509478030),(1263,1058448728514674830),(1264,1008911879848984609),(1265,34156139369243293977493518),(1266,11806425149669892284448),(1267,8855419025868775497821),(1268,2482463),(1269,8855301932278463569979),(1270,132505581248717),(1271,10551947470165694996494),(1272,39881627086777164891029225775240962187),(1273,11142315338119512449038),(1274,1008911880251637793),(1275,932354533937037328),(1276,981898531575644246),(1277,1013406134097330321),(1278,118208171557006),(1280,11806479192865622130736),(1281,109962371203209),(1282,1364608281359892494),(1283,1445688469694529562),(1285,9335137988668561154249),(1286,15571108015),(1287,1017919076418715694),(1288,127557778735257),(1289,19647258394216945615552526),(1290,37783211944481459865616416),(1291,15100805273),(1292,968361891486449817),(1293,16175087814),(1294,87971601793177),(1295,932341340871843994),(1296,963850593868234838),(1297,3121473),(1298,29319845722916825407553568),(1299,132504104542368),(1300,3383643),(1301,29319845736440270149648410),(1302,11621863147636018077725),(1303,3416379),(1304,2580767),(1305,123709487841433),(1306,1134987379708313724),(1307,118209849327775),(1308,76169447916704787734986908),(1309,9335079445721964413122),(1310,139103322202272),(1311,34154552733070276633559054),(1312,15570878639),(1313,11946811542),(1314,1080987069696835662),(1315,3514655),(1316,134154848501913),(1318,968376734893326470),(1319,123709555384477),(1320,139104530137272),(1321,869282149525782664),(1322,8412584596254762442905),(1323,120411020517523),(1324,7084265876919165763648),(1325,968356393055764614),(1326,842260551895662682),(1327,842269348257251467),(1328,14430003350),(1329,932341340804694166),(1330,133055269830720),(1331,133055941099616),(1332,1085473625686343855),(1333,19647258394225192422604814),(1334,986406526632845459),(1335,3416411),(1336,626470808303217831553005183170),(1337,138554102481008),(1338,14430101646),(1339,139104530268376),(1340,2744607),(1341,128107466850390),(1342,7637843854910089724038),(1343,716158662683549838),(1344,11745443982),(1345,68917073707743966135894176),(1346,13892968587),(1347,1134992872366907451),(1348,8929061886975671803965),(1349,842269348726947979),(1350,129207046365389),(1351,1597606),(1352,87421711687819),(1353,19647110820264355939139598),(1354,783706608773414958),(1355,8265123215508995563547),(1356,842269899086766219),(1357,14508844000472858901004302),(1358,9334975834338937225364),(1359,15570739350),(1360,972895731307430035),(1361,134702658117778),(1362,1876152),(1363,102816686481555),(1364,309519165923766780676683456544),(1365,3481969),(1366,1135030266030686301),(1367,13892698247),(1368,94905289007684416478355482),(1369,19647110820272602746191886),(1370,16174678125),(1371,716158662750707862),(1372,968361341596418201),(1373,6936818040514165268627),(1374,1695939),(1376,7969898772231695442056),(1377,7932901688646181142558),(1378,134154714284185),(1379,104576695564619044209549341),(1380,113809588076679),(1381,52896038924129104346480666),(1382,1135040162575352020),(1383,2028404384168011861222355525255174),(1384,940906974040069923420387377230),(1385,11142315338119445266446),(1386,38883813485617791311710777597212483598),(1387,19647258394225192691040270),(1388,1711502556964683836),(1389,8892168412026620747834),(1390,8265127720761850642528),(1392,16175136817),(1393,534855082268526168386226962446),(1394,12685058198),(1395,309519165923766777377276010522),(1396,932333094467453063),(1397,118211393175753),(1398,131955220938849),(1399,827016490425324027076103684110),(1400,3874140543242431954978),(1401,277331515939561726010775109666),(1402,8412728714190879137937),(1403,3481963),(1404,32644945066126123295170586),(1405,133606233538739),(1406,3416427),(1407,2398328957001978265617),(1408,20771479611373918284407259527203119136),(1410,139103322202328),(1411,968376734893449369),(1412,1080959577744744497),(1413,1080943079768596527),(1414,14020088508102268911676),(1415,68917073721254765286047891),(1416,15369773271),(1417,15101239507),(1418,1080969468987310097),(1419,118211393175694),(1420,11806789967628592447520),(1421,7084252354570109820987),(1422,118211594215559),(1423,1026942225639629000),(1424,16980066473),(1425,1080969473349509184),(1426,8855301946026721869968),(1427,8929206034605582499975),(1428,123709823377565),(1429,1026944424662892738),(1430,10066747431),(1431,7084387452663326171179),(1432,1026942225236975816),(1433,14496899225),(1434,8412728729038447247554),(1435,1058442130840731787),(1436,113812541137055),(1437,15101255840),(1439,720663361889640587),(1440,594267439737468380210417491995),(1441,132506990739505),(1442,48060594291948071934803992),(1443,1657522582549143597),(1444,1013397337668722827),(1445,1135040162575163572),(1446,133603213492374),(1447,1094495120471548054),(1448,1013412731167121555),(1449,1089995919091949766),(1450,9298240005718076661856),(1451,9298212957725321977899),(1452,18777373921608059592012752877174996998),(1453,10551929440923711389721),(1454,1080981572138696790),(1455,70425832635282603967086726),(1456,18136064199188913963876366),(1457,8891893644063322628128),(1458,123709823656081),(1459,4612172457219889520669),(1460,123709488251030),(1461,11806479192865420607517),(1462,1974448),(1463,869298094524833945),(1464,2028466291749516060052333485178886),(1465,8265069192108837552161),(1466,9298244509318241878237),(1467,1135040162575163542),(1468,10551803340134145040406),(1469,1292601819780579388),(1470,981871590654828571),(1471,60452784991338113027678348),(1472,118211594543254),(1473,37782916774043986778587184),(1474,7637843854910693818512),(1475,262466865186225991416331452422),(1476,788217356233130129),(1477,932332544308986001),(1478,599211039165649095810855215197),(1479,5866771764703841624203),(1480,128108340125846),(1481,932333094467485841),(1482,16175087785),(1483,139103254167648),(1484,9039931532844889342146),(1485,932332544376094859),(1486,1085484071449370769),(1487,106664977367215),(1488,134705275666645),(1489,123709554892945),(1490,309512515282083774287235506190),(1491,1932094823784398874),(1492,123708011675801),(1493,15101296673),(1494,139104530268344),(1495,15101296855),(1496,7158178969948368552070),(1497,15168299209),(1498,130307229155533),(1499,86441406101644783734988825),(1500,97318121816214),(1501,133057014841456),(1502,14161477779),(1503,309514329630174497402702397472),(1504,15168118953),(1505,1851561),(1506,121198982830940527811690562),(1507,8560307181378587918530),(1508,5387097863744826253409),(1509,16376537304),(1510,12953370774),(1511,873792346625597578),(1512,94904624852840169098043423),(1513,132506319511759),(1514,91281500151110780208930858),(1515,15101239456),(1516,118761685926095),(1517,4612203982417885093917),(1518,1974508),(1519,8634085138376321482785),(1520,123709554942097),(1521,16376332481),(1522,1058442130840871051),(1523,133606837780693),(1524,8966090515553747280019),(1525,106114483200145),(1526,27808651527870649867649046),(1527,87421308977238),(1528,123708816728209),(1529,279794095989244148338743451662),(1530,282280554205720108030715330578),(1532,127558517186767),(1533,1135041812513890484),(1534,41875611087040486634792030763651694639),(1536,133603012108435),(1537,133055269683246),(1538,129360597014754399646646298),(1539,972895730905137295),(1540,968361891486376071),(1541,940939013525403965817992208413),(1543,19647258430245742634549270),(1544,269902967976462551764787347462),(1545,72542670448848202592682128),(1546,27808651491857247890653213),(1547,1445724207648178236),(1548,118207567044691),(1549,14497022069),(1550,16980443317),(1551,73148424815414103248486557),(1552,932332544577454225),(1553,12765709898993713274909),(1554,106115489833113),(1555,544757697290793403921059741836),(1556,87971601793171),(1557,29319845722916825407553565),(1558,15571107879),(1559,972895731106177177),(1560,14020088509751939129436),(1561,8929206035155875692742),(1562,1053956124741582894),(1563,9298262518767874957491),(1564,15168364745),(1565,1085495067303846033),(1566,1026919682631073959),(1567,11806479192865622065184),(1568,72846451646456524241912001),(1569,37783211944482009621430304),(1570,10883876259756947619846),(1571,15168250022),(1572,8892389114799862595777),(1573,29319808829428677921341469),(1574,118761685434503),(1576,138554640253129),(1577,133603213639846),(1578,1026944423790395552),(1579,869297544769175725),(1580,8412710713539151020189),(1581,118761685508231),(1582,16174784685),(1583,133055269535772),(1584,133055269552158),(1585,12953551024),(1586,1089973375546343570),(1587,133053390512263),(1588,102815478497427),(1589,14430052502),(1590,932341341542989959),(1591,132506923630797),(1592,11585037196439035723823),(1593,1026940026482163906),(1594,87971601784974),(1595,14497276039),(1596,8560307183028392280258),(1597,106114684551321),(1598,9298249011818089128152),(1599,9298249016765891453144),(1600,1135040163179331785),(1601,15571026073),(1602,932333094467453073),(1603,11806479192865622130720),(1604,1049457474863038614),(1605,18777373921608059592012769921887248418),(1606,1135041812513849533),(1607,1288112508703596558),(1608,15571026089),(1609,1769641),(1610,7969754636150751019153),(1611,12765561280206010277917),(1612,15101263965),(1613,124256626532487),(1614,6368958896100940945220405467365416),(1615,554655172496268449266531500182),(1616,2535585954170733696622377113436174),(1617,111230178284951948858630252),(1618,124808999395466),(1619,14020088505352482938909),(1620,12953551008),(1621,133057014005847),(1622,309517654212968340240143351840),(1623,1445681871819456526),(1624,114859759342597481028821024),(1625,37781330205425513064038426),(1626,122407096840658888262115334),(1627,8412728729037172129949),(1628,8412728726288393060509),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1631,594281947880267333963476230187),(1632,4178651795082777512440015679045646),(1633,932356186829086859),(1634,133600864059416),(1635,8633913992245169733770),(1636,72846451646456524242100418),(1637,127558516859049),(1638,1013397337870123150),(1639,64986920942723869862838410),(1641,106115020095645),(1642,13577366650333239771184),(1643,96218677174407),(1644,869295894964723857),(1645,96768768688297),(1646,94905289007702009469853725),(1647,1089956879381569597),(1648,10551947455322220896270),(1650,13577312604388730609711),(1651,1080987066475610142),(1652,139104395583661),(1653,19647258443765338347929626),(1654,1089990971020664967),(1655,873796744135131270),(1656,8633913992245169840270),(1657,1008885488952279119),(1658,67706967066798644435615823),(1659,16616688737389691836617105506075492358),(1660,12349464726),(1661,4624869764775942602002249773301894),(1662,8301899612819110232092),(1663,8634085085593119088683),(1664,133605696028768),(1665,11806208973588706598929),(1666,601704451251459232262926942358),(1667,1008926719497068587),(1668,32340979549720044529565710),(1669,968376734960574611),(1670,67705712670180088998838368),(1671,124259244040358),(1672,113810192195719),(1673,73450656243293413999018188),(1674,9298167906338033598497),(1675,9298140883638609731611),(1676,8855274904080005603375),(1677,15369691343),(1678,1085473625619234989),(1679,127557778923686),(1680,15167774855),(1681,972895729025728659),(1682,932325396946477086),(1683,716157012677836886),(1684,130873008645351149733797930),(1685,873799493921005706),(1686,9298244509316563935374),(1687,16175087782),(1688,8043618171438351753274),(1689,68917073730261963869634699),(1690,720663362090942603),(1691,927843787484307514),(1692,1080977173152276544),(1693,1080987069697228864),(1694,927828394320977935),(1695,1008911877231206464),(1696,1008919575893254240),(1697,1094475876534681768),(1698,279794095989311702883513843726),(1699,87421443252359),(1700,1080987066475077662),(1701,1080987069696950302),(1702,125907906732129),(1703,1080987070234214486),(1704,7600896314770914394139),(1705,8855274911783164182555),(1706,12987070831177165439005),(1707,12765628834750780792858),(1708,708174246322318525155548987471),(1709,7600923311624432263215),(1710,7600923336362504347663),(1711,8929021365024385925136),(1712,1089970077414260850),(1713,564559297937638673671957897362),(1714,837768498281513018),(1715,8412526042313250930856),(1717,837748702038319162),(1718,927828394321518622),(1719,810742502202261534),(1720,711647913545687070),(1721,864790096045736000),(1722,927847083938414609),(1723,927847086019190848),(1724,13356171399),(1725,7084337941660231131200),(1726,7084391984856363483200),(1727,864770299802542144),(1728,1017931177355690118),(1729,133606434980006),(1730,133606435258534),(1731,1080969473349656640),(1732,101716571013289),(1733,118209446797447),(1734,91270203826323),(1735,6862977020473640075402),(1736,9297870667660967288857),(1737,8855148809893817745441),(1738,1008908580776976442),(1739,8264857502583775559738),(1740,837748703112208442),(1743,1080983771161567322),(1744,1089984369185931361),(1745,968361891486474387),(1746,8412728725738905682080),(1747,58034896418080613427060769),(1748,10551803339584254976022),(1749,131956429406352),(1750,8929061902373264654450),(1751,968361340858089606),(1752,76473561164692741804105885),(1753,1017931727178768531),(1754,14497276099),(1755,134154915733671),(1756,968361340858146959),(1757,68917073739262014017183889),(1758,1089994269488848943),(1759,510083890325488161882828259462),(1760,1135040159957786793),(1761,132503836229813),(1762,1089950282312196193),(1763,1090003060883603553),(1764,132504104706229),(1765,2957607),(1766,927825095786635288),(1767,927825093705531409),(1768,15167963241),(1769,1080987065535692879),(1770,1080987069696835680),(1771,7895918111459421577231),(1772,6457072074813548388382),(1773,127556369473702),(1774,10551893412126692392977),(1775,8892141388779454971934),(1776,15101263905),(1777,8929061897423448850567),(1778,282282671080404632231871774751),(1779,7969961827574884720778),(1780,8892141388778314014750),(1781,65289410570967669760229521),(1782,1139516821147680944),(1783,16175169712),(1784,132506721837225),(1785,16175005865),(1786,1135041811104358579),(1787,4868357726708106529163214493966366),(1788,139102583504926),(1789,1139516820207960209),(1790,9298140884736309698590),(1791,106115422879917),(1792,68917110610238761711534248),(1793,12953469094),(1794,14020088509750529499165),(1795,132503836164269),(1796,15571026113),(1797,8080547694432385982598),(1798,873801144060690566),(1799,134702523916454),(1800,972895729965547670),(1801,675620217716523094),(1802,1089994262777307215),(1803,5801363422547628973613459480379424),(1804,8302021236950171861131),(1805,12349472943),(1806,8929233021562488823895),(1807,129206509232267),(1808,1139516820946280621),(1809,96768768655499),(1810,133053457334386),(1811,1089973376754548902),(1812,133605897994406),(1813,133605897994415),(1814,1135040163179331795),(1815,133057081778345),(1816,128104850071694),(1817,12987070831177367224352),(1818,66496823744058005491163275),(1819,623989788998456924400863551535),(1820,123709756276893),(1821,68917073748282960992985282),(1822,123709823377553),(1823,139101174407344),(1825,8744810635517526139046),(1826,118210050850963),(1827,123314123386405014953541657),(1828,601696894136758918143689146432),(1829,11585118260681968443421),(1830,68915671633582329186009230),(1831,8892384588107202551974),(1832,12349202567),(1833,87971601817747),(1834,133601804148883),(1835,73449327879534231757643840),(1836,13356005721448725102634),(1837,4624867290104531573915252033724550),(1838,7084252339176946802713),(1839,16242204843),(1840,1080987069696835697),(1841,7121168378859754864656),(1842,8412728726838350250144),(1843,101165808476307),(1845,133056612335814),(1846,106665581338793),(1847,123709487833233),(1848,60453412140101473727029387),(1850,7158124917955404873866),(1851,127556033904821),(1853,113811198763143),(1854,7158165454200341872774),(1855,8412589102054688358575),(1856,128658095644851),(1857,12349489327),(1858,132502896582795),(1859,9003020035797189853336),(1861,87421510377614),(1862,864778000075071521),(1863,123159664549984),(1864,856725237389638869256136818714),(1865,10588994084000791658528),(1866,13355924648408021327914),(1867,1135039612953886861),(1868,8043492070650799120522),(1869,62266173752288553118916752),(1870,1058442681200779430),(1871,37783211917454912755327005),(1872,747778050492341194612722188326),(1873,132504104689837),(1878,124806650757288),(1879,1026923531391565992),(1880,7084387477404552478753),(1881,8412526040113757872262),(1882,869297544769167533),(1883,1135041812513841332),(1884,702640714290946076),(1885,11031603362225638146114),(1886,716158662750658705),(1887,8412584595155989176465),(1888,6936818042713054355603),(1890,16242204859),(1891,65591568229887283272237190),(1892,1089987120783999126),(1893,123314603015258981706301506),(1894,8302012201159990853766),(1895,1135041810500378803),(1897,846779546632274067),(1898,8855148803289835233310),(1899,118209849475219),(1900,1026923531727110294),(1901,117658348314654),(1902,16174817449),(1903,133601266843678),(1904,86869069873182),(1905,1135040162575089844),(1906,1135040159353831593),(1907,118209849450655),(1908,15235227820),(1909,129206508986507),(1910,72541415948638605697663088),(1912,1026919682631098536),(1913,927840490828922958),(1914,101167217819795),(1915,981870484633411611),(1917,16376537272),(1918,873799492578656390),(1919,101167150760104),(1921,8633778846316015902747),(1922,16980517057),(1924,58035339139943329654644769),(1925,1008905284121591904),(1926,6899798441129537486876),(1927,711654509138894875),(1928,7896044219949998620695),(1930,225322920576877649162462814222),(1932,986406526565703814),(1933,70727990267133884027461647),(1934,5866762756404336099352),(1936,117661569540174),(1937,133055269945422),(1938,139103322177693),(1939,12322780866295170981919),(1941,11806425149670160719904),(1942,197919140020263),(1943,8265069139324829949967),(1944,23878056036510077672480790),(1945,133056075088041),(1946,470970237928200221631537325737655631298570),(1947,8855301948225745174700),(1948,109412398870107956040917039),(1949,788225053955334286),(1950,118210050703507),(1951,86441553675605619815735313),(1953,72842392754699031160512544),(1955,14905473674646081077292),(1956,842269349196734606),(1957,122408351372412926619615298),(1959,529886699713699103678827380822),(1960,118761685901462),(1961,123315045737123898500644930),(1962,12349284487),(1963,837770697841623155),(1965,11143157505202449629224),(1966,10551893420373096783894),(1967,932347937874485393),(1968,14352927002824930574376),(1969,6125535304028468298201679662481442),(1970,1288112508703596570),(1972,788217906391629969),(1973,1017931177355690127),(1974,8043645193034236928064),(1975,134155519590553),(1977,86441406191725022686732313),(1978,96218610016398),(1979,1974381),(1980,58034269170230913495998497),(1981,963817603619627039),(1982,58035339135439730027274273),(1983,139102717911193),(1984,7416311777693990502540),(1986,7896075762190894997590),(1987,968370137823658123),(1988,74054823978158554413744268),(1989,1418650926796947470),(1990,18136064199188363872485390),(1992,10552217703737335218207),(1993,23878683284360327426474001),(1994,12765583798204147130397),(1995,47153494035810483368894497),(1996,11584825526706189361181),(1997,864776900026572833),(1998,66498926925102680015872140),(1999,1031429878388105249),(2000,526983834202955827),(2001,16175161549),(2002,106115490029728),(2003,14020088509750865256508),(2004,1026944424797028512),(2005,1026944423119028381),(2006,68917073716744015879782428),(2007,1360184397399375886),(2008,122406174417886809864421391),(2009,120408268652679),(2010,1013397337870090382),(2011,11585361481450796834863),(2012,9298239962829606625341),(2013,1292559484488859662),(2014,63145348290970494991996903881989120026),(2015,69293027771475730904177011535785713690),(2016,8855419025868774957083),(2017,309517351944682983435171766286),(2018,8634008573885262413959),(2019,708177872841491411418101317646),(2020,8043708243427744768027),(2022,792372904576340262918207832078),(2023,1900739),(2024,3813563557017258452111071658619218261641871366),(2026,8929206002163747922013),(2028,131951059804239),(2029,132502963724459),(2030,139102718173368),(2031,264946673867810079443064709137),(2032,1974321),(2033,166029410197518),(2034,71032804631086303169601739),(2035,123315045737123898500702274),(2036,737839769391406242160554893322),(2037,15101255875),(2039,133605159772313),(2040,6973711525362110013470),(2041,8855491110951476633678),(2042,64684505060910222651138134),(2043,702645114417717281),(2044,1080977172749623354),(2045,1080962878159519856),(2046,9298212975316300472413),(2047,41875144472763757057525538908229812372),(2048,1089984367172657249),(2049,133606837518517),(2051,133606233538741),(2052,117660630016064),(2053,1094502268035072179),(2054,8855121781696299016225),(2055,114852565058373786924490781),(2056,3579078226246335963158),(2057,1080987068756779072),(2058,70125667094088869978013728),(2059,1026919682966642856),(2060,10551803340134145040398),(2061,5801348568476083368658189708288032),(2062,8892348576355164209346),(2063,8633913964753821999162),(2065,8782877617357913024862267493269518),(2066,8855491099955487432747),(2067,8855279415932480438384),(2068,1080963428250927248),(2069,132503500660915),(2070,1080980472493310064),(2071,7600896314764337471503),(2072,8855364976073895190575),(2073,13892771975),(2074,1134986279256989775),(2075,195612359634028520365793452054),(2076,1013412731167056011),(2077,4543650969287522827644421900861462),(2078,869297544030847121),(2079,11409670190),(2081,864774697848676383),(2082,711652310518341665),(2083,6862891440529069260833),(2084,981883686357368922),(2086,684626315781464088),(2089,16980312245),(2090,7895891089862395871265),(2091,810742502202146832),(2094,16175005889),(2095,86441406047601588206510097),(2096,9298239962829606887517),(2097,9298122867041077305433),(2098,138554640253149),(2099,5801145523940859948134735706013711),(2101,9298140900131283918875),(2104,118761685377159),(2106,7600869300870537158753),(2107,9298240005716868702286),(2108,7464550728467797728579036809797680),(2109,8855139800492855271457),(2110,1089975026156241062),(2112,940910601039015841510602686524),(2114,5111761502069282085085689812615227),(2115,74054971570139839136702616),(2117,828761299496566952),(2120,113812742217867),(2121,708167595791243854139286085654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26844cc859d201d 0x1b7c36986dd12ee 0x1ddc40480811212 0x83c43e8cdf081a) (w 0x20dc18683df03be 0x1b4061892101fe 0xe627f899d0072 0x1b60b2876d1a05)) (q (w 0x1fc0488a7512b1 0x30e1a18ed68103 0x248207fc1351541 0xe44c182d7060a) (w 0x32c03c823487bf 0x2abc24887c2846b 0x37144c143f7897a 0x190e4ce84ff8072))) (q (q (w 0x17aa388c3a50b4a 0x4ac6778d81056a 0x9c45408cf90706 0x25144ac80910a6a) (w 0x27c03384bc8e27 0x8747bf8c931ac2 0x16542c9887d1342 0x19e01c89830b1a)) (q (w 0x2aac1ef8cd51341 0x112c3d788ef0d5e 0x122c2bd89991502 0x264423c823300d2) (w 0x184425e87c3128a 0x267436486c503a6 0x1f0c03383a50b4a 0x14ac1fb8977006e)))) (q (q (q (w 0x151401c8e1d0e22 0x2dbc3178a54806f 0x7cc0f3892110fa 0xe44c1899103be) (w 0x104429a4067874a 0x8a465482d718f6 0x242461f89a0813f 0xc5c6b08eaf1efe)) (q (w 0x2e7c1c182fd0622 0x24841d2894504e2 0x264401c8983013e 0x121426980048467) (w 0x8cc47783df1536 0x263c0e389ab0eea 0xe942d2899d119e 0x260c04f892100ce))) (q (q (w 0x1c4a033c9910072 0x1c44033807f006e 0x15342a5889d0a8a 0x14a429689830a8e) (w 0xde01c8e1d074a 0x19c045808916b1 0x34c4678943131e 0x33e447785a5133a)) (q (w 0xe44c183a50242 0x16944ce80371b8a 0x15342a3852d074a 0xe44c1854b1c3a) (w 0x1ea201bc89d0a8a 0x263c0a08553178a 0xe44c180371286 0x27e03f8a7480cf))))) (q (q (q (q (w 0x8ce4b480811139 0x93c16683370cdd 0x1e241c6838f0722 0x1f9c26989e51e56) (w 0x233c4a1898f0eea 0xe44c182d71242 0x45c02a8b58859b 0x71c0e282e90226)) (q (w 0xb344d589c30466 0x250c4c7806710ba 0x7cc01b8545119e 0x260c44e82d71242) (w 0x187c5cc40678072 0x15ea119c6c90d8a 0x2562166c5910936 0x13c422584550986))) (q (q (w 0x1dd451482cd12ee 0x1264119838d081e 0x24840f989451322 0x150401c898305ae) (w 0x227421b853f09c2 0x25a4033899d0a8a 0x8ce4c78943006e 0x358441b832516d9)) (q (w 0x24841c6839915fe 0x44401c898305ae 0x37cc44e82330b4a 0x19e033899d0a8a) (w 0xe1429f83691d6d 0x2e7c26f8d5e8467 0x260c16b8535128a 0xb36490839f0072)))) (q (q (q (w 0x267418e839f173d 0x248416b8535059a 0xb3601c8983128a 0x1f0a19bc0ab1b41) (w 0x25c19b4411826a 0xe48008982866f 0x126e4a28b9e890b 0x10422a6c5390d91)) (q (w 0x18e425d4411827a 0x118466b860f0bd6 0x9c41c18cef1ca2 0x36822a9c945150a) (w 0xe470a461f812e 0x12162a984848c73 0x12144ce831f1b41 0xe44c1849b0aa6))) (q (q (w 0x31cc29f431f99f2 0xde476489451322 0x582242c31f06f6 0x58618f8399014a) (w 0x35842428d8f1b8a 0xe44c183a30732 0x2272242c31f06f2 0x1d941de8165193e)) (q (w 0x21f454487e30eea 0x33a44ce8485153a 0xdec1a780f501d6 0x101c01c89830676) (w 0xe646b0838d059a 0xc7c1d2885d0746 0x3f6c4ce44859212 0x20dc17e830d05ea)))))) (q (q (q (q (q (w 0x227403f81611526 0x44420886791b1e 0xe646b0838d0716 0xe9442e82050746) (w 0xb3401c8983063e 0x1b4c242849b84e2 0xe430f8982890b 0x35841888da08aa7)) (q (w 0x260c18f83a30732 0x154c17b461f8072 0xe8c1cc8d610556 0x154e242861f063e) (w 0x154c30fc0ab1501 0xe646b084850556 0x371a242c31f0746 0x154e17b83130622))) (q (q (w 0xe646b082ab1501 0x260c19b831f0746 0x44c38243378072 0x2c404e8da08cf3) (w 0x3fa04ec0391306 0x2674189865f0aae 0x71c08c896909be 0xe646b08945113a)) (q (w 0xe9442e82050746 0xb3401c8983063e 0x1f0c3ba89ab00fe 0x2ad41b04557906e) (w 0x174c26684c3133a 0x21744a1898f0aa2 0xe44c1831f074a 0x1e121b0c4851342)))) (q (q (q (w 0xd842ea84c71e96 0xc440b089590a52 0x35844a1898f014a 0x260c10283a30732) (w 0x1ddc40482cd0072 0x12144d0877d0f7a 0x58618f83a510ba 0x5842ab80b31b41)) (q (w 0xcdc01c8983013a 0x5861a48ec0813b 0x5843e1802d05e9 0x21f448483cf0552) (w 0x2dac643840b05fa 0x35841c6809d081e 0x217410283a30732 0xe44c1831f074a))) (q (q (w 0xcdc24289a1059a 0xe642a98d60813b 0xe44c1831f0746 0xcec24d409d813a) (w 0x321c3ba87650776 0xa6c154890907ae 0x12144d08337013a 0xe8c1cc8d61071a)) (q (w 0xc7c1d2885d040a 0x27616680391306 0x71a18fc28f0901 0xd8604183379f76) (w 0x12161cc8e0f1df5 0x4fa24dc9af0489 0x21722a9c0090022 0x7cc102889d024e))))) (q (q (q (q (w 0x155e16680391306 0x25641fb8a911fa9 0x175441b84cd012a 0x174e01c898309be) (w 0x21f4544835b1c49 0x197e16680391306 0x6cc388c3751d0d 0x82c03785250372)) (q (w 0x197c0bf84df106e 0x103c206838d079e 0xf7c2e987c10efe 0x27447782cd1306) (w 0x4c409b87c30aae 0xe409d89691c3a 0x1c422e9c89d024e 0x14940dc81b30732))) (q (q (w 0xfcc5908d608e23 0x2e340da89a106e2 0xf3c62e8a250b1a 0x5fc105806f0e22) (w 0x25a470e82cd1306 0x25da0dac0950072 0x26842ca83718da2 0x21f432f835b144a)) (q (w 0x38742ab82cd1306 0x4ec093803912d2 0x17ac0ba43f3913a 0x2f7416e850b065e) (w 0xe44c18da10cee 0x185404e82cd080e 0x1f0c2ab83f3036a 0x26740938131026e)))) (q (q (q (w 0x2b8444e813b0ba6 0x6d62e9899d0c2a 0x52425884ad0379 0x25621f9c5750896) (w 0x2a6c798807f0976 0x181c306863104c6 0x2f741f9846d18a2 0x1acc1ba835b10fa)) (q (w 0x3bec2d289a106e6 0xcac6b08399183a 0x185433b82fd064a 0xe44c189451322) (w 0x44404e88ef059a 0x6fc4b480370aae 0x1394299435b836a 0x1e343c48fb108a6))) (q (q (w 0x3f444bb43f38116 0x48425f83f7089a 0x2d1c127839110ba 0x136426983f30f9a) (w 0xd6403f808b0112 0x2aac207840d038e 0x1eec3bf87350f42 0x250c4c787c10f6e)) (q (w 0x25641ef82cd119e 0x6d40df8037099a 0x27447781110aae 0x1e0a229c0391306) (w 0x12fa071c50701c6 0x25da236c959089a 0x12b6069817107ee 0xedc258c27905cd))))))) (q (q (q (q (q (q (w 0x3d4c5a383e5049e 0x1c147d8876f0f96 0x69425680070dfa 0x2aac207840d06b2) (w 0x1e9c3d2877f0eb2 0x224071846d0a66 0x70c0e3807f0116 0xb344678943131e)) (q (w 0x444266895907be 0x13642ea809d11de 0x6fc01b845309a6 0xe44c18557036a) (w 0x25dc80883e4800f 0x1b9432583f70546 0x217433782e70242 0x93c1c8828304f2))) (q (q (w 0x1dc43e687e1168e 0x250c4c7807f07e6 0x4442668959119e 0x114c26984d90baa) (w 0x260c0da81bf006e 0x2aac39787a30072 0x103c1ac87310eaa 0x1c4d58775081a)) (q (w 0x155c04e88ef07be 0xa8c1f240e3859a 0x19bc7a585a10c96 0x93c383876f0fba) (w 0xb0439d873915e2 0x38c54d833704f2 0x1dd4207840d06b2 0x1c39889ab1556)))) (q (q (q (w 0x114c2ea84d909a6 0x260c4678943131e 0x155c08882cd0072 0xf7c0da81bf006e) (w 0xd6c4ce809d11de 0x153c033400792d2 0x23bc01c89830aa2 0x2044774067813a)) (q (w 0x20600381b5013a 0x1c208809914e9 0x6962a7843681c7 0xd6e00385290f09) (w 0xdc62c783711341 0x17541ad87891e96 0x256426384c3034a 0x260c4a1898f01c6))) (q (q (w 0x4bc42e85290072 0x71c4d587b7000e 0x6d42ab81110102 0x3d2c1b8878a8103) (w 0x217403385d509b6 0xe44c18943025e 0xd641278707037e 0x233c57f8a9b04f2)) (q (w 0x271418183610582 0x26ac3db898f059a 0x20441b8083038e 0x155c088809d11de) (w 0x115c2ba4067836a 0x183428f81411b42 0x18542d28efb0726 0xe3401c898300ce))))) (q (q (q (q (w 0xd6439b876304c6 0x2bfc0418a9b04f2 0x155c18183610582 0x6d40408837138a) (w 0x2744778111059a 0x13fa033c98f119e 0x135403340e38102 0x20441b80e3133a)) (q (w 0x33da033c0391306 0x36c02a802304f2 0x71c0e282eb05d2 0x2061ac87350eb2) (w 0xb04071c88105cd 0x506033809d11de 0x36c01180550e09 0x3d740e282eb05d2))) (q (q (w 0x69604889ab1386 0x35820dac6df12ed 0x197460e85eb1786 0xba65ee86150c9e) (w 0xa62067c235019d 0x8d613686190742 0x2db214cc6af1795 0x35841adcbdd05ba)) (q (w 0x19c30a8df3153e 0xe4e3298dee86e3 0x1bcc33b83251ac1 0x26c477d43a18c2a) (w 0x2db4174835b17f6 0xdc430a8a9f0742 0x19c04e82cd080e 0xa8c61f864a85d3)))) (q (q (q (w 0xe86174864286e3 0x1b4c4cc863f1341 0xede174899d1dd6 0x19bc1f2c28315e1) (w 0x9d41a487c3076e 0xd640a08389070a 0xf7c03388cf071a 0x13641d0809d11de)) (q (w 0xe44c184cd12b2 0x38920a0c2e9133a 0x3b4c1fb89770b26 0x1e0a1dbc0391306) (w 0x51c08a811b0a22 0xedc1d2885d028a 0x14414d8a7512d2 0x9f417582e700fe))) (q (q (w 0x233c4a1898f050a 0x256426984d907be 0x17543bc871f099a 0x26744f2877d0f7a) (w 0xb3404e88ef05d2 0x389208dc0391306 0x233c08d8af107ba 0xba44ce83cf09b2)) (q (w 0xa1601c8983059a 0x1f221f9c6e51c49 0xa1430982c11ec2 0x17541f9866f0236) (w 0x5044f2877d0f7a 0x27447783df059a 0x267401c898309b2 0xeda08dc3cf05d2)))))) (q (q (q (q (q (w 0xbac173807f0536 0x17541c6838904c6 0x1fbc3bf87bd081e 0x19c166811b0fe2) (w 0x256404e88ef07be 0x267401c8983099a 0x2bc208dc3cf05d2 0x19bc76c8283057a)) (q (w 0x103c1f9838d06b2 0x1ef43ba87e70baa 0x264408d87571386 0xf7c03382cd119e) (w 0x260c26c809d11de 0x46e174899d0072 0x2f4407a8c211139 0x96c3678999069e))) (q (q (w 0x36b20a0c33b1212 0xe144bb81410d62 0x19bc31e86f70da2 0x1dd4207838d07ca) (w 0x233c3a989c3145e 0x26741ef8067059a 0xe8404e88ef05d2 0x266415180e28283)) (q (w 0x23bc1ef80670d9e 0x402071c909013a 0x25a408a85110e32 0x9ec53a8145028e) (w 0x27cc7b182e700fe 0x1b3c38f89990546 0xe944f2885d0ef2 0x263c0a080e3071a)))) (q (q (q (w 0x23bc1ef88cf1286 0x256426984d9013a 0x267401c8983099a 0xf5454483cf05d2) (w 0xf5c4d083d107a6 0x1634166811b1212 0x4562588f628203 0xa8c0a0c6cf1331)) (q (w 0x1dfc3ac840f022a 0x233c4c781010fe2 0x267404e88ef07be 0x26841e883d305d2) (w 0xb3408d890907ae 0x103c1c680e28203 0x17543e0877f0eb2 0x24241eb89a10202))) (q (q (w 0x23bc1ef82cd0236 0x267401c8983013a 0x2efc1f640e385d2 0xe44c181411342) (w 0xba44ce83df059a 0x27447782a31332 0x38401088628203 0xeec3a88ad7009e)) (q (w 0x233c4a18101077e 0x3cac3ba876507be 0x23bc174899d059a 0x84622411b813a) (w 0x2b5c7ad804f01c2 0x4041df83bb0ea2 0x233c4a1811b049a 0x1dd43b289c307be))))) (q (q (q (q (w 0xba44ce82cd1e56 0x6d2027c09d11de 0x242436989a10b26 0x260c0718a25009e) (w 0x26741ef82cd0072 0x13e04e88ef05d2 0x267204ec2631565 0x3872070c2e90c72)) (q (w 0x3d444b480371716 0x13c2a280e112b2 0xde03380390742 0x1dfc20780810819) (w 0x50c06b81c2809f 0x1d647e640818226 0x351c3e140d78efe 0x20dc5c7820902fa))) (q (q (w 0x81c44e885d10fa 0xdc0f9820503fe 0xe44c182cd00ce 0x19e26287888073) (w 0x3caa070c4730091 0x84c0eb40e387c6 0x46e02787f08203 0x3d220a0c5930af5)) (q (w 0x2ac1234147812e 0x211a109cc6d036b 0xc4c58a424d83d2 0xa0e09e88a884f7) (w 0x33f2142c3f102c1 0xb062c989170b3a 0x183a166c3a30709 0xf2c0ee42e984e2)))) (q (q (q (w 0x18546648bca8743 0xf2e1758534876f 0xf7e009800d19f5 0x12da1f6c6151f9d) (w 0x28321f9c60f089a 0x3dca1fbccf90d7e 0x3bc454441183d6 0x114e6da892a886f)) (q (w 0x1854236cfcf178d 0x5400c801a88e7 0x12c653c84b6895b 0x12ee0bb88d113dd) (w 0x13aa263cc990f59 0x3cea26accf9025e 0x7ac5ad44db855a 0x13fe29881c289cb))) (q (q (w 0x14d2283c22719a5 0x17ac6c0451184e2 0x155e63d807c8a9f 0x351c54889cf1441) (w 0x174e7bd888e8b43 0x2d446a390391441 0x223a309c95f111e 0x8140f9884f0b42)) (q (w 0x1b2c42745a192be 0x79c0f0895f0c33 0xc6c2ab463190e2 0xb5c0fc8535109e) (w 0x7e60ef838110e2 0x2d2402d87eb0a91 0x21541cf8e671442 0x223c0fc895f0d96)))))))) (q (q (q (q (q (q (q (w 0x77c1c0864d0c62 0x7e41f38fa483f3 0x18bc399438183be 0x77c0fc903d0702) (w 0x794309884e83f3 0x244c03e81f703fe 0x2cac5f0438183f2 0x21c44b1892b17e2)) (q (w 0x7e448985d30702 0x244c1c088710b42 0x3d3a0fcc1f900fa 0x7c444781df14fe) (w 0x415441481fd10e2 0x8221c0c1f912be 0x1d041c08a2100be 0x7f443881f1111e))) (q (q (w 0x7e44af90551052 0x6ac612438183be 0x4040ed802714a6 0x21c44478381024a) (w 0x7f482a81f11226 0x20a40ef895f040e 0x15a42ef412583f2 0x6ae0d1812503be)) (q (w 0x43c42781f51f59 0x7e441489631256 0xe6c20e8291024a 0x6ac116410f83be) (w 0x78c0f48871109e 0x7e4414810f111e 0x7d430c410f824a 0x20a40878f8510e2)))) (q (q (q (w 0x77c654812503f2 0x213c2938870821f 0x43c489820103f6 0x77c0fc8829024a) (w 0x2792087c9631256 0xfc47fa41258eea 0x34614780d08357 0x2aa2116c36b1ced)) (q (w 0x32ba1c0c3e30b3a 0xe6e18289e50122 0x149a2a4c56f1745 0x2fec2d245278442) (w 0x1e043ae45579df6 0xfc41f78d668ad3 0xbb465f8d188adf 0x152c3c545a185d6))) (q (q (w 0x132476545d38a8e 0xb1c1af8ace8c27 0x2040a18281003a 0x760e38145081e) (w 0x1cb45178a6f1f7d 0x265c48383db13de 0x112040c6d50db2 0xa24062802702a2)) (q (w 0x1b2423b860d097e 0x15b430d84570bc2 0x1160f28804804f 0x3160c281890fbd) (w 0xbd46c482d91ff5 0x1e541f9415186d6 0x17ac4ba877508fa 0x1b7436f840f132e))))) (q (q (q (q (w 0x255c41a891f03de 0x2ac04b82fd1ac6 0x250417d82f500fe 0xe340088b4d131a) (w 0xe2c1a08a5f1136 0xa0613882b119f2 0x2a02163c2711799 0x2d342f5835f9a42)) (q (w 0x33e41d18ffb0552 0xa041a487df0682 0x9c41c586dd04e2 0x7600e840a8503) (w 0x388c17d80970671 0xe641d18ffa87e7 0x31402f8e9888ef 0x54466b83cd03a2))) (q (q (w 0xdf44c686df1c9a 0xaa412d828106f6 0x9c462940c588ee 0x4f43ef4151818a) (w 0xa042f781d1826a 0x32aa0a8c151133a 0xa0409d89670db2 0x11f42588ddc88ef)) (q (w 0x13544ab8835201a 0x2ac04b844d12ea 0x1b7c48f8eaf00fe 0x39fc0ba8a810c1e) (w 0x1b744cb85eb173e 0xa04088898d1282 0x11dc44d81510562 0x3141c1834118a6)))) (q (q (q (w 0x167443c40c584e2 0x37dc44f41519336 0x25d40bb89068503 0x12c6821891688ef) (w 0x107226ac30505cd 0x18661cf8ca913ae 0x3e2a318ca311c95 0x24ea31cce4b02ca)) (q (w 0x189e21184270c4e 0x6ca321c21d1bd5 0x1b5c29b464b830a 0x15747b7813e8c9b) (w 0x197e5d7813e8c9f 0x2ea429a802914cd 0x1b4c75b8bd9027e 0x3ad41f48ebf0176))) (q (q (w 0x2f8c64980bd18ae 0xac1a083490696 0x1892014c37b154a 0x52409f86dd0a72) (w 0x3ad468e8ebf1826 0xd241a580bd18ae 0x2a94015837f0682 0xeba014c02906f6)) (q (w 0xa61a580290da6 0x2ee1a0837b1dc9 0x398406243af8696 0xd2c04b80ab0aae) (w 0x2f2358c37b0682 0x30dc36246e58626 0x2f4275855d0e23 0x2a9400a83410696)))))) (q (q (q (q (q (w 0x2ac35883af06f6 0x91c1bf8a8e875f 0x3fac09f44eb8692 0xb5c45f46b18d96) (w 0x1fdc5ea46b18d62 0x19bc2f780368e27 0x206c4ba40378fe2 0x1c6675f841c8e2f)) (q (w 0x214c44981eb0961 0x261c38c84b19d1a 0x1adc01c471983be 0x10345118fa68e5f) (w 0x13ac01986b88e87 0xbca275c34b06fe 0x14d2179cd630786 0x8942d143c39b7a))) (q (q (w 0x19ba2d1ccb717e2 0x1ae644d889f0b8e 0x1d7606582d50571 0x4fa2abc6d30aad) (w 0x3b3a3b1cc730ad6 0x155a3b6cdf51f12 0x155e1bd83410696 0x1dbe1f880750ed9)) (q (w 0x33923b8c0a91515 0x1e0648b898116aa 0x1c42282c5051301 0x2a400a8d3306f6) (w 0x17ac30485f90da6 0x1c46275837f0696 0x25ac43883e31551 0x1cbc53d89651226)))) (q (q (q (w 0x2a445568c030f07 0xb8c1e18335866a 0x77c02e848b0cc6 0xabc0c880a903b2) (w 0x1c46ff823880bb 0x32a171c2db00ea 0x7640ef8239066a 0xcd60c88009052e)) (q (w 0x1ac36983f100b9 0x2a40c881d905c6 0xfa402e43c3855e 0xb8c03583c3066a) (w 0x1b4c05e82af0e22 0x1dc43048bc30bf2 0xdfc1a080a903b2 0x644093813b0aae))) (q (q (w 0x1761a585eb09d6 0x17409d80090a9d 0x1b741a5837f09d6 0x1464280405d8dbe) (w 0xac41d78a8085c7 0x14d436982b189d6 0x1dc3b185e2866b 0x240c48cb70372)) (q (w 0x37d42f14077802a 0x1dc2778f6f0ae2 0xd2c3698ee30c36 0x2a9427583410692) (w 0xdec0ef841900ba 0x4bc39781f880ef 0x106403b871913ea 0x2a9402e834b03be))))) (q (q (q (q (w 0x1eb44ba407786f6 0x25b20fcc89b132e 0x1334449897f0f5a 0x2446a441f983f2) (w 0xdfc30741f983f2 0xdec6fa86c50ce6 0xebe1a586d30bd6 0x1b140a685210219)) (q (w 0xd243b681bb0372 0x1b4c05d414d8682 0x133454b40bb8696 0x70a0fcc1f91f82) (w 0x256c0b38ad10e56 0x352c0fc894d10de 0x1b1436f86a1155a 0x17ac30781110ce6))) (q (q (w 0x62403a814c83f3 0xebc05d80bd03f2 0x13ac1bf83410696 0xdec552805d0aae) (w 0x1b743698077066a 0x2ee5fd864e80eb 0x53648f8fb90819 0x26ac55587750cde)) (q (w 0x1a3c37d41f98e62 0x3d744ab895b1222 0x1b747f941f983f2 0x24421d7cf5d12b6) (w 0x255c437895b01c6 0xa9c4868eba8787 0x18fc32380e30992 0x3aea28cc2c50be6)))) (q (q (q (w 0x191c28c82a710d6 0x132416285f30c7e 0x4fc11588388a33 0x13445d785e30a32) (w 0xf0c0488337029a 0x7e41d789ab0eea 0x12c0048111076a 0x2ebc2dd813e83f3)) (q (w 0x356c4ab43af8fee 0x18441d781f88787 0x7e600480bb1dc6 0x1b146fa86cb0cbd) (w 0x2402e80750176 0xd2c1a4834109d6 0x1b742e343af86f6 0x227c1f183050df6))) (q (q (w 0x7e444d888710c2 0x37d403b8557066a 0x2ec3628ecf0a06 0x13ac004805d00ea) (w 0xdec1a583490682 0x1b147678a4f075e 0xd041a4834b0176 0x174275800906f6)) (q (w 0x1b1203ac6d300ea 0x1d205dc8e505c6 0x159c7ee4075878a 0xb8e32786c483f3) (w 0x3c9a19acdfd1125 0x25f21d7cf5d14f2 0xf1403b45199f3e 0x1486369861880ef))))))) (q (q (q (q (q (q (w 0x343c58b84930bd5 0x14d40268a668a9f 0xd2c2a7813f0d96 0xa417980750012) (w 0x13ac00a8aa500ba 0xd241a0837b06fe 0xde02780368053 0x258449488b50c7a)) (q (w 0x343c4f88a6518c2 0x1fdc03f86110c3a 0xdfc1e2872f0132 0x3b8c03b8aa509d6) (w 0xa429a834106f6 0x1b741a585eb00ba 0x155c36982b100ea 0x375c31f8036809b))) (q (q (w 0x24a445a896712ca 0x2994630896b12c2 0x1e0a01bc7f70e5e 0x148c3b785bb155a) (w 0x122c3b1844b0d8a 0xf2401b807100d6 0x1b7c05e813f078e 0x13430e861b0a9e)) (q (w 0x241bf83490dba 0x1d42ab84eb002a 0x3b8c3088077154a 0x14d41a0837b0696) (w 0x17401486d30562 0x25746eb8ce08053 0xde3978c6118be 0xd0405e83a31db1)))) (q (q (q (w 0x2ac576404d8052 0xe7c77f405d966e 0x26944c3873e80e3 0x21d203ac1bf105a) (w 0x25fc4c2894f04ee 0x1de55688ff12da 0x3eaa13bcd3d1535 0xac611288971116)) (q (w 0x2294179c6d90e5d 0x18fc45483051706 0x28d45108a950697 0x2a4442a87df0fda) (w 0x6721e4c2251ca6 0xae2275c8b3157a 0x640b085a304ba 0x17842b68bf109d6))) (q (q (w 0xc145c142b9844a 0x262448d89030c7e 0x148e55e892689d7 0x2654275806f0571) (w 0x3cdc4618b7f08c2 0x148c2d1825d12a6 0xe8c2f0856d205a 0x16f41128bf1074a)) (q (w 0xae61c6858d0a6a 0x246c0f581191a89 0x2522275c85712c6 0x64495893d0696) (w 0x13ac7d5800f002a 0x16342f0856d205a 0x8945f880910b7a 0x2dfc12e83308697))))) (q (q (q (q (w 0x148c0d8856d0b46 0x14d41a582b90bc2 0xe8c1c683c90562 0x2cec2c68225074a) (w 0x6c611285df044a 0x21ec44d80910e2d 0x1452158c957133e 0x13fc61142b98432)) (q (w 0xd2e51489ab02ce 0x1bb41a586d50b8d 0x1cbc3ba87771012 0x3ddc37643c98b3a) (w 0x202444383e30792 0x16743ba87770696 0x2c645b6889a8793 0x13ae20682fd1116))) (q (q (w 0x1cec4558b191195 0x1a843538efb0fe6 0x1bb416785130bea 0x6a40d38e051962) (w 0x59c1a58723100e 0xe342ce86b709d6 0x2dac1f1840d04fe 0x46401d814489d7)) (q (w 0xe341d28545108e 0x18fc48f8efb1796 0x1fcc39d86d5123a 0xd8c35086a70fea) (w 0x1bac16784a50a26 0x16740d481a70dda 0x59c48c890d114e 0x51636c88f28077)))) (q (q (q (w 0x1c8c403803b07b6 0x13ac443834b0e3a 0xee35b872f0792 0x18f431f8bdd123d) (w 0x70c29885808697 0x1b5448e43c98f62 0x1cba1a5c72f0696 0x1cd41e444eb8daa)) (q (w 0xf2631587db0fb2 0x8fe0bb823f0389 0x24441e484791392 0x1adc0bb8de50546) (w 0x11f425e891089ff 0x331c14d80690792 0xf26138891d1502 0xf642f38569067d))) (q (q (w 0x1adc1df83c11cb2 0x6ec0138cb6867f 0xa6c17a82d905b6 0x5c1ad891f067e) (w 0x39c07783a30732 0x34c1a68a430706 0x1cbc05880ab1152 0xcfe138890f1236)) (q (w 0x3a4423e852f096d 0x2bf43cc833f1222 0x1cb43988a2f14de 0x23641e4807f038a) (w 0x5dc200891709fe 0x51448e8577076a 0x21a4443834b09d6 0x3d920a2c03b0e5e)))))) (q (q (q (q (q (w 0xc4429a433f9356 0x19bc23583e48697 0x4153863f0793 0x1ce43a2874b04ca) (w 0x2a6c1ee82790e6e 0xc144f28f2b066e 0x26ac3ba87311556 0x401c7564001838e)) (q (w 0x38a4774826d0c02 0x38a439743d99dd2 0x74028862887cb 0x1cd43908811038e) (w 0x17543e087b70efe 0x23d445185930d22 0x23fa00ec8451202 0x241c31f801d1972))) (q (q (w 0x23dc30d86150d7e 0xe2a27fc38d1206 0x1a6452145138d26 0x168c40f8aff0a6a) (w 0x1b042b6890311ee 0x18fc00e88ff0a26 0xe9478884ff071a 0x1cbc2f4890507ca)) (q (w 0xec43388850bca 0x144e294814505e6 0x71c29a807f1b1d 0x14be3bf873513ca) (w 0x168c03f8bf3103d 0x11e43068457097a 0x1f6c32087ab11f2 0x742a988ff0a5e)))) (q (q (q (w 0xd6c483863f0a26 0xe341d28f1109fe 0x221447b814507ca 0x17a448285e51206) (w 0xbcc01d886707b2 0x23fa1f2c5290e5e 0x207c31f801d0362 0x3c441ad8aff120e)) (q (w 0x22140a2838d074a 0xf642f489050bca 0x15dc371803b10ce 0x9c429a85290e5e) (w 0x200ec2f307ca 0x14d448088a31142 0x44480583848363 0x6c639788850362))) (q (q (w 0x40bc320804f0fb5 0x23d4451888511f2 0x17940d883051202 0x14d439785e9120a) (w 0x6c41ad89068363 0x9c43008605003a 0x1cbc1ec82bd07ca 0x359200ec2f3028a)) (q (w 0xe6480141b186b6 0x6c65ca81b107b3 0x2dc429981c11455 0x22c04484d309b2) (w 0x1f043db804f0f42 0x23d445185930baa 0xc14303844d1202 0x6c44838a0d0a6a))))) (q (q (q (q (w 0x20c00041c18e5e 0x15c438a8f11103e 0x23dc2a281c111fe 0x240c48088a3110a) (w 0x14a439781b1120e 0x1a421f2ca0d0a6a 0x32e447f81c11906 0x240c44288f707ca)) (q (w 0x22920e0cbb30a52 0x12f4382848b01a6 0x1fc0458089155e 0x228c29685d30002) (w 0x624c890111ea 0x1fc33789dd203d 0x1f043dd804f1556 0x228c18280010baa))) (q (q (w 0x39f2000c90111ea 0x9c467c8a851cf6 0xf9647b80010a6a 0x1a446c789c70ba9) (w 0x9c45428d651e22 0xf9429a8399074a 0x221447b844b0002 0x1cbc0d889071206)) (q (w 0x164c5e18bb30a52 0x1e22000c61111fe 0x134c26c80010a06 0x241c48088f511fe) (w 0x1f1465c872f0362 0x1b5448284ff0bce 0x1adc1d286bf1e22 0x1cbc481888511ee)))) (q (q (q (w 0x65068bb30a52 0xe0c168861f19dd 0xaf40008b9f19f2 0x9c4307846111ee) (w 0x1ab432688c88003 0x46b28399068a 0x2322000cbc30e5e 0xe641a286ad0a6e)) (q (w 0xe942b886c887cb 0x23e422888450216 0x240447a88a3110a 0x2f0c15e8d648217) (w 0x283429a810b0382 0x15dc1f281b1120e 0x46c337410b8e5e 0x228c4428305205e))) (q (q (w 0x1bfa08dc90111ea 0x38cc37385470a96 0x207c38a88ff0b26 0x202458c808307ba) (w 0x1fa43bf804f0f7a 0x1adc33787f10fde 0x240447a88a311ee 0x70648383051206)) (q (w 0x113631f86d51209 0x11340e080010a69 0x18440d88907110a 0x363a000c72f0216) (w 0x9c46c080091a42 0x14d4226811a8383 0x18746b280010382 0x241c1f2810b0c22))))))))) (q (q (q (q (q (q (q (q (w 0xbcc433801d0362 0xec2bb872f0a52 0xfb44a04001828a 0x2ce470f8e74803b) (w 0x3b1c25f410b8166 0xc3c70d411b8292 0x3b3452241b1873e 0x397c5408cd7039e)) (q (w 0x56465486730c1e 0xc546b18d4301d2 0x249c1cf8aa50636 0x9c470d8e0301e2) (w 0x6c6163839f0362 0x21ec4cf859d0101 0x1b5c44d89751f82 0x12fc019849a8103))) (q (q (w 0xac0da41c185f6 0x380c0788a8f0382 0x6c616381b104e2 0x72c301811b1c11) (w 0x112c245806b0982 0xc41cf8aa504a2 0x10a421584c08237 0x20ac66e8814836b)) (q (w 0x28bc40f88391066 0x424c54d872d0106 0x38242ba82270502 0x4c409084bf0c06) (w 0x1a345d9811b026a 0x6d413181110d56 0x1b5c36686d503be 0x1b0c30085368237)))) (q (q (q (w 0xe7c36b811b17c6 0x12fa08dc37f0a6a 0xe7c36181c18c06 0x375c54d888e8397) (w 0x115c2ba821b0e5e 0x52428f84bf14ea 0xb1e0ef81110a6a 0xb1c18ac1c11c11)) (q (w 0xc84654811b0396 0x405c75982d905b6 0xe7c55282fd050e 0x2692226c03104c6) (w 0x114620e8cd90436 0x204c40a8cbf0ff1 0xa041838d1913ee 0x1ad436a86d70236))) (q (q (w 0x8bc2b381cb097e 0xfec16983cf0a6a 0x52420b83f905be 0xc41368eb3062a) (w 0xe7c226841d154a 0x224c06580748937 0xb7c13182d70936 0xc540a480e1082e)) (q (w 0x10740888aa51d66 0xc4136839f089a 0x46c163449b8a6a 0x126c66c84510396) (w 0x1074131853505ae 0xc5420b82df05a6 0x2a94018826d1d66 0x20208dc44d073e))))) (q (q (q (q (w 0x72c41a86b50106 0x86c11785671136 0xfe418a811b1302 0x2a941368eb307f6) (w 0x105c018853505ae 0xe7c226841d03be 0xb1e38481ca8237 0x1ab43978a7512bd)) (q (w 0x8b20e5c22f0396 0xb5c0e58ca90382 0x46e29a811b058e 0x26044d28a9b1125) (w 0x1b2c4ea85528383 0x73c05a80630382 0xe7c1368c1303be 0x1fc01882630222))) (q (q (w 0x72e29a82d70383 0xb1e63180c71951 0x8bc45f813514cd 0x177c53342df85ae) (w 0x12e41298b1f026a 0x180c32682df157a 0x8b45f184710c02 0xb5c1cf8aa506e6)) (q (w 0x2641bf80310a6a 0x94e08d81cb058e 0x18bc20e82d91d65 0x1b5467f8f8c87f3) (w 0xb7c47f887502ca 0xfe411782231cc6 0x26416383cf04a6 0x1fc0e580c10146)))) (q (q (q (w 0xe7c55280310236 0x46e088853505ae 0x2640e5c6b119dd 0x94e078802b0146) (w 0x2ff20e5c0f10395 0xb1e11782230d9a 0x32a420e82d90025 0x389c36a82c70c5e)) (q (w 0x154a163c39f154a 0x3a4654822914ea 0x380c12981cb058e 0x32a46a1907c8397) (w 0x336410b83270642 0x350a163ce03073e 0x32a420e907d05b2 0xb7e701839f0c5e))) (q (q (w 0xf3c83e8c711a01 0x2abc0e5432791fe 0x380c16b8253058e 0x203c56c8ca28397) (w 0x2d541ed8d290fe2 0x224c1068875130a 0x26044bf82a306c2 0xb5c1cf88ff105a)) (q (w 0x94e63182fd03be 0x2b22226c63116f1 0x126e55182e31ca2 0x1b5436682530436) (w 0xe7c63190291c4e 0x72c70180f10222 0x126a129c5350236 0x126e10d80f1073e)))))) (q (q (q (q (q (w 0x1b5c4c28aad1619 0x201c449820d0d9a 0xc9c151876506c2 0x20b44c089a512fe) (w 0x41f436a849b11fe 0xe7c0ef8253079e 0x380c19d811105ae 0x94e29a811b0396)) (q (w 0x41f4193c29315f5 0x94c654841d1826 0xe7c08d8e030396 0x38dc173411b8a6a) (w 0x267c1dd87690eaa 0x20aa0e5cb571216 0x2054573859d0dae 0xbb404188351066))) (q (q (w 0x2d041dd87690eaa 0x94e76a8d19197e 0x126e1738f1b0b41 0x31c41de8f031131) (w 0x130624d8753145e 0x1bec54d855d1e21 0x207c442863f0106 0x94c2608907120a)) (q (w 0x77c11782270436 0x13fe16c908a84a7 0x72c129841d050e 0x72e19d8263079e) (w 0x1cfa129c55d1c21 0x140e40f88851e22 0x205441d905f10e1 0x2edc4b5451390c2)))) (q (q (q (w 0x13041ed885f113e 0x126c3ab8a470a26 0x8bc113821b0a06 0x318c65482fd03be) (w 0x2d418a452d8d96 0x2cd42c58b65090e 0x3d42098bb30dc2 0x2c00c8011177a)) (q (w 0xd9c0e5834f0bd6 0x98c29a8aa50a5a 0xe7c1c2833b0712 0x72e08d82530d96) (w 0x259c41483070981 0x291c83382ec860f 0xee43b4876b0eaa 0x130476a8cbf1682))) (q (q (w 0x32a2183c675060e 0xda18ac22707fa 0x126c3ab8a470da2 0xf3c63182fd0d9a) (w 0x98c29a8675060e 0x94c36583850676 0xc541cf811b0712 0x210c84540378396)) (q (w 0xc1e117862f1bf6 0xee620e82871825 0xdc1fecd190a05 0xc1c1dc81df0436) (w 0x98c1c285350396 0x94c365839f0712 0x180c5c240378236 0xdc36786d516ee))))) (q (q (q (q (w 0x72e1cf811b0712 0x94e1178bd71505 0x94c1dc821b0395 0x1b545bb861b0c06) (w 0xe2455280370d9e 0x2e9a01bc39f0236 0x5b43fe876b17b6 0x2614556896d1306)) (q (w 0x21d436786db0daa 0x25b436889848397 0xeec1e083db02da 0xa8c1738753145e) (w 0xb5c43a81cb12fe 0xee44d2820d0397 0xe1419d838904c6 0x260447f839f0236))) (q (q (w 0x94e29a82d7006e 0x46c12982171909 0x18bc1b384fe84a7 0xeee1cf8ca9083a) (w 0x104e14383212115 0x291c4af809f0389 0x392c226876b0232 0xcec84583fb130a)) (q (w 0x224c43a8165070a 0x104c20b826d11fe 0x88c0ef82530712 0xe141dd822910a6) (w 0xb5c01b839f0236 0xbf40e5409f8a6a 0x88c04f836718c6 0xcec1c482630776)))) (q (q (q (w 0x23fc1cf811b070a 0x27e29a82d7006e 0x318c8148589069d 0x34244af83cf0dae) (w 0x1b6c429897f0232 0x3cfc43a896d043e 0xbac3ab8a472032 0x26940ef80831536)) (q (w 0x224c04f83b9105a 0xdc47f898104a6 0xe241c282630676 0x14d416b839f0236) (w 0x98c36a8e26806f 0xa8c3aa895505d6 0x34f480c83b10e62 0x86c437888d1aa2))) (q (q (w 0x23e41cf81df044e 0xdc81882d7129e 0x101204fc1b10a6a 0xb641498bad0b92) (w 0x32a460983b920fa 0x249c1cf8aa5013e 0x14d416b8037129e 0x1fec80c409f8362)) (q (w 0x21bc4468d511a7a 0x77c113821b079e 0x23e41cf841d082e 0x46c814809e8237) (w 0xdc16b894f0676 0x223204fc1b10a6a 0x77c08dc21b04ee 0x380c08882630772))))))) (q (q (q (q (q (q (w 0xe7c818809f070a 0x14d416b8037129e 0x1574791409f8362 0x8b45f186010c9a) (w 0xeec16c8ef306e6 0x32a420e82df0c5e 0xdc4a7809f045e 0xe7c0d8853505ae)) (q (w 0x210c1fc8ca8806f 0x318a04fc39f154a 0x46a0d8c3fb0642 0x46e0ef894f2062) (w 0x11320e5c21b1d99 0x380c1c4833b0222 0x3a420c421f873e 0x4ec4af4253872a))) (q (q (w 0x3c45518efa84ef 0xdc1cf8e030712 0xee61cf902a872b 0xeee09f853914f9) (w 0x4ec2858d2d0ae9 0x72c77e83bb039e 0x220a0e7c39f0292 0x4c405a84bd0c66)) (q (w 0x1acc5ee81cf0022 0xc400e905d1df6 0xcb41dc83850c2a 0x318a00ec39f0cda) (w 0x761cf801d1b86 0xe140188c5d1d65 0xc4703908a8063 0xc61cf8aa518c6)))) (q (q (q (w 0x2a9401883231879 0x37246544031873e 0x144a00ec031003a 0xbac3ab8a472032) (w 0xdc00e83948063 0x28ea00ec0371dba 0x178451e85df1416 0x3c1400e41cf8ce2)) (q (w 0x3c1401b401d806e 0x37241918ef2872b 0xe7c5138ca9083a 0x2ac462489548773) (w 0x34f480c872d145e 0x86c437888d1aa2 0xee40ef822f044e 0x14d401b839512b6))) (q (q (w 0x7447c8953124e 0xe5416b894e872b 0x3e9a00ec535003a 0xef41cac6970d0a) (w 0x1cb45178a6f1012 0xee62c989ef02ee 0x7601b83530039 0xa345a540378da6)) (q (w 0xf141f38f0b0706 0xa3636c839f07d2 0x85c0638a75027d 0x4fe1998abb0452) (w 0xf3430185cd0485 0xb445a581c11da6 0x9d409f825b0642 0x14841cf8383070a))))) (q (q (q (q (w 0x3a3a09fcc631b82 0xe2405d86030a86 0x4fc014834916ee 0x1b6436f8983051a) (w 0x14d416b8933129e 0xde00e8037073e 0x4fe75a804d1d05 0x741cf8aa5006e)) (q (w 0xe7c552813e806f 0xe0a0e0c01d027f 0x8cc29e80290c06 0x157405d86c917c6) (w 0x1b7c369839f1c8a 0x1ad45fd8ba08453 0x8ce290822f0e12 0x223442681191295))) (q (q (w 0x1b0c3018b850236 0x14d42e882630466 0x86c11786cb073e 0x8a40e086d30a42) (w 0xe2201bc01d006e 0xe7c701811b8052 0x1b6400e80370383 0x1b6400e4037803a)) (q (w 0x72c0a484148453 0x417477d8a1b18a2 0x1b7453485eb1576 0x8a47178eb307ce) (w 0x3a8c026826b070a 0x2a942908f050382 0x7601b801d073e 0x117427c81350a85)))) (q (q (q (w 0x80c4e68ae8806f 0x77c004882113ea 0x80e3108df08397 0x77208dc11b0705) (w 0x17ec0e64229815e 0x8ce8488a7c839b 0x2082135c3052049 0x66c434888703c6)) (q (w 0xa360c88f0c83c7 0x2732190c17d1d79 0xcac11a43539e3a 0x5ee2ce817a846b) (w 0x285a195c3ed076d 0x148416f422b8456 0xede3388b7485bf 0x31f21ddcfcf18f1))) (q (q (w 0x364c70b43e98bfa 0x104e2d78616880b 0xf7a20ac26f1f65 0x794036426184c2) (w 0x8ce004823280db 0x193215fc1a3057d 0xbf422843df868a 0x10666828b80882f)) (q (w 0x3cd21b8c2c506e1 0x19d401844518bea 0xace15982f68063 0x407204fc09f05bd) (w 0x1ab41ef42f787da 0x106622e841887bf 0x20c18189b30389 0x126e0488534890f)))))) (q (q (q (q (q (w 0x21d2260c183156d 0x1f4c44244ff82da 0x142e36689908a07 0x72289c11910a1) (w 0x2eb41f5452d99e6 0x1c41f5c39f0c3a 0x180c3688c328a5f 0x1b248298a511c4e)) (q (w 0x7e61cf81f90aba 0x35640e286df1f81 0x8bc41a808503be 0x14c610d889b003a) (w 0xe7c12d86cd1c4d 0x19cc31245378382 0x7425a8579068a 0x152e1cf83891c06))) (q (q (w 0x24ac0ec8e711031 0x1fc048872f111e 0x1574238801d0d96 0xf7c1388c130a6a) (w 0x2f8c11682530c02 0x107416c807106e6 0x18ea238cca9073e 0x257415b8819092a)) (q (w 0x18fc6058c6112ca 0x25ac49588fb1b52 0x1c397863d109e 0x202452387e70cde) (w 0x1d5c4e18a2f14de 0x1b2c23882eb0ea6 0x18041ef8c5f1826 0x4445f1855d0a6a)))) (q (q (q (w 0xdcc1388367070a 0x94c131822d0c22 0x32a416c80710a0e 0x14841cf841d05fa) (w 0x157430083df1776 0x94c1b9822d17c6 0xe7c20e82d900e2 0xc9c70140079952)) (q (w 0xe7c20e82871b82 0x2043974007800e 0x2f6c276408192ce 0x2f8c4ba80570d42) (w 0x2042ae86db0daa 0x28bc29a83bf204a 0x87c396808504e2 0x267c44d8d5307b6))) (q (q (w 0x7443d89071ab2 0x1c113821b03be 0x331a02bc01d09a2 0x20666b860f0c6e) (w 0xe42ce8bdb0d2d 0x168436d86d51056 0x40643d987310eaa 0x9c429a8d3d2046)) (q (w 0x398c0b2821f04c6 0x15c40a881f1072 0x77c2e8801d096a 0x1c113822f0436) (w 0x20aa10fc6dd00af 0x744198fc30dbe 0x207469e821f1072 0x7425a88151cc6))))) (q (q (q (q (w 0x8bc10d81df0ba2 0x46c1388007044e 0x14c210fc39f00ae 0xbac3ab8a4709a2) (w 0x34f410f8263044e 0x15c08d82710a6a 0x1c10d822f073e 0x1c2003c01d096a)) (q (w 0x87e6ff8c6307ce 0x9b410f82fd000d 0x1e1cf80570236 0xc46fc40578da6) (w 0x86c11783fd1a7a 0xc5436584b503be 0x14d400381f905fa 0x304a018c01d00ae))) (q (q (w 0x98c13a8031013e 0x1c02b83eb073e 0x14dc18383328063 0xfac1cf80311c06) (w 0x152a018c00700ae 0x388413880710d9e 0x15c1f58031013f 0x14ba018c007073e)) (q (w 0x318c71f8ded07f6 0xe7c003803100af 0xc61cf8056800f 0x15e1f5839f013d) (w 0x3c5404fc2a3172d 0x1b44731896d0122 0x1a240ef80c1042e 0x7401882fd1086)))) (q (q (q (w 0x15c29a82d711fe 0x6c46a04031800e 0xb5c4c0803100e2 0x12d41f580570a6a) (w 0xc63698007003a 0x1344416822305bd 0x224c048863910ea 0x34ac19d88ff0222)) (q (w 0x7470181c10712 0x26144998981073e 0xc4003853505ae 0x180c2a18a6680af) (w 0xb5c1bf834d16ee 0x2ef401880070a6a 0xfd41fc41b1873e 0x77c0f08ca910ea))) (q (q (w 0x34020f0c39f154a 0xbf410f88ff0546 0x7847988a670e4e 0x214c449809100ea) (w 0x3b5c08881210262 0x9d445f81b1070a 0x260402b826304da 0xe7c00e853505ae)) (q (w 0xcc0404057800e 0x7045478cef1ca2 0xe7c1388e8319f2 0x3f6400e405780ae) (w 0x7425a80071baa 0x398c226887480eb 0xb1c19d81110446 0xe7c701838905be)))))))) (q (q (q (q (w 0xb7c0ef88ff0182 0x14b44c040818382 0x14d416b89850102 0x374a040c0070062) (w 0x19cc30785eb00ba 0xc6c6b18d4302b2 0x20470d8e6d061e 0x7425a8e030712)) (q (w 0x54003839f154a 0x3b8a02ec0570022 0x206018839f0daa 0x4440ef82172075) (w 0x2041b98a9f1952 0x98c1cf801d0d86 0x174138853505ae 0x1c3480c4081800e))) (q (q (w 0x77c10b88930122 0x224c28a8a668363 0xf7c5728111206e 0x396c43a81b11952) (w 0x15c008800904da 0x23fc03a839f154a 0x98c138853505ae 0x2f8c00e800700ba)) (q (w 0x6c46548a3906e6 0x98c00e80810c02 0x1d472d887511fe 0x15c008800904da) (w 0x14d416b839f154a 0x1c018805d04e2 0x260c605896c8103 0x29bc40486d50db6)))) (q (q (q (w 0x24480c872d145e 0x105c20e889303be 0x260400e808105fa 0x396c43a88ff130a) (w 0x44004826d00ea 0xb5c1cf8aa500ae 0xc402e82710a6a 0x1a0c1ab4081800e)) (q (w 0x2c3437481690b52 0x20245588c711e72 0x5a61ed8a2f15fa 0xbb420b80911125) (w 0xa8c0b4875305ce 0x21d404085cb12fe 0x2a9447f80751cb6 0x15c0088009073e))) (w 0x260400e826d04c6 0x9c429a82d7130a 0x1d6018800700ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,34458075442046894512341031),(2,472924145463132199),(3,16107970753),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1581134),(19,15101190345),(20,12550824087),(24,16980508865),(27,133605092876435),(28,1982578),(29,58034269075629479643316253),(31,65289410570967669760229511),(34,11806208973589243486237),(35,534850550051387489403358281862),(38,125356876390572),(39,71946493676246668789299004826024402958),(43,16107708554),(46,16107708582),(51,122407908650548009825271874),(54,19647221500728248306376718),(56,106114953085096),(58,16107708602),(59,5111746643766496111482519551737903),(62,117660630597718),(73,118211392823435),(78,50475051297868320851886094),(79,9335061360394082050091),(93,1089990970752565394),(94,1026919683100868776),(97,118209849499795),(98,131953946124400),(103,4543735173392179109135246483898504),(104,6826056503580221866120),(107,130871754289266088239955982),(110,1094496220117393614),(112,977373488317800582),(113,96718677764131256539545629),(114,132503030833198),(116,12685058214),(121,7969961827574884679814),(126,7932883666001871388806),(127,118761685950611),(128,869282149592932502),(130,64383048328715367900954771),(133,1058459723630895255),(135,14362001441),(138,6125535305539773151177804836323362),(141,12550865062),(142,212945635287595744712930181126),(146,15200626059232449781792),(159,12953542831),(160,12765709902292852555850),(162,58034269075629479643578400),(163,842269349196734603),(166,792357796324581029851909455904),(167,55919313131750608111542412),(168,9298212941231439978587),(170,55616380669045303061651592),(172,14496997542),(174,878307482668359705),(176,846779545692643475),(177,1012654900665982928595003260938),(181,837748703112060986),(183,123615100291544634567647238),(186,15168053417),(188,4612095886679368613917),(189,37782879876059936313393181),(205,711654512695713825),(206,64080595611984007657504902),(210,8377647825138995449960361045000223),(213,7896057746692873887830),(215,1013430876867133593),(218,13893132430),(229,554659706595213737088952827937),(230,130304208887976),(231,9335137992516180656288),(232,1080982118203474032),(233,1646745),(241,864778000343892001),(257,16174669993),(260,87421711761561),(265,512565815771121345115649622159),(276,932332544376094855),(277,15100747921),(278,15570804917),(281,932353986195079307),(282,132502493798545),(287,282282671080314553641247957006),(289,873790146729820294),(290,873792345753075846),(291,873796743799586950),(292,124804368777350),(294,7084234306634415071249),(295,14905419600110310195234),(296,873793445264703622),(298,86446239720617418101612558),(304,8412526041763293757582),(306,161630893957126),(308,1013427577728393385),(309,72544183090809514660061227),(313,96768768483463),(315,1008893737839624278),(317,58034970277129341414932497),(320,5111761502069281994995005567393822),(321,7932964725846489251904),(322,842268249483878547),(325,720663362091008139),(326,842260551895662620),(331,128103306305670),(332,139104395919573),(338,17780452848009533727295386665674227718),(339,10994736881380184383498),(344,41875550224951558840868848560834469920),(345,1058448728581857422),(348,1013428124329853073),(349,1053944578930204810),(351,4421874810947566023482420779802653),(352,58034379909235001332031552),(356,25942769225122153478127861994331950864809295323162),(358,11946762390),(363,12952805423),(369,73752776860074751944704134),(372,15168225455),(377,1531991),(379,1085491769574605006),(388,8633778871607937736737),(389,123616834470152191827386402),(399,1089973376284745897),(400,87421711704209),(405,1099010816001999073),(410,9298167939323516395550),(411,14508844018487257410486286),(415,1860069661379649562),(421,97318390079534),(423,1089973376486105234),(425,716157563036729368),(427,526983834202693650),(429,1974445),(431,124256559382663),(432,14508844018487257410486289),(440,60486364449180741304786930597185806368),(443,1053939631262097546),(448,309519165923762277076183547933),(457,132506923172013),(458,517286689366230118061172669833153459150879),(461,279798327561762288056119066655),(462,29319808829438023770046493),(464,6899870504772298784910),(467,76169447853639547732762748),(468,133606837780661),(470,1008889889078911009),(471,23879015370789649801011222),(472,14508844018487257410519054),(475,1135039612953886941),(476,2535585955985303143781221217329166),(477,1044959372928270542),(481,8855365002462174257199),(484,911158025053197449290488053794),(485,1360182748199043086),(492,16309428405),(498,133605831164085),(500,1135040162575392984),(502,1974467),(505,594269253753459172555980325003),(507,124259377995926),(511,896306371543924372040243961903),(512,37782510941182860168790047),(514,708174245916458614943049252976),(520,86441406191734919298015257),(521,8892357587952935329986),(522,14698274951),(524,8966095019153374363798),(525,8265123235304366096417),(539,7084247865269100265536),(541,97022716900882642953830431),(542,1008926170882457679),(544,9298172442926029996188),(551,1080987068757311552),(552,57491484122092335728539755907505143818),(553,14497112150),(562,963883583378350214),(566,1044959372726878408),(569,1085491769373212872),(570,932341339932188702),(571,8855419042361449373723),(573,57491443542417847953778846112267059206),(576,1089973376754507945),(577,262473514573395310948597170186),(578,16174719142),(579,19647258389713345988214801),(587,1053962174002225356),(589,95662813470735),(593,262466865149147846887761592326),(595,1053963823471059151),(598,107212048482320),(599,14429864089),(600,1008911880251703329),(605,27506087995559712257204238),(608,986375740105891990),(611,4564076983260720467581598351704078),(613,309519165923766794971609792538),(618,11142342363015744405542),(621,1058442131310518414),(626,10551929459065653248025),(629,1925207),(630,4612208486017445355549),(631,864778000343957537),(637,1089990970954121427),(638,981902380739747986),(639,8264843959346414444571),(640,1089990970819895442),(641,3772919407976569945140582282412046),(642,8855446079355061403737),(645,16980418674),(646,1715904447336759322),(648,1368110),(649,8043465012764586795031),(652,1031447472856350753),(656,12953542816),(657,1597518),(658,465519862336850895076083253388),(659,1026944423119003801),(666,1425454),(676,123708548259985),(678,1044953324406112407),(679,8929192519405902348427),(681,963857191877664907),(682,8412728726839155589314),(684,8412692696941886718105),(693,1026940025743884441),(695,68915745429563624255717533),(697,133605897846934),(705,8966104026902922125513),(706,932333094467510411),(707,133055739748507),(708,986406529786888339),(722,16175005880),(729,792713258406576143),(730,66196547657538609962229900),(731,1139543208419901470),(733,123709823328401),(736,8412728729036769198237),(738,9335079443521531822237),(739,8855491084563197567006),(743,8043645190835213647905),(747,968361891486474385),(749,1089990971088363721),(755,23757471843),(757,16242262243),(759,131955757572208),(777,15053052125886106165314),(786,133056612057254),(787,199027308986435),(800,109412398870107956041179215),(801,65289410557456870878118033),(804,8855446074956612452486),(805,56826413324833400558870668),(813,16980517069),(818,1135039063399415980),(819,86441553765684210439553055),(820,5801323809674264364125649811922976),(821,1135039063399170220),(824,1974501),(825,119310837670039),(828,1012654900665982928595003195398),(839,9298086840439994327101),(842,134704335896755),(843,12765561280206010277919),(845,27808651491859996669722653),(860,911200040096166688525549699102),(882,72846193157825370428661928),(887,8634058098081557733406),(888,6493952051612128206984),(889,16174620817),(890,118761685713049),(892,14351864145614343323654),(894,14499438098204019736582),(896,133054800027783),(897,14942159955973048975366),(898,15089733908562725388294),(899,15089887040847405711394),(901,1445717610041507888),(903,3547451),(905,747788326878469900157426458666),(906,1026944423119003793),(909,8634085150470546735193),(911,3449113),(914,3416349),(915,14206428078128464511811598),(916,3547421),(919,1982551),(921,963869287847886934),(922,3547423),(924,14647165183078376472610),(926,14429913241),(928,720663362091032723),(929,309520072249192106574746091552),(932,11031603344631304355874),(935,3350827),(936,19647258394225192691089440),(938,3481903),(940,3547439),(941,34458075442046894512341010),(942,579409137541858145247805128840),(943,18943669321190374361728578988364128290),(944,15100797081),(946,3383611),(947,1950091627960090666),(952,7637794315864481456267),(953,80273610948675),(959,3547457),(960,7464550728467797809687260811755567),(963,8633913992795529773222),(964,14942313105852063088706),(965,15052993570294320398402),(967,96768164479022),(968,29319845736439718850330655),(970,3383631),(972,3481935),(974,856720401243413320762238025787),(975,1008911880251736097),(977,3449175),(981,13356005721448725102666),(984,3514715),(986,80273610948709),(988,1085463728604979342),(990,3514721),(991,711649014735487006),(993,1089951383434608754),(995,1134986279256989793),(1000,2974017),(1003,32342381650910976496189482),(1007,1080944184179867760),(1010,702641815480746012),(1013,986376289995858059),(1014,1053922586415644778),(1018,35365286459720864111280180),(1019,1080969473349263407),(1020,26296350451642499535708185),(1022,11585118278274758623261),(1023,968382784086392978),(1024,1999017),(1025,15100805213),(1026,11806208973589243494429),(1028,3416445),(1029,65289927079803932852248712),(1030,129204093018158),(1032,3383659),(1036,873799493518352522),(1056,684627416971264024),(1066,87971601719431),(1074,85222285762590),(1089,1135039612953886923),(1106,837749804301860922),(1108,864771402066083904),(1111,1135030265225281660),(1113,927821796849270862),(1115,14315123807345938333762),(1117,981864992377716826),(1119,1008886590141939808),(1122,11585302958295141015578),(1126,1135039612953886924),(1130,1135006073687965820),(1131,11806425149670160793647),(1134,9039931538342447481026),(1135,1139536065151385760),(1136,12349259822),(1137,15168299143),(1138,1089990971155439762),(1139,129206509478086),(1140,72846340947973834312057026),(1141,160950341171361675045633237014),(1142,133605160050835),(1144,118761685901459),(1179,123617277192009961460531234),(1233,1094495120471548102),(1235,14430126215),(1236,864786795631353905),(1237,3383583),(1238,2629919),(1239,13892935819),(1240,7084382987553988771984),(1242,10551947470165694996502),(1243,113813010899089),(1244,1292568830941724704),(1245,118761685901447),(1246,8264979067335235330075),(1247,133606435135689),(1248,113813010768017),(1249,3383599),(1252,13893189647),(1253,968361341193633816),(1254,87421308977176),(1256,594245071879327059109264850984),(1257,11946606649),(1258,14430101706),(1260,113813078196363),(1261,13892804747),(1263,1058448728514674830),(1264,1008911879848984609),(1265,34156139369243293977493518),(1266,11806425149669892284448),(1267,8855419025868775497821),(1268,2482463),(1269,8855301932278463569979),(1270,132505581248717),(1271,10551947470165694996494),(1273,11142315338119512449038),(1274,1008911880251637793),(1276,981898531575644246),(1277,1013406134097330321),(1278,118208171557006),(1280,11806479192865622130736),(1281,109962371203209),(1282,1364608281359892494),(1283,1445688469694529562),(1286,15571108015),(1287,1017919076418715694),(1288,127557778735257),(1289,19647258394216945615552526),(1290,37783211944481459865616416),(1291,15100805273),(1292,968361891486449817),(1293,16175087814),(1294,87971601793177),(1295,932341340871843994),(1296,963850593868234838),(1298,29319845722916825407553568),(1300,3383643),(1301,29319845736440270149648410),(1302,11621863147636018077725),(1303,3416379),(1305,123709487841433),(1306,1134987379708313724),(1307,118209849327775),(1309,9335079445721964413122),(1311,34154552733070276633559054),(1312,15570878639),(1313,11946811542),(1315,3514655),(1316,134154848501913),(1318,968376734893326470),(1319,123709555384477),(1323,120411020517523),(1324,7084265876919165763648),(1325,968356393055764614),(1326,842260551895662682),(1327,842269348257251467),(1328,14430003350),(1329,932341340804694166),(1330,133055269830720),(1333,19647258394225192422604814),(1334,986406526632845459),(1335,3416411),(1336,626470808303217831553005183170),(1337,138554102481008),(1338,14430101646),(1339,139104530268376),(1344,11745443982),(1347,1134992872366907451),(1350,129207046365389),(1351,1597606),(1352,87421711687819),(1353,19647110820264355939139598),(1356,842269899086766219),(1357,14508844000472858901004302),(1358,9334975834338937225364),(1359,15570739350),(1362,1876152),(1363,102816686481555),(1364,309519165923766780676683456544),(1365,3481969),(1366,1135030266030686301),(1368,94905289007684416478355482),(1369,19647110820272602746191886),(1372,968361341596418201),(1374,1695939),(1376,7969898772231695442056),(1377,7932901688646181142558),(1378,134154714284185),(1379,104576695564619044209549341),(1381,52896038924129104346480666),(1382,1135040162575352020),(1385,11142315338119445266446),(1386,38883813485617791311710777597212483598),(1387,19647258394225192691040270),(1389,8892168412026620747834),(1390,8265127720761850642528),(1392,16175136817),(1393,534855082268526168386226962446),(1396,932333094467453063),(1397,118211393175753),(1399,827016490425324027076103684110),(1401,277331515939561726010775109666),(1402,8412728714190879137937),(1403,3481963),(1404,32644945066126123295170586),(1406,3416427),(1408,20771479611373918284407259527203119136),(1410,139103322202328),(1411,968376734893449369),(1412,1080959577744744497),(1413,1080943079768596527),(1414,14020088508102268911676),(1415,68917073721254765286047891),(1416,15369773271),(1417,15101239507),(1418,1080969468987310097),(1420,11806789967628592447520),(1421,7084252354570109820987),(1422,118211594215559),(1423,1026942225639629000),(1425,1080969473349509184),(1426,8855301946026721869968),(1427,8929206034605582499975),(1428,123709823377565),(1429,1026944424662892738),(1430,10066747431),(1431,7084387452663326171179),(1432,1026942225236975816),(1433,14496899225),(1434,8412728729038447247554),(1436,113812541137055),(1437,15101255840),(1439,720663361889640587),(1441,132506990739505),(1442,48060594291948071934803992),(1444,1013397337668722827),(1447,1094495120471548054),(1449,1089995919091949766),(1450,9298240005718076661856),(1451,9298212957725321977899),(1454,1080981572138696790),(1455,70425832635282603967086726),(1456,18136064199188913963876366),(1457,8891893644063322628128),(1459,4612172457219889520669),(1460,123709488251030),(1461,11806479192865420607517),(1462,1974448),(1465,8265069192108837552161),(1468,10551803340134145040406),(1469,1292601819780579388),(1470,981871590654828571),(1472,118211594543254),(1475,262466865186225991416331452422),(1476,788217356233130129),(1480,128108340125846),(1481,932333094467485841),(1482,16175087785),(1485,932332544376094859),(1486,1085484071449370769),(1490,309512515282083774287235506190),(1493,15101296673),(1495,15101296855),(1496,7158178969948368552070),(1497,15168299209),(1498,130307229155533),(1500,97318121816214),(1502,14161477779),(1503,309514329630174497402702397472),(1504,15168118953),(1505,1851561),(1508,5387097863744826253409),(1509,16376537304),(1511,873792346625597578),(1512,94904624852840169098043423),(1513,132506319511759),(1516,118761685926095),(1517,4612203982417885093917),(1518,1974508),(1519,8634085138376321482785),(1520,123709554942097),(1522,1058442130840871051),(1523,133606837780693),(1524,8966090515553747280019),(1525,106114483200145),(1526,27808651527870649867649046),(1527,87421308977238),(1528,123708816728209),(1530,282280554205720108030715330578),(1532,127558517186767),(1536,133603012108435),(1538,129360597014754399646646298),(1539,972895730905137295),(1540,968361891486376071),(1541,940939013525403965817992208413),(1543,19647258430245742634549270),(1544,269902967976462551764787347462),(1546,27808651491857247890653213),(1547,1445724207648178236),(1548,118207567044691),(1549,14497022069),(1550,16980443317),(1551,73148424815414103248486557),(1552,932332544577454225),(1553,12765709898993713274909),(1555,544757697290793403921059741836),(1556,87971601793171),(1557,29319845722916825407553565),(1558,15571107879),(1559,972895731106177177),(1560,14020088509751939129436),(1561,8929206035155875692742),(1562,1053956124741582894),(1564,15168364745),(1565,1085495067303846033),(1566,1026919682631073959),(1567,11806479192865622065184),(1568,72846451646456524241912001),(1569,37783211944482009621430304),(1571,15168250022),(1573,29319808829428677921341469),(1574,118761685434503),(1576,138554640253129),(1578,1026944423790395552),(1580,8412710713539151020189),(1581,118761685508231),(1582,16174784685),(1583,133055269535772),(1584,133055269552158),(1586,1089973375546343570),(1587,133053390512263),(1588,102815478497427),(1589,14430052502),(1591,132506923630797),(1592,11585037196439035723823),(1593,1026940026482163906),(1594,87971601784974),(1595,14497276039),(1599,9298249016765891453144),(1600,1135040163179331785),(1602,932333094467453073),(1603,11806479192865622130720),(1604,1049457474863038614),(1605,18777373921608059592012769921887248418),(1606,1135041812513849533),(1607,1288112508703596558),(1608,15571026089),(1609,1769641),(1610,7969754636150751019153),(1611,12765561280206010277917),(1612,15101263965),(1613,124256626532487),(1614,6368958896100940945220405467365416),(1615,554655172496268449266531500182),(1616,2535585954170733696622377113436174),(1618,124808999395466),(1619,14020088505352482938909),(1620,12953551008),(1622,309517654212968340240143351840),(1624,114859759342597481028821024),(1625,37781330205425513064038426),(1626,122407096840658888262115334),(1627,8412728729037172129949),(1628,8412728726288393060509),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1632,4178651795082777512440015679045646),(1633,932356186829086859),(1634,133600864059416),(1635,8633913992245169733770),(1636,72846451646456524242100418),(1637,127558516859049),(1638,1013397337870123150),(1639,64986920942723869862838410),(1645,96768768688297),(1648,10551947455322220896270),(1650,13577312604388730609711),(1651,1080987066475610142),(1653,19647258443765338347929626),(1654,1089990971020664967),(1655,873796744135131270),(1656,8633913992245169840270),(1658,67706967066798644435615823),(1660,12349464726),(1665,11806208973588706598929),(1667,1008926719497068587),(1669,968376734960574611),(1670,67705712670180088998838368),(1671,124259244040358),(1672,113810192195719),(1673,73450656243293413999018188),(1674,9298167906338033598497),(1675,9298140883638609731611),(1677,15369691343),(1679,127557778923686),(1680,15167774855),(1681,972895729025728659),(1682,932325396946477086),(1683,716157012677836886),(1684,130873008645351149733797930),(1687,16175087782),(1688,8043618171438351753274),(1690,720663362090942603),(1691,927843787484307514),(1692,1080977173152276544),(1693,1080987069697228864),(1694,927828394320977935),(1695,1008911877231206464),(1696,1008919575893254240),(1697,1094475876534681768),(1699,87421443252359),(1701,1080987069696950302),(1702,125907906732129),(1703,1080987070234214486),(1705,8855274911783164182555),(1706,12987070831177165439005),(1707,12765628834750780792858),(1710,7600923336362504347663),(1717,837748702038319162),(1718,927828394321518622),(1719,810742502202261534),(1720,711647913545687070),(1721,864790096045736000),(1722,927847083938414609),(1723,927847086019190848),(1724,13356171399),(1725,7084337941660231131200),(1726,7084391984856363483200),(1727,864770299802542144),(1728,1017931177355690118),(1729,133606434980006),(1730,133606435258534),(1731,1080969473349656640),(1732,101716571013289),(1733,118209446797447),(1734,91270203826323),(1736,9297870667660967288857),(1737,8855148809893817745441),(1738,1008908580776976442),(1739,8264857502583775559738),(1740,837748703112208442),(1743,1080983771161567322),(1745,968361891486474387),(1746,8412728725738905682080),(1747,58034896418080613427060769),(1749,131956429406352),(1751,968361340858089606),(1752,76473561164692741804105885),(1753,1017931727178768531),(1754,14497276099),(1755,134154915733671),(1756,968361340858146959),(1757,68917073739262014017183889),(1759,510083890325488161882828259462),(1764,132504104706229),(1765,2957607),(1766,927825095786635288),(1767,927825093705531409),(1768,15167963241),(1772,6457072074813548388382),(1773,127556369473702),(1775,8892141388779454971934),(1776,15101263905),(1777,8929061897423448850567),(1778,282282671080404632231871774751),(1779,7969961827574884720778),(1780,8892141388778314014750),(1783,16175169712),(1785,16175005865),(1787,4868357726708106529163214493966366),(1792,68917110610238761711534248),(1793,12953469094),(1797,8080547694432385982598),(1798,873801144060690566),(1801,675620217716523094),(1804,8302021236950171861131),(1805,12349472943),(1809,96768768655499),(1811,1089973376754548902),(1813,133605897994415),(1814,1135040163179331795),(1816,128104850071694),(1817,12987070831177367224352),(1818,66496823744058005491163275),(1820,123709756276893),(1821,68917073748282960992985282),(1822,123709823377553),(1825,8744810635517526139046),(1826,118210050850963),(1827,123314123386405014953541657),(1828,601696894136758918143689146432),(1829,11585118260681968443421),(1831,8892384588107202551974),(1832,12349202567),(1833,87971601817747),(1834,133601804148883),(1835,73449327879534231757643840),(1837,4624867290104531573915252033724550),(1838,7084252339176946802713),(1842,8412728726838350250144),(1843,101165808476307),(1845,133056612335814),(1847,123709487833233),(1850,7158124917955404873866),(1856,128658095644851),(1857,12349489327),(1858,132502896582795),(1861,87421510377614),(1865,10588994084000791658528),(1866,13355924648408021327914),(1867,1135039612953886861),(1869,62266173752288553118916752),(1870,1058442681200779430),(1871,37783211917454912755327005),(1872,747778050492341194612722188326),(1873,132504104689837),(1878,124806650757288),(1879,1026923531391565992),(1880,7084387477404552478753),(1883,1135041812513841332),(1884,702640714290946076),(1890,16242204859),(1892,1089987120783999126),(1899,118209849475219),(1901,117658348314654),(1903,133601266843678),(1904,86869069873182),(1905,1135040162575089844),(1907,118209849450655),(1908,15235227820),(1910,72541415948638605697663088),(1912,1026919682631098536),(1913,927840490828922958),(1914,101167217819795),(1915,981870484633411611),(1917,16376537272),(1918,873799492578656390),(1922,16980517057),(1924,58035339139943329654644769),(1925,1008905284121591904),(1927,711654509138894875),(1928,7896044219949998620695),(1932,986406526565703814),(1936,117661569540174),(1938,139103322177693),(1939,12322780866295170981919),(1941,11806425149670160719904),(1942,197919140020263),(1943,8265069139324829949967),(1944,23878056036510077672480790),(1945,133056075088041),(1950,118210050703507),(1953,72842392754699031160512544),(1955,14905473674646081077292),(1960,118761685901462),(1962,12349284487),(1963,837770697841623155),(1966,10551893420373096783894),(1967,932347937874485393),(1972,788217906391629969),(1973,1017931177355690127),(1974,8043645193034236928064),(1975,134155519590553),(1977,86441406191725022686732313),(1978,96218610016398),(1980,58034269170230913495998497),(1982,58035339135439730027274273),(1984,7416311777693990502540),(1987,968370137823658123),(1992,10552217703737335218207),(1993,23878683284360327426474001),(1994,12765583798204147130397),(1995,47153494035810483368894497),(1996,11584825526706189361181),(1997,864776900026572833),(1998,66498926925102680015872140),(2000,526983834202955827),(2001,16175161549),(2003,14020088509750865256508),(2004,1026944424797028512),(2005,1026944423119028381),(2007,1360184397399375886),(2010,1013397337870090382),(2011,11585361481450796834863),(2012,9298239962829606625341),(2014,63145348290970494991996903881989120026),(2016,8855419025868774957083),(2017,309517351944682983435171766286),(2018,8634008573885262413959),(2019,708177872841491411418101317646),(2020,8043708243427744768027),(2031,264946673867810079443064709137),(2032,1974321),(2033,166029410197518),(2034,71032804631086303169601739),(2035,123315045737123898500702274),(2036,737839769391406242160554893322),(2037,15101255875),(2039,133605159772313),(2040,6973711525362110013470),(2043,702645114417717281),(2044,1080977172749623354),(2046,9298212975316300472413),(2047,41875144472763757057525538908229812372),(2052,117660630016064),(2054,8855121781696299016225),(2057,1080987068756779072),(2058,70125667094088869978013728),(2059,1026919682966642856),(2060,10551803340134145040398),(2061,5801348568476083368658189708288032),(2066,8855491099955487432747),(2067,8855279415932480438384),(2069,132503500660915),(2070,1080980472493310064),(2071,7600896314764337471503),(2073,13892771975),(2074,1134986279256989775),(2079,11409670190),(2082,711652310518341665),(2083,6862891440529069260833),(2084,981883686357368922),(2086,684626315781464088),(2089,16980312245),(2091,810742502202146832),(2094,16175005889),(2096,9298239962829606887517),(2097,9298122867041077305433),(2098,138554640253149),(2101,9298140900131283918875),(2104,118761685377159),(2106,7600869300870537158753),(2107,9298240005716868702286),(2108,7464550728467797728579036809797680),(2109,8855139800492855271457),(2112,940910601039015841510602686524),(2114,5111761502069282085085689812615227),(2115,74054971570139839136702616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2447e186df12d9 0x14840ef8985003a 0x14d416b86dd12fe 0x174003803104e2) (w 0x33d400e403180ea 0x14d416b85211302 0x1d402e800704e2 0x21d472d8d4080eb)) (q (w 0x260403a88930062 0x9b4138853505ae 0x15c004801100ba 0x2a9400e84b5000e) (w 0x3c146284007873e 0x2b847984031800e 0xc42ba813b1126 0x18540a486c30a3e))) (q (q (w 0x98c36e801d20ba 0x44429081df0236 0x1c751804d070a 0x14d416b839f154a) (w 0x2db40034031827e 0x13a413b8384809b 0x2ab43fe8c970676 0x25b4334820d10ea)) (q (w 0x7436a86db1306 0x3c144c281df073e 0x15e01888ff000e 0x41741ec86731cd5) (w 0x7425a83850c2a 0xc8c1948071073e 0x15c815805d800e 0x1d5c5178a6f148e)))) (q (q (q (w 0x20b404382eb0ea6 0xbf4131801d073e 0x1c46e48ca9065a 0x13400383230652) (w 0xca46a1401d85ae 0x2db4003839f0646 0x13600e80071c06 0xe7c02684851c4d)) (q (w 0x7600e80070062 0x14d4003831d1c35 0x310200ec39f003a 0x2a9430a805d07da) (w 0x40ac003801d073e 0xe7c191832900e2 0x1e0038b6d000e 0x94200eceb111fd))) (q (q (w 0x2b52018c13d026a 0x245448b89111eda 0x15e7ff81b6809b 0x266c4bc8de51215) (w 0x336a02ec95b113e 0x23e2038cccb0526 0x1d6446894d02ee 0x682040c2871771)) (q (w 0x4405b413f80be 0xc3440b41498016 0x5520b4c8871136 0x156440541558246) (w 0x6c679788928343 0x255a0e0c59312b5 0x3ea0f0c89b0122 0xf8c48540fb8246))))) (q (q (q (q (w 0x6ea0fcca8710ce 0x253209fc059027e 0xc6437241c18382 0x84e10982fa841b) (w 0x32b210bc20b10a9 0xad4109421b87ae 0x3a0c138812119de 0x34d4454421f99f2)) (q (w 0x88e25a8e5314b2 0x11044e08e650bc1 0x9c46e85d884a7 0x1854637832b1992) (w 0x77c0e5822284ef 0x20840fe886913ea 0x147447441cb922e 0x1f6003807c83fb))) (q (q (w 0x21d448b81fb1059 0xad41f941fb9f36 0xade7f385d48447 0x2baa163c4690591) (w 0x35ba164c45513b2 0x2c7a16bc311062e 0x26dc2f085bb0a92 0xc1e081864a85bf)) (q (w 0x369218ac50d0dd9 0x1574603431b97e2 0x225c4458b3501ba 0x156c2c18496863b) (w 0x29d436a831d087e 0x16ac2ad8d12863b 0xc7406e8b350b5a 0x2daa18ec88b112e)))) (q (q (q (w 0xc8e443886109de 0x179c27180670f89 0x224423e86410af6 0x28a440883230b62) (w 0x30c440788070efe 0x1b0444f838d0d42 0x74c30d8a770d92 0x19ec44a888908ce)) (q (w 0x19e0038edf0b1a 0x18fc5b386d91109 0x224444f886108fa 0x225c59a8a3b196e) (w 0x15b403343239116 0x13ba033cedf0646 0x14d40ef819b05be 0x227c4308df70076))) (q (q (w 0x2cd451d8cb71122 0x19c44686d9004e 0x223c36a8007110e 0x226c4458897063a) (w 0x7f46488d6e80cf 0x19c1ec861506b6 0x31fa033c88b112e 0x31820cdc61503fa)) (q (w 0x322218ec0670aba 0x2262191c12f074a 0x302c58688850dba 0x1ddc3b28a291012) (w 0xc8c2778b190eea 0x226c18e83e918c2 0x1634033889d0336 0x221c1f18b351122)))))) (q (q (q (q (q (w 0x227c65b8861000e 0x19e44b888b1476 0x145c59889d509f5 0x285c277431d966a) (w 0x3dba193c1df0647 0x1adc2294329874a 0x5400c86cd0f86 0x17e42ec8a3b001e)) (q (w 0xdb40ab432b8c36 0x3c3c433432d82b6 0xcce77b88fd02ce 0x24421b9c6b700f9) (w 0x25521bfc86f07aa 0xcfc3ba439f8546 0x226c0f2887a867f 0xf9e2aa85da87bf))) (q (q (w 0x275425f806301e5 0xe947aa43eb9376 0x102c16385d487e7 0x1c943ba87b7081a) (w 0xb1e1ea872d1356 0xb0c06c835517e9 0x6a40d3840b081a 0x37206cc7290efe)) (q (w 0x19ec64042c38dae 0xfd636c803886ab 0x7dc0fd83291025 0x20840d1882f01b2) (w 0x1ff437586a10d02 0x1ecc514870f100e 0x16740bd816d1aae 0x366003882107c6)))) (q (q (q (w 0x5ee1a680ef1485 0xfe61ea8a070089 0x762078a010039 0x20ec42981ff108d) (w 0xff60fb887487f7 0x3a5220bccb71651 0x29bc57e857b0d0e 0xb04488875308fa)) (q (w 0x1b4c4918db305da 0x14d436e891d0bd6 0x391479e826305e2 0x243c14d8061048a) (w 0x19ec676807f03ae 0x404a122c1dd0aee 0x244405c821918ba 0x35cc13880111b66))) (q (q (w 0xd2414483cd06d6 0x1b642f581d71c8a 0xdae4fe802d0276 0x133c571855d122d) (w 0x247448a847d0582 0x1b4c49186df0583 0x296409d807f03ae 0x27f41b58db91042)) (q (w 0xb04369892286d7 0x208452c807f0276 0xdac63486df1b72 0xb0609d81d713fa) (w 0xb0412286df1229 0x4ec36c89210dba 0xb062a48b34848b 0x247c41a81ef1135))))) (q (q (q (q (w 0x2084293824c86d7 0x149a126c91b121e 0x7bc40988251062 0x78c4fa824d03d6) (w 0x11742498cc2849b 0x15cc307441d81e6 0x10fe819846104ea 0x8a2226c1770b01)) (q (w 0x20c0274453826e 0xddc3ae44558606 0x11c636c870088cf 0x124e41a80831135) (w 0xe241c582951d5d 0x1b6476244958bf2 0x118436b8b52892f 0x1064593446191c6))) (q (q (w 0x9d40048ca5189a 0x10fc397441991c6 0x118420c847100fa 0x321c4d689b48833) (w 0x11860058de2887f 0x3f1227dc5031131 0x79443b45038012 0x14362af8de08a0f)) (q (w 0x141e48d8507112d 0x13bc3cf822b03c5 0x1f9228fc0070a2b 0x26bc03541e583ca) (w 0x2644ed848b00e6 0x7960f288a880e7 0x2c921a9c20506a5 0x1b5c01c425784ae)))) (q (q (q (w 0x14860518a748917 0xe2293c6d50071 0x2ebc6d5452d8d9a 0x30f47568d2e8a5f) (w 0x129c4df8b1e8a63 0x37422e84b907d6 0x267c18688388973 0x29d229bcc87081e)) (q (w 0x2c0445445498166 0x1f7c3da87730fda 0x1b344c2454b946a 0x20ac06c88148aaf) (w 0xcc1d08c6681b3 0x9c41748d81005e 0x9240568cc68ab7 0x15a610c8f688acf))) (q (q (w 0x231a10ac2151439 0x90611e82411d2a 0xbb218dc2250635 0x28bc3aa83c1165a) (w 0x15ce0e2872d0e62 0xe122bac1831571 0xd945214579874a 0x168633c8e468b07)) (q (w 0x2e922d1c27118d1 0x157419545a9810a 0x1c6be82448657 0x10de02f8436848b) (w 0x6cc09f8c1f046d 0xe5c074836d0aa6 0x290c138891b121e 0x25c0038d7b1d06))))))) (q (q (q (q (q (q (w 0x9ec6b9405980b2 0x2024605886900b2 0x7243968a2f14de 0x1b6c491891502ee) (w 0x208436a80390d9e 0x221c05580971222 0x1b744798d7b1152 0x1fc7418d890222)) (q (w 0x2a0421b827105ea 0x244a02cc0071486 0x16409a81c989d6 0x72202cca43000e) (w 0xad44878271199e 0x299202cc00700b2 0x1640198d8b1b06 0xce13880071486))) (q (q (w 0x392202cc00714c9 0x386c17a8c9b052a 0x88a0e4c271000e 0x31947288cef090a) (w 0x243c05e834306ca 0x1b5401982711236 0x35d213dc0070dba 0x20841bd80f91702)) (q (w 0xc44713834f123e 0x2a0413d825b0626 0xc7c003803304e2 0x319213dc6dd0daa) (w 0xad480b83430506 0x1c48d831f04f6 0x1b5401986dd04e2 0xab41d180bc84f7)))) (q (q (q (w 0x9ec70d82f506ca 0x246c01986d500b2 0xce00388d904e2 0x299402cc6bf0a7d) (w 0xaec1288cef01f2 0xbbc0308d211c36 0xcc2f58a0d121e 0x34fa128c00711b2)) (q (w 0x24446c089fd05c6 0x299213dc271000e 0x283c13d82839a1e 0x236413880330bd6) (w 0x31940088009000e 0x44032836906ca 0x94417c8cc7202e 0x17ac138891b1e66))) (q (q (w 0xf1c00388d90066 0x388c6678a6484a3 0x246c4878399202e 0x9447418bc104e2) (w 0x1c46c80330bd6 0x1c09a8a6484a3 0x2ac04b8d7684f7 0xd7c507827b1152)) (q (w 0x94454080330bd6 0x244213dc00711b2 0x247c41084d10506 0xd946b9820d0622) (w 0x1c413d8cf91486 0x246c2f5825105ea 0x1c01988d904e2 0x51436b891480e3))))) (q (q (q (q (w 0xdc48986cd1246 0x290c090884703d2 0x2c405588a9069a 0x2364059888700e2) (w 0x3f0c4344145800e 0xb0c4918915027e 0x154c0f486cd0dae 0x3a41b68397108e)) (q (w 0x388c18986d90026 0x246c4438149016e 0x1c01589111042 0x9ee0038e5684a3) (w 0xd9410686990391 0x246c14a82511486 0x20840a28033123a 0x2364138807104f6))) (q (q (w 0x176402641c9800e 0x7a416186d7027e 0x290c42385530ce6 0xd14074836d072e) (w 0x388c18986d90026 0x290401780b71d0a 0x221c019891b0392 0x9c4038827b0292)) (q (w 0x1c410814511b2 0x386c1a2820c809b 0x246c026813f9d06 0x2c54003807111b2) (w 0x1c41081451222 0x13444d78910809b 0x29047418d7919de 0xce40408293051e)))) (q (q (q (w 0xb44410890f123e 0x9c402682f91502 0x35ca040c00711b2 0xb44040831907b2) (w 0x9c40268a8105f2 0x136003807111b2 0x1c6b983d90671 0x5d41478e2a8103)) (q (w 0x2a0416880710102 0x9c4026807f05f2 0x3a0a026c00711b2 0xc5c6b983450732) (w 0x1c400388d90622 0x6cc2774081809a 0x1f6c39a81c703be 0x247c491863f0c52))) (q (q (w 0xb4c16a8def0d9a 0x24741cc8ee9039a 0x221c03f829b1c36 0x444019817b04f6) (w 0x179452180e70242 0x22a41a68ccf1b02 0x243c17a8e2300e2 0x9cc13882f9014a)) (q (w 0x1c46c804d0102 0x23640408e1b0746 0x3174201404d800e 0x2060b6886880e3) (w 0x204a073c7f713e5 0xb2442041458636 0x11741f5417b97d2 0x7364d184b88393)))))) (q (q (q (q (q (w 0x145c0e684131865 0x31fa0e6c5d90a7a 0x73422c8b350972 0x212c2ae88570bb2) (w 0x83619d8e82839b 0x16bc06e89bb02f5 0x215c0e685d91476 0x2c120bdc55d1096)) (q (w 0x29c2128c1cd0aba 0x15740e6884b10ae 0x21020bdc17b04a2 0x4ec52f85a318ee) (w 0x117c6e741cd8aba 0x63462d884084a3 0x23c405c42738aba 0x9ee29490711c26))) (q (q (w 0x272c060827303ba 0x2102060c55d039a 0x204c10c8c091a16 0x2a46e740c18182) (w 0x6445a48813149a 0x5ec42d80c10012 0x28a464c8c968183 0x20ec1868d030eea)) (q (w 0x5fc40984e110a2 0x27f415c853f0326 0x30442288470276 0x15740bd885b0022) (w 0x2540548dcc8183 0x3060bd885b0182 0x75c6f382190171 0x272c2ae884b20e2)))) (q (q (q (w 0x37320e6c2e50182 0x73429a856914c6 0x3044e5817b10b6 0x73606089cb03ba) (w 0x14fc07b82511081 0x272c0bd885b0a82 0x204c0e680c10aba 0x170c2ee40c19cde)) (q (w 0x13bc60f85dc839b 0x1574425885703be 0xcf408e42518182 0x1461df801f00a2) (w 0x5945bc90191c96 0x20ec60f85d8823b 0x1dd44d58765023a 0x20fc42f83d71632))) (q (q (w 0x14a442588571092 0x211c0bd885b0aba 0xe412880c1107a 0x9ce2ae8f24823b) (w 0x2de480c80510779 0x2c643ba89ab0eca 0x9cc41d83d502ca 0x212441f8251023a)) (q (w 0x5ec42d85291096 0xe4060883d108e 0x7bc0a24051908a 0x211c425885709de) (w 0x12e208ec0c1107a 0x163480a861b166a 0x1b3442f85d907ae 0x2114423884b10ae))))) (q (q (q (q (w 0x1462ae8051023a 0x2c3408ec6dd10b1 0x70c39681459012 0x2d3c2d8811109de) (w 0x20f40bd885b0aba 0x9462c680510182 0x212c12881c901b9 0x2f62128c85f0aba)) (q (w 0x132c08e4273863a 0x215c2ed8273109a 0x5ec42d855d1096 0x217c428858d00a2) (w 0x1dd458c411d84a2 0x150408881c31356 0x16c459a84ef08b2 0x15744258857023a))) (q (q (w 0x20f4423817b10b6 0x5143bb411d8182 0x163442d884b1632 0x5ec2d884ef10be) (w 0x51602880c1108e 0x16f4619846f1599 0x21440b3883b196e 0x15744258857028a)) (q (w 0x51608e80c1107a 0x20f441d81671989 0x16c425c40c18182 0x4740a280c104a3) (w 0x20ea060c84b10ae 0x211c06083e304a2 0x307c425885710be 0x217c06083e31076)))) (q (q (q (w 0x306423884b10ae 0x212c51d85bf07cd 0x1b6406085af10ae 0x4132028cbaf00a2) (w 0x157442685e1045e 0x306028817b10b6 0x3042ae884b0391 0x163c2c888b68183)) (q (w 0x21547298b44823b 0x101c1fd904503be 0x18920a2c3ad10a6 0x1a5429f417b8db6) (w 0x141c0ef8dba845f 0x14c2128c4ef03c6 0x211a139c35b0752 0x42144794283828a))) (q (q (w 0x205c0f58812852b 0x8040f7883c8577 0xf5c1de42bb8576 0xf5c1df42c382ee) (w 0xb4e1898e9c8593 0xe216ac3d70771 0x19ec1a742e389ea 0xc761a2803885df)) (q (w 0xe21a2c6ad0071 0x19ec2f5434f8d3e 0xdee349803886d3 0xe21d4c69d0071) (w 0x1a3401c43ad8d32 0xf9e33d8500878f 0xe21f5c6a90071 0x19ec37043fb89f2)))))))) (q (q (q (q (q (q (q (w 0x10de35580388827 0x30ca1a6c34d0071 0x2f9c01c44598cf6 0x11be600803888bf) (w 0x176a25cc67b18fd 0x19ec63344cb8cf6 0x13e6476803889eb 0x3232280c67b18c9)) (q (w 0x19ec1f445078cf6 0x145e33d858687d3 0x120229ec67b18bd 0x19ec67644818cf6) (w 0x164633d8ec88b0f 0x3cca2d5c67b164d 0x37401c45ad8cf6 0x16be33d8e2c81bb))) (q (q (w 0x3ada18fc67b063d 0x361401c45bd8cf6 0xf661ec80388b7f 0x2ea2e4c67b1dc5) (w 0x19ec47240bb8cf6 0x153e33d854e8b97 0xe21f2c3e50071 0x19ec0cd4037806e)) (q (w 0x155e2ab80388337 0x156a230c67b08c1 0x395401c455b8cf6 0x174633d8c1e8b9b) (w 0x5ea09fc13f0071 0x9cc01c417b8cf6 0xe67f7803884e7 0x16ea1e5c9a90795)))) (q (q (q (w 0x27ac48342c18582 0x3c429f83728b77 0x3c61a6834901f2 0x25d44b982a309a9) (w 0xe9439e45d391fa 0x4bc2b2822e8bb7 0x8be1d28a49095e 0x3c682980f105dd)) (q (w 0x640058c7301e5 0x5f40fd40f38022 0x77c0ed81d70146 0xe8401a87fe895f) (w 0xf9a1d0c1390016 0x2b41d045e59626 0x6340c88dae8743 0x1aec22c45e78742))) (q (q (w 0x17ae2a286c68bd3 0xe846d781330b45 0xe842f38f868743 0x16741ed8fbc8743) (w 0xc4400943db82da 0x28b43fe45e7862e 0x180640486ec8bfb 0x1f230bc1111485)) (q (w 0x174c29a461993aa 0x98c0038271122a 0x25b47d588728ba7 0x25c40ef85cf03ee) (w 0x173e4288915125e 0x333c45d80311a45 0x187e49782f51c46 0x187c188832b1b55))))) (q (q (q (q (w 0x1f423189f90d7e 0xe6482486090d6e 0xda430786d30b5a 0xcae36886cf0a5a) (w 0x224409d85910a7d 0xcac29a82a30736 0x1adc03e89f9129a 0x25cc304860f0d7e)) (q (w 0xe3448a897511fa 0x1b3c29683690da6 0x1b4400383a50b9e 0x270c09285348657) (w 0x173c19585d304e2 0x1b3c369838d074a 0x1b44003891512ea 0xcae30185e8824b))) (q (q (w 0x1b244a6855d0879 0x1bdc357832b17f2 0xf24439863d0b8a 0x32ec1e783d307aa) (w 0x21442e789e51e56 0x1adc03e8c39045e 0x14d43ba87e7060a 0xda42e982711386)) (q (w 0x24bc45c89710a5a 0x1b4c47e86cf12ea 0x4943688007122a 0x56429c83728657) (w 0xcac30783891eae 0x14b41b486d3024a 0x1b4c1b941258d9e 0x1364645432b8a5a)))) (q (q (q (w 0x14e63308db0887b 0x35cc78582050289 0x17166048d0c828b 0x343c35f86730711) (w 0xda419586090c1e 0x14fa195c6cf0a5a 0x83c71c45cf8aca 0xb6616c84028bd3)) (q (w 0xe2149c2930c19 0x7dc42540398ae2 0x2452201c90f10da 0x13fc4b640818102) (w 0x547bc893289ff 0x1adc087460d801e 0x68600c81a08c3f 0x368c5488c091151))) (q (q (w 0xff610283fc8c43 0xa0c1fe8e5d122d 0x26a46a388a887fb 0x1c2a312c2e5060a) (w 0x982314cf2b060a 0x369c45f462f9c62 0x11b2318c0a7015a 0xda2236c4430bf2)) (q (w 0x3e5c454463393be 0x22fc10388a88c73 0xe7443d463b8036 0x17dc236439d920e) (w 0x2f2c1b7853088db 0xc4e18c83130b4a 0xe8c1cc8ee91c01 0x168c5d8431988da)))))) (q (q (q (q (q (w 0x11c45408771179e 0x11b60598b3904e2 0x11b46c086dd06d1 0x13444124471815a) (w 0x11c613884708c83 0x191e23982f706a9 0x11c413886330ab5 0x248a236c53508da)) (q (w 0x672238c1f91636 0x17e45a1419d9522 0x156e182898d0bf6 0x240c1eb875f1311) (w 0x142c1fa88d50a4e 0x2c441c687330d6e 0x283429a855b154a 0x24d446085f90bee))) (q (q (w 0x97c12e82591ae6 0x156e16282a68a17 0x35322fdca0d0a69 0x4f4230463397f2) (w 0x4f609e85aa88c3 0x1adc4b18d1b1a99 0x19c44c6850b12fa 0x18cc4b145ab8a5a)) (q (w 0x17dc29386338d6e 0x2634285897d0bf2 0x17dc506464b8ce2 0x21540ce464d8bf2) (w 0x146443b90571ca6 0x2c040ef81ff040e 0x192c4c4864d0a6a 0x110c48185ab11aa)))) (q (q (q (w 0x24d42f68449088e 0x97c12c8d731272 0x2634285897d04ba 0xe94508419d8ce2) (w 0x17dc31983f4840f 0x674285897d0bf2 0x6760038671131a 0x72212ccf79117d)) (q (w 0x17844fa425d885a 0x110e2f084b084bf 0x111e03e86b70915 0x23ca10ec21d1c69) (w 0x2ea0fcc47103f2 0x2ac25f40bb871a 0x11c60ce8cb88893 0x112a18dc19d0635))) (q (q (w 0x67451d444b833a 0x14660ce85588a17 0x2caa2aac19d0aa9 0x67400b4559833a) (w 0x4e0ce8012802f 0x12e2006c19d0019 0x67463944b9833a 0x17b60ce8c588b57)) (q (w 0x15aa2fbc19d11bd 0x67405e456b833a 0x17e60ce8eae817b 0x3eaa2e0c19d0b81) (w 0x67457a4633833a 0x19360ce8ef08c97 0x3f92327c19d161d 0x67459a465f833a))))) (q (q (q (q (w 0x198e0ce8cb68cc3 0x15ba130c19d04c1 0x67480b456f833a 0x19c60ce87148cdb) (w 0x7f233ac19d1879 0x67412941fd833a 0x9de0ce827684a7 0x66a16fc19d05bd)) (q (w 0x674298419b833a 0x105e0ce84168a63 0xb0233cc19d1f51 0x6742e842c1833a) (w 0x19ee0ce8c548ba3 0x9ca09fc19d027d 0x6740794273833a 0x179e0ce85e681e7))) (q (q (w 0x38ea0d0c19d0341 0x6743174683833a 0x6760ce83128c5f 0x1032189c1070365) (w 0x23d2342c88702d2 0x18b415186898da6 0x1d4c57e87ab128e 0x1a22346c4270846)) (q (w 0x19ba344c68d13e6 0x1eac40887e7000a 0xbac34489470c7e 0x10cc21384230d1a) (w 0x2f62344c4350862 0x1a362d5825d84ba 0x133c411469193da 0x1094211844c899f)))) (q (q (q (w 0x10942118140889b 0x7cc31989308283 0x243420f88890a2a 0x14b44a3469383be) (w 0x1a6626689248d2b 0x24ea34ec4cd1261 0x157412e469f8a4e 0x1aa6266893e8d4f)) (q (w 0x57c0b68ccd10d5 0x11342c088890d57 0x2eba356c4250846 0x113447a46b181ba) (w 0x314420b83f51112 0x1f64498886b0f62 0x1f5c31685930b3a 0x1094213841f0846))) (q (q (w 0x24ec245892d128e 0x24ec46d82a30a4e 0x1ace1fa88f50a4e 0x24c443584171111) (w 0x20240a083db089a 0x1dd43bb87651452 0x393c1c682fd0812 0xf5c3598271027e)) (q (w 0x107c1fa8c5111ea 0x24b44a38007121a 0x14b4293893b0916 0x50434e893e8283) (w 0x222434984ba8813 0x1dcc66385cd00fe 0x24b400384250846 0x10641fa88f50916))))))) (q (q (q (q (q (q (w 0x2a041558012882f 0x2f0c1f284170156 0x17aa1f2c2710916 0xc741bd85330c5e) (w 0x33e474187a30222 0xaac3168ee90faa 0x10840558a810536 0xc7621284270846)) (q (w 0x222425d81ef1045 0x173403f80a5082f 0xf9418e8773198e 0x108c13885271276) (w 0x24b4003890d084a 0x10641fa88f50916 0x18fc34a431d9252 0x1f9c17380050cde))) (q (q (w 0x18b43ed88110eb2 0x10cc21384230546 0xfd447a84350862 0x24fc003890d060a) (w 0xc7446d869f0282 0x1eac34a42e7924a 0x24fc21384231276 0x29d4492431d8282)) (q (w 0x26420b43e585ce 0x108c1f2807f0152 0x24b4003890d084a 0x24941fa88f50916) (w 0x4bc2af8f508863 0x7cc0f589311092 0x243421284230976 0x23d4245892d000e)))) (q (q (q (w 0x10ce173892507ea 0x222405780370ee5 0xb9c492807f0866 0xb22173c3e50862) (w 0x14b454089470536 0x1c3c0bb8007121a 0x1e6479388db0f66 0x122c496844d0f5e)) (q (w 0x108417383f511ea 0x1a74173429b8846 0x24b2164c141127e 0xfd447a848b0d56) (w 0xa6e164829b1112 0x1ebc57b85270639 0x1094211829b0b02 0x208a14dc48b125a))) (q (q (w 0x4dc3b98b4909a2 0x57c10781d71ca6 0x10942c0816d10d6 0x1e5c537844d1112) (w 0xb9c14d807f096e 0x108c2108141127e 0xfd447a848b125a 0x133a0a0c2e70812)) (q (w 0xa6e09d81d70416 0x2c7401a85cb0a81 0x5fc0be85010ee6 0x4ec0a081830302) (w 0x24fa14dc29b006b 0x1dcc07989ed09be 0xa6c49280a9015e 0x75c105882313fa))))) (q (q (q (q (w 0x24a201ac13b006a 0x50401a829b8d6e 0x1adc0a040359262 0x376c1bc85c88593) (w 0x133449f86150da6 0xb9e0a0841f0682 0x327c05c80c716d9 0x4407a89fd03ae)) (q (w 0x18541178a9f05de 0x13d409d8035000e 0x249417386a90282 0xb9e49882c91252) (w 0x2e0404980f90ee5 0x24a409d82e70832 0xc0c55942e78592 0x148446d807f1046))) (q (q (w 0x1c4868a4314ea 0xe2c1318385071a 0xd6c49f43038276 0x24941cc8675099a) (w 0xe141c582890606 0xb24494813b05ce 0x243401a886b03fe 0x3e6201ac931000e)) (q (w 0x29d414d41ff87aa 0x109421184bb00fe 0xd444481f30282 0xa264988007121a) (w 0x50435b89d51251 0x23d4144892d091e 0x12ec36d892c8513 0x23d414489250122)))) (q (q (q (w 0x22240f984250846 0x24c4003890d006a 0xc1434442898dba 0x24fa173c007121a) (w 0x29d403f82e717a6 0xa6c0a083691276 0x37ba181c2890282 0x34bc31e82631f5e)) (q (w 0x1d6457e893f0c4e 0x2443cd879705ce 0xda418189251e4e 0x108c21082891276) (w 0xa2601a88890282 0x34bc22e8699127d 0x9c449886b71252 0x504311836905d2))) (q (q (w 0x2e42173c28911b6 0x12dc4924303994a 0xad4540807f0156 0x347a15ac4230842) (w 0x9c4687825d0606 0x24fc3dc88228607 0x216266808500fe 0xad41818925096e)) (q (w 0x10843cd86b71252 0x222449881410846 0xa2446d8271006a 0x222215ac2e71276) (w 0xa2446d8271010a 0x3a72042c0351262 0xe8c20780bd05fa 0x290c67c838d06ca)))))) (q (q (q (q (q (w 0x7cc04281c70222 0x1c48680351112 0xa2446d82711262 0x1cd43bf82e71276) (w 0x2e044944085856a 0x50436e86b70b22 0x24ec14488db04e2 0xb9e042892505ce)) (q (w 0x1fc687854f1949 0x44416481c71252 0x1cd4042892505ce 0xa2446d8271056a) (w 0xd444481f30282 0xd64988007121a 0xbf41828b6d127d 0x216003890d01ae))) (q (q (w 0x12dc3cd83af0222 0xa6a144c4230842 0xa2444480850276 0x108c21084b70f36) (w 0xb2449440858282 0x8640ed813b0513 0x24404388891046 0x21601a808500fe)) (q (w 0xad616486a71251 0x21601a8085124a 0xd4164c1df1675 0x50414d808505cf) (w 0x197c4ea408591b6 0x142c19585d88537 0x107c3678369188e 0x21413880350282)))) (q (q (q (w 0x1adc17389288607 0x1f6c18ec77f1632 0xda4697893f0f56 0x109c20f84231276) (w 0x9c40a08007121a 0x1fc3564365810a 0x1dd43ca8a29096e 0x343c17389251632)) (q (w 0x107c21184210512 0x9c401a8007121a 0x2cc20b4289810a 0x24342128423136e) (w 0xb9e03f8085000e 0x249425b831d0f35 0x18d4540807f05ce 0x108c21082890c6e))) (q (q (w 0x504003890d083e 0x3ba42e44289810a 0x34bc1698615090a 0x1b6c4968289127e) (w 0xc0c4a383d706ca 0x23d40a08007121a 0x14ba144c08504e2 0x21ac0a382e78ba2)) (q (w 0x56430a83e30026 0x376c1b287731926 0x3cf42ae8c77128e 0x24a413886d30dba) (w 0x1c486841f0d6e 0xa2404280350282 0x21415a8034810b 0xd40898162806b))))) (q (q (q (q (w 0x85c54888a8810b 0x14b449141418642 0x414c6498d72828f 0x243c32b86550b56) (w 0x18741d185c882c7 0xad65278d3a8513 0x187413682890b7d 0x21a428a8ca08607)) (q (w 0xad4479888702ee 0x248c2bb84cb0896 0x1b74293865302c6 0x16ac12e80331aba) (w 0x2452019c90f0cb2 0x36da019c0330db6 0x14fc2a085910b7a 0x16ac29380330276))) (q (q (w 0x243c1818d730cb2 0x34ea019c6dd02c6 0x9742d2866b176a 0xcc1cc825b02c6) (w 0x12a44ea8d388067 0x15742d589170ca2 0x712019c90f0066 0x26c0ee41639372)) (q (w 0x4162798104856b 0x221a181c20b0bad 0xaec423882103d2 0x222c0ae884a863b) (w 0xd9600c860c82bb 0xe9a1d7c0350879 0x4d42c443a797d6 0x2c1908dbe87cb)))) (q (q (q (w 0x1026098817d0022 0x7a44c2831b1071 0x252444f8d9103da 0x105e0fb880483d3) (w 0x216a20fc52d133d 0x3bd47ab44218aca 0x14b4719899e8847 0x1bd2212c9ab0f6e)) (q (w 0x159412e4427874a 0x3ee45bd81c48863 0x10ce4cf889b07be 0x32c421ac4a515e5) (w 0x232c219843d8352 0x1cb440487251f72 0x21ec4cf8b6b04fe 0x7144d58775029a))) (q (q (w 0x10cc16584071136 0x7144d58775029a 0x3d1a165c89b080e 0x127c02982cf0e06) (w 0x6a437680df003e 0x20240e18c230afe 0x1ddc4d58a290e4a 0x7e01a859d0eea)) (q (w 0x308c2bf80df1821 0x201c21e40538b3a 0x14c3d98a290e52 0x35425140538b3a) (w 0x28a40d481a70afe 0x1bb440788070e52 0x1bb2029c59d00a6 0x20240d48cb1086a))))))))) (q (q (q (q (q (q (q (q (w 0x14c0e1872d0e4a 0xbfc048808b0112 0x9fc17e82b30a6a 0x1fc00f8b6b029a) (w 0x267c7dc859d0596 0x226c31184071196 0x14d200fc97510f6 0x9fc15240539486)) (q (w 0x1142068cbb077e 0x11601a877f0e1e 0x3562ea86d120c1 0x247c2dd80450f82) (w 0x232c0698117000e 0x65c483815f1316 0x226c0c3887b03ce 0x1edc06a4045831e))) (q (q (w 0x151402281c31356 0x3bc0af89970a7e 0x61c43d81e701ee 0x11636d818f1136) (w 0x3dc0228b691301 0x40944e983f8808b 0x3d4077815f0a4e 0x65c43d89071136)) (q (w 0x14d40c3818f123e 0x114210853e81ab 0x3dc07786b712ce 0x3bc0038a4301aa) (w 0x2442b9404581ea 0xda41fb8535204a 0x7445c086db12ae 0x1adc4b384f714ae)))) (q (q (q (w 0x35648380110916 0x1034205827f1939 0x2b5a06fc77f0e1e 0x32c812809105fa) (w 0x38429a80bf0a5e 0xda425585ad07ee 0x1b6c4ab83d70b16 0x16ac5c0899f0bda)) (q (w 0x247c36885610aca 0x1c27b8a5703a2 0x354c24586b712ce 0x64005890701aa) (w 0x2fe0df80450022 0x310c3e086810ecd 0x409443d90611aaa 0xf5c4c085350812))) (q (q (w 0x2e045b4854507ee 0x295c1b4899f123e 0x494003813b09ee 0x122c35b89670db6) (w 0x241c2bb80bf1136 0x157425840bf8dbe 0x1c6148a570bb6 0x77c02286b712ce)) (q (w 0x36aa022c48b017e 0x16ea05fc20b041e 0x15140a98c2b1c8a 0x1144f3887b123e) (w 0x267a06ac9811ea2 0x13a448380f10bfa 0x15e419d834d1c1a 0x25d400880190016))))) (q (q (q (q (w 0x13a41ce40e1808a 0x3841a68e0d0a8a 0x2c2406a89670af2 0x4400c800b14c6) (w 0x47c080891f12ea 0x21ec614821103be 0x8544c0820913ce 0x8541088dab008a)) (q (w 0x3d42bc40d59852 0x173206ac11f01aa 0x41ec2ea40e184e2 0xe3404e40f193ce) (w 0x4034584807f013b 0x148453a8bbd0b22 0x247c2a485351702 0x4061da80d5000e))) (q (q (w 0x2e0208fc1df1b45 0x2efa080c10107f6 0x77c58489810a0a 0x25d47298321041e) (w 0x1c48f80d5008a 0x149c1ed8996824b 0x1ddc3d887651012 0x7dc20b8c050eea)) (q (w 0xf5c092887b02da 0x11bc070899f071a 0x1c48f86b70a5a 0x1144ba80d510b6) (w 0x3c2080c10112ce 0x402092c9810a0a 0x394c05f81018262 0x3c460c8f94817f)))) (q (q (q (w 0x21ec4ba8981024a 0x2b2c05c89fc824b 0x44005853f01ee 0x5b41da85bb0202) (w 0x21ec003891f03ee 0x2fc098897510b6 0x4942ae804501aa 0x16ec60287b10f7a)) (q (w 0x247c0fb816d076a 0x25d442d887b000e 0x11406a80bf0262 0x14d48128f92829b) (w 0x259c35b80e10a4e 0x4044ab8835029a 0x247c0fb83b50b76 0x2fc42d887b000e))) (q (q (w 0x2da44b3410181aa 0x2b4c4cb85270d6e 0x98c20587751386 0x14d407b807f071a) (w 0x30a40ed8e671b1a 0x494080821913f6 0x7dc60287b10f7a 0x1c098891f0b76)) (q (w 0x5b41da80d510b6 0x1144ba80bf10f6 0x241c3698fb8817f 0x11fc7f44101817e) (w 0x15147238ae30e9e 0x1ef417680f10986 0x102c3ba877d1386 0x28c4f389570202)))))) (q (q (q (q (q (w 0x2acc3fb82ff0642 0x3cf4122838d04c6 0x77c03f80071c8a 0xe8468581dd0a6a) (w 0x25d44c5800b0266 0x63406a885b008a 0xd44c080bf120e 0x2fc179890681ab)) (q (w 0x35606a80f192ce 0x77410c855d04f5 0x3c409983a11a16 0x2fc483818d0022) (w 0x157c29f40bf81aa 0x3564b3812307f6 0x259a078c0190c65 0x303c4ab8119006e))) (q (q (w 0x1144ba83d70b52 0x11dc20f80bf1136 0x226c02283f5120e 0x88442d81df017e) (w 0x89441a8227123e 0x107a080c38d01e2 0x3a0c29a412587ae 0x11dc0928487029b)) (q (w 0x2fc44d8045120e 0x20d4113891f03be 0xd3408080f1044a 0xfd4483410187ea) (w 0x496003891f07ae 0x14d20a9c38d0299 0xc6c5658835090e 0x6435b896703a2)))) (q (q (q (w 0x40405f889b0022 0x11dc1eb8007123e 0x11405f889b120e 0x4020cbc007123e) (w 0x124c55941a78d6e 0xe3407882251612 0x259c79e8e4504c6 0x65c0628535034e)) (q (w 0x3c6003891f017e 0x14d4584849302c5 0x3e45b441979136 0x247c1c681971486) (w 0x2fc44d8477000e 0x3e600881d1008a 0x33e405a8a750a5d 0x74405f800b01f2))) (q (q (w 0x267c36985c30022 0x1adc4b3831b01e2 0x192a078c1010032 0x7ac42d836b0032) (w 0x247c05f889b01e2 0x36cc15840f1800e 0x7c722853506d2 0x11444d8fc1018a)) (q (w 0x2fc003891f07be 0x12244e482ca803f 0x3f0432784130c46 0x1c48f83df1136) (w 0x25d44cf859d017e 0x440e8887b008a 0x14d2062c0f1003e 0xb2c0f080f99596))))) (q (q (q (q (w 0x2fc1ef889b1f82 0x1674003891f1f72 0x21ec0228975133e 0x3e2080c01103a2) (w 0x3144ab8101057e 0x440e8801f120e 0x11444d8fc110f6 0x3ee44cf80bf07be)) (q (w 0x7e003891f01e2 0x464350832910b5 0x259c2748bed1d3e 0x25d44cf859d003e) (w 0x11444d8fc110f6 0x3c4003891f07be 0x15744b3401f817e 0x132c28540c58d6e))) (q (q (w 0x1adc4b380450032 0x7e06285d9003e 0x25d428a803b083d 0x3c443d80bf008a) (w 0x316003801f01aa 0x226c43d8ac7083d 0x149c4cb80bf01e2 0x255c0228975003e)) (q (w 0x4441a6805281ab 0x1cd467081c30122 0x21ec4ba80d50f66 0x7c022889b1f82) (w 0x255c05f80f11b26 0x1d6c0ff40d5818a 0xa7c5178391071e 0x4643fc872d181e)))) (q (q (q (w 0x241c2dd8967080a 0x149c4cb83f5006e 0x364c003891f01aa 0x262c06980c510b6) (w 0x226c0788fc110f6 0x7e00f8045017e 0x15e2062c1f30801 0x267a06ac121069a)) (q (w 0xd5c1de40f1824a 0x28ac3e085090e1e 0x3c42c98e33142a 0xfd4483852d133e) (w 0x7cc022897501a6 0x2fc44d8007123e 0x13e42a2801f1302 0x141421284e481e3))) (q (q (w 0x35442d80f112ce 0x25d4003891f03e6 0x260405f889b008a 0xd438140f1803e) (w 0x40601a870481f3 0x1e2a092c0350f11 0xd437c4197806a 0x6a601a86fc834f)) (q (w 0x32d20e1c0350fe9 0xd40b741e7806a 0x7fe01a875e82df 0x13a105c0351601) (w 0xd4723404f806a 0x69601a81a48423 0xada10ac0350c25 0xd41634225806a))))))) (q (q (q (q (q (q (w 0x9ee01a8454844f 0x168208ec0350239 0x149c4cb4035806a 0xa7e05587de84ff) (w 0xcca0d5c1ab00f9 0x6fc28f42a5837e 0xace7848f7c8563 0x2e020a0c0070281)) (q (w 0x140215bc25d0b96 0x2aa448242bf84ea 0xb1e47989071216 0x226441984871239) (w 0x1adc353807c8597 0x21ec0368834859f 0x1862036c91f120e 0x122c24882f38d6e))) (q (q (w 0x2a7c1cc854c8667 0xcce36f833286af 0x1e7c0f182df09dd 0x38c43042df83be) (w 0x178a1cec887113e 0x28cc42f43f78cc6 0x248a0f4c1df03d2 0x217c68a81f3074e)) (q (w 0x26140f8883903da 0x14d20f4c89f03d2 0x9c424241ed998e 0xe9e0ef81da83e3) (w 0xfe60c8817f03f1 0xfee03280a71501 0x21120cec19d16d9 0x101647c88850822)))) (q (q (q (w 0x101e37785c709f5 0x7ac4c0864b10b5 0x25041ef836b03e6 0x24721b5c91f1136) (w 0x7cc44243df965e 0x7cc491441791e6 0x1adc51041f3913e 0x10862c18cf8883f)) (q (w 0xe34540807f02c5 0xc7c17e8f570cda 0x136408e431f84e2 0xc145b68956884b) (w 0x44c07c443385fa 0x10f654f85c8886b 0x23ca226caef1b3d 0x27d222ac91502ee))) (q (q (w 0xcb2187c311061e 0x214a188c12d007a 0x368c2e2432d8182 0x365c59f88be88ff) (w 0x121660483b51a16 0xfa243c0dd0bbd 0x41c201fc563025a 0x172c2a144898aca)) (q (w 0x12240ed44918a82 0x177a244c13903be 0xe9c04d89e10d06 0x1224007800703be) (w 0x4e4231849118b6 0x121c4f043a78016 0x1c0ef8c0915d2 0x150c17184890272))))) (q (q (q (q (w 0x4e61d3813908c6 0x3fdc41081f510d1 0x3422d8ac0874f 0x3c03d80790896) (w 0xf483880c888b7 0x1c0ef825f03be 0x1c0ef84430272 0x77c221425f8272)) (q (w 0xfa221c139000e 0x3c2f18663035a 0x55c084845a807f 0x27d401e831102b6) (w 0x97c221812d007e 0xf609c800703be 0x77c01e85e10f3d 0x23fa01ec139000e))) (q (q (w 0x159401e403f882e 0x4b618d831c807b 0xf4258815789de 0xf609c800f000e) (w 0xbe417d828f0cd9 0x13dc0c3858a8273 0xb640a78a4882b7 0x16d40dc81070a0e)) (q (w 0x964037818b043a 0xf40ef848b02b6 0x1c4fa879f0962 0x4bc635414f8dc6) (w 0x1e7c258860d0bda 0x190a0adc14f000e 0x48c08185ed0a32 0x53c2dc815b0032)))) (q (q (q (w 0x1c4fa879f0962 0x56e36881e8829f 0x1b440d6c1f31309 0x112a0a7c007029e) (w 0x18c24685b51f02 0x1e7c25881df00de 0x6e6215800713ea 0x16e42f680430341)) (q (w 0x6dc1b380568087 0x40c27b80fb0086 0xf40ef81b904b2 0x1c4fa879f0962) (w 0x962021c6e30856 0x56c021818b030e 0xf4003879f029e 0x7ac0d780508087))) (q (q (w 0x1c0ef88a90f7e 0x6ba028c5b1007a 0x4b402185b103be 0x10c0038051002a) (w 0x78c00a82c080a3 0x1efa02bc00709de 0x1c028805703ca 0x942028c043007a)) (q (w 0xc7202bc019000e 0x16c418d85dd0abe 0x10c028801900ae 0x22a2021c00703be) (w 0x1a0c71e8e191fee 0x29b401e8de10aaa 0x75c09485e90806 0xf478c800703be)))))) (q (q (q (q (q (w 0x77c28b85de80a3 0x75a028c05105c6 0xf43f281f71396 0x3fda02bc1df14da) (w 0x77c02b8a190fd6 0x7d43f5882080af 0x21a44548a190182 0x29b401e800700ae)) (q (w 0x14602885e903be 0x81414189cb0981 0xf400388bf1152 0x10c02881df14da) (w 0x77c3f589e080af 0x14400380570aea 0x18e445f40578086 0x7ec09481d5012a))) (q (q (w 0xf4003805707fa 0x10c02881df14da 0x60c31c8adc80af 0x29b402880570326) (w 0xf400381df0086 0xff42b28c2e8087 0x10c003819f01ee 0xff409481df03ae)) (q (w 0x2540ed4043800e 0xff40fd81290086 0xc0c021c00703be 0x334148804880a3) (w 0x47c31d40578192 0x77c1458007007a 0x14400389e10252 0x22a2021c2c90086)))) (q (q (q (w 0x1463df801b03de 0x55a060c0a50a69 0x176c25880c982ba 0xfd4021c0070086) (w 0x41c1f781b2819b 0x4bc1f385ce81f7 0x6240d981090dbe 0x1e41f8830704b2)) (q (w 0x12c4021803d03be 0x33400389f50f3e 0x1c2b284b0819b 0x41c0978c94820f) (w 0x62407d801313ea 0x10c00384b10f3e 0x552083c0cd03be 0x3ec00b804101a2))) (q (q (w 0x77c0838259030a 0x1e7c2588043007a 0x346066800713ea 0x112c00b83470209) (w 0x48c08186430082 0x96428c81a1030a 0x334068806f00f6 0x12c43cf89f506ca)) (q (w 0x10c01e800703be 0x1c064850d0083 0xacc0eb40418082 0xff40fd8129090a) (w 0x10401e800703be 0x188201ec2c90086 0xa0c4f0847f040a 0x104164803d160e))))) (q (q (q (q (w 0xf60ef80070086 0x434065805f0375 0x10600480110092 0xd0c05e80f51539) (w 0xa4a021c24701d6 0xdbc5e540bd850e 0xaa429a40c98b4a 0x34617e8786819b)) (q (w 0x2075c54b0a69 0x169207ac1bf0802 0x3e7207dcefb210e 0x2e7462e845f0a3a) (w 0xe340ff407980f2 0x4164de896c8207 0x41e0828cb31309 0x1e42084c0450fbd))) (q (q (w 0x3602086c9731ffa 0xcfc565400d801a 0x21d44c083d51632 0x48e09c8cf8823f) (w 0xbaa094c3a51c35 0x48a096c2ed04d6 0x2b2a091c2710842 0x524280414f8222)) (q (w 0xb0c1c6820c8293 0x26d43968a2f087e 0x53e0bb83d7029e 0x14d20aac29b0391) (w 0x90c6874157829e 0xba4224824882b7 0x61e22e80370a06 0x1fc4d58f910245)))) (q (q (q (w 0x5dc20781630eea 0x6862cd8b868327 0x14d20d7c0990fbd 0x163c09241b38246) (w 0x14b44ad4125849e 0x45608a89e4836f 0x19ba0dcc1a70849 0xa7a0e4c5f10be6)) (q (w 0x3a418940b18162 0x179c032806f0aa6 0xbe46638a810246 0x48a052c0a504e2) (w 0x892074c2710292 0xe3c38381238422 0x32f453541498986 0x7561c8838f04ca))) (q (q (w 0x1ef426180350449 0x1d140ea8c870efa 0x45c04281a901f2 0xba429a41a987ae) (w 0x79629d859083ab 0x1dd43db8149190d 0x2a040348cc683d3 0x89c0888b7880d3)) (q (w 0xf5c0b285a71596 0x343c1f2824283d7 0x3bf20f7c8e30666 0x232a0f9c2710846) (w 0x1a6a0fac23b09aa 0xc2c10a420d8b2a 0x20241ca82c2842b 0x1dd43bb87651452)))))))) (q (q (q (q (q (q (w 0x305c205421d87ae 0x45e08b8434849f 0x94649186d11229 0x1ba212fc5030a69) (w 0x712135c5f50be6 0xf430f4227844e 0x6744d885a48517 0x2f7432885ab033b)) (q (w 0xa3e1f6835b16da 0x322148c6b700fa 0x1bcc32885310b56 0x3261f6835b17ba) (w 0xa4614886b700fa 0xfb42d582990895 0x2db2149cc390cb6 0x6761ad82f7033a))) (q (q (w 0xda40ce82930825 0x307429842938522 0xa6630a835b0de6 0x2ab40fc8a2500ed) (w 0xa6e1eb8a6a80ef 0xa4414982990825 0x9ce6f982728523 0x1ddc55681f90c01)) (q (w 0xe341b6801d037a 0x761a2822d0d86 0x309c10180770a69 0x8dc00e80710a62) (w 0xbf474b906506b6 0x11145ee863d16da 0x18542968527119a 0x1b0a00ec2730a8a)))) (q (q (q (w 0x11ca038c3450756 0x14c41d98efb078e 0x22bc00e856500e2 0x6fc1ad8c5104e6) (w 0xa4429685270c2a 0x1bcc1ec8530803b 0x7600e829106b6 0x1c682982710271)) (q (w 0x1de3ac8fe3009d 0x36aa101c3691419 0xc483a4291803a 0x79404b853f03a2) (w 0xda47ab82e900e2 0x36d482986cf04e2 0x28bc3458bd080e3 0x199c23e872d0976))) (q (q (w 0x255c483899703c2 0x180c7ab4293837e 0x36c435786bd08b2 0x1fc1bf80cf05ba) (w 0x255415183b119d6 0xc1447c80751de6 0x14d430d81bf099a 0x1c463b82970d9e)) (q (w 0xa4482984270c3a 0x1b3c1498db5003a 0x746cf80710a6a 0x36c2067c61d0522) (w 0xc7c7ab8e430d7a 0x186c3678271023e 0x47e30e8f0b11fe 0xa7e39c87dd06e1))))) (q (q (q (q (w 0xe441c787750cde 0x13c0b189ab0fe2 0x6c433483050762 0xcb415e811f0a6a) (w 0x6fc82984271e16 0x23fc6da861d0c22 0x4144a7897b117a 0x253c4c084c51302)) (q (w 0x3d5a067c01d019e 0x9c41b48f6b0272 0xdca08fd0530d9e 0x9c419540cf819e) (w 0xa4e36782928553 0xec2159cd9f099a 0x269c15182970b66 0x30c36785cb12aa))) (q (q (w 0x14e403d83311de6 0x10cc2d58c4b10de 0xacc49388f900ea 0x187430d81bf1b3e) (w 0x159435f86bb0a8a 0xf2214bc2a90a6a 0xa741c8838f053e 0xec40b18aab0eea)) (q (w 0x131418287311356 0x4144c0832d13de 0x22f44bd894f12da 0xa5c14fc1b111fe) (w 0x740df82a90a6a 0xdcc06785650522 0xa4e1498d9e819f 0xd40d3811d0ba9)))) (q (q (q (w 0x26ac3de89b50226 0x1dd43be80890116 0x22c403a884d02c6 0xc144f2895111f2) (w 0xd60df84cd09b2 0x367c03885350526 0x80a038cc93084e 0xc140b1411d8d9e)) (q (w 0x260408e85350362 0x740df8071020a 0x1264364838d0522 0x1abc2658db50896) (w 0x492038c0cf0d82 0x33e6758a25053a 0x65c273858f1455 0xe3c06783d30e0e))) (q (q (w 0x1d442680350722 0xc144a888f91162 0x6fc26684d309b2 0xa7c2a28d9f0526) (w 0x740df82a90a6a 0xd61b980710aca 0x44401880d11525 0xe3403f80970a7e)) (q (w 0x3d5c09c860f03ca 0x36d4367827106d2 0x53c24d83b88063 0x13344cf890707ae) (w 0xf5c10e8b1880e3 0x249c47c895b0382 0x1c66cf807112ae 0xf5c0a7843b1631)))))) (q (q (q (q (q (w 0x253c4b689851302 0x71a03ac8ff1266 0x5cc0b78085011a 0xd40388074810b) (w 0x379413f4035803a 0x255c4cf814f0a6a 0x82c293895480e3 0x25444ad814f0a6a)) (q (w 0x367c7fc8071099a 0x7401a852d00ea 0xd61cc80c2803b 0x1c626d8f7504c1) (w 0x1d60cd85610971 0xd5c046c35b0ce9 0xda43038bc31a5e 0xa640ce40c38c2a))) (q (q (w 0x1b6c1b480c30c8e 0x2db456d8d6a819f 0x3fe447c80cf07b2 0x32414740cf803a) (w 0x1d42061c3730186 0x89c43d40c99fc2 0x7208ecd5301a3 0x1b6c00e41258da2)) (q (w 0x162c03f8068829f 0xbf40c585ed1426 0x7ac711811110f6 0x29cc3ef850107ae) (w 0x186c02288cb1316 0xba40f284cd04e2 0x5be1b4827108c2 0x6fc2c685ed0239)))) (q (q (q (w 0x34208ec98b1196 0x232c0df8d5320c2 0x74415f40d19316 0x102022c0450212) (w 0x12cc33282e104b6 0x18c2c584f1205a 0x124037818b0196 0x79430740098012)) (q (w 0x18e08981a88083 0x344022822f0011 0x2b5c17e87f7023a 0x2f0c539902507ae) (w 0x14d4048861b06d2 0x30c092814f02de 0x26266801d019e 0xbfc7ae89ab03d1))) (q (q (w 0x12c56b80630602 0x267c022885b07ae 0x244465898b204a 0x283429a8207099a) (w 0xba4075404586d2 0x3c21480150032 0x53c1b480450012 0x30c067801d024a)) (q (w 0x1a941d7400986e6 0x420437490790b3e 0x28344048aab0c22 0x2c6429a87770ef6) (w 0x256c1eb820b0c7e 0x1b6c1b489550da2 0x22c4493895712a2 0x33c00e80c30012))))) (w 0x4c01d0916 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,34458075442046894512341031),(2,472924145463132199),(3,193),(4,554659404363947963723140038687),(6,68312204942530586887913638),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,554663031657942712200563261471),(15,131956496031856),(19,15101190345),(20,12550824087),(24,344401648841054550641345704291781954502687),(25,1067482318733049920),(26,14429888659),(27,118211392725106),(28,123707206082674),(29,58034269075629479643316253),(30,1761313),(31,8265006138415519318049),(32,8338896711247562326131),(33,626459624484800606146279850118),(35,534850550051387489403358281862),(38,524334),(39,8782530966035846037480816169443342),(40,58034269170234212299620385),(41,11946606638),(43,60452194623461913275760774),(44,1049456924771688598),(46,41875428490876228158385511652596768800),(51,1013431425616298014),(52,8633990559486753161358),(54,4868253730072293132584077790273550),(56,1058444880223805582),(57,113813211979915),(58,9298244502170275168371),(59,1072086299564922611997035716622),(60,72844938747692714084671602),(62,14362820694),(64,8043645193032022056987),(66,8296213653474466247241273599811609),(70,132503232118951),(73,118211392823435),(78,55918980662457585532928014),(79,9335061360394082050091),(82,4746613748160079164031699694887057),(88,8855369496720516964464),(93,981900727042334777),(94,13289005225),(95,131952066846832),(96,113809185431598),(98,37782510941182860571664415),(100,72840178978752809002123296),(102,102815948431406),(106,10268860530),(107,130871754289266088239955982),(108,539789010548616072404778049552),(110,995415378846400626),(111,8782565638935674197615564604915744),(112,96217938944114),(113,96718677764131256539545629),(114,132503030833198),(115,747788326361744865268194467854),(116,62266542687165628726509683),(120,1080944732324888602),(121,118211393192083),(122,58033051464419825246535711),(124,1823976541990764550),(125,72846045737006713424748696),(126,7932883666001871388806),(127,118761685950611),(128,1841990940500246534),(129,3752528059345680116802247610196002),(130,8265123232001669980187),(131,343041848662213785122819237991125008777247),(132,1080984316354281584),(133,1058459723630895255),(134,5111746641948974820441273131073567),(135,14362001441),(138,3568530311641514038679803465811735235380133920),(139,14942015839136175546378),(141,12550865062),(143,76472528047948720265093235),(145,8276094665860160089348510792810521),(148,11812593817),(150,747788327911460495553596801038),(156,833264898855452814),(158,981902930159394931),(159,132503500611698),(160,87421711687744),(162,67706930258886040453578785),(163,105561438699584),(164,3925101312742167678799194081404364583195639833),(166,12349489198),(168,9298212941231439978587),(169,11945844782),(170,1058469621920293058),(171,37782289463144991307333663),(172,14496997542),(173,68312241840530028770705542),(174,878307491057958945),(176,846779545692643475),(177,19647110820264355939172366),(180,8855301933380122583070),(181,837748703112060986),(186,15168053417),(188,4612095886679368613917),(189,120409812156531),(195,8634044614227891970162),(201,433306519210621801778221678623),(208,17614157433571938891911315331521527814),(210,1022662088029581465168818470943),(213,963874235381686358),(214,9298167925029865488417),(215,72543186786529536023511152),(216,8265069173412978876431),(217,10067492910),(218,13893132430),(219,113258020094030),(220,2292159902540378463859745679818758),(224,9298140911124588765262),(225,4317051569790144544820),(228,202317723639856),(229,8265073695707525283873),(230,1139534415279685789),(231,9335137992516180656288),(233,1646745),(234,15168225326),(240,8855364983772758269967),(241,864778000343892001),(243,14942272545964605792262),(246,8633913987295756763182),(247,1017933926739075266),(248,16174719151),(249,58639765268863482892173427),(250,11142914320168420458531),(252,1135012671697158205),(253,1008911880117420065),(254,8892375600152152965314),(255,2312459633631955943478551856406562),(259,15571017881),(260,87421711761561),(261,2535581007247792759326507889188896),(262,29319808766378283138105373),(264,15052993577442018426905),(265,62569069307998211073687698),(266,279804675123395132347954634786),(267,87421711687815),(269,37782916774043986778521632),(271,71032029728205474293293190),(273,594282250333222840224126910603),(274,1010265462141132823407404638240),(276,932332544376094855),(277,15100747921),(278,15570804917),(279,14429929625),(281,932353986195079307),(282,132502493798545),(287,282282671080314553641247957006),(288,1630431714076123171),(289,873790146729820294),(290,968376734893260864),(291,873796743799586950),(292,124804368777350),(294,864777999537676319),(295,37783211994006760236449824),(296,105561438502976),(297,623989789920897730672067838097),(298,86446239720617418101612558),(299,1080969475833340048),(300,67706930159792552986853409),(302,14497276111),(303,1053956124741525550),(304,810744151738220686),(306,161630893957126),(308,1013427577728393385),(309,208915598712892),(313,16175005810),(315,1085496717913743554),(317,1072086299564918101250582765585),(320,5111761502069281994995005567393822),(321,1008911879848075288),(322,842268249483878547),(324,138550546079859),(325,942113),(326,842260551895662620),(330,5111761502069282085085691826634816),(332,16980517009),(333,309504657042845805769784557582),(338,981886983817388059),(339,10994736881380184383498),(344,10469253151),(346,716157013214765191),(347,8043748803866770161779),(348,1013428124329853073),(349,711652313672458273),(355,41875550224943700084874300167228350496),(357,4746559263987459479714847820873754),(358,11946762390),(359,123708951183475),(361,1085496714558021798),(362,2535585955985303166299219354181646),(363,6641625099887354978334),(367,7637816833862081413153),(371,594279228867363654724167532659),(375,837768498751094899),(377,113813010989171),(385,118208171581585),(388,8633778871607937736737),(391,8264938578374802260001),(394,37782916774041237999403034),(396,117661570113708),(398,864778000075456545),(400,87421711704209),(401,8301899612269288063009),(403,1013415479879106593),(404,16376406169),(405,16980320422),(409,14698537099),(410,9298167939323516395550),(411,14508844018487257410486286),(421,97318390079534),(422,12013690994),(423,1099002567986659442),(425,48060520500441234064810012),(426,1135039611745673331),(427,127557778858165),(429,1974445),(431,124256559382663),(432,14508844018487257410486289),(434,1008913531800895521),(436,15705333875),(437,1080969474289303585),(441,14362820723),(443,1053939631262097546),(445,134705409581170),(447,7600923335263932358715),(448,309519165923762277076183547933),(457,132506923172013),(461,279798327561762288056119066655),(462,6490995052982603582574829605486622),(463,8634004010904221769771),(464,118210050777247),(467,7084252369418885275673),(468,124808731189362),(470,15235178610),(472,14508844018487257410519054),(475,1135039612953886941),(477,1044959372928270542),(481,8855365002462174257199),(483,16443531378),(484,911158025053197449290488053794),(485,91280983714334314741415950),(492,16174719090),(493,940939013525403961419945697309),(495,8633941019883402027051),(498,120410953343123),(500,1135034664279015539),(501,16980549746),(502,1974467),(505,1253511),(506,1532018),(507,8302007720652993462429),(508,9298023791699646570557),(509,96217939009675),(510,1008911880117485601),(511,896306371543924372040243961903),(512,37782510941182860168790047),(513,878307490923741217),(514,5801279234161443785724697627803695),(515,326709956585003488761982289980815722135566),(516,927837191421534355),(520,86441406191734919298015257),(521,1135035763589070963),(522,14698274951),(524,1695879),(525,8265123235304366096417),(526,71032361864187038898970758),(527,963850593868234867),(531,14497276057),(536,14430101657),(539,16443416690),(542,1135034661795446899),(544,9298172442926029996188),(547,14698594490),(549,116561924391106),(550,6774919089568719059797132448415758),(551,1080987068757311552),(552,57491484122092335728539755907505143818),(553,113810125045895),(554,8043645209524696244251),(560,968376186211197043),(562,963883583378350214),(563,70728580684588718048231560),(566,963873135265734702),(567,101165741269106),(568,1013428676837523613),(570,932341339932188702),(571,8855419042361449373723),(573,57491443542417847953778846112267059206),(576,837770697506103411),(577,262473514573395310948597170186),(581,1794162),(584,8043748798918967836787),(586,1049441529058607254),(587,1859771),(595,1053963823471059151),(598,107212048482320),(599,67707483715244299234992161),(600,1008911880251703329),(611,4564076983260720467581598351704078),(613,981903480452620403),(618,11142342363015744405542),(629,1925207),(630,4612208486017445355549),(631,864778000343957537),(634,102265252798579),(638,981902380739747986),(639,8265123215508995792923),(640,837760800223543411),(645,1139534415615557826),(648,1368110),(649,8043465012764586795031),(650,105563720744993),(656,118211392823441),(657,1597518),(658,465519862336850895076083253388),(659,1925234),(662,2072690),(663,1080984871278067856),(664,132503232151720),(666,1425454),(667,792357796324364807038459904032),(670,117658214096924),(676,118211392954527),(677,343044507442738779007729504566237886537760),(681,963857191877664907),(683,123153624744032),(684,123709622419650),(685,10994750418568285085706),(691,579424551788798115483334361226),(692,1013406134097363089),(693,119310703411353),(695,6973711529761297465501),(700,11946631318),(706,932333094467510411),(707,981902925864427635),(708,986406529786888339),(712,950361787097858163),(721,102816082477203),(722,16175005880),(725,119311441690818),(727,1135039611745755251),(731,1139543208419901470),(733,8855301948774091194429),(736,1013431425213661341),(739,8855491084563197567006),(740,1135034661795692659),(742,91270136619122),(745,91282754872022055330832474),(749,1761433),(754,1013429777086955635),(759,131955757572208),(763,139103321997472),(764,102816351092904),(765,15571107886),(766,37782326473739374294351901),(779,11946811415),(786,475417035532276995045563179055),(788,34156139369243294849949728),(792,67706930236360894014677025),(793,123708078555293),(797,67706930105748257946779681),(800,107212048310351),(803,9298244504918987227251),(804,8855446074956612452486),(806,98967590625448),(813,16980517069),(816,1013431426891710658),(819,86441553765684210439553055),(822,98967926169768),(824,123708078530705),(825,119310837670039),(826,98967590600871),(828,123709756555424),(829,123708749922464),(834,792354167776081625900378226718),(838,118211393192130),(839,9298086840439994327101),(840,132505581248706),(843,12765561280206010277919),(851,15101255887),(856,1013429777355882610),(860,911200040096166688525549699102),(888,6493952051612128206984),(889,16174620817),(899,15089887040847405711394),(905,747788326878469900157426458666),(909,8634085150470546735193),(911,3449113),(915,14206428078128464511811598),(921,963869287847886934),(922,3547423),(928,720663362091032723),(929,309520072249192106574746091552),(932,11031603344631304355874),(936,19647258394225192691089440),(938,3481903),(940,3547439),(944,15100797081),(946,3383611),(959,3547457),(960,7464550728467797809687260811755567),(967,96768164479022),(968,29319845736439718850330655),(970,3383631),(974,856720401243413320762238025787),(975,1008911880251736097),(981,13356005721448725102666),(984,3514715),(990,3514721),(991,711649014735487006),(995,1134986279256989793),(1000,2974017),(1007,1080944184179867760),(1010,702641815480746012),(1014,1053922586415644778),(1019,1080969473349263407),(1022,11585118278274758623261),(1024,1999017),(1025,15100805213),(1028,3416445),(1030,129204093018158),(1032,3383659),(1036,873799493518352522),(1056,684627416971264024),(1066,87971601719431),(1074,85222285762590),(1089,1135039612953886923),(1106,837749804301860922),(1108,864771402066083904),(1113,927821796849270862),(1117,981864992377716826),(1119,1008886590141939808),(1122,11585302958295141015578),(1131,11806425149670160793647),(1136,12349259822),(1139,129206509478086),(1141,160950341171361675045633237014),(1179,123617277192009961460531234),(1235,14430126215),(1237,3383583),(1239,13892935819),(1240,7084382987553988771984),(1243,113813010899089),(1248,113813010768017),(1249,3383599),(1252,13893189647),(1254,87421308977176),(1256,594245071879327059109264850984),(1258,14430101706),(1261,13892804747),(1264,1008911879848984609),(1265,34156139369243293977493518),(1266,11806425149669892284448),(1267,8855419025868775497821),(1268,2482463),(1269,8855301932278463569979),(1271,10551947470165694996494),(1273,11142315338119512449038),(1274,1008911880251637793),(1277,1013406134097330321),(1278,118208171557006),(1281,109962371203209),(1282,1364608281359892494),(1286,15571108015),(1289,19647258394216945615552526),(1291,15100805273),(1293,16175087814),(1294,87971601793177),(1295,932341340871843994),(1296,963850593868234838),(1298,29319845722916825407553568),(1300,3383643),(1303,3416379),(1306,1134987379708313724),(1307,118209849327775),(1311,34154552733070276633559054),(1315,3514655),(1325,968356393055764614),(1326,842260551895662682),(1328,14430003350),(1333,19647258394225192422604814),(1335,3416411),(1338,14430101646),(1350,129207046365389),(1351,1597606),(1352,87421711687819),(1353,19647110820264355939139598),(1356,842269899086766219),(1357,14508844000472858901004302),(1359,15570739350),(1363,102816686481555),(1364,309519165923766780676683456544),(1365,3481969),(1366,1135030266030686301),(1368,94905289007684416478355482),(1369,19647110820272602746191886),(1374,1695939),(1377,7932901688646181142558),(1378,134154714284185),(1385,11142315338119445266446),(1387,19647258394225192691040270),(1390,8265127720761850642528),(1392,16175136817),(1404,32644945066126123295170586),(1406,3416427),(1413,1080943079768596527),(1414,14020088508102268911676),(1420,11806789967628592447520),(1425,1080969473349509184),(1433,14496899225),(1437,15101255840),(1439,720663361889640587),(1444,1013397337668722827),(1450,9298240005718076661856),(1451,9298212957725321977899),(1454,1080981572138696790),(1455,70425832635282603967086726),(1456,18136064199188913963876366),(1457,8891893644063322628128),(1460,123709488251030),(1462,1974448),(1465,8265069192108837552161),(1470,981871590654828571),(1472,118211594543254),(1476,788217356233130129),(1480,128108340125846),(1481,932333094467485841),(1482,16175087785),(1485,932332544376094859),(1493,15101296673),(1495,15101296855),(1497,15168299209),(1502,14161477779),(1503,309514329630174497402702397472),(1505,1851561),(1508,5387097863744826253409),(1517,4612203982417885093917),(1518,1974508),(1519,8634085138376321482785),(1520,123709554942097),(1522,1058442130840871051),(1527,87421308977238),(1528,123708816728209),(1532,127558517186767),(1538,129360597014754399646646298),(1541,940939013525403965817992208413),(1546,27808651491857247890653213),(1549,14497022069),(1550,16980443317),(1552,932332544577454225),(1553,12765709898993713274909),(1556,87971601793171),(1558,15571107879),(1560,14020088509751939129436),(1562,1053956124741582894),(1564,15168364745),(1565,1085495067303846033),(1567,11806479192865622065184),(1571,15168250022),(1573,29319808829428677921341469),(1581,118761685508231),(1582,16174784685),(1588,102815478497427),(1589,14430052502),(1592,11585037196439035723823),(1594,87971601784974),(1595,14497276039),(1602,932333094467453073),(1607,1288112508703596558),(1611,12765561280206010277917),(1619,14020088505352482938909),(1625,37781330205425513064038426),(1629,11806208973589042167833),(1630,122105197422654854925770786),(1632,4178651795082777512440015679045646),(1650,13577312604388730609711),(1651,1080987066475610142),(1653,19647258443765338347929626),(1655,873796744135131270),(1656,8633913992245169840270),(1665,11806208973588706598929),(1667,1008926719497068587),(1669,968376734960574611),(1671,124259244040358),(1672,113810192195719),(1675,9298140883638609731611),(1679,127557778923686),(1682,932325396946477086),(1683,716157012677836886),(1684,130873008645351149733797930),(1687,16175087782),(1688,8043618171438351753274),(1691,927843787484307514),(1692,1080977173152276544),(1693,1080987069697228864),(1694,927828394320977935),(1701,1080987069696950302),(1703,1080987070234214486),(1705,8855274911783164182555),(1706,12987070831177165439005),(1710,7600923336362504347663),(1718,927828394321518622),(1719,810742502202261534),(1720,711647913545687070),(1723,927847086019190848),(1726,7084391984856363483200),(1727,864770299802542144),(1728,1017931177355690118),(1731,1080969473349656640),(1738,1008908580776976442),(1740,837748703112208442),(1743,1080983771161567322),(1749,131956429406352),(1751,968361340858089606),(1753,1017931727178768531),(1756,968361340858146959),(1765,2957607),(1768,15167963241),(1772,6457072074813548388382),(1775,8892141388779454971934),(1780,8892141388778314014750),(1785,16175005865),(1797,8080547694432385982598),(1798,873801144060690566),(1801,675620217716523094),(1809,96768768655499),(1817,12987070831177367224352),(1822,123709823377553),(1826,118210050850963),(1833,87971601817747),(1843,101165808476307),(1847,123709487833233),(1850,7158124917955404873866),(1856,128658095644851),(1861,87421510377614),(1865,10588994084000791658528),(1869,62266173752288553118916752),(1872,747778050492341194612722188326),(1878,124806650757288),(1884,702640714290946076),(1899,118209849475219),(1901,117658348314654),(1904,86869069873182),(1907,118209849450655),(1908,15235227820),(1910,72541415948638605697663088),(1917,16376537272),(1918,873799492578656390),(1928,7896044219949998620695),(1932,986406526565703814),(1936,117661569540174),(1941,11806425149670160719904),(1942,197919140020263),(1944,23878056036510077672480790),(1953,72842392754699031160512544),(1963,837770697841623155),(1967,932347937874485393),(1973,1017931177355690127),(1977,86441406191725022686732313),(1993,23878683284360327426474001),(1994,12765583798204147130397),(2000,526983834202955827),(2001,16175161549),(2003,14020088509750865256508),(2010,1013397337870090382),(2011,11585361481450796834863),(2017,309517351944682983435171766286),(2019,708177872841491411418101317646),(2020,8043708243427744768027),(2031,264946673867810079443064709137),(2032,1974321),(2037,15101255875),(2040,6973711525362110013470),(2043,702645114417717281),(2046,9298212975316300472413),(2052,117660630016064),(2060,10551803340134145040398),(2061,5801348568476083368658189708288032),(2066,8855491099955487432747),(2067,8855279415932480438384),(2071,7600896314764337471503),(2074,1134986279256989775),(2079,11409670190),(2083,6862891440529069260833),(2086,684626315781464088),(2097,9298122867041077305433),(2098,138554640253149),(2101,9298140900131283918875),(2104,118761685377159),(2107,9298240005716868702286),(2108,7464550728467797728579036809797680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577287 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202022c56106a9 0x1b6c1b440638746 0x2b5a061c615141a 0x1b6c4bf82a31fc2) (w 0xf5c06185350362 0x740df86d1130a 0x19ba061c00911fe 0x184435186a5042a)) (q (w 0xda45aa8a0d0dd2 0x253c4bd88bd0db6 0x1dec55587771012 0x1b444c283d71632) (w 0x30c4c088ff003a 0x25fa065c0091266 0x6c418289f30db6 0x1dd44e180cb0a6a))) (q (q (w 0x1b444c283d71632 0x740df80c31302 0x122c004893311fe 0x1a042fe4009803a) (w 0x367a00ec4ed0b3a 0x9240ad40c39c66 0x33e21b8ac48197 0xccc2c48a610195)) (q (w 0x3ae1f6869081a3 0x329a089c6610bbd 0x14c208ec63f0b4e 0x1ff44b9412586b6) (w 0x249a0a7c99b10f2 0x1104033415b8c82 0x19e31985df0cf2 0x14d20b7cfa30cf5)))) (q (q (q (w 0xab429a417384ce 0x65e13785348317 0x2e2056c0ad0a69 0xb9405a40b985ca) (w 0x66e17a8534816b 0x14d20cec2e5065d 0x28429a40a7814e 0x69e17885348143)) (q (w 0x14d2055c0ab0a69 0x25c29a40b38166 0x6a618b8534812f 0x26c20d8c2ab0a69) (w 0x2f9429a41bf85ca 0x7966ef853483a3 0x14d20f4c9b70a69 0x11d429a41eb9c46))) (q (q (w 0x85673a85348407 0x14d210ec9fb0a69 0x2b0c29a42279dce 0x99e20a853484b7) (w 0x14d207ec2e501f9 0x98429a426984d2 0x9be2b7853484c3 0x14d2138ca1f0a69)) (q (w 0xb941bb427f86be 0x8ce1728232851f 0x14d2148cb890a69 0x2a6429a410b8216) (w 0x87e10f85348527 0x14d2109c2130a69 0x88c29a42979bb2 0xa7616b85348447))))) (q (q (q (q (w 0x14d214fc5670a69 0xb9423342a9883a 0xab62b485348557 0x14d2159c5a30a69) (w 0xb4c29a413f827e 0xafe17283ca857b 0x14d2160c6170a69 0xe8429a42c38a92)) (q (w 0xb4e31885348593 0x102216bccf10a69 0x38429a42d985ca 0xb761fd853481c3) (w 0x14d216fc2df0a69 0x4e429a41f183e2 0xb8618785348273 0x14d2094c1290a69))) (q (q (w 0x3a429a40318062 0x2c6058853481d3 0x14d2038c0710a69 0x47c29a406380c6) (w 0x1a60348534823f 0x14d2171ce9b0a69 0x61c29a41f383e6 0xb962308534830f)) (q (w 0x14d2052c0a50a69 0xf408741938326 0x36756800c821f 0x34ea00ecbdb0039) (w 0x1d040fd42e9800e 0x77c0e6851485e3 0xc745f884ee839b 0xbd60e685710ab2)))) (q (q (q (w 0xbd40e6857102b9 0x77c2e08baa839b 0xbde107863285eb 0x5ba17cc21904a5) (w 0x5be25a852303be 0x221217dc50b0bb1 0xfc00388f30012 0xeac2984307800e)) (q (w 0xfb42b585a51666 0xb7e17a82de8617 0x6421581e900a1 0x14616f800f002a) (w 0x1a120f4c0071a71 0xbea16fc89f07ae 0xbc44f042fb8aba 0xb4e05081df05a6))) (q (q (w 0xf220fac23d03e9 0x21ea178c63f07c2 0x112a0fbc85b03ee 0x222c033430f88ae) (w 0x9241218d2e80cf 0x40fc4d781ec8493 0x2c45e488be8623 0xdca058c0ab0182)) (q (w 0x7ca189c3691a1e 0x1e3c406866d0732 0x14445478063207e 0x3c442c88b80862f) (w 0x207c1868a930222 0x2e4218dc907110a 0x343c0658d1f026a 0x144454784190552)))))) (q (q (q (q (q (w 0x2a4c0c985128197 0x5c0c5819b05fa 0x1fc02685110162 0x32c03e86db19ce) (w 0xe341d283990636 0x1fc06080ab03e6 0x18c0268419062e 0x14441898511151e)) (q (w 0x5c1618372802f 0x242c00088fc802f 0x149c1884001800e 0x14da065c0170a22) (w 0x4440e389ab0eea 0xd340a68053071a 0x1fc0608ce70162 0x13420c80010196))) (q (q (w 0x149c245818700fa 0xc42058c0170a5a 0x149c05880cb8166 0x76a00bc0170a22) (w 0x87a058c2d30216 0x12c40608071072e 0x1444547841913ea 0x1e7a038c1df0162)) (q (w 0xf40ef89f5014a 0x9c2052c00700e2 0x29416980b185ae 0x5c0ef851100e2) (w 0x27bc2894017800e 0x13ac03e4071838e 0x1444547801702aa 0x11c411885e0814b)))) (q (q (q (w 0x2ac0f983a50d7e 0xda461a85fb0182 0x97c2888a8f000e 0x42e00b8027014a) (w 0xe42b88b3304c1 0x40fc0f685530362 0x64a01cc5110366 0x28d4186834d02a6)) (q (w 0x1344cf89791072 0xc341608a1282a7 0x25d445d882b069a 0x1340a9815707ae) (w 0x15141b1814282a7 0x1ba423881c3107a 0x165c1c683a50222 0x1c7c26b84dd10c2))) (q (q (w 0x86c0a680531012 0x1ddc3bc803b07ae 0x224444f863f069a 0x80c16f881702d2) (w 0x2ac0a988991136 0x401c807f0182 0x1f4085848b0a5a 0x5c00386a7004e)) (q (w 0x97c2888a8f009a 0x144405280cb014a 0x5c00380508157 0x2cc05840178156) (w 0x77c28880a5002e 0x3fc22540178156 0x24ba022c0450b56 0x243c4a4888b05aa))))) (q (q (q (q (w 0xda4072839280a3 0x7c40318d2f0a62 0x3ba2052c511002e 0x29409f8d2f06b6) (w 0xf7a00bc0170a22 0x28c07340a5800e 0x2a4443a40ab80fe 0x12ba058c9e1117e)) (q (w 0x77c68888bf0262 0x29d40578a5a8167 0x24e09d80370126 0x28c0a08c7507f9) (w 0x3212057c1df0396 0x77c0fd83fd024e 0x32e14585268183 0xbca073ca8d0d19))) (q (q (w 0x39c03e40ff891e 0x24ca073c8f70d6e 0x239c346405180a2 0x29d422e807f00a2) (w 0x1b3c00386b700fa 0x14629380e701fe 0x20c410867110d1 0x149c167805081cf)) (q (w 0x1142028c5270516 0x1d0c26c84d31452 0xf5c02581770eea 0x1fb47fe8973187e) (w 0x2b4a07fc97f1336 0x115413181c513d2 0x29d40f78d0f00fe 0x23cc00b83692012)))) (q (q (q (w 0x42e003891d121e 0x29d403e80f5028d 0x122c48a823f00fe 0x23cc48e89170216) (w 0x42e00b8051000e 0x6ea09fc35905e1 0xf3c05a858d00f6 0x1a3400880ed0baa)) (q (w 0x11dc12a81051632 0x34453082b71702 0x7140e3815f0222 0x270c52387bd0eea) (w 0x98c03f812d0eae 0x9746878a750a8a 0x10641b486b700fa 0x2d6028810b002e))) (q (q (w 0x26445240ed8a5a 0x1f46cc803714ea 0x23fc24580ed0002 0x8ca082c0b50832) (w 0x152c45f412d88ba 0x41ac4b7820a8287 0x276c0dd414782ee 0x54e03784fd0a36)) (q (w 0x5425f8073061d 0x1b040a5855280e7 0x18142ff838b0706 0x1cc21b834f097e) (w 0x1d543ba81148297 0xcec1e087690eca 0x20e42c681530296 0x7e41e883d30f22))))))) (q (q (q (q (q (q (w 0x1f403f8083079e 0x33ac469899312f2 0x51c659812d0762 0x3fc0a182a3020e) (w 0xc1420c84b5000e 0x414076848b002e 0x3fe028810b016a 0x1e42086c10d12fd)) (q (w 0x25e404580890372 0x32cc1d888d31326 0x4341518107028e 0x3fc069803700fa) (w 0xc1408280ed0916 0x2d4085801700a2 0x4b4062807c806f 0x241c00b833312ea))) (q (q (w 0x42423b80f0818b 0x14b44cf80c50fbe 0x42c05a80371302 0x129c37b40378832) (w 0x1d444f183cf0c7a 0x98c30886bb00fe 0x2fe412e8a7503de 0x222c1b48edb1a1e)) (q (w 0xa8c44f852d060a 0x226c44988990416 0xdc4428895110e 0xde00b8051000e) (w 0x5c80d867110f1 0xda05ac03700a2 0x14b400040c5859e 0x31424586a700fa)))) (q (q (q (w 0xec0734001806e 0x24744918915047e 0x14b400b8007121e 0x122c353807d00a2) (w 0x34e0008037018a 0x3f7c0fc86711071 0x25e45ab899b19d6 0x39e00b800720d6)) (q (w 0x1c4b9803b0169 0x122c353807d00a2 0x70a05ac037018a 0x12741a8846b0a1e) (w 0x7fc314862b0dd2 0xa8c31f8aa918e2 0x204440481f5016a 0x1ddc4d589c30eca))) (q (q (w 0x39c1eb8c3f0eea 0x31424580510a5a 0x34c1828001006e 0x19c443d40b5802e) (w 0x267c659803b1616 0x2d4812847712ea 0x122c00080d3157a 0x31429686a700fa)) (q (w 0xdc00b8051000e 0x9946e58f2c8003 0x1d4413e846b0042 0x171c1eb862915ae) (w 0xa8c062852d113e 0x221c44d8899060a 0x1440038001110a 0x861458001802e))))) (q (q (q (q (w 0x425880d504b1 0x1ca01bc0070832 0x27d401b8099019e 0x1c00084b1074a) (w 0xd7423581c2806f 0x245c3c088d70dd2 0x2be42c98597093a 0x1da4555863f062a)) (q (w 0xefc3b288070eea 0x8401b40518546 0xde50b815c8043 0x1c158802105ea) (w 0xc9a039c00103be 0x222c01080b585ea 0x6003800100e6 0xda46978bc30119))) (q (q (w 0x8630a8c1d0d9e 0x4039c0eb06e5 0x242c07a88fc818b 0x12f2067c00711fe) (w 0x35603f80d39106 0x43400b8979047e 0x100448a40e7819e 0x272456b40ed922e)) (q (w 0x18545b682fd1106 0xa8c07380ed07ae 0x122c29680cf021a 0x1854075807d0a4e) (w 0x400b8007018a 0x33e03f8ad6818b 0x227a073c0eb1db5 0x122c29688911e86)))) (q (q (q (w 0x2214443889301ce 0x3160008007018a 0x12f42ef80c70339 0x220c1db836902ea) (w 0xd6c13b8b6d0042 0x5c55e80070c2a 0x2002010c001018a 0xf642988b95078e)) (q (w 0x401080c586b6 0x1ec11681bc8043 0x7f4185853106ea 0xd6c0e985a51df6) (w 0x27d41d286f30c2a 0x2af400384b10f3e 0x2d401081df0002 0x60038abd0042))) (q (q (w 0x4746c3814110d1 0x23cc48f891d1246 0x113a010c001000e 0x2ef4131838d1566) (w 0x124403f87f70b22 0x29d406885211702 0x1adc03e845d0276 0x10640008017000e)) (q (w 0x4ec5c0407b8a4e 0x1f409d82b6816b 0x429686d10d6e 0x1c0a188a4818f) (w 0x7e4040805081a3 0x245426f88210282 0x247c48e89171246 0x1adc199800711e6)))))) (q (q (q (q (q (w 0x40548a7500fa 0x1ec20c80c701a2 0x7e41634051802e 0x36642c98a9101cf) (w 0x5c003890b11fa 0x33aa076c3330002 0x1f1a078c15f07f2 0x418c625887f1522)) (q (w 0x2d5c0788b9b024e 0xc14199800712f2 0x3c600080ed002e 0x14ac2a384830af5) (w 0x3ff45df84d909a6 0x2024135820b12e6 0x30fc3ba87771452 0xc1407680f107ae))) (q (q (w 0xccc0258017096a 0x14ac6aa40ed80fa 0x21ec3d987c11f2a 0x2c2c17f8a9101be) (w 0x37e1eb898b0d6e 0xd74250864513a1 0x1d0c234854704f2 0x2efc3a881ff0436)) (q (w 0x265c2c983d701be 0x241c4ba899f204a 0x400b80ed1196 0x37e03e86b70666) (w 0x165c076c46b0009 0x1d4410d86290b32 0x261418282a307ae 0x26045aa897f12da)))) (q (q (q (w 0x29d402880df11fe 0x31c06880a90666 0x106400b807b0002 0x28dc021823880a3) (w 0x3cc2908db31dae 0x4400c84190862 0x14b41b483731786 0x4028807b000e)) (q (w 0x8640380208087 0x57c0be81f9077d 0x270c3b280ab1d16 0x23cc48e80a50042) (w 0x860008017000e 0x63c74580a31b29 0x2ae0008051017e 0x23f4190859301cd))) (q (q (w 0x1c48580ab1b32 0x10c00080bf002e 0x111a055c07b00a2 0x36cc5de40c787ca) (w 0x24e04980b506d2 0xa8c5ab871b1c65 0x270c3de84d50ba6 0x98c4f287750efa)) (q (w 0x11bc2e6838d074a 0x8405580c70d6e 0x1f402180bf002e 0x403d80510126) (w 0xf5c081846e8043 0x25fc4c283050d6e 0x8447f88bd122e 0x2fc021809300fa))))) (q (q (q (q (w 0x5c003807b00a2 0x1cc29340218002 0x307404640438042 0xda430a8d2f1786) (w 0x14602180210a5a 0x28c5b6835b0339 0x2f0c70582431d16 0x104c19983ed1a5e)) (q (w 0x106400b800706d2 0x14402180010042 0x1ee1f6824880e7 0x106403d80a901a5) (w 0x185400080510086 0xe8c04640438042 0xf64021846f0b9a 0x86000802100e6))) (q (q (w 0x167418a4043859e 0x18fc43481f90102 0x2474052891505ee 0x23cc487891f1246) (w 0x1460008017000e 0x242c17b8d3101cd 0x14b400b800711ee 0x4021848b0a4e)) (q (w 0x3b43a840738042 0xa8c31485990b2e 0x21cc43c863f161a 0x33aa040c30510fe) (w 0x14400b8b571a2e 0x7e403985270916 0x1c01080430a5a 0x1bac2718fa0811b)))) (q (q (q (w 0x25cc0a78151192e 0xcec2e983828153 0x7fc63883db071a 0x7d4040808d0152) (w 0x270c3b28a291012 0xc1458c87750eee 0x144353807d002e 0x7e403985270916)) (q (w 0x10c000852d05ee 0x2c2a046c0070042 0x5e465984791382 0x25d443d902502da) (w 0x5c17b808d133e 0x14b4293848b00a2 0x1cc01080430002 0xa8c1eb80ce811b))) (q (q (w 0x24f44a481b5060a 0x144039808d1282 0x10c29685270916 0x34ba039c021002e) (w 0x67477d8287078e 0x9cc0fe8e3d037e 0x18541ad8b6d0086 0x8401380730a46)) (q (w 0x400b84b5000e 0x32141a98c20802f 0x394c2c2863b0166 0x344406080af0346) (w 0x285c7fb402183be 0x10e0ef82f704a6 0x44a039c28b002d 0x77c4878051004e)))))))) (q (q (q (q (q (q (q (w 0x8406580730a5a 0x9e0038001002e 0x11a021c48b0085 0x21044e68571074a) (w 0x10ac4e084ad0402 0x10c21c80150032 0x3444039852d004e 0x1c000802103be)) (q (w 0x41942ef4027802e 0x9c0b78523039e 0x400b81df0042 0xba4000c007096a) (w 0x5c0048d4a802f 0x96a00bc001000e 0xb94020853f19de 0x40f440218a22))) (q (q (w 0x36ac0508316804f 0xdcc17280170002 0x17ec02080588087 0x5c09d8511044e) (w 0xa42021c04306d2 0x10c1b94047824e 0x27f46dc8daa8087 0x400b84f51e32)) (q (w 0x7e46168a6a80a3 0x41e4308805105b2 0x1fc436886db06d2 0x3c644fe807f01ae) (w 0x9c27a8305000e 0x5c09d80430002 0x41cf88f880a3 0x270c26a84cd00b3)))) (q (q (q (w 0xe141c689e50eea 0x98c301835705de 0x1b3c09d85010922 0x1641bf8cea80e7) (w 0x400388f91f92 0x1cc16c84cd011b 0x1ce18280010d9e 0x1334270879d11f1)) (q (w 0x1dd42a28a290a7e 0x2ab40fc8f2b144a 0x2ae1828001000e 0x2ac057c3031b55) (w 0x4ec013805100e6 0xdcc00b80010086 0x1fdc14d899e80a3 0x27f403f8db90da2))) (q (q (w 0x241c003891f1e32 0x1bc44fe4073817e 0x247c17e8b0b1b72 0x154423d40ab817e) (w 0x3014625808f0f62 0x21ec4f3815f14d6 0x36e418189fd13d6 0x216c50180ab1b56)) (q (w 0x25d42488603040e 0x13d463587df00e6 0x10c09d850104c6 0x1c48f898b1196) (w 0x255c00b80bf120e 0x1461b980510002 0x26141eb8d0715ad 0x2b744fe807f0da2))))) (q (q (q (q (w 0x1ce003891711fe 0x74675809f1309 0x25b443a84ff07aa 0x23fc27a8073015e) (w 0x245c18280170002 0x10c0288981000e 0x29c709404386e6 0x4ec07081b3015a)) (q (w 0x14600b80430a52 0x6cc02983ad1ed5 0x29c12340738a22 0x14e0d98053015a) (w 0x6c477483ad0299 0x360414f80a7207e 0x149c0298137011f 0x14428880e1151e))) (q (q (w 0x14602180170002 0x25444aa820b036d 0x10c293800111f2 0x9e2668051004e) (w 0x122a04fc0011b55 0x85c77640ab8086 0x409423e820d10f6 0x2ac4ba8527132e)) (q (w 0x1c48f8043013e 0x44ab80bf120e 0x5e0288017004e 0xc1461f87d107fd) (w 0x25b4293897f0aae 0x253c47f80430916 0x245c4c080510002 0xe0a00bc007002e)))) (q (q (q (w 0xe3413187651f6e 0x3cac0ff87510eea 0x35da013c2a3060a 0x34da021c001000e) (w 0x2b43ef40518002 0x27e05f81eb0f1e 0x362055c0010d61 0x406443440ad89a2)) (q (w 0x1c47988871aba 0x37429740af8002 0x25c09c40b38002 0x47c7ab80310042) (w 0x14b4195836902b2 0x1c33881f90d9e 0x5c02685110002 0x1d9413188c48043))) (q (q (w 0x5b4043877514d6 0x20cc4b983d51a06 0x8ec3a8403190f2 0x21e1518305004e) (w 0xc404383d51d71 0x182a018c305011a 0x269c35f838b0752 0x28dc838802f005a)) (q (w 0xb641078fb501fa 0x4245813b0062 0x19845d7402d802e 0x35bc0c5819a8063) (w 0x1dd44d58255053a 0x13433880211632 0x3d5c09c807f00c6 0x1b6c288855d02b2)))))) (q (q (q (q (q (w 0x2d600b86b700fa 0xbf45498d711981 0x3a408880c185c6 0x1340008007016a) (w 0x3d5c09c807f071a 0x1adc03e855d02b2 0x1f9205ac511002e 0x25c14b88a511d6)) (q (w 0x13400b86710042 0x2da408881350182 0x1fc05a83690082 0x5647ab838d0272) (w 0x1adc03e855d05ca 0x144400b8001000e 0xec4304041809a 0x1fc0e38fc71122))) (q (q (w 0x1f403980390222 0x2c643ba89ab0156 0x400386710042 0x14b42458527009a) (w 0x2ca010c0170082 0xee01080410916 0x2dc1e383290aa5 0x1cc01c802b1ed6)) (q (w 0x10429380210076 0x8600b80010a22 0x132c00e82fb1245 0x1f42ae86db122a) (w 0x1c43488f30d6e 0x2ac4128402b8ce2 0x28bc015891d098e 0x2bc434872d02ca)))) (q (q (q (w 0x23cc44389111aba 0x1f42ae8001000e 0x7e2015c6710d6e 0x1dd458c80398d9e) (w 0x221481782551356 0x160201dc001000e 0x253443786970342 0x412a80910116)) (q (w 0x74367889e8083 0x1a2c020889110c2 0x1d9451483bd067a 0x1dd411e82a11356) (w 0x188c1828f2b19d6 0x1b6c01d803916fa 0x760158671000e 0x131a01cc031002d))) (q (q (w 0x40bc47e8905054a 0x25ca01dc001110a 0xa8c4d588990cce 0xc147958ceb0eea) (w 0x21cc04884c68083 0x1041ea886110f2 0xe4046803b16fa 0xc1400e83691872)) (q (w 0x157401086710056 0x7600b86b700fa 0x7459d82e70461 0x1adc03e855d084e) (w 0x7600b8001000e 0x5c000848b0d61 0x14b40fc402b803a 0x742454039800e))))) (q (q (q (q (w 0x209c08c836080e7 0x1660008059109a 0x3dcc826409782d6 0x30fc29690348157) (w 0x25c05589ab0eea 0x8fc48e405980b2 0x23cc4438d5d122a 0x102055c001000e)) (q (w 0x1dd44d5840516fa 0x8ac04680391e56 0xac03e80010ce2 0x149c03980ab060a) (w 0x106010801d002e 0xec05682a50595 0x1c046828103f2 0x17402080ab060a))) (q (q (w 0x7429380010a5a 0xee0398021002e 0x2b60e9822107ed 0xc1404b8e9300e1) (w 0x2232038c0011a7a 0xec0568071080e 0xac03e852d00ba 0x149c03980ab060a)) (q (w 0x10469e801d002e 0x35b201dc0010042 0xec2b880590002 0x1cc05583050082) (w 0x74015807d0a4e 0x4e200ec0170042 0x284c010cf5700fe 0x7ac1eb815905fa)))) (q (q (q (w 0x1f7c4cf81110ce6 0x99c368817b0a02 0x1c48f80010916 0x144444d801f120e) (w 0x131a015c017003a 0xcac4cb81590042 0x55c4cf86cf0a5a 0x1444015897508ee)) (q (w 0x241c003891f002e 0x7444d800112ae 0xda461c80308043 0x5c35b807d0db6) (w 0x20d43388d528057 0x267c1eb8f9316c2 0xac293852d204a 0x241c003891f002e))) (q (q (w 0x840f0889b12ae 0x31c201dc001003a 0xc0433880030b76 0x1c9c3898cbb05fe) (w 0x28bc3aa8775066e 0x1cc44d59025132e 0x46420885270e5a 0x15c403e885b0d6e)) (q (w 0x247c4c580170aba 0x226c4ab8907000e 0x400e802103c2 0x302c17d899e8007) (w 0x29bc517867110f6 0x241c333872d1012 0x149c35b807d0996 0x255c23b84c7132e))))))) (q (q (q (q (q (q (w 0x25d4000802103c2 0xec00b801d1136 0x11c403640418006 0x1f426580410fee) (w 0x131c4cb85270d6e 0xc01d897508ee 0x255c44d802103c2 0x5c0008007003a)) (q (w 0x14442c88b688007 0x1adc03e80030276 0x39bc001401d802e 0x8600b86b700fa) (w 0x4407b80b91a4d 0x8409d8b690bca 0x157462d801d0056 0x5c00086b700fa))) (q (q (w 0xb740cf401d8006 0x874156848b01de 0x15b43308e3c8043 0x2f84001402b97c2) (w 0x2a44cd403b802e 0x20240fa8081004e 0x1ddc4e187651452 0xb1c14a8f2b0eea)) (q (w 0x38f401c858d0a16 0xec2ae856d00fa 0x19c4010802b0a4e 0xc00b8001000e) (w 0x742454021803a 0x4dc09d808e8073 0x428880e100a6 0xbdc001403b8a4e)))) (q (q (q (w 0x2a403e4041802e 0x40d4013802d0102 0x28a440481f500a2 0x1dd43bb89c30eca) (w 0x1040fc808d1e56 0x1c3fb852d0086 0x7401c85270076 0x305200ec0030042)) (q (w 0x40fc151847d1006 0x2d242938065132e 0x1f43ef86b7012a 0x21542dd887b12ea) (w 0x864338802b0572 0x5c00f8907000e 0xc00e800112ae 0x1a416b806a8043))) (q (q (w 0x29c0e8866d05b6 0x95c3ef8269001a 0x14c04f81370276 0x7c00080070a22) (w 0x84001801d002e 0x1f409d8b68804f 0x16ea016c6b70bca 0x149c8128f9305ee)) (q (w 0x20d40138039005a 0x247c00f89570042 0x40038003003a 0xf5c4a44003802e) (w 0x1adc043801d8a5a 0x3fac03e84eb127a 0x243c47b894103aa 0x5c001842f0852))))) (q (q (q (q (w 0x5e1458003800e 0x28410a81d105ad 0x7e10e82ad0a22 0xe22010c0cb0005) (w 0xc8a013c12b032e 0x18cc0f1402d8c66 0xc0ef800713ea 0x341118e808073)) (q (w 0xb840d48121048e 0x23840a680271b02 0xf400085110252 0x1c25883a50072) (w 0xeb46c0400d8006 0xe94000803d0706 0x1c258801707e6 0x122c20d40278006))) (q (q (w 0x3a843a98afd07fe 0x2f7c151802704c6 0x45b9803f0042 0x5c29681ad001a) (w 0xb4001800706d6 0x3600181df000e 0x31d4733805f1df9 0x2c200bc3a5143a)) (q (w 0x68c1908141040a 0x215400b828307fa 0xe9440c402183be 0x7ec4f0820902fe) (w 0x860ef80070042 0x1b0a013c1f7123d 0x110402b402d96be 0x2cfc02d802d07d6)))) (q (q (q (w 0xac7338efd012a 0xb642a80170c66 0x270c0fa81ff0611 0x411c18288d70eea) (w 0x149c0168295071a 0x7c2fb81f90516 0xac3198017004e 0x77c000800710aa)) (q (w 0x5e001800d0042 0x77c00686330041 0xe9c423401f8006 0x285c00f80279fee) (w 0x1c0068021002e 0xd92006c00303be 0xc0ef8007006e 0x1adc00e4017801a))) (q (q (w 0xbac3a98a2f077a 0x57c03f82630676 0x31d43128389070a 0xe940938047143a) (w 0x764878019002a 0x7e0c185b10b15 0xffc1c68d290fb5 0x24f41eb82a303fe)) (q (w 0x1adc29685271292 0x7c49781d5060a 0x10ac214842d085e 0x81449989271156) (w 0x5c0ad801d1096 0x43c47b89410002 0xc003890f03be 0x56c00e8403001a)))))) (q (q (q (q (q (w 0x3447b8941002e 0x1c00181df021e 0xaf475640038002 0x7c4288806306d2) (w 0x3600186150bf6 0x244400182991afd 0x5e0038001122e 0x1c804803317b9)) (q (w 0x130c091401d8006 0x291c3de81c5010a 0x34bc13182ed0eae 0x211c00e8369014a) (w 0x5c4919009040e 0x246448889171aba 0xc30a8007114e 0x5e000800d060e))) (q (q (w 0x2600080070011 0x240264017802e 0x122c29380aa803b 0x2600b801d0012) (w 0x37cc5ee865d0a61 0x185460e865b0ab2 0x5c03a8bae802f 0x761b980030012)) (q (w 0x2f41bd8673070d 0xc642988efb050e 0x9cc2ae83bb07b2 0x2400e835b0cee) (w 0x2600186150002 0xc00ec35b0b6d 0x34bc13180c8803f 0xf5c44c83690546)))) (q (q (q (w 0x1b6c19a4021913e 0x1d45d7889f16c6 0x3400f8edb0042 0x1c44388850006) (w 0x7945b6401f8012 0x37a45b6402187b2 0x227c1eb8f93102e 0xf6401082a3003a)) (q (w 0x221c446801f1dc2 0x40038009110a 0x7614580098006 0x27d412681cd00cd) (w 0x14c200fc1df000e 0x12c41ec8079046a 0x7c00e85150c66 0xc003800903be))) (q (q (w 0x9b454f81248013 0xc09d85010c2a 0x241b9800105b2 0x4405c401d801a) (w 0x1c11c80fd03b6 0x16ba000c13b0002 0x5e00b8b690aba 0x2db414483250a61)) (q (w 0x1f409d8a9f0532 0x2400186150d6e 0x7c00b8000803f 0x1adc03e813b045e) (w 0x74001800909ea 0xfb400180c5001a 0xe1da80018006 0x2004c6d30001))))) (q (q (q (q (w 0xfbc000400d8682 0x7636e8000802f 0x200fc1950001 0x62400040218322) (w 0xb60c080008057 0x2019c18d0001 0xf340004037830a 0xee00182a68073)) (q (w 0x201ec6df0001 0x334000403f87ea 0x10e1a480008083 0x2023c3c50001) (w 0xfc40004051855e 0x15e52e800080a7 0x202ccaa70001 0x31a4000405b9afa))) (q (q (w 0x18e685800080bb 0x2032c5f90001 0x391400040679fe2 0x1b6146800080d3) (w 0x2038d0270001 0xa14000407382c2 0x1e6137800080eb 0x203ec11b0001)) (q (w 0xa4c00040298052 0x21624a80008103 0x2043c2450001 0xc2ad408d8566) (w 0x23e7af80008007 0x204bc2c90001 0x3834000409f88da 0x624b80008143)))) (q (q (q (w 0x2961d1817300f9 0x69c326839900f9 0x14fa020c0a50082 0x14c19c40a78bca) (w 0xd2c032407980f2 0x65c05040658352 0x19603280810336 0x5e02980170ce9)) (q (w 0x149423280a7046d 0x194023821305b6 0x1c046838b010a 0x311c0ea827f074a) (w 0xda42fd803d0d7e 0x10401f819b003a 0x144403e83990272 0x19c40a28a12808f))) (q (q (w 0xf3c029807900ce 0x11c08880290072 0x1fc1d2804d000e 0x104052819b05fa) (w 0x144403e83990272 0x119459d8daa8053 0xe2c03282130462 0x1ae45498111011a)) (q (w 0x13bc207877b1556 0x17ec62386110052 0x741b4827f03aa 0x1340038009007e) (w 0xbf403f83a5071a 0xe6409c80410336 0x3b6a014c51100fa 0x1fc0b187bf0b0e))))))))) (q (q (q (q (q (q (q (w 0x12c433882ba808f 0xfc01e8037008e 0xe941c6804d000e 0x57c020819b05fa) (w 0xe6409c802900be 0x66201bc51100fa 0x58c432808d007a 0x57c02f803709de)) (q (w 0xe3402680070052 0x66c17e807f074a 0x1f41cc81390082 0x39429840298a22) (w 0x4e4020819b0052 0x1444052807d0732 0xa404b809e8053 0x1d240014029807e))) (q (q (w 0xea001c3c9058a 0x1d1c3a682650496 0x28fc0b1805501f2 0x245201bc3050736) (w 0x9b403e403b8062 0x27403440418746 0xa023c13500ba 0x2a4c1ee83e104f2)) (q (w 0x1fc45098f31066e 0xe0488305009e 0x2acc06d8023006d 0x8e182809102c6) (w 0x19c41318d3d057d 0xde003802900fa 0xc14535813f147d 0xe3449b824e809b)))) (q (q (q (w 0x9f403e86a30f9e 0x13413180051e5a 0x1fc467284c9098a 0x2d544bf898500ee) (w 0xc1426688bd12f6 0x1b9a027c09105d2 0x134c00286a30b3e 0x203c83c84d9009a)) (q (w 0x15f2029c0770fe2 0x30c4080867f02e2 0x253406181c10422 0x134c103884d007a) (w 0x1fc440790790c22 0x22c04487b30f82 0x25444a7907700a6 0x1c48883c312aa))) (q (q (w 0x30c2029c8b112b6 0x30c0e085451836 0x1fa43de8809007a 0x27941c6813f0fde) (w 0x22c4029877f1632 0x1c1e1891112b6 0x3c844aa894f0052 0x2400e8029009e)) (q (w 0x81c301807c809f 0x151442d8541074a 0x26044c582250422 0x14c097885a80a7) (w 0x130c4c582250422 0x3e9c4ba40539302 0x24dc383803d0d4a 0x262c3e0880f00a6))))) (q (q (q (q (w 0xbfc4c0899f1196 0xa4003891f0602 0x113401281e680ab 0x1edc3ca803d12ea) (w 0xf7449b8cbd00a6 0x1cd420581c7038a 0x232c4c580550efe 0xc044c0899f12ae)) (q (w 0x960148007123e 0x81c09786030a81 0x45c0e340558aca 0x52465e87c10e6a) (w 0x12c02a885b071e 0x1f403482750fbe 0xbfc1808025071a 0x255c465898b0052))) (q (q (w 0x2604003891f133e 0x1f402a885a804b 0x103c49b838d0722 0x14c0d28775081a) (w 0xa401280770f82 0x267c4ab88cb1316 0x7842f78007123e 0x740148009009e)) (q (w 0x21a47e1803a804b 0x247401480910ce2 0x244918c391646 0xda40039009000e) (w 0x21fa01dc01d004a 0x25e4263816708e2 0xa4048899b007a 0x8c05d8b68809f)))) (q (q (q (w 0x1fb402580030222 0x18441f48bae8007 0xc31f802399ca 0x24403b87f10062) (w 0xa4182855d009e 0x1cd464780d68007 0xc12088b88097 0x30e40238c770062)) (q (w 0x7243ed83690aba 0xc14048804b0fe2 0x24dc37440038052 0x9f400287cf0d46) (w 0x339426484c51e5a 0x25ac45a863f009a 0x203c0e4800312ca 0xc1435b804b0fe2))) (q (q (w 0x9400480910076 0x8a001c029003a 0x19c434740058aba 0x1dfc13d8b19104e) (w 0x1adc4a580050fe2 0x2544458891120ee 0xa400380090006 0xb9a001c025003a)) (q (w 0x25d47e1887b0ce2 0x267c35b8967007a 0x7844cb89570012 0x7401480250006) (w 0xda011cd4b0007 0x1d641ce89e5071a 0x3b6c00287f10efe 0x2264004889f0c7e)))))) (q (q (q (q (q (w 0x226c0038887003a 0xe01180290006 0xe4175815f1409 0xbf419282d11a7a) (w 0x172462e837916da 0x191c13183570a62 0x185469780411436 0xc00e83690012)) (q (w 0xd6c6b740058052 0x450d864706ae 0x2400286150082 0x26441040018006) (w 0x1afc03484df1152 0x29d45fc8917123e 0x402435380eb04ba 0x2a6a001c419000e))) (q (q (w 0x11c13182b70222 0x1601481ef1a1e 0x18fc1318dd119c9 0x25ac4b288b5009a) (w 0xc1402587f1000a 0xda400186b70052 0x1a40d740238012 0x2fe400286bf0fee)) (q (w 0x8c4b3825d14ea 0x1adc20c80070052 0x308a002c3690006 0x1d43d5853d0d0e) (w 0x204425e82ab08f2 0x1ccc02487751452 0xe341cc83a513ca 0x25ac1b48bb30082)))) (q (q (q (w 0xf44ae89650012 0x8e20c86b71442 0x6ac554859d0a79 0xe2012c6b7079e) (w 0x16450180ef0556 0x2884011807d070a 0x20a45d984190142 0xf44ae80250106)) (q (w 0x259c004896b12ca 0x1403f8a750d6e 0xa41b480030082 0xc61bc80388047) (w 0x339430889db0c12 0x4c3bd80511556 0x1041c6839913ca 0x3401c40138c7e))) (q (q (w 0x339430889db0b92 0x1eaa006c63f0012 0x164c23c8c310cfa 0xac037895f00d6) (w 0x2024071853d0ce2 0x1f9c3f4877f1022 0x25ac014800d0fe2 0x1adc01e895d0012)) (q (w 0x940118013135e 0x25ac4b2803d12ba 0x20c53a882912ce 0x1adc014800500fe) (w 0x10400e83690006 0x10f2002c0010012 0x2acc54d838d0222 0x34bc1318ae101aa))))) (q (q (q (q (w 0xa400480050c2a 0x400e83690006 0x1afc0348d248007 0x2fe453a855d19ce) (w 0x741b4800304ba 0x160018edb0002 0x3b6c00280eb0001 0x1242000c28b0006)) (q (w 0x2546d5400388c6 0x1adc6a789fd1b5e 0x28fc0439008800b 0xe14131807f071a) (w 0x2fc098805d1a4e 0x1adc00280110086 0x4dc15a8daa800b 0x160008029000a))) (q (q (w 0x2fbc70980031a9d 0x7c01986b70002 0x1600080050042 0x2e6c6d7801d0125) (w 0x14f2006c4190276 0x2aa441483e3011e 0x164c00e896509be 0x25ac4ae895f12ce)) (q (w 0x2401e86b72012 0x140008029001a 0x8e6d7841e8027 0x106400980210066) (w 0x161458001000a 0x2a7c00b80310b91 0x34bc30a80610472 0x36bc6dc80410bb6)))) (q (q (q (w 0x4e09d81d713fa 0xb3430a8c3b0a61 0x10c01a80450172 0x1401480130022) (w 0xda400089fd0276 0x191a009c01d0012 0x74004802586d2 0x92009c013000a)) (q (w 0x4dc0ee802f0922 0xf400480130016 0x2e0028001003a 0x18541be80fb0b91) (w 0x49c0048d2f1766 0xda400280010276 0x1ca009c00b003a 0x2db411c828f002e))) (q (q (w 0xe2c1218b950af2 0x7740eb80a10146 0x741b480131736 0x2c00280010052) (w 0x2e000800b08a6 0x8409d80031b5d 0x243238033003e 0xda4000800b000a)) (q (w 0x4f46d74003803a 0x2c019801f0042 0x107a002c0030002 0xcc00180050832) (w 0xe000800b0042 0xa002c09b03b1 0x2e40ee4003800e 0x4e10c8b928017))))))) (q (q (q (q (w 0x4cc005c2190015 0x179200bc01100c6 0x5c09d8b69007a 0x4001841f002f) (w 0x1adc5ae40258052 0xbe1b486470057 0x5c0128b490012 0xa40008003003a)) (q (w 0x30a4098800a802f 0x401480170022 0x34000400b8006 0x259c1c0896a801b) (w 0x1adc29e896512ba 0x2e540ce4011a012 0xda40088b6d06b6 0xf401480090026))) (q (q (w 0x34001800105ee 0x41c2005c01d0016 0x864002400d8aba 0x2400e802e800b) (w 0x7741148005001a 0xc000800b026e 0x8a002c0070516 0x84001821910aa)) (q (w 0x2e00080050066 0x22cc00d84d100e1 0xaa006c0330042 0x1794006813716d2) (w 0x4002801f0066 0x8403d400d8006 0x4002800d0066 0x9d469740118016)))) (q (q (q (w 0xda4005800d0022 0xe04038400b803a 0x1b402d87ed146a 0xa400e841900ae) (w 0xbe401380330042 0xc00f800b0012 0x260008005005a 0x84004841900f5)) (q (w 0x4002800b0066 0x40018761000e 0xe0078001807e 0x2002c0150001) (w 0x10ac00040078032 0x1400386488013 0x3fac49540038006 0xc01f86b70002))) (q (w 0x1635b803e8007 0xe00183ed0001 0x2400189d51255 0x50002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h40 h59 h91 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2577287 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,Z794,Z1546,(R u115 Z2624 115)⟩,⟨⟨Z306,Z3962,Z306,Z306⟩,(R u18 Z982 18),Z1874,(R u59 Z2916 59)⟩,⟨⟨(R Z484 u2 2),Z4057,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1187,Z2115,Z3323⟩,⟨⟨Z647,Z4137,Z647,Z647⟩,(R (R u91 Z1388 91) u95 95),(R (R Z2302 u47 47) u61 61),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3903,(R u1 Z100 1),(R u1 Z100 1)⟩,Z816,(R u34 (R u1 Z1663 1) 34),(R u124 Z2691 124)⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,Z1037,(R u40 (R u34 Z1917 34) 40),Z2965⟩,⟨⟨(R u91 Z541 91),Z4076,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1222,(R u98 Z2158 98),Z3439⟩,⟨⟨Z670,Z4166,Z670,Z670⟩,(R u91 Z1428 91),Z2342,Z3716⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2756⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,(R u91 Z1262 91),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z735,(R (R Z1473 u31 31) u61 61),Z2370,Z3764⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3940,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R Z916 u66 66) 82),(R u115 Z1791 115),Z2799⟩,⟨⟨(R u1 Z423 1),Z4023,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),Z2064,(R u125 Z3175 125)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,(R u18 Z1306 18),(R u124 Z2257 124),Z3561⟩,⟨Z778,Z1515,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,Z804,(R (R Z1628 u31 31) u64 64),(R (R (R u115 Z2642 115) u119 119) u123 123)⟩,⟨⟨Z314,Z3967,Z314,Z314⟩,(R u82 Z998 82),Z1881,(R u59 Z2927 59)⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,Z1197,(R u34 Z2125 34),Z3331⟩,⟨⟨Z652,Z4144,Z652,Z652⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u125 Z2319 125),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3907,(R u65 Z117 65),(R u65 Z117 65)⟩,Z820,(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z341,Z3988,Z341,Z341⟩,Z1051,(R u98 Z1937 98),(R u124 Z2992 124)⟩,⟨⟨Z545,Z4081,Z545,Z545⟩,Z1226,Z2170,Z3458⟩,⟨Z695,(R u124 Z1433 124),Z2348,Z3729⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3926,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2776⟩,⟨⟨(R Z401 u104 104),Z4008,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1088 18),(R u40 Z2017 40),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨⟨Z598,Z4102,Z598,Z598⟩,(R u91 Z1273 91),Z2227,Z3517⟩,⟨(R (R Z750 u31 31) u47 47),(R u125 Z1492 125),Z2376,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3946,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u115 Z950 115),(R u40 (R u34 Z1810 34) 40),Z2804⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1153 u31 31) u55 55),Z2076,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z624,Z4121,Z624,Z624⟩,(R u82 Z1323 82),Z2262,Z3594⟩,⟨Z782,Z1528,(R u115 Z2525 115),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,Z1643,Z2647⟩,⟨⟨Z320,Z3971,Z320,Z320⟩,(R u82 Z1008 82),Z1893,(R u125 Z2945 125)⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,Z1211,(R u34 Z2135 34),Z3341⟩,⟨⟨Z658,Z4148,Z658,Z658⟩,Z1411,Z2331,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3911,(R u65 Z128 65),(R u65 Z128 65)⟩,Z824,(R u34 Z1714 34),Z2732⟩,⟨⟨Z345,Z3993,Z345,Z345⟩,Z1063,(R u98 Z1950 98),(R u124 Z3004 124)⟩,⟨⟨(R u91 Z550 91),Z4085,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1230,(R u59 Z2186 59),Z3464⟩,⟨Z717,(R u124 Z1439 124),Z2359,Z3739⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3930,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z902 82),Z1764,Z2782⟩,⟨⟨(R Z405 u104 104),Z4012,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1103 82),(R u40 Z2021 40),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z608,Z4106,Z608,Z608⟩,(R u18 Z1290 18),Z2241,Z3536⟩,⟨Z761,Z1501,Z2435,Z3801⟩⟩,⟨⟨⟨Z276,Z3950,Z276,Z276⟩,(R u115 (R u91 Z961 91) 115),(R u98 Z1839 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4033,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1167,Z2091,(R u125 Z3210 125)⟩,⟨⟨Z631,Z4126,Z631,Z631⟩,(R u82 Z1331 82),(R u124 Z2268 124),Z3603⟩,⟨Z786,Z1534,(R u34 (R u18 Z2557 18) 34),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z812,(R (R Z1655 u95 95) u128 128),(R u115 Z2680 115)⟩,⟨⟨Z330,Z3976,Z330,Z330⟩,Z1021,Z1905,(R u125 Z2956 125)⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,Z1215,(R u98 Z2151 98),Z3417⟩,⟨⟨Z666,Z4159,Z666,Z666⟩,(R u124 (R u91 Z1424 91) 124),Z2337,Z3684⟩⟩,⟨⟨⟨Z146,Z3917,Z146,Z146⟩,Z829,(R u98 Z1730 98),Z2745⟩,⟨⟨Z349,Z3997,Z349,Z349⟩,Z1072,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u59 (R (R Z3042 u27 27) u51 51) 59) u60 60)⟩,⟨⟨Z556,Z4090,Z556,Z556⟩,Z1234,Z2205,Z3489⟩,⟨Z721,(R Z1468 u31 31),Z2364,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3935,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z909 82),(R u115 Z1780 115),Z2789⟩,⟨⟨(R u1 Z414 1),Z4019,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1113 82),(R u40 Z2028 40),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z614,Z4111,Z614,Z614⟩,(R u18 Z1299 18),Z2253,Z3543⟩,⟨(R (R Z774 u95 95) u111 111),Z1507,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3808⟩⟩,⟨⟨⟨Z287,Z3956,Z287,Z287⟩,(R u18 Z972 18),Z1852,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4053,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1180 u95 95) u119 119),Z2106,Z3317⟩,⟨⟨Z637,Z4132,Z637,Z637⟩,(R u91 Z1369 91),Z2281,Z3616⟩,⟨Z790,Z1540,(R u98 (R u82 Z2583 82) 98),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,Z795,Z1548,(R u115 Z2630 115)⟩,⟨⟨Z308,Z3963,Z308,Z308⟩,(R u18 Z985 18),Z1875,Z2921⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,Z1190,Z2117,Z3325⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2307,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3904,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,(R u34 (R u1 Z1666 1) 34),Z2700⟩,⟨⟨Z335,Z3985,Z335,Z335⟩,Z1038,(R u40 (R u34 Z1918 34) 40),Z2971⟩,⟨⟨Z542,Z4078,Z542,Z542⟩,Z1223,(R u98 Z2160 98),Z3451⟩,⟨Z671,(R u124 (R u91 Z1429 91) 124),Z2343,Z3719⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2757⟩,⟨⟨Z374,Z4003,Z374,Z374⟩,(R u18 Z1082 18),(R u40 Z2013 40),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z588,Z4097,Z588,Z588⟩,(R u91 Z1264 91),(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨(R (R Z747 u31 31) u47 47),Z1478,Z2371,Z3771⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3942,(R u65 Z233 65),(R u65 Z233 65)⟩,Z917,(R u115 Z1792 115),Z2800⟩,⟨⟨(R u1 Z424 1),Z4024,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1126,Z2065,Z3177⟩,⟨⟨Z620,Z4117,Z620,Z620⟩,(R u18 Z1308 18),Z2258,Z3582⟩,⟨Z779,Z1516,(R (R Z2487 u104 104) u128 128),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R (R Z1629 u31 31) u64 64),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z317,Z3968,Z317,Z317⟩,(R u82 Z999 82),Z1882,(R u59 Z2928 59)⟩,⟨⟨(R Z507 u66 66),Z4064,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1200,(R u34 Z2131 34),Z3335⟩,⟨⟨Z653,Z4145,Z653,Z653⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2324 u111 111),Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3908,(R u65 Z125 65),(R u65 Z125 65)⟩,Z821,(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z342,Z3990,Z342,Z342⟩,Z1052,(R u98 Z1938 98),(R u124 Z2994 124)⟩,⟨⟨(R u91 Z546 91),Z4082,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1227,(R u59 Z2173 59),Z3460⟩,⟨Z703,(R u124 Z1436 124),Z2356,Z3733⟩⟩,⟨⟨⟨Z194,Z3927,Z194,Z194⟩,(R u18 Z890 18),(R u98 (R Z1745 u66 66) 98),Z2778⟩,⟨⟨(R Z402 u104 104),Z4009,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1089 18),(R u40 Z2018 40),(R (R u124 Z3123 124) u128 128)⟩,⟨⟨Z601,Z4103,Z601,Z601⟩,(R u91 Z1274 91),Z2228,Z3521⟩,⟨Z751,(R u125 Z1493 125),Z2378,Z3794⟩⟩,⟨⟨⟨Z244,Z3947,Z244,Z244⟩,(R u91 Z951 91),(R u40 (R u34 Z1811 34) 40),Z2805⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1154 u31 31) u55 55),Z2077,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,(R u82 Z1325 82),(R u124 Z2265 124),Z3595⟩,⟨Z783,Z1529,Z2539,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3895,(R u65 Z29 65),(R u65 Z29 65)⟩,Z809,Z1646,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z322,Z3972,Z322,Z322⟩,(R u82 Z1009 82),Z1894,Z2947⟩,⟨⟨Z513,Z4068,Z513,Z513⟩,Z1212,(R u34 Z2137 34),Z3378⟩,⟨⟨Z659,Z4151,Z659,Z659⟩,(R (R Z1418 u27 27) u60 60),Z2332,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,Z825,(R u34 Z1715 34),(R u125 Z2734 125)⟩,⟨⟨Z346,Z3994,Z346,Z346⟩,Z1064,(R Z1955 u104 104),(R u124 Z3007 124)⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,Z1231,(R Z2192 u47 47),Z3465⟩,⟨Z718,(R u124 Z1440 124),Z2361,Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3931,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z903 82),(R Z1769 u51 51),Z2783⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,(R u82 Z1107 82),(R u40 Z2025 40),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z610,Z4107,Z610,Z610⟩,(R u18 Z1293 18),(R Z2247 u60 60),Z3538⟩,⟨(R Z771 u95 95),Z1502,(R u40 Z2446 40),Z3803⟩⟩,⟨⟨⟨Z277,Z3951,Z277,Z277⟩,(R u115 Z962 115),(R u98 Z1840 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1176 u95 95),Z2094,Z3220⟩,⟨⟨Z632,Z4128,Z632,Z632⟩,(R u82 Z1332 82),(R u124 Z2269 124),Z3613⟩,⟨Z787,Z1536,(R u34 (R u18 Z2560 18) 34),Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3899,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z813,(R (R Z1656 u95 95) u128 128),(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨Z331,Z3977,Z331,Z331⟩,Z1023,(R u40 (R u34 Z1906 34) 40),(R u125 Z2957 125)⟩,⟨⟨Z521,Z4072,Z521,Z521⟩,Z1216,(R u98 Z2152 98),Z3424⟩,⟨⟨Z667,Z4161,Z667,Z667⟩,(R u91 Z1425 91),Z2338,Z3688⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R Z2749 u119 119)⟩,⟨⟨Z350,Z3998,Z350,Z350⟩,Z1074,(R (R Z2006 u104 104) u111 111),(R u124 Z3111 124)⟩,⟨⟨(R u91 Z557 91),Z4093,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1235,Z2211,Z3491⟩,⟨Z722,(R (R Z1469 u31 31) u61 61),Z2367,Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3936,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z910 82),Z1781,Z2793⟩,⟨⟨(R u1 Z417 1),Z4020,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1114 82),(R u40 Z2029 40),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z616,Z4113,Z616,Z616⟩,(R u18 Z1302 18),Z2254,Z3553⟩,⟨(R (R Z775 u95 95) u111 111),Z1510,(R (R Z2483 u104 104) u111 111),Z3809⟩⟩,⟨⟨⟨Z288,Z3957,Z288,Z288⟩,(R u18 Z973 18),Z1854,Z2912⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,(R (R Z1181 u95 95) u119 119),Z2111,Z3318⟩,⟨⟨Z638,Z4133,Z638,Z638⟩,(R u91 Z1370 91),(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨Z791,Z1541,(R u98 (R u82 Z2586 82) 98),Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,Z796,Z1551,(R u115 Z2636 115)⟩,⟨⟨Z309,Z3965,Z309,Z309⟩,(R u18 Z986 18),Z1877,Z2922⟩,⟨⟨Z489,Z4060,Z489,Z489⟩,Z1191,(R u34 Z2119 34),Z3327⟩,⟨⟨Z650,Z4140,Z650,Z650⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u125 Z2308 125),Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3905,(R u1 Z103 1),(R u1 Z103 1)⟩,Z818,(R u34 (R u1 Z1668 1) 34),Z2710⟩,⟨⟨Z336,Z3986,Z336,Z336⟩,Z1043,(R u34 Z1924 34),Z2972⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,Z1224,(R u98 Z2161 98),Z3452⟩,⟨Z681,(R u124 (R u91 Z1430 91) 124),Z2344,Z3721⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3924,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2762⟩,⟨⟨Z384,Z4004,Z384,Z384⟩,(R u18 Z1083 18),(R u40 Z2014 40),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨Z590,Z4098,Z590,Z590⟩,(R u91 Z1265 91),Z2223,Z3500⟩,⟨(R (R Z748 u31 31) u47 47),(R u125 Z1480 125),Z2374,Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3943,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z941 u27 27) u51 51),Z1794,Z2801⟩,⟨⟨(R u1 Z426 1),Z4025,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1129,Z2068,Z3197⟩,⟨⟨Z621,Z4119,Z621,Z621⟩,(R u82 Z1316 82),(R u124 Z2259 124),Z3589⟩,⟨Z780,Z1525,Z2488,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,Z806,(R (R Z1630 u31 31) u64 64),(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨Z318,Z3969,Z318,Z318⟩,(R u82 Z1000 82),Z1887,(R u125 Z2943 125)⟩,⟨⟨(R Z509 u66 66),Z4065,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1202,(R u34 Z2132 34),Z3337⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,Z1394,Z2329,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,Z822,(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z343,Z3991,Z343,Z343⟩,Z1053,(R u98 Z1948 98),(R u124 Z2995 124)⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,Z1228,(R u59 Z2180 59),Z3462⟩,⟨Z715,Z1437,Z2357,Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3928,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z891 18),Z1746,Z2779⟩,⟨⟨(R Z403 u104 104),Z4010,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1094 18),(R u40 Z2019 40),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z604,Z4104,Z604,Z604⟩,(R u91 Z1277 91),Z2230,Z3524⟩,⟨Z752,(R Z1494 u95 95),Z2379,Z3799⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3948,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u115 (R u91 Z952 91) 115),(R u98 Z1827 98),Z2859⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1155 u31 31) u55 55),Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,(R u82 Z1328 82),(R u124 Z2266 124),Z3596⟩,⟨Z784,Z1530,Z2541,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3896,(R u65 Z30 65),(R u65 Z30 65)⟩,Z810,(R Z1653 u95 95),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨Z328,Z3973,Z328,Z328⟩,(R u82 Z1011 82),Z1898,Z2948⟩,⟨⟨Z516,Z4069,Z516,Z516⟩,Z1213,(R u98 Z2145 98),Z3385⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,(R u91 Z1421 91),Z2333,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,Z826,(R u34 Z1716 34),(R u125 Z2743 125)⟩,⟨⟨Z347,Z3995,Z347,Z347⟩,Z1065,Z1958,Z3016⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1232,Z2198,Z3467⟩,⟨Z719,Z1447,Z2362,Z3756⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3932,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z906 82),Z1777,Z2787⟩,⟨⟨(R u1 Z408 1),Z4016,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1108 82),(R u40 Z2026 40),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z612,Z4109,Z612,Z612⟩,(R u18 Z1296 18),Z2250,Z3540⟩,⟨(R Z772 u111 111),Z1503,(R (R Z2458 u47 47) u64 64),Z3805⟩⟩,⟨⟨⟨Z281,Z3952,Z281,Z281⟩,(R u115 (R u91 Z963 91) 115),(R u98 Z1841 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1177 u95 95) u119 119),Z2102,Z3221⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,(R u82 Z1334 82),Z2271,Z3614⟩,⟨Z788,Z1538,(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3900,(R u1 Z89 1),(R u1 Z89 1)⟩,Z814,(R (R Z1657 u95 95) u128 128),(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨Z332,Z3978,Z332,Z332⟩,Z1025,(R u34 Z1910 34),Z2958⟩,⟨⟨(R Z536 u27 27),Z4074,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1217,(R u98 Z2154 98),Z3432⟩,⟨⟨Z668,Z4162,Z668,Z668⟩,(R u91 Z1426 91),Z2339,Z3697⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),Z2753⟩,⟨⟨Z351,Z3999,Z351,Z351⟩,Z1076,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u124 Z3112 124)⟩,⟨⟨(R u91 Z558 91),Z4094,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1254,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨Z723,(R (R Z1470 u31 31) u61 61),Z2368,Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3937,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z912 82),(R u115 Z1789 115),Z2794⟩,⟨⟨(R u1 Z420 1),Z4021,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1115 82),(R u40 Z2030 40),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z617,Z4114,Z617,Z617⟩,(R u18 Z1303 18),(R u124 Z2255 124),Z3559⟩,⟨(R (R Z776 u95 95) u111 111),Z1513,(R (R Z2484 u111 111) u128 128),Z3813⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,(R u18 Z974 18),Z1866,(R u59 Z2914 59)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1182,Z2112,Z3319⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,(R u91 Z1375 91),(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z792,Z1542,(R u98 (R u82 Z2587 82) 98),Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3873,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z797,Z1606,(R (R (R u115 Z2641 115) u119 119) u123 123)⟩,⟨⟨Z310,Z3966,Z310,Z310⟩,(R u82 Z997 82),Z1880,(R u59 Z2926 59)⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1192,(R u34 Z2122 34),Z3328⟩,⟨⟨Z651,Z4143,Z651,Z651⟩,(R (R u91 Z1391 91) u123 123),Z2309,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,Z819,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z340,Z3987,Z340,Z340⟩,Z1048,(R u98 Z1936 98),(R Z2989 u60 60)⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1225,(R u98 Z2163 98),Z3456⟩,⟨Z694,Z1432,Z2345,Z3724⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3925,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2767⟩,⟨⟨Z387,Z4007,Z387,Z387⟩,(R u18 Z1087 18),(R u40 Z2016 40),(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z591,Z4101,Z591,Z591⟩,Z1267,Z2224,Z3505⟩,⟨(R (R Z749 u31 31) u47 47),(R u125 Z1491 125),Z2375,Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3945,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z948 91),Z1799,Z2802⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1151 u31 31) u55 55),Z2070,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,(R u82 Z1319 82),(R u124 Z2261 124),Z3591⟩,⟨Z781,Z1527,(R Z2512 u51 51),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,Z807,(R (R Z1631 u31 31) u64 64),(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨Z319,Z3970,Z319,Z319⟩,(R u82 Z1007 82),Z1892,(R u125 Z2944 125)⟩,⟨⟨(R Z510 u66 66),Z4066,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1210,(R u34 Z2134 34),Z3339⟩,⟨⟨Z657,Z4147,Z657,Z657⟩,Z1406,Z2330,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3910,(R u65 Z127 65),(R u65 Z127 65)⟩,Z823,(R u98 (R u65 Z1695 65) 98),(R u125 Z2731 125)⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,Z1057,(R u98 Z1949 98),(R u124 Z3003 124)⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1229,(R u59 Z2184 59),Z3463⟩,⟨Z716,(R u124 Z1438 124),Z2358,Z3738⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3929,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R Z900 u2 2) 18),Z1753,Z2781⟩,⟨⟨(R Z404 u104 104),Z4011,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1095 18),(R u40 Z2020 40),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z605,Z4105,Z605,Z605⟩,Z1286,Z2236,Z3525⟩,⟨Z755,Z1500,Z2380,Z3800⟩⟩,⟨⟨⟨Z275,Z3949,Z275,Z275⟩,(R u91 Z960 91),(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1158,Z2088,(R u125 Z3208 125)⟩,⟨⟨Z630,Z4125,Z630,Z630⟩,(R u82 Z1329 82),Z2267,Z3602⟩,⟨Z785,Z1532,(R u34 (R u18 Z2551 18) 34),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,(R (R Z1654 u95 95) u128 128),(R u115 Z2679 115)⟩,⟨⟨Z329,Z3974,Z329,Z329⟩,(R u82 Z1012 82),Z1903,(R u125 Z2955 125)⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,Z1214,(R u98 Z2148 98),Z3395⟩,⟨⟨Z663,Z4158,Z663,Z663⟩,(R u91 Z1423 91),Z2335,Z3682⟩⟩,⟨⟨⟨Z139,Z3915,Z139,Z139⟩,Z828,(R u34 (R Z1729 u2 2) 34),(R u125 Z2744 125)⟩,⟨⟨Z348,Z3996,Z348,Z348⟩,Z1070,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u91 Z555 91),Z4089,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1233,Z2200,Z3488⟩,⟨Z720,Z1455,Z2363,Z3758⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3933,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z907 82),(R u115 Z1778 115),Z2788⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1109 82),(R u40 Z2027 40),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z613,Z4110,Z613,Z613⟩,(R u18 Z1297 18),(R u124 Z2252 124),Z3542⟩,⟨(R (R Z773 u95 95) u111 111),Z1504,Z2474,Z3806⟩⟩,⟨⟨⟨Z282,Z3954,Z282,Z282⟩,(R u18 Z971 18),(R Z1850 u104 104),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1179 u95 95) u119 119),Z2103,(R Z3229 u128 128)⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,Z1337,Z2276,Z3615⟩,⟨Z789,Z1539,(R u98 (R u82 Z2577 82) 98),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3902,(R u1 Z99 1),(R u1 Z99 1)⟩,Z815,Z1659,(R u124 Z2690 124)⟩,⟨⟨Z333,Z3980,Z333,Z333⟩,Z1032,(R u34 Z1911 34),(R Z2962 u123 123)⟩,⟨⟨Z539,Z4075,Z539,Z539⟩,Z1218,(R u98 Z2157 98),Z3434⟩,⟨⟨Z669,Z4164,Z669,Z669⟩,(R u124 (R u91 Z1427 91) 124),Z2341,Z3703⟩⟩,⟨⟨⟨Z176,Z3920,Z176,Z176⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2755⟩,⟨⟨Z352,Z4000,Z352,Z352⟩,(R u18 Z1077 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u124 Z3117 124)⟩,⟨⟨Z560,Z4095,Z560,Z560⟩,(R Z1259 u27 27),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z724,(R (R Z1471 u31 31) u61 61),Z2369,Z3763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3939,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z914 82),Z1790,Z2795⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1119 82),(R u40 Z2031 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R u18 Z1305 18),Z2256,Z3560⟩,⟨Z777,Z1514,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3814⟩⟩,⟨⟨⟨Z300,Z3960,Z300,Z300⟩,(R u18 Z981 18),Z1867,(R u59 Z2915 59)⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,Z1184,Z2114,Z3321⟩,⟨⟨Z646,Z4136,Z646,Z646⟩,(R u91 Z1381 91),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z793,Z1545,(R u115 Z2623 115),Z3857⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
