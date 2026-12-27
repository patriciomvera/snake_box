import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906349229) (lf 139103053766813) (lf 3359055)) (node (lf 79174434898054) (lf 66524816023577) (lf 136904835915977) (lf 9664151568)) (node (lf 50029859676187) (lf 860233) (lf 134156727763122) (lf 1335342)) (node (lf 434217) (lf 14295916691) (lf 3293449) (lf 13825065027))) (node (node (lf 11208351879) (lf 62126769446953) (lf 6510321697) (lf 3408225)) (node (lf 3422740499) (lf 35738222026781) (lf 129758144512202) (lf 10201022488)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 136905641074869) (lf 15704809578)) (node (lf 11342766215) (lf 14832804051) (lf 3473695) (lf 133054732320846))) (node (node (lf 2885902347) (lf 1482805) (lf 827491) (lf 3539307)) (node (lf 99516339658901) (lf 35738222010417) (lf 139104396091627) (lf 10469359644)) (node (lf 1318945) (lf 7315628109) (lf 136905641238713) (lf 1876014)) (node (lf 11879653513) (lf 12691900403601361141784) (lf 3506479) (lf 131956428636256))) (node (node (lf 112709673787531) (lf 16443220149) (lf 127008828350631) (lf 3342711)) (node (lf 48932092846103) (lf 125358554317000) (lf 132506990739632) (lf 376862)) (node (lf 53330676293649) (lf 7583948877) (lf 139104597409980) (lf 16107044922)) (node (lf 3288703019) (lf 53332555816989) (lf 3440961) (lf 128658296356966)))) (node (node (node (lf 1204359) (lf 1360113478899417126) (lf 123709890863261) (lf 3211601)) (node (lf 1187857) (lf 12416524441) (lf 136904835670185) (lf 123154966773776)) (node (lf 50029859659795) (lf 15638012041) (lf 68727597867123) (lf 1335360)) (node (lf 1482915) (lf 14698569875) (lf 3375385) (lf 15435874371))) (node (node (lf 9740205152083120300038) (lf 97318323159184) (lf 15101296800) (lf 3539297)) (node (lf 5570453523) (lf 68723570860077) (lf 1941613) (lf 119856968712216)) (node (lf 121506572181645) (lf 120410416439435) (lf 9298276040562678857908) (lf 16241680498)) (node (lf 1384489) (lf 16443416725) (lf 3195173) (lf 14630559834))) (node (node (lf 10403029131) (lf 7852171315) (lf 1876195) (lf 3375473)) (node (lf 954862087519273109) (lf 1441187618644951072) (lf 139104127639725) (lf 113260167282716)) (node (lf 53328528793629) (lf 15906611405) (lf 136905574121656) (lf 16241279022)) (node (lf 15637749897) (lf 1558296054712582170) (lf 3309875) (lf 15435874405))) (node (node (lf 1171471) (lf 1515687) (lf 127558852591782) (lf 3219847)) (node (lf 84628054252200188107210760) (lf 13893181639) (lf 1990771) (lf 13825064990)) (node (lf 123705863905425) (lf 7583948817) (lf 3162371) (lf 548928)) (node (lf 4094042157) (lf 53332555767837) (lf 3547567) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 1450033) (lf 9298167940976811344076) (lf 3277145)) (node (lf 720655664502898824) (lf 33539064422427) (lf 1925227) (lf 133050571571216)) (node (lf 85232590957988797898440714) (lf 58829979623499) (lf 139104933028083) (lf 14630469667)) (node (lf 1482925) (lf 1744981) (lf 3277083) (lf 16643981379))) (node (node (lf 110511187435657) (lf 1466419) (lf 15101296800) (lf 3342691)) (node (lf 14161207443) (lf 35738221912093) (lf 68726792478797) (lf 126454038577176)) (node (lf 8117414157133615939732) (lf 981897982156300426) (lf 205616728391782) (lf 16912769148)) (node (lf 3825606697) (lf 1720470) (lf 3326245) (lf 131956025983066))) (node (node (lf 11476787339) (lf 4094074901) (lf 1892455) (lf 3506545)) (node (lf 1252013892092182534) (lf 811075) (lf 132507057627309) (lf 126454307012636)) (node (lf 53328528793617) (lf 1695823) (lf 1711436585663037500) (lf 548922)) (node (lf 58827831877675) (lf 990912328639266970) (lf 3391803) (lf 16107044965))) (node (node (lf 25840603750411) (lf 12013854871) (lf 62129454243913) (lf 3473789)) (node (lf 828750302635278484) (lf 15503843527) (lf 7718330451) (lf 1875998)) (node (lf 352291) (lf 6510157841) (lf 3260675) (lf 827456)) (node (lf 11879686315) (lf 123709890978005) (lf 3260741) (lf 138554169589866)))) (node (node (node (lf 2617434119) (lf 35737416622097) (lf 9298154428528259072156) (lf 3490139)) (node (lf 792721505079361672) (lf 1414162721943142426) (lf 1630362445917274154) (lf 10200793112)) (node (lf 119857237680274) (lf 99740291233316286277107722) (lf 139104664576181) (lf 1335397)) (node (lf 1368103) (lf 7852466261) (lf 3522845) (lf 15369617486))) (node (node (lf 1138699) (lf 12148170899) (lf 1053968771944571042) (lf 3359083)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 68726792233005) (lf 136349643374616)) (node (lf 1288047087694594070) (lf 630859) (lf 8121131065) (lf 13825065006)) (node (lf 12416524455) (lf 53332287332377) (lf 3244331) (lf 15033213024))) (node (node (lf 13624500363) (lf 16443154611) (lf 6913024039) (lf 3211639)) (node (lf 1237139) (lf 1876169) (lf 9298240007367613317292) (lf 136349911810076)) (node (lf 53330676293661) (lf 13893189774) (lf 139104664527069) (lf 827450)) (node (lf 90068884478223274941366282) (lf 1810525) (lf 3277117) (lf 16643981413))) (node (node (lf 43433863667727) (lf 35737953542169) (lf 108807751456828358694338600) (lf 83572547584016)) (node (lf 1269787) (lf 1035941177416278150) (lf 134706483716307) (lf 16241279006)) (node (lf 1400995) (lf 50033483997203) (lf 3482023) (lf 16107044928)) (node (lf 12685025453) (lf 139103053766869) (lf 3162443) (lf 136355683172466))))) (node (node (node (node (lf 155659) (lf 15906218125) (lf 139103322218709) (lf 3408207)) (node (lf 113259362508938) (lf 11511308765289616048152) (lf 136904835915945) (lf 9664200720)) (node (lf 50029725442067) (lf 598025) (lf 1099011914909499570) (lf 475171)) (node (lf 434221) (lf 133605361361107) (lf 3162383) (lf 14630469699))) (node (node (lf 13355835527) (lf 62126769446929) (lf 6510288929) (lf 3440993)) (node (lf 5570224147) (lf 68723839311931) (lf 129758144512170) (lf 10201071640)) (node (lf 121506840682651) (lf 120410282221707) (lf 139104664330421) (lf 16107044899)) (node (lf 15503532199) (lf 16443416787) (lf 3490079) (lf 136353267253326))) (node (node (lf 5033385995) (lf 3825639475) (lf 860261) (lf 3244397)) (node (lf 117108525703317) (lf 1441187618913452080) (lf 132507057873101) (lf 10469457948)) (node (lf 18144022470681) (lf 7315496973) (lf 16712106216) (lf 15435874350)) (node (lf 15637815465) (lf 1794139) (lf 3522863) (lf 133055940280416))) (node (node (lf 95118293082253) (lf 16443154581) (lf 127558852821190) (lf 3424633)) (node (lf 48932092846101) (lf 1630279) (lf 16175169712) (lf 475166)) (node (lf 88521223381137) (lf 6510207049) (lf 139104597278908) (lf 16241279034)) (node (lf 4094009387) (lf 51133398229021) (lf 3473729) (lf 131956831289446)))) (node (node (node (lf 1335431) (lf 1360113478899417102) (lf 139103322218653) (lf 3162451)) (node (lf 88520417992841) (lf 16711622825) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 32437673615371) (lf 127556839325832) (lf 68727597867093) (lf 1335363)) (node (lf 1417385) (lf 16309182611) (lf 3424537) (lf 15704342595))) (node (node (lf 84122371432583) (lf 131953275011240) (lf 15101296800) (lf 3162467)) (node (lf 10403094675) (lf 68723570860061) (lf 68727060930667) (lf 123155503644696)) (node (lf 121508719730837) (lf 129206509461643) (lf 991347) (lf 16643981347)) (node (lf 3288670247) (lf 1098999269653364884) (lf 3227941) (lf 15369715802))) (node (node (lf 11476770955) (lf 4094107701) (lf 1908965) (lf 3408241)) (node (lf 1237015) (lf 581699) (lf 130307900154029) (lf 119857237147676)) (node (lf 35736342749209) (lf 14832738445) (lf 16712007864) (lf 16643981358)) (node (lf 8560118009301034123400) (lf 1558295504352788506) (lf 3326259) (lf 15436914790))) (node (node (lf 25840603766799) (lf 1515671) (lf 127008761233574) (lf 3375485)) (node (lf 101715631349911) (lf 127007486189767) (lf 7852679251) (lf 14630469662)) (node (lf 88521156264080) (lf 7584096333) (lf 3187075) (lf 13825065024)) (node (lf 3288702989) (lf 68725987057741) (lf 3178821) (lf 131957099724906)))) (node (node (node (lf 89070240874630) (lf 35737416622125) (lf 8265136760400524181660) (lf 3359067)) (node (lf 792713258540826760) (lf 1414163272303001642) (lf 59930564976683) (lf 136349106503696)) (node (lf 120407060603027) (lf 58829979639883) (lf 136905641320661) (lf 14631067738)) (node (lf 1876141) (lf 5973385299) (lf 3375389) (lf 119860592590926))) (node (node (lf 756688309946753158) (lf 63225878454323) (lf 1859683) (lf 3178857)) (node (lf 12013756563) (lf 68723839311917) (lf 68726792478765) (lf 128653061865496)) (node (lf 8117414157133615939724) (lf 1053955576194228362) (lf 2039929) (lf 475182)) (node (lf 3288670217) (lf 1622166) (lf 3162407) (lf 133055537627226))) (node (node (lf 13624270987) (lf 7852236853) (lf 7047274595) (lf 3539313)) (node (lf 10268893331) (lf 11953940565911115726914) (lf 139104127393965) (lf 128653330300956)) (node (lf 53330676293663) (lf 1504245711217672206) (lf 1711436585662906428) (lf 13825065018)) (node (lf 32438747488267) (lf 120960977617050) (lf 3473723) (lf 16108003440))) (node (node (lf 43432789794827) (lf 1368215) (lf 62129454243881) (lf 3506557)) (node (lf 828746454143238280) (lf 13893165191) (lf 7718330419) (lf 15435874334)) (node (lf 417827) (lf 7584096273) (lf 3293443) (lf 1876032)) (node (lf 12684992683) (lf 123709890977997) (lf 3293509) (lf 133057014022256)))) (node (node (node (lf 9597689991) (lf 62126769446959) (lf 9298167940976408625308) (lf 3539291)) (node (lf 1543675923) (lf 1548349) (lf 1630361895557480490) (lf 10200834072)) (node (lf 119857237680266) (lf 120410416455883) (lf 134706483601589) (lf 1876131)) (node (lf 56628003282983) (lf 5973385237) (lf 3359007) (lf 126457662455886))) (node (node (lf 1006739467) (lf 16308936883) (lf 1089997568963535010) (lf 3391851)) (node (lf 15944596496403) (lf 139100905906333) (lf 110016382146554406048989228) (lf 138548666662936)) (node (lf 1288047087694594062) (lf 761933) (lf 8121032761) (lf 14630469678)) (node (lf 11342766217) (lf 66526963769417) (lf 3359023) (lf 15369764960))) (node (node (lf 7453250302387237781643) (lf 12685090997) (lf 6912794663) (lf 3252619)) (node (lf 1237127) (lf 1745101) (lf 1974385) (lf 138548935098396)) (node (lf 35736342700049) (lf 13893157006) (lf 139104664527037) (lf 1876026)) (node (lf 129204227498123) (lf 53332555817045) (lf 3350935) (lf 16644874360))) (node (node (lf 81605370723237347941498886) (lf 66524816023605) (lf 136905372803303) (lf 85771570872336)) (node (lf 17044376608787) (lf 1646665) (lf 134706483585203) (lf 16643981342)) (node (lf 1466531) (lf 12470512450370236071954) (lf 3514795) (lf 16241279040)) (node (lf 11879686285) (lf 121510733455517) (lf 3244363) (lf 138554706460786))))) (node (node (node (node (lf 9518817198302440800262) (lf 8707709976289488486540) (lf 123709890928797) (lf 3457359)) (node (lf 113259362508934) (lf 12416622745) (lf 136905372803273) (lf 113259361976336)) (node (lf 50031738724379) (lf 15638012103) (lf 133605831098546) (lf 1335354)) (node (lf 10773348927599370633250) (lf 133604958691475) (lf 3162391) (lf 15033172035))) (node (node (lf 11208417415) (lf 132503030833297) (lf 1585320401323098144) (lf 3490145)) (node (lf 3422773267) (lf 33539064504349) (lf 129758144315562) (lf 10201096216)) (node (lf 121506572230805) (lf 129206375243915) (lf 9150688575524852891828) (lf 16107462768)) (node (lf 15503515783) (lf 14295916693) (lf 3522847) (lf 138552290541646))) (node (node (lf 5033517067) (lf 4094074931) (lf 893029) (lf 3309933)) (node (lf 954862087250813074) (lf 1441187618913452064) (lf 132507057873069) (lf 10469507100)) (node (lf 18144022470673) (lf 14832738507) (lf 136905574121656) (lf 15704342574)) (node (lf 12416524425) (lf 1558296054712647754) (lf 3162419) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 1515699) (lf 127558852821158) (lf 3449251)) (node (lf 84628054144109948558278664) (lf 43435608825863) (lf 16175136944) (lf 524318)) (node (lf 123705863938201) (lf 7584096335) (lf 139104060407996) (lf 16643981370)) (node (lf 3020251149) (lf 68725718605853) (lf 3506497) (lf 133056342933606)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 139103053717661) (lf 3293523)) (node (lf 97317584773263) (lf 16711622809) (lf 9150634525732254580904) (lf 128652524994576)) (node (lf 50029859659787) (lf 1663051) (lf 68727597867061) (lf 13825064995)) (node (lf 1482921) (lf 133605361344659) (lf 3522841) (lf 16107044931))) (node (node (lf 110511187370119) (lf 131953275011216) (lf 15101296800) (lf 3195235)) (node (lf 10403111059) (lf 35738221977629) (lf 62129722712141) (lf 10201374744)) (node (lf 6936696433977169445004) (lf 129207314768011) (lf 991335) (lf 16644333688)) (node (lf 3825541159) (lf 14161600663) (lf 3260709) (lf 126458467762266))) (node (node (lf 13624254603) (lf 3825639445) (lf 1941733) (lf 3457393)) (node (lf 17044108140563) (lf 614467) (lf 139104396091597) (lf 123155772080156)) (node (lf 53328528793625) (lf 15906480269) (lf 2072701) (lf 16912449582)) (node (lf 1400875) (lf 121510733439179) (lf 3211577) (lf 15704342629))) (node (node (lf 43432789811215) (lf 12416508055) (lf 1908841) (lf 3391869)) (node (lf 101715631349897) (lf 15503794375) (lf 7852679219) (lf 15033171998)) (node (lf 123156108116120) (lf 6510190609) (lf 3195139) (lf 14630469696)) (node (lf 7315267629) (lf 53332555702301) (lf 3195205) (lf 133056611369066)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 9298167940976811344028) (lf 3391835)) (node (lf 792721505079378060) (lf 1414163272303001626) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 120407060603019) (lf 99739700883462732043010058) (lf 136905641320629) (lf 15033172003)) (node (lf 1876149) (lf 7852433491) (lf 3391773) (lf 123159127523406))) (node (node (lf 900812294115631238) (lf 63225878437907) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 14161240211) (lf 68723839311901) (lf 68727060930637) (lf 131951596797976)) (node (lf 8117414155484147122316) (lf 1053962173263995018) (lf 8121131113) (lf 524334)) (node (lf 7046897705) (lf 14094483606) (lf 3211559) (lf 136354072559706))) (node (node (lf 11476885643) (lf 12416622771) (lf 7047274535) (lf 3309941)) (node (lf 10268893319) (lf 1679561) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 35736342732825) (lf 13893189830) (lf 1711436585126035516) (lf 14630469690)) (node (lf 58827831894059) (lf 120960977551514) (lf 3506491) (lf 16241279077))) (node (node (lf 25840603750407) (lf 101167016493206) (lf 66528037642281) (lf 3539325)) (node (lf 828750302635278472) (lf 127007486173319) (lf 7718199347) (lf 15704342558)) (node (lf 811043) (lf 12396716463577138528272) (lf 3326211) (lf 15435874368)) (node (lf 11611234445) (lf 139103322218715) (lf 3342661) (lf 136355548954736)))) (node (node (node (lf 13355786375) (lf 62125695688721) (lf 1843297) (lf 3318163)) (node (lf 1812111379) (lf 35738222026805) (lf 130307900334283) (lf 10939990040)) (node (lf 119857170497674) (lf 129206509478091) (lf 139104933028053) (lf 15435874339)) (node (lf 56628003266567) (lf 6241820693) (lf 3408159) (lf 128656685744206))) (node (node (lf 1812062219) (lf 16308920467) (lf 1089999767986790562) (lf 3457387)) (node (lf 46730922074131) (lf 103915929829532) (lf 110016824868412175078228012) (lf 10469228572)) (node (lf 1288047087694561294) (lf 893005) (lf 8120901689) (lf 15033172014)) (node (lf 15637749927) (lf 53332287234073) (lf 3408175) (lf 126458870415456))) (node (node (lf 86321394720907) (lf 12416622741) (lf 128108608643271) (lf 3277175)) (node (lf 1253401) (lf 1876173) (lf 1657386792527921200) (lf 286750)) (node (lf 53328528744465) (lf 113813011087502) (lf 139104127525053) (lf 15435874362)) (node (lf 94569476931722) (lf 53332555817037) (lf 3375425) (lf 16912449637))) (node (node (lf 113809185431691) (lf 35737953443865) (lf 132506789404873) (lf 9663922192)) (node (lf 17044376608779) (lf 598087) (lf 134156727894226) (lf 16912449566)) (node (lf 1859747) (lf 14698586323) (lf 3547567) (lf 16643981376)) (node (lf 15906250925) (lf 139103053766861) (lf 3293515) (lf 138555109113976))))) (node (node (node (node (lf 1138823) (lf 26941189349391) (lf 139103322218701) (lf 3539279)) (node (lf 113259295359110) (lf 16711622837) (lf 136905372803241) (lf 119856431841296)) (node (lf 32437673615379) (lf 13490512009) (lf 2007157) (lf 524323)) (node (lf 1417379) (lf 16309248211) (lf 3211543) (lf 1876035))) (node (node (lf 13356032135) (lf 132503030800529) (lf 1843420) (lf 3514795)) (node (lf 5570256915) (lf 68723570860085) (lf 129207784521898) (lf 113259898847256)) (node (lf 121506840682637) (lf 129207314800843) (lf 9298262528114529304756) (lf 16241279011)) (node (lf 1035920284480454790) (lf 16443482325) (lf 3178789) (lf 123159932829786))) (node (node (lf 9597722763) (lf 3557187605) (lf 958565) (lf 3285391)) (node (lf 954862087519248530) (lf 1441187618913386528) (lf 139104127639757) (lf 10469531676)) (node (lf 35736342749213) (lf 15906480331) (lf 16712106168) (lf 16107044910)) (node (lf 15637881001) (lf 1558296054712647706) (lf 3277107) (lf 138553498501216))) (node (node (lf 112711552868493) (lf 12416606359) (lf 1044962122311188646) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 12027736542807803314182) (lf 132506990739632) (lf 548894)) (node (lf 123705863938193) (lf 6510206993) (lf 1139544861982818492) (lf 16912449594)) (node (lf 7315234859) (lf 68725987057749) (lf 3522881) (lf 136354877866086)))) (node (node (node (lf 1335435) (lf 1360112928808026126) (lf 139103053652125) (lf 3342675)) (node (lf 97316510998665) (lf 136901614280857) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 50031738740763) (lf 50033081294923) (lf 112434528969722038816768052) (lf 13825761358)) (node (lf 1876137) (lf 1089990970819895442) (lf 3244315) (lf 16241279043))) (node (node (lf 92919001391241) (lf 131953274978448) (lf 1843360) (lf 3309923)) (node (lf 12013723795) (lf 68723839311925) (lf 62129722712109) (lf 15369175064)) (node (lf 8117288054694580748428) (lf 1053962173398221003) (lf 942183) (lf 16912449571)) (node (lf 7046766631) (lf 1720518) (lf 3309861) (lf 128657491050586))) (node (node (lf 10403045515) (lf 7852204085) (lf 2007269) (lf 3482023)) (node (lf 17044108140551) (lf 680003) (lf 139104396091565) (lf 15369207836)) (node (lf 35736342749201) (lf 1062970472097464460) (lf 1711436585663037532) (lf 524346)) (node (lf 58827026571307) (lf 120960977617098) (lf 3359035) (lf 15705350250))) (node (node (lf 43433863553039) (lf 1466519) (lf 66528037642343) (lf 3416479)) (node (lf 720660063086346376) (lf 13490512007) (lf 64329148424243) (lf 827422)) (node (lf 319523) (lf 7584096329) (lf 3227907) (lf 15033172032)) (node (lf 7315365933) (lf 68725987057693) (lf 3227973) (lf 136355146301546)))) (node (node (node (lf 2617368583) (lf 62125695688745) (lf 9298167940976811278492) (lf 3473755)) (node (lf 792721505079378056) (lf 1414163272302936090) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 85772310036618) (lf 99740291179273090748661770) (lf 139104664576213) (lf 15033720928)) (node (lf 1026919682631073954) (lf 5704933397) (lf 3490077) (lf 13825253454))) (node (node (lf 900812294652502150) (lf 11289920812058490978322) (lf 133606435250403) (lf 3342697)) (node (lf 14161436819) (lf 95509714816837451367415836) (lf 68727060930605) (lf 133051108442136)) (node (lf 8117414157133615890572) (lf 1679437) (lf 8121131097) (lf 548910)) (node (lf 11879653543) (lf 66526963769429) (lf 3309863) (lf 138553095848026))) (node (node (lf 13624369291) (lf 12685058227) (lf 6913024071) (lf 3342709)) (node (lf 1253527) (lf 1745097) (lf 9298226494919463764140) (lf 133051376877596)) (node (lf 35736342732817) (lf 113813011087502) (lf 14020088509751603462204) (lf 15033172026)) (node (lf 58827026554891) (lf 120410617757850) (lf 3522875) (lf 16242221170))) (node (node (lf 43432789794823) (lf 1515577) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 828750302635262088) (lf 15503777927) (lf 63228563054643) (lf 16107044894)) (node (lf 1368227) (lf 1728595) (lf 3350935) (lf 15704342592)) (node (lf 15906218155) (lf 123709890977949) (lf 3342663) (lf 138554572243056)))) (node (node (node (lf 10134610055) (lf 62126769446957) (lf 6510321753) (lf 3375457)) (node (lf 1812127763) (lf 35738222026797) (lf 130307900334251) (lf 10200924184)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 139104933028021) (lf 15436374118)) (node (lf 10847144904496058220550) (lf 7852433429) (lf 3440927) (lf 131955220676686))) (node (node (lf 2885804043) (lf 1089970077883973778) (lf 1876069) (lf 3506539)) (node (lf 86321931657363) (lf 138551150149804) (lf 110016824881924623227781164) (lf 10940022812)) (node (lf 1288046537603203086) (lf 630797) (lf 13872496542763149099064) (lf 827438)) (node (lf 12416589993) (lf 66526963769369) (lf 3457327) (lf 128657893703776))) (node (node (lf 95117487743115) (lf 16443187381) (lf 128108608413863) (lf 3309943)) (node (lf 31337759301653) (lf 1876181) (lf 16175169768) (lf 1335326)) (node (lf 53330676293657) (lf 6510207053) (lf 139104597410012) (lf 15704342586)) (node (lf 1417261) (lf 68725987057755) (lf 3408193) (lf 16913309820))) (node (node (lf 113809185431687) (lf 66524816023593) (lf 132506789404841) (lf 9664053264)) (node (lf 32437673631771) (lf 729161) (lf 134156727894194) (lf 376867)) (node (lf 434211) (lf 16309199059) (lf 3383707) (lf 16912449600)) (node (lf 12684992653) (lf 121510733389981) (lf 3342667) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12f23ffc387075d 0x88c39a4801888a 0x86c3414803843a 0x1e8a401c8030cfe) (w 0x201e3e2880586ca 0x19dc2cd48098fea 0x4e4406c5dd1017 0x20460288358901f)) (q (w 0x1ac20fac1f5069d 0x19dc2ee4813877e 0x205e40682c6902b 0x1fd43e083bf0d69) (w 0x206e08781389033 0x179a40ec0510101 0x204c3de45e78afa 0x15ec2f248138fce))) (q (q (w 0x198a40fc5a30592 0x7c1ad46638cca 0x208e08787569043 0x16ea412c43708c5) (w 0x43c3ae48278cee 0x202c30f48298f5a 0x173e33b85ce9057 0xdcc345482d8c3e)) (q (w 0xdcc33e482f8fc6 0x18742d748318dee 0xb4c419c1850be6 0x16ee40a85ba906b) (w 0xd5241bc327079d 0xbc41aa4839875a 0x20f633b86489077 0xd6241fc05306b5)))) (q (q (q (w 0xca41ea8841809e 0x211618e83589087 0xd6a2d2c57d0b49 0x196c321484780fe) (w 0x212e25e85ab1093 0xb4c25e88490bdd 0x21261b98692897b 0x13e4250484d8f8a)) (q (w 0x21464138648909f 0xb22010c02106b5 0x193c2d048538436 0xa8436a48558b7e) (w 0xb1415086ca90af 0x216e087813a90b3 0x754105485d82a6 0x218637086e310bf))) (q (q (w 0x218e0a9814f0d11 0x14b43d984370f59 0x199c2e248658a56 0x17160c282370b4e) (w 0x14a2433c2a30585 0x215409d486984be 0x7cc0fb856090d7 0x21be2e785dc90db)) (q (w 0x54c15182c50526 0x1dbc1fa877e90e3 0x130426f48738eda 0x21de26084a490eb) (w 0x21e6163880d0279 0x21ee336866f0c41 0x189243ec57f0cd5 0x21fe2f286258c4e))))) (q (q (q (q (w 0x166a302c64f0c09 0x19bc2ef459b90fa 0x454009487d8cda 0x19dc30948818226) (w 0x1752442c61f1107 0x19bc2e848878af6 0x1862445c59d1113 0x22043aa4887910e)) (q (w 0x1c4c00948818e0a 0x2236441866a8e27 0x4a447c7310025 0x1c5c00947098e12) (w 0x1c1638280128e2f 0x2246203840305c1 0x224e1fe831b07a9 0x8342dfc5790b7d))) (q (q (w 0xaf42b048958bc6 0x64c0ca844d089e 0x46c0068118912f 0xb8438d80128233) (w 0x1c6e11882948237 0xb822e1c57d0b85 0x19bc336489987fa 0x15ee2bd85a28cdb)) (q (w 0x6142e686690b51 0x226e2f582d28b47 0x1cc63ef8731032d 0x15de0c285770b61) (w 0x936169824d1065 0x13fa2d8c5110a8d 0xd72419c449089e 0x21fc163435d875a)))) (q (q (q (w 0x227e1c483b0913b 0x1dea450c4cd09bd 0x612451c77d0a56 0x144427f484b9096) (w 0x229e21b84a2914b 0x180244ac895058d 0x22a630f86018cee 0x109a455c66f0c29)) (q (w 0x152c24288ad9122 0x22c6178835a915f 0x150a459c2e906b5 0x18142d048b58a22) (w 0x22e626684e2916f 0xd6c1aa80530101 0x22f618f83589177 0x1b6a45fc329079d))) (q (q (w 0x1b42460c2a30542 0x1d8a461c75d0542 0x1d32462c6d70542 0x4f2463c6c1056a) (w 0x168c14148c9903e 0x4a465c7d90b47 0x1c3c00948cd8e02 0x112422784fc8e1f)) (q (w 0x83442a813c919f 0x234e1c083b091a3 0x13920d3c177034d 0x1b4246ac1b7037a) (w 0x235e3ae86f301fe 0x2366225844f0a89 0x1e9a46dc5790c99 0x237636687c707ca)))))) (q (q (q (q (q (w 0x237e0f982010949 0xa5a33bc6770c71 0xb22470c2ab03aa 0x214426e48e38432) (w 0x137441e863890a3 0x12a42714639892e 0x239625484e0907b 0x8a2473c2f306b5)) (q (w 0xdcc34348e9837e 0x23b643e82c491d7 0x135a477c1c70615 0x199c2b448f1889a) (w 0x61400285a711e7 0x23de10884e291eb 0xb1a47cc1d5041d 0x1247dc20b0b76))) (q (q (w 0x16f22b4c56b0ad2 0x17462e8856b8cde 0xa5a47ec86f0589 0x7543a5486f90de) (w 0x15f42eb48ff8eca 0x175e25485548afb 0x10ee0be84490875 0x129a480c5cf0cd5)) (q (w 0xd62481c05500ae 0x14c2534905864e 0xdcc3cf490780a2 0x242e26084a29213) (w 0x15e632685790bc5 0x157a326c29b0ac5 0xfe444c490d8982 0xd52487c3cf1133)))) (q (q (q (w 0x193c31e491185d2 0x157a48ac5d31227 0x126248bc56504c2 0x245414b491983aa) (w 0x19bc31d49158932 0x247623e84de9237 0x13922b5c56b0c75 0x199c305463b8422)) (q (w 0x199c2fc460b8bd6 0xb4c18a85eb0bf3 0x24861fa8426923f 0x158a491c32707ad) (w 0x86434749258a3a 0x1552493c21b0e8e 0xd543b549298956 0x24b617483b29257))) (q (q (w 0xb84497c3a1084d 0x24ce1c383d69263 0xb82428c8510419 0xfcc170493585d2) (w 0x24e61f883ce926f 0x123249dc2ab0d89 0x24f626f84e30386 0xed249fc1f90579)) (q (w 0xd141e9494185e6 0x25160ea874e9287 0x149a4a3c3a105c1 0x25262a1854b04be) (w 0x8b249bc3f1126d 0x152a116c22f0316 0x71c245422f88da 0xd5a4a5c5430a8e))))) (q (q (q (q (w 0x1a74009494d803e 0x15fc33585548d3b 0x1447985ea8aff 0x84427345eb85a6) (w 0x10e6224843891e7 0x105a44ec89d0849 0xec220ac41505b6 0xe9c27e4417870e)) (q (w 0x25461c183d3129f 0x151a244c4890a85 0x4a0e3c543038e 0x10924a9c0d901b6) (w 0xf6409c882b9056 0xe1c49983cf01f2 0x250e4a183d692ab 0x13f24abc66f0b39))) (q (q (w 0x222c14b4959886e 0xf3c02b833292b7 0xad4162433387a6 0x135e1a484d692bb) (w 0x15fe1e2857f0c25 0x12524afc3ad0755 0xc1c01b49618956 0x25960e28963803a)) (q (w 0x18524b3c47b09c9 0xf2440d861592ae 0x4041e44957821e 0x7f426b49698626) (w 0x185a26bc4e509be 0x4e231ec63d0c9e 0x1174281464f81fe 0xdf419845038a86)))) (q (q (q (w 0x6c01b496b85c2 0xed24b6c099012a 0xf7c1e4496f85e2 0x210602b884092e3) (w 0x22161e388850849 0xc5c2ba85db0bfd 0x131c25045ff800a 0x19fa4bac31d12e7)) (q (w 0x88426e497786e6 0xd9439e447588ea 0x25ee1b3867e92f3 0x11924bec3650e8d) (w 0x69a4bfc1a308fe 0x17d41694981836e 0x260e078869e8beb 0x14044c2c26f0761))) (q (q (w 0x1d0a4c4c513130f 0x26363a5898b8a5a 0x26324c7c0d70d3d 0x21f42aa49919312) (w 0xa8c0af82c51327 0x265e03e8358932b 0x1cd44ccc2a30e65 0x26760b4842e9337)) (q (w 0x109a4cfc2f9075d 0xcac00949a1874e 0xebc1d882f9015e 0x26961b287389347) (w 0xec24d3c2ab0d81 0x8c1aa49a981b6 0xbcc4a649ab86b2 0xaac14a494d9282))))))) (q (q (q (q (q (q (w 0x10dc4c28504935b 0x26a44cf49919322 0x4c03e8976933f 0x1c041ac89ab12ef) (w 0x26c60a98734935f 0x26d621289b38dc2 0x26941d880d9135d 0xb842618747068e)) (q (w 0x109a4d7c7411322 0x26e617089b78692 0x26bc39e87411322 0x120c0d184649323) (w 0x26ac1c58976935f 0x26944c8870106b2 0xb824bbc7470e7a 0x25dc26189bb86fe))) (q (q (w 0x26ea4bbc9910e82 0x26443a08977068e 0x25dc1bf89b892ef 0x19fa4bbc7411322) (w 0xc342bf499186d2 0x26ee3a089309373 0x1cd408781531109 0x13fa4dec7330dc2)) (q (w 0x8ec27f49bf84ca 0xb4a4e1c5151383 0xdac16945ef8bde 0x150a4e2c6470be2) (w 0x8423549c788f6 0x43c370402185ea 0x2726288855e85eb 0xec24e5c8110949)))) (q (q (q (w 0xc3425249cd81b2 0x26943a349cf839a 0x27464ae8734934b 0xd64252805112a5) (w 0x1c041d8899f063a 0x254e3a082e112ee 0x1ccc4e9c10f0531 0x275e283855293ab)) (q (w 0x276628a823b0a01 0xf224bcc9790e8d 0x17cc16949db821e 0x141412c85288be7) (w 0x57c39a49dd89fa 0x25ee112897a93bf 0x138a4f0c10f0e65 0x182c16949e383e2))) (q (q (w 0x268c4e580128c17 0xec44d4899f015e 0x189c30c49a38e02 0x14044bb89a293cb) (w 0x12924a9c9530a26 0x205430949a393c6 0x263240ac2c50c27 0x7344ea495392a6)) (q (w 0x1cca4eac6e10462 0x30c1d549e7820a 0x1094416829493d3 0xcc2416c153021e) (w 0x27ae25184a100b2 0x263a4e5c32b1395 0x1d324c7c7350502 0x27b61ec83df0abe))))) (q (q (q (q (w 0x7724f7c8910abd 0x268427e49f183e6 0x27d61a2842693e7 0x12843a089f305c2) (w 0x27ce4bb8953086e 0x254405989a90025 0x16419885050e02 0xbd44b849f785b6)) (q (w 0x1ccc2ea86270c32 0xbc41d742f593aa 0xc9c17a873a8c33 0x229c28b874d13ee) (w 0x128418684fd0a0a 0x1cf44a98977086e 0x24042a949d593e6 0x159417a874c93ef))) (q (q (w 0xb8419083450e76 0x1d044f9873d13aa 0x128402c89f1061a 0x254c45384370a0a) (w 0x137a17ac70112ee 0x1b409d470188f6 0x229e4dd82f480db 0x8fa21cc17d0871)) (q (w 0x113c292423f82f6 0x149e22785268a4b 0x77221ec17d0879 0x113c43441dd82f2) (w 0x14a6227852890d3 0x122a26ac44d09a9 0x112c247448b8896 0x136622684d8891f)))) (q (q (q (w 0x762246c44b0919 0x110c23b41d982e2 0xb9e16582e688ef 0xc5a18cc2cd0631) (w 0xb3418a4317859a 0x11e62218478862b 0x8da287c4470a1d 0x111425f423782e6)) (q (w 0x12ee22284ba897f 0x67a1bdc2cf06f5 0x5d421a419f82de 0x254e06988d2886b) (w 0x232a2e2c1730b89 0x101421348cb8e56 0x17fe16685fe9377 0x12457c8d9115d))) (q (q (w 0x15d400245738ae6 0x15b62b680048aeb 0x122b7c56f0009 0x169c0c240058ae2) (w 0x169e2d481848ae3 0x6122d4c5ab0309 0x16bc0c245ab8b5a 0x16b62f682d2830b)) (q (w 0x14c2169c5f105a5 0x196429845af8cba 0x17c632f85308bdb 0x1652298c6610a61) (w 0x19942c545958cde 0x165e31385968b17 0x16622c6c5e90b19 0x199c31545998bd2)))))) (q (q (q (q (q (w 0x160e33385828bd3 0x16ca2c2c6670b09 0x19a431645b38cce 0x15b6334856c8c4f) (w 0x16b22d3c6690b4d 0x196c2b745ad8cd2 0x16a632d85a88adf 0x122f7c65b0bdd)) (q (w 0x191c2d540058c8e 0xb4e32382d28b57 0x17f22c0c61d0b01 0x187430645fd8c3a) (w 0x15ce30e85728c1b 0x172a2f9c61d0be5 0x176c2ba45cb8bb6 0x5de0bb80128aeb))) (q (q (w 0x4a0c4c1890025 0x5e4009417d82fa 0x5ee0bd801282f3 0x4a0c3c1870025) (w 0x1c6400945db8e16 0x18ae36f80128c3b 0x4a316c71f0025 0x1c9400946478e52)) (q (w 0x196e35f80128cb3 0x4a32ec72d0025 0x2c0cb40138e42 0x3e00781968017) (w 0x10d2008c011032d 0x10f20cbc44105a2 0xdf449c44358892 0x151c13b89d0887b)))) (q (q (q (w 0x186c2f3852d0e96 0x10bc4f38141078e 0x109c1ec84090d82 0x1d044f7874d0cbf) (w 0x229c3a1837712ee 0x27d4250466185ea 0xbd4453897709f2 0xd6402888cc8ccb)) (q (w 0x1cec33286608ccf 0x1540fa81dc8cc3 0xc8425283f307aa 0x7d645389770cc2) (w 0x198617b81a508d5 0x1d0417a89f51261 0x7d44bb84370942 0x62c24684e483eb))) (q (q (w 0x26b2246c8f103fa 0x10e427e4665820a 0xb844d0866983ea 0x1d04170892f0e82) (w 0x3c005817a8cdf 0x1b7e15082c48d7f 0x10241e381050d81 0xddc32f470b87b2)) (q (w 0x1d0421388910e9a 0x1cec334866f0e86 0x19a61a484e28cbf 0x1cca38cc4cd1279) (w 0x1cec33a857d0cca 0x141411885110e9a 0x7d432f898d0872 0x1c8615a87348e3f))))) (q (q (q (q (w 0x1024360871f0aa6 0x14443a6850707b2 0x109c337865f131a 0x10244d385528e3f) (w 0x179c163472587b2 0x19ac441870a8e53 0xddc39d87330e4a 0xa4424c470b8e9a)) (q (w 0x144438584268e4b 0x1c7c283866f131a 0x185409d465f8cbe 0x1c7e15182948e17) (w 0x19bc396c3f3084d 0x3fc14a465f8cbe 0x253a453c2a10cdf 0xe8c28248d98742))) (q (q (w 0x22dc09d492f89fe 0x14c19a493186a6 0x24e61ad8355066b 0x109c1d083a7130d) (w 0x23c24a7c74105c2 0x23c626f84e503fa 0x261e2b1820109a9 0xd624c6c2b30aed)) (q (w 0x22341e449a1861a 0xaac1f281050aaa 0xa8c14082c4934f 0x27461f28968935b) (w 0x220c33587210aa9 0xf6425586e112d2 0x186a390c4090d82 0x1cd41e488c70e52)))) (q (q (q (w 0x1d1c271821113ce 0xd2420486c10e42 0x504189854d07b2 0x2642394c427085e) (w 0x1ca44a7499182ce 0x140a0fac1f50e8a 0x20ea281c54704ca 0x25ba394c427068a)) (q (w 0x264c16349d586ee 0x7d4394873893df 0x14020fac94f0cbe 0x10cc282465f8a52) (w 0x27c60b3842c8e53 0x166e2aa859b0275 0xc34189883b0e71 0xdec2ba860e93e7))) (q (q (w 0x4400588cc8c1f 0xddc28049f9801e 0x109a4fec23113f7 0x253c0fa874d080e) (w 0x8c41bb872883eb 0x27fe23d84d68e53 0x1394254821113dd 0x8a24f7c47b09be)) (q (w 0x138c2b2847f03f2 0x2332500c4cd09be 0x1cea501c0d901b6 0x7d64a781f50e5a) (w 0x154a4a7c2f70769 0x12a42a74a058cda 0x179c1624a078cd6 0x282e44683c69413)))))))) (q (q (q (q (q (q (q (w 0x1d24506c52b0e95 0x15fa508c1f5141f 0xec22bfc4ab0626 0xe842a38a1384d6) (w 0x28443a082e1074e 0x285630a83c69423 0x20f6108883d0aa9 0x414505ca0b0aa5)) (q (w 0x18141a94a178556 0x199427783c69433 0x20341624a1b8aa6 0x28465088426943b) (w 0x136250fc1390dc1 0x288e2538a2183ee 0x9dc4c782811305 0x32c1d949838e6a))) (q (q (w 0x12ec2f98644944b 0x2332514c1ef144f 0x15c4664a2b80a6 0x26a41e783d3015a) (w 0xf9450b4a2d8762 0x12dc25a8834942f 0x28be3368550896b 0x13d427589f70cc9)) (q (w 0x261c2af44eb87ca 0x3e41e949878a3a 0xc3407c83d49463 0x28d628e855e9467) (w 0x286a51bc3770761 0xf1a50dc3e5020a 0x159251cc10107ca 0x9842924a3b84c2)))) (q (q (q (w 0x1282292c55f0aca 0x10dc49e4a3d868a 0x12540f384be947f 0x27e63a089f8897f) (w 0xaec4fc847f09bd 0x13344f685650a32 0x29061f086c107b2 0x19040af82811411)) (q (w 0x30c24a87350d3e 0xeac254829b0866 0xdfc4f6856309fa 0x1b0452082e10a2e) (w 0xeae3a083d907c2 0x1cd4521c1591139 0xa6c27186c10422 0x13342af8561081e))) (q (q (w 0x11fc0fc89f8948b 0x27e2523c4df09c6 0x137c271847f12f6 0x25ee2668a450a32) (w 0xdea524ca470ac1 0xd8c1af860b8c16 0x27941e283c9014e 0x292425484950c7e)) (q (w 0x13f428084330476 0xb841c8851706fe 0x14b43a183ab12f6 0x1cdc39f87410626) (w 0x1464523497b8e92 0xd1449e890d0aca 0xdfc1708a3f0942 0x25ec3a2897705ea))))) (q (q (q (q (w 0x25ee3a4874b0e82 0x269251fc3130789 0x1d3439d873912f6 0xb824bdc73d141a) (w 0x15944d2c40d081e 0x260c1318560948f 0x1cd416382c90536 0x844113822513f2)) (q (w 0x260e1b384e30cfe 0x29261e489e10dc1 0xddc250830d0789 0x2922525c2f5086e) (w 0x292652587450626 0x18fc4f289e10791 0x13f421986e1092a 0xb84189851706fe))) (q (q (w 0x12a44bb84cd0e8a 0x26cc4c149e18e82 0x1d0c524861b0bce 0xd943a389e10a5a) (w 0x1d243a5873b0e72 0x27a24c1c74d141a 0x260a4f0c51706fe 0x25ee39e897b083e)) (q (w 0xb124c1c3771379 0x2c41c749e982be 0xbb4525c3b3075e 0x293e32184ba949b) (w 0x2946176847d08c5 0x2942529c2ed08c5 0xc1426f4a55886e 0x296652a897694af)))) (q (q (q (w 0xb8452dc37f0761 0x297606b8741099a 0x65c1bd860d0c5d 0x25c41e28495014e) (w 0x153c33588830cee 0x183617683b286f7 0xc4c1bd874d14ba 0x1d242548a590e8a)) (q (w 0x23321bdc0d70e86 0xbd4192838b0cc2 0x10dc52a84a113d6 0x844164873494bb) (w 0x108c30d84e30bce 0x1d0c29e87491492 0x25f4296853706f6 0x1d2c1db83bf0d3e))) (q (q (w 0x1d0c1bd891d141a 0x28341db852d0a6e 0x25f43a583bf0d3e 0x153c266874c86f7) (w 0x1d041c8839505c2 0x10dc4ee4a498952 0x297652c8a5c94bf 0x19dc24a843313b9)) (q (w 0x2924170866b099a 0x29c1bb860b0722 0x1cfc3a083c9078a 0x292625487490e6e) (w 0x25ec2f9850b0a9d 0x10940cb81410c5e 0x244c310866b092a 0x292430b88ab1106)))))) (q (q (q (q (q (w 0x10743a587370e7e 0x1d243a18a5d0e8a 0x26d24bdc4a90786 0x10cc24a863f0c4a) (w 0xd8c1af897b14a2 0x1d14189837b0952 0x1d2c296874314ba 0x28343a483650e8e)) (q (w 0xeba31fc3510786 0x263c11d827508be 0x89429f89f904ee 0x137c271846d08fe) (w 0x188c331897b8e96 0xddc3058395136a 0x1cfc1e483c5014e 0x29743a283130e6e))) (q (q (w 0x220c1a883c30e92 0x19fc4d984250c3e 0x18fc1b1835f06ce 0xd943a3852d0e86) (w 0x29e506874b06f6 0x13f21bdc4370941 0x29441d5463f86fe 0x1d1418984950866)) (q (w 0xf7c3a684a914b2 0x29660d184689493 0x145c31f4a6185da 0x58c01880f48c7f) (w 0x1cd44c782810d3e 0x84439a82c904ee 0x19fc1d5847d09ca 0xf8436083670842)))) (q (q (q (w 0x1d1418983df0e9a 0x179c1a883c314ba 0x14b43a18a490c82 0x1d2c5068749014e) (w 0x108606b83b28757 0x29824c7c2ed08d1 0x145c4fc82e108fe 0x15944f682bb0572)) (q (w 0xf643a08a410756 0xf7c3a683e10d82 0x1d0c5068749014e 0x29e4be874b0a5a) (w 0xeae08a832d07a9 0xbd24f6c1131199 0x1282520c38714aa 0x253a524c4c30642))) (q (q (w 0xe1c516494f81b6 0x1d2c2958749145b 0x2976053873b07b2 0x106a31bc5770c6d) (w 0x137a530c933022a 0xbb41d74a638ab2 0x154c43d842494cb 0x1ccc37082a302a6)) (q (w 0x21fc212487b8e6a 0xa8c0a98a67858a 0x14e439987350dc2 0x21ee3a58a5d10f6) (w 0x11a24bdc4cd12f5 0xbb423e83b104e6 0x2804283897a94d3 0x29a444c8333148a))))) (q (q (q (q (w 0x54c21286230cc6 0x1d0452087350dc2 0x299417a4623870e 0x1d34311897c92f7) (w 0x14ac3a1874910f6 0x1cec3a583510a5a 0x2982311ca5d014e 0xbd419682d505ae)) (q (w 0x7cc0ee487b870e 0x290608a89329403 0x14ac3a480d7082d 0x1cec31183bf0d3e) (w 0x72a053c74b014e 0xc1423241cb805e 0xa84521462388d6 0x291613085289487))) (q (q (w 0x10dc1bd834513d5 0x298617b83b294bb 0x29ae2608a57075d 0x29b64f584f90ac1) (w 0x219e110827f10cd 0x12d413f82210585 0x15542a9850d0a16 0x293616b8a4c896b)) (q (w 0x29be05384270e79 0x29c6053842f0e79 0xe1c1d782ed1315 0x29544c54a738e96) (w 0xb5423e88f094eb 0x1d2c53a898b14ef 0x29c39e8a0f03ea 0x29cc4c8841894eb)))) (q (q (q (w 0x29bc5388a750e8e 0x283c0fa82d505ae 0x14924c8c0a70e7a 0x11f421d4a73899a) (w 0x29d6260887513d6 0x1b840808a150271 0xebc1d983770196 0x1d2c296874305da)) (q (w 0xf640a08a0f03ea 0x1cec20586c114e2 0x29c39e8a6f07ea 0x15dc32b40a79322) (w 0x33c03988f49323 0x7a41568221019a 0xb1416481390276 0x2392039c5e70b4a))) (q (q (w 0xfec17042ad8422 0xd2451048e587fe 0x762507c4a1094e 0x1d0a0ecc5a90b72) (w 0x130438045b98a5e 0x2886053897d142b 0x16e2537c2ef0765 0x1d1a538c7491442)) (q (w 0x29e63a0836513fe 0x11ec4e383a31291 0x127624e84de94f7 0x29f623282690a95) (w 0x29f453d849d079d 0x137a24ec74108f6 0x12740534a7b8986 0x1214170449d92fa))))))) (q (q (q (q (q (q (w 0x14bc24e874294ff 0x127639d873d0e92 0x294a540c48108c5 0x36c5304a538902) (w 0x2a0e1d3894894c3 0x2522542c47b138e 0x1d0a543c2d7090a 0x29c3a0852f150a)) (q (w 0x12044a44a898e92 0x1cf4544897c9517 0x237c2b2449d893a 0x9ac1d94a898992) (w 0x1274538873c951b 0x29c615182c4893b 0xb1a547c11307a5 0x11ec53e4a918546))) (q (q (w 0xecc13684669527 0x1d0c549897888cf 0x127421a87490a5e 0xa1c2a2449d814e) (w 0x119c2a549798a3e 0xc844b9446785da 0x2a56213849c92e7 0x2a2c3a1852f0e91)) (q (w 0x2a541f883f31422 0x1d04053849d0e76 0x127639d849d1242 0x27e454ac1bf09c9) (w 0x25f254bc4df098a 0x1ccc39a82a313de 0x1b8429787431362 0x1d341ef8749014e)))) (q (q (q (w 0x151a4d8c73d093a 0x2a6e2908a99850e 0x159254ec9af13f1 0x2a862648a9f8576) (w 0x28864d88a210e79 0x120c551c28b0a95 0x13840df854a954b 0x3d2553c4c1090e)) (q (w 0x147c4fc4aa9805e 0xd14271890d03e2 0x2a9c25089eb0946 0x288421d897d0982) (w 0x29c1a8873d1362 0x109a510c49d0786 0xb6c5084aab87b2 0x10ec2504aad85ae))) (q (q (w 0x109c23d84c3068a 0x1282557c3051422 0x28444db89f508ba 0x12741e18a4b060a) (w 0x29c55687411292 0x6342934ab19442 0x2ac4559c94b0916 0x25245258305155e)) (q (w 0x29c24e83c30e82 0x22b2557ca21155a 0x14bc3a188ad949a 0x1d243a08a21155e) (w 0x25f2510c49d0786 0x2abe297874308f6 0x27e2558c4df12f9 0x1d2255ac2b90576))))) (q (q (q (q (w 0x2abe053873d155e 0x2ac44be84cf1539 0x147c39e8a21086a 0x26c40538aaf0a86) (w 0x109a4d8c7490b72 0x284423d87470e42 0x1d143a08a8b1292 0x2ab4053849d1442)) (q (w 0x1d242dc874d1362 0xf0c3a088ac8e43 0x16e439089b1093a 0x32c50f449d8e92) (w 0x1c86151889c8b73 0xbd44d8c305075d 0x288628a8a98943f 0xd9c27182250cfd))) (q (q (w 0x1d1c24389f91517 0x25f254eca2106ca 0x127454e8977090a 0x23b42a9497d814e) (w 0x1a7c0af899911db 0x141c13b828d0e6a 0x25f44ccc5430a96 0x25f63a680a707be)) (q (w 0xec2557c387143d 0x28b41c3887b1406 0x2ade1c685049563 0x1cea53ec43714f9) (w 0x127439e897d1562 0x27e42648a9c92fb 0x1cf40e385431442 0x29c24e897d0a22)))) (q (q (q (w 0x2a2e2688a8a92fb 0x1ccc0af82a31029 0x139a40ac735078a 0xa8c4f744e7844a) (w 0x158c55a86c0953b 0x137a55ac3d907c2 0x8042b14ab9899e 0xddc40a869e9577)) (q (w 0x151c27e8277051a 0x20561ef80a7093a 0x20542898a8b05c1 0x121421c8a2113f2) (w 0xd943a3847b090e 0xc4c053849d0e82 0xab424a48158e8a 0xf7c4cc80a6855b))) (q (q (w 0x282240ac74d102a 0x158430d89df0536 0x13341e2869f0e6a 0x13f41708377051a) (w 0x11ec24284390c7e 0xc4c3a083650e8e 0x151c13b85430e8a 0x29c24e88150a22)) (q (w 0x205428881c7156a 0x25f439e80a7093a 0xd241a383ce902b 0xc1453c899e9333) (w 0x14124fcc3af06a2 0x27fc21c8a7984ce 0x27e41b287470a96 0x1d0451683870762)))))) (q (q (q (q (q (w 0x22624fcc0a7093a 0x1d0451683871362 0x1cec4fc85110a86 0x29c24e897d102a) (w 0x145454b48158e7a 0x15824bec5430a96 0x59c20c49b1899e 0x1cea4fcc427085e)) (q (w 0x27e433f4a8b8ffe 0xb5455683c306d2 0x2a2c24e881503ea 0x127440a81f5060a) (w 0x2a2e21b8a5293f3 0x59c39a88c711d9 0xda433f842f0282 0x9dc2a185070e9a))) (q (q (w 0x29c40a89f90a96 0x145454b88f0918f 0x1d1c24285430a96 0x12740fa82d5118e) (w 0x205455580a7102a 0xf1c039861a918f 0x1cfc39a86e10202 0x1d1c13b86ff0e6e)) (q (w 0x102c3608141090a 0x1a7c21383f50e76 0x10bc18283b301d6 0x231c28885470a86) (w 0x29c24e881503ea 0x14442a18a1f06ee 0x1ce46380a7093a 0x1cc075c439137d)))) (q (q (q (w 0x14442a184810a8e 0x127440a81f5118e 0x205421383d9014e 0x29e1558a1a80e7) (w 0x1276297883b0e85 0xd5237fc2f108c5 0x9b423584350656 0xecc1d18a030a8e)) (q (w 0x1d0c30c82f11496 0x77240ac7490a5e 0x20841d948c783ee 0x14744a549f985e6) (w 0xe8c1704a1b85ae 0x1fc03e88cc943f 0x226c2fc8316952f 0x121c23d81a6862f))) (q (q (w 0x1ce41e188148bf3 0xca41aa4abd80e6 0xbc45308389119a 0x1ce429787430c32) (w 0x2af439d874900e6 0x2afe146854a957b 0xb824c3c98705c1 0xd6a51ac899146a)) (q (w 0xbc441d89f91456 0x2b0647283d49457 0xbc451580b10765 0xba45254a2b8c32) (w 0x20442534ac385ae 0xd52563c32b158b 0xc9c41d4ac985d6 0x1d2455e8a0c9597))))) (q (q (q (q (w 0x2b1c4fc88cc941b 0x2b3616b8412957b 0x2b3e10f82210aed 0x28c568c2430b89) (w 0x206c41682c50442 0x1b84151889d043e 0x1cfc4de87330e6a 0x18a42d285e709d2)) (q (w 0x1d3439e8ab10e76 0x260c1d8482d941a 0x1cec4ef869f01ae 0x1d1c39e8ab1105a) (w 0xba417a482d941a 0x1cf441689b49563 0x19b44cd8554905b 0x1d143a684ab0c42))) (q (q (w 0x17cc32a850e9337 0x20b44cd89b48cab 0xdea416c7470e7a 0x18fc4bb82e1063a) (w 0x266e21b87411516 0x43c1bb85b90761 0x1b8439989b3137a 0x144455785428b73)) (q (w 0x26cc2dc873a9367 0x16e64da86290b4a 0xddc1c389bd0e75 0x1ce4515843909fa) (w 0x20b42dc851100e6 0x16e639e8a0d0e96 0xca437089df12a9 0x1ce406b8a030d3e)))) (q (q (q (w 0xe1c4b780cb00e6 0x27b420d482d8e76 0xf5c16a82d710f6 0xc9c17a8837129a) (w 0xe2c55e42f5870e 0x275241bc43712f6 0x27cc02983c51406 0x220c178883b06b6)) (q (w 0x26d403987390c3e 0x20dc3a2882d0e7a 0x1cc39c8a0d0e7a 0x1ce22dcc5b91316) (w 0x143a416c0731456 0xe6432a48379322 0xcac1ac425384a6 0x253654b88cd10f7))) (q (q (w 0x19fa4aac38b1399 0x25361b989f9129a 0x25ee1bf851309f9 0xd641ad831f1269) (w 0x27e433f88cd152e 0x153a4c8c74106e6 0x2642129c55504a6 0x25544a6843912f6)) (q (w 0xeba3a3c74b0e8e 0x20b43a3494d9562 0x283439e80730e72 0x26461828a8c8e8f) (w 0x150c2a387411296 0x99c1d9499b9336 0x26ce21c830509fe 0x1d0c4dac2f10841))))))))) (q (q (q (q (q (q (q (q (w 0x1ce41df869f0a5a 0x1d1c39e85b900e6 0x1d1e1a384de8b73 0x271c30c84f90dfd) (w 0x260c39d49bd88f6 0xbd639e82f5129a 0x260e170848511e1 0x1b840a8882b10b5)) (q (w 0x1cec034807d0cfe 0x210418f893306b2 0x25ec4c189f9119a 0x255439982f50872) (w 0x16e44de873d0e82 0xbd60398739141a 0x25dc25289f90ccd 0x29f2333c94d0716))) (q (q (w 0xcac333497788f6 0x27e44be88cd090a 0xa62333c94d0716 0x182c12980a90926) (w 0xf1c1e4839305fe 0x167444488ab0cda 0x1b840a8810f10b6 0x1cec034807d0cfe)) (q (w 0xc7c19b893306b2 0x233439989831082 0x1cfc3a0895512f6 0x26f421c84e90e6e) (w 0x1d343a586670e8a 0xbd4039873913f2 0x16e43a58a0d0e7a 0x1ce433380ea85eb)))) (q (q (q (w 0x14444e3854700e6 0x16e4506874b05ea 0x20ec19a835a81d7 0xba449c42f585e2) (w 0x262a2dcc2d5066b 0x1cc39c86679456 0x12361a3848c8cff 0x1cce17487ff1271)) (q (w 0x24f239fc74711e1 0x19fc075448d891a 0x19fe26084e281d7 0x13fa3a0c345128d) (w 0x11ec37f47458462 0xc5618a84948e8f 0x208617988211281 0x22fc1e98113119a))) (q (q (w 0xfbc36083d9070e 0x1cec50680730e72 0x1cf4075874d07be 0x23360d284688e9b) (w 0x1d2a4a0c38d151d 0x20563a4852b102a 0xbc41d980b10c31 0x1cc40a8738928f)) (q (w 0x253616d8a72902b 0x14024bdc2eb1501 0x71c55a497d8e36 0x1d0c296874b0a22) (w 0x3ac3a68a0d105a 0x28b239ec73b0e7a 0x1cf450680eb07b2 0x1cf60b3842e81d7))))) (q (q (q (q (w 0xe2c1d7474381d6 0x3aa416c2e90e9b 0x27e445d498b884e 0x262c2048a1105d2) (w 0x1d0c039873901d6 0x10641a2849c8e87 0x1ce455684270e86 0xa5a24ec0eb00e6)) (q (w 0xf341d7498b910e 0x1cc39c82e906aa 0x26f607583f31422 0x1276075849d084e) (w 0x1d0c5568419084d 0x12743a481f505aa 0x3ac21389bd01d6 0x1d0e17483ae893b))) (q (q (w 0x14444cd49bd870e 0x12740398739102a 0x266c333874a9337 0xb5419a80730e72) (w 0x1cc39c881503ea 0x1c2c370466781d6 0x1a40a089e70792 0xc141aa835b061a)) (q (w 0xf64217873b10ea 0x199c213840b0d82 0x1cc39c881503ea 0xb5419a849d01d6) (w 0x1cc39c881503ea 0x3ac24e892101d6 0x3ae1d382e080e7 0x5da0fac105078d)))) (q (q (q (w 0x1c82012c0250162 0xe6c126433587be 0x47c0d881eb067e 0xfbc44e41eb8242) (w 0x10dc253424d856a 0x127615585548737 0x14fa333c9931521 0xa04533447788ee)) (q (w 0x16ec10546c1877e 0x41c08585748e43 0x9ec15782c48e73 0xb1412785528e77) (w 0x8542b84815855e 0x21bc54849938426 0x4342b9499b8546 0x101417041098212))) (q (q (w 0x2736213810d8812 0xb124eac3e11485 0x24924efc29d04f2 0x8540c24925881a) (w 0x7242a549e78426 0x17124b1c96312ca 0x2d41e749ed8152 0xae42b149f387aa)) (q (w 0x4cc05581369407 0x724184896c8157 0x7f42b24a0d8132 0x10dc5114a1183f2) (w 0x40409d4a2386f6 0x28b604083589457 0xaac47089011251 0xbce17988469487)))))) (q (q (q (q (q (w 0x150a423c89907a5 0x2acc4a44a739506 0xebc01283b29293 0x29f643782c6804b) (w 0x1a22540c0af02f5 0xe1c2824a8386d2 0x2a3e0f188f4951b 0x2a5e1508157058d)) (q (w 0x1282556c8bd05c1 0x1262463c4a7118e 0xbc4235456b8ad6 0xd761ae83d6955f) (w 0x23d2558c2ed05c1 0x104a47ac19d0336 0x2ace2b185610692 0x8221aec32906b9))) (q (q (w 0x1bfc3e54ab58b86 0x82255ec4490896 0xba455645bb8b76 0x2b4e18283b2955b) (w 0xd6a56ac2191521 0x1192478c8f1060a 0x2ec08f4ad788f6 0x121426f40bb8206)) (q (w 0x128c1a384a68207 0x2b6e1b4868095b3 0xd943b54add8ea6 0x19f2570c76f15bf) (w 0x1a12571c06f00f2 0x2b8e57186e900d6 0x1de2572c3650edd 0x86c4644ae786ca)))) (q (q (q (w 0x2b86570877895d3 0x1dbc37281510d05 0x2bb61b286ec95d7 0xd943cc4aef8dd2) (w 0x1ef41b287e295e3 0x1ba407f86c895e7 0x3fc36a4af58ea6 0x109257bc7610dee)) (q (w 0x13142514af987de 0x2bbe57786f695f7 0x109c21781230831 0x2bf61b286e88247) (w 0x2bfe3b580790dc9 0x1f5c007800b0c8d 0x3c00587049603 0x2bb437b4b038eb6))) (q (q (w 0x2c1e1b38680960b 0x1d4a581c0111605 0x3c3154b0986ca 0x1bc400886f10016) (w 0x2c361b4867c9617 0x2c00780110e11 0xd9c3414b0f8ee6 0x2c4e21b846a9623)) (q (w 0x1de258ac43708c9 0xb40774b1786e6 0x2aee55d855e805b 0x1a043ab83670ea5) (w 0x24261b389089633 0x2c6e1ef83e10db5 0x2c763b083730d01 0x1e4c58fc3650f61))))) (q (q (q (q (w 0x1b641df86969643 0x2b7656e87609647 0x2c963ab83e10d85 0x65a593c4c109c1) (w 0xec2318c5770c62 0x2b7c3bc4b298716 0x2cb61b2868e9657 0xf141718a190c2d)) (q (w 0xe061c082e09433 0x2c6c36583ef0f6d 0x2cbe1b387929637 0x1582424c8490fe9) (w 0x16cc3194b318a22 0x13561a484d48c67 0x27ea58bcb170d05 0x2a0c3e049fb8a0e))) (q (q (w 0x2cbc3d34a838f2a 0x2cb43424b2f8d0e 0x1062484ca831212 0x2372541c2d505ae) (w 0x12ac37a48dd9636 0x158426a85629637 0x2cb608a83d489ab 0x18aa599c141085d)) (q (w 0x109a59ac07d00fe 0x11bc26e4b3791b2 0x8941138b0a88df 0x2cee01880ee9673) (w 0x28ee2608a3b1219 0x45a59ec47b09c1 0x121c54a4b3f80ae 0x1ba41b3867c952b)))) (q (q (q (w 0x2d0e2438aa29683 0x2c2c54cc51f1531 0xc4c3754b459686 0x2d2618983c8968f) (w 0xe3c525800905f1 0x26fe21b89be8013 0x17240cf8181046d 0x5c05285730b6e)) (q (w 0x8241058293052e 0xb0c2ee88270b9e 0xf414b45b783aa 0xf641385cf0416) (w 0x75416185b70bba 0xf60ea803c8b6f 0x1baa5a5c1d5092d 0x25fc5854b4d87be))) (q (q (w 0xdec2538a2303ee 0x4d435e4b4f886e 0x13644d382030402 0x18aa5a8c6fd0952) (w 0x16411e8b5385ee 0xbdc1c5862a96ab 0x10dc02c8b550a0a 0x2d4c05783b096ab)) (q (w 0xb84497832d0706 0x1bc45aa8ad905da 0x2d443714b53886e 0x23642518b0b15f6) (w 0x10dc3788ad905c2 0x62c4bf84d896af 0x13f428d83a916ae 0xcc402b837f0c7e))))))) (q (q (q (q (q (q (w 0xbb41708b530dd6 0xc345aa84a315b2 0x62e17884370de2 0x18fc27e851b169d) (w 0xea621b82db06fe 0x130c37b89b715d9 0x1ba437883a905c2 0xbb40c5837b05e2)) (q (w 0x130c23e82e08317 0x123c16a8a228753 0x24bc28a85190752 0xdec585823b09fe) (w 0x6f4378805903b6 0x62c412843708d6 0x2d3e0d2862a95db 0x14125a9c46b047a))) (q (q (w 0x2bb45a98b558716 0x2bb45a7818b086e 0x2bb60c5843708d6 0x2c2c4e0c5191381) (w 0x209423581bd0992 0x10dc57684a30316 0x2b8c10e8850969f 0x241c19580930cfa)) (q (w 0x664412846d16a6 0x12a4253818b08d6 0x1b8421b8aed0946 0xb5c184852909fe) (w 0x209423581bd091e 0x7f40c886f70316 0x2d3c56c84d90406 0x1b8621b8aed0946)))) (q (q (q (w 0x1b8c5a9805716a1 0x13f41c183a50dd6 0xb8428988d9125e 0x209437886e10902) (w 0xc3456c84a30316 0x2d3c21b8aed094e 0x2c2c11d892e874b 0x1bc41d28afb0752)) (q (w 0x62c412846b037a 0x62e21b8aed0946 0x4721d2c48105c1 0x9cc1d943a980ae) (w 0x269415d856684e7 0x2de05b823e88d7 0x141212cc25909f6 0xc144cf44fb86ee))) (q (q (w 0xd9437b46e1875e 0x2bb61b386e890a3 0x2d3e497837f1309 0x1bcc5a8c18b0df1) (w 0x23c25a9c52d0a56 0x121c27248f185aa 0xebc182854a96af 0xd6183803496b3)) (q (w 0x218c33e81610dd9 0x2d6e29082e090c7 0xb825aec3f70859 0xaf42b245238a46) (w 0x2baa5afc34d00ca 0x4435f486390c6 0x2a1e16c8a868d7f 0x182a4eec8cf13b9))))) (q (q (q (q (w 0xb7c50d460b859e 0x195622386549437 0x93218bc2cd062d 0x64c235424d82b2) (w 0x23d60b788f488d7 0x212575c06716bd 0x2782003c083000e 0xaac2754083881a)) (q (w 0x13ae16a8a74810b 0x2baa360c15f0d81 0x1d6c58149e18696 0x24bc29484fe94eb) (w 0x2c0e15a88ec95d7 0xfd413b85070ece 0x109c2a5854307b2 0xc143ae852d0eca))) (q (q (w 0x464361814105da 0x10925afc74f02ce 0xd9c34a4b618c4a 0xc4c4d34b638f4a) (w 0x2d9622689ea934f 0x123a5b3c2f90765 0x1a4a247c4650c46 0x1640ee4b6986d2)) (q (w 0x11e25b5c4a30942 0x2b6426c46378c6e 0x4432e4b6d8946 0x2dbe3ed800b001e) (w 0x126a5b8c3130795 0xc9c4d54b738626 0x2dde26784e296eb 0x154a5bcc3a30761)))) (q (q (q (w 0x2df651c8b7b911a 0x1bb25bfc309006d 0x126a576c67d15da 0x440be463d8c7a) (w 0x2e06224800b001e 0x149a5c1c01102ed 0x16ac2ec4b858746 0x17661d389488b57)) (q (w 0x26a25c3c38709f9 0x3ec2ba4b89870e 0x33c2ba40fb81fa 0x275e4eb85469717) (w 0x1a625c6c3670dd9 0x27ec2a94b8f81ae 0x11fc27249fb878e 0x1be40c586f49723))) (q (q (w 0xa1c1458b809727 0x15402c8932972b 0x3c0058012972f 0x5e25ccc7cf0022) (w 0x1c3a5cdc0110016 0x1e64008800f0016 0x2e7e07f86ca973b 0x217a5d0c13b10b6)) (q (w 0x137a2b5c1d50ad6 0x1b4a5d1c44b089a 0xa4c14a81d501fe 0x2e965d0859d1112) (w 0x24522a2c5110a89 0xc4c3d3491583aa 0x43c5cf4ba78f2a 0x2ea61898956973f)))))) (q (q (q (q (q (w 0x3c008800b0e2d 0x41408786bc9757 0x82c42a885a975b 0x2eae3dd8baa975f) (w 0x3c008800b0c59 0x445804bb18f96 0x2ece0358bae9603 0x1ffa5dac1d502a2)) (q (w 0xca43704bb7860a 0x140422e80af02f6 0xe9c46c8b890ffe 0x105c4998bb705c2) (w 0x2be1c383d31286 0xec24a1c40b084d 0x86c1634bb99502 0xd361a684d89777))) (q (q (w 0x11e622a81af08f1 0x23225dec0790f29 0x195a5dfc21900d6 0x92411b850f0b96) (w 0x113c22585428b97 0x249c40187789783 0x2440e0822a9007 0x52c3794927812a)) (q (w 0xf945be4bc38d62 0x262c1e44b7d856a 0xa7413d85b69317 0x4ea5e2c52b0a5a) (w 0x2eca5e3c10f00d6 0xf9c2f94bb383aa 0x27a614089e89793 0x195a4c6c2af1319)))) (q (q (q (w 0xf9c2fa4657959e 0x195c2874acf87d6 0x141c3a2450f849e 0x1d161f58bc88caf) (w 0x1426284850d0c61 0x8241058017033d 0xf9c1b2891e8c63 0x24a41b783df07d6)) (q (w 0x247e16385df0cda 0x18c62b885b30c61 0x12f25e4c329132d 0xc9c4f943418682) (w 0xb9e2fb82e6897b 0x2d822fbca2f0bbd 0x154c47686730a7a 0x14e429b8a668ce7))) (q (q (w 0x28cc24d46738ce6 0x28be2e78677052e 0x293a533c10b0ad1 0x5942164a4f8b52) (w 0x2f2e18e84a496c3 0xc842524bcd8986 0x5044764bcf8986 0x2f4e17f860a97a3)) (q (w 0x282e1bb85071415 0x27ea5e9c39317a5 0x13924fdc66d1156 0xbfc2f54bd588fa) (w 0xec1cf809b002a 0x4e42128553067e 0x19ac090811f0276 0x173c2cb857b0c4a))))) (q (q (q (q (w 0x3fc1f782950baa 0x11fc593403b8556 0xcfe1cb860a8137 0x1b41cbc61512d1) (w 0x2d862058b608b2f 0x158a5ebc48509c9 0x1e447d4bd98a22 0xc9c56288c697b7)) (q (w 0x2f761a482e0958b 0xb82533c10714cd 0x8441064bdf899a 0x2f8e44c856297c3) (w 0x2f9603a80710ae5 0x10b25f3c5170ac5 0x21541054be98816 0xf7c08789fa97d7))) (q (q (w 0x2fbe3a289e697db 0x2fb6087871b17d9 0x16ba5f8c31313b5 0x7f42524bf385a6) (w 0x247c24c4bf583e2 0x19dc0ea84ab007a 0xa8c10d82c70bba 0x13942688a7e807b)) (q (w 0x754149491f89c6 0x60c1248a2714ff 0x154c19e83990caa 0xbfc2e7866d0aaa) (w 0xb1c19a85dd0bbe 0x2b425fbc3df0546 0x2fe614b8293014a 0x2525fdc0cb1035)))) (q (q (q (w 0x66413a4bfd80c6 0xa5c4e783c897ff 0xf642b149cf9106 0x14ee29d84dc9803) (w 0x1352117c22f09b9 0x9dc2a544d58a3e 0x247648e8a469807 0x291e14684810a95)) (q (w 0x1372602c3f7084d 0x1e442d45358a6a 0x183e051860e980f 0x246255bc23d156d) (w 0x13ac44849198626 0x114e22984dc89d7 0x75442f85d1052d 0xf7c4158bc68ba3))) (q (q (w 0x15bc2c781109057 0x4f442a820e8adf 0x30264fd859c8b1f 0x17d2605c21911f5) (w 0x16ac15b4c0d86da 0x16ae0258134856f 0x21e2607c3df0aa5 0xd943f54c1180d6)) (q (w 0x2d5e1138b569827 0x304260ac33705c1 0xd9c3484c118432 0x1d40844c178f42) (w 0x2ba603c8ae89833 0x4f260dc27d0309 0x3c5cd4c1d80f2 0x307e14785469737)))))))) (q (q (q (q (q (q (q (w 0x131c5e54c218a3e 0x31e06380f29797 0x161a079c57909b9 0x1fba2bcc0d10ada) (w 0x279a611c7f50982 0xdac2f54c258212 0x2c063eb8b00984f 0x30a610c806f11f5)) (q (w 0x25c2615c3650fe9 0x2d3437e4c2d8626 0x1b5415a87f6969b 0x30c6474854a985f) (w 0x17d21cbc3971455 0x28aa619c3ed07d2 0x20344ae4c358b4a 0x1e4c08286c8986f))) (q (q (w 0x30ee148820a9873 0xb1c103c207052d 0x152a61ec5e50baa 0xcf45144c3f88f6) (w 0x17d2514c54f0aa6 0x2ff2620c3db06de 0xdac44d4bfd844a 0x3116195805a9887)) (q (w 0x242623c0630265 0x151a624c05d00fa 0x1940974b5b96b6 0x311e15d8c469897) (w 0x2ae1a780ab0751 0x31361fd80c3025d 0x1c3a627c2191765 0x1fba628c1150226)))) (q (q (q (w 0x14ac3d04c5391fe 0x2aa61448aa898ab 0x2cc22c3c58701a1 0x2b3a62bc4c90576) (w 0x89c5c84c5986c6 0x317612089e698b7 0x21e2127c24f0aa1 0x2ac0994c5f8196)) (q (w 0x184e30983c48157 0x151a630c3650ec1 0x1fa2631c28f0a2a 0x12ac3cf4c6587be) (w 0x4432d4c678f3a 0x1d4a32dc00f0016 0x14b43794c6998c2 0x1962636c6fb18d7))) (q (q (w 0x31be007800b0022 0x1ea438887831069 0x1f443c6883498e3 0xf7c3d748358e46) (w 0x7fc0974c738fe2 0x7e45bb41ff857e 0x31de1b287a098eb 0x1b1263cc7010875)) (q (w 0x7544e94c7b8292 0x31f61f086c493a7 0x226a63fc28d187d 0x2b943bc45858b0a) (w 0x320e1f089689903 0x32160ea863d13b5 0x2e6a643c88d0a9d 0x186a644c1c303e2))))) (q (q (q (q (w 0x320c0a48c8b986a 0x1ba45e38684991b 0x1bec07f88e0991f 0x32463b287fd0db2) (w 0x1faa047c08f069d 0x2742649c76103aa 0x1e43714c8b9916 0x14bc3f04c958ea6)) (q (w 0x32662268b6a992f 0x20aa64dc3690d29 0x534351415182a2 0x57c34c482b82a6) (w 0x301c34c4c9d82a6 0x327e35386a90d42 0x44007800b0e25 0x31be3e98c6e9943))) (q (q (w 0xd9435383bf0f45 0x1eac6504ca39032 0x32961df87649943 0x329e35d83bf0ff9) (w 0x1b62652cca50d41 0xfbc3d24ca987de 0xfbc36a4cab8d92 0x32a43fe4cad8fee)) (q (w 0x32be10180929953 0x1092658c02901c9 0x1a1a651c41d1946 0x832037c79300de) (w 0x1ec4343806f043a 0x1e94633855480df 0x231e19388c6843b 0x2292659c8410cb9)))) (q (q (q (w 0x13045b54cb58d7e 0x4e403c8af496d7 0x11841da4cb7827a 0x1d9c08787b688c3) (w 0x32ee1a384e29973 0x1d9217ac2f51076 0x5f265ec75d0a5a 0x1f9265fc0d901b6)) (q (w 0x1fba660c52b0a5a 0x14bc3fc4c919922 0x331629586929987 0xca441d4cc78d22) (w 0x1ff401d86d89993 0x1d943c8872b0fb2 0x332e17883b28077 0x33363b381d50fe1))) (q (q (w 0x1f9a667c8050fe9 0x1fd2661ccc11986 0x31543d14cd18a56 0x334e29787e298ab) (w 0x33563cd852f0f41 0x2e0e007800b1705 0x1e464a810f0f25 0x289266bc13d0272)) (q (w 0x2c943aa4a2585da 0x336617183ae964b 0x1d5266dc3730d29 0x197266ec6c30202) (w 0x9c0d34cdf8226 0x33861b2879a804f 0x338e327881b0d95 0x70e0d181c308c9)))))) (q (q (q (q (q (w 0x82a232c179094d 0x1b3c32d486b90d6 0x339629687ca8cb7 0x1ed2673c9290f61) (w 0x1fba674c7ad0a5a 0x7245bf4ceb8a5a 0xd36101834c96ff 0x18da057c44b015d)) (q (w 0x111451344438886 0x5d60ba85088c6f 0x10ba284c445149d 0x11141a04a2782c6) (w 0x293e0a78c108683 0x2f125dfc14f177d 0x64c48f417f82fe 0x5d62238174923f))) (q (q (w 0x2e6a5e2c225123d 0x11ec31d41f783ee 0x1b6e08286da8c77 0x1b5c03581451455) (w 0x2e6e37c86910f66 0x1f12608c1cd052d 0x27f40fa403b8076 0x27f62e78883052a)) (q (w 0x19ba676c387079d 0x2994170466f8556 0x33be1bb899e94cb 0x67a5fdc5a517f5) (w 0x169c2e285b50002 0x11145a5400182e6 0x9140d580010882 0x274c14b820f03d2)))) (q (q (q (w 0x16fc000c1d510be 0x16742d088891236 0x218437a4173821e 0x110658487568357) (w 0x11163de852d0f89 0x21865d68b9f0dd5 0x2c263f080010f59 0x33c603c8173180d)) (q (w 0x227a5b6c17916d9 0x14b4316489f81b2 0x20ac64e86e499e7 0x24c02e816c993b) (w 0x5743414cf5812e 0xe1c08a83d282bb 0x9341ec87ad0da2 0xa8c10d86c1066a))) (q (q (w 0x1fa43ba87e30d62 0x32746798cbd0a5a 0x936661807312aa 0x934679c52d1025) (w 0xa8c3b1424d883a 0x33e6296877499ef 0x1fa419a84170f59 0x86c65e852d01ae)) (q (w 0x54c6354cfb99f2 0x31ae0398cf919f6 0x330a43dc07d10f5 0x2b02635c24d18d6) (w 0x14b43f14cfb822a 0x23b2635cc6b19fb 0x14dc15187ad07be 0x14de65e852d0a7a))))) (q (q (q (q (w 0x14dc67fc52d0fd1 0xec41c38cf90846 0x9346618c6b01ae 0xd7603e835c849b) (w 0x1a2c3798281177d 0xb82211c52d0d62 0xb1a29bc2e91126 0x203442945bb8b76)) (q (w 0x1ac43d682811036 0x224e65e852d18da 0x108c296835d19c1 0x32c0398cf91126) (w 0x15d4620442381ae 0xdac1df80cd084a 0x33c42985e50c4a 0x1ac437987ad0502))) (q (q (w 0x14b438e87890f92 0x224e01c80731126 0x249c01889a5188d 0x58c02e89278122) (w 0x1f2c4178c4180fa 0x1b441b2879b188f 0x2756039821b13aa 0x1f844f28c3d0ba1)) (q (w 0x311c43d83c71186 0x1e6c3ae841f105e 0x27541d8837706ca 0x1d7437987ad021e) (w 0x33e410d88930a5a 0x224e126842300e6 0xecc1be853719c1 0x224c29687cb0762)))) (q (q (q (w 0x249a211c24d0846 0x2b7c449c05d00fa 0x327437281490d8a 0x5043b983730d06) (w 0x1bc44498afc8293 0x54c64e88630d7a 0x50420e814902b2 0x5760ae86a28293)) (q (w 0x52612681490845 0x14b431689551981 0x31ec37241498292 0xd94420879a849b) (w 0xec2211c1490a5a 0x18b4449c0ad016a 0x52621181490a5a 0xf241e38395062d))) (q (q (w 0x5260a48cfc862f 0x108e0878a371109 0x100435888c30d81 0x105c1e980d707b2) (w 0x160c2b84927870e 0x87c14e801500f6 0x216c1b282230442 0x169416482c51036)) (q (w 0x43c1e3861b0bce 0x160e1bf850080f7 0x1af24eacc7d0ed9 0x936126815902a6) (w 0x2b7e3b581530dd1 0x1bca57ec40107a5 0x1daa623c77502a6 0x31ae3bb876d16e2))))))) (q (q (q (q (q (q (w 0x31ee38481530c55 0x1b0263ec0310121 0x21ec3494ce18542 0x1fbc1b287a306e6) (w 0x1f643c887fd007a 0x201619488049a03 0x21ec681cc53052d 0x177434987a30b9e)) (q (w 0x414163837306ca 0x1d943a5821b0542 0x116455a861a9a0b 0xd5c1868c850792) (w 0x4d41ec89a505d2 0x1a402e8c41018a 0x27045d98baf0d26 0x10e43f78c530c7e))) (q (q (w 0x1d2c10d87e70fb6 0x330c006877d0fea 0x2122062c765021e 0x1b64062832b132e) (w 0x34041b287a31a0a 0x1fd43a5877d0eca 0x314c02e8c44818b 0xa5c0348693039a)) (q (w 0x202c2e7885b178e 0x31414d82c70bba 0x1bec08783650f46 0x86c3da8d050db2) (w 0x1df43fa874b0eca 0x201449940c58292 0x5243fa8cc3018a 0x4d64aa8cc2818b)))) (q (q (q (w 0x3160a480c50cba 0x2ab2127c24f0589 0x20161d883b306fe 0x32c424c9a112ad) (w 0x1d9437d87db100a 0x21043d148058f6a 0x5243fa80c506ca 0x265c449865c932f)) (q (w 0x1bea062c0c50292 0x1df4062899782a6 0xb5c5b340c58292 0x58c04a438f871e) (w 0x204602c8810955b 0xb821c7c38f0761 0x2ad62dc87198e32 0xf7c5b3c2a30ce5))) (q (q (w 0x33c455a879a978f 0x18fc3f087cb18da 0x14b43ba8bc70fd2 0x3140398ab5997a) (w 0x310621c8cc309d2 0x10942118bfb0c51 0x13e4535871897f7 0x1b4428b8aa116d6)) (q (w 0x1f2c1ec83e1121a 0xdfc52b87189543 0x204c06b83b10766 0x13046368aa117f6) (w 0x1dd43e58bc70fd2 0x330c20e8cbd0a5a 0x2baa409c0c51882 0x5e40c4817b1216))))) (q (q (q (q (w 0xd1c49e418982fa 0x24e41aa82d505ba 0x2a8629687ac9273 0x7cc5b548139026) (w 0x1cec5f74bfb9216 0x330c1c383d297df 0x2d9c3f44c419026 0x311665e852d0eea)) (q (w 0x2a42620cc4107b2 0x249c3ba4c858422 0x204c6618c410a5a 0x2cc05a8504924f) (w 0x13a455a80c49883 0x330c55080730872 0x311463287ac956b 0x4e46364c458a5a))) (q (q (w 0x33cc21286290b4a 0xf641d880cb01ae 0x2a340bd8057079e 0x310407c841d070e) (w 0x249c6618439156a 0xb5c482899e956b 0x130c1c383cf0836 0x15408a84a50982)) (q (w 0x10740c48057009e 0x330c55a80c5124e 0x204e49388931026 0x57e0b0815f0cf1) (w 0x218c59c8153161d 0x14b46234161883a 0x10e44ee48139026 0xf4c1eb8401065a)))) (q (q (q (w 0x249e46c84109127 0x2ad637881530ee5 0x21da27dc23109f5 0x1fbc0e687fd0656) (w 0x8645d9886b17ee 0x1f643c884db00d6 0x21de37d810f02a6 0xf7c170863f0ff9)) (q (w 0x201421c831f05d2 0x1f443d835906b6 0x54c3ed88770d26 0x1d943da84e90df6) (w 0x85412289ec900b 0xa5c4e983cb03d2 0x1fbc629831310be 0x1e43b2810f0fb2))) (q (q (w 0xa8c5f642458e96 0xc3449848779112 0x8340e6845b094a 0x308c47b80790416) (w 0x91424888770ffa 0x168444488ab0b7e 0x20143d18c070b3a 0x136c3da8765021e)) (q (w 0x1bec0a987e7018a 0x204c3a5865d0efa 0x24c2122ccc309d2 0x163c36c845b01fe) (w 0x1e8c4a880791126 0xca4065843918a6 0x24cc20b830d065a 0x1d943f3874b070e)))))) (q (q (q (q (q (w 0x1bec0a98cc3048a 0x4d4409865d0efa 0x91606c8416826b 0x138c2528bf503b9) (w 0x11240c98c988e97 0x145e28b8582900b 0xba42c1c83f06a9 0x224e11e8b54907f)) (q (w 0xe0649683810761 0x1cfa4a8c323079d 0x2aba246c48d0896 0xbc44a3802502fa) (w 0x251e4a88332804b 0x1d4a4a8c3690d0d 0x27b637486c90cde 0xbb45aac27308d1))) (q (q (w 0xb82611c47d1767 0x31061c388cf137a 0x283a1e6c3cd06ad 0x319646c89dd0e82) (w 0x1d522ecc5d91295 0xcca521c7af1486 0x2db264cc2db0706 0x24a25b6c17d030e)) (q (w 0x2ac43ff4cf3856a 0xf361e683ae9563 0x1d9a4c1cba31305 0x1b0c3af876119e6) (w 0xe9c30c894a99e7 0xb82680cbc10742 0x13044f54d058fa6 0x1a840aa86c29a0f)))) (q (q (q (w 0x1e945a487b69a13 0x1b6c3db4d0b8fe2 0xcbe1a2832e8db7 0x1eba47ec8fd052d) (w 0x342c1e38ce799ce 0xeca686c66d1156 0x1e72011c023003e 0x75440587af180e)) (q (w 0x343e163899b0bba 0x1dfc4d3c4ab134d 0x1b143b687770ed6 0x269c37b4d118ef2) (w 0x1bac37486f50d7a 0x53c0a3867a934f 0x344e58686f68cf7 0x326a68ac10f078d))) (q (q (w 0x1e6a64dc42f02ce 0x345268bc7a30a5a 0x33a468cc81b0c2a 0xebc065837718da) (w 0xc14569848508fa 0x5045d184d7021a 0x2b6a68dc42f07b2 0x2ed43424adb82ce)) (q (w 0x1e54374879d0f26 0x2b7e56f8794976b 0x34763df81530eed 0x171268fc1530ed9) (w 0x87c1218d218142 0xb1440d82950362 0x179c2d2857d1522 0x43c151821d0cea))))) (q (q (q (q (w 0x1e5c3cf87930ed6 0x22344944d238dd2 0x2e9c37682a313b6 0x1dbc3e087a70f7e) (w 0x2b9c0a988509a4b 0x347e68f86ea9a4f 0x2b7a694cd1d0de9 0x1dcc0864d279a4e)) (q (w 0x2eb44c54d119a22 0x51c3654d2b8626 0x50c3724d2d8dd6 0x1ca0a1c6c50d46) (w 0x34c64c58d2f83aa 0x262a699c14b0d2d 0x2b9a69ac1050556 0x12cc41b4335866a))) (q (q (w 0x6c439187d1072a 0x29c44948c0f0aaa 0x1c921cac2a3102a 0xe543bc89290956) (w 0x2d2418983c5066a 0x19dc44186290bce 0x1094310866d0c3e 0x1db41518ce6866b)) (q (w 0x1e9456f8d22872b 0x1ec45f886f68e4b 0x33cc44689d097e3 0x22363b3875f0d86) (w 0x10624e8c3650ead 0x297421b834911b2 0x7541518c2899cf 0x33ce3d7876d0d0e)))) (q (q (q (w 0x23b42ee850713f9 0x2df24fec2ab14e2 0x35c1d883770a72 0x348e3d182810d4e) (w 0x141c23d8cef16f9 0x9dc69185470a96 0x30e43b5814713fa 0x1e943c986e90d92)) (q (w 0x33be0ea8d2a93fb 0x2e9460382311811 0x1bd43698079028e 0x1cc1518bad19de) (w 0xf6454189fd1813 0x34ae67780729a47 0x348c3bb86c50556 0x348e1ec8a8313fa))) (q (q (w 0x1e4470888b1741 0x1b2c0a38073173e 0x348c37587af0eda 0x348e1ec8a8313fa) (w 0xf643f888c11a55 0x27f469187b70efe 0x2e024feca8307b2 0x13e40f88547050e)) (q (w 0x128425284e3090e 0x26dc1a28a7b127a 0x267c1d0841905ba 0x27f654189fd19ce) (w 0x262c614810f0cf9 0x348e0ea83130546 0x1b9442d861513b5 0x343a691c3131a46)))))))))) (q (q (q (q (q (w 0x1a3408782a30432 0x2b8c69186f50eee 0x203456a4cf399e6 0x59c3428073191e) (w 0x1e4c3b5842f0282 0x11245b24c8f8f4a 0x19b42eb810296cb 0x19f456a85df18da)) (q (w 0x1c6c4fd4d0f8546 0x301c2ce88890e37 0x343e1518d0f021e 0x1c24282849f00b5) (w 0xebc4d4826f14ae 0x345418683770762 0x301c2ce88ab13b6 0x255452a8d0f0dca))) (q (q (w 0x19b42eb8a56893f 0x2b5406585df0766 0x1db434382a3149e 0x1cc003849f0dd6) (w 0x49c0b3814107b2 0x10245b2810d085e 0x634551865e824f 0x1394262822904de)) (q (w 0xec41d786e114ae 0x16744558d1506ee 0x1bf434a810f00da 0xf6464781270f6e) (w 0x504202812314aa 0x2d94086842f02ce 0x48e4fe84091a36 0x1042093cbc717ed)))) (q (q (q (w 0xf1224fc2d505ae 0x75453f849b0e52 0x19dc44185cf0626 0x1efc3c581268cbf) (w 0x19b42a984470cbe 0x13a454885dd0bbe 0x14544e341278546 0x1aac0ad86888e53)) (q (w 0x8645da415f82be 0x218c679876b0d0a 0x276e1ec812300e6 0x27f63ca86730f45) (w 0x1bea56ac6151691 0x16725dac6ed178e 0x33c460387bf10ee 0xa8c2748bb513fa))) (q (q (w 0xf645d189ff00e6 0x2e724fec12308a2 0x8945108073024e 0x138c49e8211044e) (w 0x236420882dd0692 0x136c1ec89fd0872 0x49e4ed8123093e 0x27942d28c3d10b5)) (q (w 0x27f60878d150c36 0x84403981d517b5 0x10441a484e3178f 0x1ed454e843911b2) (w 0x1bac3d787930ce6 0xf6415181270f4e 0x301c03941278246 0x323e30d85a517b7))))) (q (q (w 0x343e0878cf39692 0x1db43b586e50eee 0x16da093c3d9024e 0x142c28685f313ce) (w 0x271c37d83630a72 0x154c2aa85070962 0x1bd4039865f0cd6 0x1bb437786e70dba)) (w 0x49c56f84e907b2 0x142e22882a30246 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(2,14794586003383372562438),(3,13825605775),(4,73148498570860252624437448),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(16,127008761307271),(17,1171591),(18,127007485673606),(19,126457193234599),(22,7416311777694326096007),(26,896308694488260742),(29,623996741465491738095792685087),(30,20771479611373918284407259527203119136),(54,10551893412126692425745),(55,747788327321254800621033611302),(57,46),(61,84565774196361418540225061021830925669907941208350730),(65,1139544310682984601),(66,4612203982417885093917),(71,71334740848004539675189385),(77,9335137998015349260457),(83,940939013525403965817992208413),(85,584374197506482051782802645132),(87,133606300934298),(91,133055068405939),(93,703177750965524787600633831443),(98,1117024664419352673),(99,524942193886234021699280584840),(117,1103507267864068296),(121,1445717610041507888),(125,123615100178952994481725446),(129,136905372827849),(132,122407096840658888262115334),(134,1026944424931295389),(140,14631010459),(141,7822338331537795268742),(145,623995230935717322226350538811),(147,41875611089516366602826468445466877984),(154,1117019161760940129),(161,85772108038177),(164,9150666050923337293921),(168,309514329630174494103362068497),(174,684626314707599393),(175,1008889889078911009),(176,72844422256879646534279201),(185,5821333838919515698717910129434638),(186,37783396502000237560561704),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,299613830707999702000601530415),(194,14905419600110310195234),(195,95117554827398),(196,74962367019223544285446278),(197,133606435250206),(203,194621209362531),(207,1324114368224616454),(211,126455112851590),(213,1360215733547810830),(225,127008761061545),(227,16712106153),(229,70124486732194071539032209),(236,2150183021712667094620374800023562),(238,11544125578),(245,25942769225122153478127861994331950864809295323162),(250,12765561280206010277917),(251,1067478468093370536),(255,623988277693590458920372224148),(259,94902890714776554564698127),(270,940910601039015841510602686524),(278,16107577488),(279,13577925135720099184688),(283,1378164161628233746),(287,133052988022930),(290,16309248147),(294,10469777441),(295,940931148534630622182609690656),(297,517249969341432039186687935647780430217282),(300,16443400371),(313,1622183),(342,109416679050661412314103857),(347,2515266397298923014271456770277404),(361,14794739153262386675778),(371,1837524727892598790),(377,13892722823),(378,8892384612849033011376),(394,7343049349592778218679346689310730),(395,470970237928200221631537325737655631298570),(396,12175328519691929477130),(407,1053963823470985419),(409,8634067138824709456076),(410,2676259584947867642633060516814774254036279328),(415,34458075581672228735066130),(416,307042076882487431396084695084),(422,138554573168781),(430,8080606234080179265675),(445,1094504467595583690),(448,1026934528185385107),(455,73148498570856949995421830),(458,940906974040123966614305194043),(459,264946977058585738679398146062),(461,1094503917571096746),(466,9187528014429429596364),(468,119860391796882),(469,1058466873409249419),(486,995415928065278094),(522,1135030266232520860),(523,16309248150),(528,1622169),(529,371411331631350522738343411743),(538,16242262243),(540,15705358563),(541,16242229475),(542,123709756711114),(544,123159127662650),(545,297137347494716228791800496162),(546,136354878718048),(553,13577312604388663779376),(560,1040456322586566806),(562,8670987639219748421766),(563,1121523866068074697),(565,9335151509361906786461),(567,13577348635934797389872),(570,13577348635934797078569),(571,62481017768964913116192491671568973864),(572,1621361843598065703),(580,136905573867689),(581,1080992019110232232),(582,76171477306278366437531848),(583,9150666051479267508390),(590,14020088505352482938909),(591,1135030266232520905),(602,4237577169922119083631047376055497164277121058),(605,13429734148749316948012),(606,1058466873409659027),(607,7383693401798483610300883088785451),(618,76473745650166568704188588),(619,9298244509318241878237),(620,1135039063399170220),(627,1085497268139040913),(629,5132048865549338369752181948235982),(637,133605830058035),(641,9187577560622601748679),(644,277331515939561726010775109666),(645,23021360656574428748864974107984938825206049759262),(647,19940793260981850140194676532354359330),(651,139104530112690),(657,9335156008563756302517),(658,9335169527061367455956),(659,1135041812513849524),(660,1135043461982617780),(664,224308426063974),(666,13577348638134156230704),(667,76472970792327787375550618),(669,13577348635934797013040),(674,1139547611231748280),(692,14351864145614343323654),(693,32644945066125572801159182),(694,14499438098204019736582),(695,1825580289944514897476308764278790),(696,14315123789751604543522),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,19948530510337430280814598),(701,3514655),(702,3547451),(703,309519165923766794971811274812),(704,3318025),(705,13893157003),(706,10293733599277256081474),(707,1765424249612419078),(709,3449113),(710,3547417),(711,14206428078128464511811598),(714,3416349),(715,2170445636063934371261629612638225),(716,3547421),(717,309517654212945806846964482062),(721,297135834677144667480610062360),(722,3547423),(723,14499591230488700059682),(724,14647165183078376472610),(725,66497856824778177679360139),(726,14499591248083033849922),(727,219910379552870),(728,139104933011640),(729,3186983),(731,155186539809360769894013406616960666820642),(732,128657491878089),(733,19647258394225192691089440),(735,3481903),(737,3547439),(738,34458075442046894512341010),(741,4427745561524495081490),(743,3383611),(744,32340979549718945017839630),(747,1711498158918041660),(748,623997044361407791260415795400),(749,80273610948675),(755,3547457),(756,3187043),(757,2028448957264014187361744988487686),(758,215512333041766),(759,14647165200672710262850),(760,222109402808422),(761,14942313105852063088706),(762,15052993570294320398402),(763,1445724207648178236),(764,1121528814004134022),(766,3318091),(767,262466865186225991416331452422),(768,3383631),(770,3481935),(773,34458075586179676921987090),(774,15503794326),(775,282275719461735382394102431750),(777,1445706064028385354),(778,2842911),(780,15503868111),(782,80273610948709),(785,127008761258150),(786,3514721),(787,3219811),(789,80273610948638),(790,1035908187906162790),(792,50180425894263872336332128754988285986),(793,2957607),(795,277331515939597768003812868140),(796,34156139382775536758947882),(797,136905372786737),(798,1562807901146923050),(799,139104530219221),(803,1089951383434608754),(806,139104597278781),(807,10551803340134145040406),(810,297140974714950986839901093940),(811,133605830336563),(812,1080944184179867760),(813,810742502202245148),(814,1116972981198831736),(816,15503999111),(817,3449209),(818,11585118278274758623261),(819,309517654212968340240143351840),(820,132505983885488),(822,3416445),(823,11585118260681968443421),(825,37783396411922745173442592),(827,3383659),(829,702640711069343775),(831,139104396075184),(846,684627416971264024),(863,1026919683100868776),(864,4464548965583463874585),(877,9298140883638609731611),(879,11806208973589243494429),(880,128108541395150),(895,127558852821199),(896,136905372827879),(898,80273610948666),(900,80273610948672),(901,1562766664964194318),(903,927821796849270862),(905,981864992377716826),(907,1008886590141939808),(908,76473708761179824573808840),(909,8458542304514273427586987711750170),(911,11585118263981107462170),(912,1445681871819456526),(914,41875550224953372672536277964653445179),(916,1121529914053157045),(918,15101288653),(920,1135006073687965820),(921,1094503366204686537),(924,123615100291544634567647238),(925,11806479223652350337056),(926,15100780689),(927,1135039612953886923),(928,1026942225236975816),(929,14094557385),(930,122408351372412926619615298),(931,1121528813870399695),(933,1085497268340605066),(934,16309076115),(1023,16309248198),(1024,13429788191944845393964),(1025,131951059410991),(1026,1925349),(1027,1117015866715603057),(1028,1117024664017289336),(1029,3383583),(1030,2629919),(1031,1445673074652561430),(1032,13892935819),(1033,1117019160418656353),(1034,114859759342597481028821024),(1035,1292568831210160160),(1036,9150666047626010296409),(1037,10551947470165694996502),(1038,94017909022854),(1039,1292568830941724704),(1040,14094557319),(1041,1008859099196284955),(1042,1094503917638443206),(1043,3383599),(1044,1035947767907999771),(1045,83569393541151),(1046,133604555956371),(1047,1080990364070625377),(1048,131951059804190),(1049,16309330098),(1050,594245071879327059109264850984),(1051,2434178864865468816020628893401122),(1052,116012369920151),(1053,15503843530),(1054,14020610932255106760753),(1055,13893181579),(1056,13892804747),(1057,120960977592459),(1058,129206509478030),(1059,9335079442422691332250),(1060,512550096525354522710328467478),(1061,2515288693821595256373964144181282),(1062,1117015862554853489),(1063,9039999100585275711690),(1064,131947905540126),(1065,11806425149669892284448),(1066,2482463),(1067,8855139778499468304443),(1068,792347517355601883927392223264),(1069,10551947470165694996494),(1070,86441775180659589822799886),(1071,11142315338119512449038),(1072,119857236893723),(1073,15033565217),(1074,1058470721632542810),(1075,96718677800186443045756969),(1076,1135043461982617785),(1077,14508844018487257410519054),(1078,139104596893867),(1079,1445688469694529562),(1080,309514328670813196232205615135),(1081,995363693812990016),(1082,139104396075240),(1083,1032515439619671655611617468447),(1084,19647258394216945615552526),(1085,129206508986507),(1086,3121473),(1087,2892097),(1088,707150362641645626),(1089,3383643),(1090,29319845736440270149648410),(1091,2842939),(1092,3416379),(1093,2580767),(1094,41875550224932816284505389493463236639),(1095,1134987379708313724),(1096,1139536065151606984),(1097,16309305491),(1098,19647258394225192422604814),(1099,16980418716),(1100,1139536064883155144),(1101,14315123807345938333762),(1102,29319845722916825407553568),(1103,1794195),(1104,139104396050637),(1105,16644980800),(1106,1139547611231699122),(1107,11584848044704326213661),(1108,2892111),(1109,3416411),(1110,9335142499415752450266),(1111,1139547611097473208),(1112,15503843470),(1113,13893181582),(1114,139104933011688),(1115,2744607),(1116,139104395829424),(1117,113812742209670),(1118,113813211955339),(1119,990912328639307915),(1120,1134992872366907451),(1121,1035913683047817277),(1122,1089956879381569597),(1123,1058470171944542346),(1124,19647110820264355939139598),(1125,74957828291418468139728920),(1126,127558852591751),(1127,16309330130),(1128,14508844000472858901004302),(1129,14295416979),(1130,16174620839),(1131,126454307012635),(1132,133605831188693),(1133,3481969),(1134,1135030266030686301),(1135,129206173802669),(1136,94905289007684416478355482),(1137,11806208971939372072977),(1138,1026942225773822109),(1139,13892698247),(1140,101716705247376),(1141,981863891188064346),(1142,37783211921949166198521888),(1143,905332389169143944),(1144,9298244509316563935374),(1145,132506990739505),(1146,2089335797133173826439968242941962),(1147,16175169585),(1148,11142315338119445266446),(1149,19647258394225192691040270),(1150,19647258443769736394440730),(1151,136347495784491),(1152,3121467),(1153,129207784136843),(1154,129207314800782),(1155,129207784038539),(1156,131956429406352),(1157,1139543212648317098),(1158,1139544862318485724),(1159,9335079442422691348680),(1160,13893189833),(1161,3481963),(1162,32644945066126123295170586),(1163,139104060407989),(1164,109411771653779054783848495),(1165,3416427),(1166,76473450484245344258850973),(1167,1121528812594921645),(1168,16980386011),(1169,1058466323049865370),(1170,1139547609218121885),(1171,76171292771278136769462476),(1172,14020088508102268911676),(1173,111063962599488),(1174,13893181590),(1175,133605831123122),(1176,23879015370781403396653070),(1177,133605361270938),(1178,1026937277166223559),(1179,1026944424931451080),(1180,74962293200719308108980422),(1181,702630265642000443),(1182,9150670557827942875336),(1183,103915929870492),(1184,1094495670428213395),(1185,16980385949),(1186,58828167438379),(1187,8634067138824709456011),(1188,623997044361407791260415721672),(1189,9187577558973267345608),(1190,9335169527061703000269),(1191,15503868039),(1192,981863891188006991),(1193,14295441555),(1194,1990803),(1195,27808651491856696322809878),(1196,1099011915513651410),(1197,1292566082363932698),(1198,11806479192865420607517),(1199,9003002016999626956948),(1200,13356005721448725102666),(1201,136902553567369),(1202,109413823348873),(1203,136905372786864),(1204,104576031414278396255133725),(1205,68916557171886655438127242),(1206,60452784991338113027678348),(1207,127007687565462),(1208,12765709902292852490266),(1209,1139539913509396685),(1210,1139539913509298381),(1211,1121529914053189863),(1212,139104932921525),(1213,1121523315976560841),(1214,94909679945346522674585626),(1215,132506655146153),(1216,126455716831366),(1217,9298280541963685626060),(1218,1720499),(1219,626472924366164552817562976456),(1220,136905506857170),(1221,27808651491857247890653210),(1222,123617277192009961460531234),(1223,127558852616358),(1224,15638012089),(1225,117269494144196338226946082),(1226,309517654397557380915957006361),(1227,1116958684795641889),(1228,130306826453197),(1229,37781330205425513064038426),(1230,15100747921),(1231,126457931743432),(1232,13892698187),(1233,1085497268340605101),(1234,1139536064882999453),(1235,594281949061138231189198823454),(1236,1720455),(1237,13893189767),(1238,96718677800160054363815961),(1239,136904701657257),(1240,1139544862318100653),(1241,73753441168082623845179577),(1242,15503843481),(1243,15906644173),(1244,61357597517900201402712124),(1245,15101239453),(1246,133605361311945),(1247,1099011915513651385),(1248,139104530219189),(1249,136905506963637),(1250,121198982830940527811690562),(1251,136905574195431),(1252,1139547611231781084),(1253,129758144356491),(1254,125359426699421),(1255,8377412663988104845261813752225818),(1256,123152886259770),(1257,94904624852840169098043423),(1258,981870487184056384),(1259,14020646993489933598780),(1260,136905506832565),(1261,41875611089516366602826468446742487099),(1262,9298276039463033012434),(1263,11806208973589042167833),(1264,1139523417747366029),(1265,132506990256299),(1266,3514715),(1267,122105197422654854925770786),(1268,11806461196059701379097),(1269,8707921672962785788108),(1270,11585483105583132950578),(1271,616566985867709920896671514656),(1272,123709823361169),(1273,120960977551507),(1274,15101173963),(1275,1418702609883824188),(1276,1695879),(1277,1032515441575152628765896966170),(1278,1866207013408481267291075471736863),(1279,76171514199766513923948765),(1280,12684976266),(1281,1139544860908757149),(1282,1878069771875614780),(1283,1855613346994094172),(1284,1950094376806318112),(1285,74054491540395679445123098),(1286,8596975459854200217740),(1287,9298240006267967611082),(1288,139102986313901),(1289,1720505),(1290,1139547611097555175),(1291,4612208486017445355549),(1292,60147454136610015368790030),(1293,1139547611030405333),(1294,1292568831210225696),(1295,1103507267192979656),(1296,16712097973),(1297,76171292834334579537576138),(1298,15503794199),(1299,123705595469969),(1300,63140865388219903370051416335550316610),(1301,10551947455322220896270),(1302,932356183204905094),(1303,1022604971449958754996294475818),(1304,120960977616923),(1305,120960976511003),(1306,76473745632148873740386504),(1307,1228883),(1308,12765709898993713274909),(1309,1139543212648267957),(1310,1062978719844114637),(1311,12765628834750780817487),(1312,1094495119531548811),(1313,4746623626894720546501979783012378),(1314,1135043461982617789),(1315,136904701452441),(1316,1085496717980950733),(1317,133055538430150),(1318,133056410894537),(1319,2398346971400487747601),(1320,132506655146185),(1321,136904701657289),(1322,1094507216374653129),(1323,132506990485703),(1324,127558852591785),(1325,16309198998),(1326,73450951463264434129682638),(1327,623996742166823858302160109778),(1328,1892487),(1329,1139545412074275037),(1330,1040456872476950732),(1331,117570471193471488694116358),(1332,132506655015113),(1333,1139543212648186057),(1334,5132051339918259620950751416254652),(1335,13490110599),(1336,11806479192865622130720),(1337,9298280542513307353309),(1338,98967590600762),(1339,1135039612953878729),(1340,1094498968359346327),(1341,132506923630797),(1342,19647258443765338347929626),(1343,11585037196439035723823),(1344,98416425255046),(1345,1135028616763613340),(1346,76171514204273961842016477),(1347,1135044011537342665),(1348,1139539913106604205),(1349,1121529913650503881),(1350,133605831172274),(1351,16616688737389691836617105506075492358),(1352,11806479192865622065184),(1353,136905372786914),(1354,136905372410025),(1355,11806208973588706598929),(1356,16980582581),(1357,16711852213),(1358,616566985867709920896671506464),(1359,1139540462862180509),(1360,126458467917914),(1361,16712007849),(1362,16711999657),(1363,1139547611097555113),(1364,761196308224721041),(1365,1843293),(1366,6493961063209630810252),(1367,127008761307302),(1368,8966158076695788814540),(1369,76473561110659443088392348),(1370,15368724513),(1371,133605831172243),(1372,139104396050605),(1373,139104597278893),(1374,15369625702),(1375,16712007833),(1376,8412701696994047139994),(1377,133055538389193),(1378,129207784661199),(1379,129207784562827),(1380,127007486197961),(1381,129208120205519),(1382,8265136760399987286172),(1383,123315045737123898500644930),(1384,34458075464564892649193490),(1385,15638012054),(1386,10588913034053053702170),(1387,1121528813870399654),(1388,129207784546474),(1389,8301759999028551606330),(1390,131955220938810),(1391,123159127375905),(1392,131956429406272),(1393,113259361722383),(1394,123152886259776),(1395,131947905540160),(1396,279798327561762288055447969814),(1397,9298276039463032750258),(1398,123159127916574),(1399,131956429406238),(1400,125907906732129),(1401,1080990369439334479),(1402,113260167282715),(1403,131951865233435),(1404,12987070831177165439005),(1405,1085496717980573866),(1406,1139531116342124698),(1407,113253993013263),(1408,1089970077414260850),(1409,37783211921949165929889821),(1410,131956428365854),(1411,79171347406906),(1412,33069976172707831657055948256175555100471772528654),(1413,98967590600734),(1414,79172421148702),(1415,98967590600768),(1416,79171347406912),(1417,1094503917571063974),(1418,1094503917638443174),(1419,131951059804224),(1420,123159127916602),(1421,1053911039865626654),(1422,131951059804218),(1423,1080983763846643791),(1424,1080983771161567322),(1425,9150287705671201398812),(1426,1008926173768163386),(1427,1139543212648366256),(1428,16308682899),(1429,131955220553792),(1430,990912328102027403),(1431,1008926177124024410),(1432,1139547611231781052),(1433,1843233),(1434,932325396946477086),(1435,133605831221461),(1436,1085466478122246174),(1437,7416311777694326096017),(1438,1121528814205984944),(1439,111610900471954),(1440,113259362131998),(1441,16712081577),(1442,1139547611097038878),(1443,981843547941068830),(1444,12765628834750780792858),(1445,13355929156955920621615),(1446,1135026959375114270),(1447,16309305557),(1448,129208119345182),(1449,15771574302),(1450,15571148998),(1451,136905372278929),(1452,136903292166328),(1453,9187505481586006491317),(1454,123709756276893),(1455,68009493840745369252798522),(1456,139103321694361),(1457,1135020365459718241),(1458,1058471821144867020),(1459,37783396411922745173434400),(1460,1116971880479072335),(1461,1139543212648317100),(1462,9298240006262598221958),(1463,1116991675178483832),(1464,12765628834200420999194),(1465,13355924648408021327914),(1466,129207314800775),(1467,139104395591853),(1468,16443416726),(1469,1562817797959680060),(1470,37783211917454912755327005),(1471,128103306305670),(1472,124806650757288),(1473,1026919682631073959),(1474,1135041812513841332),(1475,134156727894235),(1476,16309248135),(1477,1012654900665982928595003260938),(1478,123150604156945),(1479,10133684248),(1480,132506654736553),(1481,127001244287006),(1482,136904432885932),(1483,133605361016971),(1484,1053941280395296874),(1485,86447125308448151752818735),(1486,927840490828922958),(1487,981870484633411611),(1488,86446239585456102966550542),(1489,1974501),(1490,38884340828257813667862648739894386702),(1491,8265123242997524987979),(1492,264946977058585753522872246294),(1493,1008905284121591904),(1494,85768014356507),(1495,225322920576877649162462814222),(1496,1035926881885814886),(1497,15571149001),(1498,614085963943542917315315367966),(1499,133606300934345),(1500,115460734533766),(1501,11806425149670160719904),(1502,8265069139324829949967),(1503,2398328957001978265617),(1504,2040037),(1505,1035911484024561697),(1506,1121528812594897041),(1507,438263115587577639255910121503),(1508,120410415964299),(1509,1139539912234213546),(1510,1085496716705767594),(1511,1085496717511073962),(1512,48663876447975390342250552),(1513,4206308057702352912402),(1514,132506654941360),(1515,136905372541104),(1516,1139547611231649980),(1517,10551947481162623221791),(1518,1067478470845169864),(1519,9335137999114659856584),(1520,1360184397399375886),(1521,9335151504965135564988),(1522,122406174417886809864421391),(1523,1139544311153205436),(1524,139103321718941),(1525,1292559484488859662),(1526,8458542304514273450104985848602655),(1527,29231426707906249435325580566021436396928479019040),(1528,856727050777944906106353082427),(1529,297140067577936480091343749186),(1530,129206173704365),(1531,11419319741546961422224856298497859665496098856992),(1532,6368958896100940945220405467365416),(1533,1139543212648317117),(1534,8892109854235006476430),(1535,101167016362023),(1536,139104597016669),(1537,16712007737),(1538,15101288605),(1539,86441553765684210439553055),(1540,40380046995603083977823513132835283003),(1541,19647258389718843613388814),(1542,123314123386402265906036753),(1543,14020088509750865256508),(1544,1414224295265525786),(1545,1080992560543703119),(1546,125358554284109),(1547,1089984369185931361),(1548,1002758937318736161087940681743),(1549,1000285777286411091199117246489),(1550,10551893420373096783894),(1551,136905573703833),(1552,139104932503705),(1553,16175128777),(1554,136128068075627420567365118791552516448262),(1555,18777373921608059592012752877174996998),(1556,23878683284360327426474001),(1557,1117024657037074511),(1558,104576695564622343550132250),(1559,9298239962829606625341),(1560,1121523862443753616),(1561,123314123386407213708361757),(1562,15975290212992829071374),(1563,10588994084000590200861),(1564,8043708243427744768027),(1565,91276150149420264703877134),(1566,1059696320886729280101571313679),(1567,136905372786872),(1568,1094495120203047116),(1569,117269973917192982993895490),(1570,76171477256729967127699488),(1571,126450683093025),(1572,7637672708777528352904),(1573,66498483964537087903039633),(1574,66196547657538609962229900),(1575,264946673867810079443064709137),(1576,8080601732130087682126),(1577,136355146301483),(1578,136355683876942),(1579,9335174031210683146397),(1580,123315045737123898500702274),(1581,132506654679185),(1582,122108185952827929656680482),(1583,45639348037424201655902222),(1584,131947905540154),(1585,136905506594969),(1586,5111781311830805532666432163913928),(1587,8855491110951476633678),(1588,131955220553786),(1589,104580717454789893650120730),(1590,16644882462),(1591,1080962878159519856),(1592,539769061058762446553242501160),(1593,9298212975316300472413),(1594,139104395698349),(1595,1089984367172657249),(1596,1121529364297384163),(1597,657601420891791393),(1598,7416311777693990502540),(1599,136905372786841),(1600,131956428365888),(1601,104576031436796394391986205),(1602,11806713413031996907552),(1603,1562817797959811164),(1604,1049464069583937707),(1605,309517351944682983435171766286),(1606,32342344752912628957028366),(1607,12802450258155188518943),(1608,94909975115782900746747951),(1609,1080992560945946667),(1610,113253590360079),(1611,128658296430698),(1612,8966171583096624423118),(1613,9298172409385757581391),(1614,10201341985),(1615,86446239810687212632408088),(1616,981883686357368922),(1617,871584749913088801011032358944),(1618,1116976276981882938),(1619,9298275989428407902297),(1620,9298275991627162722397),(1621,9298086840441269624910),(1622,9298239962829606887517),(1623,8744549419590232424584),(1624,381160117260342301880228378392609048100870),(1625,9150517390904753438840),(1626,626472924476817994559859818664),(1627,86445796863591736867545110),(1628,1135026961186545691),(1629,132504910127280),(1630,16644882490),(1631,15234949258),(1632,16242229369),(1633,16644980966),(1634,136349106462736),(1635,136355683368976),(1636,127008291545227),(1637,15503843478),(1638,1135035757279698987),(1639,1117024662808625249),(1640,136355548913776),(1641,131956831314032),(1642,133056343687246),(1643,86446239810629487265308694),(1644,1720391),(1645,1134986279256989793),(1646,981870484566302747),(1647,74961481197161656525832312),(1648,36573585126059735993524249),(1649,86446239585456102966550550),(1650,15436914809),(1651,623995230714383414939600142492),(1652,136354878668890),(1653,136355146186855),(1654,133605428519114),(1655,386269634417324117662334672943),(1656,2312459644815663563120083462258719),(1657,264946977058585753522872246298),(1658,67706339836960047029641352),(1659,1089939836951339069),(1660,15436030016),(1661,8412701696994047139979),(1662,131956831363184),(1663,138553901154425),(1664,9187559534128256377032),(1665,94909827478717237681414170),(1666,1080980472493310064),(1667,76473450479738995181469900),(1668,702645109116059681),(1669,856730678146176996341057290266),(1670,69291121041790809157195973726378098714),(1671,32342160285471893740584991),(1672,41875550224953675014725739844515397691),(1673,131951059656734),(1674,12765561280206010277919),(1675,136354878570574),(1676,27808651527885493341773846),(1678,1053965465220816927),(1679,119853277724705),(1680,34458075442046894512341015),(1682,4868357728522676066361613405093947),(1683,1080987069696450593),(1684,128657893703713),(1686,981870486714064929),(1687,7181131819),(1688,32342160285469145028845594),(1689,5756068733877083168796),(1690,37782326473734976247775261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x347408783131a61 0x270c59c465f87b2 0x10441a484e3127a 0x1bc4285843911b2) (w 0x2b7c4ed849f0cbe 0x142e1518123024e 0xecc07a801d05f1 0x1cc57f8000803b)) (q (w 0x43c3bb84e908a2 0x584271465f8dca 0x2f1406b8aa91442 0x14b4208877d0692) (w 0x197c21c877511b2 0x170c3b78c9d0282 0x185c489861b0afa 0x2b7c372810f1692))) (q (q (w 0x142c09183d90eee 0x1e9a0b0c12713b6 0x49c0b0850b9a3e 0xd2449341278246) (w 0x25f20b0ca5d086e 0x19d41d083a70afa 0x12a41a485550822 0x173c38d465f87b2)) (q (w 0x2a4438dc5dd0bbe 0x43c32f84e30422 0x249e15183d915da 0x138c24384c51615) (w 0x25f65108b3909ca 0x301a493c927176a 0x276e03985dd1016 0x138c554c2111522)))) (q (q (q (w 0x1e045fb4aed9a2e 0x2aa403987950f2e 0x14cc27184db0422 0x249c087865f15da) (w 0x48c093816109d2 0x25f4636465f8546 0x197c431812702c2 0x35c00e49278246)) (q (w 0x14b43e2801d851a 0x54c0a587bd0d56 0x127c32f8141124e 0x197e091812702c2) (w 0x16741bb88ab1a29 0x249e0398c07133e 0x5843b5849f07b2 0x197c3728123024e))) (q (q (w 0x14b400e877c92fb 0x1dd44be8141193a 0x58424f865f0ede 0x2cba00ec123024e) (w 0x275a32fc01d0246 0x894650497d84ee 0xe844cf49d7844e 0x275c33484111553)) (q (w 0x19cc3da865f1442 0x1e9c3b68d1f0546 0x58424f83d9003a 0x301a00ec123024e) (w 0x24f2093cb490c2a 0x2fd4334465f8692 0x323c6854aed868a 0x1edc087877f02a6))))) (q (q (q (q (w 0xf643e387a50dfa 0x2cbc0b08926965f 0x127c1ec877f02a6 0x1bf43d281230f8e) (w 0x87200ec01d0f6e 0x2992091c76b0546 0x15fc1bb88cf919e 0x1bd420284090546)) (q (w 0x1ba44d386f70dca 0x14a2493c01d07b2 0x14042e283a70482 0x74411880a906ee) (w 0x219c14b82951a2a 0x19ac2f3857d1106 0x1e8c09182a30cea 0x1e5c3cf879d0ed6))) (q (q (w 0x74608784e907b2 0x1ca294c3d91811 0x32c09f886780f2 0x112408682ed0766) (w 0x154c118850709fe 0x16742be866b052a 0x3454686861b1106 0x101420488cf06ee)) (q (w 0x741ec82a30a52 0x2464039413f821e 0x12ac5a486171226 0x74409f87790eee) (w 0x741ec8927021e 0xa5432b8552827f 0x14a667c877c83a3 0x15f433581d10546)))) (q (q (q (w 0x43c68a861b1106 0x23644ee837718da 0x4fe1ec813f0872 0x2e7c3658a4300e5) (w 0x1aa40a589ac8caf 0x43417683b301ae 0x14b43d686eb0cae 0xe543da86750bce)) (q (w 0x4fc3d587b10eda 0x1c9209fc01d07b2 0x19cc615465789d2 0x195c692885102a6) (w 0x195e57083d90546 0x195a48ccb210f4d 0x1e9a09fc01d027e 0xddc4dc465786ca))) (q (q (w 0x2df429c8a70924f 0x186c5a985e7028e 0x1b443ba837703ea 0xf645418ce7133e) (w 0x249a4d6c13f0a5a 0x297c493ca230952 0x1de43f182a314ba 0x233a4dcc3d90fa6)) (q (w 0x249e1ec8a5d124e 0x32c06b8bc31035 0x220c1e383770762 0x12d433a866b0b4a) (w 0x43c38e87890f92 0x2d4c087871b0eea 0x249c3e5810d05f6 0x101420489b907b2)))))) (q (q (q (q (q (w 0x7409f852d135a 0x6441388aea924f 0xbb426c86230766 0x4344dcca5d086e) (w 0x249c15187730eea 0x4fc29689ad0812 0x37c4654927803a 0x2a4440a84b70362)) (q (w 0x12746718a71023e 0x16942cc866b028e 0x7d430d88830df6 0x267c08283770e36) (w 0xf645418ce70db2 0xa8c00e87f5027e 0x206a06fc9270efa 0xa540a585d50af6))) (q (q (w 0x32c06b82310d72 0x26b608783b10a02 0x2a4440d81b11a41 0x289c35c4a2394e2) (w 0x288c0a7814b0d26 0x16942be82950492 0x26b41bb8d150c36 0x1c6c3ec84e90a0e)) (q (w 0x26b61ec82a3021e 0x19d4335857d139d 0x12a425b89ad0aa6 0x12de08782a307b2) (w 0x35c40d814b0d71 0xf1c1bb83b10196 0x19d433585a51106 0x1bec08784b70aaa)))) (q (q (q (w 0x1fd43be82a301be 0x4fc00e83d9124e 0x12de1518ae081bf 0x14b43de8c471889) (w 0x7406f81611012 0x24c03740df827e 0xcc4029807303fa 0x209433a83090b86)) (q (w 0xbb40cc855509b2 0x188c2548349069a 0x1eb452e8c65141e 0xf6415188650a5a) (w 0x37c3b687b50f56 0x150a037c01d027e 0x10142048bc1074a 0x9dc5998a7081bf))) (q (q (w 0xddc68a8b04827f 0xa8c640430987b2 0x91c0f28a228663 0x47c09089ed052e) (w 0x51c2d285990afa 0x1e5c09186c90cea 0x30241518bad134e 0x2eb468882a30e36)) (q (w 0x13a41ec8a8319ce 0x13e423141e5803a 0x434467848105da 0x1014123c40901be) (w 0x7960378bc103ca 0xf141a6c3630c15 0x20da1d2c5dd1106 0x29c454888150362))))) (q (q (q (q (w 0xc4c19a8399074a 0x15542a984b10966 0xe4c1af834c874b 0xe943358883078a) (w 0xa5219ac313066a 0x206c19a857d0142 0x21dc0a9861b0b3a 0x1f4437b8bf1021e)) (q (w 0xd943bc84e90e46 0x12dc69287251826 0x13a41ec81e502c2 0x7960378533003a) (w 0xddc2838b7b1a29 0x2a0c4d3899f1296 0x345219acbc107b2 0x15f4441829509f6))) (q (q (w 0x1ba433a866b021e 0x19ac0e841238246 0x74630d88830afa 0xd3637b8bf1021e) (w 0xe961d88a7916b1 0x34521a6c57f0699 0xd3437a810f03a2 0x43409183a506ee)) (q (w 0x741ec8439066a 0x48e0378bc103ca 0x206a09fc13f0a8d 0xddc1d880cb1666) (w 0x19ac2d288831a2a 0x74628385530cea 0x1ba4087871b027e 0xcd603783d90ed6)))) (q (q (q (w 0x2eb44cf8a0b1295 0xd365e083d91506 0x10bc08781671a25 0x10ba09fc13f0e36) (w 0x118e5ac827717a2 0x13e41e2830d141d 0x19ac441846306ee 0xf6409f85070aa6)) (q (w 0x346209fcbc1021a 0xddc231c42f0282 0x12c656986e10196 0x1b9425881d10a85) (w 0xcd41a6810d027e 0x79400e83d90246 0x2d22091c06f1782 0x118a09fc4ab190e))) (q (q (w 0x27aa0e8c3b10196 0x74637281d109f2 0x281a003c00700b5 0xddc1e381d11106) (w 0x141c09f87771426 0x43425885430a96 0x1b94362810f0812 0xa8c155876b0ef2)) (q (w 0x741ec8bc10246 0x252091c1e500de 0x1a9c0b180f10252 0x1a406580e10d0a) (w 0x10941b982770422 0x29c4548885d1036 0x21dc38d859d0c42 0x1ba456f82a3021e))))))) (q (q (q (q (q (q (w 0xf643ca879f0ed6 0x220c184899e81c3 0x127c28385530cd6 0x794091841501c2) (w 0x252a09fc3d9003a 0x1bc09f81d19782 0x74091849f03ca 0x48c20a80e10662)) (q (w 0x22245f640e1803a 0x283209fc59d0247 0x2c6c37b41e58696 0xc2610d80728557) (w 0xeba198c1411522 0xe841d383358a06 0x19d42f38330869b 0x339c21783950663))) (q (q (w 0x91c3b687b107b2 0x1eac037801d069a 0x1ec43c9865701c2 0x154a123c0e1003a) (w 0x744283842f0662 0x743d883d91506 0x384123876d0546 0x59c4a8406f80de)) (q (w 0x1ec43c9806f085e 0x1e4c32b80e1003a 0x1be00e80e10f62 0xc4c4c58ccd00e5) (w 0x339c36d88c10fe2 0x1bc3d287b707b2 0x1bf40a58d1881c3 0xecc06580d70d76)))) (q (q (q (w 0x43446782ed06ee 0xf6407084050812 0x38603787b70fbe 0x384123c3650f8d) (w 0x1bc3fb877f0f4a 0x27f403940e1803a 0x10bc37e81410663 0x2a0c460899f06ee)) (q (w 0x3843bf87b707b2 0x326c3d240e180de 0x1bc00e80e10fee 0x1bc3fb87a5048e) (w 0x51c699401d803a 0x38667287da80df 0x1bd2123c52d0f79 0xc4c4b0434d947e))) (q (q (w 0x1e9c60386ec872b 0xa040ea88fc88c7 0x1a9c3ce82a102aa 0x1dac3d18c390d92) (w 0xa8429686d88963 0x12c403944b39186 0x1ed45a487ee8963 0x246c2df8b090a5a)) (q (w 0x16742d088891156 0x2e7c03980791742 0x5046118d1718da 0x224427483d9085e) (w 0x12de00e840b112e 0x13ee3c98d190dd1 0x1bdc2f382a11775 0x346430d86bd0dca))))) (q (q (q (q (w 0x2ba232bcbad078e 0x1db437587b10502 0x1cc32b87b50d52 0xddc1d980cb09f6) (w 0x1f8232bc8cf05da 0x33cc67446db99d6 0x345c6368b9f0db6 0x195e59986570e37)) (q (w 0x1c6c392c2ed0841 0xf6425b86571666 0x225c4488403080e 0x262a25bc01d0816) (w 0x2e9c0ea81050542 0x27f232bc7bf0d9a 0x35c03983b106ee 0x1ba456f82a10962))) (q (q (w 0x1ca258c76b0d92 0x47a32bc76f0cae 0xa841628c9f01c6 0x2c8c2f385a50b32) (w 0x2eb41e388850c36 0x140422e8a6281c7 0xec41d7826f0a0a 0x1b9467887768b33)) (q (w 0x1cc2cc837701c6 0x12c432b845109d2 0x270459c40e387b2 0x137c603845d1682) (w 0x186c1a486690b4a 0xddc1d083c70826 0x35c2cc80730766 0x12c432b8bad01c6)))) (q (q (q (w 0xf6432b824d07b2 0x104c1d0859881c7 0x5641508bc71172 0x1b2c3d387af0dd6) (w 0x38e07187930eda 0x18fc20982d50e31 0x7444b80e30872 0x14f403d40e3896e)) (q (w 0xe41bb842313fa 0x255406b870f0762 0x1b0468b86a714c2 0x1ba456f879f0542) (w 0x1c343b587a30d92 0x1aca03dc7950f2e 0x2d2436987ef19c2 0x108e651861f1106))) (q (q (w 0x1fd4150853d0589 0x186c2f383650daa 0xec41bb83c7110a 0x195c573842301ae) (w 0x51c3764423975a 0x12c6126876f0d9a 0x2464258842300f5 0x1ee25b83d901c6)) (q (w 0x1e644d28c231a2d 0x308c5d189a481c7 0x1b6c08781268847 0xf64039842318da) (w 0x38e00e807b01c6 0x1f1429684230f79 0x3bc0928134824f 0xecc01882ed05de)))))) (q (q (q (q (q (w 0x327455a80d7134a 0x38c0a08863024e 0x38e03d84b7003a 0x1ed429684230f59) (w 0x38e03d801d01c6 0x1bb44d28a251751 0xf643dd87950f7e 0x13ec51289a4824b)) (q (w 0xd32093c3d90f32 0x1834682434d9a2a 0x187c651836501ae 0x494093834d1106) (w 0x103c20688cf06ee 0x2bca092c3d9003a 0x49468b88090a5a 0xbb421086aa824b))) (q (q (w 0x1dbc37689a50296 0x1c944d241278f76 0x49e0938ab5193a 0x31b429481530889) (w 0x740928127069b 0x2464071807b096e 0x1fd203dc4b701c6 0x34c07740e399fa)) (q (w 0x32c68c4125817e 0xbb4093c3770766 0x18fc170818b119e 0x297421b844d0692) (w 0xcfa211c01d07b2 0xf2408f80bb061e 0x177c4418595078e 0x1ac414082c50bba)))) (q (q (q (w 0x14b43e486d11186 0x47c05d833e896f 0x255c2ce830f0b2a 0xddc1d880cb19c6) (w 0x1ae436c82a10662 0xbec27484b70fb2 0xddc1d8899f01ae 0x14a468b84b30662)) (q (w 0xf645d6842318da 0x108c12340bb80f6 0x7405d840b0f8a 0x18fc20940bb80f6) (w 0xc3e52e84370692 0x20940de89c11755 0x10dc17684c90c46 0x188a19fc01d14ba))) (q (q (w 0x2a8421b82ed04e6 0x1eac3da87a71122 0x2ee03d801d0176 0xcc225bc2d51599) (w 0xcc62948c6d0966 0xcc43c98719163d 0xddc1d0841305ba 0xf6418784b7133e)) (q (w 0x2ec20e807b003a 0x108c2608b208663 0x49a211c01d14ba 0x49e2608a6b14ae) (w 0x1ed22ccc0db14dd 0x16640628813024e 0x108c63680e1134a 0x1ec00e83d90662))))) (q (q (q (q (w 0x10bc18740bb8176 0x111444b8890824f 0xcc421784b68663 0x50403d801d024e) (w 0xcfc12341278176 0x102c3dd87c5134a 0x49e03d801d024e 0x936093824d0175)) (q (w 0x89c07b815f02b9 0xaec5c081bf0382 0x19fc53682b90256 0x27ac5b282e114d6) (w 0x103c20e81410982 0x107469340f7881a 0x2ec093824d01ee 0x26ca03dc01d00f6))) (q (q (w 0x16c444880bb8902 0x3de28885431782 0x29840f28007030d 0x21b4146834b02da) (w 0x2acc12d82bd03f2 0xcd41c583a10826 0x14442a185b1065e 0x7403d80f70232)) (q (w 0x1ba467786f4800f 0x25b45718ba50dd6 0xaf40b6807303f2 0x9541a5829b051a) (w 0x13fc2098ab30462 0xf6400384390c7e 0x12dc28881c70b62 0x12c400e807b01ee)))) (q (q (q (w 0x1e00e807b01ee 0x16c400380bb1349 0x1ec28885431782 0x14444df4007803a) (w 0x186c1508a088177 0x34641e386bd0dca 0x28743274127975a 0x1db436586eb0542)) (q (w 0x10bc0658141024e 0x2f041ec889115a6 0x16c413b85110a86 0x96c46f82bc824f) (w 0x49c25b8ab30e82 0xddc2d88bc10a22 0x346437641278742 0x214427d412b8f4e))) (q (q (w 0x4ac59080cb1a32 0xa34355412b8196 0x5763b786ed0296 0x4ac0ae828d1939) (w 0x102c4d2848515a6 0x2ec3708377024e 0x2f042d883d9000e 0x7403d85110a86)) (q (w 0x29b453582e0800f 0x197a00ec4c116ca 0x1de203dc4b7061e 0x25a437140bb90ae) (w 0xf644ae85dd1106 0x1d943a786a10502 0x1d4c3af87670d86 0x10542178141000e)))))))) (q (q (q (q (q (q (q (w 0x1a040808596824f 0x1d4c3af86c30dc6 0x10bc0a0812702d2 0x49e20a800707b2) (w 0x1bc34c81550d79 0x1c65e406f8286 0x1d52093c12719ce 0x49e093812b800e)) (q (w 0x141c2a3827712b9 0x220c2f3866b0aa6 0xc4c15a83c50c36 0x1d7c3b386c30e9e) (w 0x267c1bb87550ea6 0x10bc0a08bc113fe 0x105409383d9000e 0x223437141439506))) (q (q (w 0x214a0aac7530e9e 0xf640aa415d8c26 0x2eea0a1c143000e 0x50c3aa415590fa) (w 0x2e542a34143800e 0x128433484f917ea 0xd245e0899f0e82 0x50c6738aa90832)) (q (w 0x7420afc1271506 0x10641a4815f109e 0x339c4cf8aa90e82 0x2a0c0938bc10286) (w 0x29dc5d182e0824f 0x27fa0a1c4050812 0x1c58c415f9782 0x4220e0c1270286)))) (q (q (q (w 0x335c09d89e7019e 0x18a42f385a50592 0x329414082af084a 0x1d5c35087650ce6) (w 0x1d443a786e3192a 0x58c0f2c7030eb2 0x50400383d90382 0x1cc093814302be)) (q (w 0x1c3b380070eaa 0x93653b810c82bf 0x29d212acad50275 0x3c215ec225044e) (w 0xec2142c2850182 0xaf433482e10742 0xf640f280d7050a 0x1d9c03981c102be))) (q (q (w 0x49c3ad824d093e 0x1c3ad89ff000e 0xecc1bb8a1882bf 0x57c3aa41c18762) (w 0x1d6c126415f800e 0x1d5c0a986e283cb 0x7940af824d8e9e 0x32f40afc007024e)) (q (w 0x32c5df41e5800e 0x152c34081c104ee 0x12140b386e3192a 0x1d6c1ec810d085e) (w 0xaf4334432f8ea6 0xcbc2088b191386 0x1d7c3a780730626 0x236409380070ea6))))) (q (q (q (q (w 0x1d540f2815f0872 0x11d40ba415f800e 0x244c33583950a9e 0xacc30b888311b6) (w 0x12ac189857f078a 0x101420488ce82eb 0x1d940ba837713a2 0x1d7c3b3874f0ec2)) (q (w 0x57c22883d90ea6 0x4320bac007024e 0x233c5e084f914a6 0x37e202840901be) (w 0x7963a989d10ec1 0x1c0af812701be 0x55449440df82ea 0x1c06f875482ab))) (q (q (w 0x5d60038cbd01bf 0x151c2a1826715a5 0x19ac2a7850709fe 0xe941bb83c51106) (w 0x12ac0f283d9021a 0x1d7c3b387610626 0x5d421c875b0ea6 0x37c003812702be)) (q (w 0x58465e40df8256 0x57e52a8cbc8257 0x57c65e89b901bd 0x37c0938409021a) (w 0x37c09580070eb6 0x1314474412b800e 0x40c5eb854b02ce 0x10ba0afc485085e)))) (q (q (q (w 0x1d4c0af876115b6 0x49c5e080df021a 0x742093c0070256 0x288453a415f874e) (w 0x137c5fa848702eb 0x10441a483450cd2 0x127c09580071552 0x31a406f812702c2)) (q (w 0x37e09380070eae 0x3232093c99d15b9 0x4ae3a986e3192a 0x318203dc07b18c1) (w 0x1d6c4d2875314aa 0x58665e80df000e 0x1ee554807b0825 0xcbe36283970eed))) (q (q (w 0x19f2198c58b0bc1 0x1f120abc6bd02ae 0xc4c0e04335932e 0xcfe5a386f48383) (w 0x32f21a5cb811969 0xddc0ae43959846 0xa0465e88cf00e6 0x1d3c1898d090d42)) (q (w 0x1d843a9875f0eca 0x22441ca8127072a 0x1d6c1ec84070806 0x4ae0958072824f) (w 0x37c36181270eae 0x49e003875f0eaa 0x1d942cc8c231025 0x26943ab8c610eae)))))) (q (q (q (q (q (w 0x1d6c3a981270816 0x317a093c0df000e 0x2b4c64a81410536 0x10bc00e82110dc6) (w 0x76039867f10ea 0xb244ce82810d41 0x4ec40585dd15ba 0x1b8c64a81470202)) (q (w 0x224400e87610436 0x1d6c06f84070806 0x1b0c3b2874f0eaa 0x76003812700e6) (w 0x1d5c25b830f00f5 0x1d6c09380df003a 0x1d5a00ec0070ea6 0x37c00e840b02c2))) (q (q (w 0x1d5200ec007024e 0x1c3ab86c30256 0x37c00e80f70ebe 0x99c452407b800e) (w 0x150c2408ad30872 0x144403d89a50b62 0x1c3ad80df003a 0x1b8c64a88c880f7)) (q (w 0x34243b080cb0436 0x9dc146848515a6 0x144444885b10a86 0x23ea07bc74f0eb6) (w 0x12941088c95039a 0x15740e883450cd2 0x2aa455984130536 0x1d5c25b830f02b2)))) (q (q (q (w 0x1d3c28886c301ee 0x7403d8073000e 0x12240ba40f781be 0x1d6c2888c57134a) (w 0x74003807b01ee 0x19ec0ab400781be 0x267c5548008803b 0x2934086407b800e)) (q (w 0xee01d86fa81bf 0x320c1ec84270f85 0x3de3d987a112d2 0x186c2d288671455) (w 0x1e843d9814701ee 0x49e49b807a81ef 0x1f5c2138a87150a 0x55e1f28d348257))) (q (q (w 0x262a0acc4c51345 0x1f40b54105820a 0x1d7c1cb86c282bb 0x109a0b0c7550ea6) (w 0x221c0fa4175926e 0x109c334841883eb 0xe560118024861f 0x2e121cbc2b50aa5)) (q (w 0x97e4e38c3f04be 0x37a1d2c05d025d 0x100e3eb80df87ee 0x10161dc83bd0be9) (w 0xd64216808d0451 0x109c08188908453 0xa1c58084cf0fae 0x29c2204cb43115e))))) (q (q (q (q (w 0x30d2207c85b101a 0x28e41ac861b00d2 0xd62208c3770e82 0x22ac1e4830d02ba) (w 0x35c09c86470b3a 0x10441d880cb01b2 0x1b5c3d986f90202 0x27e41ec89370282)) (q (w 0x4ac213842f139a 0x1f5c20487fb150e 0x6340e480c68257 0x151c2a5848b0746) (w 0xa34006892d0762 0x8c0b5808101ae 0x2b0c2038948818f 0x227c06c838111a6))) (q (q (w 0x1f5c03e8647084e 0x4ac06380230256 0xe54029883a818f 0x57645880c7818e) (w 0xe563eb88910bb1 0xe5417483cd1585 0x4ac063815d084e 0x27341fb8ac2818f)) (q (w 0x10bc06387d7084e 0x5765dd8072818f 0x7bc0d6824b0b45 0x137410682c70592) (w 0x202c46d85bf0bba 0x10c21e6c21b0b42 0x100c36b4409821a 0x10460a081470856)))) (q (q (q (w 0x92c158827d0aed 0x21aa20ac8791192 0x15d41718931008a 0x33c06683b301f6) (w 0x11603c84150196 0x24dc23683cd1735 0x291c14681690a96 0x100c36b80450d6e)) (q (w 0x1c9c3c787d50fae 0x86c06387a100f2 0x14cc298812b0fe6 0x10bc37c841108a2) (w 0x3ee3bd8073084e 0x154c33a85e702b9 0xfdc3fd86d7056a 0x5041828a4b07ea))) (q (q (w 0x109c21783d9072a 0x152c28386e10746 0x31c09587f30a8e 0xe544c8877b01f6) (w 0x1fb20b4c12b01f6 0x102c36b80f713d6 0x150c539855907ea 0x1f5c1ca82d502d2)) (q (w 0x3ec21d80c70256 0x31e213877b0df2 0x330c0b58403084d 0x203409d40f7818e) (w 0x4ae07f8a9701f7 0x86407b81650dae 0x53c3b1874900d6 0x1be4063877b198e))))))) (q (q (q (q (q (q (w 0xd6c3d040f7885e 0x1e820b4c06900f2 0x5a603c816905e2 0x231407f80fb0589) (w 0xa0421781670dae 0x5a44ce86b70296 0x1be407b87630e92 0x31c66187f90ef6)) (q (w 0x173c103813a818f 0x3fc16285dd1016 0x1d8c3bd86d7118a 0x1fea07bc6f90e92) (w 0x1094283829b1802 0x187c29f82c514e2 0x167c40586630bba 0xb821cac0c70f86))) (q (q (w 0xec4560837d068e 0x216c07c80cb0f66 0xe541e6c13b027a 0x3dc0b186b7077e) (w 0x50406387c30fae 0xe5637c87630ef6 0x15443f6867f0ff5 0x167448d866d1696)) (q (w 0x1b5c0cb80ff0276 0x1adc4c981630bd2 0xa04160827b0a72 0x11445ea8169072a) (w 0x1c9c3ea8cc30ff2 0x12a437c87630282 0x1fcc272846d09c6 0xe563bd87490436)))) (q (q (q (w 0x2bec2618b5b1601 0x1f5c0e681d50fda 0xec412080b68807 0x42c06588f504ea) (w 0x4ec09e8199013e 0x17542df857b041e 0xb042018bf90ba6 0x1d8c3c787d504ee)) (q (w 0x1fcc10982150df2 0x2de3bd87490436 0x2f7a1e6c7d70799 0x29c414d87fb124a) (w 0xf3440585dd058a 0x1d8c3eb80b701ee 0x1d2410d87f30df2 0x8e413a40b78ef6))) (q (q (w 0x191c58080d9050e 0x258c0498cf500c6 0x151a07bc0c702c6 0x5b414680d716f2) (w 0xd1c2fc82e101ee 0x1e841ad835905e6 0x1f9405b806900f2 0x11ec24284870876)) (q (w 0x1fcc27184e5072a 0x1dec3a486f90436 0x3de0a080c70fae 0xa344b28caf1601) (w 0xecc1d18547050e 0x36446942398762 0xf3610d877a872b 0x100e049806302d9))))) (q (q (q (q (w 0x3421c9c3930c15 0x83409d8019013e 0x271430840d1827a 0x1e3c3ea80dd0782) (w 0x104629980c70f86 0x15a453380cd0271 0xe8c17083371136 0xecc174876303a2)) (q (w 0x1f543eb83b11162 0x1dec0a987270f1e 0x1a435b80c70f86 0x1e43d0807100ea) (w 0x310a20ac80b0df2 0x1c9c3c787d514ce 0x54c065813900ea 0x1d8c06387c30ef6))) (q (q (w 0x1be426d880b082a 0x6140f7822e882b 0x17cc13b827904fa 0x19241b588531776) (w 0x1c9c3c787d50bba 0x8be06387c30ef6 0x3340678041184d 0x105409e813b0416)) (q (w 0x1adc117880b104e 0x1c9c3c787d50822 0x1f0c37c877b02a6 0x26d43d0422f818e) (w 0x1fe41df83650d6e 0x31c3e1822f1986 0x34419c8584845f 0xbc43d0807906a6)))) (q (q (q (w 0x202c413860105c6 0xb2406b85dd0766 0x1fe41df853d0d6e 0x54c3c787d51986) (w 0x31c3e186f90ef6 0xe8c60a82d281a3 0x151c1d884850c22 0xa3406b854b0782)) (q (w 0x287a1e0c53301ba 0x10462a58547090a 0xce61ee83390789 0xb84174835f0f41) (w 0x220c19c87b306fa 0x104413b82c90bba 0x1dec0a987d7066e 0xddc1d980c70f86))) (q (q (w 0x77c58043398762 0x151c2bb87fb0a3e 0x9dc13c827d131a 0x1c9c3ea82c9058e) (w 0x151c12c8274878b 0x150455c8b8484b3 0x2e6c44c8aba882b 0x1b5c02283750112)) (q (w 0x1f543eb84cf08d6 0x177440587270f1e 0x1be40a98b43078a 0x121406387c30ef6) (w 0x15a2022c7f30a86 0x82c06680cf03ae 0x82a0ebc06b177e 0xdd403c83530926)))))) (q (q (q (q (q (w 0x1fec12984bb03ae 0x2c040ef8415008a 0x9c12c8277050e 0x209c300866d083e) (w 0x11441e285dd0bbe 0x17d432285f10c12 0xce42f9889b0b5a 0x1c9c1d883b305c6)) (q (w 0x1f0c37c877b02a6 0xf0435b8b430a66 0x31c11787f301a2 0x1163eb87d50f1e) (w 0x89417085211601 0x1e841ac8cf5063e 0x1be43eb806900f2 0x2c041128cf483af))) (q (q (w 0xb84370852100fa 0xf142fa83370822 0x75c09e880b0bba 0x54c3c787d50fae) (w 0x31c3e186f90ef6 0x151c61f86b71686 0x303219cc54b090a 0x4f440585dd078a)) (q (w 0x2dfc19c869100d6 0x364323826b0a96 0x54c02280cb01b6 0x2d0c3e186f90ef6) (w 0x1fcc06883c10d6e 0x1f543c780c7045e 0x36432340458fae 0x27465840d181b6)))) (q (q (q (w 0xce6569848a845f 0x15d21bac0ff0275 0x327446443c1819a 0x1f0c06580d70df2) (w 0x4f21e2c77b018e 0x1066035841597d6 0x25220fc81101a1 0x864348821101ee)) (q (w 0x16fc10587490ef6 0x1e8403c8c1d0b42 0x344028804b083e 0x73406587490df2) (w 0x108e0a986f8883f 0x10c63bd80c70f86 0xa1c61f441f883e 0x11ae0d68208888b))) (q (q (w 0x1f0c1de83b90089 0x2f9223ac749018e 0x8be03a8581045e 0x614244c29f0ec5) (w 0x4e4125827d045e 0x16942c682c9058e 0x1c9c3c787d50bce 0x10c406587490ef6)) (q (w 0x35c35b84750112 0x114c24b422f8df2 0x1eca0e7c1cf095e 0x1c9c3c7810906ba) (w 0x2742f5445381f2 0xcc4073409d873a 0x9e460d433190a6 0x1f54229809d0662))))) (q (q (q (q (w 0x32c3bd87270f1e 0x1e8403a80d10072 0x8bc314842500f2 0x1adc3a483cd08ea) (w 0x31c3e186f901ae 0x2f4072409d8862 0x16045f285f30052 0xb2413c827d030a)) (q (w 0x167c405858b0bba 0x194c0e7809d0272 0xdbc1b5822f0c82 0x1e3c3ea83cd08ea) (w 0x1dec06387c30e4e 0x1adc04484310196 0x21ec3f6807501ae 0x1d2403c87a101a2))) (q (q (w 0x9ac2a340298df2 0x2d5c561803703ae 0x330c01487f31792 0x36c06880c70fca) (w 0x1d2403c87a101ae 0x1be43a481690df2 0x34403e88b08053 0xefc1dc8bf2806f)) (q (w 0x39c12889e68113 0xa044f483c5013b 0x1d243bd87270be2 0x2242ee859f0b16) (w 0x4f4405836306be 0x10c401486f90196 0x1adc22880370f42 0x1e3c06387c301ae)))) (q (q (q (w 0x30fc3fc40bd8faa 0xe7407382770502 0x22421280bd0be6 0xd941b1835f0fe6) (w 0x1f5422880370f42 0x1dec06387c30f1e 0x167c2c580d70d6e 0xa409e880b0c3e)) (q (w 0xde37c84310196 0xc8c1b284110fe5 0x9dc1ae83d50f42 0x39c3fd811515fa) (w 0xe741f387b30dae 0x3443eb83db07d2 0x167c2c580d70d6e 0x10941ec80371986))) (q (q (w 0xa409e880b0c3e 0x31c3e186f90196 0x78c20a40898862 0x9f44f3818510f2) (w 0x27416240bd84f2 0x1c9c3ea80bd078a 0x35c35b87490ef6 0x202c2ee859f0b16)) (q (w 0x10c40658029027a 0x14743fd409d8df2 0xc7c1ef82e10a8e 0x9dc5e483590f66) (w 0xc0c3d080e900fa 0x2742f982fb06c6 0x1f5c212833b0112 0x31c3e1878f0faa))))))))) (q (q (q (q (q (q (q (q (w 0x162c06b86b701a2 0x4f4405861f0b3e 0x1be421880cb0052 0x154a044c0371986) (w 0xb8428e87fb159e 0x17cc2428507066e 0xb042a585470aee 0x1f5c13b8279017a)) (q (w 0x19b4393878f0faa 0x32c014813d0b3a 0x1f0c1dc83bd0862 0x1dec1098215018e) (w 0x22423a83cd0fe6 0x1d2437c80d70d6e 0x33d204ec0371986 0x1e8403e84e516fe))) (q (q (w 0x34406387c306be 0xf343f9821101b6 0x35c35b808908ea 0x17c10240bd8e92) (w 0x9043fd8b01099e 0x2f42028577131a 0x2d0c04e82c50536 0xf3410a82130fe6)) (q (w 0x330c04484750422 0x4f440585dd006e 0x34406b86b70052 0x1f0c393878f0faa) (w 0x32c3a4877b018e 0xa637c841f0862 0xe441ed85370f65 0x17d43fd88bb1082)))) (q (q (q (w 0x109460b83710e8a 0x36c06b86b708ea 0x1f0c3c787d701a2 0x92c0c28577018e) (w 0x1c9c5df88d1035a 0x293c10c841903c6 0x202c30f87d50ef6 0xa4348806b027a)) (q (w 0x1be421880cb0e92 0x1f0c014869106da 0x6b45474029818e 0x82c04f80410032) (w 0x170c09e813b041a 0x330201bc24b0b4a 0x173406682831162 0x1f542b885a70ad2))) (q (q (w 0x1dea02fc7270f1e 0x31fc21d40898912 0x7543fd87ed1216 0x7343a4877b1522) (w 0x1adc10487f90ec6 0x1d2413e81ad04fe 0x1dec2f382c90b86 0xd1c11c82e0813b)) (q (w 0xd641ad84e305d2 0x1f5c4588cc316ae 0x86434882110052 0x25ba05ec77b0e92) (w 0x227c3d940d18712 0x1fc03e885d0c8e 0x1f0c3b180bd00d2 0x1d2410c8691018e))))) (q (q (q (q (w 0xa743b140e58ef6 0x22a41a941698ef6 0x67c567845b084a 0x3f4021820f056e) (w 0x1e453385730082 0x169460e809f0b86 0x1d8a021c5b30aee 0x10c00c820f0522)) (q (w 0xb140b489e71326 0x1e4393878f0faa 0x85406387c306c6 0x30742e1877b0426) (w 0x10e3d087490b4a 0x2f7a07ecacf0ce5 0x3f43fd84e317aa 0x1e3c3ea87d71982))) (q (q (w 0x5a63bd80c70f86 0x33c0d6ca670ec5 0x17341c881690506 0x264c2bb85a70be6) (w 0x1c9c3c787d513ce 0x1d2410982150422 0x9620b4c77b0582 0x1b841d981cf804e)) (q (w 0x1fe44b3854b090e 0x10c13b816904f6 0xa43bd85a5183a 0x1e841af83630e92) (w 0x10e10880c70f86 0x10ec05bc0b709c5 0x121410889670fca 0x1e8403c8169890e)))) (q (q (q (w 0x75e10884e50e92 0xe4458085f318b9 0x133c26682e108fe 0x8162718bd509ca) (w 0x330c3fc8bef0ff6 0x10c314842503ae 0x1c9c3c787d50fae 0xd7c1b187490ef6)) (q (w 0x84406387c30f42 0x1f543eb82048087 0x1d243bd87270f1e 0x143423b41d78422) (w 0x1d142bb863504f6 0x11440eb87fb159e 0x1e3c3ea8cc30ff2 0x136c06387c30e4e))) (q (q (w 0x1dec3a48213042a 0x80c100813283af 0x8442438b0101ee 0x1b5c12088f709ca) (w 0x1f545678af90aee 0x84c10a87270f1e 0x10941ec877b0e92 0x3de10880c70f86)) (q (w 0x13345808a9b05c1 0x121c2718203899e 0x3dc3fd84e5090a 0x198c312842503ae) (w 0x3e402185e10bca 0xd7c1b18c170fae 0x84406387c30f42 0x12143eb82028087)))))) (q (q (q (q (q (w 0x263412740f7890e 0x3dc3fd8acf0aee 0x1c9c3c787d50952 0x138c3bd80c70f86) (w 0x1dec3a48213042a 0x84406387c3084a 0x187c21281d709ca 0x202c33686630bba)) (q (w 0x10c09d859d0b3e 0xd8c3a480790422 0x31c3e187a106be 0x15ac519886a8087) (w 0xf6c15b87b303aa 0x1f0c2bb85f51866 0x92c2a683d9018e 0x1d243bd82c9058e))) (q (q (w 0x75e3ea878f0e4e 0x2c0435b8c210ff1 0x1dec0d4827d04fe 0xc4c1ea87b28407) (w 0x21ac24c80f9061a 0x190410181d703c6 0x1f5416482c7006e 0x1e43bd87270f1e)) (q (w 0x4420ebc3d90e92 0x16442fa8c3307b6 0x6402080050aea 0x834105885f013e) (w 0x202c4138c1d0276 0x133c3f681d70bba 0x1c9c3c787d50982 0x1d2403c80c70f86)))) (q (q (q (w 0x1042ba41118952 0x834105809f0032 0x202c4138c1d0276 0x2a443b141d780f2) (w 0x2b3c0eb85dd03c7 0x1e3c3ea81110ff6 0xd8c3a4877b0e4e 0x31c3e187a106be)) (q (w 0x78c3bd41118086 0xb1c14d85650ff6 0x242a101c3d90ef6 0x217c3f6852518f2) (w 0xe441ed87fb0ade 0x27c00c81cd0082 0x82c2fa8c33159e 0x75c60e813b041a))) (q (q (w 0x80c2ee880b104e 0x1e3c3ea83d90222 0xd8c3a480790e4e 0x31c3e187a106be) (w 0xdc164409f8086 0x109444e86290bce 0x1e8403c8043013e 0x1f0c393878f0faa)) (q (w 0x10e3a4877b018e 0x17c2b881ad0271 0x1a403a8071013a 0xb2412580370112) (w 0x179c2d280e5113a 0x1e3c3ea84250c52 0x1dec06387c30e4e 0x332a02fc0430e92))))) (q (q (q (q (w 0x1be402180898052 0x159407b854a813b 0x78c3fd409f9986 0x9dc14d809d013e) (w 0xf643bd82c9058e 0x82204ec6f900be 0x1fb40ea8a2f08b2 0x209c3a48843118e)) (q (w 0xa8c3b187e50876 0x1f0c1ef87b30ec6 0x3961ec877b018e 0xd64186860f0795) (w 0x43c034807500e2 0x202c1ed885d1036 0x133c58041119106 0x27c2b282870516))) (q (q (w 0x245c580409f9986 0x6b663a84df090e 0x6b407b855b0a85 0x330c07287fb013e) (w 0x26bc580409f87b2 0x13042678979086a 0x27a072c70108f6 0x10c04e85dd0112)) (q (w 0xbd2044c6f900be 0x1ecc1ef87fb0cfe 0xa406387c301a2 0x5a4272409d8c8e) (w 0x1f403f809d1986 0x86405e869100d2 0x10c02f80890422 0x10e37c87490ef6)))) (q (q (q (w 0x84405e8069016d 0x96414686b708ea 0x1f946618b43034e 0xec417482f10876) (w 0x10c01489f90766 0x226201809680bf 0x2240118bd705f1 0xa1c1468b0112c6)) (q (w 0xecc1d8802704b2 0x330c5a18029018e 0x1d2410c86910422 0xec2013c05f0ef6) (w 0xa3404bc3b3039e 0x2d0c01384750d6e 0x9e02180291986 0x11204ec0e504bd))) (q (q (w 0x2743fc83bb076e 0x1d2406387c30762 0xf7c0e040458052 0xb843f6837d0f66) (w 0x1f0c3eb84d1098a 0x27601483b1018e 0x9042bb8cf701f9 0x1c9c3c787d51602)) (q (w 0x27e3bd80c70f86 0x1e8403c809d09c5 0xbb43a486f900be 0xa402282110766) (w 0x72a04ec043004e 0x2de0d1847f0512 0x1d8c1be8cf10f65 0x138c26687ed05c2))))))) (q (q (q (q (q (q (w 0x1f5c04f87fb0cfe 0x114402f87a10df2 0xec41dd8213042a 0x2dc01483b305da) (w 0x259c3fc83bf0d6e 0x86434880c70f86 0x114108877b0e92 0x1fea02fc0270086)) (q (w 0x84402f809d16ee 0x9e0218027008a 0x259a021c51d138d 0x2002022c70103fa) (w 0x110a02fc1d51522 0x11ac318409d836a 0xd9466587a0813f 0x1fcc01480c70f86))) (q (q (w 0x6f419c40bd804e 0x3961d8854b04b2 0x39414684750d6d 0x9c3f983cd0052) (w 0x3de05e8cc30e92 0x134c033831b069d 0x149c08882e10f66 0x7443b186f90746)) (q (w 0x10941b983d90d22 0x2c042ee85e50c4a 0x9dc143828b10a6 0xecc1d882e901ca) (w 0x1f0c393878f0fae 0xa43a4877b018e 0x2f466180270fe6 0xdc163406781ee)))) (q (q (q (w 0x39201bc5e70592 0x19c63b40bd851a 0x31c3e180270fe6 0x31c3e1877b0846) (w 0x19e15a8bba804f 0xf2a063c3bf0849 0x1a42e840e58c2a 0x754118829881ef)) (q (w 0x7bc0f3829681fb 0x5a637085428223 0xfd427541ad938e 0xc3407c8930836b) (w 0x2a7a0dec3cf108e 0x2a9c21a41cb899e 0x73e24388b5135e 0x78e08780e510b5))) (q (q (w 0x2e72101caab04a9 0x271c28f81cf008a 0x13344bd811a840b 0x2e04008800f0016) (w 0x147c10280450e02 0x271c02181cf089e 0x2c042978bb08087 0x150c2678a950a3e)) (q (w 0x46e45a84df0a96 0x2ec4452852f1601 0x133c0e7cb810d7e 0x81608d84871746) (w 0x46c2438ba3039d 0x82e2a089b0839f 0x14bc37988c310f1 0x8fc13a80cb0052))))) (q (q (q (q (w 0x218c420805b00d2 0xc7c1a789a51122 0x2cc428e854105c2 0xa410585468053) (w 0x26040fd82250422 0x31d40c384e303e2 0x46c2428205039e 0x14bc3bd40299746)) (q (w 0x31d459880290eea 0x28b2014c205039e 0x159428e82e1068a 0x342428ba30ac2) (w 0x31d408d82250052 0xa610284e3039e 0x147417083451355 0x12145d185610aca))) (q (q (w 0x73c63a80290236 0xa60218a99040a 0x150c2af84851131 0x150c242855f00f6) (w 0x2a645ce84cf0f32 0x144466a411b9686 0x10e01480430236 0x58208dc3df0849)) (q (w 0x1e43904161964a 0x13520c3c21b10a6 0x59421741cf8322 0x82e42c876c840b) (w 0x8be1e78b3f07a5 0xca11cc127084d 0x6e4045801b01da 0x152c185846906b6)))) (q (q (q (w 0x6e24082eb085e 0x1962019c1470dbd 0x1db2045c0d901b6 0x1d5410580ed9a5a) (w 0x82e08787608373 0x20ac3b7424b8f62 0x95610d8208849f 0xb3416884950f15)) (q (w 0xa2629780268507 0x19fa148c3770795 0x7c64858b6b03e2 0x7ce2b281f30945) (w 0xb1a15bccbb07a9 0x58c59d40fb81f6 0x26e108809a85eb 0x1b2185c07906a5))) (q (q (w 0x93a036c223102e 0x327435586ed0296 0xb1c43e8c0e8447 0x1de461782c6849f) (w 0xcee5a686ec8663 0xd1e60e88b70615 0x1dac3c9821b049d 0xd763cf87a50f2a)) (q (w 0x4ea1b6cab50f75 0x2720b9c10f02e6 0x303a04ec4dd0602 0xa541b9cd1509de) (w 0x167444488ab0cda 0xe461ef885b021e 0x1d321dbc2f10b05 0xff44a642f185e2)))))) (q (q (q (q (q (w 0xb5c28e8be28777 0xb5c1be8846878b 0xf3e2cc82e0879b 0x10e20fbc44d03ed) (w 0xf56546838708c2 0x83c106821b1925 0x100e57e84b087fb 0x1b1437281450d05)) (q (w 0x2ccc2584145803a 0x106628884fc8823 0xf1205bc227016d 0x22fc4a343c585be) (w 0x108e16b8d00883f 0xf32014c3510051 0x2e8c26b42df85be 0x10c65d1893c879b))) (q (q (w 0x2aa2221cbc114e5 0x5c40ec445385ae 0x4ae0a3812a83b3 0x176222dc4cd0ac9) (w 0x79c02f44619782 0x79e223831680bf 0x52218bc5331025 0x35c05e41498a66)) (q (w 0x60878000817b 0x3ee035821901f5 0x11ae2b183491661 0x11d623f88d508d1) (w 0x11de1ba80ff12b5 0x12261e584f716e5 0xcba249c5130a05 0x1db43b7876b13aa)))) (q (q (q (w 0x1bb406386fa865f 0x125638583c6818f 0x4fe151813f10b9 0x130c2718c8909bd) (w 0x12409b449795b2 0x4c2024c11d0232 0x33c43b341ff83fe 0x1e9437e87f10f6e)) (q (w 0x1a8414087648933 0x8b6048822c893f 0x1ba43c9810f0ea5 0x12be0878b708947) (w 0x12de5cf895b1741 0x12ee5d08cdd0275 0x12c208ec04f0239 0x1df2268c1410266))) (q (q (w 0x125c6834335866a 0x24e0498908892f 0x1bb43ca81870f81 0x2f6410089c889ab) (w 0x4ec612803689af 0x169466b8079019e 0x46c3398629055e 0x1d643508ca507be)) (q (w 0x1d543a987030ea2 0x2ef437644eb8a66 0x13de1ef87a489df 0x13ee37b80790f3d) (w 0x1d9a27ec0d30171 0x140e46086c3056a 0x4c2286c5191405 0x13dc3c940498092))))) (q (q (q (q (w 0x149e151866689ef 0x7de25081f7094d 0x109a253c32919f5 0x29ec4e3801b01d6) (w 0x2804252401b88f6 0x100444b889881d7 0x14e61968a408a63 0x14fe26488df1661)) (q (w 0x2a04056817d0a09 0x26a419683b107a6 0x10922accced070e 0xc0ec455b98b2) (w 0xa0437d40038b8a 0xbfc0f541d98d32 0x269422d82e083d7 0x116e4588c6c85ff))) (q (q (w 0x179c46d853b0585 0xa5a161c6750ce2 0x1bea29dc5551202 0x302a2aecb53051a) (w 0x1cc33e886303aa 0x15863728069166a 0xe2c17884390a09 0x24b420442f1847a)) (q (w 0x50400e815b171e 0x75410c856111f6 0x1a459a80730cfa 0x2e3c49644098de2) (w 0x1bc400e815b021a 0x10e4452401d8cfa 0x1bec2a984510dfa 0x6040bf8249033e)))) (q (q (q (w 0x15b42e385b5046e 0xa5c11880a5000a 0x5c2e7866d0526 0x23ec2dd85dd0bbe) (w 0x1b9c0ea8219058e 0x1cc37a84e90dba 0xf6401c867d003a 0x1af44d08156800b)) (q (w 0x224408686eb0dfa 0x1bd40ea86f1126e 0x41435e401d8dc6 0x1bac217830d02ce) (w 0xb5c1748c4106ae 0x75459a801d05aa 0xf6437186f505e2 0x2554315401d80e6))) (q (q (w 0x7600e887b05e6 0x140c1a484a50009 0xba4448810d05c2 0x1bc437186e50b06) (w 0x18ac0298b35103a 0x24d2002c95513f2 0x1bc41ac835b068a 0x31b42118004820b)) (q (w 0x140c20440058316 0x1bd417886e50dc6 0x434448800502af 0x6063788937000e) (w 0x62e22d84230209 0x140c082d50e65 0x2c0c37240058316 0x10bc13b85070282)))))))) (q (q (q (q (q (w 0x1af4636854b0a86 0xfdc37e8bb71562 0xfd449b83f307e2 0xf643788005000e) (w 0x1145518b0a800b 0x606002872908f6 0xecc1d8845f04b1 0x1b8a0c5c0d7051a)) (q (w 0x173c441866d014e 0x1bc0ae85dd0bbe 0x2a1437b84430316 0x24dc37581810df2) (w 0x43435e86e5056a 0x60637888910dfa 0x921abc52b0df5 0x1c204ca61076e))) (q (q (w 0x6041ab86f90847 0x1bca0c0c6f1126e 0x5aa1abc1810512 0xad42ae8007003a) (w 0x224437e89370dca 0xd5c378810d0d7a 0xb845768b0a803b 0x152c2898515090e)) (q (w 0xd5c378801d0a8e 0x1c0ab8104803b 0x24dc00e843911b2 0x604378810d1122) (w 0x604636842f06ae 0x3ba00ec357000a 0x2242082c0f504ba 0x33720abc40b0d9e)))) (q (q (q (w 0x14440e34181973e 0x1b24150876a838f 0xd5e0ea879c84bb 0x1b222dc053069d) (w 0x71c1a5406d829e 0x1bdc0a386d488bf 0x7ee0fd822c828f 0xb1c16281eb0849)) (q (w 0x202c2ca85dd0c3e 0x1a0f5c2a10b3a 0x13a4543422d9266 0x7ce26481f28a2b) (w 0x71c5e0825b0695 0xca2aecbd90b62 0x3ea019c2a110de 0x2ee44974561829e))) (q (q (w 0x10345f3456b86fe 0x19b424e874e881b 0x1db43728a2b0b3a 0x10f40a083d90d8a) (w 0x10bc3bf8427139a 0x12a426184c105c2 0xd640348773094a 0x77426189e2887b)) (q (w 0x20440bc80d90702 0x10f63b989ab087a 0x1c2224ec9f7052d 0x8c4998053113e) (w 0x1c2405684168adf 0x13e011856f009e 0x8c056c0d90e11 0x8c384838b0762))))) (q (q (w 0x109c0af8bdc8adf 0x1dcc21e852d0efa 0xba4495415f8eea 0x26220afc35102be) (w 0x15fe170843d86fe 0x2f3448885290ee6 0x12940af876f162e 0x8c040881d00a6)) (w 0x20403e856e8103 0x57e26b855c8103 0x135e2608a3d1a0d 0x2aec0790de5)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(1,2312457168329683110406533138440232),(2,1094506665947668510),(3,133605495619790),(4,73148498570860252624437448),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(13,75264524660127115457077455),(14,123709890822174),(16,127008761307271),(17,1171591),(18,127007485673606),(19,1982578),(20,139104932995279),(22,7416311777694326096007),(25,19647221536763092773609498),(26,896308694488260742),(27,71946493676246668789299004826024402958),(29,76171477229674284435521568),(30,20771479611373918284407259527203119136),(33,139104932995150),(34,136905372786861),(36,66498963705985443386523794),(39,133605360787520),(47,60486364449180741304786930597185806368),(51,96718677764131256539545629),(54,34155069282443883503108113),(55,10470228001),(57,46),(61,1035949424961503432),(64,8966176092193004052544),(65,1139544310682984601),(66,4612203982417885093917),(68,67706339931539487696470152),(69,131951529902192),(71,71334740848004539675189385),(73,72543814246061062153666696),(75,1121522763401855126),(77,9335137998015349202993),(78,61146921975065661993044060364001869858),(79,50180425894265383641185104880162127906),(83,940939013525403965817992208413),(85,584374197506482051782802645132),(86,83022390018112),(87,133606300934298),(91,1085494515131949201),(93,1080949679992578107),(94,136905305669785),(98,1117024664419352673),(99,106394622720004823525343257),(104,1040451924338589843),(111,8929264588548772438173),(112,16644882661),(113,136355549855856),(114,1292583126337929242),(117,1062978718233239690),(118,119857237147681),(121,1445717610041507888),(123,43223045924703183296651290),(125,19647258389713345988214801),(126,11585361481450729627674),(129,136905372827849),(130,815239503753166984),(132,122407096840658888262115334),(134,1026944424931295389),(136,1414190210337841178),(140,14631010459),(141,12987070831177367224352),(142,119857170497679),(145,1032515439619671655611281924127),(146,720662262310920328),(147,8486529218331325087944),(149,19647221500728248306376718),(154,1117019161760940129),(159,601676641603635984366515249166),(161,76171219020334487509377181),(162,10470162465),(163,1080949679992610849),(164,1080990363399692385),(168,309514329630174494103362068497),(170,309519165923766780676683456544),(171,1139534415615557660),(172,132506923385005),(174,1441214007528095776),(175,139104933011676),(176,4746638510286148659715899820072974),(180,1121530463070601422),(185,2312459644815663473041492838440974),(186,125359426855112),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,299613830707999702000601530415),(192,119857236664347),(194,14905419600110310195234),(195,279798327561762288056119066655),(196,74962367019223544285446278),(197,136904835915929),(203,194621209362531),(207,1324114368224616454),(211,126455112851590),(213,1360215733547810830),(214,1121530463808798926),(218,626470808782878218963889397966),(220,1441271737995706424),(222,344403642784541989143871934271339628847118),(224,5534505157856636559374),(225,127008761061545),(227,139104933011625),(229,1139543211641249949),(231,9335174029561348718773),(232,1121530463741853896),(235,8377647825138995449960361045000223),(236,1116976274834137118),(238,11544125578),(241,27506087995559712257204238),(242,131956429406266),(243,57491484122092335728539755907505143818),(245,390660774542806199975480254115423709274138),(248,139104396075234),(249,1139539913509404845),(250,11621863147636018077725),(251,1058470170803470504),(253,8855234387633123737736),(255,76170444013849974603464852),(257,557105359801759038414996586510),(258,15100780697),(259,94902890714776554564698127),(261,1080925489327235099),(270,940910601039015841510602686524),(273,15033630753),(276,68010194853071508699709608),(278,1094496219311980698),(279,990912328638890130),(283,1378164161628233746),(284,1035953273721962696),(287,133052988022930),(290,16309248147),(291,126458870571104),(293,1080983764852793371),(294,15032860705),(295,309520072249192106574746091552),(297,517249969341432039186687935647780430217282),(298,11142342363015744405542),(300,1121512318041374870),(302,927827290380279867),(303,9298280542513911357651),(313,1622183),(321,199027308986435),(322,815239504021627030),(324,1982567),(328,1558361475654434842),(341,1080992561818869790),(342,109416679050661412314103857),(347,8892321555856307388570),(350,1085466478122246202),(353,115154648939325402485588016),(361,14794739153262386675778),(367,139102919499930),(371,1837524727892598790),(376,133606367944851),(377,13892722823),(378,7416298266895443984529),(383,76473450448206100000374941),(388,7583834161),(389,12322780866295170981919),(391,76171218979794943164678300),(394,7343049349592778218679346689310730),(395,126452830773345),(396,12175328519691929477130),(407,4746638510286148659719198354956302),(408,96723363809133163582980128),(409,8634067138824709456076),(410,136354475212833),(412,1080992019109970070),(413,1135030266030170142),(415,1053962164874338334),(416,307042076882487431396084695084),(419,23879015370789649801011222),(421,76473745663674068514472104),(422,136354878717985),(427,8634004010904221769771),(430,41875550200192758054972048994059280416),(438,15369764897),(441,517286689366230118061172669833153459150879),(442,10551803340134145040398),(445,1094504467595583690),(448,1026934528185385107),(455,73148498570856949995421830),(456,2535585955985303143781221217329166),(457,34458075608697675058839570),(458,1745043),(459,14020088509750529499165),(461,1094503917571096746),(466,66496823744058005491163275),(468,119860391796882),(469,1058466873409249419),(475,15503843467),(477,9335169527061702992077),(480,1012654900665982928595003195398),(482,1139547609620979900),(486,1135039612953886941),(487,125358554316935),(490,8966171582544116768918),(510,91282754871937933362118670),(513,9335061428024181473313),(514,123314123386405014953541657),(516,1892559),(518,1139544310683238557),(519,309512515282083774287235506190),(520,1277985),(522,14508844018487257410486286),(523,16309248150),(524,1139547611231699154),(527,1053963273782313099),(528,1622169),(529,133606166733018),(536,1117025214578606280),(538,16242262243),(540,15705358563),(541,16242229475),(542,16712098005),(544,123159127662650),(545,1135044011537268957),(546,136905372786869),(553,126458669998286),(557,8707854107418469433483),(559,9335174031210213441708),(560,76171514204273412019036360),(561,708169410360348741612343779360),(562,8670987639219748421766),(563,1121523866068074697),(565,9335174031760976093372),(567,13577348635934797389872),(570,132506654916777),(571,18136064199188913963900942),(572,1621361843598065703),(580,60154584807748857885839356254906302490),(581,1080992019110232232),(582,76171477306278366437531848),(583,9150666051479267508390),(585,9187573050424696651975),(586,27808651527870649867649038),(587,626470506330030860124707995828),(588,5111746641952664290868051273179168),(590,37783211921946417352228890),(591,1116976274834145337),(593,119860592492571),(595,8412701699742826209419),(599,104576031409769848825667615),(600,15033663521),(601,9150620974240502358075),(602,4237577169922119083631047376055497164277121058),(603,539789007449265794708884676622),(605,10552519480644684996622),(606,1058466873409659027),(607,7383693401798483610300883088785451),(616,8265132240304329556001),(618,4868332964277222529890815106695200),(619,76473450479738995382894798),(620,1135039063399170220),(627,1085497268139040913),(629,296760454659185583062250184679708034334751),(631,1008919572671488015),(635,9298140911124588765262),(637,1080977167783157775),(638,7748434236364347834515),(641,138548934615101),(644,277331515939561726010775109666),(645,123159932780577),(646,1139544311152943261),(647,19940793260981850140194676532354359330),(650,1135044011469906035),(651,139104530112690),(657,9335156008563756302517),(658,9335169527061367455956),(659,37782916774043986778521632),(660,16644882496),(664,139103053766856),(666,13577348638134156230704),(667,76472970792327787375550618),(668,1094503916765421707),(669,37782916774041237999403034),(671,9335174031210683383981),(674,1139547611231748280),(684,133606435160283),(685,8276094665860160089353458796740640),(686,1035883994690215951),(688,2398346971400487780369),(692,14351864145614343323654),(693,1094498968560287878),(694,14499438098204019736582),(696,14315123789751604543522),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,19948530510337430280814598),(701,3514655),(702,3547451),(703,1121529913180520648),(705,13893157003),(707,1765424249612419078),(711,14206428078128464511811598),(714,3416349),(717,309517654212945806846964482062),(722,3547423),(724,14647165183078376472610),(725,66497856824778177679360139),(727,219910379552870),(728,139104933011640),(731,155186539809360769894013406616960666820642),(732,128657491878089),(733,19647258394225192691089440),(735,3481903),(737,3547439),(738,34458075442046894512341010),(741,4427745561524495081490),(743,3383611),(744,32340979549718945017839630),(747,1711498158918041660),(749,80273610948675),(755,3547457),(758,215512333041766),(759,14647165200672710262850),(760,222109402808422),(761,14942313105852063088706),(762,15052993570294320398402),(763,1445724207648178236),(766,3318091),(767,262466865186225991416331452422),(770,3481935),(774,15503794326),(780,15503868111),(782,80273610948709),(785,127008761258150),(786,3514721),(787,3219811),(789,80273610948638),(790,1035908187906162790),(793,2957607),(795,277331515939597768003812868140),(796,34156139382775536758947882),(797,136905372786737),(798,1562807901146923050),(799,139104530219221),(806,139104597278781),(807,10551803340134145040406),(810,297140974714950986839901093940),(812,1080944184179867760),(813,810742502202245148),(814,1116972981198831736),(816,15503999111),(818,11585118278274758623261),(820,132505983885488),(822,3416445),(823,11585118260681968443421),(825,37783396411922745173442592),(827,3383659),(846,684627416971264024),(877,136355147202666),(879,11806208973589243494429),(880,128108541395150),(895,127558852821199),(896,136905372827879),(898,80273610948666),(900,80273610948672),(903,927821796849270862),(905,981864992377716826),(907,1008886590141939808),(908,76473708761179824573808840),(911,11585118263981107462170),(914,15503794329),(916,1121529914053157045),(918,15101288653),(920,1135006073687965820),(924,123615100291544634567647238),(925,11806479223652350337056),(926,15100780689),(927,1135039612953886923),(928,1026942225236975816),(929,14094557385),(930,122408351372412926619615298),(931,1121528813870399695),(933,1085497268340605066),(1023,16309248198),(1025,131951059410991),(1026,1925349),(1027,1117015866715603057),(1028,1117024664017289336),(1029,3383583),(1030,2629919),(1031,1445673074652561430),(1032,13892935819),(1034,114859759342597481028821024),(1036,9150666047626010296409),(1037,10551947470165694996502),(1039,1292568830941724704),(1040,14094557319),(1041,1008859099196284955),(1043,3383599),(1044,1035947767907999771),(1046,133604555956371),(1047,1080990364070625377),(1048,131951059804190),(1049,16309330098),(1050,594245071879327059109264850984),(1052,116012369920151),(1053,15503843530),(1054,14020610932255106760753),(1055,13893181579),(1056,13892804747),(1058,129206509478030),(1060,512550096525354522710328467478),(1061,2515288693821595256373964144181282),(1062,1117015862554853489),(1065,11806425149669892284448),(1066,2482463),(1069,10551947470165694996494),(1071,11142315338119512449038),(1072,119857236893723),(1073,15033565217),(1075,5301854223),(1076,1135043461982617785),(1077,14508844018487257410519054),(1080,309514328670813196232205615135),(1081,995363693812990016),(1082,139104396075240),(1084,19647258394216945615552526),(1085,129206508986507),(1087,2892097),(1088,707150362641645626),(1089,3383643),(1090,29319845736440270149648410),(1091,2842939),(1092,3416379),(1093,2580767),(1095,1134987379708313724),(1096,1139536065151606984),(1097,16309305491),(1098,19647258394225192422604814),(1101,14315123807345938333762),(1102,29319845722916825407553568),(1103,1794195),(1104,139104396050637),(1105,16644980800),(1107,11584848044704326213661),(1109,3416411),(1110,9335142499415752450266),(1112,15503843470),(1113,13893181582),(1114,139104933011688),(1116,139104395829424),(1118,113813211955339),(1121,1035913683047817277),(1124,19647110820264355939139598),(1125,74957828291418468139728920),(1126,127558852591751),(1131,126454307012635),(1133,3481969),(1134,1135030266030686301),(1136,94905289007684416478355482),(1137,11806208971939372072977),(1138,1026942225773822109),(1139,13892698247),(1140,101716705247376),(1141,981863891188064346),(1142,37783211921949166198521888),(1143,905332389169143944),(1144,9298244509316563935374),(1145,132506990739505),(1146,2089335797133173826439968242941962),(1148,11142315338119445266446),(1149,19647258394225192691040270),(1151,136347495784491),(1153,129207784136843),(1154,129207314800782),(1155,129207784038539),(1156,131956429406352),(1158,1139544862318485724),(1159,9335079442422691348680),(1160,13893189833),(1161,3481963),(1162,32644945066126123295170586),(1163,139104060407989),(1164,1080987070502649946),(1165,3416427),(1166,76473450484245344258850973),(1167,1121528812594921645),(1168,16980386011),(1169,1058466323049865370),(1172,14020088508102268911676),(1174,13893181590),(1176,23879015370781403396653070),(1177,133605361270938),(1179,1026944424931451080),(1180,74962293200719308108980422),(1181,702630265642000443),(1183,103915929870492),(1184,1094495670428213395),(1185,16980385949),(1186,58828167438379),(1191,15503868039),(1193,14295441555),(1194,1990803),(1196,1099011915513651410),(1197,1292566082363932698),(1198,11806479192865420607517),(1199,9003002016999626956948),(1200,13356005721448725102666),(1203,136905372786864),(1205,68916557171886655438127242),(1206,60452784991338113027678348),(1207,127007687565462),(1208,12765709902292852490266),(1209,1139539913509396685),(1210,1139539913509298381),(1211,1121529914053189863),(1212,139104932921525),(1214,14020646961052125724729),(1215,132506655146153),(1217,9298280541963685626060),(1218,1720499),(1219,626472924366164552817562976456),(1221,27808651491857247890653210),(1223,127558852616358),(1226,309517654397557380915957006361),(1228,130306826453197),(1229,37781330205425513064038426),(1230,15100747921),(1231,126457931743432),(1234,1139536064882999453),(1239,136904701657257),(1243,15906644173),(1245,15101239453),(1246,133605361311945),(1248,139104530219189),(1249,136905506963637),(1253,129758144356491),(1254,125359426699421),(1257,94904624852840169098043423),(1259,8892312527214696603738),(1260,136905506832565),(1261,11843219566322291834911),(1262,9298276039463033012434),(1263,11806208973589042167833),(1264,1139523417747366029),(1266,3514715),(1267,122105197422654854925770786),(1268,11806461196059701379097),(1269,8707921672962785788108),(1270,11585483105583132950578),(1271,616566985867709920896671514656),(1272,123709823361169),(1273,120960977551507),(1274,15101173963),(1276,1695879),(1277,1032515441575152628765896966170),(1282,1878069771875614780),(1286,8596975459854200217740),(1288,139102986313901),(1290,1139547611097555175),(1291,4612208486017445355549),(1293,1139547611030405333),(1294,1292568831210225696),(1296,16712097973),(1300,63140865388219903370051416335550316610),(1303,1022604971449958754996294475818),(1304,120960977616923),(1306,76473745632148873740386504),(1307,1228883),(1309,1139543212648267957),(1314,1135043461982617789),(1316,1085496717980950733),(1317,133055538430150),(1318,133056410894537),(1320,132506655146185),(1321,136904701657289),(1322,1094507216374653129),(1324,127558852591785),(1325,16309198998),(1326,73450951463264434129682638),(1327,623996742166823858302160109778),(1328,1892487),(1331,117570471193471488694116358),(1332,132506655015113),(1333,1139543212648186057),(1336,11806479192865622130720),(1338,98967590600762),(1342,19647258443765338347929626),(1343,11585037196439035723823),(1344,98416425255046),(1346,76171514204273961842016477),(1347,1135044011537342665),(1348,1139539913106604205),(1349,1121529913650503881),(1350,133605831172274),(1352,11806479192865622065184),(1353,136905372786914),(1356,16980582581),(1358,616566985867709920896671506464),(1360,126458467917914),(1362,16711999657),(1366,6493961063209630810252),(1367,127008761307302),(1368,8966158076695788814540),(1371,133605831172243),(1374,15369625702),(1375,16712007833),(1376,8412701696994047139994),(1377,133055538389193),(1378,129207784661199),(1379,129207784562827),(1380,127007486197961),(1381,129208120205519),(1383,123315045737123898500644930),(1384,34458075464564892649193490),(1385,15638012054),(1387,1121528813870399654),(1388,129207784546474),(1390,131955220938810),(1391,123159127375905),(1392,131956429406272),(1393,113259361722383),(1394,123152886259776),(1397,9298276039463032750258),(1399,131956429406238),(1400,125907906732129),(1402,113260167282715),(1403,131951865233435),(1406,1139531116342124698),(1407,113253993013263),(1411,79171347406906),(1413,98967590600734),(1414,79172421148702),(1415,98967590600768),(1416,79171347406912),(1417,1094503917571063974),(1418,1094503917638443174),(1422,131951059804218),(1424,1080983771161567322),(1427,1139543212648366256),(1428,16308682899),(1429,131955220553792),(1430,990912328102027403),(1433,1843233),(1434,932325396946477086),(1435,133605831221461),(1436,1085466478122246174),(1438,1121528814205984944),(1441,16712081577),(1442,1139547611097038878),(1445,13355929156955920621615),(1446,1135026959375114270),(1447,16309305557),(1448,129208119345182),(1449,15771574302),(1450,15571148998),(1451,136905372278929),(1452,136903292166328),(1454,123709756276893),(1455,68009493840745369252798522),(1456,139103321694361),(1457,1135020365459718241),(1459,37783396411922745173434400),(1460,1116971880479072335),(1462,9298240006262598221958),(1463,1116991675178483832),(1465,13355924648408021327914),(1466,129207314800775),(1471,128103306305670),(1472,124806650757288),(1473,1026919682631073959),(1475,134156727894235),(1476,16309248135),(1477,1012654900665982928595003260938),(1478,123150604156945),(1479,10133684248),(1480,132506654736553),(1481,127001244287006),(1482,136904432885932),(1483,133605361016971),(1484,1053941280395296874),(1486,927840490828922958),(1489,1974501),(1493,1008905284121591904),(1495,225322920576877649162462814222),(1496,1035926881885814886),(1497,15571149001),(1499,133606300934345),(1501,11806425149670160719904),(1503,2398328957001978265617),(1504,2040037),(1506,1121528812594897041),(1508,120410415964299),(1509,1139539912234213546),(1510,1085496716705767594),(1511,1085496717511073962),(1513,4206308057702352912402),(1517,10551947481162623221791),(1520,1360184397399375886),(1522,122406174417886809864421391),(1524,139103321718941),(1532,6368958896100940945220405467365416),(1533,1139543212648317117),(1534,8892109854235006476430),(1535,101167016362023),(1537,16712007737),(1538,15101288605),(1539,86441553765684210439553055),(1544,1414224295265525786),(1548,1002758937318736161087940681743),(1550,10551893420373096783894),(1551,136905573703833),(1553,16175128777),(1556,23878683284360327426474001),(1558,104576695564622343550132250),(1559,9298239962829606625341),(1560,1121523862443753616),(1561,123314123386407213708361757),(1563,10588994084000590200861),(1564,8043708243427744768027),(1565,91276150149420264703877134),(1566,1059696320886729280101571313679),(1567,136905372786872),(1571,126450683093025),(1572,7637672708777528352904),(1573,66498483964537087903039633),(1574,66196547657538609962229900),(1575,264946673867810079443064709137),(1576,8080601732130087682126),(1577,136355146301483),(1578,136355683876942),(1579,9335174031210683146397),(1581,132506654679185),(1584,131947905540154),(1585,136905506594969),(1587,8855491110951476633678),(1588,131955220553786),(1589,104580717454789893650120730),(1590,16644882462),(1591,1080962878159519856),(1592,539769061058762446553242501160),(1593,9298212975316300472413),(1597,657601420891791393),(1598,7416311777693990502540),(1602,11806713413031996907552),(1605,309517351944682983435171766286),(1608,94909975115782900746747951),(1609,1080992560945946667),(1610,113253590360079),(1611,128658296430698),(1612,8966171583096624423118),(1616,981883686357368922),(1617,871584749913088801011032358944),(1618,1116976276981882938),(1619,9298275989428407902297),(1620,9298275991627162722397),(1621,9298086840441269624910),(1622,9298239962829606887517),(1625,9150517390904753438840),(1627,86445796863591736867545110),(1628,1135026961186545691),(1629,132504910127280),(1630,16644882490),(1631,15234949258),(1633,16644980966),(1634,136349106462736),(1636,127008291545227),(1637,15503843478),(1638,1135035757279698987),(1639,1117024662808625249),(1640,136355548913776),(1641,131956831314032),(1642,133056343687246),(1643,86446239810629487265308694),(1644,1720391),(1645,1134986279256989793),(1647,74961481197161656525832312),(1652,136354878668890),(1654,133605428519114),(1656,2312459644815663563120083462258719),(1663,138553901154425),(1665,94909827478717237681414170),(1671,32342160285471893740584991),(1674,12765561280206010277919),(1675,136354878570574),(1676,27808651527885493341773846),(1684,128657893703713),(1687,7181131819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177440588d70275 0x50436887e900ce 0x30c2033c6f3085e 0x241427284c5011a) (w 0x1f8c4c184850206 0x1f8a2b7c42f00ce 0x24143f088f102aa 0x1a42b745818fd2)) (q (w 0xf6421781410b02 0x1f2c1f9893707e2 0x1b441fa87e9056a 0x1574033456f87ee) (w 0x15bc3cd83f707ea 0x155c254810280cf 0x141c16285df0cda 0x5042a5854304ee))) (q (q (w 0x19c3f1842f090a 0x24dc3f486d1056a 0xf643e583f507ee 0xad608783ca80cf) (w 0x155e10c806b006d 0x1fa2235c51108d5 0x1f243de875d007a 0x203440d455d8f12)) (q (w 0x204402d456f94e2 0x1f4420831f00c2 0x160643f8a7080b7 0x2b5a2c2c4271211) (w 0x7722c5cb831702 0x5665e6831d02b2 0x77611280631559 0x163616b837f133d)))) (q (q (q (w 0x1c222c8c0691089 0x18742ed8013007a 0xeba2cbc88f0cb2 0x1f122ccc2e10926) (w 0xcf4425459f86ce 0x168e4458374867b 0xf0420245a78cde 0x2b606d80ac8783)) (q (w 0x16b6358852d0d71 0x1a722d9c73d0cf1 0x30722e3c82d107e 0x1a9c34f86a3186e) (w 0x1a5c20b80cb0282 0x9dc34c800707ee 0x1214543842f0a96 0x1aec3578427024e))) (q (q (w 0x171c54345cd8b5a 0x2574080880e8ba7 0x32c0a086a30d32 0xe9c1d8854704ee) (w 0x40621784270742 0x27d41ac808d02d5 0x1a5c08082e1061e 0x174c0ba810d0d52)) (q (w 0x1734213842f13f2 0x23635d86af0b5a 0x2d52080c7ff0845 0x404525893708fa) (w 0x40621383af0742 0x9c542852b0d71 0x40417689370846 0x23604686af084e))))) (q (q (q (q (w 0x40621383f50845 0xfd400389f90b8d 0x1abc04684271122 0xc3c14486b0861f) (w 0xe86490808c8513 0xa2404686af1159 0x2ac2046c30f0742 0xa261db800707e2)) (q (w 0x1a8c15089430d2d 0x1bc06f842a861f 0x15e21d0c6af0282 0xa5c00a803f046a) (w 0x193c1ba866f076f 0x37c213442381fe 0x202c2e784230d2e 0x1aec151815d0bba))) (q (q (w 0x1ad435786a50d36 0xe8434c86a3011a 0x108e013852f0d62 0x193c1ba83b70529) (w 0x5742ee880b0b9e 0x250c34b82a101fe 0x14bc35883a10846 0x23435a86a50d36)) (q (w 0x1a8401386990d46 0x1bc0a785b28743 0x1a0a7c6990d46 0x101c1fa8289004a) (w 0xe8453086af084e 0x1aa406584168513 0x1aa21dbcc07183a 0x186406583871036)))) (q (q (q (w 0x202c1db86a71996 0xa2435d8a910bba 0x1a64351869f0436 0x1ad41d0814f0d42) (w 0xf6468a4289811a 0x32c1d88377084e 0x1a8434c86a91036 0x101e441880b029e)) (q (w 0x32c49b8a310271 0x101c1c38417137a 0xe8434c86af1016 0xc3c35d4407829e) (w 0x101c2ee8a911776 0x53c35086a30436 0x29c2187c08d0d6a 0x1ca203c2a312fa))) (q (q (w 0x99c2a5430f861e 0x1a9c1db807284cf 0x1a8434c880b061e 0x143a1dbc3a1029e) (w 0x3fc08f84b5073e 0x140c5488a710aa6 0xfd41fb86bb0d2e 0xf64093800705f6)) (q (w 0x164c335830f084e 0x53c14483b70bba 0x1a6c35083a109d2 0x1ad435786ad0d4a) (w 0x23634c86a3011a 0x178c2a888db0a69 0x9a08fc2c70586 0xf7444d41279626)))))) (q (q (q (q (q (w 0x11ac013414f87b6 0xffc1fd8ab08513 0xbee54680268587 0xd62091c123004d) (w 0xfd41e9430f891a 0xe864ad8374873f 0xa521dbc505004d 0x24da152c2a50466)) (q (w 0x9a211c007176e 0x2ca4013442b94ba 0x114394858a88d7 0x12d621784b0891b) (w 0x2562282c10f0e3d 0xe42287ca5f0a36 0xe1c013451b8546 0x8fe274823e870f))) (q (q (w 0x9a11dc23b004d 0x13fc01345198a32 0x1406280802689ff 0x10d221bc437004d) (w 0x13e4013443589d2 0x1446288802689f3 0x9a1bfc37f004d 0xe1401343838706)) (q (w 0xe361c68026870b 0x9a1c5c38b004d 0x8f401345138a26 0x14d627488a2847b) (w 0x10ea2a3c933004d 0x2774013443b89d2 0x164e4ec80268af3 0x14922d6ca5f004d)))) (q (q (q (w 0x13a4525452589d2 0x171e31f80268b67 0x9a2e6ca55004d 0x13a454240838106) (w 0x176654580268ba7 0x9a2f0c977004d 0x13a4526437b86f6 0x17a63ff80268bc7)) (q (w 0x9a2f5c955004d 0x13a456145f99442 0x18264a080268c03 0x9a221c4e90885) (w 0x2bac013460b966e 0x18465c480268c1f 0x9a309cb87004d 0x15140134615969e))) (q (q (w 0x18665cb80268a8b 0x9a057c0af004d 0x16c40134417882e 0x18764e080268b63) (w 0x9a318c9c3004d 0xe6c013463593f6 0x18fe2748cc28737 0x3152322c4e919a9)) (q (w 0x2564013464789d2 0x193e44980268c93 0x9a32bcab7004d 0x13a41dd45178a2e) (w 0x6260c480268777 0x9a1c7c4e9071d 0x1c0134245848a 0x197e64c8026800f))))) (q (q (q (q (w 0x9a331cced004d 0x2ac4013466798ae 0x118627484608cdf 0x2212fc4e904bd) (w 0x1064013400989d2 0x19c645a80268833 0x9a0dac4e90369 0x1ca40134679962a)) (q (w 0xf561ea80268cf7 0x9a33fc833004d 0x1401344938926 0x14fe29f8026800b) (w 0x9a1a5c34b004d 0x1564013445f88be 0x8b611680268ab3 0x9a286c50d004d))) (q (q (w 0x14e401341c7838e 0xbc617880268a73 0x9a09fc13f004d 0x13c013440d881a) (w 0x16662cc8026809f 0x9a0afc15f004d 0x15ac013443d887a 0x1a4652d80268ad7)) (q (w 0x9a2c6c58d004d 0x13a406f40818102 0x406080802681bf 0x9a274c57f004d) (w 0x108c01342c38586 0x123624680268847 0x9a2bfcc63004d 0x2ec3b040278a1e)))) (q (q (q (w 0x1d3c4e987768177 0x152a287c76d0dca 0xa3405e86978316 0x122618984888d3f) (w 0x16aa0fac1f50cc9 0x133429145ab80aa 0x148e0ca85650ac6 0x18c22b1c4ed0aa1)) (q (w 0x1402332c67b0872 0x7e415f40b38166 0x8442548526857f 0x1abe1fb80068d4b) (w 0x139a0abc1570acd 0x26940e54567890a 0x1ade26781930ace 0x3ca201c39f0805))) (q (q (w 0x28a2079cbbb0436 0x19ac21283650772 0x24ec3bf46bf8c3e 0x55c3ef46c18a06) (w 0xb6414d82a30542 0x23ca0abc44d089e 0x86c3e9844d0896 0x17444f587ce85b3)) (q (w 0x1d6c03c8157021e 0xb7422486ff0f32 0xb643d5844d0896 0x63c5858b0f00e6) (w 0x3820abc1950326 0x184a0abc1571782 0x11240ab844f0a56 0x2bc20abcbc10fb6))))))) (q (q (q (q (q (q (w 0x1eec22584490dfe 0xb665d187d302ae 0x19fc22582650a89 0x2bc2070c2d901c2) (w 0x55c3dd852f157a 0x3860708ba30fa6 0x1f3c039836d0079 0x1d6c0708731100a)) (q (w 0x63c5878787087e 0x55c3dd8193032a 0x1c5a070cba30fa6 0x218c03e815798f6) (w 0x18ac0298838831f 0x109a00fc01f0162 0x7c1ad4005800a 0x10bc431401f875a))) (q (q (w 0x206c08780e48327 0x656297875c81cb 0x394389852f070d 0x1a74316814b0e0a) (w 0xc342c18709004a 0x32c4fc80d706aa 0x7e00f80b106ee 0x960268057025d)) (q (w 0x7a026c1630749 0x140c3a7401f875a 0x6041e340578d82 0x9425840b191ba) (w 0x14440e840258282 0xb6600f874281cb 0x273216ec3491395 0x121c2a5434981c2)))) (q (q (q (w 0xb8607082e086b7 0x25aa1b6c0e11121 0x3842d643a581c2 0x460708010875b) (w 0x2a007c0e1001d 0x3842e9400b81c2 0x11260708a34887f 0x2392225c0e1130d)) (q (w 0x3844d2444d81c2 0x121e070890e889f 0x2472281c0e10e81 0x384560458381c2) (w 0x174607087188b5b 0x14da1c0c0e10701 0x384337453781c2 0x19be07089368ba7))) (q (q (w 0x6f2086c0e10219 0x3840da41bd81c2 0x8e60708238836b 0xd2a1e7c0e1079d) (w 0x38422f434b81c2 0x5d6070817488bf 0x6a17fc0e105fd 0x384253401b81c2)) (q (w 0x125e0708496894f 0x162a2ccc0e10b31 0x384211458b81c2 0x13a607084e88847) (w 0x37a161c0e10585 0x38401340df81c2 0x386070848c804f 0x246c24d81d50ea1))))) (q (q (q (q (w 0x123616882cd0b7a 0x1236246885f0ea1 0xad616782cd0569 0x184c17083a70ab1) (w 0xe9e21b85cd1492 0x1b9c0a9842f0f09 0x109a24dc1410ed2 0x156420f45cd800e)) (q (w 0x227c17685db0cde 0x19fe1c3894f0bd2 0xec4274826b16b1 0x1e4234ec3870e5a) (w 0x19fc3c4869d0a5a 0xfe61fc844a8cff 0x151a34ec5eb0bb5 0x1cda360c3291082))) (q (q (w 0x54c20b80cb068e 0x1da416682cb0dce 0x1b043c0867f0f0a 0x19fc30885da8cff) (w 0x2d0c07045db8bd6 0x19fe1ef867281c3 0x1141a581bf0a89 0xd2e23d867b12ce)) (q (w 0x1b9c0ea863d0569 0x1b9c24d81e28a8b 0x1b3e1ac87808c7b 0xb3c16680690c79) (w 0x18f63a885db0f06 0x18f4367832b0d39 0x1e2a31ec78113f2 0xb44166863d0a8a)))) (q (q (q (w 0x1cdc2ed87830ea2 0x1814185873685a3 0x176c3c182b50c2e 0xb3416582d10ea2) (w 0x14bc3c442b58dce 0x1a445842d1856a 0x54c16782cd03c6 0xb443c287690dce)) (q (w 0xc9c41d82d08a8b 0x15163a885450f06 0xe9619083a507a5 0x18342d6844d065a) (w 0x3fc3c186c70bb7 0x32c49881e301f2 0x15143c0834700f2 0xb3c16682cb0ea2))) (q (q (w 0x1e143b486e702a6 0x86c24642cf85a2 0x14ac3c8448d8ed2 0x1a4246878d0e8e) (w 0x10d4168878b1162 0x2cf22a2c2cf056a 0x2b5c254819917c2 0x170c48d878d0506)) (q (w 0x181c301848d0f22 0x1e0418580790a56 0xb3c3c584350a8a 0x1b9c15a82cd0596) (w 0x1b1a141c73705a2 0x301c1ba8783180a 0x181c2d282830ea2 0x1b9c16682cb06a6)))))) (q (q (q (q (q (w 0xa0c03c86e68507 0xa0c20487808507 0xa0e16887370936 0x49a15ac4370c15) (w 0x9cc09342cb834a 0xb36215842684e7 0xb34175831d05c1 0x10dc305837b04e6)) (q (w 0x8ec0d181f6859b 0xb820d1c4370cf2 0xad615a82cd136e 0x9ce15a82ed04e5) (w 0xad614180cd1715 0x244c185845716e5 0xb3618986170c0a 0x1dba167c52f0ee9))) (q (q (w 0x10643bf8971084e 0x31ac00383770a52 0xd44372810f059a 0x124421c87750786) (w 0xb3618981d5059e 0x2c3a168c00702bd 0xbae2648a99154a 0x13a21a9c9bb15c1)) (q (w 0x21424a442b8bb2 0x43c362841107ca 0xb841a9874f0dca 0xbac3bf83c30bc6) (w 0x1cd457f842b098a 0x110a1a9c4cb0812 0x115e1d5844d0902 0x4ec2ce866d0ac5)))) (q (q (q (w 0x104402b80ff0b4e 0x227c38484570d8a 0x1b9457f83530eda 0x1d3c175877f0952) (w 0x132c215840914c2 0xd4e5528b0f0e6a 0x30fc26c89b715c1 0xa1c0c882eb0812)) (q (w 0x7e4115419186a6 0x287409c42eb92da 0x10ae40f813a86a7 0x159222bc37d05c1) (w 0x31c34c448d889e 0x126e4ad8138818f 0x126a262c4830cf1 0x36406844cb821e))) (q (q (w 0x56e0ad88e281a3 0xb2a26cc60d05c1 0x193c0bc42cb85ee 0x131c1bd83250a8b) (w 0x10dc2e384d915b2 0x15ac1d645638596 0x15ae21b800d0716 0x24a26cc69109b1)) (q (w 0x3c0d181c30392 0x10dc48382730c1e 0x83c42a84ba8347 0x16ac02b835d00f2) (w 0x141c522826309a2 0x8ec24784ff0332 0x130c5a881a3031a 0x2b1c025822d00e6))))) (q (q (q (q (w 0x15402c81db06f6 0xb6c165856b02f2 0x10dc26c8ad9039a 0x6ec049405984e6) (w 0x9cc00784c5036e 0x130c3188437120e 0xc940ed88b10942 0x136456c89070096)) (q (w 0x15142b18059086e 0x10dc26c8ad90596 0x306409c404b882e 0x28ea02cc283027a) (w 0x1464324409389ae 0x24c24b4027804e 0xbec327817a8127 0x2b4c4c741798a5e))) (q (q (w 0x4940e280f0831b 0x166a0b2c0bf02ca 0x1fdc37b8147185e 0x20541a18508828f) (w 0x30bc39181470242 0x6c42ce866d0b2a 0xcc436a87f712ba 0x1bdc09d880b0bba)) (q (w 0x1774198814703da 0x48637b813b1016 0x341c4808b0761 0xb140d88bf8828f) (w 0x68e2f3857d058e 0x11320dbc21111f5 0x4820ddc0990062 0x34c23541c595ee)))) (q (q (q (w 0xc4c25f8b728393 0x7b65ca85b083b7 0x15d2131c2830ae5 0xa0c2f743258506) (w 0xb4e14182d28663 0x226a1a1c2830be5 0xa0c2fa435d8506 0x123e141856886f7)) (q (w 0x94a24bc2830ad9 0xa0c32a42538506 0x42614181088943 0x23d225fc2830e71) (w 0xa0c2db44c58506 0x1366141863689af 0x5fa284c2830e89 0xa0c567417f8506))) (q (q (w 0xf6141803c8a8b 0x299a2b4c28317c9 0xa0c1a0456b8506 0x15b61418c328683) (w 0x101201bc283006d 0xa0c0eb44058506 0x156e141855a83af 0x155a0f5c28303d5)) (q (w 0xa0c0a745578506 0xf0614183c0829f 0x4ea141c2830d7d 0x15ce2ee80f91016) (w 0xb1a0a4c4db0291 0x5543af45759876 0x5563a787610ece 0x1bd434680fb0eed)))))))) (q (q (q (q (q (q (q (w 0x19f410c81aa8afb 0x129a0d5c0730dca 0x1ca253c3291222 0x129c37988d70ac2) (w 0x1dd434587e90546 0x2f24360852f0eba 0x3ec37644a79992 0x1a3a2cac76f0d12)) (q (w 0x1de43b086d50256 0xb7c29b83548257 0xca642084a70652 0x11921aac14116b9) (w 0xca40be8329097a 0xe1c1e9446593e6 0x1f1c0a9877e894f 0x54a25ec6fd02a7))) (q (q (w 0x23320a9c6fd1666 0x272c0ac42f785ee 0x78456841598986 0x10414a41e18362) (w 0x4442aa40418526 0x92c09c41118552 0xf0c0a685891016 0x82e10586f68a6f)) (q (w 0x6cc1ee83db1069 0x187c164842503d2 0xc0c40582510bba 0x39c105813906a6) (w 0x1bdc0a6853701d2 0xce2074c779077e 0x1dda0a6c671038e 0x123c2b841b3928a)))) (q (q (q (w 0x2dd41938464838f 0x82e5c081f683d3 0x4e2128c52f0c59 0x113c29143039016) (w 0xdbc0a743398572 0x148e4f3807287bb 0xa1e143828b1941 0x14de3b6810f0e9d)) (q (w 0x4122aac4970b0d 0x1aaa082c0d50056 0x3540164571811a 0x161e19185ac805b) (w 0x15e2059c38b0165 0x14ac19a459b8872 0x2c17788ee8b4f 0x2e032806305c2))) (q (q (w 0x50401580230121 0x88a011c1410326 0x5040118063885e 0x18e0a080628047) (w 0x10a408681290059 0x3bc061800a805b 0x218c015810501ea 0x8c03180d5005a)) (q (w 0x2e0a084b50282 0xf42011cc470f79 0x55a015c3890226 0x12c4005802b165a) (w 0x14bc3928022805b 0x11341948115045a 0x12c4111800b02ae 0xbd422640d5805a))))) (q (q (q (q (w 0xb406a80d3017e 0xb643184b10446 0xe24089840302a5 0x31f417040d58962) (w 0x14c19180c301df 0x55c200805d004a 0x2c0a080d5097a 0xb443184b10446)) (q (w 0x4cc06082be81ab 0x3ba026c05d009a 0x1740298323189a 0x218c25882230282) (w 0x1134018812480a7 0x4c412b81fe81df 0x2fc1c484fd01de 0x2c0a0805302ae))) (q (q (w 0x153443184b10446 0x454089815680a7 0x12c401680d500a6 0x14e1aa802d8016) (w 0x14c037899d0289 0x3a016c02d00a7 0xeba037c2bb0572 0x144c28040d586fe)) (q (w 0x41616c892c81df 0x2afa094cb330699 0xc40078bfd0916 0x50403e8c49005e) (w 0x4c643184b10446 0x15fc09881c902ad 0x10bc111800b000e 0xa3c00841338282)))) (q (q (q (w 0x2fc4a980f1178a 0x148460f401181a6 0x21ec098805b1306 0x11845ab801102ae) (w 0x12c40058601089e 0x504217822310c6 0x35c1c740118266 0x4403d8031024a)) (q (w 0x218c258800b0266 0x460a0842f0446 0xec417080b51895 0x1ee06980bf12a6) (w 0x504217852f0045 0x30c04782e08047 0x3c09b83a903fa 0xbc01882bf009a))) (q (q (w 0x63c02e8c49012a 0x12c4111814102ae 0x474026408f90c6 0xbe418380990122) (w 0x23c02e80d70766 0x57c2bf81c902ae 0xb400580110046 0x10bc11188630962)) (q (w 0x252008c1290282 0x4b412d82bf010e 0x5041d880f1016a 0x2fc069800d0016) (w 0xb8403283451076 0x8e0088953089e 0xd3c254891500e5 0xbd4011807a809b)))))) (q (q (q (q (q (w 0x8e05f80d30282 0x5941d980350249 0x2c0a0802310c6 0x110a011c41101a6) (w 0x178c22785a70316 0x440168409000e 0x1a5a01acb330962 0x169c0088065851a)) (q (w 0x257c06a407b9666 0x23c02682e0811f 0xc4c130825b01e2 0xc40fc8d29001e) (w 0x24404a839b005e 0x3e408e80550536 0x50409780250092 0x2b7c016850b049a))) (q (q (w 0x55c02e80110812 0x218c258800b0046 0x9603d80351666 0xbc04c81bf01e9) (w 0x80422d80948093 0x124037800f057e 0x35c1d982ed05c2 0x55c02e80110282)) (q (w 0xd4431800b0046 0x12c401280c30182 0x7f405540119666 0xbc018800f05c2) (w 0x134408e8091012a 0x9406080c30022 0x218c0ab805d006a 0x2c0a08b330962)))) (q (q (q (w 0x2e0318023005a 0x174a007c2e905c1 0x14c2008c59905ae 0x8e0af86710902) (w 0x962d28c1d00e5 0xd7c291839d0685 0x277c16480e7084a 0xb62ee85890c3e)) (q (w 0x1b32017c5810235 0x10dc04940318802 0x12641187a6806b 0x136024899b0f8d) (w 0x83a02ac1470cb1 0xc0a02ec17102de 0x6ea031c5dd0196 0x301c3b5406f82c6))) (q (q (w 0xf6431a407b8eda 0xf840f58bda811f 0x1ed43e287650db2 0x14ac29a87d90e56) (w 0x7aa048c1810962 0x1f3436987bf07c2 0x6040b0832f0002 0x1742ce891b1112)) (q (w 0x12c425d85a10b7e 0xc3401381f68003 0x2c41e4837712fe 0x421b803511ba) (w 0x22ac039818108a2 0x625884bb0b3a 0xfb41a18523058d 0xfa415088a70486))))) (q (q (q (q (w 0x1b2c0dc81eb06c6 0x1ea43d387550eda 0x16fc2ee805d0002 0x16742d0880b1112) (w 0xd4403980790976 0x604881810962 0x1ff2013c2e31261 0x13042c140918a36)) (q (w 0xb1c04d8b6e812b 0x25414d82b90576 0x314c24489d2812b 0x1cc3b2810f0fde) (w 0x26404a80908133 0x2224455891b0bba 0x1e4603859d1016 0x1f1419a876500e6))) (q (q (w 0x429585350f6a 0xdc48d82ac8123 0xb8c18586070c06 0x25fc23f843314b2) (w 0xc4c28681cb14ea 0x1d64381875f000e 0x1e40008537021e 0x2441a8803500e6)) (q (w 0x29d417184748137 0xc4c28681cb1262 0xd4401a875f000e 0x2e44113868c8157) (w 0x14340e58b9906ce 0x2ac67887bf000e 0xd4422880350136 0x1cc03c80910002)))) (q (q (q (w 0x12c0e0875e8137 0x1d941ef84eb01ae 0x12429b810f1972 0x13aa055c07906a2) (w 0x1d943b3804b01ae 0x1ff2058c7570e9e 0xb205ac77d027e 0x1f7465386bb0502)) (q (w 0x46a016c363027e 0xb4351877f077e 0x2d402580cb01ae 0xa042b8402d8c3e) (w 0x1f1c025840f01ae 0x2c4016876f0f8a 0x1d7a016c07906a2 0x2d9a058c757185a))) (q (q (w 0x1efc3bb87ef18e6 0xb424c80b119e2 0x202c45585bf00ba 0x2ac09d859d0b42) (w 0x114403980790136 0xb6005809106a2 0x1594270829b036d 0xa6c4f486a88137)) (q (w 0x190420680830bce 0x12a42668b4b05c2 0x296421982ed0136 0x75423f897f00f2) (w 0x72c3d78ca100e6 0xd4400380350a1a 0x202c2ee89e88107 0x32c06b8cd70d52))))))) (q (q (q (q (q (q (w 0x642b582968137 0x209c2e78cd711f2 0x31c439d85dd1016 0x854109836306ba) (w 0x12c3d781d511f6 0xfac03980790136 0x1edc151867307ce 0x1ea438883510106)) (q (w 0x142c3b687b50eaa 0x4048802d0f4e 0xb629587648003 0xe8c1d7845d164d) (w 0x245c292855f127e 0x130404981b50aca 0x246c2ee8099012a 0x167440588891156))) (q (q (w 0x14ac29a8073180e 0x20e016800106a2 0x19b439e80a70db1 0x167466288891156) (w 0xa8c0398c070ac2 0x43c29585350ffa 0x2c000802d0106 0x75c17e82e68107)) (q (w 0x181c2ee80cf0616 0x155c0ad8219177e 0x1cf4350849f0d02 0x1e464586c3040a) (w 0xc4c080876700e6 0x1d64381874f0ebe 0x4041827308a2 0xa044ce808c8123)))) (q (q (q (w 0x1264151840f0afa 0x33c43bb87ef0202 0x244087807300f2 0x20c139835108a2) (w 0x102c0a140918002 0x2440a08411085a 0x20e000808304e6 0x3b40a582050d51)) (q (w 0x1cf434340918eda 0x1e40ea84b71852 0x4043db82a300e6 0x1ebc048876d0eaa) (w 0x43da852b04e6 0xdb421340018106 0x102400086468107 0xdfc4c285168123))) (q (q (w 0x13e432684ca8133 0x26e1d983af0196 0xbb422e88a105c1 0x89445c409b8136) (w 0x25fc5288b9d05c2 0x1c04c809b0c3a 0x1cc627868503aa 0xd43ce87530ed6)) (q (w 0xd620480010122 0x26e3d284f70ce5 0x2340ea82810065 0x1cf44ce879d0d92) (w 0x1a1404d879504e6 0xa8c3d1807301f6 0x1d4c251876b0f4a 0x102401a80910002))))) (q (q (q (q (w 0xd629587b48067 0x401984090f25 0xd9466840018016 0x1f12048c6470067) (w 0x246048809b8a56 0x59c5f440ab8002 0x2fe4ed815c8163 0x572060c6d90542)) (q (w 0x1cf406040c3901a 0x191c29587f516d2 0x2ae0558001005a 0x102c1b489f10d0d) (w 0x30615181810f6e 0xd0201ac0ab0069 0x194c212809d07b6 0x86c01b836f0c52))) (q (q (w 0xd620480348157 0x2ffa069c3e30bfd 0x2c01a40d58196 0x33c403940358a6a) (w 0x158c076c7eb01cf 0x3a401780cb0fee 0x114440c86b50502 0x1f043d88761006a)) (q (w 0x3b2074c0010fea 0x114407480d70096 0x43d887610f3e 0x114407340e9806a) (w 0x1ec407482730fd6 0xd4000879f0ec2 0x12c06b857081d3 0x33c442987bf0502)))) (q (q (q (w 0x202c2ee836500e6 0x110440384511036 0xd9407387be81db 0x114407680cb0096) (w 0xf6c1a140ed8882 0x14f413f8425030a 0x1cc429836b06de 0x187c0ae829f053a)) (q (w 0x3c638687970bba 0x28411b82630b91 0x86c03889d302fe 0x32c025879d00e6) (w 0x173c42d881b002a 0x1c343ca80f11016 0x2464220880701da 0x3b6000803501d2))) (q (q (w 0x127a078c73d0301 0xd1c46482e30842 0x3a40398c950436 0x3b4139875f0626) (w 0x3c414840f5806a 0xda41718681076a 0xdc303861b0616 0x32c0398c950436)) (q (w 0x1c0c3af831301ea 0x3b413980e90eb2 0x2d8436940f1806a 0xa041508ccd0d66) (w 0x2eec3f78a91175e 0x33c410d807910a6 0x114440585dd00e6 0xd4076827301d2)))))) (q (q (q (q (q (w 0x3c60788bdb01e2 0x2c43428c4f00e5 0x2c6151825d0f4a 0x17742e78d2f052d) (w 0x128c3ce80b102ba 0x9cc07480f10ea6 0x21aa058c03501da 0x1e40ea88fb0182)) (q (w 0x1d543d780730436 0x9cc07480b10f26 0x2c6204803501da 0x306034817300e5) (w 0x5742ee85cf1a05 0x1ddc1398ae481d3 0x1db4228873519e2 0x1de401a876b0e9e))) (q (q (w 0x2c20480010162 0x191c2cf8cc48003 0x175c25240358a56 0x1441d5832d07b2) (w 0x10142ad4051810e 0xd7c13c85770163 0x9040ee8b6e81db 0x3b435c88cb016e)) (q (w 0x1ff41518a7100a2 0x15d404a82150426 0x19b42df85dd0c3e 0x1f642ce85a11016) (w 0x1492028c0730e56 0x3c620084c105be 0x9e40cf89e71129 0xf042ad40f584fa)))) (q (q (q (w 0x1794312835f0203 0x98c2da80f514e2 0xa8c06782b5092e 0x11c03783aa81eb) (w 0xa145b74047810e 0x2254108804703ba 0x155405b81630032 0x1ff415180f50d72)) (q (w 0x14409e80cb01e2 0x42c08386d914c2 0x191c22880f901fe 0x14ac039872b0fb2) (w 0xc6417289308033 0x74c2fe82630686 0x279c11a83e907da 0x229c0f58297058e))) (q (q (w 0x167444482a1054a 0x11e09d880b0bba 0x84c11980ed1195 0x2a445388295042a) (w 0x1b6404a87fd0546 0x22242ee861f008e 0x6409d859d1016 0x1f6432384910786)) (q (w 0x1e429580730e56 0x191c3b287c500e6 0x6601a80010a56 0xd61d583a50b59) (w 0xca023c3890cb9 0x6604d86470032 0x10dc4b985c70ba5 0x18541d640338002))))) (q (q (q (q (w 0x40198437070e 0x2ba00cc0190067 0x9c454086791206 0x10dc02582cb05f6) (w 0xc9c260874a8097 0x2b2c00040518652 0x1be29a80198032 0x1dbc5958001074e)) (q (w 0x13c1ac40878032 0x64043832700de 0x308c0ba40198002 0x3fc031815c80df) (w 0xbb436c80570766 0x433783f707ea 0x202c1ba40638eca 0x1cc0ae80790bba))) (q (q (w 0x18c1d586d90542 0x1d9444f8a610cba 0x1bc3fa80010032 0x14ac00080190f46) (w 0x2b2433740638066 0x64031832703d2 0x2c01985350002 0x10d452885308033)) (q (w 0x13b4629849c8067 0x1ff436c803b01fe 0xcc02b803b8a56 0xf6400c8001005a) (w 0x1e447c40338122 0x2942031c7a30fde 0x1ca037c019086a 0x1fbc3fe8087807a)))) (q (q (q (w 0x14ac66887d90f8a 0x1004226806f03ca 0x169c00c80010066 0x1be1be80008067) (w 0xccc0378a5105c1 0x6421a80010776 0xec65487c480df 0xb403780570a56)) (q (w 0x115a016c0330032 0xee08a83d30b0e 0x11c4a78cdf07a5 0x3b453840478076) (w 0x2562ee861f00df 0x10d42958661008d 0x400c8033005a 0xb600c843514a2))) (q (q (w 0xce1dd84570665 0x1d9407f82a101d1 0x2c0168090808f 0x34432e402d8a6a) (w 0x419484350042 0x3440bb40918032 0x860108329155e 0xb4048c52b0121)) (q (w 0x1e466c81bc805b 0xe1c53480730a62 0xb4c1cc84248137 0x16bc2f885090aa6) (w 0x84c0d186290cea 0x1e447d836306be 0x1ff4151807318a6 0x1d943ec84510136))))))))) (q (q (q (q (q (q (q (q (w 0x401687a30f8a 0x2de4048019066a 0xe1c0108cbf12dd 0x2dc00080218652) (w 0xfbc33940b7805a 0x404d876700ae 0x1d5c3a980b7005a 0x9431440d18d86)) (q (w 0x35c1ec8ca5084a 0x220420b84a70196 0x1d4c1e18387129e 0x1d5c000802d01a2) (w 0x963a9875718c2 0xf643318cbb0665 0x187c162853d084a 0x21e440582110bba))) (q (q (w 0x15c0398079183a 0xe1c05b80190136 0x126a068c001005a 0x1e7457a825d1a5e) (w 0x346012801901a2 0x344074c0cb082d 0x15e2068c02d0002 0x197c304841f02fa)) (q (w 0x253c04d82c301e3 0x2d9c3d2411d870e 0x31442538afd07b2 0x2dc00c80d1023a) (w 0x41c3894f004a 0x168c47040b7805a 0x1b3407f807309de 0x32c0cc858e81a3)))) (q (q (q (w 0x11f417683b108d2 0x1cc22684ef03aa 0x26c3e380d101e2 0x253c05b87bf0f2a) (w 0xb40008019070e 0xf640f540b7804a 0x1b5457b822f06ea 0xd9439187d1028e)) (q (w 0x86c53e40d180f2 0x9743cf81d5024b 0x4a6068879d15ea 0x107c0bd817d05f5) (w 0x4b61c384010c12 0x1cc1c3894f0252 0x1e92097c0190002 0x19b460e821d0546))) (q (q (w 0x328c31486210b4a 0xf641d880cb01ae 0xe1c4a7812901e2 0x400c812f00e6) (w 0x4be05b8025005a 0x75410d80e90829 0x1efc3e0807309de 0x401280b7025e)) (q (w 0x84005802d0032 0x1b12012c001005a 0x26c08e805708ee 0x1d3c0ea8001005a) (w 0x2bfc3b580190eee 0x1dbc59580250e6a 0xb4010800b004a 0x168c64840258002))))) (q (q (q (q (w 0x30a466281670db2 0xa8c0398c5300f2 0x19bc019842d0ffa 0x1d94323843514a2) (w 0x12a4292402d8a56 0x3e404e87fd05be 0x194c14f82a3053a 0x37c01b88fb10d6)) (q (w 0x1b6403c821b030e 0x1fd4023807318a6 0x1f643958765005a 0x4228852b0c8e) (w 0xb629a8019004a 0xce00089210049 0x11e1f883f30ba5 0x2cc1ea886904e9))) (q (q (w 0x15e41178cbf047a 0x197c253841f01e2 0x11e1c3894f008e 0xb401280190066) (w 0x248402340198002 0xce0318764805b 0x401280530031 0x62012c0910033)) (q (w 0x600080250042 0x52403f88e7062d 0x19b41b985048033 0x17742ef85cf1106) (w 0xdbc2a240218546 0x11bc0f7833c804b 0x1ac413d827f0582 0xa0435a86ad0d36)))) (q (q (q (w 0x12a42fb82c4808f 0x18e000863e80a7 0x1fe3bf88730ac9 0x32f2048c1050219) (w 0x43c674409b8002 0x2de000809b0167 0x1ff436c8401094d 0x235a086c0ff01f2)) (q (w 0x14b41c387e915fa 0x2bf4366411d81f2 0xfd4018412f873e 0x26c08e810c8063) (w 0x2de0318001016e 0x43620b80db062d 0x24342b284f917f5 0x22cc170411d8982))) (q (q (w 0x4ce53584308263 0x2dca08ec4c1023a 0x1b6c629803308b2 0x168448d85bf023a) (w 0x1e8c0038c070b3a 0xce03987b50fce 0x27e409a88410311 0xba42e841378bd6)) (q (w 0x50621c85c71272 0x4dc3e2810506d9 0xce0198141023a 0x177439e84b31775) (w 0x301c1b4880b0d26 0x1f1403987a30fea 0xbcc4264137999e 0x31620e80c50fea)))))) (q (q (q (q (q (w 0x1cc2b089430965 0x140428c80c88287 0xe2c06c85170172 0x21ec08c865d047a) (w 0x1a4c4ce873d05e6 0x4dc06287c50286 0x1b6205cc0330f6a 0x10bc34982a102ce)) (q (w 0x1fbc6298c4f14fa 0x1f14039821b0172 0x1fd43da8137018a 0x18c00087fd0066) (w 0x472019c09b016e 0x33c43d640b9800e 0x3162968d170db6 0xb8205cc0730172))) (q (q (w 0x27e404c8189107e 0x2660a081590bd6 0x1ef4358899d0d15 0x404c80b88193) (w 0x2d843de409980c6 0x214c259804706ca 0x1cc071852d1776 0x202c46d85dd1a2e)) (q (w 0x345a023c4910b42 0x11e023813b10ce 0x402380c500e5 0x2dc04d80330132) (w 0x6441740b980c6 0xe0200cc52d01c6 0xd4c31688450196 0x12cc179887b00d2)))) (q (q (q (w 0x1a2c140873d0856 0x14b43de81430192 0x31607180730436 0x1a2c53e81670965) (w 0x1b6c62781d5085e 0x1ef4039821b018a 0x14b407187ad0032 0x26c01980990002)) (q (w 0xcc67f80b9016e 0x130409940198002 0x1b6c07e82fa8067 0x167444480330872) (w 0x345c1c380790276 0x5ec17d403380e6 0x195c19483871042 0x14405cc4390133))) (q (q (w 0xfd42ac40338066 0x144023880880a3 0x86c03c886a808f 0xed2028c07318a6) (w 0x198c06d830d004e 0x229c3688401025a 0xe1c09d859d1112 0x219c21c82fb0462)) (q (w 0x345c02380510a5a 0x11aa013c03301c6 0x208404c817d197e 0x9e1c380270652) (w 0xce1db841f02f5 0x9c3f4852d0ff9 0x2dc03180010136 0x219c05a40198032))))) (q (q (q (q (w 0x1ed42a684270f8a 0xa013c351000e 0x2eec121821f0442 0x22242ee85051522) (w 0x206c24d859d1016 0xe08782a30ade 0x18c3b280270031 0x8c40478426804f)) (q (w 0x222409185050f8a 0x43c151881b0b3a 0x2a4405081e0808f 0x1774282829714e2) (w 0xa8c2ce880b1112 0x17ac6594051821e 0xec2047c7c5026a 0x23c21383590a06))) (q (q (w 0x1a447383b305d2 0x11c06580510276 0x1d943da810f0fb2 0xc741c08b6c808f) (w 0x1a447383590656 0xc06580510276 0x9c02387a2811f 0x9e000801900c6)) (q (w 0x11e65e810f1541 0x2a84151867f048d 0x32f41a88007084e 0x40318019004e) (w 0x21ec2f581888133 0x14b468b868b05e6 0xa8c023807301f6 0x1f2404740b5997a)))) (q (q (q (w 0x1244071852d1a2e 0x32f405a8aa10a9a 0x6400080470132 0xc3a013c063004e) (w 0x301c03487a30b72 0x86c02880e30276 0x23fc039899b0936 0xa8c2a687d90f6a)) (q (w 0x39c3d640478db6 0x304187408f8a5a 0x2663d6893905d2 0x38c2558309023d) (w 0x14b40478d170132 0xa8c2a686db008e 0x64000809b0166 0x166a013c063004e))) (q (q (w 0x1b6432e83fb065a 0x1ef404886ae808f 0x11c086852d11ae 0x105c2a384a701b6) (w 0x3fc07c8387048a 0x9c031854d0002 0x154a023c0190136 0x10e4283855907b2)) (q (w 0xa5411882fb0a02 0x23e1c388890cda 0x23c2ce80e90271 0x404d80470546) (w 0x66013801900c6 0xb82013c1eb0275 0x177a023c691125a 0x114c20d40638246))))))) (q (q (q (q (q (q (w 0x186429c822f179e 0x2122006c387001a 0xfdc362409987be 0x26e07c80ff07a6) (w 0x2c00080190a51 0x259c4748c3e8003 0x2ce0008019808a 0x11462d84450b15)) (q (w 0x2ce0598001016b 0x11462d89790b15 0x17401b40b788f6 0x2cc484405d8b86) (w 0xa6c24680ba8183 0x20d41ed8494818b 0xb1c14a81b109ea 0x17744ef80c5058a))) (q (q (w 0x13242ce880b1112 0xd7c1b18c0703be 0x1d8463786b509f6 0x316590824b0f3e) (w 0x9e42bb84050155 0x2ae10d842b04fa 0x28440fd844f02d9 0x77c05580690112)) (q (w 0x1c342518b9d0d4e 0x14cc1b2836b0f2e 0x120c240854d08a2 0x124403980b31642) (w 0x30405980c50002 0x1cc00084830902 0x222427a89d28157 0x301c189859d03c6)))) (q (q (q (w 0x1e7c3b087eb09f6 0x2242278a108193 0x21ac53e806904ba 0x128c5ce879d03aa) (w 0x12041b2821b0ea6 0x29845bf80ab00e6 0x30454c80650906 0x1cc05580c90002)) (q (w 0x2a64530806516fe 0x22600080b31642 0x13742d4864300bd 0x194c13e82790bba) (w 0x21ac01b842b1016 0x1cc27784630436 0x1945d5857103be 0x1d5c241846d1532))) (q (q (w 0x1243ca87b90e2a 0x1e543e083610f82 0x17e05980010112 0x22659080c50191) (w 0xf04247814f0849 0x202c312881b019a 0x17742f2807100ea 0x1c3425186a70856)) (q (w 0x86c42987970ea6 0x1cc044836506de 0x2a9403285e31642 0x86c21540898002) (w 0x1243e0807309de 0x152c13b80b30112 0x178c17083370a3e 0x402f85430a3a))))) (q (q (q (q (w 0xa8c433839080bf 0x2261b287f70ec2 0x13dc151802102b9 0x2243cf87530f4a) (w 0xa8c05f40899642 0x1e543d387c70f82 0x1dc09e40ab8eae 0x1de08584bf056a)) (q (w 0x2cc02f80890155 0x1cc27d813e80bf 0x18c0ae40898fee 0x2241b287a50546) (w 0xb440558b2118d2 0x17e00080b300be 0x246c25784f103b5 0x16745ed40899156))) (q (q (w 0xf6c19886430112 0x14bc64b87c91a1e 0x19141af836309b6 0x10ec2a68093032a) (w 0x2ae29787e88113 0xa8c1c888670c89 0x22604481950156 0x2fe5a185f914e9)) (q (w 0x1d4c1b38681178a 0x17e439840c18b1a 0x16345b18bc51686 0x3452064c2d1018b) (w 0x206c4f280cb146e 0x48c039859d187a 0xf7c151810f027e 0x17c04480c10192)))) (q (q (q (w 0x14bc3d640898002 0x13a2060c08900be 0x138c27284c3090a 0x225411d80d48193) (w 0x32410889d710f2 0xd9c3438bc5050e 0x32206ac07300f2 0x163406a40d98422)) (q (w 0xb443db82a30f26 0x9641d840d58eaa 0x25e1ad809681c7 0x3b435480e781ae) (w 0x3a63d4871104ee 0x6742aa84bf0201 0x4ec47c80a10216 0x1774405882719ae))) (q (q (w 0xd7c0748a7110e2 0x85410981a30c52 0x1cc03c81d511f6 0x1e4c3d487110f5a) (w 0x1d5416887b70546 0x17c06080d50f5e 0x334a044c0890002 0x17c32280c186ca)) (q (w 0x57c3fb40d58112 0x3a603c813f06ca 0x18e15180631521 0x1e7c10d815f0f4a) (w 0x31a4003807301d2 0x2c8406a80890002 0x14bc3de40898112 0x1f1c06c8a9081ab)))))) (q (q (q (q (q (w 0x118c40585dd05a2 0x1d5c00080d500e6 0x366044879500be 0xc028846300e5) (w 0x14bc003815f0f8e 0x424880d90f82 0x1ee402f87bd0eae 0xe04487a70f2a)) (q (w 0x118c0ea80510995 0xb443e382a300e6 0x1e9c3ca87b90eae 0xc06a80010f7e) (w 0xf4a001c05f0112 0x2202028c43f04be 0x1d9c4f7805714c2 0x1b0c17b888080bf))) (q (q (w 0xf0c028805f07de 0x28543b3800108f6 0x17e00085e10002 0x62044c4351525) (w 0x2240004019816e 0xaf4583405f80be 0x402f867b12ce 0x17e0018c690ea6)) (q (w 0x16ea044c8750111 0x284411540d98c76 0x3ee1968a8881d3 0x298454c865918de) (w 0x3ec5c040fd828e 0x298444f8a9902fa 0x3ee24084830a62 0x9a4135818d0a61)))) (q (q (q (w 0xd94552854b01fa 0x3f2080c0010006 0x1204241853106ca 0x3f600080030202) (w 0xec030816d1419 0x14c433080e90cb2 0x1a7c4848365028e 0x14c42258435135e)) (q (w 0x3f400180010902 0x9c36a40618166 0xbaa080caf701d3 0x134c2b282bb02da) (w 0xd94637844b13c2 0x25e423385311212 0x3f421a89af00c2 0x2cc00080030d3e))) (q (q (w 0xf6422681c480c3 0x2bdc656812081fb 0xec5308054821b 0x120424880fd021a) (w 0x3f6000836510ce 0x152440585070505 0x11a4065826d183a 0xf6422682ed0c1a)) (q (w 0x1ad408683ab0922 0x19640398abf00f2 0xd8c0a387d10fee 0x3f417b849106ca) (w 0xc03080b30002 0xf64226810081fb 0x3a2080c7d10e46 0x1f443918af7195a))))) (q (q (q (q (w 0x436330805481d3 0x43207ac0cd01e9 0x10d408080e90076 0x1cc03c80010902) (w 0x17c059806101fa 0x252074c3650006 0x8541098c1d1016 0xa8c01c88fb01ea)) (q (w 0x324c3fb810d0d6a 0x10d422887230fa2 0x1cc55f836500f2 0x403080fd01d2) (w 0x186059805f0006 0x14c40f98a991739 0x256240848301f6 0xcb45448b950a95))) (q (q (w 0x3a44d781f681d3 0x25e444f870f065a 0x14c2074c09505ee 0x25604a80e91766) (w 0x3a62a984ed13d9 0x2bd207ac3d9089a 0x154a01ac0f9006a 0x13b411a8325004a)) (q (w 0x4e414a803f002a 0x3d401a813b052e 0x202c38687970902 0x177c33685dd0b9e) (w 0x2543d282a302ba 0x11a41368548802b 0x154c176860d0a0e 0x2543d283d901ea)))) (q (q (q (w 0xeac65580e8804b 0xbdc012889f16da 0x177c2e7866d002a 0x1e94151815d0bba) (w 0x2e7200ac79f012a 0x960e7856509a6 0x173c51784f314fd 0x9414d815d0bba)) (q (w 0x26bc3cf85310896 0x294c3ce81d5086a 0x1e92012c43500e6 0x543ce8025010e) (w 0x2cc030879f0f2e 0x5602f80030002 0x29a427489990e01 0x4a40394025870e))) (q (q (w 0xd602583870586 0xd420f836500a9 0x12c1c3894f004a 0xe0c24940258002) (w 0x694093862305c2 0xcb401185e116da 0x195c31881f70642 0x9201ac437135e)) (q (w 0x96001805f002a 0xe1c253894f18a1 0x1e9454e83d91956 0x10418a403f8696) (w 0x18bc2fd8249032e 0xf9c28483310942 0x8742a8836f07d6 0x177c2e786770cda)))))))) (q (q (q (q (q (q (w 0xa8c633815d0bba 0xfc3cf80230f4a 0xd4012879d0f2e 0x14cc228805f002a) (w 0x5600183c30002 0x1c7436888d7004d 0x100429780258f92 0xf1417f402787b2)) (q (w 0x9d201fc29b1186 0x18b414580db0342 0x1adc01d823f1762 0x235c1d0403b8672) (w 0x30a4345803b0da2 0x7542978079007e 0x1cc21d81f1192e 0x230c614868a8077))) (q (q (w 0x2ec426781cb09ce 0xec2428b431532 0x1cc2978c9703aa 0x227c013843b03e2) (w 0x40398079032a 0xee1be899e804f 0x9601283ef0da1 0xada01fc95b0275)) (q (w 0xfc07c82e1089a 0xa8c01288fb0422 0x14bc64b87e903aa 0x145401d82e11492) (w 0x403980790876 0xc00a8027032a 0x9c00a80c0804f 0x99a013c0150c8a)))) (q (q (q (w 0x267a01dc417015e 0x153c25480bf0ace 0xf6430880328083 0x4ec2ce866d0082) (w 0x141c3b3803b01f2 0x10e43098419076e 0xd9c34082bd0192 0x17ac2c983650ec2)) (q (w 0x6b2019c079070e 0x17a2020c3870a22 0xc34065834705c6 0x12e1c383d7082e) (w 0x17e0648c850189 0xa5414c82a31999 0x17c21c83b70462 0xc2a02fc3870082))) (q (q (w 0xffc1718663061a 0x22c030c3cf076a 0x17c068811500aa 0x202c44486050bba) (w 0x3e409d859d0b42 0xe1c2c683650096 0x1392019c03300f2 0x113424281030d4a)) (q (w 0xcc039405f87b2 0xc01380150002 0x1c3c00684388067 0x105c01d80db05f6) (w 0x1e72043c0410bd6 0xb1c0ea82110192 0x202c44485dd052e 0xec2045c7530b3a))))) (q (q (q (q (w 0x22c04ac1390196 0x1e94151808701f2 0xe1c3a9804100e6 0xe1c2888168810f) (w 0x14e4336821c8117 0xf6409e870f0b3a 0x105c25380cb01b6 0x4ea057c0f915ea)) (q (w 0xa8c3cf80af0186 0x1e72057c7530f4a 0x1cc387803d0a72 0x1e5c57a841701b6) (w 0x22c3d285eb0ea6 0x30f42bd80948167 0xa8c05780b300e6 0x21c3cf808b0f4a))) (q (q (w 0x1d4c00083870bd6 0xc00a80270066 0x423d8088802b 0x3e405a8594804f) (w 0x23ea019c07300a2 0xca028c1d50c76 0xc01387c70546 0x9e00a87570002)) (q (w 0xc41c483ab0e2d 0x3e407f812f0d9a 0xc4601842a8063 0xc6039821b05ee) (w 0x13744b984a90891 0xc4236848101f6 0x1ee410d805d0ca6 0x33c0e3403180e6)))) (q (q (q (w 0x9f414f810b020e 0x23ec435841504f2 0xc43df81d509aa 0x1a7c277821b0d56) (w 0x1f043dc871500e6 0x1b342ed87be8063 0xdd442f80cb01f2 0x13bc10d8c1d0276)) (q (w 0x1774405882700e6 0xc43e382a302ba 0xc00080270f82 0x35400a87950eae) (w 0x13bc0284027802a 0xd2c3e380730546 0x198a018c0350f7e 0x2584494830d07b2))) (q (q (w 0x189c33b866d032e 0x5742f685dd0bbe 0x14cc01187c70546 0xd43df84510eae) (w 0x8e3ab80310f82 0x75410880c90f7d 0x22242ee82971522 0x3e409d859d1016)) (q (w 0xa8c27787950096 0x9c03980410f8e 0x543ab80010006 0x12c2b98bba8063) (w 0x1f1c151807309de 0x8c3ca87570116 0x5401380310f82 0x7d2001c0030002)))))) (q (q (q (q (q (w 0x5650b83e509da 0x461c3872d0021 0x8e00f8a81076d 0x9e250818309b1) (w 0xc6082801d084d 0x5d421384850799 0x5604280148067 0xd63008a1b05c1)) (q (w 0x1463008461084d 0x173c2ee866b080d 0x21e26c8252810b 0x22609f80690131) (w 0x1b8a04ac5150471 0x2be126874f0006 0xfe204ec4a90139 0x3c1d740b385ae))) (q (q (w 0xc6c243400f8166 0xb42007c00f05aa 0x5dc56b40418082 0x8454840b382fa) (w 0x2fe3008082816b 0x30628a839505c1 0x31b2061c38501dd 0x32620480c58002)) (q (w 0x2b1406489750069 0xf7c05a40cf8876 0x14bc10d87ad0fd2 0x1cc21d8ac519a6) (w 0x34629786f2816b 0x33c06880b501a9 0x117a05ac195059e 0x33e0af84130cce)))) (q (q (q (w 0x131c144881101d5 0x10f40678bcb063a 0xd6403e8b1c819f 0x17ac38240d58656) (w 0x2d44fc875701aa 0xc9c29f81ec81ab 0x32206dc0c9158a 0x32454c80db019e)) (q (w 0x49402740cf816a 0x26642528359039a 0x3e408980570836 0x8f41c680c31246) (w 0xc9c232805516da 0x3244fc80730652 0x30e3488130809f 0x20404c80cb108a))) (q (q (w 0x1b943b7877f0eda 0xd6403e88ea8103 0x1f466d40998656 0x17ac5b6832b06b2) (w 0x13c04c806313f2 0x86c4fc85eb16da 0x1f42ca406380e6 0x1243e382a306b2)) (q (w 0x17ac5b6832b00c6 0x35402780730102 0x12605a80cf13f2 0x4fc06580690185) (w 0x1f043fb87b10112 0x2d402780810092 0xd62024c0cf01aa 0x1243768831166a))))) (q (q (w 0x27e42f58b6d0656 0x1372024c0cf016a 0x16fc254820d08aa 0x73432985a1094a) (w 0x1a45d7805d10b6 0x1fa43ee87b7108a 0x17610d831d0dfa 0x115425284a901e5)) (w 0x1a447d8895039a 0xc7409187ad108a 0x86c54885df0546 0xc7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,1008919570590990367),(2,131956495761438),(3,121510666289266),(4,69521278363136448215449715),(5,33),(6,5111763978252034913687305989480562),(7,76473745650166570784800975),(8,1121523315909550194),(9,1053922586415644778),(10,563013181447299101),(12,139104932995303),(13,9187564045425673248975),(14,123709890822174),(15,14161666199),(16,6510963002542203947807878729392159),(17,8338860649461973041266),(18,38218469244230342015276947236169441294),(19,2434178864865911650498078105501768),(20,139104932995279),(21,990912328102027411),(22,74962034932788728581177458),(23,309514329630174497402702463008),(24,15101190174),(25,9298280541963685732571),(26,626472924366146532920622940275),(27,8782530966035846037480816169443342),(29,1121516715752243314),(30,2535581007247792759326507889188896),(31,18136064199188913963876366),(32,1139547611097317490),(33,139104932995150),(34,136905372786861),(35,113813144911986),(36,72544220182543467462361120),(37,66194370734529441240973343),(38,41875225666746941717083905890684502047),(39,5111761502371734959473270295322656),(40,623997044287575776219853611123),(41,71633467020638500919115808),(42,1080984316354281584),(43,16912711741),(44,1002817873374779577945752330262),(45,113813211979915),(46,2810213798659491154668221772325709225103056928),(47,5050916745209433403601778970681376),(48,454653634123149217505616257984327542235167),(49,175868888520753885351367971990444827782016257291976735),(50,16711999641),(51,616563661100777467167625453615),(54,34155069282443883503108113),(55,32156604310669429878189600942421055399524454105113),(57,46),(59,8296213653474466247241273599811609),(61,708167596528753335715554918431),(63,8707709947697018126400),(64,41875448803001834099905619626952187936),(65,16980385992),(66,95212095336201290183565344),(67,34712057846538332364166607396868133299494366806060),(69,9335174024062784094322),(70,15100739608),(71,1032511514078871907357809926170),(72,123709890879645),(73,9335137998015014060238),(74,76171514199764314497859699),(75,1121528813802946710),(77,68010157973018285940400155),(78,61149295034321960945753504327458455586),(79,50180425894265383641185104880162127906),(83,940939013525403965817992208413),(85,138553901154419),(86,10134569024),(87,15034073146),(88,8276094665860160089348510792810521),(89,9187564043220945027206),(90,72544220182543467461632032),(91,1139547611097522321),(92,1053968771340427378),(93,131951865233469),(94,136905305669785),(95,1139534415414288499),(96,9298280541961671827571),(98,2031846),(99,106394622720037812900724766),(100,2031823),(103,76473413586253047188283424),(104,15435980830),(105,17614157433571938891911315331521527814),(106,72544220182543467461165088),(108,5050916748226065918571603013451808),(111,1040455223813054579),(112,136905372786802),(113,136901547049110),(114,9335174029561080381554),(115,1121528813802946713),(118,3925101312742167678799194081404364583195639833),(120,41875712484228992996991608041315025010),(121,34156139369243294849949728),(123,43223045924703183296651290),(130,1695945),(132,14942272545964605792262),(136,114859537981668596111482906),(141,12987070831177367224352),(149,72541305209608670076461070),(150,9335106464016898244722),(159,309519467786282299260091490318),(166,9335174029561079971954),(168,309514329630174494103362068497),(170,623994323982499126950670753824),(172,132506923425997),(174,1441214007528095776),(180,1121530463070601422),(186,15101288648),(188,1017933921571094631),(190,124804368777350),(192,119857236664347),(194,14905419600110310195234),(200,1121526615115620416),(202,15435980858),(207,1324114368224616454),(211,126455112851590),(213,1360215739990261774),(217,128647155802155),(225,127008761061545),(229,1139543211641249949),(232,1121530463741853896),(236,1116976274834137118),(243,57491484122092335728539755907505143818),(257,557105359801759038414996586510),(258,15100780697),(259,94902890714776554564698127),(261,1058456975187476648),(276,68010194853071508699709608),(284,126458938376392),(293,1080983764852793371),(295,309520072249192106574746091552),(296,1035908187906162803),(297,63140865398124028221031242144504447048),(298,11142342363015744405542),(302,927827290380279867),(313,1058472921126355058),(341,1080992561818869790),(358,69517182640943952485113903),(359,15435980864),(366,1058467422360150155),(376,128656753188978),(379,15571148935),(381,124259512238194),(404,14698537099),(413,1135030266030170142),(415,1053962164874338334),(420,15101132957),(427,8634004010904221769771),(438,139103322218696),(442,10551803340134145040398),(445,1837523629186318408),(451,14698569842),(456,2535585955985303143781221217329166),(457,34458075608697675058839570),(459,14020088509750529499165),(469,1058466873409249419),(475,124258908258418),(480,16617317561419300461217300369379508230),(486,1135039612953886941),(494,14315182362938596630619),(510,91282754871937933362118670),(516,1892559),(523,14698070130),(524,1139547610090717298),(529,1049462423068196978),(533,19647110820264355939172366),(538,15705333875),(540,15705358563),(541,15436898419),(542,16711852146),(543,9298280541963484373107),(545,1135044010866090099),(572,1621361843598065703),(583,1751918947952836614),(586,27808651527870649867649038),(592,36272091640008665385730100),(595,120960977158258),(605,10552519480644684996622),(610,255045873156951779398740230154),(619,18943669410322057190275958781101072418),(628,136902889504882),(637,1080977167783157775),(639,134155586650226),(646,1139531664151781490),(647,11585609240453465915439),(650,1135044011469906035),(659,37782916774043986778521632),(667,119851062648859),(669,37782916774041237999403034),(683,1072086299564918101250582765585),(686,5111736740242307566282292647551008),(688,2398346971400487780369),(691,9187564045973415370897),(692,14942074387581001416719),(694,15052993577442286829597),(699,15089887040847405711394),(701,3514655),(702,70727473587163584075661338),(706,131956160970896),(710,126458133069938),(712,129206509477903),(715,41875550224929795667250472380984057888),(728,139104932528242),(729,119860996128883),(733,19647258394225192691089440),(738,34458075442046894512341010),(741,4427745561524495081490),(742,123709689544818),(743,3383611),(753,127008224387187),(755,3547457),(756,14698463346),(757,1204338),(764,16711590002),(770,3481935),(774,15503794326),(776,14697947250),(786,3514721),(789,80273610948638),(790,1035908187906162790),(793,2957607),(796,34156139382775536758947882),(799,16644882547),(802,126457662562382),(811,124259511984242),(813,810742502202245148),(818,1121528814071357554),(820,132505983885488),(822,3416445),(825,37783396411922745173442592),(829,1121528813870030962),(855,1013431426018943090),(879,11806208973589243494429),(880,128108541395150),(896,136905372827879),(898,80273610948666),(900,80273610948672),(905,981864992377716826),(926,15100780689),(927,1135039612953886923),(1025,131951059410991),(1029,3383583),(1030,2629919),(1037,10551947470165694996502),(1043,3383599),(1044,1035947767907999771),(1048,131951059804190),(1054,14020610932255106760753),(1055,13893181579),(1058,129206509478030),(1065,11806425149669892284448),(1069,10551947470165694996494),(1072,119857236893723),(1077,14508844018487257410519054),(1089,3383643),(1090,29319845736440270149648410),(1091,2842939),(1092,3416379),(1095,1134987379708313724),(1102,29319845722916825407553568),(1103,1794195),(1109,3416411),(1118,113813211955339),(1136,94905289007684416478355482),(1137,11806208971939372072977),(1142,37783211921949166198521888),(1148,11142315338119445266446),(1149,19647258394225192691040270),(1165,3416427),(1167,1121528812594921645),(1168,16980386011),(1174,13893181590),(1203,136905372786864),(1208,12765709902292852490266),(1217,9298280541963685626060),(1221,27808651491857247890653210),(1226,309517654397557380915957006361),(1229,37781330205425513064038426),(1230,15100747921),(1257,94904624852840169098043423),(1274,15101173963),(1276,1695879),(1282,1878069771875614780),(1293,1139547611030405333),(1294,1292568831210225696),(1321,136904701657289),(1328,1892487),(1342,19647258443765338347929626),(1343,11585037196439035723823),(1348,1139539913106604205),(1352,11806479192865622065184),(1356,16980582581),(1358,616566985867709920896671506464),(1362,16711999657),(1375,16712007833),(1378,129207784661199),(1387,1121528813870399654),(1390,131955220938810),(1392,131956429406272),(1393,113259361722383),(1399,131956429406238),(1403,131951865233435),(1407,113253993013263),(1413,98967590600734),(1414,79172421148702),(1416,79171347406912),(1434,932325396946477086),(1436,1085466478122246174),(1441,16712081577),(1442,1139547611097038878),(1445,13355929156955920621615),(1446,1135026959375114270),(1449,15771574302),(1455,68009493840745369252798522),(1462,9298240006262598221958),(1478,123150604156945),(1479,10133684248),(1481,127001244287006),(1495,225322920576877649162462814222),(1501,11806425149670160719904),(1513,4206308057702352912402),(1532,6368958896100940945220405467365416),(1538,15101288605),(1539,86441553765684210439553055),(1544,1414224295265525786),(1556,23878683284360327426474001),(1564,8043708243427744768027),(1575,264946673867810079443064709137),(1581,132506654679185),(1593,9298212975316300472413),(1609,1080992560945946667),(1610,113253590360079),(1611,128658296430698),(1616,981883686357368922),(1627,86445796863591736867545110),(1628,1135026961186545691),(1629,132504910127280),(1638,1135035757279698987),(1641,131956831314032),(1674,12765561280206010277919),(1676,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20c442285eb1669 0x18e039805d00c6 0x1bb43d3859110b5 0x2a442ee880b00c6) (w 0x1cc040821b00ba 0x2d406a80cf009e 0x164409f405d8092 0x1bdc3e087f70f62)) (q (w 0x13c040804900ba 0x102405a80d5019e 0x10ec56280bf0093 0x14602880c8809f) (w 0x12421d8ac5009e 0x394135892c809f 0x17602780c90b62 0x109c5b682dd09d1))) (q (q (w 0x13c02e85eb020a 0x1024064804913f2 0xe2431640498016 0xca44fc852f001e) (w 0x1fa2007c0c90092 0x14bc2ae404f807a 0xb3c007805d992e 0x27e402a804900e6)) (q (w 0xf7444240558652 0x3341e084f5091e 0x202c2e7881b13a6 0x8d44e940638bba) (w 0x6142de85691112 0x18c429827d013e 0x1d4038829d053e 0x2ebc358833714fa)))) (q (q (q (w 0x1f243de87ad1052 0x75405e80350e3a 0x334c64b852f0436 0x65403980490192) (w 0xd60688055059e 0x1cc167805d19a5 0x18b201ac0350092 0x27e4194865702f2)) (q (w 0xd402480b880ab 0x106400f814c80bb 0xd4038c43900c7 0x61203ec0c90092) (w 0x23e41048569042e 0x221c2874081898a 0x1d3c05180a11a2a 0x222428740898eda))) (q (q (w 0x4e468c859d0152 0x1db429b874f0112 0xdbc18883928113 0x18941e38971084a) (w 0x2042de85c11156 0x14ec15482a70112 0x1f43bf84ab07be 0x1db417887090072)) (q (w 0x1ddc0d9876f0a6e 0x1c1c3b887790eea 0x17403989f90e9e 0x32204cc049006a) (w 0x116431c409f80e2 0x2a610d825508aa 0x19b405ac2530849 0x192c1b7836b0c4a))))) (q (q (q (q (w 0xf1a05ec4dd0ca2 0x202c44180590146 0x16603a81090ad2 0x187c335836b0169) (w 0x209c02c83fc8147 0x11cc23881850146 0xacc15780bd08aa 0x1d9c25583df02aa)) (q (w 0x1d5c3aa821b013e 0x1d643af87610eba 0x1cc06485330e06 0xdac44181e680b3) (w 0x43c2ee824f06de 0x1ebc54882a30072 0x1efc3f8801318e6 0x35c45e8046813f))) (q (q (w 0xf6c1bc8d14808f 0xdbc2ce837b1156 0x11c35d80cd0272 0x204256819b0aee) (w 0x1cbc01c80a904aa 0x75443580690fba 0x6a40d340398436 0x28413b82750b8a)) (q (w 0x206c42982310196 0x22242bd85dd0532 0xe42de85c1104e 0x1edc53e829d053e) (w 0x86c4fc8cb90fba 0x1ea201cc07303aa 0xf41518447049e 0x86c4fc85970072)))) (q (q (q (w 0x13a01cc2f100e6 0x75402680390f92 0x86c03e82f1013e 0x1644fc807306a2) (w 0x12401a805d0132 0xf7c04282968073 0x18c3fb80478546 0x1f0464987b10496)) (q (w 0x17404c80590072 0x12421c80c900e6 0x18c37e4039806a 0x1bdc37686f5007a) (w 0xe437186ef0dca 0x1240648439006a 0x2fa01ac40900e6 0x3e2048035001e))) (q (q (w 0x27e4194889f04a1 0x1024007803500a2 0xe62048070801f 0x12421c800f00a9) (w 0x24402b853a807b 0x14dc255842707b2 0x1de43bb81b30efe 0x3c01c80730e9e)) (q (w 0xf40648049006a 0x177c5028ccc809b 0x6040aa8bbb14fa 0xf64048850700ae) (w 0x324082842703a2 0x3c01c80730436 0xf40648049006a 0x141c1cb404f809a)))))) (q (q (q (q (q (w 0x7441ec86d50cd6 0x414213873d0b9e 0x313c151868f052e 0x1fac12587b10fee) (w 0x13402787611926 0x3c01c8073007a 0x10240648049006a 0x67c3198478806b)) (q (w 0x6bc180801708aa 0xa8c07988fb0b76 0x3c01c86fd0556 0x1bdc37a821b03aa) (w 0x14cc01a86e30dca 0x2c03980490192 0x3c01480aa801f 0x81c54840178192))) (q (q (w 0xf7c1c88021010a 0x14bc41487bd0f5a 0x65400b82cf0546 0x10ec0648073158a) (w 0x324014800e802f 0x9402f802a8043 0x30418d835900d2 0x1fa43de87750c5a)) (q (w 0x27e4194852f0eba 0x96010800f0192 0x1ef43d681d5008d 0x325c3ae87e91052) (w 0x8401282cf0a5e 0x10240648073002e 0x5f401183b2802f 0x13a42f5883f05d2)))) (q (q (q (w 0x8e0ac80c913f2 0xae00b8025801e 0xeda01ac43d1305 0x13fa00fc01f04de) (w 0x7c07182650a82 0x2d0c25481a709be 0x18a433a811b04a6 0x16c340855706e2)) (q (w 0xbc43828035066e 0x1d5c3b3875507be 0x14cc38187590e9e 0x8405c843913f2) (w 0x324015801700e6 0x16c34a401f801e 0x1edc44787f1189e 0x2f4c24a40398efe))) (q (q (w 0x224341806b02a2 0x1db438483df00b6 0xcdc3b8876f0a6e 0x7c17880350072) (w 0x5c010802b0172 0x1cc06489f9001e 0x84403588fa807b 0x75402d891f0d0e)) (q (w 0xb6c3d787131942 0x4c02d857c808f 0x84465d83588027 0x75401f899b00d2) (w 0x11a01fc2a30026 0xa8c01f810f1686 0xbc401a8039007a 0xac05c8665003e))))) (q (q (q (q (w 0x1cc06489f90042 0x5e2048017001e 0x3c011801f81a2 0x86403488fa8047) (w 0x16c18f867d06b2 0xa8c17880350c56 0x75400f80210dfa 0x1cc4fc80230dea)) (q (w 0x1b9437180c9001e 0x145200bc409002e 0x7e1a881750086 0x145400a83490da1) (w 0x65429787ad0fd2 0x3c00b801f0052 0x70c114401f8192 0xa439f83cd086a))) (q (q (w 0x11ec022801b12ce 0x3c00b80c9003e 0x16c2b086808037 0xd2438280570302) (w 0x1d3c1788035020a 0x324012803313f2 0x1cc00d8021002e 0x3dc009401f801e)) (q (w 0x15c0c083590422 0x4141a489f50cd2 0x7c1788427006a 0x27e401080250066) (w 0x3c00b80c900e6 0x2c00b80310036 0x2bba009cae1001f 0x4e00780130006)))) (q (q (q (w 0x5e00783570ea5 0x30e400b825d14f9 0x2b7200bc00f0ea6 0x1cf4345401b801e) (w 0x5415186d100da 0x8600785cc803f 0x1b9457f83750d89 0x109a011c00f0e9e)) (q (w 0x14bc012c77500ce 0xa603980130c7e 0xf642ce80571409 0x141c213813b022a) (w 0x5a404d877f015a 0xe1c04584170096 0x1d3c372876b15fe 0x4a015c0c5001e))) (q (q (w 0x2d7c0254031980a 0x6c11c842f0bd2 0x1cc01486e30ea6 0x32da00dc013001e) (w 0x15c0658bbb101a 0xce007808b082e 0x22c2ce808f0fed 0x2ec36a8af706ea)) (q (w 0xa4039800f09f6 0xcc00d8031018a 0x1cc014802b018a 0xa400280310026) (w 0x1ec37240058026 0x173200dc00f0e9e 0x4c3ba80298a5e 0x22018c005001e))))))) (q (q (q (q (q (q (w 0x152c2d986e1060a 0x10ac3f482771436 0x20a410d801f00f2 0x334c322875d0f5a) (w 0x4c039800f0a5e 0x1401080128013 0x1406280310012 0x2401486f28013)) (q (w 0x160078013000a 0x76435e82a109ad 0x2c3436e899d0e7a 0x1ba4295821b1726) (w 0x1bec37b86e30dca 0x142288013001e 0x5d2004c0730002 0x3044252401f8c1a))) (q (q (w 0x1c24490832d00ae 0x1b9436280ff113e 0x20c3bf40218e9e 0x843b685e3002a) (w 0x1b143a78a610322 0x12a403f40218e7a 0x2384279829b1696 0x1ddc14c82970406)) (q (w 0x222448d80210366 0x8c362859d01fe 0x1d3c372876b15fe 0x8639e841d001e) (w 0x9ac2a5848102e9 0x2742b2401f803e 0xa6c02b82b106da 0x10ac2ee827902ba)))) (q (q (q (w 0x12ec0c086531016 0x1b8c64a86c3006e 0x114400787030eb2 0x34c1e540238436) (w 0x1d43c986c91a2a 0xa600784bb00f2 0xc3454c8a890415 0x7400a83cb0dfa)) (q (w 0x13d401486eb0d7a 0x173c4418295046a 0x17740b881d31016 0x124410d8bbb14fa) (w 0x13242b2401590c2 0x15c54c836d0cb6 0x8c00a829b0542 0x2a94299801f0bc6))) (q (q (w 0x8439e8065011a 0x760ba8012802b 0x1d543af81810405 0x8e00786e3192a) (w 0x202c37a8c070f5d 0x2eec53e85dd03aa 0x1e410140298436 0xa8435e86d30d96)) (q (w 0x5c01188610052 0x5421a8a53003a 0x1439e80210436 0x56009800900e6) (w 0x10bc0b580df0b09 0x140078065002a 0x173200ac0130012 0x24002800f0022))))) (q (q (q (q (w 0x4a008c0150026 0x260048005003e 0x1b5405380830fed 0x19b445588890e7a) (w 0x178c3b08c070b3a 0x92c10187eb04e6 0x3c03984fb0f3e 0x4c00886f70f62)) (q (w 0x4aa00ac009000a 0x178c00a88030692 0x92c10187eb04e6 0x1cc27d80090f62) (w 0x3c008879f0dee 0x160058013000a 0xf6419d838701e1 0x1bec37e82a30ce6))) (q (q (w 0x437686e50dc6 0x316c5854009801e 0x4b4003850d0396 0x262958b530012) (w 0x314007842f0df6 0x3145308001000a 0x1400780088023 0x440b380c50df6)) (q (w 0x260628a610002 0x3c37482051719 0x4600080090cfa 0x2d4c2ee88270355) (w 0x2b8c00881d911c6 0x1bec004867d00e6 0x2600780010dca 0x15b2008c41710c1)))) (q (q (q (w 0x14f413d84250aee 0x18942ee8363058a 0x17542e78213042a 0x1bb4008829714fa) (w 0x754614867d133a 0x1bec2958b9301ae 0x3c37486ef0dba 0x1b8c37286bd0542)) (q (w 0xf6406340118002 0x3e443084a7005a 0x18945c981d5052e 0x17942958b530b9e) (w 0x440ec86df0bba 0x1af41508073018a 0x1b9437186fb0012 0x6005800f0002))) (q (q (w 0x25a001c00f0005 0xa340734009851a 0x110a008c001000a 0x8e4357840b090a) (w 0x4e002800f084e 0x45438480ad00c1 0x343bb4015870e 0x54362811711c2)) (q (w 0x16742d088890c0a 0x1d3c02580f90276 0x17ac2c68aff0ed6 0x1dd429780410efe) (w 0x3c0398003000a 0xee404340158002 0x1094088835f06c6 0xf7c444866d0c3e)))))) (q (q (q (q (q (w 0x1db42ce880b059a 0x1dfc00a801b0a6e 0x1426d852f0082 0x1dac3b8874f0a66) (w 0x1dd400886a30ede 0x400780730006 0x1f8404980948023 0x943d688290406)) (q (w 0x10ec322852f00f2 0x32da00ac005001e 0x32c0158277143a 0x108c02b84170a96) (w 0x1042138013000e 0x1cc0028001002a 0x22003c011001e 0x18aa004c699171e))) (q (q (w 0x14020800d0c22 0x3600785eb0002 0x1774109821500dd 0x17542e7899b0c4a) (w 0x8c401d829301f2 0x10e437a82fb03aa 0x1ba437786dd001a 0x1bf415180730012)) (q (w 0x1bcc376852f0082 0x1b8c0008005001e 0x9a006c0070dca 0x23b41de83b906be) (w 0x46151802f132a 0xef41dc84b90941 0x84c44e8527049e 0x20f454840158546)))) (q (q (q (w 0x18a431085e70cda 0x9f413c801501da 0x1b7426d84910022 0x172a008c2a30dde) (w 0xa8c01788ed0772 0x9e400a8bf8802f 0x262c052801704fa 0x1bd419f81d514fe)) (q (w 0x1bac5a680850022 0x10437e82a3001a 0x1b8c29986ed0a5e 0x3c37486e50dde) (w 0x1c03980090de6 0x14a006c0050002 0x150c2b382770a0e 0x2c2c151816b0a96))) (q (q (w 0x1bf411c80130846 0x10421385f9085e 0x3740068b4301a2 0x1b8c002800f0012) (w 0x1e00080070dca 0x1dac00280b71621 0x4003800f0ede 0x140c887008013)) (q (w 0x1dc1af80b0801b 0x17042bd86250276 0x6cc56b8199041e 0x2afc351800d086a) (w 0x1dbc57f80090efe 0x11ec38387710ed6 0x1c03980af000a 0x384001800f0002))))) (q (q (q (w 0xe0038001000a 0xc00c843f084d 0x3840008007000a 0xe00280070002) (w 0x14004c0451689 0x227c1d580b2801b 0x362008c47b05ee 0x10d40ea8ad70332)) (q (w 0x4e37e82a30dea 0xfbc19d80110d79 0x109c37e86ed153a 0x1cc0068013087e) (w 0x1b8c0008007000a 0x259a006c0030dca 0xa8c614867d1672 0x1cc0ea80090dfa))) (w 0x1ba40068b930cf6 0x1c00186e30dca 0x2c0008005001e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h40 h59 h91 h95 h97 h107 h108
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1120 82),Z2365,Z3680⟩,⟨(R (R Z347 u79 79) u87 87),Z1413,Z2681,(R Z3902 u93 93)⟩,⟨Z622,(R u40 (R u34 Z1811 34) 40),(R (R Z2961 u123 123) u125 125),(R Z3982 u87 87)⟩,⟨(R u18 Z891 18),(R u107 Z2094 107),Z3357,Z4079⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R u40 Z2450 40),Z3759⟩,⟨(R u1 Z420 1),Z1503,(R (R Z2747 u119 119) u125 125),(R Z3924 u93 93)⟩,⟨Z695,Z1886,Z3007,Z4008⟩,⟨(R u91 Z951 91),(R u98 Z2148 98),Z3464,Z4111⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z497,Z1617,Z2781,(R Z3943 u87 87)⟩,⟨Z777,(R u34 Z1922 34),Z3112,(R Z4027 u87 87)⟩,⟨(R u82 Z1008 82),(R Z2247 u43 43),Z3542,Z4137⟩⟩,⟨⟨Z277,(R u82 Z1332 82),Z2636,Z3857⟩,⟨Z575,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),(R (R Z3963 u79 79) u87 87)⟩,⟨Z797,(R u40 Z2014 40),(R (R Z3225 u125 125) u128 128),(R Z4061 u93 93)⟩,⟨(R u18 Z1077 18),Z2333,Z3616,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1151 u31 31) u55 55),Z2370,Z3690⟩,⟨Z353,(R u91 Z1428 91),Z2693,Z3909⟩,⟨Z631,(R u98 Z1841 98),Z2966,(R Z3988 u96 96)⟩,⟨(R u82 Z903 82),(R u107 Z2103 107),Z3432,Z4091⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1229 u87 87) u96 96),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3764⟩,⟨(R u1 Z426 1),Z1509,Z2753,Z3930⟩,⟨Z715,Z1893,Z3017,Z4012⟩,⟨Z970,(R u98 Z2163 98),Z3489,Z4125⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R Z511 u66 66),(R (R Z1631 u31 31) u64 64),Z2788,Z3949⟩,⟨Z781,(R u98 Z1948 98),(R (R Z3121 u108 108) u123 123),(R Z4031 u87 87)⟩,⟨(R u82 Z1012 82),(R (R Z2300 u47 47) u61 61),Z3560,Z4141⟩⟩,⟨⟨Z300,(R u95 (R u91 Z1372 91) 95),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z590,(R u107 Z1777 107),Z2912,(R Z3969 u79 79)⟩,⟨Z821,(R u40 Z2021 40),Z3317,(R Z4065 u96 96)⟩,⟨(R u18 Z1087 18),Z2342,Z3620,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2376,Z3729⟩,⟨(R Z401 u104 104),Z1455,Z2700,Z3915⟩,⟨Z643,Z1860,Z2992,Z3997⟩,⟨(R u82 Z910 82),Z2117,Z3446,Z4099⟩⟩,⟨⟨Z185,Z1235,(R (R (R Z2487 u104 104) u108 108) u128 128),Z3774⟩,⟨(R u65 Z447 65),Z1514,Z2761,Z3934⟩,⟨Z720,(R Z1900 u97 97),(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4016⟩,⟨(R u18 Z981 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3496,Z4129⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1305 18),Z2594,Z3831⟩,⟨(R (R Z536 u27 27) u43 43),(R u34 (R u1 Z1669 1) 34),Z2795,Z3955⟩,⟨Z786,Z1958,(R (R Z3199 u61 61) u64 64),(R Z4051 u93 93)⟩,⟨Z1032,(R Z2324 u111 111),Z3591,Z4145⟩⟩,⟨⟨Z314,(R u91 Z1381 91),Z2653,Z3877⟩,⟨(R Z614 u108 108),(R u107 Z1789 107),(R u59 Z2926 59),(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2029 40),Z3323,(R Z4071 u96 96)⟩,⟨(R u82 Z1103 82),Z2356,Z3637,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1190,Z2380,Z3739⟩,⟨(R Z405 u104 104),(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R (R Z667 u79 79) u93 93),Z1877,Z2998,Z4003⟩,⟨Z917,(R u34 Z2131 34),Z3458,Z4107⟩⟩,⟨⟨Z194,(R u91 Z1264 91),(R Z2537 u97 97),Z3801⟩,⟨Z455,Z1545,Z2773,Z3938⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 (R u34 Z1906 34) 40),(R u59 Z3075 59),(R Z4022 u87 87)⟩,⟨(R u82 Z998 82),Z2236,Z3521,Z4133⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),(R u59 Z2609 59),Z3852⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1737 98),Z2805,Z3959⟩,⟨Z793,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3220,(R Z4057 u93 93)⟩,⟨Z1046,Z2329,Z3602,Z4149⟩⟩,⟨⟨Z320,Z1406,Z2671,Z3895⟩,⟨Z618,(R Z1795 u97 97),Z2946,(R Z3978 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2071,Z3335,(R Z4075 u96 96)⟩,⟨(R u82 Z1113 82),Z2361,Z3661,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1121 82),Z2367,Z3682⟩,⟨(R (R Z350 u79 79) u87 87),(R Z1418 u27 27),Z2682,(R Z3903 u96 96)⟩,⟨Z625,(R u40 (R u34 Z1812 34) 40),(R Z2962 u123 123),(R Z3985 u93 93)⟩,⟨(R u18 Z894 18),Z2096,Z3382,Z4083⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R u40 Z2453 40),Z3760⟩,⟨(R u1 Z421 1),Z1504,(R (R Z2748 u119 119) u125 125),(R Z3925 u96 96)⟩,⟨Z701,Z1887,Z3010,Z4009⟩,⟨(R u91 Z952 91),(R u98 Z2151 98),Z3465,Z4112⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z498,(R (R Z1628 u31 31) u64 64),Z2782,(R Z3945 u93 93)⟩,⟨Z778,(R u34 Z1924 34),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4028 u87 87)⟩,⟨(R u82 Z1009 82),Z2276,Z3543,Z4138⟩⟩,⟨⟨Z287,(R u82 Z1334 82),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z581,Z1746,(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3965 u79 79) u93 93)⟩,⟨Z814,(R u40 Z2016 40),(R (R Z3226 u125 125) u128 128),(R Z4062 u93 93)⟩,⟨(R u18 Z1081 18),Z2338,Z3617,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1153 u31 31) u55 55),Z2371,Z3697⟩,⟨Z384,(R u91 Z1429 91),Z2696,Z3912⟩,⟨Z632,(R (R Z1850 u104 104) u108 108),Z2977,Z3991⟩,⟨(R u82 Z906 82),(R u107 Z2106 107),Z3434,Z4093⟩⟩,⟨⟨Z172,(R (R Z1230 u87 87) u96 96),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3765⟩,⟨(R u65 Z437 65),Z1510,Z2755,Z3931⟩,⟨Z716,Z1894,(R u63 (R u59 Z3019 59) 63),Z4013⟩,⟨(R u18 Z971 18),(R Z2166 u108 108),Z3491,Z4126⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),Z2789,Z3951⟩,⟨Z783,(R u98 Z1949 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4032 u87 87)⟩,⟨Z1021,(R (R Z2302 u47 47) u61 61),Z3561,Z4142⟩⟩,⟨⟨Z308,(R u95 (R u91 Z1373 91) 95),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨Z597,Z1778,(R u59 Z2915 59),(R Z3971 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u40 Z2025 40),Z3318,(R Z4067 u96 96)⟩,⟨(R u18 Z1088 18),Z2343,Z3632,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1184,Z2377,Z3733⟩,⟨(R Z402 u104 104),(R (R Z1469 u31 31) u61 61),Z2710,Z3916⟩,⟨Z651,Z1866,Z2994,Z3998⟩,⟨(R u82 Z912 82),(R u34 Z2119 34),Z3451,Z4104⟩⟩,⟨⟨(R Z188 u66 66),Z1242,Z2488,Z3793⟩,⟨(R u65 Z449 65),Z1515,Z2762,Z3935⟩,⟨Z721,(R Z1901 u97 97),Z3071,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z982 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3498,Z4130⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R u59 Z2596 59),Z3832⟩,⟨(R u107 Z542 107),(R u34 (R Z1729 u2 2) 34),Z2799,Z3956⟩,⟨Z787,(R (R Z1984 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),(R Z4053 u93 93)⟩,⟨Z1037,(R (R Z2325 u111 111) u125 125),Z3594,Z4146⟩⟩,⟨⟨Z315,(R u95 (R u91 Z1384 91) 95),Z2654,Z3878⟩,⟨(R Z615 u108 108),(R u107 Z1790 107),(R u59 Z2927 59),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2031 40),Z3325,(R Z4072 u96 96)⟩,⟨(R u82 Z1107 82),Z2357,Z3639,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1191,Z2381,Z3741⟩,⟨(R u1 Z408 1),Z1500,(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨(R (R Z668 u79 79) u93 93),Z1880,Z3001,Z4004⟩,⟨Z924,(R u34 Z2132 34),Z3460,Z4108⟩⟩,⟨⟨(R u1 Z195 1),(R u91 Z1265 91),(R Z2538 u97 97),Z3803⟩,⟨Z460,Z1546,Z2776,Z3939⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),(R u59 Z3080 59),(R Z4024 u87 87)⟩,⟨(R u82 Z999 82),Z2240,Z3536,Z4134⟩⟩,⟨⟨Z244,(R u82 Z1325 82),(R u59 Z2614 59),Z3854⟩,⟨(R u107 (R u91 Z558 91) 107),(R u98 Z1739 98),Z2859,Z3960⟩,⟨Z794,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3221,(R Z4058 u93 93)⟩,⟨Z1059,Z2330,Z3613,Z4150⟩⟩,⟨⟨Z323,Z1407,Z2678,Z3896⟩,⟨Z619,Z1799,Z2948,(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2088 u43 43),Z3337,(R Z4076 u96 96)⟩,⟨(R u82 Z1114 82),Z2362,Z3665,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1126,Z2368,Z3684⟩,⟨(R (R Z351 u79 79) u87 87),(R u91 Z1423 91),Z2690,Z3906⟩,⟨Z628,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),(R Z3986 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2100,Z3422,Z4085⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨(R u1 Z423 1),Z1506,(R (R Z2750 u119 119) u125 125),Z3926⟩,⟨Z704,Z1888,Z3015,Z4010⟩,⟨(R u91 Z963 91),(R u98 Z2152 98),Z3467,Z4113⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R Z509 u66 66),(R (R Z1629 u31 31) u64 64),Z2783,(R Z3946 u96 96)⟩,⟨Z779,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),(R Z4029 u87 87)⟩,⟨(R u82 Z1010 82),(R (R Z2297 u47 47) u61 61),Z3553,Z4139⟩⟩,⟨⟨Z288,(R u95 (R u91 Z1368 91) 95),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z587,Z1753,(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z3966 u79 79) u96 96)⟩,⟨Z816,(R u40 Z2019 40),(R (R Z3227 u125 125) u128 128),(R Z4063 u93 93)⟩,⟨(R u18 Z1082 18),Z2339,Z3618,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),Z2374,Z3704⟩,⟨Z387,(R u91 Z1430 91),Z2697,Z3913⟩,⟨Z633,Z1852,Z2978,Z3993⟩,⟨(R u82 Z907 82),Z2109,Z3439,Z4095⟩⟩,⟨⟨Z176,(R (R Z1232 u87 87) u96 96),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3767⟩,⟨(R u65 Z443 65),Z1512,Z2756,Z3932⟩,⟨Z718,Z1898,(R u63 (R u59 Z3023 59) 63),Z4014⟩,⟨(R u18 Z972 18),(R u107 Z2211 107),Z3493,Z4127⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1302 18),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),Z2793,Z3952⟩,⟨Z784,(R u98 Z1950 98),Z3177,(R Z4033 u87 87)⟩,⟨Z1023,Z2307,Z3582,Z4143⟩⟩,⟨⟨Z309,(R u91 Z1375 91),Z2647,Z3874⟩,⟨Z608,(R u107 Z1780 107),(R u59 Z2916 59),(R Z3972 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R u40 Z2026 40),Z3319,(R Z4069 u96 96)⟩,⟨(R u18 Z1089 18),Z2344,Z3633,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,Z2378,Z3735⟩,⟨(R Z403 u104 104),(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨Z653,Z1874,Z2995,Z3999⟩,⟨(R u82 Z914 82),(R u34 Z2125 34),Z3452,Z4105⟩⟩,⟨⟨(R Z190 u66 66),Z1254,Z2512,Z3799⟩,⟨(R u65 Z450 65),Z1516,Z2767,Z3936⟩,⟨Z722,(R Z1903 u97 97),(R u59 Z3073 59),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u18 Z985 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3500,Z4131⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R u59 Z2603 59),Z3848⟩,⟨(R u107 Z547 107),(R u98 Z1735 98),Z2802,Z3957⟩,⟨Z789,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3201 u61 61) u64 64),(R Z4055 u93 93)⟩,⟨Z1038,(R (R Z2326 u111 111) u125 125),Z3595,Z4147⟩⟩,⟨⟨Z317,(R (R u91 Z1391 91) u123 123),Z2665,Z3879⟩,⟨(R Z616 u108 108),Z1791,(R u59 Z2928 59),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2034 40),Z3327,(R Z4073 u96 96)⟩,⟨(R u82 Z1108 82),Z2358,Z3641,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1192,Z2435,Z3756⟩,⟨(R u1 Z411 1),Z1501,Z2732,Z3921⟩,⟨(R (R Z670 u79 79) u93 93),Z1881,Z3003,Z4005⟩,⟨Z936,(R u34 Z2135 34),Z3462,Z4109⟩⟩,⟨⟨(R u1 Z205 1),(R u91 Z1277 91),(R Z2539 u97 97),Z3806⟩,⟨Z463,(R (R Z1547 u93 93) u96 96),Z2778,(R Z3940 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u34 Z1917 34) 40),(R u59 Z3081 59),(R Z4025 u87 87)⟩,⟨(R u82 Z1000 82),Z2241,Z3538,Z4135⟩⟩,⟨⟨Z275,(R u82 Z1328 82),Z2623,Z3855⟩,⟨Z565,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),Z3223,(R Z4059 u93 93)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2331,Z3614,Z4151⟩⟩,⟨⟨Z330,Z1411,Z2679,(R Z3897 u79 79)⟩,⟨Z620,(R u40 (R u34 Z1800 34) 40),(R (R Z2959 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2091 107),Z3339,(R Z4077 u96 96)⟩,⟨(R u82 Z1115 82),Z2363,Z3668,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1132,Z2369,Z3688⟩,⟨(R (R Z352 u79 79) u87 87),(R u91 Z1424 91),Z2691,Z3908⟩,⟨Z630,(R u98 Z1829 98),Z2965,(R Z3987 u96 96)⟩,⟨(R u82 Z902 82),(R u107 Z2102 107),Z3424,Z4088⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3763⟩,⟨(R u1 Z424 1),Z1507,(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨Z712,Z1892,Z3016,Z4011⟩,⟨(R Z966 u87 87),(R u98 Z2160 98),Z3488,Z4124⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1296 18),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R Z510 u66 66),(R (R Z1630 u31 31) u64 64),Z2787,Z3947⟩,⟨Z780,(R u98 Z1937 98),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4030 u87 87)⟩,⟨(R u82 Z1011 82),(R (R Z2299 u47 47) u61 61),Z3559,Z4140⟩⟩,⟨⟨Z289,(R u91 Z1370 91),(R Z2644 u123 123),Z3866⟩,⟨Z588,(R Z1770 u43 43),(R (R Z2911 u104 104) u128 128),(R Z3967 u79 79)⟩,⟨Z818,(R u40 Z2020 40),(R Z3229 u128 128),(R Z4064 u93 93)⟩,⟨(R u18 Z1083 18),Z2341,Z3619,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1155 u31 31) u55 55),Z2375,Z3706⟩,⟨Z391,Z1436,Z2699,Z3914⟩,⟨Z634,Z1854,Z2989,Z3994⟩,⟨(R u82 Z909 82),(R Z2115 u97 97),Z3445,Z4097⟩⟩,⟨⟨Z184,(R (R Z1233 u87 87) u96 96),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3773⟩,⟨(R u65 Z446 65),Z1513,Z2757,Z3933⟩,⟨Z719,(R Z1899 u97 97),(R u63 (R u59 Z3029 59) 63),Z4015⟩,⟨(R u18 Z974 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3495,Z4128⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z517,(R u34 (R u1 Z1668 1) 34),Z2794,Z3954⟩,⟨Z785,(R Z1955 u104 104),(R (R Z3198 u61 61) u64 64),(R (R Z4050 u93 93) u96 96)⟩,⟨Z1027,(R (R Z2323 u111 111) u125 125),Z3589,Z4144⟩⟩,⟨⟨Z310,(R u95 (R u91 Z1379 91) 95),Z2652,Z3875⟩,⟨(R Z613 u108 108),(R u107 Z1781 107),Z2922,(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2028 40),Z3321,(R Z4070 u96 96)⟩,⟨(R u18 Z1094 18),Z2345,Z3635,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1189,Z2379,Z3738⟩,⟨(R Z404 u104 104),(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R (R Z665 u79 79) u93 93),Z1875,Z2997,Z4000⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2126 34),Z3456,Z4106⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u27 27),Z2525,Z3800⟩,⟨(R u65 Z452 65),Z1525,Z2768,Z3937⟩,⟨Z723,Z1905,(R u59 Z3074 59),(R Z4020 u87 87)⟩,⟨(R u82 Z997 82),Z2235,Z3505,Z4132⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),(R u59 Z2608 59),Z3849⟩,⟨(R u107 (R u91 Z548 91) 107),(R u98 Z1736 98),Z2804,Z3958⟩,⟨Z791,(R (R Z2006 u104 104) u111 111),(R Z3203 u64 64),(R Z4056 u93 93)⟩,⟨Z1039,(R (R Z2328 u111 111) u125 125),Z3596,Z4148⟩⟩,⟨⟨Z318,Z1394,Z2670,Z3881⟩,⟨(R Z617 u108 108),(R u107 Z1792 107),Z2932,(R Z3977 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3328,(R Z4074 u96 96)⟩,⟨(R u82 Z1109 82),Z2359,Z3651,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1197,(R u40 Z2446 40),Z3758⟩,⟨(R u1 Z417 1),Z1502,Z2733,(R Z3922 u87 87)⟩,⟨Z694,Z1882,Z3004,Z4006⟩,⟨(R Z941 u27 27),(R u34 Z2137 34),Z3463,Z4110⟩⟩,⟨⟨(R u1 Z206 1),(R Z1286 u93 93),Z2541,Z3808⟩,⟨Z486,(R (R Z1548 u93 93) u96 96),Z2779,Z3942⟩,⟨(R (R Z750 u31 31) u47 47),(R u40 (R u34 Z1918 34) 40),(R Z3097 u64 64),(R Z4026 u87 87)⟩,⟨(R u82 Z1007 82),Z2242,Z3540,Z4136⟩⟩,⟨⟨Z276,(R u82 Z1329 82),Z2630,Z3856⟩,⟨Z568,(R u98 Z1742 98),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3962 u79 79)⟩,⟨Z796,(R u40 Z2013 40),(R (R Z3224 u125 125) u128 128),(R Z4060 u93 93)⟩,⟨Z1076,Z2332,Z3615,Z4152⟩⟩,⟨⟨Z333,Z1412,Z2680,(R Z3900 u87 87)⟩,⟨Z621,(R u40 (R u34 Z1810 34) 40),(R (R Z2960 u123 123) u125 125),(R Z3981 u87 87)⟩,⟨(R u18 Z887 18),(R u107 Z2093 107),Z3341,(R Z4078 u96 96)⟩,⟨(R u82 Z1119 82),Z2364,Z3670,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
