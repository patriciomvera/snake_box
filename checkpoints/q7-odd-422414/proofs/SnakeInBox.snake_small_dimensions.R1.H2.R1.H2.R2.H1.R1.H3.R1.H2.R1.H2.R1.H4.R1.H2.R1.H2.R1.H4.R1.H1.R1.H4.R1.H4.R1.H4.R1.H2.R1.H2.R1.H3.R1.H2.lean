import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2576426 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (lf 123705863954577) (lf 12953559217) (lf 1657386792527921200)) (node (node (lf 1171471) (lf 16912449590) (lf 1171471) (lf 1171471)) (lf 90068884478223274941366282) (lf 1679437) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14430126278) (lf 3473729)) (node (lf 120409073868939) (lf 136902151184537) (lf 13060808269526108487714) (lf 3506557))) (node (node (node (lf 2617434119) (lf 12482723875) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 1679555) (lf 134706483585203)) (node (node (lf 113811198713999) (lf 13087801408) (lf 113811198713999) (lf 113811198713999)) (lf 3288702989) (lf 13893189830) (lf 3211543)) (node (node (lf 87421443301523) (lf 16107044965) (lf 87421443301523) (lf 87421443301523)) (lf 133603213615283) (lf 1558296054712582170) (lf 3359055)) (node (lf 103914386137229) (lf 103916399648939) (lf 15570878630) (lf 123154966773776))) (node (node (node (lf 110512261243017) (lf 16644333688) (lf 110512261243017) (lf 110512261243017)) (lf 1876149) (lf 118211393151111) (lf 139104933028053)) (node (node (lf 97316511015049) (lf 14630469699) (lf 97316511015049) (lf 97316511015049)) (lf 1360113478899417102) (lf 1728595) (lf 3326245)) (node (lf 101715094462601) (lf 12148170901) (lf 123709890978005) (lf 3318163)) (node (lf 10805829783) (lf 95509714830349899516968988) (lf 1630362445917470794) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 99740291233316286277107722) (lf 8120901689)) (node (node (lf 10134659219) (lf 123159127523406) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 7852433491) (lf 3309875)) (node (lf 32437673615379) (lf 1515577) (lf 9298167940976811344076) (lf 3285391)) (node (lf 53330676293663) (lf 9298023808194401697964) (lf 139104396091627) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 106115557171361) (lf 132506990739632)) (node (node (lf 43432789811215) (lf 113262180548666) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 630797) (lf 3162371)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 118211594469526) (lf 3178821)) (node (lf 8043618171440365453450) (lf 1116998273120764056) (lf 860261) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 13825064995) (lf 13355786375) (lf 13355786375)) (lf 1859747) (lf 1745101) (lf 134156727763122)) (node (node (lf 113811198697607) (lf 123158187999296) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 6510207053) (lf 3522845)) (node (node (lf 118207768879239) (lf 16644874360) (lf 118207768879239) (lf 118207768879239)) (lf 8929061900174174208146) (lf 120960977617098) (lf 3539279)) (node (lf 6936696433977169445004) (lf 1548349) (lf 13282196222757233557544) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 105564793733166) (lf 1138699) (lf 1138699)) (lf 30239724199943) (lf 1646665) (lf 9298276040562678857908)) (node (node (lf 792713258540826760) (lf 1876163) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702699) (lf 133605092925651) (lf 3326247)) (node (lf 720660063086346376) (lf 16443187381) (lf 139103053766869) (lf 3514795)) (node (lf 10671546511) (lf 139100906021045) (lf 130307900334283) (lf 131951596797976))) (node (node (node (lf 13624369291) (lf 548918) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 129207314784459) (lf 16712106168)) (node (node (lf 10403111059) (lf 131955220676686) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 7852433429) (lf 3424567)) (node (lf 50031738740763) (lf 66524816023607) (lf 9298154428528259072156) (lf 3482023)) (node (lf 53328528777233) (lf 1581215) (lf 139104127639725) (lf 15369207836)))) (node (node (node (node (lf 1335435) (lf 128653464518686) (lf 1335435) (lf 1335435)) (lf 106113677861009) (lf 614467) (lf 1990771)) (node (node (lf 25840603750407) (lf 12483076154) (lf 25840603750407) (lf 25840603750407)) (lf 6862972516324592599178) (lf 13758980237) (lf 3326211)) (node (node (lf 47830836387863) (lf 15369764960) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 66526426882073) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 1908965) (lf 9664118800))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 1630279) (lf 68727597867061)) (node (node (lf 7600842271574581174410) (lf 131954281152576) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15906250925) (lf 6510206993) (lf 3473695)) (node (node (lf 963857191877664914) (lf 136355146301546) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187605) (lf 120410617757850) (lf 3293523)) (node (lf 8117414155484147122316) (lf 68723839311931) (lf 16712016073) (lf 10939990040))) (node (node (node (lf 5033287691) (lf 117659421818926) (lf 5033287691) (lf 5033287691)) (lf 11745419399) (lf 15638012103) (lf 942167)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 133605361377491) (lf 3375405)) (node (lf 1269787) (lf 9002857885867424759956) (lf 139103053766813) (lf 3309923)) (node (lf 18144022470673) (lf 106115557138589) (lf 1062978719843958954) (lf 86871887822876))) (node (node (node (lf 86321394720907) (lf 14630469686) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 120410416439435) (lf 1711436585663037532)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 16443482325) (lf 3391803)) (node (lf 102814874558611) (lf 35737953443865) (lf 1585320401323098144) (lf 3342709)) (node (lf 53330676293657) (lf 105565599940766) (lf 132507057627309) (lf 136349911810076)))) (node (node (node (node (lf 873787397950750854) (lf 138549069316126) (lf 873787397950750854) (lf 873787397950750854)) (lf 8265006124671624741008) (lf 1663171) (lf 64329148424243)) (node (node (lf 87420906365063) (lf 133053390143546) (lf 87420906365063) (lf 87420906365063)) (lf 4094009387) (lf 1062970472097464460) (lf 3514795)) (node (node (lf 30238650327047) (lf 136354475212896) (lf 30238650327047) (lf 30238650327047)) (lf 32439284424723) (lf 103972048106303450790821912) (lf 3162443)) (node (lf 121506572230805) (lf 1414162721943142426) (lf 15637995687) (lf 13087408144))) (node (node (node (lf 92919001325703) (lf 16107044899) (lf 92919001325703) (lf 92919001325703)) (lf 1482921) (lf 14430052551) (lf 136905641320629)) (node (node (lf 2214731791) (lf 13825065027) (lf 2214731791) (lf 2214731791)) (lf 8707709976289488486540) (lf 7584096329) (lf 3195173)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 68725718605853) (lf 3391835)) (node (lf 1288047087694594070) (lf 68723570860061) (lf 136904835670185) (lf 105563317338136))) (node (node (node (lf 9597722763) (lf 15369355310) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 1663051) (lf 2039929)) (node (node (lf 3422740499) (lf 16912449603) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 8043744303020015894674) (lf 3457327)) (node (lf 50029859676187) (lf 3691405351) (lf 123709890863261) (lf 3391851)) (node (lf 35736342749209) (lf 139101174472861) (lf 68727060930667) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 15704342582) (lf 95118293082253) (lf 95118293082253)) (lf 58827831894059) (lf 8043708269824413548682) (lf 139104664527069)) (node (node (lf 86321931657363) (lf 128657222615126) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 5973401683) (lf 3277117)) (node (lf 120409073885339) (lf 136902151184565) (lf 15101296800) (lf 3219847)) (node (lf 123705863954589) (lf 1441187618913452064) (lf 9298226494919463764140) (lf 95668115193886))))) (node (node (node (node (node (lf 155655) (lf 13087522846) (lf 155655) (lf 155655)) (lf 123708011454623) (lf 12953526449) (lf 132507057856689)) (node (node (lf 17043571204107) (lf 105565599039546) (lf 17043571204107) (lf 17043571204107)) (lf 90068884532266470469812234) (lf 630859) (lf 139104597409980)) (node (node (lf 117110136348821) (lf 123159932829786) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833297) (lf 118211594469526) (lf 3506497)) (node (lf 6862900449933387776138) (lf 136901614182553) (lf 16309379299) (lf 3539325))) (node (node (node (lf 9597689991) (lf 12483584058) (lf 9597689991) (lf 9597689991)) (lf 1368227) (lf 1745091) (lf 133605898215603)) (node (node (lf 113810124955787) (lf 113262583201856) (lf 113810124955787) (lf 113810124955787)) (lf 7315234829) (lf 13893189774) (lf 3375389)) (node (node (lf 118207768879251) (lf 16108003440) (lf 118207768879251) (lf 118207768879251)) (lf 133602810945683) (lf 1558295504352788506) (lf 3408207)) (node (lf 121506572181645) (lf 12550824107) (lf 15168225446) (lf 128652524994576))) (node (node (node (lf 756688309946753158) (lf 16912769148) (lf 756688309946753158) (lf 756688309946753158)) (lf 1026919682631073954) (lf 13893165191) (lf 139104933028021)) (node (node (lf 97316510998665) (lf 14631329882) (lf 97316510998665) (lf 97316510998665)) (lf 1360113478899384334) (lf 63228026200147) (lf 3162407)) (node (lf 101715094446217) (lf 16443154611) (lf 123709890977997) (lf 3375457)) (node (lf 10805829775) (lf 106115557187757) (lf 1630362445917470762) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 120410416455883) (lf 136905641238713)) (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 7852466261) (lf 3326259)) (node (lf 50029859659795) (lf 35737953558581) (lf 8265136760400524181660) (lf 3375473)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 132507057873101) (lf 119857237147676)))) (node (node (node (node (lf 1335431) (lf 123155906297886) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 869298094524989600) (lf 16175169712)) (node (node (lf 43433863553039) (lf 117660227125306) (lf 43433863553039) (lf 43433863553039)) (lf 129204227498123) (lf 6241755149) (lf 3187075)) (node (node (lf 17044108140563) (lf 133055537627226) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607889) (lf 53332287348821) (lf 3195205)) (node (lf 8043618172539877081226) (lf 1116998273120665752) (lf 893029) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 434217) (lf 1876173) (lf 133605831098546)) (node (node (lf 113811198828687) (lf 12885729344) (lf 113811198828687) (lf 113811198828687)) (lf 15906218155) (lf 7583948877) (lf 3359007)) (node (node (lf 118208171532435) (lf 16913309820) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 990912328639266970) (lf 3211601)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 16712081641) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (lf 10846928731713944436742) (lf 598087) (lf 991347)) (node (node (lf 792721505079378060) (lf 15704342595) (lf 792721505079378060) (lf 792721505079378060)) (lf 11879702695) (lf 118211795902611) (lf 3244331)) (node (lf 828750302635278484) (lf 12685058197) (lf 121510733455517) (lf 3539297)) (node (lf 720663361889681550) (lf 103916399599773) (lf 130307900137643) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 1597494) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 120410282221707) (lf 136905574121656)) (node (node (lf 12013723795) (lf 133054732320846) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 14832804051) (lf 3522871)) (node (lf 87421711769747) (lf 66524279136281) (lf 1843297) (lf 3539313)) (node (lf 53330676293661) (lf 1532079) (lf 130307900154029) (lf 128653330300956)))) (node (node (node (node (lf 1597579) (lf 131951999451166) (lf 1597579) (lf 1597579)) (lf 123705863905425) (lf 680003) (lf 7852679267)) (node (node (lf 43433863667727) (lf 15369453626) (lf 43433863667727) (lf 43433863667727)) (lf 8633859947400709554314) (lf 15906611405) (lf 3350935)) (node (node (lf 47832447000599) (lf 128657893703776) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827363070096) (lf 53332287332377) (lf 3342661)) (node (lf 121506840682651) (lf 1414163272303001642) (lf 1941733) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 12027664485213765386246) (lf 112434528969722038816768052)) (node (node (lf 7600842271574581174406) (lf 133053792796736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12684992653) (lf 7583948817) (lf 3490079)) (node (node (lf 963853893275631750) (lf 138554169589866) (lf 963853893275631750) (lf 963853893275631750)) (lf 7852171315) (lf 1810525) (lf 3211609)) (node (lf 8117414157133615890572) (lf 33539064504349) (lf 16712016041) (lf 95667712540696))) (node (node (node (lf 2885902347) (lf 119858445107246) (lf 2885902347) (lf 2885902347)) (lf 783718705347707014) (lf 13490512009) (lf 942135)) (node (node (lf 1543675923) (lf 16241942642) (lf 1543675923) (lf 1543675923)) (lf 11745452175) (lf 120410953375891) (lf 3359023)) (node (lf 17044376608787) (lf 3825655859) (lf 139103322218709) (lf 3342691)) (node (lf 35736342749213) (lf 139101174472885) (lf 129758144315562) (lf 10940022812))) (node (node (node (lf 112709673787531) (lf 15033172022) (lf 112709673787531) (lf 112709673787531)) (lf 1400875) (lf 129206509461643) (lf 1711436585663037500)) (node (node (lf 14161436819) (lf 123159664394326) (lf 14161436819) (lf 14161436819)) (lf 106114751783085) (lf 14832803989) (lf 3473723)) (node (lf 120407060603027) (lf 66524816023577) (lf 1843420) (lf 3211639)) (node (lf 53330676293649) (lf 1581121) (lf 139104127393965) (lf 138548935098396)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 319523) (lf 1728707) (lf 7718199347)) (node (node (lf 113809185431687) (lf 136351925076026) (lf 113809185431687) (lf 113809185431687)) (lf 3020251149) (lf 1695823) (lf 3547567)) (node (node (lf 47830836371463) (lf 138553498501216) (lf 47830836371463) (lf 47830836371463)) (lf 63225878470707) (lf 1794139) (lf 3244363)) (node (lf 121508719730843) (lf 12685107379) (lf 15571108038) (lf 113259361976336))) (node (node (node (lf 110511187370119) (lf 16107462768) (lf 110511187370119) (lf 110511187370119)) (lf 1876137) (lf 118210990497927) (lf 139104664576213)) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (lf 1433647) (lf 7583899665) (lf 3227941)) (node (node (lf 84122774184073) (lf 136355683172466) (lf 84122774184073) (lf 84122774184073)) (lf 7852236853) (lf 68725987057749) (lf 3473755)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 9150666052578913616040) (lf 13087473688))) (node (node (node (lf 10403029131) (lf 128654538260526) (lf 10403029131) (lf 10403029131)) (lf 3825606697) (lf 58829979639883) (lf 8121131113)) (node (node (lf 3422773267) (lf 16913031292) (lf 3422773267) (lf 3422773267)) (lf 35737416622125) (lf 8929206032956583854226) (lf 3506479)) (node (lf 32437539397651) (lf 3691405335) (lf 139103322218653) (lf 3457387)) (node (lf 53328528793625) (lf 139100905971869) (lf 68726792478797) (lf 105563585773596))) (node (node (node (lf 112710479126669) (lf 16107044918) (lf 112710479126669) (lf 112710479126669)) (lf 58827026554891) (lf 8634004080183119200394) (lf 139104664527037)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 5973401623) (lf 3350935)) (node (lf 120407194820755) (lf 136901614280857) (lf 1843360) (lf 3375485)) (node (lf 88521357598865) (lf 1441187618913386528) (lf 9298240007367613317292) (lf 10603642910))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260301500446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 12953526433) (lf 16175169768)) (node (node (lf 17043571204103) (lf 12482797626) (lf 17043571204103) (lf 17043571204103)) (lf 129204361732267) (lf 6241755211) (lf 139104597278908)) (node (node (lf 954862087250813074) (lf 15369715802) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751733905) (lf 14430126230) (lf 3522881)) (node (lf 8043618172539944263826) (lf 864792845361676440) (lf 8929278099347788546210) (lf 3383707))) (node (node (node (lf 10134560903) (lf 12886237248) (lf 10134560903) (lf 10134560903)) (lf 1400995) (lf 1679561) (lf 134156727894226)) (node (node (lf 113811198697611) (lf 117660629778496) (lf 113811198697611) (lf 113811198697611)) (lf 90673421238059478307651596) (lf 13893157006) (lf 3391773)) (node (node (lf 87421443301511) (lf 16242221170) (lf 87421443301511) (lf 87421443301511)) (lf 133603213598867) (lf 121510733439179) (lf 3457359)) (node (lf 121508719730837) (lf 12550824091) (lf 1908841) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 11677384750) (lf 900812294115631238) (lf 900812294115631238)) (lf 1368103) (lf 14430036103) (lf 136905641074869)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3211559)) (node (lf 101715631349897) (lf 12685090997) (lf 139103322218715) (lf 3408225)) (node (lf 10671579287) (lf 139101174472891) (lf 1630362445917274154) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 12482723894) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 129206509478091) (lf 16712106216)) (node (node (lf 12013707411) (lf 15369617486) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 5973385237) (lf 3359031)) (node (lf 32437673615371) (lf 35737953558569) (lf 9298167940976811344028) (lf 3408241)) (node (lf 53328528777241) (lf 1581243) (lf 132507057873069) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 10604027934) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 1597507) (lf 16175136944)) (node (node (lf 25840603750411) (lf 119859250413626) (lf 25840603750411) (lf 25840603750411)) (lf 129204361715851) (lf 14832738507) (lf 3195139)) (node (node (lf 17044108140551) (lf 136354072559706) (lf 17044108140551) (lf 17044108140551)) (lf 7084346957107568115856) (lf 66526963769431) (lf 3227973)) (node (lf 85835946946058649289785356) (lf 1531963) (lf 958565) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 434221) (lf 1876181) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 15369502784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685025453) (lf 6510207049) (lf 3408159)) (node (node (lf 118208171532423) (lf 131957099724906) (lf 118208171532423) (lf 118208171532423)) (lf 3825639475) (lf 120960977617050) (lf 3162451)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 16175145161) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 13087653934) (lf 1812062219) (lf 1812062219)) (lf 11745435815) (lf 729161) (lf 991319)) (node (node (lf 792721505079378056) (lf 15705071722) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318524477583) (lf 133605361361107) (lf 3309867)) (node (lf 828750302635278472) (lf 16443220149) (lf 139103053766861) (lf 3162467)) (node (lf 1318945) (lf 139100906021037) (lf 129758144512202) (lf 136349643374616))) (node (node (node (lf 7453250302387237781643) (lf 13825065014) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 129206375243915) (lf 16712007864)) (node (node (lf 14161207443) (lf 136353267253326) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 16443416787) (lf 3211577)) (node (lf 87421711769739) (lf 35737953542169) (lf 6510321697) (lf 3277173)) (node (lf 35736342700049) (lf 1532063) (lf 139104396091597) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 133051511095326) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 811075) (lf 7852679251)) (node (node (lf 87420906365067) (lf 128655343566906) (lf 87420906365067) (lf 87420906365067)) (lf 8633913991695749628042) (lf 14832738445) (lf 3449251)) (node (node (lf 30238650327059) (lf 131956428636256) (lf 30238650327059) (lf 30238650327059)) (lf 1466419) (lf 53332287234073) (lf 3162439)) (node (lf 86322065875085) (lf 1414163272303001626) (lf 2007269) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 118211393167559) (lf 139104933028083)) (node (node (lf 7600842271574514024582) (lf 136352327729216) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906349229) (lf 7584096333) (lf 3522847)) (node (node (lf 963857191877664902) (lf 133057014022256) (lf 963857191877664902) (lf 963857191877664902)) (lf 4094107701) (lf 68725987057755) (lf 3293529)) (node (lf 1302559) (lf 68723570860085) (lf 136905372803273) (lf 10200989720))) (node (node (node (lf 5033385995) (lf 123156980039726) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 15638012041) (lf 712759)) (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (lf 11745419407) (lf 133605092909203) (lf 3408175)) (node (lf 17044376608779) (lf 3825655847) (lf 123709890928797) (lf 3342697)) (node (lf 53328528793629) (lf 106115557073053) (lf 129207784521898) (lf 95667980976156))) (node (node (node (lf 95118293049483) (lf 827446) (lf 95118293049483) (lf 95118293049483)) (lf 58827026571307) (lf 129207314768011) (lf 1711436585662906428)) (node (node (lf 7748434236364146507923) (lf 14362124374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 1098999269653364884) (lf 3506491)) (node (lf 102814874558603) (lf 94300641405253634983526424) (lf 15101296800) (lf 3252619)) (node (lf 88521357631641) (lf 35738222010417) (lf 9298240007368016167084) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 442403) (lf 1543626759) (lf 1543626759)) (lf 352291) (lf 1859779) (lf 134706483716307)) (node (node (lf 96217938927759) (lf 138550948364346) (lf 96217938927759) (lf 96217938927759)) (lf 7315234859) (lf 5302214671) (lf 3383707)) (node (node (lf 47832447049751) (lf 15704342629) (lf 47832447049751) (lf 47832447049751)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3293515)) (node (lf 121506840682637) (lf 12685107371) (lf 15571108006) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 1482925) (lf 13490512007) (lf 139104664576181)) (node (node (lf 97316511015053) (lf 14362001475) (lf 97316511015053) (lf 97316511015053)) (lf 26941189316623) (lf 7584096273) (lf 3260709)) (node (node (lf 101715094462613) (lf 138554706460786) (lf 101715094462613) (lf 101715094462613)) (lf 12416622771) (lf 68725987057741) (lf 3490139)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 1925227) (lf 113259898847256))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 7046897705) (lf 99739700883462732043010058) (lf 8121131097)) (node (node (lf 5570256915) (lf 117661569302606) (lf 5570256915) (lf 5570256915)) (lf 62125695688749) (lf 8929206034056095482002) (lf 3522863)) (node (lf 32437539397643) (lf 3691307031) (lf 139103053717661) (lf 3539307)) (node (lf 35736342749201) (lf 139100905906333) (lf 68726792478765) (lf 13087506460))) (node (node (node (lf 112711552966797) (lf 16241279030) (lf 112711552966797) (lf 112711552966797)) (lf 58827831861259) (lf 8634058123378647646346) (lf 139104664395965)) (node (node (lf 99516339626131) (lf 133055269191766) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849681) (lf 5839151127) (lf 3375425)) (node (lf 120407194820747) (lf 106115288604825) (lf 15101296800) (lf 3391869)) (node (lf 123705863954585) (lf 1441187618644951072) (lf 1974385) (lf 102265185058846))))) (node (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 12953460897) (lf 132506990739632)) (node (node (lf 25840603766799) (lf 13087752250) (lf 25840603766799) (lf 25840603766799)) (lf 102815948431499) (lf 893005) (lf 139104060407996)) (node (node (lf 954862087519248530) (lf 128657491050586) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 14430027926) (lf 3547567)) (node (lf 8043618172539944263818) (lf 1116998273120764072) (lf 827491) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 1466531) (lf 1745097) (lf 134156727894194)) (node (node (lf 113810124955783) (lf 119859653066816) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 113813011087502) (lf 3490077)) (node (node (lf 118208171548823) (lf 16643981413) (lf 118208171548823) (lf 118208171548823)) (lf 837768498751226002) (lf 121510733439131) (lf 3490127)) (node (lf 121508719730829) (lf 846779546229620890) (lf 66528037642281) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (lf 30239724216359) (lf 7896134315035445444742) (lf 9298262528114529304756)) (node (node (lf 720655664502898824) (lf 15033983072) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524510375) (lf 120410953392339) (lf 3309863)) (node (lf 6789122479188201341064) (lf 12416622741) (lf 123709890977949) (lf 3490145)) (node (lf 10671579279) (lf 103916399665309) (lf 1630361895557480490) (lf 128653061865496))) (node (node (node (lf 11476885643) (lf 12885426230) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 113813212455051) (lf 136905574121656)) (node (node (lf 14161191059) (lf 128656685744206) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 7852499029) (lf 3408183)) (node (lf 50029859659787) (lf 35737953558553) (lf 9298167940976811278492) (lf 3457393)) (node (lf 35736342732817) (lf 1581231) (lf 139104127639757) (lf 10469810204)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 123708011454621) (lf 581699) (lf 132506990739632)) (node (node (lf 43432789794827) (lf 123157785346106) (lf 43432789794827) (lf 43432789794827)) (lf 129205167022219) (lf 15906480331) (lf 3293443)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320616) (lf 53332287348761) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 1876195) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 1026937276964864194) (lf 68727597867123)) (node (node (lf 7600842263877932630150) (lf 128655746220096) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879686285) (lf 7584096335) (lf 3440927)) (node (node (lf 711652314142883974) (lf 133056611369066) (lf 711652314142883974) (lf 711652314142883974)) (lf 4094074931) (lf 120960977551514) (lf 3277139)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 16175145129) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (lf 11342766215) (lf 860233) (lf 991287)) (node (node (lf 792721505079361672) (lf 16107044931) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879702671) (lf 133604958691475) (lf 3326251)) (node (lf 828750302635262088) (lf 16443154581) (lf 121510733389981) (lf 3195235)) (node (lf 18144022470681) (lf 139100906021021) (lf 129758144512170) (lf 138548666662936))) (node (node (node (lf 9887797121270329483274) (lf 14362001462) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637881001) (lf 129207314800843) (lf 2072701)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 14295916693) (lf 3359035)) (node (lf 120407194837147) (lf 66524816023605) (lf 6510288929) (lf 3309941)) (node (lf 53328528744465) (lf 1433759) (lf 139104396091565) (lf 133051376877596)))) (node (node (node (node (lf 1597587) (lf 136350046027806) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 1630403) (lf 7852679219)) (node (node (lf 113809185431691) (lf 131953878499386) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 15906480269) (lf 3482023)) (node (node (lf 47830836371475) (lf 133055940280416) (lf 47830836371475) (lf 47830836371475)) (lf 32439284441139) (lf 66526963769369) (lf 3211591)) (node (lf 103914386186389) (lf 1414163272302936090) (lf 15638225095) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 15704809578) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 13893181639) (lf 136905641320661)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 7583932433) (lf 3178789)) (node (node (lf 963857191810515078) (lf 136355548954736) (lf 963857191810515078) (lf 963857191810515078)) (lf 3825639445) (lf 53332555816989) (lf 3359067)) (node (lf 17044242358287) (lf 68723570860077) (lf 136905372803241) (lf 102264782405656))) (node (node (node (lf 5033517067) (lf 11677769774) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 127556839325832) (lf 1684412238985347126)) (node (node (lf 1812127763) (lf 16644595832) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 133605361344659) (lf 3440943)) (node (lf 32437673631771) (lf 3825655831) (lf 139103322218701) (lf 3359083)) (node (lf 18144022437905) (lf 139101174472877) (lf 1941613) (lf 10469425180))) (node (node (node (lf 112710479093899) (lf 1876022) (lf 112710479093899) (lf 112710479093899)) (lf 58827831877675) (lf 8634058124478226456770) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 15369683030) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 1761367) (lf 3522875)) (node (lf 120407060603019) (lf 106115288703129) (lf 15101296800) (lf 3187075)) (node (lf 88521357631633) (lf 1441187618913452080) (lf 8855504637150434525356) (lf 10940039198)))) (node (node (node (node (lf 2617368583) (lf 1335350) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 11953940565911115726914) (lf 134706483716275)) (node (node (lf 113810124972175) (lf 12885450816) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 1504245711217672206) (lf 3293453)) (node (node (lf 84023517546404981246148614) (lf 15705350250) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 102816485367955) (lf 1558296054712647706) (lf 3342667)) (node (lf 121508719763613) (lf 12685107355) (lf 127558517047462) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 1876141) (lf 14430101703) (lf 134706483601589)) (node (node (lf 88520417992841) (lf 14362894422) (lf 88520417992841) (lf 88520417992841)) (lf 1360113478899417126) (lf 12396716463577138528272) (lf 3309861)) (node (node (lf 101715631349911) (lf 138555109113976) (lf 101715631349911) (lf 101715631349911)) (lf 12685058227) (lf 68725987057693) (lf 3539291)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 59930564976683) (lf 117657945423896))) (node (node (node (lf 13624254603) (lf 133052584837166) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 99740291179273090748661770) (lf 8121131065)) (node (node (lf 5570453523) (lf 119860592590926) (lf 5570453523) (lf 5570453523)) (lf 35737416622121) (lf 5973385299) (lf 3162419)) (node (lf 50031738724379) (lf 11437233557518980268054) (lf 139103053652125) (lf 3309933)) (node (lf 53328528793617) (lf 7084401006900703232156) (lf 110016382146554406048989228) (lf 113260167282716))) (node (node (node (lf 918828891648401546) (lf 16643981366) (lf 918828891648401546) (lf 918828891648401546)) (lf 90067113590792198824411146) (lf 8634058124478159274122) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 118211661586583) (lf 3408193)) (node (lf 120409073868947) (lf 136902151184553) (lf 1859683) (lf 3416479)) (node (lf 106113677910161) (lf 12953559225) (lf 7584194609) (lf 105563719991326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21224a0c4d10a01 0x1e524a1c2e705e2 0x250e4a1878f05ca 0x24dc48c84af11d9) (w 0x251e3c286aa928b 0x252e0dc89498dfa 0x1bf24a6c0630945 0x25241fd494f8f0a)) (q (w 0x254e0b481b892a3 0x1c0a382c69b0e09 0x255635983fd0d32 0x223a4abc02b0949) (w 0x160c2cd495982d2 0x25763c286d292b7 0x128a4afc9470e85 0x1e1437749618102))) (q (q (w 0x259625e878a92c7 0x8bc38887410d7d 0x1b4a4b4c41f12cf 0x11bc294496b929e) (w 0x25be21f84a092db 0x1d8a4b8c2650b75 0x19425249738f0a 0x25de24c842e92eb)) (q (w 0x128a4bcc0610945 0x1ad24bdc42f08ca 0xb425246b58d36 0x25fe17283fc92fb) (w 0x260648485370fd9 0x260e36c87690d61 0x141a4c2c09f0949 0x5a40dd49878252)))) (q (q (q (w 0x21424c5c1e11313 0x21fa4c6c8610c9a 0x21ba4c7c64d0caa 0x263c4c8c8ff0c9e) (w 0x265613c82c09327 0x265e0f081dd0f41 0x266611383250031 0x1adc36fc7770dbd)) (q (w 0xfda4cdc22f063a 0xd24324499d8762 0xafc4b5899c933f 0x268e4c181ba9343) (w 0x26960ed810f0379 0x1bf24d3c33d064d 0x178430249a992c6 0x26b631a86289357))) (q (q (w 0x26be1fd89490379 0x26c63be877f0e89 0x26ce1f483e70ff1 0x26d645f882f0031) (w 0x1d1a4dbc69d0ef5 0x26e638187478e92 0x1c9a392c7690e49 0x1a5437447278e92)) (q (w 0x1aae4db86aa8d2b 0x1ba63be877f0dfd 0x1d0c4dbc7850e6d 0x26f634c86f49377) (w 0x1ab44dfc77f0de1 0x26f64de873c9383 0x20c646188310031 0x62461c9b70ef5))))) (q (q (q (q (w 0x624e1c84311b6 0x62412c8a1104a 0x62419c833118e 0x10ba411c8871046) (w 0x14ba4e2c5570aa6 0x1b624e3c54d08c6 0x1c0416186d98d2e 0x16541ef86829393)) (q (w 0x272e11f82410b26 0x1b4e34e86d30585 0x6160c3800f0309 0x61e00980170305) (w 0x20d621788350031 0x273620c841b0a51 0xe52372c7850dc9 0x193c43649cf862a))) (q (q (w 0x3a409b49d191da 0x275632a886693a7 0x195440349d7914a 0x207c00c49d98ff6) (w 0x1a6c36e481f90d6 0x21bc1b488fe8dbb 0x195444049db914a 0x277e2a6842e93bb)) (q (w 0x21cc437850d10fd 0x1df63bf877c93c3 0x246234cc6990d65 0x1ace43988a906d2) (w 0x278e479864d1231 0x20be47b882f0485 0x27962c985950d05 0x210e49588430485)))) (q (q (q (w 0x279e3fd864f102d 0x1a4e11786930d81 0xcde20f833712cd 0x19a2360c4710a5d) (w 0xfb443249678c6a 0x27ae4dc83fa93d3 0x27b620b841b0a11 0x27be433864f1169)) (q (w 0x21cc4f8c64f1231 0x1b9e4df86e693e7 0x173a4fac6350c4d 0x27241fd49f78b06) (w 0x27ee3c2872093f3 0x15ca4fec77f0e71 0x10fc25249ff938a 0x280e31a86649403))) (q (q (w 0x23ea502c7250d61 0x17b43054a078b56 0x128403280ac9413 0x11c42944a0b894a) (w 0xec41d787f2941b 0x1fbc1d78898941f 0x1f541df88629423 0x28564aa81bc9427)) (q (w 0x285e40d884d0031 0x20ae45d882b0031 0x22ee2c785950c49 0x286616189830379) (w 0x119414285eb0ba1 0x286e26585048ba3 0x287612f82650c19 0x287e2c885950ccd)))))) (q (q (q (q (q (w 0x240a510c6970ecd 0x288e3f2891b0a72 0x289615482b50ba5 0x12923abc7850ead) (w 0x9e41cb4a278886 0x8e41c44a298772 0xb8c1fe43898716 0x27264e483fc8717)) (q (w 0x1292515c5d70c15 0x2a42524a2d8882 0x131c2814a2f8882 0x28ce133830c9463) (w 0x28d620b84190941 0x1dea51bc6e907f1 0x9bc22b4a398eae 0x28f625e88fa9477))) (q (q (w 0x129251fc5930bf1 0x1bf41fc4a418066 0x29164d483949487 0x1ddc3444a4787f2) (w 0x8bc00286b71493 0x293613a827b1497 0xb12527c2d90c15 0x25ac1fd4a5184f2)) (q (w 0x1a240024a538582 0x11c425146898d16 0x29563be87648d17 0x20ca52bc62d0ce5) (w 0x1dfc36a417b82f6 0x1f32378c6f114b3 0xfe252dc36706d2 0x26a41cb4a5d9352)))) (q (q (q (w 0x226c13c88609353 0x1a6e34d86f694bf 0x175237bc9630ef5 0x128a530c06700d2) (w 0x1942ea4a6388de 0x12f44744a6580c6 0x29a62f085ce94cf 0x1c02390c9730e41)) (q (w 0x1a0234bc7670d2e 0x12f440947678bc2 0x277e2a489de92e7 0x14b2281c1230a05) (w 0x1da43ad4a6b82fe 0x1a02537c6f314db 0xe52538c687069a 0x9e42e24a738636))) (q (q (w 0x1714537839694eb 0x29de3bf875894df 0x29e61d485d70d0d 0x1d6253dc5ad0c09) (w 0xb64306475994b2 0x106420d853094b3 0x1c243bb872c94fb 0x1c243bb87188e5b)) (q (w 0x15ca38cc41f08ba 0x11bc2984a7f8a8a 0x217417187a49503 0x19da541c2bb05ca) (w 0x28e433b4a858bb2 0xdae1b588b4950f 0x15ca544c4350a0d 0x14c2545c42f09d6))))) (q (q (q (q (w 0x10fc2534a8d89a2 0x2a462a1842e951f 0x1e52549c3b90fb5 0x10ba54ac8b10966) (w 0x175c5274a9788c6 0x2a66246852c949f 0x191a54dc4eb085d 0x2a76332866d0692)) (q (w 0x2a4254fc33f07bd 0x7042bd4a918a82 0x2a8e0e085769543 0x1ec63dd87b10031) (w 0x1a7634e877b0ced 0x107c0028a490e11 0xc5c18c8a4a9493 0x1d41ea81a8954b))) (q (q (w 0x8c61188018954f 0x159a4f5c9eb0ae1 0x14122b2c5650852 0x11a4297456789a2) (w 0x13c43124aa98a9a 0x2ab6266852d1557 0x2abe332826f0cd1 0x2ac642280870f21)) (q (w 0x2ace0dc895f0ae1 0x6e254cca990a61 0x1dfc3564ab58222 0xe544e081ba956f) (w 0x15e255cc3b103ba 0x27041cb4abb842e 0x2ad60ab8ab5157b 0x14b4294806908f5)))) (q (q (q (w 0x2b061df83f8957f 0x1cda2fcc4930bf1 0x13d234ec51d0d3a 0xc1c3034ac389fe) (w 0x2b1e2ec85c0958b 0x2b260148453008d 0x15c2565c5ab0c19 0x2adc39c4acd89f6)) (q (w 0x5a429089530e73 0x116c0ac8520956f 0x181415885f8959f 0x1da439d45f98c1a) (w 0x171c28e875b8eb6 0x55c0dc476988b6 0x32c011804695a3 0x10fc2844ad3819e))) (q (q (w 0x2b5e29a852095ab 0x15c24bcc06912f1 0x11256cc51f1376 0x179c2e64adb84da) (w 0x169c177860095bb 0x2b7e257885c8b4f 0x254570c071018d 0x1c4e389841e95c7)) (q (w 0x19da572c037028d 0xec44234ae78dd2 0xa3c4cc4ae99092 0x2bb6109857a95d7) (w 0xa42577c4f10ae5 0x6e2578c327001e 0xfb43fc495f92be 0x1d2c3828ac095e7))))))) (q (q (q (q (q (q (w 0x2bde257884e95eb 0x1412375c7070dd5 0x128257cc5010066 0x2ba257dc4a3005e) (w 0x26ce3fc89b307da 0x15e2574c3b90729 0x193c4224afd839a 0x189431b8aff90c2)) (q (w 0x2bac1484b018b06 0x2bac5784b0380c6 0x16cc2cd859d006a 0x17541a182430c92) (w 0x17ac2c186250c56 0x2c04217848f0bce 0x17ae42688591036 0x10bc578c4930ae5))) (q (q (w 0x12cc3c74b018992 0x1d343bb8708960b 0x116434e4709883e 0x123c4b78af6960f) (w 0x213442c84c9085e 0x19544224af78bd6 0x2bdc585c8511613 0x9843364af790ba)) (q (w 0x1752586c5b30b3a 0x2c045854b0f8522 0x213442c8af710aa 0x1c3420f4af78bd6) (w 0x167401a84468e1b 0x110c2d14b018b36 0x2c0e58184a29623 0x25c62cd89710b45)))) (q (q (q (w 0x1752589c5ab0cc9 0x160c00c84731606 0x110c4be85a29607 0x2c0e2c18b0312fb) (w 0x168a587c479161d 0x2c3c003844704a6 0x2c042d782430642 0x206c5814b0f8b06)) (q (w 0x189c58785e5109a 0x133c26684c909da 0x2bdc2f285e3085e 0x17ac42688591036) (w 0x5a44d945eb8b06 0x2c0e31a868095ef 0x211c587c1690731 0x2c5e3168674962b))) (q (q (w 0x107a58cc1690a41 0xd0c32447118e22 0x15ea58dc6250c56 0x1cb420f42038406) (w 0x2c763a4873c8e5b 0x211a58fc1810a61 0x253c39b4af395e6 0xe8c58a473787f2)) (q (w 0xe4a4a7c31504e6 0xe8c4a788471366 0x2bca4a7c31504e6 0x13d24d9c15902be) (w 0x15243404af38202 0x2bd657a8570962b 0x173c2e6806b08f1 0x18ec2a986809643))))) (q (q (q (q (w 0xe8415482909647 0x2bbe57786248743 0x10bc592c48d0ae5 0x1734426885915de) (w 0x2632577c5eb0b06 0x2ab4077801915f2 0x18dc315884d1036 0x1ac42684790c4a)) (q (w 0x2bdc56b498d8852 0x1d243bd873d0cea 0x211c37786f50f0a 0x1bbe29a83a3129e) (w 0x214a39ec43f0a01 0x218c4c6846f0dde 0x18ac31689f70c76 0x160c2e684590c4a))) (q (q (w 0x1e1657788550bd6 0x218a423c6f70ce9 0x123442986870dde 0x21543c2842f08d2) (w 0x18b4426885915de 0x1ac1d084590c4a 0x27dc2c1862b0b9a 0x18121d0c81b0bd6)) (q (w 0x85c3c746ef8b56 0x2240dd47859092 0x253e1b383fc9037 0x94a194c2270651) (w 0x106c26c42538446 0x191e2ca864689b3 0x111a2c2c2290b09 0x106c26d4447882e)))) (q (q (q (w 0xa46112829089b7 0x11e2149c2250525 0x106c26e44798832 0xc9e113832689bb) (w 0x19224c6c595133d 0x89414a46498b2a 0x11f620c847c852b 0x11ea2fbc5930bed)) (q (w 0x106423b447b8832 0x11fe20c847e88ef 0x17ea2ddc5910b75 0x164c2fa45fb8b26) (w 0x267e11389a68beb 0x10ca140c21d0501 0x10442304433881e 0x117e208845e88c3))) (q (q (w 0xa0a22ec41108b9 0x16242d44283843a 0x18ce2c686328b53 0x177a18ec21f0639) (w 0x104c26245df8b16 0x9fe10e827e898b 0x1602125c21b0495 0x48c50d45818442)) (q (w 0x266e10f899a934f 0x1250dc21d1499 0x1a44002468f8d1e 0x1634680048d23) (w 0x8ba346c6b7045d 0x1aec11746b78d72 0x1aee35e822e8d73 0xa92117c6bf045d)))))) (q (q (q (q (q (w 0x1c2c20f42a58da2 0x107e387841e8d7b 0x1a9232bc7730cad 0x1d2435346a58efe) (w 0x1aa638386a88d4f 0x1c5235fc7770e99 0x1ddc36146d18eee 0x1c1e3bc874e8d87)) (q (w 0x1ada002c7790009 0x1de435e46b78ef2 0x1ae63ba86b88d7b 0x1aea385c7750e19) (w 0x1d8420f46bb8ec2 0x1a7e3a0869e883f 0x1cc2386c7410e39 0x1d0439a470f8e82))) (q (q (w 0x1a3e3a0868e8e2b 0x1b22388c7410e21 0x1bec36746c98df6 0x1b8e37d86e28d9f) (w 0x62348c6fb0d21 0x8d400c42238446 0x8a61148018846b 0x62112c2250031)) (q (w 0x8cc00c4227844e 0x1bee3fb80188467 0x6238ec83d0031 0x1f4c00c47319076) (w 0x1d0642080188e6b 0x623a4c8370031 0x2c12140198f1a 0x4600882428017)))) (q (q (q (w 0x90a00ac0150485 0x10542c04243904e 0x163c2c245818b0e 0x8a620e82288b0b) (w 0x1bea121c8c90485 0x234c38e46fb9006 0x1cc646887308e3b 0x1d0239ac7dd0e69)) (q (w 0x23343a4474191ae 0x663cc80188e93 0xc9a3a6c1cf1569 0x3cc1d18291047a) (w 0xe845928a8a8e9f 0x160c2e6884d10b2 0x26fc1ca43a18bd6 0x1d860af8ae88bd7))) (q (q (w 0x1dce008800b044d 0xfe23bac48d0945 0x3cc3134777875e 0x124c305477989b2) (w 0x1e3638283fa8eff 0x6ea1c8c3910b89 0x55c1ca47d38e72 0x17ae2f586ac8fbb)) (q (w 0x18aa3fbc4eb1555 0x11f2413c62709da 0x1294250883780ca 0x165c3328afe9077) (w 0x1fdc58488510a02 0x10bc2b984eb09e2 0x28fa41ec84d10b2 0x2106302860d0562))))) (q (q (q (q (w 0x232634282b50bed 0x1482466c3bd0d25 0x14e40af86771186 0x18dc5894a4d8772) (w 0x1aae35586769517 0x2b1a555c539159d 0x8045824aad94da 0xefc3c24ab58af6)) (q (w 0x1dec0dd86770112 0x2b3c39f89b70d6a 0x176455a87f902b2 0x1f54299857b039a) (w 0x1e3439f47858ab2 0x26cc42485211426 0x217430582d9080e 0x124c2ac87d50f0a))) (q (q (w 0x73422d866f0a66 0x17023c2c5730af6 0x1e1441e478d8afe 0x2c2a1d0c3a110b6) (w 0x1e162b9848d12de 0x213a3eacae707f5 0xe8641e83a10f0a 0x15e23c2c57f0c55)) (q (w 0x18c14947f9841a 0x295652a86729367 0x4400a800b142d 0x2ba62608628956b) (w 0x240c44aef862a 0xc5426087848313 0x218c2ab85728f0b 0x17e21d0c83d0742)))) (q (q (q (w 0xb643ea4af78b56 0x16ac302860d0bae 0x2c162a185728fab 0xe8641e83a110a6) (w 0x147a41ec77d0ce9 0x116c34e4b099186 0x194c422469d8bb2 0x1ce428f4b2790be)) (q (w 0x2cae51586769653 0x2c2433a4b2d85b2 0x127a584c3b902be 0x186428f4b2f8e4a) (w 0xfe230cc6750ec2 0xf3c3424b319292 0x2cd615585fa9667 0x4242834b378baa))) (q (q (w 0x177c388875e9673 0x1d7e0328a168bbf 0x14b40748069142d 0x285e2828af90a52) (w 0x19ca584c5391611 0x211c3b04b3b8efa 0x185629c861b0c2a 0x190430dc8c90d01)) (q (w 0x2cf632086809193 0x186259fc4c10a09 0x147a30cc53902be 0x1a1a5a0c1590a72) (w 0x38c0824b43869a 0x14225a2c1b3035e 0xbc2844b478862 0x2d2e24685cc9693)))))))) (q (q (q (q (q (q (q (w 0x27aa55ac8591569 0x1cb42624b4d83d6 0x2d3e09385048e5b 0x2d462ae855f085d) (w 0x2d4e31d84c915e5 0x27da5aac2710299 0x7c41fc4b5784e6 0x140407684da96b3)) (q (w 0x2d7621c8b5b8a0e 0x2d7e21c85ad0b35 0x2d7a5b0c4390b35 0x3742624b638b06) (w 0x2d9e228860496cb 0x1d425b4c1270a0d 0x3742c084c50e1e 0x1d5c56b851d0b82))) (q (q (w 0x1316338877b136e 0x2122387c4390a0d 0x1c1416c830b07fa 0x12c439f860b0f1e) (w 0x2d9428e456f8ade 0x107c397856f15ae 0x212c42b84c50bb6 0xc2c306441f88b6)) (q (w 0x1cbe2c18b1a8adf 0x189242bc5830b99 0x16825b2c63b0992 0x18f43134b6b8872) (w 0x2dbe1e8801096db 0x1d5250bc4d1142d 0x10e428047558d26 0x19d44d8857096e3)))) (q (q (q (w 0x26e64dc85709363 0x10e44ef4b7387f2 0x2dde316862696eb 0x2de62d184510b39) (w 0x2d325bdc39f0d0d 0xd343244b4d875e 0x215c2468b2096fb 0x11142834b7f8b06)) (q (w 0x17845b385009703 0x18f4190862696cf 0x2c8430e86829707 0x2e1610785789643) (w 0x14b43148151139d 0x11e400784d8970f 0x2d762138b5c9713 0x2e2e21285ad1081))) (q (q (w 0x14ba5c6c109167d 0x15fc5bb4b8f88b2 0x53c070810696ef 0x2e3428f40e1829a) (w 0x2ca659481b8820f 0x10ba5c6c6930ee1 0x2e4e2a78b918a96 0x17342ea84931669)) (q (w 0x1ae43658280966b 0x2e5e0968b80972b 0x94a5ccc5e10ddd 0x17b43404b9b806a) (w 0x16745cd859a973b 0x2e7e1b083fc9737 0x17325d0cb0d1735 0x16d42174ba38bc6))))) (q (q (q (q (w 0x2e9e2d8859a974b 0x2e7a5b0c5b116c1 0x13c454e4b9f8e0a 0x1a1a54ec5ab1626) (w 0x19b25d4c5e9144a 0xec41fc4bab8702 0x2ebe0b9852c975b 0x94a5d8c3b107f5)) (q (w 0x141c2cf803104c2 0x2ece21c859f8cda 0x2dea56ec46915b9 0x2852554caa90bce) (w 0x99c3064bb58112 0x18142f28ab5176f 0x41e08381b89773 0x17a45ddc3dd0d0d))) (q (q (w 0x2efe153830c977b 0x27fa5e0c5330ae5 0x16ac56f49ff96ba 0x2f0e2f9868695bf) (w 0x14025e2c3b113d5 0x2b7c57f4bc788a2 0x28de51b86749793 0x2f245e5c5831741)) (q (w 0x18aa5e6cb2715fe 0x2f3442a4bcf89ae 0x1d2c5cf8666979b 0x7c455a85710c72) (w 0x212416c83030612 0x21743c7856f0c1a 0x2bfc59384af0962 0x1cde1d88736973f)))) (q (q (q (w 0x2f462f883030c1d 0x2ad25e9c3b10fa9 0x210430283830be2 0x14d457f8b9f0f66) (w 0x175c20f4b9f90c6 0x184428a8513098a 0x107e29a845b164e 0x12c44208bd10f1d)) (q (w 0x107c3d98383156a 0xd8431c84f7173e 0x18b4257885d0cda 0x216c4318bc90cca) (w 0x107e5858aff164e 0x107c31a8adf0cc9 0x2f3442a8aff164e 0x131608781b8883f))) (q (q (w 0x216e249848f0a51 0x6aa384c7090b01 0x2bdc42e4adf82ee 0x2c2c42c8a17095e) (w 0x277a5cfcaff164e 0x213450b84d1178e 0x18d43328b0b10b2 0x2f3420f8853173e)) (q (w 0x107e42a8aff164e 0x213631c83210c51 0x1892429c0790189 0x16c41d047798ef2) (w 0x215657f8b27083e 0x28da42cc58316c1 0x83410b88491426 0x12cc3c7857b039a)))))) (q (q (q (q (q (w 0xd84332862d10c6 0x2bfc20f88550cda 0x18e45dc88408f1f 0x21742da86650cda) (w 0x2c9c1d084250f1e 0x107c5e08aff083e 0x21262d886648f1f 0x2c9c1d088558c6a)) (q (w 0x107e3c7841f15fe 0x12823c7c007025d 0x186242ec43f08ca 0x10fc2cd46198772) (w 0x284e02b871890c7 0xa4250bc465085d 0x95c4b44aff8556 0x255e4ab850692d3))) (q (q (w 0x25c2534b278882 0x2ee62f48682973f 0x10ba464c8c9085d 0x129259ec9df167a) (w 0x10fc4b78b270ebe 0x2f1e5c9852e8ebf 0x10fc3af80ed0a0d 0x25342ea475f8e7a)) (q (w 0x12825e6c4731793 0x11945d14bd1886e 0x2f5601682529747 0x2f5e132843f094a) (w 0x1a4a5ecc62f0ce9 0x6f2177c2eb05de 0xcb44cd4bdb823a 0x107c3af884e97bb)))) (q (q (q (w 0x1dbc319441f9616 0x2e34319475f8e22 0xcec271875e8edf 0x2e3623984a29617) (w 0x13245efc6370c49 0x19dc585867097c3 0x2f8e24786049617 0x2f2a5f2c4d50a09)) (q (w 0x2edc3334be78b56 0x25bc41b84a497d3 0x165c4204837887e 0x10d44a0883a97d7) (w 0x2fbe19f832697db 0x2b125f1cbe31081 0x1ce40df4ac58b5e 0x182a5f8c1690a42))) (q (q (w 0x123454d4bf38bc2 0x218c5eb85a297eb 0x135c5d74bd7887e 0x141c076873c975f) (w 0x3a456a4bf7887e 0xe0c3364bf981e2 0x10dc5d34bfb8b66 0x2ff612f8252974f)) (q (w 0x15ea5ffc16b0395 0x13542804c01841a 0x26f41cb4c03886a 0x134421a8500980b) (w 0x302631e8684980f 0x1fa605c7d31555 0x57c28f4c0d8922 0x25c62c18970981f))))) (q (q (q (q (w 0x304601880ed0445 0x21e2609c4b110d9 0x1e4260ac87108de 0x14d45e24c17897a) (w 0x306621f8992978b 0xcda60dc4af10d9 0x96c150848909ca 0x207a19bc191031e)) (q (w 0x12cc43d4c1d82d6 0x30862598790983f 0x12f443d4c2390da 0x21ec2578872984b) (w 0x2bd629f8af4984f 0x27aa614c4af10f5 0x1e424f5c3bf0a7e 0x27c60b4c2b8962))) (q (q (w 0x30be1b9887e985b 0x21b2616cc2d1835 0x49c3da4c318966 0x304e60987909867) (w 0x30ca61ac3af07f5 0x15ac43f89e10a2e 0x30de2c185d49867 0x21ea61cc3bf1101)) (q (w 0x5b460e4c3b9836 0x30f660b887a983b 0x2dca61fc45b10e1 0x1a42620c51706e6) (w 0xfe2621c16102ca 0xce433a4c458776 0x1a32623c3bb07f2 0x2ec2624c2db05be)))) (q (q (q (w 0x1a3a625c3b11352 0x10ba0b3c16302ce 0x15cc626c5590aaa 0x2d3629b8b4c989f) (w 0x31461d5836d07f1 0x314e16d82df045d 0x21dc00a8011103d 0x155c61c87d698ab)) (q (w 0x28460b4c398ab2 0xb345fe4c57908a 0x2c62a42cd805a 0x31562bc887297fb) (w 0xfea62cc3ef0ff5 0x14a2527c677149e 0x1a1262dc52f01e2 0x26ec28e4c5d87b6))) (q (q (w 0x21dc5fe49bb8ae2 0x317e4bc881e97fb 0x31c06582691591 0xf541e88bfc98c3) (w 0x6bc07181b298c7 0x9c422a8ad281c7 0xac43434c65819e 0x25c40f4c67855a)) (q (w 0x160c59b4c698136 0x26645e74b3790ae 0x189a5e7c86b103e 0x28a2635c3210c72) (w 0x3a462f4c6d82be 0xddc1be8bfc98bf 0x31c60ac81ba98df 0x271c639c437085d))))))) (q (q (q (q (q (q (w 0x31d60f487d0938f 0x2a1263bc0ad0945 0x1bde1dc8a290dee 0x202a63cc9df0a59) (w 0x141a4b9c78b12e6 0x28fa608c5011822 0x26a41fd4c7b8556 0x31f609688329353)) (q (w 0xc9a63fc0eb044d 0x18ac3128c818686 0x321625987a09907 0x18aa643c4d10c55) (w 0x322626886250686 0x18aa645c2991495 0x32362688c89064e 0x166c2d1826504a5))) (q (q (w 0xebc0f383fa991f 0x5ee0be817a9923 0xe4a649c439191d 0x2bfc2e646f18de2) (w 0x1d642e24aff8baa 0x325621f85a28eb3 0x323a64bc439085d 0x124c2b14c99887e)) (q (w 0x180264dc6850d06 0x19a42d2862d14aa 0x287c4944a558cda 0x253e172894e943f) (w 0x171a64ec96b057d 0x10fc2d04c9f88b2 0xd1420483849943 0x168a204c669155e)))) (q (q (q (w 0x1672016c02d005e 0xed41c94ca38b56 0xf343414ca5862e 0xcf42c887730bd2) (w 0x19a45578665133e 0x189c312841b01e6 0x123c2ea4ca78c6a 0x12cc3c94ca98b9e)) (q (w 0x228a656c8891957 0x32c64548caf895e 0x32ce04580930f15 0x32cc40280870f35) (w 0x17fe2ff82c09967 0x22c265acc2d10e5 0xb9450a4cb7895e 0x32ee1df87e49973))) (q (q (w 0x1e52658ccb11161 0x32f645487ff03be 0x201465fc4af1015 0x309e613886c9983) (w 0x2852661c53f0ae1 0x17942e74cc5821e 0x21c432a88f0998f 0x1c2238c8e9993)) (q (w 0x25f41134ccb88f2 0x13341f58ccb08e6 0x1754654842f17c2 0xcf43b9899f0512) (w 0x19942c88aaf0cd2 0x189c312841b01e6 0x3306660881292fb 0x25f633285b112f9))))) (q (q (q (q (w 0x204c665c4af1009 0x333e25788dc999b 0x180425782e51145 0x228c04987fe99a3) (w 0x44005871c99a7 0x2c4114cd5924a 0x1cc266bc8930022 0x5466b4cd9895e)) (q (w 0x336e257888899af 0x136a66ec4b31009 0x1bea293c52709d6 0x54407800b0022) (w 0x12cc3c54cdf901e 0x338e00a882499c3 0x338a672c4bd1151 0x338e456800b0022))) (q (q (w 0x263631388271319 0x111a673c4b10f29 0x33943ca4ce996f2 0x33ae2c185a299cb) (w 0x228a676c5830b39 0x13ac26c4ce799ce 0x33c601d814899df 0x1e4c44784b11111)) (q (w 0x33d625888ea99e7 0x299a67bc5e90b9d 0x14dc3f94a678962 0x12bc3ef4cf98a6a) (w 0x237c257890899f7 0x243428b87c099fb 0x32b6656889699ff 0x340644785370fb1)))) (q (q (q (w 0x340e34987530b01 0x1e92657ccaf1161 0x2a6423d4d05895e 0x2cbc39d4d078a62) (w 0x183a597c51d0862 0x12c43d14d098cc6 0x3436306887a9a17 0x1ea2687c4af0f79)) (q (w 0x243a688c8ed0962 0x33e667c87e30a7e 0x1a0a689c4b111bd 0x12cc3de4d158c6a) (w 0x346624985f69a2f 0x2ba268dc5a50b39 0x12cc4964ae98c5a 0x321448a4d1d8f46))) (q (q (w 0x12cc3f64c8591c2 0x12c43ce4d1f8f12 0x1e7c68989029a43 0x242425988de9a47) (w 0x34143cd4d258f3e 0x32166428a6794ce 0x341621284270ad1 0x346a511ccf91445)) (q (w 0x17644084cf98afe 0x1a0c68c86849a37 0x141457c812e9a33 0x34a61558cde9a4f) (w 0x15ea695c1770a5d 0x26c37d4d2d839a 0x1fdc2b94d2f812e 0x34ce01f81489a63)))))) (q (q (q (q (q (w 0x85c2bd4d358422 0x17845a187669a6f 0x2d0e2d586068ecf 0x1e2a69cc6431625) (w 0x16dc5f44d3b8962 0x34f617c860c97d3 0x34fe40a86530ff5 0x19b25f4cbe90c6a)) (q (w 0x2fa466f4d41976e 0x116c4044be99a72 0x350e22d85209a73 0xc726a2c1790a59) (w 0x1b1c370824b0456 0xe5c00f80db0d1e 0x258c15f82c10726 0x9e41fb86fd12ba))) (q (q (w 0xb04026839681b7 0x1bf4115c95d12c6 0x36e13c83f701b6 0x170a115c2790455) (w 0x14d44044d4784f2 0xc9c0078afe9a93 0x18e45758cdf049a 0x160c40186250c56)) (q (w 0x353632a87fa9a97 0x337a6a7c43f13b1 0x16cc2ce4d51961a 0x6c61d481b09aa7) (w 0x8dc14285bb1735 0x111c00484d89aab 0x111426a86fa888f 0x10bc23484469aaf)))) (q (q (q (w 0x135c23a86fa888f 0x18344094b899712 0x3566064878b0966 0x215c2ea82ab1aa1) (w 0x160c212843d1712 0x279c31c86371a9e 0x215c2d98d28887b 0x10bc2238b011952)) (q (w 0x203c4018d57087a 0x18e431b8d4f0b06 0xd46a5443d93ce 0xaac66f85b30b3a) (w 0xd64f3858310ae 0x204c4028573197d 0xd4246848f0dde 0x203c401842f1952))) (q (q (w 0x279c31c86371a9e 0x10e44ec40358b06 0xc9a01ac43d006a 0xd44be443d81e6) (w 0x329a01ac9e70b06 0xfac5d044478b06 0x32a421785b11603 0x18dc31c832715d6)) (q (w 0x1c2c1880f1006 0x25f44f38035001e 0x356265fc9e70b06 0x17466f825f04c6) (w 0x2e22694c8050556 0x1754654842f0872 0x1c6a7880f1006 0x32fc413862b006a))))) (q (q (q (q (w 0x353c6944b898b06 0x1674035885714ca 0x2e241458cdf0b66 0x32fc3138639006a) (w 0x10ba01ac58313ce 0x2cda5c4c5e30b5a 0x18f45c485bb084a 0x1c1468c8e997f)) (q (w 0x1bea694c0350b06 0x189c14880f304a2 0x352e31c8c6b0c4a 0xc8437d82510521) (w 0x353e312862701e6 0x352c6a7863f197d 0x200c15585cb19be 0x160c2d18265101e))) (q (q (w 0x32fe694803512b6 0x168c11e8d4b13cd 0x352e69480350b06 0x13646a7c009191d) (w 0x352c66f828509da 0xd42d1895b04ca 0x10bc2348c110b06 0x189c41386490b62)) (q (w 0x34a44078803087a 0x19bc1448cbf10ae 0x168c1328d4b19be 0x32fe01a895b0b06) (w 0x279a694cd4f064d 0x18ac65f88190c6a 0xa141448d290c4e 0x168c1328d4b19be)))) (q (q (q (w 0x32fe01a895b0b06 0x16c4217863712f9 0x32fc654803512b6 0x279c401880f0b06) (w 0x32fe034818a806b 0x182a694c2150af5 0x14443e14d4b856a 0x143c48c450d8a1a)) (q (w 0x1efa286c50d0f9a 0xca2288c8f30a2e 0xca61a1862101e6 0x1436286851111fd) (w 0x204a288ccdd1025 0xf4466f4cdd895e 0xc0466f4d4f87aa 0x16ac4f34d51860e))) (q (q (w 0x18940758c809aaf 0x320641384c90a0a 0x35661bf837919bd 0x18326adc0351029) (w 0x73c2624d5d8b6e 0x357e4f08570898b 0x112686c4af1a19 0x7cc4054d6188a6)) (q (w 0x53a4cbc9970f16 0x9462f40c38186 0x30c0d4814b029e 0x358e60d8c5f8816) (w 0x3596183830117f9 0x31c43684910945 0x211404080931562 0xc1456484a49acf))))))))) (q (q (q (q (q (q (q (q (w 0x24c5588d6710da 0xf9c42284070102 0x21f26b3c3e90ff6 0xbfc60b4d6993ee) (w 0x30f26b5c64517fa 0x16c42174d6d85fe 0x21dc435887b1ad6 0x100c336826b0cd2)) (q (w 0x35ae203857b10e6 0x35942da8645085d 0x19a443b886b1ad6 0x6b2322c4030cda) (w 0x55c43887d71726 0x21ac0dd898902a2 0x2b443eb4d6b90ee 0x21b40a58c5f0212))) (q (q (w 0x10046b580931ace 0xd3c3228425108a 0x16ac135823d0622 0x100c334866d080e) (w 0xfa43fd83e510ca 0x217443c4d6b87ce 0x12bc2ec886f10da 0x1ac451086010ca2)) (q (w 0x54404981be90bb 0x317c0d4810910da 0x1f5c3da807b0296 0x21746b581d503b6) (w 0x18e4188888110fa 0xb6411e8643069e 0x9ac32285a50802 0x15ec43985ab10f6)))) (q (q (q (w 0x100c334866d080e 0xf9c42283e90ff6 0x21766b68bfc8c8b 0x15ec43985ab0c8a) (w 0x100c203866d04d6 0x21766b2885c8c8b 0x21ec42e8305182d 0xc145fe485d9aca)) (q (w 0x151c2bc4c5f85fe 0x55c43887d71acb 0x35a26b5c1bb1312 0xee433b8bd90bae) (w 0x15142a388810fae 0x30da5ecc53310fe 0x192c290887d08b2 0x14cc5ec887102d2))) (q (q (w 0x9e443c857910fe 0x1df436c82c104e6 0x35ac35686b113fa 0x101c16c885d10e6) (w 0x191442283e510ca 0xf9c1f487fb1562 0x15ec439485d98be 0x1fec203885d03be)) (q (w 0x217662f879107d2 0x1125ecc4070af5 0x3fc0a74d69804a 0x35b6049886c9ad7) (w 0x11646b7c4a310d9 0x6ec29080810126 0x1d2c3a186b5136e 0x21b45fa84a29ae3))))) (q (q (q (q (w 0x42404080930a0a 0x21dc43581b90376 0x2040498d6e97eb 0xfa43fd83e7108a) (w 0x21ec18587909adf 0x21b26b9c4af0962 0x13042808d731832 0x2fd435689fd0a3e)) (q (w 0x21146b8857113c2 0x14cc1f487fb07ce 0x35c63228bd910e6 0x3dc18a862d06a1) (w 0x1df40c783950cea 0x35d61dc86a5137e 0x1ab43a28bf51abd 0x277c3eb88811aea))) (q (q (w 0x21ac6b888711726 0x2114200840310ee 0x21741f2886507ce 0x21cc29983e90ff6) (w 0x31a25fac64517b2 0x14042838a0b01da 0x21b421a8b27094a 0xf9c2b88d7313c2)) (q (w 0x2f64439853307d2 0x4443da4d5f8c8a 0x10d4229886f029a 0x204049886d094a) (w 0x1ad40dc81bb0212 0x100c5fa8d5f0e96 0xfa43fd83e7108a 0x10e44a04bf5880e)))) (q (q (q (w 0x2e4c325899310fa 0x5a40ab88710fae 0x219443b886b17ea 0xfa43fd887f07ca) (w 0x358c43d4bf58c8a 0x1ed43eb830b01fe 0x77c0ed81d50f22 0x100c5ec887317ea)) (q (w 0xfa43fd885d0802 0x30c6b44bd9880e 0x3fc6b581b30296 0x2bec63b40c38472) (w 0x32fa5fac3e907ce 0x6cc0718103152e 0x21b44bc8bf5181a 0x21dc43587910962))) (q (q (w 0x21cc11e83e907ca 0x160c43c4a978af2 0xb0443e8b9b04f2 0x6ec35886d90c96) (w 0x21ac081842f1ace 0xf9443282d910ee 0x8e42dd815103b6 0x21cc3da8a970616)) (q (w 0x2f64322857910fe 0x10041f487fb10ba 0x30361f38845080e 0x21f4264863f09e9) (w 0x10bc43f864b1326 0x2a5c60681b300f6 0x2174061887710d6 0x101c5ec84030802)))))) (q (q (q (q (q (w 0x2fd460940c38c8a 0x10bc248807b00ee 0x30c0d681af0206 0x2174200887710d6) (w 0x101c5ec857910e6 0x28a40838c148187 0x26dc6b7886d13c2 0x6ec6b9857112c6)) (q (w 0x63c35687450d46 0x220429f83b91aea 0x100c07b834f0d0a 0x21741f388450802) (w 0xf9443281570c8a 0x21cc1f487fb03aa 0x3de2038bd90af2 0x42428b814b0f69))) (q (q (w 0x1ab43a281b90ae2 0x7540ab853f1aea 0x18f4325887c8207 0x40e08188810d0a) (w 0x100c06187d701ee 0x21fc1f288650802 0x21cc1f487fb10ba 0x19142038bd90af2)) (q (w 0x100420181028187 0x217443f83e510ca 0x15e443983e90ff6 0x40e322840717b2) (w 0x306c083cc190949 0x1fc18580bd10f6 0x1f5c0d681b300b6 0x217411e84010206)))) (q (q (q (w 0x101c5ec857910e6 0x1fe06184250c8a 0x21f42d6895b1715 0x31a4188864b1832) (w 0xf9c6b9886d020e 0x3f4061823d0472 0x21fc200834f0d0a 0x217407b87d70c8a)) (q (w 0x2f642bc887300fe 0xdec6b5407f880e 0x484092881e817b 0x3de10085788187) (w 0x149a07ec41d0b09 0x265c65e410381e2 0xd3e04f8d2e820f 0x1dca200c63b1629))) (q (q (w 0x164c5c44403802a 0x16164e68abe8a4f 0x1cb231fc8bb1635 0x16343af46458826) (w 0x1d7e20b89c68e5b 0x2ca3b9c1eb13d5 0x4d2058c0b1000e 0x11e2059c1310012)) (q (w 0x4c62e685cf00d6 0x2d4a09ac2430805 0xee430a44038aba 0x21760f88c408c2b) (w 0x2c824cbc54d1551 0x7543f949c78836 0x224c66b49e19236 0x209c324862693d7))))) (q (q (q (q (w 0x2aa60158b48952f 0x15c20c4c0070311 0x12c43d54abf8e8e 0x116c5264b1591de) (w 0x2c862c981309637 0x2d262c885930c0d 0x128a5a9c5d90b85 0x85c6704b8980d6)) (q (w 0x7943ed4bd99016 0x16745bc85ba97eb 0x1446288878a981b 0x2f62609c4b111d9) (w 0x1ac1484bd9895e 0xa4260ac5cf0b9a 0x27dc42b806b054e 0x16a63aa85a89837))) (q (q (w 0x17ea3aac34d0ccd 0x1d02620c5cf1952 0x24a40058011002a 0x32f667485a298ef) (w 0x171a66bc45b0a45 0x11bc57d4ce988b6 0x357e2f7860a9a5f 0x358e5a088c30ce9)) (q (w 0x171a6b3c455008d 0x12cc475475b8eb6 0x541144d698f4e 0x35be2c7800b0022) (w 0x191a6b8c0150445 0x14e4486464789da 0x13443124d738fe2 0x35de2688af89aeb)))) (q (q (q (w 0x54e0aa81530d21 0x14ba0aac10d0d21 0x11d458f4d7982f2 0x310415885ce9af7) (w 0x35fe07486fa9afb 0x2ba628f8ae90ce9 0xc1c6c0c5af0c19 0x205401a88109b07)) (q (w 0xdfc2d9866c9b0b 0x36261bf86669b0f 0x199c6c483791add 0x362e2d58ba09b13) (w 0x15ea6c6c3850cd1 0x543d841f983f2 0x1f1400587c50022 0x4400587489b1f))) (q (q (w 0xfda6c8c91f002a 0x8924b5c2c112d6 0x20aa6c9c0150016 0x239400a80110016) (w 0x365e1838d5c9b2b 0x199a6ccca09085d 0x1f8a6cdc6830c06 0x6ec4c48d9d82ae)) (q (w 0x9e43ac89949b3f 0x366e6cd8aca8eb3 0x1fa6d0c5ab1735 0x190c00a8cd50ca6) (w 0x365c6cd85950c6a 0x2ad26cbcacb0602 0x194c66a4ab587ce 0x546b7813513ea))))))) (q (q (q (q (q (q (w 0xf5c32c8a1f19ab 0xf5c5fe8d9707a6 0x181250fcd9707a6 0x183a6cdc5910b26) (w 0x365c2db86670cf6 0x199a50fca1f060e 0x9e45374d978c6a 0x238422d890294df)) (q (w 0x36760b48d9c9b47 0x2ada6d2c6790ae5 0x194c38e4da788b6 0x17bc66a8bfc9b53) (w 0x287c1bf83790b26 0x35bc15d8da099ab 0x2ad450f837906fe 0x2ad650f837f06f2))) (q (q (w 0x2a6e0068a9b15f1 0x36ae08e810f0f7d 0xc0450f8d090d05 0x287e66a8ab507ae) (w 0x21e2373c6e70731 0x20ca55ac86504f2 0x335600880150016 0x34260af81690fa1)) (q (w 0x21ba6d6c1590fb1 0x4466d587b50222 0x36be0eb81db0f41 0x36c616089831311) (w 0x36c2488c91119a9 0x36c60ef8cd5810e 0x11444a04db384f2 0x1fdc2cb89409b6b)))) (q (q (q (w 0x2a6453e8db5085e 0x13126dac4d10a5a 0x31fc2824db782ae 0x33de1448cf69b73) (w 0xfe26ddc2e507f5 0x17ea6dec36703b2 0xdec0974497892e 0x28626dfc00f000e)) (q (w 0x1ec2b04dc18126 0x28526e1c1ad0352 0x1dc26e2c2e3010e 0xccc18e86330dc6) (w 0x1f842a886848dc7 0x23f23b8c90111e2 0x15ea6e3c6530caa 0x16443324dc983fa))) (q (q (w 0x250c4584dcb8b2a 0x2b9c4ce49439506 0x3736133830e95cf 0xc9a6e7c5d91a8d) (w 0x9a41874dd1801e 0x358a187c0cb018e 0x14126b1c3bf0a72 0x30142904dd381d6)) (q (w 0xadc15880ca980b 0x2e4065879c9bab 0x21c40340b9839a 0x23361dd88cc9baf) (w 0x14f429d83390e59 0x1764542867307f2 0x14f429d87129bb3 0x1bc637882be9bb7))))) (q (q (q (q (w 0x18be31786311a05 0x1d4a318c2511621 0x7c1254b1185de 0x1c22681c2bf0582) (w 0x14f429d86130972 0x1bfc3be8a850ce6 0x1c62309c5d907f6 0x14d429e853b095e)) (q (w 0x1bfc3be8a850972 0x5c44da470987f6 0x2e604080b88e33 0x340a6eec0710351) (w 0x371a681c68d0d86 0x135c5354ddf8b06 0x378604d8a2694d7 0x2d5a6f1c1750451))) (q (q (w 0x2ebc3f04b578bae 0x14cc29a853f11e2 0x379e2378c5a9bcb 0x14bc0bb8afb1369) (w 0x348617e8d209bd3 0x2afa59dcb3b0dfd 0x19d451b87810cc2 0x197c32e8b728f03)) (q (w 0x59434447818f02 0x2afe2d5866682cb 0x23e44378ddf0c4d 0x160c1268d5296e7) (w 0x264c31c882f1aa7 0x371c47c828516e6 0x281c306428590de 0x2c4c47d4b7391f6)))) (q (q (q (w 0x1dec25c8dd89bd7 0x170c3ae87570e0a 0x7846f58dd98bb2 0x2dca6f6c273117a) (w 0x8242bc42c98592 0x1efc0ab85330fc2 0x1dec6de8397150a 0x1d743ab87050d36)) (q (w 0x23cc16485d90b86 0x15fc4c9864f1bda 0x22941d8886f0c4e 0x222c1428273100e) (w 0xbd441742c98c22 0x37b647d8b7305f2 0xd4c2c08b111339 0x1d5c1c98ca50b86))) (q (q (w 0x1e0c3bd87050d36 0x18e46f685d90ce6 0x23d4164862d1326 0x22941d8886f105a) (w 0x1844445828504e6 0x37a2142c86f1b8e 0x14d447885331bca 0xfe405c849e8593)) (q (w 0x1c144fd843106c2 0xac446e895b0cda 0x16c43c1877b056e 0x10bc339882f174e) (w 0x18b431c85d708b2 0x173c2ea88271aa6 0x264c6ef897d1952 0xec443788bf11ee)))))) (q (q (q (q (q (w 0x21ba05cc8f9114a 0x2e605c8b119b8e 0x1e726f4c5d70ddd 0x123c4204ded85e2) (w 0x16ac33782c90dde 0x7843ea853f0fc2 0x14ec29a8a128593 0x2b1c6ec84b90a7a)) (q (w 0x126c16488fb150a 0x18442de88f5117a 0x3484306453b83c2 0x12bc47d453d8b56) (w 0x295c313453d8a7a 0x14ec47d857f0bb2 0x1df429e88dd0592 0x193c37e86ff0eae))) (q (q (w 0x23cc0f083f91326 0xfe2420c5bd10de 0x18e45894a139a5a 0xbe417a882f1a43) (w 0x2a126ecc5ab0c1a 0xfe437f877d1782 0x376447d83b11a5a 0x201c1d888411326)) (q (w 0x37662d5866c9083 0x2040508ded135d 0x165c25788dd094a 0x37b60f086270cce) (w 0x12d42c0845d158d 0x1343a9871f095e 0x254c0de81b905de 0x1c1435a875707f6)))) (q (q (q (w 0x18b433987830ef6 0x376447d85d91bda 0x23d447981e106ae 0xd8430883b1105a) (w 0x2bb43ce4ded86c6 0x281c2ec8a5505e2 0xd9c3df8ded0cda 0x21bc420836113b6)) (q (w 0x2e440388a50762 0x222c43782851b8e 0x7842bd88f28173 0x209c26c4285839a) (w 0x16fc29048418c56 0xfbc05c4ded8cee 0x137c226872c8173 0x19d42b883170906))) (q (q (w 0x1d0c1ca8ad70a3e 0x251c4df89fd0efa 0x2ba218bc5350d5a 0xe62574c77d13fa) (w 0x151c5c24def8632 0x1cb26f8c1570fc2 0x19d4243844d09d2 0x14fc2b88677031e)) (q (w 0x37d64e081be9be7 0x37c44784df7872e 0xde43344df182d2 0xf9c05c4df98c72) (w 0x2a040c9896c8173 0x2a0623785d50c46 0x4da6fdc5ad0c19 0xcf40a58d6b004a))))) (q (q (q (q (w 0x292a1a0c3230682 0x4541b2836305d2 0x1bf40dc83f907f6 0x258c04280830d32) (w 0xec41ca8ab90dea 0x14ec30988fa9497 0x237454088f90592 0x23cc32789930a7a)) (q (w 0x1d5c43788f5117a 0xfec37f877d0dfa 0xc4a164c1cd05b2 0xca411c823d157e) (w 0x14b44c98327133e 0xb242a3820d175e 0x55c13988f10fc2 0xe541c9815102d2))) (q (q (w 0xb641fd86fd12c6 0x22941d880b9062a 0xb260e6888b100e 0x14b44cf8329157d) (w 0x222c5e985331bca 0x23c44c98a3d0627 0x1e74525815102d2 0x22f4104820511e6)) (q (w 0xc54437882d11ea 0xca60e6888b0172 0x204122827305ad 0x258c0de835f0726) (w 0x36f437e89470dca 0x21bc3df811106ce 0x2f0433a453b8762 0x23cc334862d0dcb)))) (q (q (q (w 0x276c1b483631be6 0x1bf43bd83f906c2 0x1bd44b186a70e8e 0xca43f08157072a) (w 0x22f40e682c90a76 0xec405c831510de 0x222c3088807114a 0x23e43098ac68593)) (q (w 0x23ec251845908de 0x14f446e8313059e 0x1d5c47a88bd1326 0xe540b488f102a2) (w 0xb641fd86fd12c6 0x222c05c83150762 0xb3c6b288f2859f 0x5a40ab88f10fc2))) (q (q (w 0xfec37e8963072a 0xec405c831505b2 0xd5c1fc42cf9116 0x258c189c9530dfa) (w 0xec40b48395062e 0xfc5c943178c9e 0x3ac0728baf0292 0x22fc47b8341064e)) (q (w 0xc5c47884bd0f3a 0x2e418a88070c22 0x2dcc45e888b10de 0x201c16482cf1326) (w 0x1a6418940e5914a 0x5a41ca86f512c6 0x37ca189c80711e2 0x1d1c37e877b188e)))))))) (q (q (q (q (q (q (q (w 0xe5437a89630d4e 0x193c3f081570a7e 0xc5443788bd01ca 0x201c45283b10172) (w 0x2c5a072c88b0c22 0x276c2bb86690a66 0x1bf43bd83f906c2 0x1f840ab839512c6)) (q (w 0xc4c07288f31aca 0xec405c831510de 0xb244458807114a 0x39640388a5050a) (w 0x1efc0ec82cf0a75 0xc5444582c901ca 0x371c40388a50172 0xb641fd40b990de))) (q (q (w 0x2e61f780b881cb 0x34c00e844d1491 0x19d4244804b09d2 0x63c0dd81b90ae2) (w 0x1a643a3877b0322 0xe5437a89630d4e 0x761dc81570a7e 0x20ba05cc3e70171)) (q (w 0x23fa069c3db07ba 0x2c0c4c942c98c9e 0xc5e31a8992859f 0x34544c943298d0a) (w 0x14ee39c8ace8683 0x332164c6350591 0x14f63ce8205007e 0x11642e485c111f1)))) (q (q (q (w 0x23c22e4c5d70afe 0x184e0a881690a5e 0x6e44b1835b0729 0x251c3ab85c90c26) (w 0x1a041d483f90dfa 0x229443783170c4e 0x259c4ed48ff900e 0x52247fc8ff06c2)) (q (w 0x10431484d901da 0x2d4433e819f034a 0x34c47f85510aba 0x254a47fc8bf11ee) (w 0x28f639f86b506b6 0x147c26083170c51 0x5a44378313147a 0xc4e452880711e2))) (q (q (w 0xd02525c8491325 0xca45a88a4b0cf2 0x222c45f88f711fe 0x1a021a0c0b91202) (w 0x184c16486270b92 0x1bf44a387570372 0x36f41d483288593 0x21bc3df81110592)) (q (w 0x172616a84a48593 0x2e440382c91201 0x26b428642c99116 0x1d0c28f85710982) (w 0x254c356894713fa 0x156c47888f302d2 0x44416485330aa2 0x201c452888b0682))))) (q (q (q (q (w 0x303a164c0b91202 0x19a44c943418a6e 0xad41ef83450a1b 0x2e448083290d02) (w 0x184c33d82ce8c27 0xb2405c89010652 0x13942448a48859f 0x15c408a81190096)) (q (w 0x2b440dd8191031e 0x1c0c4a386a50e8e 0xca60ab86fd0dfe 0xfe41b0866913b5) (w 0xc4c4ef84490652 0x23dc47a88bd11e6 0x201c43788bf105a 0xc4e29988a5075e))) (q (q (w 0x1cfc34d8a3d0729 0xc4c2a288f1181e 0xebc43786290982 0x14cc4038157114a) (w 0x2e448082cf062e 0xb2644582c90fc2 0xd0c34242cf9622 0x2abc0694313867e)) (q (w 0x2c444c986350d0a 0x2a7a069c0b91202 0x18d45818685056a 0x24040698b111322) (w 0x23f2069c0b9059e 0x222c18a831b0592 0x17ac6db42c990de 0x120c52442cf82ae)))) (q (q (q (w 0x464028831789be 0x2c6428f8571022a 0x2c743a389531312 0x5a41ca86f50d32) (w 0x156c478844911e6 0x23d445e855116a2 0x201c45f882d11ee 0x55c52243298a66)) (q (w 0x46402586888913 0x55c56881bb022a 0x1a640c882a10d1a 0xd8c1ca86f50d4e) (w 0x22f41fd83f906ca 0x2294437882d11ea 0x1832025c1570a66 0x122402542a18b6a))) (q (q (w 0x201c43783290fc2 0x46402783168097 0x2c6428f8571022a 0x1d1c0dc81bb0732) (w 0x1c0c4a38963136e 0x2c6218bc1690dfa 0x13c0288399137a 0x6ec08a81190d12)) (q (w 0x1462027c1690372 0x1d0c28f85710986 0x13c356894713fa 0x8bc38a896711fa) (w 0x276c1b483650d1a 0x20b447a88bd06c2 0x5a4224813910de 0xbb429e4051914a)))))) (q (q (q (q (q (w 0x6ec02780810d1a 0x5a441688f5117a 0x116c25f404f85b2 0xbbc395828105da) (w 0x1c4c35e86cd045e 0x15c26f84830e22 0xe6458c851f0ae2 0x251c4df89fd0e86)) (q (w 0x1441fe804f0d5a 0x11244798169062e 0x15445a8855b11e2 0xeb41d783ab0fc2) (w 0x23dc47a88bd0096 0xaec43788bf105a 0x12e2998807114a 0x15c41d684df12d1))) (q (q (w 0xff4241851f06be 0x1a543a18dbd18a2 0x1abc4a3831713fa 0x5a44a98ab70d5a) (w 0x156c478844911e6 0x23d445e855116a2 0x14cc45f882d11ee 0xebc167404f86ce)) (q (w 0x1efc088804f0fc2 0x222c16480d30096 0x229405c890110de 0x22944038285100e) (w 0x13e3b383de8097 0xe52028c6350d09 0x12a02bc3f906a6 0xf5c417404b87de)))) (q (q (q (w 0x12e1f3804a8173 0x34e15f83590725 0x27dc4be85d714ad 0xa0602583f0822b) (w 0x2dca164cbc915fd 0x19b2167c2d905ca 0x175c6a342ef940e 0x34c5ab8672862f)) (q (w 0x1bfc4ae89630efa 0x25ea194c3b10dfa 0xbbc667809f174e 0x26740f983610f3a) (w 0x22fc47b83291762 0x18dc1678dc71bbe 0x371c6ef897d0c5a 0xbbe43788511202))) (q (q (w 0xca64ae896301a5 0x26741a983550de1 0xd961d883290dfa 0xbbc47c8279059e) (w 0x21bc44588f31326 0x2294480804b10a2 0x8042bd42ef8502 0xeb6171879d0757)) (q (w 0x351a224c5a51735 0x1a343a885dd0b02 0xc6c18c86890d1e 0x1d5c1158393194a) (w 0x1bf4124824712c6 0x9e41d8899d1342 0xd9c6e487be8913 0x18e42d9882e897f))))) (q (q (q (q (w 0x8bc4be859d052e 0xc6447e868f0b06 0x91412482470636 0xe4c6528397009a) (w 0x23d445e896b1342 0x258c1d8886f105a 0x452026c99d0dfa 0x1341398dc70b06)) (q (w 0x21bc4ce86ff0efa 0x21bc1d684bf0762 0x12fc244404d9202 0x264c02688f9075a) (w 0x22f4452828105de 0x2144437882d11ea 0x13644589010096 0x45602585830591))) (q (q (w 0x19d41ad856d0379 0x26fc3be86990726 0x6ba140c6d50db6 0xf5403c8b930416) (w 0x20bc47887e10f3a 0x5440b4815705ce 0x16746fb8a070b66 0xb14122835d16f2)) (q (w 0x22fc47b82810582 0x136464142819bbe 0x11945318aff001e 0x24c46e8ba7085e) (w 0x18e431b82810102 0x23dc6ef897d0c5a 0x12c428888b117e 0xa06437804d1202)))) (q (q (q (w 0xb266a38b770ce5 0xbbe47d830b16e5 0x77c3ce82c90bb2 0xe4c18a835b037a) (w 0x26fc53b877d0d32 0xb2648086d50db6 0x160418ccdcf16e5 0x310c379875314da)) (q (w 0xd741ac8df70726 0xb0416282d90492 0x240441688bd0592 0x1c3422e42c98c22) (w 0x121429a831b8ea2 0x373c2e28a850b02 0x1bcc4b18a6d0ef6 0xb741708aa50726))) (q (q (w 0x22f416c8b730bb2 0x16021d6c82d11ea 0x171424585350636 0x177415286771a8e) (w 0x12e42d442a58ef6 0x20bc2ec86010656 0xc2c18282ff11f6 0x180218dc82d11ea)) (q (w 0x2dcc2ec8dcf19f2 0x1bcc53682a50636 0xafc0698245048e 0xca43b186110cb2) (w 0x160464f84a281a7 0x29dc1cb8c430ea6 0xeb406986d5137e 0x24c04388dd0f3a))))))) (q (q (q (q (q (q (w 0xb24040808d0122 0x20b445e828111f2 0x222c480804b10a2 0x34e4378611009a) (w 0xb9c205820b0f39 0x9142ce8a070cc6 0xa0616082c505b2 0x306c1588d87105d)) (q (w 0x1efc1c082070816 0xa0436d8699134a 0x134025885110de 0x285a140c97d0c72) (w 0x24c46e8115174e 0x377c4be86370502 0x12c42888bf11ee 0x5840b2411590de))) (q (q (w 0x5846fa839882c3 0xd741ac82470d1a 0xd6c0df41658492 0x18742984281871e) (w 0x23ec22c8abf1b42 0x160412a8dcf0b8e 0x310c0b087530d1a 0x214441688f5117a)) (q (w 0x5a447881510c22 0x9742ec8600854b 0x1e74185831b11f6 0x4641af8a1903be) (w 0xb641408399054a 0x1efc1c082070816 0x1a5434c8763134a 0x1b6c4ae89bf14ee)))) (q (q (q (w 0x59416286d50dae 0x214441688f5117a 0xedc1d4886f0cb2 0x4661dc87e1076a) (w 0x2a940b086e706bd 0xe0417081110d1a 0xb642058b7306c2 0x20b447a88bd057e)) (q (w 0xc6c18c42a590de 0xe643798a2114da 0x1a3435f81610b02 0x22f41ac8247057a) (w 0x24432c882d11ea 0x37ba0b0c0870f3a 0x1d443a9868f1886 0x29dc1778dcf0b02))) (q (q (w 0x58415286d5137e 0x244043879d0416 0x45447c8119011a 0xee41db83b50fc2) (w 0x20b445e80d30752 0x2404025885110de 0x34e308804d1116 0x32a421785b11741)) (q (w 0x4566ef897d0c6e 0x34c139827911f2 0x21bc44588bf11ee 0x371c479804b10a2) (w 0x34e403886f1326 0x1bcc1ae86d90589 0xe6208cc3971bee 0x1b6c4df86990502))))) (q (q (q (q (w 0xed40b282c50daa 0x1e7208cc119076e 0x22f408c80871a6e 0x37c4437882d11ea) (w 0x23dc08a4119900e 0x9e447c886f117e 0x21444c9811904e6 0x12c02680d31202)) (q (w 0xfa44378dc71116 0x1bf41fb404d809a 0xb946f540d38652 0x34e47c827901a6) (w 0xc541a989f51bbe 0x377c65341158c6a 0xb3c15f411990de 0x9e41c986f30db2))) (q (q (w 0x21bc08a811911f2 0x4641aa80d2822b 0x21bc4458635022a 0x371c026804b10a2) (w 0x34e452899310de 0x18d4028884916a1 0xea46e388bf11ee 0x34c4c983af0fc2)) (q (w 0x134437888b114a 0x4561f4880681a7 0xf4c05c4161836e 0x2e42d98d888173) (w 0x212421740b987ae 0x345424984eb02cb 0x27d431480b90d0a 0xa0631a88bf11ee)))) (q (q (q (w 0x2e46a385d71a29 0x232205cc6350afe 0xa9621384290fee 0x16c415ec9df0d09) (w 0x267c1938d9707a6 0x189415280f30ef2 0xe4c3798a6d0172 0x287c45f88f7062a)) (q (w 0x111c47c82790c6a 0x12c428888b009a 0x264c02680d30502 0x1a3a079c86f1b8e) (w 0x454046c091011a 0xafc16e82e1045e 0x20b447a88bd058a 0x10f2152ca1f11f6))) (q (q (w 0x17dc4fa8625047a 0xb7631d86848593 0x23e424980b90591 0x111c31a8d1500a2) (w 0xea402588511116 0x34c0268a1f01e6 0x84420540b99326 0xfa440381110702)) (q (w 0xb0416c82e70f3a 0xc54140416182c2 0x34415242c99b8e 0xa041af8327066a) (w 0x124c2fb823d0dd6 0xe640b08d1500a2 0x23e413c869b0592 0x2e43ae86dd0232)))))) (q (q (q (q (q (w 0x287c47d886f1b8e 0x3cc1d48993009a 0x222c025885101a6 0x5740ad868e82c3) (w 0x8bc35d86f90782 0x1dc40b481148503 0x92412382810766 0xa5c164839902c2)) (q (w 0x1d7413c85f70d36 0x14405c88f90926 0x371c08c86351a2a 0x23d445e8993143e) (w 0x2144437888b105a 0xfcc026866f0096 0x12e07983a901a6 0xb02026c111100d))) (q (q (w 0x5a457440b99306 0x34e0b489cf0a6a 0x1462079c45b1631 0x174a08ac6bd0e66) (w 0x17120b0c2a70562 0x9e42ec822b0e12 0xb941fd86fd0eae 0x17c45d2422b8762)) (q (w 0xe4a124c60b0c1a 0xccc2ef828184f2 0x121c271872d045a 0x258c3be86770cea) (w 0x2f1437e86ff089a 0x8b629a83b107f6 0xa9637f877d1655 0xb261848303105d)))) (q (q (q (w 0x6ba170ca5907f9 0x190c68c42ef840a 0xc6e04989888633 0x29d2194ca771a8d) (w 0x84c2bc435f88b6 0xeb603c81b2871f 0xece49f85351219 0xf061e383cb17f9)) (q (w 0x314c38884870ced 0x13f44af436386c6 0x2ca222ecad90ae2 0x117622e84f909f6) (w 0x26ba242c5350ce9 0x12bc49a4487810e 0x12fe1df87de8913 0x3572261c4af1259))) (q (q (w 0xbf456544e58612 0x14f6316883c8a33 0x15b615a82ad1685 0x21ea243c2e3090d) (w 0x115402245c58b56 0x23ac25887a688ab 0x17ae0ac8ab28bbf 0x344a2f8c5b30b41)) (q (w 0x10ba2fbc5710a6a 0x12bc477461380f6 0x1a9e6b687fa8d2b 0x1abe52d8c2f0f69) (w 0xdae52d836b0f71 0x13dc08881130f5d 0xa261448cc68227 0x364a35fc0930379))))) (q (q (q (q (w 0x19a2366c2430022 0x285a36bc64306f6 0x2442373c5cd0832 0xb0a375c3cd0792) (w 0x1802378c38b06aa 0xc2409a46f98d2e 0x14dc2f547098606 0xb8c0458a528bd7)) (q (w 0x1ea41b487908e1b 0x1cae25789368e2b 0x1e7a2e9c4750ba5 0x2062396c7ab0a6a) (w 0xefc49c47339a92 0x56448447638fda 0x14ec63847718fda 0x212635a8c70907b))) (q (q (w 0x24ba22ec16908b9 0x57c3ef488b9732 0x1bf437848f191be 0x1bc635889470db2) (w 0x23f63eb864f0fe1 0x166a47fcd3b1015 0x31a497c41d082e 0x5d438c495f80f2)) (q (w 0x25a603c81ae8e33 0x32a4b5c03d018d 0x50c067497b855a 0x1fc41df893e9307) (w 0x1c004818a9323 0x31c0158136933b 0x276e03d81aa9343 0x32fa50bc3dd12d1)))) (q (q (q (w 0x6aa51ec49901c6 0x51a524c54b0202 0xf6c0d64a4b81fe 0x297c4984a5781fe) (w 0x117e02a845e94b7 0x297e1aa83571b81 0x1b4e37e835d0da5 0x10740068417191d)) (q (w 0x26fc37e805694c7 0x52a02bc6ad128e 0x12b46ed4a7581fe 0x2a7e1848d809503) (w 0x244a51eca3d035d 0x7cc3c44aa59b46 0x12bc44b4ab383d6 0x2c5e6ab8cdc9623))) (q (q (w 0x19a2595c6531ab5 0x23a25abc37b0c72 0x20ba5bbc8e70bb2 0xda44764ba5878e) (w 0xda463b4bc190da 0x27744804bc997fa 0x2c00a873493bb 0x2c444444c2f8022)) (q (w 0x31462d986669887 0x4040a54c9f8706 0x2c00a8730994b 0xacc0d54ca78022) (w 0x12bc47542b387c2 0x331e654842e997f 0x1b9a667c9ab01f9 0x199a67cc42f0bce)))))))))) (q (w 0x7543ed4d138c72 0x2c3e13c8b0e9a93 0x2b3a6b2c5370fb5 0x1d6c58c4d6d8a6e) (w 0x75b84f2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,20771215915279992755492794126762762269),(22,15167774855),(26,133606434652190),(37,14362820694),(38,963857191877132311),(39,5132046387855317505098096957554844),(40,1139547611231649980),(43,86742825904327642453377050),(63,12953460790),(70,122406174417886809864421391),(88,927837191354318991),(89,117658348617879),(92,1292559484488859662),(94,9187293788211378331784),(97,716156463526002742),(105,8458542304514273450104985848602655),(109,155186539079191546771280519075977541050402),(112,64079857652130375701569672),(113,8117414157133615882380),(114,1441249191900184608),(121,104576031414278396255363103),(123,123709823377553),(126,16242262243),(129,133055739748507),(131,1008911880251637793),(136,117657944973335),(137,711652309847171095),(138,2434136767347830231678982132613144),(140,9335174031210683482198),(152,8707921672962785788108),(154,1026919683100868776),(169,123615100178952994481725446),(170,1012654900665982928595003260938),(176,129206173704365),(178,9187577552374989422786),(179,122407096840658888262115334),(189,8265127720761850642528),(194,981886983952629915),(195,878304192523108507),(196,981886983818403975),(216,8117274542246028476477),(252,15100797085),(257,15101075615),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,20771479611373918284407259527203119136),(278,11419319741546961422224856298497859665496098856992),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(289,107214464712872),(292,75264524628591470422917293),(293,1324087979945549830),(297,95668787273862),(319,10994520702001000833034),(320,11585037196439035723823),(321,10994736881380184383498),(322,963817603619627039),(324,1085496717980688557),(328,837765199746654346),(329,1053937981860438154),(330,1053944579064422538),(336,136905372541104),(338,11843895159597141033020),(345,41875144472763757057525538908229812372),(350,76473561128674390548431036),(356,8892294512816187121750),(358,11879637135),(359,9187442366310976462895),(366,1139544311153205436),(368,11807001702232020680736),(375,66497856761726133561598092),(391,594269253716565678909459382412),(393,139102986346675),(395,13356510121307851415599),(396,76473745650166568704188588),(397,86441553765684210439553055),(398,11289920813158069854226),(403,102266662445202),(404,15385071005063971299375),(411,25942769225122153478127861994331950864809295323162),(416,12765583798204147130397),(423,932325396946477086),(431,109411771653779054783848495),(433,284361177655804617240669902433188085618758873109618722),(434,37781330205429361757511722),(437,1116998270905163831),(452,136352328261784),(453,11806208971939372072977),(455,123709823328401),(456,109411771653769707727052827),(464,1094498417932353582),(469,15100797073),(470,66497856833787026402869393),(473,9298276025712023183453),(480,851283145185796150),(512,1139544312226996437),(513,9335146994218279608473),(516,1121530460318736536),(527,1425454),(537,1468220762355195910),(542,116010960453811),(547,139104933011691),(548,124256492257385),(554,1049431081818857606),(558,29319845736439718850330655),(559,12175328513094859710491),(560,12175328519691929477130),(571,1053962173398221003),(572,981897982156300426),(573,1053955576194228362),(574,1053962173263995018),(575,1053962173398212746),(578,14020088509750865256508),(579,19647258389713345988182033),(580,1090003058870198351),(587,1135039063398908045),(607,7600761188634916823101),(609,1080992560543703119),(610,10551785325185745502233),(620,981902380739747986),(621,1089990970819895442),(622,1089990970954113170),(626,136905372278929),(641,968389381894381715),(646,16376316088),(648,1080977170870960158),(652,136905372328081),(659,8892398125847945052354),(669,86744375574962615928217629),(670,1878135743177261116),(690,1135030266232520860),(691,133605361377430),(694,136905372442797),(695,132506721984657),(704,23757471843),(706,8634067138824709456076),(719,9187523508080150626478),(723,13577348635934797078569),(724,297137347420929252496962289698),(733,1117024664621220008),(738,136904834940982),(740,113812742463655),(744,8670987641972487217325),(745,1062978719373934731),(751,1089984369185931361),(757,29319808829410534100279318),(760,136902486597798),(762,1135039063399415980),(763,871575681714698272472981307409),(764,9298244509318241878237),(765,1135039063399170220),(767,11142342387205000216590),(777,68916594038347704447410317),(778,4612203982417885093917),(780,940939013525403965817992208413),(781,9335151511563212128460),(791,309521584144376938896866738210),(792,124258706907271),(793,13724918087124272185396),(799,9298276039463033012434),(802,282280555275775397087943393298),(803,1135041812513841332),(804,1135043461982617780),(811,1765477032278016054),(836,14351864145614343323654),(837,120410415939723),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,1135020364117450849),(843,3023169),(844,3514655),(845,3547451),(846,309519165923766794971811274812),(847,3318029),(850,3416349),(851,927828388281180175),(852,3547421),(853,1292601819780579388),(855,136349642924089),(857,1117015865775882297),(858,3547423),(859,14499591230488700059682),(860,14647165183078376472610),(861,14794739135668052885538),(862,14499591248083033849922),(863,10551893420373096783894),(864,990912328437547147),(865,3186983),(868,3350823),(870,1026919682631098536),(871,3350827),(872,3187015),(873,11843057419692470886414),(875,139104932503705),(876,3481903),(878,3547439),(879,3186995),(881,36272091640008663909163026),(882,1711491561848471612),(883,71335294353922738880110792),(884,3121473),(885,9335061411529963667552),(887,16712081644),(888,710597229623735062247021617166),(891,309519165923766777377276010522),(892,1445717610041507888),(893,711649014735487006),(898,3547457),(899,3219811),(900,8892357563211104788625),(901,14647165200672710262850),(902,23878683284360327426474001),(903,14430052502),(904,14942313105852063088706),(905,15052993570294320398402),(906,1116971876787626000),(908,7896048723000072126550),(910,1089951383434608754),(912,3023183),(914,3481935),(915,3514703),(917,1117024657037074511),(918,9298140877039728304144),(919,76171477315286115313942738),(920,1080944184179867760),(921,9298140884736309698590),(922,702641815480746012),(923,12802603372845937917984),(924,2842911),(926,14430126287),(928,1116972981198831736),(931,3514721),(932,1053922586415644778),(934,26296350451642499535708185),(935,950357939344203914),(938,1121523863249158325),(939,3383659),(940,32644945066125572801159182),(941,264948790484262715057731133471),(943,76472970792327787375550618),(944,11585118278274758623261),(945,9298239962829606625341),(947,1139543212648267957),(948,32342381650910976496230442),(951,2434178864865468816020628893401122),(952,8855419025868774957083),(953,4612122915974116933661),(954,121509928083598),(955,11806208973589243494429),(956,9003105606939157643476),(958,3416445),(959,132505983885488),(960,37783396411922745173442592),(962,133597307232307),(966,1630427866926506058),(967,711652314142883979),(984,684627416971264024),(1001,1562766664964194318),(1002,75264524164654729448095776),(1006,11584825526706189361181),(1019,133605831188693),(1020,123709823361169),(1037,10551893412126692425745),(1039,80273610948662),(1041,837749804301860922),(1042,864771402066083904),(1043,133605831123122),(1045,927821796849270862),(1047,963869287847886934),(1048,981864992377716826),(1049,1008886590141939808),(1050,64080595611984007657504902),(1051,1053962174002225356),(1053,1053962173465329862),(1054,264946977058585738679398146062),(1056,8966135553199758000274),(1057,1135006073687965820),(1059,1418702609883824188),(1060,15975290212992829071374),(1062,1121529911972421813),(1065,53199119357155448965939336),(1066,139104933011657),(1067,133606502392010),(1068,1121529913650372809),(1069,130306826453197),(1070,4464548965583463874585),(1073,127558517186767),(1093,9335174030661329502314),(1117,16309330130),(1121,3121499),(1124,5132066196407620016681475903127746),(1126,123617277192009961460531234),(1144,8043708243427744768027),(1150,16644276252),(1151,1008893187613909022),(1160,1008905284121591904),(1175,1900739),(1184,133605361377478),(1185,8855301942176215605295),(1186,1117024664017289336),(1187,3383583),(1188,2629919),(1189,1445673074652561430),(1190,113813010866315),(1191,96718234826095207838384153),(1192,1292568831210160160),(1193,10551947470165694996502),(1194,1292568830941724704),(1195,118211393142919),(1196,8264979067335235330075),(1197,133606435258566),(1198,3383599),(1199,6383294111765278867592),(1200,13893189647),(1201,3383611),(1202,711647913545834526),(1203,139104933011640),(1204,66497856833787026402918545),(1205,6235720156976579199116),(1206,1058466873409683663),(1207,14430101706),(1208,74962367014719950161510598),(1209,1080987066475610142),(1210,113813078196363),(1211,584376615431939790232647909516),(1212,13892804747),(1213,6973648470568407777420),(1214,1121530463943221474),(1215,11806425149669892284448),(1216,8855419025868775497821),(1217,55919313131750608111542412),(1218,113812742332561),(1219,118210788794503),(1220,10551947470165694996494),(1221,86441775180659589822799886),(1222,9298276039463032791218),(1223,2031703),(1224,9298275991627162460221),(1225,2031830),(1226,11142315338119512449038),(1227,1139539913039519931),(1228,8965991420966902775942),(1229,282280554095039643588122443794),(1230,981886983952621703),(1231,102266997989522),(1232,529886699676778593933845430408),(1233,1364608281359892494),(1234,10551974489564368805902),(1235,118211795427475),(1236,19647258443765338347929626),(1237,139104396075240),(1238,1139547611231568050),(1239,19647258394216945615552526),(1240,37783211944482009621430304),(1241,1053937981860438159),(1242,963850593868234838),(1243,3383643),(1244,1445708812874612768),(1245,29319845736440270149992480),(1246,2842939),(1247,3416379),(1248,2580767),(1249,1134987379708313724),(1250,9335079445721964413122),(1251,5132051339918259620950751416254652),(1252,19647110820272602746191886),(1253,1139536612692541596),(1254,14765744323),(1255,1414228693312036890),(1256,16644685902),(1257,963857192078991494),(1258,12885614656),(1259,14362869824),(1260,14362591262),(1261,66498483964537087903039633),(1262,16913186940),(1263,9335079443522806939842),(1264,9298167905236373741599),(1265,136354475982944),(1266,16980418748),(1267,16644292638),(1268,10670784566),(1269,837768498281513018),(1270,14430003350),(1271,16644571200),(1272,136354475016247),(1273,16644833376),(1274,1139547611231699122),(1275,133606502391978),(1276,19647258394225192422604814),(1277,3383631),(1278,3416411),(1279,76473487341701395453239490),(1280,14430101646),(1281,139104933011688),(1282,2744607),(1283,1121524414682103894),(1284,139104395829424),(1285,7637843854910089724038),(1286,990912328639307915),(1287,1134992872366907451),(1288,8929061886975671803965),(1289,1441275580179251256),(1290,19647110820264355939139598),(1291,76472675437228434505547921),(1292,14508844000472858901004302),(1293,2170465435547780508135207559380998),(1294,16174620839),(1295,139104932995265),(1296,3481969),(1297,1135030266030686301),(1298,129206173802669),(1299,13892698247),(1300,94905289007684416478355482),(1301,16174678125),(1302,118211392684167),(1303,118211392954503),(1304,986406530189934742),(1305,7084382987553988771984),(1306,1695939),(1307,37783211921949166198521888),(1308,3121515),(1309,905332389169143944),(1310,39216688545571643131650155491791970444),(1311,1135037413930401964),(1312,113809588076679),(1313,1855518784631537696),(1314,1445688469694595098),(1315,19647258443769736931311642),(1316,66196547657538609962229900),(1317,55617266144289887205113992),(1318,4612172457219889520669),(1319,940931152814351823320633540640),(1320,11142315338119445266446),(1321,19647258394225192691040270),(1322,75262421235841874316984368),(1323,76472675473257231524511897),(1324,16175136817),(1325,9150639005139001606187),(1326,1418669620776599584),(1327,23878388113937700028153887),(1328,129207784136843),(1329,1597614),(1330,129207784038539),(1331,131955220938849),(1332,1139543212648317098),(1333,1094495670428459155),(1334,3481963),(1335,32644945066126123295170586),(1336,139104060407989),(1337,11585073225236054728730),(1338,6789217058629136621718),(1339,3416427),(1340,139102985756733),(1341,16175169737),(1342,14698438810),(1343,16980386011),(1344,123315045737123898500702274),(1345,1080943079768596527),(1346,14020088508102268911676),(1347,1634875391460737084),(1348,118211393167510),(1349,136905507086549),(1350,1094495120404332698),(1351,118211393175694),(1352,8412728729038447247554),(1353,7084252354570109820987),(1354,1080969473349509184),(1355,9298276039463032750258),(1356,120410617782426),(1357,8412710711340396249223),(1358,9298280542513911333085),(1359,16174620817),(1360,15100797079),(1361,123709823377559),(1362,8634085152673193787467),(1363,58337054090517623562469515),(1364,118211594018951),(1365,104576695564619044209549341),(1366,15680295474736128606282),(1367,16712106153),(1368,783705503623798799),(1369,702640713217089569),(1370,1053944571010342955),(1371,27808651491856696322809878),(1372,309504657042854804172140847118),(1373,123709823656081),(1374,1292566082363932698),(1375,136905574195384),(1376,11806479192865420607517),(1377,73752592532275843088703636),(1378,132506990420137),(1379,13356005721448725102666),(1380,109412682498185),(1381,16712081584),(1382,12986944727638752886807),(1383,104576031414278396255133725),(1384,10551803340134145040406),(1385,60452784991338113027678348),(1386,118211594543254),(1387,12765709902292852490266),(1388,29319845736440270149648410),(1389,900821639964467334),(1390,1139539913509396685),(1391,66499000473371151367766155),(1392,5903665248452677296264),(1393,5903674262249203130504),(1394,55616491349509745386070151),(1395,309517654212968340240143417392),(1396,1032515441575152628765896966170),(1397,73450914385104509913620614),(1398,15100747921),(1399,134156726722611),(1400,15906644173),(1401,9003002017000365203609),(1402,37782510927659966457446429),(1403,9298280541963685757149),(1404,14430126215),(1405,13893189767),(1406,15101296673),(1407,8670987639222433071242),(1408,136904768766139),(1409,1139547611231781084),(1410,15101288653),(1411,61357597517900201402712124),(1412,4612208486017445355549),(1413,517249969341432039186687935647780430217282),(1414,16711958697),(1415,94904624852840169098043423),(1416,1080966171660509242),(1417,16712106225),(1418,1135020365459718241),(1419,1049425581106126878),(1420,12765561280205473407007),(1421,37782916841612276182507549),(1422,3514715),(1423,986403780672577675),(1424,8671001163217602461900),(1425,1139544312227045589),(1426,15101173963),(1427,14430101639),(1428,27808651527870649867649046),(1429,129203219914782),(1430,14020610932255106760753),(1431,60147454136610015368790030),(1432,1292568831210225696),(1433,1139544860908806301),(1434,9298240006267967611082),(1435,9298253519816232632522),(1436,14430027799),(1437,1445724207648178236),(1438,626472924218563573681246240962),(1439,14429634643),(1440,12765709898993713274909),(1441,136905372827824),(1442,544757697290793403921059741836),(1443,118211594076231),(1444,16175112368),(1445,1062978719844114637),(1446,29319808829428677921341469),(1447,118211594150041),(1448,9335079443521531822237),(1449,13356005721448725102634),(1450,8597011493599558443158),(1451,136905506594969),(1452,11806353092076122865689),(1453,1089990971021230278),(1454,133055538454729),(1455,132506319511753),(1456,136904366022857),(1457,1094507216374522057),(1458,1139544311555875029),(1459,9335137998014275797193),(1460,118210788843673),(1461,127557778874534),(1462,1139544311555596466),(1463,68915893012521213693763723),(1464,14430126281),(1465,1121513966771503190),(1466,76472970801338835457859778),(1467,8855491110951476633678),(1468,15168250022),(1469,1139540462862295195),(1470,1135043461982617789),(1471,73450951463258936370118850),(1472,14429634695),(1473,1139544311555645621),(1474,123709823656093),(1475,777500098112323837167787278395),(1476,113810930253963),(1477,138554640253129),(1478,129206508961931),(1479,120960977158219),(1480,68916926165314924583600285),(1481,8412710713539151020189),(1482,2150183021712667094620374800023562),(1483,14429708423),(1484,139104932995307),(1485,127558516850856),(1486,1139544862318362829),(1487,932356186828841099),(1488,136904768766126),(1489,1085496717980852429),(1490,64684505060910222651138134),(1491,136904365957321),(1492,1139539913106604205),(1493,136904768495769),(1494,11806479192865622130720),(1495,1094495670428213395),(1496,11806479192865622065184),(1497,9187523508080150651054),(1498,195614173317910347790000766993),(1499,132506721919145),(1500,1139544861915447469),(1501,1139540462862180509),(1502,1139539913106366621),(1503,7084346957107501006992),(1504,1117005962520567865),(1505,1139531665762648237),(1506,309514329630174497402702397472),(1507,68916852301775236653883546),(1508,9150395803062139101241),(1509,1121529913650512046),(1510,129207784562827),(1511,73450582456301171074187318),(1512,13893189833),(1513,75264524164654729448087584),(1514,95668787273871),(1515,124259244040366),(1516,7121168378860896116766),(1517,10551929453568162258958),(1518,282280554205729115229634494482),(1519,1121529913046376658),(1520,1121529913046393045),(1521,1135039612953886923),(1522,133605092409491),(1523,1121529914053189806),(1524,9335174030106943537182),(1525,9298244509317906137287),(1526,8966171580347039973577),(1527,103916332540050),(1528,27808651491856696255627278),(1529,139104396075184),(1530,7084252339176946802713),(1531,14430101651),(1532,118211392790675),(1533,16711491737),(1534,98967590600758),(1535,5903674262249538740366),(1536,15100780689),(1537,1094492920844198035),(1538,27808651491857247890653210),(1539,1094495120404373705),(1540,1139544311153000629),(1541,2535566147130843000300927109513230),(1542,1117024664151195814),(1543,12765561280206010277917),(1544,968382784556294282),(1545,1117005965339402257),(1546,8707921672960638042284),(1547,79172421296182),(1548,16644694215),(1549,8966180598540001484974),(1550,716158662817660982),(1551,131946697375761),(1552,79172421148726),(1553,113259362263094),(1554,131947905335313),(1555,131956429406262),(1556,131947905540150),(1557,79171347406902),(1558,716150963417391158),(1559,8412526040113757782044),(1560,113257281404945),(1561,9150301215920327696438),(1562,11806208973588706623517),(1563,133606435012778),(1564,8302030241391251529782),(1565,131955220553782),(1566,131951059804214),(1567,981843547941068854),(1568,9298240006267967209642),(1569,1080977172749623354),(1570,11806479192865420779552),(1571,114859759342597481028821024),(1572,117269494144196338226946082),(1573,37781330205425513064038426),(1574,8412728729037172129949),(1575,1026944423521960093),(1576,136905573728425),(1577,122105197422654854925770786),(1578,120957017260086),(1579,7637596123391385321518),(1580,11744493598),(1581,120960977551507),(1582,1139544860908757149),(1583,869293696008462390),(1584,7342524800849396482188),(1585,869298643206905910),(1586,8596975459854200217740),(1587,139102986313901),(1588,932325396946477110),(1589,1121529913046163637),(1590,94905289007702009469853725),(1591,869296444452053046),(1592,10551947455322220896270),(1593,8412670174545703395522),(1594,5829873742162616893457),(1595,1116991675178483832),(1596,76472970792326687394119834),(1597,1135037413930401963),(1598,67707778714526292569571424),(1599,873796744135131270),(1600,1094498968695120058),(1601,1094498968359354514),(1602,131956429406352),(1603,1094498968963571890),(1604,1094498968963571893),(1605,16616688737389691836617105506075492358),(1606,8966135553749580988562),(1607,124258102919302),(1608,11806208973588706598929),(1609,1017931726776025222),(1610,124259244040358),(1611,8412683688093364576450),(1612,1017931727178678406),(1613,76473561110659443088392348),(1614,1445681871819456550),(1615,136905573605529),(1616,127557778923686),(1617,136905372745894),(1618,7859141725703172726934),(1619,8855464075063215849584),(1620,129207784546474),(1621,837748703112060986),(1622,1080977172750008378),(1623,1080977173152276544),(1624,1080987069697228864),(1625,927828394320977935),(1626,1008893737302892598),(1627,1080969470195392576),(1628,279794095989311702883513843726),(1629,8264843975289668640829),(1630,1017931177355690118),(1631,1089984367172657249),(1632,1080987069696950302),(1633,12987070831177165439005),(1634,160949132097932079029763121166),(1635,71032804635587153011163306),(1636,14631485530),(1637,927828392241012766),(1638,1080977170870575134),(1639,1139543762806833379),(1640,911186135677808726171221499951),(1641,7600923336362504347663),(1642,225322920576877649162462814225),(1643,12765628834200420999194),(1644,8855094756801476567119),(1645,927843785403801658),(1646,1080950778497720350),(1647,810742502202261534),(1648,711647913545687070),(1649,864790096045736000),(1650,1008911879311859776),(1651,927847086019059776),(1652,13355924648408021327914),(1653,133606434980006),(1654,133606435258534),(1655,995415378779332754),(1656,7416311777694326096007),(1657,1008919578712080442),(1658,1089984367172526097),(1659,1139539913509134509),(1660,626468692683038006252437831874),(1661,927827292729384988),(1662,1080983771161567322),(1663,9150566928848098377817),(1664,8264979100320718872634),(1665,50180385215554181418736295569766285346),(1666,1135028616763613340),(1667,8634062630277010899082),(1668,711654509138894875),(1669,1053921484756230223),(1670,1044931877083406390),(1671,927825093706129432),(1672,1117005966950203489),(1673,1121529913448792245),(1674,1139547611231781052),(1675,927825093705531409),(1676,9335151511563211866284),(1677,8633787863964255625246),(1678,1080992563093913679),(1679,1080949682140209180),(1680,136905507086517),(1681,1008926177124024410),(1682,1080983771161952346),(1683,968389379210018962),(1684,15101075609),(1685,990912328102027403),(1686,1843233),(1687,129207314800775),(1688,133605831221461),(1689,7416311777694326096017),(1690,7416460396482029322385),(1691,15101075601),(1692,8043492043707663343646),(1693,711647912471945246),(1694,132506721837225),(1695,16241639454),(1696,136905372795049),(1697,12765628834750780792858),(1698,990912328639144093),(1699,13355929156955920621615),(1700,7084252339176946802719),(1701,132503836164269),(1702,10603913246),(1703,7121294485151041167390),(1704,8892199937224012447774),(1705,1121529913650045097),(1706,74962256311732560085754027),(1707,132506788806686),(1708,9187347845151808798750),(1709,129203220398110),(1710,136905372336297),(1711,139104395591853),(1712,896308694488260742),(1713,37783211917454912755327005),(1714,7084252339178893434944),(1715,1049431082355728518),(1716,1089984369185931377),(1717,6789217058629136621704),(1718,104576031436796394391986205),(1719,124806650757288),(1720,564559297457987292910505246854),(1721,9150566931049000927325),(1722,1099011914909573335),(1723,133605361377415),(1724,990912328102273181),(1725,1058466323049701515),(1726,9298240006267967250602),(1727,5829869268256850755614),(1728,16174678185),(1729,16174817449),(1730,86869069873182),(1731,16711688361),(1732,9187577554575019221164),(1733,136905372745902),(1734,9187577532581632344216),(1735,810742502202212376),(1736,1053941280395296874),(1738,927840490828922958),(1740,76473450448206100000424112),(1741,1974501),(1742,981870484633411611),(1743,86446239585456102966550542),(1744,1121528813534429352),(1745,8265123242997524987979),(1746,139104664527073),(1747,264946977058585753522872246294),(1748,1089951383434608695),(1749,963853886832238615),(1750,6862891406993494630427),(1751,1008885483583037465),(1752,240187872860692005465337618449),(1753,264948488215770193770485899281),(1754,8966167083895043580058),(1755,10551803352778528759833),(1756,7933045814281496510598),(1757,11806425149670160719904),(1758,11806208974138932191257),(1759,9187311814154826997899),(1760,23878056036510077672480790),(1761,41875225666782005104206695762565955729),(1762,19647110815760756311769105),(1763,16242098231),(1764,15100797081),(1765,2040037),(1766,8855301948225745174700),(1768,102266662445195),(1769,118211594313875),(1770,1067448230181216398),(1771,7895918079570966880271),(1772,16712081592),(1774,56825417187140972093513867),(1776,13892722823),(1777,8375664068916520566918),(1779,1058466873409659027),(1780,16712081517),(1782,7708172341677700124820318760296474),(1788,136905506693301),(1789,16174882992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576426,get4 s2576426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b326c9c8c30ce1 0x373e1358d97854e 0x2c00880151b51 0x7543ec4da997fa) (w 0x1e4450f8c1e9bb7 0x2126424873e983f 0x24c6b6cd6d03aa 0x4d400a88409bbf)) (q (w 0x37ae1808d6e9bcb 0x37be1eb83d31add 0x31bc6f8c64f18ed 0x21c26f9c37706fa) (w 0x37ba6fac90d0c9e 0x77c3c44df78b66 0xf4c63b4dfd83aa 0x94c6064dff87ae))) (q (q (w 0x380609a8840981b 0x1fc440b81571451 0x2062701c89b127e 0x9e449649e193c2) (w 0x193c49f4e05912e 0x21245554e079102 0x37f463a878a9093 0x222404987fc98eb)) (q (w 0x23a4173879a9bfb 0x382e0ea8ad09c13 0x226a706cb2b0ff5 0x38464328e0f8c9e) (w 0x8c2709c1d10fc9 0x22c270ac41908ea 0x1ee270bc7c903e2 0x1eba70cc1e103b6)))) (q (q (q (w 0x24da70dc1e103e2 0x380270ec87b0c9e 0x20c2700c0151ade 0x387e00a80110016) (w 0x38860ed81d50f59 0x38843d781e50fa1 0x329e4918ca683cb 0x38863de851711d9)) (q (w 0x387a711c4af194d 0x145c44d4e1f920a 0x1ea428b87869c4b 0x38862b88e210962) (w 0x389e3e78517127d 0x1fc2712ce250f6d 0x14fc4774e298a7e 0x14d458a4e2b8fbe))) (q (q (w 0x14d47134e2d8ae2 0xc2c6534e279c42 0x38a449f4e2f85fe 0x389e7138e2c9c53) (w 0x1fcc477809318e1 0x77c0f787ae9c5b 0x1e2c0ed87869c63 0x12bc6ca4e319c62)) (q (w 0x2ddc4774e33994e 0x38de30084af1c6b 0x38e64778b770ced 0x38ee10582ff0815) (w 0x38f61ea83d11c3d 0x1e9a71fc13513e9 0x33fc2fb4e418ade 0x3884713872d121e))))) (q (q (q (q (w 0x1cb6246806c8bef 0x191267fc3d51c75 0x15c406f85130a2a 0x27f43a18b0f0a3e) (w 0x1ab44a38483137e 0x14d40ed8953156e 0x123c3054e2182d2 0xc2c713c83712de)) (q (w 0x390e04b84a49c77 0x2dba722c6f70fbd 0x380c4984b6f87aa 0x227413c89329c07) (w 0x392621f85069c8f 0x35c2725c28f0ba9 0x90e00882430016 0x24c6fe816911bd))) (q (q (w 0x2ee26b8c1bd0372 0x34044464bb987ae 0x393610581ac9a03 0x393e1038b6f0815) (w 0x39463ec81591119 0x1f8a729c4af11cd 0x32a72acad112a6 0x8942ea4e5785fe)) (q (w 0x268e4d182c09cb3 0x23ea3f4c7e9185d 0x2422617c7c90a1e 0x37542fa4e5b950a) (w 0x1ea404588ec9cbb 0x359e1388d669cbf 0x250a15bc2b7092d 0x16446da44978576)))) (q (q (q (w 0x36d61c08df29287 0x264a6f9c3051c5d 0x16242d441198232 0x16a6110862e8b13) (w 0x121a317c2050af5 0x7746e2448783ba 0x2f1e53e8bc69b8b 0x92200ec1d50039)) (q (w 0x16342d44249847e 0x2b9e1d88ae68b53 0x17aa124c3030491 0x7ac57a45eb83aa) (w 0x20ee214883a95eb 0x244a717c2ab0d99 0x16ac52c4e618bb2 0x398e0af87f294b3))) (q (q (w 0x399644685390fb1 0x1fcc04381d118e1 0x399e40c87ab121e 0x39a640c81cf0fe5) (w 0x39ae40981cf0fd9 0x1e1a736c3d11221 0x57c37b4d179a2e 0x39c635a8d9e9cdf)) (q (w 0x31d43d08e131015 0x384e73587c898eb 0x1e8a735c1cf0fc9 0x10c459c4e738966) (w 0x39d6107857a9673 0x26dc1ca8aef181d 0x13442944aef92c6 0x1f761dc87dc9cef)))))) (q (q (q (q (q (w 0x1f4440485391cdd 0x39be40987fd1022 0x18fa5b8cb71085d 0xc1254e798fee) (w 0x87c35b899b0d8a 0x161c2c58d468007 0xa7c19782570006 0x26545878397058a)) (q (w 0x29dc36c821f84f2 0x5a435686b1137e 0xcbe18a8b0e853f 0x35bc2c981350c4d) (w 0x244a2c5cbb90d06 0x57c6a14bb9895e 0x24c14f831a9cf7 0x39f61128c40853f))) (q (q (w 0x39fe70c8e1b0ffd 0x1eda0f7c1ef0f29 0x18a2740c88303e2 0x1c41774e8389e2) (w 0x2e3604b8b8c85df 0xfea6eec2051bb9 0x7bc3dc4c9d993a 0x3e4102814683df)) (q (w 0x35266a487fe9d0b 0x6a2743c4c90c51 0x35944534e89840a 0x7ac0f087d09acb) (w 0x7844024d499a92 0x15442964e8b9146 0x20940f086fa9d1b 0x3a4601f80c69d1f)))) (q (q (q (w 0x2532749c0a50d15 0x204063494d80d6 0x14d41d887809d2b 0x89c5348a969d2f) (w 0x3a661148225046a 0x396274dc2d91761 0xfbc20f4e59939a 0x3a7e1a283de9d3b)) (q (w 0x3a8607780f10c55 0x3a8e0f981f10f0d 0x3a964088d431009 0x158239ac1eb0e69) (w 0x7a43ca4ea78fee 0x34a0f4cab30fb6 0x3a1a069c9bf0762 0x25d42504ab38c76))) (q (q (w 0x13fc2984975886a 0x3aa623585289d0f 0x3aae20d84170a01 0x3ab623581810a5d) (w 0x2fdc60882291929 0x3aa42c24eaf887e 0x1f7c3ee88889d53 0x9e42e34eb1900a)) (q (w 0x136089804c9d67 0x2874165802704a5 0x16b430685a108ae 0x44e05181ca804f) (w 0x39f250ec12b17c9 0x2a125f2c2290466 0x3aac64b4e7d877e 0x18b451b4eb59282))))) (q (q (q (q (w 0x3ade336866506c2 0x21e43eb8a2910c9 0x225c73e889c9d73 0x240275dc7d9112a) (w 0x1f8447c88fb1cfa 0x18d420480509d7b 0x129e23e84a68813 0x107420d80171905)) (q (w 0x3b060a883949d7f 0x4c2761c5831905 0x193c43c4ec58bc2 0xdae1b588669d8f) (w 0x24cc4778d43121d 0x398e731890e9d93 0xe5a23bc48d08ed 0x396c4834a5d94ba))) (q (q (w 0x3b2e25987869cb7 0x3b36017802b0a0d 0x251c483831b11cd 0xfec62586fd04f2) (w 0x2c6e2ec8b1a9d9f 0x229c45788a3116e 0x1faa768c8b10fb6 0xee43ef87e31a86)) (q (w 0x1ab44df89fd072e 0x204a769cd9d1caa 0x201440887d11636 0x283c5274b1b9012) (w 0x251c37e86ad0efa 0x7740e98788949f 0x3b560b4851e8f13 0xbc408783671769)))) (q (q (q (w 0x83444187b70f26 0x2ed60e6820f0412 0x3b5e4a987391da9 0x366c2fc85ad1899) (w 0x1d1c2fb89f29db3 0xa922fbcbb10e06 0x1abc2fb83f905b2 0x244a152c9ef0762)) (q (w 0x193c3c845f79a16 0x26540458e5f1a17 0x116c28e873f0dba 0x3b7613c83649db7) (w 0x3b7e47388a310da 0x239c46f8db30f35 0x202a6d9c8e1100a 0x36be71887c31b5e))) (q (q (w 0x22ba718ce8b11c1 0x229a745c91303c2 0x7cc3cd4ee183c2 0x229a771c8e11146) (w 0x1e8a772c79f03e6 0x3644cd4ee783e6 0xbac19683571dd3 0xfe44a9839504b6)) (q (w 0x1c1435a869b1762 0x5a41d88e390f06 0x238c47488df1146 0x230c54242eb900a) (w 0x368c40583b11632 0x22a448a89031226 0x32dc0f08cdc9dd7 0x3b8677088089ddb))))))) (q (q (q (q (q (q (w 0x38c2777ce8b1021 0x2bdc44d4eed9dda 0x3bce4db8d429de3 0x206c20f82fd0f29) (w 0x2ec43ed87ff18da 0x1e7a636cd0905b2 0x3b3c40d841f05fa 0x229c6ce83b1149e)) (q (w 0x293e16c8809121e 0x31323acc2e50eb1 0x3012767ced1115a 0x1ffa768c45b1a12) (w 0x3bd63ed87b9039e 0x301277bc1d90f59 0x116c77cc15f0772 0x2f165e28cb69df7))) (q (q (w 0x248427085dd0edd 0x121433b825b1072 0xec46238bad150a 0x2a142ec839089c3) (w 0x14745e284e11162 0x1d2c3828d4308b6 0x1df43a18757136e 0x396a1c8c5710e8a)) (q (w 0xbaa270c8a70762 0x24c2175c8ef1c62 0x3cc4094bc59d8e 0x230c55540f39212) (w 0x227444a87d91d76 0x3b1e257888e9cb7 0x3bf64728af713a1 0x160c24987f70ad1)))) (q (q (q (w 0x7e477e8eff96fe 0x9e477c88fc9dfb 0xfbc20f8bc508b6 0x2bda780cdf50a66) (w 0x3bf47808f039b96 0x116c5078c049e03 0x243c45b8e631c8e 0x3bf42998f011266)) (q (w 0x7e41c683ef083e 0x7e477f4e478406 0x18b45774e479c8e 0xee45d68a370dfa) (w 0xd846ec8bc09dfb 0x3b4a780c1d31dfa 0x130428281091a5a 0x9e437a8b1d181e))) (q (q (w 0x228c1f3841f1452 0x1f7c47888e71e02 0x3b4e47788df100a 0x74c5268c6d1455) (w 0x23f438286b50d36 0x116c6a1873f13ce 0xda477e4f019a12 0x1fac498887903a6)) (q (w 0xda66848f011022 0xda277ec2791da1 0x391c2998ed31e06 0x2bc4636860a86d3) (w 0x2a2c2bd8569039a 0x1c1435a869b13de 0xda44578d430e7e 0x14cc7238ed31a12))))) (q (q (q (q (w 0x28a44e08d9e86d3 0x182a514cd9d0126 0x2a2c2b48a4f15e2 0x229c3f181d31bea) (w 0x391c76983691012 0xd7400143698a66 0x26540df82c504ae 0x1f9c3e88b0f0126)) (q (w 0xedc36e86b50d36 0x3bf439f8ef9076a 0x342422d8d4304f2 0x3b4c7818611178a) (w 0xda41f3841f0a66 0x34b451440039c8e 0xc40489070fc6 0x3b4c1b483e7083e))) (q (q (w 0xb5a001c5331c8e 0x141c17e85f90b32 0x107c04081090f56 0x26246d3881b04e6) (w 0x283c0e98ed11dfa 0x1ad43f988191256 0x14cc4998d430e7e 0x107c69b8e6684af)) (q (w 0x1ad412b88b707ce 0x243c7318d430e7e 0x14cc76980031266 0x252a001ceff1c8e) (w 0x313212bcdbd021e 0x2c821b4cd9b16c6 0x273c57447e78b1e 0xc1b48ed8939f)))) (q (q (q (w 0x2174171822c8007 0x7d40fb87bd0f36 0xda61d888b911c6 0x2a6c6ea80950465) (w 0x21763058493147e 0xd9416c82e30f36 0x9e44728a1d10da 0xfbc20f836911ce)) (q (w 0xc2b288e111be 0xda629986110bfa 0x1582116ce970459 0xda451fc425084e) (w 0xb6476f43698006 0xfbc20f88e510ba 0xda40e68ee3143a 0xda64518003147e))) (q (q (w 0x14cc6cd8af70549 0x7d62b281f703ea 0x241c3cf82790e19 0x7d600181f491cb) (w 0x9e438683650f21 0xd7a2fbc3b10bee 0x182c3d185d7150e 0xec42fb82d905c6)) (q (w 0x17de1d8853311ca 0xa042e387850a39 0x26dc4b1845b04f2 0x232c11647858eae) (w 0x19d42c687851226 0x2ec437e86ff0efa 0x2172116c3b10c22 0x1e8e50e8a3f1692)))))) (q (q (q (q (q (w 0x8b44838edd10e1 0x14cc2fb87a305b2 0x107c1b480030bfa 0x1aca0fac1f507de) (w 0x18b4334871503e6 0x1dec1fb867506c2 0x3b9c489422d8dfa 0x1dec596822c8bef)) (q (w 0xec429985f70f0a 0x2f240938a74845b 0xd8431686690d5e 0x1bf43bd83f70cea) (w 0x24c41bd8dd88bef 0x36440f8864f0f8e 0x17dc3c2891310f2 0x1e8c16c83090606))) (q (q (w 0xc2b28533045a 0xec41f7841f06d2 0xd92116c1f5039a 0x9e443887a305b2) (w 0x8b448189071dca 0x107c00181f5039a 0x348467141f587de 0x7dc3d183090606)) (q (w 0x12c43ca89ef0aca 0xda400181f51152 0x1f0c0f687a083eb 0x287476141ed9d46) (w 0x15842498b7e845b 0xe34116c22d09d6 0x7d61f481f50006 0xc0c4218d211c0d)))) (q (q (q (w 0x2c540fb87a30612 0x7d4001891b0aca 0x7d6001838d045a 0x14142cb81231905) (w 0x3a6c4f7422d8a02 0x1cfc24987050c16 0x13042758ed50ac2 0x279c152822d0a66)) (q (w 0xc083838d0a66 0x366c2fc8af703ea 0x2c62116c0031a46 0x355c4db80d3154a) (w 0xa965d886fd0dfe 0x2eb21b4c7391a85 0x23845e080d30dfe 0x1dec77989308bef))) (q (q (w 0x175c33b89f30f02 0x17dc16c860b02d2 0x17e457b82a513ce 0x7d41d885331b36) (w 0x2f4c48642a58006 0xec415289030f02 0x2c2a152c0030a66 0x182c2eb86710cba)) (q (w 0x107c25484ad05fa 0x1d0c3bd831b0ae2 0x350c39f89b70d6a 0x22a43ff88af02d2) (w 0x22ac45388a3113e 0x7d43088533054a 0x17e2152c22d0006 0x17de0fa880f1aae))))) (q (q (q (q (w 0x107c33b82fd1455 0x30144db82790ef6 0x3a2c0b4845b1a86 0x38c411685f70a66) (w 0xec400181f5054a 0xbf456589ee8cbb 0x2fc41ad821e8d67 0x1acc20f8cd3161e)) (q (w 0x1ffc0b488af0c22 0x1cfc34d86dd08b6 0x5a46a1873b14da 0x22bc0fa8e310ffe) (w 0x8b432e80030a66 0x3b84481422d854a 0xc152822d0cbb 0x124c75341f583ea))) (q (q (w 0x273a116cb7f0b06 0xa9637e86ff12c6 0x7d6001822d03e9 0x1a4a359c3e7083d) (w 0x1d4c162821f048e 0x1a6c53683b5076e 0x8842c385810dba 0x1d6c39f873b180a)) (q (w 0x116c6a1809304f2 0x5a41f38bc5083e 0x886308853313a2 0xc2c17d8db3083d) (w 0x3c0c11043b585b2 0x1dfa0fac1f50bee 0x7d20b0c48d02c2 0x37d20fac003045a)))) (q (q (q (w 0x8b4110c90515ee 0x381a0fac00303ea 0x8b41dbc92b15ee 0x38e2001c1f50006) (w 0x2dc20fac8a30762 0x156464b45879176 0x17de45d85010aaa 0x1a7452684c111fa)) (q (w 0xec45e2845b0bb2 0x274429989ef1c3a 0x387238acdf50006 0x27444f98753895e) (w 0x1c5600187150f47 0x116c5268e7511f9 0x2f1470e85d913a2 0x244a38ac7150006))) (q (q (w 0x29b41af485d8986 0xc38a87a29157 0x239625789028e2b 0x2c1a38ac7151be9) (w 0x3bfc38a49cf8982 0x2cdc2eb89ce949f 0x15642998b7f0b0e 0xc38a8a4f0aaa)) (q (w 0x273c1d889ee939f 0x254c12d8ee8939f 0x32c2527cbad1762 0x273c1164a758762) (w 0x135419349cf8e2a 0x1c5473a8efe950f 0x37d438a822d139e 0x15646e581648e2b)))))))) (q (q (q (q (q (q (q (w 0x34b45d641658aaa 0x339445849cf86c2 0x23a472288e6954b 0x1fb47028efa95ef) (w 0x2ec2583c38d125a 0x2bdc58382e51a5a 0x1dea58ac3b1054a 0x1fb458cca850f0a)) (q (w 0x2c540af88f10fd6 0x341477f8ecf0762 0x18742cf4b158a66 0x31342c385b10872) (w 0x2c542aa855902ca 0x372c00183ef083e 0xa6c527459f8e2a 0x3ac41cb83570662))) (q (q (w 0x3954560818f0322 0x74c35a86a90d36 0x238c0fa87df0f06 0xec46848b1b071a) (w 0xa6e4e7866883eb 0x28dc6a1835710f1 0x73435a89b71caa 0x19d42bd87830ef6)) (q (w 0xa940fa829b0c5a 0x2c6c6848ecf0762 0x18442998d051dfe 0x7d62cf87150006) (w 0x16c421c861d0b35 0x59462685870537 0x7d42aa82a58ab2 0x2ee20fac7151b96)))) (q (q (q (w 0xfdc1b08a550bb2 0xd8452a433185ca 0x23a445182e515ce 0x165c31343f796ee) (w 0x385c093899f0a0e 0x19a43328361175a 0x1bf43bd86750c5a 0x287448a892d0f0a)) (q (w 0x166e1c683ef083e 0xcc437e87851771 0xcc61f7841f0b36 0xcc44588b19115d) (w 0x29d41f7841f07ee 0xfde25686448663 0x166e37e89b70a3a 0x2ec4623825b0edd))) (q (q (w 0xe44271859b175a 0x19d42ed85dd08b6 0x12a41fb44e38cee 0x26dc28e83f789be) (w 0x116c1c884e30ef6 0x1a6c06c83948723 0x1cfc35689530722 0x3cc0b480d303c2)) (q (w 0x184441c89211026 0x130c27b84af1162 0x29d41988eeb05d6 0x184429981f5045a) (w 0x34e38a86590006 0x350a079c0eb133d 0x350a0fac5d91b26 0x34a175ca851186))))) (q (q (q (q (w 0x10142bd433187d2 0x73473843918cd2 0x18b433a857b0f06 0x107c57b80930722) (w 0x2c6c684853307ce 0x1764455873a8723 0xee458387eb1a86 0x3bfc684839115ee)) (q (w 0x107c19880030a66 0x39d4069871507ce 0x165c312439181a6 0x350c42e44058cca) (w 0x1014316867116ee 0x1df476a84c10a02 0x5a44c486ad13fa 0x73410585111966))) (q (q (w 0x3882105c3e7083e 0x239c3de886d021e 0x138e47088e3100a 0x189a2cdcb171015) (w 0x1cfc2bf869b065e 0x5a422d8d430eb6 0x138c2cd885d065f 0x184433486650702)) (q (w 0xe0467f879a8b3f 0x23a46ca84e3097a 0x2eac56944e391c2 0x144466f859b05fe) (w 0x1a6c1ad8b0e8b37 0x350c5f8887b0e7e 0x24c0b4845b03ea 0x1254271859b10ba)))) (q (q (q (w 0x18b427886390ac2 0xf9c20f820b0b3e 0x361c308853309ee 0x204a0faca3f0aca) (w 0x8b40fa420b9a36 0x1c5406980030722 0xde454340d38662 0x7d633486250c4e)) (q (w 0x20244388db70f81 0x107c3cf83ef0426 0x7345d882e505e2 0xe4620285008663) (w 0xcc2271c4eb09e2 0x13843c187050d6a 0x14cc3f18eff0af6 0x138c15288a71212))) (q (q (w 0x34c48287150006 0xc48488df11ca 0x28a473742a581a6 0x107c4838203039a) (w 0xf9c3f18eff0af6 0x237c001838d1cea 0x237c47282a501a6 0x34e00180d31212)) (q (w 0xe5444083531425 0x3b2439f87050d36 0x14cc77f8e63141e 0xa6c0b242a581a6) (w 0x156462685871c0e 0x34c49582a50aaa 0xa96257891a8537 0x24e445b88ef0536)))))) (q (q (q (q (q (w 0x399a14dc00301a6 0x1ad42bd8203042e 0x3bfc7318ec90e7e 0x39d41f3841f0a66) (w 0x24e4152829b01a6 0xe06988ef0006 0x2452069c1d31ded 0x116c563429b9cc2)) (q (w 0x240c18d880a854b 0xdcc13c8a5c8637 0x1ef447383af03c6 0x228c47688f10fbe) (w 0x141c21c89c48663 0x13862bd81c11b36 0xa271c3af0e19 0xcc474e44e189c2))) (q (q (w 0x37d476d8bc48b37 0xfbc260841f092e 0x15ec100859b0b0e 0x155c29984e11b92) (w 0x1386001855b0aa6 0x20122cdc439004d 0x279a2cfc8df1dae 0x176e6fa8bc51b4e)) (q (w 0x130428381090b3e 0x138469685870872 0x27142a985570a66 0xc1c6855b1396) (w 0x167e21d898689c3 0x130437a8b1d0681 0xebc13c8b4f072e 0x23c43ef88e70662)))) (q (q (q (w 0xcc647088df1146 0x37d447e8e7b1789 0x30d447e45dd936e 0x177437e86a993de) (w 0x27bc0f588fc8e1b 0xb64386871593e6 0xb82386c5330efe 0x165c4f787150d5e)) (q (w 0x13ac3fb8501169e 0x177437e870d0ac6 0xfbc20f83310a66 0xcc62cd8b5085c3) (w 0x163c11d85911735 0xb841f783310b23 0x3012170c00309c2 0x9e4198c15f075e))) (q (q (w 0x1c3648987e51b46 0xb8438ac4e10f45 0x1d6e1d78a4285c3 0x13ac16c8a090ac5) (w 0x42437e85050d52 0x274429985db0bba 0x138400189f31a92 0x74c40542e185c2)) (q (w 0x176e6a488a90fca 0xb8627082e10f45 0x13862cd8d9b16a1 0x141464180eb0c55) (w 0xc27082e08bbb 0x279c0f089ee85c3 0x1c523b7c9f30d53 0xbf46fd42e185c2))))) (q (q (q (q (w 0x3e409181488e2b 0x1e7e649842e8f0b 0x164c2498b6507de 0x21765bf8583172e) (w 0x130428381091dad 0x22ae01a85870872 0x2176170885d0005 0x124c5b288ab085d)) (q (w 0x14cc5bf85830b26 0x22ae170885d0006 0x160c2498b650ac5 0x22ac6fa48c396fe) (w 0xdbe1b7868c9157 0xb84001857b1185 0x27ca478c8ab039a 0x241600188f10ab6))) (q (q (w 0xc240a781ed03dd 0xf746b7826704d2 0x2fcc4e383db034a 0x4c43f3842f16ce) (w 0x157c2b581cd0bc2 0x2174776492b8aba 0x2414478892b0ad6 0xb8600182e11156)) (q (w 0x1bf41f785db07f1 0x57c1d7841f15de 0x240c45487e50e1a 0x16c44e2470d8c6a) (w 0x18d43328dcb10bb 0x4fc0678a669157 0x27d42cb85070282 0xf7c1568385133e)))) (q (q (q (w 0x158c64d8495068a 0x16ac1c884d509d6 0x259c1b0870d155e 0x22ac29986350cca) (w 0xf7e1c6800305c2 0x372c1ef85b116a1 0xc17086350cca 0x7b40f788a887bf)) (q (w 0xb8422383de83df 0x1a5c66842e18006 0xcbc4f343df92fe 0x14cc6fa8bc513a2) (w 0xb841f483e7083e 0x22ec5438626865f 0x163e4e282410b1e 0xb8234bc2790ed1))) (q (q (w 0x35b4488470d87d2 0x32cc3f48e1f1b22 0xc2c1da83011aa2 0x10bc4e28ac50efe) (w 0x18f433c863b0b2a 0xc1f3841f065e 0xed62cd870d05c2 0x165400189c50f45)) (q (w 0x17fa478c3b5065e 0x107c13c835f0126 0x27444f38e1d07ce 0x1cec36e8a6d178a) (w 0x37d4684851f0e7e 0x23c421285870982 0xb8429983b50e1a 0xed6001832f0c76))))))) (q (q (q (q (q (q (w 0x161c30e8b5f0f45 0x2d442af855b0c76 0xcbc2ca8003076a 0x163c2ca842e865f) (w 0x323a1dac5530aae 0x10e45bc85070062 0xed42ffc5830b1f 0xb84197838d07ce)) (q (w 0xc19788c30006 0x8ec2ca858a876b 0x17fc217423b8482 0x15741ec823b0483) (w 0xb841f383b50abe 0x35aa11dc32f0006 0x279a197c327133e 0x2f1447e89d11bbe))) (q (q (w 0x1d4c4e843b593e6 0x10bc27585008abf 0x345424985b10b2e 0x199455781f51bde) (w 0xb8411d86351b96 0xff2001c003071a 0x57c57741f58d5e 0xe3475f80028477)) (q (w 0x1bf47798bc48007 0x23f44f383fb02b2 0xb644f782e193a2 0x384429983ed0efe) (w 0x15942b4857b039a 0x2b3c40b458b8006 0x26dc47687f11262 0xff461c86fd0c9e)))) (q (q (q (w 0x27bc386c5330d5e 0x162c1f6877f05b2 0x7342b480031c22 0x26422c5c5650af6) (w 0x27bc1708c390c9e 0x14cc3bf82d90ea7 0x15ec0e6858b03fa 0x14022c5c5650ad2)) (q (w 0x10a427587f717d6 0x15fc152458b8b16 0x1dec26087570c7e 0x225c1df8ebb0d3a) (w 0x225444e87d91106 0xb9470e48f19112 0xb9438642e185c2 0xfb44f782e10ec6))) (q (q (w 0x14ec71642e18a66 0x23bc3f989331032 0xe8417085688a77 0x14cc00188f107d6) (w 0xb862b2858b1a0a 0x1c363d781e30fa1 0x1d8e4f780d307da 0x34e77a80d30e19)) (q (w 0x162c478876305c1 0x23ba170c5330006 0xefc70344bf897e 0x125c29987528e1b) (w 0x84c1f683eb0742 0x23c417085691a0a 0x14cc2b2858b0006 0x2f141758e1c85c3))))) (q (q (q (q (w 0x23f22b4c9d11c0e 0x15a64f3856902b2 0x34b42b282e10af5 0x28e473e42e18aca) (w 0x1f644418897054a 0x1d4e4448895113a 0x27bc2b4870d11f9 0x1fdc2bf875307da)) (q (w 0xc299858b05c2 0x3842170cdf51dfe 0xb842b4c3e50006 0x13160ac84c485c3) (w 0x162e35f8b39093d 0x1c363ef8b411009 0x116c3f58b411021 0x2012386c51d0e1a))) (q (q (w 0xb823a9c7df18e2 0x396c3fe47639e06 0xfac1f788891106 0x147422d8d1c8fe7) (w 0xefc1fd86fd136e 0x8041f68cac91e3 0x12fc3558752920b 0x1bfa355c8a316ee)) (q (w 0x13041fd83910a7a 0x347c54a88f1077e 0x14ec24b8cb30d56 0x12fc0ac82568a7b) (w 0x1f7c3de880510da 0xd9c43d46ab9146 0x36ec56088f18f92 0x18b41c8492b877e)))) (q (q (q (w 0x1df438686750982 0x24ac37e86ff136e 0xd9c65c470d877e 0x1fb43d68093021e) (w 0x1c3638687d10fae 0x22bc3ff8cd31091 0x14ec355870d0fb6 0xe84482853d0426)) (q (w 0x341400185330fe6 0x159417081cd0ec6 0x14f63748dba8427 0xfac1df8e7d0742) (w 0x1f8c45389071212 0x14cc109890f111a 0x1d8c2b28d050006 0x12ec2c44213839a))) (q (q (w 0x37b433886010676 0x27f43be8a21048e 0x1ab43588a1904ea 0x1d4c0ac810f1346) (w 0x20144368e090f36 0x239c5bb88e90f7a 0x91e65988290fbe 0x24b440987711815)) (q (w 0x1aae56785108677 0x1cfc35a8c7117b1 0x734659833b0d56 0x32cc0e6833b1ce6) (w 0x14ec0e682471a3e 0xe8469281cd0cb2 0x91e10a821707ce 0x91a19dcb770ce1)))))) (q (q (q (q (q (w 0x1d8c2bd82130406 0x15941708d050a66 0xfb467942039dfe 0x80c76c800303ee) (w 0x91e6e98d268427 0xb8600183eb1c21 0x31ec30543a19e06 0x2e0229dcbbf0efe)) (q (w 0x1b44cc85658252 0x17e42d7853b074e 0x8640588cf31b36 0x64c0cf84770006) (w 0x84c1018ed9033a 0x314c0868166833b 0x1ad41fe8d710376 0xeec2b8874b0e0a))) (q (q (w 0x226c3c08e2506e6 0x1ff46fe888f0f6e 0x208444888851106 0x27440498d568433) (w 0x17e437e895d0582 0x14ee0e682d903ea 0x1dfc21784eb1d05 0x14ee1d382730a76)) (q (w 0x1dfc21784eb048d 0x27bc29d83210e12 0x107c0c9819f0b22 0x6741028219040a) (w 0x28fc0e680030a66 0x107c1018ed91e06 0x3c0c6fa83a10426 0x193c778419d876e)))) (q (q (q (w 0x84e001889310ca 0x27442588d0b0f51 0x1644217421993e6 0xede2aa85591716) (w 0x80c1db8f030431 0xda40dd42198742 0x12b4368843286d3 0x1afc24f8c49021a)) (q (w 0x1c1435a89fb03ea 0x145c2b8874b0e86 0x21d440e80930f6a 0x14142758dc283eb) (w 0x28545fe810901fe 0xc0e16c83030612 0x269c0d480710451 0x10bc54d84f30fee))) (q (q (w 0x28fc33083030efe 0x4245a343038c9e 0x1ad44fd86bf093e 0x26ec3a587430982) (w 0xeec0fa83030ae2 0x13dc3c0864f0752 0x2f141b4815108b6 0x7d6299841f0126)) (q (w 0x1d0c28e83f70ae1 0xc0e356894713fa 0x141428384c1165d 0x14ee35f810907ef) (w 0x58c0fa89270606 0x24c5e2845b06d2 0x184427b89d113ce 0xfb420f89f30b22))))) (q (q (q (q (w 0x84c1db819d0432 0x27bc29982030742 0x6761108f031c0e 0x38c20fac3b713e5) (w 0xfb4354421387da 0x6740018e1103ea 0x15a478182030742 0x169c2d4419d9e06)) (q (w 0x29b43bd82a50ce2 0xef439d89b71442 0x176422d869d0a3a 0x13042fb8ec683eb) (w 0x220c44b889b03ea 0x14cc4448895113a 0x1cec53682a48433 0x116c28e8e1d0443))) (q (q (w 0x248c0fa89288743 0x2f120fac91f115a 0x14cc4e88e070742 0xe862fb84c10afe) (w 0xe841f5858f1899 0x14cc4e88e0703ea 0x15541d0863f0982 0xe860b8822883eb)) (q (w 0x67410c81f50f45 0x31320fac0030406 0x161c6e5861d16c2 0x5962aa855902ca) (w 0x8664448ec7112d 0x24541528a391509 0x130a152c91b1226 0x2ddc2e143b788b6)))) (q (q (q (w 0x17c22aac8ef11ce 0x2be44cc458f849a 0xfac10c45a78c56 0x7d40b2819d0006) (w 0xa4c1d345a98406 0x2fec693800f02e2 0x378c0d445f19ade 0xe1409f813d0246)) (q (w 0x158424a85f1046e 0xe4433684f10c3e 0x2be4280859707da 0x16a410c884d0a0a) (w 0xc0ce820302ca 0x26e44a745f183ea 0x23a443687bd03e2 0xe822fbc8e11146))) (q (q (w 0xedc24f43a182ea 0x35bc6df8506876f 0x199455786690b2e 0x8a41d383ed050e) (w 0x1df458545f98742 0x38c44a785150dfe 0x23a443687bd0bee 0x22e447788a316ee)) (q (w 0x23fa2fbc8e111c6 0x41c65986b50376 0x64c28f80c70e7e 0xe120c9c53302a2) (w 0xa4c5578669047a 0x942fb8193074e 0x2e5c5c08ecd0252 0x107c00386590a66))))))))) (q (q (q (q (q (q (q (q (w 0x17de14d891a8327 0x120424a81930bf1 0x13ac311861d0ac2 0x18442f884c109aa) (w 0x7d40b285a90432 0x64e001819d0406 0x1e0c38282131b75 0x228c474884f1c72)) (q (w 0x34ec50a8ce68427 0x42406784971966 0xd846e6826d0a0a 0x39fc557866d0c3a) (w 0x107c299857f054a 0x84c2d983ed17f6 0xea429980030432 0xf1c6b7819f034e))) (q (q (w 0x59410c81930796 0x7d4001819d0406 0x93c2d041938b52 0x5c4415419f888a) (w 0x18b419d41a782ea 0xd843b286690efa 0x2e842d283df19a2 0x213c4748b771146)) (q (w 0xa9629e8a848427 0x23841f68e310425 0x84e0b2853311de 0x10c43008721093d) (w 0x24c5d08c8f0b4a 0x202c2fb845b05ca 0x107c48988a9122a 0x5d40b88cd88677)))) (q (q (q (w 0x135411283a687bf 0xff229ec5a71332 0x12bc458887b06aa 0x2c5c0f08cb68b4f) (w 0x1c1436e82c30b4e 0xb6404083b70e52 0x4414382b900da 0x2c3421883df0a7a)) (q (w 0xfb419d8ba1191e 0x84c63584950926 0x107c21581650432 0x111460885a28677) (w 0x244219dc33b000e 0xf2c6358b0d1c46 0x59410c82130676 0xcee08786be8427))) (q (q (w 0xf7e43d88130f92 0x64c3fb82130ac1 0xc0fa81650b52 0x64e0ce84770406) (w 0x24246fa816511c9 0x674101819311be 0x8620fac5690327 0x64c0fa816507ca)) (q (w 0x64e0ce82030006 0x31320cec2090af5 0xb840c987e70bfe 0x64a0fac2030ab2) (w 0x7d60fa8193845a 0x64c0fa81650405 0x21345578d8c82cb 0x383a0c9c4eb09e2))))) (q (q (q (q (w 0xc0b288651156 0x223c5898b1083eb 0x22240b28e110c6a 0x2712001c00303ea) (w 0x22ba0fac5910b36 0x7d2101c7db107a 0x7d60b2800307d6 0x2852109c64f1251)) (q (w 0x205c04981d314be 0x22d449b82e507da 0x141c084864f0fe2 0x274410989c50872) (w 0xc1f5841f03ea 0x74c35f41f582ca 0x1cfc35a83ed0ff6 0x141c26081090a3a))) (q (q (w 0x116c4e284390b0e 0x21dc3eb887910ce 0xfac20f81f510e2 0x154c2ab80030a66) (w 0x21820fac9d102ca 0xfb41da864f07d6 0x84e6fa81f50006 0x24c10cc3eb1089)) (q (w 0x1f5c1f687fb1ada 0x21b443c887110e6 0x7d60fa80030426 0x155c2c983eb0481) (w 0x160c4618b7f16ca 0x7d60fa800302ca 0x84e3e881e70f15 0x94c4d2859f0f99)))) (q (q (q (w 0x58c6fd83090606 0x24c25883690f52 0x2434498881708b6 0x16844f9864f124e) (w 0x184427b83ed0b5a 0xfac20f89d10872 0x193c395422d8a66 0x156c4e8822d13e2)) (q (w 0x7d41e789e516a2 0x30a2116c00302ca 0x8b4436887309c2 0x8b60b281f50ab6) (w 0x2d4411683eb0bfd 0x7d400183cf13ca 0x78440b422d82ca 0x7843fd42419232))) (q (q (w 0x90432782e190e6 0x156c116800307da 0x7d64f7816503ea 0x7d2116c6b50eb9) (w 0x20420fac00307ca 0x18d455743039a72 0xf2471986ea876b 0x19fc37783b5079a)) (q (w 0x18d400181931936 0x64e0b281f51156 0xf34215cd6f1c7d 0xdec1c884eb1936) (w 0x64c6e58967155e 0x7d431a80031156 0x64e00183e502ca 0x2d421c8c1750351)))))) (q (q (q (q (q (w 0x64c1e789e510aa 0x3aac0b2800303ea 0x5963c482128007 0x64e32786531275) (w 0x64c43e864b10fd 0x84e5ae8c4c83eb 0x11de4928a9d0ae5 0x136088804d0ff5)) (q (w 0x13863bc86391bc9 0x1f6229ec77f085d 0x22344448895107a 0x155e0c38a7c8aa7) (w 0x28d42acca910ae5 0x26f460742a18542 0x6e44a98dac8ad3 0x16466eb879c8b0f))) (q (q (w 0x4ba2d3c0890379 0x10fc5fb85071bc2 0x84448b8cbf1b8e 0x371a2d4c21703fe) (w 0x20ec5ad45ad964e 0x234c7578473087e 0x3abc2388dc70b5a 0x16b62d68dc711a6)) (q (w 0x25ba2f8cecd1d5d 0x28522d6cdc70b5a 0x17e6172897f0da6 0x17fe04982e514be) (w 0x245a311c5ad1ad1 0x19fe25786618af6 0x16b447586230422 0x64c1c08dd9126a)))) (q (q (q (w 0x1a761df86748c47 0x1aa61ad8357148d 0x28440ab805715a2 0x245a355c8990fde) (w 0x16b410482050bbe 0x1bae1f586aa8da3 0x245a384c6231166 0x7ec0fe87a70962)) (q (w 0x1b4438488150e1b 0x1b460e685ad11d6 0x1c262d6870d11d5 0x2854369c6d307f9) (w 0x17945a182d90e1b 0xd241b080fd1b52 0x24d45898dd91b42 0x1c2469f80930bfe))) (q (q (w 0x24945fd86d110be 0x22cc0c985ad11d6 0x191a368c1cd0c46 0x191e5898dd90692) (w 0x23ac0c987098912 0x371c282866f0b5a 0x64c3ea84888e43 0x2b7a395c5ad11d6)) (q (w 0x14d43f7890b00ea 0xe423a9c5330a7e 0xec43f7889900ea 0x1d4c39583a9077e) (w 0xdec1c1813d1b52 0x188c4598193124a 0x4a4091871d0da2 0x6aa1c8cdc70e42))))) (q (q (q (q (w 0x3764244471d80e2 0x16b447581930722 0x94a1c8c6d10cc2 0x2d742cf85510dd6) (w 0x24f45fd86231166 0x64c2d885a10722 0x371c21c8b691a7e 0x1aac1f788148cc3)) (q (w 0x2d4431188b307d6 0x24941c8893d0cc2 0x1bbc244472191a6 0x2d3c275842f0926) (w 0x15ec48b85ad11d6 0x19846e381930da2 0x24d2395c8d3124a 0x17fc04983691116))) (q (q (w 0x217c3958d3f02b2 0x2d4448587ef0e42 0x2494299866113be 0x22cc2d688eb11a6) (w 0x64c1c8893d0c46 0x17cc2b686868cc3 0x190c3208da9085e 0x64c46989251626)) (q (w 0xf741e686aa8be7 0x1a1c340834d1b52 0x17cc24446ab924a 0x245c5fd86610e43) (w 0x1b441c8893d0af6 0x1cae2d688eb0326 0x2d8407e85e90d55 0x198431188b30e56)))) (q (q (q (w 0x24f45fd86d71b52 0x24940c98dc70722 0x141c21c87208d57 0x19843558815024e) (w 0x24f45fd857b122e 0x371c2d688eb0722 0x23221c8c6d10326 0x17cc5de83dd1786)) (q (w 0x234c36b8b511b52 0x1fbc5fd85070872 0x49c2bd891703d6 0x24940c98dc70da2) (w 0x1c2431188b30722 0x23ac5a7857b122e 0x1b440c98dc70b5a 0x1e9c31787ee8be7))) (q (q (w 0x7840ee81d3122e 0x22cc1c885f31a7e 0x151c10943918c46 0x15cc46989250427) (w 0x1f2c0ec86eb1b8e 0x296450a45f38722 0x188e2ff8093126a 0x23ac0c985f310be)) (q (w 0x7641b3810f0b5a 0x64a2f9c3910f96 0x43c2d688eb0c46 0xe443e581d906ce) (w 0x107c28c81928c47 0x1c4a311cd3f0c46 0x1222330c5130a2a 0x245c2d688eb0c46))))))) (q (q (q (q (q (q (w 0xe12244cd3f0be6 0x12242ef46238692 0x34fc2d685f3122e 0x177e2d68cf48913) (w 0x64c2ef8477122d 0x64c2d58a1f1c82 0x11dc33f893488ef 0x16a445985ad11d6)) (q (w 0x12244598477126a 0x11dc49a84b30f4e 0x16b447584891166 0x12bc1d5891688ef) (w 0x16b423b88eb1ad2 0x5bc323852c8913 0x14d429f890b0fde 0x16a649e8bd30a66))) (q (q (w 0x16ac4d580fd1619 0x1f2c0f885a90b5b 0x22cc1f688990722 0x11dc244893507d2) (w 0x333c6d045df8326 0x22640f885a90bbe 0xfa41f783ed1166 0x16ac23b83910f96)) (q (w 0x16a60c98489126a 0xd2450f8bb70709 0x2a7455185048bbf 0x2c4c6ec85df0c8e) (w 0x24d42d585a9122e 0x371c1c884770912 0x25ba0c9c9250326 0x15f21c8c5f100ca)))) (q (q (q (w 0x25246384489989a 0x16a64a481ba8afb 0x19122efc1571922 0x6ea2f8c4df09f2) (w 0x2e40de45f382ae 0x322a33fc0870173 0x35c029802104b2 0x6f40dd82c30582)) (q (w 0x1aae19a86b50dba 0x35c01080530d21 0x1afc0dd82c30582 0x1a46049894712ba) (w 0x2b2a368c6411625 0x162236bc6ef0562 0x1aac1fd425d84ba 0x21f2355c70507fa))) (q (q (w 0x260c0d441938326 0x1c40b681aa8dd7 0x16ee11c85ba8e13 0x1ee2390c3bf1b75) (w 0x3b4683472b83ae 0x884555475382fe 0x4b409588248443 0x19a41a286848ec7)) (q (w 0x1ce429147658c86 0x1dfe24684788e73 0x1e2614989b31711 0xdaa3d1c5ab125d) (w 0xfac20f436b8d5e 0x72c1f780ae8d5f 0x1f2e75588be8f4f 0x16123f1c0030ae5))))) (q (q (q (q (w 0x2eea3f3c5ed0bc2 0x280c2d647ef8bde 0x1ce44c445ad8b6e 0x1b5c6ca473982d2) (w 0x1fce58986430b5a 0x2c2f68ba71069 0x1bbc6b780150022 0x165432187f30dae)) (q (w 0x1b442d5892f0b5a 0x161c44645959626 0xaa434345879caa 0x5862f78a6902c2) (w 0x6e212bc1d904ad 0xe2c35746d189fa 0x201c2c881ba8717 0x12c1f688068fe7))) (q (q (w 0xf940254285850a 0x31a142c285114a 0xfb402548158056 0x20d629a85709043) (w 0x33a1c1c3831325 0x20ee25788fb0592 0xac0a4483d91ba 0xdc06780cd032a)) (q (w 0x3a540dd484f85b2 0xd841fe86fd128e 0xa140ca8815029a 0x205638c803702a2) (w 0xd84084894b07f9 0xa1440a814f0292 0x201c38c803702a2 0x213c452804b1042)))) (q (q (q (w 0x12c1f2804b0e32 0x213e0d180ce902b 0x205242ac3cb1749 0xe0c0a7485f840a) (w 0x1c413380ce8707 0x22fc09b8231029a 0x81401e838301f2 0x184e22b861290c3)) (q (w 0x534133826f019e 0x404430802b005e 0x81447b88bf0706 0x3e40d5402f807a) (w 0xcc30980c68707 0x53408080f9026e 0x22fc133826b029e 0xbc01e820511ee))) (q (q (w 0xbc01e8205019a 0xfac025402f9042 0x2186748842e8c27 0x26d4143806d091a) (w 0x6a40d7810101f2 0x215447b88bf00f2 0x81440a804b005e 0x20bc05e899290fb)) (q (w 0x21f40178205017b 0xd440a080f49117 0xfc21784f109d6 0x1c44da831f1116) (w 0x3fc0d681a9092a 0x23dc45f887d105e 0x2054025802f10aa 0x24c50a431f840a)))))) (q (q (q (q (q (w 0x33425282d911ba 0xa141b08377114a 0x4244288821100e 0xdc03c882f0066) (w 0x184c40a81a9063e 0x12c0178855040a 0x6a403c882f1ad6 0x2054025802f10aa)) (q (w 0xce18f8037040a 0xd4607f895f105d 0xdc102802f0066 0x8141a84033863e) (w 0xc7c01b80330292 0x2f2019c205005e 0x8140d480790176 0xcc025802f10aa))) (q (q (w 0xdc04d883c817b 0x30401f853c8137 0x2374257883b11f6 0x6bc04d89b5012e) (w 0x3e407f882f00f2 0xcc42f80bd0202 0x18bc479802f10aa 0x12c47b88bf040a)) (q (w 0xce6808552805f 0x26e47c865510f1 0x97c333861f0b39 0x1b5c4178d8104ce) (w 0x281c47d83a70642 0x1d5205ec04b1326 0xd744fc431f868a 0x1e742c882e3090e)))) (q (q (q (w 0x15b418f882f153e 0x281c47d82850752 0xb8c378431f900e 0xa143ce85910fe6) (w 0x2134078823486a3 0x2dcc4bc8de10592 0x23ec45f815106a2 0x107c1f288a507da)) (q (w 0x165c33242c987d6 0xfac11e8788892b 0xff41aa82be89e3 0x112229ec7050dba) (w 0x1dac2e186010afe 0x1764172853d0eba 0x34545a189dd11f6 0xa1411b82a70556))) (q (q (w 0x22944378dc71326 0x9cc1f5841f07ca 0x1b4a155c04b073a 0xaac3c4439d86ae) (w 0xaae04d804b07d6 0x176448083cd1a29 0xc7c05e44498bae 0xfb44378dc71326)) (q (w 0xfac20f83e5114a 0xff205ec2ab0096 0x16941b084490df2 0x2abc3328669105e) (w 0xbc3df431f850a 0x1aac3f0894f0b22 0x29543b583bf0e0a 0x17642d286630c02))))) (q (q (q (q (w 0x18d430f89dd1742 0x22f441688f5063e 0xfb44038993050a 0xfac20f83e5114a) (w 0x21bc6e3804b0642 0x1efc01787e08893 0x1aac4a787210b22 0x22f441688f50e0a)) (q (w 0xfb4403886f050a 0xfac20f83e5114a 0x2042fc402f8096 0x169433384a306c2) (w 0x1dac563860108b2 0xa142ec802f0eba 0x107c16783ed100e 0x12c1f288a507d6))) (q (q (w 0xe9a29ec99310de 0xfac20f82cf0892 0x264c02583e5114a 0xaae05e82ab0136) (w 0x264c1e48635063d 0xf94452886f1b8e 0x15fc29e44498096 0x1764339862d0c4e)) (q (w 0x1bfc3be844913ba 0xaac1d4839b1b76 0x371c142809b017a 0x22941f5841f059e) (w 0x264c437804b07ca 0xef42278588817b 0x19cc30082550776 0x1b9c65485d71c5e)))) (q (q (q (w 0x18dc217876b0f06 0x2e9c47d802f0c5a 0x2f9c4ee8c6b12fa 0x22fc41681190b06) (w 0xb3c6e3864f11ee 0xf9445283eb083e 0x4664c9886f0096 0x1f8475e85391991)) (q (w 0x37844da871902fe 0x19bc017878312f2 0x107c0a88351059e 0xfb41f288a507d6) (w 0x46405e82c90bfa 0x12c4378dc71326 0x346411e831e805f 0x17f401789010c6a))) (q (q (w 0x26c05e839f0592 0x371c4c982cf0232 0x107c1f288a510de 0x1c32017c04b07d6) (w 0x23ec52c80bd94be 0xbc46e80930bfe 0xfac40388a5083e 0xa1402583ed07ca)) (q (w 0x344a017c86f1326 0x188c336411986f2 0x118c63942ab8cca 0xc62164c4a3094a) (w 0xb3425242cf847a 0x18841d2852c859b 0xc7e0268a148633 0xfe417482ed06dd)))))))) (q (q (q (q (q (q (w 0x514021435187f6 0x129413080bf0046 0x15ec33684570b42 0x1dda011c5b1086e) (w 0xf34653404383a6 0x5d439840bf8792 0x5a444b414582e2 0x3864454436f9212)) (q (w 0xe7e4e087dc8737 0x173a224c0a11401 0x175229ec6870552 0xfea2a9c473051a) (w 0x814699456d8b52 0x16461b38cc48b13 0x6a2230c4ab08c1 0x24c24f44ab82e2))) (q (q (w 0x170e10880ce8b53 0x173e17889511035 0x1f0c40581d90735 0x19440c9439b9cfe) (w 0x184e62687f88bf3 0x202a310c1f11a1d 0x28142d446238e66 0x5d438e46638d7e)) (q (w 0x1b4e0e685db020e 0x2d02378ccbb1151 0x26dc4a381590da2 0x1b4401a820a8da3) (w 0x1bf437f877d0cee 0x19da01ac5390bf2 0x1ffc1df80351bd2 0x1bfc368877d102e)))) (q (q (q (w 0xd629c864d0dfa 0x18cc3b6881d0d75 0x19dc15184e90b1a 0x6440c7869d188e) (w 0x56436886a30ef6 0x193432886551a9a 0xefc1fd825b0a72 0x195401a88671582)) (q (w 0x64629a845c806b 0xb64429838b0f21 0x1e4558425b87fa 0x6f40a883eb0352) (w 0x2b2151c3cb0372 0x4dc00784ab00f2 0x1bf412d802b07d6 0x4f40a082a3128e))) (q (q (w 0xf2c3fd8361027e 0x31a056c0b30212 0x6a44e9802b004a 0x2682012c0b3040a) (w 0x81401280f90276 0x1222012c0b300f2 0x12f4439866d0b62 0x21ac11f8dd910f6)) (q (w 0xf2c05680250f22 0x195427b864d10fe 0x21cc6ec8c24827f 0x943c8813f0412) (w 0x195443f80b3015a 0x961e584f70c9a 0x2b625e86d710f5 0x117a059ca8b0491))))) (q (q (q (q (w 0x147428f85d90e36 0x142c27c8b0b0e16 0x15c425784b50972 0x194439f874b0f06) (w 0x195443a88690c9a 0x1dd42b0413f8a6a 0x1ed41028ca5035e 0xd8419a822f06e2)) (q (w 0x25fc6dd808d10da 0x2041f5841f095e 0x6e40de815102c6 0x21ec09f87050d6a) (w 0x2b43c880790166 0xa5c2fc866f0a36 0x21a4326887f0ff6 0xf2c4358875103a))) (q (q (w 0x275401a87d7004a 0x1aaa012c65510e6 0x311c346841f05be 0x1c143be868907d6) (w 0x1d2c3a28055036e 0x13f456689bb15b2 0x9408b84fb0236 0xa5c4ea88730a6a)) (q (w 0x21d440e88690ff6 0x67408840258caa 0x15632a84f70ff6 0x2361f58c011561) (w 0x2b6300844f04b9 0x92c00082830bb2 0x1adc35c86c50d96 0x2e450c83bb04b2)))) (q (q (q (w 0x2884172897f1b76 0x6f44a386fd0d62 0x15404686af0003 0x21d401286d710f6) (w 0x1fec43f881d0fae 0xd43268655052e 0xdec18f402593aa 0x15631c8abf06c2)) (q (w 0x15470082671bb1 0x146c2d5860d05b2 0x21dc326887f0ff6 0x15632a84f70bf2) (w 0x15ec00082090221 0x4fc5a9887304ea 0x21ec17286ab0eba 0x15fc2c1887900aa))) (q (q (w 0x21a432687fb0bf2 0x195443a84f7103a 0x41de89ae80ab 0x1fec1728bfb009a) (w 0x13dc40e864d10fe 0x21ea000c65510ea 0x31ac70080011b16 0x146c1f5841f00aa)) (q (w 0x13dc326887f0bf2 0x2ac2000c65510ee 0x1562d98d3d09ca 0x286c0b381170371) (w 0xeec1de8d03045e 0x1c1436e86b507f6 0x4fc3098872811b 0x33b421b8879011a)))))) (q (q (q (q (q (w 0x207443485f90b42 0xb94435887510ee 0x2ce32a886d10f6 0x4fc439820d0199) (w 0x21d440e8869011a 0x6c2046c2e50caa 0x39c21782b70926 0x209c3738c9d02e2)) (q (w 0x9cc14782250c56 0x160c6208aeb174e 0x93c131808d0136 0x21b4059824504be) (w 0x2ac4049809105ca 0x15443d83eb083e 0x17e433782550b66 0x21dc27b864d10fe))) (q (q (w 0x156040865510d6 0x13642218429094d 0x2360ba81710742 0x21b404684f1074d) (w 0xc84040841f0126 0xfac6358583109a 0x402a8bfd0782 0x13dc3fd887f0fae)) (q (w 0x17e428d864d0caa 0x21944ea8035004a 0x2b2c43d40018caa 0x1561cf8ad0804b) (w 0xaf2046c2f91b01 0x31e2048c4270c82 0x1652059c427098e 0x164c717413f8936)))) (q (q (q (w 0x18ec266862882c7 0x6c67218a0a82cf 0x102a0dbce8d0bb5 0x1e5211fc30506fa) (w 0x5943ed87ff03a2 0x95669685da82cb 0x189212dc65308ed 0x84411f425d8c6a)) (q (w 0x8fe0fb87088423 0x3042048c42d0121 0x283475442839d56 0xa8e29c8efa852f) (w 0x164215bc00f0ea5 0x10b405942bd83b2 0xc7e10e8b948167 0x6c20e9c1d30bbd))) (q (q (w 0x17b434341b1800e 0xd8e1fa83628717 0x87a048c4230121 0xb8c2b6421f82d2) (w 0xddc005439f810e 0x24c20f43a186fa 0xef631a8b128777 0xfd61e683c91add)) (q (w 0x10b634284931a29 0x19f433d8b7b0a59 0xfd61fa8684889f 0x302222fc0811401) (w 0x3cc31443d387a6 0x11de740888e81e7 0x80a202c6370809 0x229c45488a31aca))))) (q (q (q (w 0x79473587c28407 0xc4e18981348913 0x1812253c7d30a3d 0x32a42f1860b1b9e) (w 0x61402d81b28957 0xacc0d641858316 0x13960b48cd68567 0x6ea148cdd10521)) (q (w 0x18aa274cd9f1ca2 0x25da192c4d5064a 0x1840c544f188ae 0xa0453c835e89f3) (w 0x7340d785da8503 0x90612088b486bf 0x321227ec4ab1d89 0x12bc4e8450b8192))) (q (q (w 0x14415a8b028a3f 0x2f1422d85c08ac3 0x95a2b6cdf513a2 0x48c742458d8762) (w 0x164e29a88ee8b23 0x177e409809311d1 0x1d2c38283fd13dd 0x24fc6ff86848bf3)) (q (w 0x3d609180f48c0b 0x283c3ec83bf1139 0x18ce31e8c5c8c27 0x237a0c2c1850359) (w 0x58c2ea45938b26 0x81456441638b9a 0x64c0cb0192 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,1094496220117393614),(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,2535548817783202240660741470543901),(17,136904298848457),(18,136901009735734),(19,16174883014),(22,15167774855),(23,1753174),(25,38884462676264130927638662805811617806),(26,58034269075629479643316253),(33,11806208973589243486237),(37,14362820694),(38,117658348617751),(39,5132046387855317505098096957554844),(40,1139547611231649980),(42,37781108803955435071840278),(43,86742825904327642453377050),(63,12953460790),(70,16174669993),(72,1139547609620979900),(77,15705227370),(86,7464223873909382364845528995692578),(88,927837191354318991),(89,9335038907827223019674),(92,14508844018487257410486286),(94,195614173281016867888986054670),(95,9335133469124001595504),(97,716156463526002742),(100,60150553536432805996773516),(105,864778000343957537),(109,155186539079191546771280519075977541050402),(112,64079857652130375701569672),(113,8117414157133615882380),(114,1441249191900184608),(121,9003105598140916899991),(122,64987511238522682488291475),(123,123709823377553),(126,16242262243),(129,133055739748507),(131,1008911880251637793),(136,117657944973335),(137,7637672709877644050571),(138,2434136767347830231678982132613144),(140,1121529913448865973),(152,8707921672962785788108),(154,1026919683100868776),(159,139104932995279),(162,8855279414832968810608),(169,123615100178952994481725446),(170,1012654900665982928595003260938),(176,9335137998015013953709),(177,1058470170803470504),(178,864778000343892001),(179,1139544311086096562),(189,8265127720761850642528),(194,4462669911486872350414054800654482),(195,878304192523108507),(196,981886983818403975),(200,37782510941182860168790047),(201,1982578),(206,15100780697),(207,127557778612359),(211,7600900817820719300686),(216,932353986195079307),(219,626465367804920604102992543777),(233,19647221500728248306376718),(242,711654513232846881),(244,864776900026572833),(246,1008889889078911009),(247,1008911879848984609),(250,2031858),(252,15100797085),(257,38884462676264131148999594988861120526),(261,8855491084563197567006),(264,869298093518168209),(265,73148424815414103248486557),(268,12549799982),(271,492781045625923436016862688577876807376910),(272,309519165923793816569373777949),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,20771479611373918284407259527203119136),(278,2973983),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(285,1022612225890252600466699935773),(287,8117283551094550700171),(288,9150593972440189042721),(289,1026919682631073959),(291,968389380619354264),(292,9187564032778806075537),(293,1324087979945549830),(297,95668787273862),(298,105563720744993),(299,2398346975798534291481),(301,16241639479),(302,1139547611231699154),(319,10994520702001000833034),(320,60153936112347144619904715392758988847),(321,118210788909194),(322,14362001441),(324,1085496717980688557),(328,6862999541770848927915),(329,1053937981860438154),(330,1053944579064422538),(331,1053963273782313099),(333,8855491120847081283680),(335,2312459641490674747247342876098591),(336,75264524628598618926473392),(337,37782879876059936313393181),(338,309519165923766780676683456544),(341,1121523863450353816),(345,5111711971772808855189187672096916),(347,8634062628076712550547),(350,2398324453952106733582),(356,8412701702492075344014),(358,113812742480039),(359,9335174029561348718773),(366,1139544311153205436),(368,1008893182312103969),(373,309519165923766794971609792538),(375,66497856761726133561598091),(385,8634058098081557733406),(391,594269253716565678909459382412),(393,9335079442970366541992),(395,13356510121307851415599),(396,9039999091788108751027),(397,5801323809674264364125649811922976),(398,11289920813158069854226),(399,262473513392659557448776220682),(402,1094498968694907027),(403,102266662445202),(404,15385071005063971299375),(407,56221655267120906954227848),(408,27808651491859996669722653),(411,25942769225122153478127861994331950864809295323162),(413,86441110935733452277014553),(416,12765583798204147130397),(423,932325396946477086),(424,7870367244415686452791706793541649),(431,554663635604325655665584472097),(433,34712057819312087065511462699363766470859855093794),(434,37781330205429361757511722),(436,264946977058585738679398121486),(437,136352327991353),(439,8855419042361449373723),(449,66496823744058005826723980),(452,136352328261784),(453,1139543211641512124),(455,123709823328401),(456,118211393110159),(461,1008911880251703329),(462,19647073926784454924361742),(463,19647258389713345988214801),(464,8412584594056007590023),(469,15100797073),(470,66497856833787026402869393),(473,9298276025712023183453),(474,139104933011625),(475,827016490425324027076103684110),(477,95662813470735),(478,139104933011697),(480,851283145185796150),(489,1139544311153041589),(495,708174243850270131006313193504),(506,9335151504415446753448),(507,64985297241889629805297678),(512,1139544312226996437),(513,9335146994218279608473),(514,1121529912173936839),(516,9335174031209676415128),(527,1425454),(533,76473745663674068514472104),(534,9335174031760976093372),(537,1468220762355195910),(542,116010960453811),(547,139104933011691),(548,118211392954513),(551,9335156003616356540603),(554,1049431081818857606),(558,29319845736439718850330655),(559,14430101519),(560,99740549559798609098661898),(571,8265006138415116664865),(572,981897982156300426),(573,1053955576194228362),(574,1053962173263995018),(575,1053962173398212746),(578,14020088509750865256508),(579,2398346971400487747601),(580,8264852999535111446559),(586,136905574080711),(587,1080969473349263407),(595,27808651527870649867649038),(597,8892389114799929794740),(607,9298086840439994327101),(609,1080992560543703119),(610,10551947467966604615705),(620,981902380739747986),(621,1089990970819895442),(622,1089990970954113170),(624,5050921699085469258634026959601832),(625,195614173428586314130256011281),(626,104576031409769848825667615),(628,86446239720617418101612558),(632,39216931959250222094742197241428148360),(636,8043618172539877081231),(638,626470506330030860124707995828),(641,968389381894381715),(645,72543814246061062153666696),(646,16376316088),(648,1080977170870960158),(652,136905372328081),(655,136353267196001),(659,8892398125847945052354),(669,47524261795184000771277310318417797134),(670,9335115480016877224109),(681,1058470171138973835),(682,896344759624742151614636867626),(683,986395533261389980),(684,1026944424797077698),(687,136355549659233),(688,1139547611231649965),(690,14429659271),(691,133605361377430),(692,11621863147636018077725),(694,109416937314146673645944930),(695,132506721984657),(702,11843219540481889509390),(704,23757471843),(706,8634067138824709456076),(707,86446239720617418101612566),(708,7416298266895443984529),(709,6775032974304806882257801574604814),(710,37781330205429360616488985),(711,136902486646953),(712,64986551913254707258335368),(713,9298140911124588765262),(714,139104932995150),(717,16174997705),(719,118210990121095),(723,10551893412126692392977),(724,12322780866295170981919),(726,139104932995241),(733,1117024664621220021),(737,7121235930108675588232),(738,136904834940982),(740,113812742463655),(743,279798327561780294207553093649),(744,8670987641972487217325),(745,1062978719373934731),(749,1008911880251736097),(750,1094498968695095482),(751,8855364983772758269967),(757,3579078226246335963158),(760,34458075608697675058839570),(761,10551803340134145040398),(762,1135039063399415980),(763,9298240005718076661856),(764,13024518314303406080032),(765,1135039063399170220),(767,34155069282441135797829663),(770,74962403818113011261866104),(777,1135009371148263485),(778,4612203982417885093917),(780,940939013525403965817992208413),(781,9335151511563212128460),(784,7600743167640612642849),(785,9298167939323516395550),(791,123705595469969),(792,124258706907271),(793,1139544311152943261),(799,9298276039463033012434),(802,282280555275775397087943393298),(803,1135044011537342675),(804,1135043461982617780),(811,1765477032278016054),(814,8265123235304366096417),(816,123314123386405014953541657),(817,23879015370789649801011222),(831,14508844018487257410486289),(836,14351864145614343323654),(837,120410415939723),(838,14315123789751604543522),(839,14942159955973048975366),(840,8377647825138995449960361045000223),(841,15089887040847405711394),(842,1135020364117450849),(843,264948790484262719457119920175),(844,3514655),(845,3547451),(847,3318029),(850,3416349),(851,927828388281180175),(852,19647258443769185967489047),(853,71946493676246668789299004826024402958),(855,1531950),(857,1581102),(858,3547423),(859,14499591230488700059682),(862,14499591248083033849922),(863,10551893420373096783894),(864,990912328437547147),(865,3186983),(868,3350823),(870,1026919682631098536),(871,3350827),(873,554663635604321152065554440225),(875,16712081581),(876,3481903),(878,3547439),(879,3186995),(881,36272091640008663909163026),(882,1711491561848471612),(884,3121473),(885,3813551096499689358700880822673548),(887,16712081644),(888,8265006121920630620221),(891,309519165923766777377276010522),(892,1445717610041507888),(893,711649014735487006),(898,3547457),(899,3219811),(902,160949132097932087276167487502),(903,14430052502),(904,14942313105852063088706),(905,15052993570294320398402),(906,132504641462417),(910,66496823744058005491163275),(912,96718677764131256539545629),(914,3481935),(915,3514703),(917,7084234306634415071249),(918,66800715464475091397607563),(919,76171477315286115313942738),(920,1080944184179867760),(922,47153494035810483368894497),(923,12802603372845937917984),(924,27506087995559712257204238),(926,14430126287),(928,1116972981198831736),(931,3514721),(932,1053922586415644778),(934,26296350451642499535708185),(935,950357939344203914),(939,3383659),(940,279807093823562070999276314638),(941,15200409883151800991773),(943,76472970792327787375550618),(944,11585118278274758623261),(945,7932964730244871307328),(946,139104932823221),(947,1139543212648267957),(948,32342381650910976496230442),(951,1117015865776390177),(952,8855419025868774957083),(953,4612122915974116933661),(956,9003105606939157643476),(958,3416445),(959,995415378242396298),(960,37783396411922745173442592),(962,7932820613957418115208),(966,1630427866926506058),(967,711652314142883979),(975,564568970155996458881687863430),(977,16712081603),(979,510079659085119510680716787846),(984,684627416971264024),(997,1597526),(1002,75264524164654729448095776),(1006,11585118260681968443421),(1009,1094498419140649166),(1011,76473450488742895968469198),(1012,810742502202245148),(1015,1139543211641249949),(1019,133605831188693),(1037,10551893412126692425745),(1039,80273610948662),(1041,837749804301860922),(1042,864771402066083904),(1043,133605831123122),(1045,927821796849270862),(1048,981864992377716826),(1049,1008886590141939808),(1050,12987070831177367224352),(1051,1053962174002225356),(1056,8966135553199758000274),(1057,1135006073687965820),(1059,1418702609883824188),(1060,309517351944682983435171766286),(1063,66799645508284469707153544),(1065,53199119357155448965939336),(1067,133606502392010),(1068,1121529913650372809),(1069,130306826453197),(1070,76473745618638075261067458),(1072,4624914337871612715603280488677516),(1073,127558517186767),(1117,16309330130),(1124,5132066196407620016681475903127746),(1126,123617277192009961460531234),(1144,1080947480969355321),(1150,16644276252),(1160,1008905284121591904),(1184,133605361377478),(1185,1094502817254269082),(1186,1117024664017289336),(1187,3383583),(1188,2629919),(1190,13892935819),(1191,96718234826095207838384153),(1193,10551947470165694996502),(1194,1292568830941724704),(1195,118211393142919),(1196,8264979067335235330075),(1197,133606435258566),(1198,3383599),(1200,13893189647),(1201,3383611),(1202,711647913545834526),(1203,139104933011640),(1204,66497856833787026402918545),(1205,6235720156976579199116),(1206,1058466873409683663),(1207,14430101706),(1208,74962367014719950161510598),(1209,1080987066475610142),(1210,118211393167499),(1212,13892804747),(1213,6973648470568407777420),(1214,1121530463943221474),(1215,11806425149669892284448),(1216,8855419025868775497821),(1218,113812742332561),(1220,10551947470165694996494),(1221,86441775180659589822799886),(1222,9298276039463032791218),(1223,2031703),(1225,2031830),(1226,11142315338119512449038),(1227,1139539913039519931),(1228,8965991420966902775942),(1229,282280554095039643588122443794),(1230,981886983952621703),(1231,102266997989522),(1234,10551974489564368805902),(1235,118211795427475),(1236,19647258443765338347929626),(1237,139104396075240),(1238,1139547611231568050),(1239,19647258394216945615552526),(1240,37783211944482009621430304),(1243,3383643),(1245,29319845736440270149992480),(1247,3416379),(1248,2580767),(1249,1134987379708313724),(1250,9335079445721964413122),(1252,19647110820272602746191886),(1254,14765744323),(1256,16644685902),(1259,14362869824),(1260,14362591262),(1261,66498483964537087903039633),(1262,16913186940),(1263,9335079443522806939842),(1264,9298167906338033598497),(1265,136354475982944),(1267,16644292638),(1268,10670784566),(1269,837768498281513018),(1270,14430003350),(1271,16644571200),(1273,16644833376),(1274,1139547611231699122),(1275,133606502391978),(1276,19647258394225192422604814),(1277,3383631),(1278,3416411),(1279,76473487341701395453239490),(1280,14430101646),(1281,139104933011688),(1284,139104395829424),(1290,19647110820264355939139598),(1291,76472675437228434505547921),(1292,14508844000472858901004302),(1293,2170465435547780508135207559380998),(1294,133605092483219),(1295,139104932995265),(1296,3481969),(1297,1135030266030686301),(1298,129206173802669),(1299,13892698247),(1301,16174678125),(1302,118211392684167),(1303,118211392954503),(1304,986406530189934742),(1305,7084382987553988771984),(1307,37783211921949166198521888),(1309,905332389169143944),(1310,39216688545571643131650155491791970444),(1311,1135030266232520905),(1312,113809588076679),(1313,1855518784631537696),(1314,1445688469694595098),(1316,66196547657538609962229900),(1317,55617266144289887205113992),(1318,4612172457219889520669),(1320,11142315338119445266446),(1321,19647258394225192691040270),(1323,76472675473257231524511897),(1325,9150639005139001606187),(1328,129207784136843),(1329,1597614),(1330,129207784038539),(1333,1094495670428459155),(1334,3481963),(1335,32644945066126123295170586),(1336,139104060407989),(1337,11585073225236054728730),(1339,3416427),(1341,16175169737),(1342,14698438810),(1343,16980386011),(1344,123315045737123898500702274),(1345,1080943079768596527),(1346,14020088508102268911676),(1348,118211393167510),(1349,136905507086549),(1350,1094495120404332698),(1351,118211393175694),(1352,8412728729038447247554),(1353,7084252354570109820987),(1355,9298276039463032750258),(1356,120410617782426),(1358,9298280542513911333085),(1359,16174620817),(1360,15100797079),(1362,1080987068757311552),(1363,58337054090517623562469515),(1364,118211594018951),(1365,104576695564619044209549341),(1366,15680295474736128606282),(1369,1139544310817661106),(1370,1053944571010342955),(1371,27808651491856696322809878),(1372,309504657042854804172140847118),(1373,123709823656081),(1374,1292566082363932698),(1376,11806479192865420607517),(1377,73752592532275843088703636),(1378,132506990420137),(1379,13356005721448725102666),(1381,16712081584),(1382,12986944727638752886807),(1384,10551803340134145040406),(1385,60452784991338113027678348),(1386,118211594543254),(1387,12765709902292852490266),(1389,900821639964467334),(1390,1139539913509396685),(1392,5903665248452677296264),(1393,5903674262249203130504),(1394,55616491349509745386070151),(1396,1032515441575152628765896966170),(1398,15100747921),(1400,15906644173),(1401,9003002017000365203609),(1402,4612122915974116999197),(1404,14430126215),(1405,13893189767),(1406,15101296673),(1407,8670987639222433071242),(1408,136904768766139),(1409,1139547611231781084),(1410,15101288653),(1412,4612208486017445355549),(1413,517249969341432039186687935647780430217282),(1414,16711958697),(1415,94904624852840169098043423),(1417,16712106225),(1423,986403780672577675),(1425,1139544312227045589),(1426,15101173963),(1427,14430101639),(1428,27808651527870649867649046),(1429,129203219914782),(1432,1292568831210225696),(1433,1139544860908806301),(1434,9298240006267967611082),(1435,9298253519816232632522),(1437,1445724207648178236),(1438,626472924218563573681246240962),(1439,14429634643),(1441,136905372827824),(1442,544757697290793403921059741836),(1445,1062978719844114637),(1446,29319808829428677921341469),(1447,118211594150041),(1448,9335079443521531822237),(1450,8597011493599558443158),(1451,136905506594969),(1452,11806353092076122865689),(1453,1089990971021230278),(1454,133055538454729),(1455,132506319511753),(1456,136904366022857),(1458,1139544311555875029),(1460,118210788843673),(1461,127557778874534),(1462,1139544311555596466),(1463,8412584596254762442891),(1466,76472970801338835457859778),(1467,8855491110951476633678),(1468,15168250022),(1470,1135043461982617789),(1471,73450951463258936370118850),(1472,14429634695),(1473,1139544311555645621),(1474,123709823656093),(1475,777500098112323837167787278395),(1477,138554640253129),(1478,129206508986507),(1479,120960977158219),(1480,68916926165314924583600285),(1481,8412710713539151020189),(1483,14429708423),(1484,139104932995307),(1485,127558516850856),(1486,1139544862318362829),(1487,932356186828841099),(1489,1085496717980852429),(1491,136904365957321),(1492,1139539913106604205),(1493,136904768495769),(1494,11806479192865622130720),(1495,1094495670428213395),(1496,11806479192865622065184),(1497,9187523508080150651054),(1498,4564002723181297032928555589623839),(1506,16644915306),(1507,8412701696994047139994),(1509,1121529913650512046),(1510,129207784562827),(1511,73450582456301171074187318),(1512,13893189833),(1513,75264524164654729448087584),(1514,95668787273871),(1515,124259244040366),(1517,10551929453568162258958),(1518,282280554205729115229634494482),(1519,1121529913046376658),(1520,1121529913046393045),(1521,1135039612953886923),(1522,76171182131329593450250374),(1523,1121529914053189806),(1524,9335174030106943537182),(1526,8966171580347039973577),(1527,103916332540050),(1530,7084252339176946802713),(1531,14430101651),(1532,118211392790675),(1533,16711491737),(1534,98967590600758),(1535,5903674262249538740366),(1536,15100780689),(1537,1094492920844198035),(1538,27808651491857247890653210),(1539,1094495120404373705),(1542,9150666048726998777990),(1545,1117005965339402257),(1546,8707921672960638042284),(1547,79172421296182),(1548,16644694215),(1549,8966180598540001484974),(1550,716158662817660982),(1551,9335174003716784775222),(1552,79172421148726),(1553,113259362263094),(1554,131947905335313),(1555,131956429406262),(1557,79171347406902),(1558,716150963417391158),(1559,8855401009271242760281),(1560,113257281404945),(1561,9150301215920327696438),(1563,133606435012778),(1565,131955220553782),(1566,131951059804214),(1567,981843547941068854),(1569,1080977172749623354),(1570,11806479192865420779552),(1572,117269494144196338226946082),(1573,37781330205425513064038426),(1574,8412728729037172129949),(1575,1026944423521960093),(1576,136905573728425),(1578,120957017260086),(1579,7637596123391385321518),(1580,11744493598),(1581,120960977551507),(1583,869293696008462390),(1584,7342524800849396482188),(1585,869298643206905910),(1586,8596975459854200217740),(1587,139102986313901),(1588,932325396946477110),(1591,869296444452053046),(1594,1008893188419747873),(1595,1116991675178483832),(1596,76472970792326687394119834),(1598,67707778714526292569571424),(1599,873796744135131270),(1600,1094498968695120058),(1601,1094498968359354514),(1602,131956429406352),(1603,1094498968963571890),(1604,1094498968963571893),(1606,8966135553749580988562),(1607,124258102919302),(1610,124259244040358),(1612,1017931727178678406),(1614,19647258394225192691089440),(1615,136905573605529),(1616,127557778923686),(1617,136905372745894),(1620,129207784546474),(1621,837748703112060986),(1623,1080977173152276544),(1624,1080987069697228864),(1626,1008893737302892598),(1630,1017931177355690118),(1632,1080987069696950302),(1633,12987070831177165439005),(1635,71032804635587153011163306),(1636,14631485530),(1637,927828392241012766),(1638,1080977170870575134),(1642,225322920576877649162462814225),(1643,12765628834200420999194),(1644,8855094756801476567119),(1645,927843785403801658),(1646,1080950778497720350),(1647,810742502202261534),(1648,711647913545687070),(1652,13355924648408021327914),(1653,133606434980006),(1654,133606435258534),(1655,995415378779332754),(1656,7416311777694326096007),(1659,1139539913509134509),(1660,626468692683038006252437831874),(1661,927827292729384988),(1662,1080983771161567322),(1663,869295894763380881),(1667,8634062630277010899082),(1668,711654509138894875),(1670,1044931877083406390),(1672,1117005966950203489),(1674,1139547611231781052),(1675,927825095786635288),(1680,136905507086517),(1683,968389379210018962),(1684,15101075609),(1685,990912328102027403),(1686,1843233),(1687,129207314800775),(1688,133605831221461),(1690,7416460396482029322385),(1691,15101075601),(1696,136905372795049),(1698,990912328639144093),(1699,13355929156955920621615),(1701,132503836164269),(1703,7121294485151041167390),(1705,1121529913650045097),(1706,74962256311732560085754027),(1708,9187347845151808798750),(1709,129203220398110),(1710,136905372336297),(1711,139104395591853),(1712,896308694488260742),(1713,37783211917454912755327005),(1715,128103306305670),(1718,32342344752912628957028366),(1719,124806650757288),(1721,9150566931049000927325),(1722,1099011914909573335),(1723,133605361377415),(1724,990912328102273181),(1725,1058466323049701515),(1726,9298240006267967250602),(1727,5829869268256850755614),(1729,16174817449),(1730,86869069873182),(1731,16711688361),(1732,9187577554575019221164),(1733,136905372745902),(1735,810742502202212376),(1738,927840490828922958),(1739,1026919682966642856),(1740,76473450448206100000424112),(1742,981870484633411611),(1744,1121528813534429352),(1746,139104664527073),(1748,1089996466230231208),(1749,963853886832238615),(1751,1008893188151312417),(1752,240187872860692005465337618449),(1754,106115288629401),(1756,7933045814281496510598),(1757,11806425149670160719904),(1758,11806208974138932191257),(1760,23878056036510077672480790),(1761,41875225666782005104206695762565955729),(1762,2398328957001978265617),(1764,15100797081),(1765,2040037),(1770,1067448230181216398),(1772,16712081592),(1773,6862891410292029530143),(1774,56825306493165181198278795),(1776,13892722823),(1779,1058466873409659027),(1781,8892353066758370107560),(1782,7708172341677700124820318760296474),(1784,1116991675178483767),(1785,869293696008462448),(1786,16644784218),(1787,9335174025712588300477),(1788,136905506693301),(1789,16174882992),(1791,9335169500120178032760),(1792,73450656238788712510881960),(1793,6369300612288459074867893543829551),(1794,8855491099955487432747),(1795,16913465468),(1797,10551974491763392094230),(1798,15771877406),(1800,16644522042),(1801,8855148809893817745441),(1802,8670956114573656211590),(1803,8855301930079440609313),(1805,711652310518341665),(1806,16644964464),(1807,981883686357368922),(1811,8892384605702006104240),(1812,9298275991627162722397),(1813,9298086840441269624910),(1816,8265069192108837552161),(1818,9298240005716868702286),(1819,7464550728467797728579036809797680),(1820,940910601039015841510602686524),(1821,72846414689910834006073489),(1822,8043649714780571410522),(1828,14430101654),(1829,1058470170803527819),(1830,66498041368780108440174737),(1831,564558995374124356240726499467),(1833,1053955570086527073),(1835,7121222423158084190348),(1836,581900130890490747562029564038),(1838,76171182140358783877128334),(1839,9150512881256066572303),(1842,8043618171438351753274),(1844,9297870667660967288857),(1846,67706967192906584519057504),(1850,15101075613),(1851,1094495670428688586),(1852,9298276039463033086162),(1854,114852565058373786924490781),(1858,55616380669045303061651592),(1859,8080642289268698595479),(1860,56825306493165181198278796),(1862,1139531116342124698),(1863,58034269170230913495998497),(1864,7416311777693990502540),(1865,120410416210059),(1868,614091710621479301175191879814),(1870,1302574),(1871,7084401006901038776476),(1872,133605830647955),(1874,856725236946700783730016108570),(1877,1761475),(1878,990912328303599755),(1879,968387732358381702),(1881,13355924648406880313391),(1882,8966144560948835942604),(1883,75264192123261402676166688),(1884,777497073694557694128294322202),(1887,16309051578),(1888,1414215499172503602),(1890,76473450479738995181469900),(1893,684626315781464088),(1894,14429577351),(1898,12765561280206010277919),(1902,37782879758955350617096239),(1911,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9445481e70f41 0x18e44be41e983d2 0xdc0fd81488c77 0x19f631d81628cef) (w 0x3be07880ef1359 0x3ada34eca810ae1 0xdcc40b46a38762 0x113419b43738f5e)) (q (w 0x2be46bf8504866f 0x2d441c5842e889b 0x1ae601b88528717 0x200c54883910005) (w 0x10945f64391901e 0xe465008e0d0722 0xc2a185411d69 0xe464ec880f0722))) (q (q (w 0xd1e0a683470291 0x22340ac8d090fb1 0x19424c46bb9b3a 0x173e0ee85ce8d8b) (w 0x1b2e43381dd0f21 0x3aba368c64d11ad 0x2c9c4b784a500ca 0xfe419b85708dcf)) (q (w 0x1a9437e874307f6 0x1c261d786ad128e 0x1ea2385ca8d0005 0x14f238cc7f103ee) (w 0xd14215453d8bd2 0x1444b383b51b96 0x1cce2c18ea08e37 0x1ba3a9c1dd073d)))) (q (q (q (w 0x1324282406f8916 0x10e41418b788917 0x36e441347558b06 0xe2a211c4c90846) (w 0x157416e476d8b36 0x1fc449f876d05bb 0x24a446b83af0762 0xa2aec8b50752)) (q (w 0xfac6474775906e 0x1e266c18dea8eef 0xe5a3cec1e30fc9 0x158438d47a1908e) (w 0x17845a58ec48e37 0x115613884548fa7 0x1caa365c6cb0ff5 0x1e1a395c795033a))) (q (q (w 0x1cac0ec81dd033a 0x3012395c165020e 0x4940e5479588b6 0xd2c0d747db8132) (w 0x4160078071020a 0x1aaa3f0c1690a45 0x29023f9c2e3010e 0x18d421647f98056)) (q (w 0x201e2328afe885b 0x1f415c8493035d 0x203e27781488573 0x119c039894d00d9) (w 0x2eb2039c09712f2 0x37dc6c44815948a 0x192c08683749043 0x1adc4cd868f0dda))))) (q (q (q (q (w 0xdd606c832d045e 0x21fc33985d71685 0x1a2434683510672 0x21a440e88750762) (w 0xce617482ed05b2 0x45c1a8ca010095 0x1bf43bd83398672 0x224042896310da)) (q (w 0xdd455c83950102 0x21d41d8838d04fa 0xba41768869103a 0x20c04283388d13) (w 0x206c0dd886d0102 0x258c34c86fd0ef6 0xe3434483970dea 0x194408f43398762))) (q (q (w 0xdc437086a1063a 0xcb41ba868f000a 0x6ec1ca808501b2 0x9f413b894712c6) (w 0xce41fd8c4b0dfa 0x21a440e88750762 0xbd417c8bfc800b 0xccc33985d70c0e)) (q (w 0x263c18e85ab0656 0x1b8a08fc3510ca2 0x139c17886010cb6 0x176454286730c2e) (w 0x1a3c370811f10f6 0x204041808501b2 0x206c0dd839510da 0x251c4b1877d1442)))) (q (q (q (w 0xe3437e86ff0e02 0x20741d8839f083e 0x1443d408390d2 0x20c5d883f905e2) (w 0x2b2c0fa40058762 0x2aa416b40838c22 0x134414b881f04a2 0x16fc299852310e2)) (q (w 0x264c32f86730cea 0x34406f8acb10fe 0x1b7c0418193063a 0xbb4178868d10f6) (w 0x9cc13b832d05b2 0xe5c1ca8bb107f2 0x26fc4fe877d0dfa 0x140dc86ad128e))) (q (q (w 0x107c2de8875103a 0x6e2002c3b1073e 0xec400280570d52 0x4b40958740800b) (w 0x13441f68c828107 0x253c2ae8e1c810b 0x64c32a802f07f2 0x36632788b50ca6)) (q (w 0x37e0f8857b13e5 0x171c3ae870501b2 0x107c52d88b506d6 0x226c0e083ef07d2) (w 0x24c4042857f07da 0x5f4298845908ea 0x49c09580830f9a 0x195401784d10ace)))))) (q (q (q (q (q (w 0x20e32786530326 0x15da042c1cd01bd 0x19540178e490006 0x72a06fc6530326) (w 0x1d0208fc16d012a 0x47c3ed82d7943a 0x2e5c3a042f1824e 0xbc4195c16b063b)) (q (w 0x1fc40f987a9023e 0x20c06f89f303d6 0x22d404287cd024e 0xbc0e6864f07d2) (w 0x21632981930caa 0xb5a178c09f1401 0xbc3278099012a 0xb5e32981930caa))) (q (q (w 0x226c4988a5b0f29 0x160c5308740865b 0x14dc1d7832d0e66 0x194c0c988fd0312) (w 0x544327889b1bea 0x62408f832a8313 0xbc447682d70396 0xfa445a83ef07da)) (q (w 0x49c06f89f30c9e 0x6260418655005e 0xbc0e38a011825 0xb5e32787a90caa) (w 0x160c532802d0e81 0x12f43b68e1c8657 0x381c1d483af0fe2 0x24c452d8edd14a6)))) (q (q (q (w 0x24a446b8655005e 0x107c171864f1136 0x2f5c01680ae865b 0x204196858314ca) (w 0x6243d482d70396 0xfb404180df13e6 0x193c1f488b507de 0x194c0c9848b010a)) (q (w 0x2be32a802f024e 0x7ec5008d1113e5 0xbc05781c303fa 0x3442057c64f0caa) (w 0x47c18e40df8c9e 0x13541a087f10e32 0xfb444d85050982 0xd6414040b7816e))) (q (q (w 0x62676e82bf1c0e 0x26dc6fa80b701bd 0x2141b580d90dfa 0x226c1f483ef083e) (w 0x193c05787cd07da 0x64c32a802f0106 0x3dc3d440b78ca6 0x24c452d818905c6)) (q (w 0x257445a80831bea 0x36437e875712c6 0xfbc20f808506d6 0x1f341f6889b07d2) (w 0x331a06fc64f015e 0xb04122827316f2 0x1ea472f82e31392 0x37c2c18c8101ee))))) (q (q (q (q (w 0x23b400180b713e6 0x64c32a802f1402 0x20c49488d70ca6 0x36437e895d116a) (w 0xfbc20f808506d6 0x1f341f6889b07d2 0x320a05bc64f015e 0x2a3a06fcc8f09fe)) (q (w 0x33a42e388ed08b2 0x15fc2c1893114b6 0x2dc096812b01be 0x194c0c98655005e) (w 0x1bf43ab80831bea 0x107c042836b01b2 0xfb444d83e907de 0x20e32780af0f9a))) (q (q (w 0xd6470e855d0725 0x296c4ca82c505ca 0x64c32a802f1262 0x22d420f889b0ca6) (w 0x287419540b78c9e 0x258c0418081016e 0xdac06c86fd12ba 0x107c04280af0f9a)) (q (w 0xfb41f783e91136 0x194c0c98655005e 0x193c40b80838c9e 0x2be2b98c84810b) (w 0x2a6458986371d69 0x22ec2688567038a 0x2d3c15540b789a2 0x348458987890c3a)))) (q (q (q (w 0x3666ec82670b56 0x16746c582f50485 0x34846ec826701b2 0x20c5658dcb0b56) (w 0x194c0c98655005e 0x90c6b78ca281b3 0xbd418083f08313 0x34846e582670312)) (q (w 0x194c0c98acb1bb2 0x10ba0e1c0d9071a 0x29c45ce860316d6 0xc4c63b8ab30c7a) (w 0x24a446b82f90596 0xf4c63b41c598ce 0x319c0e283f1060e 0x1b542eb832883fb))) (q (q (w 0x21c31e89950d06 0x37fc20f87a918ee 0xf9c18583070602 0x2dd43ba424585b2) (w 0xa0624986030b42 0x23f46fa823b0df9 0xea41ed89df07f6 0x18f4140868314f6)) (q (w 0xbd4165872b18ee 0x22d41f882fd05f2 0xbc0fe8533048a 0x36440b838d0caa) (w 0x15fc16c892911ae 0x194c0c985831262 0x2e42122c64f0386 0x250454c852d0872))))))) (q (q (q (q (q (q (w 0x5a43f88df509a2 0x774002815102ae 0xbf417d87a9116a 0x36440b8655005e) (w 0x160c498892911ae 0x381c32786530326 0x37d2002c1c3048a 0x2e4c140c9f31b62)) (q (w 0x24a446b8b8b189a 0x265436a89bf1c06 0x193c4988817010e 0xafe1c680d90386) (w 0xafc5c28e770501 0x29dc70185c708b2 0x21c4ca86d5137e 0x3b744f7830b0f52))) (q (q (w 0x381c002841f14b6 0x15fc2c18931048a 0x194c0c98655005e 0x193c0e18817071a) (w 0x27ca002c2d901b2 0x21e0e681df0af2 0x296c6548c81085d 0x2d7c49488d704e6)) (q (w 0x33546448df4848b 0xc043d48c77010e 0xd944f7830b060e 0xbc0fe8e07048a) (w 0xe3432981930caa 0x36432781c3102e 0x7f620f800505b2 0x91626889df1cf1)))) (q (q (q (w 0x7f41228bd70005 0x24a446b86530326 0x145af864f0386 0x32520fec655005e) (w 0x381a122c43f059a 0x206c0e280570762 0x5a412288ed0006 0x22d464481dd1bea)) (q (w 0xbd417d87a918ee 0x140fe82fd05f2 0x194c0c98655005e 0x36432781c3102e) (w 0x15e1d88056800b 0x254c1ad83571029 0x22d40e2c3b100ae 0x205c6fa816907ce))) (q (q (w 0x70c70380d90c9e 0x15e41f3824083fb 0x3662122c64f039a 0x64c12281fd16ca) (w 0x1449488d70ca6 0x70c32a802f16be 0x37fa0fec0d90c9e 0x10bc2f68687158a)) (q (w 0x24a446b8b6507e2 0x2fbc313428196be 0x83c4f942bf96fa 0x73425383b31ae6) (w 0xb067038df50c9e 0xb04205899f1319 0x18fc26084d5057e 0x64c32a802f1902))))) (q (q (q (q (w 0x5a4002838d0ca6 0x205c20f80931bea 0x70c32788ed01b2 0x90402b898a857f) (w 0x22d440b816913e6 0x1ea43e6838f0c9e 0x22d41d8875304ae 0x24c1408e07057e)) (q (w 0xbc47681fd083e 0xe3432981930caa 0x70c40b8df502d2 0x28b20fec0d90c9e) (w 0x172464a8c9917aa 0x10fc4318c950b5e 0x7f632a802f03fa 0x13446468ea10a59))) (q (q (w 0x64c32a802f03fa 0x18220fec38d0ca6 0x14242c2859710b6 0x14b42c180e917f2) (w 0x216c305428189a2 0x111428487f90b0a 0x134414b82810e82 0x160c3278655005e)) (q (w 0x389a140c6530326 0xa0432981930b06 0xbc0e1800503fa 0x1430642bf8caa) (w 0x6fc12283ba8583 0xa046fa816912a6 0x70c40b800503fa 0x15b2166c0d90c9e)))) (q (q (q (w 0x1ab453b82d79456 0x165c2848109059a 0xbc15f88ed0582 0x64c2c1857f0caa) (w 0x7f4140864f0ca6 0x1a5a15fc1c3000a 0x360c47686050a6a 0x107c4f982411c76)) (q (w 0x21c12285790f52 0x24c42bf8817039a 0xa046fa864f0b06 0x13040e180d9000a) (w 0xafc30e8655005e 0x21e0fe86530326 0x139439d8a6d05ad 0x24c42bf88170936))) (q (q (w 0xa046fa864f0b06 0x70c06c800503fa 0x194c0c982bf0982 0x11640408738848b) (w 0x23b421f84a1094a 0xafc2608087048a 0xbc0fe82811bea 0x70c06c88170caa)) (q (w 0x1b9a043c0050c9e 0x7f600180d9887e 0x25042ee85970c19 0x7f42688005071a) (w 0x193c0e188d7010e 0x194c0c98655005e 0x14140798668800b 0x10bc043c4c90c6e)))))) (q (q (q (q (q (w 0x9162db8d408387 0x97431384d517dd 0x8ec3ad42818c6a 0x4ac56a423b83d6) (w 0x29c051822909aa 0x5f411442bf9402 0x159c54c812d0256 0x7dc08f42c189a2)) (q (w 0x2ae0558a00859b 0x1402140c28100a1 0x3cc33542d7892a 0xf441ea801481e7) (w 0x10bc2028500860f 0x14042cb85dc8627 0x165c0758508863b 0xc92194c6250c52))) (q (q (w 0xc76280831d0b2e 0x53a100c2011955 0x27042f9432b8346 0x75c2d3432d8fba) (w 0xce624b89948667 0xd063e6864f0f69 0x3921a8cc010f0d 0x175c39f860b0e0a)) (q (w 0x14e4526815f0a42 0x25d43d840e58762 0x25040fe43759806 0x2d6c0138a90871f) (w 0x15cc28084eb071e 0x2a7432587cc804f 0x10e454881fd0326 0x1eec3e28573004e)))) (q (q (q (w 0x15cc2a281fc804f 0xc5938374871f 0x9c2b989c50a8a 0x9a1bac7bb0f8a) (w 0x1f144ff439394fe 0xdd41c980270f76 0x250c64c87e2804f 0xdd60038bcb0b06)) (q (w 0xe4e38d885d1405 0xdd43e38edd0f9e 0x2140c987b305ca 0x1eec3e2865307de) (w 0x6d43dc80270f92 0xdd63da83ed0f6e 0x15dc2048edd0f9d 0x2a3c61b80030f8e))) (q (q (w 0xfbc3d982e5010a 0x1a403386530326 0x1ee43da837502fa 0x1f241f687b7036a) (w 0x28c68b4375804e 0x9c3e48375012a 0x2e5c50e87b086eb 0xdd43da86530326)) (q (w 0x64c32987b486eb 0x34c0ee83508767 0x7761ba87af0f72 0x1a8c2d88a9103f9) (w 0xe4c3e785730a66 0x1edc3dc87bb0f8a 0x7761a083b303ba 0x251c37e8dbb0d5d))))) (q (q (q (q (w 0x151c08480d30372 0x1ee401387c90ace 0x7f40ee83750f5e 0x96c3da43418f76) (w 0xd061a0835186ea 0x1ef41d9c6630d5d 0x10c421a810908b2 0x25042b38a91151a)) (q (w 0x1eb406981590f82 0xdd43d787bb0f8a 0x7f20acc15103ba 0xd440ac81dd8a8e) (w 0x1eb20acc7bb0682 0x1ee40ac83bf03ba 0x1eb410987bb0f9e 0x1f143e78159077e))) (q (q (w 0x27120acc7b90f76 0x15143e287bb16ba 0x255c09741dd82b2 0xc21a8c031512) (w 0x5644e2854503ba 0x15cc1ba87bb0f8a 0x15ec10b8eca82b3 0x56401387c90f7a)) (q (w 0x9c3dd80d8804f 0x77632787cc804f 0x1f2210bcceb0325 0x41411f43418c42) (w 0x1ed40028340820b 0x386c1f983ed08ee 0x64a1a0c49b0f86 0x194c0c94351885a)))) (q (q (q (w 0x28043df43758006 0xeee04f87b50caa 0xf4e252807b18c1 0xfce21784351309) (w 0x386c1a083bb0f79 0x3ad20f6c7c303da 0x349a1a0c54f0a96 0x13443e28341175e)) (q (w 0x64a12dc7b504b6 0x96c24443bb990e 0x7b43dc83e90f5e 0x1e44044886c84b7) (w 0x1ea40ef89188113 0x9e44324405902e 0x102601786550136 0x14b2013c10f004d))) (q (q (w 0x46407e442d8a8a 0x64a23bc5ab1b16 0x75c33f44958c56 0xfa43fd42e785ce) (w 0x129e5bf8192892f 0x2c0a272c9ad0325 0x9c6d545238006 0x153e328802e804f)) (q (w 0x157636b8d210311 0x1ee22b6c57b0bb5 0xd641cc458583da 0x169e4fb81928b3b) (w 0x64a2dbc5830c75 0xc840c944d189a2 0xc8e19181928643 0x64a2dfc6390325)))))))) (q (q (q (q (q (q (q (w 0x18940c945c98c4e 0x180e31481928c03 0x64a2c1c5830325 0x184407e46059332) (w 0x181e30f819281fb 0x136a304c61d0325 0x18d40c944db8c22 0x132626481928c3b)) (q (w 0x64a266c4cd0325 0x184426e44cf899e 0x135e26b819289bb 0x64a26ac4d50325) (w 0x2a340c9461f8c6e 0x189659181928c43 0x64a313c72f0325 0x2d940c946299516))) (q (q (w 0x18d64ad81928c57 0x64a201c4030325 0x209c0c946378fee 0x100620081928c73) (w 0x64a31ecbe10325 0x2f9c0c9463f90b2 0x197e42b81928cb7 0x64a335c61116b9)) (q (w 0x2e1c0c946839282 0x1a363bc81928d13 0x64a34bc9710325 0x301c0c946a19806) (w 0x1aa65d781928d47 0x64a35bcc8d0325 0x25f40c946df9912 0x1b8e59b81928dc3)))) (q (q (q (w 0x40a376cbcf0325 0x34c40c941038c22 0x1c064fa81928deb 0x64a38cca970325) (w 0x35d40c9472b9aee 0x1cce68a81928e5f 0x64a39ccb6d0325 0x250c0c947419906)) (q (w 0x159e2b381928ea7 0x64a3adcb830325 0x259c0c9405180a2 0x1dd660d81928edb) (w 0x64a3bcc8410325 0x111c0c9478795d2 0x1e5661b8192888f 0x64a3d6ca6b0325))) (q (q (w 0x18446d447b19aa6 0x1ee655981928f67 0x7d23dfce990325 0xc0c941f58c22) (w 0x17762ee81928007 0x64a3e2ce770325 0x3ad40c947e39a42 0x205675f81928fef)) (q (w 0x191a413ca1d0325 0x38040c946478c22 0x13862708192905b 0x64a12ec25d0325) (w 0x37e40c9482f9406 0x20ee6768192906f 0x64a08cc1190325 0xef40c943198632))))) (q (q (q (q (w 0x59e0b38192877b 0x64a41ecbdf0325 0x15840c943918722 0x3be07781928ac3) (w 0x64a215c42b0325 0x18cc0c9470b8e16 0x18ee31d81928c67 0x64a1dac3b50325)) (q (w 0x19f40c94325864a 0x7f60fe81928cfb 0x64a140c2810325 0x8ec0c942dd85ba) (w 0x1d563aa81928477 0x64a420c6111539 0xafc0c943298652 0x2de05b8192857f))) (q (q (w 0x64a189c3130325 0x3cc0c940df81be 0x1c6e38d819281e7 0x64a043c0870325) (w 0x122c0c944238846 0xb0616081928917 0x84a18ec31d0325 0xe3c0c942138c22)) (q (w 0xe4e1c98192871f 0x64a0e1c1c30325 0x148c0c943418682 0x15762ae81928a47) (w 0x64a308cb570325 0x134468341938b6e 0xee46f683968b6f 0x1d821cbc15f0a72)))) (q (q (q (w 0x62c0d745698ad2 0x7c40f6418b81c6 0x1d86329887a83db 0x20463f581d51021) (w 0xeb61ec83ad18dd 0x211e3fd83e910cd 0x219a012c2d90049 0xbec6c5484d80fe)) (q (w 0xb545eb42fb9596 0x125a428ca01192a 0x2bb43c8485583aa 0x216603f840a90af) (w 0xf40a781a10b85 0x1fec0ea87d718c6 0x7341c0840b07d2 0x76c0f8884690bb))) (q (q (w 0x78c0e7884690bf 0x217c439855b0fae 0x215c43941cf8f6a 0x79e0f581e703c7) (w 0x125c0ea81d103c5 0x73c0f1c1e710ce 0x77c0f9884683cf 0x79c3eb855b10e6)) (q (w 0x162407c881e908f 0x2b8c061411f823e 0x21dc5a8803f023e 0x6642c4411f90d6) (w 0x2d4408f87db024a 0x30a08fc87710d6 0x215e0e580c700e2 0x317c431c0790b85)))))) (q (q (q (q (q (w 0xf6442c837718de 0xfc08f82e110ce 0x2d442ad88470f22 0x21dc0e781e70fae) (w 0x218a08fc1cd10d6 0xeb46378c5f0286 0x219c1ec885906ee 0x2bb408f81cd05c2)) (q (w 0x6540618676839f 0x31c42b8071183a 0x99c1378d0c83cf 0x285c52b8e8517fa) (w 0x21b40618c1d103e 0x79c04f80950132 0x2ff20f3caed10e6 0xf460e8a1714ae))) (q (q (w 0x7340e781e7006e 0x78c3eb41cf823e 0x3dc43941cf839e 0x47c1f4886703e2) (w 0x31520f1c1cf0f6a 0x1ed40f187fb03b6 0x73e08f81cd039e 0x7343fd81df18a9)) (q (w 0xfa40e78791023e 0x219c0f98c5483c7 0x1e4408f81cd03c6 0x2154439411f839e) (w 0x73e0e6857b0fae 0x21ca0f1cc5f019d 0x73c43381eb1a5a 0xcac2ba41cf8fae)))) (q (q (q (w 0x30c170884c83cf 0x219a137c1cd028e 0x65462f885705c2 0x1c40f3826f01fe) (w 0x73c0e680c7019a 0x219c3ed82e084df 0x65407c840b103e 0x73c03881cd0342)) (q (w 0x25404c881e8657 0x3a4015881e8133 0x7340a743ad80c2 0x211e31782e08cef) (w 0x21360e78c5f10ce 0x73406781e70655 0x21320f3c677039e 0x2640f381cf01fe))) (q (q (w 0x73c137867701f2 0x6543ed881e83cf 0x734061814901f2 0x219c42381cf00e2) (w 0x79c0e7807918de 0x9be15683e0832b 0x318c06283ad0351 0x7341bb837d18be)) (q (w 0xb82195c13d039e 0x73406183ad8af6 0x79c0ca832b10ce 0x19dc04a83ac8cef) (w 0x6541958867039a 0x6540e680c703ce 0x7340ca80c683cf 0xcac04c83ac8657))))) (q (q (q (q (w 0x7340f3814901f2 0x78c433432b839e 0x6540f383470656 0x18c15c4195839a) (w 0x40407c842f103e 0x73443588770352 0x3e40a541e3839e 0xe1c17080990242)) (q (w 0x8f40f18c6310ce 0x52a0f1c1cf039a 0x219c17080990242 0x3fc744834507a2) (w 0x73c0e681e317fa 0x3c4282899283c7 0x78c030881f01d2 0x30401e8037007e))) (q (q (w 0x1d620f1c1950176 0x21e443d85d908b6 0x79e15a8a250c16 0x79c5fe837b0295) (w 0x6ac5c9877f10e2 0x21144f4886d1d12 0x27c60e812101f2 0xb8404c809d012a)) (q (w 0x21cc0f1885d10ce 0x22040e6886b10ee 0xdc01f81cf023e 0x2ec0608081007a) (w 0x2660e7862f032a 0x2ff204ec62f039d 0x2fbc301834d12f6 0x1c45c98cef0ca2)))) (q (q (q (w 0x30c090802f047e 0x30740e5813b024e 0x318c1e0886705c2 0x73c0e6886b10ee) (w 0x65401e8037007e 0x30a05dc09d0132 0x30740e5813b1bba 0x65401b81cf039a)) (q (w 0x2162060c0bb0132 0x30417088670282 0x65405d81cd013a 0x52c72b8c6e8187) (w 0x30417088670132 0x2660e680c3013a 0x26403c8c6f0295 0xb8443381cf039a))) (q (q (w 0x266061809d0182 0x3fc0a18c5f0815 0x219c04c81cf039a 0x27405d80c105c2) (w 0x37244394099832a 0x1e4443386cb03e6 0x77c24b409d8132 0x2643c88d2910e6)) (q (w 0x217c4394099813a 0x26604c87b51a5a 0x264433836b1759 0x2ee6e286ae813b) (w 0x3064c98c190dcd 0x316442240c390d6 0x264c0fa80028243 0xbc1098572832b))))))) (q (q (q (q (q (q (w 0x73e43588770ca2 0x21ac43b8023189d 0x22042ad857283c7 0x84e1ec805083cf) (w 0x1e4443d81e31861 0x99c15541e39802 0x151c001423f8c1a 0xaaa170c5730573)) (q (w 0x67462782450b6a 0x21dc0f18e750657 0xe1e06181e390d6 0x26241d6cc010111) (w 0x21940fc87fb0132 0x1cac40f43c1870e 0xbc268852d02ee 0x16d60e785470d52))) (q (q (w 0xe1c0fc83ad0ff5 0x6f40ce804c875b 0x21c42da84f7075a 0x7e43fd80990782) (w 0x1bf40ce809c875b 0x21940f183ad128e 0x73c15c8b84813b 0x78c04e8993070e)) (q (w 0x371410c409d83ce 0x2740e782b9009a 0x83c1b588670f22 0x3004061857b0412) (w 0xcac2b981f90ff6 0x15ec107886b10ee 0x21ec1c38c308187 0x30e60087910186)))) (q (q (q (w 0x223a0f1c0051c21 0x79e44187d903d6 0x340098e8f118d 0x7e632a828483d7) (w 0xae61bb837d0021 0xcae41981df0031 0x1e7a08fc653023d 0x14021c3c0070026)) (q (w 0x4ac63e43ad98c2 0x16d632980988783 0x22a20f8c1f10f39 0x7c62c281f117ea) (w 0x6da2c2c1e51015 0x3ac2b341b7885a 0x18be35b842d8776 0x18bc1dd83190e5d))) (q (q (w 0x134454c87f68633 0x1cac376467790ee 0x19da35bc62f0302 0xc6618c86b70c6e) (w 0x1cac40f80e90acd 0x13443e2852d00d2 0x1ade268873c8cef 0x30ca365c5830631)) (q (w 0x12bc3fd887b016e 0x26c43c186b515a2 0x42429980990cea 0x21cc35b886d0ace) (w 0x2e4c3eb83b91522 0x1a0c21c89df1102 0x2de435867710ee 0x1fec1f4878110cd))))) (q (q (q (q (w 0x3cc18a887f003a 0xee405b862d0c06 0x21a440e887510ca 0x159c29984d10132) (w 0x21cc5c987d70b2e 0x10e44ef88811522 0x19dc43b86830632 0x198c10c40b790d6)) (q (w 0x1fec40f8b1f08b2 0x1b2c05b83ed056e 0x10c439584d10132 0x21b42b381090d06) (w 0x2bb461040b78d6e 0x37641308bfc8433 0x264c3f18ca30dae 0x12bc43d80b70b06))) (q (q (w 0x1a1c6af804e84c3 0x1f72027c5e10a8a 0x10c027888117ba 0xba417689bf0dfa) (w 0x74c356894705b2 0x1e4404488671036 0x21d42bd8aed042a 0x6d4026849b0132)) (q (w 0x55c05b802f022e 0x13e43280c30fae 0x21cc027821910f5 0x2dc0da804d04c2) (w 0x45e39a8824809f 0x6441981f31049 0xe601c81468033 0x376458983490311)))) (q (q (q (w 0x22da0e9c2f905ea 0x351210ac6131526 0x372c49442198a8e 0x2732130c8770c9e) (w 0x20ca0c3c1870a8e 0x41c04b82e99d1e 0xbd62bd810685db 0xbe602f80690355)) (q (w 0x4da18cc2050e39 0x220a2f0c0ed0ff2 0x36210ac2150c26 0x17862f080d98836) (w 0x1eda309c32b0df5 0x1b9a33bc7fd03b6 0x176a35bc41b09fe 0x2182365c1cd05f2))) (q (q (w 0x25c5cf846700be 0x2a842f0446784c2 0x14962928cee8dcf 0x1adc07687f90265) (w 0x10a423184d88267 0x8c411a882c8d6f 0x11bc23984dd0466 0x49c09280ed0836)) (q (w 0x106e13085e10266 0x14dc1b083af0475 0x143443987d710ca 0xbe432a89d71992) (w 0x13b41f483ed0382 0x137426c847d09de 0x1adc292802f0dce 0x3b42f08133024e)))))) (q (q (q (q (q (w 0x195440f41c18836 0x4940e0847101da 0x17840998127005e 0x17840e484a281db) (w 0x195401740ed81da 0x19241978602824b 0x6a4279813b01fe 0x3b439e4133835e)) (q (w 0x170a0e0c007026e 0x984627423b860a 0x4c020803d190a 0x106003812f0382) (w 0xa17cc26116dd 0xf9c188432f89b6 0xbe40d4807500e2 0x81c0a080411c9e))) (q (q (w 0x1061308007025e 0x1040a78aa70571 0x984003812f040e 0x50633580028083) (w 0xe1e13080fd070d 0x10bc0a084750fee 0x2c40d7806d091a 0xbcc03a82a719fe)) (q (w 0x984103840b0026 0x17c5d581328163 0x134431083e51d1a 0x38541c3405f840e) (w 0x14ba099c00708d6 0x3a1c22b41418346 0x4cc0a081af1726 0x40409d801300be)))) (q (q (q (w 0x3fc00882f704d6 0x984103813d0816 0x4ce5d581f480bf 0x1de03b872d035d) (w 0xc0a0c5771909 0x844135805f0266 0x4dc20580b10022 0x3fc09e81c1040e)) (q (w 0x1c09780410202 0x81c0a0405f84c2 0x694003812f0382 0x68411d805f0082) (w 0x10409d805f05f2 0x502020c007025e 0x65c15c814f007a 0x81c1ea819b05f2))) (q (q (w 0x6640a0405f84c2 0x8442058269029e 0x3212058c20706fa 0x15dc07f801119fe) (w 0x21643298003030a 0x612099c261040e 0x81c09e8381032a 0x10402f817502ee)) (q (w 0x4cc003812f0382 0x5dc0ba805f0162 0x1c09781370082 0x16ac08c40418382) (w 0xc0432981e30022 0x81c20583e510b2 0xa02fc26105f2 0x1d40f181b3016e))))) (q (q (q (q (w 0xe0415c81f507ca 0x81c17c805f027a 0x7040208d8304c2 0x1060038137025e) (w 0x17e0948eab0465 0x10ba03ac2610955 0x9844e240b184c2 0x4de13089de8267)) (q (w 0x520a0c2610c4d 0x984008401584c2 0x2e130800a8023 0x23220ccc2611679) (w 0x9845c9419b84c2 0x69613086968343 0x4d20e0c26116a1 0x98463c413584c2))) (q (q (w 0xbce130875e8477 0x1eca17bc2610d99 0x9845e3430184c2 0x106e13087f6870f) (w 0x3132217c2611521 0x984270445784c2 0xa8613082a088e7 0xb2223ac2611b2d)) (q (w 0x98467c42c984c2 0x90e130824288fb 0x10aa1d0c2610741 0x9842ac442b84c2) (w 0xe2e130838a8947 0x13f2255c26109e1 0x98442044dd84c2 0xc4e130831289c3)))) (q (q (q (w 0xc1a0c4c2610311 0x9841c9430784c2 0x70e13081c28727 0x15721a0c2610681) (w 0x9841f944ed84c2 0xae613082b887e7 0x21ca0e9c26103a5 0x23341fc42618caa)) (q (w 0x1bf41b1871309e3 0x21a21b1c2df0ef6 0xf9444f897f06ae 0x6f42e38279110a) (w 0x257453b86990dfa 0x105420886d50db6 0x13f61ae886889e7 0x13f450a835510d1))) (q (q (w 0x221416183e5113e 0x227a161c4f3132a 0xb0c17284f387ca 0x37641b0870c8587) (w 0x1e2227ec64f11aa 0x11de6c58b4308ee 0xb0c46784fd09e5 0x36606c873c8587)) (q (w 0xf94279c0051109 0x13ce1f584f289fb 0x9540f082e11189 0x200416c80930586) (w 0x235445e83ed1596 0x194c3278655110a 0x13cc20f889f000a 0x22f2161c4fd1172))))))))) (q (q (q (q (q (q (q (q (w 0xb0c170c65501b2 0x6840b981ac8587 0x143632a88bc89fb 0x104e20984110fc1) (w 0x193c2c18d8b11a9 0x13cc16188cb0ca6 0x7842bd88c48587 0xfb40e6889f1002)) (q (w 0x17fc06c88b889e7 0x233c27983ed1002 0x195445e889f0586 0x149625788b889e7) (w 0x212a2acc24f042d 0xeac3cb44f389e6 0x12bc400808b118a 0x104420785a9093e))) (q (q (w 0x10042a6841a8117 0x17042eb86810a46 0x1874045872314ee 0x22e45c84150822) (w 0x232a200c3e509e5 0x230431785831d66 0x1c8c4fe8a770826 0x1054208840f0b52)) (q (w 0x7fc2bd440f910a 0x12cc2578797118a 0x1004329840f1002 0x7fe42582c3119e) (w 0x221476e808b11b1 0x233c42582e50802 0x9cc654408b8586 0x236431e83650162)))) (q (q (q (w 0x232c223863f0b06 0x7fc44f82e50116 0x1034329864f11aa 0x221442582c3119e) (w 0x22e286849b0802 0x22e20ffc58317ad 0x1492045c08b05c2 0x22f416188cf01b2)) (q (w 0xfac31742c38caa 0xc2b942e18b06 0x22f4200c0d906cb 0xb0c46286530caa) (w 0xfac21c81c2881f 0x23142078b050d06 0x195446a88bd0586 0x103404586530c9e))) (q (q (w 0x70e2a4819a8117 0xe1a161c5350f01 0x22c434438797a2 0x32a451384788117) (w 0x1d041a183a302c6 0x18d41328601092a 0x160c0168009000e 0x160c37a4343842e)) (q (w 0x37d46b188fc8747 0x18b46ad89ef1c0e 0xc342e483ed041a 0x1d3c15384070eea) (w 0x32a42bc85270c16 0xc3aa80b1034a 0x13041d184d91402 0x3431a82650686))))) (q (q (q (q (w 0x1c0048583005a 0x2c2128c21704a2 0x16c433e861f164a 0x9942c182510dc2) (w 0x94610b800d0c6a 0x14f40d287670485 0x136450080030eaa 0x94422383430746)) (q (w 0x160c0038009005a 0xb610b863504ca 0x85c16a8a0106c9 0x6960168583191e) (w 0x1362128c4a508f1 0x94400787410746 0xb4416a87951952 0x160c647821707d6))) (q (q (w 0x502016c1a5005a 0x13643a08da51602 0x10e423c868d001e 0x169c058843708a2) (w 0x105c2c18ca90f2a 0x6962c186f5005a 0x18dc33c80030d19 0x1bd405842518ae6)) (q (w 0x179c2c18251086e 0x15ca128c02d082e 0x119405842a7894e 0xa9e1538417086e) (w 0x105c12886250cbe 0x105c1534251805a 0x160c37a865f005a 0x160c11c8b9a854f)))) (q (q (q (w 0x2bc4058430d864e 0xe8c153802d082e 0x97c1638b9a8687 0x2de422886e30c1a) (w 0x9440168583084a 0xd0c0d282a70b96 0x22c0858154805b 0x556001871a8217)) (q (w 0x6ea0d2cb310371 0x11a4058425192aa 0xcec4a48dbc854f 0x27ec2c541d983b2) (w 0x1412163c093128e 0x316c0c1433b89a6 0x2af40dc41838a5e 0xe8e2d9883a8687))) (q (q (w 0x1e620f5c01703d5 0x7ce46388a103e6 0x75c48d8c010f55 0x75e40c8e6903b6) (w 0x101e4f6870f0161 0x355460a824d05ed 0x3552126c5991356 0x142a0b0c42502c2)) (q (w 0x16bc138826b05a6 0x20ec0b08c1505ee 0x12542848323049a 0x148c11284d5064a) (w 0x197c232849108da 0xb42128ca90bce 0x27b43158567080e 0x5020b0cb810b06)))))) (q (q (q (q (q (w 0x160c00784d50846 0xc9c2dd830c8283 0x1c6411c8c0c849b 0x1094654828d049a) (w 0x160c3a084c9080e 0x2e044f6814117ca 0x9c62458406849b 0x2f942478e4b0499)) (q (w 0x9c42c189ed0bc6 0x1ac32f8b810282 0x2e044f68141044a 0x1ae2c182711952) (w 0xe8c12f82630a15 0x160c532802d0022 0x28042e685e30c76 0x299402e846d0516))) (q (q (w 0x1ac2c182711952 0x8dc148405d82c2 0x20ec19182d104a6 0x1354192831d092a) (w 0x2e044f6805d044a 0x159c2c182711952 0x1ae1f6881280bb 0x21ea0b0c1f717fd)) (q (w 0x94e47d824d8caa 0x1d9a12fc76d1271 0x18b42e442718fa6 0x9c613884dc8517) (w 0x1ce00180730ac5 0x2e040188445042d 0x22c43b882568063 0xa461d483c5079e)))) (q (q (q (w 0xa4400180511c39 0x204c09487c910f6 0x111401584a5025a 0xf941cd83de8523) (w 0x1fb41f58c01083e 0x21ec19984c50f4a 0xb4e47488130f92 0x1af441a84df0a39)) (q (w 0x1c5c0ed84a90a6a 0x112c2b98433122a 0x1d0c1f5841f0b52 0x1ac44a389fd0e4a) (w 0xa4449c82d30d5a 0x1294474800308b6 0x4a409687c91026 0x13dc49081090056))) (q (q (w 0x24b4222801b1212 0x6e5c0808b0062 0x8243c2826d0295 0x16cc0cf402b81f2) (w 0x5fc0c08730825b 0x67e078850482ff 0x74448a8aed0f49 0x1fb44098e1303aa)) (q (w 0x19542b388fa83a3 0x21ec329887b01d2 0x160c5fb847a81d3 0xa4631786211532) (w 0x195447d8bf70b6d 0x135c24a858310f6 0x5c00487610c0a 0x23ea169c0e9001e))))) (q (q (q (q (w 0x135c43d86550522 0x3a400782d30ec2 0xa4604082c881d3 0x152169c1e100d5) (w 0xbde40987ed03a2 0x7440f082191229 0x48c28241d19026 0x7ec04f81ca8433)) (q (w 0xc36329882683f7 0x17218ec87b04a6 0x135428243338256 0x23ec1efc1230747) (w 0xdbc1d48256880f 0x156c30e8b330d0a 0x83c45882090f92 0x225c1b7858c881b))) (q (q (w 0x107c206893907d6 0x3a443d80271b8a 0x8243e4831d1026 0x8343d2820f1162) (w 0x8241c483610af6 0x97a1c4c57b041e 0xd9c05d425f8762 0x1e9410788b10f92)) (q (w 0x82443d8027041a 0x2ee18e88130af6 0xdbc12b825f1c39 0xe2443d80bb112e) (w 0x82410787c91162 0xc7440980e90af6 0x93420340bb8ec2 0x2aac49c42098ec2)))) (q (q (q (w 0x3641c9892d11d2 0x195470e88fb005a 0x21ec26286ad13fa 0x5c10487c91212) (w 0xc7440980bb0fda 0x148205dc76101d2 0x1ab432289fd0906 0x145429a81b91652)) (q (w 0x1f2449c81db0a26 0x424075812309ca 0x242449080d10a0a 0x2ec48a831d1026) (w 0x3a412984d509ee 0x95c45840d19c3a 0x24e402883a907b2 0x1d0c2b888350a66))) (q (q (w 0x6e42f589470fda 0x1f22104c1db021e 0x387406882090432 0x242443d825309aa) (w 0x245418e881301d2 0x135407a40bb8176 0x8260458a1a81a3 0x1c42106c08b0d1d)) (q (w 0x22c389420f8116 0x95e0458b0a849b 0x54a06dc08b01b5 0x22c11541538116) (w 0x76045801c8457 0x198212fc08b0d55 0x22c34843898116 0x4560458114880f))))))) (q (q (q (q (q (q (w 0x1a7219bc08b066d 0x22c384440d8116 0x104604587f2881f 0x3142045c08b06c5) (w 0x1d2c38283f906c2 0xf144c088b10ae2 0x18741d483cf017e 0x94c06c8002817f)) (q (w 0x24e405f80510a36 0xb1c03540bf8a36 0x23a2035c41f08b6 0x24b4035836381b2) (w 0x197c496406b8b06 0x82a1e2c45908b6 0x82e20f83ed058e 0xf14105828f0b4d))) (q (q (w 0x392c496420b8bae 0x19c2163c45908b6 0x1304300862d0416 0x1cc447482c71376) (w 0x1ac192801b17ae 0x1df43a185350a36 0x94c05f88350e8a 0x165c155406b87d6)) (q (w 0x160c14940bf846e 0xea41f583a7017e 0x24e43168535146e 0x12542728603001e) (w 0x21ec1238d2706ce 0x1f241f28e171162 0x2fe57c81450a02 0xff414c808b04fd)))) (q (q (q (w 0x1604382876916b2 0x1b3c3a8873f136e 0x116c1c4820f0a3a 0x174058892d0902) (w 0x20e449085070872 0xd9c28a851311a2 0xfb4097408b8a6a 0x130439880490116)) (q (w 0x24e443d84c909aa 0x30bc24d80030e36 0x22c470b87c90a36 0x30bc00d838d07ca) (w 0x12661783630a36 0x74428084310765 0x11c447483ed1026 0x1cc4298810908b2))) (q (q (w 0x22c4395817f0ace 0x22e07484d107ca 0xb4c45841458802 0x177c357417f922a) (w 0x24e429a83f707da 0x116c00189150e36 0x364474805d125a 0x38740458909028a)) (q (w 0x746517841e828b 0x1472105c0a50e61 0x95c26f85d7078a 0x1df425484ad022a) (w 0x204c35f86ad13fa 0x13dc4908139024e 0x2ea107c5350212 0x204c09780bf0ee2))))) (q (q (q (q (w 0x1c6c49c820f0092 0x1ac47486590006 0x6c1b2891502fe 0x3641f5841f1c3a) (w 0x22c48483e5028a 0x6d4244401b87da 0x1ae0da86ba8093 0x1612020c00f0081)) (q (w 0x15ac0f640498092 0x2fe1978cee8117 0x6c20a2c0610d15 0x1944025417f886e) (w 0x203c56d814a8363 0x5fc21741ed89de 0x1a2c0518e930026 0x11c44b740a38d82))) (q (q (w 0x30643778c2482ff 0x2c443987910926 0x4c25084370caa 0xbc051868b012e) (w 0x14c429784eb02fe 0x396204bc14508e2 0x25c11480971bce 0x134429640a398b6)) (q (w 0x210c1d08a4a828b 0x1ec062830505fe 0x7843d588b7006e 0x73448d89e103be) (w 0x2fc2ba40c59032 0x3142838af90882 0x236c4e1859f0162 0x75c3e7848b039a)))) (q (q (q (w 0x270a05fc3a30ace 0x2fe05f83a31d9a 0x2fe05f86531101 0x262062c1d31595) (w 0x11bc051417f83ba 0x160c3a041d79a5e 0x220c0f087fc83bb 0x20640f088b6841f)) (q (w 0x1e41ee81b283c3 0x105c16885a2846f 0xa52123c229044a 0x1064114824715fe) (w 0x8a43bb4247844a 0x8961238225082e 0x155a0c3c18714f9 0x174a123c9cd0aa2))) (q (q (w 0x9141554253851a 0x33f213fc87b0b8a 0xdc1a3428d876e 0x376c3fe42938252) (w 0x76c0428098852b 0x2b4c350834e858f 0x1e417f86530196 0x36bc04c837f1ab2)) (q (w 0x16e405842d1839a 0x19a43368cdf0c3e 0x180a169c803106e 0x3282191c3230b7e) (w 0xc140678c6504c6 0xd3c26a832319be 0x194c169807b07a6 0x36bc0f282d119fe)))))) (q (q (q (q (q (w 0x76c2b58099039a 0x3372131c3e9058e 0x98c4028099000a 0x76c1f483e50cee) (w 0x2d141a0800283b7 0xdfc2054263810e 0x16d441b42c7860a 0x1ef40ff87c685a3)) (q (w 0x18b43d084af04f2 0xdfc20f85b30cce 0x35743e442d38f6e 0x1f3c0b4853505a6) (w 0xf941d483d90f6e 0xb446c78305058e 0x36bc3e081cd07ce 0x96c0f285b50f5e))) (q (q (w 0x2d12163c56b03b6 0xf5403c808703fa 0x16d4163823d07ca 0x36bc12d87bb039a) (w 0x5fc0ed81e50ad6 0x39b20bfc3e903b6 0x28fa0edc40b19fe 0x3194569882f0d46)) (q (w 0x194c1318087168a 0xde41ff891100f2 0x7341f289f303b6 0x27ca0f2c09902fe) (w 0x30040f2817f1b0e 0x194c41b89f283cb 0xbfc600891104b7 0x5fc04c81e5060a)))) (q (q (q (w 0x7962c18b9a82ff 0xfa40bf8d370091 0x1246968dae8093 0x104118404987d2) (w 0x16440a6817f8252 0x124755803d06fa 0x50c0664231839a 0x52131c40b030a)) (q (w 0x2d211bc0f9046e 0x1ec03880b1086a 0x3b3427c8507035e 0x6141318101027a) (w 0xf9c2058377046e 0x1e4421423787b2 0xb1e20581af06ee 0xb461e883d51085))) (q (q (w 0x13e40308123017d 0x1e4071826285a7 0xb1c1bb884305a6 0x8c411b82d10816) (w 0xb1e0e680491d56 0x62c071806104c5 0x387c030c079035e 0x38e71e840b06ee)) (q (w 0xddc48883d500c1 0xb1c071853503b6 0x8c40e680491a5a 0x3b3411940618a66) (w 0x35bc329862e81c7 0x102c1bb80e30317 0x2620edc17702e6 0x1241bb82c78316))))) (q (q (q (q (w 0xb4c35c823285a7 0x3aac0b9817703b6 0x102c03082310132 0x2d20edc049039a) (w 0x141c21a80cd07ce 0x50c09e83a10162 0x1ec03c80710202 0x102c0ed81af1c9a)) (q (w 0x14cc0e680491d56 0xf441ea818a816b 0x26403080b5019b 0x33404c40618462) (w 0x36d420540b58462 0x33602481cd016a 0x8cc01b80e310a5 0x38c0bb86ea81c7))) (q (q (w 0x12475580cd00f2 0x3360e680b50816 0x48c07c8d3509f9 0x12475580b5019a) (w 0x67c74440b5839a 0x48c07c801500f2 0x370c27c80c8802b 0x13ac05881c100f6)) (q (w 0x61428285070b12 0x13e44b48d6e8193 0x213c11b82630e32 0x4040a1850509b6) (w 0x544cf83810192 0x36d2064c40b06ee 0x32409480410466 0x3aac2058377002a)))) (q (q (q (w 0x8c40e680491a5a 0x3b44154015816a 0x107c0df80930e82 0x194c3c383e70d5a) (w 0x5a40058d6f0212 0xa2c24240c993d6 0x26dc34d877b14e6 0x5a46b78ed50e7e)) (q (w 0x24440648b3f13d6 0xc1c71e8bef05a2 0xf441ea8d4f05f2 0x2d400a83a907b2) (w 0x8c4696809900c2 0x4a4572401587ca 0x3fc091814a80c3 0x8d4020814a816b))) (q (q (w 0xddc07f8061016a 0x35f45108e3680c3 0x169476a873b1d5e 0x1c6424a8bab0982) (w 0x11d4421853505b2 0x2c00881351ade 0x2d42158df0816b 0x24441638e1f0b6a)) (q (w 0x1844f58df319be 0x1246968eab07ca 0xc2c11881cd0132 0x244200ac01505fe) (w 0x1863f48cdf03aa 0x102c1c081d513e5 0x54108806105fe 0x2d602481cd1a5a)))))))) (q (q (q (q (q (q (w 0xbfc205838111f9 0x1241088061039a 0x21405a80151a5a 0x18417f840b0702) (w 0x12404c81cd0422 0xffc05ac0151a5a 0x1406c8ccc8193 0x2d404c83c3052a)) (q (w 0x33600a8d2d1016 0x53c3dc80fb17dd 0xf8c01e80e181c2 0x540e68cdf07ca) (w 0x12406480cd016a 0x244a064c0990ca6 0xed44f940cd9022 0x542da806107c6))) (q (q (w 0x1f12071c0b51a5a 0x29bc2998a2308b2 0x1f9406685f70dee 0xad42d389e1122a) (w 0x107c07183d70552 0x1f94447815707ce 0x2d41d48d2d002a 0x33ea066c5b50192)) (q (w 0x3340ea87ed01b2 0x3261f280c9002a 0x3241858d4b0169 0xf41be80e08193) (w 0xf94064806107c6 0x1240e680b50b6a 0x23f2030cd2d002a 0x19a447e40b583aa)))) (q (q (q (w 0x124030837703aa 0x194c2df40c9802a 0x5404c80c9016a 0x18404c825b00c2) (w 0x194c30840159a5a 0x540248099010a 0x14447401580c2 0x8e418883e50132)) (q (w 0xddc1e8840b047a 0x34b400a8c75039a 0x143c940618092 0x143fe40b583be) (w 0xf940308099016a 0x102c11e82390622 0x34b400a8c7507a2 0x1860e6804906ee))) (q (q (w 0x4c00b832b1005 0xf9c03040b5801a 0xe8401c800a80c3 0x10430940398252) (w 0x5463a80490246 0xf944ce40c99a5a 0x51c134840a819b 0x358428140e186fa)) (q (w 0x184c07880e10f0a 0x6cc02d80cd0192 0x31d402481cd035a 0x52a070cd2d002a) (w 0x32418380e386fa 0x31d407083d50072 0x1240308d2d002a 0x193c20240fb839a))))) (q (q (q (q (w 0x184c15c814a827b 0xf5401c80c901f6 0x34b400a8c7501c2 0x3860e6804900c2) (w 0x31d40bb81730c25 0x3241ff814a81f7 0x1240e683d50072 0x184696801518ea)) (q (w 0xa451880b08287 0xe403e81490076 0x6b40d980fb0252 0x1240e680e10286) (w 0x34b400a80b518ea 0x4a4678403b80c2 0x386229850680fb 0x68403e80c90292))) (q (q (w 0x2d463a8049039a 0xee01d8d2d002a 0x73407080e30089 0x11606480150092) (w 0x264070c3810279 0x7340648045028e 0x1160248d2d002a 0xec15780cd0351)) (q (w 0x734030803907aa 0x114696801518ea 0x384205403b8092 0x11401c83d50076) (w 0x31d40248099039a 0xe60308d2d002a 0xee00580110c25 0x2d52022c4390161)))) (q (q (q (w 0x3265d5838102fe 0x534283802908a9 0xa4020805e8053 0xe045d580c90076) (w 0x3e403080b5039a 0x5463a80490072 0x5404c813d1a5a 0x89c38c40159a5a)) (q (w 0xfa400a40398452 0x2c21d8a3a802b 0x3403d80790162 0xdc76680c68077) (w 0x540e682f5039a 0x15ec1cd4041972e 0x540e680410093 0x7340244041972e))) (q (q (w 0x17e5cb80150093 0x15d422b81a300f9 0x40401d4061801a 0xdc149814d0292) (w 0x17c0948061020e 0x2e5c00a81cd0082 0x2e5c00a81cd0ada 0xee107888e806f)) (q (w 0x10626981730a55 0xdc0208d2b05d1 0x1c2a020c0150bb6 0xba404b81770b6a) (w 0x10400a85db006e 0x3e42c481a080bf 0x10402f80170246 0x5408385db0736)))))) (q (q (q (q (q (w 0x5cc0db80be8083 0xe6c007812309a6 0x246a02fc0150bb6 0x3a44058406183c2) (w 0x194235810100f3 0xba42a880710d96 0xdc0e6805f00c2 0x5408385db0736)) (q (w 0x9ba02fc0410832 0x1c418c81af01fe 0x11ac524807880c3 0xe6c0e6807100ca) (w 0x106400a81070bb6 0x68401f878480f3 0x6b419f82b280fb 0x3e426980f500fa))) (q (q (w 0xdc0e6807905d2 0x5408385db0736 0xba203cc66f0832 0x17c03c817702e6) (w 0xdc00a85db0082 0x1042a38afc8083 0x34c576816480bf 0x106020805f002a)) (q (w 0x51202fc12b0675 0x26432980798682 0x25408b883280fb 0x7c40f481270396) (w 0x17c01b801500fa 0x1f60208d2d039a 0x5f40b7811702f5 0x10402f8d2d00fa)))) (q (q (q (w 0x20ca020c037002a 0x45a02fc037061a 0xdc04c805f061a 0x14187405f802a) (w 0xfc05884991baa 0x194c2458073018e 0x4c1f781e70082 0x72c02d80690132)) (q (w 0x49c0f4805f012a 0x16e0e6801503e2 0x26432980870105 0x49c045876280bf) (w 0x9a40234069802a 0x412023c0c70196 0x28fc023407382da 0x1c40398003023e))) (q (q (w 0x7340938069012a 0x39c2824069806e 0x20940e383750356 0x540e6808b008e) (w 0x1a41668099006e 0x1094020805f05e2 0xe0a023c05b00f6 0x20c04c407d82d6)) (q (w 0x17413c8748810f 0x270c29a83b10f42 0x5441280870e02 0xfbc20f80370452) (w 0x89c11488310516 0x73403d807d0842 0x1043298037059a 0x1ec03e88230132))))) (q (q (q (w 0x21e01b82cd039a 0x126433d86530b91 0x6bc1f08ca908fe 0x89c119808702a2) (w 0x1f41148225046a 0x10401b8015039a 0x108416682f10132 0x264023837500f6)) (q (w 0x10402f82f100d2 0x194c26a404780b6 0x2da203dc0990a0a 0x22c4f68087808a) (w 0xdc00a807b104a 0x17c1788069059a 0x11e023805b0082 0xdc166807b1065))) (q (w 0xfca034c05b008e 0x724039837507a6 0x231c03481270782 0x73404c805f008e) (w 0x23c05b0082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,995415378846400626),(2,16173719607),(5,98967590600839),(8,98967590600843),(10,14429986849),(12,67706930105748257946779681),(13,1080982120619196528),(14,309515236545769524621889232925),(17,136904298848457),(18,136896714293297),(19,1013393482733314071),(20,70427861921254147169108112),(21,68010010214469245141696659),(22,129207717544050),(23,1753174),(24,129207045775474),(25,38884462676264130927638662805811617806),(26,58034269075629479643316253),(27,14429511713),(28,623996740358795194363834056818),(29,8265006138415519318049),(32,120410953170977),(33,11806208973589243486237),(34,968390481809039554),(35,8265109721207016661025),(36,105563720712225),(37,14362820694),(38,117658348617751),(39,581898014015454879361710415895),(40,1139547609687883890),(42,37781108803955435071840278),(43,86745039536134485736423450),(45,8265109721207016751137),(46,129207045898354),(48,343041183520873267454192525046256986366091),(53,981886983817388059),(55,9887873682463994781706),(57,544757696257681158551547027595),(58,1085496717980836020),(59,507612241893141447603477659787),(60,986406526431477874),(62,66496823753066854348906636),(63,12953460790),(65,16644300855),(66,16643448862),(67,7933054826979316195481),(68,927820691699654671),(70,16174669993),(72,1139547609620979900),(75,14698537099),(76,442401),(77,15705227370),(78,123707541659702),(81,8670960626971927199878),(85,118211392954527),(86,7464223873909382364845528995692578),(87,131956160970896),(88,116561924391106),(89,9335038907827223019674),(91,120410952581174),(92,14508844018487257410486286),(93,1080944732324888602),(94,195614173281016867888986054670),(96,16644694210),(97,15100780598),(98,16712081583),(104,64986330538815023928729714),(108,1761487),(109,18943669318712983088976300106284654626),(111,559613884382768675350587162738),(114,596724881225056973188738842653),(116,131956093378672),(118,14161666199),(119,1139547605325471858),(121,75264635327069211141005426),(123,123709823377553),(126,15705333875),(129,121510196109427),(131,1008911880251637793),(133,15089589791725851959306),(136,117657944973335),(137,7637672709877644050571),(138,297135835857889432578000748568),(140,1121523863517569138),(144,3624255518),(146,1753143),(150,136903627448455),(152,8707921672962785788108),(153,1139534415615557826),(154,98968060395688),(155,1139532216458084546),(159,139104932995279),(160,76171477279246317742243954),(162,990912328974418034),(169,15089589791726120427526),(170,9335174017465445892210),(172,1013428126544494616),(176,5866771763054372855950),(177,1058470170803470504),(179,1139531116543623282),(193,66499000662538279307149450),(194,4462669911486872350414054800654482),(195,1013430325769355422),(196,1121528810447405224),(200,37782510941182860168790047),(201,136904969724018),(202,136354274689230),(204,76473745632143924931395778),(205,626472924366164548418442690754),(206,15100780697),(208,995415927595483293),(210,19647258430245742634549270),(211,7600900817820719300686),(216,14362820723),(225,5132066196407619976145230966096066),(226,309512515282083773737479692314),(231,123705595158582),(232,118211392626734),(233,136905372344495),(235,129207382008015),(236,23878683284364725808521241),(238,1058461373636427890),(241,136355616604215),(242,1058473467459207282),(245,1008913531800895521),(246,527426234951974958342899630214),(247,1008911879848984609),(249,1008913531800780833),(250,2031731),(252,14361747489),(253,7637668203529170501777),(254,995415378846302322),(255,1058464123825012850),(256,68008940267285269795430458),(257,38884462676264131148999594988861120526),(260,264949393471234821048244518918),(261,72543186917134474973069424),(262,1823976541990764550),(265,9335174018563480723570),(266,1135012671697158205),(267,129205905178738),(268,118211594100883),(271,492781045625923436016862688577876807376910),(272,309519165923793816569373777949),(273,873790146729820294),(274,94018043199622),(276,124804368777350),(277,2535581007247792759326507889188896),(278,2973983),(279,14905419600110310195234),(285,9335038905077571535002),(287,9187564043773788233880),(288,9150593972440189042721),(289,98967590600871),(290,16712081577),(291,1139531115335729310),(292,9187564032778806075537),(293,1324087979945549830),(294,1837523629186318408),(296,19647110820264355939172366),(297,1062978719373975691),(298,105563720744993),(299,63140865398124028221031242144504447048),(302,1139547610090717298),(303,8782530966035846037480816169443342),(304,15033172055),(311,9298023808194401697969),(312,9335137998015014060238),(319,1121501870532984886),(320,76473745587108479151587442),(321,118210788909194),(322,14362001441),(324,1085496717980688557),(326,6774919089568719059797132448415758),(328,986404880519806991),(331,1053963273782313099),(333,8855491120847081283680),(335,2312459641490674747247342876098591),(336,9187564039927309656240),(337,37782879876059936313393181),(338,309519165923766780676683456544),(339,8670956119523740680386),(341,1121523863450353816),(347,8634062628076712550547),(350,2398324453952106733582),(351,1022435326805926002),(352,8375808215993789177970),(353,37783396411922195417628704),(356,986404880519807118),(358,716158662482206859),(359,9335174029561348718773),(363,1121530462869315794),(366,1139527816330846322),(368,1058466323385147506),(371,34153888587224431340994577),(372,67706930159792552986853409),(373,309519165923766794971609792538),(374,554659706595276793534137548833),(375,66497856761726133561598091),(377,9335038906177552965786),(379,594258977182804472331392925718),(381,136905372745921),(384,98967590600819),(385,8634058098081557733406),(393,75263565316830446589853810),(395,13356510121307851415599),(397,5801323809674264364125649811922976),(398,131952066846832),(399,262473513392659557448776220682),(400,102816485367922),(402,1017931725836279922),(403,102266662445202),(404,9003060564895032565874),(406,37781108803955435071840270),(408,27808651491859996669722653),(409,1058464120603566194),(411,386577386038335460941741772061737450971162),(412,747788326361744865268194467854),(416,995415928601813106),(417,18136064199188913963876374),(424,1139547608681250930),(431,554663635604325655665584472097),(434,1013429777355882610),(436,264946977058585738679398121486),(437,136352327991353),(439,8855419042361449373723),(441,9150296712868308394014),(451,986402131404890266),(452,15052993577442018426905),(453,76473450376141908490027165),(455,1139534415212855410),(456,1013431422797365278),(457,1139547610023477362),(459,940939013525403961419945697309),(461,1008911880251703329),(462,19647073926784454924361742),(463,19647258389713345988214801),(469,15100797073),(470,64987511157456789147074700),(474,139104932405362),(477,1017933926738837618),(478,139104932995186),(495,118207768846450),(506,9335151504415446753448),(512,123709689618546),(513,9335020892325443477618),(515,1022662088029581465168818470943),(516,1053959973031501867),(518,1010265462141132823407404638240),(519,47688082829932397421023843468236267546),(520,1072086299564918101250582765585),(525,986406530122874994),(527,1425454),(533,9335173996571838972018),(534,1017933926738583666),(535,1013431426891710658),(542,116010960453811),(547,139104932946034),(548,118211392954513),(550,7933045794488676597790),(551,9335156003616356540603),(555,1013431425616593053),(558,29319845736439718850330655),(559,14430101519),(560,99740549559798609098661898),(563,524949145873950733104911097995),(569,616562451916671906465533198450),(571,9187564045975630127278),(574,76473229078270016700874946),(579,2398346971400487747601),(581,118211795402866),(586,124258908258418),(587,12952453150),(593,123709756604610),(597,4787223137138765044626951356121224),(607,9298086840439994327101),(609,1080992560543703119),(612,118211795902578),(614,120410819158130),(615,117112149532786),(616,120410953375858),(618,118211661160562),(620,981902380739747986),(624,1135044011470069875),(625,195614173428586314130256011281),(626,1139547609016713330),(628,86446239720617418101612558),(630,136905372270706),(632,8296297847301297351307029624668192),(636,8043618172539877081231),(648,1080977170870960158),(652,136905372328081),(655,136353267196001),(669,47524261795184000771277310318417797134),(670,1139539913509404845),(679,1753203),(681,1058470171138973835),(682,896344759624742151614636867626),(684,1058454775425720434),(687,136355549659233),(688,1139547609687761010),(690,14429659271),(691,120410952876146),(692,37782326473739374294351901),(695,132506721984657),(702,11843219540481889509390),(704,23757471843),(705,15772442738),(707,86446239720617418101612566),(708,7416298266895443984529),(711,136902486646953),(713,9298140911124588765262),(714,139104932995150),(717,16174997705),(718,11584821020907001929754),(723,129758144053362),(724,12322780866295170981919),(726,139104932995241),(730,942113),(731,70730241089747271422132338),(735,136905640812658),(743,34155069282443883503108113),(744,8670987641972487217325),(749,1008911880251736097),(750,1017931727380103282),(751,8855364983772758269967),(760,34458075608697675058839570),(761,10551803340134145040398),(762,1135039063399415980),(763,9298240005718076661856),(764,13024518314303406080032),(765,1135039063399170220),(767,34155069282441135797829663),(769,134154512908402),(770,7158178972145177116786),(771,134705409581170),(772,134705409843314),(776,136901345615986),(778,4612203982417885093917),(780,940939013525403965817992208413),(781,9335151511563212128460),(782,139104933027954),(783,136905641074802),(784,986406529451376754),(785,9298167939323516395550),(788,136905372639346),(791,1017933926738903154),(792,124258706907271),(793,1139531664151781490),(794,129208187142258),(795,124259646742642),(796,124259109585010),(799,1121525514261569650),(803,1135044011469987955),(804,1135043461982617780),(811,1765477032278016054),(813,1121528814138409074),(814,8265123235304366096417),(815,129758144315506),(817,23879015370789649801011222),(821,119861197480051),(830,9187537018878160076914),(831,14508844018487257410486289),(833,120410953269362),(836,777500097263769101223275757627),(841,15089887040847405711394),(842,1135020364117450849),(844,3514655),(845,3547451),(847,3318029),(850,3416349),(851,927828388281180175),(852,990912325082046578),(855,1531950),(857,1581102),(858,3547423),(863,10551893420373096783894),(865,3186983),(866,8707854107418469433483),(868,3350823),(869,554663636010172039685301428257),(872,16644595799),(873,554663635604321152065554440225),(875,16712081581),(876,3481903),(878,3547439),(879,1017933926738862194),(880,1121530463406276722),(882,1711491561848471612),(884,3121473),(886,68312389324379838768627766),(887,16712081644),(888,8265006121920630620221),(892,1445717610041507888),(896,1139547610090455154),(898,3547457),(899,3219811),(903,14430052502),(906,132504641462417),(909,139104932823154),(912,96718677764131256539545629),(915,3514703),(917,120410952753266),(919,1099002568590942322),(921,1139547610761625714),(923,12802603372845937917984),(924,1139534962686836850),(931,3514721),(934,26296350451642499535708185),(937,1049459124130234482),(939,3383659),(941,1139534963089514610),(946,139104932823221),(950,139104932528242),(951,1117015865776390177),(953,4612122915974116933661),(956,8338910223695174844530),(958,3416445),(960,37783396411922745173442592),(962,7932820613957418115208),(966,1630427866926506058),(967,711652314142883979),(970,129206173646962),(977,16712081603),(979,510079659085119510680716787846),(982,990912327095312498),(984,1121525511576952946),(991,614091105937023891002551746674),(997,1597526),(1002,75264524164654729448095776),(1009,136905372377202),(1011,76473450488742895968469198),(1015,1139543211641249949),(1027,71032730763038616022532234),(1034,13087752306),(1037,10551893412126692425745),(1039,80273610948662),(1040,76473745668177119258583212),(1041,837749804301860922),(1045,927821796849270862),(1047,139104932921458),(1049,1008886590141939808),(1050,12987070831177367224352),(1051,136902151151730),(1053,129208186880114),(1054,1121520566325100658),(1060,309517351944682983435171766286),(1064,15168364751),(1068,869298094524858422),(1069,130306826453197),(1144,1080947480969355321),(1150,16644276252),(1186,1117024664017289336),(1187,3383583),(1188,2629919),(1191,96718234826095207838384153),(1193,10551947470165694996502),(1196,8264979067335235330075),(1198,3383599),(1200,13893189647),(1202,711647913545834526),(1205,6235720156976579199116),(1206,1058466873409683663),(1207,14430101706),(1209,1080987066475610142),(1215,11806425149669892284448),(1221,86441775180659589822799886),(1225,2031830),(1227,1139539913039519931),(1229,282280554095039643588122443794),(1234,10551974489564368805902),(1235,118211795427475),(1236,19647258443765338347929626),(1237,139104396075240),(1239,19647258394216945615552526),(1243,3383643),(1247,3416379),(1256,16644685902),(1259,14362869824),(1260,14362591262),(1261,66498483964537087903039633),(1262,16913186940),(1265,136354475982944),(1267,16644292638),(1269,837768498281513018),(1271,16644571200),(1273,16644833376),(1276,19647258394225192422604814),(1278,3416411),(1280,14430101646),(1284,139104395829424),(1290,19647110820264355939139598),(1292,14508844000472858901004302),(1295,139104932995265),(1296,3481969),(1297,1135030266030686301),(1305,7084382987553988771984),(1307,37783211921949166198521888),(1310,39216688545571643131650155491791970444),(1313,1855518784631537696),(1320,11142315338119445266446),(1321,19647258394225192691040270),(1329,1597614),(1335,32644945066126123295170586),(1336,139104060407989),(1339,3416427),(1345,1080943079768596527),(1356,120410617782426),(1359,16174620817),(1362,1080987068757311552),(1366,15680295474736128606282),(1370,1053944571010342955),(1371,27808651491856696322809878),(1373,123709823656081),(1376,11806479192865420607517),(1377,73752592532275843088703636),(1379,13356005721448725102666),(1381,16712081584),(1382,12986944727638752886807),(1384,10551803340134145040406),(1386,118211594543254),(1387,12765709902292852490266),(1390,1139539913509396685),(1392,5903665248452677296264),(1398,15100747921),(1401,9003002017000365203609),(1402,4612122915974116999197),(1404,14430126215),(1405,13893189767),(1410,15101288653),(1412,4612208486017445355549),(1414,16711958697),(1415,94904624852840169098043423),(1417,16712106225),(1429,129203219914782),(1433,1139544860908806301),(1434,9298240006267967611082),(1437,1445724207648178236),(1441,136905372827824),(1446,29319808829428677921341469),(1447,118211594150041),(1455,132506319511753),(1456,136904366022857),(1460,118210788843673),(1467,8855491110951476633678),(1468,15168250022),(1472,14429634695),(1477,138554640253129),(1478,129206508986507),(1479,120960977158219),(1483,14429708423),(1484,139104932995307),(1489,1085496717980852429),(1491,136904365957321),(1492,1139539913106604205),(1493,136904768495769),(1494,11806479192865622130720),(1497,9187523508080150651054),(1498,4564002723181297032928555589623839),(1506,16644915306),(1510,129207784562827),(1513,75264524164654729448087584),(1515,124259244040366),(1517,10551929453568162258958),(1521,1135039612953886923),(1522,76171182131329593450250374),(1524,9335174030106943537182),(1527,103916332540050),(1533,16711491737),(1534,98967590600758),(1536,15100780689),(1546,8707921672960638042284),(1547,79172421296182),(1551,9335174003716784775222),(1553,113259362263094),(1555,131956429406262),(1557,79171347406902),(1558,716150963417391158),(1565,131955220553782),(1566,131951059804214),(1567,981843547941068854),(1569,1080977172749623354),(1570,11806479192865420779552),(1572,117269494144196338226946082),(1579,7637596123391385321518),(1581,120960977551507),(1585,869298643206905910),(1588,932325396946477110),(1599,873796744135131270),(1607,124258102919302),(1610,124259244040358),(1612,1017931727178678406),(1614,19647258394225192691089440),(1615,136905573605529),(1616,127557778923686),(1617,136905372745894),(1623,1080977173152276544),(1624,1080987069697228864),(1626,1008893737302892598),(1630,1017931177355690118),(1632,1080987069696950302),(1633,12987070831177165439005),(1636,14631485530),(1637,927828392241012766),(1643,12765628834200420999194),(1644,8855094756801476567119),(1645,927843785403801658),(1647,810742502202261534),(1648,711647913545687070),(1655,995415378779332754),(1659,1139539913509134509),(1662,1080983771161567322),(1663,869295894763380881),(1684,15101075609),(1686,1843233),(1687,129207314800775),(1691,15101075601),(1699,13355929156955920621615),(1709,129203220398110),(1712,896308694488260742),(1715,128103306305670),(1718,32342344752912628957028366),(1719,124806650757288),(1724,990912328102273181),(1725,1058466323049701515),(1729,16174817449),(1730,86869069873182),(1731,16711688361),(1733,136905372745902),(1738,927840490828922958),(1744,1121528813534429352),(1757,11806425149670160719904),(1760,23878056036510077672480790),(1762,2398328957001978265617),(1772,16712081592),(1776,13892722823),(1786,16644784218),(1789,16174882992),(1794,8855491099955487432747),(1795,16913465468),(1797,10551974491763392094230),(1798,15771877406),(1800,16644522042),(1806,16644964464),(1812,9298275991627162722397),(1813,9298086840441269624910),(1816,8265069192108837552161),(1818,9298240005716868702286),(1820,940910601039015841510602686524),(1829,1058470170803527819),(1833,1053955570086527073),(1838,76171182140358783877128334),(1842,8043618171438351753274),(1850,15101075613),(1854,114852565058373786924490781),(1870,1302574),(1871,7084401006901038776476),(1874,856725236946700783730016108570),(1877,1761475),(1878,990912328303599755),(1884,777497073694557694128294322202),(1888,1414215499172503602),(1902,37782879758955350617096239),(1911,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576426 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9a02fc16d0225 0x6401b81cd02d6 0x540f78127006e 0x1ee2da800280d3) (w 0xed4042408b81b2 0xad41f080110ca6 0x6bc1a58099036a 0x49c0e580590356)) (q (w 0x104045801503de 0x734023806902da 0x164032849900b6 0x540f781270396) (w 0x1a40b680410116 0x21c02d81cd008e 0x72c02c81ab0202 0x7cc0e6806902da))) (q (q (w 0x22c00a81ef024e 0x166020805b008e 0x141421a81ed0161 0x49c01b81cd16d2) (w 0x1f4248896e80d3 0x16402f80690032 0x7bc0f981270116 0x540e6805b008e)) (q (w 0x666968041006e 0x42023c2e51db9 0x90202cc3dd07b6 0x5432786530e36) (w 0x17e264850080b7 0x276a034c0a1083d 0x269c28280b101e2 0x18203ec12301f2)))) (q (q (q (w 0x1c406780c709f2 0x12344b7807a80c3 0x269c00b80410162 0x5c0e6858900fa) (w 0x1e1203dc0f90246 0x41c01585071ac2 0xdc00a81cd00f6 0x5412a81230032)) (q (w 0x104045402b8032 0x17e561805e80f7 0x397453782fd083d 0x17c05884990bae) (w 0x116c1a683450296 0xab477780590022 0x32c3ca803d007e 0x13e403383a9018e))) (q (q (w 0x6ac365818502a2 0xec27b87cb039a 0x36471880410cba 0xdc01582e900e2) (w 0x6469681070bb6 0xee2da807b002a 0x4ec04c805b00c1 0xac1748041039a)) (q (w 0xec03d8107006e 0x6400a8d2d0bb6 0x33c133814c80b7 0x1b14065405f807a) (w 0x164008826f056a 0x141c21c80b100be 0x13dc3e581cd00b6 0xdc01582e900e2))))) (q (q (q (q (w 0x40407f807b020e 0x5469685db0076 0xac451e40598032 0xf401f80110162) (w 0xd7c27c80c70196 0xec07f810100b2 0x41c174807100f6 0x13dc3e58d2d0bb6)) (q (w 0x10401b8015039a 0x64024802b0032 0x1945704019802a 0x8640d082e9007e) (w 0x5e426881450c42 0x176c1cd8037039a 0x6400a81eb020e 0x1c400181ae8057))) (q (q (w 0x640e68175171a 0x5c407c80d08077 0x6401b82e90c0a 0x540f585db0736) (w 0x1e5403280c6807f 0xf2c1e38011007a 0xac1cd81cd0076 0xfc147810700e2)) (q (w 0xee00c80150bb6 0x9ac05884390955 0x7ac0e680cf0932 0x4401e86d30202) (w 0xc1af83cb078e 0x3c01b806d05da 0xfc03881750056 0x41c1cd80190bb6)))) (q (q (q (w 0xf2c01d85f5002a 0xbb4001835f079e 0xac007803700da 0x41c01f807102ea) (w 0xee00a85db0032 0xf401d8309019d 0xd7c1e583c70022 0x73403682ed0006)) (q (w 0x3c015839b006e 0xfc038801902ea 0xde00a81070bb6 0xee07f83c70351) (w 0xa1c031896b0021 0x5d408380710076 0x541cd85db007e 0x2c201ec1cd0032))) (q (q (w 0xc0808467086a 0xf2c0d781a900ee 0xdc032896b0022 0x5d4038803b007a) (w 0x640e6802b007e 0x7ac08385db0736 0xfb469685b5002a 0x1466c40118032)) (q (w 0x32644158823103e 0xfbc1f688330452 0x194c65a4015972e 0x4ac0b0850509aa) (w 0x17b40584019802a 0x7d438786ef0c8e 0x141400b84d50996 0x540958019063a)))))) (q (q (q (q (q (w 0x2540fb83ac802b 0x54166812700e2 0x19b413682aa8033 0x1ca015c0c71ace) (w 0x7d405b84c9032a 0x64076802b0106 0x25400383e903ee 0x54166812700e2)) (q (w 0x5606c809a800f 0xc4c00cc4270835 0x194c160841a8057 0x225400284c2806f) (w 0x54473887907ca 0x37641a48b12802b 0x20bc2d881368077 0x160c138403d8e36))) (q (q (w 0x106266883c807f 0x1660da81910001 0x244a02dc6290491 0x834363405f802a) (w 0x18e4ac890280c3 0x5c20c82250ba9 0x87410d82c4802f 0x2e0058cbc80cf)) (q (w 0x1f5c036c53708b9 0x1954664887310ca 0x1b43f840738096 0x19344f1889b121a) (w 0x13c436406d8096 0x1954615404f823a 0x282424580b080ef 0x1e4408482fd0e2a)))) (q (q (q (w 0x14dc20784b11c16 0x23f47088875103a 0x176c40a89f313de 0x21fa03dc1e3036a) (w 0x27cc4f788810f02 0x6d42ed8a23042a 0x1ec438407d83c6 0x1b40fa806b00fa)) (q (w 0x1ee0f181b50bb6 0x1fac4898537081d 0xcc101821f123a 0x1ab453b89bf00d6) (w 0x13a435886d900ce 0x37a019c1b50bb6 0x174018803f0282 0x21c420f80330b06))) (q (q (w 0x78c03d841f0126 0x6d42ed849b00da 0x2345fe403383ea 0x126c0ca86330fde) (w 0xec416189f280db 0x1ee4f7887f1c0e 0x7d4019806d1c22 0x6d41f8403383c6)) (q (w 0x37d40da876f0066 0x264c435838e8067 0x116c07288fc80db 0x27bc7038bc50186) (w 0x78c708802d00da 0x115a036c03303ea 0x15e42ad8b8b0da2 0x734008828504aa))))) (q (q (q (q (w 0x6d40fa802d00da 0x12a019cdf50066 0x1b6084811d00ba 0x274203ec1330ae5) (w 0x88c64a40338066 0x21e06c89928107 0x444c940338066 0xce0198e1c8117)) (q (w 0xce019851f13e5 0x30041b580430fe1 0x10e4a386fd15da 0xce01981950ae5) (w 0xca046c5d70b4d 0x2a41054033810e 0x2a61c4840c812b 0x2d6254836d0d26))) (q (q (w 0x21ca05fc62f1325 0x160c05f40c78ca6 0x92a05fc03303ea 0x78c43f40c980c2) (w 0x2da065c087128a 0x264a066c9930c9e 0x3460f180cf816e 0xcc0fa80cd0195)) (q (w 0x15042a1841a8197 0xcc0fa80d081a7 0x6e4084856681c3 0x54425987a90086) (w 0x33470e80d3028a 0x32c4e889931c22 0x27bc070803303ea 0x10e05082c88067)))) (q (q (q (w 0xce04580870065 0xfe2045c5370661 0x32e2eb80a19676 0x21b2070ccfd00c5) (w 0x38e438887919ae 0x3762072c9491b75 0x1b5c56580c51466 0xec0c440c58066)) (q (w 0x31401986d7153e 0x2a7c17e8da08077 0x179412140c59596 0x20ec03a8131161a) (w 0x1d62d581930b06 0x199a073c24509d9 0x2c207ac5bf06f6 0x19c12f40fb8c82))) (q (q (w 0x194c61d40678dba 0x31e01d80c701ff 0x554080c6550095 0x21ca089cc3b020b) (w 0x2b5a082c113020a 0x254c24e83570e6e 0x12bc49c80571316 0x1ba45d6411382d2)) (q (w 0x254c03683571c72 0x23bc1d8816900ae 0x33f462181130b26 0xec06381051876) (w 0x71443940578066 0x223c48180631236 0xec063810500ae 0x91c01e403b8066))))))) (q (q (q (q (q (q (w 0x18e42d86ee80af 0x219200cc4250031 0x17bc5fe40c78ca6 0x74c155837b1686) (w 0x4162d585ad1bb2 0x3f465182cb1595 0x44e2d583f11356 0xd8431680cb1685)) (q (w 0x376458981d30762 0xfc432980cb9102 0x31c01981b50226 0x19a40cb8e9e818f) (w 0x2cc26384f50bd2 0x2c40cc86410122 0x4b418040b3826e 0x29c462d8ba90452))) (q (q (w 0x2cc2f3846904a6 0x94a089c0fd026e 0x190c14182430bd2 0x10e433285a10b1e) (w 0x3f41f881130b62 0x2d840594113848e 0x31c07f40b395ba 0x3fe2d880b0818f)) (q (w 0x134440a80630625 0xd4c17b40638032 0x14cc1a0862d146e 0x8a42cb829701e6) (w 0x159c39586830212 0xec4074858309a2 0x12bc0da80571272 0x2a6434d8ec081d3)))) (q (q (q (w 0x28420d878306a6 0x3cc316861f0ce6 0x13442b386830b2e 0x23bc5bb80a18762) (w 0x160c0318c4301d2 0x6d405b862f00ae 0x18e01980c70076 0x146432a807710d9)) (q (w 0x12c01981b507e2 0x195461340c780c6 0x18e031804b018e 0x31e2598abb0f51) (w 0x78c32789d11c3a 0x3a64c981f50006 0x21e408bc29f0d65 0x47e438886d10ca))) (q (q (w 0x3a60fa802d01d2 0x264c70e80d3018d 0x7d40f180cd13a2 0x3a40fa80cf01d2) (w 0x14e430b8568818f 0x4cc05740e99612 0x49e4408d37143e 0x21ac28284c101d2)) (q (w 0x12c0e787d710e2 0x49a095c8650ca2 0x26fc4fe877d0c32 0x4ac08485870d5a) (w 0x1f5c328804b0cd6 0x73c435887110ca 0x12a093c0c70ca6 0x47c093865506ca))))) (q (q (q (q (w 0xaa08fc127005a 0x19ca015c4d1160a 0xd0c3168273011a 0xee42c1804f0dc2) (w 0x1df44df81571d72 0x6d435385f30d5a 0x2202027c8650fae 0x274027808d8726)) (q (w 0x107c015804b0caa 0x31c0da83e7030e 0x276329804f823e 0xcb41dc86170dc9) (w 0x307a08fc1cf0fae 0x47c44041279a6e 0x206c356877d024e 0x34dc0ab87910112))) (q (q (w 0x73c43688650fae 0x13e063804f013a 0xd641cc8b0f01c1 0x1b6402f827914a2) (w 0x24c35686b1137e 0x13c1f3841f0d7e 0x13fc6474089800a 0xc42c185dd07ce)) (q (w 0x33f2044c08900ba 0x197c5bb409d906a 0x1d0c2b882570bae 0x1ab44a384590efa) (w 0x14d455b84b50972 0x238447788e912a6 0x13c04488df11c6 0x2082044c0050cb2)))) (q (q (q (w 0x187414080510ac2 0x1c9c146831a80a3 0x24c52886db0d32 0x141c21886b3036a) (w 0xa2063c05f0212 0x2eac6ca820719fe 0x18445fd83810fbe 0x20a447787bd003a)) (q (w 0xd6c06388e311c2 0x424036810f06ba 0x14402780050112 0x2b2c62140298006) (w 0x20dc6c389eb05fe 0x223c44484b10f26 0xa60808029009e 0x13c4f981e30abd))) (q (q (w 0x30ea014c02900a3 0x37a036c87301ce 0xc402e814107ce 0xfc61d40898b06) (w 0x264c08b80150112 0x21b4438887300da 0x1db4440401590ca 0x13c014801480db)) (q (w 0x1e42014c653002b 0x30ec25885ab0ade 0x21cc0fa808990da 0x13c00a8029018f) (w 0x16a409b8b8e802b 0x112014c4310872 0x1162828507098e 0x12a070c24f0485)))))) (q (q (q (q (q (w 0x45e084811d0ace 0x351a093c653002a 0x4ae447891b0536 0x310c702859d14a1) (w 0x54423b812b095e 0x160c54c885b00be 0x15c00c83130afe 0x29dc36c84d10c5e)) (q (w 0x1ab4358804b137e 0x24c09381bd0caa 0x107c40a804f036a 0x194c028801507ce) (w 0x6e41168554824f 0x17c0a8847704f2 0x15fc2c18a9910b6 0x18bc02b80190626))) (q (q (w 0x107c40a81b509a2 0x45c080888907ce 0x13c0288653024e 0x13c0634051802a) (w 0x5402880cf00a2 0x13c02888730112 0x13e1148082802b 0xe04631820710b1)) (q (w 0x17e06c81b080a3 0x30400a4083802a 0x187c334408990d6 0x31e43582908183) (w 0x1460448d8700a1 0x1f5c27d8cc300d9 0x40469488728203 0x1f5c2f989470e86)))) (q (q (q (w 0x219400a80c700a2 0x1341c080c10096 0x3060418089036a 0x34a4439819100d9) (w 0x1341c080c110e2 0x219404181b50096 0x1b600a80d90112 0x18b429f83b90ce9)) (q (w 0x21ac01e86691102 0x1f5c70586ad0efa 0x224036838100a2 0x1e42028c08310ca) (w 0x207c25e80c19bc2 0x14cc56586a910f6 0x40628780970ae2 0x544266854b0a59))) (q (q (w 0x1ad40de81b9018e 0x186a063c1010e96 0x75c0c1861d08c6 0x15c466185331102) (w 0x382c4a387431596 0x1ed428780c70fae 0x1b443281b500a2 0x20c03f80970096)) (q (w 0xb9a028c0150112 0x60c3c8846f0812 0x10bc43d87b51576 0x39d401182a11a52) (w 0x1fc20f805110e6 0x540da809707ce 0x146036808910d6 0x1cc44085330425))))) (q (q (q (q (w 0x21942b5819108ba 0x232039c8710096 0xb43eb8879072e 0x1df403988731cea) (w 0x254c35689bf13fa 0x21ac041805110e2 0x364036808910ca 0x12a028c655002a)) (q (w 0x54028806d81b2 0x48c094804e802b 0x3b463f849480a3 0x1384323896c80e7) (w 0x20e07e82fa80ff 0x264008c01103f1 0x5a00ac0150113 0x3620e800d0026))) (q (q (w 0x5424b865500d9 0x5e00a8cc08027 0x5a036c4d30431 0x541f487fd000a) (w 0x5e00a84970026 0x972063c0150109 0x622080c701087a 0x16ac08c81178dae)) (q (w 0xaec1f840838106 0x48e16a841e8233 0x107a052c0a5083d 0xaec32d41278ba2) (w 0x4ae15d8c8e8253 0x107a096c2bb1829 0xaec6c541318f62 0x4f62a9841e8277)))) (q (q (q (w 0x37a0a0c2bb17ad 0xaec40340df8576 0x2ae055841e8287 0x107a0a3c631083d) (w 0xaec0ff41498a32 0x536170841e8297 0x2eca0a7c2bb03c9 0xaec53141618576)) (q (w 0x25604a841e82cb 0x107a0b4c449083d 0x32c20f4105820a 0x10e021841e8197) (w 0x3ee2d880fb0cd1 0xba005cd6f0015 0x27620b5c50f01b2 0x54595416d81b2))) (q (q (w 0x54288417187d2 0x5c69b83e90026 0x4c6c180828027 0x3a2009c0c702e2) (w 0x4c24b40178c2a 0x566588013802a 0x462041c19d04a9 0x3a743fe40c78026)) (q (w 0x34bc59a80a281d3 0x2fc04240a388de 0xccc06f40bf8026 0x37e2c1803100ba) (w 0x2a07dc0fb0cd9 0x1d94121816308de 0x1514059853d161a 0x2f4a005c00d0026)))))))) (q (q (q (q (q (q (q (w 0x524083400d8a6a 0x175c05640b39d3a 0x526267883c820f 0x2c20b8c14b0249) (w 0x1740a48473024e 0x51c09e8be500e6 0x160c5d380a30262 0x2054223817100e7)) (q (w 0x223a093c653017e 0x4f6009888300c6 0xec329814d0249 0x361409380131962) (w 0x23820a3c6530b7a 0x5403189150bfe 0x4c6c28127028e 0x49200ac6530b7a))) (q (q (w 0x3a7400a412781be 0x563298015024e 0x54016802b0249 0x5632980bf102a) (w 0x3c0a481430161 0x10a42fd812c801f 0x1de419384d9047a 0x2e9c039800f03ba)) (q (w 0x20542c184470146 0x39c0088014801f 0x70a00ac0bf0ca6 0x1a455240bf884e) (w 0xcc07441279402 0x221c32983930026 0x4f606c813c825b 0x19540178e9d0ffa)))) (q (q (q (w 0x4f4017412d825a 0x2ac66d413d8caa 0x225c447813d0ffa 0xbaa055c655005e) (w 0x2ed410a806b1cca 0x227400a88950026 0x8043fe406b911a 0x2224001857700d6)) (q (w 0xbc05580d90056 0x194c09686551c22 0x502035c897110e 0xbc66d80ab857e) (w 0x223c09e87fd0caa 0x1ae03588970ca6 0xbc096c02b0801 0x1ac327889b0caa))) (q (q (w 0x1ae00888870ca6 0x21600980330109 0x22a44eb8127195d 0x4c03141278026) (w 0x328426a8328827b 0x12940528123009e 0x15c01d843f03a2 0x4c0938655005e)) (q (w 0x194c74e88150c3a 0x5a44b2404f810a 0x15c0aa8e9d1016 0x194c74e804f13b2) (w 0x2ec04a404f810a 0x204c02b8a0106de 0x204c09e81251d3a 0x4c02788b1122a))))) (q (q (q (q (w 0x4404286531d3a 0x4640558124809f 0x13e02786530026 0x15e38d803d0005) (w 0x20540278655005e 0x246a027c0850ca6 0x3646574047808e 0x22a4052c9d7012b)) (q (w 0x133457940bb8026 0x18a08cc61f0a96 0x2ec009812381b2 0x25ca093c655005e) (w 0x3a7432a802f02d2 0x49e74e81271996 0xbc09381231025 0x2ec0098e9d0caa))) (q (q (w 0xec050862e8247 0xbc74e880b01b2 0x48c2fb891b04c2 0x13c03586530026) (w 0xee05d8085002a 0xbc02780d90d29 0x36472940a18caa 0x195401780a11dba)) (q (w 0xec05d806b05ca 0x187c07940a1802a 0x159c34180370b2e 0xa8c484862f09a2) (w 0x4f440980070fda 0x195401780d911d2 0x24b47028edd1506 0x1ac32980a11272)))) (q (q (q (w 0xec05d8085009e 0x11c4894037802a 0x5401d8037122a 0xde05d804f00d6) (w 0xda01dc1190591 0x3aac09640378022 0x194c0428655005e 0x2c201bc037008f)) (q (w 0x37ec1c5404f886e 0x40419e876c80d7 0x2f8c29740a18e02 0x4c00288828177) (w 0x18c07440f3806e 0x14017888f01b2 0x3cc01b80130caa 0x21401b80130166))) (q (q (w 0x18245a783848167 0x376458987e304ce 0x36403187fd1596 0x1954002802f111e) (w 0x4ec07e80f30026 0x5404280370166 0x2f4a002c0470022 0x88c65140118a7e)) (q (w 0x143fd40158452 0x3a7401bc0130066 0x1ce2238072808f 0x207a042c429017d) (w 0x129422182f301de 0x2164358097010a 0x21c422e85330e35 0x2194500804b010a)))))) (q (q (q (q (q (w 0x21ec62b800510e6 0x17c435807310e6 0x1bca059c005008e 0x14a43448459155a) (w 0xc5400e87d70342 0x133402086030afe 0x21d440e84270c3e 0x1461e401d90d6)) (q (w 0x21c400e8042817f 0x1a4500804b00b2 0x2cc44083b1017e 0x21ec432801310ce) (w 0x21ac039887910e6 0x484002804700be 0x1404c401d800a 0x1404c801c8087))) (q (q (w 0xd42518870803b 0x12c02f83931102 0x1fec01980d90046 0x7406187d710d6) (w 0x26474e80050026 0x1654065401d800a 0x164019812080b3 0x4c433801d0936)) (q (w 0x1404c800510ca 0x20404f8338803b 0x1934055804a80b3 0x21fc01b801d0c96) (w 0x52c0074069800a 0x27e5f782ce80e7 0x15c2059c0c70039 0x1dec25a80bf84ae)))) (q (q (q (w 0x33bc38d40c78e86 0x2f8c4b08a5281d3 0x3ce2d58acb05b2 0x406002801310cd) (w 0x1a400e805f00e5 0x27e04f832680e7 0x25c04280a7103d 0x2ac04f84e501d2)) (q (w 0x14034801d0166 0x21ec6168084813f 0x1ed40b58b4c810b 0x305c0fb81fb0fae) (w 0x29e43d88730396 0x2ae07680eb09c9 0x1cca053c0a710e1 0x1b541d48a77062e))) (q (q (w 0x29c040805914a6 0x27c07780850156 0x220402f80a10afe 0x2ad443c82e50456) (w 0x219443a887310f6 0x1a4002801310ce 0x16600e80730166 0x21c2039c13f00d1)) (q (w 0x2204094800d00fe 0x219c034801d00e6 0x1fe00288650026 0x1cc44083b101e5) (w 0x2194439807f156a 0x74002801310ce 0x5202cc06900b2 0x7c06440158f46))))) (q (q (q (q (w 0x36c0ad815d04b2 0x21e44d48a53193a 0x3c17283af156a 0x207443d80c30fae) (w 0x14009886710ca 0x1a402c80d9003a 0x17c073400f80be 0x1404c8069001e)) (q (w 0x762d88160801f 0x21cc00780051875 0xebc06d401f800a 0x2bb460083730fa2) (w 0xb946c28ce10fea 0x1ff43ff88050c96 0x3c00288171026 0x11c0098033003e))) (q (q (w 0x2ad40af89a88067 0x2dc06f83af10e2 0x7d44c982e50fae 0x4c43388650186) (w 0x7c0238033000a 0x2a019c00510f6 0x194402580130226 0x11e38784a28017)) (q (w 0xdc414e808f063d 0x185c3be8673023e 0xd0c02a86ad06da 0x11c0848ad1034a) (w 0x2bb43da800b1102 0xebc007886d10ea 0x1f5c0ab801310ce 0x1443287fb0186)))) (q (q (q (w 0x2e2de86510096 0x5e00b807d1101 0x219400588710cd6 0x12c00280c30fae) (w 0x5c438400b8ca2 0x2c07e8b610946 0x219401986510096 0x1400f80c30fae)) (q (w 0x2c42d8866c8017 0x58c576838508d2 0x4c401681930082 0x1bc0c740178b06) (w 0x1a7c4cd80d5031a 0x1a944df822f072a 0x9f4356837106da 0x1d3456881a504ee))) (q (q (w 0x2bb402581110f6a 0xebc43a881d016e 0x1f5c0ab801310ce 0x143c888650186) (w 0x22042c08220808f 0x13dc32b83930e0e 0x15606187d70cb2 0x15402580350119)) (q (w 0x5c43c804710e2 0x55c2e787910016 0x21b43fd87d7075e 0x4c43388650186) (w 0x7c019800f000a 0xebc07285f28017 0x30c3fd86a70fae 0x14009886710ca))))))) (q (q (q (q (q (q (w 0xac1b24017801e 0x7c00b800a8067 0x2c002887a8017 0x5e00e84a28017) (w 0xeac00780051845 0x138a005c00b003e 0x21b43c887d7156a 0x4c43388650186)) (q (w 0x21ea00fc00f000a 0x1443580050016 0x14432400b8086 0x140098104806b) (w 0xd408080cb0016 0x2a201ac00b000a 0x18c43940438952 0x40400780050026))) (q (q (w 0x251c1b08a42808f 0x1f5c1d785f31bb2 0x219c43280c30d4e 0x2c00780050026) (w 0xd601b8047006a 0x1fea01bc6d717d1 0x1404c8005006a 0x1e0038c2a806b)) (q (w 0x2c4c1a48bfb022d 0x8fc00580479bb2 0x7d400985ab1bb2 0x1c3eb404b8016) (w 0x21e455a845b0116 0x21c403d803f1d3a 0x21b443980d11326 0x14009886710ca)))) (q (q (q (w 0x2c0258035001e 0x12c068800a800f 0x3dc00f8e9c807f 0x3c01f802d032a) (w 0x264003804b006a 0x4a474e4007800a 0x2c01a804b000e 0x1c1de800a807f)) (q (w 0x14cc05d40558096 0x16ac02a888117a6 0x2c01a816f007e 0x21940098867000e) (w 0x220201fc0050132 0x21c42d5800d105e 0x1c025800b007e 0x264432801310ce))) (q (q (w 0xf2006c00510e6 0x220201fc0070096 0x1c005803f0022 0x264432801310ce) (w 0x1400687d710e6 0x2c00780748023 0xfe008804b000e 0x116c0458ab51d39)) (q (w 0x44438803f10f2 0xd4439800d0fae 0x21b4432801310ce 0x7a006c005001e) (w 0x12c1d58e9d0252 0x1c01a800d0132 0x1443580050016 0x12003c38d000b))))) (q (q (q (q (w 0xc84002400b87ca 0x3e1e48004801b 0x12008c6050009 0x5e400240138302) (w 0xd61d38004803f 0x1201fc3cf0009 0xfb4002404b8d5e 0x1661d2800480ab)) (q (w 0x1202fc3cd0009 0x1bb40024063932e 0x1be6bd800480d3 0x12039c75b0009) (w 0x3ab400240758f5a 0x1fe0d3800480f7 0x12042cd790009 0xadc002408b9c96))) (q (q (w 0x60038000811b 0x12003c44f0009 0xa24002408f99ee 0x27e1fa80048133) (w 0x12050c3250009 0x6c00240a79666 0x1b7c57c8038800b 0xa5a00dc4d1085a)) (q (w 0x134400d86490c6e 0xfea00dc6df0e5e 0x30c3eb8881077e 0x4664403990ce) (w 0x16a2000c02f13ba 0x141c38f843108c2 0x1bf40848053080e 0xb944bf8a1504a2)))) (q (q (q (w 0xd613980348153 0x16a2055c00b10cd 0x141c2188029187e 0x4ec0fa40298096) (w 0x2ee02580fd0167 0x38c40f807b0335 0x1304078810302a2 0x21e45c085050052)) (q (w 0x12c07e801d10da 0x1a1a014c73f0e52 0x2b443985d70266 0x9d41d48335095e) (w 0x42405c8a15135e 0xb9412f876b0052 0x743258875103a 0x1944017804b01fa))) (q (q (w 0x21e443d886d03ea 0x21442a7401d8156 0x1fec07e80bb003a 0x3642a7401d8ca6) (w 0x194c00e86a70053 0x24407f401d8096 0x26bc1b083a90cda 0x18c0228109142a)) (q (w 0x12bc03e8872808b 0x219c17280450cd6 0x21b42a7804b0016 0x1145cc887a808b) (w 0x1fec00e804b0d4e 0x760fa80290ca6 0x182022c2090589 0x8412c824b01ae)))))) (q (q (q (q (q (w 0x26bc0dd80a900a6 0xefc4a38a5313f2 0x30c01c87d70dfa 0x207428d84af10e6) (w 0xb9403387291102 0x1f5a010c86710ea 0x21cc06180390afa 0xbc0108871095e)) (q (w 0x2c43382e50ca2 0x16f4025886d10f6 0x2c023827e8043 0x8601085fd03ea) (w 0x19440fa8017005d 0x3f40258c3b10e6 0x1f5c0618c26802f 0x220400b88711092))) (q (q (w 0x2cc010887910da 0x12c353802101fa 0xa400e86530ff6 0x3e00782ce802f) (w 0xb6c16f80b509e1 0x7637e87430086 0x42c125827b0589 0x112010c10d0d92)) (q (w 0xb7c62486c30496 0xa41b68c448053 0x84021874b0e0a 0x1afc06b810d05be) (w 0x24c00e89470376 0x452010c01d12ba 0x20d449f4029895a 0x5a021c919121a)))) (q (q (q (w 0x7c1c340178b6a 0x14fc1df82a4808b 0x14e09d804a808f 0x111c00bc055002d) (w 0x174050812e80c3 0xc400b80638b06 0x1860308993002e 0x1a9a031c03100c5)) (q (w 0xbc1728a150caa 0x251c00e407b809a 0x24e443d8bdb142a 0x23a43e489211072) (w 0xbc03d85df122a 0x41c2d3407b809a 0x9cc14c83351442 0x2e44d786b10436))) (q (q (w 0x5c04986bf1b82 0x21b203ec04b05ca 0x23c2048c7bd06ce 0x32c403d809100fa) (w 0x1346ad80610096 0x4a41cd801700c6 0x264c00b804b0cb2 0xa9a030c01700c6)) (q (w 0x2c340a7867d0b62 0x1062c1804b0082 0x264c03dc017005a 0x18600b806300c2) (w 0x32ba031c4af0009 0x22a400b89ef01ce 0x1f0c15e887280fb 0xef400282e5095e))))) (q (q (q (q (w 0x2a60258093002e 0x2a42ff8c3b13e5 0x2a600b80050096 0x274201ec0170079) (w 0x15e00b80a900ae 0x182c6fd81370fcd 0x13443e682bd05b2 0x274404980b7019a)) (q (w 0x2a60258017077a 0x10e45af86090a01 0xb74053c0a70716 0x37d46b688fd007e) (w 0x274404980a903fa 0x15c1de89f3178a 0x27a02bc0170096 0x2a7c06285710a66))) (q (q (w 0x143c4a38c3b0e86 0x1ed443981bd00ee 0x195430e86a710da 0x15c017804d1326) (w 0xe6c0258061002e 0x17fc613405780fa 0x1de0258017000a 0x9fc04fc0930179)) (q (w 0x17f40258acb05b2 0x744a389a48153 0x27c49387cd107e 0x20d200ec0930c9e) (w 0x8443885170bf2 0x21d43da80b710fe 0x2f14703801d103a 0x1dc054836b13e6)))) (q (q (q (w 0x1e3a00ec04b002e 0x1de2b385b7011a 0x1dc2c982570139 0x6e425c8151096a) (w 0x1c0c4a3877d0e8e 0x38d44a786fd0dfe 0xe6c00b804b000a 0x23bc47088e300fa)) (q (w 0x193c3de810f00c2 0xc24155408d90da 0x1e6c0468acb0b56 0x2744048810f1b8a) (w 0x12c00e87bd10da 0x15c03e839b00c2 0xdc413a80b4803b 0x251c50a80b90e86))) (q (q (w 0x1ed443981bd0042 0x207443a86a710da 0x1344ee809b0caa 0x18402b801d005e) (w 0x7603e839b0096 0x8600b83bd1981 0x113202bc01700c5 0x18e26880770026)) (q (w 0x147428a80dd0be1 0x188c18188351d4a 0x1d1c25480631012 0xff437e8703136e) (w 0x206402b8acb05b2 0x18400b89e70042 0x202c402880d0736 0x1ebc03e87fb06ce))))))))) (q (q (q (q (q (q (w 0x7600e89d9003a 0x74010c017071d 0x5c01989ee80af 0xefc60088fc80c7) (w 0xb645658e070f52 0x27c0ec8dc5000a 0x9c1b3864f0bfe 0x1f5a013c0170096)) (q (w 0x2dc06188711092 0x24c01388791102 0x2742013c0170096 0x15c03180270066) (w 0x74030801702b2 0x15e00b8392804f 0x277401c87210049 0x1f5c4a386fd00ae))) (q (q (w 0x195435380c3037a 0xbc02689d71326 0x22400e804b004e 0x279c01989d8804b) (w 0x15400e8025002e 0x5c0698144803b 0x2de4070812a804b 0x18e4047847d086e)) (q (w 0x5c02585830e72 0x4d42218558804f 0x1cc5e6808f0022 0x7400b8583004e) (w 0xce06c801c804f 0x3c3b683b50709 0xcc4c98027002e 0xcc4c9801d027e)))) (q (q (q (w 0xe62c180a2804f 0x2b1c2998757018d 0x1a4114857f0d52 0x11422c84b91bc2) (w 0x1dcc25e87d70f22 0x2204172816b0bb2 0x1ed443d887310f2 0x25c32c812510ea)) (q (w 0x275c02580170072 0xe600e80270066 0x1f5c1df84870181 0x19540618881103e) (w 0x1d44eb89d90096 0x25c01c8023085e 0xcc026802f004e 0xcc0008017003a))) (q (q (w 0x2f8c0224023804e 0x21cc0b58af50fae 0xbc32a89dd0f6a 0x16ac06c8dd906c2) (w 0xce00b804b0252 0x2f8c03a8afb0029 0x4a45c585ab085e 0xcc04b80170096)) (q (w 0x8c01380d913ae 0x7406c8001003a 0x18e40274023804e 0x5c02580110256) (w 0x341328134804f 0x110c3bc8635042e 0x21a004c0270012 0x154024801d0046))))) (q (q (q (q (w 0x134454c8312801b 0x3200cc0170032 0x5c020400d8016 0xc40378010803b) (w 0x5c2c184d10776 0x7600e80119326 0x2c45f2846d0cf9 0x18fc01880a117f6)) (q (w 0x400b8583001a 0x160c22386e10c3e 0x2852011c017003a 0x198a013ca1906aa) (w 0x52c28f403388b2 0x12c4c989f31c3a 0x12a011c023002e 0xe601180170252))) (q (q (w 0x1efc21880330115 0xc405081090256 0x12c4c989d100ba 0x5c2c180390046) (w 0x2e8c5e680088063 0x160c04c80310282 0x8c00e80170096 0x4403d80099c1a)) (q (w 0x5c1ef800c8023 0x5c008802c803b 0x52004c0890012 0x1cac03680190026) (w 0x275c008c017001a 0x5c03c4015814a 0x20401d4019803e 0x5600a88a88047)))) (q (q (q (w 0x42408e8567005d 0x38ac15288ee805b 0x1425788e7097e 0xf4025801701b2) (w 0x3644704031824a 0xb94130809f005e 0x12c0188033922a 0x5c3038b128063)) (q (w 0xc400881248073 0x4400c81248023 0x8a008c009002a 0x1e3200ac00d002e) (w 0x19c22c80690eba 0x25c00a80451bc2 0x1f5c25e8c3b0f22 0xb9444085d9008e))) (q (q (w 0x21e443a887b007a 0x1f5200ac0170096 0x35ba011c53f077e 0x14c565805b0612) (w 0x3400b85ab01ea 0x19fc1d480348063 0xd602582e3090e 0x2b342998be30109)) (q (w 0x1e44208874b006a 0x8c3eb801f0062 0x16ac01c803d1102 0x21d440e801500a6) (w 0x2dc017804b10ce 0x240088873002e 0x13ac16b81248023 0x20bc2d880b10c6e)))))) (q (q (q (q (q (w 0x158402f87330926 0x3c30e8c9f0856 0x200ac017001a 0xd600888a9012a) (w 0x27c3ef804711cd 0x36400282e50d2a 0x54000804b002e 0xa9448a40398012)) (q (w 0xe448d86f11226 0x5401a804b1446 0xbba01cc0090022 0x12f4152879b0752) (w 0x164c03f88e71056 0xc1728695013e 0x36400e80050aca 0x40258017001a))) (q (q (w 0xe40198009002a 0x240258015006a 0x36400040038022 0xc00b80e6800b) (w 0x561ce80268007 0xd842d286f912fd 0xd442eb80fb105e 0x327c215805f0e66)) (q (w 0x5c006800f0c3a 0x3e025887b05ca 0x9e00080d910d9 0x219c43d800f095e) (w 0x5c417400f8012 0x1e4425880268067 0x3c2d580330062 0xe008800310e6)))) (q (q (q (w 0x3e001816d1981 0x2012008c01913b1 0x1e2c00884b1000a 0x206401187d10062) (w 0x202c3ff800f006e 0x164f780038006 0xb944e8845f0029 0x144c98e1d0bfe)) (q (w 0x2b52007c04b0006 0x194634805109aa 0x3400b896f1402 0x30ec25e87911326) (w 0xc007887310f6 0x1642cd823a801f 0x1a1a008c01709a2 0x1c20d85ed0a9a))) (q (q (w 0x134400881670c06 0x3c0018993002e 0xfc201806a800f 0x27c6b682d90fe2) (w 0x37d432789d10126 0x12c06c89f3178a 0xc004800d002e 0x264c0038005001e)) (q (w 0x100c05340058006 0x21b46b687d7007e 0x12c0fe80d90d4e 0x2443c8017001a) (w 0x21cc003899310e2 0x160078003000a 0x183c29985d7017d 0x1ab43be8753028a))))) (q (q (q (q (w 0x2b02003c9470e86 0x38a41df8cc3066e 0x1c0a8801f11fa 0x251c35286fd0e86) (w 0x20fc4938e070d5a 0x1afa003c2d9019a 0x12a42568007005a 0x27bc4f989d1013e)) (q (w 0xc00780050096 0xc4c980d9002e 0x1e0018017019e 0x10c25484df0051) (w 0x251c4fe87430a3a 0x14ec49385350d5a 0x4e4025809308b6 0x14d432784f7001a))) (q (q (w 0x3c06c89d0801f 0x27cc5e28df51c0e 0x2400280070006 0x207a007c0031326) (w 0x6b403880f90aca 0x1e440a88205035e 0x1a9c43684b106d2 0x36429a800d0096)) (q (w 0x264c438801703fa 0x1e041d483bf0fae 0x21fc44088710a6a 0x3c433887310f2) (w 0xc0048005000e 0xe044800313ce 0xc02b89930042 0x12dc273824c800b)))) (q (q (q (w 0x39f40a986730976 0xe7c43d811b0bb2 0xefc36b8783090e 0x1f5c4408bfd0822) (w 0x21d406188790f22 0xbc4eb8655103a 0x24025802b15da 0x2fec00b8611000a)) (q (w 0x1002003c003001a 0x40038003002e 0x8a2000c005000e 0x159400e80250026) (w 0x264c00680170036 0x400280030012 0xc06c801706ca 0x2ba000c0011326))) (q (w 0x1b5c4ec839101b2 0x5c3088bfb19be 0x44f3800d15da 0x20c00140018006) (w 0x2c02a8001001a 0x4b02ca 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h59 h91 h95 h108 h115
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2576426 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3967,(R u1 Z8 1),(R u1 Z8 1)⟩,Z812,(R u95 Z1634 95),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z300,(R Z4049 u91 91),Z300,Z300⟩,Z1046,Z1905,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z498,Z4123,Z498,Z498⟩,Z1223,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3617⟩,⟨Z664,Z1439,(R Z2512 u51 51),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3985,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),Z2948⟩,⟨⟨Z336,Z4066,Z336,Z336⟩,(R u18 Z1088 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3424⟩,⟨⟨Z539,Z4145,Z539,Z539⟩,Z1268,(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z714,Z1478,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨Z187,Z4014,Z187,Z187⟩,(R u82 Z914 82),Z1790,Z3003⟩,⟨⟨Z385,Z4083,Z385,Z385⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3496⟩,⟨Z599,(R u82 Z1322 82),Z2356,Z3756⟩,⟨(R u95 Z756 95),Z1526,(R (R Z2721 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),Z1877,(R u59 Z3081 59)⟩,⟨⟨(R u65 Z434 65),Z4105,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,(R u34 Z2125 34),Z3560⟩,⟨Z630,Z1394,Z2376,Z3823⟩,⟨Z787,Z1548,Z2781,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,Z1644,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z309,Z4053,Z309,Z309⟩,Z1058,(R u40 (R u34 Z1918 34) 40),Z3317⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z669,(R Z1443 u91 91),(R u34 (R u18 Z2557 18) 34),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z345,Z4070,Z345,Z345⟩,(R u82 Z1107 82),(R u40 Z2013 40),Z3458⟩,⟨⟨Z547,Z4150,Z547,Z547⟩,Z1286,(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨Z718,Z1500,(R Z2671 u51 51),Z3916⟩⟩,⟨⟨⟨Z194,Z4019,Z194,Z194⟩,Z934,Z1799,Z3017⟩,⟨⟨(R Z402 u104 104),Z4090,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u95 Z1157 95),Z2093,Z3506⟩,⟨(R Z613 u108 108),(R u82 Z1329 82),Z2361,Z3763⟩,⟨(R u95 Z767 95),Z1533,Z2732,Z3936⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4036 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),Z1886,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R u34 Z2137 34),Z3575⟩,⟨Z634,Z1401,Z2380,Z3830⟩,⟨Z792,(R u127 (R u95 Z1589 95) 127),Z2788,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,Z820,(R u34 (R u1 Z1666 1) 34),Z2912⟩,⟨⟨Z317,Z4057,Z317,Z317⟩,Z1070,(R u98 Z1938 98),Z3327⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,Z1231,Z2233,Z3639⟩,⟨Z695,Z1455,(R u98 (R u82 Z2583 82) 98),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),Z1746,Z2978⟩,⟨⟨Z350,Z4075,Z350,Z350⟩,(R u82 Z1115 82),(R u40 Z2020 40),Z3464⟩,⟨⟨(R Z561 u91 91),Z4160,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u18 Z1296 18),(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z722,Z1504,(R u115 Z2681 115),Z3921⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4023,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u115 Z962 115),(R u98 Z1828 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R u95 Z1166 95),Z2102,Z3527⟩,⟨Z618,Z1337,Z2365,Z3773⟩,⟨Z779,Z1538,(R Z2749 u119 119),Z3940⟩⟩,⟨⟨⟨Z275,(R Z4040 u91 91),Z275,Z275⟩,(R u82 Z1012 82),Z1893,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,(R u98 Z2160 98),Z3591⟩,⟨Z650,Z1411,(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z796,(R u95 (R Z1600 u91 91) 95),Z2795,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3980,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z828,(R u98 (R u65 Z1692 65) 98),Z2922⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,(R u18 Z1081 18),(R Z1955 u104 104),Z3337⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,Z1247,Z2247,Z3661⟩,⟨Z704,(R (R Z1473 u31 31) u61 61),(R u115 Z2630 115),Z3905⟩⟩,⟨⟨⟨Z175,Z4009,Z175,Z175⟩,(R u82 Z907 82),(R u115 Z1780 115),Z2995⟩,⟨⟨(R u40 Z362 40),Z4079,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1126,(R u40 Z2028 40),Z3489⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,(R u18 Z1303 18),Z2339,Z3735⟩,⟨(R (R Z747 u31 31) u47 47),Z1510,Z2693,Z3925⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),Z1852,Z3071⟩,⟨⟨(R u1 Z420 1),Z4101,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,Z2112,Z3540⟩,⟨Z622,(R u59 Z1356 59),Z2370,Z3803⟩,⟨Z783,Z1542,Z2755,Z3945⟩⟩,⟨⟨⟨Z287,(R Z4045 u91 91),Z287,Z287⟩,Z1038,Z1900,Z3220⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,Z1215,(R u59 Z2173 59),Z3602⟩,⟨Z654,Z1433,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3868⟩,⟨Z807,(R (R Z1629 u31 31) u64 64),Z2804,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3968,(R u1 Z9 1),(R u1 Z9 1)⟩,Z813,(R u95 Z1637 95),Z2898⟩,⟨⟨Z302,Z4050,Z302,Z302⟩,Z1048,(R u40 (R u34 Z1906 34) 40),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,Z1224,(R (R Z2218 u108 108) u111 111),Z3618⟩,⟨Z665,Z1440,(R u115 Z2525 115),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),Z2958⟩,⟨⟨Z341,Z4067,Z341,Z341⟩,(R u18 Z1095 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3451⟩,⟨⟨Z542,Z4146,Z542,Z542⟩,Z1271,(R (R Z2302 u47 47) u61 61),Z3682⟩,⟨Z715,(R u95 Z1484 95),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4016,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u115 Z1791 115),Z3004⟩,⟨⟨Z391,Z4084,Z391,Z391⟩,(R (R Z1154 u31 31) u55 55),Z2070,Z3498⟩,⟨Z605,(R u82 Z1323 82),Z2357,Z3758⟩,⟨(R u95 Z758 95),Z1528,(R (R Z2722 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),Z1880,Z3112⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u34 Z2131 34),Z3561⟩,⟨Z631,Z1395,Z2377,Z3826⟩,⟨Z789,Z1551,Z2782,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,(R Z1658 u128 128),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z310,Z4054,Z310,Z310⟩,Z1059,(R u34 Z1923 34),Z3318⟩,⟨⟨Z513,Z4130,Z513,Z513⟩,Z1228,Z2224,Z3633⟩,⟨Z670,(R Z1445 u91 91),(R u34 (R u18 Z2560 18) 34),Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z891 18),(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z346,Z4071,Z346,Z346⟩,(R u82 Z1109 82),(R u40 Z2014 40),Z3460⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1288,(R Z2324 u111 111),Z3690⟩,⟨Z719,Z1501,(R u115 Z2678 115),Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z941 u51 51),(R u40 (R u34 Z1800 34) 40),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z403 u104 104),Z4093,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u95 Z1160 95),Z2094,Z3521⟩,⟨(R Z614 u108 108),(R u82 Z1331 82),Z2362,Z3764⟩,⟨(R Z772 u111 111),Z1534,Z2736,Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4037 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),Z1887,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4111,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,(R u98 Z2148 98),Z3579⟩,⟨Z645,Z1404,Z2435,Z3832⟩,⟨Z793,(R u127 (R u95 Z1594 95) 127),Z2789,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3977,(R u65 Z30 65),(R u65 Z30 65)⟩,Z821,(R u34 (R u1 Z1668 1) 34),(R u59 Z2914 59)⟩,⟨⟨Z320,Z4058,Z320,Z320⟩,Z1072,(R u98 Z1948 98),Z3328⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,Z1234,Z2236,Z3641⟩,⟨Z701,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),(R Z1770 u51 51),Z2989⟩,⟨⟨Z351,Z4076,Z351,Z351⟩,(R u82 Z1119 82),(R u40 Z2021 40),Z3465⟩,⟨⟨(R Z562 u91 91),Z4161,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u18 Z1297 18),Z2329,Z3726⟩,⟨Z723,Z1506,(R u115 Z2682 115),Z3922⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z964 u91 91),(R u98 Z1829 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4098,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1169 95),Z2103,Z3536⟩,⟨Z619,(R u59 Z1345 59),Z2367,Z3774⟩,⟨Z780,Z1539,(R (R Z2750 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨Z277,(R Z4041 u91 91),Z277,Z277⟩,Z1023,Z1894,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4115,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1210,(R u98 Z2161 98),Z3594⟩,⟨Z651,Z1413,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3852⟩,⟨Z797,Z1606,Z2799,Z3960⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),(R u59 Z2928 59)⟩,⟨⟨Z333,Z4063,Z333,Z333⟩,(R u18 Z1082 18),Z1958,Z3339⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,Z1248,Z2276,Z3665⟩,⟨Z707,(R u95 Z1474 95),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨Z176,Z4010,Z176,Z176⟩,(R u82 Z909 82),Z1781,Z2997⟩,⟨⟨Z380,Z4080,Z380,Z380⟩,Z1129,(R u40 Z2030 40),Z3491⟩,⟨⟨Z593,Z4165,Z593,Z593⟩,(R u18 Z1306 18),Z2341,Z3738⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,Z2699,Z3927⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4029,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z981 18),Z1866,(R u59 Z3073 59)⟩,⟨⟨(R u1 Z423 1),Z4102,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1184,Z2115,Z3542⟩,⟨Z624,(R u59 Z1357 59),Z2371,Z3806⟩,⟨Z784,Z1545,Z2761,Z3946⟩⟩,⟨⟨⟨Z288,(R Z4046 u91 91),Z288,Z288⟩,Z1039,Z1901,Z3221⟩,⟨⟨Z489,Z4120,Z489,Z489⟩,Z1217,(R u59 Z2180 59),Z3613⟩,⟨Z657,Z1436,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3873⟩,⟨Z808,(R (R Z1630 u31 31) u64 64),Z2805,(R Z3964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3969,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,(R u95 Z1638 95),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z305,Z4051,Z305,Z305⟩,Z1053,(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4126,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1225,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3619⟩,⟨Z667,(R Z1441 u91 91),Z2539,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3988,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z342,Z4068,Z342,Z342⟩,Z1100,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3452⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,Z1280,Z2307,Z3684⟩,⟨Z716,(R u95 Z1485 95),Z2647,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4017 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,Z917,(R u115 Z1792 115),Z3007⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z3500⟩,⟨Z608,(R u82 Z1325 82),Z2358,Z3759⟩,⟨(R u95 Z762 95),Z1530,(R (R Z2724 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4034 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),Z1881,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,(R u34 Z2132 34),Z3572⟩,⟨Z632,Z1399,Z2378,Z3827⟩,⟨Z790,(R u127 (R u95 Z1583 95) 127),Z2783,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3973,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,Z1659,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z314,Z4055,Z314,Z314⟩,Z1065,(R u98 Z1936 98),Z3319⟩,⟨⟨Z517,Z4131,Z517,Z517⟩,Z1229,Z2229,Z3635⟩,⟨Z692,Z1447,(R u34 (R u18 Z2561 18) 34),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3995,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z894 18),(R u98 Z1742 98),Z2965⟩,⟨⟨Z347,Z4072,Z347,Z347⟩,(R u82 Z1113 82),(R u40 Z2016 40),Z3462⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨Z720,Z1502,(R u115 Z2679 115),Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4021,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u115 Z950 115),(R u40 (R u34 Z1810 34) 40),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z404 u104 104),Z4094,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1161,Z2096,Z3524⟩,⟨(R Z616 u108 108),(R u82 Z1332 82),Z2363,Z3765⟩,⟨Z777,Z1535,(R (R Z2747 u119 119) u125 125),Z3938⟩⟩,⟨⟨⟨Z244,(R Z4038 u91 91),Z244,Z244⟩,(R u82 Z1010 82),Z1888,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,(R u98 Z2151 98),Z3582⟩,⟨Z646,Z1406,(R u40 Z2450 40),Z3847⟩,⟨Z794,(R u127 (R u95 Z1595 95) 127),Z2793,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,Z822,(R u34 (R u1 Z1669 1) 34),(R u59 Z2915 59)⟩,⟨⟨Z328,Z4060,Z328,Z328⟩,Z1075,(R u98 Z1949 98),Z3333⟩,⟨⟨Z524,Z4137,Z524,Z524⟩,Z1235,Z2241,Z3642⟩,⟨Z702,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),Z1777,Z2992⟩,⟨⟨Z352,Z4077,Z352,Z352⟩,(R u82 Z1120 82),(R u40 Z2025 40),Z3467⟩,⟨⟨(R Z563 u91 91),Z4162,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u18 Z1299 18),Z2332,Z3730⟩,⟨Z724,Z1507,Z2690,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4025,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,(R u98 Z1841 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z414 1),Z4099,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1172 95),Z2106,Z3538⟩,⟨Z620,(R u59 Z1350 59),Z2368,Z3800⟩,⟨Z781,Z1540,(R (R Z2752 u119 119) u125 125),Z3943⟩⟩,⟨⟨⟨Z281,(R Z4042 u91 91),Z281,Z281⟩,Z1027,Z1898,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,Z1212,(R Z2166 u108 108),Z3595⟩,⟨Z652,Z1418,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3854⟩,⟨Z804,Z1617,Z2801,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3983 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),Z2946⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,(R u18 Z1083 18),(R u40 Z1962 40),Z3341⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3668⟩,⟨Z712,(R u95 Z1475 95),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R u82 Z910 82),(R u115 Z1782 115),Z2998⟩,⟨⟨Z382,Z4081,Z382,Z382⟩,Z1135,(R u40 Z2031 40),Z3493⟩,⟨⟨Z594,Z4166,Z594,Z594⟩,(R u82 Z1316 82),Z2343,Z3739⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,Z2700,Z3928⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z985 18),Z1874,(R u59 Z3074 59)⟩,⟨⟨(R u1 Z424 1),Z4103,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1186,Z2116,Z3543⟩,⟨Z626,(R u59 Z1361 59),Z2374,Z3809⟩,⟨Z785,Z1546,Z2762,Z3948⟩⟩,⟨⟨⟨Z293,(R Z4047 u91 91),Z293,Z293⟩,Z1043,Z1903,Z3222⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,Z1218,(R u59 Z2186 59),Z3614⟩,⟨Z659,Z1437,(R (R (R Z2487 u104 104) u108 108) u128 128),Z3874⟩,⟨Z810,(R (R Z1631 u31 31) u64 64),Z2859,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,(R u95 Z1640 95),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z308,Z4052,Z308,Z308⟩,Z1057,(R u40 (R u34 Z1917 34) 40),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4128,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1226,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3620⟩,⟨Z668,(R Z1442 u91 91),(R u34 (R u18 Z2551 18) 34),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z344,Z4069,Z344,Z344⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),Z3456⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,(R Z1282 u91 91),Z2309,Z3686⟩,⟨Z717,(R Z1498 u125 125),Z2665,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z191 u66 66),(R Z191 u66 66)⟩,Z922,Z1794,Z3016⟩,⟨⟨(R Z401 u104 104),Z4086,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1156,Z2091,Z3505⟩,⟨Z612,(R u82 Z1328 82),Z2359,Z3762⟩,⟨(R u95 Z764 95),Z1532,(R (R Z2726 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4035 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),Z1882,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,(R u34 Z2134 34),Z3574⟩,⟨Z633,Z1400,Z2379,Z3829⟩,⟨Z791,(R u127 (R u95 Z1588 95) 127),Z2787,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,Z819,(R u34 (R u1 Z1663 1) 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,Z1069,(R u98 Z1937 98),Z3325⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,Z1230,Z2230,Z3637⟩,⟨Z694,Z1453,(R u98 (R u82 Z2577 82) 98),Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),Z2966⟩,⟨⟨Z349,Z4074,Z349,Z349⟩,(R u82 Z1114 82),(R u40 Z2019 40),Z3463⟩,⟨⟨(R Z559 u91 91),Z4159,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z721,Z1503,(R u115 Z2680 115),Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4022,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u115 Z953 115),(R u40 (R u34 Z1811 34) 40),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z405 u104 104),Z4095,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u95 Z1163 95),Z2100,Z3525⟩,⟨(R Z617 u108 108),(R u82 Z1334 82),Z2364,Z3767⟩,⟨Z778,Z1536,(R (R Z2748 u119 119) u125 125),Z3939⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4039 u91 91),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1011 82),Z1892,Z3177⟩,⟨⟨(R u65 Z449 65),Z4113,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,(R u98 Z2152 98),Z3589⟩,⟨Z648,Z1407,(R u40 Z2453 40),Z3848⟩,⟨Z795,(R u127 (R u95 Z1599 95) 127),Z2794,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z823,(R u98 (R u65 Z1689 65) 98),(R u59 Z2916 59)⟩,⟨⟨Z330,Z4061,Z330,Z330⟩,Z1076,(R u98 Z1950 98),Z3335⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1236,Z2242,Z3644⟩,⟨Z703,(R (R Z1471 u31 31) u61 61),(R u115 Z2623 115),Z3904⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,(R u82 Z906 82),(R u115 Z1778 115),Z2994⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,(R u82 Z1121 82),(R u40 Z2027 40),Z3488⟩,⟨⟨(R Z564 u91 91),Z4163,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u18 Z1302 18),Z2333,Z3733⟩,⟨Z735,Z1509,Z2691,Z3924⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),(R (R Z1850 u104 104) u108 108),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨(R u1 Z417 1),Z4100,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1178 u119 119),Z2109,Z3539⟩,⟨Z621,(R u59 Z1351 59),Z2369,Z3801⟩,⟨Z782,Z1541,Z2753,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z282,(R Z4043 u91 91),Z282,Z282⟩,Z1032,Z1899,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,Z1213,Z2170,Z3596⟩,⟨Z653,Z1432,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3866⟩,⟨Z805,(R (R Z1628 u31 31) u64 64),Z2802,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3984 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2947⟩,⟨⟨Z335,Z4065,Z335,Z335⟩,(R u18 Z1087 18),(R (R Z1984 u47 47) u55 55),Z3378⟩,⟨⟨Z536,Z4144,Z536,Z536⟩,Z1267,(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨Z713,(R u95 Z1476 95),(R (R u115 Z2644 115) u123 123),Z3908⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R u82 Z912 82),(R u115 Z1789 115),Z3001⟩,⟨⟨Z384,Z4082,Z384,Z384⟩,(R (R Z1151 u31 31) u55 55),(R u40 Z2034 40),Z3495⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,(R u82 Z1319 82),Z2345,Z3741⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2710,Z3929⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),Z1875,(R u59 Z3075 59)⟩,⟨⟨(R u1 Z426 1),Z4104,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1187,(R u34 Z2119 34),Z3553⟩,⟨Z628,(R Z1362 u31 31),Z2375,Z3816⟩,⟨Z786,Z1547,Z2776,Z3949⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4048 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1044,Z1904,Z3223⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,Z1222,Z2211,Z3615⟩,⟨Z663,Z1438,Z2488,Z3875⟩,⟨Z811,(R u95 Z1633 95),(R u40 Z2875 40),Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
