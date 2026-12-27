import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597530) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 15906480269) (lf 3424537)) (node (lf 86321394720907) (lf 35737416622097) (lf 16443482325) (lf 3359067)) (node (lf 14161240211) (lf 35737953558553) (lf 1035953273856082082) (lf 100065759117336)) (node (lf 1302559) (lf 696397) (lf 1085497268139327664) (lf 16107462768))) (node (node (node (lf 1543626759) (lf 13825253454) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 62127843434573) (lf 3326245)) (node (lf 43432789794827) (lf 132504104607919) (lf 66526963769369) (lf 3244397)) (node (lf 100615985504407) (lf 136902151184565) (lf 127558852821158) (lf 95667980976156)) (node (lf 12953313425) (lf 127007486189767) (lf 942183) (lf 15369355310))) (node (node (node (lf 40133852209159) (lf 126458870415456) (lf 40133852209159) (lf 40133852209159)) (lf 11879686315) (lf 132506252353743) (lf 3277117)) (node (lf 113811198697611) (lf 819754100241744018) (lf 51133398212635) (lf 3449251)) (node (lf 10330428896601853558792) (lf 68723570860077) (lf 8855486620552901755048) (lf 100066161770526)) (node (lf 1008911880251703440) (lf 15638012103) (lf 1121530463204868280) (lf 131953610063926))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 63228026200147) (lf 3162439)) (node (lf 11879456911) (lf 9002857885867424759956) (lf 68725987057693) (lf 105562780467216)) (node (lf 50031738724379) (lf 175926222979120) (lf 16175177933) (lf 12214255651)) (node (lf 1417385) (lf 927853687049044106) (lf 3547567) (lf 1015866)))) (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 1504246261309063182) (lf 3522845)) (node (lf 112710479093899) (lf 62126769446957) (lf 14564253847) (lf 3318163)) (node (lf 29138736029715) (lf 35737953443865) (lf 1876195) (lf 13087473688)) (node (lf 157232243359758) (lf 1679561) (lf 7718199347) (lf 16644333688))) (node (node (node (lf 4764917767) (lf 13825359950) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 62127843434513) (lf 3309867)) (node (lf 43433863667727) (lf 132503030833297) (lf 14564368537) (lf 3408241)) (node (lf 100615985488019) (lf 136901614182553) (lf 62129454243913) (lf 10469531676)) (node (lf 12953297049) (lf 127007486173319) (lf 2039929) (lf 136351119769646))) (node (node (node (lf 92919001391241) (lf 15033401440) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 123709085556881) (lf 3408193)) (node (lf 113811198828687) (lf 7852204085) (lf 1558296054712582170) (lf 3391869)) (node (lf 10330573028832560971784) (lf 68723839311917) (lf 15906660523) (lf 13087522846)) (node (lf 417827) (lf 14027399305) (lf 1711436585662906428) (lf 12885426234))) (node (node (node (lf 11476770955) (lf 16107143280) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 116562394103954) (lf 3424585)) (node (lf 7674638247921714299016) (lf 3825655831) (lf 123160135106716) (lf 123154966773776)) (node (lf 50029859659787) (lf 12953526449) (lf 1080994217999302828) (lf 12885426211)) (node (lf 1876141) (lf 7315497035) (lf 3326217) (lf 12885639232)))) (node (node (node (node (lf 1335435) (lf 933955) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 114912858267791) (lf 3473695)) (node (lf 918820095555379338) (lf 62126769446929) (lf 118761350283414) (lf 3473761)) (node (lf 954862087250813074) (lf 101717107974297) (lf 1892455) (lf 15369175064)) (node (lf 87421510402190) (lf 1876173) (lf 68727597867061) (lf 11677417518))) (node (node (node (lf 13355786375) (lf 827482) (lf 13355786375) (lf 13355786375)) (lf 11611234443) (lf 53331750363153) (lf 3506479)) (node (lf 87420906365063) (lf 132504104607889) (lf 16711885001) (lf 3539313)) (node (lf 10671546503) (lf 1414163272302936090) (lf 108807751456828358694338600) (lf 123155772080156)) (node (lf 15101075613) (lf 7047028807) (lf 8121032793) (lf 12214362166))) (node (node (node (lf 1138699) (lf 933989) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 132505178546321) (lf 3522881)) (node (lf 7600842271574514024582) (lf 12685058227) (lf 53332555817037) (lf 3383707)) (node (lf 14564139161) (lf 106115557073053) (lf 1859755) (lf 15369224222)) (node (lf 1859747) (lf 8560262142083443769480) (lf 3195139) (lf 737338))) (node (node (lf 11476885643) (lf 96768768688270) (lf 7852466261) (lf 3457359)) (node (lf 1812127763) (lf 101717107859607) (lf 53332555800657) (lf 9664610320)) (node (lf 85772310036618) (lf 614467) (lf 1657386792527724592) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 14027432139) (lf 3375377) (lf 126456722931776)))) (node (node (node (node (lf 873787397950750854) (lf 1015875) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 114363102445710) (lf 3195173)) (node (lf 43431850270727) (lf 106114751783081) (lf 66526963769429) (lf 3178857)) (node (lf 17044108140551) (lf 136902151184567) (lf 128108608643271) (lf 136349643374616)) (node (lf 15100797085) (lf 56630151028807) (lf 134705476960436) (lf 113261375242286))) (node (node (node (lf 11208417415) (lf 933978) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 114912858316945) (lf 3359035)) (node (lf 113810124972175) (lf 1466419) (lf 136904298930377) (lf 3277175)) (node (lf 1253401) (lf 35738222026797) (lf 136904835915977) (lf 136349911810076)) (node (lf 15101075601) (lf 7047028745) (lf 136904835801273) (lf 123157516910646))) (node (node (node (lf 1812062219) (lf 1015909) (lf 1812062219) (lf 1812062219)) (lf 26941189349391) (lf 8855446076609906966672) (lf 3227973)) (node (lf 10035389090457605750792) (lf 12416622741) (lf 68725718605853) (lf 9663963152)) (node (lf 17044376608779) (lf 35738222010417) (lf 68727060930637) (lf 136350046027806)) (node (lf 10773348927599370633250) (lf 12175202411205714526218) (lf 3326211) (lf 15435874362))) (node (node (lf 15944059559947) (lf 35737416622125) (lf 16443416787) (lf 3293523)) (node (lf 12013707411) (lf 828762948696850582) (lf 193520556769360) (lf 86871619387416)) (node (lf 51131384569883) (lf 1728707) (lf 132506990739664) (lf 1335386)) (node (lf 100617059360903) (lf 15906513101) (lf 3277077) (lf 12885917760))))) (node (node (node (node (node (lf 286727) (lf 15033172035) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 8707854109071898132620) (lf 3522841)) (node (lf 95117487743115) (lf 62126769446959) (lf 16443416725) (lf 3391835)) (node (lf 14161436819) (lf 66524816023607) (lf 860261) (lf 10201022488)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 7852679251) (lf 933923))) (node (node (node (lf 2617368583) (lf 15369617486) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 53331750412361) (lf 3162407)) (node (lf 25840603750407) (lf 132503030849681) (lf 12691900403601361141784) (lf 3309933)) (node (lf 10671562903) (lf 136901614280857) (lf 127558852591782) (lf 100066027552796)) (node (lf 15100797073) (lf 15503794375) (lf 942135) (lf 126455514972206))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 12684992683) (lf 123709085573265) (lf 3326269)) (node (lf 96217938911367) (lf 98968060313746) (lf 50033349713947) (lf 3187075)) (node (lf 10330573011789929414664) (lf 68723570860061) (lf 9150634525732254580904) (lf 10603675678)) (node (lf 1008911880117485712) (lf 13490512009) (lf 136904768684216) (lf 12214747190))) (node (node (node (lf 5033517067) (lf 15436054630) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 63228026183699) (lf 3211591)) (node (lf 14026940559) (lf 1499191) (lf 123709890928797) (lf 9664225296)) (node (lf 32437673615379) (lf 106115557171377) (lf 16175177901) (lf 12215148598)) (node (lf 1482921) (lf 1679437) (lf 3383707) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 1504246261309030414) (lf 3359007)) (node (lf 95118293082253) (lf 62125695672337) (lf 14161600663) (lf 3375457)) (node (lf 46731190542357) (lf 66524816023577) (lf 1908965) (lf 113259898847256)) (node (lf 157232243326990) (lf 1745097) (lf 2007157) (lf 1015843))) (node (node (node (lf 4765048839) (lf 136353267253326) (lf 4765048839) (lf 4765048839)) (lf 10994466657705893576714) (lf 62128917192781) (lf 3359023)) (node (lf 87420906365067) (lf 106114751733905) (lf 15101272265) (lf 3457393)) (node (lf 10671546515) (lf 7084382990303170461848) (lf 62129454243881) (lf 13087506460)) (node (lf 15100780697) (lf 15503777927) (lf 8121131113) (lf 11677958190))) (node (node (node (lf 756688309946753158) (lf 15436914790) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686285) (lf 132505178579089) (lf 3440961)) (node (lf 6420178585566483398790) (lf 4094074901) (lf 1558295504352788506) (lf 3416479)) (node (lf 12416393367) (lf 68723839311901) (lf 1941707) (lf 113260301500446)) (node (lf 1368227) (lf 15638143177) (lf 1711436585126035516) (lf 548922))) (node (node (node (lf 10403045515) (lf 16643981426) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 1744981) (lf 3162443)) (node (lf 1204243) (lf 3691405335) (lf 123160135041180) (lf 9664503824)) (node (lf 50031738740763) (lf 106115490054320) (lf 1974385) (lf 12886237248)) (node (lf 1876149) (lf 5436448781) (lf 3195149) (lf 123158187999296)))) (node (node (node (node (lf 1597579) (lf 1597554) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 114363102478534) (lf 3490079)) (node (lf 918828891648401546) (lf 106114751783085) (lf 14497136790) (lf 3490145)) (node (lf 954862087519248530) (lf 136901614297269) (lf 7047274567) (lf 126454038577176)) (node (lf 10671595673) (lf 1876181) (lf 112434528969722038816768052) (lf 105564793733166))) (node (node (node (lf 10134610055) (lf 1876058) (lf 10134610055) (lf 10134610055)) (lf 11745452171) (lf 62128917192721) (lf 3522863)) (node (lf 96216999387271) (lf 7084346957107568115856) (lf 14564270233) (lf 3309941)) (node (lf 12282224791) (lf 1414162721943142426) (lf 136905372803303) (lf 126454307012636)) (node (lf 12953264273) (lf 4899528713) (lf 8121032761) (lf 13087719478))) (node (node (node (lf 1006739467) (lf 1876082) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 132506252353681) (lf 3547567)) (node (lf 1187857) (lf 12148170901) (lf 68725987057755) (lf 83572547584016)) (node (lf 7969822186296669536392) (lf 105565801316524) (lf 1663147) (lf 126454441230366)) (node (lf 368675) (lf 1663051) (lf 3227907) (lf 15033172026))) (node (node (lf 13624369291) (lf 96768768655502) (lf 7852433429) (lf 3490127)) (node (lf 5570224147) (lf 100617327796375) (lf 1585320401323098192) (lf 136349106503696)) (node (lf 86871821664394) (lf 680003) (lf 1657386792259289136) (lf 13825064995)) (node (lf 100617059377319) (lf 14832738507) (lf 3457297) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 1597564) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 113813011087502) (lf 3227941)) (node (lf 25840603766799) (lf 97318524493969) (lf 53332287332377) (lf 3211625)) (node (lf 30238650343447) (lf 101717107875993) (lf 128108608643239) (lf 10201563160)) (node (lf 10671562897) (lf 43435608825863) (lf 991347) (lf 11677679662))) (node (node (node (lf 13355901063) (lf 16643981402) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 123709085573321) (lf 3391803)) (node (lf 113811198713999) (lf 63225878437907) (lf 136904298930329) (lf 3309943)) (node (lf 31337759301641) (lf 35738222026781) (lf 136904835915945) (lf 10469998620)) (node (lf 864778000343957648) (lf 99135754527527676485877768) (lf 136905574121688) (lf 12214640694))) (node (node (node (lf 2885804043) (lf 1876092) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 8855446076609906933904) (lf 3260741)) (node (lf 9731956877) (lf 16443187381) (lf 68725987057749) (lf 95667175669776)) (node (lf 32437673631771) (lf 1441187618913452080) (lf 68727060930605) (lf 10604216350)) (node (lf 1384611) (lf 13893214411) (lf 3350935) (lf 16107044922))) (node (node (lf 42333143965709) (lf 26941189365777) (lf 14295916693) (lf 3178841)) (node (lf 12013723795) (lf 101167352037526) (lf 15101305049) (lf 10200834072)) (node (lf 10478164998020038606868) (lf 1859779) (lf 132506990739632) (lf 15033720928)) (node (lf 127005875364007) (lf 14027432077) (lf 3162391) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033983072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 1695823) (lf 3391773)) (node (lf 112709673787531) (lf 62125695688721) (lf 9003002018649834406036) (lf 3490139)) (node (lf 1220629) (lf 35737953542169) (lf 893029) (lf 105563317338136)) (node (lf 1288046537603203086) (lf 1646787) (lf 7852679219) (lf 1335410))) (node (node (node (lf 4764852231) (lf 126457662455886) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 62128917192783) (lf 3326247)) (node (lf 43432789794823) (lf 106114751766673) (lf 15101272277) (lf 3285391)) (node (lf 10268893319) (lf 136902151184553) (lf 127008761233574) (lf 10469457948)) (node (lf 15101075615) (lf 15503843527) (lf 843831) (lf 131953073193006))) (node (node (node (lf 40133852274697) (lf 15033319520) (lf 40133852274697) (lf 40133852274697)) (lf 11611234445) (lf 132505178595473) (lf 3350935)) (node (lf 113810124955783) (lf 1482805) (lf 1558296054712647754) (lf 3219847)) (node (lf 10330573028832560988180) (lf 68723839311925) (lf 9150666052578913616040) (lf 105563719991326)) (node (lf 319523) (lf 14564335817) (lf 1711436585663037532) (lf 136351656640566))) (node (node (node (lf 9597722763) (lf 16107061360) (lf 9597722763) (lf 9597722763)) (lf 97318524510351) (lf 12470512450370236071954) (lf 3260743)) (node (lf 114910844559501) (lf 3825655859) (lf 123709890863261) (lf 113259361976336)) (node (lf 50029859659795) (lf 12953559225) (lf 15906480301) (lf 475171)) (node (lf 1876137) (lf 5436448843) (lf 3178761) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 1504245711217672206) (lf 3408159)) (node (lf 112710479126669) (lf 35737416572945) (lf 14497235142) (lf 3408225)) (node (lf 10182981059645553156114) (lf 94300641405253634983526424) (lf 1941733) (lf 10201284632)) (node (lf 1288046537603203086) (lf 1876169) (lf 68727597867123) (lf 1335420))) (node (node (node (lf 9597689991) (lf 13825441870) (lf 9597689991) (lf 9597689991)) (lf 96218878664843) (lf 53331750395921) (lf 3408175)) (node (lf 96216999387275) (lf 132504104607913) (lf 16711950553) (lf 3482023)) (node (lf 12282159251) (lf 9150449853405299277976) (lf 62129453998121) (lf 113260167282716)) (node (lf 12953297041) (lf 8486430125394151096454) (lf 8121131097) (lf 12214288438))) (node (node (node (lf 900812294115631238) (lf 16107044965) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 132506252353737) (lf 3473729)) (node (lf 7600770206283894702214) (lf 7852236853) (lf 1810525) (lf 3506557)) (node (lf 14563877015) (lf 95509714816837451367415836) (lf 1941675) (lf 10603937822)) (node (lf 1400995) (lf 14564270217) (lf 3162371) (lf 1597498))) (node (node (node (lf 11476787339) (lf 1015922) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 7852433491) (lf 3342667)) (node (lf 1543675923) (lf 3691307031) (lf 121510263619740) (lf 126453501706256)) (node (lf 87421711769747) (lf 1597507) (lf 1657386792527921232) (lf 548899)) (node (lf 1026919682631073954) (lf 7315628109) (lf 3244301) (lf 12885729344)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 936862535504150670) (lf 3522847)) (node (lf 1171471) (lf 97318524526737) (lf 14094483606) (lf 3514795)) (node (lf 1237015) (lf 106115288719529) (lf 7047274535) (lf 131951596797976)) (node (lf 10671595665) (lf 1026937276964864194) (lf 136905641074869) (lf 11677491246))) (node (node (node (lf 11208351879) (lf 15435874394) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 123709085573325) (lf 3309875)) (node (lf 113809185431687) (lf 8855234388183685070992) (lf 16711884953) (lf 3162487)) (node (lf 12282159239) (lf 1548349) (lf 132506789404873) (lf 131951865233436)) (node (lf 15100747921) (lf 5973352521) (lf 8120901689) (lf 113261912113206))) (node (node (node (lf 2885787659) (lf 16643981413) (lf 2885787659) (lf 2885787659)) (lf 8707709976289488486540) (lf 8265082710607389065360) (lf 3178821)) (node (lf 10035389073414974177288) (lf 16443154611) (lf 53332555816989) (lf 85771570872336)) (node (lf 1269787) (lf 103915929829532) (lf 129757540335786) (lf 131951999451166)) (node (lf 434211) (lf 50033081294923) (lf 3260675) (lf 827450))) (node (node (lf 13624500363) (lf 96218677297294) (lf 14564368595) (lf 3539279)) (node (lf 82814444134824463330082835) (lf 101167352135846) (lf 193520556802136) (lf 9664692240)) (node (lf 1286173) (lf 1630403) (lf 132507057856689) (lf 13825761358)) (node (lf 127005338443943) (lf 15906480331) (lf 3522833) (lf 12885835840)))) (node (node (node (node (lf 1543577607) (lf 13825163342) (lf 1543577607) (lf 1543577607)) (lf 15637815465) (lf 1712209) (lf 3260709)) (node (lf 43432789811215) (lf 132503030849705) (lf 66526963769417) (lf 3309929)) (node (lf 10256632912558071889926) (lf 136901614297257) (lf 128108608413863) (lf 86871887822876)) (node (lf 12953313433) (lf 12027736542807803314182) (lf 991335) (lf 123156980039726))) (node (node (node (lf 13356032135) (lf 1015898) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 132505178595529) (lf 3506491)) (node (lf 96217938911371) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3342711)) (node (lf 48932092846103) (lf 68723839311931) (lf 136905372803273) (lf 10940039198)) (node (lf 1008893188419813520) (lf 14027399367) (lf 136905574121656) (lf 15369420854))) (node (node (node (lf 5033287691) (lf 131956831289446) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 8855446076609772716176) (lf 3293509)) (node (lf 9731956873) (lf 16443220149) (lf 68725987057741) (lf 100065222246416)) (node (lf 50029859676187) (lf 175926223011896) (lf 13429734148748914294828) (lf 11677319203)) (node (lf 1417379) (lf 113813212455051) (lf 3482023) (lf 933946))) (node (node (lf 9887797121270329483274) (lf 35737416622121) (lf 14832836821) (lf 3211609)) (node (lf 14161207443) (lf 100617260679318) (lf 15101272273) (lf 10939990040)) (node (lf 10478164998020038606860) (lf 598083) (lf 132506990543024) (lf 15436374118)) (node (lf 127005338427527) (lf 15906611405) (lf 3211543) (lf 13826023502))))) (node (node (node (node (node (lf 1138823) (lf 1876163) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 1504246261309063238) (lf 3490077)) (node (lf 95118293049483) (lf 35737416605713) (lf 14564352151) (lf 3539291)) (node (lf 15944596496403) (lf 66524816023605) (lf 958565) (lf 10201096216)) (node (lf 157232243359766) (lf 1679555) (lf 64329148424243) (lf 16643981347))) (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 53331750412305) (lf 3244331)) (node (lf 43433863536647) (lf 132504104607917) (lf 16711885013) (lf 3375473)) (node (lf 12282175639) (lf 136902151184537) (lf 1908841) (lf 105563585773596)) (node (lf 10537345169) (lf 13893165191) (lf 1684412238985478198) (lf 11677876270))) (node (node (node (lf 9740205152083120300038) (lf 136354475212896) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906218155) (lf 132506252353741) (lf 3375425)) (node (lf 113811198697607) (lf 4094107701) (lf 1558296054712647706) (lf 3375485)) (node (lf 10330573028832560988168) (lf 35738221912093) (lf 1941731) (lf 10603749406)) (node (lf 352291) (lf 15638077641) (lf 1711436585663037500) (lf 12214829110))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 97318524477583) (lf 14295916691) (lf 3342663)) (node (lf 14027202705) (lf 3825655847) (lf 123160135106764) (lf 9664413712)) (node (lf 32437673615371) (lf 12953559217) (lf 132507057627309) (lf 1335354)) (node (lf 1482925) (lf 6241755211) (lf 3293449) (lf 113262583201856)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 3825541129) (lf 114912858300559) (lf 3440927)) (node (lf 112711552868493) (lf 62126769446953) (lf 14497235094) (lf 3440993)) (node (lf 99516339626131) (lf 106115288719541) (lf 2007269) (lf 10201374744)) (node (lf 10671546511) (lf 1745101) (lf 68727597867093) (lf 100067235512366))) (node (node (node (lf 11208302727) (lf 15033172058) (lf 11208302727) (lf 11208302727)) (lf 11745468587) (lf 62128917192777) (lf 3457327)) (node (lf 113809185431691) (lf 132503030800529) (lf 15101272217) (lf 3506545)) (node (lf 100615985488007) (lf 1414163272303001626) (lf 108807456308923179341512744) (lf 10469720092)) (node (lf 15100780689) (lf 5973286983) (lf 8121131065) (lf 105565330604086))) (node (node (node (lf 900812294652502150) (lf 16108003440) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 123709085524113) (lf 3506497)) (node (lf 7600842263877932630150) (lf 12416622771) (lf 53332555817045) (lf 3539325)) (node (lf 12416393353) (lf 106115557138589) (lf 1859787) (lf 123155906297886)) (node (lf 1466531) (lf 15638012041) (lf 3187075) (lf 13825065018))) (node (node (node (lf 13624270987) (lf 16644014200) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 6241853525) (lf 3359055)) (node (lf 1812111379) (lf 101717107957911) (lf 1843297) (lf 131951059927056)) (node (lf 87421711769739) (lf 581699) (lf 1657386792527921200) (lf 1335363)) (node (lf 1368103) (lf 7315496973) (lf 3326221) (lf 15369502784)))) (node (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 114363102478478) (lf 3178789)) (node (lf 43431850270731) (lf 132503030849709) (lf 1777753) (lf 3539297)) (node (lf 17044108140563) (lf 106115288719513) (lf 6912794663) (lf 10201481240)) (node (lf 12953313437) (lf 1630279) (lf 136355885383860) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 16107044954) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 132505178595533) (lf 3211577)) (node (lf 96217938927759) (lf 8855301943827363070096) (lf 136904298930389) (lf 3252619)) (node (lf 6715326495144419672198) (lf 35738222026805) (lf 132506789404841) (lf 10469916700)) (node (lf 15101075609) (lf 7047159881) (lf 13872496542763149099064) (lf 12214550582))) (node (node (node (lf 5033271307) (lf 16644874360) (lf 5033271307) (lf 5033271307)) (lf 1433647) (lf 8855378520966094717072) (lf 3195205)) (node (lf 10035389090457605750796) (lf 12685090997) (lf 51133398229021) (lf 86871082516496)) (node (lf 17044376608787) (lf 1581121) (lf 1941613) (lf 10604134430)) (node (lf 368681) (lf 50033081278475) (lf 3293443) (lf 1876026))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 14832804051) (lf 3162451)) (node (lf 10403094675) (lf 101167352135830) (lf 193520556802128) (lf 85772107743256)) (node (lf 33537051025429) (lf 1663171) (lf 132506789224625) (lf 737315)) (node (lf 127005875314855) (lf 14832771277) (lf 3424531) (lf 136352327729216)))) (node (node (node (node (lf 4764803079) (lf 123159127523406) (lf 4764803079) (lf 4764803079)) (lf 12416524425) (lf 53331750412365) (lf 3309861)) (node (lf 43433863553039) (lf 106114751783057) (lf 53332287234073) (lf 3342697)) (node (lf 10268893331) (lf 136901614297241) (lf 127558852821190) (lf 10940022812)) (node (lf 15100797081) (lf 13893181639) (lf 991287) (lf 11677769774))) (node (node (node (lf 13745036271623) (lf 15369764960) (lf 13745036271623) (lf 13745036271623)) (lf 7315234829) (lf 114912858284177) (lf 3522875)) (node (lf 113810124955787) (lf 100617462112403) (lf 9150593986187708924056) (lf 3424633)) (node (lf 48932092846089) (lf 68723570860085) (lf 136905372803241) (lf 95668115193886)) (node (lf 1008911880251736216) (lf 14564270279) (lf 136905573990584) (lf 126456051843126))) (node (node (node (lf 2885902347) (lf 15435972710) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 1728595) (lf 3342661)) (node (lf 114908697059465) (lf 16443154581) (lf 53332555702301) (lf 9664151568)) (node (lf 50029725442067) (lf 175926223011888) (lf 13429788191944442740780) (lf 11678277678)) (node (lf 1482915) (lf 13893197963) (lf 3514795) (lf 16643981370))) (node (node (lf 9887797121271134789642) (lf 26941189333009) (lf 16443449557) (lf 3277145)) (node (lf 12013756563) (lf 1515577) (lf 123709823844560) (lf 95667712540696)) (node (lf 8117414155484147122316) (lf 630857) (lf 132506722107568) (lf 16107044899)) (node (lf 127005875298439) (lf 14832738445) (lf 3277079) (lf 737347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c637482850f39 0x1e4a439c5050abd 0x1b8243ac2850522 0x21d643a86db0506) (w 0x217243bc425080d 0xe5243cc8670b3a 0xe5c246487b878a 0x21fe368860a90fb)) (q (w 0x128438948818c8e 0x2216440835e9107 0x219c42184a10e29 0x22260b58186910f) (w 0x1942445c439082d 0x223e1b0888d8bc2 0x220e43088831081 0x184c1b085df0c9d))) (q (q (w 0x1afe36086be9123 0x12fa449c16b0fa5 0x12cc1ca4895878a 0x18ae368862a8967) (w 0x225e41a816b0fb1 0x62c44cc87f0d15 0x219a44ec4f91137 0x226427c489f8b3a)) (q (w 0x18e636886389143 0x228e42e84330dd9 0x76432e86890c3d 0x85417b48a58706) (w 0x22a64508186914f 0xbfc17b48ab82d6 0x22be10c8544915b 0x21ea458c0330831)))) (q (q (q (w 0x22d620c88b387e2 0xe5245bc6d10d4d 0x185245cc439087e 0x1adc35046158bc2) (w 0x157e1c1855f0cb2 0x1cd245dc28306c1 0x184245ec83709aa 0x1cd245fc62f0d5a)) (q (w 0x16743ef48c18676 0x10cc27c48c38fb2 0x231e0928492918b 0x106a464c16b0311) (w 0x110c20c48b5916a 0x23362cd88389197 0x150a467c1330321 0x15ea468c3c10a3a))) (q (q (w 0x13a469c57f07f2 0xf1424948d5805e 0x10dc1ca48d7877a 0x62246cc3bd075a) (w 0x46c0c548db917e 0xb0616782c091bb 0x97a46fc6390c8d 0x1844470c5dd0c5e)) (q (w 0x15ea472c18b11c7 0x7ec29048e78a66 0x23ae25a85c291d3 0x23b61af88810315) (w 0x1a32477c89b09ed 0x13dc478c6c90d96 0x23d62f186c691e7 0x193c47bc6950d25))))) (q (q (q (q (w 0xd7c47dc4f711f3 0x19c6356867091fb 0x18c4339c6950ce5 0x182a47fc25f0816) (w 0x226427b48f591ea 0x19220c2c1851203 0x13da481c6c90d96 0xd7a482c5df0d26)) (q (w 0x241e34985df0c9e 0x1a2c484c6d10d01 0x24362ef863c9217 0x183431dc6cb0c75) (w 0x24364868684921f 0x1de640087790031 0x62488c9090d8d 0x62489c78d1036))) (q (q (w 0x623b5c7e50ed6 0x623bdc77b100a 0x104a3b3c7cd0ece 0x12a42594915874a) (w 0x1e6c064881c8967 0x18be2ee862e922f 0x1e72470c8e10c99 0xe5248cc81f0192)) (q (w 0x22dc305491b886a 0x15cc2f086b08c17 0x62328c651123b 0x18ca3b1c7b30ec6) (w 0x8b4138491f8bc2 0x248e0fd82fc9243 0x184a364c6cb0d91 0x12d42df45df8bbe)))) (q (q (q (w 0x1fac18188468c27 0x1b1430c49258f72 0x7b2493c1d90c6e 0x19541c149298526) (w 0x216c3c681ec9257 0x7642ed86208f1b 0x188614c89288bb7 0x97c42dc62b0d15)) (q (w 0x72c0e782fc9253 0x24be05e8190925b 0x24c61ba83790929 0x178e2f1866f0815) (w 0x178c34549338c8e 0x24de0648190926b 0x24e63fb859b0fe9 0x1be249dc2a106d5))) (q (q (w 0x23841af493d834a 0x2506368866e927f 0x1b2c34149438d16 0x251e1d28418928b) (w 0x102c4a4c6710c21 0x72c0e782f49297 0x104c03780ca929b 0xb4417a494f8832)) (q (w 0x18864a681fb0c42 0x9d24a6c1fb0a45 0xcec39d495183f6 0xcec3994953867a) (w 0xcec3ee49558fb2 0xd2c3d549578e6e 0xdec29249598e42 0x22440c5495b86ea)))))) (q (q (q (q (q (w 0x249e493830c92bb 0x1d7e3af87970031 0x24b6498892d0031 0x1dd63fe87750031) (w 0x234a4afc2d30225 0x159c2bc4961852e 0x123a4b1c39511b2 0x12a6254896588ce)) (q (w 0x150a101c1cb0405 0x259e2be857b078e 0x9ca4b4c2d50585 0x1cca4b5c1f30532) (w 0x25b63ec875302b6 0x25be285850f0b79 0x25c61e283cb0afd 0x106c1e283f108b9))) (q (q (w 0x177435549738832 0x20ba4bbc57312eb 0x25e6398884909b2 0x25ee28683f90ad1) (w 0x25f61c5838f08b9 0xd821d4c3a90831 0x23841b0497f8502 0x260610d82b291c3)) (q (w 0xcba4c1c90306b9 0x17324c2c35d11be 0x1430b89878d86 0x1734002498983b2) (w 0x1b2435445cd8b9e 0x262e01d84188b9f 0xdaa46fc8df0661 0x263e156898d86aa)))) (q (q (q (w 0xe524c8c1e103c6 0x178431f4993887a 0x18fe1a185c88bc3 0x14060e885090a01) (w 0x11524cac6390d8d 0x265e2bd857d078e 0x19ba181c30306c1 0x1774326466f916e)) (q (w 0x22de1b085dd8d56 0x2666121824904e1 0x19da4cdc21304e1 0x19aa33bc6550d86) (w 0x110427f466b8d86 0x1e9414086ee933b 0x268612b8283133f 0xe524cfc875133d))) (q (q (w 0x1254247839f094a 0x12ac1cf84929347 0x229e4538202934b 0x1c9a4d3c3a50835) (w 0xf424a49a98686 0x11f41ca49ab8072 0x26be0648416935b 0xada4d8c39f0825)) (q (w 0x8742a149b383ce 0xe524dac5790afa 0x12524dbc4a50956 0x12e41ca49b9874e) (w 0x26f615c82fc9377 0xe524dfc1e10659 0xb6c2cc49c188ee 0x16ea4e1c5bb0b86))))) (q (q (q (q (w 0x170a4e2c5270b16 0x272617f89c78a4e 0x16ec2df82210a81 0x273611982749397) (w 0x106a48dc43b1235 0x110420949cf8192 0x18ce48e863293a3 0x62453c8a705f9)) (q (w 0x195237ec7090dfa 0x19561c18005130e 0x42c0838045007e 0x62085c145028e) (w 0x11341ca41db83b6 0x16ec28789c2889b 0x241e48384f4923b 0x13a6274838f09d5))) (q (q (w 0x231a275c6950d5d 0xffc07444b38966 0x226427a43ff87ee 0xbda463c1870d5f) (w 0x1b2c3064987857e 0xf541eb865493a7 0x275e256848e93ab 0x115a4ecc34b06b9)) (q (w 0xe3c1c584ff035e 0x122c244848493b7 0x2776156857a890b 0x1094204894309e5) (w 0xc41e1804e93bf 0x15fa10fc21f0787 0x274c34149e18a66 0x5ac264888913a7)))) (q (q (q (w 0x26ee25b89ba93c7 0x622226c4470899 0x27421389e59142 0x27a60ad818693cf) (w 0x13224f5c3a50929 0x266c13a49ed89a6 0x106401a894e9337 0x1cc035841693df)) (q (w 0x1764322866c93e3 0x1a4a336c00507b2 0x10942b644eb89d6 0x7dc29b85208d27) (w 0x27d6109820293e7 0x172a32fc65f0705 0x1a2c27b49039206 0x1a5c44689d893ef))) (q (q (w 0x123401d848e93f3 0x27f620e841293f7 0xcba4fcc9f909e9 0x19bc2b649ff8686) (w 0x27ec1d6848c8cdf 0x280e21284f69403 0x272a502c4250ae1 0x12b427f4a07895a)) (q (w 0xbdc01c82029413 0x242c27b4a0b85ea 0x23ce47985c4941b 0x1aac356869109f1) (w 0xfe427f46ab8ada 0x6e43c94a0f87fa 0x3f417b4a118db6 0x148410a85c29427))))))) (q (q (q (q (q (q (w 0x7dc2904a158a76 0x196632c8382942f 0x173e2b685cf0b89 0x22be28f88af0a49) (w 0x16ea50cc5330b75 0x8642a04a1b88f2 0x197632e8382943b 0xd7a50fc30b06b9)) (q (w 0x12b450045dd8bba 0x19de33b83829443 0x1a1249ac93509f1 0x2e422e46858d2a) (w 0x28961d2848c9447 0x15e24cac9950b91 0x2745084a278a66 0x18342e4818912b2))) (q (q (w 0x1a0c36886cb0d8e 0x1c840ae84c70d02 0x2740c446818f56 0x1b461cb840a8d07) (w 0x252e04e894b0311 0x14024acc3190b7d 0x85c46a450186f6 0x235607c895e842f)) (q (w 0x802161c1cf0585 0x143c2cc42018396 0x11a61bc84688b33 0x8121f0c37707c1) (w 0x142c46842058396 0xeb61ba83ac91a3 0x22ca2cbc50f0b2d 0x142c2a048b386ee)))) (q (q (q (w 0x151628585448a83 0x150a2b4c50d0ad1 0x73c16045438a16 0x257e0e789688583) (w 0x8aa4b4c357133d 0x140c297422b838e 0xe761b7839c8a5f 0x14c21ecc37107b1)) (q (w 0x141c2c945318a06 0x7260e482bc8b27 0x119215ec5050ab9 0x7140f8446586e6) (w 0x12a608f84a883e3 0x23622aec0bd1399 0xd8c31048d986ea 0x188627189da86c7))) (q (q (w 0x268a336c3710cd9 0xdc44ea499f9262 0x258e0f489629347 0x122ebc5d70009) (w 0x174400245d98bb2 0x174e2e980048ba3 0x3d2002c5d50009 0x185c0ec40f58bee)) (q (w 0x17de30c81d88bab 0x76230bc61b03b1 0x187c0ec46198c3a 0x186e32b838283b3) (w 0xeea1c1c65b0705 0x1ae42d343bb8cd2 0x187e35d85a68c3b 0x169a32bc6bd0b4d))))) (q (q (q (q (w 0x1b2c30245a78d6a 0x180636086008c0b 0xeea07ac6c101e9 0x1ab42f943bb8d82) (w 0x181e34a86068be7 0x180a2fac6530be9 0x194c30446038ca6 0x194e36186608c13)) (q (w 0x188a2fdc6c30bf5 0x1b0c2d346238d86 0x17ae36285ea8b4f 0x17da2e8c6c50ba1) (w 0x1b1430d45f78d8a 0x174e35b85d28c37 0x196230bc6b70c2d 0x1a9433246598d6e))) (q (q (w 0x1635280048cb7 0xe0a30cc6a50c31 0x1a242f343838d4a 0x198634486788bcf) (w 0x19722ebc6890bad 0x19142f4465d8d12 0x17be32285ee8bd3 0x190a312c6450c49)) (q (w 0x19142ec46438c8a 0x72e0e580188bb3 0x620efc1df0031 0x73400c41d183a2) (w 0x73e0e78018839b 0x620eec1dd0031 0x1cf400c46458ede 0x19a63be80188ccb)))) (q (q (q (w 0x6233cc7850031 0x1c7c00c46898f02 0x663c480188d2b 0x7b2005c00b03d9) (w 0x540f640118022 0x7b63b881ec802b 0x742352c21911a1 0xdb432241d186f6)) (q (w 0x7b640381ec8c8b 0x19a2332c7490cc9 0x204c33c46699016 0x1a2640786888cf3) (w 0x6234ac72b0d29 0xdd44b14019902e 0x1ad631d832e8d5b 0x222235bc16113fd))) (q (q (w 0xb0235cc6b10c2a 0x2c0e742c185de 0xcec1ae42ef8022 0x119433086348d77) (w 0x3f445341c98392 0x274c0c446358012 0x1af60f782fa8cc3 0x62235ac6b50c19)) (q (w 0x1cfa360c40d1292 0x274c26546c39112 0x1b2e1a485da8d8b 0xd7a2eec33d0bb9) (w 0x23d40c4471f9206 0x2c3af472b8b96 0x148a39ec011002a 0x5c23b7c52703de)))))) (q (q (q (q (q (w 0xae445647718012 0x155c13b871e8efb 0x1c7e29985790afe 0x1d7e09681350ebd) (w 0x17223c0c21305e9 0x118c4d147858d92 0x201e446835c8f13 0x131a456c911098d)) (q (w 0x1e1430648d18d0a 0x23d62cd87a88f0b 0xc9439e49038f4e 0x15f2488c7a10642) (w 0x16843d149638aae 0x58445685c89347 0x161c26348ad8686 0xd724e9c5c90d6e))) (q (q (w 0x1cfc3c981871102 0x168c3c781330632 0xbfc3c8834302c2 0x16fc39087a7022a) (w 0x138c3d58477091e 0x11f424089030f36 0x27563cb87a1072a 0x124a4edc1870e7d)) (q (w 0x197435149ff822a 0x13644564a11857a 0x156c2ac88a4915b 0x160c4ca86b69453) (w 0x1ada4cac4d90b12 0x131c2c286870bc2 0x1a063c889950d02 0x1a02515c45f091d)))) (q (q (q (w 0x1e4c26c815d0696 0x68c0dc87210e7e 0x1e643d384570c42 0x1e841ca84b709fe) (w 0x1a0648189d50f2e 0x24441b485630af5 0x1cfc0b586829223 0x172426c87210332)) (q (w 0x191c324887f0d92 0x24443c9833d06ba 0x14cc2c585c305fe 0x1e9c3c889a31432) (w 0x1a0422986db0f32 0xe5425b89d509fe 0x1a0648187970f42 0xbfc488c58b0b7d))) (q (q (w 0x1a0634087aa945b 0x1e3c45683191221 0x1c841a185a3132a 0x286c51249118362) (w 0x16842b987a30a4e 0xcf41af864d12ea 0x12dc488879310ea 0x13640b089d29437)) (q (w 0x286e50d87a493a7 0x1e42517c4791449 0x286e221841d1436 0x1eaa328c65106c1) (w 0x1e9c340899d1436 0xe5425b89d509fe 0x1e6c48187970f42 0x57426c84c68d03))))) (q (q (q (q (w 0x18d6081863493ab 0xdc24a4a1b88d2 0x28ce47b84f89463 0x119239ec7a10e79) (w 0x941ce44658cee 0x109420488770cef 0x942ec8666946b 0x102451a846300b2)) (q (w 0x109426284c910ee 0x28de4468674946b 0x11a251cc2a90e79 0x124c2468a3b81fa) (w 0x28fe35082bc947b 0x554520c45f098d 0x15f41e3857a9487 0x102433b8406948b))) (q (q (w 0x291e158857e8cef 0x124a524c8f709e9 0x842ec4a4b824e 0x2936205840700ba) (w 0x1a7a527c42509f1 0x23e427a4a518bb6 0x1241124a5386ba 0x295646a8152844b)) (q (w 0x295e29283c10a41 0x296608a8615030d 0x13d252dc33b120d 0xeac2494a5d89c2) (w 0x2986480818694bf 0x15b2531c0ff05ed 0x28f2210c4210ab2 0x28f21dec38b077a)))) (q (q (q (w 0x28aa532c38b0746 0xd72533c4c7022a 0x162c2de4a6985fe 0x1b241ae85c905fe) (w 0x13dc34b868d111a 0x297a38fc71f083a 0x14cc38f4a6b8262 0x29b618c836a8e3f)) (q (w 0x148428f803d0401 0xbec16782c294df 0x4bc0ff8a7185fa 0xe8c258849294e7) (w 0x124c04a86d08747 0x11d445946d18322 0x86c51c84549167 0xe5251cc57b0af2))) (q (q (w 0x129c1ca4a758a7a 0x4d452f4a778962 0x29e624089c294bf 0x21ea53dc5331432) (w 0x270a43dc47d07ee 0x15e253ec38b0a7a 0x28b41ae4a7f8ac2 0x170a516c33d0b92)) (q (w 0xcf41ae4a81864e 0x2a1634e85309507 0x124c543c51d05f5 0x2a2e19e835e9513) (w 0x2a361c583c71385 0x2a3e3c988751515 0x4cc2478a430da1 0x299e53381869487)))))))) (q (q (q (q (q (q (q (w 0x25d42e289c50ad9 0x15b634686c90d22 0x151c2b18a150e79 0x170c2ca838f1472) (w 0x1e842998a191386 0x25044848a42938b 0x1cfc2d1878f13ee 0x27de3cd84d30f4e)) (q (w 0x1a2c30a890914cd 0x27dc0b584f70d2e 0x29944e287a5084a 0x1eac2698903080a) (w 0x268c3c8879d0f36 0xc742e149c58f4e 0xaca51cc53b13ef 0xe3c34042b38482))) (q (q (w 0x242344a438716 0x1e5c2998a21075a 0x252a533c3c11486 0x1b6c39f879102d6) (w 0x1c8420e84490332 0x2a4626684d909fe 0x2a4e1f883f31411 0xcc4486c90d098d)) (q (w 0x1c8439f815d132a 0x282436d84e50346 0x1e6c481841d0852 0x17742b946db8f4e) (w 0xffc03680d08bbb 0x68c0da8a090786 0x177413b88750892 0x24443c9833d0db6)))) (q (q (q (w 0x2a442aa8791044e 0x1e9c29d83ab0a32 0x1e941cb85270f56 0x283c549840514ce) (w 0x1e6c51e83c10d02 0x240c52187a11386 0x78c2cc40d1938a 0x34450383ff8a82)) (q (w 0x270c51e83c114ce 0x290c48184050f42 0x107448240d1938a 0x24162b684f68db7) (w 0x1e22447c88f0ce9 0xb1c086478988c2 0x1cfc0ae81470286 0x1254086c1150266))) (q (q (w 0xecc2e480050bf2 0x160c2308463072e 0x28d4012805908be 0x277c4f684c5080e) (w 0x168c3c7875d0f2a 0x24244a086970c06 0x13cc34686c90d16 0x276a0a3c4d3084a)) (q (w 0x1252488c1150266 0x130c48889c5950e 0x40c234491188be 0x4cc17b89c513b7) (w 0x131c3c8816b0e7e 0x146c17d49119222 0x24244888146938b 0x13cc34b868b0c2a))))) (q (q (q (q (w 0x16e429987a5084a 0x1e6c2698511092e 0x1bfc25385a30f1e 0x34448187a7096a) (w 0x24ac1d9810c828f 0x173424a85c90bf2 0x160c2308463000a 0xe5c012805908be)) (q (w 0x101c20489ed098a 0x180c4a089090d92 0x13cc34b868b0d1a 0x134c3ae87950f3e) (w 0x29da012c5a30f1e 0x1e943cb87a114fe 0x1e9a02cc41d084a 0xeea012c497004a))) (q (q (w 0x185c020839b0a5a 0x8ac31385d30cb2 0x1724199855b067e 0x118c2c484c30b8a) (w 0x1e543cf858308c2 0x241a020c3d70eba 0x1e4c43a810d867a 0x1c8439f8197032a)) (q (w 0x104263816102d6 0x1e5c3d08a7707c6 0x240c3d384b50dfe 0x242434b85e10d1e) (w 0x13cc34686c90d16 0x34424b879b09a6 0x45409986c28083 0x16f439e82d505ee)))) (q (q (q (w 0x1e4c18c89dd054e 0x15842bd82771516 0x22343c880410f4a 0x125c27986970c2a) (w 0x168c3c78059004a 0x12d437f814709a6 0x1e843d38a7707c6 0x1e6c06889030f2e)) (q (w 0x1062dc89c4804b 0x268c3ce80250f55 0x113453f40258f4e 0x344256802480b3) (w 0x109450640259206 0x51e50684c481a3 0x1c7a19fc9830b91 0xd141ae43bb867a))) (q (q (w 0x130e33a840a88c3 0x274a296c183098d 0x65c39085838686 0x17e654788c90e7e) (w 0xf6c313c9151345 0x19663cb87a114ee 0x106c3c880950bf1 0x1b242d087a3074a)) (q (w 0x223430a85e11212 0x1e9434b868b0d1a 0x107421b843909e6 0x1e5c53b83db0cb2) (w 0x943cc84970f42 0x17e62b0839489e7 0x13ce3cd84f30f4d 0x1eaa32cc3a50a3d)))))) (q (q (q (q (q (w 0x25f2279c79d09e6 0xf7c209841b015e 0x124c23c875f1432 0x1e3c51283a5147a) (w 0x1e9c2d085a30f46 0x1c7e2ca85be8d87 0x1c861d388b10925 0xe5239ec0af0835)) (q (w 0xf4c0a3473f88f2 0x24ac33583d8828f 0x14fc299820287b3 0xa3614685da8cd7) (w 0x13cc01286c30f31 0x1b0e275857089e7 0x1d761c5839f1479 0x176a3afc58d0b91))) (q (q (w 0x23d23c8c289051e 0x105a279c7a709e6 0x1acc2c9479f87a6 0x25420b45938cba) (w 0x1e8e51584c68d67 0xb3616684710b25 0x105a238c3c10825 0xb342e2459387be)) (q (w 0xe9452542cd8b96 0x222e1ed888a8f4b 0x14cc48a83f50af1 0xf6c20948b1886e) (w 0x244621b89929207 0x15fa21ec43d1361 0xfcc4e049938436 0x26c629986589347)))) (q (q (q (w 0x13cc3d584d30f35 0x11d423444f38f3a 0x1e7625384688f37 0xe9424980fd1449) (w 0x147c1e588ae8f57 0x14ec19485c29383 0x274e2758572938b 0x13ca4eec433118a)) (q (w 0x12b447a49df835e 0x13fc3d388f589e6 0x1e642798a431236 0x27b63cb87a1004a) (w 0x6641cf8721129d 0x27b4272868109f6 0x1e642798a431236 0x277c3cb87a1004a))) (q (q (w 0x13b41f9862689f7 0x246c47a84ff09f6 0x1e643cb87a11486 0x963d384f3004a) (w 0x15e21f9c4810729 0x170a279c39507fa 0x9dc1b544fb864a 0x1a0623f85988c4f)) (q (w 0x1b0c46247978b7a 0x274c27c46c38866 0x1e860b084c68f33 0x72a47ac5270ae5) (w 0x124a4efc03901fa 0x65436e49ed874e 0x134c0864a0d8e46 0x28d60b68762821b))))) (q (q (q (q (w 0x27e2257c4af0925 0x290e18589f989c2 0x292e1a584e1120d 0x1c02533c5a10f7d) (w 0xe5c4994a7f8246 0x2a1e19d835e9267 0x2a3e26988fb1515 0x29fe3e284a114fd)) (q (w 0x9c2548c3430b95 0x22d2549c331044e 0x26e41d3849308ea 0x28d60b78a34952b) (w 0x1762297c52f0b6d 0x118254bc16302ce 0xb242e44461860e 0x175254cc34506ba))) (q (q (w 0x175a54dc27904fa 0xe5254ec16502d2 0x13fc271c4e509c6 0x296e26a8a5a953f) (w 0x2a8619b830506b9 0x2a8e13c827d03b1 0xf0c10f82230b85 0x5400887628787)) (q (w 0xa1c1464aa58f7a 0x2c55242878cbe 0x2a9614b8270851b 0x9d2553c0c10835) (w 0x9d24cdc99b040a 0x1644dd4aa9807a 0x15342be4aab896e 0x2abe0648418955b)))) (q (q (q (w 0xa32558c9430811 0x864102428d8f7a 0x2ad60ae81889567 0x16ea55bc1ef04bd) (w 0xffc4e54a7994f2 0x277c24943ff9386 0x18cc12f4ab9891a 0x2aee1f884548c67)) (q (w 0x124a46fc8df06bd 0x3ec0e74abd8f36 0x10644598492957f 0x123c1df83ac9167) (w 0x8dc4c44ac1892a 0x2b160fd82fa9587 0x2b1e0e681cb04e9 0x273e1ba8377139d))) (q (q (w 0xe9c4dc84750925 0x2b2e09586fc9593 0xbda566c3a50a49 0x80c0f182150586) (w 0x25bc42b4acf94e2 0x142c32c884a95a3 0x22cc4f54ad38a12 0x148a459c3a5134e)) (q (w 0xf042494ad5874a 0x17b403e4ad78796 0xd4538407d8ba6 0x40c24745d3959e) (w 0x2b6625f848e8bdb 0x2b6e233847d091d 0x1e7a56ec2811515 0x4bc55f479f883a))))))) (q (q (q (q (q (q (w 0x148256fc2fb05ea 0x84c4c64ae18a66 0x4bc10181e303c2 0x17e24c6c2f705ea) (w 0x7bc4de4ae392e2 0x2b9612a8010937b 0x41e0af810702f5 0x57e04f80a90dad)) (q (w 0x57c3a5809b0dc9 0x2b9e214857282bf 0x13e2355c4250d55 0x1cb2558c4251562) (w 0x2ba63e7874b02b6 0x1d1245bc283116d 0x1fd2575c7e70152 0x19e2576c6f1053e))) (q (q (w 0x2bbe42980110016 0x2bc614c82930015 0x2bce14c829315dd 0x2bd614c829305dd) (w 0x1f5c008800b0ecd 0x7340e5826c95ef 0x2be60f680110016 0x2be257bc01515ed)) (q (w 0x11dc2344af9802a 0x2c008866495f7 0x2bf63a880150ea2 0x2c00880150ed5) (w 0x30c3b54aff8fde 0x2f406181de9603 0x2c0605e8b009607 0x2c1610d821504d9)))) (q (q (q (w 0x209a583c22f04e9 0x1cea584c4270866 0x1bda585c4d309aa 0x1c32586c7390942) (w 0x15fa587c83b0942 0x25042044b11889a 0x4c406181909627 0x2c5e099892c962b)) (q (w 0xe5258cc1f905f9 0x14742dd4b1b88ce 0x2ac058892c963b 0x13a420140b18266) (w 0x2c7e067819089d3 0x11a456c4b21957e 0x20f256cc389071e 0x2c2e585872f09c2))) (q (q (w 0x2c8e0f886230d31 0x2c961c4838b09d9 0x4da4bccb0b12f1 0xe524fdc48f13f6) (w 0x9ca224c449089e 0x1552585c0330072 0xf2c50e4b278a02 0x170a594c5bd0b7e)) (q (w 0x166423f838b143a 0xe2422d4b2b9652 0xe3c22a445988b2 0x24360b0890c88b7) (w 0x2cb63ab85a30e81 0x13fa4c9c53f1325 0x16843a94b2f889a 0x2cce19285bc9663))))) (q (q (q (q (w 0x246a59ac4510729 0x241d64b3788f2 0x151259cc469147a 0x2cee2dc82210796) (w 0x1d6259ec4d30e99 0xf455c4b3f834a 0x2d0e1e385449683 0xb0a5a2c3190b85)) (q (w 0x2d2616a8b478206 0xf1c2a0857704e1 0x2d364ba8ae69697 0x2d3e1c5838f08ad) (w 0x2d4653c89c309fe 0xbda5a9c2d505e9 0x4b43324b559692 0x12341e08a0096af))) (q (q (w 0x2d6e036826c96b3 0xbec17a80fb0585 0xd441a78afc96bb 0x2d6e5ad827296bf) (w 0x2d86220845302bd 0x2b8a5b1c59b0ead 0x2b8e2e185bd08fe 0x2d9610e821904e5)) (q (w 0x2d9e3e084250f69 0x1ed25b4c5950729 0x162c1704b6b8152 0xcbc2e481050572) (w 0x181431d86c902f6 0xcec47e42e18686 0x277e1bc89de91fb 0x287257dc10115f5)))) (q (q (q (w 0xde44d14a1d8a16 0xbbe00a82ee9347 0xef258cc1351631 0xe3453e43bd878a) (w 0x12ce00684b294fb 0x29ca232c37308c9 0xdc41ec4a738012 0x2ca64b78b2887b3)) (q (w 0x2a52514c5051451 0x7b41774a95801a 0x2db6258875c85df 0x2bda4cac3431329) (w 0xcc5184af78fae 0x2dbe0fc8a709463 0x22925b8c34b067d 0x1c3b848a5847a))) (q (q (w 0xf428e8ab28ee3 0x20b421386f49567 0x2dd6187836a96e7 0x2cba5bbc9bb12b1) (w 0x4a44c34b25964a 0x2de62a98270930f 0x2d7416180090405 0x15ea5bec2d116f7)) (q (w 0xbda5bfc50b0a1a 0xeb42494b8185a2 0x2e1601982fa9707 0x15125c3c1fb1651) (w 0x25322a2c52114ae 0x1b5a52bc527072e 0x13fa5c4c74f0372 0xe2c1c7847708ae)))))) (q (q (q (q (q (w 0x2e2e04c80d888af 0x72a528ca510a61 0x2b1a5c6cadf03f2 0x16f25c7c129025e) (w 0x10a440f4b9185ba 0x3043324b938dd2 0xb5417b4b95818e 0x545634b978b7a)) (q (w 0x7b457880111733 0x62578c2930532 0x2e6e0058011002a 0x4a45314b9d90ae) (w 0x2e345c7893714c7 0x24c25c6c9cf0192 0xcc0664b8f8266 0x9b25cfc27316b6))) (q (q (w 0xf3c0274ba1845e 0x2e9625389589747 0x2e9e22284410379 0x26da5d4c12705ed) (w 0x540e844e589ca 0x2eae284800b0022 0x445d6c0150395 0x11e42cc4baf83da)) (q (w 0x1bc421488289763 0x186630c86409767 0x11c2320c48107fd 0x1062238c541078e) (w 0x55c2ec4bb5807a 0x4642ec415782b2 0x2ee61518270976f 0x26b22b6c56d1405)))) (q (q (q (w 0x123c24a8931077e 0x2d5e58c8b56935b 0x170a5c2c0351709 0x9d25ddc3c7078a) (w 0xa1436b4bbd83f2 0x2f0609682f6977f 0x1d7a5e1c1fb05e9 0x2d12478c4f511e2)) (q (w 0x2f1e29f8bc58f2e 0x1d625e4c13505f5 0x16440ec4bcb8b36 0x16f434085c2979b) (w 0x2f46192853b179f 0x2eaa5e9c1331589 0x2cce2de8b330642 0x2f56189831d1755))) (q (q (w 0x2b2a5ebc1a30da5 0x2c0e64acb8262 0x16943b14bd9802a 0x16843344bdb8cd2) (w 0x1f0a5efc67917bb 0xafc17a4a6794ce 0x2f8e2d0883497c3 0x23245f2c15b0e5d)) (q (w 0x16843ec4be78312 0x2fae28b840a97d3 0x29ba5f2c16b17c9 0x27c4144a6f8a66) (w 0x168c2d2885e97db 0x168c3df4a6794ce 0x168c3db4bef8b42 0x2fce2d187b897e3))))) (q (q (q (q (w 0x2fd643585a30f89 0x2fd42cd859f0f85 0x2fde2cd871697eb 0x2d06003800d1681) (w 0x21145fcc59b108d 0x5840b5871c97f7 0x2ffe2cd883a97fb 0x5743924c019072)) (q (w 0x97445f88c89807 0x540058668980b 0x2112603c84b0022 0x545774c098b36) (w 0x302e2cd87de95df 0xae4606c13305ed 0x304604d88c8981f 0x226a609c4450afd))) (q (q (w 0x103260aca030152 0xa0c1af4c178152 0x306e180835c9833 0x30762d281350f71) (w 0x307e28a820b0a61 0x2392610c31905e9 0x2a40c54c238152 0xa0404d895c984b)) (q (w 0xf2406f804c984f 0x143c28585ba81bf 0x1b40328ae48793 0x268443a87f280db) (w 0x2b9605b8bb88a1f 0xaf24dfc1e7137d 0x136c32e4c298d46 0x1b2e1a286ca9857)))) (q (q (q (w 0x136e26e84db0cbd 0x7c2615c4dd1855 0x8e12d825d0046 0xea212dc115030d) (w 0x260c2e34c2d816a 0x157e1f6855e9307 0x13da617c23304e1 0x295c2054c3189a6)) (q (w 0x31c0fc827294af 0x1b342da8a489867 0x294a524c5c9067e 0x16be52485af0b5a) (w 0x16f2524c1670b99 0x12ec2df4a538a66 0x28fe30b8a3e986b 0x2b9a61bc4530afd))) (q (q (w 0x9dc1384c398522 0x134c35788889877 0x30fe22089e0987b 0x1952618c4331861) (w 0x11cc0768021076a 0x13dc2e483eb00a6 0x5ec0c4818709ea 0x177c47b86c702fa)) (q (w 0xcbc31e86390c0e 0x14e1a1815b09c2 0x3b60b584d314c1 0x5ee16882cf1275) (w 0x1e821dac91b09fd 0x56c19743eb89aa 0x195629e8b1088e7 0xcba47ec4d511f9))))))))) (q (q (q (q (q (q (q (q (w 0xe52620c35d05ca 0xff62be897107fa 0x2922609c2b11825 0x134c2e4416382c6) (w 0xff623e83fc9493 0x972621c4410afd 0x30ac55148bf917e 0x311e1c1861c988b)) (q (w 0x19f630d867d0945 0x15f42bf856714e9 0x2cd62258b3494eb 0x2c2c55f4c4994ea) (w 0x7ec56282f516b6 0x2ca416a8b2a9617 0x285e1108a169897 0x15fa626c4250ae5))) (q (q (w 0x170a228c53508a2 0x12f618f8539097a 0x14d616882d705e9 0x2d72627c0a91191) (w 0x145412f4c5183e6 0x134c3578c1098a7 0x2b8e571857a8d5f 0xfbc02a823f00f9)) (q (w 0xcc42e581170232 0x178436489e902fa 0x1a5c34686150c12 0x282a02ac15b0686) (w 0x1f618c85330542 0x163639b858d0e75 0x1cee43784d31075 0x148a181c2810605)))) (q (q (q (w 0x16844304c55872e 0x315e04d88e490c3 0x197a62cc2730049 0x18641a64c5b885a) (w 0x317604d88ec8c33 0x239a62fc3e30729 0x3172124c2510492 0x14cc3e04c5d8502)) (q (w 0x10943774c618f7e 0x231a584cb090dca 0x14ec29148c782ba 0x134c213881c98c7) (w 0x9ca632c4f509f2 0xa541384c678436 0x2dae5b5874098d3 0x9ca635c1ef18a9))) (q (q (w 0x1c62636c29b03e6 0x445ec4bf797ee 0xca40a94bd983da 0x44c0a940498092) (w 0x4742e885fc8653 0x17f626a88c68ba3 0x2812463c85315dd 0x72c17a4a058506)) (q (w 0x1f9c04f86e095df 0x31c6598875698df 0x13ae50284eb1405 0x3de07b84830225) (w 0x44e21289d31405 0x274e37a84d30dcd 0x1d6a502c3f708a9 0xbb412f4b3d967a))))) (q (q (q (q (w 0x21a2639c6470c56 0x20da63ac7350696 0x2ad263bc73502ba 0x166c4364c798c2a) (w 0x31f629389dc98f7 0x31fe40e81610e59 0x320648486c90b05 0xbea641c1f716b9)) (q (w 0xd840f78c8585fe 0x9641984c8784be 0x193c31e835f04b3 0x322e29985c29913) (w 0x83e2e6820f0ba9 0x17561bd83750a3d 0x1cda646c6cb09b5 0x2da42df4c8f89c2))) (q (q (w 0x32460b587ac96d3 0x308a577c1cf15dd 0xeb2173c2e705d2 0x166c4144c93800e) (w 0x18ec3238c40992b 0x171a620c60d10fe 0x1e2426342c98592 0x1b3c2e447898992)) (q (w 0x325e2fd892a8d9f 0x2f6264cc2510af5 0x168c33c42418482 0xa340058011002a) (w 0x32760ad81889937 0x327e3a58c110dc9 0x20743a680a917cd 0x240455a4ca18fa2)))) (q (q (q (w 0x2efc3aa4ca389aa 0x185412f8189177f 0x2ad46504ca5923e 0x1f84464875a994f) (w 0x49c52a8ba89953 0x78c0f382b494ab 0x1f3c05487429957 0x209c14286e4995b)) (q (w 0x329e6538724995f 0x56c35a4cb197ce 0x1de2659c3430316 0x32d600a80110016) (w 0x32de41d85fd0e71 0x32e638584a11055 0x20a265dc8bd09e9 0x1b9a65ec8250b42))) (q (q (w 0x20da65fc6df189e 0x32d2660c7db189e 0x12843ef4cb59066 0x1bcc25086d29987) (w 0x13d427b8cb9084e 0x331e2d087f0998b 0x33263f8859d0fed 0x332e38d84a110dd)) (q (w 0x329e3a18cad194d 0x2dca661ccc30e05 0x333627c84f509a6 0x1cb4416877300a9) (w 0x15634b8615189e 0x333466284d31995 0x325664a882a8ee7 0x231a129c25301d1)))))) (q (q (q (q (q (w 0x2a745e64ccf8b36 0x4643b287cb0fbe 0x141c0c581891192 0x2a7662582fa8a0f) (w 0x221a0a1c0470285 0x13d427b8cb9084a 0x27c3734bcd89de 0x14d45ae4cd1903a)) (q (w 0x20ac2ce882499a7 0x335e56882ee99ab 0x33661a8834f1969 0x30f63e78c3d1039) (w 0x22760af8b091139 0xbec24a803d1581 0xdac15581bc99b7 0xaae0f081e306aa))) (q (q (w 0x33762de84b10a81 0x328266fc31912b2 0x1a5c30a8ca71112 0x338e2698c1499c3) (w 0xd441b5824b02fd 0x25e46708bcc99cb 0xa146604ce189de 0x14b46504cc1997e)) (q (w 0x1a2c30a89091962 0x25e46708bcd0d2e 0x3b4587452d89de 0x2274673ccc31996) (w 0x227667081ad1612 0x185465380551941 0x14b45e683730d2e 0x3194373405592f2)))) (q (q (q (w 0x1a2c27c8ccd16e6 0x2c3c632452d90fe 0x33143b989d3107a 0x2dce654883c8ee7) (w 0x226e0af889b0ee5 0x2f364168cb91879 0x6f447283510c4d 0x147424a462782be)) (q (w 0xa9c64c836a9943 0xaae0d682aa9933 0x185412f8cc1195d 0x57c3b98697123e) (w 0x1f840b5883c9953 0x2bde0768af69973 0xe942918b43129d 0x231444f88a29687))) (q (q (w 0x30c4379489f89f2 0x332c2508b0f110e 0x274a660c13909de 0x1a2c66084f5113e) (w 0x5540bf489f90fe 0x1e3457b8cb49983 0x1b9c0b586de95ef 0x33360c581870136)) (q (w 0x742674c38f097d 0x20b2675c12d026a 0x29b413b8c23187a 0x2f145a282dd092e) (w 0x308e18c853314a6 0x1de43ba8ce30d11 0xd3c5ba47759226 0xad60f382b5037a))))) (q (q (q (q (w 0x10ac217849b07b1 0x209c4f18c3d01da 0x1f3c40e8821105a 0x1b242c28a48987b) (w 0x1cd4306834300a6 0x1f6c406877f109a 0x32c4434883710ca 0x25e461e80a9182a)) (q (w 0xad457b4c3d89de 0x30f40d68b090c4e 0x95c611877500a2 0x7bc18c813909de) (w 0x2d141bd8a768c4f 0xdee29989b11162 0xddc076841d1229 0x1d9c0e589130ef2))) (q (q (w 0x4441fb8ce48eeb 0x11744be81bd0022 0x269c057806b056a 0xdec3ba83df122a) (w 0x13bc5e0862716da 0x282c610896f0272 0x308401c831904ae 0x6b427443f7822a)) (q (w 0x151c15a808501ce 0x294c0ef8a770a9e 0xc644b7895b0a4a 0x14b40c544e992b2) (w 0xac42bb894f02be 0x4d424484e919be 0x16f408a84ef04ae 0x29b44ac84970632)))) (q (q (q (w 0xbcc16182d105aa 0xfde09c83f701f6 0x2c3c586858310d5 0x13d46618ccb0942) (w 0x18ec4a286c90d16 0x25e40c5860d10fe 0x226c5e681ad0152 0x2282274c13909de)) (q (w 0x25420e818b19ce 0xf7c296c9a7122a 0xbd450584e90eea 0xfdc09a812d04ae) (w 0x14b2313c139022a 0x32d2296cacd0a9e 0x150c356878d09a6 0x13344a7839f090a))) (q (q (w 0x13e427a8105083a 0x21fc300868b028a 0x26d2356c1150c1e 0x215c5cd841d0ac6) (w 0x125c2508ce70eba 0x1ab466647758272 0x10f2356c11504ae 0x2dfc4b385430a96)) (q (w 0x1dd435682b11826 0x45409c84e90a5a 0x1684435443d8b2e 0x165e250854b9106) (w 0x3332356cccf1739 0x167442f4775913e 0x6b465b88838b36 0x227429687750b2e))))))) (q (q (q (q (q (q (w 0xbfc18782f1087a 0x4e427781350c4e 0x1bca178c3f7022a 0x189e378843d8b36) (w 0xe7c24285f91369 0x133420e894f06ea 0x1a2c2cb84f509f2 0x13a4666852d10fe)) (q (w 0x4e427782570562 0x4e46704485822a 0xddc1ef81ce8a5b 0x3840d6852d082e) (w 0x4d424282b501ce 0x45409c84ef04ae 0xb4c16a81eb07ee 0xb0c179853516ea))) (q (q (w 0x2f12178c2f101f6 0xc641688b7d0a66 0x27bc3ce8cda87ef 0x294c5678577007a) (w 0xb5415f8b9712b2 0x29b415382b105de 0xbec4b7825707ee 0x1252242c31905ee)) (q (w 0x2f14161851d0206 0x25bc62582b50a5b 0x165e18c82fb05ee 0x147425384690929) (w 0xb5415f8b9712b2 0x14b418c82f705f6 0xbec4b784851896 0x2f12242c31905ee)))) (q (q (q (w 0x1bc2296c319172e 0x20722fcc829084e 0x29223bac7cf193e 0xdac19a8cd90a0e) (w 0x97c13b827f04f6 0x32c45b98775197e 0x1a3448f86150d92 0x4e40af87730d2e)) (q (w 0x27ac1d28abc84f7 0x141e17b82bf04ff 0x141c161810313d5 0x2b24488450785ee) (w 0xf416189ef03d6 0x141c1018009001a 0xbdc242825704f6 0x9ee17882fb03de))) (q (q (w 0x326408186a50929 0x2dfc16882ef0586 0x121413d82b106d6 0x9ee17882f705f6) (w 0x32c465381830665 0x1a5c11386150bc2 0xf8427c81ad0aaa 0x107422a851909d2)) (q (w 0x259c2be857b13d6 0xe3c17782a70ac6 0xefc24b84bf0726 0x40c15c8495091e) (w 0x13bc53882fd001e 0xbc4242827b061e 0xfec22a41838272 0x89c522857d04aa))))) (q (q (q (q (w 0x984153856306a2 0x247c30a8cb10d5a 0x13bc3b9815f0d2e 0x124c23a891089d3) (w 0x27ac1d28ad313de 0x11a2283c9310a22 0x80c00489ab1592 0x7bc12b84e90a0e)) (q (w 0x158c1b2825489d3 0x2dfc00880830462 0x119c24a40838562 0x15ec22586a5072a) (w 0x72c00a85630afa 0xc3c0ff84510106 0x20e1588b7f1262 0x80c4b385630015))) (q (q (w 0x13a41588b7f0106 0xbc424282570306 0x20e13d830f0272 0x25040c1c40b0ee9) (w 0x1dcc34b868b0c2a 0x152118c15f1612 0x8c402ac0d3035a 0x13bc24a89eb072e)) (q (w 0x14c39c42318272 0x20543c3885510de 0x13a6441827b8fbe 0x21bc41d86af0de5) (w 0x6b4356c8830fbe 0x8c4247849709d2 0x29c417e81030572 0x8c604182f1090a)))) (q (q (q (w 0x7bc27780551951 0x4e417884850106 0x153c44a891480ab 0x2b4c24989c108ea) (w 0x144402a89eb074a 0x4e4178848509de 0x219202ac2310106 0x2af44d540838b36)) (q (w 0x80c00484e9807a 0xbc412b823100aa 0x8c61ef873c80ab 0x2b4c4e08a65115d) (w 0x21aa178c511074a 0x24b239ec88310c2 0x2b3a3baca7103fe 0x174e53885d3176a))) (q (q (w 0x18d4538803d159d 0x21560f18c828f3b 0x2d7410c8bc50d59 0x4e4155885503c6) (w 0x1ab602a831509de 0x2d7410c8b450a95 0x215435684970942 0x13bc02a81e3062a)) (q (w 0x20c43340558272 0x25bc54e8a0a8107 0x78c5e3454b8632 0x166c43346ad862a) (w 0x220e2d0885c90c3 0x225634584271625 0xe9451284791479 0x22761d284929137)))))) (q (q (q (q (q (w 0x2eb244fc5a110c5 0x228600881ed0016 0x123c24a83bf097d 0x282c109836a877f) (w 0xddc45a44bf85ea 0x11a2457c3a5134e 0x24b60818b49174a 0x57c12f885b18c9)) (q (w 0x9dc15881ef0dae 0x14b42448ae30a46 0x1d243a88533168a 0x1d5c59883190eb6) (w 0x2d8c3ac485b80aa 0x216e02a885b12cf 0xad44dac5271789 0x29b413b81ad0ae6))) (q (q (w 0x1d342c1871d16be 0x1d5c2d0875310aa 0x4e427782570632 0x1d54212875b0e86) (w 0x259c4e0c0550e96 0x178448489750d92 0x1a5c34586910d1a 0x216c3aa842509f2)) (q (w 0x280242dc0550e96 0x14f42998a0b1692 0x2cf408949ef8a7e 0x29163a58755177e) (w 0x24244ba86c91381 0x1a2c348868d0bc2 0x27bc3aa8a030d2e 0x1d6418c8b450b7e)))) (q (q (q (w 0x1d2442d84970942 0x270602a874b04ae 0x138438e81ad1489 0x27bc293875b1382) (w 0x1d6418c8b450b7e 0x1d2442d84970942 0x31c242dc05504ae 0x216c02a875106f6)) (q (w 0xad44da89dc86f7 0x13bc12b8bbf0dae 0x1543aa83190272 0x1b242c1874c856b) (w 0x1a2c34685e11212 0x1c7427084f50d2e 0x1d5c42a82b5035a 0xdec18c875b0e86))) (q (q (w 0xad602a8c7100aa 0x31c418c889b0b7d 0x15442d82b5092e 0x1bda02ac05512ce) (w 0x1abc38642b5835a 0x2314142892886f7 0xae402947518136 0x2134029873490b7)) (q (w 0x21a43ed880d0efe 0x1c0c1bd871a936b 0x29b4158814d0da6 0x2d145e2852d05ba) (w 0x1a5a1bdc53314a6 0x5ac27a848514b2 0x1c0c38d870d09a6 0x14c36a448580aa))))) (q (q (q (q (w 0x1b7c37186eb0db2 0x7bc4da87510dea 0x45417b82fb0572 0x13d434b8615199a) (w 0x6cc27781a912f2 0x1541bd84850db3 0x1784640437b90aa 0x1a5c345868d0dee)) (q (w 0x1abc36984f5035a 0x1c6c38b870d09a6 0x57c65844858e06 0x1c940ae87d08d5f) (w 0x1aba375c18917ce 0x333408a82fb0a0e 0x25e427a86970c2a 0x121427782570352))) (q (q (w 0x15424281b300aa 0x15436c8bf6890b 0x1c621bdc37b090a 0x216c39b44858b36) (w 0x20443c188510fba 0x141e63d859b1752 0x141c5d482b904f5 0x141e2998b4484f7)) (q (w 0x2fdc13dc1a904f5 0xdec24b850700aa 0x26c21981848d5f 0x95c2cb86d3022a) (w 0x5ac0d6871509de 0x1c6c381870d09a6 0xf7c37e418590aa 0x12122cbc7ab122a)))) (q (q (q (w 0x1543578717030a 0x1c2c20e8596830b 0x7fc08a8c1514c2 0x14c15c82f505ee) (w 0x61437b84e102b6 0x1c1c381871b0e2a 0x125c02a870f0df6 0x29b20c2c6af06f6)) (q (w 0x54a2cbccab05ba 0x7fc241804d024e 0x95c2cb8b5d0b32 0x12f424b85bf10aa) (w 0x6cc1bd86af030a 0x9ec0c2437b830a 0x168438b418586f6 0x1d4428a89dc84f7))) (q (q (w 0x25045f5825e86f7 0x2b9c35886a7123e 0x9ec38946af850a 0x256236cc05504f7) (w 0xa9c66b82d5096a 0x1ab450583f714da 0xd5453643f78b52 0x25bc5958b5c8dfb)) (q (w 0x152c0a689588ea3 0xfdc3a881e30b2e 0xfde0c282570db2 0x282c15c80530569) (w 0x1c1c381871b0556 0x6cc277870f0df6 0x61402a825707ee 0x80a0c2c1850e7a)))))))) (q (q (q (q (q (q (q (w 0x2dec505403d807a 0x49c54488ea8557 0x1d5c5e584b5056b 0x31c40c280550df2) (w 0xc645fb4185830a 0x15602a8185062e 0x1cba0c2c28513b9 0x9721fbc9e91112)) (q (w 0x65c02a454b91b6 0x1c3e0f0898e8db3 0x1cbe29981330a59 0x1b7c37a86b70da9) (w 0x2c8242dc09f19a2 0x2e04161800f14c6 0x216c12f827706d6 0x325434b891f0bc2))) (q (q (w 0x1545398257198a 0xbdc15c84ef12f2 0x276a42dc2fb03de 0xe944f5849308ea) (w 0x4cc17b893110b6 0x154397819710b7 0x24b42e98cda8e5f 0xdac2de85770266)) (q (w 0x282c4c382d112be 0x15412b86ad0556 0x1cbe397873d0e5e 0xbec296892d1941) (w 0x236e02a813305ee 0x236c36c885b00a9 0x32ac168836a90b7 0x216c39e8751131a)))) (q (q (q (w 0x1b64397805504ae 0x1cbe48686b68db3 0x67402a81a10db1 0x2fc45946d980aa) (w 0x21ac2c1883a90b7 0x236e3ef886f0e72 0x16441f581c90d6d 0x300463d87dd0b1e)) (q (w 0x1afc2db859b0b1a 0x1a3436488db0d1e 0x1a5c2f0868b1212 0x1636277897909ee) (w 0x2c3c25085830e2d 0x16346658b0d1986 0x178448486c911b6 0x13dc34b868b0d1a))) (q (q (w 0x15f42bd841d0a4e 0x2dfc07580150ac6 0x265a2c6c4ef12f2 0x2b64008885b0ac6) (w 0x24c42c68a710396 0x13bc1718b7f0266 0xc6418b830f05fe 0x65c36c8369062a)) (q (w 0x1cda2c6c05514e6 0x166c2e487dd0686 0x1b2446d85ab18f6 0x1a340c285e11212) (w 0x20c31386970d16 0x16de277897909ea 0xe94484868b0ee5 0x123c249845f0f42))))) (q (q (q (q (w 0x125c5868cc3161e 0x163409989790b6e 0xc6402a819709de 0xc6439e86d9062e) (w 0x15602a81a10db2 0xc5e379809f1055 0x2e8a2c6cbed0de1 0xb406f45b78446)) (q (w 0x3de16f80f681bf 0x143a347c0c91729 0x48c565450f84ae 0x1661c880588db3) (w 0x2f421c8c313172d 0x4cc5ab490d83c6 0x1f629f807c925b 0x2e024c3c38d1519))) (q (q (w 0x140c528498d85ae 0x115e23a84568a07 0x28fa4c7c5051421 0xe2c32a49978a0a) (w 0x1416282855e8cab 0x31222afc1e914e9 0x25bc59549b583d2 0x276e4b78c4a9383)) (q (w 0x1624eecb7f15c5 0xf144c34059870e 0x19561c28654878b 0x26d21fecb7f07f9) (w 0x109c20449878552 0x116e1c5845a936b 0x27be51880371579 0x336a123c24717b1)))) (q (q (q (w 0x141a508c2f7168e 0x28fe2998a319556 0x2ad2522c28511c9 0x1bc441c87370136) (w 0x58441a4a518eae 0x7ec2a24a598e66 0x7ec4ad8b0a94eb 0x2a3626984f49513)) (q (w 0x2cfa4ffc39713fd 0x99420b4a9d8136 0x78c6284265964e 0xd44149836a956b) (w 0x1bcc618883a8527 0xd460d881ad108e 0x2d8a55ec0551811 0x7bc08a8627148a))) (q (q (w 0x2e1427e8b430926 0x153c4d38413012a 0x2b9a522c3a505e2 0x1b244ba85c90b56) (w 0xd0c306861109b2 0x1cdc5288839050a 0x166c3138c950fba 0x291463d80250b57)) (q (w 0x21545fd81a50372 0x291601280550e7a 0x104c03683fb0121 0x151c5d58255134e) (w 0x2b4c17885510a9e 0x31ea036c511074a 0x6940dc806d0b56 0xc541b483651812)))))) (q (q (q (q (q (w 0x9402a8a45061e 0xc5442a406d8e7a 0x584170860c8123 0x1f7439b89e909b2) (w 0x31ec2cd8b63119a 0x2f4c5628b5d022a 0x1544136836306d2 0x1b40fd8a750a12)) (q (w 0x1b6041873d0122 0x92048c34308e5 0x6c46044255957a 0x9402a806d05c3) (w 0xc5414c8b0a86c7 0x44c4a08a5686cb 0x1dcc5848bcd0d16 0x2c2445544739812))) (q (q (w 0x210c44388370b57 0x13345b184730fb6 0x304035806502fe 0x2d7408a8ceb05a6) (w 0x65c0d48ac505ea 0xda41b3829f0362 0x2544136809504ee 0xd9453a806d0aa2)) (q (w 0xd8c39e81fb12b6 0x251436488da80db 0xd8e0c4860d0c76 0x1d64379815b153a) (w 0x6c40d281b90e72 0x1ea402a88470fbe 0xd4446d436780da 0x18ec4a286c90d16)))) (q (q (q (w 0x1d64464860d10fe 0x20ec04a836917a6 0x15444a8826d0fbe 0x7ec2a2886710de) (w 0xd9c036881706ca 0x125c515406d8e7a 0x1540d28c0886a3 0x2d844a3815e86cf)) (q (w 0xd9c0124369812a 0x163c2c881c886cf 0x136408389d50b92 0x251436480911072) (w 0x62430686050c76 0x1f743ab834302b6 0x166c43687170e6e 0x9540db81b906d2))) (q (q (w 0x1b439e82e306ce 0x9402a82e1004a 0x1f7c0ad83628393 0x6e439c875906d2) (w 0x15442381b1034a 0x1b439e81c90f52 0x78c18a870e8393 0xb8618a8ab484ab)) (q (w 0x2c2c187822f15f1 0x7ec136895b06ca 0x7241508b7f0e7a 0x32c20d406d80da) (w 0x341ba801306ee 0xc563c08a0a8393 0xd8e5fe8be50e99 0x30ba1b2c45b077d))))) (q (q (q (q (w 0x2040df4367815a 0x9344bd436981d2 0x3041388b27082e 0x1f721dfc23307be) (w 0x40c5384473867a 0x273c563458f85fa 0x1dce05b81c28e1f 0x164a3c0c88d1175)) (q (w 0x16cc3c04593815e 0xa0c27c87990d2e 0x16d445b85728b67 0x123a3c0c2830b62) (w 0x11b41ec47a9892e 0x2a4a42ac4c9098e 0x145447f48878bc2 0xd7228ac6af0a26))) (q (q (w 0x4a449b42c98592 0xe2c23a8b829157 0x69c38b48b788d2 0x236e0568bb8919b) (w 0x16ba45bc8b71581 0x27f247fc4d3067a 0x7cc136497b87a6 0x118462249cf853a)) (q (w 0x27f60818a1288c3 0x104a509c635159d 0x1df41974a2b9222 0x1df6327863d06ba) (w 0x2456484691371 0x27be00489ee948b 0x2c9a387c0c90e1d 0x9dc5ad4a578ad2)))) (q (q (q (w 0x2bc4490801094eb 0x446088817e9243 0x269400b8b1b133d 0x2a4e25683c8933f) (w 0x104a3aec4ab0eb9 0x123254ec37506ee 0xcb255ec37906ea 0x73c57782fd0242)) (q (w 0x4860ef81db0396 0x2952564c17f0375 0x235417c4a55863e 0x2ae40e88acc85f3) (w 0x1f3a46ac3a50f56 0x2b2e3a5872d0122 0x2b661bb83db136d 0x12ac42b88170729))) (q (q (w 0x12b455e44ab895a 0x190632089ca95c7 0x16ec17f858b067d 0x30e43e0433f8b86) (w 0x170a578c7b50dba 0x285429985950656 0xc043284a159432 0x25440124af78522)) (q (w 0xdc0198492961b 0x2c4e0b584c6961f 0x233c2498b0f0759 0xa5c0124b1b8266) (w 0x225644a84f69643 0x94323887f189d 0x109c48086829657 0x27de29f89f6967f))))))) (q (q (q (q (q (q (w 0x2ea2160c0fb0581 0xf244e54b43863e 0x2d1e05480249397 0x178e32385130bc5) (w 0x20da2f5c5eb0d35 0x1d3a5abc81d084a 0x1ce25afc82f189e 0x2d8e4aa833b0b3a)) (q (w 0x4cc0b88c930925 0x1e042d94b739636 0x20741f5872c8b67 0x2dee151827296eb) (w 0x925c0c2a308a1 0x6b46554b838466 0x23043f94b9586d6 0x2e5e0fa8c629183))) (q (q (w 0x2e6e1d581fd0a49 0x2e7623b847d1401 0x33aa28ac4290a29 0xc044034ba38466) (w 0x274148895c900f 0x1dce3b98190974b 0x1d2a5d6c53f0af1 0x30625dac7e712ba)) (q (w 0x2e7459c4bb99102 0x168c4354b399402 0x13945324bbf8b3e 0x4b40e644e389c6) (w 0x2612272c2fd1632 0x2b1417e82ff0572 0xcc5de4bc583f6 0x29f453d8b38977b)))) (q (q (q (w 0x204c42984ad1412 0x13ee29f84fa978f 0x13ea5e6c3210e3d 0x78c29f83250f2e) (w 0x13ee05781ba864b 0x1e5e39983430fb1 0x8125becb7d1415 0xb541554205806a)) (q (w 0xc6428389591416 0x33400789fa97a3 0x9b413881a503fa 0x2864540824708f2) (w 0x2c4422989bb179a 0x30fc2ea857f07f2 0x2dfc299890d11ce 0x61c4448c0283fb))) (q (q (w 0xc645aa895893f7 0x2c4604e818a9503 0x15cc2b8823d0a05 0x2f9e0ae883896ab) (w 0x30b420e8beb94c2 0x46c3d58493026e 0x299c1d28717165a 0x17f441c47ab85c6)) (q (w 0x2cb408d87ab092e 0x2faa2fec71705c6 0x46c2fe8829084a 0x211459687370e2e) (w 0x6e40d081ad0366 0x1dbc12f45fd85c6 0x234c1de84548edf 0x14cc15081fd0afe))))) (q (q (q (q (w 0x162c31f873683fb 0x239c1538b33032e 0x1f7443685330a8e 0xef65df82e314ce) (w 0x15344d88ae503f9 0xc9453782a111ce 0x125c632884483fb 0x16542e1844d1222)) (q (w 0x1bc464d8b330642 0x1b3415882a711ee 0x151c1de88e70af2 0xc94299886d03fa) (w 0xb8c533881310a6 0x29dc46a41fd977e 0x245421c80af0643 0x18540c543bd934e))) (q (q (w 0x15cc31986b105da 0x149c2998865050a 0xe943d382010a46 0x25448a841d165a) (w 0x299c1de86f1134e 0x214c4098bbf05c6 0x30c444c88dc8403 0x2114488871710ca)) (q (w 0x235425684a7096a 0xef43788201154e 0x21b441c881310a6 0x2cb41d28bbf121a) (w 0x299c4d38095122a 0xcc4f7420185c6 0xb8c53389a70402 0xe42a785248403)))) (q (q (q (w 0xb8c53383a5148a 0x214c1ed8a7685db 0x23522a6cbbf1026 0x1534176881307be) (w 0x2482176c2e314ce 0x2fc100454d979a 0xb8c53382ed134e 0x11a409b89ea8403)) (q (w 0x30d231fc4a7096a 0x4dc22e8c2705fe 0x124c1c78a19022a 0x1fd431f8a3d1136) (w 0x1e9c59686f10402 0x3c55380bf015e 0x269c48a83a5000e 0x2db41718a6705da))) (q (q (w 0x2c3c46a4201977e 0xa143b787988c7f 0x23743ab80c90f4e 0x231434b891f0c2a) (w 0x1c5c21c88650de2 0x12d453b88451456 0x214c24b84ad094e 0x10741d28bbf1026)) (q (w 0xbb44d38095122a 0x18fa366c2e314ce 0xbb44d386cd0402 0x8061718a671026) (w 0xa0c45d8c7312b9 0xb9e054828305ce 0x1cdc04e8ca31071 0x1bc45d98845165a)))))) (q (q (q (q (q (w 0x6cc0db819d0352 0x299c1938c8b10ca 0x12d4100882905c6 0x3dc0a941b3977e) (w 0x48c0c986d1009a 0x2504588875714d6 0x1ac435382e90c2a 0x2ecc1488c390ca2)) (q (w 0x1fd410088290de2 0x12d464588650366 0x3de5df82e314ce 0x17220dbc4d51071) (w 0x1a34364886d0696 0x1cdc42281b71406 0x20a407b81a7036a 0x27140d987f50402))) (q (q (w 0x16fc2c58c8b10ca 0x12d42e185390a4e 0x3de1718a67177e 0x27a417582e91309) (w 0x1cdc4ab815b1882 0x185458842e98fba 0xc9e464883885db 0x20a404e86cd8fba)) (q (w 0x11bc33e476f8402 0x13e427b83af07ce 0x19c4345840b0812 0x2743b7861110fe) (w 0x211437885f9165a 0x21440d581a70326 0x20a42cf82e31022 0x1fd21d7c1390402)))) (q (q (q (w 0xd72237c1b305d2 0x1a5c446867d92ae 0x211421381b709ee 0x1d5c0cd819f0de2) (w 0xbfc1d7873708de 0x1fd4100882901ee 0x27fc20540f78366 0x322c16d8bb08367)) (q (w 0x214c27143af9432 0x21f4205446f9026 0x2cbc33884790edf 0x2c4443286111432) (w 0x1074378809d174a 0x214c23784ff035e 0x20a41718a671026 0x1c5c180811b0402))) (q (q (w 0xba45df84ad01ee 0x127c646886c85d3 0x306c20e84f709f2 0x9f4323868b0afe) (w 0x257443f853304ee 0xb9c0548c2510ca 0x2efc3c1881110a2 0x80441482e314ce)) (q (w 0x3dc38b83010236 0x9ba173c2e9108a 0xcac2a481f501c6 0x28646458a150b2a) (w 0x15fc1fc8a77072a 0x14cc5c082a311ce 0xd5c5df881310a6 0x2cb4173802501ee))))) (q (q (q (q (w 0x1cda0fac2e314ce 0xcd4082817702fe 0x22343018c1b028a 0x13e41fd81550d2e) (w 0x125c53b887b1152 0x46c5df881310a6 0x41607b87170602 0x176402381090281)) (q (w 0x127c32f85e90f22 0x13e405080a50936 0x21fc30088f711ba 0x46c323864b0c9e) (w 0x5de14784250602 0x9be24d849f0cbd 0x29416580ef1311 0x180c46e81450142))) (q (q (w 0x22a427c86970c2a 0x1b2c43643fb8236 0xfec3d5c26f0f33 0xa2414781771836) (w 0xc043c1881110a2 0x211421280f70e2e 0xf8c100882905d2 0x13e424b89c290fb)) (q (w 0x1944327852711ee 0x214c1c7887d06c2 0x3dc38b8301177e 0x20a41748845084a) (w 0x81c542487d8402 0x126c24f832b0cba 0x280c27c82db07da 0x23dc2e185bb0ae2)))) (q (q (q (w 0x1934327852712ea 0x10941ab83610ca2 0x9bc3cc8c1a840f 0x81c147878302ee) (w 0x204c429887d14ee 0x1c5c18082e9108a 0x167c100882901ee 0x204417185a5177e)) (q (w 0x1564482417790a2 0x1a4a44cc6cb09b6 0x25044ba867707d2 0x2416212868b0d22) (w 0xf9c1f6866f0ced 0x1a7c29889051406 0x21b2333c4250cce 0xa3c2128c1b1132))) (q (q (w 0x214c53b82070f06 0xba442288651026 0x20a407b87170602 0x16945df859f0402) (w 0x19be428881105c6 0x176402380ef0281 0x23740c380a1014a 0x191c325887f0c02)) (q (w 0x5dc33385e90cde 0xa3c08d8783093e 0x214c43e8a77040e 0xc0417488451026) (w 0x80441480f70e2e 0xb8c2d28bbf0b3e 0x50643288511022 0x13e41fd88070d2d)))))))))) (q (q (q (w 0x81c144828f0282 0x2194212887d14ee 0x204c42980d303ea 0x16943c1881110a2) (w 0x804414859f177e 0x211407b87170602 0x5061718b2d05d2 0x2e5c0bbc2db0655)) (q (w 0x4141cb8a191916 0x14cc338857f0816 0x2574432861104ee 0x17e404e8ba51622) (w 0xb9c01281410de2 0xd5c18082e9108a 0x8044148a67177e 0x1c5c1718b2d0236))) (q (q (w 0x134c41c410581ee 0x109c0fac4f70283 0x81e43682011052 0x2f1c1d7841d0edd) (w 0x1a2c1038845095a 0x62c308887f0ce2 0xb8c5338bbf013a 0x1c5c08d82011052)) (q (w 0x158c64d420781ee 0x112c1ca8a77179a 0xac4523845111ce 0x14cc19282070de2) (w 0x299c5df881310a6 0x20785c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1116972981198831736),(17,747804643539490373091471999016),(18,1425454),(30,1035937327380496551),(32,75264229494205337832972438),(36,75263602025642968384438417),(41,2535548817783202240660741470543901),(42,106115153797167),(44,1085495068646342861),(54,16644579511),(62,75264524651099022461124785),(65,16644964464),(72,11585118260681968443421),(88,824246152782291087),(104,1562811199614845007),(111,114910240563337),(118,37782510941179011878084630),(122,127242468005662085500534803),(123,10268590135),(130,86869069537335),(131,85837127803408787347546131),(133,3122240455364105195389349438561857214248787978),(134,37782510941183410327478320),(136,4462655056206179551408873255616652),(137,4169432588352093806640),(144,614076899472173896322188918918),(160,68727127941213),(161,46528334626506628647457288874960748550),(163,7489814993673575350352),(171,123615100178952994481725446),(175,927828394320977935),(177,117570471193471488694116358),(187,9039769388963176186008),(189,1085473625216540847),(193,6775032971587638688958650448732174),(194,4169432588351825109009),(217,12323397862743259406350),(219,62678673104925),(228,932352336927637648),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(236,14905419600110310195234),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(246,107214464712872),(248,10847144912192706764806),(250,1585335795962355792),(254,8892199925674911957047),(256,13892468791),(257,1035923583082487942),(258,1035927981128999055),(259,1085473620719231007),(263,16616688727486171559200521059907477510),(267,109962371203209),(271,109413823348873),(274,70124486732194071539032209),(277,1342097980676988938),(280,113812742217867),(288,1026919682966642856),(291,1067478468093370536),(292,1121528813870096557),(297,71636529450430093679771784),(298,1085473625350676636),(300,94902890714776554564698127),(301,157240296464410),(306,71335109796399563205386415),(311,123314123386405014953541657),(317,15436283928),(319,127007485771922),(323,16617053857906804223007045228454756369),(326,819754099772031030),(329,869295894897729693),(341,8486331036855224877224),(345,7084346957107501006992),(346,9187518998980884619417),(350,1639371844329504812),(352,12416606359),(353,12081062034),(356,114859759342606277121900597),(358,517249969341432039186687935647780430217282),(368,106115154436265),(374,1950102071441276945),(375,1026919683100868776),(376,1117024664487215311),(380,64079857665644473118539925),(385,11806461178466844139537),(394,8486331036855090684078),(395,9150512881256066572303),(400,616563963442849776632230658182),(402,136905372475561),(403,1288092169550422030),(404,4381525416582647045594305558364296),(415,75264192533107112520720444),(424,10067058771),(433,86871888060443),(434,614085967080020912123780710544),(435,96768768483467),(436,37222603098597377640259602120770150536),(445,279805582297415712286745813009),(449,14794739153262386675778),(456,1121523862846480534),(462,1468229558448218118),(465,136904701452438),(468,1040445877024571527),(470,1035941177416278150),(471,1121528813870317779),(474,68917073743777711762563266),(477,616566985867709923647262564411),(478,616563963442849775532719087750),(479,1080990368299081867),(481,1121515067826962569),(482,16711819465),(484,16711983320),(492,30226244894692669982834698),(496,113263389532298),(501,12765583798204147130397),(505,9039931538342447481026),(507,1288115259294605334),(510,8892326058356624605360),(511,75264487744119319828267208),(528,13577366650333038239821),(542,136349106462736),(548,8412728724089973784721),(550,8892357587952331268290),(555,8855450582408893153424),(556,1080987069898670224),(557,1008923428546789520),(560,3568289393054962089273142158938163622671933474),(562,34458075586179676921987090),(564,14228807826),(567,1040455223813054578),(568,8855486620551492485288),(569,68727127679037),(578,136349643333656),(596,14295441555),(597,1013429227398725752),(599,123708346933398),(601,1026932878515314823),(606,1121523314298642585),(607,69520355917831526730317998),(609,1945599024791339022),(621,123315045737123898500644930),(625,8523422706478744092829),(626,58639654561377445085495434),(628,91819288445063),(629,34156139337732942140547119),(633,596757225045801650684908077250),(637,62568995426435877492088971),(640,1884387),(641,297137347494716228791800496162),(642,37480722217142522764345388),(643,9187564043225643098295),(647,1080969473349263407),(650,34155954789203220348674062),(662,1121523863517585558),(663,62481017768964913116192491671568973864),(664,13282196222757367775272),(666,103916131229862),(672,1080992019110232232),(673,1117020816129196200),(674,9150666051479267508390),(677,1771099123350428139534),(678,5050884557257033510424541899374731),(686,96218408804491),(687,75264524556531677361733805),(692,131957301805228),(694,5050854819189338533401534304747599),(705,940939013525403965817992208413),(710,927820695726317583),(711,116010759012502),(713,114363102011531),(715,616568195125877223662843969680),(716,16443408564),(723,1751966233396035638),(725,4868288379697495062773497252274198),(727,4612231007314788229180),(729,4464621025927287545903),(731,128103306305670),(742,14351864145614343323654),(743,37783212016548400826384464),(744,163424406938721689829441093638),(745,69520909405721580576882834),(746,15571148995),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,37783101295536166142435376),(751,3514655),(752,3547451),(753,11843282629912624226318),(755,3318025),(757,2957581),(758,118759269515411),(759,3350797),(761,3481873),(762,3547409),(763,14499591230488700059682),(764,927820695726727249),(765,3186967),(766,7121096297077602484279),(768,3449113),(769,3547417),(770,3416349),(771,3514653),(772,3547421),(773,3023135),(777,136905573728409),(778,3547423),(779,14647165183078376472610),(780,2515266397298923014271456770277404),(781,14499591248083033849922),(782,1801505829297111094),(783,1819520227806593078),(784,8855450584058294812829),(785,3186983),(786,3350823),(787,16644177936),(789,3383599),(791,3481903),(793,34155991687194967395319822),(794,1035943925054292115),(796,3383611),(797,3416379),(799,8523368653385798639754),(800,75264487744119320163844296),(801,3350845),(802,80273610948675),(808,4169432579004432842800),(809,3187015),(810,9187564041576979701936),(811,1837534626316075062),(812,127558852821199),(813,3285319),(814,14942313105852063088706),(815,15052993570294320398402),(816,190767348006926),(818,711649014735487006),(820,1035908187906162790),(821,9187564044322335940742),(822,23576857725373137717116934),(824,3481935),(825,3514703),(827,100957333674368742474727496),(828,80273610948722),(830,1441237650316468280),(832,16443449524),(833,1288072926217846801),(834,3514715),(836,1080944184179867760),(839,932341339932188702),(841,13577312604388730871887),(842,702641815480746012),(850,136355079839911),(853,4169450606599229603919),(854,1121528811319910569),(855,279805884750195533073965260814),(857,114363102478351),(858,1292566082363998234),(859,11585118278274758623261),(860,1661878294238453782),(861,1441187618846343197),(862,101167351906343),(863,3449209),(864,2914918868503522131982),(865,4169450602750334599185),(866,1292583126337929242),(868,3416445),(869,123617277192009961460531234),(870,157237813436430),(871,1945623766286172220),(872,100953275647418391828496463),(876,87421308977176),(877,235859270705244),(885,157240632008718),(894,75262753538480817680253084),(903,7637740263871517638790),(911,1121515068766748853),(912,118761216139399),(917,37782916774041236120223758),(919,37782326473739374294351901),(925,136347495702621),(926,2031846),(927,9039931532844889342146),(936,9187559539074112348340),(942,15101190345),(943,14020088512500852293692),(945,819735405792378934),(947,80273610948666),(949,864771402066083904),(952,10470252679),(953,554655172496268449266531500182),(954,1040432129304051850),(956,80273610948698),(957,1008886590141939808),(958,129361814882671981649944602),(960,4464621021529241034799),(962,1292601820317450300),(964,57491443542417847953778846112267059206),(966,98967590600828),(968,123616834470152191827386402),(971,1035913684591624253),(972,123616871363640339850395682),(973,14564352146),(974,8486452642841458229398),(975,113808983597131),(976,12765561280206010277917),(977,12766119758996068589594),(978,1040450275071418521),(980,14094090329),(981,155185376633509358640940783052152776179737),(1066,57491484107237055257115192608715653130),(1069,8523422696578978332811),(1072,136355548913776),(1080,8264925050529462878257),(1081,1639378441399271468),(1082,864786795631353905),(1083,12322934001327489499206),(1084,136355549855856),(1085,1026942225639678146),(1087,3383583),(1088,2629919),(1089,131956831314032),(1090,157784281153584),(1091,130872714015405558066536474),(1092,1288079525166702614),(1093,113813211979918),(1094,3547457),(1095,184172560187440),(1096,157784281120816),(1097,1008859099196284955),(1098,29319845686895725909254158),(1099,126450682552347),(1101,134705678319823),(1102,127008090218646),(1103,15436054643),(1104,1026919682631073959),(1105,8855473062466563088465),(1106,18112759891526742782501747786997104674),(1107,8486326530506415587462),(1108,3579064711049407315990),(1109,7637776301465502171283),(1110,4612208486017445355549),(1111,8523422702080093708430),(1112,1121528813870244045),(1113,1040456872140914830),(1114,68916778559838786648817806),(1115,1035941174060400774),(1116,8412670175645416308881),(1117,1441214007528063023),(1118,1080949679992873053),(1119,1292559484488859662),(1120,8855301932278463569979),(1121,16644882490),(1122,1585329197751664657),(1123,98967590600818),(1124,1288079525166702606),(1125,1013423728900579470),(1126,86321394499608),(1127,100615985512590),(1128,1932094823784398874),(1129,132506722082992),(1130,8523368653385798598790),(1131,14027399318),(1132,72846267160992591470190726),(1133,1085463728873414795),(1135,2398346977998698528794),(1136,2398328957552807952398),(1137,1292559484488826894),(1138,1771099121151404851214),(1139,1121528814205984944),(1140,1044962122311065775),(1141,136904768422041),(1142,2398346971950243561486),(1143,3579082725447916765198),(1144,37783396492990289057349692),(1145,4612208495364301094992),(1146,1657452763560935472),(1147,3514721),(1148,2892097),(1149,176478126571600),(1150,29319808793399880902377501),(1151,4612231007314721120315),(1152,157786428899408),(1153,114363102503110),(1155,3579082729848245289008),(1156,3383643),(1157,2892123),(1159,2580767),(1160,8892357580805304344770),(1161,80273610948732),(1162,127007553347786),(1163,716150961873731630),(1164,8264857495984155508782),(1165,8412728724089973891266),(1166,136904768684244),(1167,3547439),(1168,68915892971990466314748043),(1169,1040432131183337622),(1170,9150593972441799458873),(1171,2434136757675242939008448914014232),(1172,1589797059895279630),(1173,14315123807345938333762),(1174,6752310067928769839134),(1175,788217356300238987),(1176,1597590),(1177,1445764887162249230),(1178,3579064711052628901902),(1179,932341340804694166),(1180,16644571200),(1181,1085473625686343855),(1182,1013416029231235096),(1183,2398346971951317434382),(1184,3383631),(1185,2892111),(1186,3416411),(1187,127007553347726),(1188,2744607),(1189,2951834874649078087697),(1190,1044962120432017583),(1191,62871780463815627174445190),(1192,1040432130981970062),(1193,85766269542459),(1194,1035913683047817277),(1195,85769557909565),(1196,1121530462130938039),(1197,15503745190),(1198,2398328957551734079502),(1199,16443138194),(1200,1085495067303862445),(1201,132505111232621),(1202,118761551216787),(1203,16644292638),(1204,1080959577744744497),(1205,869295345141883022),(1206,1035914786183626779),(1207,16711983288),(1208,132505715417264),(1209,72543814295617704243101838),(1210,3481969),(1211,1914091971019407408),(1212,15033663581),(1213,113812741693515),(1214,1080987070167130256),(1215,1441187618644942865),(1216,7084382987553988771984),(1217,4612208495362153349176),(1219,9187564032778806075537),(1221,936862532081139847),(1222,103916131229846),(1223,33853944717761840547381292),(1224,1085473625417785500),(1225,1121528812326559913),(1226,4612203982417885093917),(1227,33853944681719847509622818),(1228,103915594293390),(1229,8486322025257252274310),(1230,1085491220020134095),(1231,8412728721340858810515),(1232,1080943079768596527),(1233,1026942225236975816),(1234,123708951306390),(1235,127007486197902),(1236,7084252354570109820987),(1237,14094229639),(1238,1026942225169875094),(1239,936862535503962271),(1241,8855301946026721869968),(1242,12322861933837510909966),(1243,1026944424662892738),(1244,115462613680263),(1245,9187505493132019597506),(1246,100615380688935),(1247,1116998273120706712),(1248,9187559539074112323751),(1249,1121523865866666196),(1251,136903694680169),(1252,136903694032953),(1253,9187577558973267247304),(1254,96218408665227),(1255,1085468127255675049),(1256,1085491219147604166),(1257,79171347521552),(1258,12765709898993713274909),(1259,136904298872982),(1260,1441220604597829661),(1261,9187559539074112315559),(1262,9187564043773922443440),(1263,116009685147786),(1264,1121528813870252208),(1265,3394610777814538117142),(1266,3579064711049407315982),(1267,3579064710499651502097),(1268,1288061931101593622),(1269,127007687565462),(1270,118761148563591),(1272,114363102093451),(1273,1085494518957400233),(1274,1035925232752582790),(1275,1121528812863414441),(1276,4612122915974116999197),(1277,1288115261442088982),(1278,116010826260627),(1280,8486475166888452751554),(1281,1585329197751697487),(1282,8265136755452319170704),(1283,75264635363109006095425736),(1284,136904298954960),(1285,8486331036855090659496),(1286,819742546979946512),(1287,130307229155533),(1288,8486430116596984217750),(1289,8486452634044761030790),(1290,5050916748232006472816148891484312),(1291,1040455771153162409),(1292,1121530463808970968),(1293,1035944476689227950),(1294,1080992019110232231),(1295,1441218405574606873),(1296,75264118786709951224545474),(1297,594278926414552331282430550159),(1298,127008090243279),(1299,1121528814205984976),(1300,2535581007851665260734022372622370),(1302,940931153109909574209830920251),(1303,1103508916796039375),(1304,5050916748534422449210336013197495),(1305,235851754438736),(1306,6715331001493094449206),(1307,2744641),(1308,1121523315305275561),(1309,14228807831),(1310,14497251526),(1311,616566985868173864784472055991),(1312,1558361475721682970),(1313,37783396411920546149933081),(1314,13892763783),(1315,1085495067505336465),(1316,14020088509750865256508),(1317,4612122915974116933661),(1318,8296332496021207130562548075782162),(1319,1585329197751664719),(1320,10552249264674559639599),(1321,1121530463808970936),(1322,75263602219314245438480520),(1323,8855473095458623422634),(1324,1035913683047768091),(1325,29319808829428677921341469),(1326,1585335794821431325),(1327,127008090022023),(1328,3579082725447916797974),(1329,828762947421692051),(1330,15503917257),(1331,1884342),(1332,175934276116540),(1333,127008089825415),(1334,1121502422705299632),(1336,100616455241874),(1337,127005875232903),(1338,96218408640561),(1339,1121521666105114818),(1340,1121523865866707160),(1341,9187564043226448634072),(1342,136905372664009),(1343,74960116147105199498666038),(1344,9187451442238298972310),(1345,1441220604597854264),(1347,1441187618846277661),(1348,1040432681274704047),(1349,1441220604597854256),(1350,1585335794821455960),(1351,37782510941179012280967216),(1352,14020088505352482938909),(1353,16711983329),(1354,1026934524561440903),(1355,123615100291544634567647238),(1356,14020966716625669070901),(1357,117269494144196338226946082),(1358,13960339651),(1359,68917073725758914401157277),(1360,1441187618846318617),(1361,122105197422654854925770786),(1362,1085463729074946190),(1363,932356186829086859),(1364,896312544523829383),(1365,75264524646614667106132162),(1366,132505111232683),(1367,936862535235526815),(1368,4169401058206027431950),(1369,128106460790951),(1370,101167352111273),(1371,1360178899908419598),(1372,972886384183664778),(1373,8265082710607321956496),(1374,1769667),(1375,873796744135131270),(1376,1035943376841785478),(1377,16616688737389691836617105506075492358),(1378,1040432681274695830),(1379,7158124910807975280774),(1380,4462605538603796465946735408185484),(1381,94908277609961269970452530),(1382,127008761307302),(1383,8486326528305781686406),(1384,15369437304),(1385,15369625702),(1386,127558852665510),(1387,15638012054),(1388,1026944424662917323),(1389,121510330286227),(1390,11806479192865622056977),(1391,7158165463547197513866),(1392,1121528813870399654),(1393,16711950531),(1395,13577312602188029493265),(1396,927828395126538267),(1397,7600923336362504347663),(1398,797233348962942992),(1399,7158165463545855164550),(1400,911196412064095052748571549750),(1401,7121253957703337918578),(1402,564559297937638673671957897362),(1403,34155991687204313780920337),(1404,8412526042313250930856),(1405,14832787611),(1406,810742502202261534),(1407,864790096045736000),(1408,7084337941660231131200),(1409,7158151948349799022735),(1410,101716571013289),(1411,96218878623886),(1412,1080977169931051089),(1413,8523269561548874842287),(1414,1040432130646196270),(1415,14496686215),(1416,1288072926217814033),(1417,12765561280206010277919),(1418,96217939001479),(1419,824246152782233734),(1420,100617260753031),(1421,69521204549132506755227802),(1422,9187577554024525258919),(1423,510083890325488161882828259462),(1424,132503030833198),(1425,13319008618069786681350),(1426,596756016009279053614869397660),(1427,129757808771242),(1428,9187577558973266985127),(1429,11843593371689775751199),(1430,12215107614),(1431,72846193360509896266252482),(1432,126454441336862),(1434,8892357580805304238225),(1435,74055119180119577168830658),(1436,8486497688185124487362),(1437,131957033476281),(1438,86867928915998),(1439,3579082724898160984081),(1440,14496882823),(1441,136901480038553),(1442,1121523865061171383),(1443,95662813470735),(1444,16443400371),(1445,70428415436174596618125454),(1446,15680241426590918377489),(1447,1080981022584717456),(1448,616566683673612449276073984144),(1449,1103483076057931942),(1450,500915584819723041118006952914951292125218),(1451,1080977166776877137),(1452,8597218685024296616130),(1453,96768768655499),(1454,101167352152230),(1455,86446460955412530855370799),(1456,8892344068353730928655),(1457,9150620974240502358075),(1458,128104850071694),(1459,8855364996965891448886),(1460,616563056305749694893415399605),(1461,7600878300365559554063),(1462,16711803081),(1463,824254949143756935),(1464,4612208486566060294173),(1465,569517707666493495338826170514),(1466,104579684157838665634660411),(1467,616567892451844588970341572791),(1468,111612242813070),(1469,1085463728604979342),(1470,8486353555403318870184),(1471,16175112368),(1473,11476754478),(1474,101167351849095),(1475,75264635363083714307678375),(1476,869281595943796752),(1477,82209907568657337390530567),(1478,7637780809464249835658),(1479,13087727775),(1480,1121523863249158325),(1481,8265069165717538734161),(1482,72542670466868099532832925),(1484,4624869764775942602002249773301894),(1485,127008761045127),(1486,8486497686535857045698),(1487,62266173752288553118916752),(1488,96768768712870),(1489,1022417732472496279),(1490,34155069282441684479819793),(1491,8892272009660182266008),(1492,101167352135833),(1493,124806650757288),(1494,1121528814205796521),(1495,8412526040113757872262),(1496,16443400372),(1497,927820695726858321),(1498,510089330454440614311525269518),(1499,1012654900665982928595003260938),(1500,1292595219824869423),(1501,136903225057464),(1502,824254950485975175),(1503,2031671),(1504,101167352135827),(1505,1040432681274720431),(1506,571983612963129057768741756954),(1507,9187564039926571450482),(1508,101167352037511),(1509,136350045986846),(1510,1121515068766822581),(1511,136904768422068),(1512,75264524574537828795793576),(1513,1040432681274695839),(1514,1121521114201645228),(1515,1013397337533513744),(1516,1026919682631098536),(1517,1035927979652366470),(1518,1035908187906162803),(1519,126453636219014),(1520,828762948898177171),(1521,15435980890),(1522,85765866643483),(1523,62674243395611),(1524,15435980858),(1527,15436529779),(1528,12214755418),(1529,123157517066336),(1530,2031798),(1531,16644243480),(1532,136354475171936),(1534,711654509138894875),(1535,16643940442),(1536,2031706),(1538,27505239328232134907518990),(1539,1035926881885814886),(1541,16643940410),(1542,101167352135839),(1543,101167351980083),(1544,10551947470166701629457),(1547,12322780866295170981919),(1548,1441214007528095791),(1550,1008889338719428704),(1551,1621361843598065703),(1552,1121502422369714342),(1554,1288072927291629590),(1555,2398328957001978265617),(1556,1819515829424324652),(1557,122408351372412926619615298),(1559,96768768458891),(1560,12987070839973862924305),(1561,932345739992227975),(1562,1121530462734844057),(1563,1085495068646047889),(1564,13577312602188029632529),(1565,96218677100593),(1569,1085495068646301872),(1571,2434171433598455644908287993331766),(1574,13577312602189237706800),(1575,10551947481162623344671),(1577,11142306355109513519118),(1578,127558852329543),(1579,1771099121151404851217),(1580,96768164479022),(1581,1010189298781407367250458460177),(1582,2398346971400487747601),(1583,1026937276696379469),(1584,9187527987483609186358),(1587,833262149673730190),(1588,788225053955334286),(1589,127558851551271),(1590,824254950418817166),(1591,7600923328665922953231),(1592,15436333086),(1594,1080949679992610877),(1595,1080949679992332315),(1596,1950108668511100942),(1598,8596691698438763839505),(1599,927827290380263451),(1602,100616455241785),(1603,792372905794208187097280798734),(1604,129357461045743320324849679),(1605,1121528813870317752),(1607,702630268997738589),(1608,819705163584626715),(1610,16644685902),(1611,10293733599277256081474),(1613,1026920782679605416),(1614,1288061931101593614),(1617,3579078221848289452046),(1618,1072128615400135867292757213198),(1621,1080963428250927248),(1622,927828388549615631),(1623,8855364976073895190575),(1625,37781108803954885181751310),(1628,8321753115),(1629,12987588777571517210712),(1630,15436726350),(1632,8117414155483744403483),(1635,126456723038272),(1636,136354878455872),(1638,1288108661419532310),(1641,103916198355110),(1642,136354878570574),(1643,6789212565475876470904),(1645,8486448143090188738710),(1646,75264635363109005356892328),(1652,9150593986187239162008),(1653,124806851911818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21140d68c8f0bf9 0x81c432886d0372 0xb8c59681050fea 0xa2c03f42e78de2) (w 0x400f80d901aa 0x186c2f78663073a 0x126c24f83e70cbe 0x6f427c8a0302ea)) (q (w 0x1c5c4088851108a 0x28ea000c42901a6 0x12b4246849308ae 0x34c5df85a50002) (w 0x102443f868b0be6 0x1844338840b072e 0x3dc38b811b0316 0x21941738429013a))) (q (q (w 0x2cb408287f5040e 0x6100882905c6 0x20a434b81411405 0x654378401f8402) (w 0xd8439b829101ab 0x3dc38b830113b2 0x9bc08541058002 0x41c2ac82e50bb2)) (q (w 0x13841a18a910d6e 0x1f74085c6b705d6 0x17f437880971072 0x138427b868d0d92) (w 0x4143fa81970e6e 0x223430186090bc2 0x1e0c4088851003e 0x109400080f70e2e)))) (q (q (q (w 0x1cda00fc2011052 0x1fd204bc4e1032a 0x1a5c44681050342 0x264378809709ee) (w 0x20a42128001003e 0x2bdc3fa401f8402 0x7e00f886c8133 0x2d4429381a50131)) (q (w 0x20a442980d30852 0x407b87170402 0x7c42284ad0ad6 0x68c3784099977e) (w 0x7c42280990237 0xe6c232401f8002 0x42c2e4810708da 0x21b43ee834307d6))) (q (q (w 0x102c20483d707aa 0x17844a089090d92 0x1a2c34686030c12 0x214426a8a030d2e) (w 0x1c5c41487831022 0x65c39b801f01ee 0x8040d08bb30de2 0x20e400081a5108a)) (q (w 0x10940d18844803f 0x204cc8291766 0x149c5a841078346 0x41c37882910ca2) (w 0xc042b58853095a 0x3dc38b801f0fea 0x2efc10080010132 0x42e269886c820f))))) (q (q (q (q (w 0x20a432788f71406 0x41c42282011072 0x1fd4082886c820f 0x7f200fc107003e) (w 0x4436883909a6 0x1f72082c01f10ca 0x7c43284d30776 0x1fd41718a67177e)) (q (w 0x41641c886d020a 0x285410d854711cd 0xb6c4e181a50656 0x21142568a191916) (w 0x7c4328533020a 0x2efc53380f70002 0x102a000c85305c6 0x250400fc25f18d6))) (q (q (w 0xd84323862b01ef 0xaa420e87a70b1a 0x239c5138277052e 0x231c4ce88290ac6) (w 0x29ec3fa82ff05b6 0x141c2e18a1913ee 0x14cc00087c310a6 0x22045414105895a)) (q (w 0x2743ee81079192 0x1d5c0cc8b7283fb 0x16fc3fa82ff03fa 0x119c23c883912b2) (w 0x113451088290de2 0x204c429844108a6 0x29f443680010f86 0x286a0fec105095a)))) (q (q (q (w 0x123c4d18477135e 0x25463c42018266 0x268c4ea84170d0e 0x27dc5e8420788be) (w 0x105c06084fb0517 0x18344a284c907a6 0x4b409381870cf2 0x574103848f022a)) (q (w 0x1cdc41c82010eae 0x282454f8721099a 0x21b453e81fd178e 0x204c4298105095a) (w 0xca2082c0010f86 0x150423c81e30446 0x26942478c3511d6 0x32c093831f001e))) (q (q (w 0x7f62568b0f0376 0x2b6c100cb6d07fd 0x110c33c8a09025a 0x43e18853015e) (w 0x81e2568b0f020a 0x2d1418c8a1d16b9 0x7f44ac859716da 0xe3c1ff41fd895a)) (q (w 0x19e4096899f16da 0x214c10381fd0182 0x2c3c08280010f86 0x11e44ac41fd895a) (w 0x49c48a81bb1236 0x18fc249806f015e 0x214c0fe83a5144a 0x12b400087c31026)))))) (q (q (q (q (q (w 0x226c4ac81ba83fb 0x22cc20c81270886 0x43e18853074a 0x1d420fec1fd095a) (w 0x49c0dd82078632 0x281c2ca8479091e 0x204c429843b1236 0x12b408280010f86)) (q (w 0x214c320422383fa 0x12b45048b6d05c7 0xb94221822285cb 0x28a20fec10503fa) (w 0xd842958529060a 0x25d432385730ae2 0x1f72111c61110fe 0x45441c82231112))) (q (q (w 0x11ac23c886d091e 0x107421d891b140e 0x1e0c408881310a6 0xa440d58717095a) (w 0x6bc37881b10fea 0x88e42f810510ca 0x204c4298b6d153d 0x149c32842e5895a)) (q (w 0x16fc2dd82e785fe 0x246c1118a2508f2 0x1bc414882e5083a 0x7f40d881af0fea) (w 0x414432881310a6 0x920fec4ad0eae 0xbfc13b82239616 0x9dc142822285cb)))) (q (q (q (w 0x3064172835c8447 0xb1c49342e586be 0xd7c1b0823d0412 0x18bc323856f04be) (w 0xa0c308887f12ea 0xd1c18485da85d3 0xbae476895d058e 0xe5c36080630a95)) (q (w 0x45c24981570bb2 0x2a417581150232 0x149c1748a5080c7 0x1c5c18f81b511d6) (w 0x2144237873700c6 0x2a43e187831022 0x219414181fd1052 0x42d48657020a))) (q (q (w 0x55e3ab84ad0a22 0x2d3c28e82f902a5 0x6d44758493009a 0x1c5c25e8127063e) (w 0x2044428873700c6 0xa0c0fe88290f06 0x16a432b810510ca 0x1f0c51c8a5f0a22)) (q (w 0x28243ab84ad0002 0x8dc1af404d82ae 0x223448f85db0046 0x194435883050612) (w 0x8e31282831872 0x250424983971499 0x309c3238115022e 0x149c2e182ff06c2))))) (q (q (q (q (w 0x6bc38b86f10046 0x282420e804d0356 0xa0c256865702ae 0x43c1881110a2) (w 0x1d5c08288650b52 0x8e28881fd1052 0x2c42026c4ad16a1 0x18545628063822a)) (q (w 0x30e432886b105fe 0x1bc45d9804d0a4e 0x219400087c310a6 0x7f44148757020a) (w 0x257a0a9c023004a 0x2b142df82f5025a 0x4b42f6415783f6 0x2d6c136867909ca))) (q (q (w 0xba600087c31026 0x55c14a8313118d 0x28e4174827702a6 0x940fd84ad14be) (w 0x8e00087c30046 0x54e1898b530b7d 0x62c2938b4d0c21 0x2bb416a809d0b7a)) (q (w 0x2d74610811504ee 0x204c0fd8ac51616 0x43e187f50632 0x185403182fa82af) (w 0x2b9c31986b103de 0x12b45a240638152 0x88c031c0630a4e 0x6e43788bb31026)))) (q (q (q (w 0x20a418c81570f4e 0x1fd4082886503fa 0x1d5c00087c30046 0xc644fe84688047) (w 0x1f0c256895908f2 0x1f0c5a28b590002 0x12b440981fd0002 0x2eec1ff41578046)) (q (w 0xf0451e42eb90a6 0xbac50482e305f3 0x16fc2e18b5908f2 0x12b40fe81051026) (w 0xe2c17c43018046 0x41401184ad05c6 0xbe6256885314f2 0x235c37881151749))) (q (q (w 0x178c3284329889e 0x1bc404e829106c2 0x288450384790892 0xbe4504841d0652) (w 0x55c3fa830105fe 0x7f4414802310be 0x219440988530eae 0x4042344023820a)) (q (w 0x281c23c891b1636 0x414409885311ae 0x43e18133091e 0x223a0abc4ad0046) (w 0x170c14886d105fe 0x1fd43788bb31052 0x6940d189a515ae 0x55c50482e315f6))))))) (q (q (q (q (q (q (w 0x21942568133091e 0x8c00087c3020a 0x1474642865082af 0x1bc4148804d0a4e) (w 0x6940d180990fea 0x12b40998493074a 0x1f0c082886510a6 0x8e0ab80230002)) (q (w 0x13614882ff0ca1 0x7bc3d3858d0c65 0xa4402682fb158a 0x2ecc37880010f86) (w 0x1e9c2c6825e809b 0x43e181ef03f6 0x41662a840a8133 0x149c04c88290b1a))) (q (q (w 0x18ac4a089751872 0x2ecc41486470c9a 0x20e20abc6f10522 0xae43ee832f02c2) (w 0x1e9c49f81ef05fa 0x1f0c04a80c9031e 0xd7c32386390002 0x664140873712ae)) (q (w 0x32405c87a70c4e 0x1fd439e88531166 0x43e1813300da 0x151c2bd41fd8046) (w 0x154447442e38a42 0x21940ab8025160a 0x1cf4110821b05c6 0xbec0fe806d0fea)))) (q (q (q (w 0x43e180230266 0x1cf40d180988443 0xcb20fec1fd0046 0x68c17d82cf0442) (w 0x191c31581fd05fa 0x67c38b830b06c2 0x1f0c03687f50266 0x7f6011886b0002)) (q (w 0x26fc167853715f1 0x2f4c0cf82fd05c6 0xa04432802503f6 0x1fd439e88530522) (w 0x43e1813300da 0x7f408d82770046 0x1a0c2ef877c8237 0x255c1d2815b1052))) (q (q (w 0x6ac09384af0e6e 0x8c03687f50e7a 0x46c3ab80010f86 0x2a0c436419f8fba) (w 0xc2c3ee887f0c8e 0x1f0c03687f50e2e 0x6ae011886b0002 0x27ac19680cd18cd)) (q (w 0x163c1678009001e 0x7ec56282fd14e2 0x1e9c608883883fb 0x46c3ab873d03fa) (w 0x43e1806d0fba 0x7f601186270356 0x88608a88891071 0x1f740cf81ab03fa))))) (q (q (q (q (w 0x46c3ab80230c4e 0x21920d5c1b5033f 0x238413b8283186e 0xe9435288290152) (w 0xc2c08d8757033e 0x7bc435806d0fea 0x8c39e81fb0f4e 0x15f20dac0010f86)) (q (w 0x9dc14188650ac2 0x7ec3d3806d0fea 0x26dc00087c30e7a 0x67c40984a50892) (w 0x1c5c0da849310a6 0x20a20fec1ab0046 0x238404a80a91166 0x46c3ab885303fa))) (q (q (w 0x1fd40d587170616 0x1e9c0f7886b00da 0x1f0c011873d03f6 0x232c41441fd8002) (w 0x255a171c0950152 0x21fc323835d035e 0x7f408a82e30316 0x1cf40fd87a7036a)) (q (w 0xc2c08d8757033e 0x1b43fa81ab0e2e 0x8c43580010f86 0x21fc5f38188836b) (w 0x1d5c39b867d0c8e 0x1b43fa830b0236 0x8c43580010f86 0x6ac38b819f035e)))) (q (q (q (w 0x25040d9818a8357 0x2540d541fd90fe 0xb8c1d2882885f3 0xafc27242e38152) (w 0x231c1198ceb0eea 0x9cc15182950a8a 0xb8c0128c6d12a2 0x204c0da82f90356)) (q (w 0x8c39e80010f86 0x46e0cf811b0eae 0x231a0cfca7716d1 0xc4c18f821f04a6) (w 0x123c24984790b7e 0xa2a0d5c0010f86 0x16dc33c83690a9a 0x4cc0938135025a))) (q (q (w 0x214c53b83950356 0x46c00087c31026 0x15fc29f853d0afa 0x85c16a8b428357) (w 0x6d618981530b7e 0x12d42db82171791 0x3a44638313036a 0x1f0c0d584010ace)) (q (w 0x14fc29e857d0002 0x5fc0df41ab8afe 0x29b4169806b04a7 0x14d417a813303be) (w 0xa2e5c282fb17c2 0x72c169c2bf1781 0x231c145866b015a 0xff42dc8987170a)))))) (q (q (q (q (q (w 0x1f0c40984a7096a 0x15fc29f811b0002 0x2f040e5428b81b6 0x16fc33582d5015a) (w 0x282a171c31302a6 0x123c05d80af157e 0x2c3c2df8bb11402 0xc06096896485f3)) (q (w 0x2d6423d831f04a5 0x19e4057806b173a 0x29b417c83010162 0xb8c463855f04a2) (w 0x6ac06d828b161e 0x15fc299853d0a7e 0x43e188130afa 0xa0c3fa40db8236))) (q (q (w 0x211400087c300aa 0x2b5c4e142538236 0x2ae40968301075a 0x2b4174867903f6) (w 0x204c4298b0f0176 0x3a2145c0010f86 0xc7c10f88c7048a 0x4b424789fd0626)) (q (w 0x1f0c40986791572 0xf3c2e1421f8002 0x231c0748313036a 0x2d0410f822d00d2) (w 0xa2c636827104e6 0xe42034c0010f86 0x2144638679025a 0x85c2a080e9011e)))) (q (q (q (w 0x31b413981fb03f2 0x9a42ab8554810b 0x144c17e85010d26 0x125432b81030a22) (w 0x18408c83970bb2 0x25d40c4818b0816 0x1a2c34886151282 0x4b427c83d30d2e)) (q (w 0x19e42128ab101d6 0x2b405987571052 0x21404a80b70176 0x12d453b84b10e2e) (w 0x94c0128069092e 0x204c42980db10ca 0x43e187831022 0x2162d4811b108a))) (q (q (w 0x36e074808b037d 0x1a9c27b83ed0ae1 0x4720dac42b0d16 0x97c0c4802701e2) (w 0x1242a041bf8316 0xe5423c847b0b82 0x2a43788829073e 0x21fc31581bf0136)) (q (w 0xe0c28883e3036a 0x19ec33f85fb0b4e 0x49c251848f0926 0x204c4298139063e) (w 0x1f0c24b881110a2 0x46c42287570002 0x27b2024c5a90ad6 0x28742e1421f826a))))) (q (q (q (q (w 0x123c4598a128517 0x87c04a825710a6 0x1f0c3ab80a91052 0x8843ee42e38002) (w 0x8863ab887f05c6 0x76411e89c70add 0x197417f83050612 0x1a9c0da88bb1832)) (q (w 0x1e0c40888510c8e 0x43e180550fea 0x25da171c11b108a 0x24ac3268c1f0856) (w 0x17c2e683610d32 0x97408b8119027a 0x8840c5825f0312 0x1c5c171887f0c56))) (q (q (w 0x204442885a90092 0x1543fa84970f06 0x21143ab80010f86 0x1e9441440498236) (w 0x1e0425084250e2e 0x125c024873d10d6 0x43e180550fea 0x325a024c11b108a)) (q (w 0x10340df81fd07ca 0xe5c1d288290152 0x124c43f862b1282 0x1c5c1b081270c8e) (w 0x1cf443584a10b6a 0x1fd424b881110a2 0x1d5c00087c300aa 0xe0a0dfc11b108a)))) (q (q (q (w 0x14f433f847918be 0x23ac25185bf091e 0x125c09c831f024e 0x14f439f41398b52) (w 0x13da174c5c30b7e 0x20e426884c507ca 0x191c327890911ee 0xf8c17482ff06c2)) (q (w 0x1543fa881310a6 0x46c42280010f86 0x102a17cc48f08be 0x32141b043298152) (w 0x1f0c27b8697111a 0x42c08d88450002 0x20a410f82031072 0x1fd412b89410652))) (q (q (w 0x27dc08d884500aa 0x144424983970f86 0x219417c865d0c3e 0x214424b87570092) (w 0x6fc2d480011022 0xd7c18487988657 0xd1e3c1885106c2 0x8d443682bd0599)) (q (w 0xf417d8313118e 0x192419586c909e2 0x187c28883470c8e 0xbe432e865f0d46) (w 0x211402a87f50926 0x1c5c24b89f70b52 0x12443281bf0272 0x43e1811b04ae)))))))) (q (q (q (q (q (q (q (w 0x214c40988511022 0x20a422281aa846b 0x1bc404a80a90552 0xc4c613895d118e) (w 0x1f0c02a87f505fe 0x45408d88450002 0xe542ca88c6857b 0x105c1b483dd0552)) (q (w 0x2540548829088a 0xbe63ab881310a6 0x2bc46382a906d1 0xe545ac8595088a) (w 0xd1c32f83e305d2 0xbe40c5887f0c8e 0x2044428881310a6 0x21143ab80550fea))) (q (q (w 0x43e189f70236 0x14f42df8c8b0e2e 0xd1c62d42f98b86 0x21fc2f9864701b2) (w 0x309c0c5813f0c22 0x16dc17c86f10136 0x4b433c82bd0b86 0x1fd411a8115026a)) (q (w 0x27dc422875700aa 0x6fc09c8717092e 0x1f0c08d804910ca 0x204c42888110002) (w 0x134427b404990a6 0x2a2c3ee4139883e 0x1b343ab41bf90da 0x6fc11ac64710fe)))) (q (q (q (w 0xae45d481bc857b 0x1cdc2be805301c6 0x231c4cc829304a2 0xa8443682dd0fba) (w 0x1fd418c89591276 0x1e0c4088851057a 0x1d5c24b811b108a 0x12401280010f86)) (q (w 0x49c2c787a8857b 0x21ac0fd84a10e2e 0x46c42282bd0e7a 0x43e18049004a) (w 0xbe60b187dc857b 0x25d40da88a50ae1 0x184443f83050612 0x6d60c5895d11da))) (q (q (w 0xbec56289db05ed 0x211402a80250657 0x43e183190236 0x1bc45768068868f) (w 0x25d42b9841d0866 0xd1c08a818b0c22 0x46c4228055004a 0x1fd45a285270ad6)) (q (w 0x16f2034c0010f86 0x2bb45ae82d518fa 0x7ec58582f504ee 0x211402a80251026) (w 0x1f0c3fa83190236 0xbb434b43838002 0x99c4b988c51052 0x29b4610829f15da))))) (q (q (q (q (w 0x15401282dd05aa 0x15ac00087c30fea 0x1a0424b811b108a 0x45409984890eae) (w 0x12c42a085bd068e 0xc642b584970706 0xbb600087c30fea 0x81e00082070f85)) (q (w 0x204c1038af31615 0x46c4228055004a 0x1f0c1a3812d0632 0x106441442078002) (w 0x2bb41338069013a 0x29b417583c104ee 0xb745e681fb143a 0x4cc3ab820702a6))) (q (q (w 0x211402a8025068e 0x256418c856b0236 0x43e187f5168a 0x1a455a82ec80d3) (w 0x1fd402a80250632 0x46c42280010f86 0x1f0c03687f480d3 0x1a603482078002)) (q (w 0x4cc0de844b0355 0x256417b8ba914ee 0x231c16e834f02f6 0x204c42982690486) (w 0xa84536832519a6 0x154012806910ca 0x81c18c811b108a 0x6ae00087c30fea)))) (q (q (q (w 0x4cc0de88db0395 0x5ec17b8ba91782 0x2842175c1f9069e 0x12d448881bd031e) (w 0x17242c58959094e 0x38c27b868d0d92 0x1cdc2be81b7083a 0xbac463829304a2)) (q (w 0xcd466981ab04e2 0xc945368b0b10da 0x219415082070632 0x1fd402a802500d2) (w 0x43e1881310a6 0x2842034c11b108a 0x6ae58580c90266 0x125425384110abd))) (q (q (w 0xb0c4fe8cdb091e 0x9c40f988c705ee 0x204c00087c31616 0x72c46d81c0840f) (w 0x6ac1038127025a 0x204c03483570236 0x43e1827103f2 0xf9c14382bc8357)) (q (w 0x13e427b83990936 0x19c434589b50816 0x62c38b861110fe 0x20444288115024e) (w 0x211400087c30f06 0x1d5c42f80690236 0x16fc25a81c0840f 0x81c17b828785aa)))))) (q (q (q (q (q (w 0x30437885f91052 0x21140e58b0311b6 0x2c2c03483570236 0x2540fc81f31026) (w 0xb1400087c304e2 0x1f0c0d582d30356 0x23dc3be41ab8002 0xb4c11981ca857b)) (q (w 0x43e181f91026 0x14c43642eb8356 0x123c43d817f0e6e 0x3e415c88cf0eae) (w 0x4b45e089fd01fe 0x8b42be87dd0396 0x231c12382450486 0x7e40d5826905d6))) (q (q (w 0x2044428885303e6 0x1f0c08d88450f06 0x19e2029c8130002 0xbec5c280f9825a) (w 0x1f0c029827316b6 0x4fc27c40538002 0x2e942f9868b01b2 0x20a4308887f0522)) (q (w 0x3040c586f10bf2 0x46c4228095015a 0x12242e1413f80d2 0x91620d84710357) (w 0x4b433c813f185d 0x1d5c0938717026a 0x45400087c30266 0x2ca2123c05310ca)))) (q (q (q (w 0x14c161826985aa 0x2c2c12382f705f6 0x3c00087c31026 0xafc029875085d7) (w 0xbdc0fc82eb0396 0x91c17d88131616 0x20e2029c0010f86 0x107447e424782d6)) (q (w 0x22dc0b789f10e6e 0x1f7453186791072 0x2b140fc8267119e 0x1a408d884505f6) (w 0x4cc13b80010f86 0xbae02980010f86 0x1f0c4a88075134d 0x16fa176c0c10002))) (q (q (w 0xb0c20d82d50912 0x3c17a827500ea 0x39415b40758182 0x39603b84170496) (w 0xf745b68a770515 0xd5c409885301ca 0x1f0c0f980c100d2 0x39602982630002)) (q (w 0x214c1ee8b6d033d 0x2d2c0d5419f9026 0x231c0cf84170836 0x98c0f980c1052e) (w 0x43e182ed00ea 0x1cc122419f80a6 0x1d40f9819f01ca 0x43e180c105da))))) (q (q (q (q (w 0x1d609a80f880e7 0x1ce00087c300e6 0x39600080750f85 0x14cc64584891299) (w 0x4fc119895081f3 0x1c5c3ab80f910ca 0xbac08a80e5024e 0x50a07cc0010f86)) (q (w 0x7642eb85e701de 0xc24052823d0a52 0x2c442b88573058e 0x25d41af83610316) (w 0x1a4444686150c06 0x109445484f90d2e 0x5fc16f85be81df 0x5e40aa87370102))) (q (q (w 0x231c1af8187066a 0x133414a888d0c2a 0x15cc08986f10d62 0x6d4293821d013a) (w 0x125c24d849f0b86 0x2044428842501de 0x1d5c02982770f06 0x20a408d884500d2)) (q (w 0x394093871700a2 0x1f0c175811500e6 0x14607c885f0002 0x231c04e82c5040d) (w 0xa5c14e86f10bf2 0x3e402888650546 0x1d5c02980731052 0x14608d884505d6)))) (q (q (q (w 0xa8c14b8287118d 0x46c03482eb06ae 0x14c17d81f305ee 0x1ce00087c300a2) (w 0xbdc562826905f5 0x1cc00087c300a2 0x149c24b85c28103 0x25d447b857309f2)) (q (w 0x21b2072c64d0c9e 0x3940df40ef9516 0x231c14a86f10866 0x7cc03988650102) (w 0x14c13b805105f6 0x1f0c034811b108a 0x2b5c2a040518002 0x10cc552886480a7))) (q (q (w 0x1cc63486f080e7 0x231c116811b108a 0x1f0c028831d0626 0x7d442240738002) (w 0x1ce039886d0236 0x2234040cc3b06c1 0x1a417f80730d2e 0xc7418988c7045a)) (q (w 0x1ce00087c300a2 0x1cc05680bd0381 0x1f0c028831f06ae 0x1ce034811b0002) (w 0x136c072c1170bb1 0x6240c58061093e 0x1d5c20484f909ee 0x30c05988290bf2))))))) (q (q (q (q (q (q (w 0x2044428801b018e 0x25408d88450f06 0x23dc323894110fe 0x25411a40b38c9e) (w 0x13e424b86d081f3 0x22ac09488290bf2 0x211400087c301f2 0x23dc32389410236)) (q (w 0x176209fc6790c9e 0x13dc20484db00c2 0x21944b182cc8287 0x10742788425083e) (w 0x2044428849f0286 0xc7c38b85a90f06 0x211400087c300a2 0x13d20a1c86d0236))) (q (q (w 0x62c08c81430282 0xa5441487570312 0xc4c46380bb016e 0x25408d8845063a) (w 0x1b24323894110fe 0x3ac32788f70c92 0x1c5c43680b30cf2 0x43e18051063e)) (q (w 0x25e427b414180e6 0x4fc064816d0bf2 0x2cc33c814101f2 0xc7c38b864f11ee) (w 0x211400087c300a2 0x1ce039886d0236 0xbfc0398a830fb9 0x1ce436806900a2)))) (q (q (q (w 0xa543788c311071 0xc7418988c704e2 0x21b408d884500a2 0x23dc03980010f86) (w 0x2a9443280810c9e 0xc7418988c705fe 0x1a400087c300a2 0x91c3ab408180e6)) (q (w 0x18e41988155119e 0x1f7419e8a830c8e 0x21b40398081044e 0x43e1805105fe) (w 0x86c55a405180d2 0x1c5c185895c80e7 0x2f4c08a81270eae 0x2544358069158a))) (q (q (w 0x7ec136827712a2 0x43e180510e7a 0x4cc4ae87568103 0x1a400087c3022a) (w 0x193c2d88a328167 0x1bc421983610ca2 0x231c14b829510ca 0x2cc17e821b059e)) (q (w 0x25413b808105fe 0x46c422895104da 0x1cf40fd886b00d2 0x20600087c300a2) (w 0xbec0408551142d 0x1f0c028873d03f6 0x8bc46340f98002 0xbf4167808101f2))))) (q (q (q (q (w 0x14439e81fb05f6 0x1d2028c0010f86 0x1f0c04080510466 0x22fc0c540518002) (w 0x2d4c52940818136 0x88434540f98626 0x12209fc0510f4e 0x4fe09f84f9093e)) (q (w 0x43e181330ead 0x50e1ef89a68283 0x25400087c300ea 0x1e9c0a080a91052) (w 0x29dc09f419f80a2 0x94c235819f0e7a 0x10fc21c8865072a 0x204c429841d088a))) (q (q (w 0x1c5c0c0811b108a 0x20a400087c3024e 0x50402887a70152 0x127c24d8048827f) (w 0x1443d3811b108a 0x1d409f8592833f 0x2a441480010f86 0x4fe0a080510f4e)) (q (w 0x13e44328253033d 0xe9420c841d088a 0x1e9c08d8845015e 0x1c5c03a818100a2) (w 0x1a2c00087c3024e 0x45409f818b10fe 0x126c62341ab8282 0xf9c250849f036b)))) (q (q (q (w 0x6fe20484f909ee 0x2a8a0dac4a10369 0x287c05981450596 0x1a43c1861f0616) (w 0x183c30080510f4e 0x108c20f81b50c8e 0x19c443f868b037e 0x50408a818b0c22)) (q (w 0x14440d58829027e 0x21143e181270e2e 0x214440880010236 0x51626788388167) (w 0x6d427a80b30cba 0x20a40df8423083e 0x204442885110356 0x49c38b811b108a))) (q (q (w 0x184433880010f86 0x4fc0c5887f0d16 0x20e2059c141022a 0x6ae27a810b8216) (w 0x21fc345811b108a 0x50408a813f0316 0x21b426d85c8837f 0xd642df85db0b16)) (q (w 0x204442882ff060a 0x62c30686c90f06 0x127c24b8115027e 0x9e413e811b108a) (w 0x1c5c0df819f00d2 0x60400087c3024e 0x1cf402887a70282 0x16dc1b440b38166)))))) (q (q (q (q (q (w 0x107c41480af0afe 0xd5c08d8845083a 0x134441c41d980d2 0x46c42281d909ee) (w 0x21fc345813500ea 0x9dc08a813f0316 0x6fc0cf825310ca 0x43e181270e2e)) (q (w 0x1443d381410302 0x9f4059835d0f56 0x21fc32381bf033e 0x49c38b813f0316) (w 0x1f0c3c1881110a2 0x1a408d88450002 0x60408a80510f4e 0x51432f40758282))) (q (q (w 0x13e427a84310167 0x20440938717033e 0x46c42280010f86 0x82416385db0302) (w 0x8dc3c18c2711ca 0x1a462e82810102 0x62c43f868b10a2 0x1e9c03a86f10136)) (q (w 0x2060a0811500a2 0xe04216804909f1 0x21fc345808106fe 0x1bc4140809b0316) (w 0x4540a0818100ea 0x1e9c034811b108a 0x74107407580a2 0x9c1048ac2803b)))) (q (q (q (w 0x97c12e80f100be 0x185448f818b0312 0x3bc0344081858e 0x1a5c077c88d0fba) (w 0x4fe08d884509f2 0x214c45980850e79 0x1bc4222827700ea 0x1a402887a70502)) (q (w 0x50404a83268283 0xecc02341418fba 0xc141ae82cb0292 0x179454d85ff023a) (w 0xa403085cd000a 0xca4204818901e2 0x50441480a9184a 0x250409f828104fa))) (q (q (w 0x1a2c44686150c06 0x204442884f90d2e 0x46c42280010f06 0x1602887a700d2) (w 0xa6034834510d9 0x145c27a89430819 0x98430c81f109b6 0x175c02f815900c2)) (q (w 0x3c448f80a902c6 0x188c2ed8615184a 0x1c5c0d3867c808f 0x2a8c54d80470232) (w 0x2044428835d0052 0x108c2fc80010f06 0x9f408d8845000a 0x1854612806904f2))))) (q (q (q (q (w 0xa641480510f4e 0x21b4023c4db0b5d 0x46c422881110a2 0x1af4130406180d2) (w 0xc3408c85d700be 0x176c2fb863700c2 0x1e0c40888511546 0x9f403a80010f86)) (q (w 0x3c402887a704f2 0x186034835905fe 0x476249803d05f5 0x278447584b50a7e) (w 0xc1c182886b0e2e 0x309401482ff00c2 0x43e1891f0c2a 0x2a420e807500d2))) (q (q (w 0x20a421180510f4e 0x9dc08d8845000a 0x1c5c04784b28053 0x214c1628305118e) (w 0xbec3e1406180d2 0x2a6a047c0750002 0xd4074806105f2 0xf4101802f0036)) (q (w 0x204442882ff011e 0x1a402887a70f06 0x6e29f827713c2 0x3a40468a770925) (w 0xf4101802f006a 0x1d4028881310a6 0xc401b80e8805f 0x231c0458493075a)))) (q (q (q (w 0xbc04783130b72 0x6c1ae81790e6e 0x43e1853d0a7e 0x9dc4f0807500d2) (w 0x21b200dc2770afe 0x13d400d886b08c2 0x204442880290d2e 0x1443d380690f06)) (q (w 0x20a421185f9083a 0x6e08d8845000a 0x1a7418385910a5d 0x21b426d8c2b0bb6) (w 0x214439e886b0a22 0x46c42287831022 0x1e9c13c827d0ad6 0x212014c06900a2))) (q (q (w 0x23dc27a802904ee 0x6c325864f0d7e 0x20a421185f9083a 0x6e08d8845000a) (w 0x136c2ed86cb0591 0x2044428855710da 0x1a408d88450f06 0x1e9c13c827d0afa)) (q (w 0x211427a806900a2 0x191c34582770236 0x624306887f0d92 0x1e9c054841d0036) (w 0x14414842300a2 0x176200dc11b108a 0x974078802700be 0x18ac612818904be))))))))) (q (q (q (q (q (q (q (w 0x2112013c0a910fe 0x2332014c11b0216 0x292c36587370612 0x46c422878310a2) (w 0x136c034836106be 0x2114408885110da 0x9c059402f8236 0x2044428802f0c8e)) (q (w 0x1443d385f90f06 0x14414841f0846 0x1600d811b108a 0x1a5c446808106c1) (w 0x6c00284f5120e 0x204442888290152 0x1a408d88450f06 0x3ba002c0510f4e))) (q (q (w 0x13d434b86150282 0xa4002811b108a 0x153c56640058eae 0x123c1d2879c8037) (w 0x14400087c30926 0xa6002849700ea 0x2c3c1d6853d0afd 0xc7c46383c301b6)) (q (w 0x124c01e82fb0626 0x27dc03a83570236 0x9dc00087c30e7a 0x1443d382810de2) (w 0x1424b802900d2 0x1c5c18f811c805f 0x1cf44fb802f033e 0x1d402880010f86)))) (q (q (q (w 0x122017c005092e 0xebc435849d0932 0x1e9c08d8845091e 0xc624b807500a2) (w 0xb142ed8473008d 0x1e0c4088851118e 0xd6034811b108a 0xc413b85630af9)) (q (w 0x89201bc005005e 0xf60fb85370636 0x9e413e803510d9 0x128438b803d093a) (w 0x46c42289e110d6 0x1443d382810de2 0x14018827700d2 0xdc00087c3005e))) (q (q (w 0xd7c0408674805f 0xe5c323832906c2 0x2044428849303fa 0x125c03a80690f06) (w 0x1d5c02887a70152 0x7f434581f48063 0x1e9c054811b108a 0x107424b875700a2)) (q (w 0xbc00280291052 0x13845b8400590da 0x16b438b81930e6e 0xebc43584a10b6a) (w 0x1a408d8845091e 0xa624b800500ea 0xbe249879d091d 0x1f0c03a80510052))))) (q (q (q (q (w 0xa643684970002 0xd6513824d13c1 0x1a5c446897f01a9 0x1cdc01a841d09f2) (w 0xe4417f88c713f2 0x21142998c8b13ee 0x1443d380690236 0x43e1800500ea)) (q (w 0x20e201bc86d0052 0x16340aa8097098e 0x2504484840b0da2 0x46c42284f90d16) (w 0x21b401480510f4e 0x20a4247845f072e 0x1d40028493074a 0x1c5c5218736807b))) (q (q (w 0xf42fc819b032a 0xdc4358493074a 0x1d4034811b108a 0xbc4368029000a) (w 0x43e1807500a2 0xf631a85d2806f 0x2a0c32788f70355 0x211401480690fba)) (q (w 0x19ac2de40478236 0xafc17f868115be 0x229c2e98047001e 0x214c488803d1372) (w 0x1f0c03a80511026 0xdc25380050002 0x18d456040058e7a 0x11a44d5403d8012)))) (q (q (q (w 0xdc2538acf14e2 0x1d4002803d0e7a 0x21b400087c300a2 0x193c2118a32800b) (w 0x21b41dd8a8b1856 0x234c45882771052 0x16a42998a770c3e 0x2044428881310a6)) (q (w 0x4034811b108a 0x1428880370052 0x211447f8838800b 0x1443580690236) (w 0x239a002c86d0fba 0x2a2c43940298ac6 0x140c3ee86a106fe 0xb1c108823d0c2e))) (q (q (w 0x1a5c446836106be 0x214446281850d86 0x1a408d88450f06 0x1e9c002886504a6) (w 0x227201bc51100a2 0x16a403a8037092e 0x1a9c5aa40478de2 0x2641db82110c56)) (q (w 0x1f0c3c182fb009a 0xbfc28880750002 0x55c1af8361058e 0x10cc2d9886b008e) (w 0x94c08d88450de2 0x1443d3800510ca 0x10cc2d9803700d2 0x1a408d88450de2)))))) (q (q (q (q (q (w 0x1443d3800510ca 0x11e1088502806f 0x2114436810d1071 0x219412980690236) (w 0x1f7402887a7000a 0x1360f788e08093 0x109402fc89d1051 0x1a408d88450f02)) (q (w 0x219403a80510f4e 0x1860248497000a 0x250427583e90ced 0x126c0da82e309be) (w 0x66c39b8717093e 0x214430e865b032a 0xdc28880691022 0xc4030886b092e))) (q (q (w 0x12402887a704a6 0x219408d8845084a 0x125c02f8001000a 0xba018c0750092) (w 0x1d400087c3092e 0xba01bc03100a2 0x43e180750062 0x2041af402f80a2)) (q (w 0x1bc2024c88d06c2 0x46c422837b1116 0x1e9c002886504a6 0x29dc01b885f00a2) (w 0x1cf44098853005e 0x1cda02fc0950062 0x23143788195036e 0x219408d884509ea)))) (q (q (q (w 0xb0a030c037000a 0xbdc5318a1d0722 0x22341b082ff05f6 0x1d5c46780610d2e) (w 0x43e1809500be 0x2194129807500d2 0x12c402887a7000a 0x17e018873d005e)) (q (w 0x206446891f190d 0x17c040869700c1 0x1443d3807504a6 0x219400087c300d2) (w 0x222c53b4061800a 0x1cf44098853005e 0x1a5c46286f10062 0x1d4129805f0102))) (q (q (w 0x1f0c03480510f4e 0x1443280370002 0x132a042c11b108a 0x133c114846507b2) (w 0x1f7441c816b180a 0x2bc05a867901d6 0x1bc40308757010a 0x13e427a88c5085e)) (q (w 0x17c04086870d2e 0x214c0178a7707c6 0x43e188511026 0x1d4034811b108a) (w 0x1e9c002886504a6 0x1014018873d00a2 0x287417d4037806e 0xc7c24985c30782))))) (q (q (q (q (w 0x1a5c27c405f896a 0x67c054804900c3 0x1e0c40888510eae 0x10943d3825300d2) (w 0x219442280371052 0xc439e805f0e2e 0x46c0288075000a 0x255a018c0010f86)) (q (w 0x2041af858d032a 0x125c27c8697111a 0x20a42128031005e 0x144328253006e) (w 0x46c42280010f86 0x1d402887a700d2 0x165a2806c8003 0x24d2017c3cd009d))) (q (q (w 0x3040e74031884a 0x13e09a876a806f 0x2862028c4271129 0x9202fc5331556) (w 0x2c5cc406984be 0x8bc552400b8022 0x264c2e140758016 0x22e29985d4810b)) (q (w 0x23611e82390661 0x23e0b586c51191 0x211204bc5a1180d 0x1f4204cc8410b42) (w 0x15c2059c3f713f6 0x8bc63440b58522 0x7cc5ad80cc81ab 0x14dc2bf40db92d6)))) (q (q (q (w 0x3be16b8b9081d7 0x42e2dd81770b85 0x436138820504d9 0x1eba08dc43309ed) (w 0x17cc348411d95e2 0x2ce209fc0d709f2 0x12a0a0ca09095a 0x85406e802d029e)) (q (w 0x170c1e885230832 0xb625c85390742 0xada025c31900d9 0x3765ad8275015a) (w 0x51609681350d11 0x52641b816b0fb5 0x2d2a0a7c90f0121 0x233c06489f100e2))) (q (q (w 0x78c0648313171a 0x3242a9841680e3 0x2acc2a9841a82af 0x3240ab857704e6) (w 0x2d2c5598aae82af 0x14cc038815704ea 0x20abc1e30192 0xf2c2a041598b42)) (q (w 0x5de3a885bd03c6 0x5ac4f1897b14c1 0xa44442868282f3 0x69e14b82ee833f) (w 0x6ae57180550ef5 0x25ca0dac4290d5d 0x11a20dbc41909fa 0x31d41af41bf88f2))))))) (q (q (q (q (q (q (w 0x6fc2df41d98fe6 0x12b42df41bf8f36 0x7d659e874e83e3 0x7f66128949182d) (w 0x8165848b931085 0x30404a8b0911dd 0x21c462b4207939a 0x57c47242098dd2)) (q (w 0x84654e87fc841f 0x170a10ec4290815 0x203a110c31f0976 0x12240db42258116) (w 0x7ec133829f0402 0xc64195420180da 0x7ec65e423580da 0x1d2c2d5881e8473))) (q (q (w 0x254440e818f095a 0xf2c2a085250aa2 0xb5424b84890b7a 0xa7c14c8af502a6) (w 0x1ff408a831912de 0x9160368c2101f6 0x8e41228cd306d5 0x8d403683190f9e)) (q (w 0x2e1c16e87508473 0xc64544836b19a6 0x1654100424580da 0x25bc0fd8b870ea2) (w 0x6da100c06d0632 0xcc01b4247874a 0xb540bb895b048e 0x30845ae80fb02a6)))) (q (q (q (w 0xa7c03683190402 0xde11a8239048a 0x5de1ba83770835 0x80620d83f10831) (w 0x25642de851d036d 0x22ba0dbc06d0632 0x28bc1ca423588fe 0x8e629c851d0402)) (q (w 0xa940db8235000a 0x25bc18a8213175e 0xbcc01c806d0632 0x694438421382ee) (w 0x8e44ac42458342 0xc640bb896f000a 0x16640db400580da 0x1411cc1b9096e))) (q (q (w 0x10e453b424780da 0x91c3a7820901d2 0x93c0bb81ef00aa 0x140a6802f06d6) (w 0x84c08a896f175e 0xe40fb806d0632 0x8d40db402f804a 0x25bc002802f0342)) (q (w 0x210a017c06d0632 0x154002802f0472 0x2f3a002c06d004a 0xc640028a0b0432) (w 0x6da002c2f300da 0x22d2017c06d0b2e 0x25642de851d094e 0x6de0bb831912de))))) (q (q (q (q (w 0x6dc2ca88b9128d 0x5dc036831912de 0x140f18203005e 0x4cc3a740058072) (w 0x45401288430412 0x282c0f083550362 0x9402a8319097e 0x1d3a017c2f303de)) (q (w 0x6de421887111ca 0x7c448a8b371449 0x4c03781b7095a 0xc644b7818f0196) (w 0x25401c81ef022a 0x2ca416e802e836f 0x15418c81b7097e 0x1dea017c2f3004a))) (q (q (w 0x2bc02a81b9025a 0x1b401c8005005e 0x6ac55f4005804a 0x3ec01980af005f) (w 0xbe07d802e8357 0x15020dbc31916b9 0x16f41c4838f115e 0x78c0a982d514ee)) (q (w 0x25bc0178013036e 0xbe61081ab0632 0x29b407383a90131 0x6ac01781b919a6) (w 0x1b461080550632 0x53e0a789e8805f 0x2d720d5c95f03e1 0xc6453681b79956)))) (q (q (q (w 0x94002802f00da 0x1b418c81aa805f 0x334c01741ab81f6 0x16002806d0632) (w 0x1b42568a81091d 0x2342104c005005f 0x58435b863d132a 0x21244bc882f108a)) (q (w 0x65c109c0550e62 0xc6400282f70572 0x15410487d300da 0x6b41094219804a) (w 0xc6400282f70572 0x15410487d300da 0x30444174213804a 0x26c12f86310bbe))) (q (q (w 0x1d3c10986e910e2 0x8243e988430432 0xc6400282fb03de 0x16012805500da) (w 0x18bc12f81ef16b9 0x1d2c0af8c9d0c22 0xc640d881a50e5a 0x15440f87cf00da)) (q (w 0xdc0128005195e 0x57c35a8c9c8413 0xcd4396874b15d2 0xc641b581b1034a) (w 0x32ac10442138f9e 0x207c03682b90426 0xdc012800500aa 0x694107874a8413)))))) (q (q (q (q (q (w 0xbdc610811503de 0x1b418c8caf0412 0x9402a8005103e 0x1440f81b9006e) (w 0x1601b802500aa 0xbec15c8115029d 0x26201bc3191842 0x3ec4af8a530356)) (q (w 0x15418c8c2105f6 0x174a0d5c00500da 0xb541c88a530aee 0x82618c82f3057e) (w 0x24440998489129d 0x294c2ca831912de 0xc5401c82250a0e 0x15ac158820905ee))) (q (q (w 0x294c50542098632 0x82453682d105ba 0x9245d742098632 0xe617b8a0b0072) (w 0xe466b824916f9 0xc644b785a914da 0xe415388a08073 0x1b4104831912de)) (q (w 0xe600280250356 0xe40d5c32500d9 0x28fc5054039800a 0x183431d8acb0572) (w 0x9543a5815f193a 0x6e40d881a50e5a 0x14416806d0632 0x1f3c41187fd004a)))) (q (q (q (w 0x15440f42098072 0xe601280390412 0x82658985871491 0x18ec4a286c9065e) (w 0x134c464816b0c1a 0x9c40c782f6841f 0xcc419782270572 0x1ec24f88548427)) (q (w 0x5f452e8a4900f2 0x181c34288f70d8e 0x31fc109863d0c72 0x65c372870b0e5a) (w 0x134c41081a1033a 0x4545304079903a 0x2ab40bd841d05ee 0x83c04a827100ea))) (q (q (w 0x134c03c874b02d6 0x1ff45bf8829103a 0xcd44168319103e 0x1f3c150806d14da) (w 0x277203cc0050072 0x1b418c80790a7e 0x1ff400280390542 0xb74256895880f3)) (q (w 0x1b401c82a114da 0x2c9a03dc079000a 0x90c4cc80cd00de 0x7e403d8af904a2) (w 0x1cb412a874b006e 0x6e441681b1034a 0x1b418c8a6d1512 0x1401c82a116fe))))) (q (q (q (q (w 0x106203cc0790f9e 0x12245d381bd0176 0xbdc0388959029a 0x5ec07782dd069e) (w 0xa840258a891276 0x103c593407180da 0x90c4cc82510afa 0x24ec5bf807115f2)) (q (w 0x6ac150804b1512 0xe2c4b88b2480e3 0x2dfc2b08b770a86 0xb74220857d1886) (w 0x15f4128825515f2 0x1c422081b10422 0x1e4025893b1512 0x1401c82a116fe))) (q (q (w 0xc3c1a78b94800b 0x12e28e8a1c8073 0x15fa038c0c50321 0xe3c02c40798a7e) (w 0x1ee25284aa80b3 0x1952016c43b0059 0x22c02f40ef871a 0x67655e8a0080bf)) (q (w 0x2d620d5c3c914f1 0x12d452a4211957a 0x2e0f6800a8427 0xffa0f6c37905d1) (w 0xf2432042198792 0x89e55e8b38844b 0x6d211ac6ad16f9 0x146c2aa41b5813e)))) (q (q (q (w 0x2a940378b270af6 0xa5c117826d0ac6 0x91e07d85ec8473 0x36a01ec12d0079) (w 0xc6411a40db8532 0xa044428188846b 0x14cc4ee424b8136 0x335c45082f4849b)) (q (w 0x1b418c85a915a2 0x12e1e0804a849f 0x1b2129c09f0ddd 0xf1c10c4255895a) (w 0x170c0028405169e 0x1e1212ec06d0632 0x28243cb8683099a 0x218c376896d0ea6))) (w 0x25642c5825d02b2 0x6940dc81b104aa 0x12ac00500da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(2,12953509966),(5,8412526041763293757582),(8,1026919682631073931),(10,1026919682631073939),(12,1116972981198831736),(13,127007486206118),(14,16616688727486171559200523809223426057),(15,6775072593529606585026371066912782),(17,16711950450),(18,1425454),(19,1022662088029662530512739385375),(20,1121528813869990061),(22,1121523315909451977),(23,123708011634838),(24,4169401058206027399182),(26,1121528813870252205),(27,616552476987171779996719243293),(28,8855306450726129352861),(30,1035941176275222675),(32,75264229494205337832972438),(35,297137347494716231541116469282),(36,8782530966338704686193726175043598),(37,131957033328807),(38,6161505285384316510222),(39,7084373966059203543104),(40,3579082724901046591502),(41,1080992019109970070),(42,106115153797167),(44,132506722246861),(47,9187577559523090268385),(48,237501021880400),(49,2776749063418649240536690787941917665173692433),(52,1360182748199043086),(54,16644579511),(56,932332544376094855),(57,100617193644201),(58,72846193220876314833387662),(60,1121528812326486185),(61,123709622419576),(62,75264524651099022461124785),(64,130872972157190267312922638),(65,16644964464),(66,9187564043775399035049),(69,136905372786883),(70,1414190210337841178),(71,3357676757270472679438),(72,11585118260681968443421),(75,1035926881885814899),(76,15436873824),(88,824246152782291087),(89,157240632008726),(90,13577312604387119996945),(104,1562811199614845007),(106,96218878451854),(109,510089633608669632947941408902),(110,594269253753459172555980325003),(111,114910240563337),(114,1012654900665982928595003195398),(117,1085494517749383337),(118,37782510941179011878084630),(119,1121528813467541680),(122,127242468005662085500534803),(123,8377382952218088548518203918508046),(124,9187564043223428407462),(130,100953866267494516076961806),(131,37782289463144991978414094),(133,75264192533143952200892568),(134,8486322025807343861928),(136,4462655056206179551408873255616652),(137,4169432588352093806640),(141,1585329197751697425),(142,911196412064140109638250856502),(144,614076899472173896322188918918),(156,1585320401255915597),(159,29319698112926089977380876),(160,75264118786708851712917698),(161,127007485706379),(162,1080964526017429616),(163,7489814993673575350352),(164,131948911779867),(167,4611951758295274070038),(169,1121515066753458342),(171,75264524651106718908276895),(172,103),(175,927828394320977935),(177,117570471193471488694116358),(187,13893132430),(188,512567021671301089449495224342),(189,1085473625216540847),(193,6775032971587638688958650448732174),(194,4169432588351825109009),(206,1035946675645563080),(207,34155069282443883503108113),(211,72846193157825370428661928),(213,136904768725208),(217,12323397862743259406350),(218,4169432591649756012561),(219,72542338402952925863526544),(223,136903359135890),(228,932352336927637648),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(236,11806997176648268120112),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(246,75264524628593670587252920),(248,136905574064312),(250,123155906273310),(254,2914918868504595914774),(256,113813212414094),(257,1035923583082487942),(258,1080987069696835665),(259,4868211634065885587197574796009494),(260,517286689366230118061172669833153459150879),(263,309519770017737200168606097422),(264,1049465171511754958),(265,9187433412444143427720),(267,109962371203209),(268,9187559539076260069576),(270,12322933991431280402446),(271,118761148833927),(272,1121523865665069209),(273,69822624248208378479124497),(274,9187559539076595646664),(275,1035949424827285704),(277,1342097980676988938),(280,113812742217867),(282,75264524637588223981707438),(284,132502896615563),(288,1026919682966642856),(290,7121226926205807886385),(291,14496981139),(292,1121528813870096557),(293,2398346971400487780369),(294,9187564043224166629552),(295,869295345477451944),(297,8855085735304879267855),(298,1080990369507188919),(300,94902890714776554564698127),(301,157240296464410),(306,71335109796399563205386415),(311,123314123386405014953541657),(317,15436283928),(319,127007485771922),(326,819754099772031030),(329,869295894897729693),(341,8486331036855224877224),(345,7084346957107501006992),(346,9187518998980884619417),(350,106694455764897684624203802),(352,12416606359),(353,12081062034),(358,517249969341432039186687935647780430217282),(361,101167352160403),(368,106115154436265),(370,96722588838731328396992572),(371,8597015966407490805808),(375,1026919683100868776),(376,1117024664487215311),(384,118761551487123),(385,11806461178466844139537),(394,8486331036855090684078),(395,9150512881256066572303),(400,616563963442849776632230658182),(402,136905372475561),(404,12322785372643577421855),(415,75264192533107112520720444),(424,10067058771),(433,86871888060443),(434,614085967080020912123780710544),(435,96768768483467),(456,1121523862846480534),(462,1468229558448218118),(465,136904701452438),(470,1035941177416278150),(471,1121528813870317779),(474,68917073743777711762563266),(477,616566985867709923647262564411),(478,616563963442849775532719087750),(479,1080990368299081867),(482,16711819465),(496,113263389532298),(501,12765583798204147130397),(505,9039931538342447481026),(528,13577366650333038239821),(542,136349106462736),(550,8892357587952331268290),(555,8855450582408893153424),(556,1080987069898670224),(557,1008923428546789520),(564,14228807826),(578,136349643333656),(596,14295441555),(601,1026932878515314823),(609,1945599024791339022),(621,123315045737123898500644930),(625,8523422706478744092829),(626,58639654561377445085495434),(628,91819288445063),(633,596757225045801650684908077250),(640,1884387),(641,297137347494716228791800496162),(642,37480722217142522764345388),(647,1080969473349263407),(650,34155954789203220348674062),(662,1121523863517585558),(664,13282196222757367775272),(666,103916131229862),(686,96218408804491),(687,75264524556531677361733805),(692,131957301805228),(694,5050854819189338533401534304747599),(705,940939013525403965817992208413),(711,116010759012502),(715,616568195125877223662843969680),(742,14351864145614343323654),(743,37783212016548400826384464),(744,163424406938721689829441093638),(747,14942159955973048975366),(748,15089733908562725388294),(750,37783101295536166142435376),(751,3514655),(752,3547451),(757,2957581),(758,118759269515411),(762,3547409),(770,3416349),(773,3023135),(777,136905573728409),(778,3547423),(781,14499591248083033849922),(784,8855450584058294812829),(789,3383599),(793,34155991687194967395319822),(796,3383611),(797,3416379),(799,8523368653385798639754),(801,3350845),(802,80273610948675),(808,4169432579004432842800),(809,3187015),(812,127558852821199),(815,15052993570294320398402),(816,190767348006926),(818,711649014735487006),(820,1035908187906162790),(822,23576857725373137717116934),(824,3481935),(825,3514703),(832,16443449524),(834,3514715),(836,1080944184179867760),(839,932341339932188702),(841,13577312604388730871887),(842,702641815480746012),(853,4169450606599229603919),(857,114363102478351),(859,11585118278274758623261),(860,1661878294238453782),(861,1441187618846343197),(865,4169450602750334599185),(866,1292583126337929242),(868,3416445),(871,1945623766286172220),(872,100953275647418391828496463),(876,87421308977176),(877,235859270705244),(885,157240632008718),(894,75262753538480817680253084),(903,7637740263871517638790),(911,1121515068766748853),(912,118761216139399),(917,37782916774041236120223758),(919,37782326473739374294351901),(925,136347495702621),(926,2031846),(936,9187559539074112348340),(942,15101190345),(943,14020088512500852293692),(945,819735405792378934),(947,80273610948666),(949,864771402066083904),(952,10470252679),(953,554655172496268449266531500182),(956,80273610948698),(957,1008886590141939808),(958,129361814882671981649944602),(964,57491443542417847953778846112267059206),(966,98967590600828),(968,123616834470152191827386402),(973,14564352146),(974,8486452642841458229398),(975,113808983597131),(976,12765561280206010277917),(977,12766119758996068589594),(1069,8523422696578978332811),(1072,136355548913776),(1080,8264925050529462878257),(1082,864786795631353905),(1083,12322934001327489499206),(1084,136355549855856),(1085,1026942225639678146),(1087,3383583),(1088,2629919),(1089,131956831314032),(1091,130872714015405558066536474),(1092,1288079525166702614),(1094,3547457),(1096,157784281120816),(1097,1008859099196284955),(1099,126450682552347),(1102,127008090218646),(1103,15436054643),(1104,1026919682631073959),(1105,8855473062466563088465),(1107,8486326530506415587462),(1108,3579064711049407315990),(1110,4612208486017445355549),(1111,8523422702080093708430),(1112,1121528813870244045),(1113,1040456872140914830),(1115,1035941174060400774),(1116,8412670175645416308881),(1117,1441214007528063023),(1118,1080949679992873053),(1120,8855301932278463569979),(1121,16644882490),(1122,1585329197751664657),(1124,1288079525166702606),(1127,100615985512590),(1129,132506722082992),(1130,8523368653385798598790),(1131,14027399318),(1132,72846267160992591470190726),(1135,2398346977998698528794),(1136,2398328957552807952398),(1137,1292559484488826894),(1138,1771099121151404851214),(1139,1121528814205984944),(1140,1044962122311065775),(1141,136904768422041),(1142,2398346971950243561486),(1144,37783396492990289057349692),(1145,4612208495364301094992),(1146,1657452763560935472),(1147,3514721),(1148,2892097),(1149,176478126571600),(1152,157786428899408),(1153,114363102503110),(1155,3579082729848245289008),(1156,3383643),(1157,2892123),(1160,8892357580805304344770),(1161,80273610948732),(1162,127007553347786),(1163,716150961873731630),(1164,8264857495984155508782),(1165,8412728724089973891266),(1166,136904768684244),(1167,3547439),(1168,68915892971990466314748043),(1169,1040432131183337622),(1170,9150593972441799458873),(1172,1589797059895279630),(1173,14315123807345938333762),(1174,6752310067928769839134),(1175,788217356300238987),(1176,1597590),(1177,1445764887162249230),(1179,932341340804694166),(1180,16644571200),(1181,1085473625686343855),(1182,1013416029231235096),(1183,2398346971951317434382),(1184,3383631),(1186,3416411),(1188,2744607),(1189,2951834874649078087697),(1190,1044962120432017583),(1191,62871780463815627174445190),(1192,1040432130981970062),(1193,85766269542459),(1194,1035913683047817277),(1196,1121530462130938039),(1197,15503745190),(1198,2398328957551734079502),(1199,16443138194),(1200,1085495067303862445),(1203,16644292638),(1204,1080959577744744497),(1205,869295345141883022),(1210,3481969),(1212,15033663581),(1214,1080987070167130256),(1215,1441187618644942865),(1216,7084382987553988771984),(1217,4612208495362153349176),(1221,936862532081139847),(1222,103916131229846),(1223,33853944717761840547381292),(1224,1085473625417785500),(1226,4612203982417885093917),(1227,33853944681719847509622818),(1228,103915594293390),(1229,8486322025257252274310),(1230,1085491220020134095),(1231,8412728721340858810515),(1232,1080943079768596527),(1236,7084252354570109820987),(1238,1026942225169875094),(1241,8855301946026721869968),(1242,12322861933837510909966),(1243,1026944424662892738),(1245,9187505493132019597506),(1246,100615380688935),(1247,1116998273120706712),(1248,9187559539074112323751),(1252,136903694032953),(1253,9187577558973267247304),(1254,96218408665227),(1255,1085468127255675049),(1256,1085491219147604166),(1257,79171347521552),(1258,12765709898993713274909),(1259,136904298872982),(1260,1441220604597829661),(1261,9187559539074112315559),(1263,116009685147786),(1264,1121528813870252208),(1265,3394610777814538117142),(1266,3579064711049407315982),(1267,3579064710499651502097),(1268,1288061931101593622),(1269,127007687565462),(1273,1085494518957400233),(1274,1035925232752582790),(1275,1121528812863414441),(1278,116010826260627),(1281,1585329197751697487),(1282,8265136755452319170704),(1284,136904298954960),(1285,8486331036855090659496),(1286,819742546979946512),(1287,130307229155533),(1289,8486452634044761030790),(1292,1121530463808970968),(1296,75264118786709951224545474),(1297,594278926414552331282430550159),(1298,127008090243279),(1299,1121528814205984976),(1302,940931153109909574209830920251),(1303,1103508916796039375),(1304,5050916748534422449210336013197495),(1306,6715331001493094449206),(1307,2744641),(1310,14497251526),(1312,1558361475721682970),(1314,13892763783),(1315,1085495067505336465),(1319,1585329197751664719),(1321,1121530463808970936),(1323,8855473095458623422634),(1324,1035913683047768091),(1325,29319808829428677921341469),(1326,1585335794821431325),(1327,127008090022023),(1329,828762947421692051),(1330,15503917257),(1331,1884342),(1332,175934276116540),(1333,127008089825415),(1334,1121502422705299632),(1336,100616455241874),(1337,127005875232903),(1338,96218408640561),(1339,1121521666105114818),(1341,9187564043226448634072),(1342,136905372664009),(1343,74960116147105199498666038),(1345,1441220604597854264),(1347,1441187618846277661),(1348,1040432681274704047),(1349,1441220604597854256),(1350,1585335794821455960),(1351,37782510941179012280967216),(1353,16711983329),(1354,1026934524561440903),(1355,123615100291544634567647238),(1356,14020966716625669070901),(1358,13960339651),(1359,68917073725758914401157277),(1360,1441187618846318617),(1362,1085463729074946190),(1363,932356186829086859),(1364,896312544523829383),(1365,75264524646614667106132162),(1369,128106460790951),(1370,101167352111273),(1371,1360178899908419598),(1373,8265082710607321956496),(1374,1769667),(1375,873796744135131270),(1376,1035943376841785478),(1378,1040432681274695830),(1379,7158124910807975280774),(1380,4462605538603796465946735408185484),(1382,127008761307302),(1383,8486326528305781686406),(1384,15369437304),(1385,15369625702),(1386,127558852665510),(1388,1026944424662917323),(1390,11806479192865622056977),(1391,7158165463547197513866),(1392,1121528813870399654),(1393,16711950531),(1395,13577312602188029493265),(1397,7600923336362504347663),(1399,7158165463545855164550),(1402,564559297937638673671957897362),(1406,810742502202261534),(1407,864790096045736000),(1408,7084337941660231131200),(1410,101716571013289),(1411,96218878623886),(1412,1080977169931051089),(1414,1040432130646196270),(1415,14496686215),(1416,1288072926217814033),(1417,12765561280206010277919),(1418,96217939001479),(1419,824246152782233734),(1420,100617260753031),(1422,9187577554024525258919),(1423,510083890325488161882828259462),(1424,132503030833198),(1425,13319008618069786681350),(1427,129757808771242),(1428,9187577558973266985127),(1429,11843593371689775751199),(1430,12215107614),(1431,72846193360509896266252482),(1432,126454441336862),(1434,8892357580805304238225),(1437,131957033476281),(1438,86867928915998),(1439,3579082724898160984081),(1441,136901480038553),(1442,1121523865061171383),(1443,95662813470735),(1444,16443400371),(1448,616566683673612449276073984144),(1451,1080977166776877137),(1454,101167352152230),(1455,86446460955412530855370799),(1456,8892344068353730928655),(1457,9150620974240502358075),(1458,128104850071694),(1459,8855364996965891448886),(1461,7600878300365559554063),(1462,16711803081),(1463,824254949143756935),(1466,104579684157838665634660411),(1468,111612242813070),(1469,1085463728604979342),(1471,16175112368),(1473,11476754478),(1474,101167351849095),(1476,869281595943796752),(1477,82209907568657337390530567),(1478,7637780809464249835658),(1479,13087727775),(1481,8265069165717538734161),(1485,127008761045127),(1487,62266173752288553118916752),(1488,96768768712870),(1489,1022417732472496279),(1493,124806650757288),(1494,1121528814205796521),(1496,16443400372),(1498,510089330454440614311525269518),(1499,1012654900665982928595003260938),(1500,1292595219824869423),(1502,824254950485975175),(1504,101167352135827),(1505,1040432681274720431),(1506,571983612963129057768741756954),(1509,136350045986846),(1511,136904768422068),(1513,1040432681274695839),(1514,1121521114201645228),(1515,1013397337533513744),(1516,1026919682631098536),(1517,1035927979652366470),(1518,1035908187906162803),(1519,126453636219014),(1520,828762948898177171),(1521,15435980890),(1522,85765866643483),(1524,15435980858),(1527,15436529779),(1528,12214755418),(1529,123157517066336),(1530,2031798),(1531,16644243480),(1532,136354475171936),(1534,711654509138894875),(1535,16643940442),(1536,2031706),(1541,16643940410),(1542,101167352135839),(1543,101167351980083),(1548,1441214007528095791),(1550,1008889338719428704),(1551,1621361843598065703),(1552,1121502422369714342),(1555,2398328957001978265617),(1556,1819515829424324652),(1560,12987070839973862924305),(1561,932345739992227975),(1562,1121530462734844057),(1564,13577312602188029632529),(1565,96218677100593),(1574,13577312602189237706800),(1575,10551947481162623344671),(1577,11142306355109513519118),(1578,127558852329543),(1580,96768164479022),(1584,9187527987483609186358),(1590,824254950418817166),(1591,7600923328665922953231),(1592,15436333086),(1594,1080949679992610877),(1595,1080949679992332315),(1604,129357461045743320324849679),(1605,1121528813870317752),(1608,819705163584626715),(1610,16644685902),(1613,1026920782679605416),(1614,1288061931101593614),(1617,3579078221848289452046),(1618,1072128615400135867292757213198),(1622,927828388549615631),(1625,37781108803954885181751310),(1628,8321753115),(1629,12987588777571517210712),(1630,15436726350),(1632,8117414155483744403483),(1635,126456723038272),(1636,136354878455872),(1638,1288108661419532310),(1641,103916198355110),(1642,136354878570574),(1646,75264635363109005356892328),(1652,9150593986187239162008),(1653,124806851911818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2c589951159 0x21a42568959106e 0x6c403687350fb6 0x172426c874c8047) (w 0x2c4438e875b0686 0x1ac435486150d92 0x4542c5852715ce 0xbc4ac85c30446)) (q (w 0xc6400284ad157a 0x9540d881a500da 0x18c012425d8046 0x8c3e682230852) (w 0x1d0c12a806d0632 0x54a011c005034a 0x3ec57a8063895a 0x7ec5e18ac51512))) (q (q (w 0x2b4412e87cd0046 0x95403683190b52 0x2ef42a885248047 0x13644ca8b128447) (w 0x329434386e70002 0x7bc0fd802502be 0x1bd45c4815b006e 0x95401186d50dbe)) (q (w 0x1b42778005080a 0x8e0d881b9034a 0x1b418c89db1415 0xdc0f189c0806f) (w 0x2afa01bc06d0632 0xdc61082fb183a 0x201403683191082 0xde011802500aa)))) (q (q (q (w 0x32cc398803916b9 0x1f4c08a874f0152 0x308417d8adf0572 0x20140368319000a) (w 0x8c01280551092 0x14b402584948073 0x1b418c89fd05e6 0xe40ff877b1782)) (q (w 0xc640128055006e 0x88a01bc02300da 0x2b144ad8abf0076 0x1b418c81fb1786) (w 0xb5466e81528073 0xe418c875105c2 0x7fe0368c21006e 0xe40ff89db1781))) (q (q (w 0x2f7c01b806d0632 0xdc01c81ff03f2 0x2b045a48b28806f 0x101409982f705f6) (w 0x1c0368319000a 0x8c04c4039806e 0x20d408a80ec83ff 0x10140ac88b710c6)) (q (w 0xdc0078007000a 0x1420281ff1612 0x1f6201cc03918e2 0x248201cc03902b2) (w 0x2b4459481f305ba 0x29b401b80ad0b52 0xe40368319053e 0x9ac116835483ff))))) (q (q (q (q (w 0x29b40d681ff0a6a 0xdc036829f015a 0x53c39841ff8072 0xae408a81ad1712) (w 0xc6461082fb0342 0x34e3e980d300da 0x78c0f081ad0df9 0x2124069820313ea)) (q (w 0xe40ff802500aa 0xdc003802300da 0x1b418c81b68073 0x9402a884901a6) (w 0x334c53640d38046 0x34e036831901a6 0x1d3c41786b915cd 0x53e42187d30dd2))) (q (q (w 0x53c08982070ea9 0x29dc0328403099a 0x151c2a7855d139a 0x16f424485270a4a) (w 0x2bd44af845902a6 0x34c5448277053e 0x101461082fb022a 0xc642d48ad1000a)) (q (w 0x3c009802300da 0x1a0201bc039006e 0x149c2de8b450b2e 0x1ba45c9809f0c66) (w 0x1b418c840510e2 0x154421800503de 0xe401b81fb004a 0x238c64e40d38046)))) (q (q (q (w 0x140d0874f0152 0x6b439887d303de 0x7ec012805501a6 0x44e0118039006e) (w 0x1b244228583105d 0x3274306863b128a 0x44c122874f0152 0x1f4c4248843000a)) (q (w 0x15406981ad0e62 0xe401b81fb004a 0x93411a40238046 0x1b453680230632) (w 0xde12b8055100a 0x65c3988c0f0d6d 0xc64002882f16be 0xe63e9806d1092))) (q (q (w 0xe2069ca530131 0x18b4318863b0bbe 0x14374809f04be 0x8c158827703de) (w 0x210201bc055006e 0x257c06940398b42 0x308417d80fb00aa 0x8c0368319006e)) (q (w 0xa845448098806f 0x9403683190046 0x112c55d4055806e 0x8e42be855507c2) (w 0x93c29e8563045e 0xc940028405179e 0x8c1508a890a02 0x1b418c8037004a)))))) (q (q (q (q (q (w 0x116c10981bc81a7 0x9442be80e301be 0x10140f082931332 0x94150893b000a) (w 0x8c0368319006e 0x244c52e869481bf 0x62c43f868b1782 0x15401b8025125a)) (q (w 0xbdc08a8b85012a 0x6f4056806d0632 0xbdc4ac8497029a 0x24ec1aa817b05ba) (w 0x1b418c8037004a 0x93a071c0df0046 0x38c0d6834f01b6 0x24ec0028405170a))) (q (q (w 0xc640118037004a 0x31c206dc0df00da 0x13d434b86150166 0x256408a849712f2) (w 0x5ec1a782dd05ee 0x36c138896b17b2 0x24ec2d48ad101be 0xdc01282a11512)) (q (w 0x15403683190046 0x2f640bd8c0c80ab 0x16a456882711332 0x1540cb89911276) (w 0xc6401b80250542 0x34a06dc02300da 0x36c0c782f702f6 0xc6401b802500aa)))) (q (q (q (w 0x7b201bc06d0046 0x12b40a08a21088e 0x2a240d280cd0026 0x101415081b901de) (w 0x8c2d48ad1000a 0x1b418c8b85006e 0x1f40458a30800b 0xc642d48ad1062a)) (q (w 0x8c150803700da 0x1b4179806280ab 0xdc15682a7049e 0xdc01780550046) (w 0x8c0028aa4805f 0x1b40178a6d0486 0x12b41138a08800b 0xc644c882aa80ab))) (q (q (w 0xb440d88355000a 0xdc017806d14da 0xb441aa82490046 0x29b401b81b10046) (w 0x932031c06d005e 0x13f42bf407d8116 0xbc01b8023168a 0xb740f840d380da)) (q (w 0x8c069853f049e 0xc640178a6d006e 0x14505403780da 0x18c03e803703c2) (w 0x1b418c8023005e 0x8e33084c6800b 0x1b9a017c0d1098d 0x1b7c37086f5151e))))) (q (q (q (q (w 0x18e117810c806f 0x332036c06b02e5 0xd203ec009001e 0x2c2401b40cd883a) (w 0xa4436b40378dd2 0x20b2068c7450eaa 0x2a441340d389a6 0xd2c3f040db8eaa)) (q (w 0x5fa06fc9530e4a 0x2072036c06500da 0xa740d340d381a6 0xb41f984fe81c7) (w 0x110402c805f1556 0x134c3fc402d8a66 0x11f443d84f280b3 0x1fcc21287e680bf))) (q (q (w 0x1e614e807881df 0x37207dc5611759 0xc2c3ac40dd8466 0xa6c57e410d8df2) (w 0x17c53d4113852a 0xc7c61a405f8a66 0x5745fe87248283 0x1eda0a6cbe50fa2)) (q (w 0x10a405a414f9922 0x57624b8a8c816b 0x245420c806f11a9 0xfe44f041738e42) (w 0x4943b5417b91ce 0x166c3fb411f823e 0x6de1ef8aa6834f 0x132a0dcc8d5074a)))) (q (q (q (w 0x5040dd41bd82d6 0x220444441418902 0x245b741ff9506 0x81e019898a8407) (w 0x1fc2109c1351489 0x23143f9422382b2 0x92113c7eb0dc2 0x78c4d9422d9876)) (q (w 0x8d647c8a4e83c7 0x2121c0b91165 0x282410242458b46 0x307c12f424d883a) (w 0x2b82127c2850ae6 0xe52128c8a11756 0x14fc04242018402 0x21a414886f4810b))) (q (q (w 0x22ba12aca8306c2 0x80212ecad30192 0x412100c3a515a6 0x2e2a082c09504ce) (w 0x24a408d403f807e 0x5a400e411b850a 0x36454c834901e2 0x25fc1af818b0312)) (q (w 0x223430a85f50d92 0x134c27b86970d1a 0x248a00ec09b0502 0x39413740f1859e) (w 0x9cc559841881cb 0x27408342638afe 0x9ae21a890284d3 0xb6403684e30381))))))) (q (q (q (q (q (q (w 0x1fbc3f283110a6a 0x145808bc303f6 0x149c082406d815a 0xa5c3f9842915ce) (w 0x160c393806d15fe 0x251436489750ce2 0x63430686110c76 0x43fc87e902d6)) (q (w 0x30405687e70dc2 0x1f24580876b0e8a 0x2545e18b05022a 0x25440fd826d04ee) (w 0x248c09680051246 0x1f940fd84e480db 0x2c64002806d0466 0xb0459d85ec80db))) (q (q (w 0x79c14b8b5d0586 0x1bc2ba8554815b 0xbbc15f81df01ba 0x1f944748b9b015a) (w 0x1b40fd80050fde 0x24e2056c95100e6 0x2e1455f80dd01f2 0xbbc15f82cf14e2)) (q (w 0x1b40fd87ef0fca 0x2cec24840dd800a 0xc43f5418d8a32 0x123c49c8497095a) (w 0x6343f3894d072e 0x1fcc160810313d6 0x79c14b8b5d0586 0x254404a80ad01ba)))) (q (q (q (w 0x1cc002806d03f6 0xafc0278a70815b 0x1cc05682330482 0x1b40fd80050fde) (w 0xbbc18e8938809f 0x2a2413682cf045e 0x7ec3f7806d009e 0xd4a027c0050f26)) (q (w 0x166c000406d8492 0x3762568bf6815b 0x2764588893d0e09 0x5ca0c6c88d0c2a) (w 0x9c62208173874a 0x13fc0008a7b0909 0x9e606e827b0e22 0x1c0a13ec2b91785))) (q (q (w 0x13640c686cf0686 0x1be41348702831b 0x1bdc0d881990e0a 0x9ec138870b031a) (w 0x9e422986d30e12 0x275c08a80dd0e36 0x28641d782ff0b16 0x37413d8bf71916)) (q (w 0x19d4368418d8e1a 0x91438042698102 0x1e8426c871a84f3 0xa4454386471212) (w 0x1b4c22f870d0dee 0x233c0d1848f02de 0x1c0c38282790266 0x9ee06e818d0e2a))))) (q (q (q (q (w 0x10a413c813304d1 0x1b4c38586ff12d2 0x2ac05f80bd00d6 0x1c5406e827b012a) (w 0x33a055c705031a 0x123c3ce863f0346 0x168c3808b0f0926 0x1b6406e87090002)) (q (w 0x1b42134c2570156 0x1bdc54386471282 0x1b4c38581990852 0x9a401281a3126e) (w 0x1c140c6871501ba 0x9a605586d90e06 0xa4413488cf04f1 0x2f5c382818d0e2a))) (q (q (w 0x123c080817084d3 0x37405586d90332 0xaec2e840ab84d2 0x244198802100b6) (w 0x16e0ad89e9193a 0x24742dd8a2f16a1 0xa4420e85dd0a4e 0x6bc27186d309fe)) (q (w 0x21fc31c805b0dee 0x1c6c19e82e50c8e 0x1c2438887070df6 0x1c140c6871501ba) (w 0x168c38080ab0df2 0x1684389859b0e32 0x2c4202dc7030002 0x24aa048c09d0366)))) (q (q (q (w 0x1ed2055c4cf09a2 0x20aa06ec6dd013a 0x23120adc6f3013a 0x2d2424741718d2e) (w 0x6ce2208416831b 0xdd41bb89d10ff9 0x6960d2874084d3 0xcba0cec4ad0339)) (q (w 0x2e8213cc16b067a 0xcf4107427b852e 0x94e1298826850f 0x1f6a034c87500d1) (w 0x12d40c6428b9182 0xc7c3098b43024e 0x4a45628098831b 0x2f606180bd0ef6))) (q (q (w 0x4a417e80ff0321 0x5b406a81c28187 0x5400281290322 0x644531831f0626) (w 0x4a441f80c303e6 0x95451b821c8187 0x29dc1cb89611086 0x40c24784950b72)) (q (w 0x4a400b80991246 0x1ba412b8919012a 0x1f4c00287eb05fe 0x20fc18e8313002a) (w 0x2f606180b7017a 0x3c00b80090641 0x7ce06488b28187 0x1d8a12ac45708d1)))))) (q (q (q (q (q (w 0x5bc4974293962e 0x9dc4438696852b 0x72a14cc90709ea 0xa6e58a8931125e) (w 0x2fba087c10f02fd 0x168c3d6417f800a 0xa962568bf4853f 0x1ecc3de8a7717e9)) (q (w 0xaae1c48ce8854f 0x242436485830f6d 0x1a5c345868d0bc2 0x1c8c24b87c714ba) (w 0xab615287b90f5a 0x16fc2dd829105cd 0x9c41da84790f82 0x10743d987bd144a))) (q (q (w 0x250404842b19412 0x14cc08e409190fe 0x2a0c3d642b78a4e 0xadc2e182ff0f8e) (w 0x1ed404886470d4e 0x6c420e87af0562 0x6bc2718a090dba 0x1d043d987bd17ea)) (q (w 0x6c65f782a50332 0x58441d42b18002 0xe9448142b98e72 0xafe5f7838f1172) (w 0x1a2c04f891f01ed 0x112c27c86dd0d2e 0x1ed413b8a27083a 0x3184458817b0ac2)))) (q (q (q (w 0xa943dc84970f82 0x16845fa878f054e 0xa0c02440f797de 0x6543d7874116d6) (w 0x1ec43b087bb035a 0x125c5278697080a 0x1fc2f5824e835b 0x26d41dc855b00ae)) (q (w 0x1b0c04f80d701b2 0x6b436e8185050a 0x247c2fa894112ea 0x293c34b868b0d22) (w 0xab40ba8497084a 0xa9c1f182a50f72 0x2fd42d487c70f1e 0x2adc56a405781ee))) (q (q (w 0xa1434b8527123e 0x25436e88c5030a 0x1ecc24b88af057e 0xe3c15287b90f7a) (w 0x3dc5f7878f054e 0x1fc02b87b480ff 0x1fe151817a80af 0x8aa06bc4d30f8d)) (q (w 0x16241978333046e 0x175c31480d71626 0x1a2c08b85e11212 0x109452788a90d2e) (w 0x294050807f0f82 0x25445787b501ba 0xe3c3de87b10ec2 0x12d43808bef02d6))))) (q (q (q (q (w 0xa9c12b87410f5a 0x15c24b82a50f72 0x1a2c54687c680ff 0x125c03f88c910fe) (w 0x1eb43a082a50f72 0xaaa03fcbf50f6e 0xeac5f740d78326 0x24098879b092a)) (q (w 0x153c03b40dd80fe 0xa4c28f80890aa2 0x1de0c8812b0912 0xd8409f823f008d) (w 0x47414880b50762 0x414205817b0f82 0x2a8415b8077012a 0x1a44446894112ea))) (q (q (w 0x109c27c86970d16 0x16845f7825d0f6a 0xe3c3dc8761092e 0x12d438087ad0b52) (w 0xa94153805701ae 0x65436e80dd146a 0x1fc15681970f5e 0x1de5b2800a80af)) (q (w 0x322c50c82db04a1 0x1fe203fc29d052e 0x1fa2044c0df1352 0x2b442b40b5867a) (w 0x23a404b40d79526 0x142c28485a30f7a 0x25e0f581e903ca 0x107413b8a8f1065)))) (q (q (q (w 0x1434285857916fe 0x1e3406b883f15fe 0x1f5c0f581e903ca 0x3de3238a6881bb) (w 0x208a082c1350405 0x196424b835b046a 0x2b44425891d05fe 0x42cd85a110ae)) (q (w 0xe4c28480250506 0x213c06b883f0a16 0x2bfc3c6833d01ba 0x1f5c0f481eb03ca) (w 0x35c04b800081af 0x35e18f88ea812f 0x25c00282450f79 0x246c0b98c70812f))) (q (q (w 0x37604b848706f2 0x43617f81f10219 0x19443ac85270b75 0x110c068810d0b36) (w 0x26743aa84ff083a 0x374000847908ee 0x121c09380050e8a 0x1174057814281a3)) (q (w 0x1d4c3ac81731432 0x423c85a10b36 0x1994068838b071e 0xde424380fd043e) (w 0x1406881c081bb 0xf7c33240d1824e 0x43607e8487043e 0x34405788b90829)))))))) (q (q (q (q (q (q (q (w 0x122c33280dd021a 0x3f41bc8487043e 0x23545ef40d1812e 0xde420d80af01bb) (w 0x436243821f01fa 0x28f208ec8f515a9 0xcd4564413f890e 0x344093800511da)) (q (w 0x4743f84175822a 0x144e881750fe6 0x7bc0c5861112ea 0x1942d0802511ca) (w 0x11ec23b8aa700d6 0x45404a80d1021a 0x10740e0813f0002 0x104c0868127000a))) (q (q (w 0x143c4e881c080d7 0x14553802500d6 0x2572035c10d024e 0x2bbc13682ff04ee) (w 0x277c0e6876b0196 0x45404a806b023b 0x87c00280fd06f2 0x106c068810d090e)) (q (w 0x4360b586c480d7 0x49e37386df199a 0x23c3bc413f87a6 0xf4c22f83df0ece) (w 0x34422f813f0136 0x121c10f811501fa 0x434444413f80d6 0xde41ef8ac6821b)))) (q (q (q (w 0x9407e8487043e 0x47209fc06b027e 0x45409f809500de 0x34400280fd06f2) (w 0x1ae0358487043e 0x121c10f837901b9 0x272c39e406f81fa 0x111421f814308f2)) (q (w 0x121c1bc84191172 0x25c037806b015e 0x20bc08687d280d7 0x1ae245806a80df) (w 0x22604480df0f91 0x34637489d309ed 0x81c20d841d028d 0x134c01dc0330076))) (q (q (w 0x7041508b7881bb 0x37e07e81370066 0x1d3c3a68b3d0075 0x23c06e87e08077) (w 0x1bc093809b17e2 0xcc20d83d3022a 0x1ac09b803b0916 0x37c012845f01fa)) (q (w 0xcc390841b12fa 0x28f407e806b026e 0xee243848b0002 0x13dc02c83030e75) (w 0x25c17f81ed124a 0x1fac02c84f680df 0x1ee400e87c680b3 0x1bc3dd87610f62))))) (q (q (q (q (w 0x1a2c02c828112ba 0x62c20e887f0c8e 0x7612b809b129e 0x6a44bc814d098d) (w 0x251434580d1003a 0x253c306887f083a 0x7622f8257199a 0x244c3b384d302f1)) (q (w 0x7401281b70ef6 0x765f88a3d071e 0x744be817317dd 0x4945968a3d06f2) (w 0x3f403581150076 0x76243848b0002 0x76c0ee81df1935 0x3f40358379024a))) (q (q (w 0x168c3e3403b812e 0x2fc45f980dd00b3 0xec09b800108be 0x7411880fd00d6) (w 0x23c3b3401d8916 0x117c209877907a6 0xcc33280950916 0x103c52b403b81fa)) (q (w 0x77401d8441086a 0xde4019863f039a 0x7600e848701fa 0x106c000801b17dd) (w 0x122c03589df003a 0x760358bf48037 0x4dc00e814b037d 0x3f4035801b000e)))) (q (q (q (w 0xbd200dc133000f 0x23545ed401d85fe 0xde4098848707be 0x6e00d800701fa) (w 0x6c245818f0835 0x3b43e34007800e 0x1d043dc87b70f5a 0xce04b83948037)) (q (w 0x12ca01dc09711b1 0x25c4db406b812e 0x26e04b844c80df 0x5206ec0971375) (w 0x25c0084015812e 0x37e04b8a7a8023 0x2a7a07ec09714ed 0x25c54a411d812e))) (q (q (w 0x49e04b88b2824b 0x2cba098c09705dd 0x25c4884137812e 0x51e04b89ac827f) (w 0x216a0a5c09717b1 0x25c4cf4173812e 0x5e604b8ad882eb 0x2cd203ac09700e9)) (q (w 0x25c1de4185812e 0x2e04b800a831f 0x9020d4c09703d9 0x25c45041ad812e) (w 0xb604b802c836f 0x17a071c09701c5 0x25c128405f812e 0x73604b8242837f)))))) (q (q (q (q (q (w 0x30a0edc09709c5 0x25c0f940c3812e 0x1de04b807683bb 0x205203fc09700fd) (w 0x1c44e40978b36 0x79607e8007944a 0xdc40de41e99162 0x12b400341bd86e6)) (q (w 0x7b60d1874683d7 0x1ca2037c26b00dd 0x132c3a381610332 0x6f61b98371037a) (w 0x28b20f6c1ed0dc5 0x134c3ff415d82ba 0x65437180511032 0x1ec41b888cf012a))) (q (q (w 0x13a43224051848a 0x4cc0b7816d14e2 0x1440f8c2450f62 0x22c4462880c80a3) (w 0x205400380c3092e 0x1a5c2d0859b1012 0x1e5432282810102 0x1fec06480bf018a)) (q (w 0x400287e300a2 0x65437188cf012a 0x9143d8813303e2 0x3840bd40519006) (w 0x233c3b980fd019e 0x3c08180ff091e 0x14cc0c683910586 0x4cc028800506da)))) (q (q (q (w 0x2fe12287b114e6 0x203443b8a3705c9 0x1fec3e5833b017e 0x20241b6837106de) (w 0x1ca42cd88150b42 0x1ec400287e300a2 0x2fe0008803048a 0x27ac0b981030c89)) (q (w 0x168440480bf0426 0x9143d881330002 0x1b8c14088e0817f 0x49c0e68795012a) (w 0xbfc00287e31246 0x4cc17e81ef05ee 0x2022061c2450f62 0x406180c58b42))) (q (q (w 0x101c066880c8187 0x1aec323894110ee 0x205418981b70f96 0x1fec0ac88090b36) (w 0xbf417f82150186 0xdbc09980bf05ee 0x144394800106e2 0x9143d880050fc6)) (q (w 0x31400040519006 0x45404a8126817f 0xdcc1b8810d011e 0x1ffc05f80510e8e) (w 0x23c3ff40c38f96 0x1f2c06187fb0152 0x1443a3837306e2 0x30e6758040811f))))) (q (q (q (q (w 0x254060840d0ff5 0xdc41b7823312a2 0x2b52066c2450f62 0x7ec56680070186) (w 0x20345bd86e28187 0x21dc04e80e1812a 0x33406187fb081a 0xdbc33a859b102a)) (q (w 0x1d1c401800106e2 0x9143d881fb00a2 0x30e05f808f0f2a 0x103443b842701c1) (w 0x3361b8836f080e 0xb1440680471899 0x2dec1af833906c2 0x1f2c0398277035a))) (q (q (w 0x2744a882730dc6 0x1d1c1be876d012a 0x30c44685110fc6 0x3342cd89410d4e) (w 0x23c3ca80bf03f6 0x1ec400280511006 0x2e82039c001048a 0xc741b0813104ee)) (q (w 0x248c56282ff059e 0x2054039818b022a 0x1443a380010b36 0x1ec40fd80050fc6) (w 0x2fc0478795048a 0x1ce0618615111a 0x1e540fd858f13d5 0x9143d880bf011e)))) (q (q (q (w 0x33aa066c0730ff6 0x25456680e18286 0x1fec06681150316 0x7ec061861500e6) (w 0x1443a3808f0f2a 0x14605f82450f62 0x203422989e1012d 0x9dc14082830dc6)) (q (w 0x14400087e30102 0x1ce12287b1000a 0x103433a81fd022a 0x1ca047c37106de) (w 0x19d404787470266 0x1ec41b8836f081a 0x27c0f64073848a 0x1ce02880730152))) (q (q (w 0x1fec00384ad012d 0x1e54028800100e6 0x23e0bc891480e7 0x1ce00080730189) (w 0x6f204bc0970001 0xdb417286471212 0x1ec402880050fc6 0x2f545e74051848a)) (q (w 0x2b8413d853301f2 0xcf43ff8051101a 0x25c00287e31032 0x9143d881fb0f96) (w 0x14600080c500e6 0x1ce05081690311 0x25e0288117176d 0x2fe29d831d179d))))))) (q (q (q (q (q (q (w 0x1c9c26c89950045 0x8e3e4874502d6 0x1fac26980ef0ad9 0x299401980230c42) (w 0x158c3f987f90aae 0x13c57580010fce 0x1f942b280fd000e 0x2ec458e40238fd2)) (q (w 0x4cc24784930b1e 0x2bfc2b280fd0046 0x1fa2011c7e5017e 0x1fac07785cf09a6) (w 0x15a4293858b141e 0x322c2e185bf0fe6 0x79c3fc8557000e 0x2d2061c0230626))) (q (q (w 0x162c2e285c709a6 0x149c34685bd0d92 0x1f9c07786ab09f2 0xfd41fc87f3122a) (w 0x12b407e87eb0ac2 0x8c18980c3092e 0x1fe42ab87e50f92 0x2d644881888047)) (q (w 0x30e2738477028d 0x2c7a031c1e100c5 0x5b40078009032a 0x129c10040c58252) (w 0x2472066c511000e 0x2d72081c9e108b6 0x31d4395410d97c2 0x265a08bc8690eaa)))) (q (q (q (w 0x45c0be8a9907de 0x1b243028c750efe 0x21a44ec820d0c1a 0x21fc32381d90e6a) (w 0x8ec1ab87550312 0x21fc32381d9022e 0x45e3aa83570312 0x17411f85d71851)) (q (w 0x172c079802107d2 0x61c4ea84c902fa 0x21fc48486050d92 0x14426c86470c92) (w 0x17649180248043 0x1f02079c5a30f81 0x23ec5414143848a 0x774441414789a6))) (q (q (w 0x25417f804c82d3 0x49c4fe858f12d2 0x9444189eb039a 0x3cc00287f302d2) (w 0x21a2026c12b0002 0x220c5e982ff028e 0x1fcc41b80c50002 0x210c12287c1000a)) (q (w 0x1340ca8199040a 0x32ec1a883ea81e7 0x4ae39a88371086 0x4045e280cf119d) (w 0x24000848f1106 0x584145804d001e 0x20dc39a80050fe6 0x20a026c0f30252))))) (q (q (q (q (w 0x23dc095804d095a 0x584145877d0d0a 0x20dc39a80050fe6 0x4ac0d180f30252) (w 0xa2c3be868511ee 0x58400281290fe6 0x50c41b80f30e6a 0x92c012404d8fb6)) (q (w 0x6bc5e286ef01e7 0x1d540078883028a 0x143f98001009a 0x1d543ed8149067a) (w 0x21a400287f3009a 0x1acc08b412b8286 0x31dc0ba843507b6 0x13400287f30eaa))) (q (q (w 0x1cd441b886909b2 0x168c3e0800f028a 0x27f456041438256 0x945418bc505fe) (w 0x2408b80db0042 0x1343aa8c770efe 0x136400287f318ea 0x51439a883710d2)) (q (w 0x4ac3ed8143001e 0x2600085a30f82 0x860c38073012d 0x24aa06dc0510bb1) (w 0x14432f411780a2 0x50e028861a8257 0xb320a2c0510b99 0x14454b414780a2)))) (q (q (q (w 0x5a6028898e8293 0x58a0bac05109b5 0x144282416380a2 0x126028804882f3) (w 0x9a0bec05104dd 0x144055402780a2 0x14602880e48157 0x482072c1810299)) (q (w 0x31c0924121800a 0x3e60fd80f8818f 0x40e299807f0205 0x9414180a90091) (w 0xbec10d800a824b 0x2342e5414d84e6 0x2404464408d8682 0x67440b41b789a6))) (q (q (w 0x19a41bc83850b3a 0xb1c1db8046833b 0x1a2c1af8361149e 0x3f450c41bd8c8e) (w 0x3c456241d982f6 0x3ae15780ea81e3 0x4ee1b0813b01b1 0x14432181d50699)) (q (w 0x46426984d102fa 0xf54329811683ab 0x25042058409073a 0xa240ea84f70d16) (w 0x46409e836106ba 0x185403988c90316 0x328c24f849b111a 0x5e43494073884a)))))) (q (q (q (q (q (w 0x46614782890a62 0x15cc2b8823d0379 0xc323811906be 0x1a6c0c4839d10fe) (w 0x50c26984c10ca6 0x102409c84f7022e 0x19d434b86b10816 0x109424f849b00e6)) (q (w 0x1ac40bc85708007 0x4f4444834c80e7 0x18541af8361060a 0x61a039c073111a) (w 0x14c40b285730c16 0x74c0eb809701b6 0x50c321869b00e6 0x134c26a84d102fa))) (q (q (w 0x284212849f0936 0x1e22039c003014a 0x183a06dc4f71216 0x23ca07ac10901ea) (w 0x10743e3855709a6 0x162c10d808511ce 0x318450c8c8b0216 0x5ac3e440858f82)) (q (w 0x1e6c24a41098fd2 0x86c0d641178926 0xca208cc27304ea 0x2ec01241399292) (w 0x59618f82b48287 0x28620bcc2a30049 0xd7a0c3cc8b05b6 0x1e401241898672)))) (q (q (q (w 0x74e449882e80f3 0x7160e381c504c1 0x2a220eac1191589 0x313c3f341d7863e) (w 0x2f1401241dd8fd2 0x7ec07881d483c3 0x2545bd815a83ab 0x7b6143886e83cf)) (q (w 0x7c620281fb03ce 0x7c401280a903d9 0x2fd441d88470fbe 0x7b6000859b034e) (w 0x4b44768a750031 0x2f140f38115026a 0x160c39c401983f6 0x18ec4a286c9035e))) (q (q (w 0x313c125860d087a 0x21bc19e8019004a 0x10142cd81a717ea 0x660f68c0b02d6) (w 0x209ac1151789 0x4d405940198032 0x6460040e581ca 0x79e03e8a708033)) (q (w 0x7fc13c82ff04f9 0x4d4444860d0c76 0x325209ac16b067a 0x23dc64441ed8032) (w 0x125c012820f151a 0x1c0b58135067a 0x69c42387df10de 0x7ce0f681f18b36))))) (q (q (q (q (w 0x9a4220808f04e1 0x2fd40f6801903e6 0x23e09a80248033 0x7220f6c1cb1599) (w 0x20e4ca9d088a 0x254200ccc010032 0x21ba0f9c1d51746 0x6da0fec1350b36)) (q (w 0x166c430886f084a 0x7f401241ff8152 0x2fe400c8c9503fe 0x7f65fa8c0b17fe) (w 0x25d461c83b1008d 0x184405a8339066e 0xa44214894b033e 0x5ac0ad86f31192))) (q (q (w 0x39401240b58f0e 0xb94323887f189e 0x6bc40b87390676 0x166c2888867016a) (w 0x7f400c8c0b192a 0x49a00ccbff17ea 0x7c441d40b581c2 0xbc2070c0190b36)) (q (w 0x9ac03d40b5816a 0x3842cd8007074a 0xe9403740198032 0x135c336406f800e) (w 0x69c00c8bf480f7 0x6f42b940198002 0x75401240e1884a 0x25408a81d481cb)))) (q (q (q (w 0x7ec0f381d4824f 0x107c26e84f682b7 0x62435380e0837b 0x43457740e18c8e) (w 0x80c012410d83f6 0x1b2410482788313 0x191c32486391212 0x6bc37641d5867a)) (q (w 0x7c62ab898283cf 0x9200cc0190e79 0x30cc01240c7818e 0x3b43cf89e283fb) (w 0x260464541ff89a6 0x289c2b080fd0206 0x40e045803513c2 0x20b437a8cb913cd))) (q (q (w 0x4ec58842019092 0x2a2c36f8703013a 0x27644686150bea 0x74c09a833d01e5) (w 0x34427c87d3105e 0x27454587ce81a3 0x8040688697111a 0x9dc24b84b500ae)) (q (w 0x115422d817b123a 0x168c081841d078a 0x61a04ec0190a66 0x3ac2b081bf01fa) (w 0x3460458035144e 0x27dc0738029037d 0x286408a82db0036 0x129c1d7848f1916))))))))) (q (q (q (q (q (q (q (q (w 0x168c068841d030a 0x27400c808b0302 0x250410e409d8002 0x247c0e2804881a3) (w 0x39e2d18b668093 0x1e4423182bb01e9 0x4ac02881450042 0x36c03984d10156)) (q (w 0xc24d80a1014a 0x8bc0a54003893e 0x4d45a3820e8043 0x109443487db067a) (w 0xcf40ea82e480a3 0x1ff43e7882d01a6 0x2d5c0288073904e 0x4d459582e480a3))) (q (q (w 0x20bc4248843067a 0x2863e98805103e 0x1e440eb817d0e05 0x1f542b9842104ee) (w 0xa3c1b040ab8eca 0x2ac1db80470a06 0xd243b285110b52 0x82023c7cd05ca)) (q (w 0x9dc544826d0626 0x7ec293853b0ae6 0x7cc04a80308043 0x84474894d072e) (w 0x1b2454c8125008e 0x1a44346888d12ea 0x1f6c26984f70d2e 0x1f543b287d10fc2)))) (q (q (q (w 0x6dc09a8b468043 0x2792023c83710d2 0x1c6a055c8a9024e 0x2ac24b800302ca) (w 0x16a409a88590f16 0x382001c16b0a22 0x313c547887f0f16 0x16a400180250506)) (q (w 0x2940c540038a22 0x25e0b38149012e 0x5f404b825b1789 0x20c43bb81650e1a) (w 0xec40ba4097892e 0xa0c01383290bba 0x13dc0de8097004a 0x21fc4a088f709f2))) (q (q (w 0xcf417286470c9e 0x20043bb8831107a 0xe01080470006 0x14400180731039) (w 0x242452040038142 0x45402b868b091e 0x134c07685a309ee 0xa7c02c8bf102d6)) (q (w 0x640018bf301ce 0xb4a001c001013a 0xb4c0ef40218626 0x2ad4082807506ce) (w 0x9dc17f86ed004a 0x2a0c4058b3f0152 0x2542d08cbd1516 0xcf4269820f03aa))))) (q (q (q (q (w 0x9e5f4816b113e 0x2023c1150579 0x2f8a013c003004e 0x9e00080270006) (w 0x1094501804701d9 0x227c19e84d31106 0xc65e8be902d6 0x40018be3004e)) (q (w 0x354636800a804f 0x9c00180988017 0x9c0018bee804f 0x12c406f40038002) (w 0x2ec4247402780be 0x11e0bd81d901fa 0x2ad2028c4b114f9 0x7c44734059863a))) (q (q (w 0xcf417f858b00bf 0x1f1c6458a1900fe 0x6a4108407380ae 0x145fa407f8b86) (w 0x13642c2872e812f 0x117c3e38099915a 0x1c8c3db82a5091e 0x27600287ad0362)) (q (w 0x251436485830f8d 0x454059860d0c76 0x1edc3d68723013a 0x400285a30362) (w 0x134c01787c0813b 0x117c02b87c7075e 0x15c3da87b7091e 0x291c36e402f800a)))) (q (q (q (w 0x10745b384270a66 0x45400d80050f6a 0x1ee40a78097005e 0x6040028001048a) (w 0x7440f6401b813a 0x25e0bb80cc805f 0x168c04ec057000d 0x400d80050143)) (q (w 0x29604581e88037 0x8740f7852718a9 0x5fa055c25f15ce 0x2aa44cd401b8036) (w 0x6c00040b38836 0x111405d82628037 0x1f8461887da8177 0x1e8a066c7d10dbe))) (q (q (w 0x27c62940d582aa 0x5da06dc1b5050a 0xe1c1c28a9d1446 0x3865b6809681bf) (w 0x92073c22f0049 0x95c06740eb83f2 0x32e12b80ca819f 0x92076c26d0049)) (q (w 0x2dc01240f383f6 0x3d61338024816f 0x92060c0c10049 0x157401240c98192) (w 0x4964cd80248207 0x229a093c257159d 0x2b1c012412b84ae 0x4ee5838024826b)))))) (q (q (q (q (q (w 0x920a2c68f0049 0x2e340124149926e 0x59e47480248297 0x284a0b5c2650049) (w 0x273c012417584ae 0x5f61df802482f7 0xaca0bfc7730049 0x1d4012418184ae)) (q (w 0xf612b803c80eb 0x920abc1570049 0x38c01241858472 0x44e089802481c7) (w 0x920c3cb7b0049 0x9ec01241a98372 0x1a612b80688363 0x920dac29b0049))) (q (q (w 0xa64012407780ee 0x2f605e80248373 0x920dec70f0049 0x18c01241c5852a) (w 0x31612b80c480c7 0x9207cc0f90049 0x464012414d829a 0x3c607880248233)) (q (w 0x722082c1050049 0x2ec01241c984ae 0x56e0ad80248177 0x92005c00b0049) (w 0x2e7c012405980b2 0x436086802483a7 0x92059c0b30049 0x14533402580e6)))) (q (q (q (w 0x27604e800080e7 0x1ce122800500e6 0x242436485830001 0x1a5c345868d0bc2) (w 0x1cc3da842709ee 0x1eb43db84d50f8e 0x1b740cb87230f72 0x91400d87410342)) (q (w 0x265404c4073800a 0x1cc12281a48133 0x1bb2002c0050036 0xe9c035401b88a6) (w 0x3045c180b280d7 0x5ac2be407387be 0x2ce2b0843707b6 0x31e3b5811f018d))) (q (q (w 0x1dec19e8095041d 0x31c09a86650ef2 0x18a035c4a900d6 0x1b1c0ae40639642) (w 0x18f431c88f70c8e 0x47e0b48146818f 0x1c205dc1790175 0x1d0a038c2070ee2)) (q (w 0x4d600287c90006 0x123a0a3c4d30775 0x48e25a8123075e 0x157a0aec4b5000d) (w 0x72c57041699642 0x78c0a6416b83a2 0x6f407581fd0276 0x324002819502da))))) (q (q (q (q (w 0x259a075c1c50292 0x39209dc0050032 0x4ec06480a10266 0x5e6000814d8e7a) (w 0x25454580e70459 0x8410781d5002a 0x20d4334833d09a6 0x1f643f888630ea6)) (q (w 0x84c02c80050b42 0x2fbc0bc817d032f 0x2c0e141a18072 0x5f40a5831f0626) (w 0x3245f7813301d6 0x40bc80050342 0x3ae54787b68017 0x2a0a5c1d51515))) (q (q (w 0xc4c08641a18142 0x2c3462c8b83035a 0x696079895b00b2 0xbc56a812d0081) (w 0x256c10981a9159a 0x84c0d280c101e6 0x2e0bc800b0342 0xbe0f28389012d)) (q (w 0x862005c00b0001 0x2f742568b6d0602 0x299c082873d02fa 0x41a020c0010016) (w 0x1bc020401d803a 0x25e12287b30016 0x3cc4ad806f0015 0x2a0a005c041012e)))) (q (q (q (w 0x7540dc8701027a 0xcc0ff84d300d6 0xcf402887b7029e 0x2c3a080190f8e) (w 0x143d787ad0f66 0x2c05982450f72 0x83c3db404180e6 0x1f1c19e8041012a)) (q (w 0x143d787ad0e82 0x10600082450f72 0x13b419185950c25 0x13fc03c8063051a) (w 0x1ecc06e84410376 0x1d0400c80bb0166 0x104158800b000a 0x3540a44041848a))) (q (q (w 0x23c43638a7f1212 0xcf402b87c50ebe 0x91400287af0f5a 0x55c03b406b89a6) (w 0x2c269806b067e 0x1eb419e80570192 0x1ae12280050f5e 0x6cc03885530249)) (q (w 0x1ac3dc84410562 0x43e387b700c6 0x2c12280410192 0x18e05080008083) (w 0x645e540418082 0x1c7c019406b800a 0xca038c05101fa 0x1ce02880fd0602))))))) (q (q (q (q (q (q (w 0x5dc03a831300e1 0x743bc40718166 0x1dac0e781cb1226 0x2541098073028a) (w 0xa1c400401d8182 0x1d63f2881b0e92 0x10400580050039 0x1c40608196803b)) (q (w 0x2c020806b00b2 0x1dc402801c80ef 0x16403880b317d2 0x76005804100d6) (w 0x267408e81410065 0x110413480dd14fa 0x1640388143003a 0x1014002806b0166))) (q (q (w 0x1c200ec0410016 0x74064873d00b2 0x7600080410016 0x1640df8b210051) (w 0x74005814d01f2 0x49a005c0010082 0x4cc467812b01fe 0xa6031873c803b)) (q (w 0x125c04081710de5 0x1c09980950172 0x166c1418847016a 0xa400081a710c2) (w 0x4ec39e800b000a 0x24c4c6810e8067 0x30c0e189bf065a 0x4fc0fb890302a2)))) (q (q (q (w 0x9fc2c789fd0202 0x27ac23a8173039a 0xe9400381331262 0xa409d873d000a) (w 0x1bc39e40298066 0xa605688170052 0xce122809d14cd 0x52a020c005198d)) (q (w 0xa0c41a886309a6 0xe400588830b42 0xe65f480411662 0x2bc02486970199) (w 0x1f6c14187d5012a 0x12600580050f92 0x32a01cc0390001 0x3841ed8049031e))) (q (q (w 0x1f343a187d303ca 0xa401982130016 0x1d440240498072 0xf6c0c781c080d7) (w 0x38404a806b03ca 0xcc109800502ba 0x402480390052 0x92c22186ec8067)) (q (w 0x225c112833d1412 0x1684256875d10c6 0x2c0208be90052 0xe60008b310066) (w 0xcc01c81eb0051 0xe647b82268067 0x75406382591515 0x210441a84d3041e))))) (q (q (q (q (w 0x10419e85a1112e 0xa40058be9113e 0x40198029014a 0xa405280011662) (w 0x47439940498066 0x218c25680510132 0x7245f485a1106a 0xa401980490882)) (q (w 0x2c0e4802d0016 0x401980490052 0x228c24b8060805b 0x25405c82470102) (w 0x4cc00e81270256 0x220c42087f10506 0xb400580050b42 0xce0008bef0426))) (q (q (w 0xe4318404980c6 0x7bc17f806911c2 0x143c2c789fd009a 0x27ac08b8497012a) (w 0x1c099802f039a 0xcc0058005074a 0xa4024802d01be 0x1f1c0a387b6800f)) (q (w 0x143d7802914ce 0x9143dc82450f5a 0x604593402f800e 0x158421b80fb0afa) (w 0x49c05c807307b6 0x2940998b8f003a 0xb4109800b000a 0x1e01780070052)))) (q (q (q (w 0x123a00ec08b02d5 0x84c256813302ea 0xb4014800b17de 0x1c0f58001000e) (w 0xc3a040078052 0x1c12280050f5e 0x2c02780408017 0x23dc0fa8a028053)) (q (w 0x16843a982e50c9e 0x1d543a7875b067a 0x4d400187490e96 0xa40058007000a) (w 0x6dc3f4400b8002 0x3bc57587f90053 0x4d400287450fd6 0x1d32016c0070016))) (q (q (w 0x1094141875b151e 0xc3a587550e9e 0x2c0028135005a 0x13c663400b800e) (w 0xb612280050f5e 0x125c1cb80311929 0x2542478495009a 0x3cc072858f14e2)) (q (w 0x2fd4003873d0266 0x264506402f8016 0x1f1c3db8a8f0522 0x1c5b382450f5a) (w 0x914005802d0f82 0xeb41c5891c8067 0x6d201cc1330926 0x2a0c0aa82ff13fa)))))) (q (q (q (q (q (w 0x1a5c47b888d0efa 0xcf401c8497149e 0x32f42d087d910c6 0x1c56080530b1e) (w 0x4140178059005a 0xe6019800b0266 0x1f3c4168a8f122d 0xe5c076803104ee)) (q (w 0x123c24a80e7092e 0x3c42c780950262 0xe407981a500ba 0xbc02c802d000e) (w 0xcc0058133020a 0x2dc0d28cbc805b 0x1c0168425040a 0xcc082802f0016))) (q (q (w 0x29c407988b6805b 0xbe00381050266 0x2c019802d009a 0xbc05e8bf8805b) (w 0x2c01682450f72 0x1eb407587c6805b 0x1f040038b670506 0x91401680050f5e)) (q (w 0x143c6378ab68063 0x3140ca891f14e2 0x26450187270d2e 0x1c3f387c909a6) (w 0x143fc87e9000a 0xc40058133005a 0x49c2748a708067 0xe60998007007a)))) (q (q (q (w 0x1f3a01ec0810985 0x123c501845f16ea 0x193c24b890911ee 0x22460c89070c8e) (w 0xa0c003800512f2 0x46c01e80d28083 0x5bc1cb88cf012a 0x45c102803703de)) (q (w 0x3140ca8a710526 0xa0c01c8a730082 0x91400281330066 0x2c0188007005a) (w 0x220a01bc8610067 0x1b6c07440418066 0x22f40aa80670efa 0x2c40ca88cf1182))) (q (q (w 0x1343f982771342 0x94c01e40498266 0x1e22029c827040a 0x296c0538685093e) (w 0x22f40aa893f0efa 0x65446788c10e6a 0x85c02480530162 0xe5c02580d70e2a)) (q (w 0xe8c3448837022e 0x29c40f7804114e6 0x21343bf802d0266 0x1343ed80050fe6) (w 0xcc00388270016 0xf2018c031006e 0x207c10286e9013e 0x2122019c8430506))))) (q (q (q (q (w 0xde41787310132 0x65408b83970065 0x1f4c0998037018a 0x2c12287b9000e) (w 0xb401880050fd6 0x67c0f3400b8002 0x218c04c833d0e66 0x1f644128835112e)) (q (w 0x16843a987f1005b 0x220c0058007000a 0xce09781888063 0x1df421486730da1) (w 0x29644aa86ed0202 0x4cc0cc81a313ae 0x1f6441284ad005e 0x142d087bf0fe2))) (q (q (w 0x1cf4003800b048a 0xc600088830062 0x3400980170339 0x1f240ee8744806f) (w 0x88a020c007000a 0xb44414049800a 0x400580070b42 0x68c016cc710092)) (q (w 0x664016404b8016 0x36c379404d8016 0x26f449f40538b3a 0x1bb452c809f065e) (w 0x191c315863900a6 0x68c0268b631832 0x21e446181330506 0x2c0028cd51992)))) (q (q (q (w 0x299c0168031000e 0x1b846378514805b 0x1c3f987e70fe2 0x2c8a029c0050a1e) (w 0xec40158c1f0416 0x25044ba821d15ce 0x306449f86470c9a 0x16a4122804d12aa)) (q (w 0x27c02980050a1e 0x564412804b0dda 0x21740188007005a 0x6bc044402b82b2) (w 0x782016c00b000a 0x1ce4099833b0572 0xac027859b0fbe 0x4005813b0332))) (q (q (w 0x1449c403197ea 0x10f418b80aa8097 0x18ac4a089750346 0x21bc54586470c9a) (w 0x1f7c0038c950506 0x4ec02580010b36 0x20c005802b0062 0x1edc04c87c68063)) (q (w 0xac4025c7230f5a 0x136000800b048a 0x44c57e80e701d9 0xb94323887f0dd6) (w 0x16402781af005a 0x54c5ae8119012a 0x13401580f3095a 0x1b5a016c00b0062)))))))) (q (q (q (q (q (q (w 0x2ed41cb864701a2 0x9dc246836112ba 0x1f408a81d304aa 0x1c002802d02b6) (w 0x46404a82ff009e 0xc4256815316ba 0xac02680f30016 0xcec5dc8c9c805b)) (q (w 0xac43a08b6b0e46 0x91400287af0f5a 0x2643fc404d800e 0x1439387c90fd2) (w 0x2241724053835e 0x32b4375887f0c8e 0x13400380050e86 0x2c4c03d84ca80c3))) (q (q (w 0x2a4051881d0e5a 0x1d6a031c0070dd6 0x18c3a6871d0132 0x242419782bb0b12) (w 0x71c114887f0c72 0xa0c60c88df0c8e 0x14030808906c6 0xb40158053035e)) (q (w 0xe744a540538016 0x14c434c865302c6 0xfc57380450086 0x2442f886a701b2) (w 0x1d143f386e10852 0x1c00287c90ed2 0x22ec4e48572807f 0x60a021c6470d4e)))) (q (q (q (w 0x1c0af8a3d072e 0x934021887f1282 0xfc0dd81db0c42 0x16c029850f02be) (w 0x1c00284ad02ca 0xc42d4802b0a22 0x4005802d009a 0x20dc0478868805b)) (q (w 0x1fcc12287c10056 0xb43aa87db000a 0x1cd42c18868807f 0x1b244a2863b035e) (w 0x43ed8c4f0c1a 0x20dc003803f104e 0x10e005802d0eaa 0x10c2878a8b10d1))) (q (q (w 0x20dc627887f0c8e 0x1f6c4138755007e 0x1c002802d0fe6 0xfe122804a805b) (w 0x4cc079858f13ad 0xb40158199007e 0x7a01fc00b0062 0x18ac4a08975056e)) (q (w 0x27c54386470c9a 0x1ed436e87230852 0x91400287af0f5a 0x68c016401f800e) (w 0x33c46740438016 0x275c12a800f0202 0x143c0cc801f0266 0x12b4535803f0086))))) (q (q (q (q (w 0xc40158007000a 0x3e000802d0016 0x1c12a813313ad 0x3c3e080090086) (w 0x2c1228031005a 0x645c787488013 0x245718030801f 0x1400140098016)) (q (w 0x634533400b800e 0x2c02440198276 0x15429e81aa803f 0x12b400480071412) (w 0xc4c0c280108057 0x111c180807f0cd2 0x27dc003802b0136 0x16840828009095a))) (q (q (w 0x400f813b14ce 0x108c24d811e8023 0x1a2c27a808d083e 0x134c0db863b0d92) (w 0x4243f4860d10fe 0x15ac2d087f90082 0x1fb43e485a90012 0x1c1457587eb0fce)) (q (w 0x4400587f10032 0x66002813b000e 0x218c02a8add0035 0x313c43f864700a2) (w 0x16843f887d9106a 0x240038005197a 0x64008813b0002 0x6c45d5401198e2)))) (q (q (q (w 0x6e00381348033 0x914002804f0f5d 0x3cc02c8018803f 0x9400cc16701f2) (w 0x14cc122801b003e 0x1074014401b8012 0x9143d78023144e 0x2bac00480050ff2)) (q (w 0x6c09a80050fd6 0x2c003813b0022 0x943d6400b8002 0x6400f8009048a) (w 0x3da00cc0090a66 0xcec64e8c8b10fe 0xac45b5872300ae 0x91400287af0f5a))) (q (q (w 0x6e00c8009000e 0xe5c0438cc11295 0x1b840dd801d00da 0x120c18981bf091a) (w 0xebc20e84530602 0x4dc6458a1913ee 0x9c2568a5f1412 0x2c00d85330442)) (q (w 0x1400387e70012 0x1b9200dc13b0022 0xe5c613818b0272 0xbfc4eb848d022a) (w 0xebc20e845316c2 0x9c2568a091916 0x440058019000e 0x400d80090276)))))) (w 0x17 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,1008919579114086431),(2,193),(3,207),(4,240),(5,13020413983),(7,136352529645751),(8,15436628126),(10,98967590600851),(12,136904700747822),(15,15502671918),(16,136901480063123),(19,1121528813870358722),(23,100615985446958),(25,100615985356846),(26,1121528813870252205),(27,126458938376387),(28,126456119418927),(29,8892366588004559020166),(30,3712052363661472594808757591334926),(35,75264524642092372760854678),(43,119309226369078),(44,136901479964718),(46,1040432131183132718),(47,5050916748230161388527877007835192),(66,338959623293108897430930711152349296681014),(69,136905372786883),(76,563013181447299101),(77,1085491219483205826),(91,87420906364974),(95,1121523313090658473),(98,7600882804521855770671),(113,1085466478256726062),(120,1040432131384459310),(121,127005875298350),(122,97317987409966),(129,91270136553518),(133,75264192533143952200892568),(134,69822624248208380157542446),(136,4462655056206179551408873255616652),(139,13288784018),(144,74960558977053760920043654),(145,1121528813869850777),(147,8486326515111373619247),(157,2031774),(180,75264524556531677361709102),(189,1085468126920122414),(191,554655171905959127009297874990),(195,1085458779393343534),(198,16711606425),(211,136352327688256),(216,132502762340398),(220,2880342351894699334834249099755546),(223,9187564043223227007144),(250,123155906273310),(290,55),(292,1121528813870096557),(384,118761551487123),(395,9150512881256066572303),(434,614085967080020912123780710544),(456,1121523862846480534),(465,136904701452438),(471,1121528813870317779),(477,616566985867709923647262564411),(542,136349106462736),(557,1008923428546789520),(711,116010759012502),(926,2031846),(1127,100615985512590),(1129,132506722082992),(1131,14027399318),(1177,1445764887162249230),(1259,136904298872982),(1273,1085494518957400233),(1278,116010826260627),(1282,8265136755452319170704),(1284,136904298954960),(1292,1121530463808970968),(1336,100616455241874),(1337,127005875232903),(1345,1441220604597854264),(1376,1035943376841785478),(1419,824246152782233734),(1456,8892344068353730928655),(1527,15436529779),(1530,2031798),(1532,136354475171936),(1605,1121528813870317752),(1610,16644685902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d6c3a781f50775 0x12344998a828037 0xebc20e8b6105fe 0x6c2568a091916) (w 0x2400c875b004e 0x1d143a1813b0022 0x1c005874b000a 0x6e2005c00b0eae)) (q (w 0x128419d84d502c2 0x1f143db87010e46 0x61c07987ad0f72 0x91405b819b032a) (w 0x4600f800b0012 0x27cc2a483650b01 0x38c0bd85370636 0x3c402e858f002a))) (q (q (w 0x40c08681210252 0x29cc00480070362 0x445fa80f30016 0x140d340118e7a) (w 0x1ce404c886e8037 0x166c3ef883b003b 0x8e0058195003f 0x31408b83970079)) (q (w 0xc5c0998281084e 0x166c64a843d003e 0x2fd400880070036 0x465fc80230016) (w 0x7400881990015 0x462cd87df1076 0x234a00dc01917dd 0x235c22a84930b72)))) (q (q (q (w 0x233c07a81690076 0x27f4233858f002a 0xbc560802102da 0x16400c80070266) (w 0x240cc801b0066 0x7600581950022 0x1eda00fc1230011 0x2fbc288801f010a)) (q (w 0x6643dc856b000a 0x15c00480110016 0x28140884023848a 0x6fc01a824908b6) (w 0x7dc0c8839100ca 0x29c40b785330746 0x6540998b17024e 0x64c00380c50012))) (q (q (w 0x2c01180110332 0x29cc01c4025803a 0x2c00e8023004a 0x440c6801a803b) (w 0x2b04080817e8047 0x1c0028133005e 0x4400e801b0066 0x5a2011c0230016)) (q (w 0x8418080150136 0x164004802f095a 0x8c008800b0036 0x2fbc01c80110032) (w 0x17c3e340158016 0x162c00f810b0436 0xcec6458a1905fe 0x1ebc3d680570e46))))) (q (q (q (w 0x242998245000a 0x6e00281c28033 0x7e4eb84ad075d 0x11c05f82a9037d) (w 0x2429981330722 0x4400e80150032 0x7c00d40218016 0x64099818d0042)) (q (w 0x7400480110016 0x1d22000c001002a 0x143f280070006 0x4c0068b170002) (w 0x412287b3002e 0x1c01b80008007 0x22c00740038006 0x2400087b30006))) (w 0x5048a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h80 h107 h117 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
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
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4084 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u98 Z1950 98),Z3434⟩,⟨Z275,Z1190,(R u98 Z2160 98),Z3733⟩,⟨(R u65 Z450 65),Z1400,(R Z2538 u121 121),Z3923⟩,⟨Z724,(R u34 Z1723 34),(R Z2911 u128 128),Z4010⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4106,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z2014,Z3496⟩,⟨Z315,Z1217,Z2242,Z3813⟩,⟨Z544,Z1433,(R (R Z2642 u119 119) u123 123),Z3943⟩,⟨(R u80 Z811 80),Z1778,(R u63 (R u59 Z3029 59) 63),Z4027⟩⟩,⟨⟨⟨Z150,Z4135,Z150,Z150⟩,(R u82 Z1103 82),Z2045,Z3602⟩,⟨Z342,(R Z1282 u93 93),Z2285,Z3861⟩,⟨(R Z586 u16 16),Z1509,Z2696,Z3964⟩,⟨(R u80 Z828 80),(R u98 Z1828 98),(R Z3121 u123 123),Z4046⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),Z2070,Z3642⟩,⟨(R u80 Z387 80),Z1337,Z2345,Z3903⟩,⟨Z628,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u117 Z2782 117),Z3983⟩,⟨(R u82 Z906 82),(R Z1900 u109 109),Z3339,(R (R Z4064 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),Z3458⟩,⟨Z282,Z1197,(R u107 Z2205 107),Z3756⟩,⟨Z462,Z1411,(R u98 (R u82 Z2577 82) 98),Z3927⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1735 98),(R u59 Z2928 59),Z4014⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4111 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z2021,Z3524⟩,⟨Z320,Z1224,(R u107 Z2253 107),Z3827⟩,⟨Z550,Z1440,Z2653,Z3947⟩,⟨(R u80 Z815 80),Z1791,Z3071,Z4032⟩⟩,⟨⟨⟨Z184,(R Z4140 u126 126),Z184,Z184⟩,(R u82 Z1113 82),Z2052,Z3615⟩,⟨Z346,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3874⟩,⟨(R Z591 u16 16),Z1515,(R u117 Z2733 117),Z3968⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R (R Z3200 u61 61) u64 64),(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4164 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,(R (R Z2115 u109 109) u121 121),Z3654⟩,⟨Z402,(R u59 Z1351 59),(R (R Z2378 u109 109) u126 126),Z3909⟩,⟨Z633,(R u80 Z1649 80),(R Z2805 u126 126),Z3987⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z3359,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4097 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),Z1991,Z3464⟩,⟨(R Z295 u66 66),Z1202,(R (R u107 Z2220 107) u123 123),Z3761⟩,⟨(R Z509 u66 66),Z1423,Z2594,Z3933⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),Z2978,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4125 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1059 117),Z2029,Z3542⟩,⟨Z331,Z1228,(R u107 Z2257 107),Z3832⟩,⟨(R u107 Z556 107),(R (R Z1471 u31 31) u61 61),Z2671,Z3952⟩,⟨(R u80 Z819 80),(R u34 Z1802 34),(R u59 Z3079 59),Z4036⟩⟩,⟨⟨⟨Z194,(R Z4147 u121 121),Z194,Z194⟩,(R u82 Z1120 82),Z2056,Z3619⟩,⟨Z352,(R u82 Z1319 82),Z2331,Z3881⟩,⟨(R u80 Z610 80),Z1540,(R u125 (R u117 Z2744 117) 125),Z3974⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,Z3319,(R (R Z4055 u93 93) u109 109)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3684⟩,⟨(R u1 Z417 1),Z1375,Z2446,(R Z3915 u121 121)⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u55 55) u64 64),Z3992⟩,⟨Z941,(R u98 Z1932 98),Z3392,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4101 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3489⟩,⟨Z307,Z1213,Z2235,Z3793⟩,⟨Z517,Z1427,Z2623,Z3938⟩,⟨(R u80 Z807 80),Z1752,(R (R Z3016 u121 121) u126 126),Z4022⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4130 u109 109) u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z2041,Z3589⟩,⟨Z335,Z1235,Z2266,Z3855⟩,⟨Z565,Z1502,Z2681,Z3959⟩,⟨(R u80 Z823 80),(R u34 Z1815 34),Z3117,Z4041⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4151 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1132,Z2061,Z3635⟩,⟨(R Z378 u16 16),(R u82 Z1328 82),Z2339,Z3898⟩,⟨Z620,Z1617,Z2767,Z3979⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u53 53),Z3327,(R Z4059 u93 93)⟩⟩,⟨⟨Z249,Z1184,(R u98 Z2151 98),Z3704⟩,⟨(R u65 Z440 65),(R Z1391 u123 123),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3919⟩,⟨Z681,(R u98 (R u65 Z1694 65) 98),(R (R Z2906 u119 119) u128 128),(R Z3998 u109 109)⟩,⟨Z960,(R u98 Z1943 98),Z3417,(R Z4078 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4085,(R u1 Z10 1),(R u1 Z10 1)⟩,Z966,Z1955,Z3439⟩,⟨Z276,Z1191,(R u98 Z2163 98),Z3735⟩,⟨(R u65 Z452 65),Z1401,(R u34 (R u18 Z2557 18) 34),(R Z3924 u93 93)⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R u59 Z2915 59),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4107,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z2016,Z3498⟩,⟨Z317,Z1218,(R Z2247 u43 43),Z3816⟩,⟨(R u107 Z545 107),Z1436,(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R u80 Z812 80),(R u107 Z1780 107),(R u63 (R u59 Z3031 59) 63),Z4028⟩⟩,⟨⟨⟨Z158,Z4137,Z158,Z158⟩,(R u82 Z1107 82),Z2046,Z3604⟩,⟨Z343,(R (R Z1286 u93 93) u121 121),Z2294,Z3866⟩,⟨(R Z587 u16 16),Z1510,Z2697,(R Z3965 u93 93)⟩,⟨(R u80 Z829 80),(R u98 Z1829 98),(R (R Z3122 u123 123) u128 128),(R Z4047 u121 121)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4157 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,Z2083,Z3644⟩,⟨(R u80 Z388 80),Z1341,Z2368,Z3904⟩,⟨Z630,Z1643,(R u117 Z2783 117),Z3984⟩,⟨(R u82 Z907 82),Z1905,Z3341,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R (R Z1983 u47 47) u55 55),Z3460⟩,⟨Z287,Z1198,(R u107 Z2211 107),Z3758⟩,⟨Z472,Z1413,(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1736 98),Z2965,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1046 u53 53),Z2025,Z3536⟩,⟨Z328,Z1225,(R u107 Z2254 107),Z3829⟩,⟨(R u107 Z551 107),Z1441,Z2654,Z3948⟩,⟨(R u80 Z816 80),(R u107 Z1792 107),(R u59 Z3073 59),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4142,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1114 82),Z2053,Z3616⟩,⟨Z347,(R u18 Z1305 18),(R (R Z2302 u47 47) u61 61),Z3875⟩,⟨(R u80 Z597 80),Z1516,(R u125 (R u117 Z2734 117) 125),Z3969⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R (R Z3201 u61 61) u64 64),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4165 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),Z2117,Z3661⟩,⟨Z406,(R u59 Z1357 59),(R (R Z2379 u109 109) u126 126),Z3910⟩,⟨Z634,(R (R Z1654 u95 95) u128 128),Z2859,Z3988⟩,⟨(R u82 Z914 82),(R u34 Z1918 34),Z3373,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4098 u121 121),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3465⟩,⟨(R Z296 u66 66),Z1210,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3762⟩,⟨(R Z510 u66 66),Z1424,(R u59 Z2602 59),Z3934⟩,⟨(R u80 Z804 80),(R u98 Z1742 98),Z2989,Z4019⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4126 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1065 117),Z2031,Z3543⟩,⟨Z332,Z1229,(R u107 Z2258 107),Z3848⟩,⟨(R u107 Z557 107),(R (R Z1473 u31 31) u61 61),Z2678,Z3955⟩,⟨(R u80 Z820 80),(R u34 Z1803 34),(R u59 Z3080 59),Z4037⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4148 u121 121),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z2057,Z3620⟩,⟨Z353,(R u82 Z1322 82),Z2332,Z3895⟩,⟨Z615,(R (R Z1548 u93 93) u126 126),(R u125 (R u117 Z2746 117) 125),Z3975⟩,⟨(R u18 Z886 18),Z1852,Z3321,(R Z4056 u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2137 34),Z3686⟩,⟨(R u1 Z421 1),Z1381,(R (R Z2456 u47 47) u64 64),Z3916⟩,⟨(R (R Z670 u93 93) u109 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),Z3993⟩,⟨Z948,(R u98 Z1936 98),Z3395,Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4102 u126 126),Z88,Z88⟩,(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3491⟩,⟨Z308,Z1214,Z2236,Z3794⟩,⟨Z518,Z1428,Z2624,(R Z3939 u126 126)⟩,⟨(R u80 Z808 80),Z1753,(R u63 (R u59 Z3019 59) 63),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4131 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z2042,Z3591⟩,⟨Z336,Z1254,Z2268,Z3856⟩,⟨Z573,Z1503,Z2682,(R Z3960 u126 126)⟩,⟨(R u80 Z824 80),Z1824,(R (R Z3118 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4152 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),Z2062,Z3637⟩,⟨(R u80 Z381 80),(R u82 Z1329 82),Z2341,Z3900⟩,⟨Z621,(R (R Z1628 u31 31) u64 64),Z2768,(R Z3980 u126 126)⟩,⟨(R u82 Z901 82),(R u117 Z1881 117),Z3328,(R Z4061 u93 93)⟩⟩,⟨⟨Z262,Z1185,(R u98 Z2152 98),Z3725⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),(R u80 Z2474 80),Z3920⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1695 65) 98),(R (R Z2907 u119 119) u128 128),Z4000⟩,⟨Z961,(R u98 Z1944 98),Z3422,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4086,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,Z1958,Z3452⟩,⟨Z277,Z1192,Z2166,Z3739⟩,⟨Z459,Z1406,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1730 98),(R u59 Z2916 59),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4108,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,Z2019,Z3506⟩,⟨Z318,Z1222,(R u107 Z2250 107),Z3823⟩,⟨(R u107 Z547 107),Z1438,(R (R Z2646 u119 119) u123 123),(R Z3945 u93 93)⟩,⟨(R u80 Z813 80),(R u107 Z1789 107),(R u63 (R u59 Z3036 59) 63),Z4030⟩⟩,⟨⟨⟨Z159,(R Z4138 u121 121),Z159,Z159⟩,(R u82 Z1108 82),Z2047,Z3613⟩,⟨Z344,Z1288,(R (R Z2297 u47 47) u61 61),Z3868⟩,⟨(R Z588 u16 16),Z1513,Z2699,Z3966⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R Z3198 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4162 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1158,(R Z2088 u43 43),Z3647⟩,⟨Z395,(R u59 Z1345 59),Z2370,Z3906⟩,⟨Z631,(R u80 Z1644 80),(R u117 Z2789 117),(R Z3985 u93 93)⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z3351,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),Z3462⟩,⟨Z288,Z1199,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3759⟩,⟨(R Z484 u2 2),Z1418,(R u98 (R u82 Z2586 82) 98),(R Z3930 u109 109)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1737 98),Z2966,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4113 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1052,Z2026,Z3538⟩,⟨Z329,Z1226,(R u107 Z2255 107),Z3830⟩,⟨(R u107 Z554 107),Z1446,Z2666,Z3949⟩,⟨(R u80 Z817 80),Z1795,(R u59 Z3074 59),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4145,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2054,Z3617⟩,⟨Z348,(R u18 Z1306 18),Z2329,Z3878⟩,⟨(R u80 Z598 80),Z1525,(R u125 (R u117 Z2735 117) 125),(R Z3971 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z3317,(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4166 u121 121) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3670⟩,⟨(R u1 Z408 1),(R u59 Z1361 59),(R (R Z2380 u109 109) u126 126),Z3912⟩,⟨Z645,Z1659,(R (R Z2880 u55 55) u64 64),Z3989⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z3375,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R Z2006 u111 111),Z3467⟩,⟨Z300,Z1211,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3763⟩,⟨Z512,Z1425,(R u59 Z2603 59),Z3936⟩,⟨(R u80 Z805 80),(R u98 (R Z1745 u66 66) 98),Z3007,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4127 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2039,Z3560⟩,⟨Z333,Z1231,(R u107 Z2259 107),Z3850⟩,⟨(R u107 Z558 107),Z1500,Z2679,Z3957⟩,⟨(R u80 Z821 80),(R u34 Z1810 34),(R u59 Z3081 59),Z4038⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4149,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1126,Z2059,Z3632⟩,⟨(R Z375 u16 16),(R u82 Z1323 82),Z2333,Z3896⟩,⟨Z618,(R (R Z1551 u93 93) u126 126),(R (R u117 Z2749 117) u119 119),Z3977⟩,⟨(R u18 Z887 18),Z1854,Z3323,(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3688⟩,⟨Z429,(R (R Z1389 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3917 u126 126)⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),Z2898,Z3994⟩,⟨Z950,(R u98 Z1937 98),Z3399,(R Z4076 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4104 u109 109),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1009 82),Z2011,Z3493⟩,⟨Z309,Z1215,Z2240,Z3799⟩,⟨(R Z536 u43 43),Z1429,Z2630,Z3940⟩,⟨(R u80 Z809 80),(R Z1770 u43 43),(R u63 (R u59 Z3023 59) 63),Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4132 u109 109) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2043,Z3595⟩,⟨Z340,Z1259,Z2269,Z3857⟩,⟨Z575,Z1504,Z2690,Z3962⟩,⟨(R u80 Z825 80),(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),Z2063,Z3639⟩,⟨(R u80 Z384 80),(R u82 Z1332 82),Z2343,Z3901⟩,⟨Z622,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2776 u53 53),Z3981⟩,⟨(R u82 Z902 82),Z1882,Z3335,(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨(R Z270 u2 2),Z1187,(R u98 Z2154 98),Z3726⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R u80 Z2479 80),Z3921⟩,⟨(R Z695 u16 16),(R u34 Z1714 34),(R (R Z2909 u119 119) u128 128),Z4006⟩,⟨Z962,(R u98 Z1948 98),Z3424,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4090,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R (R Z1979 u47 47) u55 55),Z3456⟩,⟨Z281,Z1196,(R u107 Z2200 107),Z3741⟩,⟨Z460,Z1407,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1731 98),Z2922,Z4013⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2020,Z3521⟩,⟨Z319,Z1223,(R u107 Z2252 107),Z3826⟩,⟨(R u107 Z548 107),Z1439,Z2647,Z3946⟩,⟨(R u80 Z814 80),(R u107 Z1790 107),(R u59 (R Z3042 u43 43) 59),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4139,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1109 82),Z2051,Z3614⟩,⟨Z345,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3873⟩,⟨(R Z590 u16 16),Z1514,(R u125 (R u117 Z2731 117) 125),Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z3199 u61 61) u64 64),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1161,(R u107 Z2094 107),Z3651⟩,⟨(R u80 Z399 80),(R u59 Z1350 59),(R (R Z2376 u109 109) u126 126),(R Z3908 u109 109)⟩,⟨Z632,(R u80 Z1646 80),Z2795,(R Z3986 u93 93)⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3357,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z984 18),Z1988,Z3463⟩,⟨Z289,Z1200,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3760⟩,⟨Z491,Z1421,(R u98 (R u82 Z2587 82) 98),Z3932⟩,⟨(R u80 Z755 80),(R u98 Z1739 98),Z2977,Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1053 117),Z2028,Z3540⟩,⟨Z330,Z1227,(R u107 Z2256 107),Z3831⟩,⟨Z555,(R (R Z1470 u31 31) u61 61),Z2670,(R Z3951 u109 109)⟩,⟨(R u80 Z818 80),(R u34 Z1801 34),(R u59 Z3075 59),Z4035⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4146,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),Z2055,Z3618⟩,⟨Z349,(R u82 Z1316 82),Z2330,Z3879⟩,⟨(R u80 Z608 80),Z1538,(R u125 (R u117 Z2743 117) 125),Z3972⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z3318,(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4167 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),(R u34 Z2128 34),Z3680⟩,⟨(R u1 Z411 1),Z1370,Z2435,Z3914⟩,⟨Z646,(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),Z3991⟩,⟨Z917,(R u34 Z1924 34),Z3380,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3488⟩,⟨Z304,Z1212,Z2223,Z3764⟩,⟨Z513,Z1426,(R u59 Z2614 59),(R Z3937 u121 121)⟩,⟨(R u80 Z806 80),Z1746,(R (R Z3013 u121 121) u126 126),Z4021⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4129 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z2040,Z3582⟩,⟨Z334,Z1234,Z2261,Z3854⟩,⟨Z559,Z1501,Z2680,(R Z3958 u121 121)⟩,⟨(R u80 Z822 80),(R u34 Z1813 34),(R Z3097 u64 64),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4150,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1129,Z2060,Z3633⟩,⟨(R Z377 u16 16),(R u82 Z1325 82),Z2338,Z3897⟩,⟨Z619,Z1606,Z2753,(R Z3978 u121 121)⟩,⟨(R u18 Z890 18),Z1867,Z3325,(R Z4058 u93 93)⟩⟩,⟨⟨Z244,Z1182,(R u98 Z2148 98),Z3697⟩,⟨(R u65 Z437 65),(R (R Z1390 u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3918⟩,⟨Z677,(R u98 (R u65 Z1692 65) 98),Z2904,(R Z3997 u109 109)⟩,⟨Z952,(R u98 Z1942 98),Z3405,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4105,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1010 82),Z2013,Z3495⟩,⟨Z310,Z1216,Z2241,Z3800⟩,⟨(R u107 Z542 107),Z1430,(R (R Z2641 u119 119) u123 123),Z3942⟩,⟨(R u80 Z810 80),(R u107 Z1777 107),(R u63 (R u59 Z3025 59) 63),Z4026⟩⟩,⟨⟨⟨Z146,Z4134,Z146,Z146⟩,(R u18 Z1095 18),Z2044,Z3596⟩,⟨Z341,Z1264,Z2275,Z3860⟩,⟨Z585,Z1507,Z2691,Z3963⟩,⟨(R u80 Z826 80),(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4044⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4155 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),Z2064,Z3641⟩,⟨Z386,(R u82 Z1334 82),Z2344,(R Z3902 u93 93)⟩,⟨Z625,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2778 u53 53),Z3982⟩,⟨(R u82 Z903 82),(R u117 Z1894 117),Z3337,(R Z4063 u93 93)⟩⟩,⟨⟨(R Z272 u2 2),Z1188,(R u98 Z2157 98),Z3729⟩,⟨(R u65 Z449 65),Z1394,(R (R Z2482 u111 111) u128 128),Z3922⟩,⟨Z722,(R u34 Z1719 34),(R (R Z2910 u119 119) u128 128),Z4009⟩,⟨Z963,(R u98 Z1949 98),Z3427,(R Z4083 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
