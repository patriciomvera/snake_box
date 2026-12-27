import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2522499 : Store4 := (node (node (node (node (node (lf 155655) (lf 96218878664843) (lf 118761685926038) (lf 3162439)) (node (lf 113809185431691) (lf 12416622771) (lf 9298167940976811278492) (lf 119856968712216)) (node (lf 10268893319) (lf 1035945575462789254) (lf 132507057873069) (lf 128657491050586)) (node (lf 88521357615255) (lf 114912858316945) (lf 1121530463204868280) (lf 88521357615255))) (node (node (lf 13356032135) (lf 15906218155) (lf 123709622509721) (lf 3408225)) (node (lf 7600842263877932630150) (lf 101167016493206) (lf 194621209362531) (lf 102265185058846)) (node (lf 119309428072601) (lf 58829979639883) (lf 132507057856689) (lf 138554169589866)) (node (lf 53328528777233) (lf 8855378520966094717072) (lf 1711436585662906428) (lf 53328528777233))) (node (node (lf 1812045835) (lf 96768768688270) (lf 1558296054712647706) (lf 3285391)) (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 127558852591782) (lf 126456320278586)) (node (lf 87421711769739) (lf 14832771277) (lf 16309313747) (lf 87421711769739)) (node (lf 1482921) (lf 1089988771796639890) (lf 3375385) (lf 1482921))) (node (node (lf 95118293049483) (lf 1080961229026328720) (lf 68725987057693) (lf 3383707)) (node (lf 15944596496403) (lf 1745097) (lf 1925227) (lf 123159127523406)) (node (lf 85837127663781805736280084) (lf 936862535504150670) (lf 1135041812513849524) (lf 85837127663781805736280084)) (node (lf 3288670247) (lf 16443416725) (lf 3408175) (lf 3288670247)))) (node (node (node (lf 1204363) (lf 129205167055019) (lf 1777753) (lf 3457359)) (node (lf 96217938927759) (lf 12685090997) (lf 1585320401323098144) (lf 138548666662936)) (node (lf 118208171532435) (lf 7047159881) (lf 139104396091597) (lf 126458870415456)) (node (lf 87971601793166) (lf 132506252353743) (lf 2072795) (lf 87971601793166))) (node (node (lf 40133852274697) (lf 15906349229) (lf 136904298930389) (lf 3539297)) (node (lf 82209907429036952849072136) (lf 12416622745) (lf 16242262243) (lf 119857371365406)) (node (lf 7969822186296669536392) (lf 129207314800843) (lf 132506990543024) (lf 7969822186296669536392)) (node (lf 123705863954589) (lf 120410953392339) (lf 3162371) (lf 123705863954589))) (node (node (lf 11476770955) (lf 62125695688749) (lf 14832853195) (lf 3482023)) (node (lf 5570224147) (lf 846779546229620890) (lf 13282196222757367775272) (lf 1687630)) (node (lf 120407060603027) (lf 14832738445) (lf 1099011914909499570) (lf 120407060603027)) (node (lf 56628003282983) (lf 5973385299) (lf 3408159) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 12550840499) (lf 123709890977949) (lf 1179664)) (node (lf 117108525703317) (lf 12027736550504451858438) (lf 1630361895557480490) (lf 133054732320846)) (node (lf 121506572181645) (lf 1712209) (lf 991319) (lf 121506572181645)) (node (lf 15637749927) (lf 5973401671) (lf 3162419) (lf 15637749927)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 53332287332377) (lf 3359063)) (node (lf 113810124955787) (lf 16443220149) (lf 123709890961569) (lf 113260167282716)) (node (lf 14429708439) (lf 13490512009) (lf 1135039063399415980) (lf 138553498501216)) (node (lf 18144022470681) (lf 123709085556881) (lf 1990843) (lf 18144022470681))) (node (node (lf 92919001325703) (lf 1360113478899417126) (lf 123709622395033) (lf 3359083)) (node (lf 114908697043081) (lf 16711622809) (lf 6913024071) (lf 131951999451166)) (node (lf 32437673631771) (lf 1053962173398212746) (lf 7852679219) (lf 32437673631771)) (node (lf 123705863938201) (lf 120410819158163) (lf 3350935) (lf 123705863938201))) (node (node (lf 13624270987) (lf 132503030849709) (lf 990912328639266970) (lf 3309941)) (node (lf 12013707411) (lf 68723570860061) (lf 136904835915977) (lf 1884262)) (node (lf 120407194820755) (lf 1504246261309063238) (lf 139104933028083) (lf 120407194820755)) (node (lf 127005338443943) (lf 14832804051) (lf 3178789) (lf 127005338443943))) (node (node (lf 43432789811215) (lf 12550824083) (lf 123709890928797) (lf 123154966773776)) (node (lf 17044108140563) (lf 127008023060679) (lf 1941613) (lf 126458199326806)) (node (lf 8117414157133615939724) (lf 62128917192783) (lf 2039929) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 5839052823) (lf 3473723) (lf 12416524425)))) (node (node (node (lf 11208351879) (lf 7315234829) (lf 136903762043093) (lf 3490139)) (node (lf 113811198697607) (lf 12416508055) (lf 123709823778976) (lf 126454307012636)) (node (lf 84628054252200188107210760) (lf 15638143177) (lf 1657386792527921232) (lf 136354877866086)) (node (lf 53328528793625) (lf 132505178546321) (lf 1135040162709586106) (lf 53328528793625))) (node (node (lf 756688309946753158) (lf 97318524510351) (lf 8265118743802991411352) (lf 3539307)) (node (lf 6493974569610265067656) (lf 1531963) (lf 127008828350631) (lf 1523770)) (node (lf 32437673615379) (lf 14027432139) (lf 16443662563) (lf 32437673615379)) (node (lf 1008894837821472912) (lf 133605092909203) (lf 3383707) (lf 1008894837821472912))) (node (node (lf 7453250302387237781643) (lf 132503030833297) (lf 68725718605853) (lf 3375485)) (node (lf 12013756563) (lf 139100905906333) (lf 136904835670185) (lf 2031736)) (node (lf 8043618172539944263826) (lf 114912858300615) (lf 139104933028053) (lf 8043618172539944263826)) (node (lf 15503581351) (lf 16443449557) (lf 3326245) (lf 15503581351))) (node (node (lf 43432789794823) (lf 1482805) (lf 139103053717661) (lf 138548129792016)) (node (lf 10268893331) (lf 127007486173319) (lf 13429734148749316948012) (lf 136353804124246)) (node (lf 1288047087694594070) (lf 62128917192777) (lf 136904835801273) (lf 1288047087694594070)) (node (lf 1400875) (lf 119311441649815) (lf 3178821) (lf 1400875))))) (node (node (node (node (lf 141838208024582) (lf 129204361732267) (lf 972895731106496662) (lf 3342663)) (node (lf 87420906365063) (lf 12685058227) (lf 9298154428528259072156) (lf 123155503644696)) (node (lf 118207768879239) (lf 5436416071) (lf 139104127639757) (lf 131956025983066)) (node (lf 88521357615247) (lf 123709085573321) (lf 136904768684216) (lf 88521357615247))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 136903762043081) (lf 3473761)) (node (lf 7600842271574514024582) (lf 12349390998) (lf 133606435250403) (lf 1294366)) (node (lf 6789122479188201341064) (lf 120410416455883) (lf 132506789224625) (lf 133057014022256)) (node (lf 53328528744465) (lf 8855446076609772716176) (lf 1711436585126035516) (lf 53328528744465))) (node (node (lf 5033385995) (lf 96768768655502) (lf 1558296054712582170) (lf 3375473)) (node (lf 1204243) (lf 12685107379) (lf 127008761233574) (lf 128655343566906)) (node (lf 102815008792731) (lf 15906513101) (lf 16309313715) (lf 102815008792731)) (node (lf 1482925) (lf 1089990970819895442) (lf 3375389) (lf 1482925))) (node (node (lf 112710479093899) (lf 1080961229026295952) (lf 123709890978005) (lf 83572547584016)) (node (lf 86321931657363) (lf 1745101) (lf 1630362445917470794) (lf 126457662455886)) (node (lf 85837127663781805736280076) (lf 114363102478478) (lf 1135043461982617780) (lf 85837127663781805736280076)) (node (lf 7046832169) (lf 9003002018649834406036) (lf 3457327) (lf 7046832169)))) (node (node (node (lf 9799024774) (lf 129204361715851) (lf 66526963769431) (lf 3490127)) (node (lf 113810124972175) (lf 12416622741) (lf 1585320401323032608) (lf 86871887822876)) (node (lf 14429642899) (lf 14027399367) (lf 139104396091565) (lf 131956428636256)) (node (lf 87971601760398) (lf 123709085573265) (lf 2072763) (lf 87971601760398))) (node (node (lf 40134926082057) (lf 15906218125) (lf 123709622493337) (lf 3260771)) (node (lf 88520417992841) (lf 16711622837) (lf 1892455) (lf 123155906297886)) (node (lf 7969822190145161576584) (lf 120410416439435) (lf 132506722107568) (lf 7969822190145161576584)) (node (lf 123705863954585) (lf 133605092925651) (lf 3187075) (lf 123705863954585))) (node (node (lf 13624254603) (lf 62125695688745) (lf 14698569931) (lf 3506545)) (node (lf 5570453523) (lf 1548349) (lf 136905372803303) (lf 1753174)) (node (lf 102814874558603) (lf 15906480269) (lf 2007157) (lf 102814874558603)) (node (lf 56628003266567) (lf 7852466261) (lf 3473695) (lf 56628003266567))) (node (node (lf 1171471) (lf 12148170899) (lf 121510733455517) (lf 113259361976336)) (node (lf 954862087250813074) (lf 118211393167559) (lf 15906726091) (lf 138552290541646)) (node (lf 6936696433977169445004) (lf 53331750412365) (lf 942183) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 5973401623) (lf 3277107) (lf 12416589993)))) (node (node (node (lf 10134560903) (lf 7315234859) (lf 53332287234073) (lf 3359067)) (node (lf 113811198697611) (lf 16443154581) (lf 123709890896033) (lf 117658213859356)) (node (lf 14429642887) (lf 14564335817) (lf 1135037413930401964) (lf 128658296356966)) (node (lf 18144022470673) (lf 132505178579089) (lf 1925339) (lf 18144022470673))) (node (node (lf 110511187370119) (lf 1360113478899417102) (lf 136904298930329) (lf 3391851)) (node (lf 114910844559501) (lf 136901614280857) (lf 6912794663) (lf 136350046027806)) (node (lf 50029859676187) (lf 1679437) (lf 64329148424243) (lf 50029859676187)) (node (lf 123705863938193) (lf 133604958691475) (lf 3482023) (lf 123705863938193))) (node (node (lf 11476885643) (lf 97318524493969) (lf 1810525) (lf 3252619)) (node (lf 10403111059) (lf 103916399665309) (lf 136904835915945) (lf 1917034)) (node (lf 102815008776331) (lf 1504246261309063182) (lf 136905641320661) (lf 102815008776331)) (node (lf 11342766215) (lf 16443416787) (lf 3195173) (lf 11342766215))) (node (node (lf 43433863553039) (lf 16308986035) (lf 139103322218701) (lf 126453501706256)) (node (lf 17044108140551) (lf 118210990497927) (lf 68727060930667) (lf 128657222615126)) (node (lf 8117414155484147122316) (lf 53331750412305) (lf 66528306077785) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 12617969311018801217558) (lf 3506491) (lf 15637881001)))) (node (node (node (lf 13355835527) (lf 11879686315) (lf 119311441764505) (lf 3539291)) (node (lf 113811198828687) (lf 12013854871) (lf 123709555343520) (lf 128653330300956)) (node (lf 119307817394325) (lf 8560262142083443769480) (lf 1657386792527921200) (lf 138553901154406)) (node (lf 53328528793617) (lf 132506252353681) (lf 2072701) (lf 53328528793617))) (node (node (lf 900812294115631238) (lf 97318524477583) (lf 9150593986187708924056) (lf 3244397)) (node (lf 7674566190327676371080) (lf 33539064422427) (lf 127558852821190) (lf 113262180548666)) (node (lf 32437673615371) (lf 14832738507) (lf 16443662547) (lf 32437673615371)) (node (lf 1008894837687255184) (lf 133605361344659) (lf 3178765) (lf 1008894837687255184))) (node (node (lf 9887797121271134789642) (lf 132503030800529) (lf 68725987057749) (lf 3391869)) (node (lf 14161240211) (lf 1135011022429913260) (lf 1080992019110232232) (lf 2064508)) (node (lf 8043618172539944263818) (lf 114912858267791) (lf 139104933028021) (lf 8043618172539944263818)) (node (lf 127005338427527) (lf 14564368533) (lf 3211559) (lf 127005338427527))) (node (node (lf 43433863667727) (lf 4094074931) (lf 139103053652125) (lf 85772107743256)) (node (lf 118207768879251) (lf 127008023044231) (lf 13429788191944845393964) (lf 138552827412566)) (node (lf 1288047087694594062) (lf 62128917192721) (lf 136905574121688) (lf 1288047087694594062)) (node (lf 32438747504683) (lf 118211661586583) (lf 3227973) (lf 32438747504683))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 118761685827734) (lf 3359055)) (node (lf 96216999387271) (lf 12148170901) (lf 1843297) (lf 128653061865496)) (node (lf 14429659287) (lf 7047028807) (lf 139104127639725) (lf 136354072559706)) (node (lf 88521357582479) (lf 132505178595529) (lf 2072819) (lf 88521357582479))) (node (node (lf 13745036271623) (lf 11879686285) (lf 119311441666201) (lf 3490145)) (node (lf 1187857) (lf 11946737814) (lf 15705358563) (lf 113260301500446)) (node (lf 7969714099905612644488) (lf 129206509478091) (lf 132506990739664) (lf 138554572243056)) (node (lf 88521357631641) (lf 1728595) (lf 16980549853) (lf 88521357631641))) (node (node (lf 9597722763) (lf 96218677297294) (lf 1558295504352788506) (lf 3408241)) (node (lf 1812127763) (lf 12550824107) (lf 1908841) (lf 136351925076026)) (node (lf 120407194837147) (lf 14027432077) (lf 16309182643) (lf 120407194837147)) (node (lf 12081004712) (lf 1089990970954113170) (lf 3391773) (lf 12081004712))) (node (node (lf 95118293082253) (lf 1080961228892078224) (lf 123709890977997) (lf 85771570872336)) (node (lf 117108257235091) (lf 14228750536) (lf 1630362445917470762) (lf 128656685744206)) (node (lf 121506840682651) (lf 114363102445710) (lf 991347) (lf 121506840682651)) (node (lf 11879653543) (lf 1761367) (lf 3506479) (lf 11879653543)))) (node (node (node (lf 2617434119) (lf 1053937981860438154) (lf 53332287348761) (lf 3539279)) (node (lf 113811198713999) (lf 16443187381) (lf 1585320401054597152) (lf 102265050841116)) (node (lf 10671546503) (lf 14564270279) (lf 132507057627309) (lf 133055940280416)) (node (lf 87421510402190) (lf 132505178595473) (lf 1990891) (lf 87421510402190))) (node (node (lf 84122371432583) (lf 8707709976289488486540) (lf 136903762026649) (lf 3178857)) (node (lf 97317584773263) (lf 12416524441) (lf 7047274567) (lf 126454441230366)) (node (lf 7969822190145161560200) (lf 129206509461643) (lf 1990771) (lf 7969822190145161560200)) (node (lf 123705863954577) (lf 118211795902611) (lf 3293443) (lf 123705863954577))) (node (node (lf 10403045515) (lf 62125695688721) (lf 14698569883) (lf 3539313)) (node (lf 10134659219) (lf 68723570860085) (lf 132506789404873) (lf 1785946)) (node (lf 120407060603019) (lf 8707854109071898132620) (lf 68727329415221) (lf 120407060603019)) (node (lf 1324114368224616454) (lf 7852433429) (lf 3490079) (lf 1324114368224616454))) (node (node (lf 43431850270727) (lf 16308936883) (lf 121510733389981) (lf 117657408552976)) (node (lf 954862087519248530) (lf 127007486189767) (lf 15772246187) (lf 119861129461846)) (node (lf 8117288054694580748428) (lf 53331750412361) (lf 942167) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 5839151175) (lf 3359035) (lf 11879653513)))) (node (node (node (lf 13355786375) (lf 4094042157) (lf 66526963769369) (lf 3391835)) (node (lf 96217938911367) (lf 12416606375) (lf 123709823844560) (lf 119857237147676)) (node (lf 7895918115861830975622) (lf 15638077641) (lf 1135039063399170220) (lf 131956831289446)) (node (lf 53328528793629) (lf 132506252353737) (lf 1925307) (lf 53328528793629))) (node (node (lf 92919001391241) (lf 1360113478899384334) (lf 136903761928345) (lf 3457387)) (node (lf 114910844559497) (lf 136901614182553) (lf 128108608643271) (lf 138549069316126)) (node (lf 50029725442067) (lf 7315628109) (lf 7718330451) (lf 50029725442067)) (node (lf 123705863905425) (lf 133605361377491) (lf 3514795) (lf 123705863905425))) (node (node (lf 13624369291) (lf 132503030849705) (lf 68725987057755) (lf 3187075)) (node (lf 12013723795) (lf 103916399599773) (lf 136905372803273) (lf 1966192)) (node (lf 120407194820747) (lf 1504246261309030414) (lf 136905641320629) (lf 120407194820747)) (node (lf 15503532199) (lf 14295916693) (lf 3260709) (lf 15503532199))) (node (node (lf 25840603750411) (lf 16308920467) (lf 123709890863261) (lf 131951059927056)) (node (lf 47830836387863) (lf 127008023109831) (lf 68727060930637) (lf 131955757547606)) (node (lf 8117414157133615890572) (lf 62127843434513) (lf 136905641238713) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 119311441748167) (lf 3522875) (lf 15637749897)))) (node (node (node (lf 11208417415) (lf 12684992683) (lf 123709622509769) (lf 3318163)) (node (lf 6420178585566483398790) (lf 12349489318) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 119307280490633) (lf 1663051) (lf 1657386792527724592) (lf 131957099724906)) (node (lf 18143888220177) (lf 8855446076609906966728) (lf 1711436585663037532) (lf 18143888220177))) (node (node (lf 900812294652502150) (lf 96218744414351) (lf 1794139) (lf 3260781)) (node (lf 7674638256168252850316) (lf 1414163272303001626) (lf 127558852821158) (lf 119859250413626)) (node (lf 50031738740763) (lf 15906480331) (lf 134706483716275) (lf 50031738740763)) (node (lf 160532187676712) (lf 1089990970954121427) (lf 3375377) (lf 160532187676712))) (node (node (lf 86321394720907) (lf 797232803100295312) (lf 53332555767837) (lf 3416479)) (node (lf 14161436819) (lf 178126521466952) (lf 1117020816129196200) (lf 117661569302606)) (node (lf 8043618171440365453450) (lf 113813078204559) (lf 136905641074869) (lf 8043618171440365453450)) (node (lf 15503515783) (lf 16443482325) (lf 3326251) (lf 15503515783))) (node (node (lf 87420906365067) (lf 7852236853) (lf 9298167940976811344076) (lf 86871619387416)) (node (lf 10671562903) (lf 963883583378350214) (lf 139104396091627) (lf 123159932829786)) (node (lf 1288047087694561294) (lf 123709085573325) (lf 136905574121656) (lf 1288047087694561294)) (node (lf 58827831894059) (lf 118761685926086) (lf 3293509) (lf 58827831894059))))) (node (node (node (node (lf 1204359) (lf 102816082649227) (lf 118211594469526) (lf 3408207)) (node (lf 113809185431687) (lf 16443154611) (lf 1585320401323098192) (lf 136349643374616)) (node (lf 10671546515) (lf 5973352521) (lf 130307900154029) (lf 138553095848026)) (node (lf 87971601793174) (lf 114912858284177) (lf 2072811) (lf 87971601793174))) (node (node (lf 22541666230281) (lf 15906250925) (lf 136903762043033) (lf 3514795)) (node (lf 82209907429036952849072140) (lf 1515577) (lf 16242229475) (lf 117658348077086)) (node (lf 7969822190145161576596) (lf 113813212455051) (lf 132506990739632) (lf 136355683172466)) (node (lf 88521357631633) (lf 12470512451469814947858) (lf 1139544861982818492) (lf 88521357631633))) (node (node (lf 10403029131) (lf 1450033) (lf 14832853203) (lf 3457393)) (node (lf 3422740499) (lf 12550824091) (lf 62129454243913) (lf 138550948364346)) (node (lf 102814874558611) (lf 15906611405) (lf 133605898215603) (lf 102814874558611)) (node (lf 1368103) (lf 1744981) (lf 3359007) (lf 1368103))) (node (node (lf 112710479126669) (lf 1378164161628233746) (lf 139103322218715) (lf 86871082516496)) (node (lf 99516339658901) (lf 1630279) (lf 1630362445917274154) (lf 131955220676686)) (node (lf 121506572230805) (lf 113813011087502) (lf 991335) (lf 121506572230805)) (node (lf 12416524455) (lf 5973401683) (lf 3522863) (lf 12416524455)))) (node (node (node (lf 4764917767) (lf 1053944578930204810) (lf 66526426882073) (lf 3162451)) (node (lf 96217938911371) (lf 12685058197) (lf 123709890961617) (lf 1277980)) (node (lf 118208171532423) (lf 15638012103) (lf 1135039063399416012) (lf 136354475212896)) (node (lf 1318945) (lf 132506252353741) (lf 1990875) (lf 1318945))) (node (node (lf 110510650499207) (lf 1433647) (lf 136904298930377) (lf 3342697)) (node (lf 97316510998665) (lf 16711622825) (lf 7047274535) (lf 128653464518686)) (node (lf 1269787) (lf 1053962173263995018) (lf 7852679251) (lf 1269787)) (node (lf 88521223381137) (lf 133605361361107) (lf 3326211) (lf 88521223381137))) (node (node (lf 11476787339) (lf 97318524526737) (lf 14698504347) (lf 3277173)) (node (lf 10403094675) (lf 68723570860077) (lf 132506789404841) (lf 1835104)) (node (lf 102815008776339) (lf 1695823) (lf 13724918087124272185396) (lf 102815008776339)) (node (lf 11745435815) (lf 14564368595) (lf 3522847) (lf 11745435815))) (node (node (lf 25840603766799) (lf 102816485367955) (lf 139103322218709) (lf 119856431841296)) (node (lf 1237015) (lf 113812943986823) (lf 1062978719843958954) (lf 123159664394326)) (node (lf 8117414157133615939732) (lf 62127843434569) (lf 843863) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 5839151127) (lf 3391803) (lf 15637815465)))) (node (node (node (lf 10134610055) (lf 7315365933) (lf 123709622509781) (lf 3473755)) (node (lf 113810124955783) (lf 12416606359) (lf 123709823844512) (lf 123155772080156)) (node (lf 1253401) (lf 14027399305) (lf 1974385) (lf 133056342933606)) (node (lf 18144022437905) (lf 123709085524113) (lf 1794235) (lf 18144022437905))) (node (node (lf 110511187435657) (lf 1360112928808026126) (lf 9150593986187843240136) (lf 3506539)) (node (lf 114910844690577) (lf 1116994424494424216) (lf 128108608413863) (lf 1425454)) (node (lf 50031738724379) (lf 7315496973) (lf 7718199347) (lf 50031738724379)) (node (lf 725166411895472272) (lf 120410953375891) (lf 3547567) (lf 725166411895472272))) (node (node (lf 13624500363) (lf 132503030849681) (lf 53332555816989) (lf 3219847)) (node (lf 14161207443) (lf 139100905971869) (lf 136905372803241) (lf 1982578)) (node (lf 120409073901723) (lf 1504245711217672206) (lf 134706483601589) (lf 120409073901723)) (node (lf 11745419399) (lf 14832836821) (lf 3309861) (lf 11745419399))) (node (node (lf 25840603750407) (lf 1089973376486105234) (lf 139103322218653) (lf 136349106503696)) (node (lf 87421443301523) (lf 118211393151111) (lf 68727060930605) (lf 133055269191766)) (node (lf 1302559) (lf 53331750395921) (lf 136905641107641) (lf 1302559)) (node (lf 8560118009301034123400) (lf 119311441748119) (lf 3350935) (lf 8560118009301034123400)))) (node (node (node (lf 13355901063) (lf 11611234445) (lf 136904298930391) (lf 3375457)) (node (lf 7600770206283894702214) (lf 12349489302) (lf 1859683) (lf 138548935098396)) (node (lf 101715631349897) (lf 58829979623499) (lf 1657386792259289136) (lf 133056611369066)) (node (lf 53328528777241) (lf 8265082710607389065360) (lf 1711436585663037500) (lf 53328528777241))) (node (node (lf 1138699) (lf 96768768688294) (lf 1558296054712647754) (lf 3309933)) (node (lf 7674638256168252850312) (lf 1414163272302936090) (lf 1044962122311188646) (lf 123157785346106)) (node (lf 87421711769747) (lf 13758980237) (lf 134706483585203) (lf 87421711769747)) (node (lf 1417385) (lf 981902380739747986) (lf 3457297) (lf 1417385))) (node (node (lf 112709673787531) (lf 1080961229026328744) (lf 68725987057741) (lf 3473789)) (node (lf 7748434236364146507923) (lf 1679561) (lf 1117024664621220008) (lf 119860592590926)) (node (lf 8043618172539877081226) (lf 114363102478534) (lf 1117027414004367540) (lf 8043618172539877081226)) (node (lf 1035923583082487942) (lf 14832803989) (lf 3359023) (lf 1035923583082487942))) (node (node (lf 96216999387275) (lf 7852171285) (lf 9298167940976811344028) (lf 1245208)) (node (lf 118208171548823) (lf 1035941177416278150) (lf 132507057873101) (lf 126458467762266)) (node (lf 1288046537603203086) (lf 132505178595533) (lf 136905573990584) (lf 1288046537603203086)) (node (lf 10994736881380184383498) (lf 972895731106496662) (lf 3342661) (lf 10994736881380184383498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ca6334824d0d6d 0xd8a395c31305c9 0x1be2396c3670616 0x19842e3472f8ade) (w 0x1cce09e81788e63 0xb9239ac4a30975 0x19842ef4737884a 0x1ce6398861e8bbf)) (q (w 0x19842f6473b82fa 0x1cf60f3829e8bdb 0xd9239fc1e909bd 0xce43954741802e) (w 0x190a3a2c3650e87 0xe1c17247478cc2 0xc9c17247498702 0x173e2db85ce8e97))) (q (q (w 0x13ec2fd86530c75 0x82412244fb85ba 0x17ee2ef86428413 0x18ee2f186490b95) (w 0x194e36085670d89 0x1b42362c5690db1 0x40c202474d8ace 0x159c2b486f08e9f)) (q (w 0x1d4439787188ea3 0x1d4609e817a8e5f 0x8ca3a2c74506cd 0x19542f4475383fa) (w 0x17a60de82670ba2 0x13723aac1110319 0x158a3abc30f096e 0xd0c2934563851a)))) (q (q (q (w 0xc4c20247598a56 0xdfc172475b8616 0x5ea3aec30b05fe 0x13f4292475f8c76) (w 0x16cc2f182348ec3 0x1d0a3b1c17d0b96 0x76425e4743879e 0x1adc36884cb0ecb)) (q (w 0x160a3b3c6d90daa 0x19743104769884e 0xe2424d476b8cb6 0x1dbe07f818a8edb) (w 0x61a3b8c0ff030d 0x26c0c4477381fa 0x1dde2dc86588eeb 0x18923bcc2ad0245))) (q (q (w 0x1924304477b8c4e 0x16e430283548c13 0xe5424d45b98c3e 0x1dfe313860a8efb) (w 0x8d41aa87818bca 0x171e3bb85c68f07 0x184a3bbc7390915 0x1e1630f86138cc2)) (q (w 0x17ba2f9c5b50be5 0x17cc30c47878cba 0x1e2630986588be7 0x11cc237838305c9) (w 0xd7a3c5c4970936 0x11bc172478d85ea 0x15b4353478f88e6 0x1cde20d87368f23))))) (q (q (q (q (w 0x5623c9c5b30bc5 0xb920acc15b0012 0x1984308415b86fa 0x179e2db85e68c23) (w 0x187a3cac1d90549 0x197432d47978c22 0x17362da85cc8cb7 0xa7a3ccc4270afd)) (q (w 0x2440c4479b8562 0x17623cfc1530f3b 0x6222d8c1bd0b62 0x3dc0c345d9811e) (w 0x1e861db840081ef 0x2a3d1c0910015 0x6323d2c153029e 0x1e8c36447a7811e))) (q (q (w 0x1ea604d818c8f47 0x1eae36c85650dad 0x1b2c3d6c56d0dad 0x1bbc2b6870c8f5f) (w 0x1ec633086048ddf 0x197430a47b38c3e 0x15462a8857a8f6b 0x172a3dbc3550d49)) (q (w 0x1eee1aa87b98c12 0x5f43db47bd82fa 0x16cc2da85cb0c16 0x2722dac5e30bca) (w 0x178e1b2835f00a2 0xcec232815900b1 0x1ede0ec84c08c17 0x15c3dfc1d90489)))) (q (q (q (w 0x24c1b283630602 0xf7c0b380ec8f83 0xa140764167819e 0x1a5c09986fc850b) (w 0x11ec16c817287bf 0x1f161d684008f87 0x15ac37b47c78836 0xc6429547c98ade)) (q (w 0x16cc32347cb8626 0x1c4422c86fc8b67 0xd0c28a46478d2e 0xb8417183a28e23) (w 0x198633086308f9b 0x1f3e16881fd057d 0xd9c3e8c339065d 0x1d1c31847d386ca))) (q (q (w 0x1f560d281868c63 0x7ac12e47d781fe 0x1f6e0f9831a8fb3 0x16a23eec1090015) (w 0x6f400185d10caa 0x1f7e0fe82368ba3 0xa3f0c1510015 0xc022d4c5ab0b52)) (q (w 0x196c32245ab8616 0x1f8e00f83648c8b 0x16ae1b385ab06c5 0x17823f2c21b041d) (w 0x17be2f787e78cba 0x17d23f4c38505c9 0x17b432c45b78b6e 0x1fae04b818a8beb)))))) (q (q (q (q (q (w 0x1812194c32906cd 0xf642af46058e8e 0x18d632486348e8f 0x88c12045f18be2) (w 0x79412047ed843a 0x1fc60fe84e68fdf 0x17c627385f1057d 0x8ca3f9c65d0c65)) (q (w 0x1f9c31945fb8bf6 0x17e432a860e8c67 0x183e1c484948bf3 0x168a3f3c0970015) (w 0x105c17247f589e6 0x1fde203840105d6 0x101c200830d05fd 0x107417584048ff3))) (q (q (w 0x1ff6279851c8ff7 0xd9a39ec73d03bd 0x119417247ff85ea 0x200e168868e9003) (w 0x201600e8021080d 0xd7a403c3d705c9 0x25c3d1480985d6 0x1d0c20247a38d92)) (q (w 0x14a40f784dc8e87 0x1074172480b8a4a 0xbdc203480d882e 0x204606d815c901f) (w 0xada409c42f05c9 0x7f435c42b7837e 0x205e1e882e4902b 0x15ec2c1828d0ac1)))) (q (q (q (w 0x118e23188009033 0x98613181bf04c1 0x98e262854b0af5 0x15ec2bf81f309b5) (w 0x7ac0f785829037 0x90c122820104ca 0x56e1c1815a903b 0xd7a40fc09b06cd)) (q (w 0x79c0ef48218712 0x209639e82a49047 0x209e20083d1092d 0x622414c39505c9) (w 0x9cc152482b80fa 0x126c1a08496905b 0x12641898496905f 0x1f40d681889063))) (q (q (w 0x20d618682fc9067 0x11fe23f82e30901 0xd9a240c37b0919 0x189c325483780aa) (w 0x20e61da84008c97 0x10023a7c7370e9d 0x122241dc407061a 0x9ac14f483d8e72)) (q (w 0x210632e85c8907f 0x210e18a830b0981 0xe82422c41f0801 0xb8424a84970366) (w 0xd1c289484785c6 0xfec1fc83e29093 0xd4c3d984869097 0x132c295484d86e2))))) (q (q (q (q (w 0x18564208614909f 0x210609e84430e66 0x2146218842b05c9 0x20a2409c4291025) (w 0x4cc2214829871e 0x89c42448538642 0x1232424c52b0a4a 0x215e0bd88558e72)) (q (w 0x19ea42cc13102f1 0x101a331c6630326 0x1154221467b85ea 0x1fbe3f7824490b7) (w 0x21761b280190bc5 0x217e02a804d06c5 0x218622087850911 0x1462312c64b0c49))) (q (q (w 0x5e21bcc4c706f2 0xdc428c44c790aa 0x75426784bc8c97 0x21960f281de90c7) (w 0x5e22ffc5ff05b9 0x7c20047398e72 0xda41af486787fa 0xd8c00d835e90d3)) (q (w 0x21b616882bc90d7 0xff2437c18f0931 0xc02438c86705fe 0x160a435c35f10d6) (w 0x107c40d4873855e 0x21de20f849490eb 0x125243cc7850915 0xa8a43dc3470686)))) (q (q (q (w 0x35c14f487d83d6 0x12f40f3858290ff 0x75425e488189a6 0x1672442c4d31107) (w 0xbf2443c5190c8a 0x222625d84bd0042 0x130a445c2f90985 0x15ea39fc4bb0e7e)) (q (w 0x187c245488d8996 0x224609e82c0911f 0x21aa449c02d0175 0x7a426d4895864a) (w 0x226609e8442912f 0xff420381050875 0x17f62fe82dc9137 0x122a44ec41f10e1))) (q (q (w 0x66c03883530f66 0x17e416e489f86e6 0x16e62dc848c85bb 0x18622fcc42d0afd) (w 0xbd41fe46198c4e 0x22862fa85a08c4f 0x5ea451c4cb0a49 0xb9c1aa48a580e2)) (q (w 0x1c43dd817a914f 0xa1606882848f77 0x1f0a3e3c0fb0f8d 0x11c4423406980d2) (w 0x182e23a860a8f87 0xa40ec08f1039 0x16bc00145ad8b5a 0x16be2e981bc8007))))))) (q (q (q (q (q (q (w 0x6f22e9c5d50379 0x19742e241bd8bae 0x16fe32485be8b8b 0x16ba2eac6550c01) (w 0x190431545af8cae 0x1806320863c8baf 0x16b22e9c6410ba5 0x18742fe45ad8c3a)) (q (w 0x17762fb85dc8bfb 0x1d5a001c5f70005 0xd2430545f783d2 0x187600287c08c17) (w 0x14aa303c7b50c0d 0x144c11381bf09ba 0x18ae09b886c89bb 0x209231ec3470a51))) (q (q (w 0x139a320c00701ae 0x18540bd42bb8576 0x1956191886a8c93 0xd5c32bc7b902f5) (w 0x1ac09781888cbb 0x1ee6028832e8eaf 0x144a3e0c36506be 0x144e292852b044e)) (q (w 0x110a423c6150889 0x116409b85a30f12 0x154c446486d85a2 0x434083800a9153) (w 0x22b622c88529157 0xefa457c5b30a39 0xa3c07548b181ae 0x61c0b68171019a)))) (q (q (q (w 0xe440d98498851f 0x195c1a948b388ea 0x22d6003815c8caf 0x22de13a8107053d) (w 0x212245cc10d0015 0x44c00548bb8996 0x101a45fc10b117b 0x10a445448c185f6)) (q (w 0x1e263c484409187 0x1682462c6150881 0x1e2616881370f12 0xd92463c60906ad) (w 0x232602880050602 0x233643588cb865e 0x168431585330881 0x233e07784048a67))) (q (q (w 0x18fa468c0190015 0x2a31fc4f90bfa 0x20c0c548d380a2 0x1dbe0d5876e91ab) (w 0x1f823c4c4590f11 0x196c2cf47e182aa 0x2366279851891af 0x14dc29788a10c55)) (q (w 0x132c444452f88b2 0x116409b85328a6f 0x4cc22c84408a67 0x190606e86409143) (w 0xe9a46dc01b080d 0x3fc20042dd85ba 0x11e423d82e4874f 0x11ee12c81c488f3))))) (q (q (q (q (w 0x10fc17383a507f9 0xff406b83c291bb 0x41420248df880a 0x238e19f80ba91c3) (w 0x18ba472c1131181 0xd40fb462f8b62 0x130c18784bc83ef 0x23a617d840491cf)) (q (w 0x1d82475c77702f1 0x37a3b0c3130632 0x36414f48ed81c6 0x23c6414849891df) (w 0x23ce4788417092d 0x23d6170830b11bd 0x23de17082f111bd 0x23e616f84cd0a25))) (q (q (w 0xb92462c8c502f1 0x23a2235c46d08d6 0x1dac2d148fb821e 0x1dae23082d10916) (w 0xa94151828104ed 0x23fe08681dd11fb 0x240617884230809 0xb92481c4d505c9)) (q (w 0x12ea482c4230832 0x44c474490789a2 0x12ec18688889213 0x10d421682e49217) (w 0x243e1ee8818921b 0x1caa488c4cb111a 0x2062395c3d70682 0x1492489c2e109aa)))) (q (q (q (w 0x7ac0e2491589fe 0x156c155857c922f 0xb8418a88189233 0x247608281b69237) (w 0xa9248fc4c50975 0x98c28c492184e2 0x196c31185b30b3a 0xaac2bf42638c42)) (q (w 0x2496026800a9247 0x21ca493c5590af5 0x7ac2c1492989a6 0x24ae27e84d70a4e) (w 0x972496c0350255 0xcec43b492f8436 0x17cc22049318672 0x136c0e085609267))) (q (q (w 0xb5c16c81c4926b 0xb6625b82a285af 0x248a48ac8291229 0xc4c47c49378aaa) (w 0x24e6158857e91f3 0x2e249dc37111b1 0xb44299493d80ca 0x22c0d381888a67)) (q (w 0x250617a84ba927f 0x250e1af830d10d5 0x10124a2c55d0afd 0x206a3a0c2f70e82) (w 0xd9a4a3c2e10ab2 0xf4c17249498102 0x253617a88e09297 0x21c4a7c0810015)))))) (q (q (q (q (q (w 0x135c26581de92a3 0x25562ac82e492a7 0xd924abc2b10b05 0xbd43c6874111a6) (w 0x256e312851c92b3 0xbd44ac80d70809 0x4f40bf49598c4e 0xb8417588de92bb)) (q (w 0x2586027836292bf 0x153a072c0e501bd 0x201a2fec5fd0ca2 0x173c39946518676) (w 0x9f41e585fc900f 0x258e196836284fb 0x25961dc810b0801 0x9f62d1827d0b39))) (q (q (w 0x1e344b3c33d0a49 0xd7a4b4c37f0996 0xdfc3f4496b864a 0xe1426a85128fd3) (w 0xe14404496d85ca 0x25be1dc84009013 0x14aa44ac2df1129 0x1ee41b2497183d6)) (q (w 0x13723dcc2f50f1a 0x259c28944dd867a 0x137626e880a92cf 0x16343e0830f0a25) (w 0x25ce1c282df0b1e 0x25d628c86250919 0xd76203835d08a1 0x1302445c1dd1115)))) (q (q (q (w 0xf0a4bbc1dd05f2 0x35c3134979879e 0x19ea4bdc2f5080a 0x1cfa4bec0db01a6) (w 0x160a4bfc4bb0632 0x241a15ac4d3056a 0xabc2be490785da 0xda4263498189a6)) (q (w 0x1204312851e898f 0x109c4a6498386f6 0x26160838186929b 0x1f024c3c5f3057d) (w 0x1d8616f830d0ec2 0x1e3a4c4c3dd05c9 0x262e24d8499085e 0x14923bfc77f0c6d))) (q (q (w 0x12ea4c6c2e5068e 0xdf4409498f8996 0x264e2c788189323 0x15f44cac3d90ac1) (w 0xdec4ad8480932f 0x266607e818a92b7 0x147a4cdc1370881 0x128c39f499d898a)) (q (w 0x268606b800a933f 0xbdc20249a3803a 0x1ec44538404934b 0x269e16885a2914f) (w 0xbdc20283cf0e89 0x4ec00149a9901e 0x11c417249ab8272 0x26be24a89ad88ea))))) (q (q (q (q (w 0x90a48fc49f123d 0x94412049b1810a 0x26d604983669367 0x20024dbc3cf077d) (w 0x1f94122480187ae 0x245440947e58486 0x74425e49b98852 0x22c61e788b09377)) (q (w 0x26f62448785087d 0x12623d9c7b306a5 0x33c0ba49bf8716 0x15cc2ce40cf82e2) (w 0x62c00d84048ae7 0x270e0e8823e9383 0x5ea4e2c1370f9d 0x68434549c78266))) (q (q (w 0x1f3c2fa87f49393 0x21c1b049cb85a2 0x71c11a436185ee 0x1cac0268450939b) (w 0x273e195835f06ce 0x206a487c90f0af5 0x101240cc819126a 0x17ea49ac3fd1346)) (q (w 0x10122fdc7fd03fa 0x35400549d192f2 0x207c3e8836493a7 0x207e02987e48fa3) (w 0x1fe23a1c74306c9 0x76415149d5876e 0x203c1e7840493af 0x18cc27349d985ee)))) (q (q (q (w 0x276e08481868c67 0xa7a4eec2f50985 0x77c0e081e704ee 0x7242e849df91fa) (w 0x11844e541c98396 0x1ffc3a1867a8397 0xbd426045d185ea 0xc6418784048e87)) (q (w 0x277c00c88fc9397 0x6400d84c293c3 0x279606e840093c7 0x279e1d683d70801) (w 0x274a4f4c8ab0319 0x27ae151829d021a 0xd924f6c4a90985 0x144e1c28513061e))) (q (q (w 0x56a4f7c4cb0979 0xc024f8c49b08e2 0xc3418049f3861e 0x4d4070816093eb) (w 0x4d626a852481c3 0x1b2c4fbc56f0da1 0x1cc03d866693f3 0x1a94037866a93f7)) (q (w 0xdd428f49fb93f6 0x25d61b8897493fb 0x1ece1b887b30919 0x1b3c351819b0cd1) (w 0x2806230848893ff 0x280e364807b0d45 0x2342502c0950315 0x2346120823f009a)))))))) (q (q (q (q (q (q (q (w 0xd4a453c8a70c3d 0x2540054a078c0a 0x239c17e4a09811e 0x282e25184c285fb) (w 0x8fa506c4a30979 0x912507c1eb03ce 0xf441df481f903e 0xce01981249423)) (q (w 0x1f92509c0d90549 0x1b9a50ac2450406 0x1a7a50bc37306f6 0x57250cc45508ae) (w 0x20a42954a1b876a 0x287e14082a4943b 0xd42510c7b106a5 0xc841a943518642))) (q (q (w 0x289609f89da9447 0x276a513c3b90ff1 0x2540c649db829e 0x231c30b4a29821e) (w 0xa92463c43f05ce 0x15e44a04a2b83ae 0xeb41724a2d92f6 0x28c625b857a945f)) (q (w 0x28ce03e80830015 0x101451ac01b0319 0x28e6050818c946f 0x1c1a51ac10f1469) (w 0x286650c869508c2 0x28ee24b882f0905 0x120e16f82e10905 0x1aba323ca190c8d)))) (q (q (q (w 0x76c12146af89e6 0x12a425e4a1993c6 0xb9251ec5950b22 0x90a51fc391072e) (w 0x129a520c017003a 0xe7a253c4ef0b1a 0xdc42454a4385c6 0x90c027820e948b)) (q (w 0x96412d81c4948f 0x292e01b81249493 0x24ca293c4cb0a4d 0x135c4394933826e) (w 0x25c626b897090e7 0x248a526c8290929 0xc8422149238ab6 0xe661cc82e4949f))) (q (q (w 0x294624b83dd1475 0xf0c46f800705fd 0x7cc18c84de94a7 0xc3439a4a558af2) (w 0x134417247358632 0x296602a815e94af 0x296e1c5808d06c5 0x21ac180833b0f81)) (q (w 0x24d6010893494bb 0x1a0a52fc31509bd 0x1c3a205c40b081e 0x102e2058687081a) (w 0x103e0838a131309 0x20bc24b83151311 0x37413b46838936 0x902343c2870a7e))))) (q (q (q (q (w 0x1c3e18a84db0a46 0x284e17082e30741 0xa1c14e4a61892a 0xff4187887094c7) (w 0x299e027823e94cb 0xa8c14e80d504ed 0x299e533824281ab 0x29a616f88510ef9)) (q (w 0x29ae0f781e90485 0x27ce4f9870f06c9 0x1cb2289c2df0a25 0x126a536c2df065e) (w 0x10744004a6f901a 0x22c61fb88b09003 0x28aa09ac3850269 0xc4c47a43858226))) (q (q (w 0x1d86189876091eb 0x195247fc00711fd 0x108c4af465585be 0x264e2c4899292bf) (w 0x1f42297c2d10a5d 0x1fbc4f947d18136 0x236e00b88da93e7 0x62a515c1d711f9)) (q (w 0x1445a401d803a 0x21b6190886c916b 0x2612538c2ff0809 0x9d41524a73827e) (w 0x29de5048a75820e 0x9d40e282010015 0x13cc2724a7984da 0x29f6536830094f7)))) (q (q (q (w 0x51436647d18fa2 0x67e0cf868e94ff 0x137a468c05311a1 0x2612473c4bd11ce) (w 0x622477c10711de 0xe8424a4a818282 0x2a0e17082e307a2 0x1322036c06d0151)) (q (w 0x75c005462f8c5e 0xa442be4a8593d6 0x19c41ba86e0950f 0x2a2e049800a9513) (w 0xa1c14f4a8d8132 0x9b425442878afa 0xbf617e84c2951f 0x2a46002832d0b55))) (q (q (w 0x1112549c1070319 0xc842744a958642 0x155e2ab854889d3 0x100254bc4550db5) (w 0x80c11f4a9987a6 0x2a76082829e9537 0x158254fc4751019 0xf7440c4aa187a6)) (q (w 0x17762ee85fe9547 0x1ff2079c0f30005 0x902322c7f50c8a 0x51c1644aa584ae) (w 0x98e1318a44954f 0x1ff2554c5950951 0x5c1514aab86ea 0xc4c2c14aad8032)))))) (q (q (q (q (q (w 0x9a42b04aaf862a 0x75c122456184e6 0x2ace00b89249563 0xa7255ac10b053d) (w 0xabc0e24ab783b2 0xfc40be4ab98556 0x2aee135829c87e3 0x1d4a55ec1310d29)) (q (w 0x17c2319c1fd0c66 0xc8437e45f183fa 0x4f455e46e18dc2 0x2af619088408dfb) (w 0x1a2a49ac0051269 0x1a3255fc137027a 0x1e041a94ac18266 0x1ec39d47818466))) (q (q (w 0x1ec1ab473b948a 0x158e1ec85629587 0x10cc2bf86830b05 0x2b1639486d48d07) (w 0x294624b85a514a1 0x110a15bc1c3056d 0x89c05e4443930e 0x114c0b8422b8456)) (q (w 0x4f4037817a930f 0x117c22d85fe958f 0x77408082a288b7 0x2b2e29680d49593) (w 0x29ae25e8a6b11cd 0x3da2b9c573090d 0xcd427d40f7827e 0x13ee22a848a866b)))) (q (q (q (w 0xbf2566c0930481 0x180c1744acf93c6 0x50441540038006 0x20ae19589a28c07) (w 0x16a2568c32b06c5 0x132c2be45a98276 0x2b56219857e95a7 0x2b5e1e4830705b9)) (q (w 0x195256cc8c31051 0xdec27d4adb86fa 0x2b7651f849a89f7 0x23aa428c37d10a1) (w 0x214a475c13d08aa 0x56c24a48538c2a 0x2b8622b899a95bf 0x125a15ec1310579))) (q (q (w 0x5d2571c8f10852 0x10ac51f4ae587b6 0xb92573c4970932 0x1f2e29487cb068e) (w 0x1df209cc1390b51 0x204c24d45a99026 0x11c423a815b0efb 0x126c23a881295d3)) (q (w 0x15643f44aeb8932 0x1dc03a85ac95db 0x1de27e852880eb 0x13f60d6839b0931) (w 0x125a2d6c3d70f95 0x18ec11947cb8f1e 0x2bc60d2877295df 0x1bde37b85650df1))))) (q (q (q (q (w 0x240a37cc3211131 0x1436294852b0a1a 0x14341c9c3930731 0x240e03280bc8733) (w 0xa745338a4113a5 0xd8a520c1d913ae 0x3e40054af38116 0x136c18c857e95eb)) (q (w 0x220a57bc9190ab6 0x10d42c1488383e6 0x4e221ac2b109a2 0xa2414e400d801a) (w 0x150c1524af98506 0x2bf603d875095f7 0x2bfe1c581b315d5 0x3523f8c3210fe1))) (q (q (w 0x204c24b4b01839e 0x2b9e0da8ae69607 0x2c16238882915d5 0x7f43a985ef057d) (w 0x115441e8ac68bdf 0x15a42b68726907b 0x2c1e17384c0958f 0x1ce2584c5690ced)) (q (w 0x1ce6430848907de 0x1ce41f383eb1189 0x1ec41f883548e73 0xfc6314861f0b9e) (w 0x12341f583e90f79 0x24c3f743e987e2 0x8a4111852687d7 0x1ef604c824487e3)))) (q (q (q (w 0x285c33583710ce9 0x19d626984c08cd7 0x14aa3f7c3dd0ac1 0x21861c684d704b6) (w 0x5f2462c24f0481 0x73c1214a1780f6 0x22bc2e54b0b84a6 0x1b240398668915f)) (q (w 0x2914312864a961b 0x2c3e190885a8c97 0x2c4633c84550cdd 0xe7a142c3e10509) (w 0x4cc3814b138682 0x214c4e34b158d3a 0x2c5e2e789c690a7 0x35239cc13d0e71))) (q (q (w 0x132c2c14b1983aa 0x2c26584866c9637 0x1bda481c2591205 0xa1409646f7958e) (w 0xa161c68902825b 0x2962481c06702d9 0x48a563c34d019e 0x3bc2634b1d81ce)) (q (w 0x2c7e22a8738898f 0x2a72496c2ad1259 0x2ea590c2a904da 0x15842bf4b2380ba) (w 0x2b1e5638170964b 0x2c9e25281dd0015 0x2ca615985550afd 0x1b9637284f30dcd))))))) (q (q (q (q (q (q (w 0x1f24378856d0e2d 0x1acc2b386ac8dcf 0x10b407481268de3 0x2cae2c286e68f93) (w 0x1b5a596c55515a5 0x2cc63688b2f8ad6 0x1a3a3a6c74d0db1 0x7f44484b33832a)) (q (w 0x2cd622b868e9123 0x1b2a59bc5091145 0x86c0e24b398ad2 0x2c5e58b861a9677) (w 0x271e22b8777138d 0x2cf60ca819b0cc9 0x2be05a80af0699 0x199a05acb171159))) (q (q (w 0x1cea456cb3d1392 0x1bec34986dd08c2 0x1a4e07781050dea 0x1a9a389c56b0e25) (w 0x1a5a349c1050d26 0x66c41e46978326 0x6660cc867e8337 0x1b42353c37110a9)) (q (w 0xabc362483d8ad6 0x1a2420686fa90ab 0x27262c686d28d13 0x2c5e0bd8615149d) (w 0x20b221cc55d0871 0x843fc4b3d802e 0x101259fc2a3080e 0x4bc0b94b4192fe)))) (q (q (q (w 0x2d161a0847c9687 0x1c5a5a3c06102e5 0x1c9a38bc5650ace 0x53422847278ad6) (w 0x1ece03d87b29693 0x1c825a0c2f51681 0x1e325a5c6c703fa 0x297c31388f71056)) (q (w 0xbd44a0897f0e7e 0x70458c473f91ce 0x1c5c39387189057 0x1c8c2b587148e2f) (w 0x1b8c2b586e88e2b 0x187c1b98a208dc7 0x1c6617a84048dd3 0x157a38fc7130e3d))) (q (q (w 0x1f02391c7471532 0xbd43c68529067a 0x7c1fc88348e4f 0x1f0607c883e8e8f) (w 0x41454e85450801 0x8d42598354906b 0x193432185e70f62 0x260a259c24d13fa)) (q (w 0x1ccc34a464d849a 0x7bc25e483f90b2 0x1d7c119485983aa 0x19941bd869c8467) (w 0x1e760a0879c9307 0x504510caad0015 0x22dc45c81870316 0x1f40aa81889173))))) (q (q (q (q (w 0x2c0ee89ea82ab 0x143c1a1822a9533 0x43446a422b8a22 0x2c66088818a8a1f) (w 0x159c3824b4d9466 0x2442e847058dfe 0x2844be800a969f 0x5444c24b51809a)) (q (w 0x61c5a8818a96a7 0x2440c64b518222 0x25ce2c2897296ab 0x180a562c22f1589) (w 0xaac1434603834e 0x2a0e1e78a82850f 0x246a559c0d31565 0x9641cc491b8626))) (q (q (w 0x6560ca89c68733 0x27424e3c2e11485 0x7124e8c8db0036 0x86c10642218442) (w 0x19dc2b386729487 0x1344778a208cef 0x288608881870316 0x2a5abc8ef1531)) (q (w 0x4343f54b598c06 0x19bc0cb868096b7 0x65c332466f8d52 0x198e331867c8ccb) (w 0x199633181910cc9 0x10ae24b842b11e1 0x126233ec3750bf5 0x9c40054b5d88ce)))) (q (q (q (w 0x19c434b86aa96bf 0x24c5484671915a 0x22b617388ce8d2f 0x233e253823906c5) (w 0x1cfa580c1c11601 0x25044ee8b4103d2 0x19f6126867c8e7f 0x209a15ec2d10579)) (q (w 0x209e1c88a3f101a 0x1340038a1b11b5 0x12e42b185489437 0x103c4b28275080e) (w 0x13450d800b0772 0x286e08881870316 0x17a42ed80010399 0x85413d81e10b5e))) (q (q (w 0x1d4c44882bf046e 0x18042f5400183fa 0xcdc13f826709f2 0x3842d185a103f6) (w 0x116415f816302c2 0x1a6c34282d1057a 0x1e4c00040e18e42 0x4f42e485cb0f0e)) (q (w 0x1a2c0ce86668003 0x8fa0e6c6650cc6 0x1e1452741e1948e 0x85609b8457148a) (w 0x9ee03d800115f9 0x299a15ec2711569 0x9d455a4457839e 0x16be08587a089f3)))))) (q (q (q (q (q (w 0x19a20ccc1990d45 0x280c11b45db8346 0x18060d389848bd3 0x198e4778823081d) (w 0x1996138810b1049 0x129c1b182270e21 0x82c19680930482 0xa9406e88fc8d0b)) (q (w 0x1e860408a908e23 0x6ea39ec73d1241 0x2044b14a478112 0x176e2ed867e92c7) (w 0x48e07181af0245 0x1cba548cb330d45 0x42c4904b338eaa 0x2cd659a86cc9683))) (q (q (w 0x1b225b0c75b05fd 0x2a5636986cd152a 0x12cc25684af0f05 0x12ce3038350895f) (w 0x158e2a485850ac5 0x29c2303c3e102e5 0x1e0e1e182e1079e 0x2a924b0c05712c1)) (q (w 0x9c439e4a7180fe 0x1e0e3c187f88e7b 0x21a222bc25508ad 0x73c11f4869863a) (w 0x37443f4aa584aa 0x2d8e32089de90ff 0x4a618683110251 0x16aa186c7e906bd)))) (q (q (q (w 0xc025b2c055009a 0x158c55a41298252 0x121452489fe96cf 0x1a3c0d086689493) (w 0xc8e191881296d3 0x2dae0eb80990fc9 0x1c4ec83c3101d 0x274600389d096db)) (q (w 0x151c2608a550541 0x1441b24b6f93ba 0x155e136855696e3 0x5ca5b9c55310e9) (w 0xeac3fb4b7581d6 0x1fda5bbc37d02b6 0x10123fbc7fb145e 0xf540924a2f96c2))) (q (q (w 0x2de648d83a096c3 0x27525bdc173036d 0x25ec00549d58216 0x151425b82a492f7) (w 0x189a5bec401080a 0x220c4154b7f8756 0x2e065a68b509057 0x2e0e3c6833b0f71)) (q (w 0x19f2551caa31035 0x43c46a467d80e6 0x25be084896e91ab 0x242a1ffc2f307fd) (w 0xeac44e4b858996 0xd9a5c3c41f1152 0x43c4e04b89865e 0x2e2e18583fc9383))))) (q (q (q (q (w 0x494095828b01d9 0x2e363df86b681db 0xb44190844303fa 0x1a3c36986c90db6) (w 0x161422986b90d9a 0x14c17f85910b1a 0x10141dc815d000a 0x60c0c084830802)) (q (w 0x16442c2849b0352 0x4244f34183825e 0x2c624f3ca3b02ba 0x43c0054b19809a) (w 0x1d6c1724b8f8316 0x11c409f8b8f1566 0x279e1a0849313ce 0x1b0c259c4b3149d))) (q (q (w 0x279a35dc6bd0d76 0x124c2c885851632 0x14ec1fe41838306 0x14ee18a830b0af6) (w 0x4444b28a370015 0x266c34749e78306 0x17843da86b90d9a 0x21240e38ac5046a)) (q (w 0x1ac35b8b7d054a 0x1e9c1d2854505fe 0x4442008405031a 0x142c8858d08a6) (w 0x124c2c284831066 0x61a4cdc9e70306 0x60c4cd89e78222 0xc840fe87809337)))) (q (q (q (w 0x266c0d489e6946f 0x5c20241838306 0x13cc436499b8036 0x1b3436986c90db6) (w 0x1a6a436c6d50d1e 0xb443488695149e 0x17243c387b5057e 0xa9234ac6fd107e)) (q (w 0x100420285450bee 0x151449a82a48bef 0x259445e84010016 0x7f407087008d37) (w 0x6da070c6fd0d6e 0x1e1c32d80e114e2 0x1a542e481f90b8a 0x3bc08286a3107e))) (q (q (w 0x16342c2852d0bee 0x38628b818f0d36 0x71420283991239 0x22ec49b84d705fe) (w 0x16144248005170e 0x1c1a2e2c4930b1a 0x1ad439086eb157a 0x17142fb80e101de)) (q (w 0x1614241858d1092 0x60c0c7869b0926 0x161443640e188a6 0x164435c80e10b1a) (w 0x1a3409986ba81c3 0x1b22241c6a10d7a 0x182436686d306a2 0x120c351883f0b96))))))))) (q (q (q (q (q (q (q (q (w 0x7342c6859106d2 0x120c082886d0736 0xff420082e701de 0x126c51d836907a2) (w 0x16342c2845301c2 0x1102070c1830b22 0x1ccc30a81cd827a 0xe9437887050907)) (q (w 0x135426683fd01de 0x21244d6830f1396 0x126c229818f0926 0x1b4a249c4711052) (w 0x19a2266c8410642 0x73430d85cf114a 0x13340778401074a 0x133636486cd027a))) (q (q (w 0x114c0c781b30d46 0x17162c6818301c2 0x173c0bf80710ced 0x19bc09e81cd0c36) (w 0xe942a084cd0976 0xff407781050d92 0xc54185875b0a76 0x1a8c51f858d0742)) (q (w 0x11c422985c50936 0x60c070849308ea 0x1ff2070c5850b1a 0x38435c4183940e) (w 0x4442fb40e18b22 0x10144cd82fe88e3 0x1354249c1110eaa 0x163442484711176)))) (q (q (q (w 0x1614070847f02ca 0x14ee4e38b44899b 0x38423f81a7099a 0x11c442444cd8b0a) (w 0x2a238c5850b1a 0x124c1528141126a 0x29941dc85450222 0x11fc23888bb09aa)) (q (w 0x16342c2884901c2 0x180c3ee840088e3 0xd0423e89c707a2 0x11fc26689c108e2) (w 0xd42238c58501c2 0xc843d8861311ba 0x20d415885f68927 0x2af436644cd820a))) (q (q (w 0x17dc07786a30b8b 0x18564ff858d0da6 0x3bc36684830d45 0x299417f83a5080a) (w 0x1b2430a88bb09aa 0x114c4ff869b000a 0x38429d884908e2 0x12ca29dc58d0b0a)) (q (w 0xf441cc44b3827a 0x135c49b8a65038a 0x3bc2e246159176 0x18542c685f70da6) (w 0x161442484530d92 0x11c429d86a30b1a 0x17160cc86ce8a77 0x161442484cd0a76))))) (q (q (q (q (w 0x133623880e10b1a 0x1a8c36684b30d91 0xf441fe82e70da6 0x13341b4834108fa) (w 0x3842c6858508a6 0x124c447447188e2 0x1b3436986cf0cd6 0x5042ec8728899b)) (q (w 0x190c36a800b0ffa 0x63c4e08493031e 0x1b3c33586cd0da6 0x63c4e08b590d92) (w 0x180c26686c88927 0x151415289350016 0x25bc24981110802 0x11c423f858d08a6))) (q (q (w 0x18ba249c0e10b0a 0x78c18282cd095a 0x139c2b987f50422 0x187c32c87fd1276) (w 0x184c25985b30c6a 0x22641b884f30c2e 0x1b4c19086a30daa 0x124c36786c90d9a)) (q (w 0x384238858d08a6 0x164435c85850db6 0xd4c3ab8a4e81c3 0x78e19087b10c26) (w 0x14844058a1b1441 0x84642485ad135a 0x123c20f841d0922 0x3842c8858d0b0a)))) (q (q (q (w 0x95c33444718d9e 0x1a8c4e288a50d6e 0x16dc36d8abf0d1e 0x2afc527861b0b9e) (w 0x16b44d686cd0da6 0x1b3c229848f083a 0x163407086c908e2 0x26b443644718b0a)) (q (w 0x3842c28491883a 0x11c623886cf0b1a 0x123c20f841d0421 0x3842c8858d0b0a) (w 0x15e45104211831e 0x11c410886ce891f 0x84424886ce8423 0x846070858d0b0a))) (q (q (w 0x1a3c33f81910d45 0x108420e89ad0323 0x38423882110d9e 0x4dc16884428423) (w 0x2bc421d44438642 0x15e40888b3e88e3 0x4bc1d284711176 0x1b4c1908a4f087e)) (q (w 0x122430f86130d9a 0xb7c23f840908a6 0x121423e83411092 0x293c366447187ae) (w 0x1b4c3a985e10f6a 0x4bc09f8a090d6e 0x3fc0c5818700d6 0x123c21d4491831e)))))) (q (q (q (q (q (w 0x114c238818f0922 0xd0442482df08fe 0x1b241eb848508fa 0xd042c685ad048e) (w 0x3841eb848508fa 0xaea21dc5850422 0xc8436a87f509e6 0x187c3308613149e)) (q (w 0x102424486210cb6 0x187a15dc6cd0da6 0x1b541b8848703c6 0xaec36686d3031e) (w 0x5943aa42bb8812 0x121c035861f03c6 0x1c941908371109a 0x1b2415d87210e0e))) (q (q (w 0x10242c684530876 0x844070848508fe 0x1be435141658b0a 0x187c30986cd0da6) (w 0x2c8452441e38912 0x1b242c681e30332 0xd0422985ad0812 0x3841eb848508fa)) (q (w 0x6660b285850422 0xdc444c8785090d 0x1b4c19086d50d46 0x5940cc86c90d9a) (w 0x384204858d08a6 0x94435b40e18422 0x164407086b882cb 0x666374848a81c3)))) (q (q (q (w 0x22320f1c37300e6 0xd0431e42118aaa 0x24ec173891e8577 0x19842d9835109c6) (w 0xdc432c865f0f62 0x10ee19087f509e6 0x1ac2238c2b11539 0x266c449447f8d5e)) (q (w 0x121e5398b4c890b 0x126a247c4f30fe1 0x1d3a248c397036a 0x2a44367449385e6) (w 0x38c07d8124899b 0x1a941b886b08a77 0x16b62ed86ce8ae7 0x26c22edc6e50b39))) (q (q (w 0xe9446345f783b6 0x20b230ac401080a 0x19d231ec1dd0226 0x76c26141d183a2) (w 0xf5c43841db85f6 0xdd4257465f87a2 0x291407788a6895f 0x1b4a330c3710e76)) (q (w 0x126a337c68f10a6 0x63233ac397035a 0x149233bc187148e 0x22c414f469589ae) (w 0x21c432f8a528d37 0x2a7c47b465f81c2 0x42c00546a5935a 0x2ac2357c2a5070a))))) (q (q (q (q (w 0x16942bd46bb802e 0x21ac19e88ca8af7 0x1ada2d2c3890a52 0xc8c4a142418482) (w 0x1a3a374c41f0712 0x1a6c2a446f98352 0x18ce19086328d37 0x1252380c1970cd1)) (q (w 0x1ccc560470588c6 0x1c40be475782f2 0x1f76482897a8f0b 0xd523f8c01713a1) (w 0xa3455047f5915a 0x5b2405c88d1636 0x11a4352483580ba 0x104420985fe8d4b))) (q (q (w 0xe3e1c78b368827 0x714414850b1145 0x204c44688730ab2 0x15fa1c7c919071e) (w 0xbf22ffc2ab14c6 0x35410d86bb1552 0x1aee0ec89d71482 0x2d42420cb0706a9)) (q (w 0x2136003840f03b2 0x5f2429c08106c9 0x9ac55a488f8fea 0x226608587c49127) (w 0xb761e483e705b9 0x26921e4c2b11635 0x13544a543e78226 0xd52452c5830afe)))) (q (q (q (w 0xfe42c148a780f6 0x22b62bc840087f3 0x5ea463c9cb09b5 0x9c455348cb8262) (w 0x24760f58b0091bb 0x2b4a48fcaef02f9 0x45249ac2ab14c6 0x285a4a1c0050012)) (q (w 0xedc33d46a78d4e 0x133c15681f69297 0x156444641f783aa 0x228c113884e855b) (w 0x1c32087f88ab3 0xa8c0f488c68c83 0x7a621382b10b06 0x231e092872b0181))) (q (q (w 0x492059c0b302e9 0x2c8a0b3c49702ce 0x24468496f8102 0x5b408e80c091a3) (w 0xdc42dc49a580ce 0x1ef63de8a8a8b73 0x1be24d8c1970cfd 0x1be622a86cf08b2)) (q (w 0x130a0ccc3730331 0xe242ac49c183b2 0x188c2d9893a9397 0x15f420484c50912) (w 0xb9c453493b8afe 0x132c4dc888c93a3 0x286e11a86b6940f 0x28ee0e282031365))))))) (q (q (q (q (q (q (w 0x1fa417288a31129 0x13544664895826a 0x14a4427852b0a12 0x1ac2f7407780ee) (w 0x23364b885828bdf 0x85e10b8213057d 0x25c60d68a3f0931 0x1f2a523c0d30015)) (q (w 0x3523e5c1ad0cea 0x294c1de45758aea 0x220449584a8877b 0x1d422a8c4d70aa2) (w 0xd4a440c13d108e 0x114c304849506d2 0xc840bd8b170b96 0x1fa42ac81c49257))) (q (q (w 0xab42a8855b0d92 0x16145984551911a 0x29260488ad08ab7 0x1c322a8c5510ab5) (w 0x1b02384c7090ad6 0x1d5c35e470d8ad6 0xc2c25d4757907e 0x80c462430b9112)) (q (w 0x23161f78178907f 0x60a529c9d70d6d 0x284c14741838642 0x29a44d6842a9427) (w 0xc408087788857 0x1de6190889e8063 0x2a1a267c4cf0a55 0x70c12f489f8512)))) (q (q (q (w 0x1154522425f8382 0x29961bd848a94c7 0x10aa248c4310921 0x265458d442b8362) (w 0x175c2f54a6995a6 0xb5416981c48baf 0x29c623184968bd7 0x29c24685bf0c45)) (q (w 0x4408f8038814f 0x13041b281e70156 0xbb424d85830636 0x71201cc42f09a2) (w 0x278c3df40ab8446 0x91403f8264823f 0x265c2c1431b94ce 0x24a43a381d08b7f))) (q (q (w 0x265e36286ca83a3 0xe8a362c4330d89 0x161c19743a38626 0x13fc44a4a878b12) (w 0xdec457817a912b 0xce447148af80de 0x292e0d78a4a91c7 0x20c2545c7c30739)) (q (w 0x1bc1194a918352 0x2a760808af48467 0x2ca553c14702d5 0x2b5408a40b3816e) (w 0xa6c5334aa9883e 0x16fc0f78a669563 0xa6c14b826904e6 0xb8443886e69567))))) (q (q (q (q (w 0x7bc2c085611542 0x24c14b826914ce 0x15f255ec2730536 0x2af44ca8ab103de) (w 0x74414b826904e6 0x19ac54441d18126 0x5f42e585b30a3e 0x1b5451e84c50d46)) (q (w 0x3bc5208a69048e 0x23c4ff809300d6 0xc645924a3d80fe 0x9cc2df84db05c2) (w 0x2ac614b831984d2 0x8fc55ec2510389 0x74451e8ab11583 0xa6c14b826904e6))) (q (q (w 0x2a9456041d1840e 0x29842b04a3d84d2 0x1aec20f857f0fde 0x9a413981c50632) (w 0xa6c1038297147a 0x1fc04981d11566 0x12a426186e683a3 0x15b436546bb8b2a)) (q (w 0x44c00f86ba947b 0x1aee139829b16be 0x1a2c22c847f110d 0x11fe35486b10d6a) (w 0x26b445981b31605 0x56c4c889468d53 0x24144868114928f 0x227644e86e694c3)))) (q (q (q (w 0x9a42c58a691661 0x1582534c29704e6 0x1eba303c7ef0c0e 0x1ada552c11104e6) (w 0xa6c1224ab1848a 0x742103c6bb040e 0x74635d82070b16 0x1ada103c3d30785)) (q (w 0x2de424e41d183a2 0x5c4031805d14c2 0x2ace002814b135a 0x64456a84330259) (w 0x63c26c81f51566 0x7d608287ae825b 0xc642688ab30322 0x9cc2c585bf025a))) (q (q (w 0x2a9435d826904e2 0x4b614b818f14d2 0x9cc09681f50b89 0x2c5c381412d954a) (w 0x1c6a0fac6b10e3a 0x2cbc38f87151276 0x130c18c44d18e12 0x16fc534829b03de)) (q (w 0x1ac6134829704e6 0x1b8a102c2050459 0x714269822d89a2 0xd241a386b1040a) (w 0x1fbc2bf8a610e8e 0x1aec002827108a6 0xa5c2df812d154a 0x162c2548a6904d2)))))) (q (q (q (q (q (w 0xf6c075420584e6 0x5cc0b8857f0236 0x46e13482710c0e 0xf4c1a4c3fd0dcd) (w 0x18c53082e50afe 0x2a94138814b0236 0x136426982ff040a 0x162c2df86bb000a)) (q (w 0x134614b826904e6 0x8b455089950691 0xbfc26885970c8e 0x1aec00284d309b2) (w 0xa5c2df8a69025a 0x8b6139858b04d2 0xd2658a866107bd 0xf7e355857308fd))) (q (q (w 0x197439d86e10da5 0x7d603d834903ea 0x4cc2ed85c702f1 0x7d436f86910dd6) (w 0x165c2a5864707be 0x3bc17387470afe 0x1a4a0fac4c3098a 0x7d408a86ef0f5a)) (q (w 0x7d600284a90b7e 0x7d40a580610235 0x81411681c50632 0xa6c134827104e6) (w 0xa5c5528a690d76 0x16542c5812d03a2 0x7d64ca8aa88237 0x172c2d9851b0da9)))) (q (q (q (w 0x81450b86c8840b 0x1bac2ca86e4840b 0x17740ff422d942e 0x147c27984f506de) (w 0x6d433c41ff8426 0x21dc24e81ff022a 0x1b544fe851f06d2 0x16cc364807b123e)) (q (w 0xae4102822d0b96 0x6d601f800501de 0x21dc1fe836913a1 0x7fc573811483ff) (w 0x3bc50b85cb0c12 0x13140da86c9158a 0x7d42bf8aa10b7e 0x29a40e886a3000a))) (q (q (w 0x15841e387ef025a 0x2a9408d81f50afe 0x9c413486bb000a 0x46e2c5829704e6) (w 0x46a096caa90afd 0x2a24385411b8586 0x2e44ff41b58cd6 0xcb425441d1831e)) (q (w 0x1eba0fac9dd0ffe 0xa6c59881ff93ba 0x46c2ca82730952 0x81619086568237) (w 0x2282109c4550ef1 0x184c3988133118a 0x3d40158118845b 0xa9c15884090cfe))))) (q (q (q (q (w 0x13cc36a8ad3111a 0x193c2e9858d0da6 0x9fc2a5854f0bfa 0x168410c8337079a) (w 0x11640b181610b46 0x1ae2015c1330db2 0xac16880f58b22 0x8b42e085c30cb2)) (q (w 0x15b43d686a30da2 0x1b3a015c5690ade 0x20a433486c90426 0x1ae208cc3930fd2) (w 0x1b3c22a85910e72 0x1b5445181191186 0x111208cc4f109e6 0x58630c817907de))) (q (q (w 0x1b643d681191391 0x15bc36886a30ad2 0x58e2c687ac8233 0x18e431b85cf02c1) (w 0x40bd416189ce 0x1aa43344213827a 0x84c035806f0e5a 0x7f43648161063a)) (q (w 0x4f42b486d904f6 0x99210cc56d0ade 0x18744c883891252 0xc843648a5b0e5a) (w 0x7e4100805702c2 0xf943df87e50486 0x7642b486d90da6 0x99a0b0c56f0da2)))) (q (q (q (w 0x29ec16684a10bae 0x15bc2b682bf0582 0xda401c89ac845b 0x88c11287fd02e6) (w 0x8b40fc823f048e 0xaac0e289cb0daa 0xa7406680d3055e 0x2c06182750f2a)) (q (w 0x1b643d680990126 0x15bc36881d90ad2 0xc841f683568187 0x182406186c9152a) (w 0x1e1c3da87f30b66 0x1ac0bd85c90b96 0x1b3c10c86b702c2 0x10f415c813d163e))) (q (q (w 0x4640b180f50da6 0xac3d6868f0d46 0x3d656c85588187 0x2cb208cc37506a9) (w 0x1a6c49b41618556 0x866155826d0aaa 0x89615884330b05 0x8b618183050a31)) (q (w 0x26c3ba80d30315 0x1a5c10587be84cf 0x9a604d81111156 0x217a139c00516c9) (w 0x78213fc8d1016e 0xd920e7c1c5039e 0x8ca0f0c3670672 0x1d843c742338262)))))))) (q (q (q (q (q (q (q (w 0xe243c58b5d0932 0xa9e25b88968537 0x101a15cc11b0545 0xb0617a83b90216) (w 0x144ff88ab0fd5 0x6459e42c3831e 0xae615c829c8607 0x14aa18cc0970319)) (q (w 0x24142a8433789ae 0xed408a4339869e 0x214c2f143498776 0x1a8c0c9866886ab) (w 0xb8c48a43578d1e 0xe61c1803886df 0x19921e3c2a90f81 0x4fc30043cd800e))) (q (q (w 0xfb600389d487bf 0x1cf20fbc25b03ed 0x116422143ef800e 0x11fe16f84928887) (w 0x21aa249c429124d 0xb845b944a19192 0x13460038662896f 0x1f421aac00506a9)) (q (w 0x6bc4d244d98136 0x14661708a8a89cf 0x22ba28dcb6f0cf5 0xe2c579452b849a) (w 0x15561558af68a9f 0x14622b0c10b0c81 0xbd428d451985c6 0x7a608281e88a37)))) (q (q (q (w 0x1f5221dc4550875 0x15943594573828a 0x10fc09789868b83 0xc3c15345c3888a) (w 0x171e279876a854f 0x174e0048a611149 0x103434484550d01 0x175e1f2848d0916)) (q (w 0x1b3c3648b350cdd 0x192422045db8d9a 0x63c0b781908bbb 0x56402381748bfb) (w 0x9ec363404782be 0x1bac35a87210e0e 0x26ec0f789c282b3 0x181e0f2887c8c03))) (q (q (w 0x17f60c780470bf9 0x27a30cc04d02bd 0x133230ec0070012 0x5d231bc18f02e2) (w 0xd4a075c0eb0372 0x18e21a9c4e30efe 0x3ec09144e3900e 0x192639b853a8c83)) (q (w 0x5ca327c2b30f31 0x5ba32bc0450c32 0x2a5c3664047808e 0x197612a8abc82df) (w 0x143a330c7bd0489 0x82c3304663834e 0x2adc0ec80f913a6 0x2a04005466193ae))))) (q (q (q (q (w 0x19961a78a730f46 0x26e401c89890929 0x132c1c4836f140e 0x19ae2c386da86df) (w 0x27fc0c782c30cc9 0x1b3c33481a10d1e 0xf5c395898c8343 0x19be5b486ce8ccb)) (q (w 0x19e636a83710d91 0xcda340c8130b05 0x13fc34a433784aa 0x1a4612789fe8d13) (w 0x116a18dc20b0635 0x116e244848d06da 0xbac3f48b711011 0x2bac1cb86a88d27))) (q (q (w 0x1a560718aa6872f 0x17d62d185f5057d 0xe2c51f839b0a31 0x14664598a6f101a) (w 0x152234dc6e90e09 0x259413a84f90aee 0xee416084a516ce 0x244227cc96504ea)) (q (w 0x10122bbc4cb0cca 0xb6608282b105b2 0x2272354c2b115a9 0x15d43b243bd877a) (w 0xb7c25483bd03b2 0x70c171855f06fa 0x16242c580b704c2 0x12542c285a7092e)))) (q (q (q (w 0xef611182270b0e 0x6fc18a895514bd 0xb9447a86e6862b 0x157c24987168abf) (w 0xef418a82610eca 0x161c25485890b4e 0x125424b80b70b0a 0x8d2130c223044e)) (q (w 0x3bc08889fb0b6a 0x222417381c70e46 0x1adc38b84bb097a 0x9441ca83890926) (w 0x91c1308a4d0a46 0x161c25485a70386 0x2dc0c783690b0a 0x88c1138495092e))) (q (q (w 0x11cc2378a56816f 0x237c5954261816e 0x11bc130878f061e 0x15ec05b84670b0a) (w 0xa2c09240b7816e 0x2afc34642618256 0x4ce37e86bd0266 0xd32187cb0b0d6d)) (q (w 0x1444bd431580a2 0xe563a0878d06ca 0x2aaa1dec2b11591 0x119e36a8669158a) (w 0x289a237c58f01c1 0x14b44894473800e 0x149c1a1884e8927 0x157e17188948a47)))))) (q (q (q (q (q (w 0xdec30f8a010e49 0x4c446588570e62 0x16ea2bac6a300de 0x16c11a817d001a) (w 0x215c2f385cf0082 0x18a427b84f5014e 0x1204126895b00de 0x1a744c1868b0d3e)) (q (w 0x29433886cf0aea 0xddc183863e801b 0x168424581fb0796 0x1f3c15f8a65134e) (w 0x1e1c09882d108c2 0x1cc430f85c90cb6 0xcd2020c06f1196 0x1d4c10b845d0612))) (q (q (w 0x9342958a650a3e 0x187c020872506f6 0x1cc43c385b30f26 0x4c446585c90b96) (w 0x3434786a300de 0x3605286710d9e 0x10613a80d30f29 0x16e1d5841b0801)) (q (w 0xada053c85f16a9 0x34e4bd8121145a 0x1fcc21f853509d1 0x1b242f083210f6a) (w 0x1b6c06982370df2 0x1b4c254858b041a 0x8f441186b70b2a 0x2c15e8b41038e)))) (q (q (q (w 0x1ac0c381f9009e 0x63421e852d0fe2 0x1b3c21d86d48243 0x28436c81ad07e2) (w 0x209406985650d92 0x34e16580090222 0x1b3406981d91661 0x162c2cb81c50db6)) (q (w 0x9c40f382c90512 0x1b4c36b8187057a 0x6408885910952 0x159436c40d38eaa) (w 0x1b3c0fdc41f03cf 0xc8437c81e30c2a 0x1b4c0c786d70d9a 0x162c36d8597041b))) (q (q (w 0x4442c8806b030e 0x19a450486b70f46 0x34e3aa80d31466 0x444106858b0db5) (w 0x1e8c50486b700d6 0x24842cb8a330cd2 0x16440c3875501a6 0x165c36640d38222)) (q (w 0x1b5c2ca80d30242 0x215a069c1110b22 0x48609e888110d2 0x118a106c2a90389) (w 0xe24562423d8922 0x10ac4d842718716 0x84c36942d18cd2 0x16140b743078d9a))))) (q (q (q (q (w 0x2bec261416f8b1e 0xcba184c2f903ba 0x5c1b381e10b1e 0xbe40ee8a0b0612) (w 0x1b2c3d7856f0da2 0x1712184c00b05f3 0x1ff2197c18f16b6 0xc6219ac6d5158a)) (q (w 0x1417c4377821a 0xf2e265897685f3 0x222c2c785930951 0x23a428d8b6c8857) (w 0xbe40ee8005117e 0x28aa1e5c3cb0856 0x107c1f3442b800e 0x163c3d6443b85f2))) (q (q (w 0x5c3f1445d8d96 0x25c09086a289eb 0xe9417b89a900d6 0xed435c86cd101e) (w 0x10ec3678b2f0b22 0xf9c20483cb0da2 0x1c1848113101e 0x109c1f34097800a)) (q (w 0x10ec04b832f05f2 0x1d244718360812f 0xb404382f70e9e 0x48608089d9031e) (w 0x2ca17bc2a91639 0x1d24074812507ae 0x24f403282230176 0x3a417784368167)))) (q (q (q (w 0x74c018892d0046 0x133417b80b3038a 0x21c016812116b6 0x40404b818f0586) (w 0x19a424086d48047 0x145b540318d9e 0x8e011832e8167 0x63c090c8270935)) (q (w 0x13340c8842106ae 0xb0e0c8810503a7 0x1334177c18f0935 0xe2c16186cb0d8a) (w 0xcbe0c884cd06ae 0xc9c02f896100b1 0x29c202cc08110be 0x23c35b405f8922))) (q (q (w 0x12f40f988e6811f 0x1264428849686c3 0x10de2c786d68797 0x1b5a21dc08b0ba1) (w 0x164436b44818b1a 0x12f62c286d68923 0x6d61b488770369 0x194227bc1e105c9)) (q (w 0xd7c1ca8b830e6a 0x2dfa1cac0e105ea 0x3841ca87e90e56 0x146e20f849a872b) (w 0x21c226bc4d71199 0x147e17084190756 0x13da295cb8b10e1 0x189c1d584f785ea))))))) (q (q (q (q (q (q (w 0x2c04a87e48a6b 0x15ee0d48a728aeb 0x1dca2d0c40d1379 0x8ec42041ab8356) (w 0x18144fe45b580d6 0x96012806c8b77 0x1462036c7bf1665 0x16a423145198366)) (q (w 0x1762232cae308ca 0xa043ca45a98282 0x19c607e89d68c0b 0x1a2e1b380570fa5) (w 0xc042d5805714d9 0x132c1ad84ba8d1b 0x794260435b909e 0x1e9406944bb83de))) (q (q (w 0x1a7e0268a468d3b 0x5ac32b86a50371 0xaa457c828b1286 0x282455b879503b2) (w 0x16d2355c04500fe 0x1b541ba89fd098a 0x1a3c35581c504a2 0x196c2d986090a66)) (q (w 0x17242e587870f6a 0x1b6c366813d02fe 0x163436b85870b26 0x24c03f86c90cd2) (w 0x1ae4504800b0d46 0x2adc50780ef0b2a 0x76411f824700d6 0x5fe3ca87bf0d3e)))) (q (q (q (w 0x42c0b1c1630d95 0x58a0bfc79502fe 0x5fc10581d90d5e 0xe1450587ae82c7) (w 0x7643ca8163003e 0x28640f98a7882c7 0x5fe0ec8a41047e 0x9dc14b8a5513c9)) (q (w 0x14ce0e1825101aa 0xc6c028852109dd 0x14cc0e2826b0016 0x58c0ec876503b6) (w 0x1efc2ca858d123a 0xc6c49a87aa83b7 0xa0447e8aad13a6 0x58c0ec81c504d6))) (q (q (w 0x100a277c5950b1a 0x1b3a201c4b514aa 0x1eac204841f0b72 0x21341738401031e) (w 0x100c04f86c90f6e 0x1c00480dd0cf6 0x35413b86d5052e 0x13bc0e18251049e)) (q (w 0x7643df806b03b6 0x16542c6891d02c6 0x9ac45e88fc81ab 0x247406a820b1676) (w 0x16340b1859503b2 0x71415787aa81ab 0x290411f82810406 0x58c2c687af01aa))))) (q (q (q (q (w 0x1eba06ac6b703b2 0x274c06e87ab115a 0x13c4f18a410016 0x35425487650472) (w 0x1d1c2ff404f8d6e 0x12a40ff89c103b2 0x1eac35b81d901aa 0x1f9459d800911fa)) (q (w 0x764415804f0486 0xb1435b80d50952 0x2c07c82b6809f 0x1abc3d74163841e) (w 0x7641558b3b14ce 0x12a40278ab71106 0x13e3d586b701aa 0x4620edc10b0f5d))) (q (q (w 0x1b2433482038b76 0x76c005809300fe 0x12ac3d585710ece 0x27041738765098a) (w 0x1ac06a84a9023e 0x13c11f82470f7e 0x1b2208fc6b703b2 0x1b54334820303fe)) (q (w 0xa040e2865d049e 0x91c08f89d70f2a 0x1efc11f860100d6 0x270426282e7009e) (w 0x1adc0ec84a90eca 0x161436d404f81aa 0x76e2c786cc823f 0x1b2c2c286db0186)))) (q (q (q (w 0x19fc0cb80d509f2 0x2c13a879501f2 0x1a8c02780990126 0x1a3a04cc6b70136) (w 0x1b6c3668657016a 0x65c2c2858f08de 0xa2c154867f1286 0x9442c881c515f2)) (q (w 0x1a8c30e809f14ce 0x7fe00b86c90cd2 0xa0432e854302fd 0x1b4c0f981ff0f2a) (w 0x29dc334809901aa 0x5fe35b81d9009e 0xf8c32b8a4d0bb5 0x65c1fd846f0b1e))) (q (q (w 0x1e5433f89430e8e 0x2be4146828b0552 0x9442c881c504da 0x6c04f845714ce) (w 0x1a8c06a817f0f6e 0x7640278a770c3a 0x27e33480990d6e 0x2adc520826d0cb9)) (q (w 0x13c35b809f02ff 0x29ec31888d8813f 0x127c3db84c5023e 0x7e40058a190036) (w 0x1adc0ec823f14ce 0x1b5402780d50da6 0x1ec451181da83e7 0xdd426289fd0c86)))))) (q (q (q (q (q (w 0x47a0edc6690daa 0x4643d886430ffa 0x91c0ed87b705ce 0x1adc02780d50da6) (w 0x1b2404f86d506ea 0x18740f986690132 0x1adc0ec804f14ee 0x1b2404f86d506ea)) (q (w 0x2ada04cc6690132 0x27e42c81eb0a86 0x1efc10d804f04ca 0x1adc0ec80990486) (w 0x15c3ff8b388233 0x1d540be86a2823f 0x15a431486cb0b9e 0xdcc20a81a3091a))) (q (q (w 0x11bc5bd88f28347 0x68c3678b390eaa 0x14c024811f0d92 0x1b641458af90cd2) (w 0x5fc154867f02c2 0x714136879501de 0x1efc10d811904aa 0x13c0ec80990486)) (q (w 0x1abc59c40498d6e 0x9b40b086d90092 0x86c08c8255038a 0x76404c87bf0486) (w 0x1b22024c04f0d6e 0x7ac106409980e2 0x7140b082648233 0x2ce436c809f02ff)))) (q (q (q (w 0x90c3df821b009e 0x1adc0ec804900d6 0x1a8c17a8098813f 0x181c0f781110f6e) (w 0x2660ec806b0486 0x44436480710d45 0x1b643ca86af023e 0x2640e2817f04da)) (q (w 0x1efc121821b013e 0x764334804900d6 0x13a2024c04f0d6e 0x1b3436485fd09c6) (w 0x15c2c787ff08de 0x1fc35c87bf03f2 0x42c45f85910d46 0x2be406a86d30222))) (q (q (w 0xa2c08c879501de 0xaac0ec8361093e 0x714027826d156e 0x1adc12b824f04a6) (w 0xaac36c8b390092 0x94c0e2826d156e 0x12402786b7049e 0x27e2c881628133)) (q (w 0x5f40c7816b0321 0x13cc27286390b9e 0x149c2c286d50db6 0x2ae4110821d043e) (w 0x2904369809f0556 0x29dc351806b03f2 0x3e407780d50082 0xbf424f8795019a))))) (q (q (q (q (w 0x13c00582750d5e 0x90c046823f14ce 0x12404c85f703b2 0x1abc36588550d6e) (w 0x299c2fb800b04ea 0x13c02480991482 0x2572024c6b703b2 0xfc416d40018002)) (q (w 0x26609b868e809f 0x10da04fcac50ea5 0x1f9435b40cd8aca 0x29341d5852a8233) (w 0x1a4a08fc60f092a 0xe244ac413785c2 0x5fe4ed800a82c7 0x10020d1c15313cd))) (q (q (w 0x1fd43c241db81b6 0x282c36b41ef80e2 0x7e62c989ec83e7 0x10020c9c1930465) (w 0xe241b141ff8d0e 0x82e2c88b2e8407 0x1b5a106c22f0091 0x17c528420f88e6)) (q (w 0x15a436c84330d52 0xd5c0c782c30d96 0x71202fc4cd0322 0x1ae2108c5590422) (w 0x94454d421d90da 0xcac2358b48843f 0x8ce1da86d68443 0x1b5a11cc52d04ed)))) (q (q (q (w 0x152436b423f84da 0x9b625186d684ab 0x1b5a13bc52d0951 0x151c36b42818a7a) (w 0xa362a086d68517 0x1b5a162c5430dad 0x14b41e143618a72 0xeae1d586d6876b)) (q (w 0x1b5a1d7c3af0dad 0x14b41e043b38766 0xf0e29683c48783 0x1b5a1ddc3bb0dad) (w 0x14fc36b43b98772 0xf8e2a286d6878b 0x1b5a201c52d0b31 0x9d436b44158aa6))) (q (q (w 0x11be41686d684eb 0x1b5a239c52d11bd 0x230c36b44a39152 0x12d645b86d68953) (w 0x23da271c52d1221 0x14b447f44e58a5a 0x1486296891a89df 0x1b5a293c52d11e9)) (q (w 0x14b44af452b933e 0x14e64b986d68a67 0x23f229ec52d13bd 0x14b440c453f8a5a) (w 0x150e29689e08a83 0x1b5a2a2c52d121d 0x14b437b45479642 0x154e29686e68a93)))))))))) (q (q (q (q (q (q (w 0x1cfa2c2c52d0e2d 0x14b4371458d8a5a 0x164645c86d68b1f 0x1b5a2ccc52d1601) (w 0x158c36b44b7896e 0x16d62968b628ac7 0x1c422ddc52d0fe1 0x14b45b645db8a5a)) (q (w 0x17f65bb86d68bef 0x1b5a2ffc52d0f05 0x38436b45578aae 0x180631e86d681c3) (w 0x202a30ec52d1545 0x14b448e46318a5a 0x18f62968aa08c73 0x1b5a32bca0d0dad))) (q (q (w 0x14b42df416182c2 0x3d607a86d68b7f 0x1b5a32ec52d12f1 0x14b40fa43498692) (w 0xc0e18186d683eb 0x1b5a103c52d040d 0xb0436b42198432 0x13e627c86d68583)) (q (w 0x15da1cac3950dad 0x5bc36b45778a5a 0x10ae296842a82df 0x1b5a29ac5350dad) (w 0x16c36b46879072 0x10602086d680b7 0x1b5a28fc51f0dad 0x14b4352469394ea)))) (q (q (q (w 0x47e08f86d68d3f 0x1b5a0fcc52d03f1 0x2ca436b42118422 0x1a963948a1a8a5b) (w 0x1b4a11ec23d15cd 0x1b3435186b91122 0x1abe16c87688d57 0x7a615881e9084e)) (q (w 0x11c4082842703fd 0x1f720ffc2b10f32 0xed2238c009000e 0x93c0e246b19506) (w 0x24cc315424f84a6 0x1ad60a087a68c57 0x1aee51487a70015 0x1b4c36484430d1d))) (q (q (w 0x58425282188887 0x33c0af81708d8b 0x15560e08554819f 0xa3a36bc5890d99) (w 0x2ea36fc2e5068a 0x88c16d46e1823a 0x1b964f884968dc7 0x7be39887b103dd)) (q (w 0x47a373c46901c1 0x107c3738a4d0952 0x1bae21084968dcf 0x1b32377c2011599) (w 0xdfc29440998132 0x19406046f78a12 0x67c36746fd84b2 0x55c2dd419f8cfe))))) (q (q (q (q (w 0x642378a3d01a6 0x28f424840d3802e 0x124a069c0d30d3a 0x1b6a237c537170a) (w 0x166c53f85379006 0x1c0e21083a68b37 0x17da382c1130855 0xac43b445f78226)) (q (w 0x1c264a789fe8e0f 0x1c2e24885970785 0x174e17185d30f99 0x206c0fa82990afd) (w 0x4dc3a5830c8e23 0xf4c40d8584826f 0x25441b347158756 0x24c45f471781ae))) (q (q (w 0x23ac25e8b4a8e3b 0x1b3c36686b90902 0xda40ad85c5123e 0x1244035810501de) (w 0x1b5435b872906be 0x26743a1471f861a 0x4141a4871e8e43 0x1c5c38e83f707ce)) (q (w 0x7e436843498d46 0x7e63b181c70ad6 0x63c4ff815b0935 0x2b141a4847303f2) (w 0x3bc186871d0d6e 0x1ac351871707ee 0x1b5439086d083f3 0x5f42e585b31042)))) (q (q (q (w 0x15ac35b8763038e 0x3bc03586a3136a 0x1a3a186c1f90756 0x5b436686cf032a) (w 0xda418681b9032b 0xf440268045020a 0x1c5c0fc83a907aa 0xc361af806b0d46)) (q (w 0xd260c7816d06ad 0xd7c0dc83690329 0xd241868ac51042 0x26d402680450d6e) (w 0x1ac3518717020a 0x7e41e883d50752 0xfdc1f380d70016 0x7e610586b8832b))) (q (q (w 0x211a0cac19506cd 0xae42c2420b827a 0x22040fc430d8922 0x1b44195806f0d9a) (w 0xc741d2800b0cd2 0xd26380867e83f3 0x79c14c812d0ba5 0x1244239820703ea)) (q (w 0x1b3403788810d72 0xcac18e83a50cd2 0xd941a481f912f6 0xf9c06b86a3020a) (w 0x14d2096c19507ee 0x1cca0fac1f51086 0x11f407541f98416 0x12f41d586810432)))))) (q (q (q (w 0x173c3ab856b0ca6 0x56a075c3490c36 0x170c0b981b907aa 0x111421f813308a6) (w 0x3ac360420b874a 0xd241d281f90416 0x1fb410c81c481d7 0x3ac360856b0ca6)) (q (w 0x3ae1d2834903f2 0x81c105c5810e99 0x78436680eb0922 0xd941f5870f0096) (w 0x1efc1228299094a 0xcac196805700aa 0x35c1fb83e70016 0xc74082812d0d6e))) (w 0x234c07786a3032a 0x6541fb83e701ae 0x1d7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473041492771258382),(1,30830781564451929039388678),(6,623994323613861535828511416337),(14,752189109372567687),(17,123159194951713),(18,673463562802440916150704545799),(21,5829734127279257419805),(24,12987588814957059964960),(25,65289410570967669760229511),(28,1121523315909451977),(32,1040427731593093234),(35,4462669911486872350414054800654482),(36,1892398),(39,76171514199764861837590708),(44,936862535705043083),(45,968391028141899890),(47,10604478497),(52,9334975834338937225364),(54,9150373283963887370382),(58,1823983689688825871),(59,626472924402985975673557475504),(71,87420772114478),(75,16711803015),(76,119857236893723),(79,91282754466637057448337422),(83,936862532618076299),(85,103915929870504),(87,71334740848004539675189385),(89,1053956124741853319),(90,309517351944682983435171766286),(91,9335174021313803460781),(97,711637466708893728),(102,1794169),(103,4462669911486872350414054800588938),(105,12550660239),(106,15772475438),(112,995415378846400626),(114,64383048328715367900954771),(117,64987548262639408692519056),(118,534854175943384603354314457224),(121,15089576277628300705802),(122,9187564043226246914162),(123,720663362091032723),(140,8633913987295756763182),(141,136901748482199),(143,72846267147486191104483442),(144,8302007728897048887441),(145,55616380669045303061651592),(148,569517102945257196904988704902),(153,8043618172539943247899),(154,1121528814205788361),(155,8892299034010014236811),(156,1751932692720738310),(170,986376289995858059),(172,343043510197258061073494111458076421120032),(173,123709286916303),(176,1121528813870030962),(177,8892371098751481864399),(178,132503030833198),(179,557138306314228841378277933192),(183,7651205213),(191,7932942212797027139718),(193,309519165923762285324668370958),(200,86871888822305),(201,17833426938439130755080209),(202,64987548262641610400186519),(204,29319845682389374684241934),(205,309514329630174494103362068497),(207,123155772538913),(208,123159195025441),(209,968376734960574603),(213,123705729695897),(218,75264487699076176057335889),(222,222104838832168),(228,31131758528153741401669642),(229,309519165923789295375412863002),(230,12765561280206010277919),(231,8633913994994620162220),(232,67706339863979995392180257),(233,968360791773462561),(237,972895727415115923),(240,113813212414094),(241,29319845682389375690997777),(243,2031731),(244,136905305546905),(247,1022603762376443580140264611857),(249,1058472919313989746),(250,571993588077146194806651863179),(251,1085494515131949201),(252,27506087995559712257204246),(253,123709622509683),(255,136903627587737),(257,1085491219147604110),(258,264946674421302465400494309390),(260,1058448728514674830),(261,1099005867864031416),(262,1892527),(263,8486470661086043594866),(264,75264524642104469267742834),(265,2312459644815663473041492838440974),(266,279806791223248854758038175773),(267,1414190210337841178),(268,1121520566660407410),(270,76171182126839191989338268),(271,1085496714558021798),(272,8080619774019407945867),(274,136904768757913),(277,76171182140358783877128334),(278,1657386792527667271),(281,120410953375858),(284,837768498751094899),(286,123709756219537),(287,12148170866),(288,96768432914478),(295,98967926202513),(298,1099002567986659442),(303,131953543487662),(304,7969808679346279465096),(305,41376602678799061265625369024492331040),(307,932341340871843987),(308,1058459723630895255),(310,129208120270962),(312,1013424829015400495),(313,1035945575932190859),(314,12013690994),(315,15705333875),(317,2312459644815663563120083462258719),(318,7707625170669437038695704552898632),(319,7637740264971633303691),(320,134705409581170),(322,72845418363038630533013646),(323,136904768397462),(325,124808731189362),(326,15235440754),(327,544757696257681158551681302668),(333,1139543211977072800),(339,131957033328807),(342,9335174030110903435477),(346,1121523315305160857),(347,136351858401432),(348,136901748523174),(349,132505983885488),(350,118210050850963),(352,1040449725315309682),(353,118208104464417),(354,15235178610),(360,8892344039765488967711),(363,139100905865373),(364,9187528014428624314521),(366,4206258514807447158802),(375,123709555343393),(379,6678442016945168629896),(380,14362992775),(382,8523413693231168536710),(385,102813934870642),(387,4746623623569768565549699732594702),(388,117661636903050),(389,8560329705974331482318),(390,126456388059302),(391,92918464495662),(394,71334740861516985543000203),(396,932332544376094855),(397,72544219934816898037104779),(401,9187491979034602627275),(404,1058466322848465038),(407,113810057953313),(410,111230030490288337657135151),(411,1121528812326477993),(412,9335174030109829619916),(424,12322906976431257542726),(425,32644945174223510810738702),(426,7674777888649368551563),(427,86871888756769),(429,75264524642109966758838415),(430,544759813907237043329574289551),(432,16443531378),(439,9187564045425673248975),(443,113810125045895),(444,13577312604388663763017),(450,118209446797447),(455,9335174030110970667233),(457,132505379938449),(458,8892371096552592826482),(459,1121520013012082833),(460,1121528812594897041),(465,8855446081008154804368),(467,972895731106177177),(469,118211795902578),(471,120410819158130),(473,117112149532786),(474,981901281160478835),(476,118211661160562),(477,120410684416114),(478,136904701059207),(480,963886882650996851),(481,981902380672106611),(482,134704335839346),(483,12147957907),(484,1121528813870317721),(485,1013430876330262681),(486,1035946124345983123),(495,87421711704209),(497,14161436786),(499,118761685901447),(500,29319661219454985995280398),(502,1035948325248549011),(503,1035930730310582419),(504,1121528813870096557),(508,9187523502031762817175),(511,7969961829224621981831),(513,1135035763589070963),(517,1117015863091470423),(519,91270203826323),(521,1837521980254421017),(522,136905641074802),(533,837765748025778291),(538,136904701452441),(539,1794162),(540,616568194535689516738900566168),(541,8523364149783822516369),(545,70729761208644442509500458),(555,132502896582795),(557,123323420671523352985853984),(558,1794262),(561,123709890977992),(562,1121528813467689120),(563,111230030490288337657126959),(565,121510733349021),(567,623997044324473768516387455091),(568,9187518998432672481427),(572,139103053611165),(573,1085466478122434705),(575,118210990121095),(576,1925234),(577,27808651527885493341773846),(578,534855084408654759800486330503),(579,968361891486474385),(583,896306371543924372040243961903),(584,1532018),(585,9298280541962477576307),(592,8486466158589753491595),(593,9187564043225643262066),(595,1062978720112394410),(596,9187564043226247241842),(599,34155954789203220348674062),(601,264946977058590268120166260767),(602,101165741269106),(603,75264487744117670493724786),(605,127006882013353),(606,2072690),(611,63171945428472179177283610),(614,123155906789409),(615,1085494517749383337),(616,1035923582545551507),(619,1121528812863619241),(620,4746653365566915461932288912212102),(622,623996742093032377856596467912),(625,76171514199764863985320051),(626,8523377665534265466995),(627,4462667441652123926058495919726737),(628,13355924648408021327914),(631,1040433779175383155),(634,114363102060679),(635,8523364152535823220878),(636,1053960524197421170),(637,106390084321065885076029457),(638,1085491220019667089),(646,9187564032779745624237),(647,87971601719431),(649,9298244509316563935374),(652,123709487816849),(653,1121520016703488160),(655,9187514494833447780466),(656,1135044009322422387),(657,1121528813870227632),(659,981902930294153331),(661,74962256311735308865028210),(662,1121515066619011186),(663,4612203982417885093917),(665,9187460451637516640371),(667,138548934582331),(668,132505044328562),(669,65289927079803932852248712),(670,69520097600345405832347763),(671,837760800223543411),(672,623997044287575771271648575603),(673,69520097600345405832421491),(674,9298280537015010918515),(675,118209647943794),(676,16644751475),(679,1013423729169129617),(680,1139547611097399374),(681,15436791923),(682,1139547611030405301),(683,1017930627868434546),(684,1121528813870252205),(685,2072806),(687,9187564045424532250829),(688,1035946125621051539),(689,74961739721824905826025586),(697,986375740105891990),(698,70729023424472431599960202),(699,76171514199764863985188979),(701,123705729720467),(706,16644882547),(710,74962256293718162583183475),(711,126457662562382),(712,6789122482487205904498),(716,837770697506103411),(717,5866762742107396874299),(720,240188176272914189469111025689),(722,4888640139939974774716667598012592),(724,788217906391654539),(725,8486466158039661658246),(726,123155504037921),(727,120411020517523),(728,224853617901608),(729,3481969),(730,69521019991605481246343283),(731,3547451),(732,34155733468823776454246414),(733,981902925864427635),(735,9298280537012527595635),(736,136350045986846),(738,123155906756641),(739,309519165923789306921090285597),(742,3514655),(743,3547423),(744,1040449725315334286),(746,3187015),(747,871585958027008451779867836448),(748,788217906391629963),(749,950361787097858163),(750,27808651527870649867649038),(751,3383599),(753,62871780463815627174445190),(755,3547439),(756,11142761248908380553254),(757,103916399558813),(758,3383611),(759,43223045924703183296651290),(760,32644945066126123295170586),(761,2842939),(762,37782916774041237999403034),(763,981902930159394931),(764,1121530461929537689),(765,309519165923712734181814820878),(766,8302003222002040750194),(767,569518312461471699435135221875),(768,1040449723973034098),(769,87421711687819),(770,1040433230896291990),(771,11879653526),(772,3481935),(773,557139818393957665187208216715),(775,1085491220020134095),(776,3383639),(777,3383643),(778,534855082268526168386226962446),(780,8043618172539877081231),(782,623997044287575774020696080499),(786,3023201),(787,1040450275608510671),(789,37782326473739374294351901),(791,36271648864101102147436584),(792,76171514199764863649734771),(793,267427390608980068933149515790),(794,3481963),(795,67707963312575267686416417),(796,837766849215406195),(797,2482463),(798,1135041810433212531),(799,33853944816845430664527916),(800,64986551913254707258335368),(802,37783101309053563100954672),(803,1135030266030686301),(804,64987289796530653948436616),(805,34156139369260889183739936),(806,34155991763778151293124625),(807,1121530462063730841),(808,121510599155912),(810,8486488679886492393677),(811,1058473471284396146),(813,3416445),(814,981904029939548275),(815,69521389070625237620080840),(816,71032915230467807507587206),(817,87421711687815),(818,1085495068377948360),(821,1925244),(823,123155772473377),(824,1040432680737693849),(826,1013428676904345745),(827,67706302975003145121497238),(828,131955220553809),(829,1040449725517127830),(830,37783101309046414865981457),(832,1121523865665241272),(833,1121520014622720153),(834,76171182131349388753494155),(835,986407080079573106),(836,9187564045424129581225),(837,8634058125027579355278),(838,4746653365566915461945483857084550),(840,8264938578374802260001),(841,91270136619122),(842,56826413324833400894414988),(843,8671005660219421614219),(845,616566985831266862540575596744),(846,118210050646150),(847,8523409193480435769459),(850,11142617126028152455182),(851,279803768576604364068803043350),(852,136905574064281),(853,94909310897861870236352559),(855,9187518998982965002393),(856,594279228978066643760893263987),(858,788217356501565579),(861,7932888169051407433874),(866,9187564044875044659314),(875,2072666),(879,4462655062553777987662172801679512),(880,537328847096122236276697055372),(881,1135011022429913265),(882,1013428677307007133),(883,75264524615082321613398130),(884,75264524637605818181296335),(885,1013430876867133593),(887,932341891634405515),(888,136354878177310),(891,1139543210769096880),(892,725166959570427995),(894,72845455256526777952116872),(897,1013428127752511641),(898,968376186211197043),(899,136904768675993),(900,67707483562114764608946209),(901,117661905674386),(902,126456320385082),(904,338961783775439309504417518279258446848115),(905,128658296430698),(906,72544035652047388184043720),(908,1040450275608486038),(915,596757829619378413292138127536),(917,14832836817),(918,113813011112078),(919,16644882646),(920,3383583),(923,119311441690777),(930,977397681265098894),(931,119310837670039),(932,116562259992721),(934,2031846),(936,10551947470165694996494),(938,118208171557006),(940,132506722082992),(941,118211527385238),(942,8892366588004559020166),(943,1364608281359892494),(944,9335137988668561154249),(946,127558852821167),(949,37782916796570231252451357),(950,1085491219751624864),(951,1013428124329910414),(952,968361891486449817),(953,87971601793177),(954,932341340871843994),(955,1292586425543950368),(957,3514721),(958,1121520016233693344),(960,24181431311148993462222862),(963,3416379),(964,4612208486017445355549),(966,1040449725382910154),(967,139103322218696),(968,117658348314654),(970,127005539819670),(971,2892119),(973,136901144289430),(974,932333094467510411),(975,932347937941610635),(976,8671005660219421368459),(977,87420973473870),(978,102815008776326),(980,932341340804694166),(984,3383631),(985,279803768576604378913216659487),(986,3416411),(988,70730683825120790760251596),(989,24181431293125797785845777),(991,127005338452110),(993,8855450584058294812829),(994,972895731307430035),(995,118211795427475),(996,75263491412736369298186390),(997,1139534415279677585),(998,1080987070167130256),(999,94905289007684416478355482),(1001,8634058125027579117706),(1003,968361341596418201),(1004,833263249520951440),(1005,65289669010057027776749704),(1007,11142315338119445266446),(1008,120407194820742),(1010,8633913992245169733770),(1011,932332543839166602),(1012,132505379938511),(1013,932333094467453063),(1017,3416427),(1019,8302003220902327795859),(1020,8486470663288824971398),(1021,1013428127551529110),(1022,13577366650333239574576),(1023,1040449725315760270),(1024,1013431426891849943),(1026,118211594215559),(1030,123709622509772),(1032,8043730777923791315082),(1033,136904298930380),(1034,102261762416683),(1035,121510196510920),(1037,9187577558973267247304),(1038,616566683083077915697698963595),(1039,8633913992245169840270),(1042,1035925782508257414),(1044,132506252378321),(1047,123709555318944),(1048,123709823721632),(1049,1013397337668722827),(1050,66496823744058005491163275),(1051,932353984919879819),(1053,118211594494102),(1054,1884275),(1055,1058442131310518414),(1057,127007620407462),(1058,1121520016703504534),(1060,9298244509318241820880),(1061,73752592532275843088703636),(1063,1121528813870252208),(1067,29319698112917294823981070),(1068,127008761061545),(1069,12765709902292852490266),(1070,62871780463815627778539664),(1071,114363102093451),(1072,1121528812259319953),(1073,132506655146153),(1074,1035925232752582790),(1075,118761685926023),(1077,8486466158589753508040),(1079,123709823778849),(1081,136905372663977),(1082,75264635363109005894017224),(1083,1121520017039089872),(1084,1562802403186180128),(1085,130307229155533),(1087,14161477779),(1088,27506087995559712257204238),(1090,136904701657257),(1091,37783212016548400826384464),(1093,127008761307271),(1094,1121530463808970968),(1095,6775032974612055878588697816588302),(1097,118209849499795),(1099,1080992019110232231),(1100,118761685950611),(1101,74961665925842512922607814),(1103,136904768463029),(1105,1121528814205984976),(1107,12322785372643577421855),(1109,10671546506),(1112,119861331779735),(1114,981886983818403975),(1117,76171514199766513923891408),(1119,14429642890),(1120,1040449725516660871),(1123,4482848325663525781442146834940040),(1125,10551803340134145040398),(1127,584378731421040985658298343599),(1130,968361891486376071),(1131,1878069771875745852),(1133,118211594018951),(1134,846779545692643475),(1136,118761685827737),(1138,127008023134343),(1140,1040450275608019079),(1142,63475173277808086433841299),(1143,101165808476307),(1144,1085491220020101280),(1145,1085491220020125856),(1148,9298244509318174679241),(1149,1040450275608092807),(1152,1121523315238314134),(1153,66498483964537087903039633),(1154,136903762043084),(1155,1121523315976560841),(1156,127008090284167),(1157,8560329705974532849870),(1158,136903761952921),(1163,101716906614956),(1164,139104932921525),(1169,139104932790453),(1170,85221950218374),(1172,136904701575337),(1173,4564076983260720467581598351704078),(1174,7969754636150751019153),(1175,797232803033186448),(1176,1121520016703463627),(1178,1121528813870031014),(1180,136905573990553),(1183,932332544577454225),(1184,1044962122311327951),(1185,963857191877664907),(1186,1121515068766748853),(1187,76473745650164372164190415),(1188,932356186828841099),(1189,8523382168583599734931),(1190,1121523315238363289),(1193,9187564044322335940742),(1195,136904768684185),(1200,114363102224523),(1201,1058460275534078091),(1203,9298244509318241714379),(1204,9187564043225576104141),(1205,1058460275534569670),(1206,76171514199766512648708300),(1207,62871780292669494613074056),(1208,1013430876665798801),(1210,34156139369260888915304480),(1214,1040449725315375251),(1215,9150666051479267909830),(1216,136905574113449),(1218,87971601793171),(1221,1139547610023592096),(1223,1121528813870399686),(1224,1121520016837714127),(1225,1121523865262686420),(1227,2031830),(1228,87971601784974),(1229,118761685377159),(1232,116008611299462),(1233,116009685147786),(1235,14020088505352482938909),(1237,1842004685268148230),(1238,123709890822301),(1239,1013428677374443677),(1241,1085463729074946190),(1242,932356186829086859),(1243,981904030141407378),(1247,1013430876330262673),(1250,94905289007702009469853725),(1251,1008923428546789520),(1253,9187564043226247192749),(1254,1360178899908419598),(1255,8080651300866537078923),(1259,127005942472854),(1262,1040455773166624934),(1267,118208238706842),(1268,87421510336650),(1269,101166211129482),(1271,1121528813870399654),(1273,576949579437753854169768378502),(1274,1035947225669755014),(1275,1884247),(1276,1884374),(1277,927828394320977935),(1278,13577312602188029493265),(1279,123155906691105),(1281,113260301246479),(1282,788217906391597191),(1284,96217938935951),(1288,995415378779332754),(1289,326707630253518696933628729457309870325900),(1290,6862977020473640075402),(1294,1085495068646342832),(1295,101716973633686),(1296,118209849327775),(1298,968361891486474387),(1302,75264155684704447117074579),(1303,69521204589669852747317382),(1304,9187577554024525258919),(1306,968383331963191431),(1307,264946674421302480245042307086),(1308,510083890325488161882828259462),(1309,8892389088408227872910),(1310,1753203),(1311,123709286916241),(1312,127005942481071),(1313,1053939631262097546),(1314,12987016787981905813536),(1316,986402681496264843),(1317,65289410557456870878118033),(1318,1085491220020134100),(1319,12765628834750780792858),(1321,127005942267950),(1322,131957033476281),(1324,8043694749126906568850),(1326,4746653366473757432139193024839814),(1329,106390084321065885076414496),(1333,74962256293718159898493070),(1335,1013428127618662560),(1336,1013430327178756256),(1337,87971601817747),(1342,4746653365566915461945481910894726),(1344,720663362090942603),(1346,828758549375107210),(1347,139101912785034),(1350,113811198722191),(1351,128658095644851),(1352,1013430875927601309),(1353,87421510377614),(1354,12766200861180406939674),(1355,138544975421531),(1356,1040432679663845514),(1358,10268893322),(1359,1013431426757615773),(1366,12349202567),(1367,136903225057464),(1368,93469629595694),(1370,118209849475219),(1371,127005942497455),(1372,16711622828),(1373,101167217819795),(1377,12322780866295170981919),(1378,131951059410991),(1379,321263112565330333312722423503567937839244),(1381,837770697841623155),(1383,8523413693231168536719),(1385,1121530463808970936),(1387,34457669766817254902169618),(1389,8486515704233438339277),(1390,1013428677642551441),(1391,1013430876934668495),(1392,12765583798204147130397),(1393,1121528813467697312),(1394,66498926925102680015872140),(1395,123709823328401),(1396,9187491980133442781341),(1397,1121520016233332893),(1398,9335174032310597722319),(1400,87421711761561),(1404,12685058214),(1406,86441553765684210439553055),(1407,1121520016166199441),(1410,9187564039927443488925),(1412,136353804320784),(1413,96218610016398),(1414,113259361722383),(1415,104576695564622343550132250),(1416,9298140877039728304144),(1417,8265136755452319170704),(1421,1121528813870317752),(1423,37782510941182860168790047),(1427,1053967118582825098),(1434,119857237205085),(1436,1753209),(1437,98967926169768),(1441,8117414155483744403483),(1443,66497856833785376934101131),(1446,968361891486384273),(1447,8523364149783822516363),(1449,120407261962387),(1450,932332544376094859),(1451,1040432679731060874),(1452,716158662213771398),(1453,113810192195719),(1455,102816350814342),(1456,65289853522512868277403784),(1466,4462655056206179551408873255616652),(1472,69823398966410836710670470),(1473,70730683838633239379574991),(1476,70730204160229230425260170),(1478,127005002678318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b61fb83e71341 0x81e36681f90d71 0x1c521a4c49b0b89 0x1d241c6838703ea) (w 0x20414c83f706ca 0x1b02096c12d01d6 0x15ac18686ff03f2 0xfdc1d280ef03ea)) (q (w 0x225c10541f58756 0x7e4388858c83f3 0x9dc1e983f703ea 0xe341c385c50756) (w 0x1a8c1b2838b0e92 0x204096831d020a 0x654196832b01d6 0x35c1fb83e70016))) (q (q (w 0x45404b872e81d7 0x4b654e80eb01ae 0x9dc42183af05c9 0x130c19484f503c2) (w 0x7cc5c44195802e 0x6541df83c305c6 0x35c096800b002e 0xf2a096c9a301d6)) (q (w 0x1c241b3419588d2 0x14195832f032a 0x20dc0b64195831e 0x1438489ff00ba) (w 0x5b20f9c05f031e 0x7ca025c04b00aa 0xefc1ea818f092e 0x1560ca89b71422)))) (q (q (q (w 0xe94077831d040d 0x1c2c351894300aa 0x15606b80eb025a 0x1bc2b780010d99) (w 0x19a44da86d30d6e 0x12044a486b90d96 0x3ac1e1870b00aa 0x3bc351812d01ae)) (q (w 0x3ac365856d086e 0x41fd845c8003 0x3ae0d7883480ab 0x15a41e989390db1) (w 0x1541df86cb136e 0xfec06b801f022a 0x14dc35c40018002 0x63c02584cc803f))) (q (q (w 0x12542238a108097 0x156000811101ae 0xf3c08ac3c1086d 0x44406b8055136e) (w 0x15b41d740558002 0x408886ca825b 0x12042c983c2832b 0x1b6c37c8644835f)) (q (w 0xf0c36684bd003e 0x4b436a86d30352 0xda435b82710e16 0xf441e784970712) (w 0x206c036412d82b6 0xf3c1e985ab00ae 0x18e4146406d8016 0x90c40e826514d6))))) (q (q (q (q (w 0x1b43df81d90402 0x6bc096800b0e16 0x125c0c28181032a 0x56c1c483cf07a2) (w 0x44402a83830716 0x15600080d7021a 0x1b6a036c115077d 0x1b4c36a86b90b8e)) (q (w 0x12f408ac68f0d9e 0x35c088870b06d2 0x3f402a8603033e 0x6bc0ca856d0002) (w 0x4b600080d70222 0x35c09687cd00d9 0x1b6000811100aa 0x1b4096c8ab0001))) (q (q (w 0x12343cb83f280db 0x616206867e8303 0x1224323893f0061 0x6141f986110c3e) (w 0xf0c0c4818f097a 0xd94524885f05ce 0x3f402a83a501de 0x35c0888091032a)) (q (w 0x154367800100da 0x408680d70016 0x2c24446867280db 0x1fa41e783d30ade) (w 0x24fc5884185871a 0x184430f84890c8e 0x1284446840b07e6 0x12f417083d3031e)))) (q (q (q (w 0xf0c1df818905ce 0x292442f83651162 0x35c1d280ef030a 0x65408880fd00aa) (w 0x4096809100da 0x12f454b85a080db 0xc7419583c30d9a 0xb9c0c04185874a)) (q (w 0x6141b1836706d2 0x2942d6867f081a 0x3bc096809100da 0x3f402a80d7074a) (w 0x1b3c0ca80010222 0x189427d400180aa 0x95202ac37b0ffa 0x382036c481094a))) (q (q (w 0xb8c23680a5876a 0x3be073816a81af 0x1c62096c3f513e9 0x24140c0c6270002) (w 0x6020cac969030b 0x120427c41af883e 0x604395878c83e7 0x60420b874483eb)) (q (w 0x3c407941f985ea 0x2c340d3818a81e3 0x12c427440f380d6 0x185c30486351586) (w 0x1b9c3a642078642 0x4f4221885b0d9e 0x12f436d420b8d46 0x13840fe820b04ab)))))) (q (q (q (q (q (w 0x99651f88768417 0x216c33e86cf0cd2 0x1d3425e851f0db6 0x27e4070820b0daa) (w 0xd3c351813d040e 0x7f441e86d1087a 0x69c24342078642 0x110c33e86690417)) (q (w 0x9540fe84e1069e 0x20f4368856f0d96 0x2d62138c6d5040e 0x109c2d6428d8cc6) (w 0x19a422a81e30c2a 0x1b9c079828d0d9e 0x15bc36581110ac2 0x1b44117834f0e9a))) (q (q (w 0xa361ef828c81e7 0x156c36d80f30885 0x20f4270834f04e2 0x3ce103832103fa) (w 0x13840fe844304a9 0x24a40e24207869e 0x141428189051246 0x134c15785be84e3)) (q (w 0x134c0ea8657061b 0x116429785dc8653 0x1a8c09e868f00be 0x19e4131432d8d72) (w 0x1b3c0f485c508aa 0x1394172832d0f86 0x9c436d84f1087a 0x120436485010daa)))) (q (q (q (w 0x60406a8a030b2a 0x1b32131c507120a 0x98e131832d8b26 0x10142ed863d1461) (w 0x120413181110802 0xca40e28507120a 0xcb2131c59504e2 0x1b3c33c888708aa)) (q (w 0x1454262854b10f6 0x2c6c2c1857f0daa 0x9c436d84f10302 0x70e13182ab0386) (w 0x16b4539850f1701 0xca60c7819f0b8a 0x18bc351822d114d 0x92412584550b36))) (q (q (w 0x14742ce859f02e6 0x16cc32d854b0526 0x188444f857d0f62 0x1314347861f0c46) (w 0xca44ba876b091a 0x1b543c686c90cf2 0xd1c19e83430696 0x241421386cf09fe)) (q (w 0xaac0e18409083e 0x165435c826304f2 0x8bc255857109e2 0x5ce13886db01aa) (w 0x3c18280430005 0x1a9c2dc8857018a 0xe1b8807b0f66 0x83a007c0830319))))) (q (q (q (q (w 0x10e1dc840705d6 0x1a8a062c3ad01c9 0x39633f8669032e 0x28e20cbc10b1295) (w 0x4fc004800707be 0x106427b41c3820e 0x944286422d8302 0x98e55d8aca84a3)) (q (w 0xff4040880d0745 0x25fa138c36706be 0xac4357427985ea 0x604213858c860b) (w 0x14ec0f881268653 0x7c607184210362 0x1a4a19ec4311359 0x63c512434383b2))) (q (q (w 0x1b9419e83ca868f 0xd2e55b86b6867b 0x29ba0d8c1b10679 0x7c401d82df062e) (w 0x42c107403b8a76 0x4ce0bb813283e3 0xcba19ec1770585 0x294508432f82ee)) (q (w 0xd7e5828ae2814b 0x19ea1b3c389128d 0x273a1b8c1810cba 0xbd40c08137079e) (w 0xd5a09bc437147a 0x10da168c9ff05a2 0x4de09b8383907a 0xe1e0fe85930da5)))) (q (q (q (w 0x15ac51e87ff0da1 0x1ab21d1c4370656 0x1e4400686b3035e 0x199c35085650ad6) (w 0x1a3c1c38192801b 0x2b1400686b90cd2 0x20404880930d6e 0xfe2006c137086e)) (q (w 0xe8a0c9c2870556 0x142d5400d801a 0x15042c243878656 0x7641c3812d0752) (w 0x1cb411080010bb6 0xcac0028093136a 0x4b60068137086e 0x88416f82eb04e1))) (q (q (w 0x42da42218656 0x154c21b80050442 0xa0c11c4271886e 0x29540dc829f02e2) (w 0x413b89410652 0x2441e7859302b6 0x1e341108081008a 0x11743ff818103ea)) (q (w 0x340a6812d04e2 0x4dc21b832b0012 0x1b2a006c5890b2e 0xa2c472412d8ade) (w 0xe944404137894a 0x6e60ec8934829b 0x88608381f3041d 0x120400b85950855))))))) (q (q (q (q (q (q (w 0x90c48b82a2802f 0x75c0028a15143e 0x75c00b82090546 0x5c0898a3c802f) (w 0x85c2d140178902 0x20543694209859e 0x7600e800a842f 0x1d4211cc4f30c95)) (q (w 0x2232138c4550eee 0x275a141c523120a 0x96c267428b8c0a 0x1b3409e86b8853f) (w 0x40c0168260827b 0xcae21381e68653 0xa3e20b8a9f051d 0x3b60768b610801))) (q (q (w 0xce21281030065 0xa920b3c42102cd 0x642dd88db07c6 0x20c337810f0ae6) (w 0x61c0088167070f 0xe1a0b3c18f021e 0x63c0b382610842 0x101a008c011021e)) (q (w 0x62a0b3c4050cba 0x460c7810f0022 0x2e605f83450171 0x1c0b3859709dd) (w 0x62a05fc2fb021e 0x34e087818f01a6 0x1b343698375146d 0x1e8c35c86690daa)))) (q (q (q (w 0x23cc35b8ac500d6 0x62c2d680e1012a 0x1c0c788d50fd6 0x12040698011021e) (w 0xbec2038233012b 0x101205fc0bf021e 0x107c2c240d3821e 0x20c00d85ad01a6)) (q (w 0x43c0c580bf0022 0x6743474011831e 0x4404a40bf8cd2 0x392008c011086e) (w 0x11fc23540958a32 0x34e00885c5099a 0x63c06988010935 0xcac21b40d390de))) (q (q (w 0x67600880d30b8a 0x3040b881eb0155 0x71417987da8157 0x8ce033806505ca) (w 0x8cc130c99b0175 0xca4092812b01d2 0x27fc081802d033a 0x63c06985c5099a)) (q (w 0x63c24240d38022 0x127423f89ac833b 0x440c7819d13fe 0x26b40178260833b) (w 0x6742e280e5093a 0xd22017c011031e 0xca0cec011031e 0xce24e89ad02d2))))) (q (q (q (q (w 0x4ac09280e90465 0xcc4ff802d0652 0x63c017819d0206 0xb4076402f8022) (w 0xbc0c883570206 0xbe0088007031e 0x1bf412d82f70389 0x63c01680c10206)) (q (w 0x27fc266873700ce 0xce008802f0842 0xc0c0af80ab1559 0x30412f8007000a) (w 0x19c0c780bb010a 0x35c01989ff099a 0x34c00388db0b76 0x63c01680bb010e))) (q (q (w 0x27fc266873700ce 0xbe008802f0842 0xce2e280950321 0x125a017c011005e) (w 0x27fc1ab8421135a 0xc5c008818f01ca 0x105c2024085805e 0x21401685c5147e)) (q (w 0xbc00880150026 0x44c47485848027 0x28fc20b88670756 0x63c0c880e5072e) (w 0x2cea00ac02f0022 0xb6121824503d6 0x11a44d680a507fd 0x1c074815b092e)))) (q (q (q (w 0x10840818125005e 0x3b4009818f002a 0x63c00a81030842 0x1b6200ac013000e) (w 0x1b442e285670562 0x4c081812b11d2 0x4400a818f0b8a 0x109c2b386d8810b)) (q (w 0x21417d86d1010f 0x29600880150b8a 0x542e28103080d 0x21c04240ab8022) (w 0x21e00880150b8a 0x34e25e85890cb9 0x127c1a983210d99 0x1ac00c84df097e))) (q (q (w 0x1b8c16d80b9037e 0x5b436980e709e6 0x63c1da815f0902 0xc4c266801306d2) (w 0x1d243648345084e 0x27fc20d83930daa 0x21c36880050db6 0x1c017872b01a6)) (q (w 0x21439b80a50156 0x33400880150b8a 0x171404284270db2 0x1b42009c011002a) (w 0x109c36c85670c02 0x5400985c5010a 0x197446040198022 0x165c2b380190da2)))))) (q (q (q (q (q (w 0x1b6408180070026 0x542e28085084e 0xed424840138022 0x159c36882fb080e) (w 0x1b6408180070b2e 0x1714042841b084e 0x33a00cc011002a 0xd140098019019a)) (q (w 0x1cac21387370db2 0x542e284cd010a 0x63c0028011005e 0x15940ff86d88023) (w 0x1b8a009c5c5086e 0x174075817101ce 0x11a40c786ea802b 0x6600980950026))) (q (q (w 0x640c8823d06ad 0x63c4f340138026 0x4e00980110fc2 0x57406d832b074d) (w 0x158a00cc19f0026 0x101c20788ef0972 0xe9c2138019041e 0x3fc337818f0116)) (q (w 0x57406d80d9033e 0x81c36940198026 0x63c00c818a805f 0x63c3b9819f01fe) (w 0x1f40c54019833e 0x67c07f866f0032 0x1f61058019831e 0x2ec05e81ed0079)))) (q (q (q (w 0x21641d82e4807b 0x21e00883470015 0x21c0a087710b59 0x6600c818f00fa) (w 0x125c07085271359 0x256406807d8dca 0x3fc381875b102d 0x2ae05f867e814b)) (q (w 0x203424b8095014a 0x159407040a5831e 0x2fe0c78a6e8173 0x10840a08063051d) (w 0x11d4512849d0016 0x2042031c011031e 0x1c0c3b78187009a 0x63c026c0ab01fe))) (q (q (w 0x33403180be819b 0x1f5c4798a1280c7 0x2fc23a80a4817f 0x5043ce8a81008a) (w 0x134031818f010e 0x13600c8013031e 0x28fc1d383ad1699 0x108424d8421031e)) (q (w 0x38424c4063831e 0x21e17781fb031e 0x1074406833f0079 0x153c24d8011031e) (w 0x18c0c780870116 0x18e0c78b4c807b 0x28fc03181090f89 0x4c01e8391101a))))) (q (q (q (q (w 0xb0a00cc04d0032 0x1f201ec0190a32 0xd5c2108013031e 0xf600c803d01ca) (w 0x1b4a026c3ab07f9 0x76c0b640638902 0x292c05882e50682 0x38c07d818f0a76)) (q (w 0x1b4c0b784b280fb 0xb9c0f380878902 0x1b2436686b906d2 0x109c35180130d9e) (w 0x101c00c803d0b8a 0x1cac1a2816d01b6 0x3ec071807d0e6e 0x27fc26685c5031e))) (q (q (w 0x171203ec019007a 0x2c600c80a58656 0x1adc5018a3700c5 0x18640e88247049e) (w 0x11c31b80e7023a 0x1b3435c85c5031e 0x27fc266805d0d92 0xafc0fe8048817f)) (q (w 0x2a5430d80cd8b6e 0x226a067c52b0da6 0xb2c3a680cf074a 0x1ae41b480b1017e) (w 0xe4c3518013027a 0x27fc008807d0016 0x1714213872b084a 0x1832058c019007a)))) (q (q (q (w 0xb2c3698351019a 0x1b3435c80bf0902 0x79c351813d0d92 0x1cac05882e705fe) (w 0x17141b48425084e 0xf403e800b0026 0x1002058c0110032 0x21c00983b5020a)) (q (w 0x1ae42e2836905ce 0x4c36786c90d9a 0x6401e807d0d46 0x23842e2407d8162) (w 0x1f40588019007a 0x20f41e481e680fb 0x21e00c85c50836 0x21c02dc10500b5))) (q (q (w 0x1f417082e3073a 0xf600c803d0b8a 0x27fc2e2805b0e91 0x1b442b5803d0032) (w 0x27fc1c087370302 0x16e00c803d0b8a 0xeac036c41500d9 0x3940d8835680fb)) (q (w 0x6401e805b0716 0xbac00083fc807b 0x23435b405b8ff6 0x2c61dc8400810f) (w 0x71414284db12ad 0x2044b78035006e 0x27fc26685c5031e 0x2c07d80b0817f)))))))) (q (q (q (q (q (q (q (w 0x44070852d017e 0x63c28d85c5084e 0x33615981c48163 0x38c3e381270732) (w 0x193a067c42701f6 0x2fc02c896d0aba 0x2184067800b12c6 0x4429984790c3a)) (q (w 0x171421389ff099a 0x2fe058818f0a36 0xdc32481050bfd 0x2c405f865f05be) (w 0x109c4ff84cd0022 0x2c60c7851b0b8a 0x100417280db1205 0x2fe07d80e30f8e))) (q (q (w 0x89c07480af05c9 0x540e2817514b2 0x2f401a80370dc6 0x2c384805d12de) (w 0x27fc26685c5031e 0x3ec02180be815f 0x1b8c30c80bc8087 0x33e02e804701d6)) (q (w 0x30405d86190029 0x41420282ff0622 0x10c00580af00ba 0x2c441e84bd0a5a) (w 0x27fc26680130022 0xf428d85c5084e 0x563a68019031e 0x1b8c05e87950145)))) (q (q (q (w 0x36c06e816b0512 0x440c78401024e 0x3ec0048015007a 0x384195801901c6) (w 0xb94033833b03ea 0x543e3801308f2 0x28e2128a4a8087 0x13c42f880410d6d)) (q (w 0x1b4c1988321069a 0x1b3409780090902 0x1ae436c85650d92 0x5d4213897d0596) (w 0x10c03380bf02da 0x4c0c780a305ca 0x543e380fb007a 0x108401d404181c6))) (q (q (w 0x440c7804113fe 0x3ec0e980fb0032 0x1a7c02f403b8032 0x4c0c7849d01c2) (w 0x540c0803d0032 0x79c16c85448083 0x60407084e508f2 0x10426680150026)) (q (w 0xb5c06740438032 0x3a409380470512 0x4144968401076a 0x133401e8013031e) (w 0xec020800b13fe 0x28e02180110032 0x1ada026c84b0099 0x8ac057c5f104ae))))) (q (q (q (q (w 0x134172834d09e2 0xc841488289024e 0x88c36982d7038a 0x2f42408035006e) (w 0x4bc30c82cb0176 0x63c0b6804b008e 0x4c36686b9007a 0x17400a81810d92)) (q (w 0x1334008803b0016 0x10c00c804113fe 0x7ac09540478146 0x2f2026c0350182) (w 0x7143718229062a 0xbc4172804d05ae 0xf40c78105080a 0xec005805d002a))) (q (q (w 0x39c02189ff0022 0x104266804701d2 0x89c563404d8032 0xd401b81c505ca) (w 0x18dc30c80bb017a 0x11c07380e9009a 0x27fc005805d0086 0x440c78041099a)) (q (w 0xec01e80190026 0x5d430c86e08083 0x27fc266818f0c6e 0x19440fa80b88087) (w 0x109400a803d0086 0x17421386d90026 0x1334008803b0016 0x64020842113fe)))) (q (q (q (w 0x13c412386328087 0x12041a684e70da6 0x1b2435b856501c2 0x1c24028807f0c32) (w 0x1b3435c803d00d6 0x106c21282e50026 0x2c02e84270db2 0x27fc26680110076)) (q (w 0x11e00c80410842 0xc8427880af0a21 0x12c369812f069a 0x1b34070848101d6) (w 0x1b244ff84cd00ba 0x47411182d70aca 0x13dc05d80bd006a 0x17402182cb008e))) (q (q (w 0x1ae400582e50db2 0x109421384cd13fe 0xec02084210836 0x640098011031e) (w 0x640198015007a 0x5aa00ac4910027 0x100200cc0e705a6 0x165c08283b50656)) (q (w 0x2c0a5816b01d2 0x63c03282d50d2a 0x13342e280130022 0x52019c01513fe) (w 0x4144964015814a 0x640e289ff002a 0x4c2e284cd0296 0x231a00ac033031e)))))) (q (q (q (q (q (w 0x71401a864103d6 0x3ec071801902da 0x63c00a800b028e 0x13342e280130022) (w 0x31200ac03313fe 0xd417281c504de 0x51c07d80e31496 0x19c00587370c92)) (q (w 0x27fc019801500ba 0x440c785c5099a 0x79c24840158026 0x45c0c880e5072e) (w 0x6600a8013031e 0x1a8c19e85190029 0x20bc2cb80948067 0xcc1ab84210936))) (q (q (w 0x4c00a80190cfe 0x68c0094015831e 0x5200cc015031e 0x440c7801302fe) (w 0x36403440118032 0x2c068826b038a 0xedc08484008027 0x660bb80c2802b)) (q (w 0xce56984391635 0xfc425183d715c9 0x1ada01ac0650732 0xcdc35b403b9366) (w 0x10601689d6807b 0x2902021c2b10ce1 0x52447640478562 0x12e1dd827501f2)))) (q (q (q (w 0x1363668afd0d91 0x1060ec828b0081 0x1b0a028c1e70979 0x1b4a032c6bf161e) (w 0x564032807f84f6 0x5ec2e487b50902 0x1adc03d8051027a 0xd3c2558177041a)) (q (w 0x444cb406583ce 0x1963668065012b 0x1ae4106807f0d6d 0x1fe0f384810956) (w 0x126c23b88f91359 0xb4402f839b0932 0x79c240807f031e 0x196366806502ee))) (q (q (w 0xbd439380ad10b9 0x1fe1c481f913ba 0x105c03f8b8311e1 0x1b2203fc38902c6) (w 0x1a2c3df406580ca 0x28e059800b0126 0xc74035814d1135 0x1e341b282df05c6)) (q (w 0xa82052c2f50f72 0x27445f82b7026e 0x2c9c25d80ad04ba 0x1084479872706aa) (w 0x12041c481f900fe 0xe5416082f50302 0x19a40cd86ce80ff 0x1fc052838d0db6))))) (q (q (q (q (w 0xb0420480a30d6e 0x12040bb818105ea 0x1ae40f3805100ca 0x14604a86cd132e) (w 0x602032c0410d6d 0x9ec031407f84f2 0x1ae436684ab0092 0x1b3a04ec1e70d92)) (q (w 0x7e42e88365098e 0x9b4369821300d6 0x60417a807f0812 0x79c59c80490956) (w 0x1b6435c813d0d9a 0x3ba028c09d00a2 0x14c02e894315f2 0x1f943df8041049e))) (q (q (w 0x10604681d90486 0x122a028c09500a1 0x116a029c36b08be 0x65c005405d8826) (w 0x2a03fc88b001a 0x12c005408d84c6 0x1440f384368097 0x6c44df80e480a3)) (q (w 0x10ac35b409d831e 0x29636b86da8147 0x2be4d68a9f00b5 0xe14151823f0059) (w 0xb635b811303ae 0x80a058c0b30d6d 0x235c2e440b389ba 0xe2428980b28173)))) (q (q (q (w 0x146028874c8167 0xa7c05dc9190389 0xab205ec4cb0ab2 0x2f41c9830b0832) (w 0x135c10840bd8996 0x3c403c817c817f 0x224a03cc13b1356 0xe640e240c18556)) (q (w 0xcdc12881c4818b 0x34e1b480cf8d8a 0x1ec431485cf111d 0x2c2c0e240d78c3e) (w 0x108c27140dd907e 0x18f420040e78aee 0x3a62918283120a 0x1662075c4230925))) (q (q (w 0x9dc05e40ed855e 0x14c431540bd8b0e 0x17e2077c78908b2 0x20c41d040fb882a) (w 0x7440f40ff8932 0x763ba809b04ce 0x8b2081c24d00a9 0x11844d341058a66)) (q (w 0x157c3be410989e6 0x135442441138712 0xe24374869b092a 0x4760eb86b6822f) (w 0x972050c22f0141 0x76435b4125845e 0x22604486b6824f 0x1ada095c23b0d6d))))))) (q (q (q (q (q (q (w 0x26c35b40938126 0x4de12986b68137 0x178a09dc2010d6d 0x8bc0ef4147845e) (w 0x52e11787d88293 0x20920a6c22f0a79 0x8bc2a14159845e 0x57e50486b682bb)) (q (w 0x1ada0b1ca8d0d6d 0x2a1435b41698f52 0x5b6117895282d7 0x1ada0b8c4d90d6d) (w 0x1d9435b417793e6 0x65e46786b682ff 0x16d20cec22f0799 0x8bc26841a3845e))) (q (q (w 0x6fe34286b68363 0xfba0e8c5d90d6d 0x8bc5c041d3845e 0x76634b86b683af) (w 0x21920edc4570d6d 0x19dc35b41df845e 0x7b6117892e83d7 0x15820faca3b0d6d)) (q (w 0x1dd435b41f9845e 0x8061178a4283f7 0x1ada106c27f0d6d 0x9a435b41cf839e) (w 0x84633086b6841f 0x1ada111c31b0d6d 0x16a435b42278aea 0x87e10f86b68453)))) (q (q (q (w 0x1ada115c22f0d49 0x93c35b422d8d76 0x8ee37786b68467 0x1ada11ec6b50d6d) (w 0x8bc0e1423f903e 0x8be1a186b68387 0x1ada0dcc1b90d6d 0x1a4435b40438086)) (q (w 0x91650286b68487 0x1ada00bc0170d6d 0x34c35b4047808e 0x37606e86b681a7) (w 0x1ada076c0ed0d6d 0x7435b40cf819e 0x93638286b6803b 0x1b2a020c0410d6d))) (q (q (w 0x21e4527424f8022 0x94e07088f284a3 0x19ba077c52f01dd 0x6cc1cb40f781ee) (w 0x63c574809c8367 0x1b944c88aea813b 0x65c29442578352 0x65e27f837f064a)) (q (w 0x44a12dc63f04f9 0x1252089c18f0022 0x5440b4425d8f1e 0x2c6c15a80cc82a3) (w 0x27402f40cd921a 0x98621b86cc84bf 0x63c0af80f70b59 0xdec19a40898112))))) (q (q (q (q (w 0x61207bc6d50cd2 0xe82131c2f503c2 0xb92133caaf105e 0x6a41af426985da) (w 0x9b60b2850c84d7 0x9be3f4865512d9 0x1fa41d8835908a1 0x175c21684a284f3)) (q (w 0x1bc213dc3690fd2 0x1243a6427d80a2 0x22ac0a8800a84ff 0x20f42404151801a) (w 0x73e11d81ce8507 0x1b4c33480550d99 0x8cc36786d50db6 0x13e400581cf048e))) (q (q (w 0x25c21b8219097a 0x9fc41e8283094a 0x1af202ac04913f2 0x372061c6c70186) (w 0x17140058087078e 0x62a119c02313fe 0x8cc107c089041e 0x154008818f03b2)) (q (w 0x74613981d083b3 0x72119c56d049d 0x76008818f03a2 0x8ec120868d0fa5) (w 0x10dc10c81c50486 0x27fc043830f0466 0x7643a6801d094a 0x7602a80230022)))) (q (q (q (w 0x21c06e82a90421 0x83c01189ff0b8a 0x1042664023831e 0x8c008818f13fe) (w 0x22411f81fa8083 0x7409380230082 0x150200ec055031e 0x154c20f85331132)) (q (w 0x161c2c981bf0016 0x120400e80170b0a 0x2a1c05b81ce802f 0x24c418040239026) (w 0xd941b1802305be 0x742aa8367038a 0x2112011c0170162 0x37a020c10b076e))) (q (q (w 0x1a041f082950532 0x2b7c29084db1036 0x113c2258449092a 0x1042d58adb0646) (w 0x100c00681190016 0x3b400b80b10046 0xd9c12e4023803a 0x154c02ac41f0a66)) (q (w 0x21e2c2801d0b12 0x154a044c0930015 0x21c20180890082 0x2c400e85850046) (w 0x25843054023802e 0x2c56f815b05ca 0x107c27c84b700b6 0x9f401180170162)))))) (q (q (q (q (q (w 0x29f43e94041803a 0x10602089f8810f 0x2c4044c4f90015 0x5c02089f90126) (w 0x17f405340418046 0x2de0f981110016 0x5dc14c86810e5d 0x15c19381691562)) (q (w 0x2dc2d5817104e6 0x8c020809b02a2 0x12400b801d0162 0x76162834a802f) (w 0xb92011c0510b81 0x1060758905128a 0x3ac482889905c9 0x160c1ec82e4816f))) (q (q (w 0x13ac0bb81350afa 0xaac02085ab09da 0x65c2c3809703ea 0x5c05b81628083) (w 0x1040cb8587147a 0x37600b802301da 0x15c01d81770175 0x162405885ab010e)) (q (w 0x304005403b802e 0x9b41b181c5064e 0xec19c841906fe 0x154a01dc0b1002e) (w 0x2ee01180170672 0x149409585790119 0x2ec28486f706fe 0x374058803b0126)))) (q (q (q (w 0x8c00b855101da 0x2dc2a9408d869e 0x34058800a8127 0x2ee06e808d0806) (w 0x9bc13680c10389 0x2ec04982e306fe 0x374046840301da 0x1542011c0170046)) (q (w 0x54402084030076 0x26c2c2809701da 0x8e00b834f0046 0x76c0e28165039d) (w 0x224043403b802e 0x1b61d9806c8083 0x1fa4136803d0389 0x10dc362827500da))) (q (q (w 0x1b1401d800b0902 0xf604b8481086e 0x1b600b802304fa 0x62c11e820d0375) (w 0x26c08887550a8e 0x42ab82e4810f 0x16ac0b483270a72 0x10401d808704e6)) (q (w 0x2c425280b302a2 0x26c00b84bd0902 0x5c011806d007a 0x14435140018092) (w 0x3c33188b4802f 0x3640a6400f821a 0x8e088875502b2 0xee035808b013d))))) (q (q (q (q (w 0x13e45a787e70ba1 0x1b2c240803d8222 0x5c3a685650ad2 0x26640cf40418db2) (w 0x63c0d0808b051a 0x21e119848080db 0x1ac4b5836904e1 0x28f40c2810505ea)) (q (w 0x1a8c36786db0d9a 0x161c14180410d72 0x1a3a044c4810b26 0x236037866915fe) (w 0x104049c1af1479 0x22624080890506 0x4a43a4896b05c9 0x48c07187c9006e))) (q (q (w 0x25c3d0800b01f2 0x27fc2668011031e 0x22201bc5c50562 0xc2044c4810466) (w 0x92c0de40318ef6 0x7243ef823100ea 0x7342f986aa80eb 0x1b3435c80c9018e)) (q (w 0x32c3c386aa8137 0x26c0bc84830b92 0x26e366813d0d72 0x12241bc831f05b9) (w 0x1dec321844110b6 0x17842f285df0f6a 0xb3c166809b00ea 0x1b6c27984550bea)))) (q (q (q (w 0x13e4005803f0ab6 0x4f4366856f0d96 0x1b4436982170d9e 0x10404b86b90daa) (w 0x22441e83830002 0x18ec3ef40758d46 0x1ac09e81c702f6 0x28f4131807f13ba)) (q (w 0x1ae4020800104ee 0x6412a407f8da6 0x84c03582630d96 0x1b4c03f84370d9a) (w 0x404480410d72 0x9a203ac0750956 0x1fe3a4836500b2 0x20f203ac0750d45))) (q (q (w 0x27e03a80410126 0x7c2fa40b1886e 0x12dc56f8453015e 0x4f427989f9083e) (w 0x1b5436982170db6 0x27c25e80010d72 0x2c4020808900ea 0x1b2c25e80c2815f)) (q (w 0x2bc21b8041035e 0x232058c075013e 0x1b6c36682130056 0x22425e80010da6) (w 0x1040d786cb0956 0x1d404f80af086e 0x8cc015c6a30162 0x2364fb824e80eb))))))))) (q (q (q (q (q (q (q (q (w 0x12e2e2800d0095 0x2c13a80f90f35 0x10404b802b0b8a 0x20407d807e813f) (w 0x171415889ff013e 0x1b3a03fc0410056 0x7f427985f508aa 0x1d403f808c813f)) (q (w 0x104197809d0056 0x169a015c6a30056 0x142c2ac83f115da 0x9dc4428075838a) (w 0x16243b086650b0e 0x132c1a785511232 0x20f40ca8a3c80ff 0x100204ec02b0082))) (q (q (w 0x15fc03e83ab052e 0x1f64b68905082a 0x66c1388ad70bb9 0x16404d866900de) (w 0x4f4366800b08aa 0x1b6c19983e50d9e 0x27e427c807d06fe 0x12f404484370d72)) (q (w 0x10404b802b013a 0x6435e40598002 0x259c1b140198d8e 0x1b3c58f86cc80df) (w 0x10dc25e80190db6 0x27402c81950d96 0x6635180410056 0x1ba434d85510925)))) (q (q (q (w 0x49202cc389069e 0x21641018089815a 0x213c03f896704ee 0x16426589cb06de) (w 0x51a02cc38908ca 0x204c4fa81e1015a 0x154414d805500ee 0x1a6202ac389069e)) (q (w 0x107c07580ef135e 0x15ac2a986ff0e36 0xe2404b80550e1a 0x104015801900b2) (w 0x22457140558002 0x212413b88590406 0xdbc427807f12ce 0x402a84cb1396))) (q (q (w 0xac00c83890082 0x91c2f786d280ab 0xaec00f81330406 0x1f402d89af1262) (w 0x1ae44fc841f10ee 0x425e8481022e 0xac00c83890082 0xd844c0405980aa)) (q (w 0x58403bc1c510c6 0x10402a80591396 0x66351802b0032 0x12c07d86c50189) (w 0x25c36880370ad6 0x21842e282b1099a 0x227c0ba403793fe 0x3340e2829300ce))))) (q (q (q (q (w 0x10d458d8ad30cca 0x218401b84cb0ab2 0x13344ff82b1071a 0x63c020802b0b8a) (w 0x10400c825f0032 0x3dc146868e8033 0x1b5436986db0212 0xae00c80010d72)) (q (w 0xa3409781cb0d1d 0x444005866916aa 0x1b34365810303e6 0x1b4436d84370ade) (w 0x1ae436a86d30d9e 0x10404b80190002 0xde41e8283097a 0x71c11580310bc9))) (q (q (w 0x102403585db0daa 0x444131843b0cf6 0x42b686cb0302 0x12040208019006e) (w 0x12e088867a8063 0x15b4365811106e1 0x6401b84bd0b12 0x7c04c809e80ab)) (q (w 0x1b340818669051a 0x1b5436986cf0db6 0x2c00c800d0d72 0x4018809700aa) (w 0x4c0dd40558082 0x10ec5168ab51442 0x2404b894d08e2 0x9dc51e8885020e)))) (q (q (q (w 0xc40208037097a 0xaa009c01900aa 0xafa015c6430cb2 0x2a4c097813f003e) (w 0xac2ef85ed0076 0x435c86d3042e 0x28b443f402b8032 0xde01e804b04ee)) (q (w 0xc402a80130055 0x7b425340138d9e 0x13fc1bf86890a52 0x53404580b7064a) (w 0x40ca81110046 0x642408587012e 0x4c2408a3d0082 0x1a430381248057))) (q (q (w 0x34406c86f70376 0x68c042808b0362 0x1064011814d02b2 0x25c000811103fe) (w 0x12f4020834f0aa2 0x4c25e85530032 0x246433280748063 0x9dc01884cb110a)) (q (w 0x154425e85890ec2 0xac0208013069e 0xd7423681ba8063 0x68c0458985016e) (w 0x7fc01187e10016 0x6404b80010222 0x100c2a9800d0082 0x8e01580310026)))))) (q (q (q (q (q (w 0x22c1ad85590249 0x2c2bb8a9304f2 0x22144c789070fc2 0x9dc201800d0046) (w 0x6400980970002 0x36018802b0082 0x2c03e837f014d 0x8e04b811103e6)) (q (w 0xac018800d13f2 0xee02080190026 0x27143478141168d 0x26041eb85b7038a) (w 0x105425183db0c52 0x1b3436d87e904f6 0x2c3d1806f086e 0x41a786b90da6))) (q (q (w 0xc402784cb012e 0x3400c84370d8a 0xec0ca86cb0056 0x1a3a01ec0410026) (w 0x1b4c36d86cd138a 0x37c2db813f0d72 0xecc25183db0c52 0x7142ac87e904f6)) (q (w 0x41c25a8275055e 0xec0ca86cb007a 0xc400684370d8a 0x10400c80130002) (w 0x1002006c6cf0056 0x154c20f81110346 0x640208001012e 0xf1443a4013801a)))) (q (q (q (w 0x44402d884502b2 0x4c4fc8097083e 0x3400c80410002 0x77c2bc89ea8057) (w 0x29742d289670c1e 0x14e4011886b0942 0x25c25e8481086e 0x401583890026)) (q (w 0x4e020800d0032 0x8e020800d0126 0x7c04c84590be9 0x1b3412b84f30d1e) (w 0x1b5436d86d3042e 0x6402080010d72 0x12f4240801f886e 0x27ba015c00d0046))) (q (q (w 0x49456981e506c2 0x2fc33284fd0296 0x132c4e5884f0046 0x4c01c802b0712) (w 0x640208001001a 0x3615886828003 0x7a009c2330001 0x1b40438013097a)) (q (w 0x2972009c0190002 0x1db4571842f1176 0x44c1c4829b08ca 0x445ad806d0026) (w 0x10400c8001031e 0x120406a883c8003 0x66138832c8027 0x19e450185870db6))))) (q (q (q (q (w 0x4c35c86a30d9e 0x12441e40138002 0x4f410286cc803f 0x2e2011c0010d92) (w 0x16c40be854d059a 0x35c029402b81e2 0x25d2018c4090826 0xac01840038006)) (q (w 0x2424005867f007e 0xc20485af03d2 0x13cc2fd824b0492 0x1b4401185890db6) (w 0x280c1f4856b147a 0x1b4c33c8051003e 0x1b5435186c90d9e 0xae00080130d72))) (q (q (w 0x115411c84ad0965 0x12f436d84370d9a 0x1b4c33c80490da2 0x1ae436a86c90d9e) (w 0x1a8c01580010026 0x280c21b80228063 0x4c36786d30cf2 0x1a8c018802b0002)) (q (w 0xfb43f0822c8027 0x14fc09385ff0222 0xae000824d0222 0xa345628b0d0f01) (w 0x1b3410a83210d1e 0x161c36982170b12 0x433c86c90d72 0x2b1458689cc8063)))) (q (q (q (w 0x70c14685e70a7e 0x3bc522868f0c52 0x436486b908aa 0x19f414686688073) (w 0x1b342c986d3022a 0x19e401886db0072 0x400f86b90d92 0x1b5451e80130222)) (q (w 0xb4005401f8d9e 0x1240f8815f047a 0x1f82018c1110002 0x7c40af8755005a) (w 0x4c0008049003e 0x187c3098ae0805b 0x2cd43fc8a45074a 0x1a3c01686cd116a))) (q (q (w 0x7c40af87550062 0x1b2435c80130222 0x4b400f80490002 0x192016c0490da2) (w 0x2ae400e403182be 0x89c0478b8d0276 0x2c3451b401d85fa 0xe6103828d158a)) (q (w 0x120436984370d9a 0x435c86c90cf2 0x4e00f802d0026 0x436480390d71) (w 0x1b52016c063003f 0x1b7a009c6cf0026 0x2a4424c81ab05c6 0x6a4234814501fe))))))) (q (q (q (q (q (q (w 0xee08680a28073 0xf625b80e104c9 0x19a436980710045 0x8e00086a30d92) (w 0x4070803d036a 0xe0c41e80130902 0xfe13e812d007b 0x1ab4028803d13f1)) (q (w 0x434122403d807e 0x6a42bd82290016 0x4445178876807f 0x872020c41f01c2) (w 0x401f804b897a 0x20f42408383007a 0x232c34740518026 0x435c86a31406))) (q (q (w 0x1ae402686a280ab 0x143c005404d8002 0x6b45a9815500b3 0x17fc010853e80b7) (w 0x408881f902ce 0x6c45a689f880cb 0x4c01e8051035a 0x19a458684ae807b)) (q (w 0x436a86c90da2 0x6a445a4067958a 0x3840208a35092e 0x107c0888687080a) (w 0x42b5856f0d96 0x19603285528083 0xf6028803d00cd 0x1463668481005d)))) (q (q (q (w 0xf202dc28d00b6 0xb436640678092 0x16c3348375086e 0x435c86c903ce) (w 0x1b540098067002e 0x1b34077866a805b 0x6cc34786b90b26 0x24ac3e780a480b7)) (q (w 0x4c43c3805b0da6 0x280c02a868f0b92 0x435c86a30d92 0x6cc2b686cb083e) (w 0x156009802d00ce 0x175409c82e90f75 0xa401384c90c5a 0x190c054802513fa))) (q (q (w 0x19a41ba81ef0b7a 0x435c86a30d92 0x15456289fb0d96 0x1b2c20f83050cfe) (w 0xf425580010ada 0x4c033802d0ae2 0xc1a013c437004b 0x435c86a31406)) (q (w 0x9424080270053 0x1b5401e84ab00ce 0x49c2ed8844804b 0x1b2c012803d0222) (w 0x9e009802d0ada 0x1560d6867514e1 0x14fc1d482a71325 0x540888845080a))))) (q (q (q (q (w 0xb42b686cb083e 0x48200ac0250026 0x107c01281ad0222 0x4c016856d0d96) (w 0x36c05089e880b7 0x44442286b10012 0x23ec013801500b6 0x42b686cb083e)) (q (w 0x94009802d007a 0x10bc2318970802b 0x12a013c0550852 0x9c24081b30002) (w 0x4c00a802d004a 0x1b4c33e86da8027 0x435c86c90cd2 0x434088801c8097))) (q (q (w 0x4093822f0062 0x12f4025401d8902 0x54240802d003a 0x4e0128013007a) (w 0x1b343698375003d 0x5600086c90cd2 0x8cc009c0130da9 0x7e1ef8b58803b)) (q (w 0x4a012c0950025 0x474151402d810e 0x23400940318202 0x2b9c1ee8adc807b) (w 0xe5c0c884330d52 0x10cc15882668097 0x27fc1ab80e515d6 0x4c012818f0002)))) (q (q (q (w 0x7141118a8e80ab 0x90c09b80f90016 0x294c1a5803105fa 0x440008127008e) (w 0x17141588055007a 0xbf2018c0250026 0x4008829d058a 0xf400e83bd0562)) (q (w 0x4600980250b8a 0x17843f9848f04c1 0x7f400881c70bd2 0x1b2435c802d0da6) (w 0x12f436d80310002 0x15402586d5003a 0x460098025031e 0x1dcc4cc88ef1249))) (q (q (w 0xa340cf402d8562 0xc60c7850f005a 0x5ac2c88b5702b9 0x50415880fd1332) (w 0x19bc2d68a7315e2 0x28fa018c18f0062 0xf63e5898b0852 0xf411984810439)) (q (w 0x63c0008027072e 0x4c01280110062 0x7400a803e804f 0xc400080390daa) (w 0x9c00980250022 0x34055801d0902 0x940088031004e 0x4b2006c013031e)))))) (q (q (q (q (q (w 0x47a008c6d103fe 0x5a009c43701c2 0xe4c06740118022 0x147c21b80d30046) (w 0x15bc2b586cb0902 0x3400b80010da2 0xdb4208825a802b 0x187c244820906d6)) (q (w 0x115413887870cb6 0x1b342e4873101e6 0x1b6c1c1804d027a 0x3428b856b097a) (w 0x1b3c36486b90ae2 0x1b44008867f1406 0x4600b8001002a 0x5c20f883d0025))) (q (q (w 0x27e40088001001a 0x87c0e240118d46 0x6e409380ed04ee 0x4e00684cb02fe) (w 0xdcc2c385890045 0x1b2400680bd0cd2 0x5c00880010d9e 0x228c1b48018802b)) (q (w 0x3451e86db02e6 0x1e4029805c8033 0x17942e6877b02f6 0x85c4f781c7046e) (w 0x1c1c33f801904ee 0x280c00a86db147a 0x3426586c90d9e 0x5c00880130d72)))) (q (q (q (w 0x120401440158002 0x5402484370956 0x132c1c740158022 0x1845a187ba8033) (w 0x6dc005804f05ce 0xaac0e283fd0cd2 0xda41cd889907c2 0x2c6c44688730c62)) (q (w 0x24245718877149a 0x132c11280e7083e 0x1b2400680150032 0x28f400b80110002) (w 0xa043a382a0803b 0x71456981e50976 0x107c48581611572 0x3d44148a1d017e))) (q (q (w 0x400a801d0952 0x3400880170996 0x5611980118d46 0x7600682d10d45) (w 0x58401a81f70389 0x17c1af85c513ee 0x63c127801d002a 0x4600680170022)) (q (w 0x154a00ac1a50059 0x79c0098a730056 0x15e43ac40178022 0x1d743ad839f080a) (w 0x7144f4812b04da 0x4fc43f83ad0bb6 0xac11e87f90182 0x3b400980010222))))) (q (q (q (q (w 0x79c006826b0076 0x154c0088017034e 0x2dd200bc1e70026 0x15641f889c71626) (w 0x6341438045038a 0x504265890103aa 0x444005814d0a7e 0x40e1800d0416)) (q (w 0x341358015147a 0x5600b801103ce 0x5740c6814500c9 0x70c00a84ef021a) (w 0x560088001002e 0x79c0ff80430aa5 0x36c0f540178022 0x4088802b0ff2))) (q (q (w 0x4400a85530076 0x20a41364017802e 0x107c0608899038a 0x44076800d0056) (w 0x4c00b855303ce 0x11343aa401383ce 0x53429f815d100a 0x154c032811103f2)) (q (w 0x5e00880130002 0x75c0c580090141 0x7608880010376 0x64422841f0c61) (w 0x3a4186847a8033 0x4441438001017a 0x34265856d0d96 0x8e00881e7002e)))) (q (q (q (w 0x7fc01180190039 0x13bc2b686cb0222 0x5400681e70022 0x10dc009c0170026) (w 0x44007801e802b 0x6641908062801f 0x1b6c3348b0d08aa 0x436486cf0d9a)) (q (w 0x540078013097a 0x144364400f84fe 0x5e00980010d72 0x1d3400a800f0092) (w 0x1b2c0d48252801f 0x1b640248569002e 0x4c00784370002 0x254008800d0e9a))) (q (q (w 0x1b2401786cc801f 0x94200bc0010d72 0x57c0c680d3025e 0x1b2c11081110a3e) (w 0x5bc36886cd0ade 0x43648049086e 0x3c00884810da6 0x78a00cc00d0026)) (q (w 0xc84146866902de 0x6400a86cd002e 0x436486cf0da6 0x4401880130902) (w 0x1043684001801e 0x4600780110002 0x1b1400880f500ed 0x3c2408001002a)))))))) (q (q (q (q (q (w 0x1654000c00d0026 0x3e1638000801b 0x2008c1570001 0x50c000401382a6) (w 0x5e0a78000802b 0x200cc58b0001 0x165c000401d8592 0x8e2488000803f)) (q (w 0x2012c2d50001 0x67400040278f4a 0xae15e80008053 0x2016c1d30001) (w 0x17ac000402f91ba 0xd615c80008063 0x201cc11b0001 0x1e7c000403b8d3a))) (q (q (w 0x65af8000807b 0xfe024883d0045 0x10615781d50069 0x298c021c01f0d99) (w 0x13cc001840901ae 0x1b6c36986cf0cf2 0x28f41f2807b0956 0x64006803f0d92)) (q (w 0x10a001c6d5107a 0x1ec0d9868f016a 0x7ba021c6d3007e 0x119c334864306ea) (w 0x6436d841f0086 0xc51e86d3007e 0x1b540f386c9001a 0x4bc3af40038d46)))) (q (q (q (w 0x86c4fd801d046a 0xa54074824704b2 0x7142df83f10532 0x263c23781c70326) (w 0x6426589ef0082 0xfc001800d04ee 0xe35181e7107a 0x193400580810cd1)) (q (w 0x102452a84c50056 0x98c4a086cf0daa 0x1b440d781950302 0x15ac04b803f147a) (w 0x5240e085be8083 0x10201ac03502da 0x79c001800d04ee 0xbec0b340038466))) (q (q (w 0x10e00f86ec8083 0x2b3a022c03b1479 0x295400688fb04ee 0x2a644f4801b0982) (w 0x114002800703ba 0x162b586d10006 0x22ac00580411479 0x5c2b586d10006)) (q (w 0xc00280130022 0xa40068036800b 0xfc0888b550016 0xc51e8029812e) (w 0x1404b8027000a 0x1612002c1e70006 0x43400880170082 0x4c00b800b0a92))))) (q (q (q (q (w 0x11e2fb82f8806f 0x1c0878a3502cd 0xec0014049803e 0x13623785528097) (w 0x3400c804f84ee 0x12c2a4804b000a 0x59c02785488097 0x1c086818d0036)) (q (w 0x3400f80190096 0xa003c0050006 0xcc2df401b9156 0x27bc48384cb0532) (w 0x71401281ba8067 0xaac157838d003a 0x16ac01a84a100ae 0x152401c80330a26))) (q (q (w 0x6c01e80910032 0xc01f811101fa 0x1c0068277000a 0x804018802e8037) (w 0x218c3cd835b0376 0x564005803b0a92 0x6340c380010116 0x3413b801b16aa)) (q (w 0x1c0028003007e 0x6001800706ee 0x4c08880410015 0x1522003c0170022) (w 0x1400c800708de 0x3413b80030002 0x8400782a4800b 0x4c005801102ce)))) (q (q (q (w 0x40018111002e 0x160028553000f 0x5c00280070611 0x600180010026) (w 0x632002c0830311 0x22c0c440078142 0x6b4003400f835a 0xdd40c18042800f)) (q (w 0x1bcc37d866d00e6 0x2b142b686dd0dea 0xfc00dc277009a 0x2c41980190a92) (w 0xc000800d0076 0x26140838006803b 0xc01f801d0012 0x52c39340078002))) (q (q (w 0xac1be858d056e 0x2d5400587f7005a 0x9dc01f81110052 0x7c0018001001e) (w 0x1e0068007147a 0x12004c41f1335 0x3400d4005835a 0xc6400280090032)) (w 0x1522002c10d031a 0xfc00380050092 0xc0d580010006 0x58002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835123),(1,1294451),(2,1261683),(6,235),(8,14698143899),(9,10671579275),(10,10671595675),(11,10671579283),(12,253),(17,114),(19,10671579270),(27,136350113423475),(31,46),(34,10671407219),(35,119860660068467),(44,720663361352769674),(315,15705333875),(681,15436791923),(711,126457662562382),(778,534855082268526168386226962446),(856,594279228978066643760893263987),(905,128658296430698),(1075,118761685926023),(1271,1121528813870399654),(1310,1753203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x4c00081ad00b1 0x1e0018005002e 0x9c51e841f10cd 0x1400880170d62) (w 0xa004c0010006 0x7744f7400b808a 0x1cc22c8614801f 0x19cc38d841f0642)) (q (w 0x163c38986ff0d32 0x434007856b0aa6 0x1c00c80090016 0x1400880150002) (w 0xfc00682770006 0x60018005006e 0x1400880470015 0x1180010006))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h59 h91 h96 h97 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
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
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1052,(R (R Z2219 u111 111) u123 123),Z3642⟩,⟨Z330,(R u82 Z1316 82),Z2379,Z3930⟩,⟨(R u91 Z546 91),(R Z1796 u97 97),Z2783,Z4128⟩,⟨Z751,Z2041,(R Z3121 u123 123),Z751⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),Z2256,Z3759⟩,⟨Z349,(R (R u91 Z1391 91) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3965⟩,⟨Z610,Z1866,Z2898,Z4161⟩,⟨Z792,Z2060,(R (R Z3200 u61 61) u64 64),Z792⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1179 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3823⟩,⟨Z405,(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z4059⟩,⟨Z646,(R u98 Z1942 98),(R u125 Z2955 125),Z646⟩,⟨(R u82 Z907 82),(R Z2114 u97 97),Z3432,(R u82 Z907 82)⟩⟩,⟨⟨Z281,(R Z1232 u96 96),Z2345,Z3881⟩,⟨Z460,(R u98 Z1736 98),Z2700,Z4105⟩,⟨Z694,(R Z2006 u111 111),(R Z3016 u114 114),Z694⟩,⟨(R u18 Z971 18),(R u98 Z2163 98),Z3538,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1064,Z2223,Z3684⟩,⟨Z334,(R u82 Z1325 82),(R (R Z2458 u47 47) u64 64),Z3939⟩,⟨Z551,(R u34 Z1813 34),Z2793,Z4135⟩,⟨(R (R Z774 u95 95) u111 111),Z2045,(R u127 (R u125 Z3153 125) 127),(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z159,(R u82 Z1120 82),Z2261,Z3764⟩,⟨Z378,(R u91 Z1423 91),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3971⟩,⟨Z615,Z1892,(R (R Z2909 u119 119) u128 128),Z615⟩,⟨Z807,Z2091,Z3317,Z807⟩⟩,⟨⟨(R u65 Z226 65),Z1186,(R u125 Z2310 125),Z3830⟩,⟨(R u1 Z421 1),(R Z1494 u95 95),(R Z2671 u50 50),(R (R Z4067 u32 32) u96 96)⟩,⟨Z651,(R u98 Z1949 98),(R Z2962 u123 123),Z651⟩,⟨Z924,(R u34 Z2119 34),Z3462,Z924⟩⟩,⟨⟨Z293,(R u91 Z1262 91),Z2359,(R (R Z3903 u32 32) u96 96)⟩,⟨Z498,(R Z1770 u33 33),(R (R Z2726 u55 55) u61 61),Z4111⟩,⟨Z715,Z2011,(R u63 (R u59 Z3024 59) 63),Z715⟩,⟨(R u82 Z1000 82),(R u59 Z2178 59),Z3553,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),Z2236,Z3716⟩,⟨Z341,(R u82 Z1332 82),Z2474,Z3949⟩,⟨(R u91 Z557 91),(R u98 Z1829 98),(R Z2801 u114 114),Z4140⟩,⟨Z778,Z2052,(R u127 (R u125 Z3163 125) 127),Z778⟩⟩,⟨⟨Z175,(R (R Z1151 u31 31) u55 55),Z2267,Z3801⟩,⟨Z392,(R u91 Z1430 91),(R u59 Z2608 59),Z3977⟩,⟨Z621,(R Z1904 u97 97),(R u59 Z2916 59),Z621⟩,⟨Z816,Z2097,Z3328,Z816⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R Z2324 u111 111),Z3848⟩,⟨(R u65 Z440 65),Z1510,Z2681,(R (R Z4073 u32 32) u96 96)⟩,⟨Z657,(R (R Z1979 u47 47) u55 55),Z2992,Z657⟩,⟨Z950,(R u98 Z2148 98),Z3488,Z950⟩⟩,⟨⟨Z309,(R u91 Z1273 91),Z2368,Z3909⟩,⟨Z513,Z1780,Z2753,Z4118⟩,⟨Z721,Z2019,Z3071,Z721⟩,⟨(R u82 Z1010 82),(R u59 Z2190 59),Z3594,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1095 18),Z2252,Z3739⟩,⟨Z345,(R u91 Z1375 91),(R (R Z2485 u111 111) u128 128),Z3955⟩,⟨Z590,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z4156⟩,⟨Z784,Z2056,(R u125 Z3175 125),Z784⟩⟩,⟨⟨(R Z188 u66 66),Z1158,Z2271,Z3809⟩,⟨Z400,Z1447,Z2636,(R (R Z4050 u32 32) u96 96)⟩,⟨Z630,(R u98 Z1932 98),(R u125 Z2943 125),Z630⟩,⟨(R Z828 u96 96),Z2106,Z3341,(R Z828 u96 96)⟩⟩,⟨⟨Z244,Z1224,Z2339,Z3873⟩,⟨(R u65 Z449 65),Z1546,Z2693,(R (R Z4077 u32 32) u96 96)⟩,⟨Z667,Z1985,Z3003,Z667⟩,⟨(R u91 Z961 91),(R u98 Z2157 98),Z3496,(R u91 Z961 91)⟩⟩,⟨⟨Z318,Z1288,Z2374,Z3917⟩,⟨(R u91 Z541 91),Z1791,(R Z2776 u50 50),Z4122⟩,⟨(R (R Z747 u31 31) u47 47),Z2028,Z3117,(R (R Z747 u31 31) u47 47)⟩,⟨Z1023,Z2205,Z3632,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1053,(R Z2220 u123 123),Z3651⟩,⟨Z331,(R u82 Z1319 82),Z2380,Z3931⟩,⟨Z547,(R u34 Z1800 34),Z2787,Z4129⟩,⟨Z752,Z2042,(R (R Z3122 u123 123) u128 128),Z752⟩⟩,⟨⟨Z139,(R u82 Z1113 82),Z2257,Z3761⟩,⟨Z352,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2525,(R (R Z3966 u32 32) u96 96)⟩,⟨Z612,Z1880,Z2904,Z4162⟩,⟨Z795,Z2063,(R (R Z3201 u61 61) u64 64),Z795⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1180 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3826⟩,⟨Z406,(R u125 Z1480 125),(R (R Z2646 u119 119) u123 123),Z4060⟩,⟨Z647,(R u98 Z1943 98),(R u125 Z2956 125),Z647⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3451,(R u82 Z910 82)⟩⟩,⟨⟨Z282,(R Z1233 u96 96),Z2356,Z3895⟩,⟨Z486,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z4108⟩,⟨Z695,(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114),Z695⟩,⟨(R u18 Z983 18),Z2166,Z3540,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1065,Z2229,Z3686⟩,⟨Z335,(R u82 Z1328 82),(R (R Z2459 u47 47) u64 64),Z3940⟩,⟨(R u91 Z554 91),(R u98 Z1826 98),Z2794,Z4137⟩,⟨(R (R Z775 u95 95) u111 111),Z2046,(R u127 (R u125 Z3154 125) 127),(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨Z161,(R u82 Z1121 82),Z2262,Z3771⟩,⟨Z384,(R u91 Z1424 91),Z2594,Z3972⟩,⟨Z616,Z1893,(R (R Z2910 u119 119) u128 128),Z616⟩,⟨Z810,Z2093,Z3318,Z810⟩⟩,⟨⟨(R u65 Z227 65),Z1189,(R u125 Z2319 125),Z3831⟩,⟨(R u1 Z426 1),Z1500,Z2678,(R (R Z4068 u32 32) u96 96)⟩,⟨Z652,(R u98 Z1950 98),Z2965,Z652⟩,⟨Z936,(R u34 Z2131 34),Z3464,Z936⟩⟩,⟨⟨Z300,(R u91 Z1264 91),Z2362,Z3906⟩,⟨(R Z509 u66 66),Z1777,(R u125 Z2734 125),Z4113⟩,⟨Z718,Z2013,(R u63 (R u59 Z3029 59) 63),Z718⟩,⟨(R u82 Z1007 82),(R u59 Z2180 59),Z3559,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1083 18),Z2241,Z3733⟩,⟨Z342,(R u82 Z1334 82),Z2476,Z3950⟩,⟨(R u91 Z558 91),(R u98 Z1836 98),(R Z2804 u114 114),Z4153⟩,⟨Z779,Z2053,(R u127 (R u125 Z3164 125) 127),Z779⟩⟩,⟨⟨Z176,(R (R Z1153 u31 31) u55 55),Z2268,Z3803⟩,⟨Z395,Z1436,(R u59 Z2614 59),Z3979⟩,⟨Z622,Z1905,Z2922,Z622⟩,⟨Z818,Z2100,Z3335,Z818⟩⟩,⟨⟨(R u65 Z237 65),Z1214,Z2329,Z3854⟩,⟨(R u65 Z443 65),Z1532,Z2682,(R (R Z4074 u32 32) u96 96)⟩,⟨Z658,(R (R Z1982 u47 47) u55 55),Z2994,Z658⟩,⟨(R u91 Z951 91),(R u98 Z2151 98),Z3489,(R u91 Z951 91)⟩⟩,⟨⟨Z310,(R u91 Z1274 91),Z2369,Z3912⟩,⟨Z517,Z1781,Z2755,Z4119⟩,⟨Z722,Z2020,Z3085,Z722⟩,⟨(R u82 Z1011 82),(R Z2192 u47 47),Z3595,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1103 82),Z2253,Z3741⟩,⟨Z346,(R u91 Z1381 91),(R (R Z2486 u111 111) u128 128),Z3956⟩,⟨Z604,Z1850,(R (R Z2881 u55 55) u64 64),Z4157⟩,⟨Z786,Z2057,Z3177,Z786⟩⟩,⟨⟨(R Z190 u66 66),Z1161,Z2275,Z3813⟩,⟨Z401,Z1455,(R (R Z2641 u119 119) u123 123),Z4053⟩,⟨Z632,(R u98 Z1936 98),(R u125 Z2944 125),Z632⟩,⟨(R Z829 u96 96),Z2109,Z3372,(R Z829 u96 96)⟩⟩,⟨⟨(R Z272 u2 2),Z1227,Z2341,Z3874⟩,⟨(R u65 Z450 65),(R Z1548 u96 96),(R Z2696 u114 114),(R (R Z4078 u32 32) u96 96)⟩,⟨Z668,Z1991,Z3004,Z668⟩,⟨Z962,(R u98 Z2158 98),Z3500,Z962⟩⟩,⟨⟨Z320,(R u18 Z1293 18),Z2375,Z3918⟩,⟨Z542,Z1792,(R Z2778 u50 50),Z4123⟩,⟨(R (R Z748 u31 31) u47 47),Z2031,(R (R Z3118 u123 123) u128 128),(R (R Z748 u31 31) u47 47)⟩,⟨Z1025,Z2211,Z3635,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,(R (R Z2221 u111 111) u123 123),Z3680⟩,⟨Z332,(R u82 Z1322 82),Z2435,Z3935⟩,⟨(R u91 Z548 91),(R u34 Z1802 34),Z2788,Z4131⟩,⟨Z755,Z2043,(R u127 (R u125 Z3151 125) 127),Z755⟩⟩,⟨⟨Z146,(R u82 Z1114 82),Z2258,Z3762⟩,⟨Z353,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3969⟩,⟨Z613,Z1881,(R (R Z2906 u119 119) u128 128),Z4164⟩,⟨Z804,Z2064,(R u125 Z3209 125),Z804⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1181 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3827⟩,⟨(R u1 Z417 1),(R u125 Z1491 125),Z2647,Z4063⟩,⟨Z648,(R u98 Z1944 98),(R u125 Z2957 125),Z648⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2116 u97 97),Z3452,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z287,(R Z1234 u96 96),Z2357,Z3896⟩,⟨Z489,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2722 u55 55) u61 61),Z4109⟩,⟨Z701,(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63),Z701⟩,⟨(R u82 Z997 82),Z2170,Z3542,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1072 u81 81),Z2230,Z3688⟩,⟨Z336,(R u82 Z1329 82),(R (R Z2460 u47 47) u64 64),Z3945⟩,⟨(R u91 Z555 91),(R u98 Z1827 98),Z2795,Z4138⟩,⟨(R (R Z776 u95 95) u111 111),Z2047,(R u127 (R u125 Z3161 125) 127),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z172,Z1126,Z2265,Z3793⟩,⟨Z387,(R u91 Z1428 91),(R u59 Z2602 59),Z3975⟩,⟨Z617,Z1894,Z2912,Z617⟩,⟨Z812,Z2094,Z3325,Z812⟩⟩,⟨⟨(R u65 Z231 65),Z1192,(R u125 Z2321 125),Z3832⟩,⟨(R u65 Z434 65),Z1507,Z2679,(R (R Z4069 u32 32) u96 96)⟩,⟨Z653,Z1955,Z2972,Z653⟩,⟨(R (R Z941 u17 17) u27 27),(R u34 Z2137 34),Z3465,(R (R Z941 u17 17) u27 27)⟩⟩,⟨⟨Z307,(R u91 Z1265 91),Z2364,Z3907⟩,⟨(R Z510 u66 66),Z1778,(R u125 Z2746 125),Z4114⟩,⟨Z719,Z2016,(R u63 (R u59 Z3030 59) 63),Z719⟩,⟨(R u82 Z1008 82),(R u59 Z2184 59),Z3589,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1087 18),Z2242,Z3735⟩,⟨Z343,(R u91 Z1369 91),(R (R Z2482 u111 111) u128 128),Z3951⟩,⟨Z560,(R u98 Z1837 98),(R Z2805 u114 114),Z4154⟩,⟨Z781,Z2054,(R u127 (R u125 Z3165 125) 127),Z781⟩⟩,⟨⟨Z184,(R (R Z1154 u31 31) u55 55),Z2269,Z3806⟩,⟨Z398,Z1440,Z2623,Z3980⟩,⟨Z625,(R u34 Z1922 34),(R u59 Z2926 59),Z625⟩,⟨Z821,Z2102,Z3337,Z821⟩⟩,⟨⟨(R u65 Z238 65),Z1215,Z2332,Z3866⟩,⟨(R u65 Z446 65),Z1534,Z2690,(R (R Z4075 u32 32) u96 96)⟩,⟨Z659,(R (R Z1983 u47 47) u55 55),Z2995,Z659⟩,⟨(R u91 Z952 91),(R u98 Z2152 98),Z3493,(R u91 Z952 91)⟩⟩,⟨⟨Z314,(R u91 Z1277 91),Z2370,Z3914⟩,⟨Z519,Z1789,Z2767,Z4120⟩,⟨Z723,Z2021,Z3112,Z723⟩,⟨(R u82 Z1012 82),Z2198,Z3596,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1107 82),Z2254,Z3756⟩,⟨Z347,(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2487 u128 128),Z3957⟩,⟨Z606,Z1852,(R (R Z2883 u55 55) u64 64),Z4158⟩,⟨Z788,Z2058,(R (R Z3198 u61 61) u64 64),Z788⟩⟩,⟨⟨(R Z191 u66 66),Z1167,Z2276,Z3814⟩,⟨Z403,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z4055⟩,⟨Z634,(R u98 Z1937 98),Z2947,Z634⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2111 u97 97),Z3392,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z275,(R Z1229 u96 96),Z2342,Z3875⟩,⟨(R u65 Z452 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z4103⟩,⟨Z669,Z1997,Z3007,Z669⟩,⟨(R u91 Z963 91),(R u98 Z2160 98),Z3525,(R u91 Z963 91)⟩⟩,⟨⟨Z328,(R u18 Z1306 18),Z2376,Z3919⟩,⟨(R u91 Z544 91),(R Z1794 u97 97),Z2781,Z4124⟩,⟨(R (R Z749 u31 31) u47 47),Z2039,(R (R Z3119 u123 123) u128 128),(R (R Z749 u31 31) u47 47)⟩,⟨Z1038,(R (R Z2217 u111 111) u123 123),Z3639,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1063,(R (R Z2222 u111 111) u123 123),Z3682⟩,⟨Z333,(R u82 Z1323 82),(R (R Z2456 u47 47) u64 64),Z3938⟩,⟨(R u91 Z550 91),(R u34 Z1810 34),Z2789,Z4132⟩,⟨(R (R Z773 u95 95) u111 111),Z2044,(R u127 (R u125 Z3152 125) 127),(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨Z158,(R u82 Z1115 82),Z2259,Z3763⟩,⟨Z377,Z1394,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3970⟩,⟨Z614,Z1882,(R (R Z2907 u119 119) u128 128),Z4165⟩,⟨Z805,(R Z2088 u33 33),(R Z3229 u128 128),Z805⟩⟩,⟨⟨(R u65 Z225 65),Z1182,(R u125 Z2308 125),Z3829⟩,⟨(R u1 Z420 1),(R u125 Z1492 125),Z2653,Z4064⟩,⟨Z650,(R u98 Z1948 98),Z2958,Z650⟩,⟨Z917,Z2117,Z3460,Z917⟩⟩,⟨⟨Z288,(R (R Z1259 u17 17) u27 27),Z2358,Z3897⟩,⟨Z497,Z1746,(R (R Z2724 u55 55) u61 61),Z4110⟩,⟨Z704,(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63),Z704⟩,⟨(R u82 Z998 82),(R u59 Z2173 59),Z3543,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1074 u81 81),Z2233,Z3697⟩,⟨Z340,(R u82 Z1331 82),Z2472,(R (R Z3946 u32 32) u96 96)⟩,⟨Z556,(R u98 Z1828 98),(R Z2800 u114 114),Z4139⟩,⟨Z777,Z2051,(R u127 (R u125 Z3162 125) 127),Z777⟩⟩,⟨⟨Z174,Z1129,Z2266,Z3800⟩,⟨Z391,(R u91 Z1429 91),(R u59 Z2603 59),Z3976⟩,⟨Z618,(R Z1903 u97 97),(R u59 Z2915 59),Z618⟩,⟨Z814,Z2096,Z3327,Z814⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R u125 Z2322 125),Z3847⟩,⟨(R u65 Z437 65),Z1509,Z2680,(R (R Z4070 u32 32) u96 96)⟩,⟨Z656,Z1958,(R Z2989 u50 50),Z656⟩,⟨(R u91 Z948 91),(R u98 Z2145 98),Z3467,(R u91 Z948 91)⟩⟩,⟨⟨Z308,Z1267,Z2367,Z3908⟩,⟨Z512,Z1779,(R Z2749 u119 119),Z4115⟩,⟨Z720,Z2017,(R u63 (R u59 Z3035 59) 63),Z720⟩,⟨(R u82 Z1009 82),(R u59 Z2186 59),Z3591,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2250,Z3738⟩,⟨Z344,(R u91 Z1370 91),(R (R Z2484 u111 111) u128 128),Z3952⟩,⟨Z565,(R u98 Z1838 98),Z2859,Z4155⟩,⟨Z782,Z2055,(R u127 (R u125 Z3166 125) 127),Z782⟩⟩,⟨⟨Z185,(R (R Z1155 u31 31) u55 55),Z2270,Z3808⟩,⟨Z399,(R Z1446 u96 96),Z2630,(R (R Z4019 u32 32) u96 96)⟩,⟨Z628,(R u34 Z1924 34),(R u59 Z2928 59),Z628⟩,⟨(R Z824 u96 96),Z2103,Z3339,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,Z2333,Z3868⟩,⟨(R u65 Z447 65),Z1545,Z2691,(R (R Z4076 u32 32) u96 96)⟩,⟨Z660,(R (R Z1984 u47 47) u55 55),Z3001,Z660⟩,⟨(R u91 Z960 91),(R u98 Z2154 98),Z3495,(R u91 Z960 91)⟩⟩,⟨⟨Z317,(R Z1286 u81 81),Z2371,Z3916⟩,⟨Z539,Z1790,Z2768,Z4121⟩,⟨Z724,Z2026,Z3113,Z724⟩,⟨Z1021,Z2200,Z3613,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1108 82),Z2255,Z3758⟩,⟨Z348,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2488,Z3960⟩,⟨Z608,Z1860,(R (R Z2884 u55 55) u64 64),Z4159⟩,⟨Z790,Z2059,(R (R Z3199 u61 61) u64 64),Z790⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3816⟩,⟨Z404,(R (R Z1471 u31 31) u61 61),(R Z2644 u123 123),Z4056⟩,⟨Z645,(R u98 Z1938 98),Z2948,Z645⟩,⟨(R u82 Z906 82),(R Z2112 u97 97),Z3395,(R u82 Z906 82)⟩⟩,⟨⟨Z277,(R Z1230 u96 96),Z2343,Z3877⟩,⟨Z455,(R u98 Z1735 98),(R Z2699 u114 114),Z4104⟩,⟨Z670,(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114),Z670⟩,⟨(R Z966 u81 81),(R u98 Z2161 98),Z3536,(R Z966 u81 81)⟩⟩,⟨⟨Z329,(R u18 Z1308 18),Z2378,(R (R Z3925 u32 32) u96 96)⟩,⟨Z545,(R Z1795 u97 97),Z2782,Z4127⟩,⟨(R (R Z750 u31 31) u47 47),Z2040,(R (R Z3120 u123 123) u128 128),(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1048 u17 17),(R Z2218 u111 111),Z3641,(R Z1048 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
