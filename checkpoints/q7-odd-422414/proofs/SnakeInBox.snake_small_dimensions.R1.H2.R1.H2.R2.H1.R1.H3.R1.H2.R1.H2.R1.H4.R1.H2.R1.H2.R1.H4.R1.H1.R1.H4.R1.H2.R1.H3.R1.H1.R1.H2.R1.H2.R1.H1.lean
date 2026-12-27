import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (lf 88521357598865) (lf 12953559225) (lf 1612345848116297798)) (node (node (lf 918828892453707914) (lf 10469531676) (lf 918828892453707914) (lf 918828892453707914)) (lf 8560118009301034123400) (lf 129206375243915) (lf 1974385)) (node (node (lf 954862087250813074) (lf 16107552880) (lf 954862087250813074) (lf 954862087250813074)) (lf 92487031319405306755432466) (lf 50033618231379) (lf 1024059)) (node (node (lf 120409073901723) (lf 14362124374) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594024) (lf 123709622509769) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 8265006124671624741008) (lf 14228750536) (lf 62129454243881)) (node (node (lf 113810124955787) (lf 10603749406) (lf 113810124955787) (lf 113810124955787)) (lf 12684992683) (lf 15906513101) (lf 7852679251)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 7852236853) (lf 133605361344659) (lf 139104664527037)) (node (node (lf 103914654638235) (lf 128657893703776) (lf 103914654638235) (lf 103914654638235)) (lf 12550824091) (lf 9150593986187708924056) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 92918464454791) (lf 92918464454791)) (lf 1482925) (lf 118211393151111) (lf 1117020816129196200)) (node (node (lf 97317584773261) (lf 12482723875) (lf 97317584773261) (lf 97317584773261)) (lf 11745452175) (lf 1712209) (lf 68727597867093)) (node (node (lf 48929945346057) (lf 113262583201856) (lf 48929945346057) (lf 48929945346057)) (lf 1396146124410372118) (lf 16443449557) (lf 3482023)) (node (node (lf 1288047087694594062) (lf 136355146301546) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 106115557187741) (lf 68725987057755) (lf 3277139))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 13490512009) (lf 68727060930667)) (node (node (lf 10403094675) (lf 16241279011) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 114912858284177) (lf 1693419988130267224)) (node (node (lf 50029859676187) (lf 15704342595) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023605) (lf 118761685827734) (lf 3440927)) (node (lf 35736342749209) (lf 1581215) (lf 123709555343520) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 12953526433) (lf 128108608643271)) (node (node (lf 43432789811215) (lf 123155772080156) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 129207314768011) (lf 1657386792527724592)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 133603213631667) (lf 50033618214931) (lf 876635)) (node (node (lf 8043618172539944263826) (lf 133055269191766) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 33539064487963) (lf 119311441666201) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 811043) (lf 47834057990151) (lf 108807751488355205353373736)) (node (node (lf 113811198697607) (lf 123155906297886) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 1695823) (lf 134706483716307)) (node (node (lf 118209782161559) (lf 113262180548666) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 1744981) (lf 16980476092)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (lf 1548349) (lf 51133398212635) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 128652524994576) (lf 110512261111943) (lf 110512261111943)) (lf 56628540137479) (lf 963883583378350214) (lf 7315742795)) (node (node (lf 7674638247921714299016) (lf 1335363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 62127843434569) (lf 136905641320629)) (node (node (lf 101715631349897) (lf 12885729344) (lf 101715631349897) (lf 101715631349897)) (lf 12416639143) (lf 1761367) (lf 3293455)) (node (node (lf 88521357615247) (lf 138554572243056) (lf 88521357615247) (lf 88521357615247)) (lf 139100906021021) (lf 68725987057741) (lf 3473751))) (node (node (node (lf 10403045515) (lf 126454038577176) (lf 10403045515) (lf 10403045515)) (lf 3825606697) (lf 15638143177) (lf 139104396091627)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 132506252353741) (lf 13872496542763149099064)) (node (node (lf 32437673615371) (lf 16912449603) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 66526426882133) (lf 3178789)) (node (lf 53330676293663) (lf 1499311) (lf 1859683) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 614467) (lf 127558852821190)) (node (node (lf 87420906365067) (lf 136349911810076) (lf 87420906365067) (lf 87420906365067)) (lf 129205167022219) (lf 1679437) (lf 132507057660081)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 8929061901273753084066) (lf 133605092925651) (lf 2072701)) (node (node (lf 33537051025429) (lf 14630559834) (lf 33537051025429) (lf 33537051025429)) (lf 11584825526706189451290) (lf 136903762026649) (lf 3375425))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 98531217821732469624815622) (lf 136904835915977)) (node (node (lf 26940249612303) (lf 131951999451166) (lf 26940249612303) (lf 26940249612303)) (lf 97318524510375) (lf 1504246261309030414) (lf 134156727894226)) (node (node (lf 118209782210711) (lf 12483076154) (lf 118209782210711) (lf 118209782210711)) (lf 12685058197) (lf 6241853525) (lf 3187075)) (node (node (lf 846764701413228684) (lf 16912449637) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311931) (lf 120410684874907) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 138548129792016) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 5436416071) (lf 130307900137643)) (node (node (lf 1204243) (lf 14630469667) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 62128917192781) (lf 139104933028053)) (node (node (lf 7969822190145161576596) (lf 133053792796736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 1540279456911474710) (lf 3375385)) (node (lf 10671546511) (lf 139101174472861) (lf 1843297) (lf 3244381))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 50033081294923) (lf 139104127639725)) (node (node (lf 14161436819) (lf 1425475) (lf 14161436819) (lf 14161436819)) (lf 8855301943827497320616) (lf 123709085524113) (lf 136905574121688)) (node (node (lf 120407194837147) (lf 13825253454) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 66526426882121) (lf 3326245)) (node (lf 53328528777233) (lf 1581121) (lf 133056343859362) (lf 3506535)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 123705863905425) (lf 11953940565911115726914) (lf 127008761233574)) (node (node (lf 96216999387271) (lf 11678236702) (lf 96216999387271) (lf 96216999387271)) (lf 3020251149) (lf 6241787981) (lf 132506990543024)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 4094074931) (lf 133604958691475) (lf 8389501021)) (node (node (lf 85835946946058649289785356) (lf 133055537627226) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103916399648939) (lf 136903761928345) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 102264245534736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417379) (lf 127008023060679) (lf 136905372803241)) (node (node (lf 114908697059469) (lf 1425443) (lf 114908697059469) (lf 114908697059469)) (lf 97318524477583) (lf 114363102478534) (lf 2007157)) (node (node (lf 7896026205551489900678) (lf 133053390143546) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772698647) (lf 7852433429) (lf 3293443)) (node (node (lf 18144022454295) (lf 136354877866086) (lf 18144022454295) (lf 18144022454295)) (lf 35738221912093) (lf 120410617757850) (lf 3457359))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 7047159881) (lf 129758144315562)) (node (node (lf 3422773267) (lf 15435874339) (lf 3422773267) (lf 3422773267)) (lf 97318524493969) (lf 132505178595533) (lf 1117027414004367540)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 119311441748119) (lf 3244315)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 1585320401323098144) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 11678220316) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 120410416455883) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 15033811040) (lf 99516071190675) (lf 99516071190675)) (lf 63225610018867) (lf 8265082710607389065360) (lf 136904768684216)) (node (node (lf 120407060603019) (lf 136353267253326) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184553) (lf 66526963769369) (lf 3326247)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 893029) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 12953559217) (lf 1612345848116297766)) (node (node (lf 1171471) (lf 113260167282716) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 129207314800843) (lf 62129454063665)) (node (node (lf 954862087519248530) (lf 16241770610) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945179827) (lf 63227757764691) (lf 942187)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433594008) (lf 136904298930391) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 319523) (lf 1630279) (lf 66527500755017)) (node (node (lf 113811198697611) (lf 113260301500446) (lf 113811198697611) (lf 113811198697611)) (lf 11611234445) (lf 14027432077) (lf 7852679219)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 12416622771) (lf 981902380739747986) (lf 16980541676)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 12550758555) (lf 1794139) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 119856431841296) (lf 110510650499207) (lf 110510650499207)) (lf 98967590600866) (lf 127007486173319) (lf 1117024664621220008)) (node (node (lf 114910844690577) (lf 12483584058) (lf 114910844690577) (lf 114910844690577)) (lf 11745419407) (lf 53331750412365) (lf 112434676543674628493180980)) (node (node (lf 84628054252200188107210772) (lf 117660629778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639155) (lf 14564368533) (lf 3514795)) (node (node (lf 1288047087694561294) (lf 138554169589866) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 139101174472891) (lf 53332555816989) (lf 3342675))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 14564335817) (lf 62129722712109)) (node (node (lf 12013707411) (lf 16241680498) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 132506252353743) (lf 1693419988130267192)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 118211594469526) (lf 3473695)) (node (lf 53328528793625) (lf 1532087) (lf 15101264032) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 12953460897) (lf 128108608643239)) (node (node (lf 43432789794827) (lf 128653330300956) (lf 43432789794827) (lf 43432789794827)) (lf 129204227498123) (lf 981897982156300426) (lf 1657386792259289136)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 133602945163411) (lf 63227757748243) (lf 876603)) (node (node (lf 8043618172539944263818) (lf 136353804124246) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 4094124083) (lf 136903762043033) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 1368227) (lf 56630687883271) (lf 136905372803303)) (node (node (lf 113811198828687) (lf 10604027934) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 1504246261309063238) (lf 134706483716275)) (node (node (lf 118208171532435) (lf 117660227125306) (lf 118208171532435) (lf 118208171532435)) (lf 12685090997) (lf 5973385299) (lf 139104597409980)) (node (node (lf 103914654638221) (lf 15704342629) (lf 103914654638221) (lf 103914654638221)) (lf 35738222026805) (lf 6241869851) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 10846928731713944436742) (lf 1035941177416278150) (lf 7181459531)) (node (node (lf 7674638256168252850316) (lf 13825761358) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 62128917192783) (lf 139104664576213)) (node (node (lf 119307817394313) (lf 126456722931776) (lf 119307817394313) (lf 119307817394313)) (lf 12416639127) (lf 48934106488855) (lf 3522833)) (node (node (lf 10805829787) (lf 136355683172466) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 53332555702301) (lf 3490135))) (node (node (node (lf 11476787339) (lf 128653061865496) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 15638012041) (lf 132507057873101)) (node (node (lf 14161207443) (lf 12215238710) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 50029859659787) (lf 117661569302606) (lf 50029859659787) (lf 50029859659787)) (lf 101717107875993) (lf 53332287348809) (lf 3195173)) (node (lf 35736342732825) (lf 1499295) (lf 106994141370980030466244642) (lf 3359079)))) (node (node (node (node (lf 89070240874630) (lf 3252619) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938193) (lf 680003) (lf 127558852821158)) (node (node (lf 96216999387275) (lf 138548935098396) (lf 96216999387275) (lf 96216999387275)) (lf 6862972516324592599178) (lf 5436448843) (lf 132506990739664)) (node (node (lf 47830836371475) (lf 119858981978166) (lf 47830836371475) (lf 47830836371475)) (lf 8929043885775664726162) (lf 118211795902611) (lf 8389566573)) (node (node (lf 33537051025421) (lf 126458467762266) (lf 33537051025421) (lf 33537051025421)) (lf 12685107379) (lf 136904298930377) (lf 3408193))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 434221) (lf 118211393167559) (lf 136904835915945)) (node (node (lf 44533509398537) (lf 133051511095326) (lf 44533509398537) (lf 44533509398537)) (lf 11879702699) (lf 1504245711217672206) (lf 134156727894194)) (node (node (lf 118209782145159) (lf 126456320278586) (lf 118209782145159) (lf 118209782145159)) (lf 16443220149) (lf 7852466261) (lf 3195139)) (node (node (lf 846763051944411276) (lf 128658296356966) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570860061) (lf 14698561738) (lf 3342667))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 5973286983) (lf 129207851638955)) (node (node (lf 1812111379) (lf 14631067738) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 62128917192777) (lf 139104933028021)) (node (node (lf 7969822186296669536392) (lf 136352327729216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 1540279456911376406) (lf 3424537)) (node (lf 720663361889681550) (lf 139100905971869) (lf 53332555800657) (lf 3318163))) (node (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 43435877294091) (lf 130307900154029)) (node (node (lf 10182981059645284720658) (lf 13825851470) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8855301943827363070096) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 128656685744206) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 66526426882073) (lf 3162407)) (node (lf 53330676293661) (lf 35738222010417) (lf 133056612294818) (lf 3211625)))) (node (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (lf 123708011454617) (lf 1679561) (lf 1908841)) (node (node (lf 113809185431687) (lf 100066161770526) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 7315628109) (lf 132506722107568)) (node (node (lf 47832446984199) (lf 128655075131446) (lf 47832446984199) (lf 47832446984199)) (lf 7852171315) (lf 133605361377491) (lf 8389369917)) (node (node (lf 85837127663781805736280076) (lf 136354072559706) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399648923) (lf 9150593986187843240136) (lf 3522881))) (node (node (node (lf 9740205152083120300038) (lf 105562780467216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482915) (lf 118210990497927) (lf 132506789159081)) (node (node (lf 114908697059465) (lf 1425571) (lf 114908697059465) (lf 114908697059465)) (lf 11879702671) (lf 114363102478478) (lf 68727597867123)) (node (node (lf 7896026205551422750854) (lf 136351925076026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828646) (lf 14564368595) (lf 3326211)) (node (node (lf 18144022454287) (lf 138553901154406) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311917) (lf 120410617757850) (lf 3490127))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 5570256915) (lf 15704342563) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 114912858316945) (lf 1135041812513849524)) (node (node (lf 17044376608787) (lf 14630469699) (lf 17044376608787) (lf 17044376608787)) (lf 35737953558553) (lf 118211661586583) (lf 3391773)) (node (lf 35736342749213) (lf 1581243) (lf 1585320401323032608) (lf 3473761))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 129206509478091) (lf 1080994218401956012)) (node (node (lf 99516339658901) (lf 1425509) (lf 99516339658901) (lf 99516339658901)) (lf 32439284424723) (lf 8855378520966094717072) (lf 1024115)) (node (node (lf 120409073885339) (lf 138552290541646) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 123709622509781) (lf 3309867)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 958565) (lf 3309933))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910161) (lf 12953559201) (lf 1612345848116068390)) (node (node (lf 17043571204107) (lf 117658213859356) (lf 17043571204107) (lf 17043571204107)) (lf 10994736873683535806474) (lf 120410416439435) (lf 1657386792527921232)) (node (node (lf 1237015) (lf 16644423800) (lf 1237015) (lf 1237015)) (lf 133603213615283) (lf 47834460741651) (lf 942171)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 9150449853405433495704) (lf 123709622509721) (lf 3473719))) (node (node (node (lf 9597689991) (lf 3342715) (lf 9597689991) (lf 9597689991)) (lf 352291) (lf 47834058006599) (lf 108807456308923179341512744)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (lf 15906218155) (lf 15906480269) (lf 64329148424243)) (node (node (lf 100615582834823) (lf 105565599039546) (lf 100615582834823) (lf 100615582834823)) (lf 12685058227) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 103914386186389) (lf 133055940280416) (lf 103914386186389) (lf 103914386186389)) (lf 102816351084699) (lf 6241869907) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 123154966773776) (lf 92919001325703) (lf 92919001325703)) (lf 1368103) (lf 127008023044231) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 62127843434573) (lf 139104933028083)) (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957927) (lf 16443416725) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 133057014022256) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 139100906021045) (lf 68725987057749) (lf 3359063))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 3288670247) (lf 15638077641) (lf 68727060930637)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 123709085573265) (lf 1693419988130136120)) (node (node (lf 32437673615379) (lf 16241279043) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 1777753) (lf 3490079)) (node (lf 35736342749201) (lf 1532079) (lf 15101198496) (lf 3228003)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (lf 106113677893785) (lf 869298094524989600) (lf 128108608413863)) (node (node (lf 43432789794823) (lf 131951865233436) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 1053955576194228362) (lf 132507057856721)) (node (node (lf 47830433718279) (lf 12214362166) (lf 47830433718279) (lf 47830433718279)) (lf 133603213598867) (lf 102158438020455122562727954) (lf 745531)) (node (node (lf 8043618172539877081226) (lf 138552827412566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4094124059) (lf 136904298930389) (lf 3277117))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 1400995) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 6420178585566483398790) (lf 126454441230366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906349229) (lf 12322785372643846045710) (lf 134706483585203)) (node (node (lf 118209782145171) (lf 119859250413626) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 6241820755) (lf 139104597409980)) (node (node (lf 720662262378037388) (lf 16241279077) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738222026797) (lf 6107586587) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 10847144904496058220550) (lf 1035945575462789254) (lf 130307900334283)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 53331750412305) (lf 139104664576181)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388647) (lf 47834326425623) (lf 3178773)) (node (node (lf 10671579287) (lf 138554706460786) (lf 10671579287) (lf 10671579287)) (lf 106115557073053) (lf 68725987057693) (lf 3539287))) (node (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (lf 7046897705) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 12013756563) (lf 12483674170) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 50031738740763) (lf 119860592590926) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 66526963769431) (lf 3260709)) (node (lf 53328528777241) (lf 1433759) (lf 133606435250403) (lf 3424615)))) (node (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 811075) (lf 1044962122311188646)) (node (node (lf 113809185431691) (lf 10603487262) (lf 113809185431691) (lf 113809185431691)) (lf 8633859947400709554314) (lf 6241755211) (lf 132506990739632)) (node (node (lf 30238650327047) (lf 123157516910646) (lf 30238650327047) (lf 30238650327047)) (lf 8929061900174174208146) (lf 133605361361107) (lf 8389566557)) (node (node (lf 51131384569883) (lf 128657491050586) (lf 51131384569883) (lf 51131384569883)) (lf 12685107371) (lf 123709622395033) (lf 3440961))) (node (node (node (lf 13355901063) (lf 11678122000) (lf 13355901063) (lf 13355901063)) (lf 10773348927599370633250) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 82209907429036952849072140) (lf 136350046027806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510351) (lf 114912858300615) (lf 134156727763122)) (node (node (lf 6715326495144419672198) (lf 128655343566906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16443154581) (lf 7852499029) (lf 3227907)) (node (node (lf 846764701413179532) (lf 131956831289446) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738221977629) (lf 14698561690) (lf 3359055))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 7047094345) (lf 129758144512202)) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 62128917192721) (lf 139104664330421)) (node (node (lf 7969822190145161576584) (lf 138551351017536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 1540278906820018198) (lf 3490073)) (node (lf 1318945) (lf 139100905906333) (lf 53332555800609) (lf 3375457))) (node (node (node (lf 86321394720907) (lf 86871887822876) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 50033081278475) (lf 139104396091597)) (node (node (lf 10182981059645553156114) (lf 14362722390) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1466419) (lf 132506252353681) (lf 136905573990584)) (node (node (lf 120407060603027) (lf 131955220676686) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 66526963769429) (lf 3211559)) (node (lf 35736342700049) (lf 35737953509409) (lf 827491) (lf 3342697)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 123708011454609) (lf 1745097) (lf 66528037642343)) (node (node (lf 113810124972175) (lf 102265185058846) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 14027432139) (lf 1990771)) (node (node (lf 87421443301523) (lf 131953610063926) (lf 87421443301523) (lf 87421443301523)) (lf 4094107701) (lf 120410953375891) (lf 68727329235005)) (node (node (lf 88521223397525) (lf 138553095848026) (lf 88521223397525) (lf 88521223397525)) (lf 103916399583387) (lf 8265118743802991411352) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 9664225296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417385) (lf 127007083520135) (lf 136904835670185)) (node (node (lf 114909770817679) (lf 12214255651) (lf 114909770817679) (lf 114909770817679)) (lf 11745452199) (lf 114363102445710) (lf 66528306159701)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 16443416787) (lf 3350935)) (node (node (lf 17044242358287) (lf 131957099724906) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311901) (lf 53332555817045) (lf 3539279))) (node (node (node (lf 5033287691) (lf 105563317338136) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 14564270279) (lf 129207784521898)) (node (node (lf 5570453523) (lf 15704809578) (lf 5570453523) (lf 5570453523)) (lf 132504104607919) (lf 123709085573321) (lf 1135043461982617780)) (node (node (lf 17044376608779) (lf 15033172035) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023607) (lf 118761685926086) (lf 3359007)) (node (lf 53328528793629) (lf 1581239) (lf 1585320401054597152) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 15637881001) (lf 129207314784459) (lf 1135037413930401964)) (node (node (lf 117108525703317) (lf 15436464230) (lf 117108525703317) (lf 117108525703317)) (lf 63225878470707) (lf 8855446076609772716176) (lf 1024107)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 136903762043093) (lf 3277107)) (node (lf 88521357631633) (lf 1441187618913386528) (lf 1892455) (lf 3342701))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 12953526449) (lf 1612345298024710182)) (node (node (lf 43431850270731) (lf 119857237147676) (lf 43431850270731) (lf 43431850270731)) (lf 129204361732267) (lf 129206509461643) (lf 1657386792527921200)) (node (node (lf 17044108140563) (lf 16912859260) (lf 17044108140563) (lf 17044108140563)) (lf 133602810945683) (lf 63228026216531) (lf 942139)) (node (node (lf 6862900449933387776138) (lf 131955757547606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1531963) (lf 136903762043081) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 417827) (lf 56630687948871) (lf 108807751456828358694338600)) (node (node (lf 113810124955783) (lf 119857371365406) (lf 113810124955783) (lf 113810124955783)) (lf 12685025453) (lf 1062963875027697804) (lf 7718199347)) (node (node (lf 118207768879239) (lf 12482797626) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 1089990970954113170) (lf 16980541628)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (lf 846779546229620890) (lf 6241869899) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 126453501706256) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 1035945575865450695) (lf 7315742819)) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 53331750412361) (lf 136905641320661)) (node (node (lf 101715094446217) (lf 123158187999296) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957911) (lf 1098997070630109332) (lf 3326217)) (node (node (lf 88521357615255) (lf 136355548954736) (lf 88521357615255) (lf 88521357615255)) (lf 139100906021037) (lf 53332555767837) (lf 3424599))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 7046766631) (lf 14027399305) (lf 110016824868412175078228012)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 132505178595473) (lf 1693419987324829752)) (node (node (lf 50029859659795) (lf 16643981379) (lf 50029859659795) (lf 50029859659795)) (lf 101717107974297) (lf 53332287348821) (lf 3522847)) (node (lf 53328528793617) (lf 1532063) (lf 123709555343520) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 581699) (lf 127008828350631)) (node (node (lf 9961376916589078724614) (lf 133051376877596) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 129204361715851) (lf 1053962173263995018) (lf 132507057856689)) (node (node (lf 47832447000599) (lf 113261912113206) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 120410953392339) (lf 13946297028757492023354)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 3959840795) (lf 123709622493337) (lf 3350935))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 7600842271574514024582) (lf 128653464518686) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906218125) (lf 1504246261309063182) (lf 133605898215603)) (node (node (lf 118208171532423) (lf 123157785346106) (lf 118208171532423) (lf 118208171532423)) (lf 16443187381) (lf 7852433491) (lf 3162371)) (node (node (lf 846764701413228692) (lf 16643981413) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738222026781) (lf 12765561280206010400794) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 1646665) (lf 130307900334251)) (node (node (lf 7674638256168252833928) (lf 14362632278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 62127843434513) (lf 134706483601589)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388631) (lf 1540279456911474758) (lf 3293461)) (node (node (lf 10671579279) (lf 138555109113976) (lf 10671579279) (lf 10671579279)) (lf 139101174472877) (lf 105181121517887267174711324) (lf 3391835))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 1663051) (lf 139104127639757)) (node (node (lf 14161240211) (lf 12886327360) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 85232590957988797898440714) (lf 123159127523406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297241) (lf 53332287348761) (lf 3309861)) (node (lf 35736342732817) (lf 864793395251757214) (lf 128658297348258) (lf 3457383)))) (node (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (lf 106113677861009) (lf 696397) (lf 127558852591782)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 7315497035) (lf 1085497268139327664)) (node (node (lf 47830836371463) (lf 12214640694) (lf 47830836371463) (lf 47830836371463)) (lf 8929061901273685835922) (lf 120410819158163) (lf 8389566525)) (node (node (lf 51131384569877) (lf 131956025983066) (lf 51131384569877) (lf 51131384569877)) (lf 12685107355) (lf 136904298930329) (lf 3473729))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 1384611) (lf 113812943986823) (lf 136905372803273)) (node (node (lf 82209907429036952849072136) (lf 138549069316126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 114912858300559) (lf 133605831098546)) (node (node (lf 7896026205551489900690) (lf 131953878499386) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1499191) (lf 6241820693) (lf 3285391)) (node (node (lf 1302559) (lf 133056342933606) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 14698496154) (lf 3440975))) (node (node (node (lf 1138699) (lf 11678187544) (lf 1138699) (lf 1138699)) (lf 127004935774343) (lf 5436416009) (lf 129758144512170)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 123709085573325) (lf 1135043461982863540)) (node (node (lf 7969822190145161560200) (lf 13825065027) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 119311441748167) (lf 3522841)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 1585320401323098192) (lf 3408225))) (node (node (node (lf 112711552835723) (lf 10940022812) (lf 112711552835723) (lf 112711552835723)) (lf 12416589993) (lf 99740291233316286277107722) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 14631157850) (lf 86321931657363) (lf 86321931657363)) (lf 32439284441139) (lf 8855446076609906966728) (lf 1121530463204868280)) (node (node (lf 102814874558603) (lf 133054732320846) (lf 102814874558603) (lf 102814874558603)) (lf 106115288604825) (lf 66526963769417) (lf 3309863)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 860261) (lf 3178861)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 7084274890716363292816) (lf 1745101) (lf 62129454243913)) (node (node (lf 113811198713999) (lf 105563719991326) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 15906480331) (lf 7852679267)) (node (node (lf 118207768879251) (lf 133053121708086) (lf 118207768879251) (lf 118207768879251)) (lf 7852204085) (lf 133605092909203) (lf 14020088509751603462204)) (node (node (lf 88521223397517) (lf 126458870415456) (lf 88521223397517) (lf 88521223397517)) (lf 12550824107) (lf 9150562459341049888920) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 113259361976336) (lf 84122371432583) (lf 84122371432583)) (lf 1482921) (lf 127008023109831) (lf 1080992019110232232)) (node (node (lf 97316510998665) (lf 12215148598) (lf 97316510998665) (lf 97316510998665)) (lf 96218744414351) (lf 113813011087502) (lf 66528306159669)) (node (node (lf 31338296188951) (lf 12885450816) (lf 31338296188951) (lf 31338296188951)) (lf 1396146674501730326) (lf 14295916693) (lf 3449251)) (node (node (lf 1288047087694594070) (lf 133056611369066) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 3162451))) (node (node (node (lf 5033385995) (lf 10201096216) (lf 5033385995) (lf 5033385995)) (lf 6715398561535624495238) (lf 15638012103) (lf 1941613)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 132505178595529) (lf 2039929)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136281) (lf 118761685926038) (lf 3408159)) (node (lf 18144022437905) (lf 1581231) (lf 15101264080) (lf 3514795))) (node (node (node (lf 918828891648401546) (lf 105563585773596) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749897) (lf 120410282221707) (lf 1135039063399170220)) (node (node (lf 117110136348821) (lf 15704899690) (lf 117110136348821) (lf 117110136348821)) (lf 63225610002451) (lf 1728595) (lf 1024091)) (node (node (lf 120407194820747) (lf 123159664394326) (lf 120407194820747) (lf 120407194820747)) (lf 7084382990303170461848) (lf 119311441764505) (lf 3309875)) (node (lf 123705863954589) (lf 1441187618644951072) (lf 57731273252903) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199a4e8c51b0ab9 0xb4447749d38bf2 0x12aa4ebc83513ab 0x118c21049d98996) (w 0x12fc22d84ba93b7 0x277e4eb868a93bb 0x1d724f0c82b0fd5 0x278e3c8875d9056)) (q (w 0x18744d349e5837e 0x20ac3c849e7933e 0x27ae0b681be93d3 0x12ea4f6c06b0159) (w 0x27c604f89ef89b6 0xffc3cdc7450f35 0xffc3a1879893e7 0x206440b49f58eca))) (q (q (w 0x1b8c4fcc79513ef 0x205c40c880293f7 0x27fe23185a093fb 0x1082500c5ed0c21) (w 0x1d7440a4a038b12 0x205c40c87d8940b 0x1b94504c5dd140f 0x28360f485dc9417)) (q (w 0x1f52507c61d0dc1 0x284e0e18a118eba 0x1b9250ac82b1029 0x205250bc73f102e) (w 0x283c3008a1993c2 0x20ac3c54a1b8c3a 0x22c426a88308f17 0x1fbe3a087ee943b)))) (q (q (q (w 0x16ca50fca150f01 0x9d43214a218906 0x289601684bc9447 0x12f44edc49d13b5) (w 0x28a64158800944f 0x28ae26d84e10841 0x1fe23a2c7450ecd 0x106433387a11026)) (q (w 0x28b635486548ff3 0x12f2517c423097d 0x108c2a74a318846 0x2264146889c9467) (w 0x13540fb85dc851b 0x28de0938560946b 0x28e6384870b1259 0x12fa51dc16d0381))) (q (q (w 0x18744ef4a27944e 0x7a40f2884493bf 0x8bc1868012947b 0x29061ae833a947f) (w 0x1582521c32f0db9 0x1faa522c45b08c6 0x1082523c6851452 0x292622d844b09b2)) (q (w 0x292e0f181090385 0x1c92526c323061d 0x1a4a527c2a1054a 0x14ec4ed4a518cd2) (w 0x16d42f185e514a7 0x162c37c4a558b6e 0x296636286b494af 0x70a52dc6690ca9))))) (q (q (q (q (w 0x24f252ec3fd13c6 0x24921e0c9550782 0xf061e083d10792 0x226252fc6370de1) (w 0x55a530c3e107be 0xdac0a64a6386aa 0x299e3ef87dc94cb 0x201c3dc4a698f32)) (q (w 0x1eee3ef87ba94d7 0x176a39fc73f0f05 0x5e400947839422 0x1bfc49e4a6d82ea) (w 0x29b44964a6f925a 0x234c0094a719186 0x5ec0b9817711a7 0x23a40094a7194e2))) (q (q (w 0x231e463801294e7 0x4a46bc8d70025 0x10fc25c48c39186 0x108426b85e494eb) (w 0x29de2f185950b1e 0x280a53cc4790b6d 0x29dc4b54a038afe 0x62c006818894f7)) (q (w 0x62e26b84208313 0x20ac3c04a7d9282 0x29fe4fc86e48f03 0x1e1a540c7810f21) (w 0x1d9419f8a838e86 0x17944ed85b2950b 0x2a2640c87c6950f 0x2a362a98a8b8ec2)))) (q (q (q (w 0x2054547c82b0f89 0x2a4e39f87609523 0x4a54ac0e70275 0x2a243db48bf917e) (w 0x24441ae898a952f 0x15b44904a999286 0x1f5254dc9151222 0x20a44134a9d951e)) (q (w 0x1d0e3a18764904f 0x269a3b2c9e90f89 0x27a648a894706ba 0x1db418087370ef9) (w 0x1df646782428e6f 0x90a467c79f0831 0x1cf43b848e991d2 0x3ac2da473d846a))) (q (q (w 0x2a7e36286f48ee3 0x1aca550ca6907f9 0x1bc0094aa38d8a 0x2a9e2f68656954b) (w 0x1f54554c82b0f69 0x1f3e41487ce9557 0x1bc2556c4330979 0x29ac3b14aaf8d8a)) (q (w 0x185a559c4b11563 0x2ade1298ab58c5e 0x70a55cc7ef0f91 0x2aee44c88f31566) (w 0x265255eca8d0385 0x2afe51c89350e1a 0x2b0644c8abd11e9 0x185a561c4850b65)))))) (q (q (q (q (q (w 0xebc4494ac584b2 0xebc49c4ac78762 0xef44834ac9911e 0x27d40e14acb90f2) (w 0x2b3e45d8012959b 0x1a6a465c8cb0025 0x144c2af4a499492 0x9d434d45138afe)) (q (w 0x11943204ad184de 0x1a6a569c6990d2a 0x201256ac46308d2 0x19642f94ad78e82) (w 0x15b44824ad980e2 0x18b42364adb91ea 0x196256fc4df15bb 0x19fa570c2a1055a))) (q (q (w 0x107c27e4ae38942 0x110c25e4ae5883a 0xe1411f838295cf 0x12fc24e848e8707) (w 0x110425e4385897a 0x8f4120838095d3 0x2bb613e846c95d7 0x2bbe097812b0025)) (q (w 0x1cba578c4c10979 0x143b48af39042 0x186c3714af5846a 0x1af635e86e495ef) (w 0x40a57cc5790dc9 0x1cbc00245438a86 0x116c226472f8e62 0x2bee01a84bc8e63)))) (q (q (q (w 0x1cc625f87310975 0x2bf61ad835d10e1 0x2bfe475835d11dd 0x5ec53680a90525) (w 0x137c2104a6d80d6 0x2be61af8af89603 0x19722f8c2310be1 0x12fa581c06f00e2)) (q (w 0x119427c4b058906 0x1972583c6950d32 0x1b9a584c06b00da 0x19a432b4b0b8c3a) (w 0x28a651487b4961b 0x1c8a3a0c7410f2d 0x1d044024b0f8d72 0x2c4634483ff0e83))) (q (q (w 0x1ae4589c3a90e4d 0x2c5e26a868a962b 0x227a58cc6690e45 0x2a0419e4b1b86ba) (w 0x2c3a58fc3fb163b 0x1ae43934b0f8cbe 0x2c8e0c185b49643 0x2c9639483330e45)) (q (w 0x1492593c5150b65 0x94c30a4b298a7a 0x2cae16c80c88c2b 0x1ca2596c6910cf5) (w 0x20843df4b2f8cbe 0x2cc635c86e48f7f 0x177a3d6c8210f59 0x2ac5674b3389c6))))) (q (q (q (q (w 0x120c2dd40ab814e 0x2cde4eb8900966b 0x200259cc61b0de1 0xd7c4a94b3b951e) (w 0x2cfe1f688ee967b 0x157c5a0c45d0895 0x146c2dd4b438ac6 0x2d1e40c87ec968b)) (q (w 0x29f25a4c43f097d 0x12ea53ec94109ba 0xecc43f4b4b80d2 0xcc01b85628767) (w 0x2d3e073855e969b 0x1ed25a8c45d0abd 0x11942ef4a15942a 0x2d5612082f296a7))) (q (q (w 0x1902529ca530ac1 0x1906349869904f6 0x10825abc5410841 0xf5a5acc57b0b02) (w 0x11042b14b5b854e 0x127422d842096bb 0x10825afc5df0ac2 0x2944774b618b26)) (q (w 0x1be419786da96c7 0xc941eb46db8de2 0x2d9e2b986e496cb 0x1bc437a827d0c7d) (w 0x62e26e818a96d3 0x12e226ec17d159d 0x1cfc19e4b6b89c6 0x2dbe401868a96db)))) (q (q (q (w 0x10640028af30f3d 0xbdc17d8af495e7 0x8de11b801285f7 0x1bca5b8c4ef0841) (w 0x118c2f14b738c36 0x15043914b758bca 0x13e027842096ef 0x1772550caa10bb1)) (q (w 0x1f7c4044b7989aa 0x2df628d855e96f7 0x28da5bfc47d0b6d 0x14542da4a379406) (w 0x2e0e24184b89703 0x2e1631e85870de1 0x2e1e378827d0de9 0x241a5a8cb510ac5))) (q (q (w 0x1cdc11a4b898e4e 0x2e2e18d86a30e6f 0x1c344e2851b132d 0x2a2c2a84b8d8e0e) (w 0x193433d4b8f837e 0x1c8c358849f055a 0x28442ec4b918e4e 0x16ca5cac1bf1727)) (q (w 0x42c0df4b978a36 0x2e6e30785f09733 0x2e7610e84eb0bc9 0x11d6238847515e5) (w 0x2e7e232845b0c2d 0x1c8a5d0c5ed0d61 0x1c42464ba3855a 0x70a5d2c5b50b66))))))) (q (q (q (q (q (q (w 0x90a5d3c33d1526 0x2e1c391832b055a 0x29fc1fd4ba98dea 0x178c10984fa94ff) (w 0x107c20e85df1757 0x186c35c86e0975b 0x2ec630886b1175f 0x1525d9c2e90d29)) (q (w 0x1a6a02ac02b08c2 0x2a742ee4bb58c56 0x92a5dcc553176f 0x188630386010c42) (w 0x2eee2ca858f0841 0x1b9c163861b0d35 0x2d825dec36507fe 0x13a45b84b618b1a))) (q (q (w 0x2efe50885dc96e3 0x2242668bc18382 0x2f160af81be9787 0x18742bc8a090dcd) (w 0x42c2b78a8c9413 0x143c2454bc79732 0x10fc2b14bc98842 0x2d2e0388b4a9797)) (q (w 0x19525e6c9d707fd 0x2dec3ee4bcf8cde 0x187c269868496f7 0x240c28d88f68c3f) (w 0x1ad25e8c6fb0dfe 0x2aac2554bd385ea 0x2a0c3e54bd58bba 0x1ae45e94a83867a)))) (q (q (q (w 0xcf25e9c6e5067a 0x2f5e0df8a939526 0x2f660df85ad0aa1 0x1e7441587670f8a) (w 0x70a5edc7e10faa 0x2f7e2a88bdd9516 0x1a125dfcbbf037d 0x2a340df4be18996)) (q (w 0x184a5f1c119151b 0x131c2ee4be58c5e 0x2fa60ee887897cf 0x23b25f5c1e310ad) (w 0xf2443c4bed8e1a 0x17042e1890717df 0x2e262e08b8917e3 0x1b2c5f9c6ff120d))) (q (q (w 0x1e9e3d3841897eb 0x7545fbc15110ad 0x2fa40df4bf9827e 0x2f925f4c15902f6) (w 0x2f96121867f04ae 0x23ba5fdc0370c25 0x13042ef4bfd86ca 0x180450c86e697ff)) (q (w 0x286647e89010c3a 0x2fca600ca6111dd 0x86c53b4c038cd2 0x291e5238600980b) (w 0x1bc2603c3e717d9 0xec44764c098d1a 0x29841f38c0b91de 0xf6c4764c0d9132))))) (q (q (q (q (w 0x43c0fc8bb8981f 0x18742658a469823 0x30563ef87ca9827 0x179a60bc291147d) (w 0x46455d4c198432 0x130441a88990112 0x177c0ea82190406 0x23b260dc8f30bc6)) (q (w 0xf9c44c4c1d8e02 0x308637f88f6983f 0x27f43424c23920e 0x23f4480861d141e) (w 0x1e263ce8788984b 0x215a613cbbd11dd 0xd42af4c299836 0x130425c4c2b8aba))) (q (q (w 0x12ec01884b8985b 0x110401684be985f 0xf746054c3196ba 0xe4c5f64c0b87c6) (w 0x1ad461ac7271867 0x23dc61089070d96 0x30e61d08c1c986f 0x46444c4c3b920e)) (q (w 0x30fe2d98c36987b 0x310648084cb1849 0x1adc5c086cb1875 0x30dc61f864d0d62) (w 0x1a145bd85d6986f 0x30fe1d282929877 0x30a62b285731851 0x112e615844b0ab9)))) (q (q (q (w 0x75416380cb1069 0x2262058c0830162 0x1132621c835013a 0x702622c4b9185e) (w 0x13540f385db1422 0x25444c883502da 0x30bc04180130142 0x284647688bb0976)) (q (w 0x1be2623c3dd11dd 0x19bc5f94c4986da 0x30dc626c4211897 0x1ac60b8292989f) (w 0x314e2c185de98a3 0x30fa62acaff0dc5 0x16cc47b4c3f80de 0x30dc210849f189e))) (q (q (w 0x313e0f48898986f 0x14ec62bc53d16d1 0x30dc625842118b3 0x1a1459d854e98b7) (w 0x2fda59dc4cb084e 0x4145fc413f827e 0x1b9c2a885dd06aa 0x201c40d87c90fb6)) (q (w 0x13045fbc685100a 0x2b6c59d88f3188a 0x144429f853b11ea 0x241430e8c4b0842) (w 0x13fc32f890118b6 0x300c47c88fd186e 0x312e62c8c3697f3 0x286c50c831f0d85)))))) (q (q (q (q (q (w 0x1f9c40784230bd6 0x1e9404d87d3097a 0x13542688419106a 0x22e447884c109a6) (w 0x2fdc48088fd11f6 0x23cc24380130dfe 0x241456d861d1676 0x1a7445d89011896)) (q (w 0x14a427f865f0c8a 0x23d429d853f0a32 0x30dc24f84210a22 0x23e45fc8c0311fa) (w 0x1a2405884b097ef 0x1f5440087b70bba 0x1f143e3882b1032 0x6fa058c4cb0a9e))) (q (q (w 0x1d9c3108bf98232 0x1f843ef879d0fe2 0x17340ee85db0fba 0x4c44c8879002a) (w 0x23b40c2818102f6 0x1f9c3bb85eb0e02 0x159c20c87a50fa6 0x132c21380b10ad6)) (q (w 0x22e44788c4511e6 0x191434e88fb1176 0x23f429084ff0cbe 0x1284248851b11ea) (w 0x5643358901094a 0x19bc483849f0b6e 0x2fdc47b85150842 0x177a058c8f9186e)))) (q (q (q (w 0x160c310c4210942 0x2d8462b47678a22 0x2e6444c4bf78842 0x23b42db818102b2) (w 0x1d8437f870111ee 0x109c2a787c71032 0x165c42b8c4511e6 0x17942ef81d50aca)) (q (w 0x127c33784a1120e 0x1d9c47a84ff17ee 0x1d9e47e8c370162 0x2d8429e8c090bbd) (w 0x30dc3b3866b0842 0x86442b47678162 0x1f8c410879e8f8f 0x1b042f5879f8832))) (q (q (w 0x1a1450786010992 0x1f7c40088150fe2 0x153c3e287cb1056 0x291a3e5c4270c3a) (w 0x1f4c26787e70bd6 0x215c10c87a5106a 0x15a42b985e10832 0x109c3e585650ae2)) (q (w 0x2f4447a8c4511e6 0x127c33784a1120e 0x23ec45c88f10922 0x13fc32f86450d3a) (w 0x240430e80b1186e 0x1f2e47e8767120a 0x1f2c210853b0bbd 0x2bfa5fbcc370162))))) (q (q (q (q (w 0x178c39383e3080a 0x1bfc386890711da 0x275c1fe4c038dce 0x75410d83a911de) (w 0x1bfc48385e30e4e 0x1394601857310ae 0x2014403881b0f2e 0x240430e84c10d0a)) (q (w 0x15c43cf4c038cbe 0x291c2a784710bd6 0x300c47984270956 0x201c41587c90f6a) (w 0x130434288051002 0x14f447b88f517ee 0x14a428a85110a76 0x240430e87cb0842))) (q (q (w 0x1a7447d88b911e2 0x30dc27f865f0c8a 0x23f43b389050162 0x108428a8c208163) (w 0x1d9e334866b120e 0x203a058cc370162 0x106436187a50fa6 0x2fde30e86008f97)) (q (w 0x18cc30982710df1 0x108433982429807 0x1aca625c53d0d92 0x9543094c578686) (w 0xc0c3594c598c66 0x2ea43934c5b8d92 0x19bc36284210a76 0x122c00384489753)))) (q (q (q (w 0x148455285b698bb 0x197412b86ff11ee 0x241c319849f0c26 0x14f43628c4b0842) (w 0x2c42f68c371176 0x197461f85b6954b 0x1454210849f0ce6 0x1acc47b8c3f8bda)) (q (w 0x2c42f68aa50dfe 0x22ec61b8ba9120e 0x1e863d08418954b 0x2ea612a8c17061d) (w 0xdc00984870891 0x190c32e86110c26 0x97a625c23d054a 0x184430983030886))) (q (q (w 0x2ea262fc6430486 0x17b430886130886 0x1f542eb4ba9847e 0x1f14508882b0982) (w 0x108c221854f182e 0x317c5d482750c32 0x17b432e89011176 0x184c01b84489423)) (q (w 0x186c631c61118c3 0x23cc2658c3b18cb 0x31a6221861898cf 0x31ae243801304ae) (w 0x197c6338c5f1422 0x2b6c47a890109fe 0x1444625853d0d66 0x2a9461b8c4d0a32)))))))) (q (q (q (q (q (q (q (w 0x284645d80b10bda 0x6b43ea81d50bb9 0x1bc032882b0982 0x314400987c50976) (w 0x186421184430a9e 0x17b432e8ba904ea 0x1962f68c5f18d6 0x108c40387c90a9d)) (q (w 0x9d43428619100a 0x132c631861b0c86 0x170c43c806511e6 0x2b6c3598c4b1422) (w 0x144429f853d11ea 0x197c45d8c4d0a32 0x2c42f68c3709fe 0x1862032caa51202))) (q (q (w 0x3192402c6111446 0x1ae400986e1185e 0x30fc2db86b300de 0x197425085210a36) (w 0x17b428a8421093e 0x153c3e2882b102a 0x23dc28d88f515b6 0x30dc27f88bb00ca)) (q (w 0x2a944028423120a 0x1882032c0b10bda 0x188661b85110aae 0x312c3598c350cfd) (w 0x313420f85190a7a 0x23e43108c371176 0x2c42f6880500ca 0x190c5fd4065954a)))) (q (q (q (w 0x1b74037823f0026 0x19bc359865d0b6e 0x14842108c3f093e 0x201403288f70a2a) (w 0x17b461b88bb154a 0x18ac37840658162 0x188601784bc8163 0x19661b876700c9)) (q (w 0x2bfc1af821b10ad 0x2b2c1fd476791d6 0x288e36287229423 0x2a9632c829117d9) (w 0x47c5d4cbeb1131 0x2bbe45d801315de 0x2fae0f381fb1801 0x11bc32c4bfb906a))) (q (q (w 0x1c9461986b4986b 0x19437f89070d8a 0x30fe1d18c1c986f 0x23dc625c47d0b65) (w 0x30de2108c37189b 0x3112628c03f018d 0x10840c58c5f88f6 0x319e1f388ec98cb)) (q (w 0x1ad2635c6ff1899 0x215a636c6c90606 0x31c62a98c6f8216 0x31ce2a98a9d0bad) (w 0x1b723d2c7a50831 0x31d635886b70652 0x3152635cc6b0841 0x1ad41f186b907b6))))) (q (q (q (q (w 0x20ac40a8bed182e 0x48c0564c558fd6 0x12fc2d084db00d6 0x108c2ae85630972) (w 0x19542f48c550c02 0x19423d8c310cb2 0x276262ac9050842 0x1f543db85d70b4e)) (q (w 0x1fac3f6882b1032 0xa745b747eb8996 0x205c33388190fdb 0x20843708c410fee) (w 0x17ac35887e30d72 0x23ec45c88f10bd2 0x23f430e86450d3a 0x1802333c9010996))) (q (q (w 0x240447e861d0fd6 0x4c2408aa48fef 0x108c2b18127023e 0x15942d086670fee) (w 0x23e462a88f30896 0x108424880651176 0x240461b89050c3a 0xa4a552cc6b11fa)) (q (w 0x129c25d839500c2 0x11ec26b865915c2 0xd940f583fa80c3 0xf0c43c88ef16df) (w 0x1e5438688ed0792 0x1b8442b88171032 0x18422585650b0a 0x1c8c39486b90752)))) (q (q (q (w 0x108403288bb154a 0x240461b89050c3a 0x186635890711fa 0x1964394839517d9) (w 0x1fda552c47b102f 0x2a9447984270cce 0x124447e806515b6 0x312c47a88f7120a)) (q (w 0xe6432b4667920e 0x1fde50d85e90d6e 0x277c50dc74107f9 0x130427581d513ae) (w 0x1fdc2b285df0bc6 0x1c3447683c311de 0x1ca421386b90752 0x23e463288f30e46))) (q (q (w 0x23dc03088f50cce 0x19463589071896 0x30dc482842111fa 0xa743fc40619202) (w 0x1fde50386e08ccf 0x1762552caff07f5 0x7e46004c3783ba 0x99c3144c5583c6)) (q (w 0x310a133c6010c0e 0x205a314c1e903f6 0x241c5118641093a 0x18421080650dfe) (w 0x5845f788ec80c3 0x140423a481782da 0x153c311801f0a12 0x1f1430086070956)))))) (q (q (q (q (q (w 0x1f7c41587f10f6a 0x175c63987dd0faa 0x184626401f884e 0xf8c47540618842) (w 0xff4477447591da 0x23bc17688348a13 0x1c92311c1e903ce 0x1945f986c71866)) (q (w 0x1f1603086c70d6a 0x30723eecc390b69 0x1f7448343a5874a 0x1943e288f71446) (w 0x1f1603086c70d6a 0x182619c1190679 0x28545074bf597ea 0x41409f4a1593b2))) (q (q (w 0x1f24372855306aa 0x7544158807102a 0x12ac5ea87b50f72 0x285448086410982) (w 0x112c47a8adb084e 0x16cc237848311e6 0x24140328bf511ee 0x150435c88fd0f8a)) (q (w 0x308209fc0610a8a 0x157422584b50b66 0x288447b47b58bbe 0x2b2c53f47b98dfe) (w 0x215c477857306ca 0x2eb427d8219043a 0x178c0ea85df083e 0x87c60d88ea900f)))) (q (q (q (w 0xf6c1f183e702f6 0x1c0447b88ed0b6a 0x109c40384f50dfe 0x1ed447a87b911e6) (w 0x4fc47c85df0bc6 0x1ae447e87c5120a 0x18436589070a82 0x4fe55288ee80c3)) (q (w 0x1ad437f87dd11ed 0x1940308723120e 0x1ed607e854680c3 0x122a3dcc723120d) (w 0x1f1632b865500e6 0x1f7647e8bf71201 0x1ee2403c6cb0e45 0x22e4478801f0b82))) (q (q (w 0x46447547b991f6 0x2fd630d86949057 0xa4a60dc42713b1 0x2e021ccc3990542) (w 0x1b2c48386b7074a 0x107c039848b0d62 0x30e621f855c874b 0xe94621c4831841)) (q (w 0x1ac455386cb120e 0x18403285ed0caa 0x23dc3948bf2874b 0xe641d2842108fa) (w 0x17b435b865500e6 0x22ec0328061154e 0xe96315869280c3 0x29fa45dca910a9d))))) (q (q (q (q (w 0x2240e04c4d86ca 0x22455981c098cb 0x31ae04488349567 0x108429e87231845) (w 0x17ba63bc06100ca 0x8bc18a45ef8462 0x97e115825e862b 0xc4a2f9c2310be5)) (q (w 0x8b41494313845e 0xa5e11682968527 0x98214ac22d0529 0x8bc18b42618456) (w 0xc461178310862f 0x2932187c22f061d 0xfc459b4a4d845e 0x28605080aa966f))) (q (q (w 0xa12055c22f0731 0x17dc3124225844a 0xe662fd86c2850b 0x11da218c40f0861) (w 0x17dc31344778822 0xc0611383008c4b 0x1432125c2230495 0x88c126450d8826)) (q (w 0x10be207842e849b 0x17aa216c40f0859 0x47c28945eb8452 0x189e21a8ade8a27) (w 0x2e2a361c22d14d9 0x8c456c4a6d8bf6 0x2b7e2b78c1095b3 0x7a5c5c00b17c9)))) (q (q (q (w 0x1ce4002401f8ada 0x1cee39d80048e73 0x12399c7330009 0x1da411a40058e6a) (w 0x1da63b582348e6b 0x8d23b5c76d0469 0x1e8c20c42358ede 0x1c3e412870e8833)) (q (w 0x1d4a3adc8290eb5 0x1f7c3aa47539032 0x1d2e3ce874a8eab 0x1f8a3abc79d0ead) (w 0x20843d4476d9042 0x1dce41087728edf 0x1da2399c8230e65 0x204c3f247699046))) (q (q (w 0x1640980048f3b 0x1daa3d0c8130f41 0x1ffc20c476b8ffe 0x1d263e987488833) (w 0x1ec23a7c7d30e9d 0x1f4c39c47a38fa6 0x1e963e987a48e73 0x1de23a3c78f0e8d)) (q (w 0x1e3c39d47798f1e 0x8ae11580128e77 0x4a11dc23b0025 0x8b400942318462) (w 0x8be1178012845b 0x4a11cc2390025 0x225c009478f9192 0x1ec647180128f53))))))) (q (q (q (q (q (q (w 0x4a3e9c8770025 0x237400947df91ce 0x4e41980128fc7 0x90a005c00b0485) (w 0x44121400f801e 0x17d420a85ea8023 0x17ae2508b2c8487 0x2b622fac22714d9)) (q (w 0x79c5e147e580de 0x204e0f18bc68fff 0x31da40ccab90c01 0x208603084210a2a) (w 0x208e032872317e5 0x23b448383950e51 0x1aa432b870d0dfe 0x23dc03080651046))) (q (q (w 0x12ec0358ace9047 0x20a645d8a0e904b 0x11f432c8c3f0b6d 0x19543548723120e) (w 0x184032882308fa 0x111429148219042 0x2932411c0f1045e 0x17bc3584347868e)) (q (w 0x21de38488f69067 0x22ee410889791fe 0x241a1f9c3f30dc5 0x237636588c98dfa) (w 0x108445d85150d62 0x238e41088ff0bde 0x239e007800b045d 0x2084536c70911fd)))) (q (q (q (w 0x148c07886b295b3 0x2f0e1b283fe965b 0xff25e3c6750c81 0xfac44c4be58f36) (w 0x22641f588ea9823 0x2b0261fc10b021e 0x1ce43bf4c778112 0x23bc626885698f3)) (q (w 0x6840c382090406 0x31d439483a90736 0x1ae435b80ed120a 0x2322626c1d50d62) (w 0x177c2b28c4d0d8a 0x11fc24f849d0bca 0x17bc2da86b10b66 0x16da626c41f11fe))) (q (q (w 0x154263dc49d0742 0x80c44c81191506 0x177c3b385650b3e 0xc244758c7b0bca) (w 0x13fc471841f05ea 0x241445d851b11ea 0x23ac61488289507 0x240447983e3084e)) (q (w 0x31ee47e84e909ae 0x31f63728a910aa1 0xf8c47587670232 0x15942cf82031132) (w 0x1ae463d85e50bbe 0x107c2f78a830d66 0x313428d88f509fe 0x241445d882111c6))))) (q (q (q (q (w 0x31ee23c8c449507 0x2a0c63fc70b11d9 0x2262541c82111fe 0x109c0e58c819566) (w 0x20d42db88f302b2 0x1304275849d09ae 0x23f42f185df03aa 0x23bc1e187269907)) (q (w 0xcf437e835b120e 0x43c2a887cd0f12 0x321617a830911d6 0x23b448386c50d66) (w 0x165c42b870b0dfa 0x23d45418c830aca 0x23fc62684ff0a36 0x238c45d88210bde))) (q (q (w 0x238e3c4833c9177 0x1ada541c16117f1 0x702626c6b30a7a 0x321e2598c839562) (w 0x2262644c3dd11d5 0x1b42474c8b8382 0x323e25e84b9191b 0xaa433e4c918c12)) (q (w 0x324433ec6930d36 0xe8463f88fe9923 0x1ad456c88f70b6a 0x108447f88dd1042) (w 0xab433d48dd9042 0x225a649c7230e4e 0x208421088dd0a2a 0x13944eb8688912f)))) (q (q (q (w 0x2b2c1fe48dd8982 0xec450d4c9593ae 0x325e2888c389437 0x130427a8c6b095d) (w 0x326656b868898d7 0x13ac64dc2130bc9 0x28ce27f8a32993b 0xffc64fc9f90dcd)) (q (w 0x1a6434982c70c36 0x328e20586989943 0x3c008800b159d 0xbd427f86b4994b) (w 0x32a61228616994f 0x320c2574cab8c36 0x32b604484cf1907 0x32b25d7cbaf0d25))) (q (q (w 0xf0c3944caf83be 0x20aa658c6fd120e 0x31fa415ca6107ba 0x32c641088ff1962) (w 0x76c04481191599 0x226443c88eb15fe 0x23bc0c0817b07c6 0x23fc65889d718fe)) (q (w 0x20d456c88f71042 0x2404479851b11ea 0x13a426b85b30b6e 0x23dc275849d0942) (w 0x32c6482889715b2 0x23cc6578ca31201 0x5642378479093e 0x167c28d85b50b66)))))) (q (q (q (q (q (w 0x86c41a889910ae 0x179420f8b9d0412 0x232447f4b9d8bbe 0x18bc15382ee9193) (w 0x19d434986990e52 0x12bc324868885df 0x1e445548089099e 0x2b2324c79715ae)) (q (w 0x29e425d8c2f030a 0xf8c57f4ca388f2 0x23cc32483ff195f 0x2cdc38588ed1946) (w 0x20d446482ef1202 0x167c10182191132 0x107c45d882111fe 0x177c2f281d5120a))) (q (q (w 0x23dc6588b9d11de 0x23fa177c89715b2 0x4cc56748bb8dfa 0x11145674b37825a) (w 0x1ae41d48a7e9947 0x127c46487230e52 0x146c42b85b306ca 0x2e7447782ef0b0a)) (q (w 0x17942ef81d50aca 0x225c56c88f71042 0x2262177ccb1120a 0x7ac0f0887902e2) (w 0x32c627f85b4973b 0x32d62a88cb382b2 0x16ca65bc3e311d9 0x32e6629851b093a)))) (q (q (q (w 0x31fa65dc10b171d 0x23fc65d88990302 0x165c42b81d502b2 0x17942ef84ff0aca) (w 0x127c25085b30b6e 0x32e447a88c91446 0x208456c88f705de 0x148405042ef912e)) (q (w 0x225e3cd8a109043 0x31f2464c70511ed 0x1c144814a11821e 0x2b6263ec8f715b3) (w 0xde46524cb985de 0x113425e4cbd86e6 0xfea226c06d000e 0x28a42554cbf93c6))) (q (q (w 0x14f43934cc18d0a 0x33160df88989987 0x19fa663c3c90e4d 0x1582664c65d054a) (w 0x197c3424ccb820a 0xd7c5084ccd8e46 0x42c0ef8bde9423 0x19a43e24bdf8ae6)) (q (w 0xfec58a86e4999f 0x2a3c3cd881519a3 0x1fcc1424cd38f9a 0x1b456742858ed2) (w 0x22640c085b699ab 0x154c0418a3099af 0x336638188fe9463 0x2b5c46e4cdb9442))))) (q (q (q (q (w 0xea432f83fd0f2e 0x1bec48387270e46 0x275c27d8cdb0a7a 0x215c10d821911de) (w 0xbbc48184210ae6 0x2b3a46ec1d51202 0x33762af8c2b01ce 0x337e2d985b500e2)) (q (w 0x338e2108ce18a1e 0x32ec3b086a1142d 0x334c44b4a179732 0x16d427f85510f9a) (w 0x42c1b28a1702b2 0x86444c88ef10ae 0x13ec5d68207043a 0x75417789030842))) (q (q (w 0x177c67188f511ba 0x20c25f48978bc6 0x153c0ac84230382 0x120c3ae8a8f0b6e) (w 0xab41fe867b0f22 0x241c39387230752 0x23bc4eb88990df6 0x13940ea821b0406)) (q (w 0x33964808cdb09fe 0x5642db848319b1 0x15443e687451732 0x108c5824ce78216) (w 0xab42a7867b19d3 0x241c393872319a6 0x28447783650df6 0x215c67388990412)))) (q (q (q (w 0x13fc29e851719ca 0x23d446e889719b6 0x178c2ef81d519c6 0x225e17789030842) (w 0x16c45a58c2f159d 0x23dc44b890491bb 0x1a9437248979972 0x29ac63546a5867a)) (q (w 0x226404481c10ec6 0x75459988f30396 0x177c27a88350bc6 0x16cc2da846f02b2) (w 0x22640448bde8397 0x31ae10d820910ae 0x241c391866919b1 0x46423a4ce58df6))) (q (q (w 0x339e37d890288eb 0x10840e5853d19c9 0x23dc44b82ef1206 0x1c1c47641cb9972) (w 0x241c39383c3112f 0x60444b4ce58df6 0xd945ce8a171132 0x33944774b9d82b2)) (q (w 0x2e625cec5b5173a 0x15945ce4ce583be 0x33ae5738ace973b 0x150447a8b9d10ad) (w 0x72c2bd853b0b1e 0x24142108cb911ee 0x6ba0e5c2ef1206 0x5fc26e4b9d87a2))))))))) (q (q (q (q (q (q (q (q (w 0x32e61958ca489bb 0x1bd439187270ce2 0x324a676c6d1170e 0x5642da4cef8da2) (w 0x11bc0ac85b699e3 0x33d637d890699e7 0x10840e5858d19da 0x240c66c82ef1206)) (q (w 0x1b4439141cb85de 0x33e623785b299ef 0x1d043454cfb89fe 0x2f0c42b4cfd87fe) (w 0x85410788ef13ae 0xccc3944bc383aa 0x340619986d899ff 0x158a5e1c2131785))) (q (q (w 0x71444c4d038062 0x34043944d0587ce 0x13043dc4d018e46 0x17b435488fd0c82) (w 0x18403289050bd2 0x341e33a87228f73 0x1ca2684c2a71949 0x328c4024d0b97e2)) (q (w 0x19455385ed0522 0x3292651c0610a3e 0x1a4c58c862f0d9a 0x195c24e82890c82) (w 0x343603287c50caa 0x2bca687c01d0861 0xfec4774d11811a 0x3456091855e9a27)))) (q (q (q (w 0x21e447783d10e51 0x1ca268bc1dd03d2 0x14443da4817902e 0x31542ec47b58d96) (w 0x346e1728ca49a33 0x215a68ecb771a01 0x7e41fd4d1f83f2 0x348e31686109a43)) (q (w 0x1582692c4390c21 0x106c3e24d278872 0x117c22d86929a53 0x1a6423286949a57) (w 0x12bc68784aa9a5b 0x34be176869a9a1f 0x12ca698c5ed18e9 0x10a621485530032))) (q (q (w 0xe62699c5ed0ca9 0x1ac269ac6e7063e 0x1b8269bc6cb0a22 0x1b343594d359a6a) (w 0x12aa69dc3031a73 0x1cea69ec499092a 0x12c4255805d0032 0x34c45198a009a7f)) (q (w 0x106c20e862d0cfa 0x154c06b850c9467 0x7cc6004d418a9e 0x34fc3e14c0183ba) (w 0x153c2a980d70a1a 0x1943168a009a87 0x351e24f848c9a8b 0x10843178d2b1401))))) (q (q (q (q (w 0xccc365847d194a 0x1c8c5538d330542 0x16da6a4c6690e52 0x35360bc8d4b8912) (w 0x1f04030844f0831 0x23ec2a78d4109fe 0x18220cc90311e2 0x2b3a3e0c4210a2a)) (q (w 0x28042908d4f887a 0x322664488ee9aa3 0x173e3d087d10b9d 0x122423e8a0319b9) (w 0x19523e8c5b30b6a 0x33826a9c66b08fa 0x19a458c8d010a82 0x355e09385629aab))) (q (q (w 0x17423b4d59888a 0x2ea26adc4b10956 0x2bbe577812f024e 0x2ea608281231989) (w 0x1a14345849b0ccd 0x337a6aec61d0ccf 0x300443c4cdf8a36 0x358639e87f49abf)) (q (w 0x34cc6b1c47d0f81 0x35165008d450c5a 0x1762608cc1115fd 0x1826b2c3fb14d2) (w 0x15726b3cd31083a 0x18421c8a0108d2 0x35ae15082929ad3 0x15426b6c1791689)))) (q (q (q (w 0x1e24547833d0d4e 0x13042ee87e10faa 0x226408c81e91942 0xf9c4778aff11d6) (w 0x241c33483db07c6 0x23fc38388ed0df6 0x22c39d4d6f8e06 0x10943a287a70382)) (q (w 0x2efc5ea87e10226 0x172c0ee80150bba 0x21e444c8acf0b8e 0x5640bd81810306) (w 0x16cc2da846f0912 0x35c645c88f111f6 0x290265bc707196d 0x1b9c351861b1952))) (q (q (w 0x32a64758aff0dca 0x1e241ed88ef196e 0x175c3ec89f70fc2 0x132c38388ed1ae2) (w 0x1c0c47f8d6f1202 0x108c67c89d8996f 0x175c3ea8aa9196e 0x132c38388ed1ae2)) (q (w 0x1c0c47f8d6f1202 0xf9c5068898996f 0x35d640e8d7394ce 0x23ba6a5c1851a95) (w 0x24141f18ca99952 0x240c38388ed07b6 0x28342378cd69aef 0x2a2453587d913b2)))))) (q (q (q (q (q (w 0x35dc211854f0f92 0x13fc6ba8d730f0e 0x35bc48084cb196e 0x23bc48288f515b6) (w 0x240c38388ed07b6 0x153c3508a0e996f 0x1f543ec8a8f13ee 0x1a7c3f787dc8d43)) (q (w 0x13fc2a788290f92 0x132c35085d71ae2 0x23f42138d6f1202 0x2b6c47a8905196e) (w 0x1c0c47f870711da 0x12c140469f9206 0x32de69f87b28d43 0x197403282911a9d))) (q (q (w 0x1f0266bc5ed1a66 0x335c23e84891a9e 0x359c380852111da 0x335e6a28d49120e) (w 0x1b943cc871707f5 0x22646ba8d7303d2 0xf6c1f388ef15fe 0x352638088ed07c6)) (q (w 0x194152841b0cfd 0x353e2f68d330cba 0x2b6c4828d49120d 0x1a7c66b89010996) (w 0xd3421e86189a93 0xca4244830f159e 0x16d42d986b101da 0x35c62f680610d6e)))) (q (q (q (w 0xd3437086b90d65 0x108c50086190c36 0x1f6454789f70a9e 0x22644778a0d0faa) (w 0xd362f683eb07ba 0x4840b8809703a5 0x7ec42b8879106a 0x22640ea8c5503e6)) (q (w 0x28026b9ca6111de 0x108c3738d758c36 0x334c3ec854f13ee 0x23bc57f8d730bba) (w 0x35d26bbc34d14c2 0x197c0328685087a 0x77443c83d10e52 0x2a2456b87d90bba))) (q (q (w 0x4641f785510f92 0xd344758d77036e 0x19721a6cd7109fe 0x12246bac5b700de) (w 0x35c4290834d159e 0x2ec21a6c4cb0bda 0x15444fb842309fe 0x334c08c87d90aa6)) (q (w 0x2bfc44c81e9141a 0xf6c47583e711de 0xd345d8c5ed07c6 0x335c4808d490996) (w 0x1a7c56d88f5120a 0x186422f8612869b 0x35261cb872899af 0x16d42d98ba5093e))))) (q (q (q (q (w 0x23b437e89070952 0x35c61a688ff0e16 0x23bc57f81e919a5 0x4642a883db1aef) (w 0xf8c47583e71132 0x241c56d88f5120a 0x23fc38588ed0dfa 0xd366b8834d09fe)) (q (w 0x34b4366863b1a35 0x24043348b1914a2 0x2f5441a84c10996 0x226447781e90ffe) (w 0x285268dc3eb07ba 0x28564808b910d72 0x2e462378d1b00c1 0xa9c1eb817107dd))) (q (q (w 0x1ca469686cd0806 0x18450a86691632 0x2e442d985b508de 0x23f42da85b302b2) (w 0x1b3431d8d08942b 0x2c6452887291a5a 0x130426589010cd2 0x241c50a88fe9723)) (q (w 0x109c47687010e16 0x2f8c4754a1591fa 0x21e444c81dd07c6 0x16d40ac817b0302) (w 0xd3450a88fd084e 0x241447a8adb0d3e 0xa940398294942b 0x153c2978a0e9a13)))) (q (q (q (w 0x2aa454789f71a86 0x132c2eb87d50fb2 0x173461b4d1b884e 0x5ec0c088791132) (w 0x75416380cc986f 0x1b9438b83fb07f2 0x1f343cd88ef15fe 0x2026b8ca8f102a)) (q (w 0x334064866d0422 0x10c6b882ed1a5a 0x20c26084cd106a 0x12cc25587c11202) (w 0xf8c237847d1836 0x24146a58acf0b6e 0x1f24535869f0a42 0x23b461b86fd11fe))) (q (q (w 0x2a243ec89070e02 0x109c50a84ff0a9e 0x2b6c47a834d11fa 0x1f045c884aa8087) (w 0x109c2db8b7f08de 0x19a45168b189ae3 0x1f9c3d18d5a9af3 0x346c1218d3d0f47)) (q (w 0x35e448087dd0996 0x23c447f8d710b62 0x29ac34e85a31172 0x13fc2a787c90fde) (w 0x226268dc8fd084e 0xf8c1ed83e71aee 0x35c60458af29a7b 0x346c3858d3d11d9))))))) (q (q (q (q (q (q (w 0x23f421384ff0a9e 0x285434f89050086 0x10e47a834d15b6 0x2ec42f4801f11f9) (w 0x19a46858b910f8a 0x12a445c88f111f6 0x34d200fc41b11ee 0x169428085d7140e)) (q (w 0x175a1a6c6ff0e0a 0x197c3ec872b17e2 0x20a459d8a890d72 0x1db4406834d0a9e) (w 0x18743f586010486 0x132c5d888fd084e 0x23b4030801f1202 0x241c38289030e1a))) (q (q (w 0x23dc38488ff0dfe 0x7c3dc8d0c869b 0x2b6c47a89050952 0x1c14481870d11da) (w 0x1c2447f86ff120e 0x175a00fc04311ee 0x29ac3ec84ab0b4e 0x169e2a787c91512)) (q (w 0x240c3868bb111d9 0x23fc37f89070e0a 0x7c48084cb0e12 0x2b6c02188f7120a) (w 0x109c47e469f91ea 0x240426585a70d3e 0x24141a684ff003e 0x10c47b8adb11ea)))) (q (q (q (w 0x1aa46948d0c803f 0x158a021c6691632 0x2f545df8423020a 0x11bc43c889903ba) (w 0x16cc0ac817b0302 0x27dc654434d8b6a 0x28343f087d90f12 0x23b41f183e71132)) (q (w 0x11141ed88ef0e0e 0x17722d3c70711da 0x1c9c53383c91abe 0x310434286b91012) (w 0x18742658d010cbe 0x1a7e482890111fa 0x1a7a3b9c7730495 0x14742878acf0b4e))) (q (q (w 0x24042658905069a 0x1c1c4768d4b1aaa 0x1bec483870311fe 0x15822d3c01f1206) (w 0x10ec2b0469f888a 0x1bec483866f0842 0x23b46a58acf0aca 0x240c38188ff0e0e)) (q (w 0x143c56781271a02 0x15e442b87d10a3a 0x23b447f8d4b0b4e 0x1bec3838703120e) (w 0x169e00f89051206 0x132c0978bbf1131 0x39c5778901159e 0x11a42b18a51020a))))) (q (q (q (q (w 0x23fc030845d08c6 0x1594380870b120e 0x1f5461b47b982b2 0x29440df89070eba) (w 0x132c2b18901020a 0xd3422e846308d2 0x56466f856500c2 0x22640bd887903ba)) (q (w 0xd3628d85b50302 0x17bc35b839b0e51 0x16840938563088a 0x106c20f849f120e) (w 0xd3447f8ba50dfa 0x1ee44768183159e 0x337c2da85b300e2 0x174425485a70a36))) (q (q (w 0x34ac2ae434d803e 0x274c20b8d348737 0xc7c39e87fd1022 0x283c373829d04d2) (w 0x1f6456b89f70d16 0x18742eb8c3b0fb6 0x169e3c181be853b 0x1e0e231846914a1)) (q (w 0xe6a3dcc3db11dd 0xcf21cdc6690f06 0x34d23e8c8eb06be 0x1e94401880f13ee) (w 0xa742df85bd1aba 0x11c43cf47eb8c3a 0x18746098cc10486 0x27ec1fd44718996)))) (q (q (q (w 0x23bc57f81dd0ffb 0xea41e483c310f2 0x203639187290d72 0x4a444c84710cbe) (w 0x157c42b84231a2a 0x15942ba85790aba 0x240430e84cb0fd6 0x35a4227839b11fa)) (q (w 0x22e447888fb00c2 0x240c47f890711ee 0x23ec685829c93f7 0x23b438487051172) (w 0x132c37f89070e1a 0x4a44068898942b 0x2d1c3f64b918246 0x108c23887dd13a6))) (q (q (w 0x1fec1218b910ac2 0x15e43d288570fce 0x28542b285770aea 0x108447e84910c3a) (w 0x23c447d8ca300ca 0x10c48084cb0a22 0x23fc482801f13f6 0x240c37f89070e12)) (q (w 0x23dc38688ed0e0a 0x1aca3f6c4a9069a 0x329436687fb860a 0x28043e286350ce2) (w 0x18d620d85ed0872 0x274e2d585d51751 0x5dc03a83c90361 0x30040f38879106a)))))) (q (q (q (q (q (w 0x299c4e985db03aa 0x1a1440588090e8a 0x241c38688ed0cbe 0x203409188990dfe) (w 0x48c0948acf1132 0x1c344768561146e 0x240c28f86ff120e 0x215c2b288f70e0a)) (q (w 0x1aa43e241298af2 0x108c238865f0e46 0x18743f585750252 0x106c227863511fa) (w 0x10c48084cb0fda 0x22e447888fb13f6 0x23b400f89050952 0x241c38289030e1a))) (q (q (w 0x23dc38488ff0dfe 0x47c567401f869a 0x3bc2924043824e 0x11f462581298b6e) (w 0x2dc42f2434d883e 0x15942ca8c7088e3 0x122c00685228c6b 0xd7c1b28c888fd7)) (q (w 0x10f4568825e8fdb 0x20362f68d4519ae 0x23ba4e9c4ff0a9d 0x2b2c5b749fb992a) (w 0x7bc4fd4a1590f2 0x27ee41a887911de 0x28543e34b6f87b6 0x23fa3e3c8ef13f6)))) (q (q (q (w 0x280447e46618cc2 0x1a24500866093f7 0x116c4ef89d711fa 0xbbc26084f108ca) (w 0x1f1e5e187c68cc3 0x2e46177841d08e1 0x43c1ff87650aa5 0x165456a8857058e)) (q (w 0x12a427785df1852 0x1d9c0ea88eb05de 0x23e448183e3120a 0x15cc63b4765803e) (w 0x226442b88350232 0x23bc104821b043a 0x109c5c881d50eca 0xf8c475880d11fa))) (q (q (w 0x23fc47a890509de 0x23dc38088ed0dfa 0x1bec48182ef0dfe 0x1d9600f88f9120e) (w 0x215c40f879b1429 0x20362b285950dce 0x34c250acb7505dd 0x274a5c8c41d1aa2)) (q (w 0x5ec40a85b5151e 0x215c1b2880d0dce 0x240a406c5650b2a 0x23e448386fb142a) (w 0x11a42ef49d3803e 0x241c4828b910cc2 0x13c44ef466185de 0x187440685df0982))))) (q (q (q (q (w 0x23d433088fd084e 0x23bc37d890305de 0x274c3e3879715ae 0x352c48287651202) (w 0x1c04476801f11f2 0x1bfc47b86fd11fe 0x19943424661920e 0x359c47e47c7898a)) (q (w 0x31ac55d84ff084e 0x20d40858089099e 0x86c10e889910ae 0x274c0ea86610412) (w 0x240c47f87651202 0x12a447a86fb0dfa 0x241c00f88f9120a 0x11c42bd85e28cc3))) (q (q (w 0x13bc27481ca8ecb 0x339c483480d8bbe 0x241c66f8c2093a7 0x19844e982ef0b02) (w 0x19f2330c01f11f2 0x16da4e9c41b0c5a 0x107c6804b9188de 0x2dd42f281cb0942)) (q (w 0x2ea600f88f90cc2 0x1984680866f19b1 0x34025d8c41f1206 0x2ec40e54bc38cea) (w 0x1d9a5d8c01f11f2 0x1e6c5f8c3ff07c6 0x23bc4eb86891016 0x75400f88f9120a)))) (q (q (q (w 0x1c1c47683db1827 0x177c48084c109e2 0x197c5d48903101a 0x7c47c86611a02) (w 0x16da614cbb1083a 0x149400680ef091a 0x32d450b4c41974a 0x133c6094a178216)) (q (w 0x285c44c8207106a 0x754477836519a6 0x10743308d010cbe 0x165442b870711da) (w 0x159400f88f91762 0x240c4828ba91852 0x240438388ed07b6 0x12a46808c410cd2))) (q (q (w 0x107420d89030cc2 0x240c46488f51762 0x240c60988969193 0x225c3838c0e912f) (w 0x2ea44818d010cbe 0x203448084c1083a 0x23242c085df09e2 0x7c47c8bb10cc2)) (q (w 0x16546378550912f 0x285444b48c98aca 0x92a50ac01f11f2 0x1de4167810f021a) (w 0x1fa41ff85530c0a 0x90c3cd8a8f13c2 0x1b9c50c881f102a 0x23f430e81eb06ca)))))))) (q (q (q (q (q (q (q (w 0x18b4528410d9202 0x55c06f81028497 0x15cc08640df82aa 0x1de61e38ca4821b) (w 0x321250bcb1507f5 0x309a50cc4ff0d5a 0x123403983a70786 0x2a3c2db879b102a)) (q (w 0x32ec46481590f9a 0x13fc50c83e71132 0x1c2c47b88ed174a 0x23d442b88ff0e12) (w 0x15942c085950f06 0x241425484ef101a 0x225c177841b0cc2 0x28540ea801f11f2))) (q (q (w 0x215c08688ee89df 0x7fc101820910f2 0x200410d89de821b 0x12c40858aa910ae) (w 0x43444c80891576 0x191450088fd084e 0x75434e89050952 0x13042778901142a)) (q (w 0x13c441a845b08ca 0x7c47c889705de 0x22643248bf0821b 0x31ac47789d707ce) (w 0x2e9438584ff11da 0x13c441a810d11fe 0x106c48284a90bbe 0x7c47c889705de)))) (q (q (q (w 0x13bc4808a1503aa 0x23fc08685de8c93 0x23e432488f70e12 0xf0c597410d803e) (w 0x1d8c56b89df0d0a 0x301c44c80890386 0x23b450088fd0c3a 0x1c3441a810511fe)) (q (w 0x13c422d8a450e12 0x177c47b84c108ca 0x241408688f519be 0x225c00f88f905de) (w 0x240450a81d50cc2 0x2c3c344410d89de 0x1e5c4fb8ad70dca 0x133c1b283ff0f2a))) (q (q (w 0x82441a88ef13ae 0x2ff2103c1d5040e 0x205441a86e7043a 0x18d45608a8f0112) (w 0x42c0ea861d084e 0x24042b282071132 0x24143308a1509de 0x165442b858111ea)) (q (w 0x23e444b82ef021a 0x334c4774635803e 0xe9c1f183c30ece 0x5642db848d00e6) (w 0x13fc4648cbb1432 0x15940ea841b174a 0x165442b858111ea 0x23b443b88ff05de))))) (q (q (q (q (w 0x23f450088ff0e16 0x215c10388990c6a 0x15942ca845d08d2 0x12a42778901021a) (w 0x225c1778661120a 0x7e50a801f11f2 0x1582086c6691941 0x2f24567843b025e)) (q (w 0xb1c28442078912 0x329431b8d2d1766 0xea423e82a10842 0x195432b86d10da6) (w 0x13be3348b190e52 0x356c284c7ad119d 0x15ac21384950c6b 0x192629884cb1836))) (q (q (w 0x16dc5bf851d040d 0x2fbc14942078b6a 0x195c24482a11802 0x198633487290caa) (w 0x132c480863714a1 0xdc12f48978982 0x1772464c6130c22 0x1c1c6334a158aca)) (q (w 0x232250cc9031132 0x184c60186f90692 0xffc1aa86f28693 0x142c08985549577) (w 0x2b0633586548a17 0x35c258ac6370841 0x12cc28184c70986 0x10a4285854f0956)))) (q (q (q (w 0x15f42104429884e 0x1bc14945038b0e 0x195432e86731753 0x2f2631886109763) (w 0x15725f7c6311a49 0x108456784390a3a 0x175a5f8c47d0912 0x318a5fec5c50ace)) (q (w 0x1082603c61108ba 0x304e2cc8c0f8b22 0x309e27f8cf117f1 0x12cc2b3808b1a21) (w 0x131c213850b0852 0xe8c5d444298986 0x2ea633586928a17 0xa9c614c2771949))) (q (q (w 0x1ca434a86d30df2 0x31063348b190c56 0x185a094c1290b65 0x1a7c22286310066) (w 0x2fc623e8bf10842 0x2b863388ae10e51 0x1be4369837d1949 0x215c333861b0de2)) (q (w 0x1774298856f0ad6 0x1c4447888fb0bb6 0x319e33784208ccf 0x2f944774c6b8e52) (w 0x32942ee8bb30fc2 0xea416382a70982 0x1a5434986d31a2e 0x19a458c862b0e52)))))) (q (q (q (q (q (w 0x19842774bb38aca 0x2b84285865c89df 0xdec37c450b8b6e 0x2f961d883fa8cc3) (w 0xff2637c1750b69 0x10a42554c718762 0x10a62138c150f76 0x31de30d86eb1999)) (q (w 0x2f3a3bbc7390eed 0xf1c3944bcf88fa 0xf143934c858ce2 0x2b3a644c6d3078b) (w 0x352c2db8c958306 0x2b7c47a8bf1088a 0x23ac30b88ef0846 0xdb41388cbd10ae))) (q (q (w 0x329431986f906fa 0x24042658c851912 0x9325f8cced1882 0x2fc400f4c418eea) (w 0x1e64237842897e3 0x23ec33484ef0caa 0x13be00f88b911e2 0x29ac40487db0ccd)) (q (w 0x23c447d8c1b0852 0x23aa214c4cb1172 0xdb4477885715be 0x4a2333ccbd06fa) (w 0x33b42148adf88de 0x240447a88ff1206 0x23f448185f109de 0x23fc64288f517e2)))) (q (q (q (w 0x1ee2214c01f11f2 0x23b447c842903d2 0xe7432d4429920e 0x11f45bf866f0e52) (w 0xe9c28e8312873b 0x16c466e465b8b6a 0x23fc6a586510cb6 0x240c38388ed0e06)) (q (w 0x240c37d89070e42 0x1ca41ca86568cb7 0x1bec483850b0cb6 0x1c0c47f870711da) (w 0x18f437c836d1206 0x33845c3839d0842 0x32146448ca50852 0x23fc5f885f1003e))) (q (q (w 0x241c38388ed0e06 0xe7647c89030df6 0x186c31b86851201 0x196e3338ca48853) (w 0xe7650c839d11ed 0x1f545df8a8f1969 0x23ac0f48a0d0232 0x132c1ed83e311de)) (q (w 0x7c2b28bb31202 0x42c5dc466791ea 0x2f3c6074bb383c6 0x132c5d988570b32) (w 0x17c421384ef1202 0x240c47a866711fa 0x3522277c565003e 0x140c333cb7f0cde))))) (q (q (q (q (w 0x23fc1ce801f09de 0x1c1c381890711da 0x240c47c8a190df6 0x119436d439d91ee) (w 0x107456f44ef883a 0xd3421381cb0956 0x1cec3d946db91ea 0x71e0e382069433)) (q (w 0x93417f80870eed 0x1b6c25584af0046 0x1e04554833f067a 0x215c1ff810f0f22) (w 0xdf447789d711d6 0x23c41aa8cbd06da 0x24042f181d51172 0x329413184c1101a))) (q (q (w 0x1c1c4768c89190a 0x177c278883511ea 0x1074094846f003e 0x1c0c47f834d0396) (w 0xe7448186fb120e 0x72c23286f911ee 0x177c38188ff069a 0xe7447b801f1206)) (q (w 0x81e0448acc810f 0x32f444c88ef13ae 0x20d408281c706aa 0x11942788a450df2) (w 0x240404386670396 0x178c40685df03aa 0x241c47688ff190a 0x12a437d87070e06)))) (q (q (q (w 0x23dc1ce801f1206 0x160c1a68cd8810f 0x23dc1ce808716c2 0x1ca2043c903003e) (w 0x32920e3c67107aa 0x347c477439d8da6 0x107420f81ca8ccf 0x1b6e50d868a8397)) (q (w 0xdf442b810f11d5 0x2dc4528477786da 0x286e5e688ee901b 0x29161e983d51949) (w 0x331240bc8171131 0x1c9a098c1050262 0x2b7e2e18879148a 0x2f362e181c710f1))) (q (q (w 0x21a5d4cb711751 0x182043c9030e0a 0x17b422e8c070aae 0x117c2ae4bf19402) (w 0x300c4644c0f80c2 0x303e28d8c0e990b 0x32263188d631a9d 0xd22651c5210d6d)) (q (w 0x19451143498bda 0x274a65ac6311953 0x2dec2ed49d388c6 0xf3c0f988ee998b) (w 0xcac5228ca510f2 0x337608481be999b 0x140c686c49f0b65 0x299c2ee4d118a36))))))) (q (q (q (q (w 0x31dc43c88091802 0x18cc4808a450996 0x22ea63bc5650c56 0x7c28d858700c2) (w 0x345604386ff11ee 0x1fbc30085e90ca9 0x23f4213854f0f92 0x1f0427f847d1a66)) (q (w 0x346e47b806100ca 0x159430d84691176 0x345447a80870dfe 0x22640c085b49a3f) (w 0x1842cc88571766 0x187c28441818aca 0x2ff424a87191ab6 0x2b5c3ec8c1b0bae))) (q (q (w 0x153c3e48a8914d6 0x1c04476818109fe 0x23e447888fb0996 0x191437f88f70aca) (w 0x347c5f888fd084e 0x23d42548087003e 0x30fc42b41819a2a 0x154c27f80610b32)) (q (w 0x12aa284c5650a9e 0x7e455d4b919722 0x23bc65288570d92 0xb1c69782eb0b32) (w 0x1a6c41a80650cda 0x2e4426084cd0d26 0x1f6438088ed186e 0x1f24544879b14d6)))) (q (q (q (w 0x60448085090f9a 0x12a45f888fd084e 0x23dc2b288f9003e 0x345447a80870dfe) (w 0x2ff46a141819a3e 0x241c0c088ba8a13 0x140c3378a228303 0x2aee0438181003e)) (q (w 0x1c9c338832b0cb5 0x2fc447e84271446 0x32a423488970de6 0x23e42548abb11ea) (w 0x21c0c0801f0d8a 0x288a44bca6d0cb7 0x46460f4abb9a22 0xbd418488eb067a))) (q (q (w 0xdd46524bf186aa 0xcf4653855097fb 0xfec3c88781151e 0xdb442b88eb03f2) (w 0x3294477837d0eee 0x1bcc1aa832b197a 0x1c9c1d482ad18ee 0x1b142b288f91446)) (w 0x225c47b8abb11ea 0x30fe00f80870302 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(15,16644423759),(33,968369587665166474),(39,954875282531164297),(42,109412682498185),(48,1094503916161794222),(50,1094505017351143598),(67,16241770575),(80,113810124980367),(85,851278747542053002),(88,1121530463808970968),(111,534854176828936409132123234440),(134,5132046387854874463429220926685216),(148,1089991520709935306),(152,86446129026652080552804378),(159,96721149938645436258025504),(192,1135030265963724879),(196,981886983952629915),(197,123709286916303),(227,139103992914077),(229,15101239470),(259,195614173317910347790000766993),(274,1342130966025822218),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(289,194621209395299),(293,9335137998015349522633),(294,1324114368224616454),(303,819750800968704134),(304,1035927981128999046),(307,7302553858654636807934968194465862),(322,2271889873848535090615370251567138),(326,1058439931279917086),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(334,1382810917918279483686216491992761506644754466),(375,133605763907758),(381,16616688732438838669006218255830958086),(384,11289920815357093109778),(391,837769598330101906),(392,1089973376620331187),(393,1089971177462849682),(394,1089973376486105234),(395,1089973376620322962),(419,837771247530205330),(420,75264598447103960252350638),(422,1090000317138518221),(449,1116998273120780440),(450,8634058125027579117706),(460,13724936101522781667380),(461,9335137998014275797193),(462,9335174032306101125288),(466,1121528814205984976),(473,7084252354570109820987),(480,851266649557827642),(482,139104597008565),(505,113643491678315715876069425),(524,56829263616899603087169029896732770374),(532,111230362932543817203417168),(534,12027664488512367419398),(535,12027736546106405347334),(536,12027736550504451858438),(549,8486475169637500305608),(550,69521130771167260804972683),(568,132506252378272),(570,783674167810842647),(571,12175328519691929477130),(622,986383986577334406),(631,9298280542512233455817),(641,136903762043084),(644,263428914408217203861758589445367390724153234902499362),(645,9335110971468977619118),(646,12470512453668838203410),(649,118211795427475),(673,977380085656101010),(723,29319845686869884500394006),(743,2515266406971510306941989988876316),(757,1067481768574460076),(759,15705358563),(760,16242229475),(761,16242262243),(762,4316799350066922192914),(778,8560329705973257461929),(783,13577312604388663763017),(784,936862535235461255),(785,8892127876326069903391),(786,13282196222757367775272),(787,8892371093803075444872),(788,7637735751472508313633),(794,454634856505781752285016908601761049657410),(800,9150670557827942711496),(804,3724378273398822608778589574585425994185302082),(813,1058469072298426447),(816,1121523865061171353),(819,864786796168093729),(830,9298244509318241714380),(847,1040450275608019079),(848,70124486732194071539032209),(850,7626953570371634206016490371997718),(862,13872496542212319518776),(865,66196326350660617758793871),(877,309519165813032273038830600224),(903,15053101673180065120314),(919,14351864145614343323654),(920,8486466158039661658246),(921,14499438098204019736582),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,3449143),(928,3023169),(929,3514655),(930,3547423),(931,3350793),(932,3318031),(933,3547409),(935,3318037),(937,3449113),(938,3514649),(939,3547417),(941,3416349),(942,3383583),(946,132506252402848),(947,8301854583969796792377),(948,14499591230488700059682),(949,14794739135668052885538),(950,3187043),(951,3187015),(952,120406859243667),(953,1751929944545746950),(955,9187311810307273973783),(956,9334903784443024359592),(958,963869287847886934),(960,3383607),(961,1139543212648243401),(964,3547447),(965,3383611),(967,80273610948675),(973,3547457),(974,3252579),(975,13097638698481107927106),(976,14647165200672710262850),(977,879038377109672928293121785926),(978,14942313105852063088706),(979,15052993570294320398402),(980,711649014735487006),(982,3187019),(984,1089951383434608754),(986,76473524181140849449738393),(988,12550783040),(989,3514703),(991,3187027),(992,8966176086145489240238),(994,8707921672962785788108),(995,13577366650333038239821),(997,2515308503280075497729613917339700),(999,3416411),(1000,93698466418669450288111638),(1001,702641815480746012),(1006,108207716328588271648784454),(1007,1116972981198831736),(1009,1053922586415644778),(1010,1090000867430719627),(1013,65894353330339971014951115),(1014,95665632256025),(1015,3481959),(1019,1589837196700745816),(1020,2515288693821595292415957181939756),(1021,1099011914909311157),(1022,36574286156377732552261664),(1023,3579064710499651502097),(1026,9150666051479267770566),(1027,139104530301141),(1030,9335137998015416770772),(1033,3579060201952221806617),(1035,9335115446477208117275),(1036,1544791853705740358),(1040,8966104024153605791887),(1041,69823509818040105039192202),(1042,62871780481830026556358790),(1043,3416445),(1044,299616552525258930575983132742),(1045,106114549735447),(1049,1099011915446534354),(1083,14631157867),(1099,1008925625220292687),(1117,15704899709),(1119,819735405792378934),(1121,837749804301860922),(1123,864771402066083904),(1124,8560329705972183711912),(1125,927821796849270862),(1127,14315123807345938333762),(1129,981864992377716826),(1131,1008886590141939808),(1134,66196474086762586370695314),(1137,1950089428668399638),(1139,810746350761476242),(1140,1135006073687965820),(1256,1094495120471548102),(1257,9298244509318174679241),(1258,864786793550454801),(1259,864786795631353905),(1260,12322934001327489499206),(1261,119311240405195),(1262,113813011112078),(1263,911181903773496907051444265040),(1264,3383655),(1265,2629919),(1266,1445673074652561430),(1267,9150621011627119288416),(1268,9150593972441799458873),(1269,10551947470165694996502),(1270,6420237140058287759494),(1271,932357836364718222),(1272,932357836364963985),(1273,1950094376537817120),(1274,1292568830941724704),(1275,3449209),(1276,3088705),(1277,8966176093291911954534),(1278,3088753),(1279,9150593986187708997784),(1280,1094503917638443206),(1281,119311441690777),(1282,3088671),(1283,3088737),(1284,299615645461932312132019552281),(1285,36574286124865180886564896),(1286,12986944725439260139551),(1287,13872496542763753201752),(1288,36574286084332234618626073),(1289,1589788262728384526),(1290,1585386372356243488),(1291,11807055682205630529568),(1292,12212041833064035336198),(1293,96721149902600146027741216),(1294,8855148803293056737310),(1295,3088695),(1296,129207314825423),(1297,139104933011692),(1298,936862535235330183),(1299,977397681265098894),(1300,3023183),(1301,116562259992721),(1302,9039999100585275711690),(1303,113813010628679),(1304,103370832354878964826816527),(1305,56829608601116984409045881011263176791),(1306,12987016787981636935697),(1307,968386083359498375),(1308,14631256171),(1309,10551947470165694996494),(1310,1008885485730537503),(1311,1094477525801844870),(1312,11437526296992653131814),(1313,1135043461982617785),(1314,1139514621251879069),(1315,34156139369264188121284678),(1316,72846340956976084891861126),(1317,10551974489564368805902),(1318,837771247731761298),(1319,139104596893867),(1320,1139543212648366288),(1321,7933050326129072193686),(1322,123709756276890),(1323,1121523864993988761),(1324,1139547611231568050),(1325,1139543212648317130),(1326,19647258394216945615552526),(1327,1121530463808848073),(1328,1581086),(1329,7969714099905478328377),(1330,55314591967526261657600136),(1331,3514721),(1332,2892097),(1333,3481935),(1334,15704899675),(1335,138553096355898),(1336,707150362641645626),(1337,1134987379708313724),(1338,1040449725382910154),(1339,123708950970521),(1340,120410416455834),(1341,8301998691460754096206),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1344,2629943),(1345,86441553801710807428620317),(1346,1292563883072208918),(1347,8302021240798932779168),(1348,3449175),(1349,2810143),(1350,26599578080260235488083990),(1351,3383639),(1352,3088727),(1353,1292563883072307222),(1354,7896026205551691227270),(1355,2810191),(1356,9150548936445525671993),(1357,9150593984536427307062),(1358,2892119),(1359,1139547611231617208),(1360,29319845722916825407553568),(1361,1139547611231699122),(1362,792339660297383413826080702496),(1363,1094504467595583658),(1364,3383631),(1365,2892111),(1366,968388282987126926),(1367,1139547611231748312),(1368,2744607),(1369,24181431293125797785845777),(1370,1085494517078237350),(1371,1085494517078286505),(1372,2941271),(1373,9335174031209609765079),(1374,26599578080260235488051214),(1375,15705260218),(1376,1085496717980836042),(1377,120410617798795),(1378,1044962120432017583),(1379,1134992872366907451),(1380,8929061886975671803965),(1381,1135002774078496829),(1382,19647110820264355939139598),(1383,95667310641286),(1384,132505111175335),(1385,9150670557827942449320),(1386,132505715417264),(1387,3481969),(1388,16241770587),(1389,1117010367009792089),(1390,72846304000435343800713352),(1391,76473560885451966210875483),(1392,139103993151661),(1393,1135039063399211180),(1394,1080987070167130256),(1395,1040445877024571527),(1396,968388282986643591),(1397,1116998273120780461),(1398,65289669010057027776749704),(1399,7932883661052659376161),(1400,113812742193233),(1401,2028448957264014187361744988487686),(1402,2028404384168011861222355525255174),(1403,1693481561117065272),(1404,13872496542762679066649),(1405,936862532081139847),(1406,1116976274834137143),(1407,864791195691196473),(1408,1085484072456282316),(1409,129207784136843),(1410,1058466322848465038),(1411,72846488503903778604712080),(1412,129207784038539),(1413,13872496541113814548536),(1414,1139543212648317098),(1415,16979501165),(1416,34156139261156903524630560),(1417,16980541501),(1418,1121528814004502732),(1419,13577312602189237452817),(1420,139104597450987),(1421,7084261359569871495198),(1422,1445686270402904086),(1423,19647258430258388293386262),(1424,16980082805),(1425,120410617634963),(1426,16980476085),(1427,133605361361098),(1428,1103514963975757970),(1429,62870599741574576577020040),(1430,73753441132045579415355603),(1431,16980082797),(1432,1693488158186602552),(1433,132506252411087),(1434,1058466323049865370),(1435,968374536876777610),(1436,136905573990505),(1437,2292179711696996176202508521848911),(1438,9150449786876590481433),(1439,12886204480),(1440,1035947225132884102),(1441,8486470663288824971398),(1442,1094495120404332698),(1443,3449191),(1444,1040449725315760270),(1445,114363102093451),(1446,118211594215559),(1447,972895731106144403),(1448,118211594494102),(1449,128108205899977),(1450,8855301946026721869968),(1451,134704738697416),(1452,123709622509772),(1453,7084401006900703273116),(1454,968389382498336903),(1455,8302007728900538982550),(1456,136904298930380),(1457,864778549227216960),(1458,7084401006900636123292),(1459,13872496542762007986201),(1460,9187577558973267247304),(1461,1085491219147604166),(1462,1896046233139953686),(1463,96723363570452281890570353),(1464,132506252378321),(1465,136905573728361),(1466,15101141152),(1467,139104060383445),(1468,12987016787981636993041),(1469,3023201),(1470,1094495120471548054),(1471,129207314784410),(1472,133605361361050),(1473,1058466322915647686),(1474,1121530462063894697),(1475,136905573990569),(1476,9002853376764601409627),(1477,623993417178057513059625566343),(1478,1080982122229792827),(1479,26599578134303431016529942),(1480,12323411414224139313222),(1481,1292586425544015904),(1482,29319845722898681519357974),(1483,133605361377482),(1484,10551929440923711389721),(1485,133056142303399),(1486,9334921783996583198868),(1487,127007620407462),(1488,1099011915513651410),(1489,139104597024941),(1490,1053962723422486732),(1491,16926990841650492131688462),(1492,8892389116998885998797),(1493,594279228904270660270693089437),(1494,8855450584058294812829),(1495,113648067033868526630674520),(1496,71032730754029767500349595),(1497,29319698144468883111927833),(1498,1121528813870252208),(1499,1544788004408262688),(1500,29319698144468883111936022),(1501,123709622419609),(1502,7626978365443625745080110658355225),(1503,29319698112917294823981078),(1504,29319698112917294823981070),(1505,9335169527061702934733),(1506,10551803340134145040406),(1507,76473708761179823231574216),(1508,1121523315976511686),(1509,1040449725517127830),(1510,76473228844061388218015835),(1511,1139539913509396685),(1512,118211661381757),(1513,7626953607247376734258221497638934),(1514,29319698112943136233275424),(1515,16926990841650492131721238),(1516,846837428425006340030243004438),(1517,106691061284777037918363670),(1518,1544752266454679566),(1519,36573216146123571549315086),(1520,13577312604388730871887),(1521,26599578080272879938953242),(1522,11806479192865622130720),(1523,12986944725439193096224),(1524,708167898059727413310809956374),(1525,95664021446673),(1526,12483674203),(1527,1121523315976626377),(1528,93700716980028431039578199),(1529,16912859227),(1530,132506990280809),(1531,13208413754460270772294),(1532,10551929453568162258970),(1533,95667176087585),(1534,9187311810307475964057),(1535,15101263953),(1536,95664021446685),(1537,1121523315976634537),(1538,123708951240857),(1539,8560329705974532849870),(1540,9187577559523492823249),(1541,100616991907901),(1542,95665900724254),(1543,73450914560762490050502830),(1544,864786794087391262),(1545,136903761952921),(1546,3514711),(1547,8966176068551625236614),(1548,1013428677374058641),(1549,100949475365906288218857546),(1550,12483674237),(1551,12550783006),(1552,14631157885),(1553,16913219758),(1554,594280738511622310113883914320),(1555,86446276168209071780134943),(1556,833264898989736108),(1557,118761685926023),(1558,113813011087441),(1559,114363102478471),(1560,968389382498762887),(1561,11437373169657520209951),(1562,129758144053323),(1563,871575983245397609599373942872),(1564,1040450275608510671),(1565,34156139369260889183813712),(1566,783713202419982359),(1567,1040454673788944463),(1568,1765467131706925062),(1569,1058459725510066301),(1570,8486466158589753508040),(1571,12282347584),(1572,1121523865061089449),(1573,129207314825421),(1574,133605831123122),(1575,783713203091152929),(1576,62870046267194771252543623),(1577,136904298914000),(1578,95664021446681),(1579,1099011914909294775),(1580,1121523315976364201),(1581,1121529913046130869),(1582,65894353303314524758671559),(1583,71032878368518053767520456),(1584,70126220951341723301773511),(1585,8560329705974331457736),(1586,10551893412126692425745),(1587,1139541013624946888),(1588,1040455772629418119),(1589,1139539912569716924),(1590,1121529911972389045),(1591,120410617389203),(1592,11806479192865622065184),(1593,29319845722928921377816598),(1594,9298276039463033012434),(1596,11326598117525976858630),(1597,69521315265630145689002184),(1598,16242131118),(1599,12483674219),(1600,430850889193021988166441320465),(1601,24181431311140196295327758),(1602,75264192600716640590938286),(1603,23879015370781403396653070),(1604,5111783787710884103429731076759726),(1605,10552321323360592281614),(1606,1053962173263995023),(1607,8634058125577939419334),(1608,5111763977949840365782045375979724),(1609,1139544862251368652),(1610,8080516173083016511622),(1611,8966158070098450620623),(1612,1914091971287842864),(1613,123709018054801),(1614,123708816728209),(1615,1445722007819452472),(1616,596758433233301074223644999712),(1617,1094498968963268755),(1618,98967724851368),(1620,9335174031210683367598),(1621,127006881423399),(1622,34155069322960886986653713),(1623,864793944470265913),(1624,14698102867),(1625,14697521179),(1626,76473745663677920362422446),(1627,6775144348107096136484854834585618),(1628,851282046076944552),(1629,26599578134303431016529945),(1630,1121502422503899308),(1631,1292568831210225696),(1632,34156139369251542462447686),(1633,139102516830396),(1634,1661881594988331040),(1635,139104597008541),(1636,76171182140359338062610634),(1637,118761685827607),(1638,76471531793146757360918561),(1639,76473450479738995181469900),(1640,931027632942772622292937015328),(1641,103674723629439686550159392),(1642,914326391666892934),(1643,127008761258150),(1644,15704899699),(1645,986403781008015475),(1646,10551785325735635533849),(1647,1094495120471548078),(1648,986407080080089262),(1649,8080646800015487467694),(1650,10551929440373620023313),(1651,16241770621),(1652,1058466322848006215),(1653,69823140860620288189120650),(1654,9335174026811361894574),(1655,9335174029561348923596),(1656,14698561563),(1657,14697455643),(1658,16912859251),(1659,139104932954325),(1660,14698561611),(1661,14697521227),(1662,34155991687204313848217632),(1663,139104664518837),(1664,1139547061408858324),(1665,968389378673074311),(1666,10552379878951438434318),(1667,139104597450957),(1668,1067481768171782315),(1669,76473265796096880548749403),(1670,130306826453197),(1671,827042477460455760500823244872),(1673,11806780993964106776608),(1675,9335115446473114001439),(1676,12987291507559175487513),(1677,4929207425958530957841339486232655),(1678,1139547061408858329),(1680,11806353092076122865689),(1681,1085494518957547718),(1683,1040450275608436886),(1685,132506990485703),(1686,132506990485680),(1687,1085495067505336465),(1688,76171477315286115515269330),(1689,1094504467595583690),(1690,931043344219167655751412547668),(1691,1139544311555875029),(1692,1139544311555596466),(1693,1139544311555612853),(1695,8296332496021207130562548075782162),(1696,846853145309220565352855535686),(1697,3813882065134267505692918882532686877061300258),(1699,1067481768373346442),(1702,129207314391179),(1703,76171292834334579537559726),(1705,1085496717980950733),(1707,968389381894381703),(1708,1040449725516685447),(1709,827043686533867342118183862342),(1710,4103505916690493054526937070523963172245274690),(1712,13318999609771288756258),(1714,29319845722916825407619104),(1715,76171477315286115515252910),(1716,8966176092743297286318),(1717,851282595832750218),(1718,8966104026352293486731),(1719,72844200643717842040717399),(1721,8080457604843490779166),(1722,1058470171944501387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288c33a89d91201 0x11a430084210c96 0x23b45f886f30c36 0x1e2453587ef0e16) (w 0x14ec2a787cd0f92 0x109c35886b309fe 0x23d461f88fd0bde 0x23fc44b88f71576)) (q (w 0x15940c086c50cb6 0x60647c801f010e 0x329465e83750ccd 0x108c21389fa8c97) (w 0x153c2828cb68cb7 0x2aa454784191ab6 0x31cc61d87d50cca 0x23fc45c88f10bae))) (q (q (w 0x7a404746678996 0x176c3a4801b03f6 0x278453387e70c0a 0x291c40088090486) (w 0x17431a86650f8e 0x23c447d8c1b0962 0x199c2b3856b0996 0x1e7c121408f884e)) (q (w 0x2d1c40086010f8e 0x1ee23a4c7b71552 0x15ac2b38749011e 0x322447e84270cce) (w 0x1a7447888fb0d02 0x303c47a861b120e 0x1bd2047c8ff11ee 0x1aa442b828917fa)))) (q (q (q (w 0x354c23e856f0cb2 0x1f0468d806100ca 0x23d430d86390c6e 0x1422333c8f7181e) (w 0x2aa45478a670c92 0x109c34288011012 0x132c04788fd0e32 0x23d433389011912)) (q (w 0x23c447d861b181e 0x23fc47b869d1172 0x241c38088ed0dfa 0x141450c8476811f) (w 0x153c02e8019082e 0x2a3c4ec84b11a86 0x175c63987d51552 0x1e406240198996))) (q (q (w 0x2b2c026820b0a13 0xdf447789d7194a 0x1c7c37c82c706f6 0x1a2437886b90d92) (w 0x1f6c3eb8ad7104e 0x7a460f4649920e 0x1f0432485da8ccf 0x20c24886650cce)) (q (w 0x132c47d84b10c6a 0x198447785670ad6 0x196c00c856f10ae 0x23d447888b90d3a) (w 0x23fc38088ed19be 0x23c47b89070dfa 0x21c0c088f917e6 0x199c2ed4649803e))))) (q (q (q (q (w 0x23bc3248a6b0fb6 0x642b788570cc2 0x1a7445c88f10996 0x23b466f88f50cb6) (w 0x1bf447f88f70e02 0x6045f9808f120e 0x66043801f11f2 0x12ac33682891869)) (q (w 0x1f543bb8aa9194a 0x30a2324c5d718e6 0x1996349869b0cda 0xf9c0ac81fb1901) (w 0xa9c17283a7106a 0xa2432b86950d56 0xdf44778ca50cda 0x19242b788570cc2))) (q (q (w 0x1be436486650982 0x196c00c89010de2 0x23fc47b8cdf11ea 0x241c38088ed0dfa) (w 0x23e40c08bf3011e 0x23f200cc01f010e 0x18d4237861f1a9e 0x23ec5358ad713b2)) (q (w 0x132c34088ff11e2 0xfec1aa86f88513 0x175442b866111de 0x1e5c3e484190ade) (w 0x1c6438d869d0512 0x23d432d85c90b8a 0x23fc47b801919be 0x2fcc04789070dfa)))) (q (q (q (w 0x21c00f88f90302 0x1f245358b908513 0x344a30fc8f70832 0x215c3de86610f36) (w 0x15ac2b785d50c6a 0xd5433284c10c3e 0x240437886f90d92 0x23d40bd865b0512)) (q (w 0x17142e48cdf10f2 0x23c00c871b0b9a 0x1bf438088ff11da 0x23ec4838bf311ee) (w 0x7c043869d11e2 0x1c9200cc18111f2 0xcac3bc408f8cee 0x108433a8a228513))) (q (q (w 0x32e230fc5150bab 0x1bd45118727055a 0x60400c86c5170e 0x1ac200cc01f010e) (w 0x164c5a94181965a 0x7c00c808705de 0x1c662f68bee8c93 0x1c7e177859319bd)) (q (w 0x6417785930bbd 0x307a3a4c087003e 0x1d2427888350112 0x23d432d8aa90962) (w 0x23dc38088ed0e3e 0x7c00c82ef0dfe 0x192448386fd11fe 0x85450d465b810e)))))) (q (q (q (q (q (w 0x13c45b785e303aa 0xd5432d87910bbe 0xbbc2c986490df2 0x1c04476801f010e) (w 0x164c5ff8019120e 0x7c00c808705de 0x1b24332867c8c93 0x2dc431b86f10df2)) (q (w 0x106c0e586491202 0x6404382ef0b26 0x2d4c3784649803e 0xbbc2c986490d8a) (w 0x6600f80870032 0x16ec0ac81cf1915 0x1d14547854f09fe 0x20c2ec87e10faa))) (q (q (w 0x215c2c88128803f 0x12ec211801f18aa 0x159400c88f30972 0x10fc308408791ea) (w 0x12e422e8c448c93 0x1c7e29d8a208cb7 0x322a3a4c3950525 0x289c3bbc0830142)) (q (w 0x155c2ec87e10e8a 0x16cc0ac8c550a3a 0x15f423c8a7910ae 0x6447985030b16) (w 0x120c04347798aca 0x4a2043c01911e6 0x1644210879f88f2 0x21c66c47c78b32)))) (q (q (q (w 0x14ec66d40879206 0x1f1c04384630b3a 0x23cc56c88f70ef2 0x21e48188f90032) (w 0x16ec0ac84dd1915 0x108c041854f09fe 0x137625c84bb185e 0x15823bcc2a50525)) (q (w 0x10823e3c441144a 0x25456747d78a7a 0x1b4421047e78136 0x225e2b78d18904f) (w 0x33344fdc6710e49 0x18a44774a198c96 0x79c50985da9437 0x1f9c0e888351132))) (q (q (w 0x12e425f84c10106 0x41400c88f30906 0x14742b08cd91427 0x240c47a8c39087e) (w 0x4a2512c01911e6 0x14f45104a4799da 0x1bec52389069597 0x28ba523c5491206)) (q (w 0x291a596c5550106 0x644798a250906 0x21c56c88f711f2 0x16cc28b87e6944b) (w 0x1082523c4bb0252 0x289466c4b6f99de 0xe8c2dd4a259206 0x1ac56782930a3a))))) (q (q (q (q (w 0x338a1d1c7c70976 0xe8c28584a109de 0x120c32a865d054a 0x6447988f519b2) (w 0x4a21d1c90311ee 0x2e462418c45083a 0x2b8c2108acb1811 0x2e4428584a109de)) (q (w 0x120c32a865d054a 0x33dc21044ef8be2 0x15242778cd895c7 0x23dc51285f10746) (w 0x240c00c88f315b2 0x335425e4087810e 0xe8e21f8a750f8e 0x1dda277c1c31131))) (q (q (w 0x2dec3444a2582b2 0x153c010842e95b3 0x3ac2b04b918aa2 0xe8e61c843f0746) (w 0x20c08281d109dd 0x10843378d0083a3 0x2bbe577856089df 0x1974035c06b0975)) (q (w 0x14745094bef890e 0x23cc21f8c390ac2 0x14ec2774a138032 0x142a5f8c4631442) (w 0x120c53a8bfd8be2 0x2fc45098bfc983f 0x120c6738907183e 0x20d25f8c01911e6)))) (q (q (q (w 0x108c00f8beb148e 0x6447984b90976 0x1f9c5174a4791ea 0x13fc0778ae50a9e) (w 0x120c51085b709de 0x70c0e7889895cb 0x20c27f854d0b76 0xd941b1803c8a9b)) (q (w 0x1eac1ff80b70e8e 0x20ac21788ef13aa 0x7c2a685510042 0x12fc41a808317d6) (w 0x2b94227843509c2 0x1e6c3a2874b151e 0x13042eb87e10faa 0x23d448085fd148e))) (q (q (w 0x120c56d8ce7120e 0x21c482801911e6 0x339c4838bfd11f2 0x120c04388f917e2) (w 0x7e00c88f318fa 0x136438f8a0313fd 0x120c47c8a751426 0x33d2010c01911e6)) (q (w 0x842f886550cd2 0x31f42418903010e 0x8600f801911e6 0x8447a8adb1add) (w 0x21c48288f9003e 0x10c42b401f9206 0x862b285790ac2 0x2b3a01ec47b1581))))))) (q (q (q (q (q (q (w 0x2892021cbef0f8e 0x120c51085b70a3a 0x10be07788dc810f 0x15362418a210b6e) (w 0x3bc2a78777145d 0x28842db84ff02b2 0x4b45e547ab8906 0x1084567825f0a1e)) (q (w 0x11a423c8485005e 0x10fc1d18a75097a 0x311c12f412d84ea 0x12f413a802f0c52) (w 0x336246ec6190c22 0x176200fc903003e 0x280c57749d5940e 0x215c25c8479090a))) (q (q (w 0x336448149ff98aa 0xf3c1e58ca4940f 0xb2c167873c9427 0x291e08c81c2945f) (w 0x2b0643c83d10e4d 0x30c40c18185159d 0x1c044768bd1168a 0x23ca572c6ff11ee)) (q (w 0x1ee2577c0190f56 0x23d457787b98cce 0x23b447b848315ca 0x1d1454787010dfe) (w 0x241c47c87e10faa 0x2b9600f801911e6 0x1082577c43300c1 0x2ff60308bf18a32)))) (q (q (q (w 0x307e2218435159e 0x12f43188bfd0fcd 0x2fbc23d8c1f1402 0x23ba5fec5ed1a9e) (w 0x30a61ee83eb189e 0x21e407b87e70979 0x19840ee815708be 0x16640ea8a6106f6)) (q (w 0x311442b8661809a 0x120c62a8b4511de 0x23b447b8c370cce 0x20d45fe87010dfe) (w 0x17642eb84c109aa 0x23e400c88f315ca 0x2b964838901003e 0x31541d1858b10ad))) (q (q (w 0x241c57288ba97fb 0x11ec6994ae5920a 0x1c6469b80650842 0x303c37847198bda) (w 0x1bc2607c6c51576 0x197c03285870852 0x15840e884bc8853 0x10a42c384330982)) (q (w 0x22640f48a2300ca 0x23b41ed83e711de 0x1b1460788f70e1a 0x2f62214c01911e6) (w 0x23ac44c811903d2 0xf6c1f183e711de 0x12ea5ecc70d11da 0x215c27086611436))))) (q (q (q (q (w 0x1eac5f58c55106a 0x2f6447b8ca90906 0x2a3c56b842911ea 0x1f843ea87db0e8a) (w 0x2862214c01911e6 0x32a2330c6f5170e 0x315442b86610b32 0x10a636284290bb2)) (q (w 0x15f4330c1d1144d 0x15f621f8c391796 0x13842c58c970841 0x2ff441a885709b6) (w 0x21da50ccbeb18aa 0x28642be8a1b8a36 0x15f63f0874511f2 0x15f42f78a1b0d61))) (q (q (w 0x23fc362801911e6 0x7c4828ae50852 0xabc063457d91f2 0x11ac28f87250fce) (w 0x2da4358864b199a 0x17bc37a86f1170e 0x215c5fe88350b16 0x75462a84c109aa)) (q (w 0x23cc2be85d90bae 0x10a436289010032 0x23e400f890515ca 0x192e250842e8afb) (w 0x4642a88be91961 0xf8c1f388eb1132 0x1c2438588f711da 0x1f843a2842911fe)))) (q (q (q (w 0x23b250cc7d5151e 0xfba50dc70b0f72 0x2b060db81dd1582 0x23d450c8a1b0bb1) (w 0x2b9421488ff0afa 0x10a600f88f9120a 0x23cc59b8485172d 0x13042eb457d8032)) (q (w 0x120c6a749ff93fe 0x23cc5f988f71176 0x286600f89070032 0x22ec572c51b1441) (w 0x6447986ff11ee 0x106259bc01f120e 0x130426884b90846 0x283c38986c11876))) (q (q (w 0x1f543ec8a8f13ee 0x106647b84830c3a 0x20d4389c5210fcd 0x130426a85bb0976) (w 0x23b420c85d7186e 0x6447984830e02 0x23dc47e89010d3a 0x2cdc47a86ff1176)) (q (w 0x7c47c89071432 0x11a402144198852 0x2804402851f08ca 0x10e21f85ed1ad2) (w 0x23b41ed8aff17a5 0x1f643c489f70e16 0x176250cc8eb0fc2 0x4142be8a1913fe)))))) (q (q (q (q (q (w 0x1c2447b851b1796 0x23e421f804311fe 0x23cc00f84290dbe 0x2a3c5ec49ff8032) (w 0x2f4e3f087d50e8a 0x11ec32a4bf391ea 0x237421a8c1f00ca 0x17642eb84c117de)) (q (w 0x6447985ed17e6 0x119425c48dd94da 0x2f3c3e084351402 0x1dda5f9c5ed0906) (w 0x28625fec1590306 0xc2405388eb187a 0x286600c88f3147e 0xf8c35c8aff0dc9))) (q (q (w 0x27dc50c8c0f8d6a 0x1c2c47683db0fb2 0x185c30d8b169863 0x1f9c017883513ae) (w 0x12146188521159e 0x1f843a284dd097a 0x199c3ed8ad7151e 0x1c2c47683db11de)) (q (w 0x23cc5f988ff0faa 0x32ac37344dd8032 0xc244758aff1482 0x16da58bc8ef05ea) (w 0x23bc33384bf17fa 0x275c57f83fe97fb 0x2b3c5cf84e104ba 0x2ff424e84850842)))) (q (q (q (w 0x2c5c60785210a2a 0x1e243a2879b09ba 0x199c3ec89f70fc2 0x1c2c47683db11de) (w 0x644798bf311fe 0x2b0c64a85b497fb 0x108c221854f09fe 0x2a3c38588ed17fa)) (q (w 0x23cc5f988ff0faa 0x31bc43c4bfd8032 0x274290889903ba 0x3b42da4c0f8fce) (w 0x1b2c28a86b51863 0x121423c8421159e 0x12f425d8443086a 0x130426a8835181e))) (q (q (w 0x23dc5fe85d90bae 0x23cc4ff88f511ba 0x10a448088f90032 0x32ba46ec01f0832) (w 0x1b9c4ffc8ed07b6 0x2ff63ec89f70e1a 0x17645f6c7b917d9 0x23f430e8bfd186b)) (q (w 0x30b414e4bfd9202 0x1f7432284830846 0x1ae435885e90bde 0x1f644f089f7141e) (w 0x1a7445c88fb0faa 0x280a3eec8fd1202 0x303c25d8cdf08f2 0x130426a8857106a))))) (q (q (q (q (w 0x1f742ec85d718aa 0x23dc28d87111202 0x2ff600c88f317fa 0x2ff447a8bd31869) (w 0x1cd419c877297a7 0x191c33182690c06 0x23ec14e86850d16 0x20d2134c61d1172)) (q (w 0x130426a84bd0fce 0xc7c211842b04d2 0x283c37385510a9e 0x2b5c4fb84ff0a42) (w 0x1f643ee8a8f13c2 0x6447987d50fb6 0x240447e861d0d3a 0xa7638588fe84d3))) (q (q (w 0x1ee425d88ed0906 0x130426a8835181e 0x23cc13485d90bae 0x23d438889010032) (w 0x23745e988f717fa 0x7c47c84290832 0x70c27f8b2c84d3 0x4645f486670b76)) (q (w 0xf6c475889911de 0x120c47a83e307ce 0x23fc47688f715ca 0x2a3c37e87010dfe) (w 0x23cc3f087d50e8a 0x23e400f89070032 0xce624384ba863f 0x20d420cc7e7159e)))) (q (q (q (w 0x10a626084d50f8e 0x1572215c6c70d61 0x10dc20c464795de 0x198e3f384e1097a) (w 0x1f02333c11d029d 0x1f9c33184bb09b6 0x60c2dd47738906 0x2fac2ed47db8a42)) (q (w 0x1f6c3b9883509aa 0x1bfc47688f70906 0x241c18f89010e02 0x6447988f9003e) (w 0x329218fc9071176 0x288c338864d0ff6 0x120c47b870d11da 0x2da422f84650972))) (q (q (w 0x2e1c00c88f3196a 0x7c18f86c50de2 0x1f7648282690aca 0x1c2c47682890e4d) (w 0x9a42b28b870dea 0x241400f831f0d8a 0x29b218fc7dd11fe 0x10fc4e888f70086)) (q (w 0x23cc2b286df15b6 0x11ec4f747dd8032 0x1fee33187e70842 0x20d44ef81fb1989) (w 0x23b41ed88ef0ff6 0x147c47b84290e1a 0x23cc32385110a36 0x8c21644298032)))))))) (q (q (q (q (q (q (q (w 0x337c43b442d8c06 0x23f4214860391fe 0xc7c36f8adb0fba 0x23e448082690aca) (w 0x127c3494269803e 0xc7e26c862b14ea 0x11ec03085570971 0x140c2c384d91176)) (q (w 0x182214c01911e6 0x10d421087dd8a76 0x1fee2f68a01007a 0x23cc31586fd11fe) (w 0x241c134801f0032 0x237623d84b890ef 0x196c4efc4d91601 0x23fc47b84830e3e))) (q (q (w 0x10a443b86fd0dfe 0x644798269003e 0x1f1c4124429920e 0x194210865909b2) (w 0x2096323851f0a22 0x22ec4838bd10c8d 0x241c00c88f3003e 0x18ac1a448778852)) (q (w 0x27be20d8c5e8693 0x1bc437c86c90cc9 0x1f063e08c208ccb 0xd244f786650c6e) (w 0x136426f87c08693 0x22ec00c88f30692 0x9a400f842910ee 0x121c4124349920e)))) (q (q (q (w 0x1f1c3328acf0c6e 0x14444ef86470a3e 0xd2448244298c8e 0x100c55088ee8693) (w 0x1a6439282c70752 0x215c26c867518aa 0x100e2b2858b0a06 0x19a43c18b770841)) (q (w 0x21de4f987e08ccb 0x101c62a889711de 0x1bcc163885706aa 0x225e31b8ad50b32) (w 0x18ac37982770d35 0x19dc19285ef194a 0x2ddc39386b50d62 0x341c33284210a76))) (q (q (w 0x100468949ef8d8a 0xea43cd86f306aa 0x1c9c3f08beb0d1a 0x139c2eb88351446) (w 0x23d444b89ef0982 0x23cc36285650806 0x10a430144018032 0x1ac2201c01911e6)) (q (w 0x2c642f7848f0c3e 0x1b146838c45089a 0x1b146048a228853 0x2c42018428889b) (w 0x113436286f10c6e 0xd2400c88f30802 0x9a400f88f9120a 0x2b3c01786188693))))) (q (q (q (q (w 0x29d464684bc8803 0x14440304403887e 0x107c2cd44298842 0x4644f5444d8836) (w 0x1ccc1328c408c07 0x15c08d8a4107fe 0xf8c51f88eb15fe 0x23bc17a88b911e2)) (q (w 0x23cc2d18c9080af 0x1ddc675411b8032 0x2b0c2da815901da 0x1ad46b3811b11ee) (w 0x23cc2a0853b0d62 0x166a08dc6df0032 0x9a400f811b1466 0x1b7c59b844d11ea))) (q (q (w 0x2a3c3f087450692 0x159447c85d90faa 0x6462188f28237 0x46c32d88bb120e) (w 0x2cdc483801911e6 0x14ec234859a8237 0x1f9a30fcd670ff6 0x182425e8c8f1862)) (q (w 0x150429d86b50d62 0x196c4e9859a8cb7 0x187c33e8beb106a 0x166a226c44d11f2) (w 0x34bc5fd461f8fba 0x11a425e862911de 0x14ec419465b88ba 0x196c2cd861f0a82)))) (q (q (q (w 0x64479811b089a 0x1b7c134801f11f2 0x2c5a08dcb370692 0x187c45d444d87b6) (w 0x7c59b811b09be 0x1b7c00c88f304d2 0x277a08dc9070692 0xe8e61c83a30a22)) (q (w 0x187e20d8433191d 0x196e412847b0851 0x1f1c25e8cd50971 0x147c32d84df0866) (w 0x6447988bb0c8e 0x100425e465b920e 0x2fbc2108c1f0a32 0x190403085ed007a))) (q (q (w 0x1f02399c0650803 0x64479873309b2 0xc9418747338dbe 0x241c39988ba8f83) (w 0x56465888f68e67 0x2fe447686030aa2 0x23ac1ed8a611056 0x2cc435a47dd87ba)) (q (w 0x11361f1844d15fe 0x2a923fdc6b90d69 0x23bc44c8c0d07d6 0x20ac51881c2904b) (w 0x5b423a482b94c2 0x120c0e081c311ee 0x11d625e84b90106 0xb1c4758c0b07f9)))))) (q (q (q (q (q (w 0x10dc2a98a490232 0x64479842308be 0x11d445d4833883a 0x20ac47788251066) (w 0x23cc26f89071466 0x1f843a2879b0032 0x1b7c2ec87d5151e 0x1ccc36f8adb11ea)) (q (w 0x310c25c465b8cb6 0x226407c8666904b 0x19b431182eb194a 0x209422f8d2b1492) (w 0x137c20e86630012 0x215c026862703aa 0x3e65f5883518aa 0x31d425e8713191d))) (q (q (w 0x3e433e85ef08be 0x20d442b804d0c4e 0x106c4838beb18aa 0x1ccc32d84df083a) (w 0x9a400f88f90236 0xd2436f801911e6 0x1ddc33a881681f3 0x147c21088f70142)) (q (w 0x7442b185110a36 0x842ec87e10e8a 0x23cc25e84b900da 0x34dc210411b8032) (w 0x190403286750bde 0x64479811b087e 0x1f4442b411b8dbe 0x2f2c5018105069e)))) (q (q (q (w 0x1ad42f782f51872 0x1b2c2888d370f12 0x176c21084290fc2 0x23cc08d84c109b2) (w 0x19a4200411b8032 0x19d45d78d068803 0x1dda214c6df15b6 0x16d435a815901da)) (q (w 0x1b2c25e8c8f0a2a 0x2c4c1fe46238842 0x17bc304869b058e 0x108c2a784ff0d62) (w 0x10a421086cb0c46 0x23cc41588ef0802 0x1d143cd88f50032 0x27dc3ea8a8f0fc2))) (q (q (w 0x46c56d85d90fb2 0x113463f44298dbe 0x14545ec88f6889b 0x1d1447a87dd089a) (w 0x1f5454787e10f12 0x2b6c2ec87d913ee 0x2c6447f86df0236 0x10a426c84210d96)) (q (w 0x28e2226c01911e6 0x1ac439383930a2a 0x23fc36585ef189a 0x1ad402b8c7e8c47) (w 0x153c2a984ff01ae 0x1f7422684230886 0x2c6447f86230bfa 0x10a426c84210d96))))) (q (q (q (q (w 0x1e6c3a28789151e 0x2b6c2ec87e10faa 0x23cc36f811b11ea 0x100414e40578032) (w 0x2fac476883509ce 0x23cc36f80570f72 0x146c64740578032 0x7442b08b510cca)) (q (w 0x842ec87e10e8a 0x10cc25e84b900da 0x23cc02b84df0836 0x11d460840218032) (w 0x23bc00c88f3021a 0x1b3418386b481af 0x2b440178ca5159e 0x18b434986170cee))) (q (q (w 0x1adc50c8c7e821b 0x12e4036810d0bde 0x6447984df097a 0xf8c63f411b91fe) (w 0x226408c88eb03a3 0x13fc29085510142 0x35c47f8c8f0236 0x2a3c415841b097a)) (q (w 0x17643f087450faa 0x1b7c56d805709be 0x64479802111ea 0xffc0e88afe81af) (w 0x294452488ff058e 0x35c21a845f086e 0x1d14547882b11de 0x17643f087d50f36)))) (q (q (q (w 0x1b7c01088f515b6 0x23cc02b84df083a 0x19a469640218032 0x23bc64782ed01af) (w 0x106c25e8629181e 0x286c47f411b89be 0x20d408d845f14a2 0x15c26f802117d6)) (q (w 0x23cc134834901f2 0x7e00f88f90032 0x861d483c3027d 0x177202bc7a5101d) (w 0x2bc207cc68516f6 0x154c2ee80830846 0x1d145478a670386 0x46e40f8815103a))) (q (q (w 0x1eaa09fc443097d 0x1f843ea8745151e 0x153426088f90bba 0x2efa134c01911e6) (w 0x148463742ed95e2 0x18b431086168693 0x2b3c210844309be 0x16d424284790a2a)) (q (w 0x5ec60e44018b6e 0x113624188ba8853 0x6447989070b6e 0x173447b88790852) (w 0x7c47c89070b82 0x15840758c388853 0x150461c4475887e 0x39c5e546218a7a))))))) (q (q (q (q (q (q (w 0x1f9c574462381de 0x121c14944198832 0x2f3468586550cae 0x15dc6ae46278cd2) (w 0x11a440245d38ba6 0x1fdc2ee465b8c22 0x199e20f8bc28cc7 0x18cc33ec37d0df1)) (q (w 0x1f5450a869e8e27 0x21c567875d005a 0x14742db84bf00d2 0x153451084830982) (w 0x64479843f11f2 0x564098825e810f 0x4c62da8bcb169a 0x11e453c8a25097d))) (q (q (w 0x4c4287851d0842 0x1a425f4131887e 0xcc23c8a79159e 0x338423a85610842) (w 0x1d743ea85dd0aca 0x9d426084650262 0x17cc3248619025a 0x31f447c843f010e)) (q (w 0x2b6a043c01911e6 0x9a4094856519da 0x6447988f90906 0x21c47a842918fa) (w 0x4b621a8bc8810f 0x21e481808719b1 0x1ddc0e0817d1131 0x142a098c08302b2)))) (q (q (q (w 0x31f400c88f30906 0x21e04385f10852 0x336223ac4a10841 0x10a043c903010e) (w 0x4645c740438e32 0xf8c1f388eb1132 0x16942d5870d11da 0x288c09680648a17)) (q (w 0x142c47a412d8bda 0x23cc2f686270086 0x23e447b801f0032 0x2d4238cc429010e) (w 0x191c20e84330cc2 0x1aa458c464780c2 0x20d426a89010c4e 0x1304323851f0832))) (q (q (w 0x191e07281ac8833 0x309440f87450831 0x19a44828901141e 0x342c35c86c50cbe) (w 0x142c47688f51712 0x23e400c88f30e1a 0x23f42148087003e 0x18ec26f8a508833)) (q (w 0x1ca43548a4500c2 0x21e431386691632 0x1c6420c40618b86 0x288c320441991ee) (w 0x34dc30f84210cea 0x1064536450b8bde 0x10c56d441991ee 0x21c20c8a6d025a))))) (q (q (q (q (w 0x6447988f90852 0x2e1c56f404391ee 0xe8c021412d8d8a 0x23dc2b2812d15b6) (w 0x106400f8429010e 0x10e00c88f311f2 0x20044f0842d0c01 0x15dc2b685d30486)) (q (w 0x6448087090c3a 0x10a4043869d0e22 0x233c3b7876d11fa 0x16f447d88f10aee) (w 0xe8e00f88f90b7e 0xe8c03089df0a15 0x15e402188570f6a 0x23cc096890515b6))) (q (q (w 0x21e404384290032 0x23e400f88f70b86 0x226200fc4190aca 0x2b3c097802d05da) (w 0x10fc5e58623020a 0x281457c404382b2 0x15f444c88eb037e 0x2b3c2b1812f020a)) (q (w 0x168435c80ed0866 0x17bc69b86b10d6e 0x56450188570086 0x16d4510890508f2) (w 0x159455d85b31586 0x21c47c8cdf0a36 0x64479801f0852 0x29e43258d0c8087)))) (q (q (q (w 0x18639382ad0cf6 0x4b65f986c51446 0x1865f980610e45 0x11e453c842f0b65) (w 0x16d40c18c7e85db 0x2de441a87e70a42 0x108421a84bd09ba 0x10c47a88f905da)) (q (w 0x21c2148bf311fe 0xe8e00c88f3003e 0x27dc38589ff0dc9 0xe8c26085dd0fb2) (w 0x241403086b90d96 0x23fc47c8901025a 0x7c043842917e6 0x2ad2030c01911e6))) (q (q (w 0xc3c652844304ba 0xe5c0768325159e 0xe8e56185b50d6a 0x108420084df085d) (w 0x19d41d185150a42 0xe8e39187270cee 0x184424286a90219 0x10d431684b9097a)) (q (w 0x277c36582ed0842 0x10a403083a30d96 0x21c00c88f3003e 0x1b14058812c80c3) (w 0x23cc030856515b6 0x21c21488f90032 0x31fa030c043003e 0x1c9c47f86b30726)))))) (q (q (q (q (q (w 0x10a404382690bde 0x18400f804311ea 0x43608c811a80c3 0x23d413481d111fd) (w 0x1b9208dc01f0086 0xf9c57f8899021a 0x23ac38588ed07b6 0x6447988f90236)) (q (w 0x10c47a826911fe 0x1b1448286b9003e 0x7e214808700c2 0x12f2030cb7b0d15) (w 0xab41eb410d886e 0x29141ba837b0512 0x2e1c37a88570e4e 0x2b6c2b786c51446))) (q (q (w 0x10c00f88f50aca 0x7e47c8429010e 0x1a2a021c5070aa1 0x2fb400f40878c3a) (w 0x336208dc8f711f2 0x46c00c88f30a9a 0x2b2c157867a825b 0xf4468b8ac1036a)) (q (w 0x3f461481d514c2 0x74662a88570842 0x16dc08e8485159d 0x7a40b881d31ae6) (w 0x13840e888ef07de 0x30a40ea812d09b6 0x23cc62a88570f72 0x7c214811b0032)))) (q (q (q (w 0x3dc5ce411d91f2 0x18a43f388ef02ea 0x215c21481d5023a 0x23e408d801f18aa) (w 0xa7208ec01911e6 0x240c47683490ee6 0x64479811d0f72 0x7c08d8c0110f2)) (q (w 0x153414e411d91f2 0x4743dc84e711da 0x7c08d801911e6 0x7c47c8bfb11f2) (w 0x46e35d8a7e803f 0x62c22e844d0971 0x241c00c88f30396 0x7c67a890305de))) (q (q (w 0x2a242aa411d9846 0x291c2dd876109fe 0x22645a588f50232 0x2b3c21184330106) (w 0x12e425d88eb0142 0x120c1f187db185e 0x1bf438088ff11da 0x308c08e85e703aa)) (q (w 0x6447981cb0316 0x33d448182ef120e 0x1e0c64740a1803e 0x241208ec41b08ba) (w 0x165442b85930fda 0x16b4682412d85de 0xf8c475810f0aa2 0x1d14547870d11da))))) (q (q (q (q (w 0x4b4373881f102a 0x20c50088fd0c3a 0x72c0c584bd191e 0x106c47b801911e6) (w 0x117423485651202 0x164c2c088f5120a 0x31f4177859510ae 0x72c0c585df003e)) (q (w 0x4b600f801911e6 0xbbc096811d0bbd 0x23cc0e5818b18fa 0x4b600f80a10032) (w 0x62c096854d140d 0x64479801f0396 0x1b940108b2083a3 0x1d843ae89f70f22))) (q (q (w 0x16d441088988043 0x43c01081310386 0x15941f188eb0ece 0x23d448285e503aa) (w 0x165442b85930b02 0xbbc22e84bd0106 0x28409685df03a2 0x23cc00f81cb0316)) (q (w 0x153447f8c7f0032 0x7c0e5818b025a 0x1bd200cc01911e6 0x19d4413401f8da6) (w 0x18e450987290e4e 0x1bac39140218c6e 0x4b60848ba68143 0x1c92098c6cd0e4d)))) (q (q (q (w 0x28434941d18d9a 0x2b645bc40a18cea 0x17b435941d389aa 0x4042c4852484d3) (w 0x17b440242898842 0xcc075822a853b 0xe8e384891a85db 0x1972200c3651241)) (q (w 0x1c0448444198bda 0x15e41b28d648853 0x5940b4873a885b 0x113623d89f0885f) (w 0x2c008800f117d 0x150429d86b089b7 0x137e1f688ea89bb 0x12fa270c5ed09b9))) (q (q (w 0x14ec29145078146 0x153625086588a17 0x28322bec2b30d31 0x137c44d4589953a) (w 0x174e34e8b9a8b77 0x187e2db80ef0b65 0x226a311c3d30e4d 0x2af2313c90b07c2)) (q (w 0x94c30946298216 0x198655584ae8c97 0x179202bc0571a69 0x3840da471989ca) (w 0xaa439447338362 0x9d41304767854e 0x1dce4fb8a0e8edb 0x1dde69985ed1991))))))))) (q (q (q (q (q (q (q (q (w 0x301c3d5c4690841 0x1aca3dcc5ed09c2 0x1a623e8c3050d92 0xaac03f47db854e) (w 0xe62155c1ad035e 0x1dfc40783010e02 0x26c25e477f8636 0x12845f744418882)) (q (w 0xc4e19483128fbb 0x1fb62ae82ed0ac1 0x1fde11e82d715a5 0x8ba407c49d09f1) (w 0xca4187481781d2 0x209635b86b11043 0x1ada413ca530979 0xca435b482b8a36))) (q (q (w 0x1ada419c51b0d62 0x20ce28d8833061e 0x184430c827504bd 0xebc0f783fc84bf) (w 0x19743bc8654906b 0x21e623486168ef3 0x108244bc43f0c31 0xbf419d48b98872)) (q (w 0x2d244138bca9177 0x155c5134827887e 0x10fc30b48ed8a76 0x157c0188b4091e7) (w 0xc430c48f78ac6 0x5c42db48f9805e 0x23f6260868891f7 0x184a47fcb810841)))) (q (q (q (w 0x19c447349018c56 0x2934191839f0cae 0x1c9a482c6f5170e 0x241e36286b30726) (w 0x1eae52687ab0de5 0x1ac40788905120e 0x1c8a482c6c50d66 0xf1c39249078cde)) (q (w 0x293419188e70ce2 0x2412191c6f5170e 0x3c4483832309ba 0xc8e36286b30d62) (w 0x8f413b869b0cfd 0x276c23486f306fe 0x195c32e8c130842 0x1eac1cf87d107b6))) (q (q (w 0x1acc35880f10646 0x127c32e47ab89ba 0x1c044e447d18cae 0x1b6c45b4905926e) (w 0x1b6e26782d11566 0x20c44208cbb1059 0x1c044bd49d38db6 0x2aca4e9c9d313df)) (q (w 0x20e444e89f3899e 0x1c044aa49ff9252 0x24144ff89d3140b 0x3242f2815903aa) (w 0x208c02a859d0b6e 0xfb430c8423088a 0xa4c61788f904b6 0x8fc2b284ff045a))))) (q (q (q (q (w 0x3c41cf830f0482 0x97c2ab844880ab 0x274e003828f17de 0x1b6c503c70110a1) (w 0x24144ff8a0513de 0x293402a814d03aa 0x30bc01a8423064e 0x23e4159802b0192)) (q (w 0x186441185b702b2 0xa4c1f6822d04b6 0x3c41cf830f0482 0x18fc4e9829307be) (w 0x128424f84a50cd6 0xc3c120823f0836 0x186c07887d1073e 0x1a6430c863e80ab))) (q (q (w 0xa4c2ab82b3057a 0x11f4240849d0302 0x90437980550caa 0xe7c1878a4d047e) (w 0xc8c3d5841b0fa2 0x137435986b101e2 0x1b6e267868a80ab 0x177207cc4cb01f1)) (q (w 0x1542330c4cb0cc2 0x79c41d47ab8232 0x17624e9c947113e 0x19b432b45cd8b9a) (w 0x28561f280189427 0x1acc35880f1149a 0x12ba02ac0550dea 0x107c0c04a198996)))) (q (q (q (w 0x1bc32a85b70cfe 0x2c3d84a1b80e6 0x2c4614a25801e 0x1ea2518c011001e) (w 0x28ce008800b001e 0x2c0078011118d 0x27564ea86e4948b 0x1862524ccd70891)) (q (w 0x109c4a14a538bda 0x17b43094a6d9296 0x1fde33b87f6953b 0x2a8614386710cad) (w 0x25d236bc7290dad 0x2192552c4cd09aa 0x1a6a559c99b0af2 0x19a434a4ab596e2))) (q (q (w 0x179425181b4957b 0x2b3e28f8b429583 0x243a568c6c50e49 0x150c0a64ad9884e) (w 0x150e090804502aa 0x74e2bc81f703a5 0x13ae27584f10841 0x1284232868d09ed)) (q (w 0x2b7e1528a3295b7 0x2b9616d82d71465 0x1ea2574c2871425 0x176a577c0950136) (w 0x13742ef4af18996 0x1a1e30e868695ff 0x2c0617282eb1465 0x2c4e2a78a970955)))))) (q (q (q (q (q (w 0x1082310c62113bd 0x354c1828b17989a 0x22bc459889d114e 0x1bf437d87010dfe) (w 0x19a467f8b18965b 0x227436683c49663 0x22bc381870b1166 0xf1659688b71662)) (q (w 0x19dc69682d71131 0x2cde3158694965b 0x22ca3edc6770fb5 0x1c8c3658b418e0e) (w 0x1ca41e3889d16e2 0x1c2c4574b438cee 0x22745a1880f15c2 0x19dc5968729078e))) (q (q (w 0x22942b686629687 0x22d456986b90c42 0x13642608ae30e46 0x1a5430d84e31152) (w 0x2dee38688a68c43 0x20c40f786211685 0xf5443a82a7047a 0x2cb439483cf113e)) (q (w 0x1c40c346218cee 0x144c5a1c5b30b6a 0x15e445288551713 0x1a5430d86630ada) (w 0x1c8c29e86b9116a 0x7cc38688a715c6 0x13d427688a90842 0x227443a889f0c42)))) (q (q (q (w 0xf1c1ea82a7079e 0x19dc2608b2d0e52 0x229c38488ae8c43 0x2e6e5728898965b) (w 0x1c925cecb710bbd 0x13cc2104ba78cd2 0x2f0e0bd85b4975f 0x142a5e4c2871131)) (q (w 0x3c41a186f50a06 0x193424f80550d66 0x17b462b80549797 0x9f42348642979b) (w 0x117450046ef8dde 0x343bc4bd188d2 0x2f4e12a8253061e 0x1adc3648c171466))) (q (q (w 0x1ea25ecc5ed0d62 0x286e07886ad1436 0x28cc5f4c2531131 0x286c35986c917d7) (w 0x19cc2f687d117b2 0x108423d8d330cde 0x286c3594bed89c2 0x2fb43094a1b8d62)) (q (w 0x34cc3378a1b0dd6 0x1384210803d08f6 0x10d4221843f0bda 0x18cc5f486129437) (w 0x2fa62f686c91466 0x121c69985ed0fb9 0xc0c62c8a328fbb 0x121c3ee87770646))))) (q (q (q (q (w 0x1acc05880f10f52 0x110c2f68a1b17d2 0x1ea423d8bf08fbb 0x1f74152828b1a66) (w 0x1ea23eec4350886 0x1f4424384210a32 0x110c2f687dd0cba 0x18cc30947dd886a)) (q (w 0x19cc5ec8a331437 0x10843e8847b1a66 0x1f7435886c70d92 0x1f7621a84430bda) (w 0x14845f4c6ff114d 0x2fb45f787a897db 0x128433788b718ea 0x17b420f847b1a66))) (q (q (w 0x2fbe147889897db 0x1ea42438bf18cba 0x184a5f9c5ed0a32 0x305c519862f17a6) (w 0x34cc32e8777054a 0x1bfc45b4bd38bda 0xa1c32188c897f7 0x2fec4534bfd847a)) (q (w 0x1ac451086cb1803 0x1f745f6842117e6 0x1f762f68443086a 0x227438685b5114d) (w 0x28ca5f6c0f101da 0x18bc3948699054e 0x8f41f4829297e7 0xc3c5f98643180f)))) (q (q (q (w 0x208c63a81810d9a 0x1944245841f093a 0x1ea421e844518c6 0x17b43ee807317da) (w 0x2f265e48a329047 0x1ac4367830f180e 0x208c23e84210a2a 0x17b45f687a9087a)) (q (w 0xe1c146482380e6 0x2429148239046 0x147c3d44bed8892 0x11f45f64bf3888a) (w 0x14843d44c078842 0x301c20d843d0f8a 0x208c35b8c4d17e6 0x1f742f6865100e6))) (q (q (w 0x148424487a89047 0x2faa3f5c7eb1813 0x1adc63a83290ce2 0x10f466b87eb0d62) (w 0x195c3ee841d0872 0x2fae2f688230fa2 0x318c11e8a130c85 0x30c43d484451716)) (q (w 0x145435886cf0d96 0x313432b87dd0912 0x208c3e88beb0842 0x34dc5fd4c0b8bda) (w 0x229c24580070892 0x1f445f584211816 0x208e3ee85ed1046 0x34dc35886cf17a5))))))) (q (q (q (q (q (q (w 0x17b420f8c4d0a22 0x17b44118bf097a7 0x2f4c6338c7497d7 0x34cc2f6844517e6) (w 0x19bc63a4bd39046 0x2fc62f6842117da 0xc145fdc7011139 0x34cc15288b71716)) (q (w 0x17b4626841f0cba 0x132426280569817 0x2a3c56b88150d0a 0x21542b9854f0f92) (w 0x9f427f853f02a6 0x1b2c45886430d62 0x138460587110cd2 0xac01a8bf10a52))) (q (q (w 0x229463184490c36 0x22ac4508beb17a6 0x228c21185ed0d3a 0x34cc32f88b50fba) (w 0x1b2c5c544c59046 0x107c28a86b10d9e 0x15a42b887a08993 0x2a3c6ad854f0f5e)) (q (w 0x133c34288011552 0x9ec27f80c91062 0x19bc458864318ea 0x12446a984a50942) (w 0x23e401584c90842 0x229463184490c36 0x108c32288ab1142 0x197c45a87dd1146)))) (q (q (q (w 0x208c32e8d33054a 0x112626285a30bda 0x11245a2806f17a5 0x17b4411865d098a) (w 0x1adc07685b88893 0x15cc50844c58a42 0x3940a988550993 0xc3435b84ff05da)) (q (w 0x954129889b0ef2 0xa943668a3304e2 0x1ae42f6865d1a66 0x9641f187788ad3) (w 0x21542b98a111136 0x13fc17680e502a6 0x1ae42b48c751486 0x2fac3d484c50302))) (q (q (w 0x10f42308cd7114a 0x112420e845d0872 0x11262f688b51046 0x19741528c031465) (w 0x117421e87eb1a66 0x1b1c3ee85ed0836 0x2b7a230c4490d92 0x318c3e88d330c66)) (q (w 0x2fcc2308421180e 0x1b2436387dd0bda 0xdc5ec44618892 0xa9451986330c26) (w 0x131622485ed1a66 0x1f44262847d17d1 0x112436486c70842 0x28fc5fd44c58bda))))) (q (q (q (q (w 0x118435b84c5087a 0x152230c8b70bda 0x17b4262c6b30606 0x1de42708c068ad3) (w 0xc3c1a183e90dea 0x17b435886b301e2 0xd0c18480548687 0x3c43d4843d0ad2)) (q (w 0x118435886b317e6 0xc2622487dd0bda 0x28cc3388a4f154d 0xc8c359830318b2) (w 0x1ac21a1c5ed0d8a 0x195c32e84891796 0x11241a183090516 0x96444c44618bda))) (q (q (w 0x1184363842119ae 0x3164519828b0fa2 0x11241a183090606 0xf9464244618bda) (w 0x1f44210845d0c62 0x1b1c364830f182e 0xc2400680070bda 0x15423084490686)) (q (w 0x118622485ed08c2 0x1f4421084390fd5 0xc2400387dd0cba 0x313435b84490686) (w 0xc245f785ed08c2 0x1082184c4490686 0x1dda1a1c66b0c5a 0x1b341a186430836)))) (q (q (q (w 0xc0c3598c4d0d92 0xa2c699825f1466 0x9d40038073051e 0xc2450085ed0c32) (w 0x1ea412d82928517 0x1ac435980f1060a 0x22dc380828c8607 0x186412083030d9a)) (q (w 0xa2e14583090bda 0x2f22146c6210d31 0x17b430c82750516 0x2dea145c3091402) (w 0x227444c825b1812 0x1b3435886b3060a 0x186413a86711466 0x195c32e83091402))) (q (q (w 0xc3a181c5ed0516 0x2264120825907ca 0x107436e86b304b3 0x280430c82750c86) (w 0x1f4433f82410612 0x17b414586570606 0x108412c8c4c860b 0x280433f83050c62)) (q (w 0x1f4432b83090c32 0x96618185ed0516 0x18b450983c51465 0x280430c827504b2) (w 0x9662f6828b0612 0xd0c51983071899 0x280430c82751426 0x17b414586570612)))))) (q (q (q (q (q (w 0x1b1c14e430384b2 0x18c42104305883a 0x28cc338830518ea 0x9d407883070d62) (w 0x195c1848a010c32 0x9642f6828b0fa2 0x19c436e42598606 0x1b3433f43059466)) (q (w 0x108431883050482 0xc0c12c86b3189a 0x9d414586570fa2 0x17b41848a010c32) (w 0xa2e24184ba84b3 0xc0e272809f0975 0xc1644e8701116d 0xc2649d857310b5))) (q (q (w 0xf16490857310b1 0x219a224c4650c85 0x269a230c56d0ae6 0x118623088710ade) (w 0xca435680f10629 0x107420f84fa862b 0x157422f844a8ad3 0x16e62b689528ae3)) (q (w 0x18c310c4a500fd 0x1b3e0d781b50e52 0x1ac4074834f1041 0x313426e85110abe) (w 0x96612c88b2869f 0x22a23d0c1d719b9 0x1f7651e883103f6 0x243a3f5c66f0e51)))) (q (q (q (w 0x202410c91d0996 0x12742a6408180ce 0x208e5ac85e68a9b 0x188a44cc0fb02ad) (w 0xf7c4754a118daa 0x1c9c2508b56947b 0x6c251fc4630e52 0xaa42f54a4382e2)) (q (w 0x2b7e1ee8a3c8bd7 0x274a3f3c09f0fcd 0x27457747dd8fba 0x239e00888e693a7) (w 0x1ed23bfc6a30efd 0x118c08e47b58afe 0x2bbe2b78bb2823b 0x31ea2a1c23f0a85))) (q (q (w 0x2409c4b578836 0x242a14137826e 0x10b60fc842c8273 0x8161028217026d) (w 0x150e4d481dd1125 0x2e2e62686dd0d65 0x61a5d9c02d1a05 0x31825e4c0070012)) (q (w 0x16da5e5ca010bda 0x18343b64bd38906 0x1334428460d806e 0xa9414b476d92f6) (w 0x26ea5ecc65100e6 0x190a5f4c97b084e 0x273a5f5c61319ae 0xa4a5f7c9bb0c3a))))) (q (q (q (q (w 0x2fc632b865500e6 0x1bca5f9cd610c49 0x1f4433f4bfb8666 0x18744e54c078cae) (w 0x18744e04c09936e 0x443ef49b39366 0x1862605c00b001e 0x121c3984a499492)) (q (w 0x19dc1464c0d800e 0x303e0738134851b 0x1b5e33b86d7011d 0x2c00780110461) (w 0x305e008822a9823 0x307642684cf12ed 0x24423b5c76b0f19 0x187437143c5878a))) (q (q (w 0x4fe054813e8f1b 0x30aa60fc51b0d61 0x56c39d4c218a36 0x5ec2db4c2382ba) (w 0x119423186f8984b 0x30b612a8a489853 0x350a618c4271145 0x120c6224c35884e)) (q (w 0x30ee17e833c986f 0xda61b4836d1821 0x2d1603780731689 0x1f8a5d1cba30e4d) (w 0x1f8e008800f0016 0x30f6008800b0459 0x44007800b1195 0x1bcc39086949197)))) (q (q (q (w 0x1be451f869a987f 0x310e17486391883 0x310233ac6750e51 0x1bca010c3df0042) (w 0x221a347c7250d1e 0x1a3c010472582be 0xb8c62183df073a 0xf7c65240218042)) (q (w 0x841e583cf073b 0x310636286f28d1f 0x30fa392c16d0e49 0x8434782e90c72) (w 0xdcc33b839c8043 0xe72174c02106f2 0xe76010837906e6 0x8434a86ed011d))) (q (q (w 0xba41ce83cf05c6 0x1c1c38189348043 0x464084886285c7 0x4400588d685d3) (w 0x5b443a439d801e 0x58443e416382c6 0x2274085892a8d1f 0x42c48846ed90b6)) (q (w 0x211261fc2e910b2 0x4a621c1df03c6 0x445124013801e 0x3116273869a944b) (w 0x2742623c51b0b69 0xcfa627c45b08c6 0x7841fd4c558232 0x2ec0294c5786b6)))))))) (q (q (q (q (q (q (w 0x15042cf405388ce 0x316621384b08177 0x348262fc79b1a41 0x35742ed4c6186ca) (w 0x31ce517881098cf 0x122432e4c778732 0x2f9e2bb8be698f7 0xa2a634c25b18d1)) (q (w 0x13544b58841013e 0x8c263ec4c10996 0x2104145809b012a 0x130426584d512d6) (w 0x320630f823098ff 0x2b9a642c5211645 0x126c3fc409b8136 0x3226241861e8ff3))) (q (q (w 0x12ea645c483185d 0x1cba646c095090a 0x18ac3794c9182d2 0x325e2cb86f4992b) (w 0x17b450dc2531435 0x329e27a8698994b 0x32a6335847b0cb1 0x1962655cc7d12f9)) (q (w 0x178a657c66b08fa 0x32e664e8cb59776 0x24aa65ec841110a 0x32f44bf4cc58e02) (w 0x7540f481e503b6 0x148a65ec1e110c6 0xd02664c6b7189a 0x135c5ab4ccd848a)))) (q (q (q (w 0x1e7e20f879e99ab 0x30fc1ad8b1d18ad 0x1cba58ec91110c6 0xa0c1624cd9822a) (w 0x1df2141c083048a 0x261a66dc3d307aa 0x2a641688c410c72 0x250c1fd83fd06aa)) (q (w 0x337e3178abc99bb 0x173a670c6770e51 0x14c42bb849b0e1a 0x262c2ed8b790d12) (w 0x310456b8a6709aa 0x9dc3cb8799130e 0x336c1fe82db04f6 0x26344c089590752))) (q (q (w 0x1df2671c2c7031e 0xb5c16d81318262 0x2b5c597868899cf 0x1b143934ceb8f2e) (w 0x33ac1ff8a9919db 0x338c673898709aa 0x33144c6892b058e 0x1ae457b4cef9286)) (q (w 0x1a544c58a9915ef 0x261267aca230e46 0x1ca43348cf78e16 0x340e632896a99ff) (w 0x3dc30b80350275 0x15944c1815502ae 0x34163718a7f0c3a 0x13542678a7b12fd))))) (q (q (q (q (w 0x1a2432f872294f7 0x2b5c68286b914f6 0x33743ca879713ee 0x3104420898b1532) (w 0xb641378279130e 0x336c16d827b04ee 0x9e616389430752 0x33766628ce71319)) (q (w 0x210456b8a7b0d11 0x1df41ff82d90f2e 0x1b3432f82a91532 0xb1c39387290d8a) (w 0x337453dc9871286 0x3376662898d04f2 0x1a1430e82691305 0x2b5c4c2897d18fa))) (q (q (w 0xfec3cb870b0e1a 0x9a64a1898b1532 0x1c2c4c2866f1969 0x94c2f68cd699cf) (w 0x32ac3424d059306 0x1b8c40d8ad70e1a 0x19bc2108d050c3a 0x33da40dc97f0cbe)) (q (w 0x319c4c14cab9662 0x2b5c5338aa718fa 0x1e5c3cc898512fa 0x1c2c38685770aea) (w 0xf5c53f83fb0542 0x1b34390898b1532 0x26044ac86b90d8a 0x22141d78cc5131a)))) (q (q (q (w 0x26064bf89431256 0x261440d86710ef9 0x1b344c58a990e16 0x1ca435c86c50d96) (w 0x338c4204c678e4e 0x25fc4c68cdb05b2 0x207c1c588e298fb 0x1ae4362898b15f2)) (q (w 0x238e4bf88631222 0x338e3ae838f037d 0x2db63b0838b16d9 0x341e1c68d05837e) (w 0x82c4bf8cef1081 0x33da66eccdd041e 0x16dc4be4cef8c9a 0x532685c15902da))) (q (q (w 0x6840d2805104e2 0x16dc28a8421058a 0x26144be866f0c9e 0x414041870b0e1a) (w 0x33bc68581bf0382 0xea41fd87910eba 0x1ad4359872319b6 0x184c2f68cf69a17)) (q (w 0x186c30e898304a6 0x27dc67a86e3130e 0x1c844c583fb0f2a 0x250c68586b90d8a) (w 0x260e66d83a9114a 0x18cc609866f0bdd 0x2a8c62086f51446 0x260c1aa8a990d8a)))))) (q (q (q (w 0x33fc4c3498399b6 0x206c3be4c6798ce 0x261433481c7130e 0x83c673481b8e16) (w 0x1b344c58a991036 0x1ca435c86c50d96 0x24ac66e89830e4e 0x4c240dccc5131a)) (q (w 0x338c19e413199b6 0x1acc67787229307 0x33760c585de99b7 0x315c3c88ce31639) (w 0x218c1ad8c3f1a0e 0x206c49588a51222 0x31fc344481b9286 0x25f45988521130e))) (q (w 0x2b5c385870d130a 0x2c943cb86b50cbe 0xf5c1fe86cd1a72 0x33144c6897f18ce) (w 0x24ac4428943075e 0x163b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,54408008319304680359378960),(12,174),(15,1139547609419415733),(16,139104932995265),(30,1085496717980852429),(33,12618090910408166268950),(39,954875282531164297),(41,941344690694856838),(42,9187577560622870315190),(43,511805285337479959051515661745160391819330),(48,1589832797848731696),(50,1094505017351143598),(53,936862535503929483),(64,918845935957803149),(67,13577348635934461657136),(71,1139544862318100653),(77,1040445877024596103),(80,9335174030109963845837),(85,851278747542053002),(88,1121530463808970968),(93,9150688561780017922200),(107,1139543212648112304),(111,534854176828936409132123234440),(124,34156139369260888915304480),(134,936862535436583047),(141,309521584070535900715876286496),(142,9335137988668561154249),(148,1089991520709935306),(150,16926990841650492131713038),(152,76473524172110007675101270),(155,963870386419859607),(156,55616823422433217888854151),(159,1040445326933483655),(177,711654509138894875),(192,9003105606939157643476),(196,981886983952629915),(197,123709286916303),(227,139103992914077),(229,15101239470),(232,1139544312226742453),(233,36574175493945280184918033),(258,7896075758342134489233),(259,195614173317910347790000766993),(274,1342130966025822218),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(289,194621209395299),(293,9335137998015349522633),(294,1324114368224616454),(300,1058472916629209118),(303,8523413684433464967302),(304,1035927981128999046),(307,7302553858654636807934968194465862),(308,1520418181214452780597677790653565404555406927939594838048),(316,189339275035853908007777931088567459326510371141500960),(321,792729744570638351),(322,2271889873848535090615370251567138),(324,599228571062208005620395843730),(325,1058466322915647630),(326,9335137965575863779358),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(334,74962367014719950362837190),(341,61661120465599488792330378),(369,15704998003),(372,963853886832238615),(374,116009685147786),(375,133605763907758),(381,16616688732438838669006218255830958086),(384,11289920815357093109778),(385,1013423729169260689),(386,138550948642846),(388,9150422813659485626426),(391,837769598330101906),(392,1089973376620331187),(393,1103514961828012178),(394,134704335896755),(395,1089973376620322962),(399,9187564043225576104141),(401,9335174031210683580598),(412,1058460275534053515),(417,8892398125847945208020),(419,837771247530205330),(420,133605360902291),(422,1090000317138518221),(423,1094498968695120058),(436,1121521114201645228),(449,1116998273120780440),(450,8634058125027579117706),(460,13724936101522781667380),(461,9335137998014275797193),(462,1008905284121591904),(465,128655075008566),(466,1121528814205984976),(473,7084252354570109820987),(480,851266649557827642),(482,9150548930945954291766),(505,113643491678315715876069425),(512,9150404751430072582169),(513,70730683825120790760251596),(524,1094503917571096746),(532,102266796220470),(533,1121529913046376658),(534,4464548965583463874585),(535,123615100291544634567647238),(536,12027736550504451858438),(544,968388282986668167),(548,1117024664621293736),(549,8486475169637500305608),(550,1058459725644292241),(560,1117015863091470423),(568,132506252378272),(570,130306356682952),(571,12175328519691929477130),(610,9187577560622870315189),(612,4464634531228745654297),(621,819754099772031030),(622,133605831155925),(623,12215115830),(624,1094503917571219669),(629,123709286916241),(631,9335169527061300281544),(641,136903762043084),(643,932356186829086859),(644,53199119357155448965939336),(645,981904030141407378),(646,12470512453668838203410),(649,118211795427475),(673,9298167905236373741599),(678,129206643695786),(692,1080981022584717456),(696,8597218685024632193230),(702,1085497266528444587),(708,12654903332112488210463),(723,29319845686869884500394006),(732,9150449805020680085568),(733,12214255646),(742,12987070831177165439005),(743,2515266406971510306941989988876316),(745,124807925784691),(746,9335174031211086119112),(757,130307833077937),(759,15705358563),(760,16242229475),(761,16242262243),(762,4316799350066922192914),(769,86441553801713007995387935),(774,128106460790951),(778,8560329705973257461929),(783,14698496147),(784,1067447679351627914),(785,139104596959389),(786,13282196222757367775272),(787,100059853537310),(788,26599578080260235488075790),(794,454634856505781752285016908601761049657410),(800,9150670557827942711496),(803,7785246661367808811148),(804,1044962122311327951),(805,1044962122311000233),(813,9150666051479267909830),(816,34155733468823776722681870),(817,36574286156395326617550880),(818,1139543212648243404),(819,1139547061408899277),(826,139104395829436),(830,1121523865060974745),(835,13577348635934797389872),(839,6862891406993494630427),(847,1040450275608019079),(848,70124486732194071539032209),(850,7626953570371634206016490371997718),(862,13872496542212319518776),(865,66196326350660617758793871),(871,76471494841104117466824848),(875,76473708765689468830515373),(877,13577312602188029493265),(886,7896044219949998620695),(887,131957033476281),(903,15053101673180065120314),(905,1121523315305160857),(908,123708950970513),(911,1058466323519676623),(914,981870484633411611),(919,14351864145614343323654),(920,8486466158039661658246),(921,846764701413171340),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,3449143),(928,3023169),(929,3514655),(930,3547423),(931,3350793),(932,851275998628765834),(933,3547409),(935,3318037),(937,3449113),(938,3514649),(939,3547417),(941,3416349),(942,3383583),(946,132506252402848),(947,16979992749),(948,14499591230488700059682),(949,11695686131284848214050),(950,9298086833846011830353),(951,3187015),(952,120406859243667),(953,15532703509397612847192),(955,76171292834334579537576138),(956,8670987639222433071242),(958,963869287847886934),(959,1819518576525467666),(960,3383607),(961,1139543212648243401),(964,3547447),(965,3383611),(966,13872496542763753201720),(967,80273610948675),(973,3547457),(974,3252579),(975,1089991520709894349),(976,10551785325185745502233),(977,879038377109672928293121785926),(978,14942313105852063088706),(979,15052993570294320398402),(980,711649014735487006),(981,12617969311018801094687),(982,3187019),(984,1089951383434608754),(986,9335146994218279608473),(988,73450914551754191149842636),(989,3514703),(991,3187027),(992,851282596369686674),(994,8707921672962785788108),(995,972895730972352647),(997,2515308503280075497729613917339700),(999,3416411),(1000,129207784546474),(1001,702641815480746012),(1003,134704336044232),(1005,1139543210836074669),(1006,1008911880251637793),(1007,1116972981198831736),(1009,1053941280395296874),(1010,1090000867430719627),(1011,113809252556943),(1013,139103993176252),(1014,972895730300936330),(1015,3481959),(1019,9335169526511208620205),(1020,2515288693821595332952751874785324),(1021,133604757094517),(1022,36574286156377732552261664),(1023,3579064710499651502097),(1026,9150666051479267770566),(1027,139104530301141),(1030,9335137998015416770772),(1031,8265082710607321956496),(1033,3579060201952221806617),(1035,98416425255046),(1036,1544791853705740358),(1037,330790021390722645594427799695350716612640),(1040,8855364996965891448886),(1041,1013428127618662560),(1042,8966135548799832473746),(1043,1040449725315334286),(1044,299616552525258930575983132742),(1045,1094498968963571890),(1049,73450582456316567458594962),(1050,11806208973588706598929),(1083,1589806406348177440),(1084,1040450824424702118),(1099,1040455773166624934),(1100,65288783476248604570755208),(1116,1040449725651321031),(1117,11437499272096421175334),(1119,819735405792378934),(1121,837749804301860922),(1123,864771402066083904),(1124,8560329705972183711912),(1125,927840490828922958),(1127,14315123807345938333762),(1129,981864992377716826),(1131,1008886590141939808),(1134,1058460275534569670),(1137,2821377784713550508709848629366169302653665302),(1139,98968060395688),(1140,1135006073687965820),(1142,977399330801049742),(1145,1044962121573064870),(1147,8486470663288824971407),(1148,127008760782983),(1149,120410080534685),(1150,1657439569421631536),(1151,1094495119666118810),(1152,1121528813870399654),(1154,138554572750960),(1155,139104597401805),(1216,22381953667099633910444371811258645892706557673504),(1217,1022632166377712273343293677590),(1241,9150639029324163661929),(1256,1094495120471548102),(1257,932325396946477086),(1258,36574286124867380446691360),(1259,864786795631353905),(1260,12322934001327489499206),(1261,119311240405195),(1262,113813011112078),(1263,132505379938511),(1264,3383655),(1265,2629919),(1266,1445673074652561430),(1267,9150621011627119288416),(1268,9150593972441799458873),(1269,10551947470165694996502),(1270,6420237140058287759494),(1271,138552290164795),(1272,932357836364963985),(1273,34155069304946488477171729),(1274,1292568830941724704),(1275,3449209),(1276,3088705),(1277,1139544861915447469),(1278,3088753),(1279,4178636939804741314811721683304474),(1280,1094503917638443206),(1281,119311441690777),(1282,138551350526011),(1283,138548129259536),(1284,299615645461932312132019552281),(1285,36574286124865180886564896),(1286,12986944725439260139551),(1287,13872496542763753201752),(1288,139102516584605),(1289,1085496717980573866),(1290,187),(1291,11807055682205630529568),(1292,12322934001327489499150),(1293,1121523315976298665),(1294,8855148803293056737310),(1295,3088695),(1296,129207314825423),(1297,139104933011692),(1298,1089970077414260850),(1299,977397681265098894),(1300,3023183),(1301,116562259992721),(1302,9039999100585275711690),(1303,123616834470152191827386402),(1304,837768498281513018),(1305,810742502202261534),(1306,12987016787981636935697),(1307,968386083359498375),(1308,14631256171),(1309,10551947470165694996494),(1310,12953501750),(1311,139102785249468),(1312,11437526296992653131814),(1313,8080520668986331078796),(1314,864790096045736000),(1315,10551929453568162258958),(1316,8523413693231168536710),(1317,10551974489564368805902),(1318,837771247731761298),(1319,139104596893867),(1320,1139543212648366288),(1321,1094503917571063974),(1322,123709756276890),(1323,1121523864993988761),(1324,1139547611231568050),(1325,1139543212648317130),(1326,19647258394216945615552526),(1327,1121530463808848073),(1328,1581086),(1329,7969714099905478328377),(1330,55314591967526261657600136),(1331,3514721),(1332,2892097),(1333,3481935),(1334,8486466149785069477952),(1335,138553096355898),(1336,707150362641645626),(1337,1134987379708313724),(1338,1040449725382910154),(1339,123708950970521),(1340,120410416455834),(1341,23112704507543156852483798800083904464453328617504),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1344,2629943),(1345,86441553801710807428620317),(1346,1292563883072208918),(1347,8302021240798932779168),(1348,3449175),(1349,2810143),(1350,26599578080260235488083990),(1351,3383639),(1352,3088727),(1353,1292563883072307222),(1354,7896026205551691227270),(1355,2810191),(1356,9150548936445525671993),(1357,9150593984536427307062),(1358,1094503917638443174),(1359,1139547611231617208),(1360,1139539913509036205),(1361,1139547611231699122),(1362,1080977166776803345),(1363,1094504467595583658),(1364,3383631),(1365,2892111),(1366,968388282987126926),(1367,1139547611231748312),(1368,2744607),(1369,9150566928848098377817),(1370,1085495068646342832),(1371,1085494517078286505),(1372,2941271),(1373,9335174031209609765079),(1374,1139543212648366256),(1375,15705260218),(1376,8301958174457740894356),(1377,120410617798795),(1378,1044962120432017583),(1379,1134992872366907451),(1380,8929061886975671803965),(1381,1103511116020621519),(1382,19647110820264355939139598),(1383,73450730012249808406995078),(1384,1139547611231781052),(1385,9150670557827942449320),(1386,132505715417264),(1387,3481969),(1388,7600878270131204579382),(1389,1067481219825541326),(1390,72846304000435343800713352),(1391,1581110),(1392,139103993151661),(1393,1139547610761756872),(1394,8892141388779454971934),(1395,1040445877024571527),(1396,1085496717980590253),(1397,1116998273120780461),(1398,65289669010057027776749704),(1399,3579060207452397232153),(1400,12987016787981905813536),(1401,2028448957264014187361744988487686),(1402,2028404384168011861222355525255174),(1403,1693488165703065656),(1404,13872496542762679066649),(1405,936862532081139847),(1406,1116976274834137143),(1407,1094498969366208720),(1408,8892141388778314014750),(1409,129207784136843),(1410,1058466322848465038),(1411,72846488503903778604712080),(1412,129207784038539),(1413,13872496541113814548536),(1414,1139543212648317098),(1415,16979501165),(1416,34156139261156903524630560),(1417,26599578134329822517215302),(1418,1121528814004502732),(1419,1094498967956816050),(1420,139104597450987),(1421,7084261359569871495198),(1422,22199054091738934829211328360090125564505686933536),(1423,19647258430258388293386262),(1424,16980082805),(1425,120410617634963),(1426,16980476085),(1427,133605361361098),(1428,1103514963975757970),(1429,62870599741574576577020040),(1430,128657491476510),(1431,16980082797),(1432,139104396075189),(1433,132506252411087),(1434,1058466323049865370),(1435,1121528814205984944),(1436,136905573990505),(1437,2292179711696996176202508521848911),(1438,9150449786876590481433),(1439,12886204480),(1440,133051510644766),(1441,8080619762471717273746),(1442,1094495120404078731),(1443,3449191),(1444,1040449725315760270),(1445,114363102093451),(1446,118211594215559),(1447,972895731106144403),(1448,118211594494102),(1449,128108205899977),(1450,8855301946026721869968),(1451,8486488679886492393677),(1452,123709622509772),(1453,7084401006900703273116),(1454,968389382498336903),(1455,8302007728900538982550),(1456,136904298930380),(1457,864778549227216960),(1458,7084401006900636123292),(1459,13872496542762007986201),(1460,9187577558973267247304),(1461,1085491219147604166),(1462,10588705850325903794198),(1463,9335174029561348849864),(1464,132506252378321),(1465,136905573728361),(1466,15101141152),(1467,139104060383445),(1468,12987016787981636993041),(1469,119857371111454),(1470,1094495120471548054),(1471,129207314784410),(1472,133605361361050),(1473,1058466322915647686),(1474,1121530462063894697),(1475,136905573990569),(1476,542282724829059680311159521433),(1477,9298276039463032750258),(1478,1080982122229792827),(1479,26599578134303431016529942),(1480,846849518089030855946956030024),(1481,1292586425544015904),(1482,29319845722898681519357974),(1483,133605361377482),(1484,10551929440923711389721),(1485,1085466478122352670),(1486,132506252411092),(1487,127007620407462),(1488,1099011915513651410),(1489,16980541613),(1490,1053962723422486732),(1491,1139544862318485692),(1492,8892389116998885998797),(1493,594279228904270660270693089437),(1494,8855450584058294812829),(1495,1085484072456257681),(1496,71032730754029767500349595),(1497,118211594018951),(1498,1121528813870252208),(1499,1544788004408262688),(1500,29319698144468883111936022),(1501,123709622419609),(1502,7626978365443625745080110658355225),(1503,29319698112917294823981078),(1504,29319698112917294823981070),(1505,120410617634973),(1506,10551803340134145040406),(1507,76473708761179823231574216),(1508,837756402579759239),(1509,73450914556265487358607560),(1510,9187577560622870356153),(1511,1139539913509396685),(1512,1094503917571219657),(1513,129207314800794),(1514,29319698112943136233275424),(1515,16926990841650492131721238),(1516,130305752514731),(1517,106691061284777037918363670),(1518,1544752266454679566),(1519,36573216146123571549315086),(1520,13577312604388730871887),(1521,26599578080272879938953242),(1522,11806479192865622130720),(1523,12987052816778052313120),(1524,9298194954321929101383),(1525,9150666051479267508390),(1526,65894353330339971014918343),(1527,9298276032309361516649),(1528,8707921672960638042284),(1529,2434149150677748454006948261855266),(1530,132506990280809),(1531,13208413754460270772294),(1532,10551929453568162258970),(1533,1121523863249158325),(1534,5030631863957386563715866889134251),(1535,15101263953),(1536,138553096126494),(1537,1121523315976634537),(1538,123708951240857),(1539,9298240006267967209642),(1540,9150675058121249792105),(1541,1116991675178483832),(1542,8671005660219421343883),(1543,6715326496793754263686),(1544,124806650757288),(1545,136903761952921),(1546,3514711),(1547,6641602578041531351174),(1548,1013428677374058641),(1549,100949475365906288218857546),(1550,8929151952371149840465),(1551,1099011914909573335),(1552,1094495120471548039),(1553,123615100178952994481725446),(1554,120410080764061),(1555,86446276168209071780134943),(1556,136903225057464),(1557,118761685926023),(1558,69823804974949733793865862),(1559,114363102478471),(1560,7600770183740147687454),(1561,11437373169657520209951),(1562,3813882065134531181969828853543102339344777250),(1563,71032878391039350506381512),(1564,1040450275608510671),(1565,11437499272096421175318),(1566,810742502403670154),(1567,963870386016215063),(1568,1139547611231748280),(1569,1008885483583037465),(1570,1085495067438088337),(1571,133605361377434),(1572,1121523865061089449),(1573,129207314825421),(1574,133605831123122),(1575,1094495120404390089),(1576,62870046267194771252543623),(1577,136904298914000),(1578,11437373169657520111647),(1579,11806208974138932191257),(1580,12322888959833724805134),(1581,1121529913046130869),(1582,65894353303314524758671559),(1583,15975317252734481530905),(1584,11806461196059701379097),(1585,8560329705974331457736),(1586,10551893412126692425745),(1587,42041764546893474052092164380799189051),(1588,1040455772629491847),(1589,1139539912569716924),(1590,1121529911972389045),(1591,120410617389203),(1592,11806479192865622065184),(1593,112736502093620529255030818),(1594,9298276039463033012434),(1595,20605407258874308076646580062158987298),(1596,11326598117525976858630),(1597,1058470171944239243),(1598,2709845470182914573505112924130889802925432864),(1600,1022437525493465222),(1601,24181431311140196295327758),(1602,133605361148051),(1603,23879015370781403396653070),(1604,129207314800787),(1605,1058466322915647623),(1606,986402681496150155),(1607,8634058125577939419334),(1608,963137300016918435382201303046),(1609,1139544862251368652),(1610,1121530463808970936),(1611,1121530462734844057),(1612,1914091971287842864),(1613,123709018054801),(1614,123708816728209),(1615,1445722007819452472),(1616,596758433233301074223644999712),(1617,1094498968963268755),(1618,9187573052624927580329),(1619,1085497267669303441),(1620,1085496716705767594),(1621,9335137986467120988219),(1622,34155069322960886986653713),(1623,1085496717511073962),(1624,14698102867),(1625,14697521179),(1626,123708749643929),(1627,6775144348107096136484854834585618),(1628,1013397887625928849),(1629,26599578134303431016529945),(1630,963817603619627039),(1631,1292568831210225696),(1632,34156139369251542462447686),(1633,139102516830396),(1634,117660227444822),(1635,139104597008541),(1636,8966135553199758000274),(1637,118761685827607),(1638,1396207697397170198),(1639,76473450479738995181469900),(1640,931027632942772622292937015328),(1641,103674723629439686550159392),(1642,8486515704233438339277),(1643,127008761258150),(1644,963137299869344482792256454666),(1645,626471413319480413234089607227),(1646,123709555376335),(1647,9335137998015349260457),(1648,139104395690157),(1649,15237276345301798739990),(1650,10551929440373620023313),(1651,626469297035213277338312294459),(1652,1058466322848006215),(1653,11843949209388933840944),(1654,139104933011644),(1656,14698561563),(1657,14697455643),(1658,62478847853232475480249864172999147606),(1659,128657222451259),(1660,14698561611),(1661,14697521227),(1662,34155991687204313848217632),(1663,9335137986467590750267),(1664,1139547061408858324),(1665,708166387603032785433701597201),(1666,151046518514938761147261861910),(1668,1067481768171782315),(1670,130306826453197),(1671,827042477460455760500823244872),(1678,1139547061408858329),(1681,1085494518957547718),(1683,1040450275608436886),(1685,132506990485703),(1686,132506990485680),(1688,76171477315286115515269330),(1689,1094504467595583690),(1691,1139544311555875029),(1692,1139544311555596466),(1693,1139544311555612853),(1695,8296332496021207130562548075782162),(1696,846853145309220565352855535686),(1699,1067481768373346442),(1702,129207314391179),(1705,1085496717980950733),(1707,968389381894381703),(1708,1040449725516685447),(1709,827043686533867342118183862342),(1710,4103505916690493054526937070523963172245274690),(1715,76171477315286115515252910),(1717,851282595832750218),(1718,8966104026352293486731),(1722,1058470171944501387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ac179821919cd 0x24ac1eb823f164a 0x2b5c47e42f38ece 0x15943cb89870bbe) (w 0x1df453f83f705b6 0x1b14366898b1532 0x1ca4393865f0d72 0xb1c3b38b1d05e6)) (q (w 0x22141d78cc5131a 0xbce4a1892b1036 0x25aa1fbcb1919ed 0x304c07c849f13e2) (w 0x1bd4420861b0aca 0x261c13482d11882 0xf5c58e832b07ee 0x25fc391865f055a))) (q (q (w 0x22144a183af18ce 0x9a64958cc5131a 0x261c1fd89f919e9 0x1b144c087211532) (w 0x250c1d78c6704d2 0x24ac662898d110a 0xb145e4826084d3 0x25f42f6864f0b6e)) (q (w 0x1c2c3868083130a 0x2294442815f0382 0x1e4466d875d1256 0x22141d78a9907f6) (w 0x8fc35989431256 0x206c39182ad07ae 0x325c662898d0e4e 0x1c8c15683d70656)))) (q (q (q (w 0x9a4662898d0e4e 0x21021fbc81b05e6 0x1d7410c818b1a06 0x15943c885e30bbe) (w 0x262c54c8a7f07f6 0xfdc35c86c50d96 0x33144c682f304d2 0x22140af8943075e)) (q (w 0x9a649588a51036 0xbce2f18a3f0bc9 0xfde0af875d0f41 0xebc1fb879118ad) (w 0x250c452888510c6 0x2444495881b04d2 0xfde383898884d3 0x9a41fb47679256))) (q (q (w 0x31f4633477d9256 0x29ea420c943131a 0x2104107827919fe 0x3ca13cc98d07ee) (w 0xa640cd81990a6e 0x1d343bd82250466 0x45402d872f0e72 0x1c2c5e281c10222)) (q (w 0x9e4442815f0722 0x1e4c3ae878b0eb6 0x23344ac83fd0f22 0x4f445289431222) (w 0xca4393405b858e 0xbd402d40f3864a 0x8fc1a4830e80b7 0x26144be81c70262))))) (q (q (q (q (w 0x2634495870b0e1a 0x4c63be8767198a 0x70452082830721 0x1e443ae87810f16) (w 0x24444c58a9907f6 0x2d9209ec15f1286 0x1b145118727055a 0x4c444283f7027a)) (q (w 0x16c17a88a5131a 0x16e4958cc50efa 0x6cc396820b0c41 0x38c1208329035e) (w 0xc5c188800d01da 0x4f615786208263 0x38c0d781b30416 0xc54412800d01da))) (q (q (w 0x4c439387290d56 0x16c1d483af110a 0x33144c6892b0efa 0x9a44c4405b9286) (w 0x244449582f505fa 0x229461f8b1e8263 0x666488886306b6 0x6cc47182130279)) (q (w 0x3407680e3035e 0x1ca43558315104a 0x30fc4c6881b0e4e 0x2444431835b114a) (w 0x6641d788850752 0x3314098805b1286 0x96c162405b9256 0x24ac02d83f68263)))) (q (q (q (w 0x16e4a188a5197a 0x13aa09ec6b91631 0x6662f185e50b1e 0x16a0cdcb3107ad) (w 0x324202dc3df07da 0x44466c423382ca 0x16e02d88f484d3 0x1c9a13cc5ed0645)) (q (w 0x19a434c42838d96 0xc4627a85e48533 0x1cd218bcc3f1149 0x138c34d462184d2) (w 0x1ac4290830e8e9b 0x23d41f4805a8eb7 0xa7c15486588efb 0x1a6c33c8b148f27))) (q (q (w 0x13b45d746798d32 0x2b8a33cc67909db 0x17b469d481b9aa6 0x181612286049083) (w 0x1b8c37385330731 0x18c42cc86f88733 0x18ec210486386de 0x22161858ca28c77)) (q (w 0x1a1a466cc290bbd 0x178a1f9c61d07e6 0x8640cc48e396c2 0xd9e1b388988333) (w 0x23d645283ed11e9 0x2662488c35d10f5 0x31e4180496b8df6 0xfec38e86e48603)))))) (q (q (q (q (q (w 0x1d640b7471d902a 0x104c2aa416f800a 0x3641804759881e 0xb341ff40d9844e) (w 0x4645498bf88603 0xefe3b583be92ff 0x19622d2c5a5171d 0x1bfc4b5476b8ce6)) (q (w 0x1bf437d89be92d7 0x22c046816e9303 0x262e54787aa930b 0x15635686af00a9) (w 0x10942b584c71771 0x20fc265884a884b 0x1c144e644c7954a 0x2e52357c96b133a))) (q (q (w 0x18cc30b483f82c2 0x29ee37e892292d7 0x2a4e1ad810f163d 0x216254cc2eb0d35) (w 0x2172200cafd0802 0x2152552cafd167a 0x2bf62a48c3f021e 0x2e4a58ac00f1879)) (q (w 0x54a541ca830b86 0x1c244df4b1d86fa 0xbac4734b3d8e0a 0x170c41f4b6585ca) (w 0x213c1ae88368b87 0xa563288294907f 0x351a5c9cc990ec5 0x19625cac0730ca2)))) (q (q (q (w 0x1845784baf8912 0x171c3d340618996 0x3742fa45c78b96 0x17d6380899c81bb) (w 0x17ee2fd85f70dc1 0x1be261ec26f0d29 0x4644894c678c56 0x16ac2d2497d92fa)) (q (w 0x1c6c38a8a7e8b4b 0x2f6c2d285d88e2b 0x265438189988b4b 0x1e40d8471b967a) (w 0x2c0088012932b 0x2cf619488e68027 0x6b25edc16d1211 0x1c1c4bb41ad80f6))) (q (q (w 0x26561ea899498f3 0x31f607d83d3035d 0x1a6a2fac70d0be9 0x10446434c7f8c5e) (w 0x15942a34c91881e 0x7cc0fd882e9933 0xdd436486f49947 0x2aa45478c349957)) (q (w 0xd742b686e6998b 0x336e213860699b3 0x339e4e486ff132d 0x25e2488c9111121) (w 0x28c2677c90f06ba 0x55267ac3d507a6 0x1b243794cff8702 0x341e0ee887e9a07))))) (q (q (q (q (w 0x2c52685c7071249 0x1f8a688c27b053e 0x26fa3f1ca310e16 0x26fe17189390e16) (w 0x270a689c3cf0dad 0x4466447038e06 0x1c2c4b94d1591ce 0x1e3449d49739252)) (q (w 0x1f8a68bc933126e 0x27021e5c3cf0796 0x22724e0c93b0e16 0x24d268cc8af0e16) (w 0x1bf449e49358e02 0x150c45b46fd8e16 0x2424385891a8a87 0x17d62fa8a6e9a37))) (q (q (w 0x23a2537cb7b1139 0x2732474ca310e02 0x347e3838b7b8e02 0x347c49e86fb1271) (w 0x2a0e0ee8a829a43 0x1c16382870d1271 0x34960f481e310b9 0x1c1449687071331)) (q (w 0x7a40fc88549a53 0x2194386885a9a5f 0x244c38689089a6b 0x42c2b785a49a77) (w 0x3c00588d28b4b 0x109c4da4d3d8022 0x35162bc893a9a87 0x34ca6a3c4230c2d)))) (q (q (q (w 0x216a6a4c419054a 0x7dc42a4d459a8a 0x78c41641f783ce 0x10320fbc1f71062) (w 0x24d26a5c21105c2 0x120c3bc49358dfa 0x35464738aa29a9f 0x2a7c26e863d0b39)) (q (w 0x1c2c49b4d559882 0x9046894d5f937a 0x35863348bf09a27 0x358e0218a8b13d5) (w 0x1c0e4c087031399 0x260637e89351385 0x158a1e6c3cd1a95 0x107c2d0460f8c1e))) (q (q (w 0x270e21f85608b43 0x305a67bccf71255 0x27ea60bc00f0016 0x1c344b649fb879e) (w 0x2e3449b4d4b9252 0x1a6424f8c8e971b 0x24b26b2c43f14ea 0x8b432e4d6982c2)) (q (w 0x130425e84c69adf 0x35c60bf8c46898f 0x24d2029c02500a5 0xcdc57e49358e22) (w 0x33d61e48cf495fb 0x344a1e1c3c30795 0x17dc5f943cb8042 0x1b5e12086d697e7))))))) (q (q (q (q (q (q (w 0x32e22fcc5f90ff1 0x89c17d47f98416 0x15e2fd805685f7 0x19e265cc6cb1925) (w 0x7742e1467985ca 0x344e1ea8ce08b87 0x2c526b9c4cd095d 0x30c44564d77854a)) (q (w 0x24cc21389289863 0x213438388389af3 0x21bc383885a9af7 0x21ac385885a9afb) (w 0x20e4386884290d7 0x22dc0eb88929aff 0x22c40eb888c9b03 0x178c2c784709b07))) (q (q (w 0x361e68e85e29b0b 0x31626c4c6111265 0x1d644ac4d8b899e 0x1a1c4fe8a0e9b1b) (w 0x24ac2b6892e941f 0x364604486289b1f 0x30323b9c56d0ee5 0x15b44c64c0d8146)) (q (w 0x360c436498d9352 0x196415a84ba9b07 0x312c5ac844a856b 0x57c4f9444b8a36) (w 0x24cc38689929b27 0x2d065a0889c9b2b 0x365e51887071449 0x26926ccc7071265)))) (q (q (q (w 0x24da6cdc92f0e0e 0x367e4e28d9d8e0e 0x272c6d0c7071275 0x15b41fb8d8e9b47) (w 0x24ea1fbcd9b1b46 0x1c2c4d04da59b1e 0x2fda6d4c92f1b4f 0x1f9c25e4dab8846)) (q (w 0x301e1168c068fcf 0x34be6928d2f113d 0x6ae06681ab0191 0x36b649281f910b5) (w 0xce26d7c7091289 0x31e44944095812a 0x230c38688d28673 0x36c6105814c98f3))) (q (q (w 0x31ea683cd07113d 0x144435a4c7b851e 0x249438689449b67 0x36de1f480189b6b) (w 0x36e60f981e910e9 0x7a44514d079a0e 0x7a44564dbb9282 0x7a43d44dbd9296)) (q (w 0x7a46da4dbf918e 0x24dc38689969b83 0x1ae039806a9b87 0xc026e2c04b0191) (w 0x2f1c210430186c6 0x2f1e04180c686c7 0x358458682a10dad 0x8bc5868b8a9b8f))))) (q (q (q (q (w 0x3726118822d0476 0x12e420d849f0c81 0xa846b04dcb991e 0x37144374dcd961a) (w 0x29b44a04dc5909a 0x12e64ef84b894db 0x2fa65f487011af1 0x1cc26bcc3ed0031)) (q (w 0x1ada6e7c07100d2 0x29ba6e8c0ed01de 0x14ec2104dc19b82 0x21fc0f8883a9ba7) (w 0x139c64641f19946 0x2e8c1eb8726991b 0x1a1e59786869947 0x2182597c1a10e4d))) (q (q (w 0x1b2c6d94dd583c2 0xc2c28f86b69b67 0x375e23f85b28617 0x376623f81850b6d) (w 0x2d2e2428b4b0b6d 0x2e92591c51d1645 0x12242d94dd79bae 0x143c0c54ddb974a)) (q (w 0x377e1ef80189bbb 0x34726f0c47916b1 0x2bf418b4de3893e 0x2d6428d8c4a862f) (w 0x2e9257ec57b09de 0x301a6f2c41f0a2a 0x2742603c2310472 0x16142f148b99172)))) (q (q (q (w 0x80e10185e29bcf 0x4021fcc74107f1 0xa44116474181ca 0x37ae2218b049bd3) (w 0x37b642d81eb10f9 0x15826f7caa51215 0x20ba6f8c031005a 0x81a417c1e503b6)) (q (w 0x20e4168810906b6 0x83c109892510b6 0x22a2103c1d5042a 0x7de0fb88671886) (w 0x2532621cdbb12dd 0x25124d0c9a103d2 0x22ba453c8a703d2 0x75c44f48af9342))) (q (q (w 0x214a6ddc87f10ba 0x377c4aa485383c2 0x315c08489e49be7 0x37d636480b093cb) (w 0xd1a453c8a7131d 0x37c462840e981d2 0x214e0ed8852868f 0x31464b684cb132d)) (q (w 0x28da6fbc4f11831 0x76c4544a378876 0x37e668389471112 0x53a542ca85037d) (w 0xe6208fc0f7023e 0x132c45848119022 0xd8439a4dfb9146 0x37f66db8a4c86c3)))))) (q (q (q (q (q (w 0x37fe1d78cbf1789 0x2262700c70d131d 0xffa701c30f149a 0x7ac43a4e058802) (w 0x214e6dd885310aa 0x2da2177c2b305dd 0xbac5184a2d945a 0x94c4b542e585ca)) (q (w 0x111412d861892d7 0x641f285f49b77 0x91c39e88109c0f 0x2a141dc83b513ee) (w 0xc841df473d8ec2 0xb4456643219a2e 0xf9447548118112 0x21d40f788309c13))) (q (q (w 0x269c0f488b49c17 0x24540f4889a9c1b 0xe8e1d189129c1f 0x3542708c6690e51) (w 0xd9465f4d519822 0x20be4178e0a9c27 0xb1c04182450589 0x1e241ff81c3067e)) (q (w 0x2d82705c79b0e8a 0xf7c48140a18142 0x226a70bc9511c2b 0x153a18bcc3f062e) (w 0xb7400c48199032 0x6043648d1485bb 0x1b1452f85d4987f 0x345616b801894bf)))) (q (q (q (w 0x19b633687930d31 0x11b270cca8b0aa9 0x1f12012c031004a 0x1a3a346c4e90d1a) (w 0x16a347c1bf13d6 0x2240e149eb87ba 0x11e623c8a749c37 0x297270ec3ed1165)) (q (w 0x240a70fc08905a2 0x388e4598e2187da 0x17721bfc32f06fd 0x278c0e04e2594d2) (w 0x240a41ac15f106a 0x1082713c91f07d2 0x11ac37c4e29893e 0x1bd431b87d69c57))) (q (q (w 0xf8c18a47d78df2 0x286218ac6f506a6 0x33ac1ff43539562 0x33ae16f884c9433) (w 0x38b629680db15e5 0x14de29b80d315e5 0x954317836b0d41 0xe941548bb484ab)) (q (w 0x9b61368bf28553 0x41c0a180d3037d 0x385c0f48e2281a7 0x103405f814c820f) (w 0x1aba1b5c1a70346 0x388a350cd211786 0x26943fc888f03b6 0x41e70a8951020e))))) (q (q (q (q (w 0xd36381834d0d5d 0x41c42681e51c45 0x3872083ce1512a2 0x2544083886f03c2) (w 0x2542083c9031c2a 0xea41e88b991c26 0x1c9c43789cb1312 0x15042c7858d0af6)) (q (w 0x2e642b1898895e7 0x26da5f9c105020e 0x262401c8c1b04b6 0x2fcc4378a03007e) (w 0x41421187451552 0x2efc5ea87e10faa 0x132c04180190bba 0x213457989a50cc2))) (q (q (w 0x120c4e28977195a 0x26fc3d888b31632 0x5d4237815902e2 0x41c2d985b51786) (w 0x1a842a0841f0aca 0x26c6044af38a76 0x134c268897700ae 0x177442684c10996)) (q (w 0x1d744fb87d516f2 0x272c08389650ec2 0x26e60480f880af 0x15045798cc71a51) (w 0x1fa268c53b0d42 0x7f60d981af03fa 0x3892144c0e50511 0x26944e58c610996)))) (q (q (q (w 0x280c5ac850310de 0x309c3d544d38aca 0x2a3c4db8ac5123e 0x1f843ea84270e8a) (w 0x132c00c85dd17aa 0x199422e8469138a 0x120c23e89770842 0x15940838d29137e)) (q (w 0xca41d34ac588de 0x347439386510db2 0x14042de85ae95e7 0x1ec43af80570f9e) (w 0x2bcc0ac81730382 0x21bc4e280831826 0x122c2d28665097a 0x159408389990e36))) (q (q (w 0xf2438889db08de 0x117471088b3158a 0x1ca202bc4d10842 0x6cc1f282a3052a) (w 0x149407880e5074e 0x5ce1e48bc302f6 0x5cc38d87eb00ad 0x22cc2688ac50792)) (q (w 0x15e4d289891c42 0x34840b9c3e51205 0x70a02bc057052b 0x26145ee42a38e8a) (w 0x21bc0858cbb0aa2 0x120c5dd80d112ee 0xd3437f84ff0a4a 0x1a8438186af1a3e)))))))) (q (q (q (q (q (q (q (w 0x41c4708965139a 0x22cc2688565031e 0xd3602b89891c42 0x27145de80a11395) (w 0x29ac3c884af183a 0x1d843b1875d13ee 0x15944bb80891c36 0x1c6a050c10b109a)) (q (w 0x2d9a280c47b0f3e 0x1d744fb8791142e 0x26622d2c3650ec2 0x5642d684ff0b6a) (w 0x16946698ce50aa2 0x14045b089cb06ca 0x2544437810b0142 0x84c10a820f109a))) (q (q (w 0x262402b834d0bca 0x38844598565020e 0x15e26889db08de 0x2865ac85831bc5) (w 0x1ec44e28dbb0135 0x1474332864d0032 0x25dc245848d0b6a 0x6fc0418159097a)) (q (w 0x276c2b281070386 0x117432f80a1134a 0x334204dc49f0842 0x1d843ae89f70f22) (w 0x26c0848e26869b 0x15940838365069a 0x13444e58e211166 0x347424f8a0310de)))) (q (q (q (w 0x16429b409b80ae 0x6fc0a18145002e 0x12643a287571496 0x1b9450589d5103e) (w 0x247c35c835f0212 0x25441e883dd0e4e 0x280c227886f0136 0x272c68e849f0842)) (q (w 0x41c4708965135a 0x388445984d10aca 0x26e02b80a1134a 0xf24694847d137d) (w 0x26c281849f0e52 0x1354505405780ae 0x15e02b82948137 0x2866908c250d5d))) (q (q (w 0x132c1d48b211415 0x2e0c1b2897709a6 0x271443789a51396 0x280c5ac850308c6) (w 0xa562b284210cca 0xf4c512896b09dd 0x106c5e785f10fd6 0x25440e38903052a)) (q (w 0x16cc09485571c2a 0x2840b98d29137e 0x28608384d100ae 0xe9c1f183130e4d) (w 0x5dc35783c90522 0x5ce0068d4d1a52 0x6cc1d383270511 0x309429d806700e6))))) (q (q (q (q (w 0x5dc1e48dd91786 0x5cc38189bf0e36 0x2f3c21040678142 0x2692050c5b30a1e) (w 0x5de26084cb0bbe 0x132c2ee8aab0961 0x118c22e8b828513 0x13fc54785508523)) (q (w 0xc4e0218944852b 0x12ca268c1df10b9 0x28a425744d3952e 0x16be70c81c48a03) (w 0x13a45d4862f06c5 0x2032350c41b083e 0x33ec2aa463b8c76 0x1e1c5358c150956))) (q (q (w 0x2ac45fc46af8f0a 0x16d423781590956 0xdd458a47038b66 0x10046f7471b86fa) (w 0x1d7e0d083d68803 0x1c9a3c2c2130bc5 0x564641479f8656 0x1f3e2d985b508de)) (q (w 0x29ac2aa8cfb0965 0x4643b087631512 0x19a440d47eb948e 0x8ec28b8546901b) (w 0x1c3449743318662 0x12743e2481b931e 0xa8439449998caa 0x27924e6c677161a)))) (q (q (q (w 0x116c30849e583c2 0x33bc4a04a1798c6 0x2a5e0f08b989453 0x1a62441c1db1105) (w 0x32f447a4aab89ce 0x250c1ed89ea91eb 0x49453248f591ea 0x17042ec49eb808a)) (q (w 0x68c016814e8b83 0x68e01f80cf019a 0x1b9c1ff86830bb9 0x1d744fb87910faa) (w 0xcac5fd46838ec2 0x16e50a805a94cb 0x340a558c4430459 0xdfc37c437386e6))) (q (q (w 0x304c54f437f8de2 0x2bce26a85da958b 0x1772590c5951bed 0x1b440c54b798996) (w 0xfca5eec5df0e4e 0x2d5a1f9c6b90cbe 0x2fce3918c930942 0x3612135c26b0509)) (q (w 0xe842da4285841e 0x2fdc4a543a18d5a 0x159c2b587a697f7 0x24845858918984f) (w 0x1e4440a8bbc9617 0x141465b8d5a977b 0x2a3c662854f082e 0x1f54386870b1552)))))) (q (q (q (q (q (w 0x6d2282c4270bba 0xb341b040bf817e 0xb261fe83fb0592 0x2492166c58115f9) (w 0xbc21b0c93b06ba 0x291a178c239046e 0x2bf648f88b3020e 0x5b64cb816d126d)) (q (w 0x2b4a656cd25128d 0x2f92569c23d0cee 0x21ba540cc3b1502 0xa2c4df4a099412) (w 0x194414b4c3b9a52 0xa5e162806b054a 0x154c2aa852b0a19 0x209e4138988996f))) (q (q (w 0x13fc2118e19037d 0x16dc2d984bf02b2 0x1cd41ab8c32997b 0x22c046823305f6) (w 0x26b44b28afd17f2 0x35e4459810711c2 0xeac11a4233923e 0x12f4306829695fb)) (q (w 0x27c6228aab0976 0xa5e27383e905be 0x17c43048a5116f5 0x139c49c8d4f1706) (w 0x209a306cc8d052e 0x33aa413c1050232 0x186c0ac8abd18ca 0x1ae429e86e30b6a)))) (q (q (q (w 0x35e445981071632 0x1e544fb87910eba 0x17c440689989167 0xa6406b8669166e) (w 0x164c20488cc901b 0x2b2c58c440996ea 0xb044f648cd93be 0x18344668c3b185e)) (q (w 0x34a46bc84830cb2 0x183669089bf0cd2 0x240c16b8b251449 0x294414c827b0cd2) (w 0x8da4f6c9bf1a42 0x120c5a580310c3e 0x240a555cb830516 0xa843e78083058a))) (q (q (w 0x2cc46808a250a7a 0x337c30587291632 0x19a4083880d0d2a 0x365a5bdc4c112ee) (w 0x240c16d82d71662 0x30ee4df89391a3e 0x371c5748b311629 0x203466f8b7b161a)) (q (w 0x2d0449c8d1f1876 0x18344df8d291af2 0x22cc1fd49ed93da 0xfa41d4891f06ba) (w 0x272c6e387290842 0x2544083880d01ae 0x18344bb86691c2a 0x34a44f685f1179e))))) (q (q (q (q (w 0x183649c8d1f137e 0x183414f82b31ac1 0x347c4f685f1161a 0x6fa14fc9bf1272) (w 0xd64306c08b0c42 0x12bc1c683ad0756 0x1d1455483fd07fe 0x1a2440588010f36)) (q (w 0x272c1a68bc48c43 0x2d84084835b111e 0x5dc43782130aca 0x30744d281990bca) (w 0x1884260834d8996 0x11bc241865f12ee 0xfa432e8657123e 0x238416389030566))) (q (q (w 0x2d0408389ad12ca 0x271470a89511af2 0x26fc6948bcf053e 0xd32406c9391a3e) (w 0xd364bb8d1f020e 0x262419f85871995 0x109c2ff8ae30846 0x2aa44db8c090956)) (q (w 0x186c3c886130f02 0x17fe0838cfd07fe 0x7c37c863d1b2d 0x21bc4e58c1315c6) (w 0x17fc1aa835b06ba 0x197c32b8287057a 0x26b44b288e10c42 0x34a45e7829f138a)))) (q (q (q (w 0xfa448f8d1f137e 0x2d0470a89511206 0x17fe49c81071af2 0xeac1ac860d0381) (w 0xff41ff838d075a 0x1a24405879b0e8a 0x17fc23786550cbe 0x240c1f4891f069a)) (q (w 0x41c4d6896511c2 0x38544a88d791682 0x34a45e7829f138a 0x25dc49c8d1f137e) (w 0x8dc29e8c6e86b3 0x365c0d58041009e 0x1ca4592872307ae 0x2f3c70a86570582))) (q (q (w 0x2a846948c7b101a 0x183649c8d1f137e 0x104064819f0199 0x16dc30f81870f62) (w 0x67e4068d291af2 0x28dc1ae8a09136d 0x2ca44e58beb0842 0x188c4d286d30daa)) (q (w 0x61c3d880670f0a 0x28942db85b30c3e 0x194415e82c1033e 0x38544a881071af2) (w 0x31ec5e7829f138a 0x2a841f4891f1a52 0x183449c8d1f137e 0xe3c1c68b1e833f))))))) (q (q (q (q (q (q (w 0x1836084835b150a 0x1345128a110841 0x21bc10580cd04e6 0x41c16282450c1a) (w 0x9ce1f4891f1a3e 0x16d4119851d1311 0x1ef40ba87450f12 0x20c04c84af0f62)) (q (w 0x318a139c3e904e6 0x98421086430a26 0x134512801f0456 0x37140a581490052) (w 0x20c16280cb0192 0x57c4f2886f1906 0x41c4478ac90102 0x2a8463d8977101a))) (q (q (w 0xd340cf865d08de 0x347c5e783e9123e 0x24e46bc8b411a52 0x240c4df82d1109a) (w 0x254414f89c506b2 0x197423782731c2a 0x247c1a68aa1033e 0x213448183e918f6)) (q (w 0xd6416882cb059e 0x38544a88d791682 0x34a45e7829f138a 0x203449c8d1f137e) (w 0x191c2da402992ee 0x26464187b102b2 0x41c04180b9017a 0x1d14119404d8982)))) (q (q (q (w 0x306c08c86af0f7a 0xb143f68989084e 0x116c30889b7009a 0x1e144d284f715b6) (w 0x13044bb89c500ae 0xd02026c46f066e 0x262421381190d5e 0x118c30887ed136e)) (q (w 0x13dc56d824508b6 0x2340cc82c505f6 0x320c43780830116 0x223c564815f13ca) (w 0x41c4d68965009a 0x24e468f8bcf1682 0xb3c1658c7b101a 0x11bc2ff82d1109a))) (q (q (w 0x27144bb80290982 0x26fc32b8951053e 0x35e470a833707de 0x338c58f404d9a52) (w 0xfec43787910212 0x340414083550e36 0x13dc20e846508ce 0x365c1eb80570f0a)) (q (w 0xaf43948b250752 0xb44426804d0ca2 0x2d04083846f0bfe 0x2f3c14f89c512a2) (w 0xa42608977101a 0xfbc5508d2918f6 0x26fc6bc8e15066e 0x2792026c9391a3e))))) (q (q (q (q (w 0x21bc0df835b16da 0x4a401c8a37020a 0x41c20e845b08ce 0x13da02bc5b702b2) (w 0x1ec403380571756 0x24e42db861f030e 0x25446948d791682 0xaf4160829f1c2a)) (q (w 0xfbc63d804d0cba 0x2f3c70a8d79066e 0x24e468f89bf1a52 0x35d2014ce270052) (w 0x46465e404d8906 0x247c4ee80a11312 0x1343bc83e90582 0x41c01484830cba))) (q (q (w 0x35e45a089391a3e 0x2622014c9bf1a52 0x41c4138b49197a 0x2a40518c8080af) (w 0x2d041f4891f00ae 0x120c01485f11af2 0x15e4818d29137e 0x1ce41c8877b0449)) (q (w 0x22c046811105f6 0x1d743c581c1037e 0x182c14382c48103 0x7c38986f9144a) (w 0xd541ae85651396 0x1e443ea83fb0bba 0x6644d284cb0102 0x259447089e510de)))) (q (q (q (w 0x240c2f88107135a 0x213416782cb058e 0x4c43d8408185a2 0x1ca46a681750c9e) (w 0x56404083a91592 0x26fc6948d1f0e16 0xfa448f80290be2 0x271402b89771206)) (q (w 0x2d0470a8951053e 0x28616389391af2 0xea4394864d0b6d 0x26fc69489391a3e) (w 0x94c6cb40b98052 0x194c32682c5164a 0x57c44781c70b6e 0x1c2c05080b90102))) (q (q (w 0x17c44df8d291a3e 0x240c1f4891f0052 0xa7c4e2805712ee 0x35e45a08e1512a2) (w 0x351a040c2c71272 0x108468087eb0c62 0x193428e85171312 0x17c408385b70b6a)) (q (w 0x26fc6948d1f16fe 0xb0c04183e9123e 0x20404980990462 0x25dc48182d1109a) (w 0x254414f89c500ae 0x24e46bc8b411c2a 0x114c2e340a18052 0x132c2ed85dd0962)))))) (q (q (q (q (q (w 0x6641ab89a5145e 0x1e443ea886f07f6 0x1d8c3ae89e514d6 0x5d40e0888f1592) (w 0x26411880a102b2 0x213404080830126 0x26b44b288e105a2 0xfa448f80291a52)) (q (w 0x271402b89771206 0x2d0470a8951053e 0x280a040c1071af2 0x26242af80a19896) (w 0x1e44437875d17f2 0x3bc56483fd13ca 0x26fc694817501ce 0x254448183e9123e))) (q (q (w 0x41c6bc8b411c2a 0x1e9a05ec1590102 0x2834298849b08b2 0x132c2ed86890d16) (w 0x213439d8199134a 0x3194045808d0222 0x2b5c53381c1037e 0x1e5c3cc886f0eba)) (q (w 0x23841fe89e50f22 0x32608389ad12ca 0x1a7c3a28105037d 0x16cc3448b291016) (w 0x197c32687b102ee 0x1c9c394817900ce 0x2f406483a91592 0x26fc6948d1f02b2)))) (q (q (q (w 0xfa448f80290be2 0x271402b89771206 0x2d0470a8951053e 0x20449c81071af2) (w 0x365c1298616817b 0x12ac592861b0846 0x5dc237864d0d16 0x223c0e380670b6e)) (q (w 0x1e5c0af8aa915ae 0x2e41fe80c90f22 0xfa448f8081017a 0x17c402b89771206) (w 0x254414f89c50052 0x2d0469489bf1c2a 0x24e46bc81071a3e 0x15e28086888053))) (q (q (w 0x1542033c0e70ee1 0x120c5d64081976e 0x34a44df85b71632 0x2e629e87270792) (w 0x2a5a05ec04702a5 0x13da064c1e10b4a 0x9ec52840cb975a 0xd9450541318532)) (q (w 0x32620a4cd7d1a8a 0x365c50686d501fe 0x641ef82d9124a 0x20240448a671af6) (w 0x24a4265868900ae 0x34a42d98a2108de 0x24dc338865f058e 0x330c02bc9bf0cd2))))) (q (q (q (q (w 0x3fe69481711682 0x6cc0d780c100fd 0x19c407f85b50a7e 0xa43838d29137e) (w 0x177a060c729083e 0x2b2c2a086690196 0x3046cd87270e52 0x30669489bf083e)) (q (w 0x3fe04c82510589 0xfdc3ff8d7b0032 0x19446cd8c2b1682 0x2eb40ac8a7102e2) (w 0x16d42d989291b2e 0x2b2c36886d50a82 0x19c469487050a7a 0x1ca439389bf0cd2))) (q (q (w 0x1c1c4df8c6b0182 0x201449940c18052 0x132c5898423084e 0x1d9c1fb8d9b1252) (w 0x11bc241864d170e 0x13fc29d850f0172 0x24dc69485b50b6e 0x33a05cc9bf0cd2)) (q (w 0x1ffc27b8d7b0082 0x19a420f85d100ae 0x35f202bc929137e 0x2eec3b38da30192) (w 0x15c6cd8b5916c2 0x120c2d885470aca 0x29c40ac841f137e 0x2e40b88b410e0a)))) (q (q (q (w 0x1140a740579a52 0x32ec5c78d7d020a 0x1d9c1fb8d9b03d2 0x14ec28785e3170e) (w 0x2d0402b85b309fe 0x5c40d281a1034e 0x1c8405c815914e2 0x1c441e08d290e0a)) (q (w 0x14f4391405799ea 0xd940ab8d7c8173 0x151c35c8a7f06aa 0x13dc5e386608193) (w 0x1040648665126e 0x24a420f87ff1af6 0x17444df8d291442 0x30ac1fb404183d2))) (q (q (w 0x368c2e880410aca 0x10669485b308de 0x2e40208d871b35 0x6940d081a71682) (w 0x1c140ac8a7102e2 0x33d438883c10752 0x107c694805715c6 0x10405c85b48083)) (q (w 0x1c1c0608d2900ae 0x49c0a640418052 0x185c6be827f04fa 0x24242f889e5088a) (w 0xa4c1f48251179e 0x68409486591682 0x5645388171034a 0x10843378b7f08fa))))))))) (q (q (q (q (q (q (q (q (w 0xf541e08cf50082 0x1c1438880c10752 0xa43838d29137e 0xa4c2d886588083) (w 0x242409983e90ac6 0x28dc21d8d7d13ca 0x56420d89bf1a52 0x35c06284c680af)) (q (w 0x109c15982c10e06 0x17c449989090cae 0x340400c896b07d2 0x12420e89bf1a52) (w 0x2d045ba8d9b03d2 0x53c6be40b99252 0xd422e88130183 0x149424180b90846))) (q (q (w 0x34a402b87670252 0x1240ac841d137e 0x1265ba8d9b1682 0x15e48489e51af9) (w 0x6940d081a70091 0x1c14538817102ea 0x34a44df8041038e 0x33d438883c10752)) (q (w 0x2422024c0290e0e 0xfa402b40b993ca 0x106c0048525146e 0x27940604057883a) (w 0xfa40d5890908c6 0x24dc2658c830106 0xaac02782d901ae 0x15c11b80eb01ca)))) (q (q (q (w 0xea420e841b0032 0x24a423785b519ea 0x26fc02485b70906 0x1045ba8d9b03d2) (w 0x1c1c38883c11a52 0xfa405c404f8052 0x93c1b683148173 0x279465d89090aca)) (q (w 0x304c58e40c189fe 0x1d9c0608d7d00a2 0x15c11b851d01d6 0x7540d48d010032) (w 0x10420e841b009e 0x33d438883c10752 0x1c1c69480490b6a 0x3940a9404f8052))) (q (q (w 0xdf452b852501d6 0x107420d80511826 0x26140e140518c7a 0x1e4458f875d05fe) (w 0x1c1c62b810906b6 0x2614330405783c2 0x366c292893701a2 0x15942c985870f06)) (q (w 0x78402b89091892 0x340431e80511afa 0x230449389bf0e0a 0x2832060c41d0e0e) (w 0x35f46a28c6114d2 0x28dc29240c99b46 0x39620e841b1186 0x1040c780c1009d))))) (q (q (q (q (w 0x33d438883c10752 0x120c494846f0b6a 0x34a44df80490b6e 0x2d02024c0290e0e) (w 0x126024804f9af2 0x522060c17103f9 0x1fc494820b0996 0x16dc0d981af0906)) (q (w 0x2d040f48da3137e 0x368a099cd290182 0x12439441498292 0x35ec0828db08093) (w 0x54a0a5c7ff177e 0x5de2b283f7024e 0x2f42418463185d 0x2efc0a581051252))) (q (q (w 0x52e02389bf1a52 0x13042658c8b1251 0x29c402381770296 0x17440f4813302b2) (w 0x3045a089bf0e0a 0x2dd20a5cd290836 0x185c499419f841e 0xd40198a0f08d2)) (q (w 0x29c41b581771132 0x1b3c0da82c7017e 0x2494106840d035e 0x1c140cf8d9b0296) (w 0x19a449b865f038e 0x1ae40148707137e 0xcbc6d180490e42 0x10420e86d9066a)))) (q (q (q (w 0x20c24189dc817f 0x1a0c26581c11252 0x24941b281490297 0x26fc0d781591bbe) (w 0x78c6a28da31a52 0x5640a541779afa 0x26fc09983650292 0x35f40f18d451b46)) (q (w 0x34a420d80c11682 0x35ec1af809a8267 0x24941ee82111212 0x35140f181770266) (w 0xa43838669126e 0x3045a08da30d72 0x12439086d9066a 0x106c4df841d038e))) (q (q (w 0x2fc6be8d290082 0x4142b289c28137 0x1b9468b89291256 0x27dc6328b99037e) (w 0x5643c887950eba 0xb440d9836507fe 0x8546bd807f124a 0x366c5ba821303aa)) (q (w 0x2d0405f8d7d0136 0x368c36c83350182 0x10420e81c70836 0x26fc33489371a52) (w 0x1c8435c80290e0e 0x81c484407f8092 0x7fc62489291682 0x106c5ba8b6117ba)))))) (q (q (q (q (q (w 0xbe419e409b8c7a 0x27943b083bf0e7e 0x2fe0848707037e 0x147432880ff1185) (w 0x2fc0ac85b50b6e 0x88450c82cb0032 0xd541bc8277124a 0x24c4388818f0df2)) (q (w 0x98c33489371182 0x312448481e3036e 0x300c49941338e0e 0x4a4577864d084e) (w 0x18f409981498ece 0x26c6cd84cb1afa 0x10740e386d31b2e 0x104390807f1a52))) (q (q (w 0x26fc0248669126e 0x3622099c0290e0e 0x4a4577864d084e 0x52e2c3845d0ece) (w 0x366c31e84cb0266 0x71c3698d970136 0x1c8403f8d29083a 0x26fc0248669126e)) (q (w 0x35f401487070082 0x29c42818df08267 0x120c2db812913ba 0x4020bbc41d0836) (w 0x5642da81af0a3a 0x249450c82cb017e 0x63c37c835506f2 0x98c46089310e22)))) (q (q (q (w 0x1c1c624890903c6 0x34a40e38d970292 0x26fc33489370996 0x4cc0a58d7d0e0e) (w 0x5dc49484cb0c7a 0x365c04d8d9b0e0a 0x34a420e81c70da6 0x24dc020872100fe)) (q (w 0x1c1c4df80490cd2 0x16d204dcd7d0052 0x2d040b880c10e82 0x10740e3841b0136) (w 0x1c8469489bf0082 0x26e03f86d30092 0x18f404d8c130cf9 0x106c03f86d31b2e))) (q (q (w 0x1fe4df8041038e 0x106c51b409b8e4e 0xd741ab826c817f 0x2f841fe83fb0596) (w 0x2b5c53587911836 0x120c3b1875d1252 0x1d9c0948bf908de 0x6844f58909017e)) (q (w 0x1c140ac8a71034a 0x113c20e88c1137e 0x366c0f48cf50752 0x1c441e08d29033e) (w 0x108c30a89328183 0x3e45ea861b0c3a 0x147407241338996 0x24a400c813307ee))))) (q (q (q (q (w 0x11bc241864d1b46 0x3042da85b700a2 0x33d40cf8d9b03d2 0x34a4388809b0782) (w 0x19a449b865f0082 0xa438389bf0092 0x1af424c85ce80a3 0x1c146a2842d0192)) (q (w 0x27dc38389271262 0x368c1b283fb0f2a 0x23f204dcd7d03c2 0x16046bd85df05a2) (w 0x26c6cd8b750426 0xd941fd879715ae 0x113c0c78b851b46 0x242204dcd7d03c2))) (q (q (w 0x1d741f48b9900ae 0x249c1fe87910032 0x1c1c49481e11182 0x249c4c280b880af) (w 0x312448440b99182 0x154462b863d0aca 0x169454487911b46 0x2e40e187610eba)) (q (w 0x29c406885b509fe 0xb1c00c80ff046e 0x24a470f8d7b00ae 0x4a437684830ca2) (w 0x33d40f0809b0ece 0x1c440c783a90782 0x10420e8d290e0a 0x12433489370cbe)))) (q (q (q (w 0x1fc0148707137e 0x1c9c0288d7d036e 0x2b32020c04f00fe 0x1792024c35b0212) (w 0xf94694404f841e 0x2af44cb40518032 0x1a8c35384c880af 0x186c30e805680ff)) (q (w 0x26e10b80ce80af 0x2e608c8e19148d 0x32b2060c1e51c3d 0x34bc43388a903c2) (w 0x39637d886e8193 0x84c471413390e6 0xc4c4a14149993a 0x75406287dc8297))) (q (q (w 0x24cc38089ba82ef 0x69614380188343 0x24220d4c4cf0961 0x43c2a941ab9b6e) (w 0x8b20fec56f0367 0x1c6e7420d81da 0x12fc24e84bc8423 0x88627185e4842f)) (q (w 0x2172112cdd51145 0x1e441fd895316ce 0x8ce3b0875d13ee 0x227c42e8cbb1285) (w 0xdbc60980bc849f 0x641f289be817b 0x9ee12d8cd684e7 0x1c9a143ce2b02a5))))))) (q (q (q (q (q (q (w 0x15b42ec429f8da2 0xbe616f869a8557 0x1eaa17dc50f0b69 0x1faa189cc330d4e) (w 0x18e434d4335884e 0xb445c98c648683 0x26604c8018869b 0x34221acc0a90031)) (q (w 0x25321b5c3a707ca 0x36921c8c9250e16 0x1b7c3be856d1b4e 0x146c30785ee874f) (w 0x249c0b743bf9056 0x16400b81911182 0x34c0a28143071a 0x1d143ab83fb0386))) (q (q (w 0x2e3c2a887cd0f36 0x1ad2069c10b03c2 0x177a0b7c6cb0a2a 0x24ba0c8c4650b2a) (w 0xe444d081e90e16 0x20e4385884887ef 0x113e0c58ba4885b 0x70424dccf30965)) (q (w 0x1f343e4874514d6 0xe9c04044c78a9e 0x712040ccf71b52 0x1eac08c87cd0e8a) (w 0x13fc216805b0112 0x2a1c2758973172e 0x346c139818b13b6 0x29540ac85e30aca)))) (q (q (q (w 0x5bc1394501957e 0x8da28bcabf1302 0xe441e181398272 0x14964c0835506ba) (w 0x1404298cd791a31 0x297a280cdb70a2e 0x17ac33d842115aa 0x288c0b78ba30942)) (q (w 0x2afc4c082730d8a 0x16561f08d1882df 0x7ec0f385cf8722 0x183627685ff885a) (w 0x183e25089811926 0x2bac0fc80df10d5 0x75452183e10722 0x13fc4c54611957e))) (q (q (w 0x28ac3728ba5102a 0x79c206842d06aa 0xabc3088d1907ee 0x1b34390860d0cf6) (w 0x16c2b6860f0d72 0x10842318467189e 0x75413984a10bd6 0x27046d48d1b157e)) (q (w 0xddc06f45eb9302 0x78c1e183d110d6 0x36a44c081d507ee 0x183627f8ba481bf) (w 0x118c23380df0a61 0x26043948b250842 0x12c1e183808c1f 0x1544082814f02a2))))) (q (q (q (q (w 0x14943728815151e 0x260447d817f0206 0x346c264886b157e 0x12c1e145259382) (w 0x149468c83f701be 0x36a42b6898103aa 0x270468d84c910d6 0xddc0bf813881bf)) (q (w 0xe4468c83c307a2 0x37c21681fb03ce 0x166c27f84c910d6 0x16cc30f85b700b6) (w 0x183c20d849d172e 0x2c9439487230d72 0x26040ea82730bd6 0x27046d48d1b157e))) (q (q (w 0x14046db816f0a2e 0x1c2c44540df83aa 0x7742ca413990fa 0x10320b7c1f30722) (w 0x6d20f9c2e706ee 0xabc1e6809b028e 0x1b340f987e305c2 0x9cc1e887290e4e)) (q (w 0x274086409b9302 0x1d4210848d046e 0x244178407580f6 0x31c16c82eb012e) (w 0x1f8c0258075019e 0x16d44ca851518fa 0xfdc68c817111f6 0xd242e881d50136)))) (q (q (q (w 0x26040b7813904e6 0x173a03ac5ff157e 0x1d443581f903c6 0x2442f28da88123) (w 0x16da048c1d501be 0xf240bd872906d6 0x227c0ec883a812f 0x24204dc82f10fe)) (q (w 0x107c5d44091942a 0x33e20f8cb8813b 0x3fa06fc2eb04a9 0x2b0c6eb40ff85b2) (w 0x51e5618dda821b 0x20d2024c1e10091 0x17dc135416f83b6 0x68e10581a283e7))) (q (q (w 0x38b212ac3330661 0x1074065426b8826 0xabe267834c8197 0xb32170c1e51021) (w 0x138c34642cd8b06 0x32e20f80ca85cf 0xaba05ec1250179 0x11142f742af83ca)) (q (w 0x41428d882b0ac6 0x9cc5fc81bf00b6 0x2602175c0911b6e 0x37437242f1942a) (w 0xdc400540dd8aa2 0x29ec48d433186ee 0x109c04480b8869b 0xdc66d7894c86d7)))))) (q (q (q (q (q (w 0x115411a89270f49 0xe2c18c84990a6a 0x1b94373822304ca 0xcfc19e85d90bf6) (w 0x2a3c3c487d5102a 0x152404085510f9a 0x20614d856d0ba2 0x8d64d5870b1261)) (q (w 0x1e6c1fd808107fd 0x15b41ae85510f9a 0x258438589268103 0xf0e669855086ef) (w 0x34a1e4c5010bc9 0xb844b940d38ae6 0x2e742ef8d5f0316 0x86421683c30aca))) (q (q (w 0x36a41e480d310d6 0x9cc27f85150102 0x2afc2d182f10122 0xd746bc8d190232) (w 0x377c1c88db71a36 0x177c24e844e8103 0x2afc2b283a70b66 0x152404086b50d96)) (q (w 0x2bd21e4c27305e2 0x16400e82230632 0x154c14d826501b6 0x291c19f833d0f56) (w 0x1e2454783ff17f2 0x207c40a879b0e8a 0x1ae41e48a7f0dca 0x9cc1ae80810d6a)))) (q (q (q (w 0xe441bb82350122 0x35e468c81191bbe 0x25ca040cdb71a36 0x36a46af8a7916f2) (w 0x21ac64b8c95158a 0xea41fd8c5706aa 0x2a3c3cd87d50e4e 0x2e3c2a881590f9a)) (q (w 0x9cc3628119157e 0xcac15687e281b7 0x2a7c5c387271446 0x17bc27f80db0aca) (w 0x270455186c50d6a 0x346c68c83910102 0xbc40488db704e6 0x20650a8ddf1af2))) (q (q (w 0x289a06dc19d0205 0x32145d2822b005e 0x185c22e841b021a 0x11a413986b70bde) (w 0xd4c0e1429b88ba 0xf2658d889a86a7 0xed402c801b01b1 0x291c5fc8c551866)) (q (w 0x1e6c3a2878907f6 0x103650a8abe87ef 0x1b9435c86b50a36 0x20402d8815089f) (w 0x2afa246c2731b6e 0x17bc41584c987ca 0xcec00c824d0bfa 0x1a743b487370eea))))) (q (q (q (q (w 0x9cc6db808100b6 0x1b346bb87288677 0x146c1df86b5058a 0xcec13180190992) (w 0x41408881150106 0x1d743c081bf0382 0xed41dc82c7091a 0x2441fd83ff0752)) (q (w 0x36dc040805b05e2 0x27dc227411184e6 0x20402d81110f2a 0x8c2088c2731b6e) (w 0xbac62381850306 0x26443a2882b0677 0x24c42fd8709103e 0x20402d81111356))) (q (q (w 0x1fea088c2731b6e 0xebc55f8a7f0a36 0x20402d8091070e 0x8c21dfc2731b6e) (w 0x6140c1844f888a 0x6fc0828c470ac6 0x1ae4372881f0e8a 0x146c41586b50bde)) (q (w 0xefc08889090746 0x36dc040805b0122 0x39c118411184e6 0x22e42da85b308fe) (w 0x20ac610855f0bde 0x16c1788db30a36 0x11fe1398db70102 0x1cdc3ba80030499)))) (q (q (q (w 0x11fc20640038ed2 0x8c2088c1110aca 0x20ac0c2818305d6 0x23444608c470e86) (w 0x2904384870b0f0e 0x89c11188bd11b6 0x36dc040805b0222 0x3564118411184e6)) (q (w 0x17bc5018dd91646 0xe8c28d882b08fe 0x16c200835d1a36 0x1b7c1398db70102) (w 0x11143d4422787e2 0x146c6238563030a 0xcf41328002849b 0x22ac44a8789067e))) (q (q (w 0x311c0c1824c8007 0xf9c44d8003020a 0x113a001c5fd0d3a 0x35c4623856302fa) (w 0x35439b424d8a36 0xcf443582650286 0x9340828123067e 0x346c11a8d191182)) (q (w 0x1d5c3c483ff0006 0x207c1da83b90f36 0x1ae41df86e514fe 0x11fc35a85ef0aca) (w 0x24434e851b1056 0x9cc6db808100b6 0x2cb2001c2270222 0x4440018abf07ce)))))))) (q (q (q (q (q (q (w 0xf9c55f4003844e 0x8c40bf85b48123 0x17bc126812f0256 0x16c048851b1056) (w 0x2461398db70102 0xbac1a4810d0461 0x146c68d8d190272 0x36dc040805b1056)) (q (w 0xcec43d410d84e6 0x1d14086809710ea 0x159435c86e5103e 0x146c415847f0d6a) (w 0x36dc040805b05e2 0xc048822704e6 0x2460ce81528007 0x1102001c0030819))) (q (q (w 0xf6c1b840979456 0x16d2086c003157e 0x38a43944111872e 0x11fc6d98b970536) (w 0x36dc040805b0a36 0x146c08882f104e6 0x36dc040805b021a 0x377c1c8410d84e6)) (q (w 0x2702001c003021a 0x16c28d8a59142a 0x9cc1788db70102 0x12ea001c003081a) (w 0xa086c9dd08ea 0x16c206851b19e2 0xe1398db70102 0x13a429d86651749)))) (q (q (q (w 0x28ca040c5e508e2 0x35a2009c0130112 0x1c0449741118e4a 0x17343e941239352) (w 0x15bc5ea412b94e6 0x6766d6892e8273 0x266434c8d110d25 0x244a113c7d10cd6)) (q (w 0x6d211ac8650212 0x18e0c6818900c6 0x62642d83651275 0x6d63178c3d0c25) (w 0x93628f830d0d6d 0x22d2132ce0d12a5 0xd84484429b8792 0x253c1ae89c685d7))) (q (q (w 0x89c667433b923a 0x33b41568a22844f 0xd961ae8be486c3 0xdc645882d11061) (w 0x280c08f4397913e 0xe8e1688a18823f 0x2b1c43e83bd1279 0xf263668622877f)) (q (w 0x153a031c063035d 0xd7458f41af884e 0x120c593818a87b7 0x35dc32e43f19706) (w 0x350c4ba44418caa 0x246408c88ac889f 0x365c1bc83d688eb 0x1c1c48f447f8656))))) (q (q (q (q (w 0x1041eb448d9212 0x1ca4592806f0542 0x11f43378b7f0cb2 0x1326690827300a2) (w 0x6418983ed1681 0x1f843ea8789151e 0x35f40ce8b7906b6 0x304c3b38d9b126e)) (q (w 0x13242818b610cca 0x15946908273124a 0x36dc24680290e0e 0x9cc0b980408627) (w 0x19bc28140419a42 0x14ec03781290cb2 0x4a624485b30b6e 0x19bc3948d6b0cb1))) (q (q (w 0x377c189417388fa 0xf7c09481728627 0x1c7c14884210992 0x9cc02883130672) (w 0xf7c0b941299a42 0x19645bf84c900de 0x14423e8d210cde 0x1e7c00f417384e6)) (q (w 0x7e69086d30252 0xa7c338847f0de9 0x9cc2108ae30da2 0x1040b981291a42) (w 0x132655080188627 0x18c431e85f11b2e 0x7c69082730626 0x7c0d28d968627)))) (q (q (q (w 0x65457844e984e6 0x1e440cc83fb1b36 0x2a143c087e11af6 0x46462a8e0b05c2) (w 0x185c12287ed0ece 0x6646cd450183b6 0xb843de8d7b13b2 0x10e43b381191c16)) (q (w 0x24940ed85010846 0xfb41ef8b4106fe 0xa4383887d0032 0xc4c6cf80410252) (w 0x1224237817315c6 0x13a432c84830672 0x348400f8d970ce2 0xdfe246805104e6))) (q (q (w 0x365c1bf85f10991 0xd541398d21003e 0x2494383895086ff 0x1be46db837e89d3) (w 0xe8a1bfc3130252 0xfb414943a389aa 0x187c2db806f030e 0x11bc1a945018ca2)) (q (w 0x42411b83390c3e 0x2d040418093013e 0x1441f682c501fe 0x34841d18d7b0032) (w 0x35ec1688b108127 0x366c2ef84f10982 0x1c1c6f640938126 0x24a07fc041020e)))))) (q (q (q (q (q (w 0x9cc394865f0a02 0x4a4624848d1b3e 0x9dc13883550626 0x11fc14f84211afa) (w 0x34840288041047a 0xde427480ff02e6 0xc4c37c837f06fa 0x2d6c39440938252)) (q (w 0x843348ae31a5a 0x5cc020801f0126 0x248a00fc2731a42 0x345447440218852) (w 0xfb4182409384ee 0x41e04480ff8032 0x23a2049c0930df1 0x107433c84f31532))) (q (q (w 0x2fa440c41298c6e 0x210413c429f8342 0xc4e11f8a650c7e 0x7c00185ef0eb5) (w 0x251c0f788448673 0x1df20f7c1f11112 0x11a454f41f18232 0x21cc380885a86a7)) (q (w 0x26c4380893086ff 0x17b430081a08747 0x281223fc9810bd2 0x13a61bf819d03f2) (w 0x13ce4a784cb1281 0x2fa43be858713a1 0x17d400f84231402 0x12246b645179302)))) (q (q (q (w 0x14d64f789288a4b 0x1df22c3c4cb1209 0x9145a6860717d2 0xf8418245958342) (w 0x173e1bd837e8b37 0xdec1bf81e30b35 0x25540f480fe8b37 0xdfa2cdc1230b36)) (q (w 0x27443be45eb86de 0x17de2fa842317d2 0x24922fdcdb70041 0x173e0f481e30b9e) (w 0x18dc09486c90de1 0x300c22045ff803e 0x7a4502460f8bda 0x8408c8b8f0b9e))) (q (q (w 0x2142308c37b06de 0x150e4aa8543079a 0x249443e83cd1071 0x7a40f385430e02) (w 0xf360db812303ba 0x153c2118b0517d1 0x177404187d5151e 0x150e4c085f51782)) (q (w 0x129c03e8077030d 0x18441e685430982 0x7c6a48123036e 0x16cc27f861f0ce6) (w 0x260423e85b702b2 0x1df42b280ff0bea 0x1de60985970b16 0x150a03ec3df0fb9))))) (q (w 0xf7c4828d070996 0x5fc29a8caf060a 0x1df46a68c0d051e 0x16dc0ac85b309fe) (w 0x7c65285f508fa 0x1e6c8e91302 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,54408008319311277428695055),(12,174),(15,16712089786),(16,138550948839478),(18,8560262142083443318919),(20,16241868914),(30,1085496717980852429),(32,16241868957),(33,12618090910408166268950),(36,2398324453952106733582),(38,1058470171944542347),(39,123709018054809),(40,1982682),(41,114910240563337),(42,9187573052623585460403),(43,626468692313877894762253312090),(45,14362787926),(48,34155991763780352463994912),(49,539798683504857145659517730962),(50,1094505017351143598),(51,14698078355),(53,114363102224523),(58,8634013077483413053473),(59,9298280528766324547737),(62,1008902534402801697),(63,4464630027627306311705),(64,76473450434699150549958816),(67,13577348635934461657136),(71,1139544862318100653),(72,534845713499545293796850974856),(73,623997044324478266616577425585),(74,1058460275534078091),(75,968390482009923719),(76,9731956871),(77,864778000343892001),(78,1085496718383653069),(80,8670956122273325138073),(85,851278747542053002),(88,1121530463808970968),(92,26297162157928485549760526),(93,9150688561780017922200),(94,75263159447916880306798727),(95,118210990121095),(96,34155069282443883503075345),(100,1008911880251703329),(101,8855410050012112601245),(103,1139544312495554773),(105,3772827794972758805009603550765081),(107,1139543212648112304),(108,282270278373146871828672757766),(109,7822230223706865705106),(110,511841506800300719987525046715560516452374),(111,8892371075658583056529),(114,133051108532248),(116,102266997989527),(121,16980025523),(124,34156139369260888915304480),(127,16912957470),(131,1135009365980487695),(134,1067469673812541582),(136,8043618171432042995739),(141,309521584070535900715876286496),(142,9335137988668561154249),(143,64987289796530653948436616),(145,138553499009120),(148,76171514199748368961798289),(149,7140032149418681856698464980369440),(150,16926990841650492131713038),(152,1139543212648169641),(153,138554706690072),(155,963870386419859607),(156,240186664709775268365698596889),(158,139104396075125),(159,1040445326933483655),(163,120410617774219),(164,136904298438801),(165,846816881224440323224990384150),(177,711654509138894875),(182,8855419042361449373723),(183,19647221500728248306376718),(185,16242024634),(187,554655172533157426116802183201),(192,9003105606939157643476),(196,9150422813657874776121),(197,123709286916303),(200,128108205777049),(204,15100747921),(205,626470506329868710195009781916),(206,8265006138415116664865),(207,123708548292761),(208,138553901662310),(209,534852967607865303783185719431),(210,15772000427),(212,12322933991431280402446),(213,12482723894),(214,7563885732483294199953),(215,12618036865563303231567),(217,12617969311017995788313),(218,1085497268072366249),(227,139103992914077),(229,15101239470),(232,1139544312226742453),(233,36574175493945280184918033),(247,1008911880117420065),(248,963872578529910807),(249,277330306866150144393750085666),(251,1008893188151312417),(254,12618009843414642122777),(257,123709554942105),(258,7896075758342134489233),(259,4564002723181297032928555589623839),(262,806238351946498182),(264,1035945575932190859),(267,113813212414094),(272,132506252337312),(274,7600770210677578539041),(275,76473450479738995181469876),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,5821665632541562634455208732065824),(282,8043600154838469697559),(283,92918531571846),(284,95117554827398),(285,99515601338502),(289,194621209395299),(293,9335137998015349522633),(294,1094498968694907027),(295,4340911071914721138088384624066586),(298,66196658576711426468036742),(300,1058472916629209118),(303,8523413684433464967302),(304,1035927981128999046),(306,9150593972440189042721),(307,7302553858654636807934968194465862),(308,117570471175457090184601610),(309,2028471242300489109506482273075206),(310,297137347494716231541116469282),(313,1982698),(316,9335174031210683621558),(317,1040455772226838663),(321,139104530112700),(322,132506251927705),(323,75263602169775199091867796),(324,34155733468823776454246414),(325,1058466322915647630),(326,9335137965575863779358),(328,1058466323519627465),(329,837765199746654346),(330,1860102650487037974),(331,1085481322133446801),(332,1139543212648169648),(333,9150449851754554531870),(334,74962367014719950362837190),(335,5111736734804834589138226594373714),(337,1950076232918024206),(340,1121528813870252205),(341,12987052816778924843040),(343,34156139256653302219358225),(346,71335294263840300300902575),(356,7870367244415686452791706793541649),(358,9335110970919221928151),(366,16174817457),(368,34155069282441684479819793),(369,15704998003),(370,8892168412026620747834),(371,72846451650959024357851345),(372,963853886832238615),(373,9150449853955188408377),(374,116009685147786),(375,1094498417932378283),(376,2064618),(377,139103321948320),(380,1085495067505189009),(381,120410953392282),(384,11806461178465904492561),(385,1013423729169260689),(386,138550948642846),(388,9150422813659485626426),(389,1094498968694874259),(391,837769598330101906),(392,132506251952273),(393,626472924476872042704532906165),(394,75263602214811197378969750),(395,963870386419859479),(399,9187564043225576104141),(400,281379259157627926092768140398049644469248166937772060),(401,9335174031210683580598),(408,869296444452053127),(410,542248870256940920541806845966),(412,616567892673228044098793291956),(413,9150666030035837517881),(416,1121528812326486185),(417,8892398125847945208020),(419,534855084408654759800486330503),(420,133605360902291),(422,138554170064950),(423,1094498968695120058),(425,9335174031210549158072),(428,13892706439),(432,139104933011629),(433,76473708761179823500034248),(434,96718677800160054364004384),(435,65288746582760457151651976),(436,1121521114201645228),(437,255041945254986797511415685137),(440,8855148803290908991518),(441,1121529913448865973),(443,15704997955),(447,138550948593688),(449,1116998273120780440),(450,8634058125027579117706),(456,128655746875456),(459,8855301933380122583070),(460,931043344219167655751412285492),(461,9335137998014275797193),(462,1008905284121591904),(464,1103515514066919603),(465,16912957541),(466,1121528814205984976),(467,8634085150472828559449),(473,7084252354570109820987),(479,1135009371148263485),(480,851266649557827642),(481,5131749237812957813606754799583254),(482,9150548930945954291766),(484,139104529850525),(485,1139543762806513837),(486,343046002418618043496882440094688180183128),(493,36572404390318332344270870),(504,8966176089445030813894),(505,7627097208897392872371151748735037),(507,589388002770738417019819339684221330645021),(508,1661864000654606384),(512,1116998272919207993),(513,70730683825120790760251596),(516,136904298799297),(518,1917146),(524,1094503917571096746),(530,3579060206902842753046),(532,102266796220470),(533,1121529913046376658),(534,128655343878160),(535,123615100291544634567647238),(536,12027736550504451858438),(544,1058470170803470504),(548,1117024664621293736),(549,601709891971112877298493800648),(550,1058459725644292241),(551,8855473096552094556231),(560,1117015863091470423),(568,132506252378272),(570,8486322015906839584791),(571,12175328519691929477130),(572,8523382168583667310797),(575,108208159109021977254101062),(582,133053390700598),(589,12323411372991781756942),(604,1085484072322023622),(610,9187577560622870315189),(611,4442065606943792248241958810804238),(612,139103993348269),(616,7084234306634415071249),(617,1544778107864006670),(621,819754099772031030),(622,133605831155925),(623,12215115830),(624,1094503917571219669),(628,76170591641860053123473441),(629,123709286916241),(630,132505379938449),(631,9335169527061300281544),(633,8855365002463449587776),(640,71637525768272006610247836),(641,136903762043084),(642,1271282688770091462077457424766480533688680471),(643,932356186829086859),(644,53199119357155448965939336),(645,981904030141407378),(646,12470512453668838203410),(649,118211795427475),(651,76171514159218722101215303),(658,8966176086146227085451),(664,15704997918),(666,138552291049550),(667,16617236399593237087901235419493253126),(678,129206643695786),(692,1080981022584717456),(696,8597218685024632193230),(702,1085497266528444587),(707,9298239979321274540111),(708,12654903332112488210463),(714,7261726629408081031627589704278114),(717,76171514123178928891723809),(720,9150593986187239162008),(722,86749762154834328348262425),(723,29319845686869884500394006),(727,26297162157915291007500302),(732,9150449805020680085568),(733,12214255646),(736,12987070831177367224352),(737,3579078226246335963158),(739,123314123386407213708361757),(742,12987070831177165439005),(743,623997042295124683896507342879),(745,124807925784691),(746,9335174031211086119112),(757,9298280511723827290136),(759,15705358563),(760,16242229475),(761,16242262243),(762,16913219770),(763,76171292789288136225538119),(764,307042076882487431396084695084),(765,16912957494),(767,76171514199756616305688721),(769,86441553801713007995387935),(770,1612380482799722566),(774,1053962723154034771),(775,75264598447103409489789108),(783,14698496147),(786,13282196222757367775272),(787,100059853537310),(788,26599578080260235488075790),(794,454634856505781752285016908601761049657410),(797,76473450479738445022986409),(800,9150670557827942711496),(804,1044962122311327951),(805,1044962122311000233),(813,9150666051479267909830),(817,36574286156395326617550880),(818,1139543212648243404),(819,1139547061408899277),(822,1085496716772851885),(826,139104395829436),(833,710614156725252678529719926816),(835,111230510303790439089365040),(839,86445058993852977741291542),(847,1040450275608019079),(848,76473708761182573151494313),(850,7626953570371634206016490371997718),(862,13872496542212319518776),(865,66196326350660617758793871),(875,9335169527061702738093),(877,13577312602188029493265),(887,131957033476281),(894,16912957547),(903,15053101673180065120314),(906,37783396393906147640672288),(908,123708950970513),(909,1121498023584948377),(910,8357145076113027251948350610014240),(911,1058466323519676623),(914,981870484633411611),(919,14351864145614343323654),(920,8486466158039661658246),(921,846764701413171340),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(924,14942159955973048975366),(925,15089733908562725388294),(926,118071179614531193319503968690908673177191760875039581545097805846),(927,3449143),(929,3514655),(930,3547423),(931,3350793),(932,851275998628765834),(933,3547409),(934,1085495068646301872),(935,3318037),(937,3449113),(938,3514649),(939,3547417),(940,188022327369750),(942,3383583),(943,58035413048530560877863067),(946,132506252402848),(948,14499591230488700059682),(949,1058458625931321514),(950,9298086833846011830353),(951,3187015),(953,127243907148985244444270679),(955,76171292834334579537576138),(956,8670987639222433071242),(958,14362820694),(959,1819518576525467666),(960,3383607),(962,123709554925713),(964,3547447),(966,13872496542763753201720),(967,80273610948675),(969,129206173704365),(973,3547457),(974,3252579),(976,10551785325185745502233),(977,879038377109672928293121785926),(979,15052993570294320398402),(981,12617969311018801094687),(982,3187019),(986,9335146994218279608473),(988,73450914551754191149842636),(989,3514703),(991,3187027),(992,851282596369686674),(994,8707921672962785788108),(995,972895730972352647),(997,2515308503280075497729613917339700),(999,66196436616743308373516302),(1000,129207784546474),(1003,9187564034978970435768),(1005,1139543210836074669),(1006,1008911880251637793),(1007,1116972981198831736),(1010,1090000867430719627),(1011,936862535235289233),(1015,3481959),(1019,9335169526511208620205),(1020,123705595469969),(1022,36574286156377732552261664),(1027,139104530301141),(1031,8265082710607321956496),(1033,3579060201952221806617),(1035,98416425255046),(1037,123159933567072),(1040,8855364996965891448886),(1041,1013428127618662560),(1042,8966135548799832473746),(1044,299616552525258930575983132742),(1045,1094498968963571890),(1049,73450582456316567458594962),(1055,9150404794861318774800),(1065,864778000343957537),(1073,1121523314298642585),(1077,128655343943704),(1083,1589806406348177440),(1084,1040450824424702118),(1089,7600761162795520892959),(1090,1094498968963309715),(1099,1040455773166624934),(1107,8265123235304366096417),(1111,8634085138376321482785),(1117,11437499272096421175334),(1119,819735405792378934),(1121,837749804301860922),(1123,864771402066083904),(1124,8560329705972183711912),(1125,927840490828922958),(1126,9335137998014544224463),(1127,14315123807345938333762),(1129,981864992377716826),(1131,1008886590141939808),(1134,1058460275534569670),(1139,98968060395688),(1140,1135009372759752872),(1142,977399330801049742),(1145,1044962121573064870),(1146,14362001441),(1147,8486470663288824971407),(1148,127008760782983),(1149,120410080534685),(1151,1094495119666118810),(1152,1121528813870399654),(1154,138554572750960),(1155,139104597401805),(1160,9150404801458388541468),(1178,15704998013),(1209,128656686399566),(1214,8043744286519219970071),(1215,26296202859679909463449626),(1216,16913350842),(1217,1022632166377712273343293677590),(1222,9298167937122211668057),(1226,9334831712004035788945),(1228,8707921672962785812686),(1241,9150639029324163661929),(1248,136355146842232),(1249,1040450275608486038),(1254,1139543212648317101),(1256,1094495120471548102),(1257,932325396946477086),(1258,36574286124867380446691360),(1259,864786795631353905),(1260,12322934001327489499206),(1261,119311240405195),(1263,132505379938511),(1264,3383655),(1265,2629919),(1266,2398346975798534291481),(1267,9150621011627119288416),(1268,9150593972441799458873),(1272,932357836364963985),(1273,34155069304946488477171729),(1274,1292568830941724704),(1275,3449209),(1276,3088705),(1277,1139544861915488429),(1278,3088753),(1279,4178636939804741314811721683304474),(1280,1094503917638443206),(1281,119311441690777),(1282,138551350526011),(1283,138548129259536),(1285,36574286124865180886564896),(1289,1085496717980573866),(1290,187),(1291,8560329705974331482318),(1293,1121523315976298665),(1294,8855148803293056737310),(1295,3088695),(1296,129207314825423),(1297,139104933011692),(1300,9150512907648506642489),(1301,116562259992721),(1302,41377150588621748051389470325377417416),(1303,123616834470152191827386402),(1304,837768498281513018),(1306,12987016787981636935697),(1308,14631256171),(1309,10551947470165694996494),(1310,12953501750),(1311,139102785249468),(1314,864790096045736000),(1315,10551929453568162258958),(1316,8523413693231168536710),(1317,10551974489564368805902),(1318,837771247731761298),(1319,139104596893867),(1320,1139543212648366288),(1321,1094503917571063974),(1322,123709756276890),(1324,1139547611231568050),(1325,1139543212648317130),(1326,19647258394216945615552526),(1328,1581086),(1329,7969714099905478328377),(1330,136904768463029),(1331,3514721),(1332,2892097),(1333,3481935),(1334,8486466157489234174016),(1335,119859250970654),(1338,1040449725382910154),(1339,123708950970521),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1344,309519768837001462063827255318),(1345,29319808829440772280672285),(1346,16926990787607296603275286),(1347,8302021240798932779168),(1348,3449175),(1349,2810143),(1350,26599578080260235488083990),(1351,3383639),(1352,3088727),(1353,26296534923593984359268377),(1354,7896026205551691227270),(1355,10551929459065653248025),(1357,9150593984536427307062),(1358,1094503917638443174),(1359,1139547611231617208),(1360,1139539913509036205),(1362,1116998270905163831),(1363,1094504467595583658),(1364,3383631),(1365,1058466322915647657),(1366,968388282987126926),(1367,1139547611231748312),(1368,8523328116589562314890),(1369,9150566928848098377817),(1370,1085495068646342832),(1371,1085494517078286505),(1372,2941271),(1373,9335174031209609765079),(1374,1139543212648366256),(1375,15705260218),(1376,8301958174457740894356),(1381,1103511116020621519),(1383,73450730012249808406995078),(1384,1139547611231781052),(1385,9335169526511208628397),(1387,3481969),(1388,7600878270131204579382),(1390,72846304000435343800713352),(1391,1581110),(1392,139103993151661),(1394,8892141388779454971934),(1395,1040445877024571527),(1396,1085496717980590253),(1398,65289669010057027776749704),(1399,3579060207452397232153),(1400,12987016787981905813536),(1401,12987016787981905428497),(1403,1693488165703065656),(1404,13872496542762679066649),(1405,936862532081139847),(1406,1000285777286429109445917474850),(1407,1094498969366208720),(1408,8892141388778314014750),(1409,129207784136843),(1410,1058466322848465038),(1411,72846488503903778604712080),(1412,129207784038539),(1413,931005871429744064899861381174),(1414,1139543212648317098),(1415,16979501165),(1417,26599578134329822517215302),(1418,98967590625448),(1419,1094498967956816050),(1420,139104597450987),(1423,19647258430258388293386262),(1424,123708548259985),(1426,16980476085),(1429,62870599741574576577020040),(1431,1139544856949137563),(1432,139104396075189),(1433,132506252411087),(1434,1058466323049865370),(1435,1121528814205984944),(1436,136905573990505),(1437,2292179711696996176202508521848911),(1438,134702188298408),(1439,12886204480),(1441,8080619762471717273746),(1442,1094495120404078731),(1443,3449191),(1444,1040449725315760270),(1445,120410483581067),(1447,972895731106144403),(1448,118211594494102),(1449,128108205899977),(1450,8855301946026721869968),(1451,8486488679886492393677),(1452,123709622509772),(1453,7084401006900703273116),(1454,968389382498336903),(1455,8302007728900538982550),(1456,136904298930380),(1457,864778549227216960),(1458,1085466478256726161),(1460,9187577558973267247304),(1461,1085491219147604166),(1463,9335174029561348849864),(1464,132506252378321),(1465,136905573728361),(1466,15101141152),(1467,139104060383445),(1468,12987016787981637378080),(1470,1094495120471548054),(1471,129207314784410),(1472,133605361361050),(1473,1058466322915647686),(1475,136905573990569),(1476,542282724829059680311159521433),(1477,9298276039463032750258),(1478,1080982122230399088),(1479,26599578134303431016529942),(1480,846849518089030855946956030024),(1482,130305953980587),(1483,133605361377482),(1484,10551929440923711389721),(1485,1085466478122352670),(1486,132506252411092),(1487,127007620407462),(1488,1099011915513651410),(1489,16980541613),(1490,1053962723422486732),(1491,1139544862318485692),(1494,8855450584058294812829),(1495,1062978719373934731),(1496,71032730754029767500349595),(1497,118211594018951),(1498,1121528813870252208),(1499,1544788004408262688),(1500,29319698144468883111936022),(1501,123709622419609),(1502,1020135437826175646525613670425),(1503,29319698112917294823981078),(1504,29319698112917294823981070),(1505,120410617634973),(1506,10551803340134145040406),(1508,837756402579759239),(1509,73450914556265487358607560),(1510,9187577560622870356153),(1511,1139539913509396685),(1512,1094503917571219657),(1513,129207314800794),(1514,29319698112943136233275424),(1515,16926990841650492131721238),(1516,130305752514731),(1517,6863008500583537827867),(1519,36573216146123571549315086),(1520,13577312604388730871887),(1521,26599578080272879938953242),(1522,11806479192865622130720),(1523,12987052816778052313120),(1524,9298194954326089850951),(1525,9150666051479267508390),(1526,65894353330339971014918343),(1527,9298276032309361516649),(1528,8707921672960638042284),(1529,626471413208890035630539194575),(1530,132506990280809),(1531,13208413754460270772294),(1532,10551929453568162258970),(1533,886434588447054839993682411584),(1534,5030631863957386563715866889134251),(1535,15101263953),(1536,138553096126494),(1538,123708951240857),(1539,9298240006262598221958),(1541,1116991675178483832),(1543,6715326496793754263686),(1544,124806650757288),(1545,136903761952921),(1546,3514711),(1547,98967590600871),(1548,1013428677374058641),(1549,100949475365906288218857546),(1551,1099011914909573335),(1552,1094495120471548039),(1553,123615100178952994481725446),(1554,120410080764061),(1555,123314123386405015691821122),(1556,136903225057464),(1557,118761685926023),(1558,69823804974949733793865862),(1559,114363102478471),(1560,8486430102296889712670),(1561,11437373169657520209951),(1562,3813882065134531181969828853543102339344777250),(1563,71032878391039350506381512),(1564,1040450275608510671),(1567,616567590146571189319584022696),(1568,1139547611231748280),(1569,8265069192108837552161),(1571,133605361377434),(1573,129207314825421),(1574,133605831123122),(1575,1094495120404390089),(1576,8855419053355559501905),(1577,136904298914000),(1578,11437373169657520111647),(1579,11806208974138932191257),(1580,12322888959833724805134),(1581,1121529913046130869),(1582,65894353303314524758671559),(1583,15975317252734481530905),(1586,10551893412126692425745),(1587,1121528813870317752),(1588,1040455772629491847),(1590,1121529911972389045),(1591,120410617389203),(1592,11806479192865622065184),(1593,112736502093620529255030818),(1594,9298276039463033012434),(1595,20605407258874308076646580062158987298),(1596,981886983147176070),(1597,1058470171944280203),(1598,9334867740801054752921),(1599,1085494517749383337),(1601,24181431311140196295327758),(1602,133605361148051),(1603,23879015370781403396653070),(1604,129207314800787),(1605,1058466322915647623),(1607,8634058125577939419334),(1608,2914887322415409610766),(1609,1139544862251368652),(1613,123709018054801),(1614,123708816728209),(1615,1445722007819452472),(1616,596758433233301074223644999712),(1617,9335151485171711508636),(1618,9187573052624927580329),(1619,1085497267669303441),(1620,1085496716705767594),(1621,1121529912375025817),(1623,1085496717511073962),(1624,14698102867),(1625,14697521179),(1626,123708749643929),(1627,846853145309220564801958363154),(1631,1292568831210225696),(1632,34156139369251542462447686),(1634,562165413741641321675455296180960576946210),(1635,139104597008541),(1636,8966135553199758000274),(1638,1396207697397170198),(1642,8486515704233438339277),(1643,127008761258150),(1644,113643491624268673533354039),(1645,13208332681419566997542),(1646,123709555376335),(1647,9335137998015349260457),(1648,139104395690157),(1651,138554573013104),(1652,1058466322848006215),(1654,139104933011644),(1660,14698561611),(1662,34155991687204313848217632),(1663,41210449345230768672792641907717226632),(1666,151046518514938761147261861910),(1669,105565599457344),(1670,130306826453197),(1671,827042477460455760500823244872),(1673,139104395567261),(1674,16174686381),(1675,931005871798895159290219675704),(1677,128655344189494),(1678,1139547061408858329),(1680,16913416378),(1681,1085494518957547718),(1683,1040450275608436886),(1685,132506990485703),(1686,132506990485680),(1688,76171477315286115515269330),(1689,1094504467595583690),(1690,119859250921496),(1691,1139544311555875029),(1692,1139544311555596466),(1693,119859251167286),(1694,981883686357368922),(1695,8296332496021207130562548075782162),(1696,846853145309220565352855535686),(1698,9150422813660022513722),(1700,1094503917571096749),(1701,119860593377358),(1702,129207314391179),(1703,71032730817082911062605962),(1704,9335174031206992150696),(1705,1085496717980950733),(1706,5132066197314019215469570044534936),(1707,968389381894381703),(1709,827043686533867342118183862342),(1710,4103505916690493054526937070523963172245274690),(1711,131957100331120),(1713,284753715345052498618726211606),(1714,596757829619378413292138127536),(1715,76171477315286115515252910),(1719,8670987639219748421766),(1721,12322861933837510909966),(1724,159),(1726,133053390454808),(1727,119859250855952),(1728,9297870667660967288857),(1729,8855148809893817745441),(1730,132506251952281),(1733,100949475365900790123339790),(1734,188030850195478),(1735,8265105217604838694970),(1736,217903743965704379781087436817),(1737,279798327746243231345021263889),(1738,126458468450406),(1740,126456320385126),(1741,133055940870240),(1742,131953878524016),(1744,136351925076083),(1746,9150593984536695742522),(1748,128657894359136),(1749,13208765039629923311714),(1753,1139544310817661106),(1754,119859653853248),(1755,183),(1756,711654509541597217),(1757,1040455773166362759),(1758,8486367051903113371681),(1759,58034269170230913495998497),(1760,8043645209531005018145),(1761,131956026589296),(1763,626472622208528154501192302766),(1764,74962367019223544285446278),(1765,614091105900292572028834799814),(1766,76473450479738993235148974),(1768,133605830647955),(1769,119311173255368),(1774,8302021239699354034383),(1775,193),(1776,8302021240799134081227),(1778,1094503367010066638),(1779,123709487841433),(1780,1058448728246075526),(1781,8671010166567827783815),(1784,118761685377159),(1785,16912449600),(1786,9187573055923462799541),(1788,1008911880251736097),(1789,8855364983771751915550),(1790,102266997989522),(1791,19647221536757595215470614),(1792,123159932829755),(1793,4381461043096104420541146531512456),(1794,96723215973969593341706272),(1795,2064602),(1796,12550848566),(1797,8782716688776668839248514517295126),(1799,8264961087019841667105),(1800,139104396075196),(1804,1292580927314640918),(1805,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129e1ef82d90fb9 0x90c14f861b0502 0x17743d7879d07da 0x2a3c53587d51ab6) (w 0x14d45f481af0f92 0x48c2fa85a30dfa 0x150e02282510342 0x1f542ee83ed00f9)) (q (w 0x12fc211854f151e 0x1a742a180a913e2 0x13fc1be84910246 0x32942fa847d0b66) (w 0xd0203ec981003e 0x132c482834185b6 0x1f42608aab0a6a 0x48c3be83cd046e))) (q (q (w 0x260423e861f11d2 0x2dcc14f407d8bea 0x1dc03e8018879b 0x304c2cb858b0aca) (w 0x7c36483cc80ef 0x18fc379407d86ea 0x16cc27f807d13be 0x7c69986c9047e)) (q (w 0xdd425086550bd2 0x1f64c085f508fa 0x186c31f847f1aa5 0x1fbc37989810bea) (w 0x6845f481af0f92 0x13fc00f86c9047e 0x17d44c0847d0b66 0x316c02a45438a6a)))) (q (q (q (w 0x16642a185ed0d66 0xdd42d9801f0d92 0x15942c5877d00ee 0x17d44c08c1308fa) (w 0x30bc5a5823a8a87 0x1dc03e861f0a86 0x1644609877d08fa 0x26042fa858b0b32)) (q (w 0x1b0c28040778aca 0x2d5c1458d330832 0x16dc210859d09ae 0x1f624182910e3e) (w 0x214a262c6c90989 0xc145f181d51582 0x8400c83ed09af 0x29941b98369065a))) (q (q (w 0xa7c5f4861b0de6 0x13fc26285e90bda 0x16742db8c4b02b2 0x159420d841f08fa) (w 0x1524120807d0d92 0x7c2fa898100ee 0x99c3a387f48a03 0x51421284cd0076)) (q (w 0xd542748b790bba 0x91c12486f306e6 0x1f5423f86070c36 0x1f2454787570fde) (w 0x1b7c08781fd0f9a 0x1b241bf85650746 0x1ee45f481a10a6a 0x1dc2a4824100fa))))) (q (q (q (q (w 0x14045b081230bea 0x7c4c084c50bd2 0xda427f83cc8077 0x17a401d802118da) (w 0x1ee43648565098a 0x1dc120807d0a02 0x152400f85f51302 0x10846a48cd48077)) (q (w 0xa4438f807d0b3a 0x6943b5407d8906 0x2d844c085f508fa 0xfb41ec84d684cf) (w 0x4040ac801907be 0x312c2c68b7f01de 0x260403b856516c2 0x99c2fd803b0bea))) (q (q (w 0x1dc2a4807d17d2 0x4062fa8981003e 0x17b45d88a1b0881 0x2d845bf847d0202) (w 0xec4c085f5003e 0x3b41f4830e8203 0x145435a803b0b6a 0x1524080859d0a82)) (q (w 0x6400f85f500ee 0x99e50388388203 0xfb41b4caef0609 0x48c29a837f0996) (w 0x1f423485170b26 0x17d44c080770a92 0x1de00c8101003e 0xd0434d82d711d1)))) (q (q (q (w 0x118c00c8077120a 0xee01d810108d2 0x1df45cb847d0a05 0x26042fa801f0076) (w 0x39c11886b68077 0x12242af85b5102e 0x1de5cb851b1856 0x8418287dd0669)) (q (w 0xd2c0e68407020e 0x34b45ce86f904ce 0x1dc3be86370252 0x7c2fa89810076) (w 0x48c38085ce80fb 0x4dc5fc819f0b36 0x73401083051686 0x1dc3be86f90696))) (q (q (w 0x56400f89810076 0x1ef43a285f50b6a 0x11bc23684c10956 0x9c01a803b0bee) (w 0x11f421084890462 0x7c2f686b50d8e 0x17d44c084830a6a 0x48c3dd8c1a8203)) (q (w 0x119423f85df0fe2 0x241408081298c36 0x11bc03b877d00fa 0x68432685b50a6a) (w 0xec24185ed0bee 0x1ad436384210d92 0x17d44c0847d003e 0x1dc094877c80fb)))))) (q (q (q (q (q (w 0x17dc0d0853508de 0x108401d84830bda 0x260423e801f0d8e 0xb543ee41018bea) (w 0xdf418288e917f2 0xdfc1ef83ed058a 0x1dc3be81fd0032 0x7c2fa89810076)) (q (w 0xda41bf41298246 0x4a4010836f07d6 0x1d145448b470b2a 0x132c60d87bd0f6e) (w 0x1df42ef80250246 0x56429a846f00ee 0x120c2fb81a10b6a 0x11f436384210d92))) (q (q (w 0x7c37c85f51302 0x17ac01041cd8076 0xc140e281190216 0x165401c8083039e) (w 0x1ef43db8745168e 0x1304233845b0956 0x1dc3be86f9039a 0x16d40ac853508de)) (q (w 0x108401d84830bee 0x260423e801f0d8e 0x36c0aa41cd8bea 0x4040e64047808e) (w 0x122411886530bd2 0x260400f86b50bda 0x34b203ec07d0bea 0x1f448286370126)))) (q (q (q (w 0x1ad436386c90842 0x17d44c0864d08fa 0x4e203ec01f0076 0x1bd2049c37f09d2) (w 0x7c03e86ab1bfa 0x17fc2c3407d8076 0x41c2ef82670246 0xec25584b30982)) (q (w 0x2604241853508de 0x11bc04940db8bea 0x17d44c084830a6a 0xdbc02340938246) (w 0x2412023c0bd024a 0x133426582670bfe 0x1dc3be81230126 0x120c29a801f0076))) (q (q (w 0xc12049c5f51302 0xd145cc80390392 0x116c61481d501d2 0x24c2ef85e308ce) (w 0x1df406d87bd0e8a 0x17d44c0803b00ee 0xdfc1ee8159003e 0x2fa431885168127)) (q (w 0x260401d80770efa 0x24c05ec01f0bea 0x1084364822f008e 0x10ac35886b7104a) (w 0x11f400f803b00fa 0x16d44c084830912 0x13ac13340478bea 0x321c09180890bbe))))) (q (q (q (q (w 0x1df41bf88531026 0x56429a846f00ee 0x1b1c0be83050692 0x17b42fb80ed0d6a) (w 0x120c2da80471ba2 0x7c01d85f51302 0x1f41b7828680fb 0x384073803b07ba)) (q (w 0x3b435a86c70842 0x11f400f85b5008e 0x542049c5f51302 0x20c12285e30252) (w 0x2fe40e2860703aa 0x1edc3a28a89168e 0x39c0ac80db0f7a 0x1b2432985e901c2))) (q (q (w 0x37442f685f70342 0x1ad436384210906 0x8408c847d01da 0x11c0be83050126) (w 0xec03b877d0b6a 0x38600f85f51302 0x1e8440984091111 0x1ef41bf807d0e8a)) (q (w 0x24c01080db01c2 0x17b436385f70842 0x5f46e886b5060a 0x564023834901da) (w 0xec03b877d0b6a 0x2604241847d003e 0x43c2fd40478bea 0x36c3db8a890aaa)))) (q (q (q (w 0x13fc01d80770efa 0x11c28a8421017a 0x2604241847d003e 0x181203ec37f0bea) (w 0x1be418a81a10c36 0x24e01d836f10c6 0x24c010811901fd 0x2a245a38555020a)) (q (w 0x2f403e80db0f6e 0x11c27f85150842 0x7c01d80770efa 0x17d44c0848308fa) (w 0x10844c08bb1008f 0x1f62fa801f0a2a 0x298429a84e916f1 0x28d4133807d13e2))) (q (q (w 0x1f5423f8d53120a 0x10843e48a8f0fde 0x13fc28a88130a9e 0x11c2db85b302b2) (w 0x1dc3be81230ade 0x7c2fa89810076 0x1e8a03ec61b06fe 0x1f24121849714d6)) (q (w 0x153c14f8b3b1626 0x14d426585b309fe 0x11940d089051706 0x1f4318863708be) (w 0x168c37e869d0c36 0x1df4091856f008e 0x17d44c0803b00ee 0x224a03ec37f003e))))))) (q (q (q (q (q (q (w 0x2722049c87d0e02 0x14d45bc876d0bfe 0xa2a05ec5dd0076 0x4ac26080bd004a) (w 0x24c0f685cd0bba 0x2a3c0b8817f0faa 0x13fc409854f060a 0x16dc2d9861f02b2)) (q (w 0x1dc3be856f008e 0x7c2fa89810076 0x19ac3638420804b 0x132c48286930de2) (w 0xec4c0801f0982 0x153c0f68bb6817b 0x16cc0b884ff0126 0x17d457783050b6e))) (q (q (w 0x8b420c40938ade 0x30dc5a5861f185e 0x24c26080bd0a6a 0x1df4091807d004a) (w 0x17d44c0803b00ee 0x961bf8047003e 0x2dc2a781410aa9 0x8243a58a8913ae)) (q (w 0xc143de87b707da 0x14d408389f30352 0x13ac0c5890504ce 0x56427f8515173a) (w 0x16dc2d984c103aa 0x1df401285df0bc6 0x17d44c0803b00ee 0x961bf8047003e)))) (q (q (q (w 0x2fa42f684c50c1d 0xec03b877d07e2 0x11c00f85f51302 0x96c116407d8846) (w 0x1ddc5818bb10c32 0x17b4500862b0832 0x7dc5e083048127 0x13045158083014e)) (q (w 0x2e0c25f89df180e 0x145404985f70422 0x16dc2d9861f02b2 0x48c2b78423008e) (w 0x1dc3be802500fa 0x7c2fa89810076 0xd64603402586fe 0x2e0c25f89df00fb))) (q (q (w 0x145404985f70422 0x108c2db85b30c3e 0x17d44c0803b00ee 0x1f2053c047003e) (w 0x1f64c084bf0972 0x10dc018810d1459 0x1dc108807d180e 0x16cc28a89810076)) (q (w 0x11c2fa861f0b6e 0x8ec474407d803e 0x19b46178aab016f 0x1dc108807d13be) (w 0x145430f85b70076 0x17d400f80470b66 0x134558407d9302 0x1f42f684190126))))) (q (q (q (q (w 0x187c2db8981003e 0x1aca03ec0470bea 0x54c47486c9064e 0x1c6c50d802b006a) (w 0x24c5818779045a 0x7c2f68d490832 0x16dc012803b1302 0xae02385f50c3e)) (q (w 0xa9438d87d70cfd 0x111c20d86550127 0x944c0803b00ee 0x17d400f80470b66) (w 0x1bda05ec02b00fa 0x7c474863f0d92 0x29401c40db8076 0x2cac13340398242))) (q (q (w 0x552052c0830112 0x2942d781050122 0x11401c8305030e 0x354c25280db04a2) (w 0x24c38d841b0942 0x2f432a8779054a 0x260401d80770efa 0x187c0538025003e)) (q (w 0x16cc27f85b702b2 0x1f429a85f5008e 0xec37a40398056 0x17d402385b30d52) (w 0x69438d4045803e 0x944c08039008a 0xfc100814e8073 0x125420886348123)))) (q (q (q (w 0x13342ed80938956 0x48c0f7856b0ace 0x40c04882670406 0x41408c830502e2) (w 0x3054533854f0aaa 0x168c1d186fd0f76 0x260401d80770efa 0x13fc30f85b7014e)) (q (w 0x7c02385b30a2a 0xdd403e85350bea 0x941b7802106f6 0x1fc459c847e80fb) (w 0x29c01d804500fa 0x17d402385b30d52 0x260401c865d003e 0x8e405b4039808e))) (q (q (w 0x17d430f8039046e 0x32ac00f4039808e 0x260203ec0250076 0x16dc01c806f0cba) (w 0xb12048c5f5008e 0xdbc13080190f26 0x1f40078091008a 0x1c01580251302)) (q (w 0x16dc01c806900de 0x2e1a012c0470bea 0x1bc012865d0d52 0xec2db85b30072) (w 0x11c00f85f51302 0x3e45f98972804b 0x357c03a861b0c66 0x17546d484a11882)))))) (q (q (q (q (q (w 0x16442cb8c1306fa 0x1594511865f0b32 0x3cc4738b871576 0x1b1455f83610006) (w 0x1792015c01f004a 0x35541ee85b70ebe 0x17bc19c849f0942 0x11a431c863316de)) (q (w 0x2aec6768a231882 0xc07988e7170e 0x943628abf06c2 0xf5a015c02b003e) (w 0xde41b68a4d0692 0xc07988e70056 0x7c6768361157e 0x317c454402b804a))) (q (q (w 0x2e3c12787cd10aa 0xc5c0ac84ff0aa2 0x23ec2db85b30192 0x7e4700819c8073) (w 0x296201dcdb51a6a 0xfec17a8791052a 0x36d4087803b1526 0x193401c8d351a76)) (q (w 0xde41b683d70646 0x33b41d4836106aa 0x2d846098565047e 0x19bc5c385030efa) (w 0x7c3628a230056 0xd6c58f4039804a 0x43c1ef8db50076 0x33b41d48d3b0032)))) (q (q (q (w 0x34d452c82f50efa 0x11a4210853b0b66 0xe46aa864d1882 0x2e1c609850316c2) (w 0x1b14511802b0cde 0xe66db8025003e 0xcac53283530625 0xac33480391aa2)) (q (w 0x941b08a2319da 0x374c35a401f803e 0x2c5a012c6cd01e6 0x9601288e71822) (w 0x153c3d58ad908e9 0xae2a78c310aa2 0x24ec01cc70d1335 0x4463c403b803e))) (q (q (w 0x2952007c00f0016 0x13d4065401182f6 0x32744118b5909d6 0x32742728822808b) (w 0x1c1c44e4045808a 0x252c0438952808f 0xcb40a74075929e 0x4c465407d82aa)) (q (w 0x5840b1887c8027 0x2e1a043c725125a 0x15cc5de40918d8a 0x254c62b8870814b) (w 0x19a4403863a814f 0x2f65a38bf6816f 0x32e48581e5106d 0x36e4a281e51085))))) (q (q (q (q (w 0x337a070cbdb1225 0x76c44640e985b6 0xfe434440ff9162 0x40e04e8b588203) (w 0x2b3a083c2251281 0xcac6a8410f8012 0x2466768a9f0122 0x157a090c5ed1ba1)) (q (w 0x1992092c5110afe 0xa4421041298cce 0x115c29b412b8e3e 0x50650a89248273) (w 0x58600c83e51b69 0x31642b289d11285 0x7043b18a6b1782 0x5ee28d8bb282c7))) (q (q (w 0x58c26680991075 0x252c5b1889f0106 0xc452981611282 0x6ba0b1c359005e) (w 0x1ecc613847709a6 0x6bc00f85b8833b 0x130c62c87b71512 0x24942178169033a)) (q (w 0x252405c890b07c6 0x56465888c5127e 0x54322808302c6 0x250c2d18b63113e) (w 0x5ec53689411296 0xbc0188a5302c2 0x33e4643416386b2 0x13fc0cec5b502b2)))) (q (q (q (w 0x227c04184c70343 0x6820d2c17b1286 0x5ec536889f0106 0x2d8c0b083591282) (w 0x686017803114a6 0x67644f80830339 0x2f2410784c10bc9 0x29ac2db885d18b2)) (q (w 0x16bc3b1846f0216 0x6a644f81c1190e 0x7c3db80bd12a5 0x1fa423782430966) (w 0x6a40ac842f0b6e 0x231449f8b9d129e 0x250c44f894b002a 0xf8c0ce8515124a))) (q (q (w 0x15940d080b91216 0x29b40b18947034a 0x1a7404183591282 0x250c5b1889f0c8a) (w 0xc4529816102f6 0x126c0e240b9805e 0x1f343e4874514d6 0x241c50240bd8aa6)) (q (w 0x253c27f88290d72 0x11c46258953124a 0x163c5dd859707c6 0x42c08c885d1216) (w 0x29b42f18565017a 0x250c44f83f11282 0x2f60ea8a531296 0x2e405e80990fb9)))))))) (q (q (q (q (q (q (q (w 0xc45b1816102f6 0x231a017c083005e 0xbc2da806902ea 0x14846a688c68173) (w 0x16da05cc02f0172 0x14842da406d80da 0x1b6017806d118e 0x2f6643846f0c3d)) (q (w 0x37e44298c4b1969 0x250453680bd03aa 0x17f42a4889f0106 0x231c2908a21118e) (w 0x2e4036815900d2 0x2812036cb3f005e 0x24945538a450ce2 0xca418682bf04a6))) (q (q (w 0x2e8435b8a49015e 0x231c2908121166a 0x1b44a585ed1612 0x1b659f802f0a92) (w 0x2c244638121188d 0x1b44a1802f0bda 0x39c51088f6815f 0x146c0178069118e)) (q (w 0x311c057806d1286 0x242017c06d1286 0x794458406986c2 0x226a036c94f1096) (w 0xa1426840918196 0xa1441640af9076 0x2be05781e103ca 0x108205cc4870a0d)))) (q (q (q (w 0x16ca05ec4e117a2 0x32e627851b101e 0x22d20b0c5151441 0x2bea0b1c87103c2) (w 0x277c6e5419d805a 0x696547854e8343 0x1ae243806b0cb1 0x33f20d4c23f16a9)) (q (w 0x9fc32141c985a2 0x139c0ce41cd88d6 0x2a3c3cd871c839f 0x35e445a41ed8f9a) (w 0x305c608890083ef 0x1a6415a829283fb 0x32a423d866b0cda 0x84c022420189b2))) (q (q (w 0xa61f28028808b 0x353a104c56d0b99 0x2cc0a24211809a 0x8961e38ce08167) (w 0x8de213856d0aa5 0x6ca014c0291205 0x18ac50b41b38ae6 0x423b42398552)) (q (w 0x1dbc3d684311a1e 0x172c6ae88cf0c6a 0x17742ed8be70aea 0x1e645548ad714ce) (w 0x626587910f2e 0x23ba11dc7c3196d 0x386a127c3dd07d2 0xb043a4425183be))))) (q (q (q (q (w 0x1ca4570865900d6 0x219437f88730cde 0x237425d85571896 0x94e4308b5908f6) (w 0x21842068de1172d 0x21840c5825304e6 0xf9469a42538af6 0x12a42c0844b0032)) (q (w 0x13bc099426184a6 0x160c2bd858104c2 0x19ac1778aa68267 0x102c702885c84c3) (w 0xa1e0ea82c707c6 0x216c63882dd10b9 0x1b8440f879b050e 0xa427788730d76))) (q (q (w 0x15943b281d504c2 0x186c2c188710b02 0x19ac34c82c7013a 0x4cc2bd8b7116b2) (w 0xa742ab8d30813b 0x16042c1871101ca 0x27604e81330af6 0x75442e840114fd)) (q (w 0xa4c2f283e907be 0x26642648481072a 0x1ae432a8aa70752 0x19bc39482cd0bda) (w 0x27443984ef120e 0x12a4099857b0aca 0x2d642c1887104a6 0xf9442b409d8b02)))) (q (q (q (w 0x1a2a04ec09d10d6 0x34d2072c6e307ea 0x35f404e886b00ee 0x354c3dc409d942a) (w 0x294c01441338bda 0x16f42df88ce84a7 0xa1e191802884c3 0x1da148c82b0051)) (q (w 0x2244874295817a 0x2244bc429f906e 0x3c42da42a9909e 0xc079830f01da) (w 0x2042f140f1957e 0x42404e40818442 0xad635b8028813b 0xba2160c3d105e5))) (q (q (w 0x2246c5409d813a 0xba610a801085bb 0x26a087c10f0051 0x37e4177c8530332) (w 0x190c13e815685e7 0x220c4a041cd839a 0xc3627585e484fb 0xc4e41881e11059)) (q (w 0xc4c0fa81e510a9 0x17b41738bca83eb 0xc564d989bc8627 0xa2191cbfb129d) (w 0x146c0144329954e 0xc1e1838028865b 0xa219cc6cd0051 0x1ac401443418d66)))))) (q (q (q (q (q (w 0xd2e35a8028868b 0x1b621a9c5ed0051 0x1a742f943598d3a 0xdb6354802886d3) (w 0xa21b7c6cb0051 0x145401443738a22 0xde628c802886eb 0xa21bdc69d0a4d)) (q (w 0x147c014437d8a42 0xf3635680288747 0x1f921ecc6c70051 0x1a742f843dd8d3a) (w 0xfc65c0802887d7 0xa21facc750051 0x288c014406580ca 0x101e403802887f3))) (q (q (w 0xa2067c0cf0051 0x34dc01444099a62 0x10c650080288817 0xa221bc7b50051) (w 0x313401444419ace 0x119e6998028888f 0x13ba0c0c1810051 0x1a7468e44698d3a)) (q (w 0xa7614e802888d7 0xa2236c4dd0051 0xd24014447189c2 0x11d641980288693) (w 0xa223fc7770051 0x2f34014448191fe 0x126e57f8028892f 0xa2252cb8b0051)))) (q (q (q (w 0x308401444b99796 0x131660f80288987 0xa2263c69d0dad 0xd3c01444d195a2) (w 0x134e69c8028869f 0xa226bc8250051 0x311c01444dd968a 0x139e627802889c3)) (q (w 0xa2274ccc90051 0x1064014427984f2 0x13be64280288833 0x3482280cba10051) (w 0x112c01445118d3a 0xf2e34e83ca8897 0xa228ac69d1b35 0x2214014430b8616))) (q (q (w 0x14666d980288a2f 0x199a28dc69d1b8d 0x3724014451f8d3a 0x149e6e880288a43) (w 0xa229acde50051 0x37d40144543972e 0x15602a80288ad7 0xa22b7cc3f0051)) (q (w 0x2a740144581955e 0xe861d080288b07 0x9ca028c69d00a1 0x10ac01442738d3a) (w 0x5ce34e81728857 0xa21b0c3610051 0x2dc014407780ee 0xf261e48028816f))))) (q (q (q (q (w 0x102246c69d0919 0x149401440418d3a 0x93612680288a4b 0xa2012c0250051) (w 0x48401442838506 0x2f605e80288243 0xa2017c02f0051 0x2df4014406980d2)) (q (w 0x49609280288b0f 0xa2065c0cb0051 0x1a74094416182c2 0x5ee0bd80288253) (w 0xa2099c1330051 0x7440144295852a 0xa6189802883a3 0xea189c83f1075))) (q (q (w 0x266a2c6cd3b06ba 0x6c22c7c98f0ada 0x2f520c6c733031a 0x285424641b18996) (w 0x164e51e890a8b23 0x24222cac41b0b41 0x5c452a4597942a 0x199427b417183fe)) (q (w 0x2e9421080770af6 0x150c273832d093a 0x139e7078592893b 0x189a27bc1f90b25) (w 0x75e43d81eb03ae 0x7ae26f819909cd 0x75e0f581d710b1 0x24541f381711a75)))) (q (q (q (w 0x21641f0890b03f2 0x242a0fcc1d703d6 0x78c0f089150582 0x21640eb81f91136) (w 0x2420ebc1d503d6 0x75e26f81d715be 0x2b7c48581db0b75 0x137c04841f990f6)) (q (w 0x16ea048ca3d03d6 0x24442c890b03c2 0x1bfc174891283d7 0x75c49181eb0042) (w 0x13dc48a41d783f2 0x246048885903ae 0x331c48986ff1245 0x1fe423180bb1786))) (q (q (w 0x13ac29d80450292 0x27e458541d78f0a 0x11c4485840107f6 0xa0c06783a907a2) (w 0x13ac48e81d70042 0x1fe41e2809109ea 0x1e142c880450292 0x2ea067c2130bca)) (q (w 0x165a05dc5e316ea 0x2ec39341498e1a 0x226a05dc21507a2 0x288447d84ff01a6) (w 0x242c20080f10906 0x16c42c89210176 0x2ee01081491226 0x7fc18b83c30699))))))) (q (q (q (q (q (q (w 0x120c48584010022 0x2f0c61282e909fe 0xf140a489130176 0x46490809100b6) (w 0x30942878de119b9 0xb3403b40bb9786 0x2ec010848d01e2 0x382469d40118022)) (q (w 0x226a008c0110177 0x52602d80910c52 0x2f20ebc0890b75 0x109c27f89191896) (w 0x159402d814917be 0x150a0a4c89b0b22 0x5245ac81eb88fa 0x2f0c68d41498b22))) (q (q (w 0x18320fcc591065a 0x16c2cf8bdf0836 0x21640a4853503f2 0x226c2c8890f1242) (w 0x33c41b80bb02e2 0x33c41b81d70022 0x29da05dc011121e 0x7c0088149841e)) (q (w 0x5c610a82c08023 0x1f3c1b68bcf1a35 0x1c3425089130e46 0x179405d8bbb0982) (w 0x243c48480910bc6 0x248c067829f0b22 0x137c44d80110852 0x169470d41d7803e)))) (q (q (q (w 0x75c1078859062e 0x243c49080910a92 0x226c00880cf106e 0x248c0b8890b09be) (w 0x24720ebc01f0852 0x38141d482d11c22 0x1d7448d879107f6 0x12744898a3b0e12)) (q (w 0x24405d84010bbe 0x33c14f88371212 0x242c26f889b0022 0x10a4491859102e2) (w 0x460eb805b003e 0x16c008820f1bcd 0xf94464401183ae 0x33e70480108177))) (q (q (w 0x8941508b0d157d 0xce40da88e70e52 0x1fdc00c4171856a 0x36a41d38662836b) (w 0x186c0f785431382 0x277c2768b71101e 0x34b43ed86950982 0xa8435c81b50652)) (q (w 0x8945d183cf054e 0x19dc20387291a26 0x89400f41d786c2 0x37e20dac1b503df) (w 0x7e60ea808107da 0x8ca0ffc27303ad 0x16c52381530802 0x20c0298bc9152a))))) (q (q (q (q (w 0xb142da855d051a 0x9041c081f907da 0xea41e5823d066e 0x4a43ed83d5078e) (w 0xa8432b860b0c12 0x14f42a286b90d2a 0x2c64696851f0842 0xa9c0ff81b50cee)) (q (w 0x640eb81ef098e 0xbca0a9c05100a7 0x33841ea83cf1af2 0x75e6958d22836b) (w 0x22720f7c3cf19c1 0x24b44978d8f1506 0x7e619b805b10fa 0x186c0ffc35d0ff9))) (q (q (w 0xec55f8db5157a 0xe1c0f781b500a6 0x34545fa42159a2a 0x19dc50a893b03fe) (w 0x7bc0a08215036a 0xf1c00f4141842a 0x54c33b814109a2 0x293c1948abe8283)) (q (w 0x23c1538ad3078e 0x50435c80530cee 0x23c1e3801f02a6 0x1ca2047c1410d72) (w 0x23e33b808f0752 0x506198803f02ad 0x12fa0a9c45d10f1 0x6d605482c517b2)))) (q (q (q (w 0x132c662852f035d 0x149c27041ef951e 0xe84262421588ea 0x2efa112c2150522) (w 0xd4c5d28ae70982 0x2472119c5b502b2 0x2f5426084cb0c82 0x11f432689150a06)) (q (w 0x111448785ef0896 0x158c5ae84230876 0x11bc112832d0122 0x90626185650a86) (w 0x2de448e86650041 0x150c241847d121e 0x33c48a84c30aca 0x1d743ea80091686))) (q (q (w 0x3824097889b037e 0x56412081050122 0x2472141c32d0b6a 0x165448783a516f2) (w 0x17bc1198ae71a1a 0x1f545df84c10506 0x6fc067875d122a 0x49c097889b1686)) (q (w 0x15947048241020a 0x244004817b0986 0xcb42da8159044a 0x108423e8d1a825f) (w 0x161c1a5845d0a82 0x13bc07380ed0ac6 0x16d4038812f117e 0x20da097c32d0a86)))))) (q (q (q (q (q (w 0x33c0cc887b1b26 0x7c54d417b8122 0x243445e8505044b 0x2424097805b0122) (w 0x692119c4cb0ba2 0x2bc414387d51536 0x105c24a847f0a1a 0x1ecc3e184770922)) (q (w 0x12c469f846f00ba 0x24448688bd13b2 0x1914097805b0b46 0xd4c26586810ba2) (w 0x1f541128b7880bb 0x8cc48c805d1552 0x1762e8812f0122 0x8e4633827109b5))) (q (q (w 0x7020d2c56b1202 0x1efc0458d411516 0x1e9c467842f0e76 0x248a112c113022e) (w 0x14a42e284210496 0x177424c84c1044a 0x22f448b82ab17ce 0x16c2d18091121a)) (q (w 0x8961a98d53025e 0x19a420381d70841 0x12e20ebc3531aa6 0x1b841fa861b083a) (w 0x13fc28086b903ae 0x1f6454789f70a9e 0x248454d82250faa 0x16c1a98133034a)))) (q (q (q (w 0x6962e884a9025e 0xfe20d7c52d035d 0xb7c47542258cd2 0x13042668299106e) (w 0x841128a9b0a0a 0x17448e81a51232 0x24448688bd0ba2 0x4bc02d81131212)) (q (w 0x894569819a80bb 0x66e334872903ae 0xb1c0cd87011245 0x20dc14f890b02de) (w 0x12a46c281990436 0x21ec09781b7062e 0x24720b7c909019e 0x17448a816f02f6))) (q (q (w 0x4bc0db83171212 0xdf43e0872c80bb 0x197c35c85010682 0x245426580f90cc6) (w 0x9e4490829d0322 0xc5c048891d0042 0x186c1a9854b036e 0x16c21389190862)) (q (w 0x24602e8423025e 0x2cf40048ae904bd 0xdd4223850109ae 0x2446a9862d0842) (w 0xd4c129843104ea 0x17421184271232 0x7f2004c12f00b6 0xb5c63380b1065e))))) (q (q (q (q (w 0xd741fd405d85b6 0xefc1d989548123 0x24453482aa8163 0x5be260868481f3) (w 0x1b9a0bdcdbf11ad 0x30620c8c5511522 0x26344e7419b89ca 0xc1e68c92834b)) (q (w 0x85c1ba89df05e2 0xb401a8b05033a 0x7f66db80eb0276 0x2c605883bf1249) (w 0xd4582827303f9 0x36dc075813b005a 0xea414d810083fb 0x1c8c3938b690cbe))) (q (q (w 0x22c444f83971802 0x83c50a868e8203 0x1d1408285e303aa 0xffc50a858c8437) (w 0x1e6c10d894501b6 0x19206dc6891016 0x339c6e1872307ca 0x197c3918e0680cb)) (q (w 0x17d2032c06501b6 0x641f281b50e46 0xd40198065058e 0x4040ce84c1180a) (w 0x94c602819d0982 0x12fc20f848f0066 0x4ec01a802d000e 0xdec291841d0a7a)))) (q (q (q (w 0x4dc0fe80eb0a16 0x13f40ce40659b6e 0x10746db813b00ca 0x3ac0fe8523083e) (w 0x14f458c8e0680cb 0x3ac0fe80650a46 0x1c24784be80cb 0x4ec032802d006a)) (q (w 0x7f4291841f1b6e 0x2854537406581d6 0x4062c4855081b7 0xf0403141b58ada) (w 0x36940fc81010416 0x1c3450a803b1a76 0x14fc02d84ff020a 0x4dc032819b0a46))) (q (q (w 0x1a43888db70982 0x3ac0fe850b06f6 0x36dc09d819d01b6 0x502031c0eb03fa) (w 0x25120a0c20513f6 0x6d64cd898f036a 0x6d40318a151035 0x14fc08280690282)) (q (w 0x107c24780db0a7a 0xd425f80070a46 0x66c0ce84c1005a 0x142c1bd813700ca) (w 0x3ac09d805b03fa 0x26a2031c4ff1b6e 0x55a034c98f0dfe 0x170c1aa88930416))))))))) (q (q (q (q (q (q (q (q (w 0x2fbc4e781a50322 0x298c0c841418dfe 0x6d42b6861d040a 0x4140a089931336) (w 0x2da40348ce700b6 0x123c12980db00c6 0x13fc0ce84bf0982 0x9c01a8033000e)) (q (w 0x107c20e837b005a 0x73c291853d0a7e 0x7f4032850b0336 0x36dc075813b026e) (w 0x3ac51587e6806b 0x18e01a83730ab6 0x234c1f2870d1185 0x49c00c80eb0146))) (q (q (w 0x28544614065806a 0x12fc24388d30e1a 0x156c075812700ca 0x19343914065806a) (w 0x74c5c6406986da 0xb1c69a8d7f0076 0x36e32b82c50cbe 0x2c54269832503a1)) (q (w 0x36c5ec82b30502 0xf7c1c180691542 0xdcc3e389df0b02 0x9c031881b0bea) (w 0x108423284bf0066 0xdcc2ad802d042e 0xf9401a85590f8e 0x36dc03281350032)))) (q (q (q (w 0x2e400c402781d6 0x9e02880268067 0xcc11682310cb9 0x9c5828483005a) (w 0x9e01a855b01d6 0xcb2019c3e5124d 0x1034013803504e6 0x205c0014027804e)) (q (w 0x377425e4063805a 0x156c031838500cb 0x230a031c027006a 0x86438680ad07ca) (w 0x2e0c46e88d31046 0x36dc09a80350ab6 0x3ac0138063005a 0x1a425b865c80d3))) (q (q (w 0x3ac016822d0462 0x1441b9402d80c6 0x2c1401384bd0316 0x18c01a855b005a) (w 0x28c032840c805b 0x9c01680190172 0x9e6bc80350ab6 0xc4c080f3061d)) (q (w 0x76c08c8dfe805b 0x50c09c8144806b 0x2b9414c40638932 0x22dc2608a1d1662) (w 0x1962b682090bba 0x1a64ac81191b19 0x9e61c80271385 0x1914056c3e506ed))))) (q (q (q (q (w 0xfb445040b98032 0x2a5c1c48c3281b7 0xfea075c35b18ae 0x25740f48bf90712) (w 0xd46198881050a 0x3ae49f80eb10be 0x11e409ac70d12b5 0x4de0138a0309b2)) (q (w 0x1f343a28bc50065 0x326a09cc1190eb2 0x1594059414189ea 0x24fc2ef804906b6) (w 0x29ac25684c107be 0x9443b087630ea6 0x50441e808903be 0x103c142885f013a))) (q (q (w 0x57c64840498822 0x2240ec83e5124e 0x25640ac82fa8167 0x1bfc09c89e512b6) (w 0x25a449f885f077a 0x75410e82190686 0x1794653869b0532 0x2cc41e84f505be)) (q (w 0x2e44b080491102 0x1ae435d85008093 0xd0c4b481ff0a1e 0x1a6414c89670c36) (w 0x2e44b08bb50d36 0x13b42878b888283 0xebc4f2885f0282 0x7740db83df127e)))) (q (q (q (w 0xf94493815f05be 0xf9449381351102 0x2cc41e804912ba 0x77409c89591102) (w 0x2ce024895d1102 0x249a09cc3df127d 0x13e20a0c3e50e02 0xadc02e854d02a6)) (q (w 0x2cdc1d282df0566 0xea4708405d8cd2 0x4f40ff41538122 0x1a54708861b0752) (w 0x104194413d8cd2 0x1744b3813d0566 0x25a433483df127e 0x2e44b083e50282))) (q (q (w 0x17605980490952 0x257402e81e90271 0x319c4b340498092 0x1e24075835506ba) (w 0x1d643e6879b0e8a 0x24fc01389590232 0xd4c01e80bc80bb 0xe1c02e80410167)) (q (w 0x1244ab80b912c2 0x4dc4ac40b98066 0x27942b2885f17c6 0x249c0af805d075e) (w 0x2e444081db07ca 0x1244ab840f127e 0x354c14a404987be 0x124478405d86a6)))))) (q (q (q (q (q (w 0x2e61f688f08093 0x11aa024c0491142 0x9c3348665063e 0x4de1968a2081d7) (w 0x2f4c493860312b5 0x4640df815907ca 0xa2c0b089de82af 0xf94493870d12b6)) (q (w 0x79c110895c8337 0x7540cd809f107a 0x36343e6874502ae 0x25641f688a10232) (w 0x186c17c883c82af 0x12ac30080890982 0x1f2453587ef0966 0x104420781191b1a))) (q (q (w 0x1244af8959082a 0x2af40a089688337 0x255c0cd80da8283 0x277c06540db82ae) (w 0x101c52882df16e2 0x25a44ad81410cd2 0xf9449387010e1a 0x55e30d814181b6)) (q (w 0x259a0cdc70d124d 0x2054373819d803e 0x18042b889e10aca 0x256c19681370282) (w 0x36c1f281570336 0x1244af8415081e 0x249a019c0330e0e 0xcc47840498e0e)))) (q (q (q (w 0x36e1f288f08067 0xcc09c835d0339 0x23c405688f101b6 0x217c101895c8067) (w 0x6cc2b2856d1142 0x104c207854f00d2 0x4dc09a413992b2 0x4d647883e5124e)) (q (w 0x4d609a80db06ed 0x259c5fb8ab90271 0x258c20a840f003e 0xf9400f41418066) (w 0x1f243f78bf712ce 0x4d405c88a100d2 0x257c4788415081e 0x122034c03312c6))) (q (q (w 0x1a6034804981b6 0x2e66258b5900ed 0xcb43dd89d912ba 0x256c5fb81410fe2) (w 0xddc00f870d12ce 0x104420789270e0e 0xcc4b1895f082a 0x23c41f2806912ae)) (q (w 0x12ac5ff895c80d3 0x36e208840f13b2 0x1e3c090837d1669 0x29ac06d895718d2) (w 0x2f3c09c80bd0f92 0x256c4b4821518f6 0x7c386870112ce 0xcdc1a983e5124e))))) (q (q (q (q (w 0x2b4478803312c6 0xce47880690092 0x1261a983e50429 0x23c401983e91219) (w 0x1a605981328067 0x126c02a82e70539 0x10c41a9841d088e 0x94c12d801880ab)) (q (w 0x36e5988c16815b 0x1f4405e8b530841 0x94c1f282bd069e 0x2b41a9825f0862) (w 0x11241bc842a8267 0x122c25e818b05ce 0x148a09ac2750456 0x4d400684d700aa))) (q (q (w 0xaf416184190fa2 0x97c218825307ca 0x36dc09980ad06a6 0x108422d85de80ab) (w 0xd4c3e880bd015b 0x125c37a413380aa 0x4cc3e880bd07b2 0x121c25c413586a6)) (q (w 0x2fac32180370456 0xde1a9867f047a 0xdcc01b8b3318b9 0x2f420c832906f2) (w 0x4cc20e80550fa2 0x110209cc13506a6 0x284c59e862f0c96 0xd4c1a28133088e)))) (q (q (q (w 0x135a0a0c1350272 0x2fac32183510176 0x19fc01b823d0abe 0x2f420c83290282) (w 0x111c20e80550fa2 0x4e409a83530266 0x122c25a849a8177 0x1f4420c80bb001a)) (q (w 0x2ee1a9813300aa 0xe4c25a8bad07ad 0x3cc2ef85e3080a 0x2c34338836f0e4e) (w 0x2f409984470176 0xd4c19484190fa2 0xdbc65140bb80aa 0x13ec2108785043a))) (q (q (w 0x177c2f180f308b6 0x8b414781ca81e7 0x10841b7850106f2 0xe7c0798443086a) (w 0x19bc05e86690176 0x111c05640f380aa 0xd4c33780bd01e6 0x62c4cc40ad80aa)) (q (w 0x4ce2ab8bec81e7 0x3cc3e2841b0bbe 0xd4c02a80ad080e 0x10d423d8420826b) (w 0xaa453f8db48273 0x1ba405341418386 0x1d843ae89f70f22 0x186c12c809d0282))))))) (q (q (q (q (q (q (w 0x4402782130802 0xf5c1f4864b07da 0x1014055856503aa 0x1ae459e83a9072a) (w 0x132459285e5056a 0x241c39483f90bbe 0x3cc09c87c5026a 0x2b4203846700e6)) (q (w 0x4605d805506a6 0x102462986eb0971 0x1541a98133068a 0x106c027c5df0022) (w 0xd4c07981390f8a 0x177a053c46700aa 0x107c23687c5096a 0x1541a98467014e))) (q (q (w 0x2ae1a9849a814f 0x2ac014839f069d 0x11b4223847f1666 0x441a9841d083e) (w 0xa605d80a70ca2 0x29c21084a1009d 0x34149404f8052 0x2cf446484e907c6)) (q (w 0x2ad40c0826f0562 0x335c22f843908fe 0x4402a83530836 0x2ec05382a50ca2) (w 0xafc00c40ab8052 0x1944055804f021a 0x2b601480bb014e 0x3ce11f86330db9)))) (q (q (q (w 0x184c079856f17d5 0xf421f80ad0302 0xa40558421009e 0x2ec00880a7054a) (w 0x8ea008c35300aa 0x5ac0e040298e76 0x13b434c403d8116 0x1562a0872a809f)) (q (w 0x702053ccbf037d 0x1afc0f940ab93ea 0x61a056c6e70dca 0x13aa05dc5b70c3e) (w 0xb342ef8b430a1e 0xe8c11640f3801a 0x20ec0ef889e8267 0x2bca09ac1f510ba))) (q (q (w 0x1f2a09cc1fb10ee 0x50601985bf0b7a 0x21420abc3530949 0x78c0ef89a9008a) (w 0x2e20c0c8b71b02 0x2bdc1a040b9865a 0x91400183530b06 0x27dc19e833f05ea)) (q (w 0x1c42d9419b8e7e 0x158c0768445045e 0x1034001832d09c2 0x161c5e780bc80e3) (w 0x2f4693419d86a6 0x1a7c09941a58842 0x1bbc0a641338abe 0x239c0ea864b04fe))))) (q (q (q (q (w 0x370c5fe81b117e2 0xc1c071842302e2 0x158c280881b1a96 0xe8c126830b056a) (w 0x16542b2846f0836 0xfe43e880730266 0x44337846708f6 0xd4c20581a5033a)) (q (w 0x273406d40e380e2 0x10c414e82530c5e 0xfe4071822d088a 0x19bc3e8846700e6) (w 0xd4c20581a50836 0x36ec00c407180e2 0xdcc2af407386a6 0x38e05e81a501b7))) (q (q (w 0x1374270820d0521 0x17d41268de88267 0x38c3e8813300e2 0x1762038c35300e6) (w 0x336c46c40e38b56 0x1772099c2230452 0x2cc411341718ada 0x2565158094833b)) (q (w 0x36720d2c43f0cb5 0x28842f741838306 0x3b40738291021e 0x23401441b181de) (w 0x28844ba844f0116 0x2fe43b080031512 0x3440d889870232 0x3b40ac85a311be)))) (q (q (q (w 0x24740be88b101de 0xa601981831b6e 0x6c6510833512e9 0x6c44c38a21021d) (w 0x3b407380290006 0x26d40be88b101de 0xa60c18db7123a 0x7644d181991095)) (q (w 0x22344588d8303ba 0xa60ba817d0052 0x3b40c181210005 0x36741be85b50052) (w 0x291a014c01907ca 0x502073c09113c6 0x1b942ec85c10636 0x1d7422889f70faa))) (q (q (w 0x2f8c5df897f0ec2 0x502076c11917f2 0x17642e0831b08aa 0x27dc3ea86e50dce) (w 0x2efc5eb87610eba 0xcc00240ef837e 0x43e0198738800b 0x233a0a0c0331ab9)) (q (w 0xcc3d341758066 0x60e019872e82fb 0x308a0d8c033085d 0xcc61a41b38066) (w 0x70e0198268836b 0x171a0e5c0330bf1 0xcc06c41cf8066 0x7460198cc481b3)))))) (q (q (q (q (q (w 0x14120e9c0330a6d 0xcc1fb41d98066 0x6019800083bb 0x7ba0efc03304c1) (w 0xcc03141e78066 0x50c0cb85d88067 0x1d843ae87530faa 0xd6c08489e50f42)) (q (w 0xe1c3be406383d2 0x7be1f28296832f 0x21a088c18f0221 0x2bc04d4087836e) (w 0x134171409b8fba 0x12145a483e507d6 0x2be24285430146 0x63e08c8e1917f1))) (q (q (w 0xb20f9ca8d1151 0x7d66db800d030a 0xc5c2308bb903e5 0x6a418180c302a2) (w 0x1c9c651853f0656 0x1e4c378867f0b66 0xb140958acb0d22 0x18242e984a1021a)) (q (w 0x7d402686590832 0x141c21183df05e6 0x1cc402d84bb0982 0x1bc0ac84850146) (w 0x5fc09d818502f2 0x2bc6db8007001a 0x3600c84850b6e 0x8c40068c891add)))) (q (q (q (w 0x5d2026c61f001a 0xcf435e82ff0306 0x28e0f48df280df 0x7540c08de710e5) (w 0x22dc05189a8815f 0x1ac10040a3815e 0x1a92035c4d90cd6 0x1fe443640af86ba)) (q (w 0x1b40f481e11346 0x1b64a788b101fe 0x1e445478cb10aa1 0x5c2df81d28187) (w 0x50c2ec85dd08ae 0x1e1c3aa8a67028a 0x4b419e8bd700b2 0xca02cc10903c6))) (q (q (w 0x17642ee801702d6 0x299c0a281bf1496 0x4240f187550e86 0x3d43a7877e802f) (w 0x78c0a180d50a72 0x1bc06c40338636 0x5ac00d85bf08aa 0x6fc52585d90bba)) (q (w 0x1d443ab875d0fc2 0x1b9c19f831b0066 0x5c40e878715f2 0x15e40f1810900b2) (w 0x322c241804c802f 0x1661a984d68067 0x1be49281e91139 0x35645b81e912a9))))) (q (q (q (q (w 0x2eba06cc8010d09 0x116413640f5851e 0xff41ff8b79063a 0x2f5a07fc7910faa) (w 0x5d2086c35f0212 0x72c5f0412d8ede 0x4ee16782cb0c4a 0x74229818303bd)) (q (w 0x59c2d484ab095e 0xb4c3ee401d807a 0xfc03e403d85aa 0x3f4210407d824e) (w 0xf601e80188287 0x31606684a30189 0x26603d8099018d 0x1084005843b15d9))) (q (q (w 0xd1a03cc07b00f2 0x179c3ee407b83aa 0x35e46ef81d500f6 0x31e2f380c880f7) (w 0x35e46ef81d500f6 0x377c0ea80c680f7 0x3f403c40c79af2 0xfc03e8155029e)) (q (w 0x31c09385e10fba 0x35e46ef81d500f6 0x1e42f38df880f3 0x1e66bc8ddf03aa) (w 0x24ba03dcdbd133d 0xfc04c406f80de 0x16145018df90fba 0x1e46bc8ddf03aa)))) (q (q (q (w 0x214c022813480f3 0x377c03c80c90133 0x379c3ee40799af2 0x35e46ef81d5026a) (w 0x3240228852818f 0x35e46ef80c7007e 0x35e46ef8098818f 0x2a04cc1d51bce)) (q (w 0x1f40aa8277007a 0x37c405f8421018a 0x31c093814f01fa 0x377c3ee8df90192) (w 0xf66bc809903aa 0x2c03ec2d90031 0x3240ea814d01f6 0x2a05fc7dd1bf2))) (q (q (w 0xa9c05f832b04ee 0x31c0ea8031018a 0x32401e8a03024e 0x377c6bc80990fba) (w 0x2646ab80c88017 0x17d2018cddf1af2 0xf45018173065a 0x377c6bc80990192)) (q (w 0x128400580310e46 0x1e4064803d1406 0x2e6bc80991bbe 0x150c018cdc11035) (w 0x162c005833306b2 0x32401e857f13b6 0x377c6bc80790132 0x1bfc453400b942a)))))))) (q (q (q (q (q (w 0x276c3948c250146 0x280c005857f0942 0x32401e8df900f2 0x28e6ef8d790132) (w 0x28c0c680410a85 0x280c4ed84a30016 0x3246fc803d0afe 0x1c6bc80790132)) (q (w 0x31ba003cddf03aa 0x2e6ef8df90a3a 0x9a01ec0d51351 0x2d4421040798aca) (w 0x21f40ed889c8147 0x3160f78018817f 0x342a063c16312a5 0x2fe0208707017e))) (q (q (w 0x2c457852502f5 0x26403780310e16 0x377c6bc80bf05e6 0x1082003ca15000e) (w 0x23b42b1400b8866 0x1ebc23b406f8ac2 0x5045784005800a 0x1c9c1d480908133)) (q (w 0x282c3f086b90f36 0x15cc01c40d58bba 0x10e021899a8073 0x1f6207dc3ad07f9) (w 0x1e244c140fd8336 0x50640f8815024f 0x1f520a2c3530339 0x1542093c7e1024e)))) (q (q (q (w 0x27dc39f8a89015e 0x2a240a58a890086 0xd940a9899c8087 0x10c4cd89450f2a) (w 0x10e0cb81191ac6 0x186c3738a1f1175 0x266c1ae8034815f 0xaaa01ac913110e)) (q (w 0x8c135414b8fb2 0x1eac19f85dd08a2 0x5a43c08a670aa6 0x1e443cc81ed0b92) (w 0xec41b280f9014e 0xf4c5d3402386ba 0xb7c027414d8672 0x464004890e829f))) (q (q (w 0xfec168831282a3 0xaac4bc415587fa 0x15b4011416395e2 0x2afc0a285f48047) (w 0x5f20a2c0510952 0x4455f41678aea 0x5ae142886482d3 0x1e4441c875d1c35)) (q (w 0x464038877c82eb 0x54c4874179820a 0x2bf20bec94112f2 0x43c1648301075a) (w 0xd744bf410f8306 0x6060a28d4a82ff 0x61668983c91461 0x14401380b3157d))))) (q (q (q (q (w 0x130406a418d8302 0x1d3434d892f1b4a 0x24ec0c2862f05b6 0x19d45dd40d59212) (w 0x8842ef83a9043e 0x21c0fc80a709c6 0xbac0f7811901aa 0x1df46db83ef1212)) (q (w 0x6dc492893b031a 0x2dda06ac18100a2 0x277c51f8025055a 0xaec6b2402589b2) (w 0x2cc55b8025097a 0x96013843f023a 0x3562fa870d01a9 0x2ccc24f85651941))) (q (q (w 0x4762718b6b191e 0x163c2b9816b0069 0x25b407580430efa 0x266c4a2892d028a) (w 0x10e06a8db71226 0x19242b28245015d 0x2b2057c027112e 0x163c66c817108aa)) (q (w 0x266c1ae88d1131e 0xa140528864815b 0xffc1d680ad09c6 0x299c3c888150122) (w 0xd461987870f02 0x10c1b480af0efa 0x5144b686810bfa 0xbf44a2899b06ba)))) (q (q (q (w 0x3544968db71226 0x46c03c897c8087 0x10c4ce83b11502 0xd74496814512da) (w 0x25144cd8db71226 0x163c5dc404381aa 0x1d3421184c1131e 0x18bc55b82db18fe)) (q (w 0x25f401a83c91a7a 0x23c1f780250efa 0x24b40a2896d036e 0x3546db8913128a) (w 0xae434b40258086 0x100c53a84bd093e 0x642ee88f30982 0x474373898f0c36))) (q (q (w 0x9c21f85650166 0x1f0c2118cb6806b 0x263c0d88011023a 0x315401181650036) (w 0x1df44be80e717f2 0x2a3c4fb8a67006a 0x1e543cc875d0f02 0x26741d883650f22)) (w 0x244c1ae8043004a 0x24b44a2899b1b6e 0x354468899112da 0x1b828a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3579438404525023410699940886058041563278475293),(1,1917106),(2,262470491963684835303855570950),(3,1761313),(4,4766908530817115286564888622915607),(5,968390482010407111),(6,14698537099),(7,981886985429156008),(8,1058472921126355058),(9,62266321312731443424788495),(11,164713282907300581937537245383196120678425),(12,174),(13,614091105789558050095920054303),(14,30512035821975053840924863109280808301809214152731),(15,2039994),(16,138550948839478),(19,127008090284239),(20,131956093378672),(21,846820507706706249576388157522),(22,128655344189586),(23,8670956108524597166144),(24,8265123235306245701665),(25,129207314809039),(27,23021416407076794149391889443272594995096633622642),(28,9150566894212810760217),(29,14631256184),(30,9298167925029865488417),(32,12483534963),(34,123709487816849),(35,102265185525790),(36,71032915284528045936205938),(38,1058466322848497798),(39,1085497266796888209),(40,1785971),(41,1139543211574140983),(42,1139540462661181628),(43,626468692313877894762253312090),(44,71032915243979706371031154),(45,14362787926),(46,8892389116448727556210),(48,34155991763780352463994912),(49,240186966387719739778397323289),(50,479156622246870451677448556043445234548765),(51,14698078355),(52,72846451641947976275509362),(53,1085496716705767610),(54,1080969474289303585),(55,968387732626915470),(56,1058472920454709362),(57,1058472920454586482),(58,911198831170329078187952701488),(59,1058466323452584050),(61,8486511185786645037089),(62,11879653521),(63,4464630027627306311705),(64,1139543211977171104),(67,981886983817388059),(71,139104395567159),(72,11806461178467179749408),(73,55497419007054343473973257905663180870),(74,1058462474557333643),(75,968390482009923719),(76,275402446918171601852449962424720345028732153521307680),(77,8892195421527541555231),(78,1013393482733314071),(80,8670956122273325138073),(81,968390482211733654),(83,19647258430245742634549270),(85,19647110820264355939172366),(88,1135012671697158205),(91,76473450479738444485828722),(92,1058469622188793970),(93,8080583733674698309770),(94,1058472920589369458),(95,864793393640661025),(96,34155069282443883503075345),(97,11843796068308227907606),(98,16174932113),(99,9150449838560012861473),(100,1008911880251703329),(101,67707926540712351242518642),(103,123707273224246),(105,3772827794972758805009603550765081),(107,1139543212648112304),(108,1855545176132223056),(109,972895731307430002),(110,511841506800300719987525046715560516452374),(111,8892371075658583056529),(112,8043618185727237677083),(113,12986944727089064181787),(114,7627097171416228316218063256559649),(116,9335137998015349252265),(118,1349350269887736214376939605601358411091664922),(119,1349350269887736214376938461898709597021224982),(120,139103925911734),(121,42041602290094036923115258635026047115),(122,1062978719373975691),(124,299610809352780439751368302624),(125,11806208973588706730016),(126,106696226521751309313826838),(127,4594116865210905763658227894359473756846702624),(128,240186967199498103152007438358),(129,8892389116998886039767),(131,7600923336368410181665),(134,36572035410388216220696601),(135,435581536260639390488881671462789463490566),(136,981886975428763675),(143,64987289796530653948436616),(144,1058472916428152946),(145,138553499009120),(146,968391028141899890),(147,106689880549023540245159958),(148,9335169526511544508531),(149,1058466323519627468),(150,1472732059369308232),(151,986406528108871734),(152,1139543212648169641),(153,1612415116274950179),(154,864778000075456545),(155,1058466323385409650),(156,34155733486830477442940945),(157,275403177668988906174441378036495929162387592833409073),(158,626470506329796615209455378464),(159,1040445326933483655),(160,113943435466711315293397014),(161,918844285683703957),(162,1085494518420553807),(163,120410617774219),(164,123708950945945),(165,15495810010803423862816),(166,9335137998011993661554),(167,1085497266796880017),(168,4766908536861892264854642502131735),(169,792358098593123057195991621664),(170,6490985149463174689204974150713376),(171,76171477279255116050219122),(176,1058466323251191922),(177,871584748658291338996532043808),(179,123314898163171308555829320),(180,1040455223611965554),(182,8855419042361449373723),(183,1657439569421631592),(184,12987052816778589241376),(185,13758840947),(186,794813725584844326228759666710),(187,554655172533157426116802183201),(188,71032915135853724371771415),(189,67706930159792552986853409),(190,53174251895117464725847500555589107744),(191,299607786041963099761823440922),(193,1751918947952836614),(196,9150422813657874776121),(197,123709286916303),(199,26297162157928485549760538),(200,36573843362474465589395478),(204,15100747921),(205,127247965455200005283831830),(206,9335137998015014060238),(207,123708548292761),(208,614091105900292572029103235270),(209,534852967607865303783185719431),(210,74962256293718162717466831),(213,12482723894),(214,7563885732483294199953),(215,103366958025213128301256783),(216,15089702383366206349318),(217,15089589791726120427526),(218,465561775529117575924051373723523234783266),(225,14351814606019314769930),(227,139103992914077),(228,34155991687204313848086545),(230,614090803631881119930512515220),(231,15052993577442286829597),(232,68623707732133950399835851584589914146),(235,9335137998015349612658),(236,155185875094005305429377127042839549837335),(238,71946777681974601931646337049015083037),(243,562165912425303196434723922727003249827874),(245,1058466323385393266),(248,963872578529910807),(251,16643981342),(259,4564002723181297032928555589623839),(264,8670987648569691291822),(266,8338914727845095194738),(282,8043600154838469697559),(283,103367622153040725921095702),(289,194621209395299),(295,1499200),(297,1058472919313989746),(298,66196658576711426468036742),(300,1058472916629209118),(306,9150593972440189042721),(307,138550948528144),(313,1917043),(317,1040455772226838663),(318,7600923335263932129311),(322,132506251927705),(324,34155733468823776454246414),(325,1058466322915647630),(328,1017933926738837618),(332,1139543212648169648),(333,9150449851754554531870),(337,1950076232918024206),(340,9150512881256066441231),(341,12987052816778924843040),(343,34156139256653302219358225),(358,9335110970919221928151),(366,100949475365900790123454481),(368,34155069282441684479819793),(370,8892168412026620747834),(373,9150449853955188408377),(374,116009685147786),(375,1013415479879106593),(377,105563720744993),(381,120410953392282),(386,138550948642846),(388,9150422813659485626426),(390,123709286514833),(391,837769598330101906),(392,132506251952273),(394,9150666053128802877545),(400,281379259157627926092768140398049644469248166937772060),(401,886437612163876186140134916160),(406,120410953375858),(410,542248870256940920541806845966),(413,9150666030035837517881),(417,8892398125847945208020),(420,120407060537458),(425,129208120270962),(433,76473708761179823500034248),(435,65288746582760457151651976),(437,255041945254986797511415685137),(438,134705409843314),(439,139104664330354),(440,8855148803290908991518),(441,118211795902578),(442,120410819158130),(447,138550948593688),(456,128655746875456),(460,931043344219167655751412285492),(461,9335137998014275797193),(462,1008905284121591904),(481,5131749237812957813606754799583254),(484,139100368904306),(486,134704335839346),(493,36572404390318332344270870),(494,1062974317032202355),(501,15436898419),(504,120410818691186),(505,7627097208897392872371151748735037),(515,139104060350578),(517,1139534964968824946),(530,3579060206902842753046),(534,128655343878160),(539,9335020892325443477618),(548,1117024664621293736),(550,1058459725644292241),(564,9335169523211465982067),(576,986400482003206258),(582,102266796138550),(590,9335038907826954682482),(595,8264938578374533824545),(609,986407080079450226),(617,1139534962686836850),(624,120410952908914),(629,123709286916241),(630,132505379938449),(633,8855365002463449587776),(640,1099007517198532722),(644,53199119357155448965939336),(648,16912957555),(649,118211795427475),(650,123157785501792),(651,1017933924591100018),(652,1139528917520367730),(653,626472622171607639805522198643),(655,1139547061341495411),(656,74962293205176722878677106),(658,8670956121169920614514),(664,15704997918),(673,120410953302130),(692,1080981022584717456),(702,1085497266528444587),(705,1058473471284396146),(707,986407080079573106),(710,981886985562497081),(711,9150593986729276547159),(722,86749762154834328348262425),(723,29319845686869884500394006),(727,26297162157915291007500302),(759,15705358563),(762,16913219770),(783,14698496147),(800,9150670557827942711496),(818,1139543212648243404),(833,710614156725252678529719926816),(835,111230510303790439089365040),(848,76473708761182573151494313),(877,13577312602188029493265),(903,15053101673180065120314),(906,37783396393906147640672288),(908,123708950970513),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(926,118071179614531193319503968690908673177191760875039581545097805846),(930,3547423),(933,3547409),(942,3383583),(948,14499591230488700059682),(953,127243907148985244444270679),(956,8670987639222433071242),(958,14362820694),(960,3383607),(962,123709554925713),(964,3547447),(966,13872496542763753201720),(973,3547457),(976,10551785325185745502233),(981,12617969311018801094687),(999,66196436616743308373516302),(1006,1008911880251637793),(1007,1116972981198831736),(1020,123705595469969),(1035,98416425255046),(1037,123159933567072),(1040,8855364996965891448886),(1044,299616552525258930575983132742),(1055,9150404794861318774800),(1121,837749804301860922),(1123,864771402066083904),(1126,9335137998014544224463),(1131,1008886590141939808),(1146,14362001441),(1148,127008760782983),(1154,138554572750960),(1155,139104597401805),(1160,9150404801458388541468),(1178,15704998013),(1214,8043744286519219970071),(1215,26296202859679909463449626),(1216,16913350842),(1226,9334831712004035788945),(1248,136355146842232),(1257,932325396946477086),(1258,36574286124867380446691360),(1263,132505379938511),(1264,3383655),(1266,2398346975798534291481),(1267,9150621011627119288416),(1268,9150593972441799458873),(1273,34155069304946488477171729),(1275,3449209),(1278,3088753),(1279,4178636939804741314811721683304474),(1281,119311441690777),(1282,138551350526011),(1290,187),(1291,8560329705974331482318),(1296,129207314825423),(1300,9150512907648506642489),(1301,116562259992721),(1303,123616834470152191827386402),(1304,837768498281513018),(1308,14631256171),(1314,864790096045736000),(1320,1139543212648366288),(1322,123709756276890),(1325,1139543212648317130),(1326,19647258394216945615552526),(1331,3514721),(1333,3481935),(1334,8486466157489234174016),(1335,119859250970654),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1346,16926990787607296603275286),(1347,8302021240798932779168),(1348,3449175),(1350,26599578080260235488083990),(1351,3383639),(1353,26296534923593984359268377),(1362,1116998270905163831),(1364,3383631),(1366,968388282987126926),(1369,9150566928848098377817),(1375,15705260218),(1381,1103511116020621519),(1385,9335169526511208628397),(1387,3481969),(1390,72846304000435343800713352),(1400,12987016787981905813536),(1408,8892141388778314014750),(1409,129207784136843),(1410,1058466322848465038),(1411,72846488503903778604712080),(1415,16979501165),(1420,139104597450987),(1423,19647258430258388293386262),(1424,123708548259985),(1431,1139544856949137563),(1432,139104396075189),(1443,3449191),(1447,972895731106144403),(1448,118211594494102),(1452,123709622509772),(1453,7084401006900703273116),(1455,8302007728900538982550),(1458,1085466478256726161),(1464,132506252378321),(1466,15101141152),(1468,12987016787981637378080),(1471,129207314784410),(1473,1058466322915647686),(1480,846849518089030855946956030024),(1482,130305953980587),(1485,1085466478122352670),(1486,132506252411092),(1487,127007620407462),(1500,29319698144468883111936022),(1503,29319698112917294823981078),(1504,29319698112917294823981070),(1508,837756402579759239),(1511,1139539913509396685),(1513,129207314800794),(1515,16926990841650492131721238),(1520,13577312604388730871887),(1521,26599578080272879938953242),(1522,11806479192865622130720),(1524,9298194954326089850951),(1525,9150666051479267508390),(1528,8707921672960638042284),(1532,10551929453568162258970),(1535,15101263953),(1539,9298240006262598221958),(1541,1116991675178483832),(1543,6715326496793754263686),(1549,100949475365906288218857546),(1557,118761685926023),(1558,69823804974949733793865862),(1569,8265069192108837552161),(1573,129207314825421),(1576,8855419053355559501905),(1578,11437373169657520111647),(1580,12322888959833724805134),(1586,10551893412126692425745),(1593,112736502093620529255030818),(1595,20605407258874308076646580062158987298),(1597,1058470171944280203),(1598,9334867740801054752921),(1601,24181431311140196295327758),(1613,123709018054801),(1615,1445722007819452472),(1623,1085496717511073962),(1624,14698102867),(1625,14697521179),(1627,846853145309220564801958363154),(1632,34156139369251542462447686),(1638,1396207697397170198),(1642,8486515704233438339277),(1643,127008761258150),(1644,113643491624268673533354039),(1646,123709555376335),(1647,9335137998015349260457),(1652,1058466322848006215),(1662,34155991687204313848217632),(1663,41210449345230768672792641907717226632),(1666,151046518514938761147261861910),(1669,105565599457344),(1673,139104395567261),(1675,931005871798895159290219675704),(1677,128655344189494),(1690,119859250921496),(1693,119859251167286),(1698,9150422813660022513722),(1701,119860593377358),(1702,129207314391179),(1705,1085496717980950733),(1721,12322861933837510909966),(1724,159),(1727,119859250855952),(1736,217903743965704379781087436817),(1738,126458468450406),(1740,126456320385126),(1742,131953878524016),(1744,136351925076083),(1746,9150593984536695742522),(1748,128657894359136),(1749,13208765039629923311714),(1754,119859653853248),(1755,183),(1756,711654509541597217),(1759,58034269170230913495998497),(1761,131956026589296),(1766,76473450479738993235148974),(1775,193),(1781,8671010166567827783815),(1788,1008911880251736097),(1789,8855364983771751915550),(1793,4381461043096104420541146531512456),(1797,8782716688776668839248514517295126),(1800,139104396075196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x41c621828504f9 0x344c5224023836e 0x5140628022804b 0x6e00d81b70136) (w 0x3692011c1c30e69 0x370a01ac565004e 0x3fc34540438036 0x745bc40798996)) (q (w 0x1f643db81bf15e2 0x2afc0bc819b0ec2 0x2424175892f0996 0x14449888c11276) (w 0x352c0218db70e1a 0x2441c681be803b 0x5e40cd87950ec2 0x266c489835d157e))) (q (q (w 0x1446db801d125a 0x9a00ec05102d2 0x1f640714027834a 0xd40bc819b01de) (w 0x24ec48482eb125e 0x446db801d1262 0xd655f870d00a2 0x6fc3ca838d0121)) (q (w 0x163c021c6830336 0x5e44c780270efa 0x265c496801106a6 0x244c55f899b06ba) (w 0x6c00e8db7006a 0xc200dcdb500a2 0x6c02881b70022 0x50c0e64011957e)))) (q (q (q (w 0x2f41a9858319ae 0x2c6429e85b48037 0x7628f80d70842 0x3a40298b311461) (w 0x4448485110032 0x28c2013c7071b6e 0x14c59882e519be 0x2960748c0a806b)) (q (w 0x1e640008a6702e1 0x23415140018996 0x2bc40e181830fc2 0x2360ca815d02b6) (w 0x169c5df8577039d 0x11cc2bb8166815b 0x70c0458c831782 0x28bc39a808d015a))) (q (q (w 0xffc1dc83b5059e 0x10443e80010122 0x66db890905d6 0x191400885a30e22) (w 0x132c49d88c11262 0x9c49b8929125e 0x200403c40278a22 0x9e383802680f3)) (q (w 0x54438a819b0295 0x24f46db890905d6 0x1740eb877d1b4a 0x24bc49d80270022) (w 0x5e407e8170811b 0x12448482eb0efa 0x24dc265801907d2 0x4449d892f011a))))) (q (q (q (q (w 0x1c044e74049804e 0x2441c68bf8811b 0x66c056c7950ec2 0x23401080af86ba) (w 0x1743be8db702a2 0x124013801103ae 0x9ec1a487de8167 0x5640af84811122)) (q (w 0x1e4407d8078818b 0xbdc1ab8b1e80f3 0xb3c3f987690756 0x2b5c03c813b0596) (w 0x169c3b1875d0ace 0x31ec0628bf9177e 0x132c3888bcf0032 0x239449089c7011a))) (q (q (w 0xd4c32285fd135e 0x13fc1e14079884a 0x15b4014833b00b2 0x441a982150efa) (w 0x4046598bbe8053 0x1e42b680290996 0x441a982150efa 0xd740938b788053)) (q (w 0x15b40148021120a 0x8543be815100f2 0xd4c00880b31b6e 0x1df2014c049004e) (w 0x8540bc819b015a 0x269c6db891513d2 0xd4c00880490052 0x4b45c84029804e)))) (q (q (q (w 0xaac27f84550932 0x299c28086e702e2 0x1ae43608a8f13ee 0x29fc3c887950f32) (w 0x15b41d885fd17ca 0x1246db8a288093 0x75c02e897b0efa 0x25e449489710022)) (q (w 0x205c58184e08093 0xd4c03880730522 0x1df42b6804280bb 0x243c514821502f2) (w 0x25bc02489751b6e 0xd4c014892912f2 0xca013c011004e 0x4fc00c4029919a))) (q (q (w 0x126241804d0087 0x342c013c011004e 0x1ce0eb8a0480e3 0x9c492801100e2) (w 0x2b6013824e80f3 0xe3c3c48ccd04a5 0x2ee45df87e10846 0x5e43be856d02e2)) (q (w 0xd4c056890b042a 0x4403c84f300e2 0x9c4a38953124a 0x4fc09088c680f3) (w 0x1c41a982110b6e 0x9c03c8483001a 0x15f465740278022 0x2dc40818b590686)))))) (q (q (q (q (q (w 0xa140c34071973a 0x157c0a38067181e 0x15ec28785b51856 0x19e1f78071083e) (w 0x2340298b310149 0x14e49d89210032 0x14440a9803502e9 0x1df449489090232)) (q (w 0x6dc6db806700a6 0xd63838011004e 0x11a424482ed173d 0xbec2db85b516be) (w 0x20e2029c2cd0bbe 0xf74079865f055e 0x19e0ac81b71606 0x2ec0c385b1169d))) (q (q (w 0x178c103805300ce 0x242428881b7059a 0x440138929126e 0x14e3838db7006a) (w 0xf0c03f8cb30219 0x4640cc830910b6 0x46417088390a22 0x24a449b890905d6)) (q (w 0x3684029877d0e0e 0x9c0088db7006a 0x30b43c28bc8806b 0x1194224848109f6) (w 0x2f3c05e85df142e 0x2fc2029c05d06a6 0x335c5f58037047a 0x301c23e825d04a6)))) (q (q (q (w 0xd4c28b805d0ef2 0x48402c403787d2 0x2e7202ec3f106ea 0x1741a9821500d2) (w 0x177c2328a1680cf 0xd4c5e780bd0842 0x2440cd879480e3 0x1e464d80b080f3)) (q (w 0xbac170883909d6 0x24a449d89371212 0x841ae807880ff 0x33a03cc08d0162) (w 0x1fc0468079015e 0x54402e806700e2 0x36dc1a982150efa 0xd60138011006a))) (q (q (w 0x16dc05d8acb165d 0x3424185e319ba 0x44024803480cf 0x93a024cd0b006b) (w 0x1c45024079806a 0x1e410a807f80ba 0x44013804906a6 0x231a013c035124a)) (q (w 0x120c006861f0086 0x9e0088035004e 0xd601381b7017d 0x55c1ce8b650a11) (w 0x23e401f80df06ce 0x10f456e404386a6 0x10c02e842109da 0xd4c0eb80691aa6))))) (q (q (q (q (w 0x2f3c00d4043807e 0x1261a9803704ba 0xbb412b84d319fd 0x2f3c05e801b1c06) (w 0x6e024805906a6 0x235c01f80430246 0x7540088d4d0692 0x6dc3ee8df90192)) (q (w 0xd4013800703d2 0x6dc188809a8087 0x104177404983aa 0x1660db80270086) (w 0x99a01bc053006d 0x1c02e807103ca 0xbbc6a68049006e 0x440db80270086))) (q (q (w 0xdc02e830d00b2 0xbbc0248d4d03aa 0x440db80270086 0xdd40c5405380b2) (w 0x1640298a210066 0x2492021c0110086 0x4401a804300e6 0x14c00d8a0480a7)) (q (w 0x35341a48dbf007e 0xbcc49281d50022 0x251c0db87dd0192 0x6e01a8043004e) (w 0x1c492803700fd 0x6c01a80491a9a 0x6dc013804305e6 0xd244638deb0022)))) (q (q (q (w 0xbcc6a68035005e 0x440db80270086 0xaac0b189c68023 0x9e270877c8037) (w 0xd62a38327061d 0x26040088db701e1 0x1c6409a40378022 0x6aa021c1d50292)) (q (w 0x9541eb40538e0e 0x384458384ed1792 0x4a43348299003a 0x20e40448d72803b) (w 0x2aa4020801d05be 0x24ec49781530f22 0x23c5e781b71252 0x67428d80f500a6))) (q (q (w 0xfac334865508de 0x761398707006e 0xfac52d848300a1 0x76139801d006e) (w 0x1c4449484cb0001 0x1446d085a30c8a 0x7449b88c11262 0x7616881388003)) (q (w 0x3424180410175 0x1c1c02881b70002 0x628882730a2a 0x178a006cdb705d5) (w 0x197c0b74053841e 0x176095806680b3 0x38445ad8ad307ad 0x2e5470540679662))))))) (q (q (q (q (q (q (w 0x31ec24680bb013a 0x345c40f801907d2 0x10438383eb0312 0x144139817300ba) (w 0x1c9c35c8729036e 0x1d2c05a40698a22 0xabc044880b0326 0x20e426782d10db6)) (q (w 0x1ca432f80690332 0x24a4020887d0752 0x9cc288817300ba 0x187438381b700a2) (w 0x177a028cd991b3a 0x1ae42b2872300b2 0x27dc56b878d0dce 0x18741fd87950f2e))) (q (q (w 0x3674028800d00b3 0x1046cc851100ce 0xdc6d082730e0e 0xb6c52240018002) (w 0x60008d0a801b 0x1c9a020c6a1016d 0x1461d4872907e6 0x17ba034c2130619)) (q (w 0x1c6097821502a6 0x23c09e82db001d 0x36dc484807387de 0x2afc0a6803b036e) (w 0x24203cc0010bea 0xb2c3cd89f70642 0x2bc403087e10fb2 0x47a030c8c11262)))) (q (q (q (w 0x25446180f7035a 0x12c0308929012e 0x31f44ca800f04c6 0x216c6bf84370416) (w 0x24241758017003a 0x2afc0ac80011b6e 0x230449881110bea 0x16ac03c816d0c3a)) (q (w 0x365401d8087125a 0x1eac484400f806e 0xaac3ea8a8f1b6e 0x1744007877d1b4a) (w 0x24b42d585ad0076 0xea456b8686801f 0xbac1ff80590f2e 0x11441c82d11b6e))) (q (q (w 0x17d401b8d950076 0x15940298308803b 0x242417581190786 0x24bc00e877d1b6e) (w 0x16b403c816d001e 0xec04385f5125a 0x36dc03980e0801f 0x17d455f81b7029a)) (q (w 0x1582022c03b010e 0x1fa42b282431b56 0x27844fb81b10dce 0x1e443ca8105022a) (w 0x3842c68091163e 0x1144cb861d1b6e 0x365401d8a390002 0x23441c6838f006e))))) (q (q (q (q (w 0x163458f40458e1a 0x1146db80e112fa 0x3c386838f071a 0x1160ac84e0801f) (w 0x132c14481bd1771 0xf342da404b8ada 0x24400183a90e4e 0x4642b680c302a6)) (q (w 0x2dfc3328b9c80a7 0x24bc2da80f106ea 0x24243be893b00a6 0x15b4658819080a7) (w 0xdac41c40618232 0x1204494885b1642 0x16dc5bf848301a6 0x24bc2da80f109fe))) (q (q (w 0x14c49b861d00c2 0x1df46db890905d6 0x24ec49e8933008a 0x3c2d18001006e) (w 0x35c240404582b2 0xdb46e6405396fe 0x1863348b190e52 0x9a039cc9f07f5)) (q (w 0x21ec013cb1f0232 0x4c52e40799222 0x54416382db05be 0xb4241805300c2) (w 0x138468983490efa 0x6dc2da83c90b6e 0x841ae80268027 0x29ac60d4021939e)))) (q (q (q (w 0x15540cc87c9134e 0x21c40608427109e 0x120c549811912f2 0x26e44e089c71242) (w 0x20840b8402788de 0x2a3c3cd87d50122 0xae2b6802b0f9a 0x246c18a835d00e5)) (q (w 0xae2b6802b0906 0x5441ed80cf1229 0x9c015802d0906 0x13841a484ff0efa) (w 0x842da80130b6e 0xe3c1c68db700f2 0x3c022870b02be 0x401b81b702b2))) (q (q (w 0x1ac005806e801f 0x53c41c8c651252 0x1df442d812507de 0x2fe408281090106) (w 0x1e443ae81bf0382 0x24240db866902a6 0x345c4fe8be08017 0x1c9c39486b90cbe)) (q (w 0x24cc49d89370c3a 0x2b5c53380988027 0x1e5c3cc85750aee 0x132c30e809100e6) (w 0x4e00989288043 0x9e3be8da501d9 0x24c401083a90025 0x36dc4848a39127a)))))) (q (q (q (q (q (w 0x24a4499893b126e 0x35fc27885de8027 0xdbc1578b590842 0x1ca4393865f0cde) (w 0xae55f80590752 0x2a344ff81990611 0xac3be8119084e 0x6dc4948013125e)) (q (w 0x2424499893d1276 0x5a009c9371b6e 0x24c442d8d4500c6 0x72200bc93b1182) (w 0x2ab4210402d89aa 0x144c01a40459456 0x1141b9836f0a32 0x2afc226809f1406))) (q (q (w 0x18740168d7f0032 0x174400b8027005b 0x2424496893b1262 0x279439e87a0802f) (w 0x2304498885b013a 0xb445ff8cfc804f 0x9c0cc85851072 0x1874484801d10fa)) (q (w 0x24dc0098017125e 0xbac49d8abf0016 0x400789331b6e 0xffa009c037127a) (w 0x1e4418c839918e6 0x1d843ae80a713ee 0x1df45fc897f0232 0x2c49b861d0026)))) (q (q (q (w 0x2afc6db890905d6 0x230449d893d1266 0x3c00080371262 0x68421983628017) (w 0x4e2f7840b13be 0x267c4348199108d 0x7622f8640802f 0x10cc33280db0841)) (q (w 0x4e009806f00d6 0x2942013c085021d 0x370a00ec669003a 0x1b8c29983ab18ee) (w 0x15c373809102a6 0x1d7416389f70f22 0x2afc0e080ab0ec2 0x2644468803b0bea))) (q (q (w 0xb7c09e40358e1a 0xb3c0118bd6808b 0x33f41c583ab075a 0x26444688c510042) (w 0x2f8a010c61d0e1a 0x34d43be8039084e 0x8440d81990056 0x646bf80451b86)) (q (w 0x2afc6a580890116 0xd401d8a390bea 0x36546db8d3b0b1a 0x4007800b006e) (w 0x414009897c8043 0x54c3c8875d037e 0x2acc0a086e68027 0x1c342fa802d046a))))) (q (q (q (q (w 0xec30e858d1a76 0xae68280a68047 0x206c092858519b9 0x8d40828d950046) (w 0x1c3469d858d0056 0x370c015897d1b6e 0xd404180210026 0x1c346db8d3b0b1a)) (q (w 0x2afc2fa803b1b2a 0x3c00080370016 0x19a41cd86408017 0x4c26087ce8027) (w 0x193402a80a28043 0x17bc2d983a908fa 0x4bc10a85870122 0xcb40104023865a))) (q (q (w 0x8419a877c8043 0xdc4dc80010016 0x866db89211382 0x84154814f0031) (w 0x44e08669080e 0x33c03340218952 0x54448c8237122a 0x1d8454484a902a6)) (q (w 0x1d743c880710efa 0xb607880370002 0x2e401ac0cb0025 0x243be8045065a) (w 0x12a4000803702a2 0x346c10a81f08013 0x6400480398bde 0xdc010802d037e)))) (q (q (q (w 0x36dc005800f0002 0x233400e8b828013 0x864e08979003b 0x5fa00ec01d02f9) (w 0x740018d1b05ea 0x401080710efa 0xa424e401d806e 0xa2a009c32d0026)) (q (w 0x4c3be8151119a 0x70404180390027 0x743c8875d037e 0x3c00080370012) (w 0x1da004cdb70016 0x21c200ecb790aca 0x41408485870142 0x743f08745037e))) (q (q (w 0x2e419689c7134e 0x24bc00e89368043 0x1f5401181050056 0x4bc1ae80b90f22) (w 0x193420384208047 0x4145a885b308fa 0x84011875d037e 0x86196812f042a)) (q (w 0x6c21284cb0125 0x20fc2958199134e 0xb740c78be3154a 0x271c49084270056) (w 0xdc4d789b91276 0x246db800b0b46 0x1f543b18a6b0952 0x6e00781bf0eba)))))))) (q (q (q (q (q (q (w 0x15b411b8b791369 0x24544f4802a8047 0x6640aa402d925e 0x246448e885900a2) (w 0x1c3c18c8a2e8073 0x25fc1ff8931126e 0xe41ae80910056 0x6c011802d0b4a)) (q (w 0x2b5c3c887d50266 0x1d744fb8a89168e 0x5440df87610ec6 0xdc25480210efa) (w 0x2c6db85a3001e 0x2632280090002 0x640548ce90b5d 0x288427f8483009a))) (q (q (w 0x15540418ce88037 0x2a2451084ff0036 0x4645fc801b8ec2 0x24844bc81370efa) (w 0x161c05088608043 0x24a401581050212 0xcb4097813706ba 0x28a40a8802a8047)) (q (w 0xb6000890f1252 0xca00dc01b037d 0x17201cc1710982 0x584515403b99aa) (w 0x20c013828b106e 0x1f843cd87450382 0x22f401d89150072 0x4640898909122e)))) (q (q (q (w 0x1df4016801b022e 0xdc00480210046 0x40058db7001e 0x25fc3be4009836e) (w 0x346c10a82f506ba 0xe2f789c10006 0x161c00dc1eb1405 0x464084877d10e6)) (q (w 0x248c1ae802b020a 0xc004893d139e 0xdc007800b1b6e 0x1c442fa40038002) (w 0x17c00240098006 0x1662c84b30926 0x56400084e10011 0x275438b80f88017))) (q (q (w 0x24ec4978da50e2a 0x67c1bf400f8efa 0x13fc1ba80d30842 0x865bf85a30b6a) (w 0x92465b81b30f85 0x1e045e98c5517d2 0x56c0ee87910f9a 0x84058887d0122)) (q (w 0x1df408c800f126a 0xc38881590016 0x230400080090b46 0x242401b89331276) (w 0x1482005cdb705d6 0x345c06885650986 0x27dc29287370dca 0xedc1dd8717048e))))) (q (q (q (q (w 0x2a145eb87610162 0xc38881bf014e 0x24cc49d88c11262 0x17bc00582eb1212) (w 0x246db8001042a 0x6c42d4021806e 0x8408281090b0e 0x401b82150bde)) (q (w 0x266db89090012 0x37468b82850611 0x1c5c12389f71512 0x2a143b080b10776) (w 0x4645fc897f014e 0x2c004877d001e 0x24ec499890905d6 0xdc6db80030e22))) (q (q (w 0xd2001c0030e02 0xc6da4009865a 0x184689800c8017 0x21fc0a680530b6a) (w 0x36492815902be 0x1df4004814f07dd 0x6fc3b08a89046e 0x101c0068db70026)) (q (w 0x6dc38089550cd2 0xdc4a58953124a 0x251c0058001005e 0x12a006c0031282) (w 0x13844a0877d14da 0x108c191400f82b2 0x41410a85630bd2 0x278400c81bf07d2)))) (q (q (q (w 0x743f087d50e8a 0x4005800f065a 0x254c01b8941129e 0x7645df40138006) (w 0x4c3be401b8ada 0x253c279800f0036 0x23140008941001a 0xdc4a58953124a)) (q (w 0x3600189470016 0x36dc27f818f1215 0x108c2a18a210efa 0x120c5e98b0502b2) (w 0xc000800d005e 0x94033400d8016 0x249450280411662 0x340008003006e))) (q (q (w 0x20ec2b98d90801f 0x21fc107821310ba 0x4e0ac815f14aa 0x2a3200dcdb702a1) (w 0x66442e810b0ae6 0x29b400989f31076 0x250449280b90efa 0x2c01b89530002)) (q (w 0xc007894f001a 0xa2c0b08a7c801f 0x34007802f0952 0xe4400580030002) (w 0x6dc01840018006 0x1fe469a40038002 0x6dc17980031afe 0xe00081e103ca)))))) (q (q (q (q (q (w 0x19a4098840709d9 0x1edc5448cb68017 0x5940d880050f86 0x23d421381b90376) (w 0x1f40d14005800e 0x15542b284ff0b6a 0x109c3ee80c90aa6 0x1c47a81b700f6)) (q (w 0x6425380cc801b 0x1f343a281c50106 0x32401f81d5001a 0x23d2006c1b70fba) (w 0x392007c0070036 0x27dc40087230d72 0x33043db8aa90cbe 0x2c3c07240138956))) (q (q (w 0x2a3c56b88150d0a 0x16cc27f85550f92 0x34260801308de 0x25bc2138005001e) (w 0x1ec2d1800711ea 0x24bc38588d504ca 0xd246a6817b002a 0xe7400589a313ce)) (q (w 0x1f7417983c9038e 0x6dc05f81231b52 0xdc00081e90006 0xcc1ba8a2a800b) (w 0x36a43ee80051442 0x6dc05f800303d2 0xdb45e740058002 0x1084543800d920e)))) (q (q (q (w 0x17945ba85e30ad2 0x2fc0ea842d04ce 0x16cc2378012801f 0x41c1ba861d084e) (w 0x1a403684c1018e 0x23d40ea85e50332 0xdfa009c2f3000e 0x12400780130ff2)) (q (w 0x1400b80bf05e6 0x7840f481b70006 0x10c01b800103ca 0x40db82f3000a) (w 0x2912002cdb50007 0x2e68983c90016 0x200440181e70ee5 0x32c4414400f8ada))) (q (q (w 0x1c8c39486b9034e 0x197c0bb800711ea 0x3c03a8685058e 0x2c4a784f30c3a) (w 0xd246a688c7007e 0xe44380802f007a 0x23144a08a6d017e 0xdc4a582f3124a)) (q (w 0x15b40db87dd0192 0x23d40018953128e 0x142d18001000e 0x584515828a8017) (w 0x2fc1c8802f001f 0x6dc3ee80050016 0x312a005c0030002 0x197c06c400d801a))))) (q (q (q (q (w 0x1084294840703a2 0x178c2608565001a 0x1c044aa85e516ea 0x253c30e80bf0722) (w 0x250400285a30092 0x231400388f503aa 0xdc4a58953124a 0x2c0db80010006)) (q (w 0x4179800b0086 0x19400c4001836e 0x1602280188007 0x3a005c00711e9) (w 0x36e43ee834913a6 0x336440e8a670072 0x22a419b813700b6 0x22b430e8ddf113e))) (q (q (w 0x22d4458804714de 0x6d2007cddf0002 0x2de42eb800b035e 0x20745548a8f14ce) (w 0x2e30e86e7102a 0x15942b680771149 0x37ec537870d0016 0x22c4023800f1146)) (q (w 0x22d44548895113a 0x377c000829b115a 0x4023400b866e 0x2e6c09e400f9bbe) (w 0xa45374015829a 0x534580804e802f 0x227c4548db90fba 0xc02d40198cd2)))) (q (q (q (w 0x299c45480050012 0x5443a81530f32 0x5c33484070032 0x227c19b800b001e) (w 0x29bc6ef8001116a 0x41828ddf0002 0x33f2001cd791bbe 0x1a44188371099e)) (q (w 0xebc393887506de 0x22c430e80590752 0x1400a8066800b 0x29bc05c803b1146) (w 0x22740018305008e 0x414d889f115a 0x13ea002c3371bbe 0xec5ba8013001a))) (q (q (w 0xc1453780810bca 0x140ea8007017e 0x444f88ad0006 0x7da001cd791bbe) (w 0x7c0018ddf0002 0x446bc889c8007 0x1600187071bbe 0x377c0088d7904b1)) (q (w 0xe00f80050006 0xc6ef80010a61 0x36dc44d4003803e 0x35e46ef80010006) (w 0xa15003e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h95 h97 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,Z808,(R u95 Z1633 95),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z298 u66 66),Z3947,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1021,Z1888,Z2859⟩,⟨⟨(R Z509 u66 66),(R Z4030 u23 23),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1260,Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,Z1442,Z2254,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z828,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654⟩,⟨⟨Z341,Z3967,Z341,Z341⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R u61 Z2918 61)⟩,⟨⟨Z543,Z4048,Z543,Z543⟩,(R u18 Z1306 18),Z2109,Z3221⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,(R u95 Z1485 95),Z2275,Z3635⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,(R u82 Z910 82),Z1790,(R Z2697 u114 114)⟩,⟨⟨Z393,Z3985,Z393,Z393⟩,(R u95 Z1169 95),Z2011,Z2977⟩,⟨⟨Z574,Z4067,Z574,Z574⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2157 98),Z3335⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4160,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1529,Z2332,Z3703⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3928,(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,(R u98 Z1829 98),Z2755⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2044,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z622,Z4093,Z622,Z622⟩,Z1407,(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨Z783,(R u127 (R u95 Z1589 95) 127),(R (R Z2483 u110 110) u111 111),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,(R u95 Z1638 95),Z2623⟩,⟨⟨Z309,Z3952,Z309,Z309⟩,Z1058,Z1898,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,Z1274,Z2077,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z667,Z4121,Z667,Z667⟩,Z1453,Z2258,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z840 1) 18),Z1764,Z2673⟩,⟨⟨Z345,Z3972,Z345,Z345⟩,(R u82 Z1115 82),Z1958,Z2946⟩,⟨⟨Z548,Z4053,Z548,Z548⟩,(R u82 Z1323 82),Z2117,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z709,Z4140,Z709,Z709⟩,Z1500,Z2285,Z3642⟩⟩,⟨⟨⟨Z177,Z3913,Z177,Z177⟩,Z937,(R Z1794 u97 97),(R u61 Z2708 61)⟩,⟨⟨Z402,Z3991,Z402,Z402⟩,Z1196,Z2017,Z2995⟩,⟨⟨Z608,Z4071,Z608,Z608⟩,(R u95 Z1372 95),Z2170,Z3388⟩,⟨⟨Z752,Z4164,Z752,Z752⟩,Z1536,Z2343,Z3721⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3934,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),Z2781⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2051,(R Z3097 u64 64)⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,Z1424,Z2226,Z3488⟩,⟨Z787,(R u127 (R u95 Z1597 95) 127),Z2488,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z328,Z3959,Z328,Z328⟩,Z1069,Z1905,Z2901⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,Z1283,Z2093,Z3177⟩,⟨⟨Z677,Z4125,Z677,Z677⟩,(R Z1468 u31 31),Z2265,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z866 65) 82),Z1770,Z2681⟩,⟨⟨Z361,Z3977,Z361,Z361⟩,Z1156,(R (R Z1983 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,(R u82 Z1331 82),(R u34 Z2128 34),Z3318⟩,⟨⟨(R Z721 u110 110),Z4151,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1504,Z2320,Z3668⟩⟩,⟨⟨⟨Z187,Z3917,Z187,Z187⟩,Z949,(R u34 Z1800 34),Z2736⟩,⟨⟨Z406,Z3997,Z406,Z406⟩,Z1202,Z2025,Z3003⟩,⟨⟨Z614,Z4076,Z614,Z614⟩,Z1381,(R (R Z2193 u47 47) u59 59),Z3432⟩,⟨(R u95 Z767 95),Z1542,Z2435,Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),Z1854,Z2788⟩,⟨⟨(R u65 Z452 65),(R Z4020 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1230,Z2055,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z648,Z4106,Z648,Z648⟩,Z1432,Z2231,Z3496⟩,⟨Z792,Z1606,(R (R Z2538 u97 97) u114 114),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z821,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z332,(R Z3963 u23 23),Z332,Z332⟩,(R u18 Z1082 18),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R u18 Z1293 18),Z2100,(R u61 Z3185 61)⟩,⟨⟨Z692,Z4130,Z692,Z692⟩,Z1478,Z2269,Z3618⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,(R u82 Z902 82),Z1780,Z2691⟩,⟨⟨Z383,(R Z3981 u23 23),Z383,Z383⟩,Z1161,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z563,Z4062,Z563,Z563⟩,Z1349,(R u34 Z2137 34),Z3325⟩,⟨⟨Z725,Z4156,Z725,Z725⟩,Z1514,(R (R Z2327 u110 110) u125 125),Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4005,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1214,Z2040,(R Z3015 u114 114)⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,Z1399,Z2200,Z3445⟩,⟨Z779,Z1548,(R (R Z2458 u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨Z287,(R Z3943 u23 23),Z287,Z287⟩,(R u82 Z1008 82),Z1880,Z2795⟩,⟨⟨Z488,(R Z4025 u23 23),Z488,Z488⟩,Z1239,Z2059,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z653,Z4112,Z653,Z653⟩,Z1438,Z2242,Z3506⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,(R u95 Z1634 95),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z300,Z3949,Z300,Z300⟩,Z1023,Z1892,Z2878⟩,⟨⟨(R Z510 u66 66),(R Z4031 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1265,Z2067,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,Z1443,Z2255,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R u1 Z833 1) 18),Z1746,Z2655⟩,⟨⟨Z342,Z3969,Z342,Z342⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R u61 Z2919 61)⟩,⟨⟨Z545,Z4049,Z545,Z545⟩,(R u82 Z1316 82),(R Z2112 u97 97),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z702,Z4137,Z702,Z702⟩,(R u95 Z1487 95),Z2276,Z3637⟩⟩,⟨⟨⟨Z174,Z3908,Z174,Z174⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1791,(R Z2699 u114 114)⟩,⟨⟨Z399,Z3986,Z399,Z399⟩,(R u95 Z1172 95),Z2013,Z2990⟩,⟨⟨Z588,Z4068,Z588,Z588⟩,(R u95 Z1368 95),(R u98 Z2158 98),Z3337⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4161,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1530,Z2333,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,(R u98 Z1836 98),Z2757⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,Z2045,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,Z1412,(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨Z784,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R u95 Z1640 95),Z2624⟩,⟨⟨Z315,Z3956,Z315,Z315⟩,Z1059,(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,Z1277,Z2080,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,(R u61 Z1454 61),Z2259,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z859 65) 82),Z1766,Z2678⟩,⟨⟨Z346,Z3973,Z346,Z346⟩,(R u82 Z1119 82),(R (R Z1979 u47 47) u55 55),Z2947⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,(R u82 Z1325 82),(R u34 Z2119 34),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z711,Z4143,Z711,Z711⟩,Z1501,(R u61 Z2286 61),Z3651⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R Z938 u23 23),(R Z1795 u97 97),(R u61 Z2717 61)⟩,⟨⟨Z403,Z3994,Z403,Z403⟩,Z1197,Z2019,Z2997⟩,⟨⟨Z609,Z4073,Z609,Z609⟩,(R u95 Z1373 95),Z2179,Z3399⟩,⟨⟨(R u95 Z753 95),Z4165,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1539,Z2344,Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3935,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2782⟩,⟨⟨(R u65 Z447 65),(R Z4017 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,Z2052,Z3111⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,Z1428,Z2228,Z3489⟩,⟨Z789,(R u127 (R u95 Z1598 95) 127),Z2513,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3854,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z818,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z329,Z3960,Z329,Z329⟩,Z1070,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1285,Z2094,(R u61 Z3182 61)⟩,⟨⟨Z679,Z4127,Z679,Z679⟩,(R u95 Z1474 95),Z2266,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z894 18),Z1777,Z2682⟩,⟨⟨Z372,Z3978,Z372,Z372⟩,(R u95 Z1157 95),(R (R Z1984 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R u82 Z1332 82),(R u34 Z2131 34),Z3319⟩,⟨⟨(R Z722 u110 110),Z4153,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1510,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3670⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R u34 Z1801 34),Z2745⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,Z2028,Z3004⟩,⟨⟨Z615,Z4077,Z615,Z615⟩,(R Z1391 u123 123),(R (R Z2195 u47 47) u59 59),Z3434⟩,⟨(R Z772 u111 111),Z1545,Z2446,Z3756⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3939,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),Z1856,Z2789⟩,⟨⟨(R Z483 u2 2),(R Z4022 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1234,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z650,Z4109,Z650,Z650⟩,Z1433,Z2233,Z3498⟩,⟨Z793,Z1617,(R (R Z2539 u97 97) u114 114),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,Z822,(R u98 Z1735 98),Z2647⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R u18 Z1087 18),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R u18 Z1297 18),Z2102,(R u61 Z3187 61)⟩,⟨⟨Z695,Z4131,Z695,Z695⟩,Z1479,Z2270,Z3619⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3903,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z903 82),Z1781,Z2692⟩,⟨⟨Z386,(R Z3982 u23 23),Z386,Z386⟩,(R u95 Z1163 95),(R (R Z2008 u111 111) u119 119),Z2966⟩,⟨⟨Z564,Z4063,Z564,Z564⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2145 98),Z3327⟩,⟨⟨Z726,Z4157,Z726,Z726⟩,Z1515,(R (R Z2328 u111 111) u125 125),Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4007,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1215,Z2041,(R Z3016 u114 114)⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1400,Z2211,Z3452⟩,⟨Z780,(R u127 (R u95 Z1583 95) 127),(R (R Z2459 u47 47) u64 64),Z3761⟩⟩,⟨⟨⟨Z288,Z3944,Z288,Z288⟩,(R u82 Z1009 82),Z1881,(R Z2802 u114 114)⟩,⟨⟨Z497,(R Z4026 u23 23),Z497,Z497⟩,Z1247,Z2060,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z654,Z4113,Z654,Z654⟩,Z1439,Z2250,Z3524⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z811,(R u95 Z1635 95),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z302,Z3950,Z302,Z302⟩,(R Z1046 u23 23),Z1893,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z512,(R Z4032 u23 23),Z512,Z512⟩,Z1268,Z2068,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,Z1445,Z2256,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3872,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z836 1) 18),Z1751,Z2670⟩,⟨⟨Z343,Z3970,Z343,Z343⟩,(R u82 Z1109 82),(R u98 Z1950 98),Z2922⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,(R u82 Z1319 82),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z703,Z4138,Z703,Z703⟩,Z1490,(R u61 Z2282 61),Z3639⟩⟩,⟨⟨⟨Z175,Z3909,Z175,Z175⟩,Z917,Z1792,Z2700⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R Z1178 u119 119),Z2014,Z2992⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,Z1369,(R u98 Z2163 98),Z3339⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4162,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1533,Z2341,Z3716⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z971 18),(R u98 Z1837 98),Z2767⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,Z2046,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z630,Z4097,Z630,Z630⟩,Z1413,Z2223,Z3465⟩,⟨Z785,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,Z815,(R Z1658 u128 128),Z2630⟩,⟨⟨Z318,Z3957,Z318,Z318⟩,Z1064,(R Z1901 u97 97),Z2897⟩,⟨⟨Z521,Z4036,Z521,Z521⟩,Z1280,Z2089,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z670,Z4123,Z670,Z670⟩,(R u61 Z1457 61),Z2261,Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z862 65) 82),Z1768,Z2679⟩,⟨⟨Z347,Z3975,Z347,Z347⟩,(R u82 Z1120 82),(R Z1980 u47 47),Z2948⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,(R u82 Z1328 82),(R u34 Z2122 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R Z719 u110 110),Z4147,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1502,(R u61 Z2295 61),Z3661⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,(R Z940 u23 23),(R Z1796 u97 97),Z2732⟩,⟨⟨Z404,Z3995,Z404,Z404⟩,Z1199,Z2020,Z2998⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,(R u95 Z1378 95),Z2185,Z3412⟩,⟨⟨(R u95 Z762 95),Z4166,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1540,Z2345,Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3936,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z985 18),Z1850,Z2783⟩,⟨⟨(R u65 Z449 65),(R Z4018 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,Z2053,Z3112⟩,⟨⟨Z634,Z4104,Z634,Z634⟩,Z1429,Z2229,Z3493⟩,⟨Z790,(R u127 (R u95 Z1599 95) 127),Z2525,Z3787⟩⟩⟩,⟨⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z819,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119)⟩,⟨⟨Z330,Z3961,Z330,Z330⟩,Z1072,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z529,Z4041,Z529,Z529⟩,Z1286,Z2096,(R u61 Z3183 61)⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,(R u95 Z1475 95),Z2267,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3900 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R Z900 u2 2) 18),Z1778,Z2683⟩,⟨⟨Z377,Z3979,Z377,Z377⟩,Z1158,Z1985,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,(R u82 Z1334 82),(R u34 Z2134 34),Z3321⟩,⟨⟨(R Z723 u110 110),Z4154,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1512,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3680⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z414 1),Z3999,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,Z2031,Z3010⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,Z1394,(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨Z777,Z1546,Z2448,Z3758⟩⟩,⟨⟨⟨Z275,Z3940,Z275,Z275⟩,(R u82 Z1000 82),Z1867,Z2793⟩,⟨⟨(R Z484 u2 2),(R Z4023 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1235,Z2057,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,Z1436,Z2235,Z3500⟩,⟨Z794,Z1623,(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,Z823,(R u98 Z1736 98),Z2652⟩,⟨⟨Z335,Z3965,Z335,Z335⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2912⟩,⟨⟨Z539,Z4046,Z539,Z539⟩,(R u18 Z1299 18),Z2103,Z3196⟩,⟨⟨Z698,Z4132,Z698,Z698⟩,Z1481,Z2271,Z3620⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3904,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z906 82),Z1782,Z2693⟩,⟨⟨Z388,Z3983,Z388,Z388⟩,(R u95 Z1166 95),(R (R Z2009 u111 111) u119 119),Z2968⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2151 98),Z3328⟩,⟨⟨Z735,Z4158,Z735,Z735⟩,Z1516,Z2330,Z3688⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3925,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4008,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1217,Z2042,(R Z3017 u114 114)⟩,⟨⟨Z620,Z4085,Z620,Z620⟩,Z1401,(R (R Z2217 u111 111) u123 123),Z3460⟩,⟨Z781,(R u127 (R u95 Z1586 95) 127),(R (R Z2460 u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,(R u82 Z1011 82),Z1886,(R Z2804 u114 114)⟩,⟨⟨Z498,(R Z4028 u23 23),Z498,Z498⟩,Z1248,Z2063,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z657,Z4114,Z657,Z657⟩,Z1440,Z2252,Z3559⟩,⟨Z805,(R (R Z1630 u31 31) u64 64),Z2594,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u95 Z1637 95),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z304,Z3951,Z304,Z304⟩,Z1053,Z1894,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z513,(R Z4033 u23 23),Z513,Z513⟩,Z1271,Z2076,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z665,Z4120,Z665,Z665⟩,Z1447,Z2257,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z838 1) 18),Z1763,Z2671⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R u82 Z1113 82),(R Z1955 u110 110),(R u61 Z2931 61)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R u82 Z1322 82),(R Z2116 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z705,Z4139,Z705,Z705⟩,(R Z1498 u125 125),(R u61 Z2284 61),Z3641⟩⟩,⟨⟨⟨Z176,Z3912,Z176,Z176⟩,Z926,(R Z1793 u97 97),(R u61 Z2705 61)⟩,⟨⟨Z401,Z3988,Z401,Z401⟩,Z1182,Z2016,Z2994⟩,⟨⟨Z605,Z4070,Z605,Z605⟩,Z1370,(R Z2166 u110 110),Z3359⟩,⟨⟨Z751,Z4163,Z751,Z751⟩,Z1535,Z2342,Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z974 18),(R u98 Z1838 98),Z2778⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,Z2047,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,Z1423,Z2224,Z3467⟩,⟨Z786,(R u127 (R u95 Z1595 95) 127),(R (R Z2486 u111 111) u128 128),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,(R u34 (R u1 Z1663 1) 34),Z2636⟩,⟨⟨(R Z321 u23 23),Z3958,(R Z321 u23 23),(R Z321 u23 23)⟩,Z1065,(R Z1903 u97 97),Z2898⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,Z1282,Z2091,(R u61 Z3149 61)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u61 Z1466 61),Z2262,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z864 65) 82),Z1769,Z2680⟩,⟨⟨Z352,Z3976,Z352,Z352⟩,(R u82 Z1121 82),(R (R Z1982 u47 47) u55 55),Z2958⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,(R u82 Z1329 82),(R u34 Z2125 34),Z3317⟩,⟨⟨(R Z720 u110 110),Z4149,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1503,(R Z2298 u47 47),Z3665⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,Z948,Z1799,Z2733⟩,⟨⟨Z405,Z3996,Z405,Z405⟩,Z1200,Z2021,Z3001⟩,⟨⟨Z613,Z4075,Z613,Z613⟩,(R u95 Z1379 95),(R (R Z2191 u47 47) u59 59),Z3418⟩,⟨⟨(R u95 Z764 95),Z4167,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1541,Z2354,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),Z1852,Z2787⟩,⟨⟨(R u65 Z450 65),(R Z4019 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,Z2054,Z3117⟩,⟨⟨Z643,Z4105,Z643,Z643⟩,Z1430,Z2230,Z3495⟩,⟨Z791,(R u95 Z1600 95),(R (R Z2537 u97 97) u114 114),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,Z820,(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,Z1074,(R u34 Z1911 34),(R Z2908 u119 119)⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,Z1287,Z2097,(R u61 Z3184 61)⟩,⟨⟨Z690,Z4129,Z690,Z690⟩,(R u95 Z1476 95),Z2268,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z901 82),Z1779,Z2690⟩,⟨⟨Z378,Z3980,Z378,Z378⟩,(R u95 Z1160 95),Z1988,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z561,Z4061,Z561,Z561⟩,Z1341,(R u34 Z2135 34),Z3324⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,Z1513,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3683⟩⟩,⟨⟨⟨Z194,(R Z3922 u23 23),Z194,Z194⟩,Z953,(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1212,Z2039,(R Z3013 u114 114)⟩,⟨⟨Z617,Z4079,Z617,Z617⟩,Z1395,Z2198,Z3439⟩,⟨Z778,Z1547,(R (R Z2456 u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨Z283,Z3942,Z283,Z283⟩,(R u82 Z1007 82),Z1877,Z2794⟩,⟨⟨Z486,(R Z4024 u23 23),Z486,Z486⟩,Z1236,Z2058,(R Z3121 u123 123)⟩,⟨⟨Z652,Z4111,Z652,Z652⟩,Z1437,Z2240,Z3505⟩,⟨Z795,(R Z1627 u31 31),(R u34 (R u18 Z2557 18) 34),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z824,(R u98 Z1739 98),Z2653⟩,⟨⟨Z336,Z3966,Z336,Z336⟩,(R u82 Z1103 82),(R u98 Z1937 98),(R u61 Z2917 61)⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,(R u18 Z1303 18),Z2106,(R Z3203 u64 64)⟩,⟨⟨Z699,Z4135,Z699,Z699⟩,(R u95 Z1484 95),Z2273,Z3632⟩⟩,⟨⟨⟨Z172,Z3906,Z172,Z172⟩,(R u82 Z907 82),Z1789,(R Z2696 u114 114)⟩,⟨⟨Z391,Z3984,Z391,Z391⟩,Z1167,(R (R Z2010 u111 111) u119 119),Z2969⟩,⟨⟨Z571,Z4065,Z571,Z571⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2152 98),Z3333⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4159,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1525,Z2331,Z3697⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3926,(R u1 Z212 1),(R u1 Z212 1)⟩,Z964,(R u98 Z1828 98),Z2753⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2043,Z3071⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,Z1404,(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨Z782,(R u127 (R u95 Z1588 95) 127),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3946,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1012 82),Z1887,(R Z2805 u114 114)⟩,⟨⟨Z504,(R Z4029 u23 23),Z504,Z504⟩,Z1251,Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z659,Z4115,Z659,Z659⟩,Z1441,Z2253,Z3560⟩,⟨Z807,(R (R Z1631 u31 31) u64 64),Z2604,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
