import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2387203 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981408) (lf 90119) (lf 90119)) (lf 11611234445) (lf 53332287332377) (lf 3359035)) (node (lf 43432789811215) (lf 1515577) (lf 2007269) (lf 3408241)) (node (lf 84628054144109948558278664) (lf 126457260597382) (lf 132506990739664) (lf 10469810204)) (node (lf 10805772432) (lf 62128917192777) (lf 1711436585126035516) (lf 639034))) (node (node (node (lf 2617368583) (lf 133057014022256) (lf 2617368583) (lf 2617368583)) (lf 62125695688749) (lf 51133398212635) (lf 3195205)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 66528037642313) (lf 3187075)) (node (lf 50029859676187) (lf 14564335817) (lf 134156727763122) (lf 827422)) (node (lf 1482925) (lf 120410819158163) (lf 3293443) (lf 827456))) (node (node (lf 92919001391241) (lf 63225878454323) (lf 68725718605853) (lf 3457359)) (node (lf 14161207443) (lf 139100905971869) (lf 9150666052578913616040) (lf 9664315408)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 9150688575524852891828) (lf 14362001443)) (node (lf 3288670217) (lf 7852433429) (lf 3375385) (lf 14362001486))) (node (node (lf 10403045515) (lf 16443154611) (lf 1135028616360984732) (lf 3375457)) (node (lf 47830836387863) (lf 1876169) (lf 16175177901) (lf 10201333784)) (node (lf 35736342749209) (lf 15906480269) (lf 66527500640313) (lf 475182)) (node (lf 32438747488267) (lf 5839052823) (lf 3260709) (lf 133055269191766)))) (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 25840603750407) (lf 66524816023593) (lf 6912794663) (lf 3539313)) (node (lf 84122774184073) (lf 7047028807) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 1368227) (lf 132505178546321) (lf 139104127525053) (lf 827450))) (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 1558296054712582170) (lf 3342661)) (node (lf 1204243) (lf 35738222026781) (lf 108807751456828358694338600) (lf 3416479)) (node (lf 32437673615371) (lf 15638012041) (lf 68727597867061) (lf 16241279006)) (node (lf 1368103) (lf 133605092909203) (lf 3514795) (lf 16241279040))) (node (node (lf 1006739467) (lf 16308920467) (lf 53332555702301) (lf 3342675)) (node (lf 7748434236364146507923) (lf 35738222010417) (lf 15839543466) (lf 126453501706256)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 991335) (lf 786467)) (node (lf 12416524455) (lf 14295916693) (lf 3391773) (lf 1876046))) (node (node (lf 13624369291) (lf 16443220149) (lf 1585320401323098192) (lf 3490145)) (node (lf 10268893319) (lf 125358554317000) (lf 139104396091597) (lf 136349643374616)) (node (lf 53330676293663) (lf 1504246261309030414) (lf 136905641107641) (lf 14362001454)) (node (lf 94569476931722) (lf 119311441649815) (lf 3211559) (lf 14630559834)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 119311441666201) (lf 3375425)) (node (lf 1187857) (lf 16711622837) (lf 127558852821190) (lf 3162487)) (node (lf 7969714099905612644488) (lf 5436416009) (lf 64329148424243) (lf 376862)) (node (lf 434211) (lf 50033618231379) (lf 139104060407996) (lf 16241279034))) (node (node (lf 13355835527) (lf 62126769446929) (lf 120960977617050) (lf 3375433)) (node (lf 3422740499) (lf 68723570860077) (lf 136904835915977) (lf 3383707)) (node (lf 120407060603019) (lf 50033081278475) (lf 136905641320629) (lf 1335342)) (node (lf 15503532199) (lf 1089988771796639890) (lf 3178765) (lf 14362001475))) (node (node (lf 5033287691) (lf 7852171315) (lf 121510733455517) (lf 3277145)) (node (lf 10182981059645553156114) (lf 1441187618644951072) (lf 1941613) (lf 138548129792016)) (node (lf 1288047087694594062) (lf 14832738507) (lf 843863) (lf 16107044899)) (node (lf 11879653513) (lf 16443482325) (lf 3408159) (lf 16643981390))) (node (node (lf 95117487743115) (lf 12416606359) (lf 16309346531) (lf 3211625)) (node (lf 14429642887) (lf 47834057990151) (lf 9298240007367613317292) (lf 10469359644)) (node (lf 53328528777233) (lf 62127843434573) (lf 136905573990584) (lf 1876014)) (node (lf 7315234859) (lf 118211594469526) (lf 3244331) (lf 133055537627226)))) (node (node (node (node (lf 1543577607) (lf 131956831289446) (lf 1543577607) (lf 1543577607)) (lf 1360113478899384334) (lf 1117012018962530504) (lf 3506497)) (node (lf 114910844559501) (lf 33539064422427) (lf 1908841) (lf 3309943)) (node (lf 1269787) (lf 14027399367) (lf 134706483585203) (lf 639006)) (node (lf 1417379) (lf 120410953392339) (lf 3187075) (lf 639040))) (node (node (lf 40133852209159) (lf 131953275011240) (lf 53332555817045) (lf 3293515)) (node (lf 10403094675) (lf 35738221912093) (lf 136905372803241) (lf 9664053264)) (node (lf 119857170497674) (lf 13758980235) (lf 139104933028053) (lf 1335360)) (node (lf 3825541159) (lf 6241853525) (lf 3277077) (lf 16107044931))) (node (node (lf 9597722763) (lf 4094074901) (lf 139103053717661) (lf 3490139)) (node (lf 954862087250813074) (lf 630857) (lf 13429734148748914294828) (lf 10201071640)) (node (lf 18144022470673) (lf 15906513101) (lf 8121131065) (lf 16643981347)) (node (lf 15637749897) (lf 5973401683) (lf 3522847) (lf 14362124374))) (node (node (lf 112711552868493) (lf 1466519) (lf 958565) (lf 3309933)) (node (lf 48929945346057) (lf 118210990497927) (lf 1657386792527724592) (lf 10469621788)) (node (lf 53330676293657) (lf 53331750412305) (lf 68726792364093) (lf 16643981358)) (node (lf 7315365933) (lf 53332287348809) (lf 3522863) (lf 1876064))))) (node (node (node (node (node (lf 286727) (lf 16912449632) (lf 286727) (lf 286727)) (lf 15906218155) (lf 66526963769417) (lf 3391803)) (node (lf 43433863553039) (lf 35737953542169) (lf 1892455) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 132506990739632) (lf 126454307012636)) (node (lf 319523) (lf 62128917192721) (lf 139104664527069) (lf 14362001466))) (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 35737416622121) (lf 50033349713947) (lf 3227973)) (node (lf 7674638256168252850316) (lf 1548349) (lf 66528037642281) (lf 3219847)) (node (lf 50031738724379) (lf 15638077641) (lf 1099011914909499570) (lf 1875998)) (node (lf 1876141) (lf 133604958691475) (lf 3326211) (lf 1876032))) (node (node (lf 110511187435657) (lf 63225878437907) (lf 68725987057749) (lf 3490127)) (node (lf 12013756563) (lf 139100905906333) (lf 15906660555) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 9298262528114529304756) (lf 14362632278)) (node (lf 3825541129) (lf 14564368595) (lf 3424537) (lf 14630469710))) (node (node (lf 11476787339) (lf 12685090997) (lf 53332555800657) (lf 3408225)) (node (lf 10256777027746147745798) (lf 1745101) (lf 16980484301) (lf 126454038577176)) (node (lf 53328528793625) (lf 8707854109071898132620) (lf 13872496542763149099064) (lf 524334)) (node (lf 10994466657705893576714) (lf 12617969311018801217558) (lf 3309861) (lf 136353804124246)))) (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 136903762043093) (lf 3277117)) (node (lf 43432789794823) (lf 66524816023577) (lf 128108608643271) (lf 3277173)) (node (lf 119307817394327) (lf 4899528713) (lf 1990771) (lf 138548935098396)) (node (lf 1400995) (lf 131955422757064) (lf 139104597410012) (lf 1876026))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 62125695688721) (lf 1558295504352788506) (lf 3162439)) (node (lf 1543675923) (lf 68723839311931) (lf 136905372803303) (lf 3473789)) (node (lf 50029859659787) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 16643981342)) (node (lf 56628003282983) (lf 133605361344659) (lf 3547567) (lf 16643981376))) (node (node (lf 1812045835) (lf 1089970077883973778) (lf 68725987057693) (lf 3424599)) (node (lf 29139004497941) (lf 1441187618913452080) (lf 15839346858) (lf 131951059927056)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 991319) (lf 1335392)) (node (lf 11342766217) (lf 14832836821) (lf 3490077) (lf 15435874382))) (node (node (lf 13624500363) (lf 16443154581) (lf 1585320401323098144) (lf 3514795)) (node (lf 118207768879239) (lf 1630279) (lf 139104396091565) (lf 138548666662936)) (node (lf 35736342732825) (lf 1504245711217672206) (lf 136904835801273) (lf 14630469678)) (node (lf 1417261) (lf 118761685926086) (lf 3326247) (lf 15369715802)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 26941189349391) (lf 136903762043033) (lf 3408193)) (node (lf 26940249612303) (lf 12416524441) (lf 127558852821158) (lf 3211639)) (node (lf 7969822190145161576596) (lf 7047159881) (lf 7718199347) (lf 475166)) (node (lf 434221) (lf 63228026200147) (lf 1139544861982818492) (lf 16643981370))) (node (node (lf 11208417415) (lf 132503030833297) (lf 120960977551514) (lf 3424585)) (node (lf 5570224147) (lf 68723570860061) (lf 136904835915945) (lf 83572547584016)) (node (lf 85772310036618) (lf 12175256454401242972170) (lf 139104664576213) (lf 475171)) (node (lf 127004935774343) (lf 1089990970819895442) (lf 3457297) (lf 14630469699))) (node (node (lf 2885902347) (lf 4094107701) (lf 139103053766861) (lf 3359067)) (node (lf 86321931657363) (lf 581699) (lf 68727060930637) (lf 10200793112)) (node (lf 1288047087694561294) (lf 15906480331) (lf 1684412238985478230) (lf 16107462768)) (node (lf 15637815465) (lf 16443416725) (lf 3440927) (lf 16912449614))) (node (node (lf 112709673787531) (lf 1515687) (lf 1089997568963535010) (lf 3309929)) (node (lf 963853893275631750) (lf 56630151012359) (lf 1974385) (lf 10469457948)) (node (lf 53330676293661) (lf 53331750412361) (lf 1121530463204868280) (lf 15435874350)) (node (lf 4094042157) (lf 1777753) (lf 3359023) (lf 136354072559706)))) (node (node (node (node (lf 2617319431) (lf 133056342933606) (lf 2617319431) (lf 2617319431)) (lf 1360112928808026126) (lf 977398781112287384) (lf 3522881)) (node (lf 114910844690577) (lf 1414163272303001642) (lf 66528037642343) (lf 3342711)) (node (lf 17044376608787) (lf 14564270279) (lf 133605898215603) (lf 14362001438)) (node (lf 1482915) (lf 133605092925651) (lf 3195139) (lf 14362001472))) (node (node (lf 9740205152083120300038) (lf 131953275011216) (lf 53332555817037) (lf 3342667)) (node (lf 14161191059) (lf 68723839311917) (lf 136904835670185) (lf 9664151568)) (node (lf 85837127663781805736280084) (lf 14698504331) (lf 139104933028021) (lf 1335363)) (node (lf 2751782921) (lf 7852466261) (lf 3162391) (lf 16241279043))) (node (node (lf 10403029131) (lf 7852236853) (lf 139103053652125) (lf 3539291)) (node (lf 1237015) (lf 11953940565911115726914) (lf 13429788191944442740780) (lf 10201096216)) (node (lf 35736342749213) (lf 14027432077) (lf 8121032793) (lf 16644333688)) (node (lf 8560118009301034123400) (lf 5973401671) (lf 3178789) (lf 15369683030))) (node (node (lf 112711552966797) (lf 12013854871) (lf 1876195) (lf 3342701)) (node (lf 48932092846103) (lf 127007083520135) (lf 1657386792259289136) (lf 117658213859356)) (node (lf 53330676293649) (lf 62127843434513) (lf 1711436585663037532) (lf 16912449582)) (node (lf 7315234829) (lf 66526963769431) (lf 3162419) (lf 15435874400))))) (node (node (node (node (node (lf 548871) (lf 15435874405) (lf 548871) (lf 548871)) (lf 12685025453) (lf 53332287234073) (lf 3473723)) (node (lf 25840603750411) (lf 66524816023605) (lf 7047274567) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 132506990543024) (lf 131951865233436)) (node (lf 352291) (lf 101553901283135817486237712) (lf 139104664527037) (lf 14630469690))) (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 1558296054712647754) (lf 3260741)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 62129453998121) (lf 3375485)) (node (lf 32437673615379) (lf 14027399305) (lf 133605831098546) (lf 15435874334)) (node (lf 1876149) (lf 133605361377491) (lf 3350935) (lf 15435874368))) (node (node (lf 900812294652502150) (lf 11289920812058490978322) (lf 53332555767837) (lf 3539279)) (node (lf 14161240211) (lf 103915929829532) (lf 15906463915) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 9298276040562678857908) (lf 14630469667)) (node (lf 7046897705) (lf 14832804051) (lf 3522841) (lf 786510))) (node (node (lf 13624270987) (lf 12416622741) (lf 53332555800609) (lf 3440993)) (node (lf 10268893331) (lf 1876173) (lf 16980484269) (lf 131951596797976)) (node (lf 35736342749201) (lf 1504246261309063238) (lf 136905641238745) (lf 548910)) (node (lf 10994520700901422022666) (lf 119311441748167) (lf 3326245) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 119311441764505) (lf 3326269)) (node (lf 43433863667727) (lf 11511308765289616048152) (lf 128108608643239) (lf 3309941)) (node (lf 119307280507017) (lf 5973352521) (lf 7852679251) (lf 286750)) (node (lf 1466531) (lf 114912656949392) (lf 139104597409980) (lf 15435874362))) (node (node (lf 10134610055) (lf 62126769446957) (lf 120960977617098) (lf 3211591)) (node (lf 5570207763) (lf 33539064504349) (lf 132506789404873) (lf 3506557)) (node (lf 50031738740763) (lf 1663051) (lf 139104933028083) (lf 16912449566)) (node (lf 56628003266567) (lf 1089990970954121427) (lf 3383707) (lf 16912449600))) (node (node (lf 1812062219) (lf 1482805) (lf 105181121517887267174711324) (lf 3178841)) (node (lf 46731190542357) (lf 1441187618913452064) (lf 129757540335786) (lf 133050571571216)) (node (lf 18144022454287) (lf 7315496973) (lf 942183) (lf 15435874339)) (node (lf 15637749927) (lf 16443449557) (lf 3522845) (lf 16107044942))) (node (node (lf 9887797121271134789642) (lf 1515699) (lf 1585320401323032608) (lf 3539297)) (node (lf 14429659287) (lf 56630151028807) (lf 132507057627309) (lf 10469228572)) (node (lf 53328528777241) (lf 1712209) (lf 136905574121688) (lf 786478)) (node (lf 3288703019) (lf 118761685926038) (lf 3162411) (lf 126458467762266)))) (node (node (node (node (lf 1335443) (lf 16912449637) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 136903762026649) (lf 3440961)) (node (lf 82209907429036952849072140) (lf 16711622825) (lf 127558852591782) (lf 3252619)) (node (lf 7969822190145161576584) (lf 5973286921) (lf 134706483716307) (lf 524318)) (node (lf 10773348927599370633250) (lf 63228026183699) (lf 1139544861982818492) (lf 16912449594))) (node (node (lf 13355901063) (lf 132503030800529) (lf 120410617757850) (lf 3162443)) (node (lf 3422773267) (lf 35738221977629) (lf 128108608430249) (lf 85771570872336)) (node (lf 119857237680274) (lf 14698520779) (lf 139104664576181) (lf 1335354)) (node (lf 15503515783) (lf 1744981) (lf 3490065) (lf 786499))) (node (node (lf 5033385995) (lf 3825639445) (lf 121510733389981) (lf 3391835)) (node (lf 99516339658901) (lf 614467) (lf 68727060930605) (lf 10200924184)) (node (lf 1288046537603203086) (lf 13758980237) (lf 2039929) (lf 16241279011)) (node (lf 12416524425) (lf 9003002018649834406036) (lf 3473695) (lf 119861129461846))) (node (node (lf 95118293082253) (lf 1515671) (lf 860261) (lf 3342697)) (node (lf 1253401) (lf 98531217821732469624815622) (lf 1657386792527921232) (lf 10469507100)) (node (lf 35736342700049) (lf 62127843434569) (lf 136904768684216) (lf 16107044910)) (node (lf 3288702989) (lf 53332287348821) (lf 3457327) (lf 138553095848026)))) (node (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1117012018828214424) (lf 3547567)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 62129454243913) (lf 3424633)) (node (lf 17044376608779) (lf 15638012103) (lf 134156727894226) (lf 14630469662)) (node (lf 1417385) (lf 118211795902611) (lf 3227907) (lf 14630469696))) (node (node (lf 9740205152083657170950) (lf 131953274978448) (lf 68725987057755) (lf 3359055)) (node (lf 10403111059) (lf 68723839311901) (lf 8855486620552901755048) (lf 9664200720)) (node (lf 85837127663781805736280076) (lf 119860459298954) (lf 136905641074869) (lf 639011)) (node (lf 7046766631) (lf 5973385237) (lf 3211543) (lf 16643981379))) (node (node (lf 11476770955) (lf 12416622771) (lf 1135028616763703500) (lf 3244381)) (node (lf 17044108140563) (lf 1679561) (lf 16980517101) (lf 10201186328)) (node (lf 53328528793629) (lf 15906611405) (lf 8121032761) (lf 16912449571)) (node (lf 1400875) (lf 5973401623) (lf 3195173) (lf 126458199326806))) (node (node (lf 1171471) (lf 1368215) (lf 1908965) (lf 3285391)) (node (lf 31337759285257) (lf 127008023044231) (lf 132507057856721) (lf 119857237147676)) (node (lf 88521223381137) (lf 62128917192781) (lf 1711436585663037500) (lf 524346)) (node (lf 11879686315) (lf 53332287348761) (lf 3326259) (lf 16107044960))))) (node (node (node (node (node (lf 155659) (lf 15436914790) (lf 155659) (lf 155659)) (lf 11879686285) (lf 66526963769369) (lf 3506491)) (node (lf 43432789794827) (lf 35737953443865) (lf 7047274535) (lf 3506545)) (node (lf 84628054252200188107194376) (lf 5973286983) (lf 132506722107568) (lf 133051376877596)) (node (lf 417827) (lf 132505178579089) (lf 139104664395965) (lf 786490))) (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 1558296054712647706) (lf 3293509)) (node (lf 7674638256168252833928) (lf 35738222026797) (lf 108807456308923179341512744) (lf 3391869)) (node (lf 50029859659795) (lf 15638143177) (lf 2007157) (lf 16107044894)) (node (lf 1026919682631073954) (lf 120410953375891) (lf 3482023) (lf 16107044928))) (node (node (lf 1138699) (lf 16308936883) (lf 68725987057741) (lf 3211601)) (node (lf 14161436819) (lf 138551150149804) (lf 15839543498) (lf 9664462864)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 991347) (lf 14631067738)) (node (lf 11879653543) (lf 16443416787) (lf 3375389) (lf 827470))) (node (node (lf 11476885643) (lf 16443187381) (lf 53332287299617) (lf 3473761)) (node (lf 118207768879251) (lf 1876181) (lf 15906480301) (lf 133051108442136)) (node (lf 53328528793617) (lf 1504246261309063182) (lf 136905641238713) (lf 639022)) (node (lf 11611234443) (lf 119311441748119) (lf 3162407) (lf 14630518874)))) (node (node (node (node (lf 1335431) (lf 16242221170) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 136903762043081) (lf 3350935)) (node (lf 9597698182) (lf 12416622745) (lf 128108608413863) (lf 3342709)) (node (lf 6789122479188201341064) (lf 7047094345) (lf 7852679219) (lf 1335326)) (node (lf 1859747) (lf 1728595) (lf 139104597278908) (lf 16107044922))) (node (node (lf 11208351879) (lf 62126769446953) (lf 990912328639266970) (lf 3342663)) (node (lf 1812127763) (lf 68723570860085) (lf 132506789404841) (lf 3539325)) (node (lf 120407060603027) (lf 50033081294923) (lf 136905641320661) (lf 376867)) (node (lf 10847144904496058220550) (lf 981902380739747986) (lf 3178761) (lf 639043))) (node (node (lf 2885804043) (lf 3825639475) (lf 139103053766869) (lf 3211609)) (node (lf 10182981059645284720658) (lf 1441187618913386528) (lf 15168258218) (lf 136349106503696)) (node (lf 1288047087694594070) (lf 14027432139) (lf 942167) (lf 15436374118)) (node (lf 12416589993) (lf 14564368533) (lf 3359007) (lf 16241279054))) (node (node (lf 86321394720907) (lf 12416606375) (lf 1585320401054597152) (lf 3178857)) (node (lf 14429642899) (lf 43435608825863) (lf 139104127393965) (lf 10469269532)) (node (lf 35736342732817) (lf 53331750412365) (lf 136905574121656) (lf 827438)) (node (lf 4094009387) (lf 118761685827734) (lf 3195179) (lf 131956025983066)))) (node (node (node (node (lf 89070240874630) (lf 16913309820) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417102) (lf 136903761928345) (lf 3473729)) (node (lf 82209907429036952849072136) (lf 16711622809) (lf 127008761233574) (lf 3277175)) (node (lf 7969822190145161560200) (lf 99135754527527676485877768) (lf 134706483716275) (lf 548894)) (node (lf 1384611) (lf 102158438002440724053245970) (lf 3162371) (lf 548928))) (node (node (lf 13356032135) (lf 97318323159184) (lf 1810525) (lf 3195211)) (node (lf 5570453523) (lf 68723839311925) (lf 136905372803273) (lf 9663922192)) (node (lf 119857237680266) (lf 120410282221707) (lf 134706483601589) (lf 524323)) (node (lf 1035920284480454790) (lf 7852433491) (lf 3522833) (lf 15435874371))) (node (node (lf 5033517067) (lf 7852204085) (lf 139103053766813) (lf 3473755)) (node (lf 117108525703317) (lf 680003) (lf 68726792233005) (lf 10201022488)) (node (lf 1318945) (lf 14832771277) (lf 8121131097) (lf 16241680498)) (node (lf 15637881001) (lf 1761367) (lf 3490079) (lf 14362083414))) (node (node (lf 112710479126669) (lf 12416508055) (lf 893029) (lf 3244397)) (node (lf 31337759301641) (lf 127008023060679) (lf 1657386792527921200) (lf 10469531676)) (node (lf 53328528744465) (lf 62128917192783) (lf 2072701) (lf 16241279022)) (node (lf 7315267629) (lf 48934106603545) (lf 3506479) (lf 827488)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 35737416622125) (lf 1794139) (lf 3178821)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 62129454243881) (lf 3449251)) (node (lf 32437673631771) (lf 13490512009) (lf 134156727894194) (lf 786462)) (node (lf 1482921) (lf 133605361361107) (lf 3260675) (lf 786496))) (node (node (lf 84122371432583) (lf 1466419) (lf 53332555816989) (lf 3408207)) (node (lf 12013723795) (lf 95509714816837451367415836) (lf 9150634525732254580904) (lf 9664225296)) (node (lf 103914386186389) (lf 1679437) (lf 9298276040563618513076) (lf 1335374)) (node (lf 3825606697) (lf 6241820693) (lf 3277079) (lf 16912449603))) (node (node (lf 13624254603) (lf 12685058227) (lf 995415378645057692) (lf 3318163)) (node (lf 17044108140551) (lf 1745097) (lf 16175177933) (lf 119856968712216)) (node (lf 18144022437905) (lf 14832738445) (lf 8120901689) (lf 16912769148)) (node (lf 32438747504683) (lf 5839151127) (lf 3227941) (lf 131955757547606))) (node (node (lf 25840603766799) (lf 101167016493206) (lf 1941733) (lf 3375473)) (node (lf 48932092846101) (lf 117661167575174) (lf 132507057660081) (lf 10469769244)) (node (lf 10805805208) (lf 53331750395921) (lf 1711436585662906428) (lf 548922)) (node (lf 12684992683) (lf 66526963769429) (lf 3211577) (lf 16241279072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8a416c47709b5 0x1af2417c22b0462 0x20be41786b90452 0x136a418c37706c9) (w 0x11dc27a84fb03ee 0x20d619082e89067 0x184441bc6b10b9d 0x20ee20386e29073)) (q (w 0xb3a41ec6b10c21 0x101c372483f9072 0x53a420c8230ffa 0x16ac30d4843825a) (w 0x1fea422c2d10c37 0x186241dc81d1076 0x211e2eb82d10b52 0x1e1a34ec69f0d39))) (q (q (w 0x11c42484849825a 0x213620882e89097 0x11ba427c6b10be5 0x20dc330485182d2) (w 0x180242ac15310a7 0x215e33086018d62 0x13022f9c83d0be5 0xd3c41a483d839a)) (q (w 0x216e358867e90b3 0x19da2ecc5ab0bb1 0xb6c26d86230d2a 0x16d633585b489b7) (w 0xb4242ec84f0cfd 0x1a142ea485f8452 0xaa438248618bea 0xb3415486fc90c7)))) (q (q (q (w 0x219e07583ee90cb 0x21a62a4854b0fb9 0x21a440e85510fc5 0x21b6096815090d7) (w 0x152c3b4486f82d2 0x6c440c48718ef2 0x5a40b286c690e7 0x11bc2b084fa90eb)) (q (w 0x1844330867f05a2 0x176c35085fa8ac3 0xb2a2fdc195048a 0xc6418048778556) (w 0x21ee430815090f3 0x21f60ff82030b19 0x140243fc6010c21 0x104c2ba488189ba))) (q (q (w 0x221629685209107 0x221e167883902a5 0x222635386a90cc5 0x5a445c4b70ad9) (w 0x16b4352488d8e86 0x22463358668911f 0x225623688938c32 0x1a143204897859e)) (q (w 0x190e33586428c83 0x223c2e748998bee 0x226e429846c911f 0x227635386a90c25) (w 0x227e0978131002d 0x1984450c6b10ca5 0x22962d486069147 0x1744453c6a90c05))))) (q (q (q (q (w 0x229645286589153 0x227e39a889f0f09 0x1a923a3c747002d 0x1ce400b48ab9142) (w 0x1d2e3a580168e73 0x178239ac735002d 0x33c0ca85b90cfa 0xb6c2d28628819f)) (q (w 0x103442648ad8bca 0x22be1d283ea909b 0x17d2458c893059d 0x185c10c85f58b4e) (w 0x1204162858c9167 0x6960d181a508fe 0x4d609b80110269 0x192a09bc23f0539))) (q (q (w 0x216c2e7464b8d3e 0x17e62d585f88b9f 0x1a9a45ac45305d1 0x16a42eb48b78d52) (w 0x1c5444b871e8b53 0x17fc35185dc8baf 0x152c40048b9832a 0x1d0c0d348bb8fae)) (q (w 0x187c16d47438fb6 0x205c3af81a6917b 0x1e0c2a587928ebf 0x1c6c2a5872a902f) (w 0x6542d285e4917f 0xb6c12a86290b4b 0x230606084308bcb 0x1982461c52d0ae1)))) (q (q (q (w 0xe9c1f648c5909e 0x1eac2a387a8918f 0x232e06180169193 0x1322466c52d0a3d) (w 0x22cc16748cf88e2 0x234e358863c91a3 0x235e1b488d58cc2 0x209246cc6a90ca9)) (q (w 0x15b246dc81f0956 0x19042ea48dd8a5a 0x1f72470c36911bf 0x54a471c7df0956) (w 0x152c3ed48e191c2 0xaa438548e59026 0xaa438148e78556 0xaa43c848e98f1a))) (q (q (w 0xaf43bd48eb8e0e 0x211c0a948ed8de2 0x22e645c828c91df 0x1cc400b48f19022) (w 0x1cfe39f801691e7 0x23d623d84810a39 0x23de10c886102a5 0x23e622d82c30291)) (q (w 0x10341cec39d07d9 0x6de0c481b691f7 0x23f60e381cd0a0d 0x154447fc54d0fc1) (w 0x1c9408f87029203 0x12042b749038f1a 0xc9c283490588fa 0x169c34149078642)))))) (q (q (q (q (q (w 0x132a485c4fb1213 0xfec3bc490d80d2 0x11043f3490f8ed2 0x132a488c6ff1006) (w 0x13c2489c1ff041a 0xb4248ac47f06b2 0x22cc1684917844e 0x246642e84f69167)) (q (w 0x246e02e80630139 0xb3248ec1cf046d 0x75c195491f913a 0x248635085968657) (w 0x248e0ca80090bb6 0x249610b85f3059d 0x165e2cc85970011 0x11822ccc8b70d01))) (q (q (w 0x21fc14f4927878a 0x16ae2d586089253 0x11ca304c4d10b01 0x133a239c18f08f6) (w 0x15f2495c06700d2 0x194267492d89a2 0x1374264492f80c6 0x216e42d863c9263)) (q (w 0x169e34185a70c2d 0x22d2341c4dd0b15 0x24ce21688b5889e 0x150249ac919042d) (w 0x9a42c54937879a 0x12b428049398b22 0x217642e82169277 0x18d249ec3d10b21)))) (q (q (q (w 0x14e42c746358d42 0xc7c18e81da927f 0x1dd411386ca9283 0x250a4a2c2291287) (w 0xe9421a4943905e 0x246648c8218928f 0xfc24a4c2b30de9 0xba24a5c033006e)) (q (w 0x74c25f494d8796 0xba225fc5010a0a 0x814162494f879a 0x254e18d82e892a3) (w 0x150a4aac3c505d1 0x255e2b6857504ce 0x8ee11e819d0475 0x8f630186a90c7d))) (q (q (w 0x180e24c85270ad9 0x12f24acc4990ae9 0x256e2b6857103ae 0x160242ec85d09f1) (w 0x187a2d6c5ad0d4a 0x187e16d80091242 0x255a0cbc197002d 0x15ba490c56d0902)) (q (w 0x22b40ca495d8932 0x257e1e6858a915b 0x25863ea81230df5 0x11aa4b1c31b05fd) (w 0xe0c23749659162 0x1a1e335868692cf 0x25a622983350865 0x1472433c84d10cd))))) (q (q (q (q (w 0xe7c218896b87a2 0x12ec207856c92db 0x15b40eb85708977 0xfc418d83ec83af) (w 0xd5c1af80a092df 0x10d41a8843092e3 0x25d6070814e92e7 0x17424bbc2b3053d)) (q (w 0xc6424a49798d52 0x11c428e497b8646 0x25fe454829e92fb 0xb324c0c20d0b15) (w 0x16b43294983857a 0x235423445ad884a 0x112329c37706ce 0x7544c2c02b063e))) (q (q (w 0x26262558506930f 0x11ba32ac9790ca9 0x262e0a8897990a6 0x53a4c6c08106f2) (w 0xe6419e498f823e 0xa4022499185d2 0x10a2014c0a70146 0x228c2354993887a)) (q (w 0x138c2634995884e 0x1a1e3438668932f 0x13024ccc3a50ed5 0x14dc29781a709c2) (w 0x11bc46a83649337 0x97427081a6933b 0x267e2b881d712b6 0x14824bcc979029d)))) (q (q (q (w 0x267e297840b133e 0x1c424d0c37709e9 0x25f44cf49a382c6 0x15243b9499f8a5e) (w 0x124a4d3c779134b 0x26ae0d889a9895e 0x1da24d6c37308dd 0x26c63b989af8aa2)) (q (w 0x11aa4d9c5490ef1 0x267c4d749b58cc6 0x267e3b987710e62 0x1b52314c62905b5) (w 0x267c4d949b78226 0x6cc4d4499f8ee6 0x124a0d9c1a709e2 0x6744cd8491006e))) (q (q (w 0x147429b85330366 0x1b524d4c2e308e2 0x22742c049b981da 0xaac0bc82cd1377) (w 0x13f627e856c937b 0x53a4dfc30107d5 0x4b44c9485390a6 0xd41f649c18e22)) (q (w 0x1a1c23449c387d6 0x26ac0d349c589ea 0x11c410184f1138f 0x272e0d884929393) (w 0x20c43ba84e1138d 0x15ec35386a90c7e 0x13443b88731087a 0x2724267832d0eda))))))) (q (q (q (q (q (q (w 0xb8c1f582eb0ece 0x14dc29387310ee2 0x1474299877b079a 0x124231fc99f08e2) (w 0x6744cd89c785fe 0x12bc4e3499b88e2 0x18fc4cd84f1034e 0x1dc44d482e30ed6)) (q (w 0x147429985370e62 0x232a31fc99f08e2 0x18fc4b6842d00d2 0x26a428e852507a2) (w 0x1dc4398899f08e2 0x12641f985748c7f 0xddc27a84691197 0x270c4df499b8ece))) (q (q (w 0x87405186b8933f 0x24e03e809302ae 0x58c4d4c12d12f1 0x104c06d86d50e22) (w 0x1d841f583f107e6 0xfcc4ae89c4937f 0x272614a8574938f 0x266a4e6c37709f1)) (q (w 0x1a9c35486630d02 0x149c2a2857b052a 0x1cc40d3877b0a3a 0xa544e3499b8ee2) (w 0x1d9c1bb89b312b6 0x91c0d3899b0a2e 0x1dd427384d10e62 0x1dec21e84df0ee6)))) (q (q (q (w 0x1dc431f82e909c6 0x754053882e9337 0x1de42988575034e 0xfcc24c849b043a) (w 0x11a427a84f902ae 0x1a043b3837708da 0x15ec35386a90cc6 0x10f44cd85210a4e)) (q (w 0x139c1ac84d10e62 0x137c3b9877506c2 0x18fc17484e30ef6 0x1daa0eac76d0ee2) (w 0xd741a981d5085a 0x7563b8863f05d2 0x151424dc4b31395 0x14742928261034e))) (q (q (w 0x138c27381d508e2 0x1dc4398863f05d2 0x18fe451846c83ab 0x1a060968169084e) (w 0x1a9e3b087110ec6 0x10f44cdc76706ee 0xe3c4e3c4e30ef6 0x26ba4e5c77503aa)) (q (w 0x272c4e7c2e90736 0x1db43b981d50ee2 0x272c26f89ce9397 0x272e3b981d50ee2) (w 0x272c3b583a5135d 0x26524e5c77303aa 0x1c443b1812d02d2 0xe3c21e89cf8ec2))))) (q (q (q (q (w 0x10cc03381e893a3 0xd4c1ae84e7099e 0x274e238839f05d2 0x147c1e1826d0ae1) (w 0x1dec271852d05d2 0x1cc44e9876b13a2 0x272c23881d50ee2 0x124c0e4857493a3)) (q (w 0xe3c4cd41c98966 0x69a4cdc43d03aa 0xf1c29882e909ce 0x275623881c90ae2) (w 0x7543b8873113a5 0x9740d349d39396 0x14b40e489d50a3e 0xfcc4cd877b09ca))) (q (q (w 0x7543b8873113a2 0x1dac3ba89cb08e2 0x9b428f425d93a6 0x97612e876c9337) (w 0x274629882470a3d 0x15ea311c62305b5 0x155c4e9c4f50b32 0x91c0d349d58ab6)) (q (w 0x1dc44e382e893af 0x271e3ba81d5071e 0x1244249803705fd 0x271c1cd887093b3) (w 0x125a4e3c25d03aa 0x21c241ec491107a 0x7544e3876b074a 0x15b212ec76d04ba)))) (q (q (q (w 0x12bc4eb49c78956 0xf1c28f847113b2 0x138426f82e90736 0x7543b8873104ba) (w 0x1c420eac9cb08e2 0x181c150825d825a 0x11a4334866b0ec2 0x1d9c4cf837707e6)) (q (w 0x1dec21e84c903ba 0x1474292852d047e 0x1d8a4e5c77503aa 0x162a4ebc29b0556) (w 0xc044df49db8a5a 0x14842b4827e937f 0x77419684ca93bb 0x18f44eb883113bf))) (q (q (w 0x198433586b10c0e 0xddc21e84690cd2 0x1ac648982c48c7b 0x276c2c6845b06a2) (w 0x145c123863d0ef6 0xbac3b089dd047e 0x26fc4a580f107e2 0xfcc3b3837703aa)) (q (w 0x1dc417489cb133e 0x25dc3b0463d8eea 0x19ac30384cb03ba 0xddc1f984690cd2) (w 0x1bc43bd8767133e 0x10b421b8455116a 0x1dac4b983350232 0x1dc417481d50c7a)))))) (q (q (q (q (q (w 0xa8231ec76d0eea 0x26ba334c761025a 0x12f231ec7730c7a 0x91c2904977839a) (w 0x3b420e49bf8a62 0xb6a4e5c3eb07e2 0xcd421646278c4e 0x1494130854493af)) (q (w 0x18f44d949dd8a3a 0xe1c282463d8ee6 0x26344b286b9043a 0x1d840b182ab025a) (w 0x1b5421e87110ec6 0x1d9c4cf83f30826 0xba431e8773135e 0x269c3b6877103aa))) (q (q (w 0x140425c81a6934f 0xd441ab825f1226 0x14b44ed85210b1a 0x1cc44d3877b1366) (w 0x1dc4174877303aa 0x235423649a78c7a 0x4b43b049e186ce 0x7a40fe850493c7)) (q (w 0x25cc216806706ae 0x1dac19a84cb0e62 0x1dc4174863d134e 0x235c237463d83aa) (w 0x269e205899e91af 0x15c24f2c1690ec5 0x19ac32c49e7882a 0x18f44d389b093d3)))) (q (q (q (w 0x8fc0ee86688c7b 0x113c2c546698e22 0x131c035833c889f 0xa2c4dc49eb8992) (w 0x162c3bd49b98ec6 0x26ca4f6c437087a 0x7a231ec7730c7a 0x2fc00b49b383fe)) (q (w 0x1cc443883ed1386 0x14741e6852f00d6 0x19644e049ef8a4a 0x19a43b086070cd6) (w 0x131c4f788ce8cb3 0x19a631e81d508e2 0x1dac2c886590ef5 0x19a4174833506a2))) (q (q (w 0x26cc19687710eda 0x11c429284c700d6 0x1cc40ea863d119e 0x196625585008c7b) (w 0x92a334c08102a1 0x12042a0424b831a 0x150e24085428a83 0x14fa0f4c18b03d1)) (q (w 0x12042a2453f8902 0x12f623e84bc8a8b 0x13c2260c47d0981 0x120449b44f188fe) (w 0x78e0c281e28e63 0xbd2253c475094d 0xb5419942f585a6 0x7960c281e48667))))) (q (q (q (q (w 0x14aa254c4750951 0x61c122452b88f2 0x136623b84d8848b 0x6ba1cbc2d7072d) (w 0x39c47d41af8306 0x1ee03d88f891f7 0x23c20c3c1870bf5 0x3c0d945fb8eb2)) (q (w 0x16862d080088367 0x222d1c5a30011 0x1674004459b8b36 0x262cf80088b3b) (w 0x6522cfc5db0329 0x177c0ca45db8bba 0x177e2f081948bbb 0xb6a0cac5e30329))) (q (q (w 0x189416d45e18c42 0x178e319831685b7 0x154a18bc631062d 0x1a4c2a946218d2e) (w 0x18c634c85528c4b 0x154a319c69b0aa5 0x1aa42e445538d22 0x170e34f85c28b93)) (q (w 0x16ca2f1c69f0bc5 0x19ac2e545b38d0a 0x16de30e85b68b97 0x17322e2c61d0b89) (w 0x1a8431545cd8c3a 0x16ee35085ba8c3b 0x17b22f3c6a10bcd 0x1a842a945ed8d42)))) (q (q (q (w 0x17be35185ee8aa7 0x166a315c6a30c6d 0x1a8c2ed459b8d46 0x178635185e08bb7) (w 0x17722cec6950b39 0x1a5431145dd8d2a 0x2633e80088c47 0xb6a2efc67d0bbd)) (q (w 0x197c31c42db8cfa 0x168632f85a08c6f 0x17aa313c65f0c4d 0x183c2fe45eb8c1e) (w 0x1836307860c8bfb 0x5a2d1c60f0b45 0x66c00b41898312 0x63e0c780168337))) (q (q (w 0x5a0c5c18b002d 0x66400b418d831a 0x183e39d80168333 0x5a31cc70f002d) (w 0x1d5c00b465f8e9e 0x19f63a980168cd7 0x69a00bc75b002d 0x4c0d3400f801e)) (q (w 0x5600a81a68027 0x26320d3c0671219 0x11fc0d9468582ce 0x63417e83ae8367) (w 0x3c0c64691818e 0x48c37846938026 0x1a5e1ae85048d2b 0x12fa34cc5a709f1)))))))) (q (q (q (q (q (q (q (w 0xf144b5469b89d2 0x147c1e385248d3f 0x1a8e46f81508d43 0xaec2d246a986d6) (w 0x160445584288e1f 0x1cee15984410246 0xb3a3a7c52f138d 0x13e23a9c2ab0b4e)) (q (w 0x26ec16747579212 0x22ae06083ae8eb7 0xb3a478c0c7075d 0x3c47946998d32) (w 0x148247cc013002a 0x24de11f890d871e 0x1d6a351c6a306cd 0x140428384d1043a))) (q (q (w 0x3c4479475b8956 0xbf4479496b81de 0x26ce17e83f0931b 0x109a4e0c61b0599) (w 0x20e416649ef8caa 0x27ce270850493e3 0x13c24fac14f0e21 0x27e626789f78406)) (q (w 0xa044dc828b136d 0x36c1f749b78ec6 0x27ee26e89ea9373 0x27f626c86270cf1) (w 0x1a447949ff83f2 0x270c2168431017a 0x280e1cc8a0187da 0x163c272826311f1)))) (q (q (q (w 0x14e40eb85710b16 0x4642194a058ee2 0x282629c858a940f 0x15c2505c38f07d9) (w 0x13ea506c2810a4e 0x109a507c2d10b4e 0x1642508c1210882 0x9a42a04a1384d2)) (q (w 0x285e01883f0942b 0x28562c58a150b21 0xba429981d513d9 0xe6c31e4a198ee2) (w 0x1ddc3b882e910e2 0x20f419c898c9437 0x18f423883a9098e 0x1dc44d2887103aa))) (q (q (w 0x20f650d87770ef2 0x10a44c6c9e30e21 0x28761a884c69437 0x145416181e90991) (w 0x10fc4f685910de2 0x1dc447c4a1f886e 0x28860b9896491f3 0x11a433088a11435)) (q (w 0x12bc10288f89437 0x286c1b685010a0a 0x145419c84c69437 0x1a0a50fc9ed143e) (w 0x11c428a84bf06ae 0x164429a8a1a9447 0xd3c1a884bf0d06 0x287c51184c7065a))))) (q (q (q (q (w 0x75431e839b05d2 0x20f443887770ee2 0xbd241ec77b0ed6 0xd9c4188a1b8046) (w 0x151c3bc4a2386ee 0x20f63b6883d144b 0x13401185a30c5d 0x20c41b38a23072a)) (q (w 0x18be1bb84250852 0x288e22c845b05d1 0x27943884a278b22 0x26dc135858c9453) (w 0x1d8c16782d10546 0x87411a823311f2 0xdb41bc85050d72 0x11b24dbca2908da))) (q (q (w 0xcb42124a299452 0x18f4238838f098e 0x23643318a289457 0x7542a487731456) (w 0x26da514c76b06ee 0x196c46c861b0cc6 0x7542a487731456 0x1dac3b38a290eea)) (q (w 0x28943bb8779121e 0x287c31e49b78ef6 0x7543bb8a19143f 0x13a450f4a298eee) (w 0x28a44db4a1f85d2 0x1dac3b6883d144a 0x754515483d8ef6 0x198445085490ee6)))) (q (q (q (w 0xddc23485470eee 0x1de43ba876d07e6 0x28a60ea8776936f 0xa4c13f85190c79) (w 0x269447c80ed0362 0x27b42c885350586 0xb8c20e84191452 0x1bc451287771432)) (q (w 0x1db44db8437087e 0x10663bd87670ef2 0x273a4afc3cb12bd 0x23e24d2c3f3071e) (w 0x269431e49b78466 0x1db45128777139f 0x285250cc76b107a 0x28b628584dd12be))) (q (q (w 0x1ddc514895f143d 0x106450c8437145a 0x1dac3b68771107a 0x18b450d44198ef6) (w 0x118c2f0836706ca 0x5e4166462d8806 0x18f41c786a6907b 0x10f43bc85470eee)) (q (w 0xeca50cc77506ee 0x286e1f783eb0182 0x124250fc67709b1 0x28b617b8a29895a) (w 0x1242517c38f084d 0x3b41f74a3185ee 0x15243b982f71467 0x101c36a83f303aa)))))) (q (q (q (q (q (w 0x28ac0ab863e946b 0x28943bb841f0832 0x28e617b83ee946f 0x15243b980ed146e) (w 0x1ddc48783f3146a 0x1de420386d5144a 0x27aa51ac77506ee 0x11c450c8a3785ba)) (q (w 0x15244ea877309a2 0x1ddc20f8779146a 0x27563ba8377144a 0x140250cc4711459) (w 0x140a516c31d0632 0x75251ac5050646 0x1dcc3bb8a3b9432 0xbf40da8496947b))) (q (q (w 0xce41d488f3147f 0x286426389eb0c7a 0x1dcc51e8a4188e2 0x1ddc487841f0a92) (w 0x27564ea8779144a 0x271417b84991095 0x1dcc1bb84d103aa 0x11c451b8a2a947b)) (q (w 0x1dcc4508a3d083e 0x11a42a488710cc2 0x28943bb877906ee 0x11c44ee49d593aa) (w 0x28ee51d8a40947b 0x29062a488710ee6 0x107c3bc89d50eea 0x131a4eaca250eee)))) (q (q (q (w 0x18b41968a4388e2 0x10ec3b2876f0ee6 0x13d2522c3fb0872 0x35408848339066) (w 0x12d4194817d11f2 0x19a4272884b0d72 0x234c31687110842 0xbdc344867f0bb2)) (q (w 0x1dec26881d509ea 0xfcc21f86f1087a 0x1b54231846507f6 0x10ec3b2876f080e) (w 0x20ca232c7730872 0x119452288d30cfe 0x1ddc231843d0eea 0x1dbc20186230cee))) (q (q (w 0x28ec21c843b0eca 0x15242ad877301da 0x1de448784070daa 0x27545128777083e) (w 0x18b61cd851c88cb 0x18b2419c1b10929 0x29043bc462d8a66 0x243e20f8a250eee)) (q (w 0x147a51dc2f70929 0x23e4520c2470a6a 0x11c442584e5096a 0x7543b9877705ee) (w 0x10f43bd8a250eee 0x1de4438854913aa 0x23e425a884a948b 0x1dcc17b82c30582))))) (q (q (q (q (w 0x5f436a44b58b22 0xb3c166882f0516 0x11bc3b1866d0c36 0x10642c881570546) (w 0x1dec21b841f0ef2 0x12d421f86f1087a 0x243c3ba8377148a 0x1bc4232854910e2)) (q (w 0x10dc21e843f0ef6 0x1de4512877713aa 0xba41cf863c8833 0xb0447c44658ee2) (w 0x188c32e844c896b 0x137c19a84c6889b 0xe9c09888f28cbb 0xcca487c42d0866))) (q (q (w 0x1461b4836500a2 0x26ca4eac355013d 0x36c4fa49b381e2 0x28061d28a0093eb) (w 0x119233ac5a50ce9 0x4c42304465866a 0xbdc1f54a25928e 0x2226444846a948b)) (q (w 0x224c2354a478afe 0x27043364a49859a 0x212c19383ea9383 0x1ddc1d2863d05ee) (w 0x21c42a485470ee6 0x106620c876b0ef2 0xcec16e82df1449 0x7a2438c3a50c7a)))) (q (q (q (w 0x1040ed4a2583fe 0x80c16e84f09497 0x11c452184cf03aa 0x6d417d8496949b) (w 0x125c18e8492949f 0x28861548a2094a3 0x1402529c2690a89 0xd444f54a5586da)) (q (w 0xfba52bc4711486 0x28b41f54a5985fa 0x297644d814e94b7 0x297e19083271101) (w 0x251a52dc4dd14b6 0x46409b4a618676 0xeba531c4310a42 0x13d2532c33d0022))) (q (q (w 0xc6450d4a6789a6 0xbdc50d4a6985be 0x36c5054a6b85be 0x27bc0a74a6d884e) (w 0x29be2d2868e93df 0x29c606f80871245 0x7cc15a822f01ba 0xb34168814f02a2)) (q (w 0x1db215ac61b0bb2 0x114417444198832 0xd744fb4a7388aa 0xba24fbc4c7099e) (w 0x149c2b74a75881e 0x22dc166857f0502 0x11b433686630c36 0x78a3adc75b06da))))))) (q (q (q (q (q (q (w 0x1d6a53bc5dd0be2 0xbe41f7475b8956 0x216e42d84f894f3 0xfba53dc4e90b15) (w 0x255a53ec2f7081e 0x23cc1d383a112c6 0x1dc42488493006e 0x271c1e389568743)) (q (w 0xf0c42c4a7f8956 0xe84261850114fe 0x1dc421884330676 0x9cc2ba43a18956) (w 0xcd41744a818926 0xc6c1f2840b085a 0x124c01b8a8112c6 0x26dc1c64a838922))) (q (q (w 0x26de2818501039e 0xb8c29e842d0986 0x255c2ba8a7f05be 0x1dc42558a83138e) (w 0x2a16140856e94ff 0x21643b183cd05a2 0x130c2818501043a 0xe1c2804a878ee2)) (q (w 0x224c5434a8989be 0x2a1e1f989e508de 0x3141e18a750761 0x29545434a75885a) (w 0x1ae45448a750986 0x2a0c08c83f30d0a 0x1dc425583a114fe 0xba21d0c76d0832)))) (q (q (q (w 0x102c1744a55896e 0x19c0f44a75881e 0x29fe26384cf09ce 0x149c0d388b71259) (w 0x53c2b888f30ba2 0xfbc06d827501e2 0xe9c08c8a7f0916 0xba419a842d0866)) (q (w 0x1dc450189570962 0x1d8c3bd87610556 0x93c0588a70925b 0x54414e822f045a) (w 0x46416782cd029e 0x10cc30d85d90b56 0x214419a86d50cda 0x24b41f98a750826))) (q (q (w 0x1d841bb81690556 0x1dcc1d087750ec6 0x1dc42a7854d0ed2 0x106439787650ede) (w 0x1dac388876d0eee 0x12c451843a18ef6 0x280e0788a58925b 0x23cc17b83a707d5)) (q (w 0x1dc419a833b05d2 0x124418d89d891e7 0x105c20a82e89463 0x29fe2a7876894e3) (w 0x255a541c54d0ee5 0x12ac4e38a8787a2 0xf2c1ab88349517 0xb7c25b8956906b))))) (q (q (q (q (w 0x2a3e26f8500951b 0x12ac5458a75106a 0x153c2a687690ee6 0x2a463bb84190ee2) (w 0x114453984b112ad 0x2a4e3b8815d0de2 0xaac2bf8a0d0599 0x22dc3b18761141b)) (q (w 0x11b433686630c36 0x10dc3bd8a93152b 0x1064548877506ee 0x23b408f829e9527) (w 0x77437887630ec2 0xcd41ae84550996 0x19b43b485ab14ea 0x2a4c1f984690a9e))) (q (q (w 0x10dc3bb84190ee2 0x1db4548877506ee 0x1c441d087771506 0x73c47c43a18ed6) (w 0x140c29d8575040a 0x137434184ab0b22 0x12c4019849491db 0x23cc1748a5905fa)) (q (w 0x1642019c771066a 0xfba479c4e51226 0xbdc2ba8a5984ea 0x69c27182e90962) (w 0x10cc48783a70266 0x1da40198a03085a 0x1ddc3b88a050a9e 0x138c17440338832)))) (q (q (q (w 0x132c0d381e8921f 0xcd44b484e311e6 0xcc2a7876914ea 0x2a0c20c87770ee2) (w 0xce1d0876b0eee 0x28d410e82d10ec5 0xbdc52c4a058502 0x12c42ba854f0ed2)) (q (w 0x296620c8771116a 0x29fe20c840f14fd 0x22d453f8a591505 0x1ddc3b883a10066) (w 0x3e40a940338ed6 0xaac16640f9812e 0x296609784308743 0x9fa53fc2ab059d))) (q (q (w 0xa442b74a91847e 0xcd44cb4a938a76 0xb7c1918956932f 0x2a5e2a7877692af) (w 0x1d6c3ba83771529 0x27943b087630556 0x1064388854d0ee6 0xcc3bd843d0eee)) (q (w 0x29b40a74a958eda 0x15ec30184f494db 0x198c45b86671212 0x2a6614885708c07) (w 0x22845364a9b8a7a 0x11b433686610bb2 0x2a76161859094db 0x224c5024a9f89ca)))))) (q (q (q (q (q (w 0x1ae43b1817b08da 0xdb41ab89b70712 0x140421b85750a76 0x137447684ab138e) (w 0x12d2476c4190eda 0x272225ac58f03ae 0x14ec47c89b78966 0x10fc3788a9f096a)) (q (w 0x4b453644b5886e 0x2796388876113ca 0x278c22d82b50de1 0x1d943b7877105d2) (w 0xb3415185910e5e 0x12d44f242b58c36 0x1da4476877506ee 0x10643b68033152e))) (q (q (w 0x73c2ba44b5952a 0x23b626e84b90a06 0x2a0a4f2c0410229 0x13ea25ac777096a) (w 0x94c06847538ea6 0x4840a681050202 0xfc4068c0db0e22 0xc2c2bf80090b72)) (q (w 0x14341c9839505d6 0x18bc011804d071e 0x194c4c9842506ca 0x153c3b4872f0eca) (w 0x2284469866d0b8a 0x11a433188b70cc2 0x131a080c43d06ee 0x27d20a6c3f10916)))) (q (q (q (w 0xe3c211814d1346 0x2634213414d865a 0x17644508101029a 0x2714336866109a2) (w 0x12ac3ba837708d2 0x10f424183f30932 0x1da420986d50066 0x12d420c87770a9e)) (q (w 0x22f418580d08203 0x165c1f8857f0b72 0x14341c983950012 0xbac011804d071e) (w 0xd941b38993084a 0x171446988a1116e 0x11a433686610cc6 0x10f439787650ede))) (q (q (w 0x29d2011c54f0ed2 0xddc3ba8771151e 0x8c3bb404d86da 0x12942f1402387e6) (w 0x188c2ee803905de 0xabc0f185f10b3a 0x15ec2bf82a109aa 0xe4c1ca85130846)) (q (w 0x1cbc3b2876f0a1a 0xaac4b240398662 0xe412e842681a3 0x1b543b88a75067e) (w 0x1ddc2a787690826 0x19b42d586650832 0x198c45b86611142 0xfcc019843d08d2))))) (q (q (q (q (w 0x29fc3b14039896a 0x8741c386b902ee 0x1dd426f85030a02 0x19b430d87610072) (w 0x13401183f308d2 0x104c36a8101087a 0x153c3b48a75067e 0x12d420c87710eee)) (q (w 0xa441740238066 0x5fc3b1823912ca 0xd7c4d182a31226 0x163441a835108b6) (w 0x1dc427189ed0b16 0x1dd436a876d07e6 0xa62b284ab0966 0x1db4011877b0066))) (q (q (w 0x104c207877114ea 0x10643bb854f0ed2 0xe3c2154039896a 0xbac06d88a107e2) (w 0x11bc4ce89790cc2 0x1ae4544877506ee 0x268c38889e30d0a 0x1dc453a83f30066)) (q (w 0x153c3b484130daa 0xe425a84190eee 0x2a7c37840398eda 0x167a026c437087e) (w 0xa7c1438283054e 0x37c2d582b50b2e 0x11bc4bc866d01ba 0xa4544877506ee)))) (q (q (q (w 0x1c444f186850d72 0x1dbc3b089a30ec6 0x103c1f9872f0eca 0xcc420986d50816) (w 0x29d427184cb03ba 0x12d43bb854f0ed2 0xe419687710832 0x1db4011877b0066)) (q (w 0x2692011c7771506 0xa6193863d087a 0x1da42a88a430ee5 0xa43b583a5066a) (w 0x18f40ea83c305d2 0x18f2014c771064e 0x11c418d8a3107ca 0x103c4e740339096))) (q (q (w 0xcc3b985510ed2 0x10f401184190052 0x1da4207863d1332 0xa401987730aa2) (w 0x11b2014c4190046 0x198c1b384fb0126 0xd541a786411212 0xcb44f5865711b2)) (q (w 0x29340ea8a2b06ee 0x11c425584b10eea 0x12643bd843d083e 0x18f418e83ea8073) (w 0x406353838f0127 0x14c454c414d86ee 0x141411986b883c7 0x23e4080836d06f2))))))))) (q (q (q (q (q (q (q (q (w 0x78c0a687750972 0x12dc0a687748203 0x1dec21e810103aa 0x1064011877b0052) (w 0x106401c8773135e 0x247c2bf40398046 0x5341558760829b 0xa5c3b186d502f2)) (q (w 0x15b42ba85270502 0xa420c843d0072 0xe9404940398ef6 0x12c42328a4c8127) (w 0x1da42a887730956 0x25ac1f6425d8126 0xabe50083a510e2 0x2a0215ac3ab0a49))) (q (q (w 0x15443b9833188e2 0x1dac12e82af0ed2 0x10643bd80290072 0x2692014c0230eda) (w 0xc9c31e81d513da 0x1d8434a89948073 0x27b41c7817908b6 0x18f436a876313b6)) (q (w 0x29d4207841309c6 0xcc3b985510ed2 0x14b43b883f30072 0x139402681008067) (w 0x75c2b681e311f2 0xe6296876d0066 0x12c40ea8a5713b5 0x154401c8768809b)))) (q (q (q (w 0xcc2b6804d0ee6 0xce296876d083e 0x75401cc8b513b5 0x212c4d8404d8ee2) (w 0x40618d8327081e 0x15b404984b11361 0xcc3b5804d0202 0x106401180290a5a)) (q (w 0xa6155875a8047 0x10b2019c68708d9 0x276a026c35d06a6 0x13453a409388a6) (w 0xd5c174404d874a 0x29d402680928203 0x24e275858c809b 0x75628e88f10a3d))) (q (q (w 0xba212ec4711259 0x80c0f442af89be 0xd961e382e886ab 0xe5645a8a0905d1) (w 0x10ca20cc68709f1 0xb7c22f442394e6 0x8b411785a488cb 0x12d61278186894b)) (q (w 0x1436313868d0a55 0x14aa2cec3511299 0xeec28645b994de 0x3bc1f6425b84b6) (w 0x14bc28e45e38752 0x160412d857a8be3 0xcc6255833084b7 0x137452f895f05d1))))) (q (q (q (q (w 0x18be422866c8c47 0x11ba31ec35112a9 0x199627a86538d0e 0x2962346c1b50929) (w 0xf0c1d946958756 0x12cc14a856e8d4f 0x1b5634384fa8d73 0x1d9a378c8a5053d)) (q (w 0x20d42b640238046 0xd74280472f8b16 0xf342a1476185d2 0xe0c20c89668ed7) (w 0x1db609184268833 0x33a068c43d01a1 0x3fc1de8255015a 0x4ec21381bf03ea))) (q (q (w 0x228416682cf027a 0x19b4330861b0b9a 0xef42f240cf8552 0x4ec0df81f50692) (w 0x112c4b240ff827a 0x225453f41f5857a 0x11c426743bd887a 0x1dbe15985808bcb)) (q (w 0x158a3b8c9bb14fd 0xa2c52444a7894e 0x4a42d14773880e 0xadc1664775824a) (w 0x95c2bf477b850a 0x167a422c2b7059a 0x1682438c21f0446 0x2882093c1270256)))) (q (q (q (w 0xa0c16648a5887e 0x116449f48f1854a 0x87c111819488b3 0x261c0ec857491f3) (w 0xa242d2491f930a 0xf341e1851c92ab 0xeba4c3c47112d7 0x314216498d8786)) (q (w 0x10dc23549938866 0x22ae1e188aa9333 0x52a451c8a30849 0x164205cc1470172) (w 0x27e24d1c2050412 0xba24d2ca4308e2 0x11c44c38a31064e 0x26c60908150935f))) (q (q (w 0x10c20b8c1710dd9 0x2a1c2b649c5916a 0x278e1a7838c939f 0x27b617483cb0861) (w 0xfba494c929059d 0x2fc0c646a78d4e 0x10cc1e2810093eb 0xc6c1804101886a)) (q (w 0xe9c4fcc3f107da 0x28161d285249403 0x27b2504c1ef1245 0x5bc16749ed92e6) (w 0xd54263416f8552 0xc9c24a4a21899e 0xfb44b789ec9457 0x296617b82e8949b)))))) (q (q (q (q (q (w 0x6ae0d681ab1245 0x163c2c6835d08bd 0x16662cc84fa835b 0xfba491c5ed0b3d) (w 0x125a536c327063a 0x27b2537c02f0062 0x27b61f883ed05ee 0x29fa541c49909ed)) (q (w 0x12ac2494a87844e 0xabe48382ae951f 0x133a54ac4b70a01 0x24d254bc4c906a6) (w 0x154440c49358452 0x23435b4aa18fbe 0x1fc3604aa38106 0x13ea552caa30e32))) (q (q (w 0xddc3324aa786f6 0x1c540b386bc8ccb 0x15443924aa98f3e 0x242427b4aab8e36) (w 0x1c6408f86f8955b 0x47c3824aaf8f02 0x11aa558c78f0e4e 0x13842644ab38896)) (q (w 0x2ade1bb8366956b 0x1c5255cc5510f95 0x20c255dc799011a 0x132419684d110b6) (w 0x19aa42dc377099e 0x2af64078013001e 0x1e2c009800f0e69 0x2afe39180128e6b)))) (q (q (q (w 0x18e2560c723001d 0x1cd255fcac1157e 0x5455f4735802a 0x5439c4abf8e46) (w 0x2b063d1800f0026 0x124a561c471092d 0x24f42a04ac588e2 0xe0c3e6453f8a7e)) (q (w 0x10fc385493d86f2 0xcc27d4ac7887a 0x2b2626e85028067 0x1fd2565c3a913f1) (w 0x2b1e56386fd0896 0x1822566c52d0b19 0x149c4864acf916e 0x24465638910921b))) (q (q (w 0x1ca2563c17b0e3d 0x1c6c45f854f13b6 0x2b4e1018abe95a3 0x288c1ab88b508bd) (w 0xc9c4bb4ad587a2 0x10ca56bc56f0ae2 0xf256cc33b0262 0xe3201ec3150036)) (q (w 0xddc236431585c6 0x1ca4566872a95b7 0x2afa56ec54d0a92 0x44256fc233046a) (w 0x71c55f4ae18086 0x2b8e280850709d6 0x1502572c17b0e29 0x2b8c18c85551096))))) (q (q (q (q (w 0x1ca2573c2df095a 0x1cac2968ae98a9e 0x167a573c71b15ce 0x7417a82530c3a) (w 0xda416882cf0386 0x16d43218611012e 0x2a9410c85f7109e 0x2b8c1eb836d0e32)) (q (w 0x1c3418184ad15ce 0x120c35b81a90e42 0x13745098682803b 0x81425b85088b6b) (w 0x1c942a48add0e56 0x1cba321c4eb1276 0x153439587290a5a 0x1c52509c7230a92))) (q (q (w 0x814388858d003a 0x125451a8ae5043a 0xe2435b8a130e4a 0x68432183230632) (w 0x164200ec4eb03d6 0x61a321c58d15aa 0x6fc12a80ad0a26 0x2654166813b053a)) (q (w 0x33c30d85cd0b56 0x48c23685d70cda 0x5cc390870d087e 0xba2056c7150e3e) (w 0xe94299842d069e 0x9562558502819f 0x151c2a6872b0e4a 0x2b6056871c8b9b)))) (q (q (q (w 0xdb42c38ad1019e 0x33e39186430546 0x33c2c588b50159 0x1c4c37685cd0e52) (w 0x190c15182c3040a 0x13ac0f5872306da 0x13ac1028504815b 0x132a2c3c0ad019f)) (q (w 0xba41a8850503fa 0x161c2c6859107a2 0x2b62758723015a 0x76056801d0e3d) (w 0x2202056c0690265 0x16322c3c723106a 0x14ec54c45cd89ba 0x23b454ccabf1427))) (q (q (w 0x2b562b2868295a3 0x1c54452821d0a09 0x1c7437682e909d2 0x22d451188350796) (w 0x1c8c25b871f15aa 0x2b5656883f30e26 0x161e56a858715a1 0x1c7c0bd88b108dd)) (q (w 0xfcc39186430546 0x1adc38a832106da 0x220410e8adf09fe 0x22c656a8ad11592) (w 0x161c458853b0d05 0x22c61c482e88b0f 0xecc50d800d0601 0x2b56160858e95a3))))))) (q (q (q (q (q (q (w 0x9b42b88a751319 0x130c1a9851f018e 0x266e238899a95bb 0x1c6a229c4530b15) (w 0x2b5c13f83e70aa2 0x147c29084710e4a 0x2b8e39185650ad6 0x2b9628f847112b5)) (q (w 0x5ec03189710d6d 0x1c7c0f4889108d6 0xd442bf84cb0d5a 0x1c4c38a82ab086e) (w 0x2b1e56386b692e3 0xdb43a981571236 0x74c0f4805d06c6 0x132c25e819d03b2))) (q (q (w 0x1c4411487131486 0x246e24c87270e2a 0x10f41bb85990afd 0xcd438c871d0e3e) (w 0x1c9c38882291236 0x1c4c38a82ab0932 0x25c42338a7e8b33 0x6740ec81d309f6)) (q (w 0x1c7c25e861b1212 0x15fc52186af0d56 0xaac2cc843706a2 0x14b4297872d05d2) (w 0x12645718ae50a4e 0x1c4411487130e46 0x1c72233c7270e2a 0xc6c42544bd887a)))) (q (q (q (w 0x6c455f46ab864e 0x11c428e85311237 0x80c4d58abe92e3 0x11c452184cf134a) (w 0x8340a486ec95c7 0x1344278873b041e 0xbf445f473b8e5a 0x2b9603582490c72)) (q (w 0x2b9e17f800d075d 0x2bae17e83a90c71 0x2b9e174833515cd 0xbec4f583ab0c71) (w 0x1a845758ae705ba 0x13140358ae50a4a 0x18e2262c4710e46 0x299653283ab0676))) (q (q (w 0x277413084e51235 0x2944532851d0a4a 0x1c8c16f82f705f6 0x11c42628a970992) (w 0x2fc4f682fe9237 0x130205fc00d0186 0x6cc4ec819d156a 0x14cc05f863905fa)) (q (w 0xcec1cf851d0a6e 0x246c17486a10992 0x11c439184c5152e 0x2ad439d8712817f) (w 0xba434f84c9157e 0x6ce2388723152e 0x6cc0ce89ab09e1 0x18b428e853707a6))))) (q (q (q (q (w 0x2c03482ff0736 0xba405f871d067a 0x13142648a971236 0x2fe2388723065a) (w 0x18b428e853715c5 0x6ce23882e30736 0xddc11481730bad 0x1c7c48887150566)) (q (w 0x9a413581490dda 0xd7438882470a3e 0x1c5219ec7270e5a 0x7640508aa3126a) (w 0x6c4249849903a6 0x138c393833d157e 0x6cc17484df06b2 0x17417f87110e26))) (q (q (w 0x1c8c005892f00ce 0x290c10184d10e32 0x11c405f84cf03ba 0x6cc48789dc85ff) (w 0x290c238872315d6 0xbfc45f81b3817e 0x251c03381b285ff 0x2fc26782ff117e)) (q (w 0x87405040bf88e2 0x6ce10d8215154a 0x2a8c1b483790e3d 0x22fa17fc0a10d6e) (w 0x2afa05fc0bf05ee 0x290c26782030392 0xb7418d82fb14ca 0x2fc298852f08e2)))) (q (q (q (w 0x290c2598ad2867b 0xba457389d9152e 0x11c43918aeb067a 0xcf605f85310a5e) (w 0x2afc25989710925 0x2fc2388a430406 0x175e1248638898b 0x19642cc8493006e)) (q (w 0x13141a7835106a6 0x149c39182e9152e 0x149405f85310a5e 0xbec2eb44c588e2) (w 0x11c419e8525098a 0x261c573433d8e5a 0x147c13685711442 0x18e417d84710a3a))) (q (q (w 0x147428f8aeb018e 0x2fc2388723067a 0x139443e88ce85f7 0x147c123849b157e) (w 0x147219ec4710a5a 0x133c19d872315ba 0xcf417d81e70992 0x1c7a262c471017e)) (q (w 0x1adc388822b10b6 0xba418c831f0142 0x82439384c50a5e 0x132454b8ab500be) (w 0x126c55f81e7099e 0x1c641758723048e 0x2fc19e82fb125e 0x22640d944c588e2)))))) (q (q (q (q (q (w 0x1c440e381cb05fe 0x80c02e8abf122a 0x6ce0d4871903ba 0x2a5c17482f714c9) (w 0xbec0058723099e 0x1a8429280bf067a 0x6ca0e5c471098a 0x1ac521892f05d6)) (q (w 0x79c55f84b30926 0x14c419e82fb0396 0x11c405f84c50a3e 0xba448381c88367) (w 0x124c0e381b309be 0x79c5218abf0966 0x1a8429881cb00d6 0xcf417d84c50a3e))) (q (q (w 0x2fe2388723017e 0x6ce26f84ad05d1 0x6cc26082dd1349 0x147c35085310a6a) (w 0x79c5218abf048e 0x125c0e6872300d6 0x71e05f884b08e2 0x6840f441cb86aa)) (q (w 0x119a17fc1c705f7 0x14642a284b10956 0x212c17f81cb078e 0x6d431c433d817e) (w 0x147a233c0c706ab 0x15dc0e38467067a 0xcf605f8471092e 0xd5624b824906a9)))) (q (q (q (w 0x1302233c4370b21 0x1cb429681cb146e 0x14941d5851f067a 0x125c0e681c706aa) (w 0x72e05f884b08e2 0x213c33f8aa70e31 0x28435b822b042a 0xc8c194863914de)) (q (w 0x7439384c10396 0x149419e872d0a5a 0x80438883550a3e 0x71c17f8abf03fa) (w 0x7340d4849903ba 0x2fc4258471092e 0x13945208abe838f 0x2fc4258497039a))) (q (q (w 0x72e23881c70992 0x1adc552822b1231 0x12641aa892f0142 0x2fc24b81a91096) (w 0x11c40e384c909a2 0xca42a2851f0e22 0x73426082df0646 0x1c9c05f884b092e)) (q (w 0x13c410782090342 0x71c26481cb152e 0x1a439d420188e2 0xf2438e871306aa) (w 0x1a7c350851d073e 0x80425882e90a5e 0x132405f884b0e46 0x71c267832d152e))))) (q (q (q (q (w 0x1a820e5c1cb08e2 0x2ad40d98abf048e 0x125c0e687230396 0x71c26480bf1096) (w 0x1a409c40bf88e2 0x71e13e83ee8367 0x72e51182c30b29 0x1464063c0c70495)) (q (w 0xff43e0420184c2 0xc744cf424b8dba 0xff43ff426187d6 0x27a43b6427d8dce) (w 0x9e41f642ff871e 0x9e6350896b0736 0x1c9419ec0bf0e51 0xaba1aac5490a8e))) (q (q (w 0xabe2ba856f079a 0x179c2f08005035d 0x6f4254866f0ce2 0x21d4563400588ea) (w 0x14662718590898b 0x45a2cac53d05d1 0xddc237411781aa 0x163c1ac894e8b33)) (q (w 0x175e19088350c86 0x1c461548173112d 0xd8403b82c50b21 0x216e1f388aa8e77) (w 0x2aa243ac47d12ed 0x6ec01e44c5898a 0x6ee299844e807b 0x29a2227c0150d25)))) (q (q (q (w 0xb8454646938642 0x143623c850c90fb 0x7d244bc90515ad 0x68c0e541f582e6) (w 0x6ae0c181aa8397 0x1dca03cc0790e75 0xd7c03c473b82f2 0xd7e3c5873480f3)) (q (w 0x151635085450a3d 0x4ca39ac02d142d 0x11aa3b9c00b001a 0xde436848ab9122) (w 0x11fc4f549058fa6 0x11f423f8502921f 0x246618083ee922b 0x13062498a510981))) (q (q (w 0x7a248dc3770ff5 0x24d626484c700d6 0x290c03581fd03d1 0x19d4254494f919e) (w 0x1b1c1bd87c48ceb 0x132454b84f086f7 0x4c00a801692e3 0x148a4bbc813001e)) (q (w 0xf1c1f645238a6e 0xca61948044934b 0x2776275853f0125 0x3c0098015031d) (w 0x540c44a1788f6 0x150e1e385429443 0x10a2305c5df0c15 0xe9428e4a37865a)))))))) (q (q (q (q (q (q (q (w 0x29a61d289c294cb 0x46e08e811b0b45 0x2b6a537c0df0b45 0xc6c4a646038c06) (w 0x10724a6c3ed07e2 0xc842ba4a8d8636 0x3b436943238646 0x2aa611586b69547)) (q (w 0x2436213890d0afd 0x15d2563c5490e49 0x2b4e2b7876b8ed6 0x2b5e1488295142d) (w 0x2b76033806b128d 0x163a571c3e102a5 0x17cc16549819302 0x3c0c545f3842e))) (q (q (w 0x3c39f4ae5802a 0x2b9e3e480150026 0x21b4575c11f0df9 0x14b42b74aed82a2) (w 0x2bae0968aea95df 0x4c00a800f0e95 0x48c09686ec95e3 0x85c430886c95e7)) (q (w 0x2bc63fc8af095eb 0x4c00a800f0cbd 0x5455e465f900e 0x2bde1d28a4c957b) (w 0x2be618e8327115d 0x1a7c457848b04c1 0x251c57c82e90b3a 0x16761d2843112e6)))) (q (q (q (w 0xdaa57cc08d10a9 0x27d41f64afb811a 0x2bfe0ad871e95fb 0x2c0638f808d0f89) (w 0x132a581c229059d 0x6f42544b05866a 0x23447b4b07890e 0x14ac2fe868e9613)) (q (w 0x15b2122c251048a 0x1e9a128c48108fa 0x21da240c945105e 0x1bc421445fd9376) (w 0x20be1bb87c08d1f 0x1f5c43bc1690e35 0x26ee2218626928b 0x1c3a41ec28b1079))) (q (q (w 0xdf4533470f856e 0x2c2e02781e494cf 0x2c3622384430c51 0x2c2e10a8b0b0431) (w 0x26ea4d6c4031359 0x840d749bb888e 0x20b2010c215042e 0xa944aa4b0f83e2)) (q (w 0x8a4167885f054e 0xcb455b87c092ab 0x2c4e04687c09623 0xba258acadb0f81) (w 0x179c0104b1794a2 0x2c3c0104b198b3e 0x18a431385eb0cf2 0x128c25083ff0696))))) (q (q (q (q (w 0x13ec27c846f08da 0x185c30c89091122 0x14618380508043 0x21ac2a384710fc1) (w 0xd2c26d44a18fc6 0x1f5434a86fa8947 0x136e21b843d0896 0x22aa2f5c43d08d9)) (q (w 0x15fc0a686ad0abe 0x15642ab8a488d2b 0x4a42cb45578d2a 0x22ae255856e8d2b) (w 0x2c1250fc5dd143d 0x8c45534a4989be 0x149435083ae954f 0x22dc46c890c960b))) (q (q (w 0xa7c4548154921b 0x7c186861e82ab 0xd2402483c10156 0x53c235846d0afe) (w 0x1a9409e813b02a2 0x18042e585a91122 0x47c225829d0c0e 0x10f452e40498566)) (q (w 0xb0c3a140ab825a 0x12bc56443498582 0x11b426884668b97 0x1864484889109f2) (w 0xffc31444678c2e 0x2c3e41b81508c3f 0x46409684330fa9 0x2c760ff84c89637)))) (q (q (q (w 0x52a58fc11f0539 0x14b42c743cf879e 0x13441b686589643 0x149c1f9857d10a2) (w 0x1f7c47188ab0aea 0xabc12a4b238fba 0x1f743ed87df11c6 0x241c1ae82e891c7)) (q (w 0x49434a49078a0a 0x2c9621e857e8d2b 0x24ea593c4e905d1 0x2c4c3b4497b92f6) (w 0x2a0e2688a829653 0x2c5a595c4dd0a09 0x241a58bc4710a66 0x218410b49078796))) (q (q (w 0x10f4096890c965b 0xba4527888c965f 0x2c6c4b683350676 0x128459481510232) (w 0x128643587830fb6 0x18d4013833306d5 0x2c3445e81290eea 0x2344d6815102a6)) (q (w 0x10f422384430f82 0x20dc46988910aae 0x5a416686110c32 0x1f5c3a087d90f62) (w 0x1da43f187830556 0x1f823bac71b0fca 0x26ec47c488d8a8e 0x198453f89ad149f)))))) (q (q (q (q (q (w 0x20dc2504b298c22 0x1ec426d87c11652 0x1da414287410fb2 0x155c21e87d5086e) (w 0x1f8c38d81690eea 0x1f943eb87830556 0x1f842a387e28943 0x2cba250c4a109b7)) (q (w 0x1d0a3bac12d026e 0x1882594c291052a 0xe7c4df4b2f85b6 0x12e425b82e90e86) (w 0x141428384e109be 0x193c2044b318fb6 0x824265464f8bc2 0x13442fe4b3383fa))) (q (q (w 0x77458d84cb086e 0x184441b85f302a2 0x1f5c0b482ab059e 0xedc05b82448be7) (w 0x22dc14e84270afe 0x21b42e888a711b2 0x17ca05bc43d025a 0x1224141836b065a)) (q (w 0x16fc31080e30356 0x86409280250012 0x20dc42788d302a2 0x221c30881e103be) (w 0x1f643d882cf124a 0x1da43e0808d0e82 0x1554285871b02d2 0x1f5c3f282ab0942)))) (q (q (q (w 0x215c53145f38f06 0x15c41f983cb08de 0x14bc1cf852104da 0xdb41c3838905d2) (w 0x8741138b310d86 0x2dc3ea87db0be6 0x5a43b487c1011a 0x12842aa850b0e36)) (q (w 0x1e0c3eb87e50556 0x141c2768a54816f 0xe1c458426d8a0a 0x2c6a136c26d09db) (w 0x2c4456d85f3886e 0x20dc469889102a2 0x8a416786110c32 0x1f0404680b70fbe))) (q (q (w 0xaac38d81690ed2 0x2de3c187d70fca 0xeec286819313f9 0x22dc2c0857f068e) (w 0xef40688613061a 0x34621e82ab059e 0x1b0c11a82330e85 0x20e10e89250106)) (q (w 0xa7c14d80b50969 0xa6e2a68b22816b 0x1f722fec90111c5 0x36c42146218a9a) (w 0x22c603a80a290af 0x51c23984370051 0x46408f86fb156a 0x1b0c0c0807f02a2))))) (q (q (q (q (w 0x8cc0fe8205040e 0x2dc25082971652 0x184441b871b0ed2 0x1f94155821d059e) (w 0xa6c3cd87d70f06 0x184c30c88b71122 0xaac3eb821d059e 0x1f8425087830fca)) (q (w 0x1f7c38d879b016e 0x138412a86208303 0x2dc3f084a11652 0x12843ef81810bfa) (w 0x2c4205bc79b016e 0x17cc0a841819626 0x6043e0808d15b6 0x186441b88d31122))) (q (q (w 0x2dc11482cf0c22 0x1e0c3f282ab0fae 0x21dc38d879b0ed2 0x119a05bc7d70f36) (w 0xa6e3e082d106ee 0x2bbc59083271445 0x10dc34143279186 0x17ce0d4827e8943)) (q (w 0x10a22fec4711481 0x1804450829f13be 0x1bec15482cf0c22 0x22d451187d512c2) (w 0x24ea310c4370fb6 0x17f444648e38712 0x7fc321493b816e 0x2cac2e58a350e86)))) (q (q (q (w 0x13743ed894f119e 0x1f8c435893b111a 0x10dc2c7493b816e 0x213c4178020929f) (w 0x120c3ec87b10c22 0x163c2718b168043 0xaa437d8a230b22 0x294401082cf0546)) (q (w 0x1e0c3ed87430362 0x17f423882290aee 0xdf41c0861e8043 0x18442b0846b12aa) (w 0x17dc42784371122 0x7740ff82150b22 0x139426088cf0352 0x1ec42388021033a))) (q (q (w 0x1f8c3c187410fb2 0x21ac44687df0452 0x2dc3cd87d71276 0x141a010c7e30ed2) (w 0x33a2fbc4ad0712 0x230c2368b2906da 0x259430c83f31122 0x276c1518437059e)) (q (w 0x1f7448084dd159a 0x11b414089c0819f 0x14e437d843f0ae2 0xba41a482a30faa) (w 0x12e43218623072a 0x28d4361836d070e 0x8741138b2b1592 0x33e3ed84dd019e))))))) (q (q (q (q (q (q (w 0x7742ba88590995 0xa8c10280831652 0x18ba041c7db0f82 0x10dc191846d0502) (w 0x14e404185910c86 0x2b241b6872f043a 0x2a4c3ed84dd1102 0x20e3eb80cf0956)) (q (w 0x13dc21b84d113b5 0x2bbc1f9849912ca 0x10dc58a40cf9186 0x33c59484e513b6) (w 0x1f7c3ee854d0fc2 0x186444886171212 0xc8e3eb82a3059e 0x26dc1f9882f08dd))) (q (q (w 0xb3c30c88910472 0x1f7c11483230546 0x1f5c05b87690106 0x1b0a1a4c0210f36) (w 0x25044b3841b0082 0x12540ed83f312be 0x1f5c25981b1136e 0x12c4310858a83b7)) (q (w 0x76c3a18a930a76 0xb3c30c88910692 0x1f7c11483230546 0x1e6c05b87690106) (w 0x76e0108b290f06 0x13442c2895d09ed 0x185c4848b2903b6 0x1f7c11482a3059e)))) (q (q (q (w 0x1da405b80210106 0x60438d41db8f36 0x184446981db1226 0x8a43eb82a3059e) (w 0x1e6c01080830fbe 0x1f820c0c0b70ed2 0x185c2a68909019e 0xc9c47f40cf859e)) (q (w 0x2ca406782a90df6 0x1f743eb87830fb6 0x13945668900819f 0x1f7c11487dd019e) (w 0x20bc23340cf8106 0x1252191c7d703b7 0x6c44db83278636 0x14ec31087430962))) (q (q (w 0xd263c1858d0b22 0x29c40d883270835 0x15bc2ba87430a72 0xc9e59487db1526) (w 0x12c41748a23127d 0x1bec1a484e3064e 0x1f6c19182cf0552 0x76c16743238f06)) (q (w 0xa0414d41db8452 0x28dc265429b8452 0x228410a81dd0532 0x19b433081a90bf2) (w 0xfcc18d846b092a 0x115c3ea829b0aea 0x12c40ed82a90df6 0x13942c884370c42))))) (q (q (q (q (w 0x1e0c0c080cf0646 0x20c3ef82290fae 0x1da43cd80b70042 0x20e4718a268043) (w 0xa5c25884170ae9 0x1f5c43b8020816f 0x9434a40218f36 0x606046886c819f)) (q (w 0x209a0edc2af0a05 0x11ba14dc54b0a9e 0x2043e842af90aa 0xc9e2a587d08647) (w 0xda21a4c54b0f55 0xbac24a441787b6 0x140e56d87d088cf 0x16160a988610435))) (q (q (w 0x214a2c6c83902a1 0x187e4ca846b07be 0x187c1ec83dd13dd 0x187e1f9896487b3) (w 0x17644698ae306d1 0x2382310c66d0cc2 0x188423783dd07b6 0x182e30582be87b7)) (q (w 0xba2310c05d0291 0x81412a462f867e 0xddc36546c3841a 0x119a365c93d0d82) (w 0x2340a944678352 0x2b923a0c0e10df7 0x49c47c47438026 0x1e0e4078abc8ed3)))) (q (q (q (w 0x27323abc7570ba9 0x1a1c56d47d78452 0x1a1c4d047d98fae 0x1b5456d468795b6) (w 0x10f436246d586ee 0xd5c1c647db8da2 0x12f625e872c8fc7 0x20be38282bd1049)) (q (w 0x214e56d889310bd 0x2c3a42ac43708d9 0xf6243bc6110232 0x742c343d9825a) (w 0x22360e98236803b 0x23861678299042d 0x238e45382ab0ee9 0xb3c109c213053d))) (q (q (w 0x1caa47fc6190c0e 0x12ac2ba435586aa 0x165c0e1859e9277 0x15fc1a389fe8387) (w 0x8cc45843478af6 0x22c603a81468af7 0x1b3a49ec36d014d 0x16542b8493f8a8e)) (q (w 0x250603b81428b2b 0x6ca458c2c31161 0x50a4aac3630172 0x43a4aec45101ae) (w 0x4bc39f410f81aa 0x15443c6495f8262 0x270621e83d892c3 0x1f3a4e6c54d1039)))))) (q (q (q (q (w 0xa4c4f249ef8a8e 0x16f62de80e293cb 0x86a4ffc43d0aad 0x2b320c1c1850306) (w 0x23e2513c4e50586 0x95c2be4a37849a 0x25564aa814684af 0x200452ac5490ff5)) (q (w 0x136e14d84da94c7 0xd7a55ec43d103d 0x206a572c2c30582 0x1f7648087dd0a9e) (w 0x19f2587cac70e55 0x2c46009800f002a 0x22b2589c1730df1 0x2c563a888090f72))) (q (q (w 0x82e163820b0285 0x43453880730139 0x2c5e29888aa80e7 0x1eac58dc5490f49) (w 0x2ca60ae86f49647 0x22f2598c4e90cb1 0x7f43a14b358b76 0x54259cc1d3166f)) (q (w 0x545824b3b823e 0x226c4d84b05889e 0x59c35a4b3d887e 0x2aa4393416782ba) (w 0x2cfe42a85909553 0x59e0b381710d6d 0x5c63c0808d0e25 0x14124c7c15d131d)))) (w 0xacf959e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1116972981198831736),(14,139104932995102),(16,1753174),(17,46),(20,5050916748228279694518374927654944),(25,34155991763780352531103776),(28,76473745663678469782593736),(30,1188999232510689289),(36,20771215915279992755492794126762762269),(38,76473745663674071132086487),(40,827043685943567028159850840137),(57,41376846295514314814552975067329970315),(60,1139523417747366029),(61,9334975834338937225364),(65,626470506366937860168507170961),(73,1139544862318100653),(85,309514329630138465305336471574),(86,111610900471954),(90,6368958896100940945220405467365416),(91,136904701452441),(92,8117414157133615882380),(95,16309346334),(99,133055068405939),(103,963137300016940955029874106391),(104,1393959929388056814236432653625227009948254240),(124,47525417885100442990887960881211252750),(127,212523165492200682788326650029407069528578917757329434),(128,8412701700842472407194),(135,55617266144289887205113992),(139,65288783476248604570755208),(141,123615100178952994481725446),(147,122407096840658888262115334),(154,14631010459),(155,1414228693312036890),(166,37783211921949166198521888),(170,18136064199188363872485390),(179,85771571437601),(183,11806208973588706598929),(184,3892699151),(192,86441553765684210439553055),(193,166029410197518),(195,34458075442046894512341010),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(210,16980418716),(211,15838961803),(213,2089335797133173826439968242941962),(214,9335151499467107565724),(215,1324114368224616454),(217,119860391796882),(219,126455112851590),(221,1139544312226996437),(225,16616688727486171559200521059907477510),(227,118761685827751),(228,1121523315976634537),(229,9335151509361906786461),(234,9003105606939157643476),(235,136905573990569),(237,9187564043776204144816),(241,136905506881717),(242,1342104577746755594),(244,11544125578),(250,4612122915974116933661),(256,16443400371),(261,623988277693590458920372224148),(265,94902890714776554564698127),(285,16107577488),(286,2744635),(290,4427745561524495081490),(293,963853889651286094),(296,16711983320),(298,1121528814205984944),(299,14020088505350335438901),(301,517249969341432039186687935647780430217282),(302,1121529913381937353),(304,1049465171511795922),(310,75264524628591469214933137),(316,133605831139541),(318,1089954680358510679),(333,16644980823),(343,29319698112917294823948302),(346,1094498968963268755),(365,14794739153262386675778),(378,12027736550504451858438),(381,12148105354),(383,15828256725347812728861),(394,117112015749264),(395,124523196739434889154707464),(401,1116958680366063631),(403,16643711054),(404,1049431082355728518),(405,65289669010057027776749704),(408,1121529914053157080),(409,1486237360156401674),(414,15503081502),(419,63140865388219903148654454255768895554),(420,16643711040),(426,2031646),(431,98967590600762),(434,1103507267192979656),(445,79172421288017),(458,76473745632148873740386504),(459,12470512451469814947858),(462,972895731307430035),(464,11806479192865622130720),(478,309514329630138468605683433504),(487,66498926925102680015872140),(492,29319845736439718850330655),(493,29319661219454985995280398),(523,12322825909438941618190),(524,34156139337730741036646417),(529,8412701696994047139994),(550,2515266406971510306941989988876316),(551,1026919683100868776),(553,1139544861982810317),(556,1139547609218121885),(562,995415378108162204),(563,127558851551271),(569,16242229475),(576,131951059410991),(589,136904701657257),(592,139104597450845),(593,307042076661126502511570075692),(594,123616834470152191827386402),(595,62481017768964913116192491671568973864),(596,13282196222757367775272),(602,34458075464564892649193490),(605,1121530462063894697),(606,1135026959375114270),(607,74962293209726508034818248),(608,9150666051479267508390),(610,1179681),(620,1639371844329504812),(621,16644980950),(630,1085492868750647441),(632,1135039063399170220),(638,9187577559523492823249),(641,106394622251642011513487392),(646,297140974714950986839901093940),(652,139102986543292),(657,8966135550450710519986),(661,13724918087124272185396),(671,9150688575525389566132),(672,1117027414004367540),(673,1135041812513841332),(674,9298276039463032750258),(681,1751966233396035670),(683,37783396411922745173442592),(688,1020099166546597742856454406176),(701,72845455256526777952116878),(706,14206428078128464511811598),(707,1139547611097038878),(710,1445673074652561422),(714,75264044959197960802336949),(715,14351864145614343323654),(716,12987016787981637378080),(717,14499438098204019736582),(718,8966167083895043580058),(719,14315123789751604543522),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,3023169),(724,3514655),(725,3547451),(726,37782916774058281973399612),(729,3481873),(730,139104395952309),(731,3547409),(732,2434178864865468816020628893401122),(733,3186967),(734,14462634676551925514246),(737,3449113),(738,3547417),(740,3416349),(741,1139543212379472041),(742,139104597450940),(743,3023135),(747,1139536064614637756),(748,3547423),(749,14499591230488700059682),(750,14647165183078376472610),(751,14794739135668052885538),(752,14499591248083033849922),(753,133605160050835),(754,133606166577322),(755,3186983),(757,12987070831177367158816),(758,3186987),(759,3219755),(760,1121529913046376658),(761,101167016362023),(762,3481903),(763,1085494517279621265),(764,3547439),(765,74957828291418468139728920),(766,139104530260149),(768,3383611),(769,41376602678799061265625369024492331040),(772,1711498158918041660),(773,2515266397298923014271456770277404),(774,3350845),(775,80273610948675),(781,3547457),(782,3187015),(783,65587804796810836253736992),(784,66497856824778177679360139),(785,1139543212178481356),(786,1765477032278147158),(787,14942313105852063088706),(788,15052993570294320398402),(789,3219787),(790,1139544311555875029),(791,125358554284109),(792,1819520227806593110),(793,1837534626316075094),(794,3187019),(795,3318091),(796,80273610948638),(798,1026942225236975816),(799,1562802403186180128),(800,3481935),(801,9335115476167445512380),(805,3449175),(807,2434136767347830231678982132613144),(809,1661881594719895584),(810,2842911),(812,1121528814205984976),(814,132506319544525),(815,1035926881885814886),(818,34156139369260888915304480),(820,10551893412126692425745),(821,1089951383434608754),(826,2434149150677748454006948261855266),(830,1080944184179867760),(832,240188176272891670370858786847),(833,139104597450972),(834,3579064710499651502097),(835,34156139369260889183739936),(838,127558852591751),(839,27808651491857247890653210),(840,69823509818040105039192202),(841,1089990971021205705),(842,117570471193471488694116358),(843,1085489020191482032),(844,34156139261156903793066016),(845,626472622171585122908373622984),(846,3449209),(847,133605831188693),(848,133605831123122),(849,24181431311140196295327758),(851,73148055835491134084399250),(852,23879015370781403396653070),(853,133606166700233),(856,111063359455388),(860,136905574113449),(865,1121528813870096557),(869,131951059804241),(874,34155991763780352463994912),(888,1562782060006162458),(893,10551893420373096783894),(903,123617277192009961460531234),(904,29319845686888028321480733),(919,76473745668182069678473425),(920,1117027414004408500),(922,118211594018951),(924,80273610948672),(925,4464548965583463874585),(927,80273610948686),(928,86441406191725022686732313),(929,1026919682631098536),(931,981864992377716826),(933,80273610948704),(935,9187573055923462799573),(937,309519165813032273038830600224),(939,1292595222710714416),(941,5050916748228279694518374927663136),(943,1135006073687965820),(944,72846340947973834312122568),(948,136128068075627420567365118791552516448262),(949,76171514217785310546690228),(950,12765561280206010277917),(951,14020088505352482938909),(952,309517654212968340240143351840),(953,10470252679),(954,8458542304514273450104985848602655),(957,11806479223652350337056),(961,1089970077414260850),(1003,111225344855148633803726895),(1004,279807093454708262015361998880),(1005,9298140877039728304144),(1006,16242229462),(1009,121510062260368),(1035,16644751418),(1046,1639378441399271468),(1047,9298239962829606625341),(1048,12322934001327489499206),(1049,127558852591785),(1050,125359158403281),(1051,3383583),(1052,2629919),(1053,1117019161626460249),(1054,11806461196059701379097),(1055,1292568831210160160),(1056,1117024659184681049),(1057,10551947470165694996502),(1058,114859759342597481028821024),(1059,1292568830941724704),(1060,52782665293851),(1061,133606233923782),(1062,1026940026482163865),(1063,3383599),(1064,12986944725439260139551),(1065,279803768724178326555694850080),(1066,1585388571379499040),(1067,10552217703737335218207),(1068,1026940026280878283),(1069,119861331779735),(1070,34156139261147557071765518),(1071,11806425149669892284448),(1072,2482463),(1073,8855139778499468304443),(1074,792347517355601883927392223264),(1075,8412683683694915035271),(1076,15436791929),(1077,16644882646),(1078,10551947470165694996494),(1079,86441775180659589822799886),(1080,117269494144196338226946082),(1081,1080956830509564006),(1082,1080992019110232231),(1083,1445740694684819470),(1084,126457864577158),(1085,1364608281359892494),(1086,9298280542513911234761),(1087,2629947),(1088,139104396050640),(1089,1121523864993988761),(1090,1139547611231568050),(1091,19647258394216945615552526),(1092,1715924790516842528),(1093,1121530463808848073),(1094,128104984314000),(1095,3121439),(1096,3514721),(1097,2892097),(1098,1445708812874547232),(1099,9187577558973266985127),(1100,2744623),(1101,1292586425543950368),(1102,3121473),(1103,707150362641645626),(1104,3383643),(1105,1589821252104241226),(1106,29319808829428677921341469),(1107,3416379),(1108,2580767),(1109,1121530463808970936),(1110,2028448957264014187371642338213922),(1111,1094495120471548102),(1112,76472675437228434505547921),(1113,19647110820272602746191886),(1114,1139536064883155144),(1115,3416445),(1116,297135834677144667480610062360),(1117,16644751456),(1118,14315123807345938333762),(1119,16644751390),(1120,990912324880752787),(1121,1139547611231617208),(1122,2892079),(1123,986407080079573139),(1124,16644980800),(1125,136901546549337),(1126,1139547611231699122),(1127,133606502359210),(1128,19647258394225192422604814),(1129,3383631),(1130,2892111),(1131,29319698112943135964528654),(1132,3416411),(1133,9298280537558256320614),(1134,1139547611231748312),(1135,2744607),(1136,6491118808599484406086204083363854),(1137,1032515439619671655611617468447),(1138,16644874454),(1139,1134992872366907451),(1140,1035913683047817277),(1141,1089956879381569597),(1142,1139547611097399465),(1143,19647110820264355939139598),(1144,11806208973589042167833),(1145,139102986518701),(1146,16309330130),(1147,14508844000472858901004302),(1148,122105197422654854925770786),(1149,118211795427475),(1150,132505111175335),(1151,1059696320886729280101571313679),(1152,16242098279),(1153,126454307012635),(1154,1134986279256858705),(1155,8892357585753643548848),(1156,3481969),(1157,1914091971019407408),(1158,1032515441575152628765896966170),(1159,125909249769676),(1160,138553096110173),(1161,13557538989),(1162,16175112368),(1163,11806208971939372072977),(1164,8486475169636828758150),(1165,1035890043547951183),(1166,101716705247376),(1167,1121515067826962569),(1168,9298280542513307254996),(1169,11031603344631304355874),(1170,19647258394225192691040270),(1171,1135028616293875868),(1172,19647258443765338347929626),(1173,15167873163),(1174,1121523315976626377),(1175,15167774859),(1176,139104396001450),(1177,9335079442422691348680),(1178,15839543468),(1179,134156726722611),(1180,139104060407989),(1181,1121528813870317752),(1182,6493974569610130817105),(1183,136349106462736),(1184,66498483964537087903039633),(1185,131951059542065),(1186,117653516066849),(1187,1094495120404332698),(1188,702630265642000443),(1189,118211594215559),(1190,8412710711340798935190),(1191,139104597016669),(1192,103915929870492),(1193,1026940026280837319),(1194,4787193425973211725245748555784332),(1195,76171514204266814009647305),(1196,136903694680169),(1197,75264635363109006095352008),(1198,66196547657538609962229900),(1199,986374640459890766),(1200,15435751482),(1201,119311374540934),(1202,29319845722916825407553568),(1203,12987016787981636993041),(1204,139102919434394),(1205,133605831155925),(1206,1094498968963555482),(1207,118211594494102),(1208,1135039062660710570),(1209,120410617782426),(1210,10551929440923711389721),(1211,1116991675178483832),(1212,29319698112917294823981078),(1213,1085497268072161446),(1214,134156727935186),(1215,1292566082363932698),(1216,139104597278893),(1217,11806479192865420607517),(1218,109412682498185),(1219,133606166700245),(1220,1121528813870252208),(1221,29319698112917294823981070),(1222,981904030141407378),(1223,10551974491763392094230),(1224,68916704768357243251392650),(1225,120960977551507),(1226,29319845736440270149648410),(1227,139103389311181),(1228,1585388571379564576),(1229,134156727935161),(1230,29319698112943136233275424),(1231,1035946675981140168),(1232,13577312604388730871887),(1233,139102986313901),(1234,1103500670391722134),(1235,9187514494833447813320),(1236,240187873930747283524966146070),(1237,132506655146153),(1238,12987052816778052313120),(1239,8966158076695654613196),(1240,10551947455322220896270),(1241,127008023134343),(1242,1873550777474809888),(1243,136904701575337),(1244,118761685827607),(1245,122408351372412926619615298),(1246,309517654397557380915957006361),(1247,136905506832565),(1248,37782510941182860168790047),(1249,118761685926023),(1250,9335079442422691332250),(1251,1121530463808970968),(1252,136904768684201),(1253,9150553451042149302470),(1254,136354877866099),(1255,76171514204269013838307544),(1256,136905506963637),(1257,37783212016548400826384464),(1258,62871706699349633019265160),(1259,120960977617101),(1260,1044962122311319752),(1261,1139547611231781084),(1262,76473708765689468830515373),(1263,15838306347),(1264,29319845686895725909377038),(1265,114912589840528),(1266,7969754636150751019153),(1267,1121530461929537689),(1268,3514715),(1269,129757540466892),(1270,69823878784448976383066262),(1271,16241336398),(1272,1292568831210225696),(1273,132505111232685),(1274,98416425255046),(1275,1135039062661112010),(1276,1035946125889290374),(1277,1139543212044271820),(1278,277331515718236839119298248748),(1279,37783396411922195417628704),(1280,8486488680432355401862),(1281,127008090284167),(1282,1094498968963571890),(1283,120960977551387),(1284,16616688737389691836617105506075492358),(1285,118761685434451),(1286,7708108006276379231926934898696224),(1287,34155991687204313848217632),(1288,12765709898993713274909),(1289,139104932790453),(1290,9335169527061367455956),(1291,124806650757288),(1292,1094507216106086601),(1293,8929206035155875692742),(1294,129757540491469),(1295,277331515718200797126260490274),(1296,68915413320611904489603206),(1297,1139536064882999453),(1298,12684976266),(1299,1139547611231264925),(1300,1085494518957547718),(1301,1040450824424702118),(1302,132506990485703),(1303,1558361475721682970),(1304,1044962122311344342),(1305,118761685827737),(1306,132506990485680),(1307,122108185952827929656680482),(1308,1040450275608436886),(1309,1044962121573015718),(1310,76171477315283916290687186),(1311,127008761372807),(1312,139104530219189),(1313,133606502359242),(1314,1040450275608510665),(1315,37783211944482009621430304),(1316,132505849667754),(1317,70124486732194071539032209),(1318,8412701704141543784598),(1319,170157800778040553344717729201773397532706),(1320,127008761258150),(1321,1135043461982617789),(1322,15436030048),(1323,1094504467327066330),(1324,8523422700980582056135),(1325,1139543211306008777),(1326,29319845686869884500394006),(1327,139104395927753),(1328,1094495120403939467),(1329,16644882528),(1330,1099011914909573335),(1331,13577366650333038387277),(1332,1094495120471548039),(1333,8929264583050610270409),(1334,128107534688406),(1335,1012654900665982928595003260938),(1336,1121521666105114777),(1337,1026942225773822109),(1338,1121521666105204940),(1339,247603725590029681966163705866),(1340,972895730502123655),(1341,1139544862318362829),(1342,1121523315238314134),(1343,11806479192865622065184),(1344,1121523866068074712),(1345,1657454970637525040),(1346,136905574121529),(1347,96718677547955175890878481),(1348,132506722082961),(1349,623997044361412295409798979800),(1350,1117012018828206232),(1351,1121528813870399654),(1352,101166211055667),(1353,139104932921525),(1354,1121528814205796553),(1355,15168282794),(1356,9335174016363048271902),(1357,136903694917813),(1358,1139540462862180509),(1359,139102986281117),(1360,131956832125040),(1361,118207633670168),(1362,9664061455),(1363,13577312602188029632529),(1364,1080943078694838302),(1365,15436791838),(1366,1914091971288039472),(1367,10469621787),(1368,131951865233435),(1369,12987070831177165439005),(1370,132506319167658),(1371,12322934001327489499150),(1372,15435751502),(1373,4295352335),(1374,9298194897145512566875),(1375,98967590600734),(1376,98967590600768),(1377,133606166544550),(1378,133606233923750),(1379,15436029982),(1380,139104396050608),(1381,8966153565944704819334),(1382,1139547611231781052),(1383,126039408962314107372666940),(1384,599232500292505206097327055048),(1385,9298280542513306992820),(1386,1139544860908757149),(1387,136904432885932),(1388,120960977182859),(1389,12987016787981905813536),(1390,1094495120404078731),(1391,1085466478122246174),(1392,65289410570967669760229521),(1393,10551929462364255281166),(1394,1139514620849135674),(1395,98967590600782),(1396,16241057822),(1397,981870484633411611),(1398,86446239585456102966550542),(1399,1139547611231748280),(1400,98967590600800),(1401,85768014356507),(1402,225322920576877649162462814222),(1403,8966144560948835467414),(1404,13023757126250176700438),(1405,12322780866295170981919),(1406,7969961829223145488518),(1407,52780920479773),(1408,6442835983),(1409,11806425149670160719904),(1410,601707776203323071159241900200),(1411,1621361843598065703),(1412,23878056036510077672480790),(1413,91284893901607603404111910),(1414,123315045737123898500644930),(1415,16644882462),(1416,8855464075063215849584),(1417,702614873418768417),(1418,594245071879327059109264850984),(1419,9187573055923462537397),(1420,50180425894263872336332128754988285986),(1421,15436030016),(1422,129757540229293),(1423,11584825526706189361181),(1424,1139547611231649980),(1425,16644882496),(1426,14020088509750865256508),(1427,9335137999114659856584),(1428,702614872478982175),(1429,139104395854000),(1430,1292559484488859662),(1431,2434171433598455653919885563068482),(1432,9335174030110903369933),(1433,13557440685),(1434,10293733599277256081474),(1435,1026919682966642856),(1436,1049464069583937707),(1437,10551803340134145040398),(1438,29319808793381737081315342),(1439,106394807241541537069924384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387203,get4 s2387203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21760ee84d110b9 0x2ba25a0c47109b5 0x56437f4ae9817e 0x1b940bc87a69687) (w 0x5a40b186d8968b 0x5a40bc86d2968f 0x4c00787469693 0x202c5884747802a)) (q (w 0x2d2e2a588229623 0x1e4a3a3c7eb0e8d 0x16dc07c4b4d880e 0x80c52140f98bb2) (w 0x10f43e94b4f8bca 0x1bac203882a96a3 0x2d365a686d696a7 0x1f4a5aac44b0e11))) (q (q (w 0x1c125abc6f90896 0x20aa5acc8250896 0x27bc3e84b5596aa 0xc9e19387c093df) (w 0x1f063ea85510fd9 0x2d6e3f28551103d 0x1f563f9854b0fa9 0x1f2a5a5cb4b0fbd)) (q (w 0x1e625aec7d10a92 0x113c4664b5f8302 0x2d8e26e893496c3 0x1e4a5b2c549100d) (w 0x1fd25b3c78d0a92 0x11725b4c795025a 0x152440d4b6b86ae 0xde43664b6d8a8e)))) (q (q (q (w 0x21b43f74b6f8f9e 0x2b643f94b718f1e 0x20ac21b843d16aa 0x2db44e6882696ab) (w 0x2341bb82ae939b 0x2dce2a38822855f 0x1f3a5bac54d1031 0x28825bbc7cb0a9a)) (q (w 0x1f0a510c013001e 0x53c0468171025a 0x2a341f84b7982a6 0x14b444b4a8d87da) (w 0x1cc44d28540912f 0x13ec24283688a83 0x2696579829c8e63 0xd601a83e912c5))) (q (q (w 0xfa637981210f09 0x8644b1c48906d1 0x1a2433f85f911a6 0x2df601b81b696f7) (w 0x74e0d881d30925 0x1c6a249c87b042d 0xff43ef471b8a9e 0xe0c382487b8dca)) (q (w 0x15243f946b58d6a 0xc940224b7f8fda 0xca2192c09d0146 0x11f42ce432983b2) (w 0x255e17089568b3b 0x277233ac4750ce9 0x11dc4fe49dd8342 0x287e23b8a1e93fb))))) (q (q (q (q (w 0x12223bc4770945 0x68c136404982ba 0x3e60af80f884db 0x255a0afc91503b5) (w 0x245448341db8642 0x9b6119826c8643 0x1ca251c15d1679 0xde41b340738216)) (q (w 0xc5616f8314920f 0x1a9e39a80310d4d 0x26c2101c2030e85 0x1fc4383807f02b2) (w 0x1c7a0acc7290d9a 0x59e0b386c71686 0x22b248ac2eb1371 0x1db224fc49f093a))) (q (q (w 0x1804450829d126e 0x20662a488188edb 0x2c7a456c3a50859 0x291417449578566) (w 0x215e2ec88569363 0x29824dcc5471001 0x62c4b84a458262 0x14841e68a8c92e3)) (q (w 0xea42f1824901de 0x231e07788c6879b 0x2cf65a38b490e29 0x1b5a0bbc1770d79) (w 0x2b1a5a1c77d02f2 0x22245924ac782d2 0xaac3c84889887a 0x2d262a4881e968f)))) (q (q (q (w 0x164a5c0c3770f31 0xddc3e5459389a2 0x2e1630d885e9707 0x2e12329c65309f5) (w 0x11bc329866d0aba 0x8c5c18b858452 0x13ec2d3885e970f 0x2e26114855b0abe)) (q (w 0x2c6c2a48b871706 0x2b1c58d4b838046 0x5de0bb86d8958f 0x5258dcac71705) (w 0x288c45881450582 0x22c606980410086 0x82594cb290e29 0xfee1f983fb07da))) (q (q (w 0x20625c1c08d0f99 0x3d45464b1b9636 0x16fc1cb80e3076a 0x2cc2d180090c92) (w 0x1764421886d003e 0x11ac4ca866d071e 0x23a439d40b3825a 0x3b421b84570dc6)) (q (w 0x201c1d28af70862 0xb442ae84fa872f 0x2f44fc886a8c93 0x5a437646e3818a) (w 0x18e239dcb2902e6 0x5a438c4b2982d2 0x115c2184b878f32 0x1e940b487249717)))))) (q (q (q (q (q (w 0x2ca65948738971b 0x18644488b550a05 0x140e114882b14fe 0x175448486410e61) (w 0x1f441bb8181011a 0x1de43c982290e56 0x208c3d587f3103a 0x21ac4e68a611636)) (q (w 0x1c2406983cc8e63 0xfcc06487f3114a 0x178c12483a915ee 0x5c43589cd01de) (w 0x1de411487930e62 0x2c6c3d588231026 0x95e12b82cc879b 0x13ec15382a5093d))) (q (q (w 0x27e224fc909059e 0x198406d88a1145e 0x1cc61bb8adb14ba 0x20dc308849f0ba9) (w 0xad612482b4893f 0x46439587310fa1 0x1fcc41183cd10d6 0x127c0c047319636)) (q (w 0x1d6411487d106ee 0x1fcc3c988110f7a 0x10e421d87790e56 0x1eac40e87f30e62) (w 0x25ba24fcb1b1046 0x20dc499898f01b6 0xb3c4e68611074a 0x208c40982290a06)))) (q (q (q (w 0x1cac3bc87090552 0x1e4c435849f0262 0xf3458d87ab00d2 0x127c3718016893f) (w 0x1caa1e6cb1b079a 0x1eac1e6849f82d2 0xf0c48c43cd9636 0x1fb21e1c3b305be)) (q (w 0xf0c4fc45038a92 0x1a6e34d82e88787 0x10f4398c2ab0aad 0x2cc42b866c9233) (w 0x21e434d40b388d6 0x145452d89cb0d37 0x1c0c2998a9f16c6 0x201c21b843f0d06))) (q (q (w 0xe6c516869a90af 0x20ec07683fb07de 0x2c3c42b80b307e6 0x201c48c881f09ba) (w 0x152c3a687b70f4a 0x11c5b388690a92 0x2ce1e689cd0a16 0x66c0c689310a89)) (q (w 0x27e20c6c18f0316 0x63443583a901de 0x140c05983cd139a 0x24c40ff8b628167) (w 0xfee3bd8a4e8337 0x6320dbc8fd036d 0x10c421983ab0676 0xeae05989cd079a))))) (q (q (q (q (w 0x15243d28731103d 0x87453f469b96ce 0xeac21b869a8e63 0x15241cb87a48757) (w 0x2cc4e683ab10d2 0x1eb422586f4872f 0x1dee0db827e8757 0x1fb2403c2630589)) (q (w 0x20ee2a4869b157a 0x215e06180c50a49 0x267a47ec1810e59 0x118416f8a2f8796) (w 0x137c43583a5085a 0x19c09884cb09ba 0xf341cb818d00d2 0xe5c37180b3139a))) (q (q (w 0x5ec0bc86b28167 0x2ce56380b2872f 0x1e8a34fc69f08b9 0x1aa2359c72302d2) (w 0x3bc57b46e3865a 0x1a9e00686a68e47 0x1492291c2470a45 0x1402527c2490752)) (q (w 0x280223ec47d08fe 0x255c3c04a0181de 0x1252530c7190df2 0x2c6e17b8abd838e) (w 0xcec2164b55895a 0x63c0cc8970971f 0x25c652c88ae8333 0xba2518c4ab1461)))) (q (q (q (w 0x2ec06c480b9016 0xc401683ee8177 0x36609684268063 0x2daa52cc8430caa) (w 0x2e1c3e24b6b862a 0x2e460b4879c970f 0x1f143cc817b0d81 0x2e465c8871c9727)) (q (w 0x2e5638e815b0df9 0x1a3e09182b30d1d 0x243a233c4670431 0x4dc486490f88f6) (w 0xb7416f845c921b 0x14c629889c6972f 0xe5c37081750d8d 0x14040fe888c82eb))) (q (q (w 0x11741ae84cb0a0a 0x11f45cb83c50c7a 0x1c7c48c872a872f 0x176447f886c911b) (w 0x4b406c865b13d2 0x45401583009233 0x2e443f3402b87de 0x11c41ae869e9733)) (q (w 0x2b3c331469f94ae 0xde41de846d043a 0xaac38f87190d6e 0x16ac09b8520959f) (w 0x117435783c507a2 0x10dc268835d0b02 0x184c300890c826f 0x87453f86af8c22))))))) (q (q (q (q (q (q (w 0x2b3c09681370a0a 0x2436155843716d6 0x141425c84e1157d 0xa041d04acf8a0e) (w 0x19b41e8861b0ae2 0xdb41ab846d08ba 0x22340f18adf159e 0x223648684370e3e)) (q (w 0x8c30888370301 0x2e6e10e8a7f121b 0x2e7622e83c5133d 0x2d745cd850506ae) (w 0x1ebc0684b9f972e 0x8745cd87c50f8e 0x21fc1d040d189e6 0x15c411f8281053a))) (q (q (w 0x11741e283d10a42 0x1554068850506ae 0x22340968137173e 0x346155869f0a16) (w 0x2b3a09bc1e315bd 0xf140f1845d06ae 0x2e5c5878137133e 0x4de06884c50d3e)) (q (w 0xae14b80ed0055 0x1fec37085491002 0x55c09b816902c2 0x34634f8b9701a2) (w 0x17441c788d901b1 0x4de0118181133e 0x1a7c3cc8b97086e 0x1eaa43fc0d10e2a)))) (q (q (q (w 0x55c59e85490056 0x3443cf87a510fe 0x267a015c69f172e 0x1a7c5cb8b6b072e) (w 0x8d4119874681a3 0x1a5e1ab8696872f 0x3440f18397173a 0x2e4415585570fe6)) (q (w 0x10dc01587e70f3a 0x362015c69f172e 0x12fa068c12d0de2 0x2dfa378c35706ba) (w 0x12e44e4487f8d3e 0x5a434f8136911b 0x200c5cb84370f5a 0xac3fa872d0fa6))) (q (q (w 0x20ac34f8b488057 0x23d647a89b0826f 0x15243fd8b8d1075 0x5a43318ada9077) (w 0x208c3d5872b11c6 0x1a7c41d88010fa2 0x20ee43f802b086e 0xd444cf851513ed)) (q (w 0x1a7c5cb83d108ba 0x9444ad487f8056 0x1a7c41d887f12b7 0x132a41dc02b172e) (w 0x229c3ba487f83ba 0x14724d8c5d10eeb 0x1cb228ec56d0916 0x267c1bb838f0d02))))) (q (q (q (q (w 0x1fd421b8b971006 0x20ec41287ad0fa6 0x26d2015c69f0056 0x200439588e302d2) (w 0x238c4da46818f56 0x20ee3cc8719170e 0x1a0452a8ac70d35 0xac5bf83f3086e)) (q (w 0x20ec3e146818d3e 0x21fc05a469b8f8a 0xe842c081bf03ee 0x11e430d85ab116e) (w 0x2594523866d0cc6 0x8a41dc2ab08d6 0xc843fe88e38452 0x5843578a7f043a))) (q (q (w 0x1c7c37082ab025a 0xd5c21b87e70f3e 0x1abe20983cb08ba 0xfcc1a8835d1075) (w 0x604011483b886e 0x20ec3ce8715136b 0x2cf4235866d0bb2 0x1a04209869b0d5e)) (q (w 0x11741f9850b086e 0x1fba340c02b0796 0x1c7a34dc7c306ee 0x4da357c7e70302) (w 0x23f401141378d02 0x11ac33685d90fea 0x104c37587d302f2 0x1eb409b83f3086e)))) (q (q (q (w 0xae340802b1006 0x23a415485490e11 0x1a0617c8866826f 0x1cec3cf8aff0dfd) (w 0x206640c88229077 0x219e06980e70221 0xe3c1f780db14b1 0x2fc47a82f711d3)) (q (w 0x11fc1ae862d05d2 0xac21b8a5708e2 0x23f648c802291eb 0x295248cc4dd1469) (w 0x117a47ac80111ea 0x295c238835d0c5a 0x7345208af09393 0xbdc2728a511096))) (q (q (w 0x29060158a5708e2 0x119247ac8f50fcd 0x4dc47e446585ba 0xe3c5bf8b23161e) (w 0x10dc4e48465133e 0x71c52848fd8056 0x11c423f8a2305ee 0x204a0e3c02b14ae)) (q (w 0x28b4474481396ca 0x29e2474c4dd14b6 0x23a43f94a5981e2 0x288c52c83cd0166) (w 0x23f40e38b0f1026 0x71e47a802b086e 0x23a601589c914c5 0x20045118a4114a9)))))) (q (q (q (q (q (w 0x1fe601588e90ff2 0x1cee3fc873b038d 0x45a359c6b31445 0x734137844f0086) (w 0x147c2628b3d1096 0xbdc24b84e50b06 0xb840ab8a5708e2 0x2c8c0b48b0e822f)) (q (w 0x1fe439d86b3022e 0x266a0e3c02b038e 0x98c35841cd8a5a 0x14b423281ad0c7a) (w 0x9be1e288c304a2 0x5d60ba81770f3d 0x9bc511827514d9 0x94446181cd04c2))) (q (q (w 0xac0e3852d0ada 0x71e589879882ef 0x117c23289c90de1 0xac0bb83cb034a) (w 0x116c4878622834b 0x6960bb802b034a 0x1c220e6c8630f4d 0x1c4416584fb0aba)) (q (w 0x186c48480230452 0xddc234866d0cce 0x2c8c40c8b5d026e 0xfcc21b89c914c6) (w 0x4de0bb802b034a 0xe3c45080d9161d 0x3c4234894d0cc2 0x20645ae83cd06ee)))) (q (q (q (w 0x10dc20e82e10d56 0x204a137c3cb07e6 0x9bc426847f14ae 0x116c0d281770ff2) (w 0x1fb20d2c02b026e 0x1fcc51185490d56 0xac09b81a50fd6 0xddc5a2413782ee)) (q (w 0x6962358469038e 0x2bcc4d28937084d 0x1984450866d0b56 0x117c1ab8320838f) (w 0x1bf40b68965043a 0xa8c3f3843707e6 0xac29683cb035a 0x5dc09b84130dbe))) (q (q (w 0xbfc303426f8f3a 0x77412f829f0a42 0x12e4265891315e2 0x48c151852d1102) (w 0xbb424e83168597 0x129407e862906ea 0xb2c3fe82cf059a 0x171c09d80cb019a)) (q (w 0x48c0b5876d0c22 0x1b8437f87fb0f3e 0x1fdc3da87490f8a 0xa8c209852d07e6) (w 0xe3c06885868197 0x285c0ee825f0a42 0x12e426384cb1226 0x336151852d1102))))) (q (q (q (q (w 0x32c06681c70349 0xa8c209852d07e6 0x259447187ee8197 0xa8c1f9879d04de) (w 0x104c36f86fd02da 0xd741a880cb0fce 0x6b422f833f06ae 0xac4e4852d0796)) (q (w 0x32e0bb8137086e 0x32c22d890f1445 0xac0bb8137081e 0x8cc11a835e8057) (w 0x1e1c0b487128197 0x1a7c5b340cd8efa 0xf1451740d18056 0xb94173845c81fb))) (q (q (w 0x267c28a895a8247 0x29d41e8895a826f 0x48e0918b9708ba 0x78c005885b0ef5) (w 0xd7c0f48247137e 0x132c59984b915ae 0xd4434b8501098e 0x3f422e835706ba)) (q (w 0x1a7c5cb80d10056 0x85c4628ada82db 0x1c4c0b881dd02d2 0x1e0421b8137099a) (w 0x4de3c780230452 0xa0c24389231615 0x1b542fc84d5050e 0x2d0c33687d910a6)))) (q (q (q (w 0xfcc20984690dae 0x10dc0118229026e 0x1df43c687890e66 0x4de3c0878f06ee) (w 0x5de1148171042d 0x48c1ae8351026d 0xac3ca878702da 0x34634f8b9701a2)) (q (w 0x212c3c784990d0d 0xbdc50c84d1022e 0x1e0421b8a570d56 0x344015878b1446) (w 0x1c140b987fc822f 0x4de24f88008247 0x14020b6ca1716c1 0x27245b341a58972))) (q (q (w 0x2d9a0e3c02b01a2 0xac0e38787022e 0x71e41c8b02822f 0x8740b881dd1249) (w 0x9be1a886970996 0x1e3c4ad82290c3d 0x117c151858904de 0x27240b980fd035a)) (q (w 0x10dc379878708ca 0x8c015877d0a5a 0xd7a0b9c0d1022e 0x288c53a84bb03c6) (w 0x1e2c296845b144e 0x34408b802b02e6 0x267c07e8ad08057 0x13ac3b540d18056)))))))) (q (q (q (q (q (q (q (w 0x45e12a88ab0956 0x54a0b9c4410d1d 0x7e433a41ad8102 0x1a9a137c4fb09f2) (w 0xaf42bf402d805a 0xb9648a83688597 0x271c49d82670a85 0xc5e037814285ff)) (q (w 0xc8620084050c51 0x107643688390741 0xcca22fcb030045 0x18a41fb83e30722) (w 0xda41b5837506e2 0x179c0d7800105e2 0x7bc2d2859f0c76 0x192c2fa8641042e))) (q (q (w 0x174c2ea81b904a6 0x1d04584888711de 0x386114808d01c2 0x7e40dc82531171) (w 0x13dc10c82cf05a2 0x20dc48485f50c22 0x1692178c2290baa 0x23bc12982b9050e)) (q (w 0x15c24942b9910e 0x46c2d182eb0d52 0x36c06f80dd07de 0x5ba02bc08d0572) (w 0xda208dc11f0b1a 0xb940a9416f9132 0x54215cc83711a6 0x184441b86010426)))) (q (q (q (w 0x1c1c475811f059a 0x1ca43bb87910f52 0xdd604687ce8427 0x149c151894f1051) (w 0x158c16683a108d6 0x20dc34e86110cc2 0xba21c8c7ff0ba6 0x2934211839906a6)) (q (w 0x21b408c80db0fe2 0xe441a9c15102a6 0x84c0be86e7080e 0x1ea40ab87ff101e) (w 0x20a21c8c7290f22 0x22dc2be83e39656 0x1c1c08f81510ba2 0xb242ac86e702fa))) (q (q (w 0x17dc1ba83910516 0x1e440ab89cd104e 0x126428284d10e52 0x1ddc11488210a0e) (w 0x29d42ca43918f52 0x77455a84df0f06 0x93406343f7901e 0x1fc40d5827f149a)) (q (w 0x464057812901b6 0x5440a9886d0352 0x181c2fa85a90436 0xb241fb80b50c0a) (w 0x1eec406880f0502 0x87c11187290f22 0x1ea43bb82291042 0x31e4078352816b))))) (q (q (q (q (w 0xa8c4148459164d 0x20dc30882cd0742 0x203c05a8213018e 0x8a441087290f22) (w 0xdd405ac7a90eee 0x12dc25c84731036 0x141428383910956 0x1ddc39482291042)) (q (w 0xe72063c1570f52 0x8a43d441ab81de 0x28403a817e86a7 0xe7604680228723) (w 0x5a43d443f78f9e 0xdf413744598ffe 0x217c0de800504a6 0x1ddc1a988f705e2))) (q (q (w 0x20dc484861108be 0x1d5440681530baa 0x116414b893b1042 0xfcc1fb87ff0f52) (w 0xfe42a585510e52 0xf743ff83f507fa 0xa6c13e83d70fba 0x11b41a584f8837b)) (q (w 0x9f61be86610cfe 0x54401280af01c5 0xdd414dc1530432 0xb6c13e8837109e) (w 0x102432686510b76 0x6f43dd880d01ea 0x1ffc39487a902d2 0xdd439442f18aaa)))) (q (q (q (w 0x7e44ac84f687fb 0xa041418287032a 0x9f442f8b030c4e 0x1eec40686110cfe) (w 0x9f63ff87a90eaa 0x185c583837d1215 0x165c168866f117a 0x37406f80fb00a6)) (q (w 0x54c10c8151042e 0x9f441b884f07fa 0x20342aa82f10dce 0x5a41f987550f76) (w 0x9f63ff87290f52 0x2e24178c3770f9d 0x1ea40b4827d104e 0x2cd213ec7ff0e52))) (q (q (w 0xdac14d82b90682 0x234c17587cf011a 0x18441f78837109e 0x157c37382d101da) (w 0x1eec4068827080e 0x5a40de87e107e6 0xa6e3ff87290f52 0x19441e3862f05b5)) (q (w 0x10242b883ed096e 0x3d414b80ed1106 0xd9207ac55507e6 0xb6e2ba8571096e) (w 0x1f3c046836f0571 0xb6c14082d10c22 0x1ea40b4880f067e 0xda21a0c3ed0ffe)))))) (q (q (q (q (q (w 0x234c3e78365811a 0x1ca43f083ef05d6 0x1e0a204c1bd07e6 0x1694414853b03d6) (w 0xa0c143870f0ae2 0x203416882cf0502 0x80413f44598eaa 0x8cc5b742018ae2)) (q (w 0x159c2a184eb0a12 0x22d44c0446586da 0x15c1c2809102b2 0x203c27581cb0e0e) (w 0x20dc3aa87bb101a 0x5a444684590c22 0x12dc3ff87a90e52 0x96a02bc8210ada))) (q (q (w 0x119402b882909b2 0x804148878303d6 0x102445b846316fa 0x120c22c86110c26) (w 0x18a433c86310c8e 0xfbc1a086270bc2 0x1ca43d4816907da 0xfcc44685550ffe)) (q (w 0x208414d80f50dce 0x1eec0de87e104fa 0x23ba02bc80f101a 0x1ea40b4828106ea) (w 0x9820acc0db0ffe 0x1164314833f05b6 0xff40a988370c22 0x5a43dd880d101e)))) (q (q (q (w 0x22343ff87290f52 0x5642ba893b0dce 0xfcc394805701b6 0x9f4410829b01ea) (w 0x20343dd81bd0fc2 0x10ec2364057901e 0xe0c04b40f586de 0x9f6077866a82b3)) (q (w 0x9f214dc43f0e21 0xdb44d4427d81e2 0x2dbc23743418fe2 0xff606e85a2870b) (w 0x3b43948b3d11dd 0x10263d487ff01b6 0x54a22cc1690e51 0x119603f8463965a))) (q (q (w 0x6c203828b0209 0x12e414a815e8037 0xfde1fb872888d3 0x1b3441080731275) (w 0x203c10e822706a6 0x136c3ee87770f52 0x1264178865280e7 0x1ffc49d85751042)) (q (w 0x25cc1a0809e893b 0x29c4086810b0762 0x1194366849d082a 0x18c02e806700e6) (w 0x203c07280e90316 0x77406d87770ffe 0x1f74394879104ea 0x1ce3f081bd09b6))))) (q (q (q (q (w 0x3a6005801101e5 0x45c41080e10f9d 0x3a40f481a103fa 0x1f7426d80730dce) (w 0x1eec40687e11202 0x9d43bb87a90eaa 0xdb406340738e52 0x12242348365064a)) (q (w 0x874394881b139a 0x20843d482270d9a 0x6ba070c77706a6 0x38424185530036) (w 0x23c411188710bce 0x17d43208611042e 0x174c2ea88370b86 0x1f3c04686fb0b0a))) (q (q (w 0x3b4031805d0dce 0x1cc1eb827d01e2 0x1d5440687910e52 0x36c3bb87a90ffe) (w 0x11643ff401b83ba 0x6e00d80738f52 0xdb43e78af908dd 0x36c3bb87ff0a0e)) (q (w 0x52a070c72900e6 0xba4085836106ba 0x2c243e740e98836 0x3a418d84950352) (w 0x7d438384ed0cb2 0x20a4134853d04d6 0xa4454988ab1276 0x87411982350f06)))) (q (q (q (w 0x1ffc40784ab01c2 0x1cc06d87770f52 0x1f840de84db0fba 0xabc3e740e18e52) (w 0x36c0398729037a 0x852074c7ff0eee 0x3a4410410b8372 0x15a070c7e101c2)) (q (w 0x1ddc3ff84050802 0x45e2008b2e81d3 0x11b41a18407080a 0x45a10ac36708de) (w 0x96447c4117880e 0x20f420482698206 0x1ea43aa86310516 0x18442e985c30eee))) (q (q (w 0x8541b9836f022e 0x175432088370cc2 0xfdc39480db02a6 0x1b9c24187cf00e6) (w 0x1ffc07083d701da 0x24ea1a0c80d0f76 0xa2c4138b8b07ce 0x1c1c08181310502)) (q (w 0x11141df88290fe2 0xd0431389bb0872 0xdbc410811708d6 0x1f3c10a837706e6) (w 0x1ffc3dd880d0906 0x1b9c13e83d70f52 0x174c2e180e101da 0x20dc33085d50c82))))))) (q (q (q (q (q (q (w 0x1cc06d83f702a6 0xb6c41041178e52 0xf9c3e78337055e 0x4c45c582810866) (w 0x1fc438381031052 0x10e422283bf0886 0x1b9c13e8777101e 0x174c2e180e101da)) (q (w 0x11ac21b8117139a 0xfdc0a988370cc2 0x1cc3ff872901b6 0x221c0f78462842b) (w 0xa0c14388f9032a 0x102413482cc83df 0x1ea43aa880d03de 0x38407686e70eee))) (q (q (w 0x20dc30885d30b86 0x1cc06d83f702a6 0xdcc3e742698e52 0xd1410a82690c4e) (w 0x1eec406846f08d6 0x54c41b86610ffe 0x1ca403980db07ee 0x20a4586857e842b)) (q (w 0x149c19f82e90a72 0x15c42d28627096e 0xa0c0f782c90aea 0x1eec406880f0502) (w 0x54c2e888b70eaa 0xfcc03980db07ee 0x88c3ff8401080a 0xd4c41087a9043e)))) (q (q (q (w 0x3b4373821501d2 0x27343bb872901c2 0xdbc3e741ef822e 0xd9c3e742698ffe) (w 0x1ffc134846d0686 0x20dc33085d50c82 0x1cc06d83f702a6 0x1c410842698e52)) (q (w 0x934414878309d6 0x9a419085a50e1e 0x22340f782cd0546 0xd4c111821f1042) (w 0x8541f980e9043a 0x20dc3088117139a 0x3b437383f702a6 0x1eec40680e104fa))) (q (q (w 0x1ddc3d487ff0eaa 0x1ca400d807301b6 0x1b9c07483848037 0x1ea411387ff01da) (w 0x1fc0a988370cc2 0x36c3bb801b0d9a 0xe12070c72900e6 0x1ffc07087e1037a)) (q (w 0x1fc0a988370cc2 0x1ca400d86cd00e6 0x70a00dc77701b6 0x6e450440198032) (w 0x85c0578053004a 0x17e40a981510432 0xdd4039c2530bb2 0x1eec40682d1059e))))) (q (q (q (q (w 0x186c3bb87a90eaa 0x3863ff846f0cda 0x964083830b0075 0x16fc0718283059a) (w 0x165c00485af10e2 0x2bc571802700aa 0x1bec1b2836702a2 0x89c11187cf011a)) (q (w 0x17642e288d301c2 0x11bc33686610c36 0x1ffc3aa87bb101a 0xf8a004c7770f52) (w 0x874004836d056e 0x23541b540278f52 0x6bc586848908d6 0x47402a821b0c16))) (q (q (w 0x23434a85a100a6 0x176437d80af0bf2 0x79201dc5e70b4a 0x4012821b0532) (w 0x23e443885ed0076 0x1eec40682cd004e 0x241b9808d0eaa 0x1ea410f82230ffe)) (q (w 0x1ddc2ec86fb0bf2 0x2c342ab40018f9e 0x14142fb8b26804f 0x203c5b680271052) (w 0x1ea43ff87bb101a 0x37c34a87908077 0x17fc1da803b051a 0x21c42d285db0c4e)))) (q (q (q (w 0x1d543dd880d11f2 0x1ddc10f8223043a 0x80201dc7a90592 0x9841f7805596fa) (w 0x38644184130972 0x209c37389890fba 0xa0401d82850506 0x1ea42ec86fb0002)) (q (w 0x1ddc5b7836d0036 0x243e7836f06e6 0x1412000c21d0ffe 0x1f7440d8473016a) (w 0x12e425b821d1312 0x29d454d82e88077 0x23401d40b58f06 0x87428387770f9e))) (q (q (w 0x1e0c3138a3681c7 0x13a417484af076a 0x14142fb850709d6 0x209c1fd8829020f) (w 0x19b423580e3139a 0x1eec406880f0002 0xdb43bb87a90eaa 0x1f3c1b7837316de)) (q (w 0x610e87ff0012 0x1eec406880f020d 0x8743bb87a90eaa 0xa1429484a681c7) (w 0x2c344dd85a50ce6 0x209c24180e31052 0x1d543dd880d139a 0x87c11184f30ffe)))))) (q (q (q (q (q (w 0x1422071c7a90eee 0x51a01dc21d0076 0x1e0c063820f041a 0x8744c487dd0972) (w 0x1c1c126803b0a0e 0x20345868ab30b4a 0x87c11187550f76 0x11ac21b87a90eee)) (q (w 0x2d201dc21d0ffe 0x141405ac4eb09d2 0x20a428384b70972 0x38c4c487dd0076) (w 0x186434e889108d6 0x203c08c80010c2a 0x1ddc0468b6f06da 0x243e7836f06e6))) (q (q (w 0x2d2000c21d0ffe 0xee25c84b7101e 0x2c342d2870f04ad 0x2034268803b1052) (w 0x1ea43ff87550f76 0x1ddc10f82230a0a 0x1f743ff846b0f52 0x38c283821d1312)) (q (w 0x1a74308866108d6 0x17442e98837116e 0xdb410e800102a2 0xdcc3bb808d16de) (w 0x1ffc00487cf06de 0x9402985a28003 0x54410c8217015e 0x23441b884f0df6)))) (q (q (q (w 0x14e53f87908077 0x20a4586803b0c22 0x1d543dd880d09ba 0x1f3c1b987770f52) (w 0x2d600087ff0012 0x164441480530f51 0x10dc3d482cf0546 0x24c432c847280a7)) (q (w 0x7741da8829142a 0xec10b8629161a 0x2d40298611109e 0x1d543dd880d086e) (w 0xdcc3bb808d06da 0x1ffc00487cf06de 0x1cc16840098002 0x11ac4b2866d0c36))) (q (q (w 0x1f3c04680010012 0x1ffc3aa87bb101a 0x1962000c7770f52 0x4394400989ba) (w 0x14e1c880a48003 0xc418084b70a0d 0xa5c3c1891f00a6 0xfb45be82010522)) (q (w 0x2734446801b07de 0x1ddc11386cd043a 0xfcc0de87e10f52 0x1541f640b58002) (w 0x3a4373829707de 0x6c4e6888d016a 0x40de87e107e6 0x2600482fe80ab))))) (q (q (q (q (w 0x209c20183ff00ad 0x1ddc3ff83ed0012 0x6f43f083f30036 0x16945a380268013) (w 0x1eec4068783049a 0x9e3d487ff0eaa 0x154004821d13e5 0xa4c52540b58002)) (q (w 0xf8a063c1b1095e 0x100c10f8223004e 0x209c20386e7018e 0x89c36687ff1312) (w 0x2410e87a90eee 0x2605a80550002 0x15c2a081cb0425 0x209c2af840307fe))) (q (q (w 0x6c3ff8255146a 0x1ddc00081bd0fc2 0x1912013c4eb0342 0xd9416882cf00e6) (w 0xfbc15c82eb0c22 0x1ea43aa87bb101a 0x6f43f083f30036 0x1563948777011a)) (q (w 0xe6433085eb0fe1 0x6c3ff83ed0572 0x1ca402bc777011a 0x13b40de87e107e6) (w 0xdb402a82270d9a 0x1ea43bb80010f9e 0x271a05ac80f0012 0x3d431340e38a72)))) (q (q (q (w 0x198412687f111f2 0xfb415c87830732 0x101c20186e7018e 0x20a401380e3104e) (w 0x1d543dd880d016a 0x1f841f9801b0ffe 0x874394808d037a 0x89c36684ed076a)) (q (w 0x43e7836d00aa 0x203c00487a90eee 0x72c2518706804f 0xa441ca87830fe2) (w 0x203c29c857109fa 0x2d6446836d0ffe 0x273405a80571051 0xe241c384ed004e))) (q (q (w 0xdb402a82270d9a 0x1f843e7808d0012 0x1ca400083f3037a 0x63bb87a9101e) (w 0x2632c82091311 0x20b2013c4e104a9 0x2e245c2405794fe 0x19ec02b8790816b)) (q (w 0x7e413785a505b2 0xb3c27c8253038a 0x199c30d890905a2 0x2034329846f0cda) (w 0xd4c3d487ff0eaa 0x41e3bb80011042 0x2c6208bc1c50ce9 0xbc4083410b8216))))))))) (q (q (q (q (q (q (q (q (w 0x120c00088210ffe 0x41c1788b84820f 0x441087a90ffe 0xddc02a41078eee) (w 0x441083530ffe 0x1563e781070eee 0x186c1688073059d 0xc7443a820080e7)) (q (w 0xa5c1f783ed0aea 0x19b423741078826 0x1ca4074808d00e6 0x1ea43aa87bb101a) (w 0x1f3c1bb877706a6 0x41c37388210ffe 0x402a87dd139a 0x1ffc3d484590036))) (q (q (w 0x6e04c814a8003 0x1aa202ac3590995 0xa8c2c94099811a 0x186c48482cf0fae) (w 0x8a4237866d0cce 0x10f421240e986ee 0x6e632a842a823b 0x6f60fc81f1053d)) (q (w 0x70e02e806b06c5 0x271c0f7c2610ad9 0x84e56883ac8423 0x271419681190d45) (w 0x13ac54e4215885a 0x2cf40b0879e84af 0x4b40dc886c84c3 0x18644488b3e8373)))) (q (q (q (w 0x1f145c98767122e 0x9b4361836d0d82 0x1e6457384eb0012 0x271c29d88ed01c6) (w 0x163a134c93b0502 0x1374321426f916a 0x131c1a789ea84fb 0x162c25b88b4850b)) (q (w 0x11ac12580d10ada 0x1f1416686191122 0x24c2c582a3086e 0x72c36e86f902d6) (w 0x15c425b8281052e 0x2b9c27587c90ada 0x2dda049c88d1426 0x9a43cc80930a5a))) (q (q (w 0x5ae1148a0e8127 0x92e4ec83190921 0x53a0b0c16112e9 0x25143cd426987be) (w 0xa4e21e846a851b 0x50a14cc4af0a0d 0x122c2b642af81a6 0x67c0d082388573)) (q (w 0xb2621e8ada8473 0x1e7216cc38308d9 0xfe431442db90ca 0x16cc33342f187ea) (w 0x10c204ac09508de 0x19f2056c42d015a 0x1e72185c0ef01e2 0xb6e3c282db172a))))) (q (q (q (q (w 0xc763f7812d0f1d 0x1f5a1a0c54d0001 0x2c742c843458b4e 0xe0c3ab815086a7) (w 0xd3c4ea436180fe 0xdd605e88c086d7 0x2b821a2c3451605 0x1a0c1c5438582fa)) (q (w 0xe4610e85ca8713 0x15d200dc09b0035 0x26e2b7853912a6 0xeb621989270869) (w 0x8c6118883f0cd1 0x1c7a1a0c3410ff5 0x98659e86e104c2 0xec6167889d1649))) (q (q (w 0x1e6a1dac54f0001 0xd3c02a43e38a9e 0x29d453880f280ab 0xfd643d87fc81e7) (w 0xb3a1e3c3c70765 0x1c7a1fbc7a7105e 0x237c57d43fb897a 0x8a41d843ff8df6)) (q (w 0x1f4c3e287990f86 0xdec3fe44038f9a 0x1c4192437b8d96 0x9a450840718016) (w 0x9a645088370242 0x1c941da8611017e 0x2fe2a8861104d2 0x1a2c2ef845f0ea1)))) (q (q (q (w 0x11e4293852b1156 0x21142c081fb0782 0x1a9409e813b0596 0x2ba409082690b8e) (w 0xa04220854b0a9e 0x260c15e82cf037e 0xf061e085b8864b 0x4ec1658845043e)) (q (w 0x9a42e386a50046 0x1cac40887590242 0x11042a5854f064a 0x260c15e82cf037e) (w 0x16040fd83c0864b 0x4f409d82cb108a 0x48413485c70d4a 0xc943a68725100a))) (q (q (w 0xaf44c182cf037e 0x11042a585510a9e 0xcb40b9877c8243 0x13444678a4303ba) (w 0x215a09dc4410b02 0xacc3be417388e2 0x1e9413486a50276 0xed405f81210e2a)) (q (w 0x6cc0a440bf8aa2 0x7541e483a3078a 0x6e2090c47112fa 0xcb438a838f1576) (w 0x53c1ef842a8277 0xa8430385a913d2 0x4b409d8525047e 0x1c540ee80230efa)))))) (q (q (q (q (q (w 0xf5c5828b4f065a 0x11c44e8849b0f46 0x1e9420f854b0f56 0x8a09dc3b50aa2) (w 0x1e6417580998132 0x4b417484b11096 0x834090877d0a5e 0x4ec2648a97041e)) (q (w 0x27445828b4f065a 0xed41eb84710936 0x1e8c2a587ab083e 0x1bd42a887a50e2a) (w 0xc3c08b40bf817e 0x1544238878c8243 0x241af413b876a 0x12ac518824b03c6))) (q (q (w 0xa4458b41499356 0x19b416487868367 0x1c4c3c0817100e6 0x8a43c4877f0e66) (w 0x1e340a4878f0046 0x152c3c983d70aa2 0x2fe05f813b076a 0x154439289c10ff5)) (q (w 0xc1418484f48277 0x756061818a8293 0x15443e0813b103d 0x3642888b248277) (w 0x236445b829d03f7 0x21b409685d1114e 0x14e4137420f887a 0xe644e2426985be)))) (q (q (q (w 0x29d452c426f85be 0x11fc10142c985d2 0xb2e5c5883a8407 0x31a182c00d1401) (w 0xb9c13440c7846a 0xc3e16e868084d3 0x9ba038c19d00e1 0x11f425f419d85ce)) (q (w 0xb9e12889ce84df 0x29da07ec2df01f9 0x56c08d4185830a 0x15e0f880568237) (w 0x8520adc22b06c1 0x15540594215916a 0xb86170830e8167 0x542083c0ed020d))) (q (q (w 0xc3e03f8227107e 0x1bca192c41314d1 0x10dc2258433113e 0x4ec3c64361883e) (w 0x9c4290413b8aa2 0xe8e297851c84e3 0xed6213865502a1 0xf0615589b110dd)) (q (w 0xa142828b390a01 0x52a142ca9709be 0x16e09c813500b6 0x1b1209ac20b0289) (w 0x1aec35e86d1077a 0x1f0c09687808297 0xfa40a8420b8e32 0x24ac09c43c995da))))) (q (q (q (q (w 0x186030813887bf 0x20ea204c28b0dc1 0x1eaa20ac157028e 0xa144fd441b826e) (w 0x6042e787d6884b 0x2a9424084928883 0x2c8410689da88b3 0x1b1c365814a88c7)) (q (w 0x5443b480728297 0x17645bc808d01be 0xa4c2ab866d056e 0x1e2436b8b4d087a) (w 0x1e143c087330efe 0x213443342b78aaa 0x11a60ee849288cb 0x32223ccb830e4d))) (q (q (w 0x101c36c40c981ce 0x1bcc15e879488fb 0x14d456a42bd91ce 0x16e02d81448923) (w 0x1dc224ecb510f85 0x80c267449f8556 0x5f44c244a7898e 0x132a25cc0a30142)) (q (w 0x20d43b044bb944a 0x2e043d344bf8796 0x13661bb878e899b 0x16920d2c4df0349) (w 0x63c29244e9849e 0xfb421889f5017a 0x22b41d289c30676 0x11bc1b98b0c89d7)))) (q (q (q (w 0x1c0c244f588d6 0xc3407f4007830e 0x12ac25f8a8a81ff 0xfb42478200830b) (w 0x61e076829707de 0x99608a82650221 0x75a1f4caeb07d1 0xbac1b241d78a5a)) (q (w 0x12fe0328362891f 0x21aa118c1650461 0x8a427c44fd9356 0x81c04f823a8a03) (w 0x11b407f846a840f 0x184433082cf059a 0xaa42e888370b92 0x8ee4a3802a81ff))) (q (q (w 0x21f2284c00d1595 0x13941a945118a16 0x9541ac898886a7 0x1fc08d879e84ab) (w 0x1ff437f871f0456 0x198455988248a3b 0x2cec4c588370706 0x1c52292c07f023e)) (q (w 0x1494554872d03ea 0x33c2d841f58122 0x12c036821902a6 0x2544c585f90bb2) (w 0x1fc33684d509a6 0x1bbc4b3822b0832 0x1ad4376870b0dee 0x59c28e81f50e0a))))))) (q (q (q (q (q (q (w 0xc344fe404b8122 0x77c3dc83bb06fe 0xb643b7857f08da 0x47c159844b053e) (w 0x19842e888b7114e 0x1b603f8b3b106e 0x6f4222831308ed 0x8ac0ad82d909f6)) (q (w 0x1b43df88250706 0x20dc45389090cc2 0x47c59d85d10baa 0x1c4438a406d80fe) (w 0x1cb4393844b0706 0x1b6048806d1552 0xf401286950b5d 0x8640a9815102b2))) (q (q (w 0x17e42ec85b701f2 0x1bd201ec07f0456 0x26ec3398b0711a2 0x13e42ad83130af2) (w 0x19b434482d909f6 0x1bbc115807f007a 0x1bb438586f70e02 0x12c03687050d6a)) (q (w 0xf604881670a3a 0x1c7c3cf811b0f0d 0x98c0b6404b8dfe 0x2c8446181d704a2) (w 0x1eac114877880db 0x233c5418ac48123 0x1cc249868903ba 0x136c4358023011a)))) (q (q (q (w 0x1d643d587bd1022 0x24409b80210a96 0xc9c3d581191046 0x24ac00b81b5117e) (w 0x21ac26d817308e2 0x2bec11e82a08123 0x2ad4196802303ba 0x148c11f844f094e)) (q (w 0x1974174839f0d42 0x22fc1ef809109fa 0x125c1758817064e 0x5cc00b81b514a2) (w 0x136c43584711256 0xc3a048c11911ca 0x25ac57e409582ca 0xa12067c39b0d42))) (q (q (w 0xe9439a40f98cba 0x1b6231806c8237 0x4de26e8a1d13f5 0x566263885d099d) (w 0x56e4c386ab05d1 0x1ca0b2c12d0855 0x210a0b3c22700fe 0x820ebc3a11072)) (q (w 0xa3c087413b8276 0x7d61148652821f 0xe82115c4e10995 0x285c547423d9126) (w 0x11c400042519442 0xfb41388570850b 0x267a138c39b0a5e 0xa8616f840b0736))))) (q (q (q (q (w 0x278215cc2b907d5 0x10d4218832d086e 0x198442a842c85b3 0x5443518837065a) (w 0x6216cc2d90232 0x211415d80af0256 0xb3c0a98151012e 0x17642db88b7122e)) (q (w 0x11b433686630c36 0x6603f8227087a 0x1fe4ab88a91675 0x2be595891904f9) (w 0x1ce216fc3fd0641 0xb1a186c0f101de 0xb940d6437f8d86 0x19744d742e58102))) (q (q (w 0x2b0c000438388e2 0x10e421d88bc8777 0x29d413882e887bf 0xfae502800084e3) (w 0x21fec15b09d5 0xc8c36744198eea 0x1c644c587c48647 0xab4120829c8857)) (q (w 0x125e52b8000855b 0x276a267c8850001 0x142400044d38056 0x24298825089ab) (w 0x4b4155829c89fb 0x14765a0886a8a13 0x148e51e853712f9 0x2292c2ab041d)))) (q (q (q (w 0x11c44e84529919e 0xe961d2800088e3 0x2123c2470001 0x147c000452b8a6a) (w 0x148629080008a3f 0x228bc5170001 0x1454000451b8a36 0xece28583b28a2b)) (q (w 0x2296c52d0001 0xe6c00045318a66 0xe7e1cf80008737 0x21d4c3a90001) (w 0x924000452f8a5e 0x14ce28588c88493 0x11ca29ac9470001 0x142c49044738a16))) (q (q (w 0x14f64b680008a6f 0x22a0c9db0001 0x28f40004543937e 0x15762858a148ab3) (w 0x22b1c50b1435 0x18b400045678e9e 0x15e650c80008adf 0x22c1c84b0001)) (q (w 0x142c54541bb8376 0x97612e80008b0b 0x2198c3310001 0x142c53545879486) (w 0x163645780008b13 0x76a026c04d0001 0x142c34941db8a16 0x164e2f180008b1f)))))) (q (q (q (q (q (w 0x20f1c1e30001 0x142c1734595930e 0x14fe285853e85cf 0x22cfc8cd0001) (w 0x29a400045458a8a 0x16be53280008b4f 0x22d8c50b13b9 0x9e400045b3959a)) (q (w 0x16e6577800084f3 0x22ddcadd0001 0x167400040398072 0x16fe57b80008b3b) (w 0x22e1cb210001 0x274400045c58bfa 0x172e2f280008b8f 0x1f7226dc50b09b5))) (q (q (w 0x142c4e645cf8a16 0x176e2858b768ba7 0x22efc50b13dd 0x225c00045e392fa) (w 0x179e52780008bcb 0xb215ac2b50001 0x634000402d8a16 0xf0e28583c2831b)) (q (w 0x22f5c7230001 0x22b4000402b8056 0x17de4b880008bdb 0x84a17fc50b05fd) (w 0x237400042138a16 0x17fe56280008bfb 0x21a0c50b0681 0x142c56941b38366)))) (q (q (q (w 0xc9619280008c0b 0x21e3c50b078d 0x17c400043a38746 0x118e23180008be3) (w 0x20b6c16d0001 0x8ec00044eb89d6 0x124624880008477 0x2303ca450001)) (q (w 0x142c0c243c18782 0x5ce0b98000830b 0x20adc15b0001 0x33c000406d80da) (w 0xa861508000819f 0x208dc11b0001 0x9c400043838706 0xff61fe800084e3))) (q (q (w 0x2269c4d30001 0x148c00044fd89fa 0x623880008a17 0x220a0e6c1cd0f1d) (w 0x41c2098471830e 0x19c3104107852e 0x15f6287857c8a47 0x2e605c8139028d)) (q (w 0x48627c812109ed 0x26720e5c4ef0395 0x81416344ef86ee 0x187e19a85ec8c2b) (w 0x188610e84d1093d 0xb9641b88d305c9 0x29a311ca2d1451 0x28aa119c23300ea))))) (q (q (q (q (w 0x2ab430b431b8636 0xd1a316cb030452 0x11b42358adb0802 0xba21a3c6610d4a) (w 0x197426e81bb0c46 0x297c44541bb850a 0xe626e80390a5a 0x7e40e282530c15)) (q (w 0x1f5c42f8b0303ea 0x2424336861b06ee 0xda20e2c5990cce 0x25243d6446788ce) (w 0x10dc56d460b857a 0x11fc23d89348c47 0xa5c44141a38346 0x11fe594874a88f7))) (q (q (w 0x1bd2317c8a308d9 0x18c63ce879f0946 0x17e02f80690285 0x1df2034c17d062d) (w 0x11b215ec60b057a 0x109a18bc6c70fb6 0x20ea213c91107d2 0xaa02fc15700be)) (q (w 0x182e17184550766 0xba207cc1a301f1 0x68c42c42e98346 0x190e0d1884c8c7b) (w 0x2642323c1a31169 0x68c2ac464b8346 0x560d180148ab3 0x3a009c1a30025)))) (q (q (q (w 0x68c2c2400f8346 0xe560d183948b0b 0x132326c1a314e9 0x68c41a404d8346) (w 0x19560d18a728ca3 0x288a334c1a30e5d 0x68c080466b8346 0x113e0d1844e8203)) (q (w 0x27b2337c1a31265 0x68c2eb46738346 0x19e60d1894c8baf 0x20a2dfc1a30b7d) (w 0x68c3a140838346 0x108e0d184228d03 0x17da2f5c1a30bd5 0x68c27645f78346))) (q (q (w 0x9f60d1827c89db 0x2cda10ac1a30429 0x68c51046878346 0x26e0d1809a8d17) (w 0xb22079c1a301e5 0x68c0b642c98346 0x10960d1842482db 0x56a0c2c1a30309)) (q (w 0x68c128415b8346 0xff60d183fc84a3 0x142a138c1a304e1 0x68c057450b8346) (w 0x13f60d184fc815f 0x22c21c1c1a30705 0x68c232468f8346 0x6ee0d181ba88cb)))))))) (q (q (q (q (q (q (q (w 0x1ed201cc1a30071 0xb540b241a3887a 0xf441fe416585ae 0x15e432e85af05d2) (w 0xb5408e43fd850a 0x20c43da411d85ae 0xe7c2f845798c82 0x183c0da8a5105d2)) (q (w 0x171c25383350676 0x1edc14282b50936 0x1ec42a585510f7a 0x183c19d84a68b5f) (w 0x26cc14282b50936 0x1bda2f8c3a50a86 0x181c38b877f131e 0x1ed44fc860f01b6))) (q (q (w 0x13ba349c305074a 0xc941f986db02f2 0x1e5c16a82d30b4e 0xc963dc85af0f6a) (w 0x19142ec86930b5d 0x1ee416a87b51062 0x16bc2f8832505a6 0x16ec19d85ca864b)) (q (w 0x26cc14282b50c1e 0xc943de85490f6e 0xc963d785af074a 0x464354808d0ec9) (w 0x1c5c0b482d505a6 0x14d2277c7b50f2e 0x13be3d784ef0676 0x1edc32685490f79)))) (q (q (q (w 0xc941fe84eb066a 0x115409945af8bda 0x183c07885bf0cf2 0x13be2d784ef074a) (w 0x13bc15a82850609 0xc142a587b0860b 0xe0e1c1833089df 0x13bc3de85510f6e)) (q (w 0xc1619283050f62 0x5d408e843d0c7d 0x13f4136836d0f6a 0x22343df829704a2) (w 0x6cc2b385fd1276 0x5d618287b30956 0xc9616b82d50c5d 0x5400780130c1d))) (q (q (w 0x1efc37b849104ae 0xc9421b843d087e 0x13b43da86bf02f6 0xdb418287b30f2e) (w 0x156450183ae864b 0x27ac0f382e30c1e 0x92422784e1156a 0x26ac0ba8305048e)) (q (w 0x68c2d643af850a 0x15140d0893509a2 0xb543df82ab075e 0xc143d9879705ae) (w 0x5d614281750efe 0xa140ba85c50849 0x1a1c5954175860a 0xa144d585c51262))))) (q (q (q (q (w 0xebe0da83ba8347 0x151412486910c1e 0x70c32c855905f6 0x137c54b8325092e) (w 0xa140ad85951356 0x5d20e1c175060a 0x5ec4ce42fb8b2a 0xbec27687af0d7e)) (q (w 0xfcc3cb82d505a6 0x68c3da817506da 0x15443d841758386 0x19320bdc1750f6e) (w 0xac296806d14f6 0xc142a487bd0347 0x5ee0bd81750f6e 0xa4c3bf83f31419))) (q (q (w 0x186c21e879702d2 0x228435286610cb6 0x1c5c18287b3023a 0x70e2a487b6823b) (w 0x1efc0e1811d0f79 0x4763da817502f6 0xb4c0b285790cad 0x1dfc18287b305aa)) (q (w 0x1c5c08e87b90f5e 0x5961548b1e823b 0x5d608e854d0f6d 0x5ee19a864b0861) (w 0x29f421186550676 0x47c3d986f70387 0x6e43de87b10232 0x151c2a780db0d52)))) (q (q (q (w 0x1dfc3d783ff011a 0x47416b82d505a6 0x1ed43cb871702d2 0x129a08ec76502ea) (w 0xa142ff82470362 0x21c095815082eb 0x47406e8a6e810f 0xb4e27685048257)) (q (w 0x193450989b71581 0x181216ac4e509c6 0x6c42ff84b3052a 0x97413841b18966) (w 0x10f4266860284bb 0x13443cf810704c2 0x13843d382d50f5a 0xb5e273864d0f32))) (q (q (w 0x2b6432a84b105cd 0x174445b857c85f7 0xaf408f807f02a2 0x1ce417d86f51076) (w 0x2aec16b879d118e 0xb543d684d10e2a 0x9743268a030efa 0x6c4560876309ce)) (q (w 0x231c39c407f85aa 0x10f41d5879d15b2 0xd743cf84cd13a6 0x1e9c27884990a4e) (w 0x280c49d85750ae2 0x68416a87ad09a2 0xd920d0c07f0522 0x89433a87150292)))))) (q (q (q (q (q (w 0x234c48484f90442 0x199423786610cce 0x1e9c3cc84cd04c2 0x1934209879f09be) (w 0x1fc12681a107e6 0x120c2aa84d10e6e 0x27c40a7407f8ec6 0x68642381508293)) (q (w 0xa8c4bd86470b21 0x6c610c82cf0352 0xe64211833505d1 0x280c4d981b50636) (w 0x8961cc82e88443 0x97621989930265 0xb5622e83c50cf1 0x28e216bc97f029d))) (q (q (w 0xeba17dc2e902b6 0x179c0c5430585fa 0x138c2c383390637 0xa142b782fb152e) (w 0x33c2ac4325860a 0x33e14280110752 0x56c17d839b07d9 0x2a940ac831c85f7)) (q (w 0x2841bd848108b2 0x5d40e981d9082a 0x24bc2a28013058e 0x28619e8023050a) (w 0x23410d88610791 0x105429182bd0806 0x6a42938a5304d6 0x67c12384c10a3e)))) (q (q (q (w 0x8c26f833d0142 0x161c1ac805d0476 0x62c033806b03ce 0x7741718305019e) (w 0x1ae14282fb152e 0xa1424d85c70025 0xa1417d8a9703ce 0xc1418d832500d6)) (q (w 0x1ae14282fb152e 0x16ec2df81d507d5 0xc1417d8a9700d6 0x4dc2da406b850a) (w 0x142c29585e28143 0x4de2a78020819f 0x5d6322841708dd 0x28ea050c0a10849))) (q (q (w 0x223c2c0418b94da 0x1c9c091882f02a2 0xd3450f4123904a 0x1d44091813d108a) (w 0x174445b85c9105e 0x1c144128983037e 0x54441b861107ee 0xfdc09181f70e4e)) (q (w 0x1c9c0a888370c22 0x20645b981728247 0x149c2878520827b 0x209402482b3148e) (w 0xcd412e866f086e 0xfb44b783f30c9a 0x20243a88011027a 0x1e3c06280c3017a))))) (q (q (q (q (w 0x4bc38287fd02ba 0x5ca024c11d0e4e 0x1243ef8aa10a9e 0x2f614282b48093) (w 0x1f7c1d3830b0ce5 0x12400880bd0a9e 0x2a845ba85ea817b 0x48a024c0bd0092)) (q (w 0x22541d040bd9562 0xaac3c740c3887a 0x12342dc413d8f4e 0x5a44e0415d8b3e) (w 0x5760ae85e483a7 0x74c3ef84130b25 0x9fc3c7815d104a 0x1c9c02487ef052e))) (q (q (w 0x3943d382490ffa 0x4f609e882483a7 0xf320eac1d31695 0x1ff400681d500d6) (w 0xa72072c1d301ca 0x19b41db85ab048a 0x10f41498889132a 0x1e3c2678825027a)) (q (w 0x1243f780a90aaa 0x1c9c3d381690492 0x164c1f983a90ffa 0x2a342ca83cc8153) (w 0xea407785930152 0x2a607287fd001a 0x30456b815d04fd 0x2d2c26784630b3e)))) (q (q (q (w 0x11ac1498437104a 0xfd40b088370cc2 0x39437280a90fbe 0x1fbc12487a702d2) (w 0x2a63fe87270092 0x168a060c11d0b41 0x47422640e5823a 0x57608e8626827b)) (q (w 0x18a20b0c11d1179 0x4742f041d3823a 0x76608e859683ab 0x96a0fbc11d0b35) (w 0x474286421b823a 0x49e08e8126848b 0x2c32124c11d13f9 0x47434a425b823a))) (q (q (w 0x9ae08e847684bb 0xc82039c11d00e5 0x47401d42b3823a 0xb1e08e864e8077) (w 0x13d2178c11d05e1 0x47407f42fb823a 0x6608e801881ff 0xf7a0b3c11d02cd)) (q (w 0x47416f431b823a 0x47608e834685bf 0x118210dc2490435 0x25401140fd81fa) (w 0x1b1c187871e812b 0x154401043218f3e 0xd1e1d284308673 0xdaa1a6c54d103d))))))) (q (q (q (w 0x5a43d6439b807e 0x8021d4c72d1006 0x19b4428420187ca 0x2054368890502ce) (w 0xe3c0dc43ab8eba 0x1d7c3fa832d0a86 0x137c0d28a490996 0xebe17e868c8373)) (q (w 0x6e21dbc81f11b6 0xeac1c3826d03d2 0x1bac0bc872d011a 0x193420580231006) (w 0xfbc3ca83f30826 0x1f4c00587ad01e2 0x207c46d868c82f3 0x13cc0bc87e50aa2))) (q (q (w 0x89c13686d082f3 0x223414081a10ebe 0xf941008b6903c6 0x1d7a0dcc7ad074a) (w 0xeac1c3826d034a 0xfb42a183f31006 0x2340bc80370372 0x1eb4011872d0752)) (w 0xa8416487d301e2 0xde27983b70906 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904701288562),(2,36271648864107700828045351),(3,282280554021248160944877821992),(4,1121528813870252205),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,1116972981198831736),(12,170157800778035604002375252347094693044241),(13,66498631664601462463430801),(14,139104932995102),(16,1753174),(17,46),(19,1121528813869990061),(20,5050916748228279694518374927654944),(21,121510666362994),(22,981902925864427635),(24,118761685377159),(25,34155991763780352531103776),(26,14564253847),(27,76171514199756062120181874),(28,1139547611097423986),(29,1022662088029581465168818470943),(30,9298239962826049708049),(36,131956093378672),(37,702614321649295374),(38,9335174018015335997554),(40,827043685943567028159850840137),(41,62870636653080970997645448),(42,14027432106),(43,7383589410300383460056998363881504),(45,66498963705985443386523794),(47,990903528384978977),(48,119857170497679),(52,66496713050082214595928203),(53,127008022642802),(54,1139547609688113266),(56,53199119357152700186869899),(57,8782530966035846037480816169443342),(60,1139523417747366029),(61,9334975834338937225364),(63,1121526614847053888),(65,76473450484245341574242449),(67,10551947481160811274251),(72,136353804411000),(73,1139547611097399374),(74,292766963208503313),(76,2914918868503589281818),(77,9335174025161289031864),(80,139104396001498),(84,1080944732324888602),(85,309514329630138465305336471574),(86,990912328638890130),(87,139104395690160),(89,126452830773345),(90,36574175444396339576037408),(91,136904701452441),(92,66498963705985443386458250),(93,954879131560116373),(94,623994321104897141037183795214),(95,562999987039322144),(96,1823976541990764550),(97,309514329630138468605683499040),(99,1085494515131949201),(100,64987511238522682488291475),(101,1085466478122246202),(102,475169),(103,1117019715275235442),(104,8486497689285307326664),(108,12765561280206010277919),(112,75264524637600318273822870),(113,9335174030110903435477),(114,1841990940500246534),(116,42041784819369028507202486142413168672),(121,9187455941986816770182),(122,12986944727088460570656),(124,132506319429812),(126,9298194962574374174876),(127,47688082829932397421023843468236267546),(128,986403230916870298),(131,136905305546905),(133,50180425894265383641185104880162127906),(135,6678442016945168629896),(139,297137347494716231541116469282),(141,986406525491798130),(142,68457777371355939752130371417725468697),(144,61146921975065661993044060364001869858),(145,5111761478491317379376609650491406),(147,14942272545964605792262),(149,15089589791725851959306),(154,76170444013849974603464852),(155,1753203),(157,1135033564566044704),(158,307039356319764441765379637276),(164,19647258430245742634549270),(165,76171182054740905416720400),(166,37783211921949166198521888),(170,18136064199188363872485390),(172,68311761801783068609339406),(173,127008157302898),(174,1824012830304206920),(175,1121528813937164464),(176,1747451636638908488),(178,11584848044704326213661),(179,1072086299564918101250582765585),(181,34155991687204313848209440),(182,9335173996571838972018),(183,1364634672860545038),(184,3892699151),(185,127003996086386),(186,1069686582993754852333218693134),(187,11142342363016482644010),(189,66499000721094423130357898),(192,86441553765684210439553055),(193,166029410197518),(194,76171514199764863985188979),(195,9187528014428624314521),(196,91819019944070),(197,1040449724912812182),(198,9150670508343744839794),(199,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,1135039057291722886),(205,139104396001469),(206,1139531116678127770),(208,19647110820264355939172366),(209,9335174030110031011954),(210,1121528812326723753),(211,15838961803),(213,118761685950611),(214,10551893412126692392977),(215,1324114368224616454),(216,3568530334905864208099545302053484225104183310),(217,1121528813870030962),(219,1085493967993495686),(221,1139543212379824242),(222,1414190210337841178),(225,75264155653179246369783958),(226,1382800026556064457905028199057750219362140188),(227,10588940040805330313248),(228,1121523315976634537),(229,9335151492319476555933),(230,131951865233469),(233,1837523629186318408),(234,1769969634775760968),(235,309512515282083774287235506198),(236,1751918947952836614),(237,1135044009322422387),(241,136903694655602),(242,1342104577746755594),(244,11544125578),(247,9187577553474769576146),(250,279805884528870633537433624608),(251,1769933346462318598),(253,517286689366230118061172669833153459150879),(257,130304208887976),(259,72543223819644666194804872),(261,14630371355),(263,2535585955985303143781221217329166),(264,9187577559522083528914),(265,69521278381151396816289907),(266,5131991910937064201547978931167246),(269,4237311748845011274920867883109663881847963692),(272,8523382168580244324487),(274,986406530055766216),(277,132504708554922),(280,34155069282443883503108113),(281,72845455256526777952116872),(284,16107610289),(285,995413728706117746),(286,13023964301730452537376),(290,36272091640008665385730100),(291,12148170866),(292,4132561611054912176172),(293,1044962122311319761),(296,9187564043223227007144),(298,1121528813870227632),(299,1139543211641249949),(301,15053106169082507141192),(302,14351832620417824284678),(304,1245217),(306,7969808679346279465096),(308,1139547609620979900),(309,4575283473772280610860),(310,1121528812594897041),(311,9150670557827942711496),(312,1121514518407086194),(316,124259244089458),(318,1139543210903273660),(322,15504007282),(326,14362001441),(329,12987070831177367224352),(332,1085494517749383337),(333,29319808793399880902377501),(336,1121522765482598514),(342,11585073224685896048666),(343,66496823744058005826723980),(345,15052993577442018426905),(346,124259511984242),(347,36224546120920295996882709796574461983),(348,75264635322574959376261330),(350,16912711741),(355,297135835857889432578000748568),(356,1121514518943989895),(357,1139531116342100001),(361,1085497266796888209),(362,9298154428528460398742),(363,18136064199188913963876374),(364,542281209391555010140188172302),(365,1441271737995706424),(367,16617317561419300461217300369379508230),(368,118210990121095),(370,1022603762376443580140264611857),(371,9298280537015010918515),(372,14228750536),(376,15052993577442018517068),(378,12027736550504451858438),(381,1010265462141132823407404638240),(383,76171514199764863649734771),(386,127008022519922),(389,1080982118203474032),(390,118207634554944),(391,19647258389713345988214801),(394,14295900304),(395,106394770266964405961097232),(397,14315123814493904920648),(398,1080983764852793371),(400,5313094671781081645082),(401,1116971880478400527),(402,1139537713747378290),(403,16644751438),(404,128103306305670),(405,65289669010057027776749704),(408,1121528813870317682),(409,1486237360156401674),(412,1753191),(414,15503081502),(416,15435980896),(418,279807093454649707523289243680),(419,990912328974418034),(420,16643711040),(422,138553901154419),(425,139103389319341),(426,2031646),(431,98967590600762),(432,66196141712057802028720186),(434,12322785372643577421855),(437,7564079388915934544008),(442,120960977133715),(445,16107307089),(447,9298280541963484111028),(449,9187564043225844596850),(450,65289410557456870878118033),(452,9335151500566417998024),(456,1139543212379414577),(458,9335174027361318961352),(459,8892312527214696603738),(461,61964938354003734032400519),(462,5301854223),(463,120410819158130),(464,11806479192865622130720),(465,75264155639667351533183090),(466,120410953375858),(468,16912449569),(470,9298145413631751454874),(471,127558852731015),(472,309520072249192106574746091552),(473,981901281160478835),(474,27808651527870649867649038),(477,127006881923186),(478,309514329630138468605683433504),(480,309519467786282299260091490318),(481,69521278376613707965841523),(483,1103501769634365555),(484,10552519480644684996622),(487,66498926925102680015872140),(492,29319845736439718850330655),(493,29319661219454985995280398),(497,14362239040),(500,119857236664347),(501,1017933926738837618),(509,138553095594014),(510,1085494518487900274),(511,23879015370789649801011222),(516,684613670256779321),(522,990895282450432033),(523,12322825909438941618190),(524,1032479775902164654429017956383),(525,16643981345),(526,309512515282083774287235506190),(529,986399382491603098),(531,104581381537549060007411743),(533,3246987287826171904014),(544,18777536180887004683810397234389057567),(553,1139544861982810317),(559,1441214007528095776),(561,1139547609687761010),(562,64987289796530653948436616),(563,6775072593529606585026371066912782),(564,51683349887643250088689678),(568,9187518998982965002393),(569,15436898419),(572,131948911910927),(573,136904768675993),(574,684613670324084800),(575,80273610948641),(583,12323321301549594304543),(584,1139531664151781490),(585,14508844018487257410519054),(587,1062976520485290098),(589,136904701657257),(590,1135026959375114318),(591,37782916774043986778521632),(592,139104597450845),(593,3579078221848289452046),(594,123616834470152191827386402),(595,124258371403944),(596,13282196222757367775272),(602,34458075464564892649193490),(604,515043206896254627164032450700),(605,129755929616522),(606,1135026959375114270),(607,71334740861516985543000203),(610,1179681),(614,131947905556544),(617,9335174027361251942514),(618,1035946121862733938),(620,1080917242319331386),(621,16644751475),(628,123616354661143794283773986),(629,990912329042026610),(630,132505379938449),(640,13577312604387119996975),(641,126458467917914),(644,94905288935630121780789279),(648,9298280541962477576307),(650,134705409843314),(651,134705409581170),(652,139102986543292),(653,124808731189362),(654,16644858070),(656,134154512908402),(658,2535585955985303166299219354181646),(660,129757875617906),(662,139104933027954),(663,136905641074802),(664,139104664330354),(665,16643940416),(666,986406529451376754),(667,9298280537014675341427),(670,1017933926604423282),(671,9150688572223633391731),(672,1139547610761887858),(673,136903292002418),(681,1751966233396035670),(683,37783396411922745173442592),(684,9298276032865023705202),(686,9335169523761758765171),(688,1020099166546597742856454406176),(689,8043753311868605218931),(691,9187564043225643262066),(695,1139534964968824946),(701,72845455256526777952116878),(705,127558852591730),(706,76171514199764863985320051),(708,8523377665534265466995),(710,986407080079966322),(711,981902930294153331),(716,12987016787981637378080),(718,1049459124130234482),(722,15089887040847405711394),(723,986407080079450226),(724,3514655),(728,9335169526508390031475),(729,1139547610761625714),(731,3547409),(733,986406527370879090),(734,14462634676551925514246),(735,986406526230118514),(737,1139547609687883890),(739,136904365744242),(741,127007150391410),(742,139104597450940),(743,15436791923),(745,16644882547),(747,139102785249468),(748,3547423),(749,15435980878),(750,14647165183078376472610),(751,16643940430),(753,134155922456690),(757,986406526230093938),(758,990912328974811250),(759,3219755),(761,101167016362023),(762,3481903),(763,69823546729544850863652978),(764,3547439),(765,74957828291418468139728920),(766,1139547610493419634),(767,127558852329586),(768,3383611),(771,986406526431354994),(772,1711498158918041660),(773,8154429270511741804690),(774,3350845),(778,138551150149809),(781,3547457),(782,3187015),(783,990912328974835826),(784,71635385522569407101362208),(785,12987503185538090393632),(786,1765477032278147158),(789,3219787),(790,34156139369243294849949728),(792,8043483021663994634254),(793,1837534626316075094),(794,3187019),(795,3318091),(796,80273610948638),(798,119311240405195),(800,3481935),(801,119311441690777),(803,139103053766856),(804,911220587444230069240163860512),(805,7933050323380293140618),(806,136903762043084),(808,14832836817),(809,34155991763778153507848224),(810,121510733349021),(812,1121528814205984976),(814,132506319544525),(815,1035926881885814886),(820,9335174031760506552529),(821,139103053611165),(830,1080944184179867760),(832,98967590625448),(833,139104597450972),(834,3579064710499651502097),(835,98967926169768),(837,98967590600871),(839,626446022704158281875865084041),(844,34156139261156903793066016),(845,1080983763846643793),(849,24181431311140196295327758),(852,23879015370781403396653070),(855,86446239315251122252668960),(860,136905574113449),(865,1121528813870096557),(881,61355900246275644908060686),(893,10551893420373096783894),(904,29319845686888028321480733),(909,14362239006),(920,11806713413031996907552),(922,118211594018951),(924,80273610948672),(927,80273610948686),(931,981883686357368922),(933,80273610948704),(937,309519165813032273038830600224),(941,5050916748228279694518374927663136),(943,1135006073687965820),(953,10470252679),(992,126458468679770),(1002,136354073329754),(1003,111225344855148633803726895),(1004,279807093454708262015361998880),(1009,121510062260368),(1027,103916265373852),(1029,1080980472493310064),(1035,16644751418),(1036,136355549855856),(1046,1639378441399271468),(1049,127558852591785),(1051,3383583),(1053,1277985),(1054,11806461196059701379097),(1056,1117024659184681049),(1057,10551947470165694996502),(1058,114859759342597481028821024),(1060,52782665293851),(1063,3383599),(1064,12986944725439260139551),(1071,11806425149669892284448),(1075,65289927079803932852248712),(1076,15436791929),(1077,16644882646),(1078,10551947470165694996494),(1081,1080956830509564006),(1083,1445740694684819470),(1084,126457864577158),(1087,15839346731),(1088,139104396050640),(1091,19647258394216945615552526),(1094,136905372663977),(1096,3514721),(1101,1292586425543950368),(1103,707150362641645626),(1104,3383643),(1106,29319808829428677921341469),(1107,3416379),(1113,19647110820272602746191886),(1115,3416445),(1117,16644751456),(1119,16644751390),(1123,120411020517523),(1125,136901546549337),(1128,19647258394225192422604814),(1129,3383631),(1131,29319698112943135964528654),(1132,3416411),(1133,9298280537558256320614),(1136,6491118808599484406086204083363854),(1137,7583834161),(1143,19647110820264355939139598),(1144,11806208973589042167833),(1145,139102986518701),(1147,14508844000472858901004302),(1148,122105197422654854925770786),(1149,118211795427475),(1151,1059696320886729280101571313679),(1153,126454307012635),(1154,1134986279256858705),(1155,12322861933837510909966),(1156,3481969),(1158,11843219566322291834911),(1160,138553096110173),(1165,1035890043547951183),(1166,101716705247376),(1170,19647258394225192691040270),(1172,19647258443765338347929626),(1173,15167873163),(1174,1121523315976626377),(1175,15167774859),(1176,139104396001450),(1180,139104060407989),(1181,1121528813870317752),(1182,6493974569610130817105),(1183,136349106462736),(1184,66498483964537087903039633),(1185,131951059542065),(1189,118211594215559),(1192,103915929870492),(1194,4787193425973211725245748555784332),(1198,66196547657538609962229900),(1199,986374640459890766),(1200,15435751482),(1201,12322888955985366671374),(1202,29319845722916825407553568),(1204,139102919434394),(1207,118211594494102),(1209,120410617782426),(1211,1116991675178483832),(1212,29319698112917294823981078),(1220,1121528813870252208),(1221,29319698112917294823981070),(1222,981904030141407378),(1225,120960977551507),(1226,29319845736440270149648410),(1227,139103389311181),(1228,1585388571379564576),(1232,13577312604388730871887),(1233,139102986313901),(1235,9187514494833447813320),(1237,132506655146153),(1238,12987052816778052313120),(1242,10551947481162623221791),(1243,136904701575337),(1244,16643940448),(1246,309517654397557380915957006361),(1248,37782510941182860168790047),(1249,118761685926023),(1251,1121530463808970968),(1253,9150553451042149302470),(1259,120960977617101),(1263,15838306347),(1265,114912589840528),(1266,7969754636150751019153),(1267,1121530461929537689),(1268,3514715),(1269,129757540466892),(1274,98416425255046),(1275,1135039062661112010),(1276,1035946125889290374),(1279,37783396411922195417628704),(1281,127008090284167),(1283,120960977551387),(1285,118761685434451),(1289,139104932790453),(1291,124806650757288),(1305,118761685827737),(1311,127008761372807),(1316,132505849667754),(1320,127008761258150),(1322,15436030048),(1325,1139543211306008777),(1326,29319845686869884500394006),(1328,1414216053290549298),(1331,13577366650333038387277),(1342,1121523315238314134),(1343,11806479192865622065184),(1344,1121523866068074712),(1346,136905574121529),(1347,96718677547955175890878481),(1348,132506722082961),(1351,1121528813870399654),(1352,101166211055667),(1353,139104932921525),(1354,1121528814205796553),(1355,15168282794),(1356,9335174016363048271902),(1359,139102986281117),(1360,131956832125040),(1361,118207633670168),(1362,9664061455),(1363,13577312602188029632529),(1365,15436791838),(1367,10469621787),(1368,131951865233435),(1371,12322934001327489499150),(1372,15435751502),(1373,4295352335),(1374,1044962121640239302),(1375,98967590600734),(1380,139104396050608),(1386,1139544860908757149),(1387,136904432885932),(1388,120960977182859),(1389,12987016787981905813536),(1394,1139514620849135674),(1395,98967590600782),(1400,98967590600800),(1402,225322920576877649162462814222),(1405,12322780866295170981919),(1408,6442835983),(1409,11806425149670160719904),(1415,16644882462),(1416,1080962878159519856),(1418,594245071879327059109264850984),(1421,1044962121640239305),(1425,16644882496),(1432,9335174030110903369933),(1437,10551803340134145040398),(1444,138553901154425),(1445,136355549724784),(1449,9298275989428407902297),(1450,1085494518286573769),(1451,1134992874514653262),(1452,9298239962829606887517),(1453,138553901891708),(1454,16644882510),(1455,86441553698130216028995615),(1457,139104396001452),(1459,16644882490),(1460,1135026961186545691),(1464,86447051521447660141928462),(1465,136355548913776),(1466,131956831314032),(1468,10552519420721301282838),(1469,111527207249060129654824974),(1471,136354878668890),(1475,639009),(1477,1139531116342124698),(1478,126450683093025),(1479,120960977617035),(1484,14630469665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387203 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c242816f0431 0x108a0b7cb7b09f6 0x152441541798262 0x7b425a41b9903e) (w 0x6f42c04201837e 0xc740a742b18562 0x107c0b185c1106e 0x107c18e8726870f)) (q (w 0x10ec21c8b148757 0xb4423581f30382 0x20dc12c86110cc2 0x25e40a781490622) (w 0xe1c08281030756 0x1e9c203872702c6 0x58e50b84a6820b 0x21b20e0c37705b1))) (q (q (w 0x45a0f9c43d1136 0xb442cc82530626 0x45e3088661059e 0x87411489890f99) (w 0xa6611a829884b3 0x25e16880f7012d 0xb7c3068191057d 0x37c21e843b0566)) (q (w 0xcbc30e816081ef 0x234c1b4836705ea 0x8b407b846d0cc2 0x37c07d82d1059a) (w 0x1764043886d02a6 0x128c20284010c36 0x9ac4d040f786ee 0x8bc11684a90323)))) (q (q (q (w 0x13e40fc8116857f 0x184415f82cf09f6 0x54417a88370006 0x10f4210861d0ce2) (w 0x3d4236816103aa 0x19b4344836906ce 0x101420080f70c8a 0x23e4011400386ee)) (q (w 0x1004202826a81ef 0x1a242cc846d0fae 0x23411480730cda 0xa543a342bf86ee) (w 0x4b43be42918522 0x7dc2de42f58f3a 0x3ac01f82648623 0xcbe2a3841a84cb))) (q (q (w 0xcdc21143878826 0x2941ad809c866f 0x13141cd8642813b 0x169c0ab85ed04c2) (w 0x104413040a58236 0x20ec2d380a50caa 0x3a052c261070e 0x29c0a381cf040a)) (q (w 0x3c17c832a8237 0xbe603b807505d2 0xbe4195c031013d 0x994088811501ae) (w 0x1314075803f014a 0x2960ab82611076 0x13140ab803f0655 0x35c17c432b84c2))))) (q (q (q (q (w 0xfc13281150222 0xcac13080eb098a 0x1fea17cc83b02ae 0x43c007432b971a) (w 0x29c0758233046a 0x190c03b8157007e 0x3e17c84c51076 0x9fc0f4851b152d)) (q (w 0x4e405c811b040a 0x8e4017800d0016 0x1dc0ab809f014e 0xcaa017c4c51076) (w 0x3c017411b80d6 0x3439a802d0c16 0xfc04f80eb014a 0x20ec321807702ae))) (q (q (w 0x3e13082f9098a 0xb6262803f04c1 0x1a1c1ac836b0995 0x2741328115039e) (w 0x35c01882e105d2 0x98401680eb0222 0x55c262800f1076 0x104c2a4841a805b)) (q (w 0xc617e832b005f 0xfe20d85490655 0xc613080310059 0x27613080eb07e1) (w 0xbe130802f0059 0xcac20683b300d5 0xc404e800d005e 0x3613080eb005a)))) (q (q (q (w 0x194400685470bd9 0x103431e84130836 0x360078261005a 0x3e1d3812f085d) (w 0x340078ad908fd 0x3b453e400f9076 0x151c2a6841b0656 0x11fc32a81310476)) (q (w 0x3c41d8261001a 0x19543218384805b 0x115401680e701a6 0x131441d8261001e) (w 0x4bc16583a8801f 0x11fa016c83b074e 0x3c006802d0676 0x51c06a8614805b))) (q (q (w 0x1192017c06f00d2 0xc622a86550086 0xc40a2825f0269 0x11fc06983a70192) (w 0x98400681570676 0xc62bb84c51076 0xc4098812f08fd 0x3441d800f005a)) (q (w 0x28c0e88044801f 0x25bc174402d813e 0xd6c15783b28063 0x11fa022c2e306ae) (w 0xb540d580d700d2 0x340ab804505d2 0x98407684c51076 0xe2c17f832e813b)))))) (q (q (q (q (q (w 0x27406283b305c6 0xc04007857700d6 0x9840768319001a 0xb8c1c4409d87ca) (w 0x1a3a052c3b3078e 0x1aa064c867018a 0xb0400940a5814a 0x32405240eb8586)) (q (w 0xf9404e83a90cd6 0x3c262883b02ae 0x3b418c800d0602 0x151c035409d84c2) (w 0xfb4209841b014b 0xc0413080ed013a 0xeca04ec319001a 0x46a022c045018a))) (q (q (w 0x984209841b0a92 0x20ec0ab83f1008a 0x3b41308643081a 0x116130809d001e) (w 0x28ca064c0670b95 0x116130809d008a 0xf0a04ec0e709a9 0x10c232811181da)) (q (w 0x3401580d105ba 0x98420984c51076 0x3408840d182ae 0x27e41c282128223) (w 0x44407380d311f6 0x104c262883b001a 0x3144a0411184c2 0x34c47d83ed05d2)))) (q (q (q (w 0x44401f411b81ce 0x1840514111801e 0x1bc02d80690c2a 0x27c030802e80d3) (w 0xfbc180831f014e 0x27423f806f01da 0x34068811100da 0x104c262883b001e)) (q (w 0xfc0ab804504c2 0x540ff84ca805f 0x104062814104c6 0x55c43383ed0226) (w 0xac1c380d301ce 0xba403b835d06a2 0xe1200ac8fb001e 0x151c0b9403f8822))) (q (q (w 0x46c0a184130836 0xfc174801500ee 0xbc47d80e702ae 0x5641d84c501a6) (w 0x19ac197818705cd 0xbc007802b0b12 0xa5c238403f9076 0x98c0758068813b)) (q (w 0xecc06b811300b6 0x55c07689e507da 0x131441d8045001e 0xfc006801508fe) (w 0x50c02f80c880b7 0x11fc037802f02ae 0x131441d800d002a 0x172a02fc05b007e))))) (q (q (q (q (w 0x42404f806500c6 0x1bc017804502ae 0x1314006801508fe 0x16e41d805f00b6) (w 0x10405381cf0229 0x83425f80a280d3 0x1a407580130c2a 0x16c1f782f705d2)) (q (w 0x1bc017804502ae 0x1314006801508fe 0x17c06b80d5007e 0x8244aa405b9076) (w 0x104021801305d2 0x1054030809f0146 0x17c06a80d700b6 0x131423f806f007e))) (q (q (w 0x3c00681571076 0x172a007c015008a 0xbc03280630a8e 0x5423f84130836) (w 0x29201fc00f001a 0x1bc01f809f021a 0x20ec262847f0836 0x55c00a800f0826)) (q (w 0x9840178045001a 0x3e2718540801b 0x5649d8267138d 0x191a017c12711f1) (w 0xfe03685fd0962 0x572020c2a7059d 0x11ac07a80f7077e 0x198447882d10206)))) (q (q (q (w 0xa4a022c6110b82 0x115c37f405b847a 0x18614280a080bf 0x1b0c2b383cb079d) (w 0x117a032c07504da 0x21243f340698546 0x28e024867c813f 0x195423680431279)) (q (w 0x235a052c17d086e 0x1e72053c3dd07c2 0x3fc4da40c596be 0x20043c98709087e) (w 0x14cc40887590fe6 0x3261f4883b0a8e 0x129a068c0db00d5 0xe3c4d5832d019e))) (q (q (w 0x18448884270852 0x174446c83e9050a 0xb3a067c83b0792 0x93c224815d01ee) (w 0x26b422282a902ca 0x1fcc37e82db01fe 0x1fa43f387850f3a 0x18443308183019e)) (q (w 0x175441b88a70bea 0x8c04683c90ba2 0x32606483e91076 0x8da067c5251055) (w 0x1734041853f033e 0x20e26e85b1015e 0xb0c167839112ed 0x20e04182a30582))))))) (q (q (q (q (q (q (w 0x60441b8611019e 0x106c3c98023011a 0x151c29987f31002 0x24e450b40c98192) (w 0x32403040cf84ae 0x35e076806a81a7 0x1e4c40b80e7856e 0x27c17a812d16d2)) (q (w 0x205c073879481d7 0x39e3c3877d0f26 0x3de3d583c11055 0x2d4c375828b0089) (w 0x19844d683c1102a 0x1eb42038292808b 0x36c07680450db2 0x3dc2a5802100d6))) (q (q (w 0x3b420440458cc2 0x2004401806b083a 0x39c022879f1176 0x20dc2fa8183011a) (w 0x34c07581510baa 0x1160648023011a 0x34146854b0835 0x184441e4045808a)) (q (w 0x3b45bc86df106e 0xaac011806b01b6 0x1e143ea80610fea 0x1f9c5cc879d0fe6) (w 0x2e2022c0c9008a 0x1142ef40b983fe 0xa8c44888fe8193 0xdb42eb842b08de)))) (q (q (q (w 0x32403040d38f8a 0x326257883280c3 0x1f143e9849d0aad 0x1e643e982ab0fa2) (w 0x18603080450f02 0x39e1f482bd0291 0x1160228b8700c1 0x45a030c5470f25)) (q (w 0x17d427d821703e2 0xddc11484411212 0x2dcc2ea88370eb2 0x8c04681810a8e) (w 0x3ae4dc85df0906 0x18407585470fe5 0x10e413540eb808a 0x19b4344846b0242))) (q (q (w 0x8a44c580730702 0x42606d85f28207 0x3ae299832f01d5 0x16c06d83251049) (w 0x2104372828b020a 0x1ff43f7878f01d6 0x35c02288231696 0x35e07580451696)) (q (w 0xddc082c0b50045 0x4363c087930f0e 0x4461bb811709f5 0x44425282f10c65) (w 0x184422f82a7054a 0x175441b843b1212 0x120c4218a5d12f2 0x29a08ac377025a))))) (q (q (q (q (w 0x1ac08bc021073a 0x20041bb811501b6 0x46e40887590fa2 0x10e42ad822d0321) (w 0x16644d680ab0ac2 0x1754484837715b6 0x49e42188370cc2 0xa2c03580ed0dc1)) (q (w 0x1844093802310be 0x152c0108843106e 0x84068810d0236 0x49e086811b0a96) (w 0x4be0ca843902b9 0xe042af828908d6 0x8c05a885f06fa 0x198422f82a7054a))) (q (q (w 0x4d639e87c70c22 0x4d441b80d11085 0x152c01081270f8a 0x412068c10d0236) (w 0x3443f987e70d36 0x34606b80eb008a 0x4840ee84d10a51 0x217c15382a50216)) (q (w 0x24242fa861108be 0x8a424185d5106e 0x1664076847c81af 0x84330806b0f3e) (w 0x1d8c0c0854b106e 0x3ac3cc877d0f3a 0x11406887a70f56 0x5a400688ba808b)))) (q (q (q (w 0xa32075c04501a3 0x4163d5800d0a96 0x8a022c04501d6 0x3ae08f82a9061e) (w 0x11b433681670045 0x464342410d886e 0x5c501822107e6 0x3ac384810d15b2)) (q (w 0xc8c1bc82d9074e 0x20443ac87931002 0x151c26d85df127e 0x182426540eb808a) (w 0x18c56c833b086e 0x111c236410d811e 0xacc17d411b86de 0x49e08d82830b4a))) (q (q (w 0x1d42bd895d09d9 0x9344bb807582fa 0x49c37485fb018e 0x20ac15583a1021a) (w 0x23840418223043e 0x22dc2fa86110cc2 0x20442e885d5106e 0x4d608c80230eb2)) (q (w 0x115c26e819d0ab9 0x23e4468413989b6 0x5061438283035e 0x224408d82df05f5) (w 0x17a40a083a10c32 0x37c09581f70182 0x224405240df8556 0x1640868ad90d5a)))))) (q (q (q (q (q (w 0xcd43214059811e 0x35402181130846 0x1d44bb810f051e 0x94468821d00b2) (w 0x1ba418880c702fa 0x4e441582ab01be 0x88409a815301b6 0x47c09481250e12)) (q (w 0x153c2ef84830232 0x136c01187591022 0xbbc35440258a8e 0x18dc060815d0666) (w 0x90c222844903c2 0x3fc14f82cf11f2 0x229c15482ad02ca 0x54441b86110ba2))) (q (q (w 0x16609385fa8087 0xa74111821f0482 0x20ac1558a7f0742 0x198402187090106) (w 0x174441b88a70c22 0x177c20f802502a2 0x151c01187591022 0x1e4c4008023011a)) (q (w 0x3ac02285470bbe 0x2b640bd8422804b 0x1d633f81108087 0x10c411083a7002d) (w 0xe740a8408395b2 0x20dc26d80830232 0xaa4384845700ea 0x208c3ac8483054e)))) (q (q (q (w 0x4f408f81bc8107 0xc4c1dc834b04d6 0x224427d8adb0b32 0x185c30c86011212) (w 0x20c22f86990c22 0xddc4088577083e 0x151c41188e31046 0x177c0308025008a)) (q (w 0x6a424784948107 0x1cc46884990c8a 0xddc11482ab0ea6 0x20443ac88231056) (w 0x940118547011a 0x26e42ef808300c2 0x1141fe8816804b 0x191455b4061804a))) (q (q (w 0x8a40ac8073065a 0x1ccc3c481710107 0x296011808f86ee 0xa143c380610f1e) (w 0x1bc25c4061804a 0xcec49786cf075a 0x23440c6821d044e 0x160c12581a9036a)) (q (w 0x14f417484ad14a2 0xa144d582b50cba 0x23404881bb07fa 0x6ec41580230556) (w 0x84030854b07fa 0x186012804507fa 0x1d6441183770105 0x17da037c08d1022))))) (q (q (q (q (w 0x152c01040838ade 0x265c0ad80830123 0x1562041c045050a 0x24414283a504f2) (w 0x114011806f0106 0x1be0308025050a 0x106308804100e9 0x36c076840911dd)) (q (w 0x23411488bb00d6 0x1843fe88010046 0x1672030c02500de 0x9ec4fa85ff1256) (w 0xa14035830507d6 0x184022832700df 0x1862998025804a 0x11403783490041))) (q (q (w 0x344012c061004a 0x892012c025020a 0x1160988431066e 0x1ca030c2f105f5) (w 0x1d6011808d0452 0x2b459d843701fd 0x202402487051562 0x23416c83770ea2)) (q (w 0x24623980a08107 0x74a060c0250ba5 0x7ec28440d18876 0x184c30088a1116e) (w 0xbd206ac2ab0c22 0x2d9a06fc1190866 0x4b45bf40eb804a 0x21aa082c02501d6)))) (q (q (q (w 0x20ac3848457068e 0x240a086c11f0232 0x15241d2881f1716 0x1bfa087c11910d2) (w 0x43c08641119716 0x304012810501d6 0x43607880b2820b 0x14540cd410f8b7e)) (q (w 0x44e26e86830b22 0x9bc18784ed0d9d 0x164452d85310546 0x8c26e81130d06) (w 0x5ba092c86b0056 0x208c09ac229011a 0x20741bb80230fa2 0x4e640087d11046))) (q (q (w 0x304012882b024a 0x2c43c4125820a 0xba41a789cb0976 0x164452d853104de) (w 0xac26e81130d06 0x9406080a10a3a 0x8a448d86488017 0x2d7401188190a92)) (q (w 0x175441b89090c22 0x5441ce8b5c8143 0x2c01280a18142 0x4945a48105024a) (w 0x296c137400b804a 0xdb410a411389ba 0xe940468a5b0226 0x44e011886b16ba)))))))) (q (q (q (q (q (q (q (w 0x6e408980a10271 0x2c08280c1004a 0xbac37185ec8017 0x1dcc4b783f10caa) (w 0xe94059810f021a 0xfcc21b84ea8143 0x3da059c59915b6 0x1fcc2bb8801073a)) (q (w 0x8b4117800681ef 0x142453f8b03049e 0x174441b88a70c22 0xaac0eb884305ae) (w 0x184422f4007825a 0x3dc0054105906e 0x80207bc0c10f26 0xa7c1d08a7f0162))) (q (q (w 0x20dc45386110a12 0x2c609682ab0ba2 0x295207bc0f70fa1 0x2d9c28182ab13fe) (w 0x3de012800b01ee 0x295200bc33b002d 0x14d40788017021e 0x21ac08c85eb0b7e)) (q (w 0x5e07b80c1004a 0x93c0df81ed00b1 0x1844330829d14fe 0xb5c2e88837114e) (w 0x2044155814f0292 0xcb404c40598eb2 0x1dcc32a82eb0bda 0x16fc4fc896f07e2)))) (q (q (q (w 0x1f441d2805901b6 0xe7405040599002 0x1642a487fb16ba 0x94075801710d6) (w 0x2e07b800b0182 0x54200bc66b0a31 0x292407e405981fe 0x442dd8607015a)) (q (w 0x2c5914011874a 0x94435400b804a 0x24ea005c00b001a 0x196426f864d123a) (w 0x2492012c0091312 0xa8c0ee8023154a 0xe3410e827d00aa 0x2664408ac90b1e))) (q (q (w 0x1f4c3688b690d09 0x25c0d640a19006 0x29fc35d86d70102 0x20630d85d90b6e) (w 0x1e1c04f82ab0129 0x1e0204ac31710a2 0x19b430d808114fe 0xfcc20980a1012a)) (q (w 0xc5412a8537043a 0x941b681db071a 0x12ac2a780210132 0x14e427640818016) (w 0x25626e88810cd2 0x137c128864d0029 0x2600486590532 0x223400d802704a1))))) (q (q (q (q (w 0x99c1e980e706fe 0x24ec4e380db0502 0x61420582ff07da 0x8400481db09da) (w 0x2c25580950a9e 0x38c17440158102 0x1384345401b8c9a 0x3e40ad89eb0392)) (q (w 0x12ac00082850bfe 0x20628b827e804f 0x560058015004d 0x2a940b5831d0341) (w 0x15c414080231286 0x2c24c801506f6 0xd441a98680812f 0x138c24584c70992))) (q (q (w 0x14ec29c82e90ac6 0x2c25984b1012e 0x2ec03d4097826e 0x6841f6811907d2) (w 0x2a9456b810704ea 0xba401189431502 0x15d414080150b12 0x25c2b685390a76)) (q (w 0x262a03dc1370016 0x2a9a04bc653063a 0x1b1c3fe80730d12 0x25c3a487f70f8a) (w 0xdec0118943154a 0x17e40c18072812f 0x12c15180168133 0x214404f86c70642)))) (q (q (q (w 0x2a9423a80990cda 0xdec0118943012e 0xfcc00a840f0c9a 0x153c010800b00f6) (w 0x1d444048018802f 0x127200cc7ef104a 0x13ec019867f05ca 0x8c4a1814b0032)) (q (w 0x8c203dc01506f6 0x1b1c40187fd0556 0x2863c387c5013e 0xb1c45980fb11ed) (w 0xd2c18983b9000a 0x1a24280885108da 0x11d404c80190cda 0x250c03d8aa50296))) (q (q (w 0x8424185550046 0x2c00a837b0142 0x25a002c0170a9e 0x66002801507e6) (w 0x8c4a18aa50131 0x2144336801908ea 0x5c050800507e6 0x1642002c01506f6)) (q (w 0x5e15181cd0cd6 0x144c58a84390769 0xb34167829d037e 0x229c30888f1002e) (w 0x7ac27285d1106e 0x11e41b783730302 0x1f343c78b110dca 0x40a00cc69b063a)))))) (q (q (q (q (q (w 0xa1c14185a50566 0x5fa03dc2290342 0x14c4d182070cd6 0x1b740f5807b00fa) (w 0x1f1c39e820b15ce 0x120c2aa837706fa 0x12cc258836d0aee 0x2c01180150d36)) (q (w 0x12c400280150032 0xca4011800b0966 0x2c5098a03013a 0x177433b8056800b) (w 0xa0c30884f700a7 0x68441b8689050e 0x1abc114849300e6 0x1b840f580231602))) (q (q (w 0x1264509809d15e2 0x1fdc3a487870966 0xdc43fe809f0f8a 0x2c00287c50ffa) (w 0x162a002c137002a 0x20dc27186611332 0x23418e880b02a2 0x2b54573407b86ee)) (q (w 0x229437c866b0396 0x1ec3c082590c9a 0x12cc258836d0d36 0x8c205856507e6) (w 0x14c090407b8016 0x18440ef82870506 0x20dc24981a11212 0x21b41b882290baa)))) (q (q (q (w 0x1f9c04f87fd0dc2 0x1e1c3a487f70f8a 0x8c03d80539602 0x104c00a84830aaa) (w 0x1609b80050016 0xb7c0ec831b08d5 0x20dc448884301ba 0x184430c80850112)) (q (w 0x1cf410586dd0342 0x8a442f87c70f02 0x6403dc3770702 0x2742c4869b0046) (w 0x68204bc00b136e 0x1ff40118b010452 0xa0400a8097013e 0xba419f853b0aea))) (q (q (w 0x142b685390b12 0x2a4414e40978016 0x5c45380350143 0xa5427185d1092a) (w 0x202c00c818110e6 0x120c18e87cd0f1e 0x5e34d800b1526 0x24a44b281df025d)) (q (w 0xe4c21c89948033 0x6415385a503a6 0x1b7403d82870506 0x1f1c3c0873d0416) (w 0xddc1be83810452 0x14c1f9869b002e 0x5424185550046 0x104c207840b000a))))) (q (q (q (q (w 0x1609b800b012e 0x1e3c36b80030389 0xe04687890e66 0xfbc29c82750ae1) (w 0x19041b482eb0ac6 0x128c00181810baa 0xf5c2bb84830aaa 0xafa001c08d013a)) (q (w 0x1d1c36f87ef03d6 0x15dc00187450fd2 0xe04e8a13136e 0xa0c01985a501a1) (w 0x7ac2028401050e 0x2b9c0fa816b0452 0x1f1c3e6873d0dba 0x284c4db80030f86))) (q (q (w 0x217c5b84003813a 0xd94322861b0bb2 0xb7c4284017811a 0x22441b889116f2) (w 0x6843088619010a 0x82c36e822910be 0xcfc00b87cd0e7a 0x14e42b182e905d6)) (q (w 0x12642ba856d0502 0x2742c4800308ea 0xcb443f8af48007 0x2bc4351822909ca) (w 0x1f143f3809f0ffa 0x8c0018b010f0e 0x262a001c9b71426 0x15a00bc31d08f2)))) (q (q (q (w 0x1b74095810b0cf6 0x5c404680850e7a 0x11d412981f90132 0x7d442f8b030a02) (w 0x193419f80170452 0x17e42ec890916f2 0x214433686670c36 0x277a00bc41307e6)) (q (w 0x1a8c1148af509c6 0x27c3fe8b010c9a 0x5c3c387c50fce 0x4dc24180030046) (w 0x663358a9e8007 0x2c00a80050005 0xaac1ce820e8007 0x161bb88250f1e))) (q (q (w 0x127415580d508bd 0xce3e687810fa6 0x117a002c69b000a 0x200c3fe82ab121a) (w 0xd63c387c50fce 0x10f423680750cd9 0x1ccc3c287950f1e 0xe740f940538f12)) (q (w 0x10202bc7ef104a 0x6041de88370eba 0x120c2aa80230452 0x1d4c184825a80eb) (w 0x8c114803b06ca 0x1864469889108da 0x1fd4155845f0c22 0x15c03a87450fd2))))))) (q (q (q (q (q (q (w 0xcc3e1405380a6 0xc01a800500a6 0x1e02001c0150016 0x3c326400589b2) (w 0xce015800f80da 0x10dc036898d0bc5 0x2a4019802107b2 0x2a12019c12d0a5a)) (q (w 0xa8c316807b0932 0x170c26880230826 0x14b401584d300da 0x12440b6405386fa) (w 0x10dc21f84630df2 0x14c010805787b2 0x1a6c002803306ee 0x602029c52d0d72))) (q (q (w 0x170c01182a3038e 0x35c0c040758056 0x1fdc3e287e70ffa 0x170a03dc7870e92) (w 0x19b4572846d086e 0x8a425180990de6 0x1e243c2878f02e2 0xce01987ee810b)) (q (w 0x262c0108641082d 0x60404680750baa 0x1b203ac12d0046 0x15a00bc02b002e) (w 0x15e29686b900ea 0x23441b80a70df5 0x15c3a287c30082 0xcc11480170042)))) (q (q (q (w 0x8c03d8053010a 0x14b424185550d72 0x8c23c83c0802f 0x10643094033904a) (w 0x1f4c155845f00a7 0x1a6c002803306ee 0x7940bb802280af 0x176422f80870576)) (q (w 0x17bc336861b0bf2 0x10f405f862508da 0x15543ca87810f1e 0xc6a03ac4830016) (w 0x29743758815080a 0x36c07680ab12f2 0x120c2a9806b025a 0x238c1de406b87ae))) (q (q (w 0x1ac08b811480f7 0x1ec3e988150eba 0x2c2aa80750066 0x18ac02881d48067) (w 0x58412e814e80a3 0x5d41fc83dd0116 0x46c22180510c4a 0x234c448885108da)) (q (w 0x184430c861b106e 0x1fd43f782ab08be 0x1e143a287e90f86 0x155401a80570066) (w 0x5400180170906 0x15343c640038016 0x83c1ce85da802b 0x24400a834d0556))))) (q (q (q (q (w 0x258425083d8802f 0xce29681a30042 0xd644681e306bd 0x19b4282821d00e5) (w 0xfcc326829309be 0x8c1368171006a 0x1aec1b687330f12 0xa843ca878106f2)) (q (w 0xba01ac0330276 0xd94039815105e6 0x1e04399878902e2 0x22dc42280230bb2) (w 0x1984331861b11a6 0x1e3401a846d0cda 0xbe0198795087a 0xd644681e30ebd))) (q (q (w 0x150c12383e704fd 0x694544875f0ad6 0xdc0db80350c9a 0xa841b6890504da) (w 0x86447888f8806b 0x122417682c702ba 0x11b41b2898b0872 0x184433080f5006a)) (q (w 0x175441b85f50c82 0x4ec011808d0302 0x1f4c09685550aa2 0xcc3ae8815103e) (w 0xfcc50580d88067 0x210c14989e901b6 0x8c2e8866311fe 0xaac09683c10832)))) (q (q (q (w 0xcc4e08021087a 0x2c0018017005e 0xbe2a687ec802f 0x1f02019c0170006) (w 0x12dc13840378346 0x146282850709be 0x221c46882470211 0xa44028821d072e)) (q (w 0xdb41bc86c504da 0x258a02bc023011a 0x23404c88d10c8a 0x14427686c480d7) (w 0x15c035821d044e 0x1f0c3f487ed0542 0x1e1401b87f50556 0xde01b813b0046))) (q (q (w 0xda02bc0ef09a9 0x5c00580030066 0x1d341148040802f 0x60441b854d16ea) (w 0x176c00a85550046 0xbc00b800b0006 0x8a40b7402f8006 0x8c3c7878102e2)) (q (w 0x2092019c78d000a 0x5bc0204037801e 0x60c01b83770452 0x175441b83c10bea) (w 0xde2aa8181011a 0x1f4c155805314fd 0xdc3e68229001e 0x2d6a01bc02b0046)))))) (q (q (q (q (q (w 0x3a455040539382 0x14b4036802307e6 0x2ae41ec843700a6 0x2c01980370042) (w 0xbe01780170006 0x1f0c3f781350045 0x5c01787ed0d36 0x13b402840178006)) (q (w 0xaac53f8321043a 0x8415081a31006 0x1abc41b85510c22 0x1e1c00583410046) (w 0x27c3e280030ff6 0x1abc011402f802e 0x3c40180070162 0x15342a880210056))) (q (q (w 0x1e1c005802f0ffa 0x1f143fb80030ff6 0x58a001c0170fce 0xbac21b88f30192) (w 0x241c1b2846d065a 0xdb403986450cda 0x2204549821d0d76 0x1ccc3c48ac9012a)) (q (w 0x1612003c0230956 0x193200bc185081e 0x10cc17f802f866a 0x227a019c0170862) (w 0x11ac15e83f31406 0x227a01bc7950eb6 0xdc22586f3075e 0x4640a888370cc2)))) (q (q (q (w 0x2c255841f0066 0x2c00381370f2a 0xde0378382800f 0x1e040118171000e) (w 0x2b5c46540078016 0x1a240f5885109f6 0x1b5c03982bf0cda 0x41c0b8808f0452)) (q (w 0x1ccc3c485770046 0x14e002878f0f02 0xcb41f98a0306c1 0x19b41b3885108da) (w 0x8c11480730c8a 0x1ae3c787330f12 0x1e5403581710045 0x143c0800b00a6))) (q (q (w 0x1609b8003000e 0x143c082850149 0x1600180070f1e 0x214417583f31579) (w 0x1e322866d06ca 0x1c30d85f90361 0x2b24440821d06da 0x12ac011808d09ba)) (q (w 0xdb4004802480a7 0x2340a885d9000e 0x12ac01981190046 0x2c001813700a6) (w 0xd3c50380d2804b 0x193401186471662 0x14e04983f3081e 0x12ac01983af12bd))))) (q (q (q (q (w 0x14c3e9802916ae 0x2c0018025026e 0xcec4794025800a 0x284c33e8b1100a7) (w 0x114a035c0491406 0x1b6326856509c6 0x284c0c78053142d 0x191c0368a03118e)) (q (w 0x191a029c4b10966 0x1ac13982750316 0xd8a037c9b70aea 0x191c271833500f2) (w 0xddc037840f0c9a 0x1be549836d06f6 0x29f44b482291015 0x54406d811911c2))) (q (q (w 0x186c2fc85d90df6 0x1bc16c80070732 0xc011808d000a 0x192c0e040078016) (w 0xd4c03584a70026 0x14c3238a13132e 0x1c25884b300da 0x2c0018023011a)) (q (w 0x195405e4007804a 0x2d640914013886e 0x15ac050406b9562 0x280c0a885d1114e) (w 0x10c051830b0232 0x12c4009806b008a 0xe7424188db0556 0x27dc2194013891a)))) (q (q (q (w 0x28fc0cc833b1256 0x1a22009c0490026 0x1d4c27d88150132 0x8c022c08d0452) (w 0x2c24c801306ee 0x20dc293811c8027 0x36c13b86fb0ae6 0x103c17b8a7d092a)) (q (w 0x2b64037c4370caa 0x11ec04686e500d6 0x2024412867d0046 0xebc1bb83730092) (w 0x5e4181806e80e7 0x234372806b15b2 0x19f419d802308f6 0xebc0248809104a))) (q (q (w 0x18d40b040498016 0xc1c1a183330772 0xd941b3885108da 0x664322866d008e) (w 0x70423a83a70132 0x8c0468229008a 0x4c1d780730092 0x94002800b083e)) (q (w 0x1e09b8003000e 0x191c1a98a1315cd 0x12c4259805300da 0x138c04d88328027) (w 0x23cc0d38ae715ae 0x116549833b0866 0xbe463802f1325 0xcec022849b094d))))))))) (q (q (q (q (q (q (q (w 0xebc549802f0e7e 0x103c58d40458026 0x4e00980450c8e 0x1162bf850f14c1) (w 0x2aba023c4370caa 0x7d2021c1190086 0x15fc011825b0702 0x90c072831105be)) (q (w 0xa74027801f0a1e 0x10c0a8829f029e 0x12642588a67008e 0x20dc1eb873d0f8e) (w 0x184c45b86110c02 0xaac22f86171212 0x15ca00fc0130fa6 0x29f4293849504ee))) (q (q (w 0x11c2bf840f05ee 0x10e00987d3086e 0x66456c8b570089 0x7c1d78043005e) (w 0x18443098601116e 0x4c3e982ab08be 0x9400381370f9a 0x1600280030016)) (q (w 0x2944174839f0745 0xcc40cc81b50776 0xcd419d815b007e 0x126c15a85c7094e) (w 0x2c0028007850a 0x7f405740058006 0x4e0cd893116c6 0x1d34381890300b1)))) (q (q (q (w 0x11cc009401f900a 0xfe1cc89a6804b 0x7e00f844b0e05 0xba2021c40f0a21) (w 0x11cc021803f0cba 0xc00280250016 0x2014030881e804b 0x1401285ce807f)) (q (w 0x4a41a18332804b 0x54455b863b15b6 0x20dc469803b0cda 0x23411480410132) (w 0x2dd4402874d0046 0x107c00585550a9a 0xc0028025002a 0x14200ac0050bb6))) (q (q (w 0xdb41bc86bb0196 0x150c0e082d90f1e 0x2343c68339074a 0x14b40268210804b) (w 0xbac2c6403b874a 0x36c07880f307fe 0x10d42df8973065a 0x1cc401a4043874a)) (q (w 0xd601d836d00a2 0xbac2f6832d15f5 0x11616483f108aa 0x20c09880a30616) (w 0x20dc3208611006a 0x10c08c81510baa 0x15c15081c105b2 0xd6012808d074a))))) (q (q (q (q (w 0x141c13682350cbd 0x114432a84b7008f 0xfa024c36d0aa2 0x77c0df829d09d2) (w 0x52444388a70cc2 0xf842e8883702aa 0xcb408c86a902a2 0x150c024842d0862)) (q (w 0x1b241b7874d100a 0x154404683db06f2 0x188428340498556 0x10dc32a84b7152a) (w 0x11c26185c6809f 0xcd417484b7152a 0xdb408c804f0866 0x2341ed83790d92))) (q (q (w 0x88c27440478aa2 0xb3c166803f03be 0x1844330829d053e 0x5442e88837114e) (w 0x7c024839f008e 0x2a8401c8b5b0556 0x20143a6837706de 0x94046855107b6)) (q (w 0x2c01180350042 0x7e0018015000a 0x16fc07880110e7d 0x142012c03b00ae) (w 0x18441678035843a 0x115430f4039906e 0x36c4fc80310ee6 0x1b042768039029e)))) (q (q (q (w 0xaac0128119061e 0x1e0401d80230fa6 0x7ba012c3a50542 0xc61d2852d009a) (w 0x16fc07886070e7d 0x54201cc119155e 0xaac3e68039020a 0xe201fc7810fa6)) (q (w 0x15a4040403980ae 0xfb41f585211296 0xa7406d823f13f2 0x18442d48601029e) (w 0xe40118b0311fe 0xc43e982ab007e 0xe9402b80250f9a 0x1f2c19c87810016))) (q (q (w 0xc0028015003e 0xbc56c8196800b 0x1b1c0258457019e 0x25426e83af043a) (w 0x2c0425580131592 0x57a009c00b0046 0x2411584ff15ae 0x19c19d892b034e)) (q (w 0xbc08c874b0642 0x5c2558033075e 0x4c40182ab0046 0x143c3800b0006) (w 0xe9c56c874a8013 0x47c08886ff00be 0xcfc41640138232 0x1694090864d0cf6)))))) (q (q (q (q (q (w 0xa0414182870aea 0x4c24981a103be 0x120c3a48555075e 0x8a404c86890aee) (w 0xe52009c0230fee 0x14c27b899709a2 0x1a2400984990962 0x8c3fb82290132)) (q (w 0x8c0838b010dc2 0x70c37f40138ffa 0x54459d80db0232 0x20dc0118b010df6) (w 0x200c155845f0c22 0x2c00487fd0026 0x143e287870006 0x260028341026e))) (q (q (w 0x29fa009c03b0671 0x20dc2768611006a 0x10c08c81510642 0x2c043e280570542) (w 0x8c00988030556 0xc00480070ff6 0xce400287870016 0xc00480070ff6)) (q (w 0x2c0a009c0050016 0x8c580804310ee 0x15c01888030556 0x1ff400387c50f0e) (w 0x1c3fd80130672 0xc00580050012 0x1625580948007 0x13942b8813f100d)))) (q (q (q (w 0x9a40ce839907aa 0x191c17483950a72 0x265c3268997125a 0xdd45c7818e8013) (w 0xae41f689c307a2 0x12c417440138732 0x279a009c0130a6e 0xdc01340158a5e)) (q (w 0x9140c98248803f 0x9e006828c804b 0xae00780310055 0xc63be80030e25) (w 0xc2009c64d0025 0x153c0134031819a 0x22443118540806b 0x2c0c1a2861909a2))) (q (q (w 0x10dc26887d8806f 0xdc15185c30b66 0x1c5438f87270e32 0xe601d81a2806f) (w 0xee0c78189151d 0xd5201fc00b161d 0x26dc34040478016 0x132c4b481e70c9a)) (q (w 0x2a4c39c833b034e 0xe9c0048053075e 0x15343d283e300fe 0x126005879905b2) (w 0x284c2c4801902c5 0xcb41f987a5136e 0x1a8c4c5854d07c6 0x1e6402482f50c62))))) (q (q (q (q (w 0x1af2024c00b0f3e 0x40401e817f005a 0x18c02e82dd0846 0x131c2658013034e) (w 0x66419d810700fe 0x47c11086f48027 0x280c1f9898b0232 0xf8c3d283a70026)) (q (w 0x7cc3ce82d90a9a 0x2aec00580490f5a 0x1c543cc879f099a 0x18e2009c0230062) (w 0x115c017802d95b2 0x254403882c4807b 0x134401785910c72 0xaa43888345086e))) (q (q (w 0x2a9401e86ed02fe 0xebc549846700fa 0x1c9438d800900a6 0x1c7c38c83770a9a) (w 0x2600180310452 0x19ac1f98a9f1531 0x126425884b30ca6 0x164430d8068807b)) (q (w 0x1664271845b0cda 0x2afa024c3f30c9a 0x1244db85890032 0x8a41bb803d1526) (w 0x6414d86ec8033 0x213c46980090e3a 0x1c6c3928041020e 0x1cac114870d0a9a)))) (q (q (q (w 0x1c7c38c8377016a 0x4c00180310e4e 0xb437640098046 0x2b6c21b844b005e) (w 0x1c7424c8891075e 0xef43a987250c32 0x1cb42a6871b14fe 0x8a405a872b0012)) (q (w 0x1c64393871f06ee 0x8c01880130006 0x1fc00384968013 0x702007c02b001e) (w 0x1eb40f9879d074a 0x2c1ed8021001e 0x1e643cf84cd1576 0x8c3be87a70e2a))) (q (q (w 0x2244059400f8012 0x29fc1de86190e3a 0xfc01b872d1556 0x1c7c19e83770452) (w 0xc38987190e4e 0x260118009001e 0x3e3be80c50e29 0x2c004800d117d)) (q (w 0x362a8832a8017 0x22009c009004e 0xd40044019898a 0x125c0f380b88057) (w 0x2a5c24d82030d02 0x55c00382850002 0x2dc00a82e900ee 0x98441d82970056))))))) (q (q (q (q (q (w 0x64004800b0026 0x1e14b80e08003 0x154401080ed01c1 0x400187a5052e) (w 0xc340224009808e 0x2e1d281310e72 0x190400580110265 0x10c08c81510baa)) (q (w 0x15c1508abb0f32 0x43d2854d0072 0x2e02380230006 0xdbc1b984010435) (w 0x22dc330846b0562 0x20dc21e81f3114e 0x3c17a879d0ba2 0x153401c87ad0016))) (q (q (w 0x1df42aa800109e6 0x2aec3cf87990f42 0xc3d280090db2 0x1e9419c80470046) (w 0x2a8c00340098006 0x11543b940078da6 0x3c416485bf13ae 0x401c80110c72)) (q (w 0xe9402b80470542 0x2e00487250a9a 0x1014200836f0049 0x16c06189bd029a) (w 0x135c122400f8556 0x127c1d884050802 0x46155821f12ca 0x1adc10e84d105a5)))) (q (q (q (w 0x22dc5438a7f0b02 0x49c33686630c36 0x3c14382830022 0xaac390870d09e6) (w 0x1cb4005871d097a 0x1c7c2a680390542 0x1c6438a87130aaa 0x2401180070e4a)) (q (w 0x245558001008e 0x262078b54800f 0x1f8c02a80df08d1 0x874004801b13c6) (w 0x1425588811592 0x8c55d83e30002 0xea002c047000e 0x1e740178033034e))) (q (q (w 0xebc32c836d03e6 0x5c3d684ab00fe 0x2aec002800107c6 0x1c01180310f3e) (w 0x400f8003008e 0x2001c007008e 0x2b6401d4005803a 0x1bb425583af005e)) (q (w 0x1c7c014844b07f6 0x1438d80170e5a 0x1c4c02380070002 0xc19e80030e2a) (w 0x1601a8003800e 0x6cc03280c704a1 0x1441d8261001a 0x40ab8047098a))))) (w 0x3004e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h59 h79 h91 h95 h97 h103 h112 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have good : Claims4 f s2387203 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4139 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1108 82),Z2236,Z3589⟩,⟨Z309,Z1394,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨Z587,(R (R Z1795 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z3953⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2028,(R (R Z3201 u61 61) u64 64),(R (R Z4053 u93 93) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4162,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1186,Z2285,Z3633⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),Z2664,Z3866⟩,⟨Z622,(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u82 Z910 82),Z2097,Z3325,(R Z4071 u96 96)⟩⟩,⟨⟨Z184,Z1242,Z2339,Z3684⟩,⟨(R u65 Z447 65),Z1545,Z2699,(R Z3906 u103 103)⟩,⟨Z718,(R u34 Z1906 34),Z3015,Z3995⟩,⟨(R u18 Z982 18),(R u34 Z2137 34),Z3432,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R Z2381 u112 112),Z3758⟩,⟨Z519,(R u98 Z1737 98),(R u117 Z2783 117),(R Z3931 u112 112)⟩,⟨Z783,(R u98 Z1950 98),Z3091,(R (R Z4018 u87 87) u93 93)⟩,⟨Z1037,(R u59 Z2190 59),Z3493,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2247,Z3596⟩,⟨Z317,Z1412,(R u59 Z2614 59),Z3832⟩,⟨Z593,(R u34 Z1802 34),(R Z2911 u128 128),Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3223,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z406,Z1503,Z2671,Z3875⟩,⟨Z632,(R u98 Z1841 98),Z2978,(R Z3978 u79 79)⟩,⟨Z917,Z2106,Z3337,(R Z4076 u96 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u91 Z1277 91),Z2344,Z3706⟩,⟨Z455,Z1617,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3912⟩,⟨Z722,(R u34 Z1918 34),(R u63 (R u59 Z3023 59) 63),(R Z3999 u112 112)⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3452,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2456 u47 47) u64 64),Z3762⟩,⟨(R u91 Z546 91),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793,Z3938⟩,⟨Z787,(R (R Z1983 u47 47) u55 55),Z3113,(R Z4023 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2205,Z3500,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,Z2258,Z3614⟩,⟨Z353,(R u91 Z1424 91),(R (R Z2641 u119 119) u123 123),Z3850⟩,⟨Z613,(R u34 Z1812 34),Z2922,(R (R Z3963 u79 79) u87 87)⟩,⟨(R u18 Z887 18),Z2065,(R (R Z3227 u125 125) u128 128),(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R (R Z2325 u111 111) u125 125),Z3652⟩,⟨(R u1 Z420 1),Z1509,Z2681,Z3881⟩,⟨Z653,Z1867,Z2995,(R Z3982 u87 87)⟩,⟨(R u91 Z952 91),(R Z2114 u97 97),Z3372,Z4081⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),Z2362,Z3729⟩,⟨(R Z484 u2 2),(R (R Z1631 u31 31) u64 64),Z2753,Z3917⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),(R u63 (R u59 Z3035 59) 63),Z4009⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3462,(R Z4112 u103 103)⟩⟩,⟨⟨Z276,(R u91 Z1370 91),(R u117 Z2525 117),Z3794⟩,⟨(R u91 Z558 91),Z1764,Z2805,(R Z3943 u87 87)⟩,⟨Z792,Z2014,(R (R Z3120 u123 123) u128 128),(R Z4027 u87 87)⟩,⟨(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),Z3521,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4154,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2270 u112 112),Z3618⟩,⟨Z395,Z1455,Z2647,Z3856⟩,⟨Z618,(R u98 Z1826 98),Z2948,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z902 82),Z2091,Z3318,(R (R Z4067 u96 96) u103 103)⟩⟩,⟨⟨Z150,(R (R Z1230 u87 87) u96 96),Z2330,Z3668⟩,⟨(R u65 Z437 65),Z1514,Z2691,(R Z3900 u87 87)⟩,⟨(R (R Z670 u79 79) u93 93),(R u117 Z1888 117),Z3003,(R Z3988 u96 96)⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3417,Z4095⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1305 18),Z2374,Z3739⟩,⟨(R Z509 u66 66),(R u34 Z1719 34),(R Z2776 u53 53),(R Z3925 u96 96)⟩,⟨Z779,(R u98 Z1943 98),(R u59 Z3075 59),Z4013⟩,⟨(R u82 Z1012 82),(R u59 Z2173 59),Z3467,Z4116⟩⟩,⟨⟨Z289,(R u95 (R u91 Z1379 91) 95),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨Z574,Z1781,(R (R Z2883 u55 55) u64 64),(R Z3949 u103 103)⟩,⟨Z796,Z2020,Z3197,(R Z4032 u87 87)⟩,⟨(R u18 Z1094 18),Z2228,Z3543,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4140 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1109 82),Z2240,Z3591⟩,⟨Z310,Z1406,Z2594,Z3829⟩,⟨Z588,Z1799,(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,Z3220,(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1187,Z2294,Z3635⟩,⟨Z403,Z1500,Z2665,Z3868⟩,⟨Z628,(R u98 Z1837 98),(R Z2962 u123 123),(R Z3974 u79 79)⟩,⟨(R u82 Z912 82),Z2100,Z3327,(R Z4072 u96 96)⟩⟩,⟨⟨Z185,Z1254,Z2341,Z3686⟩,⟨(R u65 Z449 65),Z1546,(R u117 Z2732 117),Z3907⟩,⟨Z719,(R u34 Z1910 34),Z3016,Z3996⟩,⟨(R u18 Z984 18),(R u98 Z2145 98),Z3434,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2446,Z3759⟩,⟨(R Z536 u27 27),(R u98 Z1739 98),(R u117 Z2787 117),Z3934⟩,⟨Z784,Z1955,(R Z3097 u64 64),(R (R Z4019 u87 87) u96 96)⟩,⟨(R Z1046 u53 53),(R Z2192 u47 47),Z3495,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),Z2252,Z3602⟩,⟨Z318,Z1413,Z2623,Z3847⟩,⟨Z598,(R u34 Z1803 34),Z2912,Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2058 u103 103) u112 112),(R (R Z3224 u125 125) u128 128),(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1192,(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨(R u1 Z408 1),Z1504,Z2678,Z3877⟩,⟨Z633,Z1850,Z2989,(R Z3979 u79 79)⟩,⟨Z924,Z2109,Z3339,(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1286 u93 93),Z2345,Z3719⟩,⟨Z471,(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3914⟩,⟨Z723,(R u34 Z1922 34),(R u63 (R u59 Z3024 59) 63),(R Z4000 u112 112)⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3456,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z547,Z1746,Z2794,Z3939⟩,⟨Z789,(R (R Z1984 u47 47) u55 55),Z3117,(R Z4024 u87 87)⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),Z3506,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1132,Z2259,Z3615⟩,⟨Z361,(R u91 Z1428 91),(R (R Z2642 u119 119) u123 123),Z3852⟩,⟨Z614,(R u34 Z1813 34),(R u59 Z2928 59),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u18 Z894 18),Z2070,(R Z3228 u125 125),(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R (R Z2326 u111 111) u125 125),Z3654⟩,⟨(R u1 Z421 1),Z1510,Z2682,Z3895⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1877 u53 53),Z2997,(R Z3985 u93 93)⟩,⟨Z953,(R Z2115 u97 97),Z3395,Z4083⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),Z2363,Z3733⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),Z2767,(R Z3919 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),(R u59 (R Z3042 u27 27) 59),Z4010⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3463,(R Z4113 u103 103)⟩⟩,⟨⟨Z277,(R u95 (R u91 Z1372 91) 95),(R Z2538 u97 97),Z3799⟩,⟨(R Z560 u79 79),Z1765,Z2859,(R Z3945 u93 93)⟩,⟨Z793,Z2016,(R Z3121 u123 123),(R Z4028 u87 87)⟩,⟨(R u18 Z1087 18),Z2223,Z3536,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2271 u112 112),Z3619⟩,⟨Z399,(R (R Z1469 u31 31) u61 61),Z2652,Z3857⟩,⟨Z619,(R u98 Z1827 98),Z2958,(R Z3970 u79 79)⟩,⟨(R u82 Z903 82),Z2093,Z3319,(R Z4068 u96 96)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1232 u87 87) u96 96),Z2331,Z3670⟩,⟨(R u65 Z441 65),Z1515,Z2693,(R Z3902 u93 93)⟩,⟨Z694,(R u117 Z1898 117),Z3004,Z3991⟩,⟨(R u18 Z973 18),(R u34 Z2131 34),Z3422,Z4097⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1306 18),Z2375,Z3741⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),(R Z2778 u53 53),Z3926⟩,⟨Z780,(R u98 Z1944 98),(R u59 Z3079 59),Z4014⟩,⟨Z1021,(R u59 Z2178 59),Z3488,Z4117⟩⟩,⟨⟨Z293,(R u91 Z1381 91),(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨Z575,Z1782,(R (R Z2884 u55 55) u64 64),Z3950⟩,⟨Z797,Z2021,(R (R Z3198 u61 61) u64 64),(R Z4033 u87 87)⟩,⟨(R u18 Z1095 18),Z2229,Z3553,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1113 82),Z2241,Z3594⟩,⟨Z314,Z1407,(R u59 Z2602 59),Z3830⟩,⟨Z590,(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨(R u18 (R u1 Z836 1) 18),Z2034,Z3221,(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z404,Z1501,Z2666,Z3873⟩,⟨Z630,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨(R u82 Z914 82),Z2102,Z3328,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u27 27),Z2342,Z3688⟩,⟨(R u65 Z450 65),(R (R Z1547 u93 93) u96 96),(R u117 Z2736 117),Z3908⟩,⟨Z720,(R u34 Z1916 34),Z3017,Z3997⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3439,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2448,Z3760⟩,⟨(R u91 Z541 91),(R u98 Z1740 98),(R u117 Z2788 117),Z3936⟩,⟨Z785,(R (R Z1979 u47 47) u55 55),Z3111,(R Z4020 u87 87)⟩,⟨(R Z1048 u53 53),Z2198,Z3496,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),Z2253,Z3604⟩,⟨Z320,(R Z1418 u27 27),Z2624,Z3848⟩,⟨Z600,(R u34 Z1810 34),(R u59 Z2915 59),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2059 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z125 65),Z1197,(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨(R u1 Z415 1),Z1506,Z2679,Z3878⟩,⟨Z634,Z1852,Z2992,(R Z3980 u79 79)⟩,⟨Z936,(R Z2111 u97 97),Z3341,(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1288,Z2354,Z3725⟩,⟨Z472,(R (R Z1629 u31 31) u64 64),(R (R u117 Z2751 117) u125 125),Z3915⟩,⟨Z726,(R u34 Z1924 34),(R u63 (R u59 Z3029 59) 63),Z4005⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3458,(R Z4110 u103 103)⟩⟩,⟨⟨(R Z272 u2 2),(R u95 (R u91 Z1368 91) 95),(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨(R u91 Z548 91),Z1752,Z2795,(R Z3940 u79 79)⟩,⟨Z790,Z2011,(R (R Z3118 u123 123) u128 128),(R (R Z4025 u87 87) u112 112)⟩,⟨(R u18 Z1077 18),(R (R Z2219 u111 111) u123 123),Z3517,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),Z2265,Z3616⟩,⟨Z377,(R u91 Z1429 91),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z616,(R u34 Z1814 34),Z2946,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2083,(R Z3229 u128 128),(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨(R u1 Z423 1),Z1512,Z2683,Z3896⟩,⟨(R (R Z667 u79 79) u93 93),(R u117 Z1886 117),Z2998,(R Z3986 u93 93)⟩,⟨(R u91 Z963 91),Z2117,Z3397,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1302 18),Z2364,Z3735⟩,⟨Z497,(R u34 (R u1 Z1666 1) 34),Z2768,(R Z3922 u87 87)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1938 98),Z3071,Z4011⟩,⟨(R u82 Z1010 82),Z2166,Z3464,Z4114⟩⟩,⟨⟨Z287,(R u95 (R u91 Z1373 91) 95),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z565,Z1770,(R (R Z2880 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨Z794,Z2017,(R (R Z3122 u123 123) u128 128),(R Z4030 u87 87)⟩,⟨(R u18 Z1088 18),Z2224,Z3540,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R Z2275 u112 112),Z3620⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),Z2653,Z3860⟩,⟨Z620,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),(R Z3971 u79 79)⟩,⟨(R u82 Z906 82),Z2094,Z3321,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1233 u87 87) u96 96),Z2332,Z3680⟩,⟨(R u65 Z443 65),Z1516,Z2696,(R Z3903 u96 96)⟩,⟨Z695,(R (R Z1900 u97 97) u103 103),Z3007,(R Z3993 u103 103)⟩,⟨(R u18 Z974 18),(R u34 Z2132 34),Z3424,Z4099⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),(R Z2376 u112 112),Z3745⟩,⟨Z513,(R u98 Z1735 98),(R u117 Z2781 117),(R Z3928 u103 103)⟩,⟨Z781,(R u98 Z1948 98),(R u59 Z3080 59),Z4015⟩,⟨Z1023,(R u59 Z2180 59),Z3489,Z4118⟩⟩,⟨⟨Z300,(R u95 (R u91 Z1384 91) 95),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨Z579,Z1792,Z2897,Z3951⟩,⟨Z814,Z2025,(R (R Z3199 u61 61) u64 64),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 Z1103 82),Z2230,Z3561,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4142,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1114 82),Z2242,Z3595⟩,⟨Z315,Z1411,(R u59 Z2603 59),Z3831⟩,⟨Z591,(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨(R u18 (R u1 Z838 1) 18),Z2053,Z3222,(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z405,Z1502,Z2670,Z3874⟩,⟨Z631,(R u98 Z1839 98),Z2965,(R Z3977 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2103,Z3335,(R Z4075 u96 96)⟩⟩,⟨⟨Z194,(R u91 Z1265 91),Z2343,Z3690⟩,⟨(R u65 Z452 65),(R (R Z1548 u93 93) u96 96),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3909 u112 112)⟩,⟨Z721,(R u34 Z1917 34),(R u63 (R u59 Z3019 59) 63),Z3998⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3451,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2453,Z3761⟩,⟨Z542,(R u98 Z1742 98),(R u117 Z2789 117),Z3937⟩,⟨Z786,(R (R Z1982 u47 47) u55 55),Z3112,(R (R Z4022 u87 87) u103 103)⟩,⟨(R u117 Z1059 117),Z2200,Z3498,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1121 82),Z2257,Z3613⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u91 Z1423 91),Z2630,Z3849⟩,⟨Z612,(R u34 Z1811 34),(R u59 Z2916 59),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,(R (R Z3226 u125 125) u128 128),(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R Z2324 u111 111),Z3651⟩,⟨(R u1 Z417 1),Z1507,Z2680,Z3879⟩,⟨Z651,Z1854,Z2994,(R Z3981 u87 87)⟩,⟨(R Z941 u27 27),(R Z2112 u97 97),Z3351,(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),Z2361,Z3726⟩,⟨(R Z483 u2 2),(R (R Z1630 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3916⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),(R u63 (R u59 Z3030 59) 63),Z4006⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3460,(R Z4111 u103 103)⟩⟩,⟨⟨Z275,(R u91 Z1369 91),(R (R Z2460 u47 47) u64 64),Z3793⟩,⟨(R u91 Z554 91),Z1753,Z2799,Z3941⟩,⟨Z791,Z2013,(R (R Z3119 u123 123) u128 128),(R Z4026 u87 87)⟩,⟨(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z3519,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4152,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1153 u31 31) u55 55),Z2269,Z3617⟩,⟨Z378,(R u91 Z1430 91),(R (R Z2646 u119 119) u123 123),Z3855⟩,⟨Z617,Z1824,Z2947,(R Z3967 u79 79)⟩,⟨(R u82 Z901 82),Z2088,Z3317,(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1229 u87 87) u96 96),Z2329,Z3663⟩,⟨(R u1 Z426 1),Z1513,Z2690,(R Z3897 u79 79)⟩,⟨(R (R Z668 u79 79) u93 93),Z1887,Z3001,(R Z3987 u96 96)⟩,⟨(R Z966 u87 87),(R u34 Z2125 34),Z3399,Z4091⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1303 18),Z2365,Z3738⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z2773,(R Z3924 u93 93)⟩,⟨Z777,(R u98 Z1942 98),(R u59 Z3074 59),Z4012⟩,⟨(R u82 Z1011 82),Z2170,Z3465,(R Z4115 u112 112)⟩⟩,⟨⟨Z288,(R u91 Z1375 91),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨Z573,Z1780,(R (R Z2881 u55 55) u64 64),Z3947⟩,⟨Z795,Z2019,Z3177,(R Z4031 u87 87)⟩,⟨(R u18 Z1089 18),Z2227,Z3542,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1184,Z2276,Z3632⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),Z2654,Z3861⟩,⟨Z621,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z907 82),Z2096,Z3323,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z172,Z1235,Z2333,Z3682⟩,⟨(R u65 Z446 65),Z1525,Z2697,Z3904⟩,⟨Z703,Z1905,Z3013,(R Z3994 u103 103)⟩,⟨(R u18 Z981 18),(R u34 Z2135 34),Z3427,Z4101⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R Z2377 u112 112),Z3756⟩,⟨Z517,(R u98 Z1736 98),(R u117 Z2782 117),Z3930⟩,⟨Z782,(R u98 Z1949 98),(R u59 Z3081 59),Z4016⟩,⟨Z1025,(R u59 Z2186 59),Z3491,Z4120⟩⟩,⟨⟨Z308,(R (R u91 Z1391 91) u123 123),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨Z581,(R (R Z1794 u97 97) u103 103),Z2901,(R Z3952 u112 112)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z2026,(R (R Z3200 u61 61) u64 64),(R Z4051 u93 93)⟩,⟨(R u82 Z1107 82),Z2235,Z3582,(R Z4138 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
