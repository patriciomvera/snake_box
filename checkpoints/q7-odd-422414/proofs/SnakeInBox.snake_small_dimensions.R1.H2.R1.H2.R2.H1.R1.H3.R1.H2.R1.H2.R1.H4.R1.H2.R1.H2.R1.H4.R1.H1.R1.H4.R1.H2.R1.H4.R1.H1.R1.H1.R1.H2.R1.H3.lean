import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2536414 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 1540278906820018198) (lf 3350935)) (node (lf 114910844559501) (lf 106115288719529) (lf 121510733389981) (lf 3359091)) (node (lf 50031738707979) (lf 178126521466952) (lf 1117024664621220008) (lf 2064508)) (node (lf 100617059377319) (lf 114912858267791) (lf 16443662547) (lf 100617059377319))) (node (node (lf 13356032135) (lf 132503030800529) (lf 119311441764505) (lf 3326251)) (node (lf 14161207443) (lf 103916399648939) (lf 1585320401323098144) (lf 3416479)) (node (lf 51131384569877) (lf 127007486173319) (lf 13429734148749316948012) (lf 133053390143546)) (node (lf 15637749927) (lf 114912858284177) (lf 139104933028053) (lf 15637749927))) (node (node (lf 9597722763) (lf 1482805) (lf 1794139) (lf 3506497)) (node (lf 10256632912558071889926) (lf 106115557187741) (lf 15705358563) (lf 113259898847256)) (node (lf 18143888220177) (lf 15638012041) (lf 925775) (lf 133054732320846)) (node (lf 129204361715851) (lf 63228026216531) (lf 1892535) (lf 129204361715851))) (node (node (lf 918828892453707914) (lf 12416639155) (lf 53332555817045) (lf 3440987)) (node (lf 101715094462613) (lf 9298010295745849426076) (lf 15504007335) (lf 133051376877596)) (node (lf 106113677861009) (lf 5436448843) (lf 132507057856721) (lf 136354475212896)) (node (lf 15906250925) (lf 6241853525) (lf 1711436585663037500) (lf 15906250925)))) (node (node (node (lf 9799024774) (lf 132503030849709) (lf 14430134423) (lf 3383707)) (node (lf 7674638256168252850316) (lf 136901614280857) (lf 139103322218701) (lf 3539315)) (node (lf 120407060603019) (lf 14228750536) (lf 7181262891) (lf 131953073193006)) (node (lf 100617059360903) (lf 114363102478478) (lf 16309313715) (lf 100617059360903))) (node (node (lf 110511187370119) (lf 8855301943827363070096) (lf 119311441666201) (lf 3424567)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 123709890961569) (lf 85771570872336)) (node (lf 103914386186389) (lf 1646665) (lf 139104127639757) (lf 119859653066816)) (node (lf 15637881001) (lf 132506252353741) (lf 1135043461982863540) (lf 15637881001))) (node (node (lf 11476787339) (lf 12148170901) (lf 1558295504352788506) (lf 3293509)) (node (lf 118207768879239) (lf 103916399599773) (lf 57731273482279) (lf 126454038577176)) (node (lf 53328528777233) (lf 120410416455883) (lf 876591) (lf 123159664394326)) (node (lf 1053937981860438154) (lf 120410819158163) (lf 1693419988130267224) (lf 1053937981860438154))) (node (node (lf 113809185431687) (lf 35737953558581) (lf 68725718605853) (lf 3375457)) (node (lf 7969714099905612644488) (lf 1441187618913386528) (lf 1908841) (lf 1490998)) (node (lf 864779649611399312) (lf 15906480331) (lf 132506990739664) (lf 133056342933606)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 139104664395965) (lf 8707709976289488486540)))) (node (node (node (lf 9597689991) (lf 106114751783057) (lf 53332287348809) (lf 3391773)) (node (lf 1812127763) (lf 136901614182553) (lf 139103053652125) (lf 3408249)) (node (lf 837755303000948874) (lf 118211393167559) (lf 129207851638955) (lf 128655075131446)) (node (lf 1035927981531660455) (lf 62128917192783) (lf 2007157) (lf 1035927981531660455))) (node (node (lf 110512261243017) (lf 102816619602099) (lf 136904298930377) (lf 3391803)) (node (lf 99516339658901) (lf 35738222026797) (lf 123709823844512) (lf 123154966773776)) (node (lf 121508719730837) (lf 14564270279) (lf 139104127393965) (lf 133053792796736)) (node (lf 10994736874783114616842) (lf 123709085524113) (lf 2040051) (lf 10994736874783114616842))) (node (node (lf 13624500363) (lf 16443187381) (lf 120410684874907) (lf 3342667)) (node (lf 963870386017198226) (lf 139101174472885) (lf 6912794663) (lf 1277980)) (node (lf 53330676293657) (lf 120410282221707) (lf 1974385) (lf 123159932829786)) (node (lf 3020251149) (lf 1089990970954121427) (lf 16712114409) (lf 3020251149))) (node (node (lf 783705509597364358) (lf 66524816023607) (lf 68725987057693) (lf 3514795)) (node (lf 7969822190145161560200) (lf 106115557105825) (lf 136905372803303) (lf 1753174)) (node (lf 1417385) (lf 14027432077) (lf 1085497268139327664) (lf 133056611369066)) (node (lf 97318524510375) (lf 16443482325) (lf 139104597278908) (lf 97318524510375)))) (node (node (node (lf 11208351879) (lf 132504104607917) (lf 66526426882073) (lf 3326245)) (node (lf 12013707411) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3187075)) (node (lf 981886983751221386) (lf 118210990497927) (lf 129758144315562) (lf 119859250413626)) (node (lf 7046766601) (lf 132505178595533) (lf 139104933028083) (lf 7046766601))) (node (node (lf 900812294652502150) (lf 133603213631667) (lf 9150593986187843240136) (lf 3350935)) (node (lf 954862087519248530) (lf 68723839311901) (lf 1859683) (lf 1245208)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 1135037413930401964) (lf 123159127523406)) (node (lf 102815948431499) (lf 8265082710607389065360) (lf 1990887) (lf 102815948431499))) (node (node (lf 95118293049483) (lf 1499191) (lf 120960977551514) (lf 3490135)) (node (lf 48932092911641) (lf 139100905971869) (lf 15638257863) (lf 119857237147676)) (node (lf 123705863938201) (lf 129207314768011) (lf 7584161873) (lf 136354072559706)) (node (lf 11611234445) (lf 1089990970954113170) (lf 136905641238745) (lf 11611234445))) (node (node (lf 114908697059469) (lf 66524816023593) (lf 123709890977949) (lf 3309929)) (node (lf 32437539397643) (lf 106115489988768) (lf 136905372803241) (lf 1917034)) (node (lf 1368103) (lf 5436465223) (lf 1666395641519816754) (lf 1368103)) (node (lf 96768768688294) (lf 48934106587159) (lf 3187075) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 35737416605713) (lf 14564384967) (lf 3449251)) (node (lf 114910844690577) (lf 101717107875993) (lf 139103053766813) (lf 3391859)) (node (lf 102814874558611) (lf 1679561) (lf 1925227) (lf 105564793733166)) (node (lf 96218610196615) (lf 113813078204559) (lf 16443662515) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 123709622509769) (lf 3162419)) (node (lf 12013756563) (lf 103916399583387) (lf 1585320401323032608) (lf 3441021)) (node (lf 85837127663781805736280076) (lf 963883583378350214) (lf 139104396091627) (lf 138550948364346)) (node (lf 12416589993) (lf 132506252353743) (lf 139104933028021) (lf 12416589993))) (node (node (lf 11476770955) (lf 4094107701) (lf 1558296054712647754) (lf 3522881)) (node (lf 100615582834835) (lf 139101174472891) (lf 16242229475) (lf 117657945423896)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 925743) (lf 136353267253326)) (node (lf 129205167022219) (lf 120410953392339) (lf 1761463) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 12282290327) (lf 53332555817037) (lf 3490139)) (node (lf 101715094462601) (lf 9298023808193998979228) (lf 127008828350631) (lf 136349911810076)) (node (lf 123705863905425) (lf 7315628109) (lf 132507057856689) (lf 138553498501216)) (node (lf 12684992653) (lf 7852499029) (lf 1711436585662906428) (lf 12684992653)))) (node (node (node (lf 2617319431) (lf 106114751783081) (lf 14430036119) (lf 3211543)) (node (lf 7674638256168252850312) (lf 106115288604825) (lf 123709890863261) (lf 3342709)) (node (lf 120409073885339) (lf 1630279) (lf 130307900334283) (lf 105565330604086)) (node (lf 127005875364007) (lf 114363102445710) (lf 16309182643) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 1466419) (lf 136904298930389) (lf 3506487)) (node (lf 86321931657363) (lf 103366643761306) (lf 123709890896033) (lf 1179664)) (node (lf 121506572230805) (lf 7047094345) (lf 139104127639725) (lf 123158187999296)) (node (lf 15637749897) (lf 123709085556881) (lf 1117027414004367540) (lf 15637749897))) (node (node (lf 13624270987) (lf 16443154611) (lf 121510733439179) (lf 3342661)) (node (lf 118209782161559) (lf 139100906021037) (lf 7047274567) (lf 128653061865496)) (node (lf 53330676293661) (lf 129206509478091) (lf 843855) (lf 126458199326806)) (node (lf 1053944578930204810) (lf 133605361377491) (lf 1693419988130267192) (lf 1053944578930204810))) (node (node (lf 113811198713999) (lf 66524279136309) (lf 68725987057749) (lf 3408225)) (node (lf 7969822190145161576596) (lf 1441187618644951072) (lf 66527500755017) (lf 1523770)) (node (lf 1008894837687255184) (lf 13758980237) (lf 132506990739632) (lf 136354877866086)) (node (lf 1433647) (lf 14295916693) (lf 139104127525053) (lf 1433647)))) (node (node (node (lf 10134560903) (lf 132504104607919) (lf 66526963769431) (lf 3178789)) (node (lf 5570256915) (lf 9150449853405433594024) (lf 9298167940976811344076) (lf 3424633)) (node (lf 981870491076804746) (lf 127007486189767) (lf 129758144512202) (lf 136351656640566)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 68727597867123) (lf 1035923583082487942))) (node (node (lf 756688309946753158) (lf 102816485367955) (lf 123709622395033) (lf 3440955)) (node (lf 117108525703317) (lf 35738222026781) (lf 123709823778976) (lf 126453501706256)) (node (lf 121508719730829) (lf 15638012103) (lf 1135039063399416012) (lf 136352327729216)) (node (lf 102816082665643) (lf 132505178546321) (lf 2040039) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 12685058197) (lf 120960977617098) (lf 3359063)) (node (lf 963870386017198214) (lf 106115557073053) (lf 15638257891) (lf 102265050841116)) (node (lf 53330676293649) (lf 129207314800843) (lf 7584194665) (lf 126458467762266)) (node (lf 7315234859) (lf 981902380739747986) (lf 16712114361) (lf 7315234859))) (node (node (lf 927820697673220230) (lf 66524279136297) (lf 123709890978005) (lf 3539297)) (node (lf 1269787) (lf 106115288670369) (lf 132506789404873) (lf 1785946)) (node (lf 1482921) (lf 15906611405) (lf 1990771) (lf 136355146301546)) (node (lf 97318524510351) (lf 14832803989) (lf 139104060407996) (lf 97318524510351)))) (node (node (node (lf 13355835527) (lf 132503030833297) (lf 66526963769369) (lf 3162407)) (node (lf 14161191059) (lf 1414163272303001626) (lf 1843297) (lf 3219847)) (node (lf 33537319477275) (lf 127007083520135) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 11879653543) (lf 114912858316945) (lf 139104664576213) (lf 11879653543))) (node (node (lf 2885787659) (lf 133603213598867) (lf 9150593986187843240088) (lf 3375425)) (node (lf 1237015) (lf 68723570745373) (lf 63229100089443) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 1135039063399170220) (lf 126457662455886)) (node (lf 129205167038635) (lf 8855378520966094717072) (lf 1990871) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 1396146674501828646) (lf 990912328639266970) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 139100905906333) (lf 15638257831) (lf 123155772080156)) (node (lf 106113677893777) (lf 981897982156300426) (lf 7584161841) (lf 138553095848026)) (node (lf 15906218155) (lf 1744981) (lf 1121530463204868280) (lf 15906218155))) (node (node (lf 97317584773263) (lf 66524816023577) (lf 139103053766869) (lf 3342697)) (node (lf 50029725442059) (lf 106115221553312) (lf 132506789159081) (lf 1966192)) (node (lf 56628540153895) (lf 5302214727) (lf 1666395641519685682) (lf 56628540153895)) (node (lf 96768768688270) (lf 1540279456911474758) (lf 3195139) (lf 96768768688270))))) (node (node (node (node (lf 1204359) (lf 106114751783085) (lf 119311441649815) (lf 3514795)) (node (lf 6493974569610265067656) (lf 106115288703129) (lf 139103322218709) (lf 3424627)) (node (lf 120407060603027) (lf 1745097) (lf 7315742795) (lf 126455514972206)) (node (lf 127005338443943) (lf 114363102478534) (lf 134706483716275) (lf 127005338443943))) (node (node (lf 84122371432583) (lf 7084346957107568115856) (lf 136904298930391) (lf 3359031)) (node (lf 14161240211) (lf 102816351084699) (lf 1585320401054597152) (lf 3539325)) (node (lf 103914654638235) (lf 1035941177416278150) (lf 132507057873101) (lf 113262583201856)) (node (lf 11879653513) (lf 123709085573265) (lf 139104664330421) (lf 11879653513))) (node (node (lf 13624254603) (lf 12416622771) (lf 1558296054712647706) (lf 3547567)) (node (lf 118207768879251) (lf 103916399665309) (lf 16242262243) (lf 119856968712216)) (node (lf 53328528777241) (lf 1663051) (lf 876647) (lf 138552290541646)) (node (lf 837765199746654346) (lf 118211795902611) (lf 1117025763931635894) (lf 837765199746654346))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 68725987057755) (lf 3539291)) (node (lf 119309428072601) (lf 1441187618913452080) (lf 15503777959) (lf 138548935098396)) (node (lf 123708011454617) (lf 14027432139) (lf 132507057660081) (lf 128658296356966)) (node (lf 15906349229) (lf 14564368595) (lf 1711436585126035516) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 972895731106496662) (lf 3490073)) (node (lf 7674638256168252833928) (lf 136902151184553) (lf 139103322218653) (lf 3252619)) (node (lf 120409073868947) (lf 56630687948871) (lf 130307900334251) (lf 113261912113206)) (node (lf 127005338427527) (lf 113813011087502) (lf 133605898215603) (lf 127005338427527))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 123709622493337) (lf 3522871)) (node (lf 99516071190675) (lf 102816283967642) (lf 123709622460577) (lf 105562780467216)) (node (lf 121508719763613) (lf 5436416009) (lf 139104396091597) (lf 126456722931776)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 1135041812513849524) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 12685090997) (lf 121510733439131) (lf 3342663)) (node (lf 819738705199775878) (lf 139100906021021) (lf 7047274535) (lf 136349643374616)) (node (lf 35736342700049) (lf 113813212455051) (lf 843823) (lf 128657222615126)) (node (lf 1417261) (lf 120410953375891) (lf 1693419988130136120) (lf 1417261))) (node (node (lf 113811198697611) (lf 35737953558569) (lf 68725987057741) (lf 3440993)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 66527500754985) (lf 1572928)) (node (lf 368681) (lf 14832771277) (lf 132506990543024) (lf 138553901154406)) (node (lf 26941189349415) (lf 14832836821) (lf 139104597410012) (lf 26941189349415)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 53332287348761) (lf 3227941)) (node (lf 10134659219) (lf 9150418326558640242840) (lf 8265136760400524181660) (lf 3449251)) (node (lf 981886983818403986) (lf 113812943986823) (lf 129758144512170) (lf 105565599039546)) (node (lf 1035927981128999046) (lf 62128917192721) (lf 68727597867061) (lf 1035927981128999046))) (node (node (lf 900803498022609030) (lf 133603213615283) (lf 136904298930329) (lf 3506491)) (node (lf 117110136316053) (lf 68723839311931) (lf 123709555343520) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 1135039063399415980) (lf 138551351017536)) (node (lf 96218878664843) (lf 132506252353681) (lf 2040023) (lf 96218878664843))) (node (node (lf 42333143965709) (lf 16443220149) (lf 990912328639266970) (lf 3408215)) (node (lf 963870385950048390) (lf 139101174472877) (lf 128108608643271) (lf 105563585773596)) (node (lf 88521223381137) (lf 120410416439435) (lf 7584194641) (lf 128657491050586)) (node (lf 11879686315) (lf 1089988771796639890) (lf 16712016089) (lf 11879686315))) (node (node (lf 927837190347636870) (lf 66524279136281) (lf 123709890977997) (lf 3162467)) (node (lf 32437539397651) (lf 106115490054320) (lf 132506789404841) (lf 1835104)) (node (lf 1482925) (lf 1695823) (lf 64329148424243) (lf 138554169589866)) (node (lf 97318524477583) (lf 16443416725) (lf 1139544861982818492) (lf 97318524477583)))) (node (node (node (lf 11208417415) (lf 106114751733905) (lf 66526426767385) (lf 3309863)) (node (lf 10403111059) (lf 1414163272302936090) (lf 53332555800609) (lf 3375485)) (node (lf 51129505521691) (lf 127008023109831) (lf 129207784521898) (lf 126456320278586)) (node (lf 12416524455) (lf 123709085573321) (lf 139104664576181) (lf 12416524455))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 9150562459341049888920) (lf 3408193)) (node (lf 47832447000599) (lf 106115557187765) (lf 194620672491619) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 925803) (lf 128656685744206)) (node (lf 102816082649227) (lf 8855446076609772716176) (lf 1990839) (lf 102816082649227))) (node (node (lf 112710479126669) (lf 1396146674501828630) (lf 120410617757850) (lf 3359067)) (node (lf 84628054252200188107210760) (lf 7084401006900703232156) (lf 128108608413863) (lf 126454307012636)) (node (lf 123705863938193) (lf 1053955576194228362) (lf 7583965233) (lf 126458870415456)) (node (lf 12685025453) (lf 6241820755) (lf 2072701) (lf 12685025453))) (node (node (lf 114909770817679) (lf 106115288719541) (lf 121510733455517) (lf 3244397)) (node (lf 50031738724379) (lf 869298094524989600) (lf 1117024664621465768) (lf 1982578)) (node (lf 56628540137479) (lf 114912858300615) (lf 1666395090623021106) (lf 56628540137479)) (node (lf 96768768655502) (lf 1540279456911474710) (lf 3293443) (lf 96768768655502))))) (node (node (node (node (lf 1204363) (lf 97318524526737) (lf 14564384919) (lf 3547567)) (node (lf 7674566190327676371080) (lf 136902151184565) (lf 123709890928797) (lf 3506547)) (node (lf 102814874558603) (lf 1745101) (lf 59930565173323) (lf 128654538260526)) (node (lf 100616656707719) (lf 936862535504150670) (lf 16309313747) (lf 100616656707719))) (node (node (lf 92919001325703) (lf 8855234388183685070992) (lf 123709622509721) (lf 3408183)) (node (lf 14161436819) (lf 103366643826858) (lf 123709890961617) (lf 3383707)) (node (lf 121506840682651) (lf 1035945575462789254) (lf 132507057873069) (lf 117660629778496)) (node (lf 15637815465) (lf 132505178595473) (lf 1135043461982863572) (lf 15637815465))) (node (node (lf 10403045515) (lf 12685058227) (lf 1558296054712582170) (lf 3178821)) (node (lf 100615582834823) (lf 139100906021045) (lf 1892455) (lf 123155503644696)) (node (lf 35736342732817) (lf 12175328513094859710474) (lf 876623) (lf 119861129461846)) (node (lf 1053944579064430763) (lf 133605361361107) (lf 2039929) (lf 1053944579064430763))) (node (node (lf 96216999387271) (lf 1515577) (lf 53332555816989) (lf 3318163)) (node (lf 6789122479188201341064) (lf 1441187618913452064) (lf 1044962122311188646) (lf 1425454)) (node (lf 123708011454609) (lf 14832738507) (lf 132506789224625) (lf 131956831289446)) (node (lf 15906218125) (lf 14832804051) (lf 139104664527069) (lf 15906218125)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 1777753) (lf 3522841)) (node (lf 1204243) (lf 136902151184537) (lf 139103053717661) (lf 3375481)) (node (lf 120409073868939) (lf 12027736546106405347334) (lf 130307900137643) (lf 126456051843126)) (node (lf 819750800968704134) (lf 1712209) (lf 1099011914909499570) (lf 819750800968704134))) (node (node (lf 110512261177481) (lf 11289920813158069854226) (lf 136903762026649) (lf 3359035)) (node (lf 117108257235091) (lf 1548349) (lf 123709823844560) (lf 113259361976336)) (node (lf 121506572181645) (lf 14027399367) (lf 139104396091565) (lf 128655746220096)) (node (lf 1400875) (lf 132506252353737) (lf 1135043461982617780) (lf 1400875))) (node (node (lf 13624369291) (lf 12416622741) (lf 121510733373595) (lf 3162443)) (node (lf 963853893275631750) (lf 106115557138589) (lf 6913024071) (lf 138548666662936)) (node (lf 53328528744465) (lf 129207314784459) (lf 647215) (lf 136353804124246)) (node (lf 3288703019) (lf 133605361344659) (lf 1693419987324829752) (lf 3288703019))) (node (node (lf 113811198697607) (lf 35737953558553) (lf 53332555702301) (lf 3490145)) (node (lf 7969822190145161576584) (lf 106115557171361) (lf 13282160193960348811304) (lf 1687630)) (node (lf 160532187676712) (lf 15906513101) (lf 132506722107568) (lf 131957099724906)) (node (lf 3154468903) (lf 16443449557) (lf 139104597409980) (lf 3154468903)))) (node (node (node (lf 10134610055) (lf 106114751766673) (lf 66526426882121) (lf 3309861)) (node (lf 10403094675) (lf 1531963) (lf 9298154428528259072156) (lf 3539321)) (node (lf 981886983818403978) (lf 127008023060679) (lf 1062978719843958954) (lf 113262180548666)) (node (lf 7046897705) (lf 123709085573325) (lf 13724936103172250435636) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 136903761928345) (lf 3522875)) (node (lf 954862087250813074) (lf 68723570860061) (lf 1013430876934635680) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 1080994218401956012) (lf 119860592590926)) (node (lf 129204361732267) (lf 8855446076609906966728) (lf 2039991) (lf 129204361732267))) (node (node (lf 86321394720907) (lf 9002857885867424759956) (lf 120960977617050) (lf 3424599)) (node (lf 1253401) (lf 139101174472861) (lf 128108608643239) (lf 113260167282716)) (node (lf 106113677893785) (lf 129206509461643) (lf 7584194609) (lf 133055537627226)) (node (lf 12684992683) (lf 1089990970819895442) (lf 16712016057) (lf 12684992683))) (node (node (lf 97316511015053) (lf 66524816023605) (lf 139103322218715) (lf 3309923)) (node (lf 50029725442067) (lf 106115490054304) (lf 136905372803273) (lf 1884262)) (node (lf 12081004712) (lf 5436465227) (lf 1666395641519816786) (lf 138555109113976)) (node (lf 96218744414351) (lf 1761367) (lf 3162371) (lf 96218744414351)))) (node (node (node (lf 13355901063) (lf 132504104607913) (lf 123709622509781) (lf 3309867)) (node (lf 12013723795) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3391869)) (node (lf 51129237069845) (lf 118211393151111) (lf 1941613) (lf 128655343566906)) (node (lf 11342766217) (lf 132505178595529) (lf 134706483601589) (lf 11342766217))) (node (node (lf 5033385995) (lf 1089973376486105234) (lf 9150593986187843141784) (lf 3440961)) (node (lf 47832446984199) (lf 106115557187757) (lf 133606435250403) (lf 105563317338136)) (node (lf 1318945) (lf 14564270217) (lf 925799) (lf 131955220676686)) (node (lf 129205167055019) (lf 1728595) (lf 1892567) (lf 129205167055019))) (node (node (lf 918828891648401546) (lf 1396146674501730326) (lf 1810525) (lf 3391835)) (node (lf 84122774184073) (lf 9298023808194401697964) (lf 15504007367) (lf 128653330300956)) (node (lf 123708011454621) (lf 1053962173263995018) (lf 62129722695729) (lf 128657893703776)) (node (lf 11879686285) (lf 7852433491) (lf 1711436585663037532) (lf 11879686285))) (node (node (lf 97316510998665) (lf 101717107974297) (lf 139103053766861) (lf 3309933)) (node (lf 50031738707987) (lf 630857) (lf 1117020816129196200) (lf 2031736)) (node (lf 10847144907794660253702) (lf 114912858300559) (lf 16443662563) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 1540279456911376406) (lf 3326211) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de629f85410e75 0xe223bdc3370611 0x223bec38d065e 0x150c382477f8192) (w 0x153438447818ece 0x18ea3c0c7810a7e 0x12403847838d4e 0x1ac1cd83888f0b)) (q (w 0x190e30386428f0f 0x1e2637f841b0d71 0x18fc3c5c6950d25 0x1e3e17585cb0f1b) (w 0x19b23c8c4290611 0x1e5634987938d2a 0x1a3a3cbc5cd094a 0x1a9c31747998d4e))) (q (q (w 0x1aaa3cdc6690c5f 0x185a3cec6fb072a 0xc040b786490cce 0x1e663cc86248f3f) (w 0x14023d0c35308a5 0xd943bd47a38672 0xc223d3c38b0f4b 0x17321cdc39b0742)) (q (w 0x6fc0ff47a98f2a 0x1b9c0df86ea8f57 0x14f42a287668f5b 0x1e9e3d3838c8f5f) (w 0x188a3d8c23b0011 0x5bc11786130d32 0x188e138825a845f 0x1ece19984dd09fd)))) (q (q (q (w 0xc223dac2b505c9 0x1ede19783250732 0x1ee60eb81db0bdd 0x15a23ddc62f0c75) (w 0xf943d247bd8a46 0x116422b84b10966 0x1efe29185128f4b 0x19aa3e0c28502ed)) (q (w 0x12d23e1c69f0d42 0x182434e47c58746 0x1f2614180e68f8f 0x1f2e37682d70e01) (w 0x1904337c6710cdd 0x1f3e10f82fa8f9b 0x18a23e8c3af0969 0x1a8431e46298c06))) (q (q (w 0x1f5617487d38d3e 0x1f5e08281090011 0x1f6608181070011 0x19a43edc6a70cb9) (w 0x1f7e30286348fbb 0x198a318c6a10c61 0x1f6c34e47df8fbe 0x1f8e1ce83088fc3)) (q (w 0x12c425a8489090a 0x1f9e18e83848fcb 0x12ca3f1c4750fc5 0x10b41848489072e) (w 0xc223f4c7e50866 0xbe23f5c489090a 0x1fb616a85f303c2 0x11623f7c28b0f81))))) (q (q (q (q (w 0x1e423f8c47f0692 0x1f3417447918842 0x45c00381148fe7 0x45e1cb8308822b) (w 0x1732312c6a70c49 0x189431d47f58f1a 0x1816302862a8fef 0x194a3fcc6950cad)) (q (w 0x1fee34786538d4e 0xbe23fec09d01a9 0x200616a87ff840a 0x19a2401c47f0611) (w 0x1a8434f48058ca6 0x201e10281768d3f 0x5da404c6470601 0x1504377480b8516))) (q (q (w 0x180430c480d8df6 0x82c403460182de 0xbd40ea82a68c33 0xb0c1544807857e) (w 0x20460de8008901f 0x1462409c1bf03f1 0x84c17a4815837e 0x20663188626902f)) (q (w 0x115a40dc4bf0a29 0xebc3f5481d88ee 0x2086350865e903f 0x207c37d46558caa) (w 0x86417c48238e02 0x2e2413c2d5104b 0x25412983f30262 0x20a61aa84528263)))) (q (q (q (w 0x20ae37d853d0df1 0x1bba416c18b03fd 0x20c637b882f8a96 0x20ce37785470df1) (w 0x20d615a82b30dc9 0x2e241bc3c10df9 0x4ae04b83f30256 0x12ee37e84bb0df1)) (q (w 0x15ba41cc1bd03f5 0xce427f47b78f6e 0x1dba41dc56d0ad6 0x7f241ec5450a7e) (w 0x15ba41fc1810416 0x1c22420c337067a 0x1c1a384c76f0a92 0x1c2638485430a7a))) (q (q (w 0x1b6c3b184690ea1 0xe7c27983428ea3 0x75c0f285188ec7 0x2116190838a9087) (w 0x211e0b881750529 0x8f21bec37d0ad1 0x212615382ab0146 0x18cc342c6950d09)) (q (w 0x10c02480848d2b 0x1a9e35386809097 0xdbc29c484d8c76 0x15ba427c56f0ad6) (w 0xc0c1b7885189fe 0xb9a429c83b0a72 0x19400448558fa6 0x189a42cc06910af)))))) (q (q (q (q (q (w 0x2176341885b8d42 0xd0a3e3c7c70d01 0x934170485f8352 0x178c30186a290c3) (w 0x93415446038d26 0x1a7c3484693848a 0x21962e585df10c7 0x5da433c1d502ed)) (q (w 0x1a642fb48698346 0x21b62c986fe90d7 0x1a3a341c6a10d05 0x16fc37b486f8d4e) (w 0x1824340857890e3 0x21ce19f80368d03 0x1bf2436c86d0e01 0x17dc00048758b76))) (q (q (w 0xcbc19345f78bf2 0x21de00f838a8bf3 0x173a43cc5930af5 0xe2243dc25f0f32) (w 0x72a2fcc38d0bf2 0x21f60ff81fd03aa 0x1b3224cc3e70931 0xa72137c26f04e2)) (q (w 0xb8417a487f8f76 0x22060b88173043e 0xc22441c1ff0dcd 0x181c31b4885873e) (w 0x18de317869c8c0f 0x221e026804f0a39 0xee2444c3530719 0x222e2b5856d0672)))) (q (q (q (w 0x2236024804b0a39 0x7f2447c5230a29 0x6fc0fd48918042 0x164415785f09127) (w 0x206640c825a912b 0x1bb244bc5230bd9 0x8740bb489984e2 0x16cc2d884c29137)) (q (w 0x16f42e084c2913b 0x200e23d8802913f 0x1fbc17a48a188a6 0x22961f785aa9147) (w 0x7ea453c10d08ad 0x7ea454c1d703ba 0x1340ff48ab8336 0x17b412a85aa915b))) (q (q (w 0x8b414d48af8be6 0x22ce1f483d49163 0xe2a45ac28105e9 0x159429b48b7873e) (w 0x22ee27985689173 0x193a45ec3f10be5 0x11cc3f1464f8d32 0x22fe25884b50fc7)) (q (w 0x17c2460c3a3095d 0xccc0d648c38586 0xf2c22e48c5866a 0x232618e838c918f) (w 0x1b52465c4750611 0xfb418448cd856e 0x23460ba8228919f 0x15a42b681a709fd))))) (q (q (q (q (w 0x107c211830891a7 0x235e218830891ab 0x197a46cc3310611 0xf9c184465f90b6) (w 0x232e23988ca90b7 0x45a46dc4190b99 0xe8c1c24117873a 0xbec12682f891bb)) (q (w 0x182434e85e491bf 0x443586468c13 0x9542d746478602 0xb4c09a45af8bd2) (w 0x68c14a405980b2 0xc22435c2f905ee 0x8e415648e1875e 0x238e15f82aa8473))) (q (q (w 0x239617d81dd05ed 0x239e25983370961 0xc9a474c3ef0bd9 0xbc18448eb918a) (w 0x1fce3f984a0805f 0xe12476c19d02ed 0x11dc2f848ef86a6 0x11741b3845691e3)) (q (w 0x23d627184c291e7 0x23de0b383ab0965 0x23e62dd85bf0985 0x8b4222865f04b9) (w 0x7942f6465f8782 0x114c027835c91f7 0xae417348fd88ae 0x1fd63fa82e691ff)))) (q (q (q (w 0x12bc258815d0775 0x14e2480c307060a 0x182432e490386e6 0x87c2b546098886) (w 0x241e278856e920b 0xffc484c8050949 0x24360ab82f69217 0x243e219842d0611)) (q (w 0x244610084e90add 0x244e13d82eb0b9e 0x238246bc42b11ad 0x78448143a98752) (w 0xa9a470c56f0ad2 0x111a48ac24b04aa 0x22ac0ff491788ca 0x13c02383889157))) (q (q (w 0x11143ee84a09233 0x17fc31c86509237 0x144a48ec001068e 0x196248fc34b0a52) (w 0x149c0bb46058c0a 0xa3614681769243 0x195e32b87930941 0x64a3c9c21d05f5)) (q (w 0x76c0e249238336 0x2d605a80ec924b 0x1792325c64b0601 0x5943f447d38fa6) (w 0x14ec0ed851c924f 0x196633886589253 0x2201ac0350359 0x190c47f41ad86ae))))))) (q (q (q (q (q (q (w 0x1914316492b8ce6 0xe2400d83848c5b 0x24be15b829a925b 0x87c2b781a905f5) (w 0x24ce1d1892c9263 0xc9a49ac16505ed 0xff249bc385125a 0x147249cc66d0ff2)) (q (w 0xd2c49b493b868a 0x24fe1848117127b 0x25061a7847508a5 0x1722180c6490601) (w 0x19c433146498f2a 0x250e087845c8cc7 0x128232ec7830cb9 0x1441ad47839256))) (q (q (w 0x17b2495c5150a26 0x5da4a2c59b090a 0xfb425a49478432 0x11cc3d049498966) (w 0x253604f80089297 0x16ba4a7c4f10ad1 0xc4c3b145af87e2 0x240624389008ec7)) (q (w 0x22fec5fd0001 0x17ec00045ff8bfe 0x17ee309816e8003 0x5ba309c61502dd) (w 0x1a84308416f8c2e 0x1836338860c8c23 0x19d2307c6450c1d 0x1a6430d46158d32)))) (q (q (q (w 0x634d80008c2f 0x17f2309c68d0c25 0x199c18045fd8cce 0x186e31c86208603) (w 0x1eca2ffc6390bfd 0xdbc45c46218342 0x191618583848c73 0x14e40f0817110a1)) (q (w 0x24ba338c8d30ccf 0xacc173467581fa 0x1a661b9856c8d1b 0x13ae27584ed0f3d) (w 0x5da276c04d0391 0x1fec1fe469b843e 0x86434d46a18b9a 0x1ece1a489368f3f))) (q (q (w 0xd7a428c52d11a5 0x22e61c583850096 0x15a42b781e10a71 0x17943f08446925f) (w 0x1f8615b846901fa 0x12ca4a8c2d305f1 0x122c1d5895382ba 0x255e3c685ce92ab)) (q (w 0x804274895985d6 0x17ca4adc56d0ad2 0xabc17c495d8586 0x1a8605e86a092bf) (w 0x177a146c2870519 0x1a7c22185770a0e 0xc193838a8a0f 0x24dc4b0c35f0096))))) (q (q (q (q (w 0x19d42ba844492c7 0xfa42f849658bc6 0xae43ea85e292cf 0x17c23eac59308d2) (w 0x76c29d4969859a 0x24a6494851292d7 0x1a824b6c0190011 0x180c2e646a184ea)) (q (w 0x164c23482b90c07 0x25c6291892a92df 0x1a3c17388950b99 0x225632d86530c86) (w 0x19fe29083010cfd 0x11624b9c4cf0aed 0xdc076497586a6 0x25e6167817692ef))) (q (q (w 0x25ee10c82bf05f1 0x17b24bec24d02ed 0xd4c494497f8b42 0x11a407e89649253) (w 0x260612a85f292cb 0x1fca4c1c3670a25 0x65c27749858296 0x123c248830889df)) (q (w 0xbea4c4c5f3130f 0xfb4474480b9016 0x88410d817691d3 0x263647488ae9317) (w 0x234a4c7c15105cd 0x19f42904991871e 0x19f611182f88a43 0x264e199832f0ad1)))) (q (q (q (w 0x26562b683390ad5 0x17324cbc2230add 0x5da277c5c909de 0x414004499985b2) (w 0x267633b84bc9337 0x267e292834f0a25 0x178c4d0c7c30941 0xb9c3e684a09347)) (q (w 0x269e22782a8934b 0x12824d4c2c30555 0x15fc28a49399272 0x261615989849357) (w 0xab415582470479 0xcdc19e87bc935b 0x26c608382aa935f 0x31400449b38386))) (q (q (w 0x2941ea49b58192 0xd3c4a089b788b2 0x12ca4dcc30708ea 0x4c407849bb8752) (w 0x12c2098c2f701de 0x1f424dec9bb083e 0x13cc26149bf935e 0x270629187bd1256)) (q (w 0x3bc07880950171 0x270e1658176812b 0x2716240847d0611 0x25aa4e3c22305f5) (w 0x25ae289851d06e6 0x128c3e1c7c30bc9 0x272e23882b71393 0xc224e6c2230ad9)))))) (q (q (q (q (q (w 0x1dea217c437085e 0x15a221bc3ed06da 0x26dc229477b8a4a 0x14ac42185f2936f) (w 0x274615a82e6939f 0x17ca4e9c2b505d1 0x224eac52b0596 0x9542d649d7821a)) (q (w 0x16b601580ee84ab 0x1ef24ecc1d50449 0xad43f949db8752 0x277e118817693bb) (w 0x15b23bdc3a90ef5 0x21542f149e1871e 0x278e10d857090ab 0xc224bcc2d312f1))) (q (q (w 0x16c04249e586da 0x27a629785ee93cf 0x19124f5c2bf05e9 0xadc4b24645868a) (w 0xfec322844292cb 0x26da322c6530fb6 0x24a6494896b060e 0x151438484f10e09)) (q (w 0xcc449b47058e0e 0xf943d04707870a 0x27b621b85ec92d7 0xc224f7c349136d) (w 0xbfc18749f18696 0x2442ff891d0c9a 0x110c222800f007e 0xd1a01fc3fd07f6)))) (q (q (q (w 0x17ba048c8090c9e 0xfa43d0430f8a56 0x25fc18445ff87e2 0xd4c494464d9006) (w 0x17242a985de8c9f 0x14a445745538b26 0xf0401f491d8612 0x24a61f6896a807f)) (q (w 0x154a4b5c3130709 0x19ac336869f0f16 0x156c1754553893e 0x2bc054497f8b9e) (w 0x27d62c985e293e7 0x5da3cac7950941 0x12524fbc2d505a2 0x218c2e449f9860a))) (q (q (w 0x154c2aa85590bbe 0x15d412e45538b26 0x15d61e086448aab 0x1916086810f0011) (w 0x1172431c367119d 0x15a24fdc3cf021a 0xd2c1c249fd86d2 0x22161cc888493ff)) (q (w 0xc2249ec3031279 0x280629189af11d2 0x280e18183070871 0x24ba333c3690ccd) (w 0x199c46949fd93fa 0x281627a89048ccf 0x216a503c23b0559 0x1f6c01f485b86ce))))) (q (q (q (q (w 0xfe25086690ca6 0xe32504c4130949 0x19242524a0b8642 0x283632c86868c93) (w 0x283e183852d115d 0xc22508c19b031d 0xc1c29b4a1386de 0x285e18a838a942b)) (q (w 0xfea50cc3c107f9 0x164c3fa4a1b8782 0x287e3d882a8943b 0x288622186550801) (w 0x2472511c7df0539 0x26bc45c491d8fd6 0x1faa512c3030662 0x289e25a84b30862))) (q (q (w 0x15a2514c59d0bdd 0x197a515c30906e6 0x14bc146465f817a 0x28be05383d4945b) (w 0x2302518c39711ad 0x94417b4a3388ee 0x28de3e184a0946b 0x268a51cc2bd02ed)) (q (w 0x5244d14a3b88e2 0x26842ef4a3d88e2 0x290607e8444947f 0x277228dc5850a35) (w 0x6f4155458588ca 0x1e0e238878293bb 0x1fce15c84710fe5 0xab2389c27b0e25)))) (q (q (q (w 0x12fc28e4a43837e 0x291e15b85e4948b 0x26923e9c7d313a5 0x5da4d2c41b04f6) (w 0x274a524c2c9058a 0xc2243fc2b510fe 0x1e1a525c48b090e 0x91c15647878696)) (q (w 0x42c1554a4d8556 0x640fa8a10949f 0x2946233891a9423 0x7f2529c90f02d1) (w 0x6fc1554a5580ce 0x29662b281fa94af 0x296e26d856703f9 0xf4a52ec06d0719))) (q (q (w 0x6540ff4a5f87ca 0x91c2f84a619156 0x2996232849e94c7 0x23d2533c02103fd) (w 0x29422948f58ae6 0x147c4f04a6988b2 0xfb41f2845693c3 0x13042c785c494d7)) (q (w 0x29be1b2835e94db 0x12843eec7dd0885 0x112432a83fa94e3 0x29ce11a82a68893) (w 0x147428a836906b5 0x10ec182843e94eb 0x10fe1d284b28877 0x29de10e828b05f5)))))))) (q (q (q (q (q (q (q (w 0xb3c53cc28505ed 0x254610b895094f7 0x236253ec23b0551 0x23661c4838b06ce) (w 0x29fe16681030271 0x13fa540c06b03f9 0x136419989370b6a 0x7740f085f29507)) (q (w 0x2a1e0d08194950b 0x28e2544c18503f1 0x28c1534a39857e 0x7742b64a8b8556) (w 0x4e40f1805e951b 0xc4c1844a8f826e 0xfa42d54a918fe2 0x5243684a938b02))) (q (q (w 0x2a5e4018456952b 0x1b9a54cc2b90da1 0x1bc0044a9b83fa 0xe7c1c24a9d80da) (w 0x2a86125823c953f 0x2a8e0b882091075 0xee2437c86f0aed 0x91c1714aa586ca)) (q (w 0x11641f389e4954f 0x5c40e549e588ba 0x13443e8a61032a 0x29bc1c54aa994c2) (w 0x2aae0de89ac94df 0xa6a556c52710c1 0xdcc29d48199032 0x14744928512955f)))) (q (q (q (w 0xe2419789e4924b 0xd4c28e4ab1871a 0x17bc1b984949567 0x1a542bd4ab58be2) (w 0x2ade116857a8d2b 0x96a55cc36d0779 0x8644f54abb845a 0x9562f4825493d7)) (q (w 0x11622f4c1e50a75 0x2af64a183d507ce 0x22da55fc3e707a9 0xccc1c548b7862a) (w 0x2a5a560c39f125e 0x259e182847b12ce 0x180e2c9841b0c05 0x2a5e25a8487022d))) (q (q (w 0x1d6a298c5310be5 0xc4c3f54ac38b26 0x2b1e1998326958b 0xc9a11fc247047d) (w 0x13dc2b44ac98662 0x14541b4851c9597 0x1bcc2328700959b 0x2b4623884a0959f)) (q (w 0x125a569c5270a29 0x2b5625784b5024e 0x1bb456bc14b0da1 0x14542f482aa95b3) (w 0x7040ff45e9959a 0x11c545800895b7 0xaac0fd81f90032 0x25b256fc1b315bb))))) (q (q (q (q (w 0x25b60fd81f9008e 0xf5a570ca3905f1 0x16aa571c44d07ce 0x17cc572c5ef07e2) (w 0x98613082a695cf 0x1c9a3cac7950b99 0x29c22e4ae98826 0x2bb612682a695d7)) (q (w 0x2bbe0d1819d03f1 0xb2c2958ae513a9 0x2bc6165884895cb 0x16aa579c3e707a5) (w 0xa407448bd917a 0x2bd62978aa28053 0x6dc57bc52b0a29 0x6cc45482aa95f3))) (q (q (w 0x2bb61228aec9153 0x1b922d4c8bd0b51 0x15ba45ec46508ce 0x148c2b54afb8752) (w 0x1174479835c95fb 0x2bfe232891a91e7 0x22f436c84710eb5 0x22f62cc85ee8db3)) (q (w 0x18232bc6571431 0x2c06042808b06e2 0x6fc581c3730a6d 0x2bb4582c5f10bde) (w 0x6fc53a4b0784a2 0x2c260df851c94eb 0x5da536c5b914d9 0xafc15e8b0b95de)))) (q (q (q (w 0xc0c1828496961b 0x1d4636c8750961f 0x1302588cb0f11cd 0x2a2c2c781bf0b72) (w 0x17c253eca7d014a 0x213a581c5ef1606 0xbda589c1f9037e 0x2bca583c2bd160e)) (q (w 0x11362c785bb089a 0x295258ac18d03f9 0x240bb8b178306 0x2258cc1b3037a) (w 0x7ec58dc06700c6 0xec41844b199632 0x740fe4b1d8756 0x8240bb4b1f802e))) (q (q (w 0x1252591c20f1643 0x261c1b687eb1006 0x78456f4b2587e2 0x62c37b4b2783ca) (w 0x2ca62a485450dce 0x1162595c1b715a5 0x1240e54b2d8212 0x5c45778b2f83fa)) (q (w 0x3a2598c1a3033a 0xb345274b33805a 0x2cd616182f4949f 0x26062918981112d) (w 0x17ca59bc4f70ae1 0x15aa592c5ef164a 0x153c3734b3989e2 0x222c1cf86ef0412)))))) (q (q (q (q (q (w 0xe7c1d783b30606 0x153c377488b8a5e 0x2b4c26b81f89677 0x2c940ee856b03ae) (w 0x17b41d485a11546 0x2cec373888b0fd6 0x20ca569c8330a5e 0xee4552836d139e)) (q (w 0x19224e7c88b15a6 0x19262df86f10826 0x17b437f883b0b22 0xe641c7847b0c9a) (w 0x13a41d186f5110a 0x210c37c4aa58ad6 0xa7422383450a12 0x19cc33486070fb6))) (q (q (w 0x1bcc23380fd0946 0x273c1d186f5154a 0xe3c0b886ab028e 0xb6c36881dd055e) (w 0xb5416586eb0dda 0x1426297888b164a 0x20cc22383451085 0x3f425186690fb6)) (q (w 0x1bc2421c14b08ce 0x2a9620989cf8b7e 0x15ac41d84e90c91 0x11ec2f685910dfe) (w 0x52c42186f30c9a 0xe9c1d686f50612 0x1b443768509076a 0xb6c0ee82d50dd6)))) (q (q (q (w 0xe3c4458b250596 0x17ba284c52f02e2 0x1bda324c5a3058e 0x1be42d988438a8a) (w 0x1924569c5231117 0x2cf62a286f88c93 0x2c8c59fc54d0dcd 0x2d0457e8b3c9683)) (q (w 0x2d0627c85b30dee 0x2cf25a1c3a9095d 0x2d040bb4b45912e 0x712324c6491683) (w 0x144c57e80511646 0x1bdc59e85230a2a 0x13e40b9889d0b66 0x2b4c2f74b3d8c92))) (q (q (w 0x2d1e2d185db049a 0x12ec5a4c5230bdd 0x1a1414d857d055e 0x290433286610c0e) (w 0x1bcc36883c101fa 0x1bf422f8803130e 0x1bc437e822d168a 0x16dc2da85b10dd2)) (q (w 0x16cc37b8b4709ee 0x1bac59e81770b46 0x19262ea84bb8c92 0x10dc332c7bd1115) (w 0x15ba25dc6490976 0x225c44546498346 0x12ee25d8b410b46 0x1bf2445c8170dcd))))) (q (q (q (q (w 0xecc1844b3d8b1e 0x2d1608584569683 0x1a825a3c3590011 0x14242b646a18832) (w 0x10c43d988d68a13 0x2d361a983889697 0x11cc5a7ca690011 0xe3408b806d00de)) (q (w 0xe225a8c35311de 0x17d25a9c3a500d6 0x1bc25aac98705b6 0x10643634b578b86) (w 0x10543b04b598826 0x1b0a366cb590d9a 0x1b343a787490836 0x1b3602481f88d87))) (q (q (w 0x7940fc818b1075 0x1cca3a4c17103ae 0x1cce2db85c315d2 0x7f23a7c4130de1) (w 0x243c3e846cd8d9a 0x16e437e4ae98606 0x2864506857c96b3 0x6840fe4b5b8782)) (q (w 0xc0c5604b5d834e 0xc0c1af877c9583 0x2d8627c884e96bf 0x1bd230dc61b0ca1) (w 0x182328c6ab02a6 0x11e43d24b63808a 0x12cc20f81168f4b 0x2d9e46a84b496cb)))) (q (q (q (w 0xc225b4c0b101e1 0xa245b44b6b8b4a 0xd040784b6d885e 0x18e25b7c4ff067a) (w 0xfc412a463983c2 0x2b8e0528ae284ab 0x29ea328c6510dd9 0x58453b4a7b82ae)) (q (w 0x2b2e1cf8aca94ef 0x2b92512c3371449 0xfb446c4ae582ea 0x2c1e0ba8b0691b3) (w 0x2d823f9c14b0fe5 0xc0c3d94b6182e2 0x34400280d28f67 0x34e11d8a7c81a3))) (q (q (w 0x270253ec0071555 0x5444d249c18606 0x2aae0ed8536934b 0x2dc627085890985) (w 0x2dce027844f06bd 0x44600180050221 0x115a5bac2b910a9 0xd4c5584b7788be)) (q (w 0x2dee42382f496f3 0x8601084dd150d 0x137613e82d105e9 0x1ade3a283930d6d) (w 0x2df635483930dad 0x1445bfc1db0395 0x1b345bf4b818a1e 0x9f417a4b7f83f2))))))) (q (q (q (q (q (q (w 0x2d0a5c2c1771707 0x60441d4b87961e 0x16f411f4b898316 0x8fe002801704ca) (w 0xe2418583450891 0x2e2e026896c8893 0x2e3637a81670d55 0x12ba5c7c8630965)) (q (w 0xc1418383e70776 0x2e4e2de86fc9723 0x145428980510389 0x2e5e17685ee972b) (w 0x1bca5ccc06d0011 0x170437b4b9b9436 0x2e7e15b89f4973b 0x14ee28a8acd0a75))) (q (q (w 0x2e8600183570bf1 0x14225d1c1bf15b9 0x27408945098a5e 0x2e9e0db81f8974b) (w 0x5aa5d4c2af102d 0x116a5d5c3a70746 0x11c0394bad8792 0x15b41bf8512975f)) (q (w 0x2ece04e82a89763 0x22d25dac52312b9 0x14bc2f948b5843e 0x14bc2d489e8976f) (w 0x2eee2da86f09773 0x224603788910719 0x2a2c155804f0225 0x2a2c2d8823c977b)))) (q (q (q (w 0x12b43834bbf854e 0x43457582a8895b 0x282e0378a0a95d7 0x130a5e0c2350df9) (w 0xaf444d4bc3831a 0x226e17b82fb057e 0x1aaa5e2c02b02ed 0x1bb409f81491136)) (q (w 0x182c060489b8296 0xd644a140018002 0x182e10a81fa8183 0xab415582c913bd) (w 0x2f2603381fe978f 0x225e5c0670011 0x12a421d4bcd963e 0x2f4620c8a18979f))) (q (q (w 0x2c0c5738a150b55 0x2ef25e9c251142b 0x2c8c0fc4bd5889e 0x270e16389c297af) (w 0x2f6629d81e10a29 0x12602480510711 0x15ba3e3c7c713e9 0x2a243734bdb8746)) (q (w 0x2f7e1058a8897bb 0x150c3d68be18dce 0x1ae25f1c6fb1056 0x1b440a2889b0516) (w 0xafc15e81770582 0x2f9629f86f69137 0x2f5a5f1c6fb17c6 0x151437386f9037e))))) (q (q (q (q (w 0x68427a86f70a9a 0x147c1c789c897af 0x87c5eb856b0ade 0xabc14b889b17c6) (w 0x11c415f82bd02ee 0x1b4416187010dea 0x4344b6489b8582 0xc3618686ee9393)) (q (w 0x1bf25ebc353126d 0x16cc37f4be38b62 0x2f7e0df8bde97cf 0x2fa6145816505f5) (w 0x95612a84a90bb5 0x9d420c80bd10f5 0x2fae116825c90f7 0x2c2a5f6c07d00e5))) (q (q (w 0xb1c1544b0b95da 0x23ee47d85f097df 0x3cc1df8695053d 0x2a2a34ac45908a6) (w 0x2c942b64bf18366 0x15342a4876497e7 0xbd410c84ba97eb 0x2fdc16a84ba97ef)) (q (w 0x2fe61d6830897ef 0x15aa516ca2d17ed 0x175c2e98a2d172e 0xb0c15345d397ee) (w 0x28b616185ee8baf 0x2e5e0bc81af03f1 0x1be25fbc0fd0da1 0xe9c2b74bfb8a92)))) (q (q (q (w 0x2bde0dd8af697fb 0xa6414d803d0361 0x30061f785a697ff 0x1cf255bc3c1156d) (w 0xbe2601c54f0a92 0xfbc21e4c058422 0x301e10b82f887df 0x111a4e6c5231399)) (q (w 0x7840444a239446 0x60c0fe41e783ce 0xc0623583009813 0x293a4c7c27b131d) (w 0x79456e4a4f837e 0x81c10681769817 0x11b4235864a981b 0x303e1ac851c8c97))) (q (q (w 0xaa2180c46d0601 0x340bf4c118466 0x9cc13586009827 0x9ce081800884d7) (w 0x21124bac10b12e9 0x185c0bf4c1580d2 0x185e0e081fa82ff 0x128a41cc0631071)) (q (w 0x6240fe4c1788ca 0xd4c4964c1980de 0x1941aa8388925b 0x24ce1a989329837) (w 0x15b2290c6130a41 0xd2c28c4613876a 0x15ba60fc525183b 0xd3c28c4c21876a)))))) (q (q (q (q (q (w 0xe9425a4c238a4a 0x12c42438b1c984b 0x309e4aa890f096a 0x22fa614c3970f65) (w 0x27ba615c165121e 0x305a4f7c30708ea 0xe5c4874395872a 0x91c1228816872f)) (q (w 0x305e27a8afc848b 0x30b61a0833b0add 0x2a1a617c9951005 0xdbc4874a878032) (w 0x30ce08b84ae9863 0x1d2a1efc3df0b2d 0x13dc57d45978a8a 0x26ec21584b0986b))) (q (q (w 0x30e62c88896986f 0x12c4259842d1639 0x30f62cc85f09877 0x2ae63be8ab90711) (w 0x2cc249ac2851269 0xc2261fc1a915fa 0x31062b6884106e6 0x12d2621c8d70fa1)) (q (w 0x122c08b8c4591ae 0x122c46b4c47890e 0x15f2624c4b3096a 0x1a2c25e857907be) (w 0xf7e2fd86010c2a 0x15b22fdc59b0be1 0xed44a946158a46 0x254e1f68c408d17)))) (q (q (q (w 0x1132625c40f095d 0x251a226c58f014a 0xbdc49a82f90516 0x12c4618898c926b) (w 0x12c24a3c4770966 0x1345584c318fd6 0x1462626c51d111a 0x2d02627c1d503c2)) (q (w 0x16c0444b41875a 0x314e12685ee98a3 0x314a61fc20f187d 0x30c0044c5384a2) (w 0x315e1d988ba98ab 0x316627983b30add 0x12d24c4cc571311 0x310625989491882))) (q (q (w 0x30ea62dc4fb0611 0x9fc5b44c3b82c6 0x317e19d80e898bb 0x1b92630cc0702ed) (w 0x1d92370c6e10b26 0x213a3d7c7af107a 0x6f44d8483d8366 0x318e56784a09363)) (q (w 0x128c20983930e85 0x13d45fe43938942 0x319e03781fc98cb 0x1b9a58ac06f1629) (w 0x16e45f24c6992da 0x15243734c6b8df6 0x178e23285e298db 0x2f22637c5b91061))))) (q (q (q (q (w 0x77459c4bc9837e 0x1bc0ff4b3983ca 0x128420986b498e3 0x14f439f43938726) (w 0x2df450446b58a8e 0x1adc5044c738dc6 0xe4c63984710eee 0x153c2a6873a8727)) (q (w 0x31d610381fa98e7 0x1c4c35d4c778366 0x2f435c426f84de 0x1c4e2948c1c8d77) (w 0x17ca4f8c9f10a25 0x30764c383090a5a 0x152437d85230df1 0x31c62a4c798a86))) (q (q (w 0x1c0e48a8a98f7 0xb2c5db4c7d847a 0x153c2a1873e98ff 0x320e27d856e9903) (w 0x1bda642c0470225 0xb6c5db4c8796b2 0x314610d8c50976f 0x44a09dc05b0275)) (q (w 0x4da644c003000a 0xb6c09d4c8b80ba 0x323621780f08277 0x323e23e80b3026d) (w 0x4e2648c0b101cd 0x16b2649c0b105b2 0x88463242838506 0x88427d8bfc8b5b)))) (q (q (q (w 0x325602b808698cb 0x54e0a581530d51 0x1d0a354c437026d 0x15f264bc70d04e2) (w 0x1bea64cc22d0782 0x7944274c9b8a46 0x78c09b4c9d8ad6 0x15c00441e385be)) (q (w 0x1422650c085193f 0x4042fe450983ba 0xb545dc40ff81fe 0x32963f78b349947) (w 0x329e17b821f1471 0x29e234dc69b1015 0x5d4113480b85a2 0x5844e34a7982e6))) (q (q (w 0x2a5654a86aa9953 0x1bea1c8c3910df5 0xafc6034cab8a86 0x32be2a686f6995b) (w 0xbd2658c9791219 0x54435c4cb38432 0x1ae40a286d0996b 0x32de2918a04828b)) (q (w 0x1b8a05bc099016d 0x11c43a246e388e2 0x1b8c3bb4cb98dae 0x32ee5d5856c8dc7) (w 0x53e355814f0d71 0x271a65ec2810f9d 0xd4c49249c782b6 0x2e762a68b9c997f))))))))) (q (q (q (q (q (q (q (q (w 0x328a660c15b0cf9 0x148c5ca4ca382ea 0x24944468ba0972b 0x1da4232803e9987) (w 0x28ba662c7530eda 0x120c5a282a912ce 0x56c4a849678216 0x28be084845492a3)) (q (w 0x32ca0e1c1c30a39 0xb541874cb385aa 0xb5429585a9061f 0x87c27a884e998f) (w 0x7841134cc982e2 0x55c4bc82fc9997 0x164c2098a3c999b 0x1da436e86b30e96))) (q (q (w 0x153c66246b38eda 0x11c45be4a3d8a9a 0xdbc0f346b78d6e 0xe20f3c5350a66) (w 0xe604280890676 0x2dca1b7c2d31049 0x174c651453386ce 0x20960ba8cc68a6b)) (q (w 0x2eca11fc019047d 0x5d45dc4b73813e 0x2e461f28b9096fb 0x309a5d9c3051869) (w 0xb344b34bb982aa 0x2f565ea82aa92cf 0x12820a5c14b0f05 0x294235bc4a50d6e)))) (q (q (q (w 0xdb4469478381fa 0x17bc1f884950606 0x283c5b54c278be6 0x72261ac8030be2) (w 0x74c14c4ca383aa 0x2084341850683a7 0x1a0e20c86b88a0f 0x10f2186c30d0ded)) (q (w 0x1b92663c4b51292 0x243c25a46e581fa 0x12c421689ba999f 0x26ee0f2853a885b) (w 0x334636e80fd0ea5 0x1b9a669c4770965 0x6044094cd58416 0x335e11b80089027))) (q (q (w 0x1de43b3854b0e7d 0x1d9e2c986fc8e7f 0x17043bccbe50df5 0x1dd42a2876c99b3) (w 0x2ca659486f88eeb 0x1dc63b885450ed1 0x7e22cbc5970e99 0x5dc0ed85271652)) (q (w 0x205c109827d1076 0x2e7466c88b50dce 0x1d3644d827d8b82 0x1b5c65c869f148d) (w 0x1adc2a5866b0e2e 0x152c39c46b78d66 0x152c3a247398eba 0x1ce435986b70ebb))))) (q (q (q (q (w 0x1ddc3718a368d67 0x2a0441846b78ec2 0x178423886e08dc7 0x17e441846e18bca) (w 0x20c23b0c1fb0a1e 0x6240b5876100d6 0x794429816b0dc6 0x2e7437382f11076)) (q (w 0x9f4177874d1102 0xe7c01a46e399b2 0x2ec428783850ac2 0x8fc03981cb11d6) (w 0x60441f81f90d9a 0x56c16782d302ee 0x170426182f10dc6 0xbbc5ce874d0dce))) (q (q (w 0x315201accd904fa 0x7f43668265047e 0x7ec28785f88dc7 0x13fc18283d08ec3) (w 0xdfc08a856f0152 0x130c061851d06a6 0x1d840fb806d0012 0x1adc37181890d66)) (q (w 0x94c429851f055e 0x170441d81e505c2 0x1ace616803687a3 0x624359826301d9) (w 0x94c1e8840f0dc6 0x20ec0f282e1048a 0xd40b081571102 0xbc43a686e70b82)))) (q (q (q (w 0x4fc5ce827d05de 0x6cc130403599b2 0x22d440b8b8302ee 0x2eac33342618426) (w 0x2c7c475807311ba 0x1b3427d82a104ca 0x60441f884f03f2 0xafc51c85c11026)) (q (w 0x5940af826105de 0x15ba130c21302ce 0x23745d58263958e 0x1b34287823f00e6) (w 0x2e1a1e8c1f903fa 0x13fc47783051082 0x1ace5d5856f0c42 0x1ade2f2845f169d))) (q (q (w 0x214c1e886b31061 0x1704440883b03ca 0x84c130827d05de 0x57c0b281670dce) (w 0xd65ce8cd9006a 0x1b9a130ca950de9 0x14fc37d427d973a 0xf4646f817685df)) (q (w 0x1ace65e86e70426 0x86417c87490dcd 0x2e7401a8cd90d66 0x1b8e30c86e6806b) (w 0x1ffa01ac5bd0069 0x151438e474985a6 0x151436f474d8e3e 0x15143aa46df8dba)))))) (q (q (q (q (q (w 0x170c01a47778ea6 0x14640f98388806b 0x204e2348b9e8fff 0x1db2475c5470e75) (w 0x2bd45c2475d8eba 0x1de445ac8b50426 0x28de01a82c304fa 0x1ae436881410d55)) (q (w 0x2a0659781f88283 0x1e8258fc20b0302 0x1a0c37f4b2f88be 0x2d3e10582fa8d07) (w 0x2fb25c1cbf70de5 0x8fc29186151762 0x60441f8b1f0d9a 0x1acc45a84c30502))) (q (q (w 0x2bd426e85bd02ee 0x1de413e81eb0426 0x301a01ac035146e 0x170401a423f85aa) (w 0xa060c086cc806b 0xe226ec0630c2d 0x1bb201cc1fb03b2 0x54435e41d9996a)) (q (w 0x104c5ab46178e2a 0x1af61a98a688d67 0x178e23289a10bc5 0xaa241fc4670cad) (w 0xd4c39d48b599ae 0xefc22f8938946f 0xe2249cc45d08b2 0x4e258fc06506ae)))) (q (q (q (w 0xb44c3813b1332 0x55407349998056 0x2ac4cc4b858156 0x2e1e0e08c0e9333) (w 0x2e760df82370559 0x19b4321878b12fd 0x15644ac497f8ce6 0x15664bf84a50aba)) (q (w 0x22d22aec48308ad 0x21cc0734959859a 0x9cc56c487381d6 0x2e7e016808692ff) (w 0x1b9c37c8a9d1741 0x1bdc003854d0a8a 0x170c37b854b0dde 0x1cb42a2872e97db))) (q (q (w 0x1cf42a2873a8e5f 0xc2c1a2837b14ba 0x194c3ed8a1b0886 0x301e1e084a10cd2) (w 0x1b72616c0630c15 0x331401f895908ce 0x15243a587690826 0x1b9c2e1854d0a9e)) (q (w 0x7c44294c5597da 0x33165ce8008997b 0x286c2bb84cf0ec9 0x19ac32986a70a0e) (w 0x164c1e084a10cd2 0x165c3ba877108ca 0x336e20985968a0f 0x263c00045078a0e))))) (q (q (q (q (w 0x3dc00788b5055e 0x194c48d8a1b01f6 0x19a432b83c10c86 0x165c3b886df0ce6) (w 0x1b7a000c2590942 0x3314397800108ce 0x256401a8c5517da 0x31545f68cc50a0e)) (q (w 0x2fb462a8cc519b6 0x637985bd0b86 0x1be2007cbf50dcd 0x296428b40f79086) (w 0x7041ab806d0712 0x145e428830881f7 0x28f2140c20f0501 0x75c5be48438826))) (q (q (w 0x178a4accb95111e 0x263e3b68593056a 0x130c4ac884316ad 0x3c00086e70a06) (w 0x234a51ec5bd0ef2 0x22e41c2830306d2 0x315626585c894b3 0x19b4329878b1436)) (q (w 0x164c23284a10cd2 0x104c38e87210e46 0x1a9c436857699b7 0x133c56784a10cd2) (w 0x19a463144cf8782 0x104c2678a1b0ca6 0x263c39644cf8de2 0x1bc466d8413099e)))) (q (q (q (w 0x637e8001006a 0x83c0c08bb103f9 0x283c0bb835b099f 0x263e29185131302) (w 0x263c22f883714e1 0x2bd42918513068a 0x1bc420980f70002 0x130c3bc8a3d17da)) (q (w 0x9ec46d40018b86 0x62de8000906f 0x28f6107818103f1 0x2e52000c0010de5) (w 0x2af25d8c88f03ae 0x22d25f6c051000e 0xd439749dd93ba 0x33761ac8abc98c7))) (q (q (w 0x1c0a5cecb9d198a 0x318c2e18b9d0a9a 0x1c0e01a872d0002 0xa0445489df0559) (w 0x1c55e804b00a2 0x9940c08cbc98c7 0x287415682670366 0x243b882370142)) (q (w 0xabc3bc870308ae 0x1dc265ec00113ba 0x32f422f89a30b26 0x318c3ba89dd055e) (w 0x318e0008779001e 0x22d645a8bed0555 0x15aa5f6c00719b9 0x9940c981a11246))))))) (q (q (q (q (q (q (w 0x115c22c80a10a1e 0x28744d1826708be 0x64e11b82ad0b26 0x240c9854d0ed1) (w 0x15343b641938dce 0x22d41578bed0326 0x1de46318b9d0dce 0x5da0c9c7030002)) (q (w 0x164c4d141a19152 0x22d63b887750e07 0x165a0c9c5c30325 0x248e0c984130b86) (w 0x170c209854d0e95 0x303a0c9c1930dce 0x248c0c98cc5037e 0x1cb20c9c0010986))) (q (q (w 0x28dc28949238a9a 0x3c291854d0a9e 0x130c00087790dce 0x17ac6174a378326) (w 0xc244428c8297db 0x116450783c906ba 0xa040048bed08ae 0x170c5ce8177041e)) (q (w 0x28dc57a89dd058e 0x64e3bc80010326 0x330a1aec9230dcd 0x15342a7873b06a6) (w 0x2d1a491c6e70986 0x28de22b8459079a 0x1da43b682b50e05 0x28dc22f854d0e3a)))) (q (q (q (w 0xd74373800f1246 0x1acc01a80010326 0x147c22f8a3e86bb 0xd4c491c51308b2) (w 0x1cb4397854b0e4a 0x1cc439987350b26 0xcf407647338986 0xc24442892f0682)) (q (w 0x2405083c90136 0x1cf4497c34906aa 0x1b2e2a2854b0d96 0x1b242a3892f0e75) (w 0x115c22c86cb0eca 0x287422f826704f6 0x1dc43a682b5116a 0x152c38b46c98eea))) (q (q (w 0x31541fd46cb8e3a 0x18ec31f86530f16 0x1abc0aa80ea8e77 0x274c10082031082) (w 0xca432586010e76 0xf2404d86f10612 0x1b0400483cd0142 0x80e1df854b1972)) (q (w 0x19e425e886f09dd 0xc2419483010cee 0xefc10180090792 0xad438185930aa2) (w 0x9e413d8b770d96 0x1c0c50e826704ee 0xd641a986cb056a 0x267c28185931246))))) (q (q (q (q (w 0x117c4d086b68407 0x3ec28984590a3e 0xad42a5874106a6 0x130c10187210ed2) (w 0xe12101c7330d92 0xf9c1e6888504c6 0x147422c800903e6 0xd4c07d8ab108ba)) (q (w 0x80c3b6854b0e8a 0xd7439984c30d92 0xd43bc80010326 0x92c53140fb8d66) (w 0x130c4ac8bf48407 0x64c373877901f6 0x225c4c08a9284c7 0xcc419a80ec8603))) (q (q (w 0x115c18080f68653 0xc06000877901f6 0x200c4ca8b2916fd 0x1d3436f89850402) (w 0xcd622f84830e5e 0x148c28983531061 0x1bc42098301066a 0x64c07d82630b86)) (q (w 0x43bc80350986 0x3ee47587648003 0xd0a000c5bd0001 0xe12017c4fb005e) (w 0x141c3bb4193910a 0x11c436a42638b86 0x1fcc36f43018e6a 0x25b410087750e5e)))) (q (q (q (w 0x1340848bf50dce 0x20d451d4335800e 0x1d3439786df0b26 0x2408287710eea) (w 0x98c3598645066a 0x2bfa131c001006a 0xfc3a543358782 0x15342a787530ed2)) (q (w 0x111c370875a86bb 0x2a2c1a2851f055e 0x1b9c0df851d0a2a 0x19ac3ed869f06ba) (w 0x40c36c84a10cd2 0x221c28180f30012 0x98c2e1874f0986 0x444389d70002))) (q (q (w 0x21aec2630986 0x141e13184c3110e 0x1cd2300c8430de1 0x8ba19ac731066a) (w 0xa6c14e8279039e 0x19cc321860705ce 0x178c25087030b2a 0x1c042c282b508ca)) (q (w 0x23c0798cdb066a 0x1d845c4422f8de2 0x13aa13cc1f703e2 0x274c14e85c9039e) (w 0x1a8c32186070f16 0x145428f85e10d4a 0x11b4235826504f2 0x1fd44d1826704ee)))))) (q (q (q (q (q (w 0x152c2c982b50e6e 0x1d4c3ab875b0e32 0x1804373822f0e52 0x140c26180f304b2) (w 0x274051877904c6 0xd41ae85070012 0x73e35985c30002 0xc04117c2b70e05)) (q (w 0x1c5439887350daa 0x9e615c8a3a84ef 0x20d436b8b2f1345 0x9e436e86d30a96) (w 0x1e6c14e42798ece 0x147422f81af0942 0x20d43a283530f42 0x9e43b687230a96))) (q (q (w 0x24052810504ee 0x1acc261888701e6 0xd4131835d039e 0x301c2cb41cf8002) (w 0x1b7c37384670b86 0x41c3bb8bf50ee2 0x22131c0010012 0x130c0008263110e)) (q (w 0x246c1e0859684c7 0x1dc436f84670b86 0xa8c61342778eee 0x9dc2618523111e) (w 0x1de424d82630206 0x1acc0e7800101e6 0x1cf2131c0010c8a 0x3ee07d85450a96)))) (q (q (q (w 0x7c40bb8c5304c9 0xd9c49584cf1076 0x24051809d131e 0x256444385131546) (w 0x407b8523111e 0x98c3bc81cf0986 0x13c02385f884ef 0x17cc08282dc84f3)) (q (w 0x2a8c22780091302 0x148c4ac88870a26 0x73c131827701ee 0x43bc80350986) (w 0xdfc1ad40018b7a 0x98e65786e6839f 0x9de56c810712fd 0x1ab216ec3a7163d))) (q (q (w 0x5260a986d50292 0xe2c045802d064d 0x4fc418806b074e 0x126c328821503b2) (w 0xc06035860a82a7 0x401a85c302a5 0x2fe2000c77904c6 0x212c6478089005a)) (q (w 0x854616805700c6 0xcd61d38c1a82a7 0x21f21aec12511e1 0xab2235c18900de) (w 0x14f437d446d837a 0x1c0878abc899f 0x141e0fd86e689d7 0x16161838369136d))))) (q (q (q (q (w 0x229a2cac8350dd5 0xd642294597879a 0x6fc37345e391fa 0x2352322c5150c03) (w 0xd2c46a464b8692 0x234c29288d48cf3 0x230421186790fce 0x1abe44986e68d5b)) (q (w 0x1b9a359c6bb0de1 0x7e437346b794c2 0x1b063cc8bea8d77 0x1472364c3110fd5) (w 0xf2c4a046cb977a 0xf2e20f891d11aa 0x107e15c859310a9 0xca369c3190819))) (q (q (w 0x1b562b78343034a 0x12c236cc44b095d 0x6f453046e19496 0xbe442388608e33) (w 0x1b943ad472185f6 0x1ad42a0876e8dcb 0x1cc65bf856c8e47 0x1bd20a6c14d0d71)) (q (w 0x29ec3cf414f829e 0x1cee0d481768e67 0x124e18183050925 0x1cde3aa85470e6d) (w 0x15bc2b684f91241 0x1a661b686988e83 0x1d2e392854b0e59 0x1d3e1b6837311a5)))) (q (q (q (w 0x1cf23a9c22311bd 0x312235ac6b50e46 0xa2c5a7473d82be 0x1d243abc1770eab) (w 0x12d23b0c15714f6 0x58c25a47658762 0x2b6437a47678762 0x1db610a81fc8ed3)) (q (w 0x3a23b7c21518b1 0x26523b8c0ab018a 0xc0c4fc47998a46 0xe461c886ee8f37) (w 0x1d9241ac1d90de9 0x29dc0bb476582ce 0x53a421c80b1002 0x1faa425c13f180a))) (q (q (w 0x9bc17548618846 0x21be33e814e84df 0x50e35c81430da1 0x22d63768a990e01) (w 0x287a0a1c1430dd9 0x63452a48eb9362 0x246e21384b491e3 0x23aa48ecb5d0a01)) (q (w 0xa52139c9b104e6 0xabc56e48eb82ae 0x4d2490c2e70402 0x51c355492381c2) (w 0x2484175492f8da2 0x148c59288d29243 0x25b662981769283 0x4fc25a83b5125d)))))))) (q (q (q (q (q (q (q (w 0x204c31b867492ff 0xa6c31b89f48ceb 0x24dc1b489609027 0x1ba24c2c3a30ada) (w 0xe8c5a546b38d66 0x7942b6498f884a 0x268e10986e69343 0x27e62938c4f0ad9)) (q (w 0x12ba50fc0fd1445 0x640ca4a239196 0x28ee46588c0946f 0x28fe0fc8a8703f5) (w 0x2cd416182871091 0x6cc1468b34850f 0x6fc3654287850e 0x298e4c3813c94ab))) (q (q (w 0x21a2543c10b178d 0x1c067486983aa 0x24c3234a998006 0x14bc546409387ba) (w 0x253c0f0890687bb 0x253e21b80f08c8f 0x2a3607484370119 0x3a209ec0810279)) (q (w 0x3252095c4b10256 0x1c5c54abd80ca 0x73e1b281ce95ff 0x23ba594c41b0941) (w 0x1eaa198c3370662 0x286439443378312 0x2d2e6388b98965f 0x236a537ca6f0719)))) (q (q (q (w 0x1fee5e885930ff6 0x17a25a7c59311b5 0x17c22f4c5150a4e 0x2834200424d849a) (w 0x2dde25d86fe941b 0x27625bfc20f0dcd 0x2d3428e807b03e6 0xd9c1ad49d986a6)) (q (w 0x2e2e07984449713 0x2122562cac51171 0x13e43244b9995da 0x14b427b89628c93) (w 0x18542b689070ade 0x13e432485da920f 0xa2614485da8c93 0x13aa4b1c3331171))) (q (q (w 0x29b20e4c1c900a2 0x1c2a275c58f113e 0x283a385c6bf017a 0x8b440c489f8912) (w 0x29b63d586e69033 0x1faa5cec7d11861 0x2f1e25785e71176 0x11dc3f584ab1381)) (q (w 0x2fe627b856e97db 0x12ea0e3c1c9038d 0x9342ed41c982e2 0x9362b081770b46) (w 0x12ea2d1c3c10889 0x200c2f84c0782ea 0x17bc1ee84ba981f 0x16d448385d10ac6))))) (q (q (q (q (w 0x2b2c32645d18cca 0x16d42e887b315a6 0x17ac12645d18b66 0x2fd4382424d8a5e) (w 0x223c2b585b7147e 0x9340bb81d703ba 0x16cc2e885b10986 0xe7c2978b24849b)) (q (w 0x7242e8824d0976 0x148c59241c9980e 0x144c1b2892a849b 0x19361048ade8ba3) (w 0x2e22332c1c90ddd 0x325c3924705809e 0xd1c30d81b0920f 0xd1e0db8c748363))) (q (q (w 0x186e5e482351785 0xbea495c3a70ad9 0x6fc1098add161a 0x2b7e1a9845c95a7) (w 0x2c3603380250115 0x10b25c4c48b1915 0x1f225e1cae91496 0x1282013c027018e)) (q (w 0x5c07447c988ca 0x1e603c86a8980f 0x232354c4f50add 0x4da60dc05d075a) (w 0xfcc05c4c278156 0x30b616082aa8173 0x6cc15f820515b9 0x6e00d8322985f)))) (q (q (q (w 0x28de0fd8a3703f1 0x1d9a627c0a70479 0x31563f587678866 0x76c5734c639876) (w 0x22f45cc4c759732 0x2482645c1d503c2 0x6346384921837e 0x15bc1c084e698e3)) (q (w 0x2d2c0ff438183fa 0xb1c48a85ee9697 0x325e0df888e992b 0x2bea65ccc5315cd) (w 0x32f63f5848509e6 0x7f4273832f0035 0x6e27a81850d52 0x302e2b58c0b109d))) (q (q (w 0x1e3a5e1c1591785 0x15b42b4820109d2 0x25d64e289748f1f 0x330e2738a110715) (w 0x13b266dc5a51459 0x314c57686930a46 0xaa427682a699bb 0x1794282844689db)) (q (w 0x20f641e8c0a8a0b 0x2bfe0fd8aff00e5 0x258a605c285102d 0x100c52c49638606) (w 0xd9c4b044038b7e 0xd9c1c24961926e 0x234c285893699bf 0x142e47c889d0982)))))) (q (q (q (q (q (w 0x244e31d868f1225 0x21a617c886905ed 0x139a670c8d51181 0x2862671c5b9098a) (w 0x339620a84a5100a 0x139c2b38b5d0f45 0x12a41a14ce78b66 0x12ca1a1c4ab0fd6)) (q (w 0x1fc53144a992a6 0x148c40a407f805a 0xf2e21183ca902b 0x146e295851b061d) (w 0x3092531c1a30d99 0x12cc1d2806b11b2 0x10cc5c74ce9874a 0x32aa5c7cc25074a))) (q (q (w 0x27fc4f884d50ef6 0xe944a48767127a 0x30944878373084e 0x2fec67486e71876) (w 0x1b9a26acce90dce 0x16bc22b49f19956 0x16c42c185810552 0x16be10486e68b03)) (q (w 0x27fe0b8852f1075 0x139a674ca370dcd 0x83c544431b8636 0x18163028bea99d7) (w 0x33b620c80bd07fe 0x1304516850d0bad 0x33be2dc857f0b12 0x2742678ca010cc9)))) (q (q (q (w 0x14723fbcbeb0fee 0x225a679c3570382 0xe7c44288030bfe 0x33de020806099eb) (w 0x2cca626c3531899 0x24041db4b3382aa 0x18540d387bc876f 0x33e61a9877c9203)) (q (w 0x6fc0fd819b0f55 0x33f644e851499f7 0x2432642c0a31909 0xcfc4674cff8fde) (w 0x73a19fc0e701d6 0x40c09a41cf8096 0x4f6041813c919f 0x1172680c1610119))) (q (q (w 0x254a24cc4590932 0x2c840fc4953886e 0x2d8a590c231147a 0x2cbc393436b86d6) (w 0x122416585308e4f 0x2cbe2a086fa8a63 0x19425b1cacf0de9 0x1452681c13f010a)) (q (w 0x1d4c0a74d05837e 0x1a4c0bb4753827e 0x84417d4d07833a 0x338a685c1671a13) (w 0x13d454484e70a1a 0xffa686ca05030a 0xc13c4d0f817a 0x80c0938bd484f3))))) (q (q (q (q (w 0x344616185d71352 0x1df41c486391649 0x25741b48aaa8c73 0x92c15486390a66) (w 0x6fc58181fd0c32 0xe2a31cc2c3185e 0x11621b2c38d06ca 0xadc3804aab8222)) (q (w 0x12cc51287ea964b 0x334e1d187e519a6 0x27221fdc3bf07f5 0x5d45784d138546) (w 0x316e62d8afa95e3 0x345623b88d51685 0x168618285a1181d 0x15ba607c4130941))) (q (q (w 0x15743b444f989f2 0x87414582fc9a2f 0x346e49786ec9a33 0x1dea391c3750e45) (w 0x58468c477b860e 0x11fe23f8a0e9a33 0x258a507c15d1711 0xdcc2c249638672)) (q (w 0x178e41485e28b0b 0x1352414c2c119fd 0x2c9c682416382c6 0x298e0ce8a6289ab) (w 0x1ab2593c5b7177d 0xc0c3a746ad8746 0x2e260ba8cdc8e9f 0x100a5dfc27519d9)))) (q (q (q (w 0x77464544038b6a 0xbe182802e9917 0xeda00dc20f0035 0x5c401c43b7860a) (w 0x54e0aa81528073 0x20aac2cb18e9 0xecc01740018b8e 0xf2e21283ca805f)) (q (w 0xe21dbc307076d 0x4240a94039840e 0x81e0df85e882a7 0x14e20aac17502a9) (w 0x16042c745e983ca 0x163e0378c088b03 0x113244ac89507f9 0xb0c15488c319de))) (q (q (w 0x31d620987949813 0x1bfa66ec30d07fd 0x11b2676c6f518ea 0x2264374446d821e) (w 0x34763e68c0e99ff 0x347e37686f505ce 0x230a690c5b90619 0x284c1c44d238b22)) (q (w 0x57c2584a138efa 0x34561e18d149a4b 0x1bcc37f83c110f1 0x24ee0d7893a9a4f) (w 0x1b9a01ac5b70069 0x185c38d41818302 0x1bd459486fe8c2f 0x2ca601a86e88e37))))))) (q (q (q (q (q (q (w 0x5da694c88d19f5 0x34a453a4d2b8406 0x34b65ec81fa9a53 0xda0f1c1e30271) (w 0x34be07680eb02c2 0x28da139c2cd04e5 0x1c03941b7836e 0x2d046414d31800a)) (q (w 0x33fc37f4d338612 0x2d0419783b89a6b 0xee62b5856f0a5a 0x2e1269bc27113a1) (w 0x1e443b84d39818a 0x3cc1578a569a77 0x2a606280a89a7b 0x34fe3a1854b0ed5))) (q (q (w 0x2afe22c8abf08b9 0x35060a78a7b04c1 0x7d60fa84d70add 0x25226bc2b50fa5) (w 0x10dc51540318062 0x51c358409587da 0x51e0a486db0e56 0x1bfa0a4c20f09f1)) (q (w 0x50a27cc6b904f6 0x1e92358c2c3059a 0xfd405b46db8216 0x2c6205bc1390552) (w 0x12344b480b70206 0x1ac460288350286 0x39a05bcc0d027e 0x27c04c82a115de)))) (q (q (q (w 0x1cae03588328543 0x29fc07484370116 0xb345d180ab16e6 0x30343b48b190f4b) (w 0x4fc05b8c630056 0x5c460680b7194a 0x20ac3d681f8816f 0x1f4e0ce81a91626)) (q (w 0x28ae14b817103d6 0x2c6413b82a11485 0x1d54015889300ce 0x20aa13bc13f181a) (w 0x1e42a586f70d52 0x40c0158a2b01e2 0x4fc3aa87690156 0x1de203cc06b0dde))) (q (q (w 0x7f45ae8185107a 0x1bd413b8b1900f2 0x2213bcc0d016e 0x2e8c033806300f2) (w 0x6744a7813880f3 0x2c640fe81030156 0xa86606802b0116 0x2dc3b4827700f2)) (q (w 0x1e609f8c0d0eaa 0xac0b882a11601 0x1cac6068b19000e 0xb8a13bcc0d1746) (w 0x1d540b882771772 0xa8627586fc84ef 0x2dc09f827700f1 0xd7c5a9883280f3))))) (q (q (q (q (w 0x1b6c1548099141e 0x30140a18103000e 0xbe441a40b7827e 0x20d4160814484ef) (w 0x1f4c0bb42c18dea 0xaf415f82111a16 0x20c215fc29703d6 0x224c3d6806b1512)) (q (w 0x3da275c29703d6 0xb1460684eb030a 0x1cac0fe46a99492 0x292460684eb0d52) (w 0xb0415f8143058a 0x2dc13b42bf8d62 0x3dc47888390012 0x20aa05bc2bf027e))) (q (q (w 0x2de05b8277842a 0x1bec5e4818d17c9 0x26cc10a81030012 0xafc05b8ba314ae) (w 0x2dc6028142816f 0x2b8205bc13f057e 0x203215fc2110eaa 0x184c0bb8c7700d6)) (q (w 0xafc3b4817703ca 0x29d2160c13f016e 0xed40fc81f51a26 0x20c43d688931486) (w 0xa5c0f58833101a 0x2e3c5a941f59072 0x2220fac1f509d7 0x91c0fa436b86d6)))) (q (q (q (w 0x2dc15f87690582 0x31dc1b541f5827e 0xb061d28b5300d6 0xb040fa8ba31065) (w 0x4fc05b82bf0ed2 0x2dc0b9807883eb 0x8540b1880c80f3 0x2dc15f876903ea)) (q (w 0x2f620fac079027e 0x303415380090c36 0x2e8c4d98a8b042a 0xafe14b81eb0f5a) (w 0x7d403c8a491056 0x1f6447880f68583 0x2f3419f436b842a 0x1a4c09c805d0466))) (q (q (w 0x8541b581350552 0x2dc09f80b10582 0x7d452489b1057e 0x2f2c0f342c180f2) (w 0x16c0f48bf10c9a 0xb0460681770366 0x292415f813f1362 0x233a0f3c1f500f2)) (q (w 0x745e441e98156 0x2a2c576800901ce 0x20ac14b81eb0f5a 0x29244d8821500fe) (w 0x2e8c415407f8162 0x1e944da80d4857f 0xb45998c5d161a 0x123c4c389531682)))))) (q (q (q (q (q (w 0x2d0458642c18162 0x25a453f85a50012 0x2c403f82bf0582 0x279a03fca491362) (w 0x2fc40048067004a 0x26c403f8c0d02ee 0x1e40fa8a4903ce 0xeda03cc13f016e)) (q (w 0x23541d28b1d076a 0x1d0203fc95516ce 0x263c51141e79646 0x1b440a188fe83eb) (w 0x13ac0a142bf8dda 0x1ae413d82be8583 0x308437d427b8dda 0x13a4100855b125e))) (q (q (w 0xafe2e582e505ce 0x2fdc52087df1161 0x8b433a436b856e 0x1f6c5c58a42876f) (w 0x27d42a1869d0dce 0xa9c2a187ac89d7 0xf0437584eb055e 0x111469e89f489d7)) (q (w 0x150c331869d0dce 0x8ac69386870d4e 0x16fc37883c109d6 0x16cc37f83b70dd6) (w 0x1b4446586f308be 0x16e437e86e91496 0x1bec3f587010b82 0x2b4c41944eb9056)))) (q (q (q (w 0x84c2b78bdb0956 0xf0435086b88ab7 0x16fc3e286f102ca 0x156c373854f0dde) (w 0x172c20786ed09d2 0x1bac43685cd057e 0x1b442e086e9076e 0x190c46586f31496)) (q (w 0x27d4351878b0d4a 0x16cc37f845f0dfa 0x1fac38084eb0b72 0x59465382fa8b4b) (w 0x99c69a82750d72 0x331a309c6ff0dd2 0x153c37783a30b7e 0x84c3cf86e7050a))) (q (q (w 0x219230dc2f705f2 0x15bc2b684e90a3e 0x1a861e086a08ceb 0x186c0b286b9139e) (w 0x169415782b90dda 0x21b41db86eb0c26 0x1bf427585b30dfe 0x1bcc2e086e90b72)) (q (w 0x1b443f587011196 0x84c59f44eb9496 0x117c25586750b4b 0x1bfc27586f70e02) (w 0x186e37e87eb10da 0xa540d48bdb1061 0x186c2d282fb11be 0x1ae413a84eb0dee))))) (q (q (q (q (w 0x2dd230dc6e90dfe 0x19d636886ed0286 0x9d433a861b05dd 0x1c04525845f0d72) (w 0x21b437f84eb0dee 0x186e37486fd0fd6 0x5da33ac1651269 0x19d415e879f17d2)) (q (w 0x20c233ac16512f6 0x103c09f86a98f8a 0x19d4376896f16ea 0x186c29f86fb0c26) (w 0x117c37483b70dd6 0x1b4438088cb0de6 0x1bfc27586f71496 0x186e37e87eb10da))) (q (q (w 0x6ac1408c7b01d9 0x1f541008bdb09fe 0xc2448783f312fe 0x9ec15f874f04ce) (w 0x1b9c37d86430f16 0x20c429f86a50d46 0x1bb415c89f50a9a 0x1bfc436861b006a)) (q (w 0x1c0446586f308be 0x1bf452586d10fd6 0x3da13dc4eb0dee 0xc241b983670a26) (w 0xa0627584c307e2 0x218c2a587070ddd 0x13ac37b8425086e 0x16dc13d42bf84f6)))) (q (q (q (w 0x19d627587788c37 0x1ac637b8b09167d 0x2eea383ca550dcd 0xdae375836b0782) (w 0x19d415f84eb0d51 0x28dc2b182548d53 0x295468281e715da 0x153437387ad0c92)) (q (w 0x1bdc2618a4b1196 0xa0430d827b09d6 0x1aa42558675057e 0x1ba407b836b052e) (w 0x117c37e827b0c36 0x1fac38088cb0de6 0x79e2758a4b0da2 0x252418442558b62))) (q (q (w 0x13ac418427b8e9e 0xa041d1827a8503 0x1ac213dc25509d6 0xabc28586cb0a1e) (w 0x117c52385e50dd6 0x292c36887011196 0x234c1b986710a3e 0x12ac3f584eb04aa)) (q (w 0xbc451f855a8503 0x23fc28586cb0dda 0x1c044658613037e 0x190c09f8a4b0da2) (w 0x153437385bd0d4a 0xdcc33886f70502 0x1fac275825511a6 0x24ea14bc1e70956)))))))))) (q (q (q (q (q (q (w 0x2fdc3f0829d0a16 0x181c14b86eb056e 0xdcc33882810d4a 0x232c37988d30a3e) (w 0x13ac52586d10e02 0x9ec25582550fd6 0x31ac12ac4eb1062 0x14fc64d427b83ce)) (q (w 0x1fac4c986f701ee 0x111a140cbe50df6 0x1bb407e82e90cba 0xabc37986d10dd6) (w 0x130c2bf8c950bde 0x824109888f02ee 0x1bdc2a686e703e6 0xd146698201027e))) (q (q (w 0xe2c30a89010a46 0x20c41d188b911ba 0x11dc244848d08be 0x1faa140c7790502) (w 0x5cc145890f0062 0xc62448485091a 0x1c3a14bc8bd0df9 0x16cc14042bf8a96)) (q (w 0x9c43c7436b950a 0x3bc12780e886e7 0xaac64282a6849f 0x142e67b808a89d7) (w 0x1b9a2adc52f1175 0x83c60b457f9746 0x1d6441b86c48c37 0x3da324c7470e52)))) (q (q (q (w 0x19d64ea865d8b82 0xaac2e182790225 0x17040ed82cb1516 0x76e33a848d08ee) (w 0x5d40ed85b715cd 0x16dc57241db8596 0x1aa40ed86b48d53 0x1fac1d48b3683b7)) (q (w 0x2df4297836b090a 0x16f4165867503b6 0xdae0b28ae883b7 0x2902242c77b11a9) (w 0x16f61e08a190caa 0xaa4155823510d1 0x10c42d9893e8cab 0x15541fe442b8856))) (q (q (w 0x2fe2218c6530c4a 0x17ea33ac309110a 0xcc418445fb891e 0x23e428e46a99252) (w 0x185448082248d63 0x1cae03786e68d97 0x232a3a3c7b11485 0x260c4b8477b8ece)) (q (w 0xaf453947a58a46 0x1f4e1ab8a5c8f5b 0x20d23f0c593156d 0x27143d04837806a) (w 0xc145bc83c70222 0x197403783368f43 0x150c373427d84fa 0x15e41e08ac2866f))))) (q (q (q (q (w 0xcf43e2465d8afa 0x1b9a27ec4fd09fe 0xd432848399832 0x311c51884b090cb) (w 0x5360a686aa9177 0x4d245ec6570de9 0x21da040c0830102 0x9fc6484877802e)) (q (w 0x3a41f6813c84ff 0x774043839b0166 0x10e2467c9e700b6 0xa0c01180b3062a) (w 0x233c0bb8187004e 0x942e1876904fe 0xd409f886500d2 0x2962013c0c70b6e))) (q (q (w 0xc2354069910a 0x9e0138836818f 0x1261ab80490a31 0x61e050809d15bd) (w 0x9fe001806d0e31 0xc565218aa714ad 0x10e65348aab0011 0x1402235c17311a1)) (q (w 0x21da0d5c3410356 0x157c2f04341874e 0x26ec28a455f85ca 0x135626a853a8e33) (w 0xe5e25983970961 0x71229dc1af053d 0x14944fc856d0ffe 0x7161cc8c1f0696)))) (q (q (q (w 0x130a41bc6630885 0x84c30c8d2d0f5a 0x28da432c1bf1126 0x25ec39d48938b66) (w 0x1fa39dc2fb11be 0x6fc26a407f82ba 0x233e2098ad089ab 0x30dc23a8c431195)) (q (w 0x23fe6268cbe91a3 0x2df2254c4a90f89 0x339a1eec6cb07ba 0x31c4422838d0a22) (w 0x1bc58a8321031a 0x21246888b068a23 0x1b2e01a81bf1612 0x13d40c2820f0701))) (q (q (w 0x7400b87aa8703 0x24d613a825e925f 0x74401d80550361 0x2084091829d088e) (w 0x343a01dc6110c62 0x6fc48a40558832 0x6c60b283968247 0x2bc20e8c7990499)) (q (w 0x29ba126c1b303b6 0x2223c38d00a2 0xe2a0c5c1890316 0x1852308c1fd0042) (w 0x26040bb41d183a2 0x1846308856e9277 0x2f2249fc313153d 0x1f44525494f831a)))))) (q (q (q (q (q (w 0x59466747d192a6 0x2d0c1c58bec92a7 0x1ef44d781f30666 0x1ef61828615111e) (w 0x234a4b7c563147d 0x130c29187bd0b6e 0x214618188508f7b 0x23045e383f10b4d)) (q (w 0x46c4fa49718746 0x2dec427411b823a 0x47601a8213193a 0x10f24bfc48d0961) (w 0x10f629189af11d2 0x260e55d8b970531 0x26c6116862d0c0e 0x1112249c2d90925))) (q (q (w 0x20221fcc49d07f2 0x1b1a222c46108c6 0x7b414c4461996a 0x6a0f6c22d1576) (w 0xa5450a83810b7e 0x5aa0aac4c502aa 0x2f4c5814463824e 0xee468680fa8d8f)) (q (w 0x6a42b78afb110a 0x3024128859b052a 0xbd4617828d006a 0xb0c5d18add054a) (w 0xee61618ba31056 0x18ac32c8d2107fd 0x1bfc374841904ba 0x8ac3d88c670d72)))) (q (q (q (w 0x99c0fb83b9101e 0xa343788add037a 0x1acc16182f5185e 0x30220fbc5bb006a) (w 0x67415281770b3a 0x7dc0fe43b99a0e 0xbd46178add0772 0xbd461787ef0586)) (q (w 0x167458241f78586 0x82c10281770f5a 0x7de16181f70426 0x2d2a1dcc2c30d95) (w 0xee440681bf16e2 0x2c0c0df82a71516 0xee610981f70586 0xee409182130d69))) (q (q (w 0x7c431c820b02ee 0x5dc1dc891503e6 0xe321dcc2130416 0x5aa2ddc1fd09ca) (w 0x14cc09385bb00d6 0x55434982511186 0x6fc3f782f90b8a 0xbd401a82871732)) (q (w 0x16ee16181f70772 0x5dc65e82511185 0x16ec5ed81a90b8a 0xa1c5cc81bf0d8e) (w 0x7dc1dc82f5006a 0x32f446145bb8586 0x1bf445e87368c73 0x1acc0b58c59186a))))) (q (q (w 0x18e4361813f0de2 0x944461845f024e 0x1fbc17c81550d26 0xa1c5cc81bf0d8e) (w 0x7dc1dc82f5006a 0xa1c2e285bb0586 0x5560fb80350772 0x7dc0aa81b315e1)) (w 0x14d43844155806a 0xd457881bb02aa 0x7542cc8b7a8377 0x7de16180350f72)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035928528602734689),(7,15705358510),(13,72846304045474638944657577),(16,128106460790951),(19,1008920128266493985),(20,65289410570967669760229511),(23,72845750544066088493457553),(24,76472860120860096462061721),(26,1581239),(28,52896887902249042893193350),(29,4649849668905177246855952763819621033412083729),(31,19109802627395240610011181250073182240),(36,1062978718636040331),(42,12618117929805699014681),(44,58337054090517623562469515),(52,614091105900292572029103235270),(60,102816082436129),(63,123709487816849),(64,63173310847859545213141137),(72,32039633624114613744893962),(73,28110587807869520008265734),(74,1085495068377948360),(84,64987511238522682488291475),(90,65289853400927223210492040),(91,842269347787448353),(92,995394484165582994),(96,1058466323049701515),(99,8634008573885799587975),(104,117659959230615),(105,9003105586046356021395),(123,1917158),(125,15705358542),(127,1824007880823758854),(136,102265051635847),(138,119859250954395),(139,123709286916303),(141,114852565094406978030247963),(142,623996742093032378955101233304),(145,1103511113872875695),(149,557138306314228841378277933192),(152,66801121396443998319747208),(157,76472675437228434505547921),(158,66498631664601462463430801),(160,85772108693537),(161,105563586494497),(162,85772108308513),(163,1008911880117420065),(164,1121528812326477993),(165,4612122915974116999197),(166,83572547919905),(167,123155504037921),(169,72845861093901949281116299),(170,1139528366422450351),(177,123708950913169),(183,222104838832168),(191,14352026281799475060742),(192,100616656707630),(195,1058466322848080019),(197,824254950284402785),(201,1085484072322023622),(208,6899893027718841974926),(213,136355549880457),(214,1058459725509836934),(216,1013430876330533017),(219,71032878224385271357874344),(221,9335142490067554492589),(225,1058470170803527819),(226,8892389103253648261258),(227,73148646149317538956542123),(228,1139547611097399503),(231,119860794843279),(232,1139543212648005808),(233,11585046203638290464813),(236,105563317608481),(237,1139534413333717165),(241,5111711971772808855189187672096916),(243,133056008265928),(244,56826413324833400894414988),(246,6369444173129812637842476311650351),(250,616566985831266862540575596744),(251,76473524077542662173188248),(257,139102986346675),(259,76170997623352613364146330),(279,2535600816706162261670368614023197),(284,1094477526070542490),(287,1139516820207960209),(290,1085473625216540847),(294,9335142496114465693869),(295,7969808679346279465096),(298,132506252452040),(304,123155772473377),(305,1884334),(309,1842038771873669164),(311,96723215973969593341706272),(313,9335146978822566682758),(315,128654740152465),(316,1035945575932190859),(317,15101305032),(318,113812004331655),(319,8486434621845811880075),(320,139103657795805),(321,65288746528717261354746001),(324,9187577554574280925337),(326,136902151184556),(331,1139547610761625714),(336,74962403881174953736159346),(351,126456051654710),(352,557135586673924122975054995489),(366,1085496716705276043),(375,1966183),(384,1085481321395208337),(390,126457662332999),(391,1139544861915488429),(394,623992811276126011666770133146),(397,8560329705973458714759),(404,7416487435122425118868),(408,1058466323519627465),(410,1085487920612253835),(411,1425521),(415,66800678634040638034854036),(416,1085481319784390791),(417,76473118393306922014220424),(419,1058442131310518414),(430,76473561115163589048770715),(434,113813212414094),(437,1085491218744877209),(439,1085473624679514269),(441,596758433233301089616807780384),(446,8892393620597305336007),(448,8892371099300633370793),(456,131955220553809),(457,7140032177226189398194071995605024),(458,106390084321065885076029457),(459,1013430876330262681),(461,116562259992721),(468,132506252378321),(475,37783396492986988307603485),(485,9335110970919221928151),(488,869291496649851040),(494,5132063721132262641663872142262416),(495,61479310120983581885907971940762877992),(503,9150688561780017922200),(508,856683826994317094600625569815),(509,1540347076943732806),(513,72846414689911934054695119),(527,309521584070553915114117136413),(533,9187537018329411272911),(534,1085491220019675289),(535,136903761952921),(536,1022573837773095336522956595222),(539,14832836817),(540,8117553791813754781834),(541,1117015867454570648),(542,76473708761182572614697112),(543,1013430876330262673),(546,1747449987975569480),(547,8634058125027579355278),(548,4219253764885110406635521900691482),(550,9003105606939358675099),(560,1008889883777048600),(561,8265136729060617158800),(565,1080969475833340048),(566,986391134678147211),(575,9335169527061702992077),(578,8892389116998886039767),(585,67708000341195045775777949),(588,76170591763467142023053466),(596,8892344067807264506016),(598,69521536640073127620591777),(605,139104932995244),(615,1966187),(618,9298240006267967332527),(619,37782916774043986778521632),(622,1058442681200550027),(629,8043627195683057139855),(630,8633923006042299809964),(631,931039717331005828323848421448),(636,136349642924089),(638,74961998034796980729086112),(642,940939006552453628518105317402),(643,96768432914478),(644,139104395698349),(645,4219246330294658346999938901188744),(648,1058472919918043271),(651,76473708761179823500034248),(653,626471110792823555704424341674),(656,33853944816841031007174696),(664,1139534414541709485),(665,128657693171867),(669,1414224295198343194),(681,37783396492999085485949016),(682,93696068076206599713513494),(684,36574175444400737622622240),(685,9335137995814782705837),(686,1139531116342124698),(687,7708107968795989421022639869624376),(698,1022601344229814078840305811543),(703,1058449279075876910),(704,73450582456313818746601626),(706,1090001416650145997),(711,932341891634372743),(714,1135009371148263485),(715,990912328974688403),(720,1139547609620979900),(721,12765664863547799822362),(722,132504104607847),(724,9150688575525389566132),(726,1085494517682217105),(727,132503030833198),(734,284754017687192385712879280150),(744,8707921672962785812686),(745,139104932995265),(747,1139516821147631786),(753,990912328639283339),(756,1135037413930401981),(763,213856219643910),(764,8486466158039661658246),(765,1139544310683238557),(766,222652312666118),(767,1103511116020621519),(768,129205167022126),(769,309521584070576447955929595929),(770,12654984380961251581974),(771,3547451),(772,37782916774058281973399612),(773,1085463728873414798),(774,3514649),(775,3547417),(776,72845455409661261185933454),(777,9150670551777742864441),(778,1139543212648169648),(779,8265006138415116664865),(780,106114953126063),(781,9335137998015349252265),(784,136355079839911),(785,11437526296992653131814),(786,3383607),(788,3449143),(790,3547447),(791,3383611),(792,3416379),(795,3121467),(801,3547457),(802,1062978719843835950),(803,1121528813870252205),(804,931005870987166365753912754266),(805,8302021240799134081227),(806,1085470876840091821),(807,623994928667413969166757707983),(808,123158188392481),(809,3383639),(810,8965986917917568270490),(811,284755528881373903497283764246),(812,3514711),(814,916151799441142539984130727986),(815,2332704912893443004169322554933273),(817,3514715),(818,1139547611097399374),(819,623996742093032377856596467912),(823,3514721),(824,623996742093032377856596476104),(826,9187564032779678744752),(828,8670983143871089336523),(830,1085473625686147217),(831,33853944816845430664527916),(832,1860050425496748082),(833,136349643120727),(834,3449203),(837,1085491220019650705),(838,11806208973589243494429),(842,544759813427198308464242081834),(844,132505983885488),(845,8892199937223676919961),(847,3416445),(848,36574286205931623916429337),(851,3383667),(852,1058466323519627468),(854,74962293205220159091564751),(855,1058448728581586990),(856,129207046324394),(857,117659959230487),(858,16108044494),(859,8486322022506594091054),(861,96768433111086),(862,1058466873409659027),(864,13909362977973501091862),(865,1117015867252736089),(868,9335065932723656450247),(870,96768768655499),(873,7969961829224621981831),(874,4888635183947949998675866315522182),(876,8302021240249109840075),(877,1013430325232271517),(879,128658296766492),(880,1013428676837245085),(881,106114953125934),(882,9298140883638609731611),(897,309521584070576447957808676896),(898,995415378242396315),(899,71032730812568866141732910),(900,16108044462),(901,7084369463005371957271),(905,1139539912234213546),(908,9298240006267967348906),(909,12987624843750588809241),(912,5111781296717240300404234865836184),(913,16108044367),(915,846816881224440323224990384150),(917,113809051148334),(919,128658297061440),(920,72846414644858892733243558),(921,1085473624947925145),(923,128657491869786),(924,126458871267424),(925,8892380088356604084384),(926,1121520016233603229),(927,16108011726),(928,9187564045424129376432),(931,73450914353572713774268550),(932,869290946961080477),(933,126457663193152),(934,128658297012282),(935,1117025214175879373),(936,1135030266030686301),(937,8892339555959554900001),(938,869290946692645017),(939,7121253956603625078937),(942,138553901826172),(944,106114617417881),(945,8892371093803075444872),(946,1013428676904624273),(947,123708548259985),(948,123158188490785),(950,1085463728604979342),(951,1085494517279613073),(952,65289927079803932852248712),(954,138554170458236),(955,128658297274458),(956,1966310),(957,1013431426891325585),(958,113813011112078),(959,968358042658816138),(960,16108011694),(961,29319808829438023770046493),(962,783720353071489158),(963,1058459725644292241),(964,136349643186265),(965,3449209),(966,3088705),(967,596758433233301089616807788576),(968,119311441690777),(969,869295894494970001),(970,36574286124867380446691360),(971,36574286124865180886564896),(972,1139543212648112304),(973,1008927827197239452),(974,131951059804241),(975,132504104632497),(976,601709891565230457882338771079),(977,1117024664621293736),(978,76473450479738995382894798),(979,977397681265098894),(980,1589837196700614712),(981,1058448728514674830),(982,1094480824873951402),(983,16108044518),(984,1094477525801844870),(985,8486488679886492393677),(986,11806479192865622130736),(987,72846340956976084891861126),(989,2629947),(990,42041744306580179998796843665612726433),(991,1139543212648317130),(992,869296444452176025),(993,1589839395187032124),(994,1085491219751624864),(995,13688047119174080364604),(996,12987070831177367224352),(997,103914385932352),(998,2892097),(999,1085473625417785504),(1000,8892344074952009580701),(1001,1058459725174530187),(1002,309521584070549411513952895005),(1003,120407060603014),(1004,102814874558598),(1005,3383643),(1006,1589821252104241226),(1007,2842939),(1008,916113412467674390415538610231),(1009,1013431426891784399),(1010,1139534415280070816),(1011,1040449725382910154),(1012,1139534414675706009),(1013,139103322218696),(1014,1139531664957218976),(1015,106115288629401),(1016,1139531116141191322),(1017,4612122915974116933661),(1018,36574286084320138514333728),(1019,309519768837001462063827255318),(1020,3449175),(1021,309521584070549423609117614102),(1022,963870386218524806),(1023,71335294263840300300902575),(1024,1139516820342284448),(1025,139103053766856),(1026,2892119),(1027,869297544769192109),(1028,213310893555784),(1029,1139516820744831129),(1030,1966286),(1031,1139516821147631770),(1032,842269349062525062),(1033,309521584070553912365539541018),(1034,9335137998013403193519),(1035,1085473625686343855),(1036,34758831188952601950732314),(1037,1094504467595583658),(1038,1139534415481421978),(1039,1139543211977187537),(1040,3416411),(1041,1013431426219999344),(1042,9335169527061300125869),(1043,1139543209829310624),(1044,869297543963713689),(1045,1966314),(1046,1040432130981970062),(1047,1687655),(1048,1884366),(1049,1917134),(1050,123158188458017),(1051,1932094823784398922),(1052,932345739991900206),(1053,9150670557827942449320),(1054,76171219020335034714685615),(1055,284755528844466903997535723542),(1056,132505715417264),(1057,9334921792243121725585),(1058,1040445877024571527),(1059,1116994424628682904),(1060,8929070911221921120426),(1061,8265010643115799937057),(1062,3039553),(1063,9298244509318241452204),(1064,9335169526511208890573),(1065,623996742093032377854448730280),(1066,37783211921949166198521888),(1067,932325396946477190),(1068,113809252556943),(1069,121510196502728),(1070,3039543),(1071,65289669010057027776749704),(1072,1139534415615697111),(1073,121510599155912),(1074,76170997641370311213834382),(1075,98967926169768),(1076,869298094256513184),(1077,74960522106096258303393944),(1078,138555109056627),(1079,72846045642424522569351201),(1080,1761382),(1081,455612715245090992391564951686),(1082,1761394),(1083,114363102060679),(1084,13651153631026661179442),(1085,4464580488031405129753),(1086,8633913992245169733770),(1087,37781330205425513064038426),(1088,76171218835662161023672476),(1089,93469629595694),(1090,132505379938511),(1091,129207784136843),(1092,1058466322848465038),(1093,1085473625686343726),(1094,129207784038539),(1095,1139543212648317098),(1096,932356185352691847),(1097,9187298300608306823336),(1098,42041297796418856933272514776873041942),(1099,1139544862318485724),(1100,105561236906039),(1101,123158255870139),(1102,2040035),(1103,9335169527061703041229),(1104,1139531116342493384),(1105,869298093988085913),(1106,1117027414004408500),(1107,990912328639144083),(1108,842269349196808334),(1109,96218677321870),(1110,788221204657979531),(1111,9335169527061367455956),(1112,11585073225236054728730),(1113,1103514963975757970),(1114,138551351279677),(1115,1085481323139809415),(1116,8634058125577939419334),(1117,9187491973536373014685),(1119,1013430327178813600),(1120,1085491220020134095),(1121,1139544860908855483),(1122,7416487435123968778406),(1123,1094495120404332698),(1124,1040449725315760270),(1125,123709890977992),(1126,7084252354570109820987),(1127,106390084357094681826557981),(1128,1121528813467689120),(1129,9150670557827942711496),(1130,123709622509772),(1131,136904298930380),(1132,995414828620832910),(1133,13872496542762007986201),(1134,1085491219147604166),(1135,106115020226720),(1136,9298244509318241820880),(1137,869297544030929050),(1138,106115221528736),(1139,123709823721632),(1140,139104060383445),(1141,614076596982460083579682824349),(1142,101716906573991),(1143,1058466322915647686),(1144,1040428282691068039),(1145,8634062630277010899082),(1146,124807925784691),(1147,1013430876196315281),(1148,1859799),(1149,139104597278893),(1150,8634067138824709456076),(1151,8670987648569691291822),(1152,1139543212648169641),(1153,1135037413930541228),(1154,1085497268139204777),(1155,9150512907648506642489),(1156,1544788004408262688),(1157,29319698144468883111936022),(1158,869298094524833945),(1159,123709622419609),(1160,132505110650929),(1161,1020135437826175646525613670425),(1162,134702725243050),(1163,12765709902292852490266),(1164,114363102093451),(1165,1013428127618302105),(1166,9150666052577034363022),(1167,1139539913509298381),(1168,96722736381154319414001696),(1169,465521373494125413362618785932),(1170,8670987639222433071242),(1171,1139534414675976345),(1172,1058466323519676623),(1173,1085497266461343889),(1174,1058466322915647623),(1175,1058448728514551943),(1176,1085481872358973600),(1177,8892389113150192607367),(1178,11437526291493953937430),(1179,8486466158589753508040),(1180,542278793642921171429886263318),(1181,9335137998014611030184),(1182,8671005660219488985293),(1183,1085494517682487497),(1184,76473708761182573486997692),(1185,986403780672577675),(1186,1139544312227045589),(1187,76473708765680674817704089),(1188,123709354016928),(1189,8670983144970466771151),(1190,98416425255046),(1191,8671010148973494280327),(1192,106114483200145),(1193,1013424279059439769),(1194,123708816728209),(1195,1445722007819452472),(1196,626472622208528154501192302766),(1197,596758433233301074223644999712),(1198,1139540462862344379),(1199,106114684551229),(1200,579425459774628592790428836040),(1201,1053970420540760265),(1202,940939013525403965817992208413),(1203,9335142492817742848157),(1204,1139544860908806301),(1205,1040445877025063113),(1206,1139540460513362088),(1207,72846525437937515333279914),(1208,614092315121309638581229912271),(1209,13651113095330674655303),(1210,8670956116774760177821),(1211,4381495706021261461097490666356870),(1212,106115557032093),(1213,1085473625619144864),(1214,103916265373864),(1215,1139534415279685789),(1216,1139543212648267957),(1217,52178486817342868605389232924977979442),(1218,4888640139939974774716667598012592),(1219,139103053611165),(1220,76473450484245341574242449),(1221,132503232192657),(1222,9335169527061367455961),(1223,75264524637605818181296335),(1224,9150670557827942645841),(1225,132506990485703),(1226,132506990485680),(1227,1085495067505336465),(1228,626446022704158281875865084041),(1229,986374640459923590),(1230,222108463186019),(1231,1085496717980950733),(1232,1085481872090595501),(1233,132504104607790),(1234,4464548965583463874585),(1235,8154447280511064170674),(1236,1139516821147566234),(1237,1103515515208163498),(1238,8929066404872709161106),(1239,1139543212648243401),(1240,1072109273214080734491128037431),(1243,8929215044004330766538),(1244,8929282601297611768013),(1246,1085491220020125856),(1247,9335137998014946812064),(1248,626470808782878213465190285513),(1249,139100906021032),(1250,121510733349021),(1251,1085473625417687185),(1252,8080516174183870578843),(1253,37782916796570231252451357),(1254,9335137998013805895825),(1255,1892438),(1256,11806479192865622130720),(1257,11806479192865622065184),(1259,986391133134340230),(1260,4766925871952262943298156806602913),(1261,9335137998015416770772),(1262,6936818045462168944774),(1263,842273747646120104),(1264,132502963200081),(1265,8892393620597372199057),(1266,986403230916870298),(1268,1139544862318100653),(1269,1085473625619234989),(1270,1139544861982793937),(1271,8929237562002467578061),(1272,1966254),(1273,64383048328715367900954771),(1274,14020088512500852293692),(1275,139101174472872),(1277,1094495119531794579),(1278,9298244509318241714379),(1279,9335169526511208628397),(1280,1139543212648243404),(1281,1117015867454570701),(1282,1085497268072095913),(1283,1094477525197996179),(1284,12987052816778589241376),(1285,1040445326933483655),(1286,1670883296013762582),(1288,100067437764751),(1289,1067469673812541582),(1290,626472622208523650349258932396),(1291,936862535436583047),(1292,12618090910408166268950),(1293,12618090910408166268998),(1294,309521584070535900715876286496),(1295,27808651491857247890653213),(1296,27808651550416138681237526),(1298,9335137988668561154249),(1299,1139547610023592096),(1300,1139544312226742453),(1302,1139544861982597307),(1303,8117553796212875042955),(1305,9335137992516986142927),(1306,1103488024195801248),(1307,8486322025807343861928),(1308,106115557187752),(1309,8892344073855182692552),(1310,1085468127255675049),(1311,8597218666330316988586),(1313,1058448728716075162),(1314,1094503917571096746),(1316,103916399558813),(1317,123709890822301),(1318,102816485294234),(1319,9335110967618539217053),(1320,29319808829438021958082586),(1321,68010084159090768928276624),(1323,1058449279075868826),(1324,614091105900292572028834799814),(1325,8892380109248801398926),(1326,932356186829086859),(1327,981904030141407378),(1328,8486322025257252274310),(1329,101716571005067),(1330,12987070831177367224400),(1331,896312544523829383),(1332,120960977551507),(1333,120411087610010),(1334,1058448727910498350),(1335,8634058125027579117706),(1336,29319845736440270149992480),(1338,71032730812578761746538634),(1339,106114214731921),(1340,1080963428250927248),(1341,106115020071065),(1342,8929066404873044705419),(1344,8633913992795529773222),(1345,8597119600884155211944),(1347,8080516178031825715357),(1348,1040428282691272873),(1349,103366643761299),(1350,4482848325663525781442146834940040),(1351,544755278406032920444406988938),(1352,76473081472792229632860314),(1353,136355885244596),(1354,85771571437601),(1355,8302030247448095752349),(1356,117657945956491),(1357,96768164479022),(1358,113811198722191),(1360,1103514961828012178),(1361,9150670557827942441133),(1362,127001713975385),(1364,579425458483194356600140841094),(1366,623994626325278580724026777756),(1367,1135039063399309484),(1368,986402131404865678),(1369,1058470171944542378),(1370,76473561110659443088392348),(1371,111829918476942290041921591),(1372,72543814313632103021019278),(1373,11437499272096421175334),(1374,62871780292669494613074056),(1375,8929210537655118545042),(1376,9298244509316563935374),(1378,5132029055486026288220689879654604),(1379,1049465171377447046),(1380,1035947225669755014),(1381,1121528814205788361),(1382,129207784546474),(1383,138553095626845),(1385,8892389095555858817184),(1386,623989789920938291659305222299),(1387,85768417058849),(1388,105563586043937),(1389,1058442130840731787),(1390,846779546095444138),(1391,1058466323049865370),(1393,133055739748507),(1395,9335169527061367193780),(1396,1085491218744606873),(1397,986399381686542483),(1398,102816753819818),(1399,101716571013289),(1400,9335142475223409205418),(1401,995415378779332754),(1402,9335169526511208620205),(1403,1139539913509134509),(1404,1139539913509036205),(1406,1139543212648366256),(1407,62266173752290751940788358),(1409,9335151511563211866284),(1411,76473413397078220452782240),(1412,1058470170803527855),(1413,842274846889312426),(1414,62870636662092568835793031),(1415,1135028616763613340),(1416,9298172442926029996188),(1417,623994626140594960057253593254),(1418,1040445325188653191),(1419,792729753027223687),(1421,96217066512527),(1423,1058460275534078091),(1424,72844680538322124993282214),(1425,132503232192687),(1426,138542559223837),(1427,1121499673859096746),(1428,1581110),(1429,1085496717980590253),(1430,990912328102027403),(1431,1966159),(1432,1053944579802652841),(1433,65289410557456870878118033),(1434,1139516821147680944),(1436,1121528813870096557),(1437,1687599),(1438,1099002567986659442),(1439,1425511),(1440,132505379938449),(1441,1085491220020134100),(1442,990912328639144093),(1443,1058466322579603590),(1444,1139544862318485692),(1445,932341341542989970),(1446,1058466322915647630),(1447,113643639274792352479641625),(1448,8670983144970064019631),(1450,9335151509361906786461),(1451,1499222),(1452,1892466),(1453,34760233285634986286137366),(1454,128104850071694),(1455,8634058125027780444298),(1456,9298280541963685331113),(1457,138553499271261),(1458,8302025744398761451680),(1459,1013428127618662560),(1460,65288783476248604570755208),(1461,1139545409590984885),(1462,75263159357832243644145800),(1463,614088687900872197106937569428),(1466,37783211921949165929889821),(1467,139104395559032),(1468,1058466322848104590),(1469,74960522106096258035064984),(1470,9335169527061702738093),(1471,132503030800430),(1472,130305752514731),(1473,119857236893723),(1474,55616380669045303061651592),(1475,1058470171944280203),(1476,9335137971623983227054),(1478,106113677393936),(1480,8855450582408893153424),(1481,1499250),(1482,76473450479738993033724076),(1484,8929070911222122463402),(1485,12618554794363924963398),(1486,1139543211977146528),(1487,62871558931738411075223692),(1488,8671005660219421343883),(1490,981870491076845706),(1491,1058442681200779430),(1492,1085473625417834557),(1493,8892272009660383592600),(1494,8117553797862142460051),(1495,927826745054322822),(1496,76473450479738993235148974),(1497,1121528813467541680),(1498,9335137998014611202235),(1499,1139543211641249949),(1502,8043694750228364476572),(1503,36574249186331140179812377),(1504,102816485367922),(1505,132506251927705),(1506,810742501195522185),(1507,76473598080715931871019216),(1511,9150580475388960710808),(1512,103367622207080622914215958),(1514,8154375214670621786268),(1515,71032878391039350506381512),(1517,1085495068646301872),(1518,1040428282355720238),(1519,8671010152272834715817),(1520,1040437628204556334),(1521,2039922),(1522,1884273),(1523,1892472),(1525,11437499272096421175318),(1526,626470808782878217314353397921),(1527,1139513522210095258),(1528,846779546028318867),(1529,9335137998563024797872),(1530,15705358383),(1533,1916975),(1534,1085495067438088337),(1535,777516413555760094553181634604),(1536,1135043461982863577),(1537,15705161775),(1538,869298093920878737),(1539,65287897906425678936473735),(1540,9335151513209727836338),(1541,8892199941622327533721),(1542,98967926202513),(1543,12987052816778924843040),(1544,846779546430816403),(1545,10847144907794660253719),(1546,1040445877024596103),(1547,9335137998015349260457),(1549,72845344589573134576918664),(1550,9335137985368885264541),(1551,1085496716705767594),(1553,1085496717511073962),(1554,1013428677307007121),(1555,66496823744058005826723980),(1556,8486515704233438339277),(1557,8302021235300837630105),(1558,869297543829495962),(1559,106115422871725),(1560,1139534415280013472),(1561,1013430876934668495),(1562,626472622208528145703354466485),(1563,1121528813467697312),(1564,1139543212648267893),(1565,123709823328401),(1566,1139547611231649980),(1567,9335137971074227364009),(1568,1085491219214500000),(1570,1121520016233693344),(1572,1121520016233332893),(1573,123709823778905),(1574,1058470171944542347),(1575,1089987120515678387),(1576,72845455256526777952116878),(1577,139104060121269),(1578,1139534415615172753),(1579,1085497268072161425),(1580,1085494517279621265),(1581,8892344070006086434985),(1583,65289705903524282327285908),(1584,7121289988149154676881),(1586,1085481323140030609),(1588,792727003308638254),(1589,1990896),(1590,1425515),(1591,1990862),(1592,1040445325121503367),(1593,15436726319),(1594,36574286124867380379582496),(1596,16980484143),(1597,100615582834826),(1598,4908922536848503224489126426689708),(1599,1139543211641364653),(1600,16107814959),(1601,1085481872895901865),(1603,933990),(1604,119857237680263),(1605,76473745411448850015985837),(1606,75263159371343042257780872),(1607,66196547657538609962229900),(1609,76472675473257231524511897),(1610,1139540460647653546),(1611,9335137998015013806255),(1612,111829881506892948957519927),(1614,9298244509318241558704),(1615,707145415577936006),(1616,435803256654173686345998860422),(1617,1053939631262097546),(1620,1085473625417654417),(1621,1966127),(1622,869297544030847121),(1623,1884207),(1624,869295894427836569),(1625,1139543209829400749),(1627,9335137998015349399721),(1628,9335169527061367193785),(1629,72846488427326089379152024),(1632,1085473625686122641),(1633,574474002033364376239985836209),(1634,71031291808897980798419078),(1635,74961702814824861019668632),(1636,9298244509318174482601),(1637,8855504605810728960144),(1638,7121271971551621914777),(1640,8486484144393913065499),(1641,1139543211977072800),(1642,106114751733806),(1643,842273747645841542),(1644,1966263),(1645,9335115467920034455733),(1646,12618608887587232473110),(1647,995409880751382726),(1648,8892344074404871397580),(1649,1053969871657287846),(1650,284755528844462396549617623062),(1652,8486322025807008301102),(1653,1085494515534741673),(1654,74961665479920170859692064),(1655,1139544311622803643),(1656,9335174030111171772494),(1657,1058470171138973835),(1658,9335137998014544224463),(1660,1058466322848489614),(1661,1058448728514699406),(1662,136905037275306),(1663,105565331071033),(1664,62871263855890825760309384),(1665,67706930240855147390500897),(1668,869295894897623185),(1672,76472048338016765945921697),(1673,8080525187430506422427),(1674,76473450434699150415782092),(1675,76472823218374097180508193),(1676,869298093518168209),(1677,105563586428961),(1678,11843354684208932642848),(1679,554655170503718310191405924384),(1681,1139531664957333621),(1682,1013430876934512797),(1683,111834788881267204559659058),(1684,71032730812578761746538665),(1685,1139531664017686696),(1687,4381495708741934918596408827347078),(1688,113259563843727),(1689,8892285518811005001873),(1690,136352328237113),(1691,96718677800160054364004384),(1692,64986551913254707258335368),(1693,64987289796530653948436616),(1695,136354878570616),(1696,1008912431550955553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536414,get4 s2536414 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536414 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21aa143c1550e11 0xd417b82f91916 0x2dea1dcc1750586 0xd44ae8c3d1996) (w 0x146a29ac1710586 0x14d4093828717aa 0x238c15383b902ce 0x6ec0aa82c303ee)) (q (w 0x243c19d812a850f 0x322406a89530fd6 0x21a424684771516 0xd40b286550fda) (w 0x14c40dd81750586 0x174c42389ea8257 0x4ae01a812b050e 0x1e7420987a9093d))) (q (q (w 0x17bc2c886ff0dea 0x99c14781e108be 0xbe44bd8cad0fda 0x4ac16186f105ee) (w 0x1e5c63f879c850f 0x1bd4676841308be 0x58409f812b0de2 0xa1e1478267050e)) (q (w 0x164418789e90e11 0x1bfc0aa82c3050e 0x160c2f74287851e 0xa1c4038b3503c2) (w 0x14d2143c1bb0586 0x2cd4659821708c6 0x238c1dc812b02aa 0x4ae0dd828703ee)))) (q (q (q (w 0x5c40ba85b10529 0xd40dd82870256 0x6ee2d987808257 0x2cd20fbc1550ba6) (w 0xd44248b9914f2 0x55413142878586 0x167411a8c088773 0x118e22f8d22846b)) (q (w 0x13b450a824b1605 0xffc1858ce28a37 0x8ac12e862b0cb2 0x32e2298cc1709da) (w 0x87417a85b918f2 0x1c6a10ec6e70586 0xffc32986b90cd2 0x1ae4337871a8a6b))) (q (q (w 0x203212fc25f0c56 0x5e427387a3070a 0x117c29a830b04be 0x314c461850f0a1a) (w 0x4fc133825115da 0x3442128c16702ee 0x269c24a425f8a1e 0x17bc66d83670496)) (q (w 0x97e161825f12ba 0x1e5c25284310cd1 0x20fc3798b4d0722 0x1bfc37a86d104ea) (w 0x2cd403d80830d72 0x56c161851b04a2 0x8740bb82350dfa 0x4fc0b386c30d66))))) (q (q (q (q (w 0x5540fb83b91652 0x1ee09580350de2 0x1ec1118b8905e9 0x554161821d02ee) (w 0x1ee1dc81f70256 0x1bcc35084630cad 0x259c35c8b770dea 0x2ca409586f102d6)) (q (w 0x7dc361807b027e 0x14c20b3c2350dfa 0x13d417a8267033a 0x1bc40b38177043e) (w 0x2ca409581550586 0x1acc0fb86c30772 0x25c45f64167806a 0xb0c21e8bb51692))) (q (q (w 0xee40b385b903ee 0x94623b8ac4843b 0xe46316861304b9 0xf0436284190eb1) (w 0x1b521ffc3ff0802 0x12ac3f58343002a 0x196c1ff830b19c6 0x11dc51685630722)) (q (w 0x2cd4695824b179e 0x1ec37881731712 0x1bf401a86b31652 0x7dc0b383b90b72) (w 0x4ac10e84ed0456 0x13b463e82c302aa 0xb0c01a85b9043a 0x32ac1dc812b02aa)))) (q (q (q (w 0x1b9a03dc1550dce 0x21ac629815518f2 0x1ec17b81f7006a 0x97c289407b8586) (w 0x22dc60181678a46 0x174c6448c3509c2 0x644113818f046a 0x20a4508819b02ee)) (q (w 0x59459a80350dce 0x4ac3f782f702c2 0x63e03d81550586 0x646644831b1869) (w 0x1ff419480951a5d 0x32542b184e70322 0x13b415282030492 0x5dc11a85c502ce))) (q (q (w 0x20a401a85d3043e 0xbdc0c78165166a 0x554161812b0fde 0xef41c4416780f6) (w 0x14a428787850646 0x171428d884909ce 0x6442dc87808323 0x16ac2dc8c728323)) (q (w 0x143c55a8329071a 0x24545810d012e 0xc1429b888700e2 0x1ff437381910606) (w 0x89c0d38a790376 0x114c2f385da8323 0x328c1ea842f0a1e 0x16c459385a10b0a)))))) (q (q (q (q (q (w 0x58411381a714f2 0x2cd40aa82c305ee 0x66e095807b0fde 0x200c45088b31185) (w 0x1401a85c50636 0x2a4c2f384528377 0xa9428781bb1812 0x66c11381a714f2)) (q (w 0x64400180051912 0x2cd40b28161031e 0xbdc0b380351052 0x554161812b0fde) (w 0x2f5446141a780f6 0xa9c424851d0b06 0x29e44148035034e 0x58459a815502ce))) (q (q (w 0xb0c09587ef05ee 0x160c28d41a780f6 0x66c0d384ed1606 0x64400180051912) (w 0x59459a8829006a 0x1fbc17b818f02c2 0x1ec0aa82c30256 0x160c550416782ce)) (q (w 0x1e6c184418f8146 0x13b4289844f06ce 0x25742f783f1031e 0x594414803502ce) (w 0xb0c09587ef05ee 0x2cea0b3c07b02aa 0xfc453c825f0326 0x20a44ae85ef15ce)))) (q (q (q (w 0x5840b28b350dce 0xb0c09587ef05ee 0xa1a0c8c07b02aa 0x137c0c885230a1a) (w 0x33bc262889d0986 0x1fbc17b816102ce 0x1ec0aa82c30256 0x3541f68d2e82c3)) (q (w 0x71c00184950f36 0x28b45a4852d1946 0x8d412582330492 0x27c410f879f1a56) (w 0x5940b089a9101e 0x20a43f78b3505ee 0xb0c0aa812b00f6 0xea4624407b806a))) (q (q (w 0x21844de412b890e 0x16d403d4155973a 0x59e1d184a882c3 0x209a0c8c3a30711) (w 0x5d40b88cb311d6 0x1a20cdc5d3006a 0x1a627f83050666 0x1df20d3c1650859)) (q (w 0x6ee559835303e6 0x32720e3c9ab0bd9 0x23720fbc2f90e76 0x89e29c821d86d2) (w 0x6fc5268cfb0341 0x8d650386fc8343 0x9ea124c48904a1 0x6a4078424b961e))))) (q (q (q (q (w 0x6ae0d5850104a3 0x346c09f8c251019 0x9ec61d425f8ed2 0x97c2198d1b050f) (w 0xa1a12fc1430ed2 0x346c09f828795d2 0x1da412fc25f0286 0x208434f85048637)) (q (w 0xca652186e68647 0x1c2a1a1c1490dcd 0x1afa1b3c0bd08c2 0x2dc0a7439188c2) (w 0x1c043da86ea816f 0x8245d343b98dda 0xd544e28a2e87ff 0x106640d86fc8803))) (q (q (w 0x1bf2216c5bf00f5 0x167437e44318b3e 0x114e25f86fc887b 0x16aa230c5730b4d) (w 0x1ec437e44638ae6 0x12ae2b984c48953 0x1bf225fc58d0df9 0x162437e44c58b0e)) (q (w 0x8f62b9823c89bf 0x1bf21ebc57307ad 0xf1c37e44ed8b36 0xf562b983d4878f) (w 0x1bf21ecc57307b1 0x162c37e43cf879e 0x14162b985c48a03 0x1bf211dc23b0df9)))) (q (q (q (w 0x15cc261450d918e 0x146e2b988a48987 0x22ba294c9450df9 0x15cc4db45318ae6) (w 0x14de4fd86fc8a6b 0x26e22b1c5731381 0x15cc4c645838ae6 0x16262b9864e8b0f)) (q (w 0x16a22c5c57314f9 0x15cc571458d8ae6 0x113622686fc8b33 0x2df2069c0d30df9) (w 0x15cc573459b8ae6 0x167e2b989468b3b 0x1bf22d0c57313dd 0x31bc37e45a7948a))) (q (q (w 0x16ae63586fc8b53 0x30d22d8c5731049 0x15cc4ac45b98ae6 0x16162b985848b77) (w 0x227a23fc57308fd 0x8e437e45c58ae6 0x17b62b98b988473 0x2a82309c5731091)) (q (w 0x15cc60046398ae6 0x19562b989ac8c9f 0x2bc22c0c5810df9 0x15cc55f46938ae6) (w 0x9ce13986fc8d8b 0x1bf20f3c57303cd 0x1eb437e45fb8bf6 0xf762b983dc8d8f))))))) (q (q (q (q (q (q (w 0x313a365c7470df9 0x1e8437e46d58ae6 0x9362b9824c8e13 0x1bf22b9c5730f79) (w 0x71c37e470b9452 0x1bf63bd8c3a838f 0x7da38dcb9107ad 0x9c420f41f78426)) (q (w 0x1ad427880fa883f 0x1c5c2a3871e89e3 0x1cee3128bea8e3f 0x14b45b547478c76) (w 0x17823bdc5f30be2 0x2ea231bc2990c6e 0x201450d478184ce 0x1e7e2448a028f0b))) (q (q (w 0xbf219fc7ef067d 0x239c1f747a18fde 0x57c16b85f10fca 0x57c5b28d2487df) (w 0x122c1ce8b668f47 0xe760af87a31496 0x12c2245c5bf0d65 0x147c26b47a3952e)) (q (w 0x155c2f047a98402 0x18f434f85e08aaf 0x57c45d873c8f5b 0x1ec62198a4a8e7b) (w 0x8429c8369070d 0x7f41d38bfd1256 0x226463a453980d6 0x17bc2c886ff0dea)))) (q (q (q (w 0x86c10c81dd028e 0x11dc241845f0a5e 0x200c29786f1132a 0x2d644ff47b990ea) (w 0x1ee42f981dd0f7b 0x278a3dccbe30a5e 0x153c33243b38766 0x15a410484370dce)) (q (w 0x14bc40184f7132a 0xdd42ec86648fdb 0x223c2ecc0fb0ad6 0x2ce40ee81d70986) (w 0x23ec3dc852f0be6 0x14242cd47ed8fda 0x1ee63dc87ed0a13 0x1c7c55b885d17d5))) (q (q (w 0xdc10d892b0e6e 0x3ac07880bb0026 0x9640ba82930de2 0x2864324401382e2) (w 0x18ac31286590d1e 0x185c361836717d6 0x964378813f0026 0x14cc0c98c028027)) (q (w 0x51c37385f5026a 0x86c10481dd03be 0x209c29789951326 0x1e6a075c305027e) (w 0x118c075419385b6 0x14bc0ba8013060a 0x4fc5ce88270f72 0x166c0c985308027))))) (q (q (q (q (w 0x1ee4075c3050a5e 0xeb410d856c8327 0x118c1848b55028e 0x4fc413852f02ea) (w 0x77e5aa8768828f 0x4c0c9814707ea 0x4fc5ce88270a5e 0x209c29781de8027)) (q (w 0x4c2c8813f173a 0x4fc3dc8b9d01d6 0x3ae16d859a8027 0xcf42b881dd0b35) (w 0x10dc1f6879f0612 0x4c28d88fb0a5e 0xb2c2ce401382ea 0x134c28a414782ea))) (q (q (w 0x7740eb8afd13fe 0x14bc0a380130b36 0x51e16d87688027 0x64e09f88270ca1) (w 0x4c0c9821b0f79 0x75e24483088327 0x26fc2ad8a2501f5 0x64c1d484b503ae)) (q (w 0x14bc2f985ef09da 0x4e009813f0f72 0x4c16d82d50635 0x55416a81468027) (w 0x166c43a4147827e 0x209c69a8013028e 0x289a009c259027e 0x51e09f8c37103e)))) (q (q (q (w 0x55600985d30ed1 0x2eda0c9c4f70765 0x19442978193130e 0x51c00985d302aa) (w 0x1e9407d41478026 0xb6c29782970986 0x1ee42d9866506ea 0x2b2c07d4155976e)) (q (w 0x10dc32389871402 0x14bc5db849102aa 0x1bc2075c0eb02ab 0x2bd4007419390ea) (w 0x3e0758b5902aa 0x22142a683730e59 0x1daa0ebc41918e6 0x1b9c20c81d70a9a))) (q (q (w 0x3c0e8820910ce 0x5540a3817102ea 0x3ac2f785910bf6 0x3e0cd852f05b6) (w 0xa540b2879b17e5 0x5c40ba85f31966 0x209c10c85d30a5e 0x3c3dc825905aa)) (q (w 0x55627485ce81d7 0x5d60b881b3146d 0xb2c5fa864d0dcd 0x1d320cdc71d15ee) (w 0x1b9c1048b2b02ea 0x130c12c819b0a9a 0x15b44f686648337 0x8245518b2b0bb2)))))) (q (q (q (q (q (w 0x14bc2a5854d0dce 0x13c4474888483af 0x15b428185470cca 0x8041ef876b0ad6) (w 0xba4134826d04e2 0x18bc342863b0d1a 0x1cb415988b10c66 0x17740eb8cd10dba)) (q (w 0x3c0a3852f039a 0x8b426187b901d6 0x1e3417340eb8336 0x16cc28441478b96) (w 0x9c40a340eb81d6 0x2f8c07587bc828f 0x2d64469419b81d6 0x3ac3cd829706da))) (q (q (w 0x1ee42f783f1092a 0x14bc0cd81dd0be6 0x19bc251400f801e 0x736140800e8337) (w 0x3c0e6855b0fd5 0x3c29785290752 0xea42b641cd81d6 0x14a40e685f303ba)) (q (w 0x3e075800f0a5e 0x96a075c21303a1 0x19420e6c25d1826 0x158c07d41d79a82) (w 0x20ca0efc2d90e16 0x120c0ef82198a46 0x19444c3848f1682 0x1a403b856e83bf)))) (q (q (q (w 0x1d8c04e81350bf2 0x5dc5b68a25049e 0x148c29785eb06be 0x2d042418007000a) (w 0xb469d80ab091e 0x1de4c38c650922 0x2b2c10d896d16dd 0x1dc62b892b0ad2)) (q (w 0x2d044c3813f18ca 0x20d4055848f0ca2 0x77c10c898880ef 0x1de03b865105b2) (w 0x77e10d805b0119 0x77c0bb82211905 0x261c5a0802d00ee 0x123c09f8651106a))) (q (q (w 0x77e16b867c80ef 0x2ac09a809d067d 0x4c0ef814f00be 0xd42e982d70dd2) (w 0x1c09f849100ee 0xc240168d0080bf 0x15b203bc2231682 0x276111852d06da)) (q (w 0x2d6453b84ff15f9 0x1bac20985bd0542 0x253406286f100f6 0x11ec19f86f30176) (w 0xc1405783e707e2 0x1bd4368814500ee 0x4c04e806116ee 0xd42e982230dd2))))) (q (q (q (q (w 0x1c02f876904c2 0x17e22f813f000a 0xbf407882d11789 0x1861f683f30fde) (w 0xc2403b802d0a15 0x1bd40a280611682 0x4fc130809d0446 0xd437485d30026)) (q (w 0xb5c43740618ed2 0x31b203bc13f00c2 0x26bc37c8651042a 0x123c24883091082) (w 0x301c03a409d80c2 0x4bc02b88591636 0x314a03ac08d0116 0x262c3738b6918f2))) (q (q (w 0xb404e8075042a 0x4fc32888351682 0x123c248830900be 0x1ccc3d0405f80c2) (w 0xb5c03b86e90026 0x4fc02f80350ba6 0x1d5c425401380c2 0x30140eb813f0e92)) (q (w 0x150c16b813f0dce 0x20d424680130df6 0x1860a1805f891a 0x2f432f80d90b79) (w 0x1bc403d86eb01fa 0x50436883b116ce 0x12240f386b90de6 0x17c22f813f08ee)))) (q (q (q (w 0x1d603080350dd2 0x1d403bc1450de9 0x3204373405f80be 0x209c40087e900eb) (w 0x346c130805f027e 0xcec3e08130813b 0x346c02f813f0062 0x254c13084a7013a)) (q (w 0x9842448d1b0fd6 0x315402f403180be 0x207468b40318062 0x2c3464f808880bf) (w 0x286c1bc849e813b 0x19843ed87f90cd2 0xdec3c28a64815f 0xf04057844306ee))) (q (q (w 0x2aec42e8c98815f 0x3f63e387e081b3 0x21ca098c22d1305 0x124c01b4145815a) (w 0x2c45b48135026e 0x77e02181b502ee 0xb9a10cc94f0011 0x6c0bb421b84e2)) (q (w 0x233439a401b8d6a 0x347410d425b8b2a 0x9b623c8b4484d3 0x502063c0c70001) (w 0x194214bcd1b12a6 0x2a7459f42d590ae 0x1a0a16dc6f70142 0x3da1b3cc7b0b6e)))))))) (q (q (q (q (q (q (q (w 0xb6e16d8c7b1742 0xe8c3798b631441 0x222442d8345112e 0xe342c884cb0716) (w 0x236c2e780f7116e 0x194c29f868f0df6 0x5c1fe86ff09f2 0x1ae41b385b7003e)) (q (w 0x2ec16d8a99019e 0xd437680a1077e 0x10242e086f10dee 0xb6e3ee84a2819f) (w 0xd9e032839b070d 0x4da0d6c1ad17e9 0x21da027c045009e 0x7c44487af0746))) (q (q (w 0x33c05080d5002e 0x21141d1882a86e7 0x5c00f888906e6 0xdce06780a101aa) (w 0x7c00b888901ed 0xdde05080cf01aa 0x96e12d85950e29 0x1d7c209890907f9)) (q (w 0xe9c26743798ee6 0xef452d8c6c86f7 0xe3c378837906f6 0x9821bcc3390b66) (w 0x6ac1d3837b951e 0xf941f58379027e 0x16cc5ac833907aa 0x1144225837719c6)))) (q (q (q (w 0x2ec43b838d06ca 0x7400180d1077e 0x35400b801f1112 0x761b980cf0142) (w 0x74068c3d90b55 0x4fc1bd41ab8142 0xc1af838c8673 0xb6a1b2c017003e)) (q (w 0x21dc1c6838f068a 0x46419c8017003e 0x2b3c3798b3f125e 0x2d6444b86f70dea) (w 0xefc0d588c106ca 0x297c06780d50006 0xfac18383d915e6 0x28400e83d307d2))) (q (q (w 0x7c1a080d0803f 0x33c05080d5003a 0x13c3b4401d8812 0x2e7c184401f827e) (w 0x1941b3834d008a 0x1b641c340458736 0x5da027c3c3022e 0x2432032c95114f6)) (q (w 0x1eba050c1571246 0x67c66640cf8b7e 0x55c10886cd010a 0x10e0da87ef0086) (w 0x1fbc021875503bd 0x16fc530804d036a 0xe740ab8003006a 0x10843d3404380da))))) (q (q (q (q (w 0x100402140d1880a 0x16fc53080510efa 0xc01a806d01a2 0xb4c34d401d803a) (w 0x11c02080a1019e 0x29ec47c838d111a 0x354066840b02ae 0x192020c0350006)) (q (w 0x6b4373404394ee 0x16fc02080cd003a 0x7601a800301aa 0xd4001840701a9) (w 0x55c0d282fa8083 0xd400180cd01c6 0x1961eb887480a3 0x33407180511961))) (q (q (w 0x1fba028c0350006 0x55c02880f100b2 0x10401a8003019a 0x1460ab88e48083) (w 0x1440bb820b00e9 0x38400e815705fa 0xc06680410162 0x16fc6574041806a)) (q (w 0x3543aa80518dce 0xd400180cd02ae 0x1862020c04112f2 0x320437381fb14f6) (w 0x740208047009a 0x760018035019a 0x1f3a020cc050dcd 0x1fba02cc1570516)))) (q (q (q (w 0x16602c8cb106de 0xc0668157003a 0x14d200ec77f006a 0x24d203ac307069e) (w 0xb0c0fb40a1817a 0x1c02066c21305f2 0xe8c2d587fb07de 0xfdc35c85c70966)) (q (w 0x153464340cf82be 0x310206ac6e701a3 0x16ac06a839f0426 0x9ec24687010ff6) (w 0x33e35c815f019e 0x1bb4347855f0b95 0x295c61686a7055e 0x31c425c87d90aee))) (q (q (w 0x164c2ee81bf09aa 0x14fc37b882b101a 0x18fc37d85430dce 0xad42ab40e18d46) (w 0x18fc2ee86ed0772 0x33a071c6eb0d46 0x38c01a81b10d66 0x164c1fb83c101c2)) (q (w 0x1b444e7880d0df6 0x1774220846916c6 0x1bec29f86f708be 0x242718ada819f) (w 0xe3446483210b12 0x1bcc1a98a69153a 0x203422f85dd019e 0x1b9c29f86f71056)))))) (q (q (q (q (q (w 0x512067c6fb0a86 0x138c0ff40e1830e 0x22240e080e38a3a 0x4661a98a9d0012) (w 0xfc428c85e708c1 0xbc455c825703e6 0x2b405180e102ca 0x4441a9811914d2)) (q (w 0x82c0bb8211022a 0x98425140ad840a 0x23bc5a8838f0dea 0xc2434383130cde) (w 0x117c1df83e70afa 0xbcc05640e180d6 0xc3c270833f03f2 0xabc2c8886d1692))) (q (q (w 0x181c35388b10af2 0x16cc53486730cd2 0x14642c2851d0972 0x1bac11681870b7e) (w 0xd4c2d380350dd2 0x303a056c09701e6 0x38422e80ad04c2 0x12e43788a6908be)) (q (w 0x16cc37f806b0a3a 0xd437486eb045a 0x14642c28c2b0dea 0x2b61a985a70b7e) (w 0x3a4189833b11dd 0x2b40ab80ab138a 0x14642c286a914d2 0xd4c2d381870b7e)))) (q (q (q (w 0x1bd40a7819a815b 0x23bc5a8862b071e 0x2efc13a830b04ba 0x8b405686b90916) (w 0x1bc4534845f0dd6 0x1ac1a985a70b7e 0x16cc37f80350dd2 0x2f7c51c8aea815b)) (q (w 0x2222056c353015a 0x2b61a980ad01c6 0x1ae437886b319c9 0x2032071c79d01c3) (w 0x41409c41118426 0xabc0e84115938a 0x9c4175821b0402 0x261c61c81468233))) (q (q (w 0x7443cc84e9055e 0x14ea0a2c5230ad6 0x27940a3c51d01e6 0x140422b419b86a6) (w 0x83c0fe41ab88ee 0x6d612484ae835b 0x6245c389d71989 0x77e2f384ae837f)) (q (w 0x6b20fbc2c51821 0x33ec0ca41ad830a 0x8f20fdc6e70f56 0x1fc0a642038406) (w 0x27ca12ec8350286 0x5c40db42db878a 0xbc60a686ec836f 0x8ba106c20d0dcd))))) (q (q (q (q (w 0x83c2b7422f88e2 0xbf61cd8b1e85e7 0xc3e391854f0651 0x115c03a83c90611) (w 0x1d1c3464339938a 0x1e8c3d88396867f 0x1224259415982b2 0x194579434196ce)) (q (w 0xd362da842a80cb 0x30da1a7c5b71125 0x2be4103412b8256 0x6e00d80fa840f) (w 0x1b121b2c0350e41 0xd5400383f704f2 0x9e62e08b571726 0x4fc3b482c11a35))) (q (q (w 0x2ac46268aa88583 0xc464827f11f2 0xd9e036827906aa 0x297427288ad1561) (w 0xc03683670bf2 0x347c37f400386aa 0x11d414b406d9a6a 0x2fd214bc4790fc6)) (q (w 0x14342df84c3189a 0xd9e00186e706aa 0x1c362800301a9 0x2e821b3c35506ce) (w 0x11c02683550d62 0xc3738bf506ce 0xcd40c8826086df 0xd9c023810906aa)))) (q (q (q (w 0x98600186e71956 0x181c4588c791649 0x272c37a43358d12 0xefc450894b0e02) (w 0x147c50983350afa 0x1be462685190972 0xc3738549045a 0xe3c3be804d01e6)) (q (w 0x9e437482610712 0x424368804706aa 0x2d641b3810f0dd6 0x1af4004400386de) (w 0x1240e2404d8006 0x1732024c3990a4a 0x1db20e2c2710aaa 0x1bc418426180ce))) (q (q (w 0x15942e842798b82 0x143c46943358746 0xcd44188191116e 0x17042db81fd0986) (w 0x6240ff8cd91726 0x170441841ff84f2 0x7fe66c81ff1266 0xf614c803d0535)) (q (w 0x237c2b781a90529 0x24b4026427985f6 0x9e61098278852b 0x117c5b18b810d29) (w 0x1bfc3018a0510da 0x25e416b87cb04ce 0x33044e385b3055e 0x16a44068831045a))))))) (q (q (q (q (q (q (w 0x7f40fc806b035e 0x25e20fcc2110936 0x20344188cc1030a 0x61401c83d08537) (w 0xa6c03580d7031a 0x1d0413c40398422 0x14fc37d83a711be 0xa6c01c86f701ee)) (q (w 0xd410886e903f2 0x2dc0a780770dd6 0x35c24d813f106a 0x1d4c0bb403982a2) (w 0x88c49585ad0a4e 0x1be437786fb0dee 0x31b406b8835029e 0x1b9c2a685430a9e))) (q (q (w 0x16201cc49b0072 0x16624d814f027e 0x150c05bc7610dcd 0x126c0a780590df6) (w 0xa640f786e680b3 0x16602c8a9481af 0x114c64c83c11419 0x16432841518972)) (q (w 0x305400441f98936 0x247214dc2dd074e 0x20da16ec4e70b66 0x32645ad8687093a) (w 0x1bc41e082dd0972 0x1bcc1a280bb0192 0x22241c68023045a 0x940c686e90742)))) (q (q (q (w 0xe440138c150642 0x1bac5ac849b0072 0x1bec2a186e700f2 0xfe450d402383f2) (w 0x326434386590cc6 0x3cc28e84b902a2 0x1bcc02986f10dd2 0xd5c185831d105a)) (q (w 0x1f4c0e080570006 0x1e437580230012 0x150c3738ad916b2 0x21640fc829b0df6) (w 0x1374004402383f2 0x7e42a086fb042a 0x8c377854f0dce 0x1b9c37d821511e2))) (q (q (w 0x8c377854f0a82 0x1194057402383f2 0x303416c813c80a7 0xa4464640af95b2) (w 0x4144e2845a827b 0x4fc04e4151860a 0x194458d8ad903b2 0x27145d6409d8936)) (q (w 0x1bbc02986f3020a 0x104c01181ad00d6 0x305c378870116b2 0x4f437f83050b7e) (w 0x2b640158c1b0166 0x4fc0ec8651041e 0x1ac41740538936 0x14c37b849b0ca2))))) (q (q (q (q (w 0x27c52181e280a7 0xfb450080c30ffa 0x30e05980f1170a 0x4f6500825115f9) (w 0xac04583a7105d 0x4fc0ec849b0ca2 0x30c58d408b841e 0x6a437b808b00ce)) (q (w 0xac60d817309ea 0x19441078ad903b2 0xb7a0e0c13f0936 0x5c40b981151626) (w 0x14a08ac305041e 0x30c0ce811506b6 0x1ac03380631636 0x306c059813d02e6))) (q (q (w 0x19441078ad90056 0x70424d813f03b2 0x6b404586f680a7 0x324650405380a6) (w 0x108469d80e91636 0xac60d80b300a6 0x19441078ad903b2 0x272029c13f0936)) (q (w 0x18e24d86511682 0xac60d80531a65 0x83c32881d915b2 0x168a029c49b027e) (w 0x1732045c29d0fbe 0x17cc5b1409d8d82 0x148c40640c388be 0x13242bc41159066)))) (q (q (q (w 0x22c43dd821a827b 0x6764c3877a82e3 0x9412741ad85b2 0x85403141c18192) (w 0xf340828ade80c7 0x1bec29f887083b3 0x94668486e6841f 0x13f2148c0390d71)) (q (w 0x254431821f0fce 0x26f46208423084a 0x1b4204ac3a30f8a 0x16d41b2421f876e) (w 0x4fc03c807f0422 0xec446a8c308537 0x4fc14d83410756 0xe7408882f88537))) (q (q (w 0x20343e889bc8223 0xe7408889790416 0x1bd409f829b0282 0xa4437a41118522) (w 0x9ec47b429180fe 0x9ea14dc42311aa 0xa6e14d84b10eca 0xa4609f829100ee)) (q (w 0x5041ce85bf18e5 0x4443738291029e 0x1c6c00e840c8223 0x21d4197833b0ee2) (w 0x12d41ce8bc31496 0x7621384b108f2 0x109c25880310495 0x7609f8111003a)))))) (q (q (q (q (q (w 0x12c400e82971019 0x7609f8111084e 0x12c400e8ae904f5 0x21d409f8111084e) (w 0x44200ec13f0536 0x4fc63040318086 0x35a021c1111a32 0x18b43038abb0262)) (q (w 0x21d411689f50d4a 0x32b438086eb08e2 0xbb40bb86ff047e 0x4fc133828b051e) (w 0xabc08880350dd2 0x1b4400e86f50086 0x85c17d40318062 0x5da021c031027e))) (q (q (w 0xc4021813f0f26 0xc41428ca88063 0x4fc46f40438222 0x84419b40318062) (w 0xc602186fb0062 0xa621480c90051 0x162021c40f0b99 0x7600e86f50062)) (q (w 0x217a018c07f05e1 0x16c18481770632 0x170c149405980ba 0x3bc04685b50346) (w 0x7409f80250382 0x12d432840d78192 0x35e00e813f01ae 0x35c088c4b51069)))) (q (q (q (w 0x44206bc01d027e 0xa2088c01d027e 0xa625b8a4b025e 0x3bc07480b300b1) (w 0xa432880250382 0x4fc06b81110192 0x12d43b44029803a 0xa600e813f0052)) (q (w 0x174043806700a1 0x1e443b48651004a 0xa400e813f084e 0x14601881428053) (w 0xa600e8029106a 0x194468d84270dc1 0xcec00e813f05e2 0x1fc0a140598052))) (q (q (w 0x16401280d7906a 0x740284025803a 0x292c03286d280a3 0x1405984b108f2) (w 0x14421380c901d2 0x12c202cc025027e 0x93c07480590172 0x4fc02880c9084e)) (q (w 0x27c2028c025000a 0x16d414981a3162e 0x2d0407781c10b86 0x4fc06480e90166) (w 0x19443b48835004a 0x96014801d00a2 0x942108b41041d 0xa40288651106a))))) (q (q (q (q (w 0x41422a4025803a 0x2cb40044029879a 0x743b480250052 0x1bec03186e68053) (w 0x194437a85410a9e 0xc23e801d0dde 0x1da401280090052 0x1e445994051803a)) (q (w 0x14406280ab138a 0x1da441a80290902 0x1c02014c01d0ca2 0x1da41e6810500be) (w 0x10240774051803a 0x5dc01680850346 0x2cc09d87910612 0x12c1a885e30162))) (q (q (w 0x120c02b801f0212 0x4fc02887010012 0x19443b48835004a 0x133a00fc029003a) (w 0xc2401680871682 0x12c1a88c8f0df2 0x20d409f805706b2 0x14600e86510ed2)) (q (w 0x12044e2802d1a75 0x4e412381e280b3 0x2ac1e680a900b2 0x9409f80510012) (w 0x743288769106a 0xa400f87d70bba 0x7e012801d0ed2 0x11e409f84270961)))) (q (q (q (w 0x7c00e8031003e 0x50c37e8d1a8053 0x7e00f8029003a 0xa600e807f0635) (w 0xbc468d8bc3165d 0xa600e80290dde 0xdb41b88c2707ad 0x16fc1924031860e)) (q (w 0x1bd2028c32f004a 0x2941eb40598046 0x2d0459740318062 0x20d421086ef0ca2) (w 0x1be202fc01d0052 0x152c2a386f700b2 0x16600e80290dde 0x21d41e280310611))) (q (q (w 0x3143b8840d005a 0x4fc028805f00b2 0x19443b48835003e 0x1bb200fc01d0052) (w 0xe9c1074029803a 0xc600f801d0ca2 0xe9417881591a35 0x7e018801f003a)) (q (w 0x4fc178891b0ca1 0x4fc25a4031803a 0xc043734051803e 0x17e03586e680b3) (w 0x1ac2b78b5d09fd 0x153437d86e7042a 0x437a40638a7e 0x7c031803080cb))))))))) (q (q (q (q (q (q (q (q (w 0x34ec00440638dee 0x18c181802d157a 0x7409f80510ed2 0xb600f8031004a) (w 0x1ac3c382770111 0xc2402e813f04c6 0x7c01884290842 0x7401684270ed2)) (q (w 0x7c00e803101ae 0x303459f401f9062 0x15c05880df011a 0x16fc2da801e805b) (w 0xc660686e6803f 0x3ba028c2150dcd 0x18e015808d0346 0x1fe05882c50269))) (q (q (w 0x2408381b90555 0x4fc02d82c903d2 0x1da441a801f004a 0x306a02dc01d0ca2) (w 0xc3c37740858442 0x21e29e86f905fa 0x170c11e80850df6 0x21d409f84210f22)) (q (w 0x5dc0158107000e 0x7c328883500b6 0x1942044c01d0ed2 0xc1c3b48107010e) (w 0x1bec0038875047a 0x5dc41a802b010a 0x4fc3b4865100b6 0xa0a042c01f003a)))) (q (q (q (w 0x5dc04280878196 0x7441a865100b6 0xb543774085827e 0x68c3738d030a9e) (w 0x1c09f80f114c6 0x2a632888350056 0x1bda022c3110089 0xcbc18b8063005a)) (q (w 0x9405480b30612 0x16c0bb8089010a 0x1da4083807f0ca2 0x7409f801f106a) (w 0xb4017830e805b 0x2cc18480450dde 0x21c11e80850152 0x21d432880250112))) (q (q (w 0x41c03f8177000e 0x7c00e88350ed2 0x2a32003c05b027e 0x5dc0158d390346) (w 0x314055807f026e 0x4fc00380090206 0x1da441a801f004a 0x1e02d801d0ca2)) (q (w 0xc240bb823305b5 0x3140558b330056 0x243c88d3b0206 0x16c003805700ba) (w 0x4fc41a87690ca2 0x1e00f8025003a 0x5642138c251a35 0x1c00e813f04ba))))) (q (q (q (q (w 0x1d9c0f3401f8052 0x109c25888751a36 0x4fc00e802904ba 0x16fc39f4025800e) (w 0x7412e80251786 0x1e00f8029000e 0x66422284cd02fd 0x303c2e7832d0016)) (q (w 0x19a434780dd0142 0x196c329860f0c5a 0x9d405e80551216 0x47c09088b08017) (w 0x189c306863101b6 0x86a00ecbeb0c56 0x164432185f1055e 0x7e25287970ce6))) (q (q (w 0x1b9a012cc2f0dcd 0x22a437340298366 0xb667d86e68057 0x256a017ca190eb1) (w 0xad450e4045871e 0x16e3028a1880af 0x2c26584d110f5 0x2d6406a86f703d6)) (q (w 0x2e37986f10dd2 0x1baa02ec1a10dcd 0x25cc50d40639242 0x11941e08593007e) (w 0x1f2433486a70ca6 0x1fe40e283fc80ff 0x1b9a042c78b0c52 0x8140db40879242)))) (q (q (q (w 0x2c243734089806a 0x1fe4042802e8153 0x7da017c7f90e4e 0x104c03f40858206) (w 0x34d42ac86fa8163 0x1dca059c6ed0dfe 0x1c4205cc76b0a8a 0x8240ba40c58a8a)) (q (w 0x18e69b80628193 0x1bb4159846700d9 0xb645a440cb8dea 0x1f0c60740d7887a) (w 0x376159817081b7 0x26242c681730449 0x148c2cd81d11692 0x1c3469b874481bf))) (q (q (w 0x3a639287170e86 0x22e2077c4490715 0x1e342e440f199be 0x15a410084e913a6) (w 0x1722084c5930ada 0x190c3c589d31222 0x147c2f086a50d46 0x4262c982b50212)) (q (w 0x1ac10a8c510a71 0x123421f4111874e 0x33d44018294823f 0x4be49f8a3a8243) (w 0x116421c85ff06b9 0xd4c23b87e51866 0x1f8c4b541318006 0x271414a41359196)))))) (q (q (q (q (q (w 0x4de1a983a7127e 0x4ee18983a10709 0x2a442798cc30add 0x15741e488850612) (w 0x63443e4141820a 0x11fc0a0406f80de 0x56421f82f08283 0xacc50f4175827e)) (q (w 0x314387417f88ce 0x6660798b78818b 0x3b2063c0c70dcd 0x1aa409840ed921e) (w 0x68623c804c8263 0x2a0a0d1c7ad05cd 0x232c3db8621118a 0x23bc28e81f308e6))) (q (q (w 0xe8c1a98b4d052a 0x42662581088367 0x26420dcc95705cd 0x7060008a09116e) (w 0x117c0e2c38f0529 0x1b9a0f1cc0f1412 0x199c0c8406780ce 0x2d0a0c8c3a31582)) (q (w 0x241a0f4c2810a52 0x24aa0fbc271057e 0xcf428b4209842a 0x14a40f483a913b6) (w 0x152c36b41e98a46 0x8565e186ce841f 0x74210bc66b0945 0x2ec44478b9503aa)))) (q (q (q (w 0x12e40a3845c83a3 0xd4c2bd8579077e 0x7561688c0a828f 0x4fc2c186a9117d) (w 0x75c0bb4221800e 0xbec1058211040a 0x26c62f41d7827e 0x4ec56f88ef029e)) (q (w 0x271408283130662 0x26e0c38353027e 0x53e1c68a6714c1 0x22241848709064d) (w 0x1ac308418799f2 0x9d404e4205874e 0x3aa04ec41b0b26 0x1e043ca420b85ae))) (q (q (w 0x84c5ed42258e06 0x1aa43b2833300e2 0x23bc14a84751196 0xe8c0018933169a) (w 0x1cf413c8b3e80e3 0x8fe1d1803502be 0x1ac1e784c31249 0xd4c56f8b7910b2)) (q (w 0xf1c22b42478006 0x94446f88ec8497 0x1ac10881fd068e 0x16fc070406b83d6) (w 0x94607f899c83fb 0x1aac37d83950e01 0xe9c4e6425d8de6 0x181c4af829884c7))))) (q (q (q (q (w 0x2ae433981af03e6 0x2402681e3015a 0x1ac28886ff0de2 0x1bdc37385b30b7e) (w 0xc37d853f0a86 0x9de1a986f50dd6 0x484291899311dd 0x8b413b412199ea)) (q (w 0x9de37581210b56 0x72c46f8a8902ed 0x20ac636800f0426 0xc13b86f901ee) (w 0x104c22f85528397 0x144437f86f1009a 0x1bdc37385b30b7e 0x16ac37d853f0a86))) (q (q (w 0x240ec850484ef 0xbe4448828d05c2 0x22410982fb11be 0xc01a84c311fe) (w 0x1a9c0a341d986a6 0x78c33986690c0e 0x16cc37886ff10da 0x1bac11681d90b7e)) (q (w 0x22120a3c70104ee 0xb8449883cf02a2 0x237c17c8177153a 0x21d40448213030e) (w 0x51c5ac80d50092 0x51e380835304ee 0x1b443788673119d 0x25e437f85bf1362)))) (q (q (q (w 0xbe42d98267055e 0x33241098b5905f6 0x1be407b882b18da 0x1c0437a86eb028e) (w 0x202c3ab41478396 0x1ac400879d01c2 0x150c37b86e70b7e 0xd42d586fb0a7e)) (q (w 0x5da0a8c6f30dea 0x84c17d88df187e 0x7662e985bb0397 0x1bc40618413007d) (w 0x131c65b85bf13ee 0x1bd41ba81d90986 0x1bfc29185030de6 0x72c06a403f8ba6))) (q (q (w 0xfe0a8800f007e 0x2594368876103f9 0x19ac30387db0d3e 0x1e7412e86730cd2) (w 0x150c37b86e700d6 0xd42d586fb0a7e 0x1ae2061c7010de6 0xabc37f87550c06)) (q (w 0xbe4133828d02ee 0x22410982fb11be 0x54637b854d0dce 0xdd42df80b10de1) (w 0x5445f385030de6 0x54637580c30e02 0x6a406d851f1209 0x1bc437f8177055e))))))) (q (q (q (q (q (q (w 0x2f8c17d88df05f2 0x354044821310ea 0x2d8c061815116b2 0x1bac0a3803f0e02) (w 0xe3c10b403f8dea 0x1c042b683230187 0x1b4400781e508ce 0xabc4bc81771706)) (q (w 0xbec46f82f91662 0x1be44158c6d0426 0x1bcc37a86eb007e 0xfe01a86e9028e) (w 0xfc40641479062 0x5dc51a8b4882a3 0x72e0078cb713ee 0x1d8435c86b30139))) (q (q (w 0x8bc2a786d10dce 0x1bbc37f84130e02 0xfc37880350dd6 0x5440e585bf0b66) (w 0x20ca0a3c6f5028e 0x16a20a3c147007e 0xd43748147007e 0xa6415788a2807f)) (q (w 0x16c40f186730c0e 0x16fc2d986f10dfe 0x2405681af0dd6 0x5ac00183531416) (w 0x200c67c813b03e6 0x2402680ad0906 0x14fc37386f71416 0x8b437a803f0a86)))) (q (q (q (w 0x1361a980030dd6 0x1bd402682770e01 0x56c071404d8df6 0x104c3c186d102ae) (w 0x16cc37886ff0782 0x1bdc37580350b7e 0x1bec02686f30a7e 0x2034415803f0dea)) (q (w 0xec061404d8b56 0x2e0c157861508ce 0x82c07582130da2 0x153437986ab0dce) (w 0x1bdc1ba812104c6 0x1a02056c5031062 0x7442c886690972 0x3ac5a4845f0942))) (q (q (w 0x1bc416889810826 0x32dc2df822d02ee 0x3c5bb80ad16b2 0x2d8a056c6eb009a) (w 0x8943cb845f038a 0x1bfc436878904ea 0x24e2061c6b90e02 0x1acc379841506a6)) (q (w 0xe3c2da80e10de2 0x205c16781250e82 0x55c35c80c3051a 0x20c40568035007e) (w 0x1b9c044804d0426 0x1262061c6f70a9a 0x1bcc0798353133e 0xadc11683b71026))))) (q (q (q (q (w 0x1792070c7010da2 0x19bc34e84a313c2 0x6bc14c86350c5e 0x1bfc1478881146e) (w 0x5ac23882b701c2 0x8b426180c30da2 0x2b438086eb007e 0x20c43738213040a)) (q (w 0xd437b854d009a 0x24e40828a9c8187 0x2c3788353030e 0xd40ab86b90d66) (w 0x1bdc2a686e71062 0x2202005c6f10826 0x147c2b5883b0352 0x1b4423882b701b6))) (q (q (w 0x2f8c37886ff0016 0x84c06188750092 0x20c437b854d0dce 0x1c04375804d007e) (w 0x122c04e400b815a 0x1ae45ac87010dfe 0xfc01a81570b66 0x27600580ad0dd6)) (q (w 0x2d6437f8aa5045d 0x1bac04e86d10016 0x2c2d980ad0e02 0x27610786dc8017) (w 0x672056c00b01ed 0x16fc019843b0ec6 0x2c54540818502ee 0xb5c63688330426)))) (q (q (q (w 0x1be401f815702b6 0x3c2e980ad0016 0x7540b54033809a 0x2a04102818502ee) (w 0xcc63688330426 0x2c37c803f006a 0xce026800f015a 0x1bfc368822f16b1)) (q (w 0x211c26d8a808187 0x55c4bc811d05ea 0xfc37f8aa50186 0x2b401987011992) (w 0x31b402682130dd6 0x16cc01a800b0df2 0x4f42e5400b815a 0xce11685931576))) (q (q (w 0x12c2005c00b0de9 0x10e201fc4770796 0x1b9a026c3530006 0x169430a40ad8422) (w 0x30e41886f70746 0x36e005877901ee 0x24f4487823f092d 0x2543e289490966)) (q (w 0x1a440aa40958746 0x1bc401d8bdb0d06 0x35443a854d0426 0x9d41db8469056e) (w 0x2e3435c86d11706 0x1bcc04a816502be 0x2c24d837500e2 0x1bdc37585030ef2)))))) (q (q (q (q (q (w 0x20c406d86ff0e02 0x2c4413d40d581ee 0x36e0958c3711a2 0x2ecc1a78b81126d) (w 0x84c0a485b51976 0x1bdc1d1854d0dce 0x174c06d815f02ca 0x13dc47040e19062)) (q (w 0xe8c4c781f5095e 0x1de407080d481c7 0x4c408a40d58016 0xfc25880750b0e) (w 0x9d402d403f88ee 0x1ae420786f10d66 0xd449387e50b7e 0x1bcc4068b590dd6))) (q (q (w 0xfe5ac86ff007e 0x22fc2df85a10d51 0x1bc203acb59101a 0x5641ce86b90d42) (w 0x1d4379821f101a 0x1bac01f870110da 0x13201fcb590dfe 0x203403ac353026a)) (q (w 0x197a075c03f02be 0x1bc43598683003a 0x1ae413a86eb006a 0x1bcc5c185bf0dfe) (w 0x5940af86d101d6 0x3540058b59007e 0x1b9a00ec82b0dd6 0x63437340eb8312)))) (q (q (q (w 0x4760c186e6822b 0x1b9a092c1bd0dcd 0x7c4373413183e6 0x4f645586e68277) (w 0x1b9a0a3ca5b0dcd 0x2c1c37341498b16 0x55656e86e682a3 0x1b9a0abcb230dcd)) (q (w 0x29d4373415b95de 0x6165a886e68307 0x1b9a0c3cb2b0dcd 0x182c37340d381a6) (w 0x63652786e68313 0x1b9a0cecbf10dcd 0x272437341a99616 0x71612286e6837b))) (q (q (w 0x16ea0eac7ff0dcd 0x28f437341d983d6 0x7ce4ee86e683e3 0x1b9a0e8c1eb03a1) (w 0x331437341fd970e 0x54e0a986e68417 0x1b9a107c84b0dcd 0x23c437342118e62)) (q (w 0x85e3b786e68427 0x1b9a10fca3f0dcd 0x81c373422594ae 0x8be60586e6840f) (w 0x1b9a11fcb0d0dcd 0x2bfc373424595a6 0x98e64b86e684bb 0x1b9a13bccf30dcd))))) (q (q (q (q (w 0x20543734279907a 0xa1667586e68507 0x1b9a145cc710dcd 0x344c373429188da) (w 0xa5e59086e68527 0x1b9a14dc58f0dcd 0x34a4373407980f2 0xafe5a586e6853b)) (q (w 0x1b9a091c1230dcd 0x7ac1ee42cf8702 0xb5e3b686e685ab 0x1b9a16cc6cb0dcd) (w 0x1354373427f84fe 0xb7643286e685b7 0x1b9a16fc3150dcd 0x93437342e1925e))) (q (q (w 0xb9e2b986e6849b 0x1b9a176c96f0dcd 0x9cc37342f59362 0xbf61ff86e684e7) (w 0x1b9a0ddc1bb0dcd 0x2044373418b8316 0xc0e42186e68603 0x1b9a00dc01b0dcd)) (q (w 0x86437340c98192 0x33606686e68433 0x1b9a183ca810dcd 0x6dc37341bf837e) (w 0xbce17986e6836f 0x1b9a160c2c10dcd 0x984373406380c6 0x7fe0ff86e684c3)))) (q (q (q (w 0x1b9a044c0890dcd 0x2bc373405380a6 0xc3e30d86e6815f 0x37a102c2050dcd) (w 0x1bc37340df83d6 0x6ce0d986e680df 0x1b9a0f5ca0b0dcd 0x75c373414f829e)) (q (w 0x1ae03586e683af 0x1b9a088c1110dcd 0x1c37842098412 0x20c403581f88627) (w 0x1ae37b813f0a9a 0x2a18ac86d156d 0x1ae07b86f500d6 0x1a9408d84711025))) (q (q (w 0xc0c17a86d10e02 0x10435c82af016e 0x4fc0fc8039015a 0xb4c1074039845a) (w 0x1bfc147828d00ee 0x1bd40eb82670072 0x1ac5ac800b0dd6 0x4fc0e58caa8073)) (q (w 0x10603580390016 0x24ac17d89791559 0x1bbc111867d0b5a 0x150c37d854f03f2) (w 0xe4005813f0082 0xe45fd806b0dea 0x132005c0350dd2 0xa5408b89291a4a)))))))) (q (q (q (q (q (q (w 0xe60058353026a 0x10600580c30ef1 0x2c00e813f007d 0xfe4d186ba803b) (w 0x72026c5b301c1 0x20ac29f86f70b66 0x2f1c5a4401d8df6 0x26041688a011046)) (q (w 0x30c65b81770b8a 0x154400585dd001e 0x88404a406b803a 0x35441886f7027e) (w 0x1ae203bc01d0016 0x12cc350827b15d2 0x16fc1d186f30de2 0x2b600e800b0072))) (q (q (w 0x95434b80430961 0x99c15783af05ea 0x268c17d82f91882 0x2c05686ef0a9e) (w 0x1bc2021c6eb003a 0xbd42df869711b6 0xe4377854f1346 0xedc15b82750de6)) (q (w 0x57c0b286d10d72 0x1c0443680770086 0x1bac00e800b00d6 0x235437840398dfe) (w 0x2374460887b06d2 0x5e401082550d72 0x84427484f302ca 0x268c2b6856f02ce)))) (q (q (q (w 0x1be441985490746 0x74005803501ee 0x1c409f80948043 0x16a406a86f70082) (w 0x1bfc010803916b2 0x74026801d0016 0x2e01a86e90016 0x5ec15880ff02dd)) (q (w 0xa6414f824102fa 0x189431781571576 0x464368863b028a 0x824379865102fe) (w 0x148c37686f50242 0xd140d78831045a 0x130c0ec87bf0a2a 0x34d437b86ff0dd6))) (q (q (w 0x1de429182590016 0x35c4c5892a803b 0x1bb437a8ad70ca2 0x55c0a240218a46) (w 0xacc01d403981ae 0xe43688b8308ce 0x18f42a682090d56 0x48437980210232)) (q (w 0x1bd4375850306ea 0x20c4291800b0dda 0x1bdc37f8779003a 0x6bc28f8636803b) (w 0x861a9851d0a26 0x2d8c42a80fd0625 0xe638082b50de6 0x21b401c80211061))))) (q (q (q (q (w 0x1c0415a822d0986 0x34d400e86ed0dd6 0x8600586ff04b2 0x19bc43a81e30de1) (w 0x34d437f89d10c82 0x10600586ed0dd6 0xe9c123892d1335 0xc0208ad70ca2)) (q (w 0x10600586ed0dea 0x1bb415a806d0325 0xb5c11f81948087 0x1534029805f00a2) (w 0x10c09f8651074e 0x1045b189a50d72 0xad437b86ff0dea 0x1bec37686eb0e02))) (q (q (w 0x14fc01088310016 0x7612c86f7003a 0x2284185865307f5 0x78c67c88890cd2) (w 0x2822010c41306a6 0x6e2020c413008a 0x2302021c0a1099a 0x7a414088310b0e)) (q (w 0x11637b82ef0a46 0x2c3c28f89930309 0x230422f827b0bca 0x20c43808bc3121e) (w 0x1ae43418042809b 0x12443a86f1009a 0x1a9c34f878b0066 0x18fc41886fb0c4a)))) (q (q (q (w 0x34dc29f863b0c7a 0x740228701056a 0x34d437686f70dd6 0xc6a019c2590016) (w 0x532021c13f12fe 0xb040b38bc300a2 0x1bb45f286fb1062 0x2c00e8033027e)) (q (w 0x125a00ec6f70a9a 0x12cc4a4874f0d52 0x1bfa019c3a30f8a 0x2c376401d803a) (w 0x1263958008808b 0x50a026c5b50039 0x10d446b82f112aa 0x247c67840438086))) (q (q (w 0x7542b6406b86ea 0x1c629283990696 0x1de33f862f03a5 0x18ec13389d10089) (w 0x66c2b0862f0bb6 0x1aa418285ff17ae 0xd4c289801d00e2 0x6ec33a40958ef2)) (q (w 0x1ac38080950612 0x1c4375822d0986 0x2563bc804d003a 0x14541a2851f0c11) (w 0x104404840a18a3a 0x110c3e484a306c2 0x18d408086630cde 0x2840d782990116)))))) (q (q (q (q (w 0x2b3c37982b50782 0x140c1ed86ed0dea 0x8b4261806b06ea 0x2d8c26b408b8de2) (w 0x2b2c100851f0dda 0x1c0404583090cea 0x130c035800b012a 0x743bc80710dd6)) (q (w 0x1acc32b404d809a 0x1ae378840f085e 0x745f18caf0099 0x22e0288204809b) (w 0x1de40268caf0ca2 0x2eca026c00b04b2 0x31141a181f513b2 0x952048c3a300e2))) (q (q (w 0x1ea45d94095961e 0x1c0404a8a4b1596 0x4fc67886eb0dda 0x230422f83a3188a) (w 0x2441ba807111ae 0x743bc804d0986 0x32bc00e8be30016 0xabc5a4401d9062)) (q (w 0x1c600784ba809b 0x1bfc37a84130165 0x2c12c80918de2 0x7204ac01d0b7e) (w 0x7ac0d040ad8b7e 0x1acc44a40b386a6 0x1bc424681590d06 0x213469b40b78dfe)))) (q (q (q (w 0xf0405b8701062a 0x96437880b30de6 0x37436840b78dfe 0x203405b80751706) (w 0x1bfc67f86eb0dda 0x2b404a800b003a 0x18145e8407584b2 0x26e04d86bc812b)) (q (w 0x80414c87bb05c9 0x2b64418a9b035e 0x5e406c82511031 0x93a056c22d015a) (w 0x324c4cc808111b2 0x261c05740818156 0x20407980ef0742 0x17c189813f0062))) (q (q (w 0x3fc14f40318156 0x189c25e86310cee 0x5e40d78abb01b2 0xabc0188a9b0a0e) (w 0x8b405d80bf015a 0xc618983c100be 0xe637f886d0071 0x26c379805b0062)) (q (w 0x1bd4209880d0046 0x140c32888350ed2 0x33fc03a8313098e 0x1bb437582590dfe) (w 0x18c00b003a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928528602734689),(1,14698537099),(3,1761313),(5,1581242),(7,139104395567159),(9,1139543211910078497),(13,70730499339660705473593390),(14,129208052826167),(15,42041297796421577053251128640680681504),(16,5132031527738662961512994283642912),(17,8671010151720326799393),(18,106115422855214),(19,1008920128266493985),(20,102815948431406),(21,842268248410013742),(22,1058448728111824942),(23,69955653855569445169670854628402978838),(24,614090803705704117322767589422),(25,5111781311226158132898731801182364),(26,1581239),(28,5111781306087595692236123673133111),(29,4649849668905177246855952763819621033412083729),(30,1414163272303001611),(31,1085473624478236718),(32,7140004938915411448747889822990368),(33,1139547610023460897),(34,1523776),(36,932325396812218414),(38,1139544862318485565),(39,557139214337006854426701906062),(40,132503030603822),(41,72846451466280094962925601),(42,12618117929805699014681),(43,309521584070535900715809177632),(44,1085481321059459118),(46,1058448727105191982),(47,113809185431598),(48,1139532214645751841),(49,6490952942770394932180088216993824),(50,1035951071879544953),(51,79724190687278),(52,614091105900306089425457766568),(53,41376623181589497702688905169403076640),(54,614085966415816465603772252192),(55,70730683775565247242362926),(56,139104932995127),(58,614090803705532941500238118944),(59,68623667182174859123574526721586061362),(60,102814068359201),(61,139102583791803),(63,20771641890459601515178760084308738080),(66,102816485187731),(67,96722736381093845670412320),(68,1058472369222688814),(69,1085481321864765486),(72,74962256262186366578114592),(73,28110587807869520008265734),(74,2454456315757160154205651422355478),(77,581901642195339221187691700257),(78,126457662898204),(80,581900129045392941349270601788),(84,1058470170803527726),(88,2535600816706494325583344669671456),(89,71032915311551844401258542),(90,65289853400927223210492040),(92,136355147202680),(96,1058466323049701515),(98,128658296979510),(99,579425459257975626490215931950),(100,8892366574258851520558),(101,5030592236878368481722502595477533),(102,8892384591956231323694),(103,126946066059707925521997880),(104,933935),(105,9002857887514409975854),(109,1135044011470102688),(111,42041866001037801945564245711974719535),(113,623997044324487281515031126223),(116,6490995069909336106780441988153376),(117,100616522227758),(118,68009604453651418717520008),(120,8634071641874446803142),(123,1917158),(125,15705358542),(126,2535600816705977789725482202652727),(132,40047557459937898337490874703765004320),(136,5111763977948954719372634825564206),(138,127004801294382),(139,123709286916303),(140,792358098593123057195991621664),(142,92919940833326),(143,9335065925023383658641),(145,1103511113872875566),(146,102815813951534),(149,1121528813467205789),(151,72846304040973788767707338),(152,97318255845422),(155,72846451641947975603953809),(157,97318256042030),(158,93469830922286),(160,344406966280491768507586953074131191619699),(161,105563586494497),(163,8892380109248801128494),(164,6899902023371278147630),(165,4612122915974116999197),(166,83572547919905),(167,69520872489714884996612142),(168,76473413397078220452659246),(169,72845861012834956428271662),(170,846779546095403054),(171,132503232192558),(172,123708950945945),(173,101716235460654),(176,139104932602043),(177,123708950913169),(184,299616248522722925113529073690),(186,8302025738899659399201),(192,100616656707630),(193,71032730812578761746235438),(195,1085496717980573742),(196,1085460978416599086),(197,824250549150687278),(198,9335110967618539069486),(199,134702389682331),(200,623996742093032377857737351310),(204,1058466322848006171),(206,846779545893888046),(209,37783211994006760236449824),(211,1085491220019945625),(212,842274846687969326),(213,9335065931621728469106),(214,1139543210299138205),(216,1013430876330533017),(217,337600155745879753935163491775910526369838),(218,76473192207307014848250063),(219,8671005642625155178542),(222,8080516174183534911534),(223,71032730817071915744944174),(224,3925268755097155835068081283631815346501640224),(225,1058470170803527819),(226,1085473625216540718),(227,9335115480016474161266),(228,1139547611097399503),(230,767611684168065468537604784168),(231,119860794843279),(232,9335137998015013797935),(237,1139534413333717165),(239,9335156013512968044752),(241,871580820129416288927610495008),(243,123709890822259),(246,6369444173129812637842476311650351),(248,1085468126920122414),(249,6936818045460759494702),(251,614087780321099807087980453945),(252,9664471073),(253,71032878246906565814698030),(254,1058470171943985198),(255,1058469619772219438),(257,9335043393282626437235),(259,8670987630975223283758),(261,71031291808886434852552750),(262,97318121644078),(265,1040428280677720110),(266,9298244504365405536280),(267,1085494517279367214),(268,71032915140374922225860654),(269,11806461178467179749408),(270,8892398120348642025670),(271,8597218666330316947502),(274,1058449279075696686),(275,623994626325274096917018099884),(279,8892199941622327353390),(282,842266599142613106),(284,842273747041992818),(285,102816350888050),(286,819754100241612915),(290,8892389095555858694190),(292,76473192207307015183794383),(293,990912328840200306),(294,9335065914029139451950),(298,132506252452040),(301,1135012671697158205),(302,62266173729764506728448046),(303,123707944304673),(304,1085458779393286190),(305,9335137998015013806126),(308,299610809352780439751368302624),(309,1842038771873669164),(310,1013430326775996573),(311,96723215973969593341706272),(313,9334894760748007702574),(315,1058470171138678830),(316,76171219020335034714685486),(318,113812004331655),(319,8486434621845811585070),(321,9335137998013403193390),(322,1085494515199189038),(323,1085491215993086097),(324,9187577554574280925337),(325,1040445324785672238),(326,136902151184556),(328,986391134677852206),(329,8080525187430506258478),(331,72844680538322124657705006),(333,932341891231440942),(334,71032730812578761746489390),(336,74962403881174953736159346),(351,932338592495321134),(352,932350686451318817),(359,8892371099300633321518),(362,5132063720829809704225341080231983),(364,71031291678273249297186862),(365,9298240006267967332398),(366,76170997641370311213563950),(367,623992811276126010016428933166),(368,1058448726903808046),(371,42041724009313784533883322456970518574),(374,72846525437937515333238830),(376,105563317993505),(377,1085495067505139758),(382,1085496714423746606),(384,842267148361449518),(387,8633913992795328397358),(390,126457662332999),(391,9335137998015349202990),(393,704545),(394,916151800547920149614061641783),(397,12886179873),(404,1058448728715903022),(412,581898015048859899945064489075),(415,284745856257174233466464870422),(417,1121528812326428718),(422,1121525514932789455),(437,1085491218744877209),(446,8892393620597305336007),(457,7140032177226189398194071995605024),(483,120410819158130),(485,9335110970919221928151),(487,120410684416114),(490,963886882650996851),(513,72846414689911934054695119),(527,309521584070553915114050027549),(534,139103724642491),(535,136903761952921),(536,134704470073458),(547,8634058125027579355278),(550,9003029042994028437618),(565,1080969475833340048),(578,8892389116998886039767),(596,842271545871089778),(597,15705333875),(598,69521536640073127620591777),(605,139104932995244),(607,124808731189362),(609,15436898419),(610,15235440754),(623,15235178610),(629,8043627195683057139855),(631,931039717331005828323848421448),(636,136349642924089),(640,14161436786),(642,1117019165787865203),(643,96768432914478),(656,33853944816841031007174696),(667,986399381619105906),(686,1139531116342124698),(698,1022601344229814078840305811543),(703,1058449279075876910),(704,68312389427989571186147442),(705,8670983144970533838963),(715,990912328974688403),(716,121510196109427),(719,76473708689116178658041971),(720,8302021239149329752179),(726,1085494517682217105),(727,132503030833198),(732,626472622171535567917967384691),(738,9335169526510873321587),(745,139104932995265),(747,1139516821147631786),(756,1135037413930401981),(758,6936818046562150465651),(763,213856219643910),(765,1139527816330846322),(766,222652312666118),(768,129205167022126),(771,3547451),(777,6936818044912748806259),(785,11437526296992653131814),(786,3383607),(790,3547447),(791,3383611),(796,1103481976277581939),(801,3547457),(802,1062978719843835950),(805,8302021240799134081227),(807,1135043461982658675),(808,123158188392481),(809,3383639),(810,6899902032168378056819),(814,916151799441142539984130727986),(823,3514721),(824,623996742093032377856596476104),(826,9187564032779678744752),(828,8670983143871089336523),(830,1085473625686147217),(833,136349643120727),(834,3449203),(837,1085491220019650705),(838,11806208973589243494429),(841,9334894774494520754291),(844,132505983885488),(847,3416445),(848,36574286205931623916429337),(851,3383667),(852,1058466323519627468),(854,74962293205220159091564751),(855,1058448728581586990),(856,129207046324394),(857,117659959230487),(858,16108044494),(859,8486322022506594091054),(861,96768433111086),(866,8080637785666051260531),(867,869297544567799922),(868,9335065932723656450247),(874,950359589014364275),(877,1013430325232271517),(879,128658296766492),(881,106114953125934),(882,9298140883638609731611),(897,309521584070576447957808676896),(898,995415378242396315),(899,71032730812568866141732910),(905,1139539912234213546),(908,9298240006267967348906),(917,113809051148334),(919,128658297061440),(924,126458871267424),(925,15237528551280588808214),(927,16108011726),(933,126457663193152),(936,1135030266030686301),(942,138553901826172),(948,123158188490785),(954,138554170458236),(955,128658297274458),(956,1966310),(957,9335137989766931775669),(965,3449209),(967,596758433233301089616807788576),(970,36574286124867380446691360),(983,16108044518),(985,8486488679886492393677),(986,11806479192865622130736),(994,1085491219751624864),(998,2892097),(1002,309521584070549411513952895005),(1004,102814874558598),(1005,3383643),(1009,1013431426891784399),(1010,1139534415280070816),(1012,1139534414675706009),(1016,1139531116141191322),(1017,4612122915974116933661),(1018,36574286084320138514333728),(1019,309519768837001462063827255318),(1028,213310893555784),(1030,1966286),(1038,1139534415481421978),(1045,1966314),(1048,1884366),(1049,1917134),(1050,123158188458017),(1052,932345739991900206),(1062,3039553),(1063,9298244509318241452204),(1064,9335169526511208890573),(1065,623996742093032377854448730280),(1066,37783211921949166198521888),(1078,138555109056627),(1082,1761394),(1084,13651153631026661179442),(1087,37781330205425513064038426),(1089,93469629595694),(1090,132505379938511),(1091,129207784136843),(1093,1085473625686343726),(1094,129207784038539),(1095,1139543212648317098),(1101,123158255870139),(1102,2040035),(1107,990912328639144083),(1112,11585073225236054728730),(1114,138551351279677),(1115,1085481323139809415),(1116,8634058125577939419334),(1120,1085491220020134095),(1125,123709890977992),(1131,136904298930380),(1136,9298244509318241820880),(1145,8634062630277010899082),(1146,124807925784691),(1150,8634067138824709456076),(1152,1139543212648169641),(1153,1135037413930541228),(1159,123709622419609),(1161,1020135437826175646525613670425),(1162,134702725243050),(1163,12765709902292852490266),(1164,114363102093451),(1181,9335137998014611030184),(1182,8671005660219488985293),(1183,1085494517682487497),(1184,76473708761182573486997692),(1185,986403780672577675),(1197,596758433233301074223644999712),(1200,579425459774628592790428836040),(1201,1053970420540760265),(1204,1139544860908806301),(1210,8670956116774760177821),(1211,4381495706021261461097490666356870),(1214,103916265373864),(1216,1139543212648267957),(1218,4888640139939974774716667598012592),(1223,75264524637605818181296335),(1225,132506990485703),(1227,1085495067505336465),(1232,1085481872090595501),(1233,132504104607790),(1236,1139516821147566234),(1249,139100906021032),(1256,11806479192865622130720),(1263,842273747646120104),(1274,14020088512500852293692),(1278,9298244509318241714379),(1280,1139543212648243404),(1291,936862535436583047),(1305,9335137992516986142927),(1308,106115557187752),(1316,103916399558813),(1318,102816485294234),(1320,29319808829438021958082586),(1321,68010084159090768928276624),(1324,614091105900292572028834799814),(1327,981904030141407378),(1333,120411087610010),(1334,1058448727910498350),(1335,8634058125027579117706),(1336,29319845736440270149992480),(1347,8080516178031825715357),(1349,103366643761299),(1362,127001713975385),(1367,1135039063399309484),(1368,986402131404865678),(1379,1049465171377447046),(1380,1035947225669755014),(1382,129207784546474),(1383,138553095626845),(1386,623989789920938291659305222299),(1391,1058466323049865370),(1398,102816753819818),(1415,1135028616763613340),(1427,1121499673859096746),(1437,1687599),(1438,1099002567986659442),(1440,132505379938449),(1441,1085491220020134100),(1443,1058466322579603590),(1447,113643639274792352479641625),(1452,1892466),(1455,8634058125027780444298),(1456,9298280541963685331113),(1457,138553499271261),(1459,1013428127618662560),(1466,37783211921949165929889821),(1467,139104395559032),(1471,132503030800430),(1473,119857236893723),(1481,1499250),(1485,12618554794363924963398),(1486,1139543211977146528),(1490,981870491076845706),(1493,8892272009660383592600),(1495,927826745054322822),(1502,8043694750228364476572),(1504,102816485367922),(1505,132506251927705),(1512,103367622207080622914215958),(1514,8154375214670621786268),(1517,1085495068646301872),(1518,1040428282355720238),(1520,1040437628204556334),(1521,2039922),(1523,1892472),(1527,1139513522210095258),(1533,1916975),(1535,777516413555760094553181634604),(1543,12987052816778924843040),(1550,9335137985368885264541),(1551,1085496716705767594),(1553,1085496717511073962),(1556,8486515704233438339277),(1563,1121528813467697312),(1568,1085491219214500000),(1580,1085494517279621265),(1581,8892344070006086434985),(1588,792727003308638254),(1604,119857237680263),(1610,1139540460647653546),(1621,1966127),(1623,1884207),(1635,74961702814824861019668632),(1636,9298244509318174482601),(1641,1139543211977072800),(1642,106114751733806),(1643,842273747645841542),(1646,12618608887587232473110),(1648,8892344074404871397580),(1652,8486322025807008301102),(1662,136905037275306),(1663,105565331071033),(1672,76472048338016765945921697),(1674,76473450434699150415782092),(1677,105563586428961),(1683,111834788881267204559659058),(1688,113259563843727),(1690,136352328237113),(1691,96718677800160054364004384),(1695,136354878570616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536414 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xad407e8685019d 0x16e37f8701062a 0x1bcc02d848d02e9 0x1bfc67f83130166) (w 0xb0440686ed04b2 0x743758031101a 0x102018c0750016 0x16fc08c86f10f9a)) (q (w 0x2a9402b87010a46 0x16e12c86ff19fe 0x2c00e86ed0dd6 0x1bd402d86ec80eb) (w 0x3c009893a80b7 0x41462c83388027 0x14401180130072 0x1c328876900a6))) (q (q (w 0x1bfc67f86f500b6 0x24ea011c6ed04b2 0x14e007848d061e 0xf8420e836300ed) (w 0x15c0d188550c76 0x1c044368d37056a 0x140c5e186b900a6 0x14e11686ff0aa2)) (q (w 0x187c0e6816d17fd 0x188c00685fd0c3a 0x3e407a86250c5e 0x1a3419f81710c76) (w 0x140c02986d10566 0x3611686ff098e 0x5341da8217198d 0x346a029c007027e)))) (q (q (q (w 0x4fc0298bc3050e 0x1bac3768023001a 0x7412c86ff19fe 0x252006c0310016) (w 0x8e10a875b017a 0x1ed2018c3530d89 0x190c316860703da 0x32ac006405b856a)) (q (w 0xd4c354812e80ef 0xa62040c5bf0b06 0x15e40f78591009a 0x189431786a70c46) (w 0x13611681190c76 0x188a03ac0750de9 0x1894317829903de 0x3a43a2863b056a))) (q (q (w 0x2562a782590016 0x13203ac07500ed 0x5c2026c1d10972 0x2c011825b0dca) (w 0x117c42a402384e2 0x8c2c982b50212 0x16fc1d180810de2 0x1bac116804d012a)) (q (w 0x1dc006801d04e2 0x8e37f8075008a 0x194437785ad0025 0x1dc011800d0a9e) (w 0x1bba009c01d0016 0x19443b48039026e 0x4c376854f04e2 0x8c00680770dd6))))) (q (q (q (q (w 0x4e37f800b003a 0x173401cc5750d1d 0x17145008b9c809b 0x2043448d2680eb) (w 0x1bb438086ef00b6 0xc4c116825919fe 0x1bfc09f80750a9e 0x1dc01180130dd6)) (q (w 0x2d64006800b003a 0x3600e85b3003a 0x20aa009c15d023d 0x2ac1ea401d801a) (w 0x120c2ae813907d6 0x16e68a88fc8047 0x17dc2e7832b1011 0xf8c07c878b003e))) (q (q (w 0x18fc05f845f08de 0xcfc13481710fea 0x50436882b30d1a 0xc0378009011e) (w 0x1bc45528d35003a 0x11400684ab0b7e 0x964375800b0dfe 0x15bc1cf81ac803f)) (q (w 0xc1c16784db02ee 0x12ac00e800f001a 0x3441980f7001a 0xe3c29688b880df) (w 0x2e6c25280410616 0x18ec32086530cde 0x1b44037820105d6 0x194400f86f30196)))) (q (q (q (w 0x16fc55286f10116 0x34d437f883301ee 0x11400582590dea 0x7e375800d003a) (w 0x1ae4359873b1225 0x103c4ad852d121e 0x3dc1d185bf036a 0x3400e80451066)) (q (w 0x96469a801f0dd6 0x20ca037c00b0dfe 0x74037813f19a6 0x3da00fc01f001a) (w 0x7c037c00d16b2 0x7c0068bfa803f 0x7c038801c803f 0xed40288c40803f))) (q (q (w 0x1d600680f680e3 0x1d203bcbc31a35 0x105c049408f8b7e 0x15c43c81a306c6) (w 0xf437f859313ea 0x18bc353869f1162 0x1fdc31d863d017e 0x34d415a822d13a2)) (q (w 0x964380808f0de2 0x1bac022800b003e 0x1da40888832807b 0x1165fd813f0ca2) (w 0x740068259007a 0x7e037800b003e 0xb0201ec03d00dd 0x1bb402988331786)))))) (q (q (q (q (q (w 0x7c0058075003a 0x345fd803d001a 0x1bd2006c0750b66 0x3437486ff018e) (w 0x342e086e8803b 0x1ba201ec779003f 0x2d7c1934053801a 0x2e0c01d405794de)) (q (w 0xabc22f866b0da2 0x26040e081ad0de6 0xdd429180211282 0x55c39588b70a06) (w 0x413086ab1072 0x1bca010c6ff0316 0x1c0403f887f0332 0x104c10081af0042))) (q (q (w 0x1bc441c872b1106 0xdd42e180010316 0x1bfc2818053007a 0x600586eb0dda) (w 0x861d182e719a5 0x13e40d98bc3161d 0x117c12a885504ce 0x1c0443682b50212)) (q (w 0x1bd41d181ff0042 0x1bfc37686eb0002 0x130c029803d0016 0x2e4c07b80530b6e) (w 0x602985c100a6 0x532010c02700c9 0x1c43e2893d121e 0x1bfc37680210746)))) (q (q (q (w 0x952010c007027e 0x1f14259814d0866 0x7437683a300e2 0x1ba409f803d0042) (w 0x1704005800d0002 0x1ba42db800d0dd2 0x600f8caf001a 0x1fa417880130285)) (q (w 0x27f41c4400b827e 0x17040008830803b 0x1f52000c00d0dd2 0x2f4435f400d8402) (w 0x113c101401f8e52 0x26a42eb80a30043 0x21d403d40278002 0x14dc024403b8002))) (q (q (w 0x180413f8353029e 0x2a42618b930002 0x195201ec00106a6 0x229a010c0010042) (w 0x8454580a70bd6 0xf439f40218002 0x1be0b0800080a7 0xab40a486d511e5)) (q (w 0x203ac001149a 0x8cc000407f8462 0x24e5e08000811f 0x204ac2bd0001) (w 0xb1400040a3858e 0x2ae30080008153 0x2056c4a90001 0x43400040af821e))))) (q (q (q (q (w 0x2de08580008167 0x205dc2a50001 0x40c00040bd820e 0x30e1538000817f) (w 0x2063c2ab0001 0xb3400040cb8552 0x3561568000819f 0x2014c0290001)) (q (w 0xb0c00040d7824a 0x37611d800081b3 0x2070c2370001 0xb2400040e98596) (w 0x3d6151800081df 0x207cc9150001 0x8d400040fd914e 0x406545800081ff))) (q (q (w 0x2081c9430001 0x52400041059472 0x4264d48000820f 0x2085c1510001) (w 0x60c000410d82aa 0x34e0698000821f 0x2088ca6d0001 0x2bb4000402b8056)) (q (w 0x47e4ef80008237 0x2060c0c10001 0x226c0004121977a 0x4be0c68000824b) (w 0x209acbef0001 0x6a40004137833a 0x5060de80008273 0x20a2c9c30001)))) (q (q (q (w 0x292400041498fb2 0x53e5ea8000829b 0x20a8c1f30001 0x70c00041558416) (w 0x57e11c800082bb 0x20b0c5ed0001 0x1c1c00041658c26 0x5b6112800082cf)) (q (w 0x20b7c3290001 0x2a1c0004171840e 0x5e664a800082eb 0x20bdc9750001) (w 0x1914000417d848a 0x60e131800082ff 0x20c2c57f0001 0xa0c000418b84f2))) (q (q (w 0xb60168000831b 0x2043c0870001 0x2c9c0004025804a 0x6562cb80008327) (w 0x20ccc2910001 0x1abc000419b8526 0x68614b8000833b 0x20d4c6550001)) (q (w 0x344400041ad8b02 0x6ce3498000835f 0x203cc0790001 0xa7400041b583b6) (w 0x6ee36d80008373 0x20dec4eb0001 0x1b1c00041c192d2 0x48e09180008387))))))) (q (q (q (q (q (q (w 0x20e5c2d90001 0xb6c00041cd84fe 0x74e16e800083a3 0x20eac2df0001) (w 0xb8400041d784fa 0x1ee03d800083b3 0x20edc24d0001 0x9cc00041e9949a)) (q (w 0x7b6180800083d7 0x2064c0c90001 0x9b400041ef8432 0x336066800083e7) (w 0x20fac42d0001 0x335c00041bf837e 0x21604280008407 0x20fdc1fb0001))) (q (q (w 0x4f40bb400180ba 0x1eba015c02b00bb 0xf3c0d6405380a6 0x1942056c1ed015a) (w 0x2dfc14d41ad80f2 0x81e4d18852840b 0x164c238827116e9 0x2e43ba86df0e5e)) (q (w 0x3241028207018a 0x16e437a80c580a6 0x1cac10288b702ee 0x2407d80530192) (w 0x22dc3d98308840f 0x2cf2104c72b110a 0x8240bb83c70862 0x3ec102c875040a)))) (q (q (q (w 0x3da105c0b30012 0x164c0d1420f8156 0x34fc3ae874b03ee 0xabc0cd89a303ef) (w 0x60c01e80c301aa 0x846261817f0a3e 0xb8c099812d0119 0x5f40ea408d932e)) (q (w 0x2345a0807d08fa 0x5dc07e86bb033e 0x7a469880a702ae 0x236000816d0352) (w 0x1d2c04e82b903ed 0x2dc0a089a30eba 0x147c1768211011a 0x324261817f0306))) (q (q (w 0x3f601e820f00a6 0x4b632182e90dd9 0x4b433983930de9 0x2dfc0a288750de2) (w 0x66c10089a300a2 0x30c06a82af016e 0x304262815c8267 0x31a408e81cb168e)) (q (w 0x3740ab81770d76 0xf407e81330126 0x3f610780530192 0x117410f837f05e5) (w 0x29c0ab817700ba 0x6a403a81e901aa 0x31400440a78192 0x2bc05b81570146))))) (q (q (q (q (w 0x83c05381410166 0x31607e86f500a6 0x3ea099c0a302ed 0x2cc10380fd018a) (w 0x14c05380b7015e 0x82a062c0fd041e 0x130406480d50332 0x12c280810282bb)) (q (w 0x1aec283811d0012 0x24c06e815702ee 0x83c07e80c502ba 0x72a025c0530192) (w 0x19c0b7821f011a 0x4bc0a980510312 0x20d43b48651016e 0x324055803d02fa))) (q (q (w 0x6b2033c13f00a6 0x12c09f8067019a 0x2340b7404b80a6 0x1acc66e40c58156) (w 0x196c2ed840f085e 0xb8c09680f90236 0x37605586f1055e 0x1ce43a587f30139)) (q (w 0x18e42ed840f0e02 0x268c06e81610186 0x2dc05981410402 0x19c0c182ed018a) (w 0x2ac01e8c2319fa 0x2f8c44e85b50192 0xe2a025c04b00a6 0x82444281311592)))) (q (q (q (w 0x1fc40e48a6b0cea 0x12c07b40678b6a 0x68426181be8097 0x276055816f02be) (w 0x240ec80eb04c9 0x30c0a282e30236 0x2cc0a085af023e 0x7c40ba809d015e)) (q (w 0x1bfa04ec0350156 0x16dc032c1d700ca 0x14c04e80fb0096 0x2ac3d7404b8096) (w 0x24395802a813b 0x742062c0ff03d2 0x6bc08540dd89be 0x61206cc0d902ca))) (q (q (w 0x221c08740eb824a 0x3f4083810e81fb 0x2e940ec814881ff 0x1bc26181d08207) (w 0x73c480410b97c6 0x6340bc817700ba 0x15ba08ec0ab0a46 0x4be4d181d3039e)) (q (w 0x34d4376864300c5 0xbb42ef812f0d4a 0x1454436851d0a3e 0x1ba405586ff0986) (w 0x516064811d0e02 0x1bc2075c9a301d5 0x245c60783450d62 0x18ec32087db0cde)))))) (q (q (q (q (q (w 0x3ac69a86ed00c6 0x1c040a280c501e6 0x1bfc37486f3159e 0x32408e81cd0156) (w 0xa22031c04b0ef2 0x10540c986b90246 0x1ac0508a71055e 0x1bcc56787010782)) (q (w 0x147437882ed068a 0x2f8c44e85b519fa 0x4740558c1f00c6 0x1bd402587790192) (w 0x5f402c86508097 0x2ac3bc804b027e 0x71c382816e8097 0x148c0c684c309be))) (q (q (w 0x3fa031c0ab111e 0x9740b7406b8986 0x640dc807d09be 0x5f410f8ce90ade) (w 0x2ac4d1803f03a6 0x20c203ec06b00c6 0x3072025c0f70096 0x7ac2fd872b116e)) (q (w 0x87c42740a1819e 0x41444540eb8192 0x3fe4d18b61051a 0x19641880650095) (w 0x48e0bb80e9026d 0x12e02585b700c9 0x1eba032c271010d 0xc441c581310ada)))) (q (q (q (w 0x20743f188cb1206 0xf402583cd032a 0x21e0f685050052 0xf404380a70f5d) (w 0x13c3f18456810f 0x2ac4325831f0716 0x12c043872b0a0a 0x7b41e688f2809f)) (q (w 0x83462d40878156 0x1cc40e8473155e 0x5c41e6819502ee 0x7a40008acd02fe) (w 0x41c04380750352 0x13c261804b0a0a 0x6a405580fa80e7 0x160398005009e))) (q (q (w 0x13e08b8a170611 0x13a039c4730495 0x21d40568c290e56 0xc01e80c50982) (w 0x7f2027c04b00e6 0x7ca039c0c1098a 0x55c0ea81d1097e 0x6435d86e303ba)) (q (w 0x7a40d580730396 0x2ac000816f02da 0x7a401540198096 0x13c00c80fa8057) (w 0x19e42824005800a 0x2f6a027c5eb095e 0x7440ab8073843e 0x5fc0f481cf009e))))) (q (q (q (q (w 0x1ac000816d0a3a 0x22e2043c4c30156 0xe8c2e28ce10d92 0x4244d180ea815b) (w 0x12c04380f68183 0x24c09a40eb800a 0x2f6c27d8984820f 0x5dc5bf811781f6)) (q (w 0xa40558005020e 0x3ac025809d10ea 0x12c08b8852820f 0x4c40c880fa822f) (w 0x27443a8107022e 0x1402580ab0052 0x2234062409d81d6 0x3a40bb84df0372))) (q (q (w 0x406380d503d2 0x27406a800501ba 0x73406240dd81d6 0x37606e87ae818b) (w 0x21d426f81b90035 0x374064815719d2 0x2740f480d5018a 0x20aa002c00501d6)) (q (w 0xc7c1c5401b8156 0x1a64338409d8e56 0x64418888c10262 0x2cc0568a590806) (w 0xe8c282809d03da 0x14055804b0ef2 0x1032056c0ab01f6 0xcbc0168b47002e)))) (q (q (q (w 0x12c404183bb0452 0x9c28283cb095e 0x147401e804b0306 0x130c0bf81e1159a) (w 0x141424284ae802f 0x5c0e882ed0aca 0x5fc0a0844f08a2 0x2cc261804b0a3a)) (q (w 0x1414670805a802f 0x12c23b87af0b8a 0x9e00280ad002e 0x12c3d780490321) (w 0x2b400b80b3015e 0x5c07d8027000a 0x8a200bc0ad000a 0x4f40ce8c890026))) (q (q (w 0x12340b3401383f6 0x4c0e7804f095e 0x3640ed85050cf2 0x130c0bf851d03a2) (w 0xe0c5d2840c804f 0x1ab435b8599024e 0x14145b3809d090a 0x5fc01383a305da)) (q (w 0x130c025851d159a 0x1407b8027839a 0x3ea016c017015a 0x5c016804980d6) (w 0x6940cf86ba802f 0x63c24681c0805b 0x13e08080c30226 0xda02dc46b05c5)))))))) (q (q (q (q (q (q (q (w 0x243c07688c1161e 0x32240198ba502d2 0x46c06180a904a6 0x268c0ab8b7f0126) (w 0x47460f808b00e6 0x2ac01e87790192 0x73400b80050096 0x7b2041c7af006f)) (q (w 0x2ec01480b3040a 0x34c0ef8992813b 0x3224089890f064e 0x334c050885102d2) (w 0x12c43a83a30076 0x64409881168077 0x21d404e8a590076 0x3d4041808b0746))) (q (q (w 0x5c002804b0052 0xee01b84c1039a 0x230204ec1c30dc5 0xa8422680a514be) (w 0x55c04980f902ba 0xec041807310ea 0x1402580370982 0x5cc171403b802e)) (q (w 0x6146348ce9017e 0x1cfa041c0ab036e 0x294c25940a18076 0x5fc2278565095e) (w 0x268c61180b70a3a 0x296055814100a2 0x4600880150221 0x1bfc18680550d71)))) (q (q (q (w 0x4b4076865b0dd2 0x76412982af0022 0x137c00481770186 0x268c5bf80a50272) (w 0x2cc0a08c230402 0x2ac01d8005015e 0x28443a86f10192 0x7ea00ac0170096)) (q (w 0x5dc0548c89175e 0x20c061805116fe 0x3f4031807d09be 0x2ac05080c9002a) (w 0x3ec01d8017000a 0x27418d40058076 0x141400c80b70282 0x560558005000e))) (q (q (w 0x12c0358027010d 0x43a00bc0150156 0x5bc06284df111a 0x5c00a80ab0002) (w 0x1c03d800a802b 0x5dc66a82fa8017 0x2ac04481c30272 0x39c10682f08033)) (q (w 0x4a4077813902ee 0x1cfa013c13f0152 0x9c061809302ae 0x2fc0ec801118d2) (w 0xdc00c831b0292 0x4fc0558017002a 0x1dc1784005800a 0x346a00ac13f00e2))))) (q (q (q (q (w 0xec07d401780f2 0x2340974005800a 0x4244d182ed00e6 0x2240b7851d02fe) (w 0x1402580ab0216 0x3fc3bc40198986 0x1401bc02900de 0xec06087ae8077)) (q (w 0x660028be30032 0xde00280ab006d 0x1402580a50215 0x6426187af0077) (w 0x3242e980fe80ab 0x1401d805500c7 0x1ca01dc4c30032 0x12c08580fd1346))) (q (q (w 0xdc01d87af00ab 0x18c00280190986 0x130c01b803b00aa 0x145f18019000a) (w 0x5fc01081d08033 0x1ebc055816f0a3a 0x19c05340218986 0x12c002803d01c6)) (q (w 0x223c176808c806f 0x130c055816f02fe 0xdc07d80370192 0x263c51940218042) (w 0x14c05280fb01c6 0x130c02580050042 0xdfc2f584ae8043 0xee000816d006f)))) (q (q (q (w 0xec0098037009d 0x7441ab88d70a56 0x1474566817f00d6 0x130c02580050156) (w 0x4e01080190f5e 0x4c06484bb0009 0xde2da80048033 0x2ac03981e902ad)) (q (w 0x25844b188e08077 0x12b42ea89fc809f 0xe8c0278c371182 0x12c00280190042) (w 0x53a01bc0370026 0x121c1f885db12fa 0xec56a82ed1182 0x1474566817f069a))) (q (q (w 0xe8c1a180370156 0x84261804b000a 0x12400c80130192 0x160028be30042) (w 0x5dc0c0815b04c9 0x30c06780a3174a 0x2c3c4bb40138156 0x5dc25780970236)) (q (w 0x243c0b18ba50226 0xca00cc3a302b2 0x6402c814d02d2 0x79400981d103e2) (w 0x9dc10181550186 0x130c2db817f159a 0x7fc01a803d1726 0x4e05580050096)))))) (q (q (q (q (q (w 0x57c10184c31119 0x12c0ff800102de 0x2200cc0ab000a 0x7fc010c0b3015e) (w 0xce00c80050096 0xcc07e84c31725 0x4e00c8013000a 0x2dfc62d40198f5e)) (q (w 0x207405181230792 0x17a4098856c8067 0x30a40f680330322 0x54410185c301aa) (w 0xe8c00281d70006 0x170c00240038096 0x2b1c098856e8067 0x75c06b803300ae))) (q (q (w 0x12c1d18a59000a 0x16bc08f80d48067 0xcc0f880690ade 0x12c1d180050006) (w 0xde2db80048007 0x3ec00980190006 0xcc07d40038026 0x7b40eb80fa8067)) (q (w 0x1400980030166 0xce00987790066 0xee0da81330185 0x1a436f800d0add) (w 0x2405980bf0eee 0x75c0c883a3008e 0x2e407d872f0eea 0x5400180130076)))) (q (q (q (w 0x2e4c01981f1006a 0x36002804b0032 0x1fc070815718d1 0x140198019001a) (w 0x5da001c0370006 0x5bc4154005812a 0x4e07382f0801b 0x5da00cc0ab1065)) (q (w 0x940bb403383d2 0xde0018be103d2 0x18fc10d403b8036 0x103c374802f0dda) (w 0x3b40b486b30fca 0x16fc38986f10122 0xb41068d3115be 0x33c0918bdd02b6))) (q (q (w 0x437f803b0006 0x7a436a816d055e 0x6c0d4809f0132 0x21346934001801a) (w 0x1ba437687010436 0x8ac56f85bf0de2 0x1b540b682af0dfe 0xec000880d03d2)) (q (w 0x20ac001800d0036 0xce0d980328003 0x5dc02f80ef1a35 0xec06381e90056) (w 0x34c201ec01b0002 0xf401581a900f2 0x4a01ec0010036 0x8f41068099013e))))) (q (q (q (q (w 0x5cc5ee815b005a 0xec000813f007a 0x600d800d0006 0x2d62006cbe10209) (w 0x32a000c0030002 0x33240bb8105038a 0xa4000800303ea 0x51c1c540138156)) (q (w 0x454190872b09ce 0x1c04209814a8077 0x1bd43768d350dfe 0xb3c0bb80850da2) (w 0xf601480ab0956 0xe2a024c37d09cd 0x17a4024856709b2 0x4c409d8ab10692))) (q (q (w 0x1bc2024c0ab0006 0x17a42b6403d807a 0x12401e83a30b42 0xec0f680130b7e) (w 0xc00080ab0956 0xf62df803c8093 0x15b426c821d0bd1 0x72025c3a317b6)) (q (w 0x12c098844709b2 0x32c024803d0746 0x4d401d81ed0026 0x12ac00182cf02ee) (w 0x23c01480010156 0xb3c0bb803b03da 0x12ac01480010006 0x4e05588330156)))) (q (q (q (w 0x4fc06680150359 0xbf42708186803b 0x414281e902ee 0x268201ec0130006) (w 0x11a442a40498b5e 0x1bcc380886d0da2 0x352025c6ed1a6a 0x4c01b404f8026)) (q (w 0x11741bf8048806f 0x7a401586d502ee 0xae1428075018e 0xabc0bb80ef0095) (w 0xa1401980c703d2 0xc00980370056 0x74000803d009e 0xc5ac8001007a))) (q (q (w 0x7d400587688003 0xec419400b8006 0x12ac00080b303da 0x4e001801b0156) (w 0xd7c124893f0ef5 0x294200ec5c50746 0x1b4437a83c10826 0x3cc00e86ff0de6)) (q (w 0xb3c0bb80f501ae 0x4c2df86f10052 0x12ac01d81ed017e 0x4001801b0156) (w 0x5ac26c8226803b 0x8bc5d5818b0ada 0xae00180cd1346 0xce07884d911c1))))))) (q (q (q (q (q (q (w 0x193c0b480e504ad 0xe8c01988c10966 0x1d4445a806c8067 0x25c00e802b0066) (w 0x5dc0f686f1017e 0x22c167803b0b7e 0x2ec07a80290006 0x6c05584ab0002)) (q (w 0x7b2009c0190026 0x194405f80510426 0x4fc06680150ed2 0x4001801b0026) (w 0x4e0018b590156 0x6600181f50121 0x48415f88f50719 0x6e0b38101037a))) (q (q (w 0x18fc207802f0dd1 0x5a400f826f0fca 0x4b4076865b0d66 0x16fc04b86f10032) (w 0xb40048ba50402 0x11c02f8bdd02b6 0x1c4c051805d02ee 0xabc37f81f50366)) (q (w 0xa2c01081490036 0x6600980010006 0x77402d8be10009 0x138444186bb00be) (w 0x34025401d8e32 0x52400d82af0032 0x4001828b0042 0x94002400d8026)))) (q (q (q (w 0x662708110800b 0x22006c00d1019 0x7e05f80bd0516 0x472006c00d1055) (w 0x7c00140298366 0xabc082804a803f 0xa400f801b0057 0xa14000828b0042)) (q (w 0x7e0018013001a 0xa6291817902ed 0x1a0c37a80b51685 0x1fd422f8471081e) (w 0x1bb469a841f0572 0x1ba4380886d0da2 0x46c37f85bf0de2 0x240ec801102ee))) (q (q (w 0x5044d185af0052 0x405b80b3015e 0xc009800d050a 0xa60d98028805b) (w 0xa14014802b0309 0x4c006802d0292 0x62017c0030002 0x3f40178051175e)) (q (w 0xc000801f005a 0x1943764019801a 0x197434486430dd2 0x1bc405480c30456) (w 0xbf437f85bf02ee 0x6408a8c89007e 0xb407e84b90052 0x341428001003e))))) (q (q (q (q (w 0x8200cc0030026 0x43200fc0030516 0x246400440298266 0x28c0bc81010aca) (w 0xa140d9802902ae 0x432004c0030516 0x2400f82850056 0x4c1458149001a)) (q (w 0x1bb2014c0010006 0x1bcc38086d10faa 0xa410089a30292 0xa2c37f801f0012) (w 0xc009800d0002 0x2400c88328013 0x2c00e801a8013 0xc14580210292))) (q (q (w 0x400480131056 0x4e400282f68017 0x4fc0018be1004a 0x11ac0138164800b) (w 0x31a40f781030022 0x2dc05f80bd0292 0x1400b80050006 0x1600480130002)) (q (w 0x16002800b0d69 0x332005c0150ca1 0x2fc634400d82fa 0x54005876900a2) (w 0x2409f8005001a 0xc5ac80130002 0xc2d980030b82 0xe06780228003)))) (q (q (q (w 0x4fc0218769106a 0x32bc0004005800e 0x2e65580008013 0x2006cbfb0001) (w 0x58c34140119676 0x1bd41d182d512b6 0x42df86f10082 0x4429181f50dda)) (q (w 0x34d408c86410cde 0x1bb400784bb16ee 0x2c004800d03ea 0xdac0f3400d8dd2) (w 0xbfc277400f834e 0x65c13585210cf6 0x177c2e482430576 0x1a7c3c587030f2a))) (q (q (w 0x1b44335866d08e2 0x1bfc0bd841303c6 0x24fc37886f510da 0xd4c2df80810b66) (w 0x343808011098e 0x2c2a885030012 0x562df80088027 0xdd437a80b117cd)) (q (w 0x2400687010022 0x1bcc00a86f10a06 0xae40d140178026 0x1bb469a878f0a3e) (w 0x79c0d840198dfe 0x2f0c368801906d6 0x21b437f86a10d72 0x1bc400b83a30b66)))))) (q (q (q (q (w 0x2c00986f3002a 0x2400687010022 0x1704374800117f6 0x1da2004c001195e) (w 0x160218005016e 0x50a001c0b70005 0x4fc03d859f0376 0x20d2006c009000e)) (q (w 0x4fc00687690006 0x240028009000e 0x1c04d80308007 0x37a002c0b70012) (w 0x14022400d819e 0x1da40008b3b0006 0x132001c0090016 0x2fec006886d16c6))) (q (q (w 0xe9c69a80030de6 0x2cec2d986ff0826 0x2c32887690002 0x170437a80090626) (w 0x2d3a001c001195e 0xe437f86b909f2 0x1842a787010dde 0x1a0c1da868b08be)) (q (w 0x4ac5e186f305e2 0xc005825f0376 0xc4c09f80010dda 0x49433e40038012) (w 0x1bd42a186fb03f2 0x36c6554005827e 0x14003807b027e 0x3600180010012)))) (q (q (w 0x24001800f0009 0x1bba007c00b0002 0x1bcc37b86f90102 0x1a842a685490a9e) (w 0x21b4005800f0d72 0x1ba4002800d0dfe 0xc4c001803500f6 0xe0008009000e)) (w 0x180d10001 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h79 h95 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2536414 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,(R (R Z2196 u47 47) u59 59),Z3328⟩,⟨Z395,Z1425,Z2364,Z3833⟩,⟨Z638,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114),(R (R Z3980 u15 15) u79 79)⟩,⟨Z948,Z1991,(R u123 Z2941 123),Z948⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2253,Z3525⟩,⟨(R u65 Z447 65),Z1478,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z690,Z1791,(R Z2776 u50 50),Z4062⟩,⟨(R u82 Z1000 82),Z2044,Z3003,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1288,Z2276,Z3618⟩,⟨(R Z533 u15 15),Z1529,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3928⟩,⟨Z788,(R u98 Z1841 98),(R u63 (R u55 Z2814 55) 63),Z4111⟩,⟨Z1065,Z2076,(R u127 (R u123 Z3062 123) 127),Z1065⟩⟩,⟨⟨(R Z298 u66 66),(R u123 Z1371 123),Z2330,Z3737⟩,⟨Z594,Z1551,(R u123 Z2635 123),Z3958⟩,⟨Z820,(R u34 Z1906 34),Z2897,Z4139⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),(R (R Z3199 u61 61) u64 64),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1212,(R u123 Z2212 123),Z3341⟩,⟨Z403,Z1436,Z2369,Z3841⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u55 Z2716 55),Z4030⟩,⟨Z960,(R (R Z2008 u111 111) u119 119),(R u123 Z2953 123),Z960⟩⟩,⟨⟨Z176,Z1234,Z2258,Z3575⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2474,Z3896⟩,⟨Z703,Z1799,Z2787,Z4069⟩,⟨(R u82 Z1011 82),Z2051,(R Z3013 u114 114),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z547,Z1534,Z2598,Z3934⟩,⟨Z792,Z1880,(R u63 (R u55 Z2821 55) 63),Z4115⟩,⟨(R Z1072 u81 81),Z2097,(R (R Z3092 u59 59) u64 64),(R Z1072 u81 81)⟩⟩,⟨⟨Z333,Z1395,Z2339,Z3758⟩,⟨Z613,(R (R Z1630 u31 31) u64 64),Z2647,(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z824 u79 79),(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z4155⟩,⟨Z1126,(R u98 Z2151 98),Z3222,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1216,Z2228,Z3452⟩,⟨(R u1 Z417 1),Z1440,Z2375,Z3859⟩,⟨(R Z665 u79 79),Z1777,Z2745,Z4045⟩,⟨(R Z965 u81 81),Z2019,Z2965,(R Z965 u81 81)⟩⟩,⟨⟨Z187,Z1262,Z2266,Z3591⟩,⟨Z497,Z1502,(R (R Z2484 u111 111) u128 128),Z3909⟩,⟨Z716,(R u98 Z1827 98),Z2799,Z4076⟩,⟨(R Z1046 u17 17),Z2055,(R u127 (R u123 Z3045 123) 127),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),Z2320,Z3670⟩,⟨(R Z561 u79 79),Z1539,(R u55 Z2613 55),(R (R Z3940 u15 15) u79 79)⟩,⟨Z796,Z1887,Z2859,Z4124⟩,⟨(R u18 Z1082 18),(R Z2111 u97 97),(R u123 Z3099 123),(R u18 Z1082 18)⟩⟩,⟨⟨(R Z347 u79 79),Z1401,Z2345,Z3763⟩,⟨Z617,Z1646,Z2678,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R Z2911 u128 128),Z4159⟩,⟨Z1156,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1223,Z2233,Z3496⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z2381,Z3866⟩,⟨(R Z670 u79 79),Z1781,(R (R Z2750 u119 119) u125 125),Z4055⟩,⟨(R u18 Z986 18),Z2040,Z2992,(R u18 Z986 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1274,Z2270,Z3613⟩,⟨(R Z510 u66 66),Z1516,Z2488,(R (R Z3919 u15 15) u79 79)⟩,⟨Z720,(R u98 Z1837 98),(R Z2804 u114 114),Z4105⟩,⟨Z1057,Z2059,(R u127 (R u123 Z3055 123) 127),Z1057⟩⟩,⟨⟨Z281,Z1341,(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z584,Z1545,(R u123 Z2628 123),Z3951⟩,⟨Z816,Z1898,(R u55 Z2865 55),Z4131⟩,⟨(R u82 Z1108 82),(R Z2116 u97 97),Z3111,(R u82 Z1108 82)⟩⟩,⟨⟨Z383,Z1412,Z2359,Z3799⟩,⟨Z626,(R (R Z1656 u95 95) u128 128),Z2691,(R (R Z3976 u15 15) u79 79)⟩,⟨Z917,(R u55 Z1964 55),(R (R Z2934 u59 59) u61 61),Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2174,Z3318,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1196,(R u123 Z2204 123),Z3333⟩,⟨Z399,Z1428,Z2365,Z3835⟩,⟨Z650,(R u98 Z1735 98),Z2700,Z4019⟩,⟨Z949,Z1997,(R u123 Z2942 123),Z949⟩⟩,⟨⟨Z139,Z1228,Z2254,Z3553⟩,⟨(R u65 Z449 65),Z1481,(R (R Z2459 u47 47) u64 64),Z3876⟩,⟨Z695,(R Z1794 u97 97),Z2781,Z4064⟩,⟨(R u82 Z1007 82),Z2045,Z3004,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z541,Z1530,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3929⟩,⟨Z789,Z1850,(R u63 (R u55 Z2815 55) 63),Z4112⟩,⟨Z1069,Z2091,(R u127 (R u123 Z3063 123) 127),Z1069⟩⟩,⟨⟨Z329,(R u123 Z1387 123),Z2331,Z3739⟩,⟨Z599,Z1552,Z2636,Z3959⟩,⟨Z821,(R u34 Z1922 34),Z2898,Z4140⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1213,(R u123 Z2216 123),Z3424⟩,⟨Z404,Z1437,Z2370,Z3849⟩,⟨Z654,Z1746,Z2732,Z4035⟩,⟨Z961,(R (R Z2009 u111 111) u119 119),(R u123 Z2954 123),Z961⟩⟩,⟨⟨Z184,Z1235,Z2261,Z3578⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),Z2476,(R (R Z3897 u15 15) u79 79)⟩,⟨Z704,(R u34 Z1811 34),Z2788,Z4070⟩,⟨(R u82 Z1012 82),Z2052,(R Z3015 u114 114),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2307,Z3641⟩,⟨Z548,Z1535,(R u55 Z2600 55),Z3935⟩,⟨Z793,Z1881,(R u63 (R u55 Z2823 55) 63),Z4118⟩,⟨(R Z1074 u81 81),Z2102,(R (R Z3093 u59 59) u64 64),(R Z1074 u81 81)⟩⟩,⟨⟨Z336,Z1398,Z2341,Z3759⟩,⟨Z614,(R (R Z1631 u31 31) u64 64),Z2655,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z825 u79 79),(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z4156⟩,⟨Z1129,(R u98 Z2152 98),Z3223,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1217,Z2229,Z3488⟩,⟨(R u1 Z424 1),Z1442,Z2376,Z3860⟩,⟨(R Z666 u79 79),Z1778,(R (R Z2747 u119 119) u125 125),Z4048⟩,⟨(R Z966 u81 81),Z2020,Z2966,(R Z966 u81 81)⟩⟩,⟨⟨(R Z188 u66 66),Z1267,Z2267,Z3593⟩,⟨Z498,Z1503,(R (R Z2485 u111 111) u128 128),Z3912⟩,⟨Z717,(R u98 Z1828 98),(R Z2800 u114 114),Z4077⟩,⟨Z1051,Z2056,(R u127 (R u123 Z3049 123) 127),Z1051⟩⟩,⟨⟨Z244,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R Z563 u79 79),Z1540,(R u123 Z2622 123),Z3945⟩,⟨Z797,Z1892,(R u55 Z2860 55),Z4127⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),(R u123 Z3101 123),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z348 u79 79),Z1403,Z2356,Z3764⟩,⟨Z618,Z1649,Z2679,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z2912,Z4160⟩,⟨Z1158,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1224,Z2242,Z3498⟩,⟨(R u65 Z441 65),(R (R Z1470 u31 31) u61 61),Z2435,Z3868⟩,⟨Z674,Z1782,(R Z2751 u125 125),Z4056⟩,⟨(R u82 Z997 82),Z2041,Z2997,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1280,Z2272,Z3614⟩,⟨Z512,Z1520,Z2499,Z3923⟩,⟨Z721,(R u98 Z1838 98),(R Z2805 u114 114),Z4108⟩,⟨Z1058,Z2060,(R u127 (R u123 Z3056 123) 127),Z1058⟩⟩,⟨⟨Z287,(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3724⟩,⟨Z588,Z1546,(R u123 Z2629 123),Z3952⟩,⟨Z817,(R Z1900 u97 97),(R u55 Z2866 55),Z4132⟩,⟨(R u82 Z1109 82),Z2117,(R Z3123 u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z387,Z1413,Z2361,Z3800⟩,⟨Z627,(R (R Z1657 u95 95) u128 128),Z2692,(R (R Z3977 u15 15) u79 79)⟩,⟨Z926,(R u55 Z1970 55),(R (R Z2935 u59 59) u61 61),Z926⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3319,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1210,Z2205,Z3337⟩,⟨Z400,Z1432,Z2367,Z3837⟩,⟨Z651,(R u98 Z1736 98),(R u55 Z2703 55),Z4028⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z2947,Z950⟩⟩,⟨⟨Z172,Z1229,Z2255,Z3572⟩,⟨(R u65 Z450 65),Z1490,(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨Z700,(R Z1795 u97 97),Z2782,Z4067⟩,⟨(R u82 Z1008 82),Z2046,Z3010,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z542,Z1532,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3930⟩,⟨Z790,Z1852,(R u63 (R u55 Z2817 55) 63),Z4113⟩,⟨(R Z1070 u81 81),Z2094,(R u123 Z3068 123),(R Z1070 u81 81)⟩⟩,⟨⟨Z330,(R Z1388 u95 95),Z2332,Z3741⟩,⟨Z610,(R (R Z1628 u31 31) u64 64),(R u123 Z2640 123),Z3960⟩,⟨Z822,(R u98 Z1932 98),Z2901,Z4153⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R Z2218 u111 111),Z3437⟩,⟨Z405,Z1438,Z2371,Z3854⟩,⟨Z663,Z1763,Z2733,Z4038⟩,⟨Z962,(R (R Z2010 u111 111) u119 119),Z2958,Z962⟩⟩,⟨⟨Z185,Z1248,Z2262,Z3579⟩,⟨Z488,(R (R Z1499 u95 95) u125 125),Z2479,Z3903⟩,⟨Z713,(R u34 Z1812 34),Z2793,Z4073⟩,⟨Z1021,Z2053,(R Z3016 u114 114),Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),Z2309,Z3651⟩,⟨(R Z559 u79 79),Z1536,(R u55 Z2601 55),Z3938⟩,⟨Z794,Z1882,(R u63 (R u55 Z2824 55) 63),Z4119⟩,⟨Z1076,Z2103,(R (R Z3094 u59 59) u64 64),Z1076⟩⟩,⟨⟨Z342,Z1399,Z2343,Z3760⟩,⟨Z615,Z1643,Z2656,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z4157⟩,⟨Z1130,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128),Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,Z2230,Z3491⟩,⟨(R u65 Z434 65),Z1444,Z2377,Z3861⟩,⟨(R Z667 u79 79),Z1779,(R (R Z2748 u119 119) u125 125),Z4050⟩,⟨(R Z967 u81 81),Z2031,Z2978,(R Z967 u81 81)⟩⟩,⟨⟨(R Z189 u66 66),Z1268,Z2268,Z3595⟩,⟨Z501,Z1504,(R (R Z2486 u111 111) u128 128),Z3916⟩,⟨Z718,(R u98 Z1829 98),(R Z2801 u114 114),Z4078⟩,⟨Z1052,Z2057,(R u127 (R u123 Z3050 123) 127),Z1052⟩⟩,⟨⟨Z262,(R u82 Z1332 82),(R Z2324 u111 111),Z3718⟩,⟨(R Z564 u79 79),Z1541,Z2623,Z3946⟩,⟨Z814,Z1893,(R u55 Z2862 55),Z4128⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),(R u123 Z3105 123),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z352 u79 79),Z1404,Z2357,Z3765⟩,⟨Z624,(R (R Z1654 u95 95) u128 128),Z2680,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u82 Z910 82),Z1958,Z2922,Z4161⟩,⟨Z1161,(R u98 Z2163 98),(R Z3229 u128 128),Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1225,Z2243,Z3505⟩,⟨(R u65 Z443 65),(R (R Z1471 u31 31) u61 61),Z2448,Z3873⟩,⟨Z675,Z1789,(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R u82 Z998 82),Z2042,Z2998,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),Z2273,Z3615⟩,⟨Z522,Z1527,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3924⟩,⟨Z723,(R u98 Z1839 98),(R u63 (R u55 Z2808 55) 63),Z4109⟩,⟨Z1063,Z2063,(R u127 (R u123 Z3057 123) 127),Z1063⟩⟩,⟨⟨Z288,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨Z590,Z1547,Z2630,Z3955⟩,⟨Z818,(R Z1901 u97 97),(R u55 Z2869 55),Z4135⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3177,(R u82 Z1113 82)⟩⟩,⟨⟨Z388,Z1421,Z2362,Z3813⟩,⟨Z628,(R Z1658 u128 128),(R Z2695 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨Z937,Z1985,(R (R Z2938 u59 59) u61 61),Z937⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3325,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1211,(R u123 Z2206 123),Z3339⟩,⟨Z401,Z1433,Z2368,Z3840⟩,⟨Z652,(R u98 Z1739 98),Z2706,Z4029⟩,⟨Z951,(R Z2006 u111 111),(R u123 Z2952 123),Z951⟩⟩,⟨⟨Z175,Z1231,Z2256,Z3574⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2472,Z3881⟩,⟨Z701,(R Z1796 u97 97),Z2783,Z4068⟩,⟨(R u82 Z1009 82),Z2047,(R Z3012 u114 114),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z546,Z1533,Z2594,Z3931⟩,⟨Z791,(R Z1875 u33 33),(R u63 (R u55 Z2820 55) 63),Z4114⟩,⟨(R Z1071 u81 81),Z2096,Z3071,(R Z1071 u81 81)⟩⟩,⟨⟨Z332,Z1394,Z2333,Z3756⟩,⟨Z612,(R (R Z1629 u31 31) u64 64),(R Z2643 u119 119),(R (R Z3963 u15 15) u79 79)⟩,⟨Z823,(R u98 Z1936 98),Z2904,Z4154⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3220,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,Z2223,Z3439⟩,⟨Z406,Z1439,Z2374,Z3858⟩,⟨Z664,(R Z1769 u33 33),Z2736,Z4044⟩,⟨(R Z964 u81 81),Z2011,(R Z2963 u125 125),(R Z964 u81 81)⟩⟩,⟨⟨Z186,(R Z1259 u17 17),Z2265,Z3589⟩,⟨Z489,Z1500,(R (R Z2482 u111 111) u128 128),Z3906⟩,⟨Z715,(R u98 Z1826 98),Z2794,Z4074⟩,⟨Z1023,Z2054,(R Z3017 u114 114),Z1023⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),Z2311,Z3661⟩,⟨(R Z560 u79 79),Z1538,(R u55 Z2606 55),Z3939⟩,⟨Z795,Z1886,(R u63 (R u55 Z2826 55) 63),Z4122⟩,⟨(R u18 Z1077 18),Z2109,(R (R Z3096 u59 59) u64 64),(R u18 Z1077 18)⟩⟩,⟨⟨Z345,Z1400,Z2344,Z3762⟩,⟨Z616,Z1644,(R Z2670 u50 50),(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z4158⟩,⟨(R u55 Z1142 55),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128),(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1222,Z2231,Z3495⟩,⟨(R u65 Z437 65),Z1447,Z2380,Z3864⟩,⟨(R Z668 u79 79),Z1780,(R Z2749 u119 119),Z4053⟩,⟨(R u18 Z985 18),Z2039,(R Z2991 u50 50),(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2269,Z3596⟩,⟨(R Z509 u66 66),Z1510,(R Z2487 u128 128),Z3917⟩,⟨Z719,(R u98 Z1836 98),(R Z2802 u114 114),Z4104⟩,⟨Z1053,Z2058,(R u127 (R u123 Z3051 123) 127),Z1053⟩⟩,⟨⟨Z275,Z1337,(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z565,Z1542,Z2624,Z3949⟩,⟨Z815,Z1894,(R u55 Z2863 55),Z4130⟩,⟨(R u82 Z1107 82),(R Z2115 u97 97),(R u123 Z3106 123),(R u82 Z1107 82)⟩⟩,⟨⟨Z382,Z1407,Z2358,Z3773⟩,⟨Z625,(R (R Z1655 u95 95) u128 128),Z2690,(R (R Z3975 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u55 Z1961 55),(R (R Z2933 u59 59) u61 61),Z4167⟩,⟨Z1167,Z2170,Z3317,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1226,Z2250,Z3524⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3874⟩,⟨Z678,Z1790,Z2753,Z4060⟩,⟨(R u82 Z999 82),Z2043,Z3001,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u81 81),Z2274,Z3616⟩,⟨Z532,Z1528,Z2525,Z3925⟩,⟨Z777,(R u98 Z1840 98),(R u63 (R u55 Z2811 55) 63),Z4110⟩,⟨Z1064,Z2064,(R u127 (R u123 Z3061 123) 127),Z1064⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1366 u31 31) u59 59),Z2329,Z3735⟩,⟨Z593,Z1548,(R u123 Z2634 123),Z3956⟩,⟨Z819,(R Z1903 u97 97),Z2872,Z4136⟩,⟨(R u82 Z1114 82),(R u34 Z2125 34),(R (R Z3198 u61 61) u64 64),(R u82 Z1114 82)⟩⟩,⟨⟨Z391,Z1423,Z2363,Z3816⟩,⟨Z637,(R u34 Z1719 34),(R Z2697 u114 114),(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z940 u17 17),Z1988,(R u123 Z2940 123),(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3327,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
