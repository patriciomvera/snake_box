import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279011) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 123709085556881) (lf 134706483601589)) (node (node (lf 112710479093899) (lf 128657222615126) (lf 112710479093899) (lf 112710479093899)) (lf 1080961228892078224) (lf 53332287348761) (lf 3375385)) (node (lf 86321931657363) (lf 1548465) (lf 139103322218709) (lf 3424599)) (node (lf 1286173) (lf 129206509478091) (lf 1925227) (lf 136349106503696))) (node (node (node (lf 2617434119) (lf 16643981358) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 120410953392339) (lf 136905641238713)) (node (node (lf 43433863536651) (lf 133055940280416) (lf 43433863536651) (lf 43433863536651)) (lf 7852171285) (lf 136904298930389) (lf 3162407)) (node (lf 47830836371463) (lf 1679561) (lf 1585320401054597152) (lf 3359079)) (node (lf 8117414155484147122316) (lf 6241755149) (lf 139104396091627) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 13825065018) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 6241820693) (lf 745531)) (node (node (lf 97316511015049) (lf 138554572243056) (lf 97316511015049) (lf 97316511015049)) (lf 1396146674501828630) (lf 6107586587) (lf 3359031)) (node (lf 101715094446217) (lf 127007083520135) (lf 958565) (lf 3539313)) (node (lf 18143888220177) (lf 1504246261309030414) (lf 1657386792527724592) (lf 286750))) (node (node (node (lf 11476770955) (lf 16241279043) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 1540279456911474710) (lf 3227907)) (node (lf 5570256915) (lf 4094124059) (lf 53332555816989) (lf 3162439)) (node (lf 32437539397651) (lf 5973286921) (lf 66528037642281) (lf 3383707)) (node (lf 417827) (lf 62127843434513) (lf 134706483585203) (lf 16912449566)))) (node (node (node (node (lf 1204359) (lf 442414) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 132505178546321) (lf 139104664330421)) (node (node (lf 112711552868493) (lf 138552827412566) (lf 112711552868493) (lf 112711552868493)) (lf 32439284424723) (lf 66526426865689) (lf 3244315)) (node (lf 954862087250813074) (lf 1450145) (lf 139103322218653) (lf 3244381)) (node (lf 86322065875085) (lf 129206375243915) (lf 130307900334283) (lf 10200924184))) (node (node (node (lf 10134560903) (lf 13825065014) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 133605361377491) (lf 136905573990584)) (node (node (lf 113809185431691) (lf 16241279077) (lf 113809185431691) (lf 113809185431691)) (lf 16443154611) (lf 123709622395033) (lf 3162411)) (node (lf 118207768879239) (lf 1630279) (lf 123709823844512) (lf 3539303)) (node (lf 10551681742394114621454) (lf 15906480331) (lf 139104127639725) (lf 10469425180))) (node (node (node (lf 110512261243017) (lf 827450) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 16443416787) (lf 139104664527069)) (node (lf 6493974569610265067656) (lf 66524279136309) (lf 121510733373595) (lf 3506487)) (node (lf 119309428007049) (lf 127008023044231) (lf 1612345848116297766) (lf 3252619)) (node (lf 88521223381137) (lf 114912858267791) (lf 132507057660081) (lf 475166))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 119311441748119) (lf 3326211)) (node (lf 10403094675) (lf 11584825526706189451290) (lf 53332555702301) (lf 3293515)) (node (lf 32437673615379) (lf 15638012103) (lf 132506789404841) (lf 10939924496)) (node (lf 1466531) (lf 53331750363153) (lf 134156727763122) (lf 1335350)))) (node (node (node (node (lf 1335443) (lf 14362001454) (lf 1335443) (lf 1335443)) (lf 126455045701766) (lf 8855378520966094717072) (lf 1135043461982617780)) (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 133602810945683) (lf 136903762043093) (lf 3473695)) (node (lf 17044108140551) (lf 103366442483872) (lf 8265136760400524181660) (lf 3473761)) (node (lf 121506572230797) (lf 129207314768011) (lf 129758144315562) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 827446) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 981902380739747986) (lf 1024107)) (node (node (lf 113259362508934) (lf 133056342933606) (lf 113259362508934) (lf 113259362508934)) (lf 12685058197) (lf 8265118743802991411352) (lf 3440943)) (node (lf 117657878806662) (lf 56630687883271) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 1288046537603203086) (lf 14027432077) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 16241279034) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 14564368533) (lf 139104597410012)) (node (lf 7674638256168252850312) (lf 16711622837) (lf 120960977617050) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1646665) (lf 127558852821190) (lf 3473785)) (node (lf 123705863938193) (lf 114363102445710) (lf 132506990543024) (lf 14630469662))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688721) (lf 972895731106496662) (lf 3514795)) (node (lf 14161207443) (lf 16980091061) (lf 123709890977997) (lf 3457359)) (node (lf 50031738740763) (lf 14027399305) (lf 136905372803241) (lf 113259361976336)) (node (lf 1417379) (lf 114912858316945) (lf 66528306159701) (lf 14362001443)))) (node (node (node (node (lf 2617319431) (lf 15435874350) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 1728595) (lf 1693419988130267192)) (node (node (lf 43432789811215) (lf 138553095848026) (lf 43432789811215) (lf 43432789811215)) (lf 3825639475) (lf 123709622509721) (lf 3227941)) (node (lf 47832447000599) (lf 811075) (lf 1585320401323098192) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1679437) (lf 62129722712109) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 16241279030) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 1744981) (lf 942171)) (node (node (lf 82209907429036952849072140) (lf 133056611369066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 31339772796951) (lf 6241869907) (lf 3162419)) (node (lf 84122774184073) (lf 127007486189767) (lf 133056612294818) (lf 3441009)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 1135039063399170220) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (lf 3422724115) (lf 16711622809) (lf 1810525) (lf 3227973)) (node (lf 17044376608787) (lf 4899528713) (lf 1908841) (lf 3219847)) (node (lf 15100813465) (lf 53331750412361) (lf 7852679219) (lf 15704342558))) (node (node (node (lf 86321394720907) (lf 119861129461846) (lf 86321394720907) (lf 86321394720907)) (lf 11879653521) (lf 118211594469526) (lf 3522833)) (node (lf 15944596496403) (lf 139100905971869) (lf 121510733455517) (lf 3277139)) (node (lf 85772310036618) (lf 8560262142083443769480) (lf 1117024664621465768) (lf 126453501706256)) (node (lf 1482925) (lf 132506252353743) (lf 136905641320661) (lf 15033720928))))) (node (node (node (node (node (lf 155659) (lf 16241680498) (lf 155659) (lf 155659)) (lf 56628540203047) (lf 132505178579089) (lf 139104933028053)) (node (node (lf 112711552835723) (lf 131955757547606) (lf 112711552835723) (lf 112711552835723)) (lf 1466419) (lf 66526426882121) (lf 3424537)) (node (lf 117108257235091) (lf 1548449) (lf 123709890928797) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 7315742819) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 16912449582) (lf 4764917767) (lf 4764917767)) (lf 11879653513) (lf 133605092925651) (lf 136905641107641)) (node (node (lf 25840603750407) (lf 136354475212896) (lf 25840603750407) (lf 25840603750407)) (lf 12416622771) (lf 123709622493337) (lf 3211559)) (node (lf 47832447049751) (lf 1745097) (lf 12986944727638820388896) (lf 3424615)) (node (lf 8117414157133615890572) (lf 7315496973) (lf 132507057873101) (lf 10469228572))) (node (node (node (lf 110511187370119) (lf 14362001466) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 7852433429) (lf 13946297028757492023354)) (node (node (lf 97316510998665) (lf 136355683172466) (lf 97316510998665) (lf 97316510998665)) (lf 1396146674501730326) (lf 6107521051) (lf 3408183)) (node (lf 119307280490633) (lf 127008023109831) (lf 1892455) (lf 3277173)) (node (lf 53328528777241) (lf 1504245711217672206) (lf 1657386792259289136) (lf 1335326))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 1540279456911376406) (lf 3260675)) (node (lf 5570453523) (lf 3959840811) (lf 68725987057749) (lf 3211591)) (node (lf 50029725442067) (lf 7047028745) (lf 108807456308923179341512744) (lf 83572547584016)) (node (lf 811043) (lf 62128917192781) (lf 133605898215603) (lf 376867)))) (node (node (node (node (lf 1335431) (lf 475182) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 132506252353681) (lf 1135043461982863572)) (node (node (lf 112711552966797) (lf 123159932829786) (lf 112711552966797) (lf 112711552966797)) (lf 63225878470707) (lf 66526963769417) (lf 3522845)) (node (lf 954862087519248530) (lf 12685090977) (lf 139103053717661) (lf 3318163)) (node (lf 103914386186389) (lf 129207314800843) (lf 130307900137643) (lf 10200989720))) (node (node (node (lf 11208302727) (lf 14362001462) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 120410953375891) (lf 1121530463204868280)) (node (node (lf 113809185431687) (lf 16912449637) (lf 113809185431687) (lf 113809185431687)) (lf 12685090997) (lf 136904298930329) (lf 3375405)) (node (lf 83573018345606) (lf 56630151028807) (lf 123709823778976) (lf 3309929)) (node (lf 1288047087694594070) (lf 13758980237) (lf 130307900154029) (lf 10469457948))) (node (node (node (lf 756688309946753158) (lf 15435874362) (lf 756688309946753158) (lf 756688309946753158)) (lf 12684992683) (lf 14295916693) (lf 139104664527037)) (node (lf 7674566190327676371080) (lf 66524279136297) (lf 120410684874907) (lf 3522871)) (node (lf 6789122479188201341064) (lf 963883583378350214) (lf 1612345848116068390) (lf 3375481)) (node (lf 10805813401) (lf 113813078204559) (lf 132506789224625) (lf 548894))) (node (node (node (lf 11476885643) (lf 13825253454) (lf 11476885643) (lf 11476885643)) (lf 26941189365777) (lf 119311441649815) (lf 3350935)) (node (lf 14161191059) (lf 1548349) (lf 68725987057693) (lf 3342667)) (node (lf 50029859659795) (lf 13490512009) (lf 136904835915977) (lf 9664053264)) (node (lf 1859747) (lf 62128917192721) (lf 1099011914909499570) (lf 475171)))) (node (node (node (node (lf 89070240874630) (lf 14630469678) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 17043571204103) (lf 131956025983066) (lf 17043571204103) (lf 17043571204103)) (lf 98968060313746) (lf 119311441764505) (lf 3490079)) (node (lf 30238650343447) (lf 581699) (lf 9298154428528259072156) (lf 3490145)) (node (lf 103914386137229) (lf 981897982156300426) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 13355835527) (lf 15435874358) (lf 13355835527) (lf 13355835527)) (lf 32438747488267) (lf 1089988771796639890) (lf 1024091)) (node (node (lf 113259295359110) (lf 136354877866086) (lf 113259295359110) (lf 113259295359110)) (lf 16443220149) (lf 9150562459341049888920) (lf 3457327)) (node (lf 31338296188951) (lf 98530627489893313900199942) (lf 133606435250403) (lf 3342701)) (node (lf 1318945) (lf 15906611405) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 1006739467) (lf 16643981370) (lf 1006739467) (lf 1006739467)) (lf 11879686285) (lf 16443482325) (lf 139104597409980)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 120960977551514) (lf 3547567)) (node (lf 7969822190145161576584) (lf 5436416071) (lf 127558852821158) (lf 3506553)) (node (lf 15100813469) (lf 113813011087502) (lf 132506722107568) (lf 15033171998))) (node (node (node (lf 1155085) (lf 133054732320846) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 118761685926038) (lf 3547567)) (node (lf 12013756563) (lf 12684992669) (lf 139103322218715) (lf 3490127)) (node (lf 85232590957988797898440714) (lf 15638143177) (lf 132506789159081) (lf 117657408552976)) (node (lf 1482915) (lf 123709085573321) (lf 68727597867093) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 15704342574) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 47834460741651) (lf 1693419988130136120)) (node (node (lf 43433863553039) (lf 126458870415456) (lf 43433863553039) (lf 43433863553039)) (lf 7852171315) (lf 136903762043081) (lf 3260709)) (node (lf 30238650327059) (lf 696393) (lf 12986944727638820388896) (lf 3260771)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 16643981366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 94569476931722) (lf 6241820755) (lf 942139)) (node (node (lf 82209907429036952849072136) (lf 136355146301546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 31339772698647) (lf 6241869899) (lf 3277107)) (node (lf 101715094462613) (lf 113812943986823) (lf 827491) (lf 3457393)) (node (lf 18144022437905) (lf 1695823) (lf 1974385) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 1761367) (lf 3162371)) (node (lf 1812127763) (lf 136901614182553) (lf 53332555817045) (lf 3260741)) (node (lf 17044376608779) (lf 5973352521) (lf 66528037642343) (lf 3244411)) (node (lf 15100813457) (lf 62127843434569) (lf 7718199347) (lf 16107044894))) (node (node (node (lf 95117487743115) (lf 123159664394326) (lf 95117487743115) (lf 95117487743115)) (lf 16174686377) (lf 1777753) (lf 3391763)) (node (lf 29139004497941) (lf 139100905906333) (lf 139103053766861) (lf 3293523)) (node (lf 119857237680274) (lf 1663051) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 98967590600866) (lf 123709085573265) (lf 136905641320629) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540137479) (lf 132506252353737) (lf 139104933028021)) (node (node (lf 95118293082253) (lf 133055269191766) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 66526426882073) (lf 3490073)) (node (lf 99516339658901) (lf 1515697) (lf 139103322218701) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 7315742795) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 475190) (lf 4765048839) (lf 4765048839)) (lf 15637815465) (lf 133605361361107) (lf 136905574121688)) (node (node (lf 43433863536647) (lf 138553498501216) (lf 43433863536647) (lf 43433863536647)) (lf 12685058227) (lf 136903762026649) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 1745101) (lf 123709823844560) (lf 3457383)) (node (lf 18144022454287) (lf 14027432139) (lf 132507057873069) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 14630469690) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 14564368595) (lf 2072701)) (node (node (lf 114910844559501) (lf 138554706460786) (lf 114910844559501) (lf 114910844559501)) (lf 1396146124410372118) (lf 121510733439179) (lf 3424567)) (node (lf 119309428007061) (lf 118211393151111) (lf 57731273252903) (lf 3309941)) (node (lf 53328528777233) (lf 114912858300615) (lf 132507057856721) (lf 376862))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 1540278906820018198) (lf 3285391)) (node (lf 82814444134824463330082835) (lf 3959840795) (lf 53332555767837) (lf 3162443)) (node (lf 32437539397643) (lf 14027399367) (lf 136905372803303) (lf 85771570872336)) (node (lf 1368227) (lf 53331750395921) (lf 134156727894226) (lf 1335342)))) (node (node (node (node (lf 1204363) (lf 548910) (lf 1204363) (lf 1204363)) (lf 127004935774343) (lf 8855446076609906966728) (lf 1135043461982863540)) (node (node (lf 918828891648401546) (lf 14630559834) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610002451) (lf 66526963769369) (lf 3359007)) (node (lf 1237015) (lf 12685025441) (lf 139103053652125) (lf 3375457)) (node (lf 121506572230805) (lf 120410416439435) (lf 129758144512202) (lf 10201022488))) (node (node (node (lf 13355786375) (lf 14630469686) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 133605092909203) (lf 136904768684216)) (node (node (lf 79174434898054) (lf 128658296356966) (lf 79174434898054) (lf 79174434898054)) (lf 12416622741) (lf 136903761928345) (lf 3359023)) (node (lf 117657945956498) (lf 56630687948871) (lf 123709555343520) (lf 3342697)) (node (lf 1288047087694594062) (lf 14832771277) (lf 139104396091597) (lf 113260167282716))) (node (node (node (lf 900812294115631238) (lf 15704342586) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234445) (lf 14832836821) (lf 139104664395965)) (node (lf 7674638247921714299016) (lf 66524279136281) (lf 120960977617098) (lf 3391803)) (node (lf 7969714099905612644488) (lf 1035941177416278150) (lf 1612345298024710182) (lf 3424633)) (node (lf 123705863938201) (lf 114363102478534) (lf 132506990739664) (lf 13825064990))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 118211661586583) (lf 3449251)) (node (lf 10403111059) (lf 33539064438813) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 32437673615371) (lf 14564335817) (lf 136904835915945) (lf 9664118800)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 133605831098546) (lf 1335354)))) (node (node (node (node (lf 1105927) (lf 15033172014) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 8855446076609906933904) (lf 66527500640313)) (node (node (lf 43431850270727) (lf 133055537627226) (lf 43431850270727) (lf 43431850270727)) (lf 133052920774802) (lf 123709622509769) (lf 3522847)) (node (lf 47830836387863) (lf 614467) (lf 9298167940976408625308) (lf 3514795)) (node (lf 121506572181645) (lf 1053955576194228362) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 15704342582) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 1089990970819895442) (lf 1024059)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 16443154581) (lf 9150593986187708924056) (lf 3506479)) (node (lf 84628054252200188107210772) (lf 98531217785703672605851654) (lf 128658297348258) (lf 3285391)) (node (lf 18144022470681) (lf 14832738445) (lf 1080994218401956012) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 16912449594) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 14832803989) (lf 139104597278908)) (node (lf 1204243) (lf 12416524441) (lf 990912328639266970) (lf 3178821)) (node (lf 7969822190145161560200) (lf 5973286983) (lf 127558852591782) (lf 3539321)) (node (lf 10805780625) (lf 1712209) (lf 1085497268139327664) (lf 827422))) (node (node (node (lf 15944059559947) (lf 136353267253326) (lf 15944059559947) (lf 15944059559947)) (lf 16174686381) (lf 972895731106496662) (lf 3457297)) (node (lf 14161240211) (lf 16980091053) (lf 123709890977949) (lf 3539279)) (node (lf 120407060603027) (lf 14564270217) (lf 136904835670185) (lf 119856431841296)) (node (lf 1417385) (lf 132505178595529) (lf 112434676543674628493180980) (lf 14630469667)))) (node (node (node (node (lf 2617368583) (lf 16107044910) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 102158438020456222141603906) (lf 1693419987324829752)) (node (node (lf 25840603750411) (lf 128657893703776) (lf 25840603750411) (lf 25840603750411)) (lf 7852204085) (lf 119311441666201) (lf 3309861)) (node (lf 47830836371475) (lf 696397) (lf 1585320401323098144) (lf 3309923)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 68727060930605) (lf 133051108442136))) (node (node (node (lf 13745036271623) (lf 16912449590) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 7852433491) (lf 876635)) (node (node (lf 97316511015053) (lf 138554169589866) (lf 97316511015053) (lf 97316511015053)) (lf 30239992635415) (lf 6241869851) (lf 3309875)) (node (lf 119307280507029) (lf 127008023060679) (lf 860261) (lf 3482023)) (node (lf 53328528793625) (lf 1504246261309063238) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 9597722763) (lf 15435874371) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 48934106488855) (lf 3187075)) (node (lf 5570224147) (lf 4094124083) (lf 53332555817037) (lf 3293509)) (node (lf 32437673631771) (lf 7047094345) (lf 62129454243881) (lf 3342715)) (node (lf 319523) (lf 62128917192783) (lf 134706483716307) (lf 16241279006))) (node (node (node (lf 112709673787531) (lf 14362124374) (lf 112709673787531) (lf 112709673787531)) (lf 132503030800529) (lf 66526426882133) (lf 3293461)) (node (lf 46731190542357) (lf 1135011022027194524) (lf 121510733389981) (lf 3342675)) (node (lf 119857237680266) (lf 99740291233316286277107722) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 1368103) (lf 132505178595473) (lf 139104664576213) (lf 15704342563))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 88858040197222780681601030) (lf 123709085524113) (lf 136905641074869)) (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 63225610018867) (lf 66526963769429) (lf 3522841)) (node (lf 117108525703317) (lf 1515681) (lf 123709890863261) (lf 3539287)) (node (lf 103914654638235) (lf 120410282221707) (lf 7181262891) (lf 10200793112))) (node (node (node (lf 9597689991) (lf 548918) (lf 9597689991) (lf 9597689991)) (lf 12416524425) (lf 133604958691475) (lf 136905574121656)) (node (node (lf 43433863667727) (lf 15704342629) (lf 43433863667727) (lf 43433863667727)) (lf 12148170901) (lf 136904298930377) (lf 3326247)) (node (lf 118207768879251) (lf 14228750536) (lf 1013430876934635680) (lf 3506535)) (node (lf 17044242358287) (lf 14832738507) (lf 139104127639757) (lf 10469359644))) (node (node (node (lf 110511187435657) (lf 15033172026) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651596) (lf 14832804051) (lf 8389566557)) (node (node (lf 114910844559497) (lf 138555109113976) (lf 114910844559497) (lf 114910844559497)) (lf 1515577) (lf 121510733439131) (lf 3473719)) (node (lf 101715631349897) (lf 127007486173319) (lf 1612345848116297798) (lf 3342709)) (node (lf 53328528744465) (lf 114912858300559) (lf 132507057856689) (lf 442398))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 119311441748167) (lf 3293443)) (node (lf 10134659219) (lf 3959775259) (lf 68725987057741) (lf 3244363)) (node (lf 50029725442059) (lf 14564270279) (lf 132506789404873) (lf 9663922192)) (node (lf 1400995) (lf 62128917192777) (lf 134156727894194) (lf 442403)))) (node (node (node (node (lf 1335435) (lf 13825065006) (lf 1335435) (lf 1335435)) (lf 92370185240710) (lf 8265082710607389065360) (lf 1117027414004367540)) (node (node (lf 918828892453707914) (lf 126458467762266) (lf 918828892453707914) (lf 918828892453707914)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3440927)) (node (lf 47830433718291) (lf 12416589985) (lf 9298167940976811344076) (lf 3440993)) (node (lf 103914386186381) (lf 129206509461643) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 10134610055) (lf 15033172022) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 133605361344659) (lf 1024115)) (node (node (lf 113259362508938) (lf 131956831289446) (lf 113259362508938) (lf 113259362508938)) (lf 16443187381) (lf 9150593986187843240136) (lf 3408175)) (node (lf 117657945956486) (lf 56630151012359) (lf 1859683) (lf 3178861)) (node (lf 1288047087694561294) (lf 15906513101) (lf 139104396091565) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 16107044922) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 16443449557) (lf 139104127525053)) (node (lf 7674638256168252850316) (lf 12416622745) (lf 990912328639266970) (lf 3522875)) (node (lf 7969822190145161576596) (lf 1035945575462789254) (lf 128108608643271) (lf 3449251)) (node (lf 10805813393) (lf 114363102478478) (lf 132506990739632) (lf 14362001438))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 62125695688745) (lf 118761685926086) (lf 3482023)) (node (lf 12013723795) (lf 12685058205) (lf 123709890978005) (lf 3440975)) (node (lf 50029859659787) (lf 15638077641) (lf 136905372803273) (lf 9664151568)) (node (lf 1384611) (lf 132505178595533) (lf 2007157) (lf 13825761358)))) (node (node (node (node (lf 1006706695) (lf 827438) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 8855446076609772716176) (lf 1693419988130267224)) (node (node (lf 25840603766799) (lf 136354072559706) (lf 25840603766799) (lf 25840603766799)) (lf 1482805) (lf 136904298930391) (lf 3178789)) (node (lf 30238247673863) (lf 680003) (lf 1843297) (lf 3539297)) (node (lf 121508719730837) (lf 1053962173263995018) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 16107044918) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 1089990970954113170) (lf 942187)) (node (node (lf 26940249612303) (lf 131957099724906) (lf 26940249612303) (lf 26940249612303)) (lf 9002857885867424759956) (lf 1794139) (lf 3522863)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 133056343859362) (lf 3375473)) (node (lf 18144022470673) (lf 15906480269) (lf 1135037413930401964) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 13825065027) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 16443416725) (lf 139104060407996)) (node (lf 1812111379) (lf 16711622825) (lf 120410617757850) (lf 3195205)) (node (lf 1269787) (lf 7047028807) (lf 127008761233574) (lf 3187075)) (node (lf 123705863905425) (lf 62127843434573) (lf 1990771) (lf 15435874334))) (node (node (node (lf 24740957921293) (lf 138552290541646) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 118761685827734) (lf 3490065)) (node (lf 14161436819) (lf 16980091037) (lf 139103053766869) (lf 3162451)) (node (lf 120407060603019) (lf 15638012041) (lf 1117024664621465800) (lf 123154966773776)) (node (lf 1482921) (lf 114912858284177) (lf 139104933028083) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 16241279022) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 102158438020455122562727954) (lf 136905641238745)) (node (node (lf 43432789794827) (lf 131956428636256) (lf 43432789794827) (lf 43432789794827)) (lf 7852236853) (lf 136903762043033) (lf 3326245)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 1585320401323032608) (lf 3342691)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 110016824868412175078228012) (lf 136349643374616))) (node (node (node (lf 84122371432583) (lf 548922) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 6241853525) (lf 876603)) (node (node (lf 88520417992841) (lf 133057014022256) (lf 88520417992841) (lf 88520417992841)) (lf 1396146674501828646) (lf 6107586635) (lf 3326259)) (node (lf 101715094462601) (lf 118210990497927) (lf 893029) (lf 3506545)) (node (lf 53328528793617) (lf 1504246261309063182) (lf 1657386792527921200) (lf 138548935098396))) (node (node (node (lf 10403029131) (lf 15704342595) (lf 10403029131) (lf 10403029131)) (lf 26941189316623) (lf 1540279456911474758) (lf 3195139)) (node (lf 3422773267) (lf 4094124075) (lf 68725987057755) (lf 3342661)) (node (lf 50029859676187) (lf 5436416009) (lf 66528037642313) (lf 3416479)) (node (lf 352291) (lf 53331750412305) (lf 134706483716275) (lf 16643981342))) (node (node (node (lf 95118293049483) (lf 126458199326806) (lf 95118293049483) (lf 95118293049483)) (lf 16174686353) (lf 66526963769431) (lf 3293463)) (node (lf 10182981059645553156114) (lf 1548473) (lf 139103053766813) (lf 3359063)) (node (lf 119857170497674) (lf 120410416455883) (lf 1117024664621220008) (lf 133050571571216)) (node (lf 30239724216359) (lf 132506252353741) (lf 139104664576181) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2052464c42908dd 0x167a465c77704e2 0xf741de453f8a7e 0x233e1b68326919b) (w 0x23461e98365079d 0x1c82469c09704c5 0x1d8434648d58ec2 0x235e3a786b08d1b)) (q (w 0x156c45148d98e46 0x19c05648db9136 0x237e1f883ce91bb 0x1ce2470c74f0e99) (w 0x1542471c74d0e9e 0x127419348e58a66 0x1ab63b086ac91cf 0x1c3a474c68d0e95))) (q (q (w 0x14843a6c74d0e9e 0x156c30b48eb8c36 0x23be346870c91db 0x1d843a548f1835e) (w 0x23d646a874a91e7 0x23de2ad88ed0a8e 0x23e63ed83eb0ecd 0x1b0247dc66f0e49)) (q (w 0xe2c26648fd91e6 0x240610f857e91ff 0x233a481c02f07a1 0x241e1e88905874a) (w 0xc9a484c7610e6d 0xc9a485c3f107ee 0x19cc34a490d8706 0x1a643a48730921f)))) (q (q (q (w 0x1c5433b459f8b3e 0x244610182608cef 0x1cda489c5dd0b19 0x1cf434849158d5a) (w 0xca41e949178d66 0x246e19483d09233 0x11da48ec32908bd 0x18fc422491f8252)) (q (w 0x5c40d649218c7a 0x241e48383d29247 0x16fa35cc7570d71 0x11da492c26f0ac2) (w 0x1c82493c36506da 0x24a62de87219212 0xd941a683ef064d 0x24b648b81ac9257))) (q (q (w 0xb8616f82e104ce 0x24be0de8113035d 0x1732498c2a30525 0xe2c3db49338b42) (w 0x67a49ac7b10f5a 0x1114482493785ee 0x1344294852b1273 0x127c316493b89a6)) (q (w 0x24fe2fb85e8927b 0x18924a0c2f710a9 0xb1c0aa49438ade 0x251e38a8712928b) (w 0x14b2378c73d0de1 0x1c543794949880a 0x1b124a5c6b50de7 0x253e161894d8cda))))) (q (q (q (q (w 0x4a4a8c8ef0a3d 0x21524a9c17502ee 0x1b324aac8450c66 0x254c42246cd8ebe) (w 0x1fdc00949538fda 0x255e40380128fef 0x4a3fcc7f90025 0x19ac36f47ed8fda)) (q (w 0xc9a4acc69f063e 0x1414280895b87e6 0xf324aec5290a5a 0x13c44ad495f8686) (w 0x14141f6852a92b7 0x257425484a3064e 0x1414280832692c3 0x13ec1bf84d28a0b))) (q (q (w 0x239e24988e692c7 0x5ea359c66f0d65 0xc9a0bdc17d001a 0x1d84360417d87da) (w 0x259647e82c28d83 0xb0c4b3c6710d91 0x241426649698d26 0x1c024b5c4f30a56)) (q (w 0x25be347896d8e9e 0x1d8437f497188c6 0x1a3a4bac74b12e7 0x19cc3a04977929a) (w 0x259c16249798b86 0x3b4098497b8d26 0x1fa63f4801292fb 0x1bba4bfc6730d6d)))) (q (q (q (w 0x13ec193498192da 0x20ac23f883a9307 0x25cc3864985905e 0x19c63388692930f) (w 0x1a6c14786650d75 0x1a4e3f981fa8ccb 0x7ea34dc6d5063d 0x19ac34f46bb900e)) (q (w 0x17dc314466b83da 0x994356870c8d3f 0x201e07980128fe7 0x179a2cfc59f03d9) (w 0x14cc2c749898bee 0x26363b086ec9317 0x25dc0d4498f8e1a 0x264619b83d08353))) (q (q (w 0x18924c9c7230a95 0x1bc434849958bee 0x264a4ccc3c1132f 0x16b42e8466d8cda) (w 0x266e47d87029327 0x42a362c8d70d89 0xac61588455032e 0x1f144078999035d)) (q (w 0xf3403480ac91af 0x25c40d7499d87a2 0x21343208890933f 0x2042490c9211343) (w 0x1bba4d1c7c5133e 0xe3426649a58e9e 0x26a62ad854a934f 0x4a4d5c7e50025)))))) (q (q (q (q (q (w 0x13f40cd47ef8fde 0x99448b81ae935b 0x24ae49585d2935f 0x26c610c821f0ba5) (w 0x17442e7836f0af9 0x1f5c0ae87b49367 0xdcc2e949b59096 0x19bc39d49b786da)) (q (w 0x14e24ddc5c31373 0x20824dec06d0b22 0xde24dfc81108fe 0x16424e0c3f50ace) (w 0x16e24e1c24b04b2 0xc9420b49c5875e 0xd1c1e849c78646 0x18403380c89393))) (q (q (w 0x273621084709397 0x273e4168203111d 0xf424e8c74d0a45 0x1b1413349d387aa) (w 0x27563ab865a8d8b 0x275e0f680050d2e 0x186a2f8c5f10c35 0xdd402649d9891a)) (q (w 0x197432d800493b7 0x19761b2834e8cb7 0xf42291c48d0a45 0xb344a749dd806e) (w 0xb0c47e861c929f 0xf4c32e83ce91fb 0x277e22385148cbb 0xc9a4f0c0670475)))) (q (q (q (w 0x19cc36749e387ea 0x1b3e166861a8ce7 0x27444ecc2cd13b1 0x80c2a649d1891a) (w 0x14de0f5853693cb 0x164a337c66f0d8d 0xf4a4f3c06b00da 0x1a42c949e98716)) (q (w 0x245413249eb80ce 0xfac13885c293db 0x27c62ad861c93df 0x1bb24f9c5a10b1d) (w 0x168432849099212 0x260e27b898293eb 0x113c30749f7899a 0x44c0d482c093f3))) (q (q (w 0x49c23841a9859a 0xcdc4c1447191ce 0x195c159865093f7 0x19be337872493fb) (w 0x1c962ca85ef0ca5 0x10ca4ffc4250999 0x9e40644a018892 0x28162e485b49407)) (q (w 0xafa503c5670b99 0x114c32b4a098406 0x1bde3ab86f69417 0x1d5c3724a0d8daa) (w 0x256e277895a8dcb 0x135a507c3f90a49 0x180c32a4a118716 0x28560fe82c29427))))) (q (q (q (q (w 0xf4250bc9730e6d 0x123c1934a198672 0x286e23c8473066e 0x125450ec33708ed) (w 0x288621484d6943f 0x1c8a2cbc5970b81 0xd0c1e94a238e9e 0x289e2788326944b)) (q (w 0x11e24b2c9650c31 0xc9a514c0350072 0x249c2398a2b889a 0xcdc1e64a2d875a) (w 0x1bb647986ec945f 0x17342e882250af9 0x28c6227832691e7 0x28ce2478495064d))) (q (q (w 0xc9a51ac34508f1 0x149423b83a506ca 0x28e62538326946f 0x289a51dc367064d) (w 0x121430d4a3d89de 0x152c33782c2947f 0x18a4114857a9483 0xfcc0be4a438c4a)) (q (w 0x29161fc83cc82fb 0x1b5235bc9790d6d 0x25e618f800513aa 0x2756142828913ad) (w 0x1934523c2b30c21 0x1fc17981989493 0x7be0f780129497 0x14a2526c405064d)))) (q (q (q (w 0x12cc527c52d075a 0x7b2528c321064a 0xdb4294495992b2 0x113c3284a538a56) (w 0x295e1b3834a94ab 0x1cfa52cc3eb0a41 0x10a42394a5b8e2a 0x13ec1c284d294bb)) (q (w 0x247e473891e94bf 0x1344530c4530bc9 0xe2c1e64a63884a 0x299e240851c94cb) (w 0x1892534c4f30ca9 0x18a2535c5750936 0x11ca536c6250452 0x1db2537c47906ce))) (q (q (w 0x7b2538c809012e 0x25bc23046658cca 0x16242da4a738356 0x19442f283a904b2) (w 0x23bc28e4a758caa 0x134253cc1ab14ef 0x5e253dc4d7074e 0x10042954a7d81e6)) (q (w 0xd942aa4a7f83b6 0x14cc2f24a8186de 0x2a1612c86509507 0x1344266806d0729) (w 0xb044bb81ae872b 0xaac12c81fa950f 0x2a263148a6d0ca2 0x149429481d10821))))))) (q (q (q (q (q (q (w 0x173a545c3250646 0xdac0274a8d84f6 0x15942e9404f805a 0x118c4c38520951f) (w 0x2a4e0b881aa9523 0xc9a54aca71035d 0x28e254bc4a90946 0xffc52644a18942)) (q (w 0x293647785209473 0x2641ef8a99835a 0x2a760ae81aa9537 0x2a7e3b181b70f09) (w 0xf3a550c34308f1 0x132551c06d00ca 0x169c2c64227844e 0x1c4a553c381154b))) (q (q (w 0x10a4409471394b6 0x296e3178633103e 0x2aa6290898f0779 0xb024b3c9670e09) (w 0x2aae0d5897792ee 0x1bfc0d584c108c1 0x1c3436987610d2a 0x25bc0d746958e2e)) (q (w 0x29340d54aad88c2 0x2ac61ee85bc955f 0x48c4b8c9710355 0x2ad62b485529567) (w 0x1e221ecc3d90a41 0x19044054ab7837a 0x2aee31988229573 0x1e2236fc6df063d)))) (q (q (q (w 0x4ce09981b3029e 0x2ad255ec03f0295 0x2ad60fd85b9041a 0x156c2a388f50c39) (w 0x204a55fc819103a 0x7644b04ac19572 0x24a649485469587 0x202a562c5c50c49)) (q (w 0x2aea563c1b102e2 0x1c543824ac98b42 0x2b360eb852c9597 0x208c567c6351015) (w 0x2b0426684f715a3 0x2b563f2829295a7 0x208c56bc6331025 0x16242f285fd15b3))) (q (q (w 0xe4440384d095b7 0x17942f6845315b6 0x201e56985890fca 0x11ca365c6d30d95) (w 0xf32569c46f006e 0xcc1e64adb87aa 0xbc1e94add879e 0xa4a56fca35068a)) (q (w 0x1f942828655054a 0x17b43008ad495c3 0x5e256ac5890bca 0x13e4571c009000e) (w 0x2b0440384d7099a 0x201e403800915aa 0x2b562de87130a31 0xb12572c3f915b9))))) (q (q (q (q (w 0xd342374ae78d96 0x33c3b54ae995a6 0x24405b81b304d2 0xf3456e834e816f) (w 0x2bb647781ac95d7 0xc9c55dc5a71575 0x1492578c80715df 0x1ac11d4af3892e)) (q (w 0x2bc4266881295eb 0x201c19383b30752 0x2bc62248a42900f 0x2aec1938af7888a) (w 0x285c22f4af9900e 0x285e1ee832d0b7a 0x1484163810d0265 0x1c0c388861d08c2))) (q (q (w 0x16f439d873d0ea2 0x203c57583d50267 0x111440889bf142e 0x2aec19384230896) (w 0x207457c88210ab6 0x206440384190b2a 0x48c3e24751902a 0x20243b086ff08c2)) (q (w 0xf5428c870d1577 0x1d4257dc4df15f3 0x2bdc40347519592 0x2afc14e85f495ef) (w 0x1d14194853111ee 0x2ac38583d10e3a 0xf8c18f876b0dba 0x20341ea83e707d6)))) (q (q (q (w 0x207440c88170fc6 0xe3c00986330266 0x26fc2ad8a17101e 0x1f9440e8af71042) (w 0x10642ca85810bae 0x111422584270872 0xea419384231022 0x1f12099c819100e)) (q (w 0x2afe3b583e7837e 0x20543a88ac90265 0x170405b83c08267 0x1c3439b86ef0a42) (w 0x1bfc38087610e9e 0x164a05bc3dd08be 0x134c3f285dd15ea 0xc9c1d485ab0766))) (q (q (w 0x201c0998813084a 0x1d4609181aa8e03 0x2dc23d87011485 0xea4575880f065a) (w 0x20641d783b7103a 0x106440a84291022 0x109419385a30b2a 0x2de40381331026)) (q (w 0x156c50b8aeb101d 0x207405b8821137e 0xc9c1d485a3075e 0x204c21484251022) (w 0x10642ca88150266 0x149205bc819100e 0x4ce19383b3075e 0x1c0619384a115e1)))))) (q (q (q (q (q (w 0x2dc38085a715a1 0x2b142924701900e 0xc9c2508449088e 0x2dc40387010b46) (w 0x1c643ab86d48e03 0xf6c2f98531063e 0x1c9c2de88ed0a8e 0x1d8438a87370e96)) (q (w 0x156c22f86ff0e0a 0x14c449443db865a 0x1dac38583e10e3a 0xc7c3c481d70dba) (w 0x120c23e84850a4e 0x203c19683db08f6 0x208c52d881115d6 0xea42d383b3075e))) (q (q (w 0x205c3f1880d0732 0x10642ca85810bae 0x20742ad80b7100e 0x2de40c87011042) (w 0x2dc19384251581 0x109456b40b7900e 0x16842d18823064e 0x1d1205bc807016e)) (q (w 0xc7c2fa86dd0e16 0x11f62ad854687b7 0x120e387896d08c1 0x15b42a9821b0c59) (w 0x1b5611d85928be7 0x10c41d485ab001a 0x2a2432a46ff864e 0x17dc1938445088e)))) (q (q (q (w 0x2bd426947018b4e 0xea41d985ab0b26 0x204c2998425064e 0x208c05b86330e0b) (w 0x1c063f288070e02 0xd2a36cc6d9063d 0x154c01c8013071e 0x93c2bf85930aa2)) (q (w 0xd1c107476183ea 0x24a62bf85510aa6 0x24a649481f70525 0x285e2a980390695) (w 0x14cc4944a898aa2 0x1cf4381845e9253 0x16f42ab873b0652 0x2a242ac857f043e))) (q (q (w 0x179c494880f07ba 0x108c2248811137e 0x16543f28aef084e 0x2dc29988070832) (w 0x155a39dc701103a 0x1c12480c5511202 0x2dc40387e50e76 0x108c23381328e77)) (q (w 0x1f9437f4133900e 0x205409984b7100e 0x2dc29989010e76 0xc0c29446ff8e02) (w 0x2b842dc49298caa 0x109c22487610bce 0x201c3f286ff064a 0x240439d88150266))))) (q (q (q (q (w 0x1c1438080b70a66 0x4ce05b88070fca 0xf3a37fc5650c49 0x4c1c7859313c2) (w 0xc41e847018a66 0x1c04382c3470aae 0xe4c36a47018a66 0xd2c10785568dab)) (q (w 0x2a242b486d5000e 0x26fc57d46d58a66 0x1f945078701102a 0x20442d088230b4a) (w 0x111c40986ff0daa 0x109421184450892 0x16942d18327084e 0x201c20c87e50266))) (q (q (w 0x7643c440b7816e 0x1b562fb86508267 0x49c380cab70f89 0x164239dc7e50026) (w 0x260c568476186f6 0x2ae44098385099a 0x6e43e247e5864e 0x2ade1c08aea900f)) (q (w 0x2b161c284f10999 0x2b2623189870a31 0x133236ec6dd063d 0xaa43084ae1870a) (w 0x27da577c5e50bda 0x1d3430b4af1870a 0x2bde0de87c495eb 0x2bee1df898f0a3d)))) (q (q (q (w 0x283418f4afd8132 0x9fc3b54a0d883e 0x174257fc7c5037e 0x48c1604b01860a) (w 0x233437688ec9607 0x2c160ed84108ddb 0x2c1e3f285fd15a1 0x194222cc10708b1)) (q (w 0x2b3c4118b0989ee 0x1f9405b8ab91026 0x1bc1c947e5960e 0x2072567c58f0b1a) (w 0x1c8a583c81908fa 0x14043284723934a 0x2022585c5fd134b 0x13bc47f4b0d8246))) (q (q (w 0x2c462828650961f 0x11ba589c32d1199 0xe2c56b4b158686 0x2c662b285cc962f) (w 0xf0258dc1db0ed5 0x26640d64b1d8652 0x2c4456c49998132 0x1f9405b83270892)) (q (w 0x14d60f5853495b3 0x842107c1e5041d 0x7ac29c421183ca 0x8ee0f3823a8a73) (w 0xa4a14ac1e90529 0x7a4498429383d2 0x29262298a489263 0x17d22b1c53d0ac5)))))))) (q (q (q (q (q (q (q (w 0xc541be45f58a82 0x8de0ef823686fb 0x81a147c1e1051d 0xc5c20f420783ba) (w 0x107618b841c883f 0x822105c1dd0415 0xc4c19a41dd83ba 0xcce18983328413)) (q (w 0x270219ac1e30a61 0x79c4f045318672 0x27862818a8a9383 0x2ad24dec1eb1379) (w 0x199c0024a8b8016 0x19a633480048ccf 0x1232fc65f0009 0x198c00246618cc2))) (q (q (w 0x39633d80e4800b 0x7b2331c69703d9 0x1a740f6467b8d32 0x91e355824683db) (w 0xc7a34bc6d7063d 0x1d6c321431f8db6 0x190e3ae86428d33 0x1a0a072c75f01c9)) (q (w 0x1cf433a46838e9e 0x1a1638a86848ceb 0x1a1a33cc6d30cf1 0x1b4c34546878da6) (w 0x1a763ab87188d17 0x1a82355c7570dc1 0x1d5c35446a18eae 0x197e3ac865e8d53)))) (q (q (q (w 0x198234bc7590d2d 0x1d2433d46618e92 0x1b4e3a486d88cf7 0x1236bc7350e35) (w 0x1cd418f40058e6a 0x19f6385867c863f 0x1ba233fc70b0cfd 0x1c2c37d46d98e16)) (q (w 0x199e38586668db7 0x1a9a36ec70b0db9 0x1b4435f46a78da2 0x19a636886688d7f) (w 0x4a0f2c1e50025 0x7ac00941f383e6 0x79e0f3801283d7 0x4a0f4c1e90025))) (q (q (w 0x1f0c00941f183e2 0x1b863fd80128da3 0x4a374c8030025 0x1ffc00946fb8f4a) (w 0x4e3b480128e17 0x7ea005c00b03f5 0x440fd400f801e 0x14ec18c83348023)) (q (w 0xcd61d78a0483f7 0x2a6a29dc06b1379 0x266c2a34715837e 0xc9c2128ad88e33) (w 0xe9c292471b8fca 0xf3c03389aa8e6b 0x17745888ad08e7b 0x2dc56083850b1a))))) (q (q (q (q (w 0x18a238dc71b0fca 0xc242e847499262 0x7a41a484308e9f 0x14d42f2475781ee) (w 0x18f631e88128eb3 0x7a23adc3030ca9 0x179a3aec00f0016 0x17423afc43101ee)) (q (w 0x16b447947698766 0x1f0e33386bc8f4b 0x1fee30d897508c1 0x202a3ffc37f15d5) (w 0x26f640d88038c7e 0x57c3a8471b8e36 0x29862238a60940b 0x2a6e2f384490bd9))) (q (q (w 0xf0c55ac9970359 0x2c7e3a8880895b3 0xe5a590c1ad0f89 0x2c8e1e883cd00d2) (w 0x9542db4b258a9e 0x2c94593c5cd0ba6 0x2ca6181852a964b 0x16d2595c2a50525)) (q (w 0x2694596c65504b2 0x2cbe4dc85c0934b 0x1c7a58dc0991635 0x7442954b318cd2) (w 0x2cd628384011667 0x247259bc1d30a55 0x55c0cf491d8832 0x4400589aa9673)))) (q (q (q (w 0x2ad41df4b3b801e 0x2cf604c83e1156b 0x1f1259fc0910359 0xdfc1e74b0d961a) (w 0x2d0e18485d29683 0x29ca5a2c6311035 0x18e440f4b47822a 0x1fee08c87fa9693)) (q (w 0x204a5a5c3070a59 0xb5c59d4b499692 0x74c2944b4d85a2 0x2d462248654969f) (w 0x164c5a9c24f0b71 0x2d5e08c846096ab 0x2b3a3fdc2cd0ff5 0x1a44d54b598b42))) (q (q (w 0x118c048891a96b7 0x2b4c07689aa9237 0x1334268806d08e6 0x206a5afc42116bb) (w 0x2b744d54b618c6e 0x202a5b1c4cb1546 0x27244d54b658c76 0x2d965b2881e96cf)) (q (w 0x166c4ac4b698e36 0xaac59d459b8b3a 0x194432a85a90b3b 0x25663018a6d0c52) (w 0x1342596cb2d0ca1 0xc1c3144b6b82ae 0x2db63018650860f 0x2dbe20c837b0999)))))) (q (q (q (q (q (w 0x183a5b8c2b30cad 0xcc23c4b738566 0x19445b9865696eb 0x16325bbc3af16e7) (w 0xbdc32b4b79874e 0x2df617b865496f7 0x15a412882f11675 0x194c1d685cd0ba2)) (q (w 0x2cea5bfc5ad0ca2 0x85c2b14b8184a2 0x142c28683269707 0x1e9c17b8657170b) (w 0x108c22c4b878372 0x8ac0a944598bfa 0xa7410a859e9713 0x2b5430e85c30486))) (q (q (w 0x29522cfc8ed0ab6 0x2e2e5b98a55889a 0x11dc23780f10869 0x15425c7c33d171b) (w 0xc8c5c74b918ace 0x2e4e01a820e971f 0x2e561b483650b99 0x2e5e2e8836f0b9d)) (q (w 0x15645ccc27f0ba5 0x2e762998aee9737 0x17d25cfc5330b19 0x17925d0c61d053a) (w 0x185a5d1c5fd0846 0x17fc2f34ba19742 0xe7c1cd83bc974b 0x15c00d8668974f)))) (q (q (q (w 0x19525d4c3c1077a 0x24744724bab85e2 0xc8c2b38b27173a 0x37420f491d8642) (w 0x1bf25d6c45f08c6 0x118c06e841f1752 0x159c47240dd88be 0x2e544724baf816e)) (q (w 0xe1459d83270ad2 0x2e7c12582b30bfa 0x168432b86511316 0x5dc1c884d29763) (w 0xc9c21287e49767 0x185c5c1861a976b 0x2ede19488e49707 0x13b25dcc1751355))) (q (q (w 0x1632276c6d30e12 0x3a384c5a3070a 0x15c1be4bbb85de 0x1c025dec3c1077a) (w 0x11da380c73b0252 0x10a45ae473b8652 0x13fc40387a696bb 0x2e7c1c28bb4977f)) (q (w 0x2f064728baf0ace 0x18403380cb0ed5 0x14744d583df0366 0xdac1b283410a32) (w 0x164c4b680b70e1e 0x10bc262845f173e 0x2f0e19485330832 0x2f1651081770a29))))) (q (q (q (q (w 0x1f925e3c6490b99 0x2f125e4cb9d0646 0x1f941c883210646 0x92c11d4bc58852) (w 0x2f360bb8a209797 0x16e25d8cbb115a1 0x164c05b824f0642 0xa4a5e7c533173e)) (q (w 0x17940798bd18552 0x2f4e29985ed09a2 0x16f41a0855911c9 0xbdc32b8595016e) (w 0x1c3c29081b90f4e 0x1184381896d1372 0x106440487c50246 0x1ac2c94bd597a6))) (q (q (w 0x2f544d5839109a6 0xf742998bd3085e 0x20445d8881d15a2 0x2f3a5d8cb65137e) (w 0x13145e18b9f175e 0x13644df88111792 0x155c1b48552975f 0x240fa820e979f)) (q (w 0x262c1c882930476 0x17941548649173e 0x14cc4c18bcf0bda 0x20741ee8ad497a7) (w 0x23945e085950ab2 0x2f4c2628bc3173e 0x20445d884d9175e 0x14725d7cb65137e)))) (q (q (q (w 0x2ebc4de44838906 0x29d42f786ec975f 0xc045cb46ed903a 0x1f9437685a10cae) (w 0x1bb640c84cd06f6 0x2e5c2ff85731701 0x16844fa89330cae 0x29d61ea83dd103a)) (q (w 0x18fc41186ed1035 0x2064196880b0c6a 0x2ebc5b289bf1042 0x10f447646ed9022) (w 0x25cc47080dd08be 0x1464386870f131a 0x194a5c0c32d07ba 0x2cec2ff8bb185e2))) (q (q (w 0x16845cb827504f6 0x202c5e0c63f1036 0x2e0440e8ad11306 0x2ebc40c86ed09b2) (w 0x26fc25b8b650bae 0x20343f188211022 0x2ed453a83bc8ddb 0xcb42698a5f06f6)) (q (w 0x168448989f494eb 0x1c7436c8bbc9787 0xf745c081fb174e 0x132c5e1881d160e) (w 0x1f8c406881b14ea 0x23ec37885d7096e 0xcb420c845f0e06 0x208456888031032))))))) (q (q (q (q (q (q (w 0x2ebc4df86ed16ca 0x2efc56846d99022 0x1c3c36c84d90a3a 0x1bb420c845f12da) (w 0x20445d78819065a 0xe9c56746d9937e 0x2b02376c533173e 0x1a8410346d98db2)) (q (w 0x1a861a48476840f 0x20741ee8aaf0f89 0x11e4499810d0e02 0x1f941b3836d06e6) (w 0x18d431f88231036 0x1b4405815708f6 0x10a45ae84d1099a 0x11ba401c6d916ca))) (q (q (w 0x2f044114a75972a 0x2e0631d881f0c6a 0x1d1c29f831d1741 0x85414e866b0e66) (w 0x170c476861d0486 0x1c4438789b911c2 0x2e9e2ad851915aa 0x6e45d7c9510355)) (q (w 0x11cc08687c502ba 0x20741ee8ba708f6 0x13fc40c87a71702 0x206c2148bd31306) (w 0x18d431f881f1046 0x13643f188170c76 0xdb41b989329703 0x29d62d08a75177f)))) (q (q (q (w 0x202a5e0c2cd0581 0x1b6441088031702 0x200e2ee86528db3 0x2e0609481271355) (w 0x2b02401c803159d 0x3d421946d98db2 0x28e42954bc389a6 0xe4c006843097a7)) (q (w 0x2f4c247852897ab 0xc8c1b28b8c97af 0xc842b38b2697b3 0x208c317881e97b7) (w 0x2f7e5df894897bb 0x14da5f0c5ad16e5 0x13cc5604be38ace 0x2d9438d8a5317cb))) (q (q (w 0x2f9e56886d9102a 0x42a5f4c5671265 0x39e0a9815501ce 0x26446b81150265) (w 0x239440c832d0f8a 0xf545f381b30776 0x101c3b5836506de 0x1b6440a8b650e36)) (q (w 0x1b6440a8525137a 0x20445ae8ac08267 0x268a099cb650266 0x4540d9832d1636) (w 0x20445f3847b0f8a 0x4cc2548789092a 0x1b6440a8b650e36 0x206447289bc91af))))) (q (q (q (q (w 0x4cc1b3837311ae 0x1b6440a8b650e36 0x1b6440a8ad117ca 0x13f427c83268267) (w 0x164c1d98b5289fb 0x15bc49946d98b1a 0x235e1ea83dd103a 0x154c2a88039041d)) (q (w 0x2c6e23d85209347 0x268a5a9c2d90f11 0x9fc2e74be58be6 0x2fae2d1858c97cf) (w 0xc9a5f6c56f064d 0x8ea248c49b0922 0x164c2d58bef80d6 0xd9c5444bf18b1a))) (q (q (w 0x12941934bf38aa2 0x2dac3a84bf5895a 0x11341d688ce96d7 0x2fde2d185cc919f) (w 0x13325fcc2211675 0x270c32b4bc39786 0x169c19349c38b52 0x2fbc2c94bfb8cae)) (q (w 0x18b25fec4d31386 0x5d42684bff85b2 0x2a961c28aa49803 0x300e0de81151521) (w 0x30162d482fb0cad 0x2da2603c2d70c59 0x28e44994b698646 0x2fde51c8bf69813)))) (q (q (q (w 0xd9c5f984670fc9 0x11ba605c8e50a66 0x303e3f28c0d86d2 0x303a5f2c53317c9) (w 0x260c36a4c0f8852 0x2f6a609c0b71823 0x1c4c28f4bdb86da 0x305e2ca8652982b)) (q (w 0x306615582f51675 0x133260dc1130355 0x1b5260ec3b30752 0x30742484c1f89f6) (w 0xeb41934c218852 0x10a460689829847 0x304c5604c0d96ba 0x2d9456881330936))) (q (q (w 0x1bac18e8bbc984b 0x26344b98ba901ba 0x1464564870d021e 0x1b542d48b4c821f) (w 0x2064196810f09b2 0x235c3c486271816 0x204c60984ad06e6 0x160461288111572)) (q (w 0x175c1dd87e3101a 0x4cc2fb847b102a 0xa4a087cb6515a2 0x308460f48d783ee) (w 0x43c4de4c0b8922 0x307e2408b52821f 0x2fe2610c0850191 0x2fe62e685d30b4a)))))) (q (q (q (q (q (w 0x307c56a8c19182d 0xf745608c0d1022 0x15643148a6d102a 0x2d9408785f70c4a) (w 0x194a606c13315a2 0x2d3460c8c178b5e 0x29b4606881d183f 0x43c56885f70c52)) (q (w 0x1672606c13316ca 0x136436a865504b2 0x17dc5368629181a 0x4cc5b2810f15a2) (w 0x16763af85e4821f 0x18941b783070a59 0x2d9438d84a70bee 0x43e568810f0266))) (q (q (w 0x2443e289231015 0xc1e59f87c48267 0x2c823afc2250af5 0x117c20c84d702ae) (w 0x2cfe1a185509643 0x30361e6836715d5 0x2f0a612c44511fd 0xe041934c2786fe)) (q (w 0xca40488b209853 0x8ea590c3cd079e 0x181c3144c2b849e 0x30b613a8b4d1676) (w 0x240e1a2890308ed 0x30be19186031485 0x307a618c449064d 0x26aa60fc62914da)))) (q (q (q (w 0x18a2619c0ab0152 0x16a43294c3585b2 0x2d365a68c19186f 0x3066229844911fd) (w 0x18925abc48116ad 0x30b42e84c3986de 0x2db41934c2d864e 0x6bc3e24b6d9306)) (q (w 0x30f60ab83069877 0x147c61fc7130b81 0x310e27e84d29883 0x2b1a61dc10d1875) (w 0x1f143838b0d121e 0xf3c194809108be 0x24461d4ac7879a 0xc9c2d38b729877))) (q (q (w 0x1c06380847696e7 0x164c622c067079d 0x11346124c47871e 0x11dc5c08788984b) (w 0x2faa5c0c47b091a 0x30f42694beb8702 0x3d45b14c498716 0x2d8e1c588ff09a6)) (q (w 0x55c22f83071231 0xe2c47f84d30832 0x312e018820e9233 0x313610f834307a2) (w 0x174a3a6c74d0a39 0x239c3804c4f95fe 0x1e241e6837f071a 0xc8c288470195ee))))) (q (q (q (q (w 0x314e09181ae98a3 0x2df63d384ff16f9 0xc9a62ac3370fc9 0x26ac3f28c57884e) (w 0xf4262cc3470672 0xda43d381011866 0xb645ff81b902aa 0x11c25681b30f8a)) (q (w 0x156413485be98b7 0x302c607862498bb 0x30e2607cac10bee 0xe2c48c8b21119e) (w 0x1e241fb8c5a9643 0x2c841f38af70ed6 0x204455c88131826 0x1c344878973181e))) (q (q (w 0x43c40785f70e2e 0x18a45368b4c9643 0x10641c08ac6969b 0x304c3f283271026) (w 0x127c25684a51022 0x2bdc1ea8789169a 0x203c590851d0a32 0x2b1e4de85f7021e)) (q (w 0x2df2590c3a71455 0x2b1c5684b7d8372 0x2b1e5b288151042 0xc8c5e28bb90a29) (w 0x23fc56f84d70642 0x2b7e214838b0fca 0x203c3198813168a 0x2ee65b28823021e)))) (q (q (q (w 0xf325e2c42f1865 0x2ed419c88e506de 0x26f4299838b154a 0x3002607c10f101e) (w 0x1f140dc87a709fe 0x1342609cc33085e 0x303c4094c3981e6 0x303e5b28ad11572)) (q (w 0xe2c1948adb174d 0x14bc29a8b070b02 0x238447685ef0bca 0x205c386870f11aa) (w 0x206440e85d70fc6 0x2d741bf88e695b7 0xcdc6098983079e 0xfac3c487010ed6))) (q (q (w 0x147428c8af707aa 0x10a4322881d15b6 0x43c4078ab91026 0x198c15d82068e03) (w 0x160c2cc82150a92 0x205c5d385bd0b86 0x1daa103c55b0fc6 0xf541f583d11866)) (q (w 0xa741948331040e 0x23b430e846108be 0x26e44708419085e 0x1c3c56d897311aa) (w 0x43c407870d0e22 0x207440c855b0bae 0xa7631f881a840f 0x304c1e7880b0716))))))))) (q (q (q (q (q (q (q (q (w 0x14641ea83eb0ed6 0x43c40782070a3a 0x1c044088645103a 0x2b446078ab91026) (w 0x81e5b28815158e 0xf3a15dc3690799 0x30cc4d58331871e 0x16662fc85e48b07)) (q (w 0x2b5a380cc5508dd 0x43c407881115be 0x160a3f1c82316ca 0x30cc1fb83d10676) (w 0xf3c1f88bb48b07 0x205e1c58c330b06 0x2d9456885f71699 0x26f4410820708f6))) (q (q (w 0x206423f87e29033 0x208c5a28815040e 0x20761c088de8fc7 0x203c38084291581) (w 0x9419948df821e 0x27ec5ae40258a92 0x237c40d863d1192 0x206430989bf0fc6)) (q (w 0x43c407820708f6 0xf32103cb65102a 0x2d141c087e508ce 0x203c248849b07de) (w 0x28542aa4333821e 0x118c3138329058e 0x1e2425881190bf2 0x11143f2463d9022)))) (q (q (q (w 0x2fac19c83270fc7 0x202240cc53311ca 0x25cc38b86cb0c7a 0x314c404463d8e1a) (w 0xea41e787c50122 0x129419383ef0b9a 0x147438b890f0c7a 0xccc408810f101e)) (q (w 0x81c5b28565102a 0x18f61fe8b98894b 0x2f6c25283e70ed6 0x208c087880f1032) (w 0x81c2b2881516ca 0x237e1c083cc894b 0x30344f1c3ef13c5 0x206c409838b184a))) (q (q (w 0xccc25286310c66 0x43c407820716ca 0x29dc49143339046 0xfbc481873c894b) (w 0x108c05b83270b22 0x28ba39ec701085a 0x296c380481b87ea 0x203c5b28b451046)) (q (w 0x27ee1998823021e 0x2ada50ac56517c9 0x17ec5fc4a5b8642 0x30b255bc6250c5a) (w 0x2adc2b78571016e 0x2aea50aca1514b6 0x14643f2870d0832 0x203c50a83d507ea))))) (q (q (q (q (w 0x179255cc811021e 0x2ae45a24abb884a 0x2d9440a833313f6 0x1cf2199c823040e) (w 0x2adc4d5856f071e 0x278c380842d1206 0x11ec5a287010846 0x208c087880f1042)) (q (w 0x43c50a880e93f7 0x11ec4fd8823168a 0x17e461a4a159042 0x28541f783f5064e) (w 0x27ec40884810f12 0x2d9440a833308f6 0x81c410810f101e 0x174418086528667))) (q (q (w 0x27ee24883ef0b5a 0x296c3ff85350b39 0x2856190832516fe 0x16845df8a55064d) (w 0x26dc1828626956f 0x8842e94ab98ade 0x14d459d85650c4e 0x17a42f285af054a)) (q (w 0x11342228a550caa 0x27ec50a8ab7064e 0xbfc31349fb8bee 0x233c36a86550b8a) (w 0x203c2fb8ab913f6 0x17dc60f49fb821e 0x2d94410833313f6 0xc42ab4333840e)))) (q (q (q (w 0x108c3f249fb9356 0x2f044044a15864e 0xc8419284ae9573 0x2b5e0918a92958f) (w 0x43c40784b71649 0x3cc1838b6695b7 0x204c4d384d102ae 0x17942f48bc915b6)) (q (w 0x203c227844d088a 0x12ba183c613021e 0x81c5b28307123a 0x184c5dc8ac71022) (w 0x25cc38b890f0666 0x11ec40a851d0e1a 0x43c58b880e860f 0xc1c6068b451046))) (q (q (w 0x2ee4411810f101e 0x11141b984ae860f 0x30ca40ccbc91032 0x153c1e88b231872) (w 0x113422285e90bca 0x2f6c257491d889e 0x2c9c1f3876b123a 0x206656388151032)) (q (w 0x313a3f1c7e3095d 0x11143ac491d86e6 0x247425787e3089e 0x43c40783071032) (w 0x184c1038b65102a 0x2a4a183cbb90666 0x1f123acc7c5161a 0x1f8e2688157163e)))))) (q (q (q (q (q (w 0x202c3f187591025 0x1c5c222890f07ce 0x233c28c876b095e 0xc1c1ea83fd07ea) (w 0x205423d8bb91022 0x184c087880f040e 0xe0450a43078666 0x2d6c1e6473d8e7a)) (q (w 0xfd419b890307a2 0x2d14380842d0e7a 0x1c06411810f101e 0x316421389fb07a1) (w 0x14cc5f58c47064e 0x2dc39ec8f30fca 0x203c3f2841915f2 0x184c4df8811021e))) (q (q (w 0x2a323acc823168a 0x13f426847e38ad2 0x55c40987a70832 0x202c56b8a9d08c2) (w 0x20243e28b0d0ea2 0x1c344b98717121e 0x2c3448d81ae8fcb 0x203c1fa88198f8a)) (q (w 0x25cc38b890f021e 0x26fc408851d0e1a 0x246e38087590c26 0x24aa48ecb170799) (w 0x2448e836915fe 0x14c41fa83230b06 0x1dac57b8789008e 0x2f14591458387ce)))) (q (q (q (w 0x14d41b48aef07a2 0x11c2988583164e 0xf9c57b876b0f12 0xfd419183211046) (w 0xc1c38087591236 0x203c1038b65102a 0xc1e1998613021e 0x11e421481331025)) (q (w 0x147438b890f1876 0xf441e680691702 0xc9a099c10f101e 0x2dc2d685351746) (w 0x203c099834311e6 0x1e2205bc613021e 0x2a84473810d1572 0x17a429a8283162a))) (q (q (w 0x17f42118ba30d96 0x147c1938a150e2e 0x203c05b83d507de 0x168439e40b7821e) (w 0x26fc3f2851c8267 0x2de30980b71022 0x1dac1fe81330539 0x184c05b83e71016)) (q (w 0x2c8a05bc10f101e 0x11dc5378ab70852 0x147438b890f1876 0xf441e680691702) (w 0x2dc1fa8321066e 0x2062099c10f101e 0x1c5c386890f12e6 0x4cc40889bf0a3a))))) (q (q (q (q (w 0x203c05b83f50c26 0x16845cb4133821e 0x304c591827f0a63 0x160e1fa832107a2) (w 0x1dac2c183691731 0x2dc1fa813307ce 0x203c1038333060e 0x2de5b28815021e)) (q (w 0x1482099c6dd0e89 0x274a103c5bd0e26 0xcce04883078652 0x1c3448789731231) (w 0xf5440a85210e2e 0x203c05b84d916c6 0x274c5574583821e 0x1cf62178c008e03))) (q (q (w 0xd0c23b80f11629 0x3d40768aa08eb3 0x11dc10f8b928fcb 0xdcc48048198aa2) (w 0x2bd429049198aa2 0x24762d08b7a9237 0x18b2495c32517c1 0x2c6c35049d385b6)) (q (w 0x26ac346802f0e1a 0x134c1e980651892 0x23fc1c583d50856 0x2dc26c881516c6) (w 0x27ee087880f0686 0xf4a50aca29041d 0xc9c1bf8963187a 0x28561a18a150842)))) (q (q (q (w 0x258c4d5806507a5 0x11dc193803506fe 0x148423d8b5f0eb2 0xdbc50a868d0e1a) (w 0x155c626821f07aa 0xd0c4fd8539167e 0x2d2405b84d9102a 0x258e087880f15a2)) (q (w 0x2f0c23d8959137d 0x136440a838b0b06 0x2d24087880f016e 0x2d844b1881115a2) (w 0xe2c5fe4959903e 0x2d24087880f09b2 0x2dc4ac853715a2 0x258e1d7832692b3))) (q (q (w 0x256640f895916c1 0x1862012c0250a8d 0x1c043e2429f853e 0x1f9408689ab005e) (w 0x1c060ab83431542 0x20240d588e913b1 0xcdc23c810d0f8a 0x2e8c2f284b50bde)) (q (w 0x239c3c487010a6a 0x23fc410837f02ae 0x302c26689a709a2 0x20545ae842908f6) (w 0x2b444ac80b709b2 0x1c06087880f1582 0x1c0440885831379 0x1c4c2e145839582))))))) (q (q (q (q (q (q (w 0x20861f58a590e27 0x12042fb8b530c51 0x160c408847b137e 0x205456889590e02) (w 0x1dac40b8b448b07 0x13ac3d38bdd0e7a 0x137c409810f101e 0x2dc26c88151046)) (q (w 0xf9e40a858307ce 0x2dc26c8b6316c1 0x1c06560810f101e 0x68c60c825b0b69) (w 0x1f1417b8b8716fa 0x1e2419381070366 0x1c041f883f715ee 0xf9c560810f101e))) (q (q (w 0x20542c180b709b2 0x1cf440b89bc87cf 0x43c40783e7103e 0x160c56088070f4e) (w 0xf9e40a80b709b2 0xa764058b630539 0x43c40783e707fa 0x2afc05b84d91582)) (q (w 0x66205bc583102a 0x13c461343e785de 0x1c0619b846e8b07 0x14145b9476b8852) (w 0xd9c5df8b228f13 0x13cc14e47a78642 0x2da40be8ad11582 0x2de087880f016e)))) (q (q (q (w 0x1952087c113150d 0x17fc329429d8bfe 0xc9c1d985cc900f 0x203e58c8c0c9017) (w 0xfb425048138766 0x205e29985e6902b 0x208e1b982250afd 0x2402474c3ab0119)) (q (w 0x3c40f249018a66 0x164441a4959806a 0x26f624c84769357 0x26fe4c68b1d08ed) (w 0x166a4fdc5330b25 0x20922cdc55f0ac2 0x5b43344a158c6a 0x5bc3334ab982d2))) (q (q (w 0x140c193416b82d6 0x142c5094abf8a0e 0x264e20189929427 0x2b06008800f0fd1) (w 0x2b02568c5010cad 0x6f43e34ac18016 0x2b6e5cc876c95af 0x179256fc27f0ed9)) (q (w 0x248a57ac44f088a 0x14cc57a4af791de 0x2bfe222843095f3 0x289a152c2a50ca9) (w 0x3d42664a27889a 0x4544cf4b0789a6 0x2c3652984b2933f 0x2e824c7c98f077d))))) (q (q (q (q (w 0xfec29541338266 0x33c111804e962f 0x23d42a54b1b8196 0x3a40d148f58c3a) (w 0x95432b4b1d833e 0x2384476425184a2 0x2ac05487e8963f 0x2e7c2998b54964b)) (q (w 0x2cee1b98326964f 0x2cfe2998af917e6 0x66c0ce82570119 0x3b455187e884af) (w 0xb3c16a8ac0968b 0x2d360af81ac9693 0x17d25a9c339064d 0x1af43a2828f0c6a))) (q (q (w 0xe742de46bd8536 0x1c9c37983d7077a 0x16421cec8d50e6e 0x7e411d43d78766) (w 0x2d560e287a28e8b 0xf425adc4531485 0x13425aec3450156 0x11342684b5f9306)) (q (w 0xfd41e64b61864e 0x2d961d78c4696c7 0x2d9e237895908ed 0x155c2ac81fd11f9) (w 0x1adc1324b698aa2 0x2dce1c684d28d6f 0x7a25bec3a5081d 0x111c6114b7f81de)))) (q (q (q (w 0x17925c0c4d709a6 0x11da5c3c5ed17a2 0xd3249cc3d11272 0xd3623c847306ce) (w 0x17b25c9c4290bd9 0x2e8621485e50552 0x10a45d082930bd9 0x2d8653d8b609743)) (q (w 0x15442ab821f041d 0x2ed61f88776974f 0x2ee62c98c2b0b19 0x2d825e0c3730aa9) (w 0x155a5e2c47314de 0xd945c04bc98686 0xc9a5edc3d3079e 0xecc2884bdd867a))) (q (q (w 0x1dba5f0c6550ca6 0xeb420b4bf384e2 0x289449c8aa097f3 0x119c48349398686) (w 0xd0c2aa4bfd888a 0xdcc1b484769803 0x1cee23d873a9817 0x303e01880330aad)) (q (w 0x11e4239833d16c1 0x304e19e847696c3 0x307e118823313ad 0x226a611c4470865) (w 0x10945af4c278406 0x2d445af4c2d864e 0x154a619c32309ee 0x140c0be4c358aca)))))) (q (q (q (q (q (w 0xce45e04c3b8a5a 0x30f61b4834e9783 0x275a624c367069d 0x60a03ac07500ee) (w 0x173203bc16301f2 0x2cec31340f98ade 0x3dc3a481639262 0x275e2fb85e70bca)) (q (w 0x2cee2d38b2b0ca5 0x2cec3a48af513ad 0x17dc2f385e501ee 0x179407b816293af) (w 0x164a0b1caf50bce 0x266259dc58f0752 0x119c1a5499987c2 0x31360038c47174e))) (q (q (w 0xebc2d1857b0476 0xa4c0fc81f70642 0x8ea627c0f71676 0x313c2c68c558712) (w 0xa4c49881f90c4e 0x179407b81631676 0x29c3b341638bce 0x25c3b84c4f8136)) (q (w 0x170a62ccc4f0f9a 0xf741034c5b87c2 0x309e613882e840f 0x263e1ee898f0a41) (w 0x34a62fc12308c1 0x13c42694c61810e 0x282405b4c63870a 0x1f340ae87ac9413)))) (q (q (q (w 0x5743dc4c659082 0x1472633c84f0fb6 0x16942c74c6989d6 0x1c1a58ba698d7) (w 0x48c5434c6d8726 0x3dc0b18748950f 0xefa0b1c5e70bca 0xdbc3154c6f87ba)) (q (w 0x19b43774c7186da 0x3c00586e88cdb 0x3c00587ec98e7 0x26fe4df870c98eb) (w 0x1b4263ac01118e9 0x31de008800b001e 0x173c2e983af0b6d 0x1d363a6861a8b6f))) (q (q (w 0x155a63ccbcf0695 0x14cc2a94c7b8a66 0x31fe46a854898fb 0x183a640c4470861) (w 0x10c0a64a0b9416 0x1836505860c9907 0x282e1ef83eb10e1 0x174a044c08901a5)) (q (w 0x188c2f44c859472 0x16842e7462388e6 0xb4416b800a990f 0x14a452785129913) (w 0x32362fb86529917 0x32406883b1011d 0x32461d985b4991f 0x144a564c4811591))))) (q (q (q (q (w 0x144e52983210646 0x32463298c910ca9 0x10062008407064d 0x1442649c24f18ed) (w 0x2e141d685051306 0xc8420a4c9588a6 0x2ac36844138826 0xf7428f44158152)) (q (w 0x18cc51e87d0992f 0x149264cc5050fc2 0x16fa64dcaf514c2 0xd944d84c9d8ab6) (w 0x26c62b985530aa2 0x75464fc0470299 0x86c10c83109943 0x16bc13a8b969947))) (q (q (w 0x329e54d8326994b 0x2dc62d08b7113e9 0x32a63ec863f0f91 0x32563298c950cad) (w 0x3252655c5650b9d 0x1b40bc4cad85ea 0x16bc6528cac995f 0x32c62b88c06995b)) (q (w 0x233c16b8bc70c4d 0x14925e3c5711962 0x141432a4cb39472 0x32de2d08652996b) (w 0x181465cc2d10c51 0x32f66588c771977 0x2ec265fc61f1755 0x32fc22683270b5a)))) (q (q (q (w 0x15c42b7861f18ee 0xb443134bb1997a 0x2f1c63b4cbf8c0a 0x189a5e3cbb1197e) (w 0x9ec2e94cbf85ae 0xc9c3018cbe9983 0xdb413d85cf0b5a 0x2ec465e8c771982)) (q (w 0x2ec43028baa9763 0x10241934bab978e 0x2f1e17c86549763 0x15fa65ec53302c5) (w 0xd9c4724cc186e6 0x345dc4cc386e6 0x17b42fd8cc58526 0x1b42663c5330bca))) (q (q (w 0x18cc3e84c4d989a 0x3134665c42f1993 0x1f841d78533198e 0xc9c1c08b9f0b4e) (w 0x313619c834715f2 0x17ec666c5f318ed 0x14cc5b24ccf8a66 0x2c9a5b2c38f173e)) (q (w 0x1b441c78b6513ae 0x333c2f386ff01ee 0x2d961a38533189a 0x2e7c368838118ad) (w 0xd1c5b2824f0472 0x109c3684b658672 0x164c59d838f064e 0xce41a3853316ca)))))))) (q (q (q (q (q (q (q (w 0xc9c1c08cc696cb 0x14cc5b285e50bf2 0x311c3684b658672 0x169c3f08aef1996) (w 0xc941c08b9f075e 0x19043e44c4d8a66 0x332e2128c578fa2 0x1f82662c5331989)) (q (w 0x15fc4d14ccf8c66 0x1f42669c1f519a3 0x179447f85fd199e 0x31341938a611996) (w 0x14cc1a3833916ca 0x3136037823a96cb 0xe4c32b832515dd 0xda41a58b610dda))) (q (q (w 0x31340fa824b1346 0x2407b80f301de 0x1bc2c58b650a66 0x16742ff82929997) (w 0xe4c192875715de 0x1bc66586d10692 0xa4a3abc53316ca 0xc9c21285e50c02)) (q (w 0x1b441a08757070a 0x1d5e03785331996 0x332e1a580090861 0x33561a4842d0da1) (w 0x335e19383851995 0xd04567842f0da1 0x2a6c66a8cd70642 0x162c03787570bda)))) (q (q (q (w 0x1b423abcb650a66 0x2f565ea842f0722 0xa4a66cc94b04c9 0x30e43684cdb801a) (w 0xaa43248cdb0726 0x2f542f285ed15de 0x2d94191833d0682 0x14cc3ab8b3b0b1e)) (q (w 0x3bc5b0834a99bb 0x15fa5b0c00901e6 0x2a2c54481f518d6 0x17f45b086d10692) (w 0xe4421285e50c02 0xc9c54d858f16ca 0x14cc3ab8b3b19ba 0xd2c5d18cce9517))) (q (q (w 0x2a2c3e88393000e 0x1d5c59d8cdd064e 0x33123abcb650a66 0x2a6c21185e50c02) (w 0x7dc6684a8b8a66 0x184414985e696c3 0xc9c2d185a716c2 0x1c006834b1516)) (q (w 0x14cc3ab8b9f16ca 0x164c6158b9e9517 0x1d5c5458b618a66 0x316413480cc9517) (w 0x1f6a662c26704c2 0x313c1e083e10ba6 0x268a627c0cd0ece 0x1bcc6278ccf8432))))) (q (q (q (q (w 0x1843e28cc50d6a 0x8bc3e6832913d6 0xda41b287570b26 0x2f3c0fe8b6506d6) (w 0x1fea545c5331516 0x2a2c5b047fb890a 0x93c66647578eae 0xd045ea8b9f0b26)) (q (w 0x2d94299832106ce 0xd063ab85fb0bf2 0x2cec5cf856d1925 0xd041938cd71512) (w 0x17e45b2853319aa 0x1d5a1a0c7570bf6 0xe146644a8b998e 0x1d5c2fc83271516))) (q (q (w 0x14cc0fa89a29517 0x2a2c1b3856b199a 0x1d5c29985fb0682 0x3dc14943418fc2) (w 0x1d5c1a08cbc9517 0x2d8629989d68683 0xd0400685fb0525 0x14cc0b1875716c2)) (q (w 0x252c6624c938eae 0x1f1410c821d189e 0x93c0308c77138a 0x252e0fe87cd045e) (w 0x2cec193833d17a9 0xd040038b650b26 0x2a6c2f6875716c2 0x252a5eac5331926)))) (q (q (q (w 0x2e7c4f58b650652 0x31dc2b6855300de 0x2d841a08bd50472 0x1d5c64985e70bf6) (w 0x26dc2f9494b8a66 0x8644a585a3064e 0x2e7c63b856d0aa6 0x17ec5ea806f0472)) (q (w 0xd0464985e71536 0x866299875716c2 0xd062d18567064d 0x8642998007174d) (w 0x1d124a5cc2b0eaf 0x245d347458eae 0x864224843116cb 0xc9c1c28b670a66))) (q (q (w 0x2a6c308856b0c3e 0x2e7c3ab8a8b0bce 0x155c3a286451296 0x2a2e10c88e50a66) (w 0x1f425eacb650525 0x2f542f6842f0c82 0x86429987450f92 0x313e65685d09857)) (q (w 0x1f343c38ac30fa5 0x170c62d82cd07d6 0x1ab447087370c32 0x1d9c13882610d62) (w 0x1b4460780cd0f8e 0x15fc615836f06ee 0x17dc3ef8c4f0fb6 0x17b42f78a8b0fc2)))))) (q (q (q (q (q (w 0x9343e28bd50bce 0x252c3a28c770492 0x7f42ac822f0eae 0x23942998557043e) (w 0x1d1c2fa47458432 0x1864136866b0912 0x1d2c2df89250c3a 0xafc36386c11372)) (q (w 0xd40a88787059a 0x7f43ea87c1174e 0xa9c3e287c70aae 0x17fc2f382830546) (w 0x246463b8377052e 0x16a43ef87db0afe 0x175c3228b610b42 0x23942ab821f0ab2))) (q (q (w 0x1d142c785950432 0x8645ea44898a66 0xc8c30885e70a66 0x23942ab821f0afe) (w 0x2cec2dc81f90432 0x14cc3a2858f0912 0xc9c2fc81628913 0x2cec10c88e50ad6)) (q (w 0x122624485330e8a 0x11fc166811916d1 0x283c0a887d30f0e 0x2e9c63680350056) (w 0x10943e787c70aae 0xa8c15385e50846 0x298457c8a9b0c02 0x31ac1a087df18ee)))) (q (q (q (w 0x87c24485650ace 0x2cec10c88e50aae 0x14cc3a2858f0b26 0x8661c583ce8057) (w 0x12263e486350fc1 0x1d1642984850f19 0x10423abc36f0afd 0x219248cc323064a)) (q (w 0x2ba2492c78f0902 0x15224a5c46f06d2 0xdc40264a8b91f6 0x170c2cd85c097ab) (w 0x17c1db808c8b37 0x30ae0ce81a30cae 0x313e1908a971291 0x31ae13d827518ed))) (q (q (w 0x11cc2f280ef17a1 0x2f4654d8af50846 0x306a015c02b0fb9 0x443854c1b836a) (w 0xb5c1688c89001e 0x32261b5804c98db 0x20e427f85ff178d 0x20f4320863b105a)) (q (w 0x2b044128bc78c6a 0x25f2649c08504f2 0xdd40a580cb005e 0x2f1c5604cad895e) (w 0x2f1e412827304f2 0x13f428d8af71059 0x19d4348451b89b2 0x55c03981ad0172))))) (q (q (q (q (w 0x6fc28d819d0346 0xeac1db880e95ef 0x68c5908812997b 0xf7c41b8829197a) (w 0x12b423d8af707d6 0x12ac4178bf5093e 0x20dc40788289027 0xecc28d83eb07be)) (q (w 0x12b423d88251642 0x20bc0df8bf5093e 0x2b0228dc7c70956 0x67a407c27b04ea) (w 0x6b405c815700e6 0x296438b890f0cf2 0x146c407883707d6 0x1db40df8813020a))) (q (q (w 0xc241348bc714e2 0x11ec41287c70602 0xf3a28dc4ab105e 0x29c406588290756) (w 0x204e4048091014e 0x20f457bc5a70cad 0x8d426c84eb106a 0x1acc38682630a3a)) (q (w 0x11ec0d686910d1a 0x20a265ec1b902ba 0x32f404880a71682 0x146c3d48641105a) (w 0x9a42558bf5105e 0x20943e388090602 0x9e402783d08a37 0x29c53888131052)))) (q (q (q (w 0x1f1c40483090122 0x14ac59083d69027 0x8d441a8cbd105e 0x1a443598263045e) (w 0x9a40ae81b5035a 0x1f1c40483010612 0x204c190878b104a 0x141c29543d78a36)) (q (w 0x13f4252882c9683 0xf7441444a589b2 0x7ac2d18add106e 0x134c583859102ee) (w 0x20b2662cb3b070a 0x148428e8cc509be 0x8d441a8af7107a 0x1acc3868263045e))) (q (q (w 0x331623d86910d1a 0x20b426983ab033d 0x33140d6892302ae 0x2d0441781bd094a) (w 0xc8440983d70f52 0x2024180830904d2 0x1e2c23d88250f8e 0x18d441e43ab8a36)) (q (w 0xc041938a1307af 0x190441644a5904a 0x106441488ff1027 0x20cc4cf8461065a) (w 0xdcc1b385551427 0x98c11a8835094a 0x1a440fe896d0d66 0x9a40d789af0d1e))))))) (q (q (q (q (q (q (w 0x45423d88251012 0x20bc0de84911056 0x146c3c583ab0942 0x27240f444a58f8e) (w 0x67415b857b01e6 0xc9c22784510c4e 0x2b041b38b1b00c6 0x9cc13c83d1079e)) (q (w 0x29c538882904fe 0xc1418484a50122 0x146c3e388090602 0x241c41444a58756) (w 0x1f1c4048091014e 0x2d0453b81ae9683 0x1364226832706ce 0x284a5a0c47b0f8e))) (q (q (w 0x2a74347896d08f6 0x20ac08a81bd104a 0x31a441e4a138f8e 0x331623d861f0caa) (w 0x189c2aa844f1475 0x8d441a8a13198a 0x20244d7826303fa 0x1c3434886b31682)) (q (w 0x6f44128a9d0d1a 0x20ac08a84a1105e 0x23a509c7c70922 0xf441e78b1b00c6) (w 0x29c538882904e6 0x12943d48a130122 0x20bc08a81bd1682 0xeac24884a11056)))) (q (q (q (w 0xc04182830904d2 0x146c3c587c71012 0x20d411785908757 0x26e4359859704c6) (w 0x6ec54a883d0d22 0x1db408a88370cae 0x31641ff83a5075e 0x20542508a7f0f16)) (q (w 0xf543e388090956 0x6fc54c44a5919e 0x67c5e381570eda 0x9a41d88cbd0f52) (w 0x1f1c40483010612 0x233c1ea847b104a 0x26ec41b451b905e 0x6bc2ac85cb0d22))) (q (q (w 0x113c08a81bd0c4e 0x146c5fa83270f16 0x20bc1b683d5060a 0x1f1c1d5882b094a) (w 0x1ea228dc2690602 0x6f40d18aaf02ba 0xc9c3c58451022a 0x20a406283f117ea)) (q (w 0x20bc28d80a714e2 0xc24134882b094a 0x11ec41288090602 0xeac1b688cf07aa) (w 0xfc441444518f8e 0x129640480a714e2 0x32f40d68b390f51 0x148438b890f094a))))) (q (q (q (q (w 0x1e2c1d8882f037a 0x114424f8491092e 0x11ec1d583d5119e 0x2024180830904d2) (w 0x26aa1d5c8250f8e 0x25fc131822f046a 0xe941d785c30e82 0xec640484a507aa)) (q (w 0x14a45608273082d 0xec419384530c0e 0x9a41b785cb106e 0x18a441287c70612) (w 0xeac31682250ab2 0x67c3d443b1860a 0x6b40ab815d08a3 0x94c2e18741121e))) (q (q (w 0x1db414081bf07d6 0x94e41b826914e2 0x17ec252c63b1071 0x136460a85c28a37) (w 0x94c0df859787d6 0x203a2e5c2730eda 0x13f40ce46078a36 0x55c0ae882d0f52)) (q (w 0x18a24d5c1ad1246 0x209418283ab0a36 0x146c2e58ac08a37 0x14b44178607106e) (w 0x18b42ac82250762 0xc2413483ab0c52 0x20943e38301060a 0x1db42cb82528757)))) (q (q (q (w 0x20dc1348ac104e6 0x10fc36f4253901e 0x8455c83a106c2 0x2e405d8a590a3e) (w 0x251c1328a95035a 0x1cfc4bf890f0cf2 0x1db41f585c30e82 0x209c129827914e2)) (q (w 0x20dc13488310fce 0x1142129c809101e 0x1cc0ab815d09b2 0x251c05c81ad0a3e) (w 0x12921b0c6770ce2 0x8d42ca88351316 0x1cfc13185c1045e 0x1db41f583610d6a))) (q (q (w 0x2b021b0c80914e2 0x20ca1d0c27304f2 0x9a412983610ab6 0x94e1d0880f106e) (w 0x1ea41b0c4f51275 0x248c0ab815d105a 0x13cc1eb43b1835a 0x10e434b44519026)) (q (w 0x82c2c886a3120a 0x156c1d180190b2a 0x2ec2e0855f0ac2 0x14ac1ea85c30172) (w 0x8d441a84510a52 0x1acc1318265045e 0xec434889b90cea 0x20c44138253105e)))))) (q (q (q (q (w 0x2094180830904d2 0x20ec40788371012 0x1db43e38a710756 0xebc2c8420b8742) (w 0x14ac54b8253874a 0x8d441a84510a52 0x8d635a8263045e 0x6c41b8810d02a5)) (q (w 0x2a5c19381710a5a 0x13d42838503105a 0xebc32b83d68747 0xe8c294852b152e) (w 0x1e2c3d482350ce2 0x6fc0dd81b7105e 0xc1418482690416 0x29c440488250602))) (q (q (w 0x82e1d0876d0f8e 0x8d6295848f02f9 0x20921d0ca330a59 0xa402643a388a2) (w 0xec60aa814f018e 0x29c413f859b106d 0x1c4448789b91356 0x209c0de85230e2e)) (q (w 0x114613488310fce 0x115422883b10f15 0xf5426c83230872 0x4140aa43b1919e) (w 0x454493882a88a3 0x29c414451b821a 0x2a540d783f70abf 0x148c38b890f0a36)))) (q (w 0xdc4228878b037a 0x20f41d883270a2a 0x20944048301060a 0x82c14b81f71076) (w 0x20bc26c83090f8e 0x233c1ea83ab0746 0x13fc3d44297875a 0xec60b8815d105a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(18,886463599420017561080559157320),(21,129208119345182),(39,109412682498185),(58,16616688715103144019930474951534026758),(59,703177750965524787600633831443),(68,62871706577759590912499848),(91,46),(110,3813882065134267505692918882532686877061300258),(114,126033542186047456325828627),(115,534854176828936409132123234440),(124,1121528814205796553),(135,16926990841650492131713038),(153,511805285337479959051515661745160391819330),(177,1121530463943221474),(181,122407096840658888262115334),(189,14631010459),(190,123709286916303),(212,299598114081900267279946555406),(238,10847144907794660253702),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,194621209395299),(259,34156139369260888915304480),(260,12027736546106405347334),(261,12081045558),(263,11275657350),(264,15436406918),(268,1058466322915647630),(275,900821639964467334),(282,8302025744398761451680),(283,10994736881380184383498),(285,11544125578),(291,124523344187269095199424524),(296,139102986313901),(297,129206643695786),(299,544755278406032920444406988938),(327,11289920815357093109778),(329,12081062034),(330,16241811602),(331,1135028616159436854),(334,1139544311153000629),(335,13872496536163193389109),(338,1139544860908757171),(344,121508719665298),(349,1049453076279804105),(368,18438295676613867996438542),(387,113808983597127),(399,14794739153262386675778),(408,1058460275534053515),(409,113804889874447),(410,1067481768574460076),(416,8892398125847945208020),(422,8486470663288824971398),(432,1013430323420307610),(446,12175328519691929477130),(458,8634067138824709456076),(462,13245271208861257801798),(464,1013428127618662560),(465,15101304886),(469,16711557174),(472,9335047829253899149339),(491,16911917110),(492,12986944725439193096224),(493,2515308503280075497729613917339700),(499,6678442016945235722380),(512,123709286916241),(521,1080987069898670224),(522,932325396946477086),(526,12470512453668972429395),(527,12470512453668838203410),(552,65288783476248604570755208),(556,626471110239484295984830455961),(568,7933045819780329840787),(574,13208413754460270772294),(577,29319845722928921511723030),(580,2064414),(584,136903762043084),(592,136904298930380),(594,16240828470),(630,2515266406971510306941989988876316),(638,121510733349021),(642,139103322218696),(649,9298172442926029996188),(653,7711644276024588574743),(664,1139543212648112304),(666,15705358563),(667,16242229475),(668,16242262243),(669,1090000867430719627),(671,13429788191944845393964),(687,927771213206642703),(689,13282160193960348811304),(705,73148314107924214735036621),(716,1121529913046376658),(718,9003105606939157643476),(719,281390219126316311108330459184358956596295704282497058),(731,9298244509318241452204),(760,13872496542212319518776),(761,1121523315976634537),(762,13724936101522781667380),(774,9150688575525389566132),(785,75264598357019869989716118),(798,132506722099345),(801,15053101673180065120314),(813,14351864145614343323654),(814,8486466158039661658246),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,1508763056686546982),(823,2941239),(824,3514655),(825,3547451),(826,3481873),(829,14647165183078376472610),(830,3318037),(831,3318039),(833,3449113),(834,3514649),(835,3547417),(837,3547421),(838,3383583),(841,963869287847886934),(842,106691061284777037918363670),(844,14610379815411035881530),(845,14315123807345938333762),(846,3187043),(847,1139547611231617208),(848,1040450275608019079),(851,3350823),(852,3186987),(853,3187015),(854,3383599),(857,3481903),(859,34155991687194967395319822),(860,3186995),(861,1135006073687965820),(862,14905496195391520399378),(863,3350835),(864,3383607),(866,1400645325454360590),(869,3547447),(870,3416379),(871,13872496542762075086873),(872,80273610948638),(873,14647165200672710262850),(874,1139547611231781084),(875,3285347),(876,9298240006267967611082),(877,3318099),(878,14942313105852063088706),(879,15052993570294320398402),(880,1035908187906162790),(882,3187019),(884,1089951383434608754),(886,73450951463264434129682638),(888,3481935),(889,3514703),(891,3187027),(893,702641815480746012),(895,1121530463808970968),(896,972895731106570441),(898,1040455772696862855),(900,1085496717980950733),(901,1053922586415644778),(905,1589832797848731696),(906,3579064710499651502097),(908,1544791853705740358),(909,133605763907630),(912,3023207),(913,2941263),(914,139100838338669),(922,1013428677374484683),(925,118207567044679),(926,1094495670428213395),(930,1116976276444995642),(932,1121530462130823314),(934,36574286124867380446691360),(935,132506990543009),(936,10551929453568162258970),(939,1117024664621293736),(940,1040450275608486035),(941,139104597278881),(942,810746350761476242),(943,1080992019110232241),(944,129758144053323),(948,1085489020191482032),(949,8966104026902922125513),(964,76473708765686172778922184),(978,76473708761179823231574216),(979,76473450403172853042766025),(993,11326598117525976858630),(1009,132506990731433),(1010,1040449725315375251),(1012,80273610948662),(1014,80273610948666),(1015,927821796849270862),(1017,1589797059895279630),(1019,981864992377716826),(1020,1008886590141939808),(1021,4464634531228745654297),(1023,69521315265630145689002184),(1025,5132051339918259620950751416254652),(1027,1139544312226742453),(1029,8892375600151817486536),(1033,14630215734),(1034,1121520016837714127),(1035,1099011915513651378),(1036,8523413694331284406439),(1037,1085485721589465289),(1038,1058459725644046478),(1040,34155991763778151360233489),(1041,1117024664621359281),(1124,1094495120471548102),(1125,1008885488952279089),(1126,12322934001327489499206),(1127,14832836817),(1128,113813011112078),(1129,11142049619144025038865),(1130,3383655),(1131,12013871250),(1132,2941231),(1133,9150621011627119288416),(1134,94017909022854),(1135,1058460275534569670),(1136,3449209),(1137,3088753),(1138,1094503917638443206),(1139,119311441690777),(1140,914325292021031050),(1141,36574286124865180886564896),(1142,13872496542763753201752),(1143,2892063),(1144,1589788262728384526),(1145,9150670557827942711496),(1146,36573843430029008950460454),(1147,36574286196931022469922886),(1148,1080943081916342302),(1149,3481959),(1150,36573843362457421347078166),(1151,1058466873409683663),(1152,74962367014719950362837190),(1153,972895730972352647),(1154,119311240405195),(1155,977397681265098894),(1156,3023183),(1157,116562259992721),(1158,954876934080757899),(1159,3547423),(1160,11142297321521979711530),(1161,9039999100585275711690),(1162,3023151),(1163,2482463),(1164,1080981022584717456),(1165,36574286156395326617550880),(1166,1139543212648267933),(1167,968386083359498375),(1168,1917146),(1169,10551947470165694996494),(1170,7896134288640320413774),(1171,118211527385238),(1172,1139544861244621016),(1173,9335169527061703000269),(1174,1364608281359892494),(1175,10551974489564368805902),(1176,12416606354),(1177,1139543212648366288),(1178,7490080713748104462364),(1179,9335043381186522202252),(1180,1040449725315334286),(1181,1013430877135569050),(1182,1121523864993988761),(1183,1139547611231568050),(1184,103914385932346),(1185,1121530463808848073),(1186,7969714099905478328377),(1187,3514721),(1188,1085491219751575712),(1189,8597218685024632193230),(1190,3449143),(1191,15532703475857474396182),(1192,1292586425543950368),(1193,707150362641645626),(1194,16913219642),(1195,1134987379708313724),(1196,116009685147786),(1197,1013431426891784399),(1198,1139534415280070816),(1199,1040449725382910154),(1200,1139534414675706009),(1201,130306356682952),(1202,36574286156372784414244886),(1203,2810167),(1204,1292563883072208918),(1205,76472860111866094232944800),(1206,3449175),(1207,2810143),(1208,26599578080260235488083990),(1209,3383639),(1210,3088727),(1211,1292563883072307222),(1212,2028448957264014187361744988487686),(1213,1292563332980850710),(1214,117658147283078),(1215,3547439),(1216,2810191),(1217,139103053766856),(1218,1117015867252219958),(1219,2892119),(1220,1139547611231699122),(1221,1094504467595583658),(1222,3383631),(1223,34155733468823776722681870),(1224,968388282987126926),(1225,1139543210634641553),(1226,1139547611231748312),(1227,2744607),(1228,34155069304946488477171729),(1229,2941271),(1230,936862535235272838),(1231,26599578080260235488075790),(1232,15705260138),(1233,127558852821160),(1234,626471413208890032881827225804),(1235,990912328639307915),(1236,13208413754460270542886),(1238,66196252509633430609363084),(1239,14508844000472858901004302),(1240,1085494518957547689),(1241,9150670557827942449320),(1242,126454307012635),(1243,132505715417264),(1244,3481969),(1246,1013428126947156118),(1247,106695673542787255820214286),(1248,11544125583),(1249,1139539913106604205),(1250,1135039063399211180),(1251,1080987070167130256),(1252,1040445877024571527),(1253,6494024117452704669832),(1254,8080646800016091431062),(1255,1035947767102824487),(1256,299616551934913576221182001177),(1257,1121523865060974745),(1258,16616688732438838669006218255830958086),(1259,1139547611231772898),(1260,13872496542762679066649),(1261,977373487780929670),(1262,936862532081139847),(1263,9298167940976341516444),(1264,8855450584058294812829),(1265,132505379938511),(1266,13208332681418425950255),(1267,129207784136843),(1268,1058466322848465038),(1269,129207784038539),(1270,1661854653933207566),(1271,13577312602189237444625),(1272,13872496541113814548536),(1273,1139543212648317098),(1274,1139544862318485724),(1275,1139531116342493384),(1276,1117027414004408500),(1277,1094503917571096746),(1278,139104060407989),(1279,1094495670428672202),(1280,1103514963975757970),(1281,6235720152578331345032),(1282,86441553801710807428620317),(1283,1085497268072218825),(1284,1396172513092231218),(1285,1080977166776803345),(1286,2312442310028077872559061452996626),(1287,1085491220020134095),(1288,1058466323049865370),(1290,1024054),(1291,70126220951341723301773511),(1292,1040445877025054862),(1293,8302003222551797006486),(1294,972895730905194646),(1295,1013428127551529110),(1296,1094495120404332698),(1297,3449191),(1298,1040449725315760270),(1299,1013431426891849928),(1300,118211594215559),(1301,121510599164104),(1302,995413729243439254),(1303,968388282987135177),(1304,134704738697416),(1305,123709622509772),(1306,968389382498336903),(1307,68010194893611054520688790),(1308,132506252378321),(1310,123709890977992),(1311,13872496542762007986201),(1312,31435871654542306642804758),(1313,9187577558973267247304),(1314,1085491219147604166),(1315,1135043461982617789),(1316,136355885326525),(1317,6383294111765882896523),(1318,1292586425275514912),(1319,123709555318944),(1320,9150598488137598763160),(1321,123709823721632),(1322,139104060383445),(1323,977398780709625990),(1324,12987016787981636993041),(1325,8671005660219488985293),(1326,1094495120471548054),(1327,1139539913039519898),(1328,133605831188693),(1329,1094498968963555482),(1330,1058466322915647686),(1331,12986944727638752886809),(1332,1139544861244612796),(1333,1121530462063894697),(1334,136905573990569),(1335,118211594494102),(1337,26599578134303431016529942),(1338,9335137998014275797193),(1339,1292586425544015904),(1340,29319845722898681519357974),(1341,120410617782426),(1342,98416760938634),(1343,123709823754385),(1344,127007620407462),(1345,1099011915513651410),(1346,1139544860908822701),(1347,26296202859679909463449614),(1348,8560329705974331457736),(1349,1914087023150120998),(1350,132506990739625),(1351,1121528813870252208),(1352,29319698144468883111936022),(1353,10551947470165694996502),(1355,123709622419609),(1356,29319698112917294823981070),(1357,133605831123122),(1358,10551803340134145040406),(1359,5756068777307792465944),(1360,1040449725517127830),(1361,114363102093451),(1362,1139539913509396685),(1363,1139539913509298381),(1364,29319698112943136233275424),(1365,16926990841650492131721238),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,26599578080272879938953242),(1370,24181431311140196295327758),(1371,1139543212648243404),(1372,123615100291544634567647238),(1373,1099011914909573333),(1374,55616491349509745386070151),(1375,123709890822301),(1376,98967590600758),(1377,139103322103961),(1378,1058469622188753101),(1379,1117015867454570701),(1380,29319845718421472788291606),(1381,3514711),(1382,1013428677374058641),(1383,8707921672962785788108),(1384,1139540463198052540),(1385,118761685926023),(1386,34156139369260889183813712),(1387,53329938096153),(1388,23879015370781403396653070),(1389,1085495067504197648),(1390,114363102478471),(1391,132503029858320),(1392,1058466873409683661),(1393,10470252679),(1394,1085491219147604103),(1395,1950088878576943126),(1396,8486475169637500305608),(1397,8486466158589753508040),(1398,1589788262728417294),(1399,9298276039463033012434),(1400,9335110967620082966728),(1401,1121520017039089872),(1402,133605831155925),(1403,1139539913106628796),(1404,1094503917571219669),(1405,29319845686895725909377038),(1406,240188175867049786649616834577),(1407,981904030141407378),(1408,132506990543033),(1409,11437373169657520209951),(1410,72543851153076505290539169),(1411,120960977551507),(1412,1139544861982810325),(1413,1139544312227045589),(1414,614086269680446730454357508248),(1415,8670983144970466771151),(1416,1139544861982859464),(1417,100949475365906288218857546),(1418,1040450275608510671),(1419,1013430876330262673),(1420,1121528814205984976),(1422,8117414157133615882380),(1423,15532703509397612847192),(1424,121510599155912),(1425,8634058125577939419334),(1426,932325396946477110),(1427,76171292834334579537576138),(1428,123709823779005),(1429,12685041810),(1430,9335151511563212128460),(1431,1914091971287842864),(1432,13097485548602093813766),(1433,1013430876397346961),(1434,123708816728209),(1435,123709823778973),(1437,129207784546474),(1438,34155069322960886986653713),(1439,73450914551754191149842636),(1441,132506722107553),(1442,7674777865008324853814),(1443,26599578134303431016529945),(1444,101716369547318),(1445,123709555343545),(1446,10551947455322220896270),(1447,123709823844509),(1448,1139531666299707580),(1449,1040448076048335047),(1450,702614870398582801),(1451,12618009843415447429145),(1452,76473450479738995181469900),(1453,75264487744115471537578184),(1454,968388282986668167),(1455,1139531116342476954),(1456,1139547611231772903),(1457,1085481323207401670),(1458,127008761233555),(1459,972895730300936330),(1460,571996609764109550677930729494),(1461,708168201471936029885886365727),(1462,9335174027361318961352),(1463,120960976576587),(1464,1139543212648267957),(1465,990912328437547147),(1466,968389378673074311),(1467,76473708765677925569274061),(1468,1062978719844114637),(1469,139104060407965),(1470,8265082710607321956496),(1471,98416425255046),(1472,986403230916870298),(1473,931039717331005828323848421448),(1474,139103053611165),(1475,133605831098514),(1476,70427898814747242860322966),(1477,9335169527061367455961),(1478,8929206035155875692742),(1479,8929264583050610270409),(1480,1085494518957547718),(1481,1094498968963571890),(1482,132506990485703),(1483,132506990485680),(1484,132506722107537),(1485,132505110978665),(1486,76171477315286115515269330),(1487,1094504467595583690),(1488,1094498968963571858),(1489,1139544311555875029),(1490,1139544311555596466),(1491,127008761233542),(1492,8296332496021207130562548075782162),(1493,1139547611097038878),(1494,846853145309220565352855535686),(1495,29319845686869884500394006),(1496,1085484072456257681),(1497,1058466873409249419),(1498,8265082711157211136016),(1499,1094503917638443079),(1500,129207784521866),(1501,851274898848587915),(1502,827043686533867342118183862342),(1503,1139543212648243401),(1504,1040450824827379878),(1505,8929215044004330766538),(1506,986406529988247702),(1508,1040455773166624934),(1509,12684976266),(1510,8966104026352293486731),(1511,127008761258150),(1512,133605831139541),(1513,1085491220020101280),(1514,941344690761965702),(1515,1085491220020125856),(1516,8929206035155875668169),(1517,986402131404865678),(1518,1040449725651321031),(1519,9335137998014946812064),(1520,76473561110659443088392348),(1521,1090003616613032137),(1522,9187573052624995147992),(1523,132506990739601),(1524,9335137998015349522633),(1525,1085496717980852429),(1526,1121528814004502732),(1527,11544125595),(1528,1058470171004977307),(1529,648580472641036335),(1530,136903761952921),(1531,8892389116998885998797),(1532,8855446083207178027152),(1533,9335110968169972957372),(1534,977399330801049742),(1535,136904768684185),(1536,1044962121573064870),(1537,29319698144468883111927833),(1538,1139539913106366621),(1539,136904768684201),(1540,9335137998015416770772),(1541,128107534688406),(1542,8486479672687237652682),(1543,127008760782983),(1544,9335174031210750632136),(1545,1040450275608436886),(1547,1139544862318100653),(1548,1103511116020621519),(1549,10551785325185745502233),(1550,130306826453197),(1551,16616688732437931827063051094646210566),(1552,53199119357155448965939336),(1553,1089992620221554834),(1554,1058466323519676623),(1555,1035951066040360999),(1556,1058462474557808840),(1557,626464157735231702525732356240),(1558,9335146996416699236506),(1559,9335174029561080512725),(1560,134704336044232),(1561,1139531116543705242),(1562,1121528813870399654),(1563,1139544861915447469),(1564,990912328639078547),(1565,8302030247448095752349),(1566,1049465171377447046),(1567,1589832798117167152),(1568,34156139337732942207516704),(1569,986399382491603098),(1570,936862535503929483),(1571,1058470171206344843),(1572,1035947225669755014),(1573,11275657359),(1574,13624508587),(1575,1085491218744606873),(1576,8265136760399987286172),(1577,10551929453568162258958),(1578,1058458625998422187),(1579,1785886),(1580,113259361722383),(1581,13577312602188029493265),(1582,1657452767856173164),(1583,12617969311018801094687),(1584,62871706577752443885592712),(1585,1058469622188712090),(1586,113260167282715),(1587,131951865233435),(1588,12987070831177165439005),(1589,132503232192542),(1590,1121524962492252266),(1591,12322934001327489499150),(1592,1121530461661241528),(1593,8929034874177625145458),(1594,98967590600762),(1595,98967590600734),(1596,69823804974949734867583110),(1597,1094503917571063974),(1598,1094503917638443174),(1599,1860043827621675046),(1600,995415378779332754),(1601,65289410570967669760229511),(1602,1085495068646342832),(1603,1139543212648366256),(1604,896308694488260742),(1605,76170628652458287555674268),(1606,1139547611231781052),(1607,435806883542358030672054009992),(1608,9335151511563211866284),(1609,797223455439298614),(1610,1139540462124204220),(1611,12987016787981905813536),(1612,123709890822174),(1613,1094498969366208720),(1614,13577348635934797389872),(1615,65289410570967669760229521),(1616,7969898747490334834833),(1617,103365435777184),(1618,139104395796653),(1619,1094498967956816050),(1620,1916958),(1621,1121528814205984944),(1622,22655773357491886298596674340346466100562147549324),(1623,111610900471954),(1624,136905372663977),(1625,1085491220020134100),(1626,1139544861244457148),(1627,1139544862318485692),(1628,136905573990581),(1629,139104932790453),(1631,136905574121641),(1632,1117024664621359272),(1633,1094503917571219657),(1637,65894353330339971014918343),(1639,1044962122311016615),(1641,9150666051479267770541),(1644,1508732266602610702),(1645,12081062027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43428d81530f15 0x11443d4451b86e2 0x2ebc0de81b90f16 0x146e1ea83710a36) (w 0x1ea441b81b91881 0x32545c285950b92 0x233c14b83b10a36 0xc04182826907aa)) (q (w 0xc243e3820b104a 0xa5e1d1882f09b2 0x325c1ef8adf106d 0x1904412451b8a3e) (w 0x20b44c183d68a47 0x2c922b0c8250a46 0x11bc23b899d01e2 0x20a419b890307a2))) (q (q (w 0x147428d847b130a 0xeac1d1882f09b2 0x4543c5451b852e 0xd9c1b5882b02a6) (w 0x29c41483d1066e 0x6ac0d6810d0122 0x158428d8717121e 0xc243e38809060a)) (q (w 0xce4532451b852e 0x146c1d883d68ac3 0x32b21d8c7c7104a 0xc8c0238451093a) (w 0x13f440943d7820a 0x414649819907ae 0x6e43b6878b0f52 0xa5c1d881bf037a)))) (q (q (q (w 0xc0418283a3105e 0x1f1c10583ab104a 0x27433442978612 0x19542ff84a48747) (w 0x20941808635107a 0x263a105c2970416 0x18241934297814e 0x27141d786550757)) (q (w 0xebc51843b183f2 0xdb44678c950caa 0x2fd4169845087af 0x165e24a8a268a37) (w 0x23a219ac2550669 0x17f4584459b80c6 0x172e008875c8b93 0x1162303c5d90d79))) (q (q (w 0xdb45ec44598926 0x19e61b687a68cef 0x1ffa34bc4811805 0x1c05846a38642) (w 0x2409740af815e 0x142c22c40b1825a 0x4be0ea80b0825b 0x116645281b90f7d)) (q (w 0x1af654d86110bcd 0x285a3aec02f16e9 0x2f6a3d3c8e50a66 0xf7c3c147ff8716) (w 0xcb42a5480f90ee 0x21dc19688b49027 0x263e39183c091d3 0x26ae2a98bcf0afd))))) (q (q (q (q (w 0x26ee45a855b118d 0x284e2c78c4d0b19 0x189a04ac0950175 0xf8443440bb8566) (w 0x2cec2dc42b38eee 0x156c4614a178b1e 0x31e42ab4a279162 0x1c1c7865c9463)) (q (w 0x29c622484729477 0x2a562d7860d182d 0x316a584c5071465 0x440f54b1b8ab6) (w 0x792592c00b001e 0xf844394b398022 0xdbc15d4b418efe 0x156c30c42bb8af6))) (q (q (w 0x2f1e2148ad296eb 0x2f660ad81590cd1 0x11cc23c83671455 0x180c22686289807) (w 0xdbc1b6862c982b 0x313613887669883 0x1f3263cc97511d9 0xcb406e4c93865a)) (q (w 0x32b61c58aea81bb 0xb34242811911f9 0x32f61688b2491fb 0x288265fc627197e) (w 0x1952662c06b00de 0x2c3854a85950a 0x79a385c011001e 0x1fba663c0110016)))) (q (q (q (w 0x80c4144cc98016 0x192c2e74ccd90da 0xf5c2e94cd18c4e 0x9ec2b88cd58c5a) (w 0x16b464a85d099af 0xc9a66ec603064e 0x194c32a85ad182a 0x335666a856f19ba)) (q (w 0x337632985c70c4d 0x152266fc8d904c9 0x5743d848d991b2 0x248e0d6892319c3) (w 0x1c2a66eccdd19a9 0x31cc0f389f30c6e 0x2c94008800f0016 0x335c66e85f70c0a))) (q (q (w 0x31d266accd504ea 0x172c4c48c730c76 0xbc417a8011164a 0x17dc3134cd799aa) (w 0x338e201832699bb 0x3342670c17119c1 0x335466b827b0ae2 0x3356282852899a3)) (q (w 0x31d266bc6410fed 0x16bc385c70b0c7e 0x334416b82d10b42 0x18dc4f98c6c99cb) (w 0x7a40f3898918e6 0x334416882d7164a 0x334416b82d10016 0x334416882d7001e)))))) (q (q (q (q (q (w 0x334416b82d10022 0x173c3108c1698db 0x31b417a827519a2 0x18dc426462199ca) (w 0x44c3c84c178c76 0x80c5204c6d8246 0x4400587f89483 0x17c0464cd1801e)) (q (w 0x20aa672c1a3033a 0x31b6636878b022a 0x339e0dd81bd0eed 0x1b82674c00f0025) (w 0x1b8600780110016 0x26ba639c01118e5 0x44c04b8ceb8406 0x1e343b7884b0f92))) (q (q (w 0x20ec10188b299db 0x2f162148bc499df 0x33c61b483731191 0x33ce1b2836d1191) (w 0x3bc0f4838d1295 0x2f1c46485e90a9e 0xc9c590845314c2 0x29ec5e28a2119e2)) (q (w 0x23c267ac42909a2 0xb0a67bcc97014e 0x57460d4cf98246 0x33f65bf847299f7) (w 0xb12337c66f0a91 0x16e267fc0db0512 0x4a40f343b7876e 0x15b46034d01824e)))) (q (q (q (w 0x341605388689a07 0x182a683c0a7135d 0x21c2874d09889e 0x1d1a287c19d0332) (w 0x13fc32a46bf8d7e 0x342e2838a968e8f 0xf02686c44f0965 0x9540674d0f865a)) (q (w 0xe2c4324d1184b6 0x345627186dc9a27 0x34521ecc48b07b1 0xb24335448b89ce) (w 0x80c2a444e78596 0x345e1c58b069a2b 0x2b7268ccc0f1461 0xe341e74d1b8716))) (q (q (w 0x5b432d4d1d8152 0x2b961c58ae49a3f 0x1642690c4ab0c51 0x34962d18d238702) (w 0x168c693c3850b21 0x34ae1fd852c9a53 0x14b429485030801 0x34b659a8a970a07)) (q (w 0x10c203ac0750171 0x24ea05cc5ed1536 0x1ebc697c4f503a6 0x325a698c15702ba) (w 0x1a8a699c68d0e1a 0xc942c14d3587da 0x5c469888788b07 0x32e62fd8cb89a63))))) (q (q (q (q (w 0x196a69bc4010a59 0xfb454b4d39823e 0xbe417d86929a77 0x34fe2b48c869a7b) (w 0x195c2d0863f1101 0x350e54b85289a83 0x205e2ad881710fd 0x18fc44085a71a85)) (q (w 0x14e02981849a87 0x61634682e50355 0x1a4a6a2c3af152d 0x149269ecd3d053a) (w 0xf5c2954d4782fa 0x7f415f4d498a52 0x35362b78c849a97 0x14a429584a30801))) (q (q (w 0x35462fb86549a9f 0x2fe64688bf9079d 0x1a4a6a9c63b1109 0x16a46464d5585ea) (w 0x18fc31d8881110a 0x26dc1d983269aaf 0x29840d04d598ba2 0x2e1c5ed84310896)) (q (w 0x344f5806b00c2 0x356e29989fb1772 0x357616581ff057d 0xaf613382bd0361) (w 0x222268fc1691a3d 0x34e26afc8430c6a 0x13c42504d398236 0x358e0fd85489ac3)))) (q (q (q (w 0x14ac29685070941 0xc9c2fe8aba9acb 0x1f3a55dc1fd179e 0xbc46aa4d67834e) (w 0x35a669c87ce9aab 0x338a6b5c5bf1105 0x16842e88b970b92 0x9b413588830ee6)) (q (w 0x2743e7426b84d2 0x220c2d089b299c7 0x338c4ea821304de 0x98400d826904d6) (w 0x1fc443e885904ce 0x321a4d9c2030a86 0x15642ad888304f6 0x7ec0118b309adb))) (q (q (w 0x201a598c5490a96 0x220c6aa86930b42 0x17d26b6c55b1ada 0x121c36b87438e86) (w 0x152430c861d03f6 0x220c13a8c868daf 0x35b62ac855b1ada 0x35be4708a230dad)) (q (w 0x26ce10189b30585 0x1b0447d874b0dad 0x35bc35889b30d8e 0x221444088870c8a) (w 0x1f3a6b7c2850406 0x338c13589d50146 0x21f442c826704c2 0x35c644382cb0fe2))))))) (q (q (q (q (q (q (w 0x7c6b9c1b10f9d 0x199c6718d729aeb 0x152c0fd871d1aea 0x1ad451186710a92) (w 0x1fc442c8d710d62 0xae417282890406 0x22146b682e31ade 0x18ec32088791102)) (q (w 0x20446af887b0c7e 0x35be41588871086 0x99c00f8ab90f9d 0x35c63f8885905d2) (w 0x2cc46b9c11b0f9d 0x20ac10187f110b2 0x3943334d779022 0x8cc1738d771aea))) (q (q (w 0x1c7c36d841d1ae2 0x7ec24382a10e3a 0x152c30c861d0dae 0x19c4366874b0a92) (w 0x1b0c36086b311f6 0x216415f86c70d92 0x190443d86450fe2 0x35b4408882b0406)) (q (w 0x18fc440863b110a 0x35bc6af88871086 0xb146b382e881cb 0x152439486cb0ce6) (w 0x9ac273871f03f6 0x1fc443e826704c2 0xa8610188851102 0x1c740b6867f0249)))) (q (q (q (w 0x33fc01181fb1662 0xba416285490a96 0x1ac4366894d1446 0x1fc442c82a10d5e) (w 0xb12092c2cd0406 0x152439486cb1ad2 0x139c331871f03f6 0xb2c09282330462)) (q (w 0x35b46b780e50592 0x1fc443e88590406 0x221c6af88111056 0x190443c863f1102) (w 0x396421863b110a 0x9bc4d185671105 0x2752092c8110426 0x21641618ce30036))) (q (q (w 0x342150c7f110fa 0xdac1b2877303aa 0x158c3c888e504e2 0x1d2c30c89d90ab2) (w 0x19ac39682a10d82 0x244134826b024a 0x1fc443e826704c2 0xa1443f85331022)) (q (w 0x42a092c3511056 0xb540a981510396 0x43447289a306d6 0x276416185590f22) (w 0x1ac4470894d0c32 0xa0c5d2882b024a 0x14cc55283271986 0xce4432412590fe))))) (q (q (q (q (w 0x204400a80a5174e 0x2846898bb8802b 0x9ac00a89d500a2 0x21f442c826704c2) (w 0x204441588430fe2 0x2a941418a9b064e 0x356a00ac5331abe 0x1ebc43282f70716)) (q (w 0x6ac0d881b9014e 0xae400a86b50ce2 0x17bc21781250596 0xb8c2f385ed1536) (w 0x2044415828305ca 0x1f3c299887b1abe 0x221431f888110fe 0x210c32088790c76))) (q (q (w 0x2f6c0358bb8802b 0x29c432838b13f6 0x28629988110122 0xafc69c82c90cc5) (w 0x1bd448786cb0362 0x220c432826f18de 0x27ec4f9837b0716 0x9ac117823305ce)) (q (w 0x21f442c826504ce 0x190443c887b0fe2 0x221431f88810a66 0x1cc12340a58c76) (w 0x9ac32b819f0b2a 0x198c17b84ff0396 0x55c0ae8d1f0f5e 0x1fc443e885905d2)))) (q (q (q (w 0x47c636811b183e 0x357415f82c50592 0x1ac435686cd129a 0x216400a80a50d5e) (w 0x204441587f110fa 0x1f3c05088871abe 0x18ec44280e510fe 0x18fc440864110f2)) (q (w 0x14cc5528abb1086 0x21e444280e510fe 0x18fc320863b1102 0x32fa00acd5f1086) (w 0x260c32a40738ada 0x35546ab869281cb 0x2192092c2d105ae 0x1cdc5588327184a))) (q (q (w 0x304446a85950b4e 0x33742ac83730a92 0x21fc10181250d3e 0x22144eb8b610a5e) (w 0x190431d888110f2 0x5431088830c7e 0x357c408882b1086 0x8c4130401590f6)) (q (w 0x35b46b142318482 0x1952123c5d70b02 0x260c19382618bfa 0x1cdc6a08d6a84d7) (w 0x8c43d786ad09fe 0xbac120824505da 0x1d2c14f86d68463 0xafc36386c111f6)))))) (q (q (q (q (q (w 0x35cc00d86668483 0x1b2c13382c519c6 0x1c7c123872912fe 0xb2416584e703da) (w 0x80c6b682310482 0x20ac3f8887d10b2 0x6e44288810c8a 0x301418882791a79)) (q (w 0x1ebc15f84ff058e 0x6fc0dc894d0ee6 0x29417086b10366 0x220416e82eb10f6) (w 0x221432088790c7e 0x2f3c13540a58c76 0x1f3c05080a503fa 0x6c43f8533154a))) (q (q (w 0x21ec6af88111056 0x5416f82dd05d6 0x190443c863f1102 0x6e421863b110a) (w 0x1a7c66e83731305 0x6c44381251aa2 0x190431d8879110a 0x357c421801505d6)) (q (w 0x6e2d085d0802b 0x28e2052cc6d0f9d 0x7b62d0801b1616 0x9ec6aa88070d25) (w 0x7b62d081ed04ea 0x3562118c1db162d 0x35145c54241889a 0x916279852b0a52)))) (q (q (q (w 0x3482123c3f90ba5 0x10bc149426b85b2 0x245c13142858bca 0x25c1388cfb053f) (w 0x74c3b987910f5e 0x205a150c1db03b2 0x221430d861d0bde 0x26cc050887e8573)) (q (w 0x25fc48786cb057a 0x14a423d82b90eaa 0x20ac14182e30542 0x190443c84f31022) (w 0x18ec44281ed1106 0x34c4443863f1102 0x2864218d5f002a 0x1dcc3c880970351))) (q (q (w 0x6a60d981db03b2 0x3cc53482f10525 0x21e430d82b90bde 0x22140f688830c82) (w 0x210c31f88810c76 0x2a920f6cd5f002a 0x31b443f8a970a66 0x1d5436582c11412)) (q (w 0x24ec294847b03da 0x204441580a10352 0x18ec442863f1102 0x221c320887909e6) (w 0x210c6af80151a62 0x2414489896a8143 0x294c2958b0b1622 0x22040ec8d430a52))))) (q (q (q (q (w 0x13cc31d88850c7e 0x1f3a0d4c64110f2 0x20ac44382cd0142 0x357c00a81a90f22) (w 0x169c25040a19086 0x28409286d50d3e 0x220443c888509e6 0x5431f86410c76)) (q (w 0x2f6a00ac8431abe 0x2862c989eb00d6 0x49612482550b21 0x17442e985b117d9) (w 0x7b62018bb08353 0xaac32942a18352 0x1c245b642b9855e 0x33741b9875e857b))) (q (q (w 0xdcc5c242df8d3e 0xb8634f8cdd1aa2 0x174a174c409140d 0x2cca176c5670812) (w 0x15cc193440389ea 0x19ce2508528883b 0x225233fc1d71a9d 0x1f0c14746938c5e)) (q (w 0x198434481728d5f 0x1a2648b826682e7 0xc5c23246b1835e 0x37c35743178626) (w 0x12e453946af83c2 0x1a4e31986928d6b 0x317a361c32d13c9 0x178c0b146cd92e6)))) (q (q (q (w 0xddc02645e18bc2 0x1dc41ee877c8bc7 0x18e446246d79416 0x29e2349c6931132) (w 0x28c0b546db82be 0x1cb6318883c82d7 0x189c22683730961 0x9f42e9475f8c52)) (q (w 0x157e2af87c68ee3 0x116c63681190f0d 0x1e4605381ae8ee7 0x18a23d7c00f198d) (w 0x348a3e1c60505a6 0x138453b47cf8b4e 0x31fc38647f1940a 0x205e14d86ae9023))) (q (q (w 0x6a36dc4e10db5 0x2cbc348482b87aa 0x3a422b810a90cb 0xf743898c9688af) (w 0x13a427286de8e27 0x21f666f854a90f7 0x21fe1018cd91a1d 0x185a441c6351131)) (q (w 0x18b229ec5410a7a 0x48c41645418aca 0x12f435a487990f2 0x67a25ec6950a3a) (w 0x1140644695810a 0x2c0088ce88d6b 0x1c004817e910f 0x230431a884e922f)))))))) (q (q (q (q (q (q (q (w 0x281631d88729367 0x66a503c2fb0d29 0x67227cc4f9020e 0x220a504c10505f2) (w 0xd40a948838c82 0x1b1636282c49417 0x20da53bc0450295 0x14bc2a64a79992e)) (q (w 0x26344b980dc9577 0x204e101881281bb 0x2c5e22684550299 0x3c00580110df5) (w 0x173c12c85b69663 0x2cce1948ba68b6f 0x1eba5d2c5fb0c4d 0x2fb61128bb18492))) (q (q (w 0x22e260fc1b90f55 0x31fe60b88510c7e 0x1eb2663c2f51529 0x6e44914cd98372) (w 0x219c3e887b1014e 0x18fc4374ce3908a 0xbc4592486f9082 0x25445a64ce985ea)) (q (w 0xbc438544e189c2 0x18fc45d4b4d85ea 0x6fc3b24cff90a6 0xbc46484d138372) (w 0x83c4d54d1f83f2 0x313662687da9a43 0x213205cc5cb0171 0x18c442a4d238c6a)))) (q (q (q (w 0x11643f04d318c7e 0x209431f883488b3 0x1f6431887e09a73 0x344c5aa87669a7b) (w 0x210405387c896ab 0x2fce5f9884e9a27 0x25526a0c63b0fb9 0x6e454e48839106)) (q (w 0x31d431a86ba92ab 0x18ec31a88c49a87 0x21543178850918b 0x6dc3d94d45918a) (w 0x1dbc0ae87649a9f 0x1fc2633cc6704e2 0x190442847f18372 0x18ec44a46398c72))) (q (q (w 0x1e326aac639108a 0x20b26abc7930c82 0x120425e45238a46 0x2c9405c44bd822a) (w 0x2c3fb40b98022 0x1e126acc011001e 0x1e8a3c2c1bd0372 0x1e163c287870386)) (q (w 0x214a6adc5a10fc5 0x93c5cf4d5d891a 0x25c3b74d5f93f6 0x35766ae878c9ac7) (w 0x1e1a000c001083d 0x1d8a0e3c1bf038e 0x71e0e38767037a 0x359e433809b0ee9))))) (q (q (q (q (w 0x1dd46b3827104c9 0x9cc1884d679126 0xbbc6394d69839e 0x348e6988d229ad7) (w 0x35626b6c38b1771 0x26226b7c2f305de 0xbc46748d718b96 0x35ce2fb8d51150a)) (q (w 0x1a7c57a85750961 0x18fc4274d7599ba 0xcb44cf4d77916e 0x331e0fc8cc6933f) (w 0x267a6bcc5a11425 0x348c45e499f814e 0x18fc4564d7b9a62 0xc3c0d14d7d9096))) (q (q (w 0xc3e179807f04ba 0x6826b4c2f31ad1 0xc3c03582f300fe 0x1dd40b8876e8343) (w 0xc3e0d781ab012e 0x2eea25ac3250969 0x18d44634bbb85e6 0xd0c23b4d7f90a6)) (q (w 0x3c0058b389b03 0x30de17a8c369673 0x360e420864110cd 0x30da6c2c343120d) (w 0x183617a85a90c1a 0x183a6c3c379064d 0x672538c9f914e2 0x11ac52b4d89839e)))) (q (q (q (w 0x9541404a57806e 0x72c5dd83109b17 0x1eac0af88449b1b 0x27be2ad89ee82bf) (w 0x1ec2410c2711041 0x210a549ca9d1526 0x79c2c94d8f9aa6 0x24b649682629b23)) (q (w 0x1b5a6c9cc411929 0x210a6cac3d507a2 0xeda6cbc78d0902 0xad422b43b784b6) (w 0x348e3228d2288af 0x1832663c621198d 0x14044d2460d83f2 0x26960fc8a948a03))) (q (q (w 0x34b254ac3231a99 0x319c6264d2d8392 0x7860f089d498cf 0x1402099c53d0265) (w 0x9dc15045018bfa 0x14f60dc86da8543 0x1eba270c1b909c1 0x24ac1d5424f849e)) (q (w 0x224a1d5c9830caa 0x223c3ba889713de 0x1ebe64987d68db7 0x2102495c4850ec5) (w 0x27a24eac84b065a 0x306448c4c938652 0x29a44fc860f0a4a 0x18ec3b749f989e6)))))) (q (q (q (q (q (w 0x1e326ccc77f1a9b 0x36763ce8d9b8c76 0x367e3cc863f0f19 0x36863b786410ee9) (w 0x1e4a3a2c7451085 0x368e3e887750376 0x1e1a6d2c1bb0ec9 0x6d43df4a9f953e)) (q (w 0x6d43dc4da78fc2 0x6d454e4da98fb6 0x36b654b852c9b57 0x36926d7c2ef0621) (w 0x2f4a6d2ca9f036a 0x343a6d8c5290946 0x2e2c2944db387aa 0x15444254db589e6))) (q (q (w 0x36e61f08d0e9b6f 0x1e6218bc31710b1 0x14aa6ddc881090a 0x238c4764dbd89e6) (w 0x11fc42348e3993a 0x2c1c3744dbf9086 0x2c7e23f8b1e9b83 0x2d543bb8d4f0fa5)) (q (w 0x14b45ea81549a9f 0x229423f888897ab 0x36a66d4879a9b87 0x14b26e2c1b50f65) (w 0x371e24a851319e6 0x10a45628a3315d1 0x372e21484cc9b93 0x37363ce81b50f75)))) (q (q (q (w 0x195a6e7c15d1331 0x19044474dd18a0a 0x172c2f34dd39096 0x2c6a6eacc37164a) (w 0x225c449886704e2 0x1a444dc86411b42 0x7043b349239246 0x1e8e6d28a9f0f46)) (q (w 0x31ca54fcd410f91 0x212a58dcc750c76 0x22826a0c8b10c76 0x213a6d2c8470c76) (w 0x214a6ebc8bf0c76 0x376e4618dd98c76 0x376c23f8d531b7d 0x36fc4294d539b4a))) (q (q (w 0x33fc31f8dba9bbb 0x18fc44e4dbb8e8a 0x3b40f34ddf908e 0x378e13c83109bc3) (w 0x120a50bc1e7142d 0x135c269841909b2 0xcc605483308907 0x1fb2502ca051081)) (q (w 0x7240a54cd799ae 0x162432b4de58202 0x37a6022800e9bcf 0x6626f5c4230bd1) (w 0x18ec4204ded8392 0x37c627f84d09bdf 0x276e0a789db0295 0x37ce42786411125))))) (q (q (q (q (w 0x31123dec4ff0f79 0x1e941934c4580de 0x27cc12589a48f4b 0x27cc35e49a59af2) (w 0x7ac0f381f303d2 0xc841d488f29beb 0x35e21d4cb23079a 0xa92591c9f30496)) (q (w 0x278c1e642a58552 0x23a431a89d48553 0x1b4032865c91d3 0x3cc07a85ec93ab) (w 0x37e631a88769bef 0x37ee2448d13014e 0x299268ec3fd1a39 0x14da6fec38b1702))) (q (q (w 0xe2c4f48bb9068e 0x61c5344dff800e 0x37ae2fe8dea830f 0x286a700c06907a1) (w 0x286e1f6817d0846 0x134a701c3870999 0x2f22702c38d1546 0xd0c3ac8b6703d6)) (q (w 0x380e70183948eb3 0x381e1ca83910999 0x5f2704c37f1465 0x1d3c5eb4e0b8842) (w 0x2963b980a49c1b 0xfe41f6850102f9 0x257c1c787588a03 0x10a456247739206)))) (q (q (q (w 0x383e24787891466 0x5860b081650cb5 0x285a0b2c4850f1d 0x232250bc1eb03e2) (w 0xd942374e1197ba 0x3ae07581089c27 0x42a084c3b70b21 0x42e0a68153055a)) (q (w 0xab6019802f08ed 0x1f4a1dbc0990f05 0x71e0e3879519ce 0x1da237fc5fb0dfd) (w 0xecc4794769875a 0x4943b44ce7875a 0x10b41494e15874e 0xb2c10082c29c2f))) (q (q (w 0x386607789308403 0x386e0de811319ed 0x17942f382d11c2d 0x74c6b24e178c52) (w 0x219c1ee88929c3b 0x3886203852c9c3f 0x173248fc33f123d 0x3bc2f64e23875a)) (q (w 0x6aa712c473170e 0x49c0a64e2792d2 0x2e8c2884e298202 0x38ae37685330766) (w 0x1f6a628c32118a1 0x1442716c7cd07ba 0x14145748ce7088e 0x2f7c18485309c5f))))))) (q (q (q (q (q (q (w 0x38c62d086ed1c5e 0x1bb47188c511c5d 0x20645e74e2f8b42 0x248a40cc533067a) (w 0x29c3d88775036e 0x76c710492390ce 0x1f44491888e9c43 0x141440c8e210c82)) (q (w 0x220c4908e2f016e 0x1b6c48a8d669247 0x338c0dc89508db7 0x1ec444983dd0fa2) (w 0x248c32088671116 0x248405b84d91c5e 0x29d419349159106 0x11f2491c5a11006))) (q (q (w 0x223c05383dd131e 0x225c44588930fa2 0xca4297864110ce 0x248c05b846f1c4a) (w 0xbdc19388190a12 0x220c48a850d0a16 0x1cdc558498f9242 0x152432988d50b2a)) (q (w 0x1142671c52f0bba 0x200a6b3c2931262 0x338c6b385e70c92 0x1e4c36d81cb008e) (w 0x223c70d82030ab6 0x222c44987d1105a 0x10b43208867112e 0x248c1938819131e)))) (q (q (q (w 0x1424286850b05ee 0x248405b84d9122a 0x325447946db9106 0xc9c223846e9007) (w 0x14d41d9856b0a9e 0x2c946748c37191a 0x18945368e1705a2 0x220c36d85f70d3e)) (q (w 0x245624a85048db7 0x263e6288e2b19cd 0x167a671cab70a1a 0x38ac288888f0732) (w 0x16043fa888d0c8a 0x1c3c47087111372 0x136443383dd0a32 0x1c9456a459f9116))) (q (q (w 0x330c447855b11da 0x23842cf82f7170a 0x224c1ee85190e1e 0x2454445892119c6) (w 0x13643208867112e 0x1b6c226847b1106 0xcbc0b081828b3f 0x1b9433d8bbd01f6)) (q (w 0x90c29f872f0e62 0x26e42ac8ab10e26 0x1c4466e868b131a 0x84c16b87170e1a) (w 0x224c6ac83dd192e 0x70c3108c3705e2 0x222c3c987b1111e 0x216c44687f510ce))))) (q (q (q (q (w 0x2f841cc82eb0c82 0x191426c8e2b0a22 0x220c2fb8497089a 0x160436d859f093e) (w 0x167c24d8b851242 0x1db20b0c8830db6 0x290a197c7790406 0xf7c57e459f9226)) (q (w 0x9dc13e8c748db7 0x9f60df86da84ef 0x2ba236dc52f1771 0x20da392c447089a) (w 0x316a3fac8af0406 0x213c5f9855b13da 0x1dbc04d88531c5e 0x220c05b81611082))) (q (q (w 0x29ac61b8cbc911b 0x22342fb89d70d3e 0x2dc40c884b0406 0x141448a89211c42) (w 0x58441288830a12 0x1e340de87c8911b 0x1f2468984e09227 0x2dc4c7884f07ba)) (q (w 0x210442287250a22 0x38ac3d58c51108e 0x223449081611106 0x1446661881889c3) (w 0x33dc64b810d137d 0x4ec0cc472587ba 0x32449380651033 0x1adc134831101a6)))) (q (q (q (w 0x11c71487ed00f2 0x247c39281bf0ede 0x386c3c681cb093a 0x80c2ad87c91a26) (w 0x213c1ee85111096 0x210426c8923016e 0x211c4298921104a 0x2e14285850d111a)) (q (w 0x220c27082f702c2 0x59c07d818289c3 0x1cbc398865b0cf6 0x1524121853f040a) (w 0x33742ac8713040e 0x235403b821305ae 0xbac67481c30d16 0x1e341cc87170e1a))) (q (q (w 0x127c248851917c2 0x1eac521847b089a 0x1fac32284d918a2 0x17dc41f8849108a) (w 0x213c1ee884b0a5e 0x375203bc8470c42 0xbdc53582e105a2 0x275c5b08077170a)) (q (w 0x24842c084e10bee 0x5844208825111a 0x25a43c840779106 0x59e297881082c3) (w 0xb7a0c1c5a11005 0x2c946b842058442 0x13862b885cc85d7 0x144655f8b09171d)))))) (q (q (q (q (q (w 0x1f7233dc90f0355 0x26c05b47259b9a 0x1b542d683268e5f 0x200e57387288e63) (w 0x29663680a50f8d 0x209238cc71908bd 0x80c362481199da 0x6a613a81a8911b)) (q (w 0x1cc62fb89430e61 0x24562d281250ba1 0x2b3a491c96f08c9 0x6ba2e2c3ff0b8a) (w 0x25c0d749698132 0x144627a8510931f 0xf424dfc0a7016d 0x15bc61849ed8152))) (q (q (w 0xf02535c62d0c52 0xe942064ad5814e 0x2bf64cb8c6e95cf 0x15ea584cb850345) (w 0x5740d64c0b9816 0x25c14f81ae9863 0x1e441ee8a4c853f 0x110406b897898db)) (q (w 0x11062158aa081af 0x36c01080590cd1 0x1e440d6826504c6 0x86053868d0d5a) (w 0x16658c8255151d 0x13fc26884f90865 0x63c5018c7284ab 0x31ca27cc2f305de)))) (q (q (q (w 0x4140648d6904f2 0x3552356c1390276 0xb3c639497982ee 0x9cc13c81551407) (w 0x32c06481a3119e 0x238c4584a8f8d5a 0x182c5c585950aaa 0xa5415b85ef089e)) (q (w 0x554461847b1046 0x22fc63982cf0a36 0x13e4134827f04f2 0x6240c88087010a) (w 0xb5450141918f76 0x2140c883111047 0xa401b84f9151e 0x25e4374802f006a))) (q (q (w 0x1eec3bf879d01da 0xc4417b8d448323 0x2144bcc82309f3 0xadc07782949407) (w 0x11346aa84ff0c16 0xbbc28d84511b12 0x9e40618c73020a 0x21404388231406)) (q (w 0x9e435a451b8f76 0x66417982ef18e6 0x146e3dd851b0d5a 0x9e4639810507cd) (w 0x35a21f3c979017a 0xf9c04282f31032 0x1dfc3dd81910a36 0x6f40df81b90f3a))))) (q (q (q (q (w 0x35121f3c1b30fba 0xc9c4938d5504aa 0x50408080d3075a 0x35a40cf819908aa) (w 0x956139808505e6 0x414639827909f1 0x35aa27cc2551046 0x13e40a58199008a)) (q (w 0x31ca27cc2551046 0x208c08281931bc6 0x30c6d78c728a37 0x13e428d814b008a) (w 0x1dfc3dd82551046 0x6cc3ee81bf0372 0x30c0a5425587ce 0x63e0c781890622))) (q (q (w 0x289c196820311e9 0x21cc2aa847f1162 0xcc018881f110a 0x1d5c37482ad0156) (w 0x51406480d300ca 0x22fc16381410202 0x233c06944f99186 0x2e14349451b829a)) (q (w 0x146c356c04709fa 0x7b406946b58346 0x1ad40a0810709f2 0x2141798d6905b2) (w 0x13e641c81f504e6 0xbbc0c58a7718e5 0x1ab40d146b59046 0x9e463981050296)))) (q (q (q (w 0x208c0c786b50622 0x6e43bf87bb09f2 0x9541f381b3037e 0x6f43ee42558fba) (w 0x1a4a12ac2550f3a 0xf5a1f3c50909ea 0x6cc2818d4505ee 0x14aa27cc2551142)) (q (w 0x22840d984f907ce 0x6ec3ee43e784aa 0x1c943ce83e70efe 0x13e60db87dc87cf) (w 0x1eec120827f0efe 0x313c296852b157e 0xf9c12a88a10366 0x2afc27c87ba8a07))) (q (q (w 0x28e43bf84a30a52 0x6cc62785030816 0x128e1f382551142 0x388227cc5091a91) (w 0x2ddc54b45038952 0x14ac29489190956 0x35144b084a30cfe 0xf9c12a88a10366)) (q (w 0x140c0db877e8947 0x128c28485050f76 0x22841f387dd1a8a 0x50c069425584aa) (w 0xbdc53441438336 0xa5c05b43e7889e 0x21cc1f388a10947 0x1f744fa838b117e))))))))) (q (q (q (q (q (q (q (q (w 0x9544fb837b18fe 0x3514227832308f6 0x22fa1f3cd55088a 0xe144398ab70946) (w 0x9546aa8c7f0716 0x22843ee837b08f6 0x243c0d744a39a8a 0x241459b84a28d27)) (q (w 0xfac47544a387ce 0x21cc0898c6c8d5b 0x1e744508a651072 0x239c51988bf06da) (w 0x207c2d385a1064e 0x11ec12a82f70cae 0x119c63f8d450fba 0x128c6aa8bc3099a))) (q (q (w 0x7dc2bf43e787ce 0x130c26988948947 0x1644117892d02ae 0xdec12a85851172) (w 0xb9c32145858b2a 0x98c0d685870986 0x1cdc4bf890f0042 0x21842c285c10e82)) (q (w 0x861df82551002 0x98e2fa86bf051d 0xefc11785950ec1 0x2d04138829f0b82) (w 0x26e43788e210efe 0x33dc3c888a10d22 0x21cc05384d904aa 0x48c41c429f8fba)))) (q (q (q (w 0xa7c0868477110a 0x198434c429f8fba 0x36c0ad815d0046 0x243c4c681ad15aa) (w 0xa7a011c7170e1a 0xf7401140db94ca 0x190a011c0a7192e 0x2004430815d17b2)) (q (w 0x160425b87dd0c8a 0xcc429b8d6c853f 0xfac06d877f0672 0x147428f847b07aa) (w 0x136412a868d0e1a 0x22144738a1c81b7 0xa7c08881210f3a 0x234404880db035a))) (q (q (w 0x43401188730716 0x136412a880110c2 0x260c25b87dd0c8a 0x6ba011c58109f6) (w 0xe2c06d88d10122 0x9540118cf710e6 0x8e4c187dd09b2 0x11ec23f87731109)) (q (w 0xdb41b38a6481b7 0xa7e13888d28223 0x161638186f10781 0x6c22c3c909077d) (w 0x14c46e845f59246 0x15a43d246438b42 0xc8419283ff17ee 0x107620e8c088cc3))))) (q (q (q (q (w 0x213a34ccbab0fbd 0x252466a46b58516 0x11945b783c28d7f 0x1a3c348896d0de2) (w 0xaf2392cc530246 0xf541df42bd8b42 0x1d862d08c948eaf 0x1dce2c683a5159d)) (q (w 0x27cc70a824b0cad 0x136428f48198b5e 0x234e2408482912b 0x154654483650aa1) (w 0x456242811508c1 0x1742484c0a70361 0x2afc6d8491987fa 0x137c28e4949989e))) (q (q (w 0x624017814c89bf 0x62601f80d301a2 0x79a05dc2ab0175 0xb445d24347868e) (w 0x97e12f82c292c3 0x1a7a4bcc0310421 0xdfc5a94a0397ea 0x29de48583cf07a2)) (q (w 0x1412544c3eb0a3d 0x2a5e33f8a8f8a06 0x324259bc3dd0a41 0x25225a9c1f90c0a) (w 0xd946534949839a 0x14a25bbc8e50a66 0x6bc3e34b8b947a 0x2ea43754ba5821a)))) (q (q (q (w 0x117c18e841b177a 0x18fc4c6897301ba 0xcb4290870d0c82 0x11c0618b088837) (w 0x10162028a3c9613 0xf961f283e90d35 0xf3c1e883671641 0x2eae24a8e0e87d3)) (q (w 0x2ef62668caf09a1 0x2fc01381470095 0xde42aa83d10436 0x15ac19c852d0c5a) (w 0x289c0124027894e 0x22e40fd80db1162 0x1a6c355869d08fe 0xd6c4548861090e))) (q (q (w 0x230c1ee887307c6 0x86463f402587aa 0x13cc6aa404b9aaa 0x92c2c740bf9a8a) (w 0x24e444240db8cae 0x1dca0a3c10d0246 0x16846558537057a 0x13e215ec01b0a62)) (q (w 0x1e721adc2f703a6 0x8ac08683e382a6 0x1eec639895519f6 0xbdc17a82f10c5a) (w 0x121e41c87dd05fe 0xb1c497811304bd 0x15645ff862d0f3a 0x20e43ee85bd0b82)))))) (q (q (q (q (q (w 0x244688425f816e 0xb5c3ce8c73125e 0x3174316469d85b2 0xfac3bf869d0622) (w 0x165441c87dd04be 0x1e7467d87ba8d3b 0xfac3bf81d5039e 0x1654302825f0d3a)) (q (w 0x20e43ee86570caa 0x97c181848684bf 0x47c1d181ac84bf 0x25540ae887b0236) (w 0x31141fa8c948747 0x331c3f1823b19d2 0xe2c2c685370b22 0x351463f85a11aaa))) (q (q (w 0x260c60c89f4890f 0xeaa1fac3f513c6 0xc044d28c7317c6 0x24cc1128621198e) (w 0x31fc6aa8d450036 0x27440aa879c8757 0x136445085ef056a 0x35e44618b2506e2)) (q (w 0xf5c32b8db50ca6 0x188413d83d5192a 0x9541d585a1198e 0x31fc42888c51aaa) (w 0xc1418083091072 0xd408983e28d3b 0x207c0fe820f135e 0x80c35b43e39072)))) (q (q (q (w 0xf8c2aa88b1144e 0xfdc6208873014e 0x20e440f836f06ca 0xec464a43e387aa) (w 0x31cc06383e31306 0x22fc13482550502 0x8c3dd43b187ae 0x183c32a802389fe)) (q (w 0x18b44fc89c71142 0x207c0fb822504f2 0x364c30643e3917e 0xf5c1f183b10b52) (w 0xec618283010612 0xe8c28e80250a3d 0x1cfc48788d5128e 0x218440087410e6e))) (q (q (w 0x158443940259152 0x16fc2e08a2707ba 0x1e740c8818e8747 0x1eec4ec81a3033a) (w 0xe8c39c802511c2 0x182415a832706a2 0x230c05a82550bde 0x362c63986050046)) (q (w 0x195c57b82510b2a 0x20e440f80230caa 0xc14180830904d2 0x6b2012c3b1117e) (w 0x25fc487829f05ce 0x25c1f585c10e82 0x195c13c85950efe 0x36f44508023004a))))) (q (q (q (q (w 0xc0434e88bf0762 0x18fc12a82690612 0x231440f8d55153e 0x21ca012cc7f10a2) (w 0x183c2468c1918da 0x1e7416b81131186 0xabc2d4882318e6 0x2d618886550cae)) (q (w 0x6b20c8c05d011d 0xa7e04b83eb10ca 0xf740d689970041 0x7ba1a8c255014e) (w 0xe2c7028033160e 0xdf21d1ca650432 0xec6372805180a2 0x2c1c34d8ae303de))) (q (q (w 0xe6c1aa843f09a6 0xf04290851f06f6 0x1a34378870d077e 0x29c1ee81ad0d22) (w 0x31cc0ae83a310e6 0xbdc17882f50f76 0x190412a88a910c2 0x207c0118a9f0c7e)) (q (w 0x21444628d5518fe 0x14dc2488d0287c7 0x134c22489e70c1e 0x341c88e071402) (w 0xf9c681456183ee 0x11240bc85370c1e 0x134c2668b071772 0xf9e0fb8c7f1aaa)))) (q (q (q (w 0x97c0868a711109 0x1b2c39b81af18a6 0x1bd44c6847b121e 0xf9c1bd83bf052e) (w 0x20e412a81f70ac2 0x8c1f18af70caa 0x2a7c05383bb1aaa 0x31fc42888c5103e)) (q (w 0x72c633425f87ba 0x1e740d685c103aa 0x2634246890f0e6e 0x2d41df82970dea) (w 0x165412a8839004a 0x29c6aa80230cae 0x2144462881f153e 0xf9e45f83dd18fe))) (q (q (w 0x23840ea89d90f39 0x6b4138868f0efe 0xdec269815706a2 0x2c6c30288c307ce) (w 0x2d431a80a704be 0x95454f8839004a 0x195c2d486550bde 0x207c45f802307c6)) (q (w 0x31fc42888c51aaa 0x38140198dc0816b 0x21cc53282190716 0x207c45f8023016a) (w 0x21444628d5518fe 0x105c0188a80816b 0x1f3c29b8dff0156 0x231411d8bb90dd2))))))) (q (q (q (q (q (q (w 0x97e63f8d5510a2 0x2abc5008cbf1aa5 0x51c4f48a250a9e 0x97c4f380650a6e) (w 0x145c41c8a9f04aa 0x2c1c26680b507aa 0x8c26981571386 0x355463f881f117e)) (q (w 0x5e212fc851118a 0x1a6c0c086e500a2 0xd5421f839b09da 0xefc1e085210a3e) (w 0x1a4434686f10e1a 0x97c43980a7035a 0x21842698b0702ae 0x18d432082551152))) (q (q (w 0x22fc0118a9f0c7e 0x23146aa8c7f103e 0x8e05a83d510a2 0x314c08689271109) (w 0xefc37a890f035e 0xe2c2068873014e 0xf54011837b070a 0x2a7c12a8517016a)) (q (w 0x20e463f881f1aaa 0x1bc43ab852a8047 0x6b43bf869103b6 0xe2c43980a7167a) (w 0x36f2028c25506f6 0x2d61ea8b4103b6 0x76c107821d0191 0x1564194877f0aaa)))) (q (q (q (w 0x842de83c104e2 0x1a444dc86f1016a 0x9541dd80a7035a 0x17d2010c4f3103e) (w 0x1dfc1948885012e 0xfec0a389e9144a 0x165401088730432 0x19402f85370a76)) (q (w 0x2b8c20c817913ce 0x14426984cd160e 0x13cc1ad87bb02ba 0x18d445f80231142) (w 0x231440f8d55153e 0x9441c8c7f10a2 0x14dc3f18ce88043 0x168429889a5192a))) (q (q (w 0x8424383ab057a 0x31fc42888c5004a 0x8e1c580a08043 0x327a012c5870b81) (w 0x278420640518392 0x6c11289328143 0xf744df8024816b 0x27dc47f837b1082)) (q (w 0x16541348d5509fe 0x2d4463f85a1109e 0x18ec6aa84ff153e 0x355427f86570042) (w 0x16840508524804b 0x29a45688c19089e 0x31fc19280251b4a 0x2fea012cd5509fe))))) (q (q (q (q (w 0x13fc32b414789fe 0x6246ce421d9aaa 0x2dc14b81b3037a 0x2a7c6a987151b32) (w 0x254c1bd8da515a6 0x210405089e102ae 0x180c22784d113ee 0x13fc31c84491832)) (q (w 0x168442783251aaa 0x9410e865518fe 0x355427f8c7f028e 0x19144a080210c76) (w 0x2dea012c0210c76 0x6266aa814789fe 0x11ec6a9812902a1 0x8760e68a5282a3))) (q (q (w 0x238c1b985551095 0x5442288037006a 0x9a45848953031e 0xc440ce8c2b0346) (w 0x301431c821d0396 0x213c2ca8d5509fe 0x8431d8c7f0b42 0x376c0c4864b0bde)) (q (w 0xc8c30782b5055e 0x31b44204151804a 0x31405e81130096 0x6f41888825016e) (w 0x2f61c588d08097 0x3014615804b0345 0x35746aa84ff18fe 0xb34356404b9b3a)))) (q (q (q (w 0x12c0e788251b32 0x16844278d5d037a 0x376c2f780210c76 0x183c15a8a9f055e) (w 0x31fc19181890c96 0x12e0a88d9d004a 0x3694062c1d314a5 0x355427f80250096)) (q (w 0x355427f80c48097 0x16241968db6818b 0xd9c6c78bc30d2e 0x124415641518936) (w 0x134c5e188d112a6 0x63e19183210716 0x13fc6028c071635 0x15d40a88c7f1aaa))) (q (q (w 0x18e40c7884107ba 0x181458d80c51b4a 0x355427f8323180a 0x168442780250096) (w 0x8431d8c7f0312 0x274a062ca9f1b3a 0x2c6c2ba80c517ea 0x3014190804b0c0a)) (q (w 0x31fc6aa84ff004a 0x943a38d54804b 0x8431d86451282 0x147c25d83be804b) (w 0x31664388928097 0x52c0a783751455 0x17642ed87fa82a3 0x63e2ad8a408313)))))) (q (q (q (q (q (w 0xf0a0e7c90b1431 0x25c4d74255814e 0x29c66f86c284bf 0x156c06242af8406) (w 0x75406940c58ab2 0x48c4918c52856b 0x134c4ef84d6857b 0x906467824086a3)) (q (w 0x1f5c44d81bd0f2d 0xdd6317879c86ab 0x74433943ab8f42 0x9521f1cabf166a) (w 0x227a1f3c791132e 0x2b9a159c6d70566 0x30c43f0448786de 0x22d22b0c8550f7e))) (q (q (w 0xf022c3c84b0c6a 0x46423145bd87c2 0x27522ecc4810b7f 0xe941e845db800e) (w 0x26bc3e9460587a6 0x1412304c89f1196 0x25746de852b0cf2 0x1064539460d87f2)) (q (w 0xc8c30180e48c73 0x19ce23f851c81cb 0x19e6191842116bd 0x28fa34bc32d0e49) (w 0x17a234ec68f11c2 0x2672356c5fd084a 0x12a429246d793da 0x18fc3bd46e586de)))) (q (q (q (w 0x21bc53b86e98ede 0x24840488097014e 0x243c0d847158a6a 0x26462f81230e0e) (w 0x372c20c86e9002a 0x24144b5840110de 0x11ec69c8c7f02fa 0x13cc49d81570a52)) (q (w 0x31fa392cd7b1242 0x1cfe4908d7b0d5a 0x1c9639f87251951 0x16d419389b70e61) (w 0x1ab454283af066a 0x35ec63f85f70daa 0x6fc65445b59242 0x2cb40f687318dd2))) (q (q (w 0x1b323a0c3af1af6 0x186c1ca874b0832 0xc4437482c71216 0x17bc3258ca9037e) (w 0x33cc00a847f0e82 0x31fc1d78335064e 0x377c69c89210366 0x39a19acd7b19fe)) (q (w 0x2d3417b8d9f05aa 0x377c6bd81b3037a 0xdb41b88ca90d9b 0x35ec32b89fd064e) (w 0x1b340228b4c8e83 0x1fec6cf8d7b1952 0x10643988cff1a72 0x372c2668015095e))))) (q (q (q (q (w 0x17bc3a08321074a 0xcd44fe86570ca2 0x377c4908d7b18fe 0x6cc39285b50e7e) (w 0x1eac31f87b6866b 0x16d60dc8ca8895f 0x16d425784ff0669 0x1c946ef89211af6)) (q (w 0xb5418843358366 0x5040d1465184f2 0x9cc12d8d69056a 0x19542ff86510e16) (w 0x13fc63f82f70cae 0x12bc0d989211af6 0x32a2366c7310b6a 0x1b363668d9f037a))) (q (q (w 0xcd43668dbd1bbd 0xcd60d98d7b1242 0x9a366c5f70bc9 0x754328402787e6) (w 0x1cc64d38e028ca3 0x247a39fc9a71c0d 0xc8467347418642 0x73e19181ce8e8f)) (q (w 0x12f236bc0070dad 0xc8c05044bd837a 0xa7e138829e8143 0x17123abc4971755) (w 0xc9405045c587f2 0x158c63682088143 0x38c162854503ba 0x1cac37c86ab083e)))) (q (q (q (w 0x1b7418f869b0d4e 0x1474274843b10f6 0xb3c00540e386ae 0x1cb441a435785aa) (w 0x186c00e88168ac7 0x1a9e02a8cf91606 0xa6c22180d904c5 0xb3436781350582)) (q (w 0x1b2c34384850232 0x98e4b9874b0e0e 0x1aae453863f1091 0x217c36ec63f107d) (w 0x14d454280728e5b 0x31fc4c485f71ae6 0x36450640739af6 0x4d416085d906b2))) (q (q (w 0x1a1c3658973026e 0xe7c21d87550e96 0x17bc475874d0c36 0x175c67f85e9059a) (w 0x248425b833518fe 0x34e408c872d0d56 0x24fc1acc4190902 0x13ec501477f8832)) (q (w 0x35ec63f82d900e6 0xb3c385479d9242 0x1c946de47bb85aa 0x317a392c9211af6) (w 0x148438689730efe 0x35ec19a8c7f0902 0x2da240cca91a72 0x31fc2f6877f8e2a)))))))) (q (q (q (q (q (q (q (w 0x317c20c85e90bfa 0x1c34487897318a6 0x33fc23f85210e2e 0xf542408d9f0f3a) (w 0x32a46bd833518fe 0x12063928ddf1a72 0x1f76101855b11f9 0x98c17286cb1605)) (q (w 0xd6462f8b470e0e 0x191419a8c7f0bae 0x184c6548d391af6 0x131c26284828c27) (w 0xcd463f85e90caa 0x36523f1c47f1af6 0x16bc12d8329019e 0x25cc62984630122))) (q (q (w 0x1d543a58657121e 0x23ac3a6861b09b2 0x367c3dd87e30bde 0x35ec19a847f0c26) (w 0x34e465481231242 0xb1c24087251bbe 0x234a12dc30505fe 0x17a46cf84c7098a)) (q (w 0x17dc16c8073098f 0x248463f825b19fe 0x32a43928ddf0246 0x96e19a8d7b1a72) (w 0x17dc039879d0ebd 0x314a3cecd7b18fe 0x317c383890f0efe 0x1ab42f485e70832)))) (q (q (q (w 0x33fc23f8c7f1242 0x34e4654825b0f3a 0x377c22d83351af6 0x1c140f7477f8e4a) (w 0x52a382c42f0bba 0xdfc07683270092 0x13442668bbd08ae 0x317c63c8d7c88af)) (q (w 0x381422b84190e0a 0x17446bb8c6d10de 0xbdc326864b0602 0x17bc4908c7f169a) (w 0x32a4091847f016e 0x25c4788a5888af 0x9ec325c6e91aee 0x9d4325464d8ca2))) (q (q (w 0xc44326870b04e6 0x2dc63f85ff08ae 0x115e654812308fe 0x367c309c2cd0c25) (w 0x33fc23f877f08ae 0x1204356825b0f3a 0x34e449087251bbe 0x116c6bd833518fe)) (q (w 0x115e23f874c84b7 0x33fc22b85ef0fc5 0x34e46548123066a 0x24842798ddf09b2) (w 0x96c18582c71af6 0x17dc16c84c68617 0x48c19a8c7f0616 0x13cc6ef8d391952))))) (q (q (q (q (w 0x772185cd7b1242 0x185c3748545012e 0x17bc0ea86a5058a 0x17a46cf86670d5e) (w 0xd6400f82c90596 0x56435387eb0832 0x2a7462f846302b6 0x25cc470875118a6)) (q (w 0x1c34387890f0d96 0x33fc23f851d0e2e 0x377c257830b0f3a 0x175c26c84f309fe) (w 0x116c6bd833518fe 0x48c396892104b6 0x24820eecd391952 0x4071430b96d6))) (q (q (w 0xf9437b861b042e 0x118c28e852109ca 0x25b4386861718be 0x1a3c34688e1129a) (w 0x72c37484af0616 0x1aac63f85d703aa 0x48c49084b70e5a 0x184c69c400188fe)) (q (w 0x7740398cff08fe 0x139432d83e481c7 0x314c28e85210126 0x25cc3f5890f0e1a) (w 0x5740ad81590e0e 0x24e0918a7308c2 0x10642f485ef0001 0x72c37484af0126)))) (q (q (q (w 0x11fc0718d9f03aa 0x34e412d833518fe 0x33fc654872d0d56 0x1a72000c1dd00e6) (w 0x31fc2f4830b0bde 0x367c1668ca9066a 0x96c0008ddf03b2 0x34e40ee807319fe)) (q (w 0x11840ae82628127 0x12bc049841914e6 0x7640e98d9f1b76 0x1cc67f80011bbe) (w 0x34e4654812303ba 0xcd463f85d704b6 0x622d8d7b0c8a 0x7aa039cafd035d))) (q (q (w 0x2d7c4fb838701da 0x11cc29a833d1c22 0x10a45c98bc71192 0x400a8d7b1bd6) (w 0x242c5ae409398fe 0x21bc59b8d7681c7 0x24141bf83010ba6 0x30746ef89f70cae)) (q (w 0x239c24c849d09f6 0x1b3c30b8d9f0ab2 0x1a3c34688e10e1a 0x10a46548715035a) (w 0x34e463f80b708f6 0x2e4c04985e90bde 0x37ac19a89210852 0x31fc00080151af6)))))) (q (q (q (q (q (w 0x10a449f8cfe82b3 0x31fc00080151af6 0x5660ac892102b7 0x7764688963079d) (w 0x56c19a874d1bbd 0x134427984d908f6 0x24c0ac81571af6 0x248421485e90bde)) (q (w 0x85e63f8001002a 0x85c69c82cd1b3d 0x24c0ad8a7b11ce 0x5640ab89210852) (w 0x663f8001002a 0xffc2228ab70729 0x1742049cdbd17a6 0xbc414e41598b62))) (q (q (w 0x85e1db87e082b7 0xcb46dc898108c5 0x1dbc42588430136 0x229431a884684b7) (w 0x134c4a987aa84c7 0xa7625b84d909d6 0xc2e196866d1a1d 0xcd603280691701)) (q (w 0xd6646a88e90a8d 0x1e521c3ce190bd1 0x17321dbc7851b8a 0x168c3b985d117da) (w 0x44c41643e59676 0x17c0d144578f26 0x211a0bdc17f02f6 0x8ea240c88b0c82)))) (q (q (q (w 0x1940bf44c799b6 0xf961f28b5889d7 0x15166a882590da9 0x38a22d8c1271bc9) (w 0x44c0b045cd91ce 0x1644117892c8c27 0x193668287d28c97 0x199e3ed80a710e1)) (q (w 0x117a0bdc17b0339 0x308c26b466d865a 0x256c4ff469d89a6 0x1a96532838b02fa) (w 0x93e2c6824f0b25 0x33c06681c9009d 0x23cc24a8524809f 0xf0439189a8819f))) (q (q (w 0xaac16b8b1a8d4f 0x129625288248d57 0x18844278c6d153d 0x946a246ad9a8a) (w 0x16442d38490804b 0x134c222806b1786 0x1642382c391099a 0xe142d386571796)) (q (w 0x4640e186ac8e17 0x12445fa8d8f1b3a 0x1eac05b84a508f6 0x1ab6010863b004a) (w 0x1c1627d87050e15 0x1c1425086ad1b49 0x1ab66a28c7f1aaa 0x30940888705064d))))) (q (q (q (q (w 0x31fc6aa86ad140a 0x1ac38546ad9a8a 0x169c2c884fb14be 0x31fc6aa83851a8a) (w 0x35143568cba8e0b 0x16a435586288e17 0xc9c5b6860301ca 0x2fc292836f01cb)) (q (w 0x1ab46a28c7f1aaa 0x3946aa46038e0a 0x1c143568d4518fe 0x1aae10184a481cb) (w 0x31fc58d85a90b1d 0x2a7a2c7c5371a8a 0x1c566ce84a51c36 0x28146eb8c0b1a02))) (q (q (w 0x1c8e63f8239016e 0x24404d80cd1b31 0x334355830a819b 0x195c26c87231b1e) (w 0x163c5d8824b049a 0x28142d483dd016e 0x15d46a08a651636 0x15ac1b7836906ee)) (q (w 0x15643018da501ca 0x1c2c6a28c7f1aaa 0x29463640cd9bae 0xb646cb8a9f0f0a) (w 0x1ab431680210c76 0x3960668dd7004a 0x1c52126c1191591 0x3346eb86ad17fe)))) (q (q (q (w 0x35142798da509b2 0x195c05b8a051aaa 0x1c2c58d85a90496 0x1552125cd4518fe) (w 0x35b429b83391896 0x8e4125838b11a2 0x2c6c2d48b6d019a 0x1c146a28c7f0e16)) (q (w 0xbd432b42399aaa 0x351463f85a90497 0x13cc0728da48617 0x2db419e830b01cb) (w 0x16441c58a050e0a 0x1c2c58d85a90472 0xc2e6aa8c7f1a8a 0x2ef46a280e51aa9))) (q (q (w 0x83c5b380090866 0x1ab405b830b0aaa 0x2db419180cd004a 0xe2c50283910e0a) (w 0x2c6c2d482390b22 0x351463f8d550e16 0x36941ee824c81cb 0x195c6ce84d909e6)) (q (w 0x1ab46c782f517fe 0xe2c50280cd1bae 0x2c6c2d482390b22 0x355463f8d450e16) (w 0x952185c329094a 0xb0c54f86c70de2 0x7c42158473021a 0x1ab4194830b067e))))))) (q (w 0xe441bd870516da 0x8e42c8838b140a 0x2dc1018d550b52 0x1c2c58d8d4518fe) (w 0xc2e0728d41094a 0x163e23784c50495 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1753174),(13,1139543212648169648),(16,1982578),(17,1058470171944542347),(18,1982621),(19,1121523315909451977),(21,129208119345182),(37,871610736541923756916582121486),(39,515043206896254627164032450700),(40,65289410557456870878118033),(41,703177749821700552591606407179),(44,1121528813870252205),(57,279803768244540444497489870862),(58,203543699298603833271004418297796624095009789440016390),(59,1094496220117393614),(68,62871706577759590912499848),(73,626470505961059946005140193440),(74,673463562802440916150167601159),(80,8855410050012112601245),(82,14362542103),(87,13825605775),(88,14362542231),(90,1139543212648169641),(91,46),(92,8966099522201434030248),(93,136904768463029),(94,1058466322848489614),(95,16242188509),(98,626468692313877894762253312090),(102,136905439969513),(103,614091105974079552172769075408),(107,16617236399593237087901235419493253126),(109,9335115480016877224109),(110,562165413741641321675455296180960576946210),(113,968390482009923719),(114,1121529364230234280),(115,534854176828936409132123234440),(117,954879131560116373),(124,1121528814205796553),(132,9298240006266356580493),(133,534854175943384603354314457224),(135,16926990841650492131713038),(136,1058466323519627465),(138,12618117929806504124441),(146,129206173704365),(150,9335146994218279608473),(151,117658549936273),(153,62476231120297846563851675032787419202),(161,36558171682005433899783182154179158156),(163,139104060399773),(168,66800678634040638034854036),(172,1085481873164337325),(173,139104530170037),(175,981870484566302747),(176,195611453197918226425913270294),(177,1121530463943221474),(178,7600743172038122463310),(179,1589895470011703334),(181,1002758937318736161087940681743),(185,1825580289944514897476308764278790),(189,66498963705985443386523794),(190,123709286916303),(193,76473708761182573486997692),(194,15237276345301798739990),(195,76473561115163589048770715),(196,4464630027627306311705),(199,299615645461810701747874029590),(200,918828892453724301),(208,71334740757916602867024011),(212,1121528812595183789),(227,123155504037921),(231,1040445326866129038),(238,1067469673812541582),(240,2028404386284037923462673126735878),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,132505379938449),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,194621209395299),(256,11437526317883373985814),(258,76473745663680668939722921),(259,34156139369260888915304480),(260,12027736546106405347334),(261,1450038),(263,11275657350),(264,15436406918),(267,1134986279256711183),(268,1058466322915647630),(270,1013430875927584921),(275,900821639964467334),(280,123709823770769),(282,8302025744398761451680),(283,10994736881380184383498),(284,1121529364229742760),(285,11544125578),(288,132505983983792),(290,76473708765680674817704089),(291,1085495068646301872),(293,139104060407981),(294,29319845718421472788537369),(295,1058470170803470504),(296,139102986313901),(297,129206643695786),(298,12322780866295170981919),(299,544755278406032920444406988938),(301,4665484090702197206913035079639062),(303,14508844000472858901004305),(304,1139544311153205436),(305,16913268832),(309,136905574064281),(315,1085466478122246202),(318,3579082724901046706193),(322,9003105606939224473779),(327,11289920815357093109778),(329,12081062034),(330,16241811602),(331,279803768576604378913216659487),(334,66196141712057802028720186),(335,279807093454505574191325200401),(336,1121528812594897041),(338,139102986346675),(340,1085484072322023622),(342,118761685377159),(343,255045269985458178479815516191),(344,121508719665298),(345,1080987069696835665),(346,7674638252319962136712),(348,139104060121269),(349,8855486620551492485288),(350,26297162157928485549760526),(367,76473745663680668939780273),(368,9335174031207529119901),(372,1085497268072161425),(373,9335174031206992150696),(374,1085494517279621265),(387,113808983597127),(389,9187568551771931738168),(391,86446239531406310368337942),(395,188030850195478),(399,14794739153262386675778),(407,1035907082286850064),(408,1058460275534078091),(409,113804889874447),(410,986403230782185611),(416,8892398125847945208020),(419,8523328116589562314890),(422,8486470663288824971398),(424,76170591763467142023053466),(426,1035951069798907937),(427,101716369547399),(428,1022614643262789901315832823895),(429,16980385949),(432,1013430323420307610),(442,133051108532248),(446,12175328519691929477130),(451,1099011913835552919),(458,8634067138824709456076),(462,13245271208861257801798),(464,1013428127618662560),(465,8670960626971994349737),(468,614091105900292572028834799814),(469,138554706690072),(472,14352192947974392348747),(475,1008892088638775327),(491,139102785249468),(492,12987052816778052313120),(493,2515308503280075497729613917339700),(497,1121520015696437393),(498,76473450479738995181469876),(499,23879015370789649801011222),(500,995414828620832910),(506,9335137998014544224463),(512,123709286916241),(513,1013430326641533073),(514,1085491220087267537),(521,1080987069898670224),(522,932325396946477086),(525,1271282688770091462077457424766480533688680471),(526,76473450479738445022986409),(527,12470512453668838203410),(544,8523382168583599734931),(552,65288783476248604570755208),(555,981868287690530839),(556,1135030261869674529),(568,7933045819780329840787),(574,13208413754460270772294),(576,15034171488),(577,542278793642921171429886263318),(579,8855486617253091852491),(580,2064414),(581,122408351372412926619615298),(584,136903762043084),(592,136904298930380),(593,1117024664621220021),(594,1982518),(599,15704752156),(602,9150593986187239162008),(606,436899197472727065),(611,98968060395691),(623,12987070831177367224352),(624,1121528814205796521),(627,123617129618052973334986786),(629,119857170497679),(630,2515266406971510306941989988876316),(636,1139534413400637597),(638,121510733349021),(640,9335147004664445804751),(641,123708548259985),(642,139103322218696),(647,41875225666782005104206695762565955729),(648,8929264586899236511901),(649,9298172442926029996188),(653,4482848325663525781442146834940040),(657,1785910),(664,1139543212648112304),(666,15705358563),(667,16242229475),(668,16242262243),(669,1090000867430719627),(670,3579078226246335963158),(671,13429788191944845393964),(672,1121528813870317752),(674,1139547611231649965),(680,8560329705974331482318),(687,113253321924623),(688,10552672603038189617166),(689,16913350710),(705,8929237562002467578061),(706,1544778657955364878),(707,16913317990),(711,626468994582406482235684864173),(715,1013431426891849943),(716,1121529913046376658),(717,111611974123661),(718,9003105606939157643476),(719,41377150588621748051389470325377417416),(728,64986551913254707258335368),(730,128649370279965),(731,9298244509318241558704),(734,12322933991431280402446),(735,12617969311017995788313),(738,72846451650959024357851345),(740,1139544312226996437),(741,98968060395688),(742,64987289796530653948436616),(748,12618009843414642122777),(749,1035945575932190859),(752,1121529913650340019),(753,1049431081818857606),(760,13872496542212319518776),(761,1121523315976634537),(762,26297162157915291007500302),(770,113813212414094),(771,1819518576525467666),(772,4868332945538872244789372994633742),(774,1139543211977072800),(777,195611453197918226425913270297),(784,16980582641),(785,75264598357019869989716118),(796,63774084003459423694700566),(798,132506722099345),(801,9335137998014946705584),(805,4787230559332783338437380084547598),(806,1008919572671488015),(808,103365435662481),(813,14351864145614343323654),(814,8486466158039661658246),(815,14499438098204019736582),(816,76473708761182573151494313),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,1080977167783157775),(820,15089733908562725388294),(821,15089887040847405711394),(822,12618036865563303231567),(823,1400676665629884454),(824,3514655),(825,12987052816778924843040),(826,3481873),(827,1089990971021205705),(828,1139531116678127770),(829,1950076232918056982),(830,3318037),(831,123709823328401),(833,3449113),(834,3514649),(835,3547417),(836,1292558934397468686),(837,3547421),(838,3383583),(841,1950076232918024206),(842,66497856833787026402918545),(843,4462672361673624434188937089769486),(844,1139543208419590174),(845,14315123807345938333762),(846,8929210537655118545042),(847,1139547611231617208),(848,1040450275608019079),(849,8486488679886492393677),(850,8966176089445030813894),(851,299615645461855750389538013198),(852,3186987),(854,16712089817),(855,282270278373146871828672757766),(856,14206428078128464511811598),(857,3481903),(858,1080927140004159539),(859,34155991687194967395319822),(860,3186995),(861,1135006073687965820),(862,9298276039463032750258),(863,1139543211977146528),(864,3383607),(865,108202661326189092844003375),(866,16624574905800796888285198),(869,3547447),(870,1139547611231699154),(871,13872496542762075086873),(872,80273610948638),(873,14647165200672710262850),(874,1139547611231781084),(875,114363102445707),(876,9298240006267967611082),(877,129206173384803),(878,876611),(879,15052993570294320398402),(880,1035926881885814886),(882,1049462423001047193),(884,15704653840),(886,73450951463264434129682638),(888,3481935),(889,3514703),(891,3187027),(893,702641815480746012),(895,9187573055923462799541),(896,972895731106570441),(898,1982669),(900,1085496717980950733),(901,16712089781),(905,34155991763780352463994912),(908,31435871780660690543067206),(909,133605763907630),(912,3023207),(919,5301739535),(920,1053963273782313099),(922,1013428677374484683),(925,118207567044679),(926,1094495670428213395),(927,990912328639283339),(928,118210990121095),(929,14757953769650516557876),(930,1117010365533331514),(931,1117025214175879373),(932,1121530462130823314),(935,132506990543009),(936,10551929453568162258970),(939,9335110970919221928151),(940,8523368657784717525126),(941,139104597278881),(942,118211594018951),(943,75264635291046463315312792),(944,9335137998013873062076),(948,132505983885488),(949,8966104026902922125513),(952,1085495067505139857),(953,8707921672962785812686),(962,85772108308513),(964,76473708765686172778922184),(968,10551893420373096783894),(977,85772108693537),(978,76473708761179823500034248),(979,73450914556265487358607560),(983,1035941169831927838),(990,9335169515515353694236),(993,1139547609419391129),(999,1139539912234213546),(1006,36574175471421784959868953),(1010,1040449725315375251),(1012,80273610948662),(1014,80273610948666),(1015,927821796849270862),(1016,29319808829440772280672285),(1017,1589797059895279630),(1018,1080990361922691111),(1019,981864992377716826),(1020,1008886590141939808),(1023,1058466322848104590),(1025,1616822506151526422),(1027,1139544312226742453),(1029,8892375600151817486536),(1031,9298086833846011830353),(1032,69518843086589820649463840),(1033,108202698242195238399959087),(1034,1121520016837714127),(1036,9335137998015013953709),(1037,1085485721589465289),(1038,1058459725644046478),(1040,34155991763778151293124625),(1045,1139543212647907409),(1079,15705161806),(1084,981902372550991895),(1086,31435871654537908059422734),(1087,255041945181199821217651351566),(1089,2064602),(1091,810742502202146832),(1094,31131869222130632009891854),(1098,1585388571379499040),(1124,1094495120471548102),(1125,1008885488952279089),(1126,12322934001327489499206),(1127,14832836817),(1128,113813011112078),(1130,3383655),(1131,12013871250),(1132,1364647868610920486),(1133,9150621011627119288416),(1134,94017909022854),(1135,1058460275534569670),(1136,3449209),(1138,1094503917638443206),(1139,119311441690777),(1140,1135033563759697991),(1142,13872496542763753201752),(1143,2892063),(1145,9150670557827942711496),(1146,36573843430029008950460454),(1147,36574286196931022469922886),(1148,1080943081916342302),(1149,3481959),(1150,4464580488031405129753),(1151,1058466873409683663),(1152,74962367014719950362837190),(1153,972895730972352647),(1155,977397681265098894),(1156,10551893420373029634070),(1157,116562259992721),(1158,954876934080757899),(1159,3547423),(1160,11142297321521979711530),(1161,83569393745953),(1162,1085496716772851885),(1163,14631002247),(1164,1085497266461343889),(1165,36574286156395326617550880),(1166,1139543212648267933),(1168,1917146),(1169,1292580927314640918),(1170,7896134288640320413774),(1171,118211527385238),(1172,1139544861244621016),(1173,5608458783280471924752),(1175,10551974489564368805902),(1176,12416606354),(1177,1139543212648366288),(1178,7490080713748104462364),(1179,9335043381186522202252),(1180,1040449725315334286),(1181,1013430877135569050),(1182,1121523864993988761),(1183,1139547611231568050),(1184,103914385932346),(1185,1121530463808848073),(1186,7969714099905478328377),(1187,3514721),(1188,132506251927705),(1189,8597218685024632193230),(1190,3449143),(1191,15532703475857474396182),(1192,1292586425543950368),(1193,707150362641645626),(1194,10551974491763392094230),(1195,1134987379708313724),(1196,116009685147786),(1197,1013431426891784399),(1198,1139534415280070816),(1199,1040449725382910154),(1200,136905507012789),(1201,130306356682952),(1202,36574286156372784414244886),(1203,2810167),(1204,10551893412126692392977),(1206,3449175),(1207,2810143),(1208,26599578080260235488083990),(1209,3383639),(1210,3088727),(1211,1292563883072307222),(1212,15436406927),(1213,1292563332980850710),(1214,117658147283078),(1215,3547439),(1217,139103053766856),(1218,1117015867252219958),(1219,2892119),(1221,1094504467595583658),(1222,3383631),(1223,10551749296938616537105),(1224,968388282987126926),(1225,1139543210634641553),(1226,1139547611231748312),(1228,34155069304946488477171729),(1229,2941271),(1230,936862535235272838),(1231,255042247670909137507758366745),(1232,15705260138),(1233,127558852821160),(1234,9335169527061703123170),(1236,13208413754460270542886),(1237,9150666051479267508390),(1238,66196252509633430609363084),(1239,14508844000472858901004302),(1240,1085494518957547689),(1241,16913399920),(1242,126454307012635),(1244,3481969),(1245,9298276032309361516649),(1246,1013428126947156118),(1248,11544125583),(1249,1139539913106604205),(1250,1135039063399211180),(1252,1040445877024571527),(1253,6494024117452704669832),(1254,8080646800016091431062),(1255,1035947767102824487),(1259,1139547611231772898),(1260,13872496542762679066649),(1261,455612715245090992391564951686),(1262,936862532081139847),(1265,132505379938511),(1266,13208332681418425950255),(1267,129207784136843),(1268,1058466322848465038),(1269,129207784038539),(1270,936862535235281035),(1271,111225640025575111036100625),(1272,13872496541113814548536),(1273,1139543212648317098),(1274,1139544862318485724),(1275,1139531116342493384),(1277,1094503917571096746),(1278,139104060407989),(1280,1103514963975757970),(1282,16242032718),(1283,76472675437228434505547921),(1284,76472675473257231524511897),(1285,65288783413198209518993543),(1287,1085491220020134095),(1288,1058466323049865370),(1289,129758144512172),(1290,1024054),(1291,9298240006262598221958),(1293,8966131047950527881366),(1294,972895730905194646),(1295,1013428127551529110),(1296,1094495120404332698),(1297,3449191),(1298,1040449725315760270),(1300,118211594215559),(1302,995413729243439254),(1303,968388282987135177),(1304,8523413693231168536710),(1305,123709622509772),(1306,968389382498336903),(1307,68010194893611054520688790),(1308,132506252378321),(1309,8671005660219421343883),(1310,123709890977992),(1312,31435871654542306642878486),(1313,9187577558973267247304),(1314,1085491219147604166),(1315,1135043461982617789),(1316,136355885326525),(1317,6383294111765882896523),(1318,1292586425275514912),(1319,123709555318944),(1320,9150598488137598763160),(1321,123709823721632),(1322,139104060383445),(1323,119310837670039),(1324,12987016787981636993041),(1325,8671005660219488985293),(1326,1094495120471548054),(1328,133605831188693),(1329,1094498968963555482),(1330,1058466322915647686),(1331,12986944727638752886809),(1333,9187564034978970435768),(1334,136905573990569),(1335,118211594494102),(1337,26599578134303431016529942),(1338,9335137998014275797193),(1339,8523382166934332252302),(1340,106394327000142494650777632),(1341,120410617782426),(1342,98416760938634),(1343,123709823754385),(1344,127007620407462),(1345,1099011915513651410),(1347,26296202859679909463449614),(1348,12987016787981905428497),(1349,1914087023150120998),(1350,132506990739625),(1351,1139534415615172753),(1352,29319698144468883111936022),(1353,86446239585456102966550550),(1354,1121528813467541680),(1355,139103321661585),(1356,29319698112917294823981070),(1357,133605831123122),(1358,10551803340134145040406),(1360,1040449725517127830),(1361,114363102093451),(1362,1139539913509396685),(1363,1139539913509298381),(1364,29319698112943136233275424),(1365,16926990841650492131721238),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,26599578080272879938953242),(1370,24181431311140196295327758),(1371,1139543212648243404),(1372,123615100291544634567647238),(1373,1612413468081176614),(1374,55616491349509745386070151),(1375,123709890822301),(1376,98967590600758),(1377,139103322103961),(1378,1058469622188753101),(1379,1117015867454570701),(1381,3514711),(1382,1013428677374058641),(1383,8707921672962785788108),(1385,118761685926023),(1386,12322785372643577421855),(1387,53329938096153),(1388,23879015370781403396653070),(1389,1085495067504197648),(1390,114363102478471),(1391,132503029858320),(1392,1058466873409683661),(1393,10470252679),(1394,8892389113150192607367),(1396,8486475169637500305608),(1397,8486466158589753508040),(1398,1589788262728417294),(1399,9298276039463033012434),(1400,9335110967620082966728),(1401,1121520017039089872),(1402,133605831155925),(1403,1139539913106628796),(1404,1094503917571219669),(1405,29319845686895725909377038),(1407,981904030141407378),(1408,132506990543033),(1410,72543851153076505290539169),(1411,120960977551507),(1413,1139544312227045589),(1414,614086269680446730454357508248),(1415,8670983144970466771151),(1416,1139544861982859464),(1417,100949475365906288218857546),(1418,1040450275608510671),(1419,8154420235271450837128),(1420,1121528814205984976),(1421,133052987965608),(1422,8117414157133615882380),(1423,127243907148985244444270679),(1424,121510599155912),(1425,1139543212648317117),(1426,124806650757288),(1427,76171292834334579537576138),(1428,123709823779005),(1429,12685041810),(1431,1914091971287842864),(1432,810742502202245148),(1433,127008760709191),(1434,123708816728209),(1435,12987016787981637378080),(1436,98967590600871),(1437,129207784546474),(1438,34155069322960886986653713),(1439,73450914551754191149842636),(1441,132506722107553),(1442,7674777865008324853814),(1444,101716369547318),(1445,123709555343545),(1447,123709823844509),(1449,9335174029561348718773),(1450,85771571437601),(1451,12618009843415447429145),(1452,76473450479738995181469900),(1453,75264487744115471537578184),(1456,1139547611231772903),(1457,1085481323207401670),(1458,127008761233555),(1459,972895730300936330),(1460,571996609764109550677930729494),(1463,120960976576587),(1464,1139543212648267957),(1465,990912328437547147),(1466,13872496542763753201720),(1467,73450914556265487023046834),(1468,1062978719844114637),(1469,139104060407965),(1470,8265082710607321956496),(1471,98416425255046),(1472,986403230916870298),(1473,931039717331005828323848421448),(1474,139103053611165),(1475,133605831098514),(1476,70427898814747242860322966),(1477,1013430327178756256),(1478,8929206035155875692742),(1479,8929264583050610270409),(1480,1085494518957547718),(1481,1094498968963571890),(1482,132506990485703),(1483,132506990485680),(1484,132506722107537),(1485,132505110978665),(1486,76171477315286115515269330),(1487,1094504467595583690),(1488,1094498968963571858),(1489,1139544311555875029),(1490,1288112510179999758),(1491,127008761233542),(1492,8296332496021207130562548075782162),(1494,846853145309220565352855535686),(1495,29319845686869884500394006),(1497,1058466873409249419),(1498,8265082711157211136016),(1499,1094503917638443079),(1500,129207784521866),(1501,103915124400267),(1502,990912328638890130),(1503,1139543212648243401),(1504,1040450824827379878),(1506,1094495120403939478),(1507,1094495120471548039),(1508,1040455773166624934),(1510,8966104026352293486731),(1511,127008761258150),(1512,133605831139541),(1514,4564077006535383658608659358941318),(1515,1085491220020125856),(1517,986402131404865678),(1518,1040449725651321031),(1519,9335137998014946812064),(1520,76473561110659443088392348),(1522,9187573052624995147992),(1523,132506990739601),(1524,9335137998015349522633),(1525,1085496717980852429),(1527,11544125595),(1528,1058470171004977307),(1529,1080943079298834479),(1530,136903761952921),(1532,72543814313632103021019278),(1533,9335110968169972957372),(1534,977399330801049742),(1535,136904768684185),(1536,1044962121573064870),(1537,995413729243398294),(1538,1139539913106366621),(1542,8486479672687237652682),(1543,127008760782983),(1544,9335174031210750632136),(1545,1040450275608436886),(1546,1139547609755197624),(1547,1917043),(1548,1103511116020621519),(1549,10551785325185745502233),(1550,130306826453197),(1551,702614872076328991),(1552,53199119357155448965939336),(1554,1058466323519676623),(1555,1035951066040360999),(1556,1058462474557808840),(1557,626464157735231702525732356240),(1558,9335146996416699236506),(1559,9335174029561080512725),(1561,1139531116543705242),(1562,1121528813870399654),(1563,139104597401773),(1564,990912328639078547),(1565,8302030247448095752349),(1566,1049465171377447046),(1567,1589832798117167152),(1568,136903225057464),(1569,986399382491603098),(1570,114363102224523),(1571,1058470171206344843),(1572,1035947225669755014),(1573,11275657359),(1574,1080943078694838302),(1575,1085491218744606873),(1576,1008927827197239452),(1577,10551929453568162258958),(1578,1058458625998422187),(1579,1785886),(1580,113259361722383),(1581,13577312602188029493265),(1583,12617969311018801094687),(1584,62871706577752443885592712),(1585,1058469622188712090),(1586,113260167282715),(1588,12987070831177165439005),(1589,132503232192542),(1590,279803768576604364068803043350),(1592,1121530461661241528),(1594,98967590600762),(1595,98967590600734),(1597,1094503917571063974),(1598,1094503917638443174),(1599,1982698),(1600,995415378779332754),(1601,65289410570967669760229511),(1602,1085495068646342832),(1604,896308694488260742),(1605,76170628652458287555674268),(1606,1139547611231781052),(1607,435806883542358030672054009992),(1609,1058466322848006215),(1610,1139540462124204220),(1611,12987016787981905813536),(1612,123709890822174),(1613,1094498969366208720),(1614,13577348635934797389872),(1616,7969898747490334834833),(1617,103365435777184),(1618,139104395796653),(1620,1916958),(1622,71032878391039350506381512),(1624,136905372663977),(1625,1085491220020134100),(1626,1139544861244457148),(1627,1139544862318485692),(1628,136905506881717),(1632,1117024664621359272),(1633,1094503917571219657),(1634,1094495120404078731),(1636,62266321312731442619433038),(1637,65894353330339971014918343),(1638,1035941169227751463),(1639,1044962122311016615),(1640,1008905284121591904),(1641,9150666051479267770541),(1643,119856566452358),(1644,7600761173241753772063),(1646,1139547611231748280),(1648,981870484633411611),(1650,544755279439118145865691332752),(1652,139103456174248),(1653,255032272593907155633241767950),(1654,569498362565343814608765706272),(1655,1117019159478525991),(1656,1094502817254269129),(1657,1094495120404390089),(1658,1094502817254269082),(1659,279803768724178316658479456278),(1662,7969961829223145488518),(1663,16644915320),(1667,23878056036510077672480790),(1668,1135043461982863577),(1669,1013431426757140633),(1670,9150688561780017922200),(1671,12322888959833724805134),(1673,113253590360079),(1674,13208337187768711438383),(1675,1058466873409659027),(1676,8523413693231168536719),(1677,1058466322915647623),(1678,1085487920612253835),(1679,1139544862251368629),(1680,9150666051479267508358),(1681,1917053),(1682,1085496716705767594),(1683,1062978719374221482),(1684,1085496717511073962),(1685,1013428677307007121),(1686,123705595469969),(1687,123709756252314),(1688,2064491),(1689,10588940058399664103456),(1690,8486515704233438339277),(1691,1013428677642551441),(1692,1916982),(1693,1013429227197423769),(1694,16913350686),(1695,9335137998015349260457),(1696,16242229350),(1697,138550546104488),(1698,2064626),(1699,1013430876934668495),(1701,1396207697464320050),(1702,9664618512),(1703,123155772473377),(1704,1139547611231649980),(1705,1117025763528982617),(1706,1982682),(1707,14630977560),(1709,1139543212648358057),(1710,1116976276981882938),(1711,1094503917571096749),(1712,1121520017106231513),(1713,648550235332927503),(1714,1121520016233332893),(1715,65288598914230625764524168),(1716,101166680875153),(1718,1058470171944542346),(1719,981888633891168346),(1722,5132066197314019215469570044534936),(1723,16108044400),(1724,1139543212648317100),(1725,2064618),(1727,16913465464),(1728,1040450275608486038),(1729,14631419982),(1730,8523373161384681005198),(1731,70125667485965818562920584),(1732,8117414155484147122321),(1733,1080994214576455824),(1734,6789194545029046280331),(1735,16242098262),(1736,8670987639219748421766),(1739,963853889651286074),(1741,10201489432),(1742,16241590296),(1743,15704719384),(1744,14630912016),(1745,981868291314892833),(1746,16242180192),(1747,1134992876326101017),(1748,1080949682677350433),(1749,10551803339584254976022),(1750,1013424279059169433),(1752,1085491220019675289),(1753,12323366350190788861966),(1759,1008923972396064826),(1761,9298167937122211668057),(1763,76171292766769587997114524),(1764,601709891971112877298493800648),(1765,1094495670428688586),(1767,279798327746243231345021263889),(1769,15436824678),(1770,9335151513212546351272),(1771,16242311280),(1772,16643981427),(1774,1117015867252219962),(1775,15705309280),(1776,770200758566076550),(1779,9335110972018800550076),(1780,6641602569793717756041),(1781,1139544310817661106),(1782,56825306493165181198278796),(1783,13825368142),(1784,1139531116342124698),(1785,16107913328),(1786,74962367019223544285446278),(1787,133605830647955),(1788,138552290164795),(1789,138552289910799),(1790,8670956116774760267930),(1792,936862535571259531),(1794,990912328505090187),(1796,8302021240799134081227),(1797,8302021239699354034383),(1798,8892393616749887152336),(1800,73450766923757856256327884),(1801,972895731106586825),(1802,1085496717645291693),(1804,12416606359),(1805,279803768724178321057532600345),(1806,136904298856605),(1807,8855419053355559501905),(1808,123709555286161),(1809,1085497268139434189),(1810,1094498968762245330),(1811,16926990787607296603275286),(1814,1080977166776803358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36941ea80bf0a49 0xcb41bd8b13077a 0x355463f838b140a 0x46416c8d9c8c07) (w 0x180c37a86cb0586 0x80c185858f1b1e 0x12940728d41016e 0x8e42c88dd70d5a)) (q (w 0x35143858b1b0b52 0x18b41638d5518fe 0x18b416b80cd0d5a 0x351431086ad019a) (w 0x8842d28d42819b 0x101454a862d01f2 0x220c2b783210942 0x20f2072c6211af6))) (q (q (w 0x2edc2c34221942a 0x26343978d0f0782 0x21dc11cc51f0e1a 0x1e0c6bd80cd101e) (w 0x10243b88d428617 0xa862b783230542 0x1dbc42083df0471 0x35ec066830b0c6a)) (q (w 0xc2e5fa8bfe8473 0x174c204c3050c59 0x15bc191811113c6 0x32c40d48b248b1f) (w 0x10a42488cf31c4a 0x71c2c78239002a 0x39413182a10616 0x15bc191832109b2)))) (q (q (q (w 0x3343108d7b1106 0x396066856f12c2 0x6a622688cf1015 0x17e428a83b31c45) (w 0x6a43128a3d09fa 0x350a11cc883019a 0x17e42fd83271c2a 0x8e42b88d7b019a)) (q (w 0x180e18287688b1f 0x14641de82d91249 0x14641ea8b008a33 0x151c38687270de6) (w 0xd44474835906f6 0x3cc2d280151422 0xa8c49885cb08e6 0x16642f4852f1c32))) (q (q (w 0x18a43018327084a 0x13f42b8855909b2 0x28f413185650b0e 0x35ec2c788830472) (w 0x1c621acc0e5019a 0x5428cc58711d2 0x33140358a7b0832 0x34a4297823b188a)) (q (w 0x233c19381250e12 0x11ec22682411642 0x8e42ac856506b2 0x39406688831af6) (w 0x34c6d040e58c42 0x251c28e81b3038a 0x8ac1da85490e4e 0x3374092c3270ab2))))) (q (q (q (q (w 0xb5c23d844d119e 0x374c2978203040a 0x148c05b8b251486 0x13641788b6113ae) (w 0x1414445892101ca 0x260c2fb8b850f62 0x2d842bd41c5819a 0x712102c1f70176)) (q (w 0x260c4908641186e 0x30da0e2c0cd0bee 0x8e649080cd0bee 0x374c29782030249) (w 0xb7c60a847b119e 0x275c29180b719ba 0x31d416b8a6d16c2 0x7143d588470472))) (q (q (w 0x248407284d9040a 0x17dc4c18505170a 0x2a0c6174125819a 0x4945f0844d088e) (w 0x260c4908b850a0a 0x49606685f701ca 0x1b3449f82a31649 0x151c4cd8464838b)) (q (w 0x360c00a832d0232 0x14bc2c482bb00ee 0xb4c4eb85231aae 0x15ac6e9855901ca) (w 0x16a40e28419024a 0x29b417580cd1242 0x12844ca869f038b 0x17dc4908c510b52)))) (q (q (q (w 0x8e60928321019a 0x17dc5368cb905d5 0x258406642a3819a 0xb7e16b82ea8577) (w 0x126c1b9875f0576 0x17dc2d482a3095a 0x8e42798125019a 0x25cc5ab8d388547)) (q (w 0x300a15dca670e1a 0xaec00a83598852 0xc8400084d91c32 0x377c25785b5024a) (w 0x3234151823909e6 0x33c43af42bb819a 0x163e27985f719ba 0x1b2c2aa8d4b1a71))) (q (q (w 0x299c4ca871706ce 0x300c29a80150ad6 0x386415d84190d9a 0x13646cf858f058e) (w 0x414181250642 0x13cc6ef84af0b6a 0x33464682a30472 0x10bc29a86cc8577)) (q (w 0x12b44ca82930ad6 0xa8c0008b530576 0x323409280e50472 0xb6c1754239819a) (w 0x2652151c4ad0f86 0x16a42fb82e1038a 0x323411c84ff1242 0x1b0c05b41c5819a)))))) (q (q (q (q (q (w 0xcb4231870311f6 0xf342918d830232 0x542ce852f0b12 0x11ec1b683670936) (w 0x374c1518d57038a 0xb844908b610b52 0x17dc646823909fe 0x7160928323019a)) (q (w 0x193c15c82df0199 0xa120e2c1c505ea 0x8e606680010a6a 0x3374142c3730d3d) (w 0x4960668125038a 0x7163d086350f19 0x2da151c3730c51 0x212433242b98406))) (q (q (w 0x77c17380e10532 0x99c0d882c508ca 0x25fc48786cb1596 0x21f43948727042a) (w 0x80c6fd8a410a96 0x21220efc4890246 0x2da10ac8ab0c6a 0x350c11e822103be)) (q (w 0x5447482a30bf6 0x15d4678858714ca 0x15642b5836f06d2 0x35ec44180cd0bae) (w 0x151c2c341df824a 0xa8e6bd852f0a66 0x23a400a849b1191 0x220c066832911ca)))) (q (q (q (w 0xe445e642bb9af6 0xb7e6fc884085b7 0x26ca1b6c1df0c59 0x54126854787ba) (w 0x129c24d81c504c6 0x39426c836d095a 0x49416f81df0576 0x18b2126c1250442)) (q (w 0x220c0ef824d0222 0x235a0efc1251af6 0x18ac2f4857b01e6 0xc9c1a8842508a6) (w 0xe2c36c84fd0a66 0x28846f08472849b 0x164456e8c450852 0x9341d983ad14b6))) (q (q (w 0x9361c586d90a66 0x12243c28aed0a39 0x24424f8a2102ae 0x11ec46783e9181a) (w 0x1b6429984fd049a 0x39426c80cd0716 0x98c0ef8d7b1106 0x23a400a424d824a)) (q (w 0x161c0fe8a290a9a 0xdb64c3845e86a3 0x158224dc44d16b5 0x26cc6fd84591a66) (w 0x2dc31a82df04c6 0x77c44184d909fa 0x152e092824d01ca 0x15562ae826f0e25))))) (q (q (q (q (w 0x4340ab8bc50029 0x344c67b81ad18a6 0x220c06680b70442 0x98c64b8717121e) (w 0x26cc2aec48905be 0x15d60dc84888ac3 0x152c27e87ab0ac2 0x39426c8263049a)) (q (w 0x9360ef81251106 0x11342298a831485 0x35ec0668515084a 0x220c51e84fd01ca) (w 0x3cc3114515824a 0x33145108a1701da 0x32b456e85910852 0x14c133454b973e))) (q (q (w 0xb8c17282dd03c2 0x8f416182bf022e 0x71435d82030aaa 0xb6416b8221016e) (w 0x25fc34586cb05a2 0x218c10a8c970e2e 0x712029c2c70c6a 0x14c0e1811785b2)) (q (w 0x2e7c2c3854b05be 0x14541c283b3075a 0x28f43df8263049a 0x220c26c80cd09fa) (w 0x18d407289b31af6 0x6f42444053824a 0x70e13182d9038a 0x2dc0e28e1b0911)))) (q (q (q (w 0x98c4d982d90442 0x14c0ef80e509b2 0x2f9211ec12505be 0x129c6bd80cd0ad6) (w 0xafe092823d00a6 0x6cc0db8d370f05 0x23a4464801485a3 0x1e0a16ec8830652)) (q (w 0x57416889991c42 0xc8c07289b30912 0x220c27a87bf05be 0x129c15f82dd0c6a) (w 0x3340928053047a 0xc8c0be8b4a847b 0x220c029811103be 0xafe0928d7b047a))) (q (q (w 0x2a1c53381850e19 0xb6411081c5014a 0x122400a8091058e 0x1dac15f82630386) (w 0x8f41c5811111a2 0x1364066805303be 0x14e0928d7b1106 0x1b6448585330935)) (q (w 0xe2c10c8bf911a2 0x35ec44180e5019a 0x6f408b423d824a 0x314c4778a66857f) (w 0x1dac46880150122 0x15740e2838b0222 0x220c06682d90442 0x98c24482bf1af6))))))) (q (q (q (q (q (q (w 0x21041ea821885a3 0xd6224dcc970a3e 0x314c0d78015021a 0x136416884fc86b3) (w 0x93407289b31106 0x300a28ac12500a6 0xecc214855581da 0x152c6cb8a210fda)) (q (w 0xb441c580ab0152 0x21043b783d505b2 0x2a2428f8c690936 0x1364066870d192e) (w 0x3944d98d7b1106 0x93424482bf10aa 0x14543d5812504c6 0xe1451042d180a6))) (q (q (w 0x55c6298359002a 0x220c0668221035a 0x93424482bf1af6 0xb44346812504c6) (w 0x24411e855c85a3 0x93424482bf05a2 0x3944d984d904c6 0x2da11ec12500a6)) (q (w 0x9362448e211ac6 0x122406683590441 0x28f427884a1049a 0x494029823d1106) (w 0x316c2ac82ba857f 0x33b401382df0b7a 0x88405b876f17e6 0x26e43788e2105b2)))) (q (q (q (w 0x26cc12682bf0d22 0x77c27884a101ca 0x494441823d147a 0x70408b402780a6) (w 0x9c0d98d370ede 0x28f425087ab03be 0x8f427a84f109de 0x9e092888300a6)) (q (w 0x15bc15085fb0c49 0xf744274053819a 0x14cc2f9824e81cb 0x11646b48782822f) (w 0x1eac6b4876e824b 0x6e40df81250c6a 0x27a4474412584c6 0x1c344b9845f0652))) (q (q (w 0x220c54c85210122 0x20c0bc41c19af6 0x7041ea83b90116 0x357c13182d9024a) (w 0x106458385ab019a 0x9c2698157099a 0x12244418d7b070a 0x12ac24f801508f6)) (q (w 0x168c270408397ea 0x1bc46fd8d0e824b 0xb7c33683dd0e06 0x8ec4fd858714b6) (w 0x35ec1c28015000e 0x16120e0c0b71106 0x23a46fd866d07ba 0x27ec10c858705be))))) (q (q (q (q (w 0x7040f7806b00ca 0x5406681251366 0x133420c84d3160e 0x220c0138d7b070a) (w 0x16446bd4125816e 0x4941d781c197de 0x9c0418d4309a6 0x12ac131849f08f6)) (q (w 0x220c6bd8bf5070a 0x9c0e084d28107 0x35ec1c283af1106 0x1c22092c1f91106) (w 0x220c2ac857b0546 0x1c0c47d86271af6 0x7dc2c388e90cda 0x133420c80cd0bf6))) (q (q (w 0x220c0138d7b070a 0x17842f341c185be 0x17ec25681c10a66 0x20c16984cd019a) (w 0xe1423d849f002a 0x220c0138d7b17ea 0x2b7470281f28383 0x20c0928b070382)) (q (w 0x220c0138bf5070a 0x27044fd40839af6 0x12c41f686a30432 0xe2c0888c25064e) (w 0x7062fd8162824b 0x14640efc55912c1 0x10640e0852f0a66 0xc8419284b1158a)))) (q (q (q (w 0x116c0fc812508f6 0x3344418d7b0106 0x23ec0ef82a2847b 0x23a40e285d90e06) (w 0x116c0fc8125167e 0x128413188830106 0x3346bd81c1047a 0x357c69a41df8442)) (q (w 0x309409284b1064e 0x882092c38b0222 0x93c29780b70d86 0x7d4441838505be) (w 0x1c0c47d81df1af6 0x2b1420c85870cda 0x49416f847b0942 0x220c6bd808308b6))) (q (q (w 0x37ec132423d819a 0xa644d9866b04da 0xb1416187090e3e 0x80c29781e303f6) (w 0x34c406685d70d86 0x35ec44182df042a 0x25fc0e280b70232 0x1c0c47d87070d96)) (q (w 0x128456284190cda 0x116c09282df08f6 0x3344418d7b0106 0x8840ef8d430426) (w 0x2fc20efc587047a 0x318c1c281df0a66 0x35ec44180cd0942 0x12240de899e83bf)))))) (q (q (q (q (q (w 0x2be42c380b70427 0x11ec0ef82630962 0x116c09282df038a 0x3344418d7b0106) (w 0x1dbc31a878283bf 0x71423d8212842b 0x494253826305be 0x161c441808308b6)) (q (w 0x3346bd81df1986 0xe142484083816e 0x33404180151b96 0x20e6bd8883004e) (w 0x2dfc07681eb0bd9 0x2b4c1c8847309a2 0x2e5a092cdcb0852 0x77e041856f0812))) (q (q (w 0x2c43a8821d0385 0x18b41108489177a 0x35ec0418125002a 0x9c2688157019a) (w 0xef437a890f1106 0xb741bd837907aa 0x7ac01480370106 0x17e41c283270722)) (q (w 0xb7c06685330bd2 0x70e4418d7b0716 0x1c9c13186f31625 0x15641b782a30a4a) (w 0x540ef89b30386 0x9c16f837b024a 0x14cc16e85870b12 0x17e419380830716)))) (q (q (q (w 0x35ec1c280cd0bd2 0xae411041c39106 0x2c4c3778a230a9a 0x49400a852504c6) (w 0x161c01382df06f6 0x220c6bd838b05ba 0x8820efc083019a 0x24424481b10246)) (q (w 0x243c51183510076 0xd941de86f50dde 0x540ef83d506e2 0x55c16f837b024a) (w 0xe2c16e802709a2 0x3342fc83270106 0x14bc4418d7b070a 0x17a4299839103d6))) (q (q (w 0x70c4418d7b019a 0x2dc43f82208077 0x85413483d50e5e 0x26cc1508b9701f2) (w 0x17e42fd83270076 0x9c09280150bd2 0x161c2c482df070a 0x220c6bd838b0a66)) (q (w 0x1d2201dc0cd0106 0x20c066803b0bbe 0x98c02985468077 0xf543978525042a) (w 0x20c01383bd0786 0x35ec1c582df06f6 0x15ac15d40539106 0x20c092801511d2))))) (q (q (q (q (w 0x33401388831af6 0x33401d8b8681f3 0x288c15c854c8077 0x161c29780530dde) (w 0xe2c6fb853305ba 0x3cc2f485f9064e 0x134401d8221070a 0x9c4418d7b0106)) (q (w 0x48c244403b819a 0x1bbc4b684650442 0x109419380f900a6 0x49400a803b0832) (w 0xe1406680270106 0xee4418d7b0716 0x14e3d586350f7d 0x23a429981c1022d))) (q (q (w 0x20c09280150d4a 0x33401388831af6 0x2c9a07cc3290076 0x14cc472856517e2) (w 0x9c42ca864a8387 0x2dc24481bf053e 0x2440efc9b3042a 0x29941e989e31216)) (q (w 0x55c21281c305ba 0x3e413184d3099a 0x220c6bd80830652 0x3e601d80cd004e) (w 0x242c04881df04c5 0x29941e986a50552 0x167a0efcd7b1106 0x285c19d803303ba)))) (q (q (q (w 0x20c09285db03be 0x55c26684251af6 0x9c4418b0709a6 0x350a019c0cd0076) (w 0x245456e83a303e6 0x4942ed803313c6 0x109458384d30106 0x334013803b099a)) (q (w 0xd1a019cd7b1106 0x14cc4fd81c30046 0x134c6bd80cd0066 0x9c01d8883160e) (w 0x37ec09185f48067 0x5411080b70912 0x3346bd8083024a 0x1064269815701f2))) (q (q (w 0x220c013803b099a 0x70412740338066 0x80c40185488077 0x355c6e985230232) (w 0xa0c14980f309aa 0x33742b682388107 0x151400082a50b96 0xcc2fb80271242)) (q (w 0xa942e582d7019a 0x9c06685450002 0x20c05b40f98066 0x15b42ac801503ee) (w 0xc9c222893f0a5e 0x35d42c48cdd06e6 0x2fd424884a105ae 0x1b5407c85a714da)))))))) (q (q (q (q (q (q (q (w 0xcc01380cd0bee 0x2ec14282048107 0x168404182eb0556 0x151436a8d5101f2) (w 0x9e06680270066 0x9c4298641112d 0x2c0088cd68067 0x1c8423e4083801e)) (q (w 0x76412240bb993a 0x278c700881a819b 0x16b432b40f9866e 0xf8a08ccb85064e) (w 0x2820e1cd65080e 0xe8451984010816 0xfec1d040a1966a 0x257a050c0a1166a))) (q (q (w 0x2c54223817d1c02 0x18ec3e441df8686 0x26c138887e840b 0x57e670815e8427) (w 0x29b20c8c19101a1 0x12ac2a0421d8bee 0x1684585841c8473 0x119426081b0847b)) (q (w 0x1bd4377890f12da 0x9360ec8c4e848b 0x1d62142c097016d 0x240c4af83d100d2) (w 0x36e2d480da80d3 0x1a7c10e82ab05d5 0x14cc6fb429f9aa2 0x108c24984728543)))) (q (q (q (w 0x330c5b38bce8547 0x33f2155c533067a 0xae62118a9b15ea 0xc9a130c50b04c1) (w 0x35a15dcc250222 0x10a43ae42bf86be 0xb4e2818a3c85a3 0x2d6214fc545053d)) (q (w 0x178a16bc5a116f2 0x330c19342dd8456 0xeb4266433b95f2 0x33cc214840f16fa) (w 0x2b8c27e88fe868f 0xd4619187ff084a 0x2ee21acc3a715b9 0xeb41ac43738702))) (q (q (w 0xe8e01789dc86b3 0x1e821d3c9e30751 0x117a1d4c7930c66 0x31142c843b992e6) (w 0x3b450843bd871e 0x311403843e381e2 0x2a4551838300fa 0xe0e2818b8a80fb)) (q (w 0x101e19480910579 0x10261bb822b0afd 0x14a220ec3fd0745 0x17a2222c52b1a76) (w 0x18a222dcb2b1492 0xef411d4387870e 0x17e41c384728937 0x206c1c3c3270846))))) (q (q (q (q (w 0x8ea256c491071e 0xfbc6928381122a 0x13067098ae88963 0x1356237854f1c49) (w 0x17a42a780ef08f1 0x187c26a44e18bca 0xf404a44d589c2 0x2560e880a0807b)) (q (w 0x25da050c2cd0c25 0x7460898c1b059a 0x138613887f31511 0x12862948a7f0941) (w 0x140e6278a3d1b61 0x50a28ac0231ad9 0x11fc23141438392 0x136457d4519865a))) (q (q (w 0x151626b84d106f6 0xdec38688950999 0x55c0d68ab50d1a 0x12142df45458a8a) (w 0x152e0ec84448a8f 0x15422aec5310ec1 0x6a02cc0590aca 0xc1c290455d8aba)) (q (w 0x1a344b6870d08c6 0x7646d643078d1e 0x270c24d85908ac3 0x18cc3d085050b4e) (w 0x237c2338ac50f26 0x1e3c51984950702 0x24847048dca8937 0x15963c784950a0a)))) (q (q (q (w 0x15943d086310f31 0x1e3c0be849b18fe 0x26c35b449b891e 0x1d8c101827107c2) (w 0x1dc53f878b0e36 0xeec51984951b92 0x125c3cf855b0936 0x1e241d5409b8f2e)) (q (w 0x125c24784950136 0x1d1c2d180ce8137 0x125c04d879b1472 0x383204dc48f1466) (w 0x123c51c8a330b46 0x141451e83a8819f 0x82067c495019e 0xecc3d086ed0c5e))) (q (q (w 0x2e721d4c505147a 0x19141ba890108ce 0x26c2478495092e 0x36c62a40cf819e) (w 0x169c299858d1316 0x123c06787a10f12 0x126c1dd809b0752 0x367c24a8a33092e)) (q (w 0x33e19180f88137 0x3e622984470bd1 0x3842034c34300d1 0x77e0ef807709de) (w 0x4921baccf31479 0x367c6ab81c509e6 0xdd403b409b8136 0x26e04d8d9c86eb)))))) (q (q (q (q (q (w 0x16845df8a550965 0x14cc3848b3e8753 0x125e63d80208757 0x821c3c491070d) (w 0x13fc49b449b93ae 0x16245bd81c48acb 0x15b639e8ba10a6a 0x15b42b7c4ff0389)) (q (w 0x372c6ce456d9b3a 0x16165c980208af7 0x15b62b6856f0af5 0x2bdc6ce833b0249) (w 0x13fc17b863f0f32 0x1e1c1db856d038a 0x26443a456d8f1a 0x1f743eb456f8f02))) (q (q (w 0x1e1c3e387db0fbe 0x48c04b86088af7 0x16364178c270eee 0x377c23f871714b1) (w 0x1ba404b8c53121e 0x163e6bb802719fe 0xa4c07980f709a1 0x248400084f3054a)) (q (w 0x183404986be81ef 0x9c4675409389e6 0x167e04b88c1116a 0x1696089809b0149) (w 0x822d5c1db0ec9 0xc2412345ad8bda 0xc8c1b483a6848f 0x2e5c64a45b58afa)))) (q (q (q (w 0x17fc68f45bd8ba2 0x13e617b84f88b7f 0x28f22e5cbf31021 0x822ecc07719e2) (w 0x14cc50945db8dda 0x178e13f89188bbf 0x84a2f6c0770da9 0x1dc33f421387c2)) (q (w 0xe0e24c8d2b0706 0x10242bf822902a9 0x14cc2e287a68453 0x2e743008a8287c3) (w 0x17ee4c580208be7 0x82214c4290041 0x17fc01042918522 0x179e2f380208bff))) (q (q (w 0x822f2c5e50041 0x17ac01045e98bd2 0x14ce29980208bd7 0x183a300c5d70c15) (w 0x175c29c46038bae 0x17762ee80208a73 0x8221ac5d70869 0x17f401045f78bee)) (q (w 0x108e21180208bfb 0x82212c4250041 0x175c2194427884e 0x10de2eb84368867) (w 0x82217c42f0041 0x175c14a442d885a 0x17e62fc8020852b 0x8229dc5d70a75))))) (q (q (q (q (w 0x175c500460b9442 0x14de2eb85368c1f 0x82309ca630041 0x2c2c010462395de) (w 0x18a65ce80208c4f 0x82315c5d71719 0x2394010462d9746 0x4b609680208c97)) (q (w 0x82335ca610041 0x1724010468b9536 0x1a8e5cf80208b93 0x82352c5d7171d) (w 0x175c33b46ab9192 0x16762ce80208cef 0x82356c5d70f11 0x2bd401046bf9202))) (q (q (w 0x1b363b580208d87 0x8236acaf90041 0x2e8401046ed8e7a 0x58e0b180208ddf) (w 0x8237acb270041 0x2cfc010470b985a 0x1c5664d80208e27 0x8238cccc30041)) (q (w 0x1e9c01046bd8d7a 0x1c865e380208e37 0x82391cbd10041 0x30440104725970e) (w 0x1cbe67a80208e5b 0x8239eccf30041 0x1a7c0104749978a 0xb8617080208d3f)))) (q (q (q (w 0x160a3a6cb610041 0x27ec01045838bae 0x1d7654180208eb3 0x823afc5d71a89) (w 0x371c01047619b92 0x1d962eb8da48ec7 0x26923b4cdeb0041 0x37d4010476b8bae)) (q (w 0x1dfe50d80208ee3 0x354a3c4cdd50041 0x37dc010479b8bae 0x1de03b80208f3b) (w 0x823cfce250041 0x1bfc01047a79b96 0x1eee70880208dff 0x822f0c5e10041))) (q (q (w 0x2ddc01040b98172 0x2fe2eb80be8f87 0x34223eecc7d0041 0x175c6aa47e38bae) (w 0x16662cc80208fdb 0x1c1234ec5d70d39 0x175c06647058bae 0xbae1758020819b)) (q (w 0x82092c1250041 0x45c010423d847a 0x56e0ad8020822f 0x12920e0c1c10041) (w 0x87401044a58bae 0x962eb8024843b 0x8216dc2db0041 0x984010403b8076))))))) (q (q (q (q (q (q (w 0xaae155802084c3 0x82150c2a10041 0x116c010433b8676 0x12b6256802088b7) (w 0x8214fc29f0041 0x297401042b98572 0xa8e15180208fe7 0x821a3c3470041)) (q (w 0xd4401045018a02 0x135626a802086a3 0x1442168c2d10041 0x3e401045118bae) (w 0x77e0ef802081f3 0x821bac3750041 0xe1c01043ab8756 0x175e4038020870f))) (q (q (w 0x822dfc5bf0041 0x177c01045d98bb2 0x17b62f680208bbf 0x821c1c3830041) (w 0x17cc01043e187c2 0xb4e169867e8043 0x17ce445847f112d 0x1f6c3e988f90b81)) (q (w 0x2c740bf819e8b83 0x1fee4bd81b08cff 0x1f62400c1d90b49 0x12d2401c7b70372) (w 0x2a5c3b644b58642 0x202e0ec80a4900f 0xc42407cdab0f8d 0x2adc206420b8416)))) (q (q (q (w 0xe541938125091e 0x1e9c39e8429074a 0x1ea40da87c6881b 0x2b5c41785090e7b) (w 0x201c41745098f16 0x201e3e381b9036e 0x13fc29145098a12 0x34e2284c5090f52)) (q (w 0xbdc1058b49180a 0x1ea2105c5090366 0x1e2a105c20b100e 0x20ba284c20b0e7a) (w 0x14243e381bd09f2 0x82e0d9820b0f16 0x13e6192845502a1 0x17a2284c20b0441))) (q (q (w 0x8d45a7473d81e6 0xfcc1d0423583a6 0x74c11a8abf0a0e 0xfce61d8528846b) (w 0xfca403cc4706e5 0x20460e98e1d102a 0xfca40ac4f500ed 0x7360e684451a16)) (q (w 0xfce50a835b1079 0x260a40bc2750b79 0x92e2d7824b194a 0x205a30cc5ef0c31) (w 0x2e422d7c2f50b5e 0x1fc43e44817972a 0x1eac42288471b7e 0x89c58b47f1802a))))) (q (q (q (q (w 0x342113c455029e 0x15cc1bb85b50166 0x4640f682ed1732 0x34004827f0aba) (w 0x4208cc2f70c42 0xdde0a882cf05aa 0x234080819901da 0xbdc2d78119038e)) (q (w 0x6cc28584ff0a1a 0x11c15a4119801a 0xad613f81ed064e 0x16d63d886410f55) (w 0x3404782b509ee 0x208e13f8992903f 0x20b609386410fe1 0x13dc44588a306ee))) (q (q (w 0x207c15a81b90206 0x353c411808f076e 0x18842d7800d0366 0x1f42310c1190416) (w 0x40c27b8377105a 0x1a643e98785056a 0x16bc411808f0c42 0x3408c8d4f0416)) (q (w 0xfc0aa41198366 0xb54007420b86ae 0xbc46f44377859e 0x1b441bb831102aa) (w 0x188622684550416 0xc9c15a80470321 0x1f4c3c2862103da 0x353c411827f0232)))) (q (q (q (w 0x5520c8c5af0366 0x9042e7800f0456 0xc4432782b105e2 0x6e437d424186ee) (w 0xbc64746218ff2 0x188401f82b5162e 0x6441db8241011e 0x353c13f88230b5e)) (q (w 0x2482047c1190366 0x4a0c8c27f0aba 0xc42009c7f9037e 0x4c1ab800b04f6) (w 0x6440468199020a 0x13fc08c81b302fe 0x16bc04782f70a1a 0x1dc1b5862a82ff))) (q (q (w 0x4c447380cf02aa 0x9ec007810502a2 0x1c1bb8241064e 0x142c08c81b302fe) (w 0x16bc047850d09fe 0x71c27f81908233 0x315c08c808f05ee 0x315a047c08f09fe)) (q (w 0x328c107411989fe 0x16d40da8d5682a3 0x1fb20bfc3b709e6 0x4640bfc17f09fe) (w 0x5fc2798c568323 0xad63c287d28483 0x5fe0bf81910482 0x6466a784f30fd9)))))) (q (q (q (q (q (w 0x5fa120c64118e9 0x222a0bfc191151e 0x1d920c8c7b10372 0x18ec3d5450b8372) (w 0x10f4336450b8a16 0x10f64b983dd01ba 0x16143ce80ef0e91 0xf5455740ef8dde)) (q (w 0x55c29983951392 0x23cc41b439589a2 0x124455483d507ba 0x1d841c28589105e) (w 0xcfc1a488290a6a 0x142423c8a350652 0x1e9c1bd80ef0852 0x88219fc72108f6))) (q (q (w 0x20a459b8837156e 0x11ec3d3838b070a 0x2ef41f9882f0e42 0x6ac346870d0012) (w 0xcfc08685090f8e 0x124621484d102ae 0x20a458c8b37106d 0xe544e48c1d096a)) (q (w 0x2abc1ea84910a6a 0xfcc346882f0e1a 0x4a43e38bbd0356 0x1c8423d833f021a) (w 0x3bc284800905a2 0xb4621484d102ae 0x20a456c855f1011 0xd9c227832706fe)))) (q (q (q (w 0x11e43f985e90652 0x1fa407680f30f8e 0xdec0ab806d05a2 0x10a428487a709a2) (w 0xb444c1822085a3 0x13fc40787a8867f 0x2cdc38b890f0442 0x11ec4148597105e)) (q (w 0x43424e878b0a12 0xb4419f83211806 0xcfe41b88250852 0x8821b3cbaf0f8d) (w 0x6ac0868c0309f6 0x243c21481570f8e 0x165c417851d0e2e 0xb4426c847b0a12))) (q (q (w 0x136413e8ada872b 0x1cbc305837b0f8e 0x165c41788cf072a 0x9f619f882905a2) (w 0x243c2648ba50e91 0x165c417851d0e2e 0xb4426c847b0a12 0x6b43e3433f8122)) (q (w 0x24419f860b02ae 0x1c5c48788cf07d2 0x14242cb882f0a3a 0x9f416884d908f6) (w 0x2d141ea836684fb 0x14d44178a1102ae 0x14243668b15147a 0xb4426c80ef0852))))) (q (q (q (q (w 0x9f43f9810d0e42 0x24cc53c882e867f 0x1c3431a883d09e6 0x1f1c3d48a9d0d1a) (w 0x3b43f482db104a 0x1c8416884d90a12 0x252c41487f3021a 0xcfc07785330982)) (q (w 0x2022076c42904fa 0x182c1bd87c707ce 0x1aac194850901da 0x20a413e87f3021a) (w 0x260c2b140ed867e 0x1aac0778535067a 0x3b607682d104fa 0xb4c3d48dcf0ed9))) (q (q (w 0x261213ec50907e6 0x1f9c20d82d1804e 0x3b400a8509104e 0xb6e1ee8517104a) (w 0x126c38689850771 0xe6c37a841f192e 0x1bf41be8399063a 0x2ea41bd80570dd6)) (q (w 0x209c3f388cd0782 0x3b400a84b70a12 0xf742dd85170b02 0xb4459b40578a66) (w 0x20cc02b898d0e1a 0x145c076850905b6 0x150410d8ac080af 0x16637f8c3500b2)))) (q (q (q (w 0x27c5d6896f0359 0x1a6c55c86690dee 0x27e08e81210dbe 0x138c1938be91079) (w 0xe7c1ea809f0872 0x20c433983d90a42 0x12dc28488270fce 0x14cc38480ed002a)) (q (w 0x172440b8326813f 0x48629987090b42 0x188c2ac83230e35 0x1d742f781210c2e) (w 0x25cc470845f0832 0x261404f870d0e1e 0x14cc1d580591076 0x145c1dd80ed002a))) (q (q (w 0x17dc5df894280b3 0x6a04fc5a10e5a 0x106c1ea83df15be 0x20cc110809f130a) (w 0x145c02b883700b2 0x209428488270fce 0x15e0768015023a 0x29402cc1d90a05)) (q (w 0x9f441b409f81da 0x209402b882f013e 0x1b9202bc0ed014a 0x2cac32c409f89e6) (w 0x1d742f384c5085e 0x246c2ca85ef0d46 0x27c41783dd040e 0x8843a6883b0d7e))))))))) (q (q (q (q (q (q (q (q (w 0x11740528509106e 0x20cc32585590a66 0xca40768015065a 0x2d94392409f80ae) (w 0x1c242b38327084a 0x20cc299864b013e 0x5402b8329065a 0x1cac5c1405781da)) (q (w 0x305c15d87ec813f 0x106020814a823b 0x1184103c9750c39 0x33c48682a88437) (w 0x2a042128326819f 0x27a41d186050a72 0x111213ec02f0aae 0x75c29342d189ea))) (q (q (w 0x256c2a542db87f6 0x3c409880b10746 0x2fd416c8a6a863b 0x10cc19184170162) (w 0xbc302831d0746 0xcfe0788131006e 0xc8c19f83fd1485 0x2fd41d184330c1e)) (q (w 0xdc01786050162 0x1dea19fc0f10262 0x1e0a1b3c7d9131e 0x158c31883958b3e) (w 0xc9c1b7830a8733 0x1814058833f084a 0x4c401780370746 0x370c463430b81e2)))) (q (q (q (w 0xa1614281ae867f 0x43418e87d30eee 0x1e021d5c717121e 0xeac23f87df050a) (w 0x1c34487897308c2 0x106400a830b0e2e 0x11fc6ef4285821a 0xeac2908dde8757)) (q (w 0x27a400a828519fe 0xdc1d183d5063a 0xc2c0788131005e 0x2341288310850b) (w 0x1af2046c56505ee 0x4f4219808d1ace 0x95c08281070276 0x2c414281b31a9e))) (q (q (w 0x181418e8029000e 0x14d41e984c50996 0x4c4017803713d2 0x1092046c30b01e2) (w 0x27a4046890b182e 0x4c401780370746 0xdc01a827d01e2 0x97a046c0f10262)) (q (w 0x22b4101825184e2 0x95e45b88350ef6 0x2340588c810a95 0x105c1d1427d81e2) (w 0xc94191813104fa 0x9f6078808d0862 0x10c422489f51105 0x3c40468c8104fa))))) (q (q (q (q (w 0xa161cb83d284fb 0x9f40178037000e 0x23421883250262 0x30dc105427d81e2) (w 0xe5c224844b025e 0xf4c0038431064a 0x2c413e802f006e 0x3c4098808d15fe)) (q (w 0x222c31988a48417 0x1efc0e481548617 0xcfc10d853d058e 0x72631989bb118e) (w 0x156c09789450435 0x724447889708fe 0x2302097c015021a 0xc2c09788930c66))) (q (q (w 0x125c62b820b1486 0x1c20c83d3072e 0xbc0148037006a 0x112c1928323086e) (w 0xb6c20e84310892 0x23413e8aff1902 0xa607881310162 0x255c4f982eb0af1)) (q (w 0xc9c319804706f2 0x7bc0f581f103e6 0x237c09587f703ce 0x242c071806913da) (w 0x108c236846901e2 0xf1c6c340378052 0x1dc42c98b3b0af2 0x1a60f381ef03d6)))) (q (q (q (w 0x2362c885a91105 0x224c4e781bf04a1 0x1fd2058c7d10eea 0x6bc4d78691165e) (w 0x4be0df8da081c7 0x1ada071c09101c6 0x1f7c0e4c2030ab6 0x38c3e387d70fb6)) (q (w 0xddc11640e38122 0x23400780e304d2 0x16541d7832706de 0x164405b821107aa) (w 0xe3c0678067079a 0x2e9a034c42300d2 0x258c2c8408d8a66 0x267446e838f06e2))) (q (q (w 0x232c35b40e3815a 0x1a444f88db184e 0x267407180cf07aa 0x3c408680b7015a) (w 0x4a404680370846 0x244014846908da 0xc9c16c8c7080d3 0x27ac2c885dd075e)) (q (w 0x2b44ce88dd071e 0xdc23680690846 0x2f82034c0290252 0x271467483771b1a) (w 0xf342c885dd1b16 0xe3c4f580cf00ce 0x1a40fb81f903e6 0x4a401b842301e2)))))) (q (q (q (q (q (w 0x335a034c02908da 0x4a403483d3071e 0x1a6014846d01e2 0x172c24086410161) (w 0xdc08680b7038e 0x11b44f18035092e 0x1a409589030846 0x1fb4014846901e2)) (q (w 0x1a60e5819a806f 0x1e4a009c0130da1 0x1702067c7d1037a 0x243c4dc81af189a) (w 0x182428f87170e22 0x7d44e284ff1a9e 0x13642ca81fd041e 0x2dc26985911502))) (q (q (w 0x19403383350a6e 0x27a4048838b0046 0x164a071ca6507aa 0x242c07181e703d6) (w 0xe2c532802f0552 0xdc214842113d2 0xa423680f1021a 0xa460b8428806f)) (q (w 0xde01b8921006e 0x38e210817d07a1 0x38c1e883ed0509 0x2b41fd8acc81c7) (w 0x3c4071802f0256 0xdc014846d08d2 0xe840eb80ac81c7 0x4ac014846d11be)))) (q (q (q (w 0x3c401b80e3005e 0x75c1fd80ac83af 0x108a017c037005e 0x27a41e8817d0fda) (w 0xa423680e3005e 0x111c0be402f806e 0x38e0ec854b0a5a 0x3c401780070256)) (q (w 0xa60148469006e 0xa4a017c4c51901 0xde0008d7b054a 0x3c62358493120d) (w 0x75e1c6817709ad 0x11ba105c0290e01 0x116c0cc421b8052 0xc9c256810700d2))) (q (q (w 0x1fb43cf85351a4a 0x72c033806500ba 0x220a128cb1503ae 0xf3c4f187ed025a) (w 0x214a128c1d704a2 0x75c3f6427d9352 0x359c2f442858052 0x115409c81050c22)) (q (w 0x220a152c19f0332 0x18408442db85ee 0x68c14980f880c3 0x7744e2810703f2) (w 0x194551806b0b22 0xeb41de410980c2 0xa940cf83870766 0x1e7c29a80610212))))) (q (q (q (q (w 0x2fea030c029162a 0xb6c0308b85025a 0x944142879f0a6a 0x75c1058b150396) (w 0x1c098812b0052 0x14d4142879e80c3 0xa458a8061071e 0x116a030c0070262)) (q (w 0x72c0cc80690fda 0x3c2084c08103ae 0x127c473810900ca 0x4c40148061027a) (w 0x17a2030c0070256 0x5ec17b8b2b148e 0x72c0bb87ed00ee 0xb6a084c493093e))) (q (q (w 0x2040e58199135a 0x4f408488e7025b 0x1c095813108d2 0x13f439f410980c2) (w 0xc4417b88830842 0x72c0248223064e 0x4ac09f8131025a 0x180415b412d800e)) (q (w 0x4f6355829509fe 0xa020ebc43500ed 0x2eec0cc807f00f2 0x72c09f812d1b1a) (w 0xdda096c0070256 0x72c09681551496 0x4b608480070256 0x35ea128c7ed00ed)))) (q (q (q (w 0x1c412885650722 0x9246b480af033e 0x1c60e5831100fe 0x37c40318bff0549) (w 0x940e584290c16 0xc44082800f044a 0x1a9a031c1cb0276 0x37cc0198d830406)) (q (w 0xca419e85231ba6 0x104c159832706f2 0x1dc0cf85290102 0x2dc62c80630fda) (w 0x1c40078651044a 0x1840e581310622 0x41409c813b0212 0x1c095812d020e))) (q (q (w 0x45d9888280c7 0x65c59582f700e3 0xb6a031c12d00c6 0x7246f9412d82ee) (w 0x1d6209cc0331ba6 0x148c09c89210fda 0x9a405b8c590566 0x63429481c98622)) (q (w 0x1944188822302aa 0x6820c6c1cb05aa 0x6860bb813b04a2 0x14a4527851103bd) (w 0x362c09c81a10392 0x2dc0e582690502 0x1b40bb806b031a 0x4ec128817a8273))))))) (q (q (q (q (q (q (w 0x68409c83108343 0x18c0bb812d0396 0x4c409580610212 0x18c0bb8523000e) (w 0x4e603080b718b2 0x4e41ea852d0565 0x4ac03081090396 0x11440074139800e)) (q (w 0x72c1888d69018e 0x4fc18280c88393 0x9265c2888283bf 0x32c082804702f6) (w 0x77c6b481c9001e 0x17c03281cb0272 0x5dc035812d031a 0x184084806300da))) (q (q (w 0x24f2031c0070256 0x12419340cb8ae2 0x844260822d0846 0x103a084c8e70f86) (w 0x1a92096c049008a 0x65c10883271766 0x4b40aa822d020e 0x174c2d188e70212)) (q (w 0x25240038a8d0b6e 0xb5413d831105ee 0x112c0aa41098396 0x4b6473832715d2) (w 0x8ac096874700e1 0x32c08485690ae6 0x9ec149831105ee 0x1c60e581f705aa)))) (q (q (q (w 0x68c29d817700ed 0x15f40408ba70332 0x295c24f88e7093a 0x1c16e85c708a2) (w 0x2040d140cb820a 0x13422888e70352 0x75a026c105000e 0x5541b5846f027a)) (q (w 0xc84191849d19ca 0x414065893d009a 0x363413f8275001e 0x682026cbbb0396) (w 0xddc03f819902ee 0x1c45dd804d0276 0x4ac0e5806100c6 0x7c2026c0070262))) (q (q (w 0x9d40ac40618252 0x4d415f813680c7 0x119c6244071873e 0x2164091831680ff) (w 0x2c540148d808103 0x13f40ba819c8197 0x14cc5f5833a8213 0x4b661282a88257)) (q (w 0x4b2098c5af1af1 0x4b61c580cb0686 0x4b406587ed0255 0x23fc40d84fc8257) (w 0x2eba09cc4290716 0x5e209eca2d021a 0x23fc55184b10aaa 0x4e621481391422))))) (q (q (q (q (w 0x27920acc5590c31 0x216a0c6c3190626 0x9543e541978c82 0x63439386f30343) (w 0x65c077853310ba 0x20fc40683150626 0x20fc31d86dd10be 0x6a631d883e832f)) (q (w 0x6820e4c0810f95 0x65c0e487030de2 0x65e40683150626 0x216c0d0c5330a29) (w 0x63442f864110ba 0x20fc40686dd0352 0x1c0c47d819710ae 0x27dc08886cc831b))) (q (q (w 0x216c088c4290716 0x20431a864110c6 0x1b740d4818d10be 0x20fc0cb88570f96) (w 0x6361c28bb88103 0x4f626c83d50279 0x65e06588cf12bd 0xd0c065848f120d)) (q (w 0x20604088268353 0x72629980090e49 0x1c542f085c50d7d 0x192c29983230d16) (w 0x2f5c1a0874e83bf 0xaac19386bf07fe 0x77c21881a900ee 0x14cc607864b0392)))) (q (q (q (w 0x1cd20d4c0070012 0x17e430f8327074a 0x6a40b1856b0076 0x125c325821f0a66) (w 0x10c4392403b811a 0xce419e8393001a 0x14cc59d8759064e 0x17842cc408d8076)) (q (w 0x6a6299808d0d16 0xe40f2838f0e35 0x16e40fa89ab0afe 0x1c1a540398a66) (w 0x108c01c8a0f0726 0xcec3ac85fb084e 0x19ac191803b1676 0xe60d48533011a))) (q (q (w 0xe40d4c5330e49 0xe4c1e287148073 0x2cec3ac8039001a 0xe6299808d0076) (w 0x19ac01c85fd1251 0x14cc59d833b011a 0x14a41b28b048073 0x1dc2ce408d8a4a)) (q (w 0x236046866b0c92 0xc9c28285fd0eb5 0x14cc046833912ba 0xec2d3833b0b42) (w 0x7260be8772811b 0x30a20efc4671995 0x2ca432b421f8672 0x1a8c0e4821f0bb6)))))) (q (q (q (q (q (w 0xec299808d0c4e 0x2bcc30f871a811b 0x14cc0ef85e50c52 0x77e292808d0076) (w 0x87c56785db0642 0x1a8c01d85330392 0x2b3c1e285248393 0x72419286c30cd6)) (q (w 0x72601d85330d46 0xf8210fc5330e29 0x1bd4507821f0e46 0xc8c19286c30cd6) (w 0x7242c5808d0a66 0x7dc4d1421f8072 0x77a115c2930a66 0x72419383b3075e))) (q (q (w 0x333c64241df843e 0xc845e783690dea 0x162c046803b0a66 0xe610f80390392) (w 0x14cc19383af100d 0x87c0e4803903be 0xee0f685d08073 0x23629f84e70e65)) (q (w 0x7262698b0702f1 0xe2c28a8a250a6d 0x305c3f680b71a26 0x349a0efc0910c76) (w 0x87e60b87ed0b4e 0xf6a12ac38b0c15 0xa1604084dd09b6 0xf0c25f84c30be9)))) (q (q (q (w 0x28ca122c0a7048a 0x26ec30e42a594fe 0x22d406e88c10e96 0xf5420582cd0872) (w 0x21dc193847b0e26 0x294c294852b118e 0x8c453f875f1af6 0x22943c184f50386)) (q (w 0x20143f081bd0376 0x20444484b70366 0x2543c140dd9b4e 0x369c0de81bb114a) (w 0x220c06e81c38fc2 0x4945628a3281bb 0x5642f342318852 0x7f400085330fba))) (q (q (w 0x238416082c30506 0x27dc6bd4159929a 0x3cc1a481e900da 0x10a43a48a6f08f2) (w 0xcea036c9210002 0xafe29987f3154a 0xbae193833b1825 0x1dcc2d180630bbd)) (q (w 0x18e29986bf0b46 0x10a4031861f02c5 0xcec6c2864b08f2 0xd2460782ab0daa) (w 0x18e29980070d42 0x284c190881919a5 0x169c35183810bda 0x14cc31682bf05d6))))) (q (q (q (q (w 0x10b415c862882c7 0x8aa155c533001a 0x3482115c2930946 0xc8411586bd03ee) (w 0x14cc392842305d6 0x11ca115c0630556 0xcec17582b98846 0xafc2d1822a857f)) (q (w 0xaac0f3806f0d46 0x14cc15f8b3b00c6 0x119c0e0811680df 0x341c48ba70e4a) (w 0x1bc29982bf00c6 0x7d4263411782c6 0x16b43ee8291041e 0x45c0f3842d09aa))) (q (q (w 0xafc59d806300de 0x6aa037c1630a66 0x45e04081af02d6 0x1d720b1c2d716e1) (w 0x1482010c0210bfe 0x58c1f2416b88fe 0x706485833082c7 0x18c01a8349092d)) (q (w 0x227c169877c806b 0x1f6c6d481b9036e 0x101c53240638f72 0xf403a41e78ffe) (w 0x5f4208403d8102 0x293c62085f90802 0x12ac16c826b0a5a 0xd74142407583b2)))) (q (q (q (w 0x187428e84df0536 0x1a34470870d0c36 0x6ac5578aab0d1e 0x160408004841f) (w 0x13b2115c0810cd1 0x204369426b8102 0xa46040831e850b 0x196a155c0810d35)) (q (w 0x20432f42bf8102 0x4ce040813285af 0x782175c0810915 0x2040b941e18102) (w 0xc2e04086ae82e7 0x106a06bc08101ad 0x20421e43138102 0x1c60408070862b))) (q (q (w 0x132040c3291575 0xedc15a404d801a 0x75e0eb8c80856b 0x28f218bc3390dad) (w 0x248c3a84319943e 0x2a243b6431d8246 0x2f6a18fc837105e 0x16343e94321871a)) (q (w 0x48c3ef4323816e 0x1194312898508fe 0x541948c3d08be 0x1f5c4f787de864b) (w 0x353a198c7db0ece 0x98a19ac4f309fe 0xce610a8489037e 0x1740548d4f0aca)))))))) (q (q (q (q (q (q (w 0x2c321a0c1b30642 0x66c5a788110896 0xe3416884f5099e 0xd040d9832100ba) (w 0x256c278856080bb 0x1740cdc7a30a96 0x17619080a90682 0xb4651e895b062d)) (q (w 0x256c27885610f45 0x382c295431789ea 0x1741a08317099e 0xc84054838d0366) (w 0x294556857a80bb 0x1fc25484a7148a 0x1fe20c801508f6 0x2dc405839904ad))) (q (q (w 0x29145328d3d04af 0x256c02e80a9071a 0xc845b982d109e6 0x189405d883a862f) (w 0x14bc2ee859504e2 0x1644419876d106e 0x122412b82bd0046 0x5427980670152)) (q (w 0x3427784330832 0x14b418b83690652 0x24402e82d100fe 0x1c1c680b70642) (w 0x91c5b98a3d12b6 0x1fc296831706d2 0x17404880b7071a 0x2dcc168895b147a)))) (q (q (q (w 0xe3426b8321000e 0x2dcc51e895b145e 0x8c60b407f871a 0x182c26981970a6e) (w 0xca45b140bb871a 0x32a44c1858f057a 0x24405b8d7b1a72 0x1fc02e83210152)) (q (w 0x106426980bb002a 0x13820cbc38d09ae 0x1f6c3b387d70406 0x2b2c19242478f8e) (w 0xaa4194854d0e4e 0x1f4c3eb82470406 0x19ca123c0b70f8e 0x189441d898506da))) (q (q (w 0xaa40f38329187a 0xaec123801513c6 0x8c29785dd0766 0x65c03385910eb2) (w 0x106426984d9088e 0x2ec006869d09ae 0x244054805d00fe 0x95e003838d0642)) (q (w 0x79c62983d512a1 0xfac1388c3e8553 0xaa43b68837063e 0x165400a80b704ae) (w 0x17741d982bb048e 0x16443ac80230a5e 0x1364223819700ce 0x1a7426b841909a6))))) (q (q (q (q (w 0x17403f80bb001a 0xe3419080910152 0x278c0f34257800e 0x91c12b882f0646) (w 0x14bc2ee83b30576 0x65c01185910eb2 0x1a7420c84d9088e 0x2ec00a84d709a6)) (q (w 0x2a4033805d00fe 0x3400383210122 0x25c3fd405d871a 0x122409e8777184e) (w 0x7e44e28d1d1a9e 0x300c1418293021a 0x10a458784f701f2 0x7741d780ed0f4e))) (q (q (w 0x164410c8a3b0a6e 0x2dc1c6800d0046 0x1940bb806b02ae 0x305c077402380ba) (w 0x1941c680070cba 0x8e011853500ba 0xaec0dc895d108d 0x305c3af821f0f56)) (q (w 0x5dc0d9806b0c76 0x24c42f4406780ba 0x1094398845309f2 0x346a782b514ee) (w 0x194512897d02ee 0xe343ac81b3000e 0x1fe011805d00d6 0x5dc03f83fb0335)))) (q (q (q (w 0xe3402e8065079e 0x1fc033820480ff 0x8143ac8ca880cf 0xe3402e802300d6) (w 0x14041d58ab280ff 0x35ec69c802719fe 0xf3c03581570eb2 0xf4c1948a25002a)) (q (w 0x174032838d0046 0x305c054c07f00ce 0x13645d782628177 0x10644fb88ff161e) (w 0x23440ab8123063a 0xf3c1ea83d30652 0x289400a807f00ce 0x2ec035859103ba))) (q (q (w 0x8c02e8065071a 0x3642011c0a9094a 0x8c0f580231a2e 0x10a4268405d960e) (w 0xa3415f82aa80cb 0x12c2033c2c10be2 0x1fe1f785a3077a 0x2a6294895b0a59)) (q (w 0x35a05dcb6315d5 0x14841af801709ba 0x251c09b81350a3a 0x2aac02a86c90d0a) (w 0x44c0de810f0582 0x5c0b7807081af 0x6ac497851d0a42 0x1a143388947026e)))))) (q (q (q (w 0x181a00bc113037a 0x36422180ff0cfa 0x36614d81bd026a 0x13741ae80670615) (w 0x1474290816f003a 0x1a3438b81ab125e 0xa6c06c86810d0e 0x1b244ec861d0586)) (q (w 0x44c06b80170ea6 0x1e3a00bc48d037a 0x17200ec875059a 0x68a02ecd1b0716) (w 0x1512033c08505f6 0x11fc52640d987ba 0x43e35a883681ff 0x5be16681131555))) (q (q (w 0xc9a0cbc53d002d 0x307c3e4419b820e 0x79e012878483bb 0x32a43d3858901dd) (w 0x1e1408c865718ae 0x6f424481bd03ce 0x79c17b848883cf 0x355a0f3c1bd0f0a)) (q (w 0x79e28b81e70ada 0x120204dc09b0f29 0x79c6ef421f8852 0x1e9c6f380ee848f) (w 0x98c24082f709fe 0x2540f38247004a 0x12b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(2,1805962143481282566),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,8264798949741574537249),(10,1753174),(11,164713282907300581937537245383196120678425),(13,1139543212648169648),(14,9150512885651294593079),(16,9150643533480057020530),(17,14698537099),(18,1286259),(19,249),(20,14161666199),(21,129208119345182),(23,995413179554685074),(25,1785976),(26,1058472920454586482),(27,15705276562),(28,1058472921126355058),(29,1085497266796888209),(30,203543699298621527954084307097896719574600089744842766),(32,55616823422429918951276679),(37,871610736541923756916582121486),(38,10537328779),(39,515043206896254627164032450700),(40,65289410557456870878118033),(41,16912711708),(43,71032472089717540651261975),(44,132506252435609),(46,1058466873409667279),(48,7932879158553416450186),(49,1080984317562060833),(50,990912328974418034),(51,76472675437228434505498769),(52,8117274542246364086412),(54,1053969320827338866),(55,1058472920454709362),(56,25577393817150391245278141298661327990851740188678),(57,279803768244540444497489870862),(58,1121528263711334514),(59,995415378846400626),(62,936862535705043083),(63,132506923425997),(64,1612413474523897894),(65,119858848432296),(68,62871706577759590912499848),(70,20605488376131206670254114306252963874),(71,1139543211910078497),(73,1139543211977171104),(74,968360241749172257),(77,118207701319704),(79,1000369195234265582234898202696),(80,299605367821352953635194265625),(82,14362542103),(84,1013430327178813600),(87,13825605775),(88,594280740135039360945185218582),(90,1139543212648169641),(91,46),(92,8043744285425212391538),(93,72846267097939997529555142),(94,1058466322848489614),(95,15101304947),(98,626468692313877894762253312090),(101,127008090284239),(102,9335169517714377220211),(103,981868288160776225),(107,16617317566374688207582504735411003417),(108,542281209981927381692559122446),(109,1139539913509404845),(110,1134975279509544985),(113,1013428677575827609),(114,1080917242319331386),(115,534854176828936409132123234440),(117,954879131560116373),(118,120410952581174),(119,124259512541298),(120,8006855315719552426126),(123,16980459745),(124,121510330515570),(127,10588976087196347531296),(132,66196068168295132548989075),(133,534854175943384603354314457224),(135,131949113770035),(136,9335110967620418527346),(138,12618117929806504124441),(139,1002817873374779577945752330262),(140,139103053258782),(142,119310904819827),(144,9335137998015349612658),(146,8670960626972531286130),(149,1085496718316462287),(150,8892389116448727556303),(151,981863890113798175),(152,139104396075234),(153,7626493056676983223126425174900808),(156,72846451587902581119770738),(158,547234484875516184432147161114),(161,4462667441651053929332178511077516),(163,139104060399773),(168,103365301502086),(172,127247965455200005283831830),(173,139102986346610),(175,119857236664347),(176,195611453197918226425913270294),(177,9335137998015014060238),(178,7600743172038122463310),(179,1589895470011703334),(181,12987052816778589241376),(183,36572035410388216220696601),(185,222846737750257574251306500102),(189,66498963705985443386523794),(190,123709286916303),(191,9335065932719696273441),(193,76473708761182573486997692),(194,15237276345301798739990),(195,76473561115163589048770715),(196,4464630027627306311705),(198,1058470171944525962),(199,299615645461810701747874029590),(200,8265123215508592926751),(203,1349331213576606441509311971199831818195116054),(205,918844285683703957),(208,1058472920723611762),(212,1058472920119132274),(224,1058462474557333643),(225,1135025311919120409),(226,16912678936),(227,123155504037921),(228,990912328102019210),(230,123708950945945),(231,1040445326866129038),(232,36572035410387666330664985),(235,8154442781860782784658),(238,85768417001505),(239,14429347855),(240,247605841542286926641138581510),(242,91819019944070),(243,118207701327905),(244,98416089710726),(245,124804368777350),(246,132505379938449),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,194621209395299),(256,11437526317883373985814),(258,942110),(259,1544801199621603384),(260,12027736546106405347334),(261,972895730905194647),(263,1349350269887736214376938461898709597021224982),(264,15436406918),(265,34155954825249060334985233),(266,16912613392),(267,1134986279256711183),(268,1058466322915647630),(269,972895730905170071),(270,1139547609419292786),(271,1008924528191881312),(272,2064438),(275,4482947376886669760739649415938182),(276,614090803631881119930512515220),(277,1841990940500246534),(280,8670983145520625279090),(282,123709488226461),(283,10994736881380184383498),(284,9187564043226247004313),(285,11544125578),(286,76473450479738444485828722),(288,98967590600795),(290,27506272485524495810158614),(292,121510666240157),(293,139104395944109),(294,132506252288153),(295,1058470170803470504),(296,121510666363086),(297,129206643695786),(298,8670956121173276180594),(301,4665484090702197206913035079639062),(303,14508844000472858901004305),(304,1139527816330846322),(305,16913268832),(309,307039356319764441765379637276),(315,1085466478122246202),(318,108208010949533258513596454),(322,1787984033285242952),(327,11289920815357093109778),(328,1805998431794724936),(329,12081062034),(330,12013682803),(331,279803768576604378913216659487),(334,66196141712057802028720186),(335,1139547609688113266),(336,1058472916428152946),(337,968391028141899890),(338,1013430877001801873),(341,1747451636638908488),(342,118761685377159),(343,255045269985458178479815516191),(344,121508719665298),(345,1080987069696835665),(346,123155772538913),(348,972895731307430002),(349,1058466323519627468),(361,123709756219537),(363,1769933346462318598),(365,14631280797),(366,128102769434758),(367,16913121358),(368,9335174000970690699378),(372,1085497268072161425),(373,14942425704640249831496),(374,1085494517279621265),(387,710640149700285549333606301718),(389,34456525915544701768908806),(391,86446239531406310368337942),(393,155185875094005305429377127042839549837335),(394,562165912425303196434723922727003249827874),(396,8302030249097900449942),(407,1035907082286850064),(408,911198831170329051800814346270),(409,113804889874447),(410,1139532216457625633),(412,138553498664993),(413,1058472920589369458),(415,9298276029016866521177),(419,67707926540712351242518642),(422,8486470663288824971398),(424,71032472535644278411550834),(426,1035951069798907937),(427,101716369547399),(428,121509928083591),(429,16980385949),(432,1013430323420307610),(435,86446829827249105673650198),(441,1058470171139219594),(442,8302030246898474532978),(446,12175328519691929477130),(449,8302003195060381950066),(458,41875550215025670373192976943171231766),(462,13245271208861257801798),(464,1013428127618662560),(465,114363102060679),(467,614091105900292572029103235270),(468,76473708761182572614697112),(472,14352192947974392348747),(491,139102785249468),(492,12987052816778052313120),(497,1058466322848080019),(500,995414828620832910),(505,15100780598),(506,9335137998014544224463),(513,1013430326641533073),(514,1085491220087267537),(516,136355549880457),(518,76472675644424257424441458),(522,932325396946477086),(527,12470512453668838203410),(529,118211795902578),(530,120410819158130),(532,120410953375858),(534,118211661160562),(535,120410684416114),(538,981901281160478835),(544,8523382168583599734931),(555,981868287690530839),(556,1135030261869674529),(568,7933045819780329840787),(574,13208413754460270772294),(576,15034171488),(577,542278793642921171429886263318),(579,8855486617253091852491),(580,2064414),(587,1058472919313989746),(592,1121520017038639249),(594,942134),(599,15704752156),(602,1117015867454496920),(606,436899197472727065),(629,119857170497679),(638,121510733349021),(641,1085491219952566425),(642,139103322218696),(644,442401),(645,1008892086155747359),(647,41875225666782005104206695762565955729),(649,9298172442926029996188),(650,129207784661199),(652,103367622153040725921095702),(653,4482848325663525781442146834940040),(657,1785910),(664,1139543212648112304),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(674,542281209391555010140188172302),(675,12618117929805699014681),(677,123709823770777),(680,8560329705974331482318),(686,1139543212648005808),(688,123709018439833),(695,9150512881256066441231),(698,138544974929949),(705,8302021239149329752179),(706,1017933926738837618),(707,16913317990),(715,1013431426891849943),(717,111611974123661),(718,9003029041347177382002),(722,1013393482733314071),(725,1013398437313609744),(726,124258908258418),(727,16980517037),(728,64986551913254707258335368),(734,1139543212715114672),(735,1139542662825025650),(740,1139540462795399282),(742,64987289796530653948436616),(747,1139540460714762354),(748,8597196169775274377330),(750,134705409843314),(751,1062978720179257458),(753,132506990534801),(756,134154512908402),(757,1099002567986659442),(761,9150593986729276547159),(767,139104664068210),(769,1117027411990839411),(773,986406529451376754),(774,1139543211977072800),(777,1017933926604423282),(785,9298276030116244635762),(787,1139540463198052466),(788,76171477279255118197964914),(790,1139534964968824946),(796,63774084003459423694700566),(798,132506722099345),(801,9335137998014946705584),(805,1058473471284658290),(806,1008919572671488015),(808,103365435662481),(816,76473708761182573151494313),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,1080977167783157775),(823,1400676665629884454),(825,12987052816778924843040),(826,3481873),(827,981902930294153331),(828,1139531116678127770),(829,1950076232918056982),(831,66498963705985443386458250),(833,3449113),(834,3514649),(836,1292558934397468686),(838,3383583),(841,1950076232918024206),(842,66497856833787026402918545),(843,4462672361673624434188937089769486),(847,1139547609419415666),(851,299615645461855750389538013198),(852,3186987),(853,986407080079966322),(854,76473708734155476956676211),(856,14206428078128464511811598),(857,3481903),(859,34155991687194967395319822),(860,3186995),(861,1135006073687965820),(862,9298276030114096889970),(863,74962256311735308865028210),(864,3383607),(866,16624574905800796888285198),(869,3547447),(871,13872496542762075086873),(876,9298240006267967611082),(877,129206173384803),(880,1035926881885814886),(884,15704653840),(886,990912325082046578),(888,3481935),(898,1679475),(900,1085496717980950733),(901,9335038901779036323954),(905,71032915275520298536501362),(908,1058472920589344882),(913,124259244089458),(914,124258907996274),(919,1049459124130234482),(920,1053963273782313099),(925,118207567044679),(926,1098993768202395762),(927,990912328639283339),(928,118210990121095),(929,14757953769650516557876),(930,1117010365533331514),(932,986406526230118514),(936,10551929453568162258970),(939,9335110970919221928151),(940,1058472919582457970),(943,2064499),(944,581901340000777810079152406642),(945,76170628638939238846660722),(946,15033327712),(948,1139528917520367730),(949,9335169526511544582259),(959,8302003222002040750194),(964,9335151508810808754290),(968,10551893420373096783894),(973,1117015867252432985),(977,85772108693537),(978,76473708761179823500034248),(979,990912328974811250),(983,1035941169831927838),(989,69823546729544850863652978),(990,9335169515515353694236),(999,1139539912234213546),(1006,1058473471284396146),(1009,1135043461982658675),(1010,1040449725315375251),(1014,1785971),(1015,927821796849270862),(1016,67707889642691461432950839),(1017,986407080079573106),(1018,1080990361922691111),(1021,16624574865262352122691598),(1023,1058466322848104590),(1024,1013398430535639063),(1025,1053928081825996833),(1033,108202698242195238399959087),(1034,8302030246898272804978),(1038,1058459725644046478),(1040,34155991763778151293124625),(1045,1139543212647907409),(1079,15705161806),(1084,981902372550991895),(1086,31435871654537908059422734),(1089,2064602),(1091,810742502202146832),(1094,31131869222130632009891854),(1127,14832836817),(1130,3383655),(1132,1364647868610920486),(1133,9150621011627119288416),(1136,3449209),(1139,119311441690777),(1140,1135033563759697991),(1142,13872496542763753201752),(1143,2892063),(1145,9150670557827942711496),(1146,36573843430029008950460454),(1147,36574286196931022469922886),(1150,4464580488031405129753),(1151,1058466873409683663),(1156,10551893420373029634070),(1157,116562259992721),(1159,3547423),(1160,11142297321521979711530),(1161,83569393745953),(1163,14631002247),(1164,1085497266461343889),(1166,1139543212648267933),(1168,1917146),(1171,118211527385238),(1173,5608458783280471924752),(1176,12416606354),(1177,1139543212648366288),(1178,7490080713748104462364),(1180,1040449725315334286),(1181,1013430877135569050),(1184,103914385932346),(1187,3514721),(1190,3449143),(1191,15532703475857474396182),(1193,707150362641645626),(1194,10551974491763392094230),(1196,116009685147786),(1197,1013431426891784399),(1198,1139534415280070816),(1199,1040449725382910154),(1202,36574286156372784414244886),(1203,2810167),(1204,10551893412126692392977),(1206,3449175),(1207,2810143),(1208,26599578080260235488083990),(1209,3383639),(1212,15436406927),(1215,3547439),(1217,139103053766856),(1218,1117015867252219958),(1224,968388282987126926),(1225,1139543210634641553),(1228,34155069304946488477171729),(1229,2941271),(1230,936862535235272838),(1231,255042247670909137507758366745),(1232,15705260138),(1233,127558852821160),(1236,13208413754460270542886),(1237,9150666051479267508390),(1240,1085494518957547689),(1241,16913399920),(1242,126454307012635),(1245,9298276032309361516649),(1246,1013428126947156118),(1248,11544125583),(1253,6494024117452704669832),(1254,8080646800016091431062),(1255,1035947767102824487),(1261,455612715245090992391564951686),(1265,132505379938511),(1267,129207784136843),(1268,1058466322848465038),(1272,13872496541113814548536),(1274,1139544862318485724),(1275,1139531116342493384),(1278,139104060407989),(1283,76472675437228434505547921),(1284,76472675473257231524511897),(1285,65288783413198209518993543),(1288,1058466323049865370),(1294,972895730905194646),(1295,1013428127551529110),(1297,3449191),(1304,8523413693231168536710),(1305,123709622509772),(1306,968389382498336903),(1307,68010194893611054520688790),(1308,132506252378321),(1310,123709890977992),(1320,9150598488137598763160),(1321,123709823721632),(1325,8671005660219488985293),(1330,1058466322915647686),(1335,118211594494102),(1337,26599578134303431016529942),(1338,9335137998014275797193),(1342,98416760938634),(1343,123709823754385),(1344,127007620407462),(1347,26296202859679909463449614),(1349,1914087023150120998),(1352,29319698144468883111936022),(1353,86446239585456102966550550),(1355,139103321661585),(1356,29319698112917294823981070),(1360,1040449725517127830),(1361,114363102093451),(1362,1139539913509396685),(1363,1139539913509298381),(1365,16926990841650492131721238),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,26599578080272879938953242),(1370,24181431311140196295327758),(1371,1139543212648243404),(1374,55616491349509745386070151),(1375,123709890822301),(1377,139103322103961),(1378,1058469622188753101),(1379,1117015867454570701),(1381,3514711),(1385,118761685926023),(1386,12322785372643577421855),(1392,1058466873409683661),(1393,10470252679),(1394,8892389113150192607367),(1396,8486475169637500305608),(1400,9335110967620082966728),(1403,1139539913106628796),(1411,120960977551507),(1416,1139544861982859464),(1422,8117414157133615882380),(1423,127243907148985244444270679),(1424,121510599155912),(1425,1139543212648317117),(1426,124806650757288),(1429,12685041810),(1432,810742502202245148),(1433,127008760709191),(1435,12987016787981637378080),(1436,98967590600871),(1438,34155069322960886986653713),(1441,132506722107553),(1447,123709823844509),(1450,85771571437601),(1460,571996609764109550677930729494),(1463,120960976576587),(1464,1139543212648267957),(1466,13872496542763753201720),(1470,8265082710607321956496),(1471,98416425255046),(1472,986403230916870298),(1474,139103053611165),(1476,70427898814747242860322966),(1482,132506990485703),(1483,132506990485680),(1485,132505110978665),(1491,127008761233542),(1497,1058466873409249419),(1498,8265082711157211136016),(1500,129207784521866),(1502,990912328638890130),(1504,1040450824827379878),(1508,1040455773166624934),(1511,127008761258150),(1514,4564077006535383658608659358941318),(1518,1040449725651321031),(1519,9335137998014946812064),(1523,132506990739601),(1528,1058470171004977307),(1529,1080943079298834479),(1532,72543814313632103021019278),(1534,977399330801049742),(1535,136904768684185),(1536,1044962121573064870),(1538,1139539913106366621),(1542,8486479672687237652682),(1543,127008760782983),(1547,1917043),(1548,1103511116020621519),(1552,53199119357155448965939336),(1555,1035951066040360999),(1557,626464157735231702525732356240),(1561,1139531116543705242),(1563,139104597401773),(1564,990912328639078547),(1569,986399382491603098),(1573,11275657359),(1577,10551929453568162258958),(1579,1785886),(1580,113259361722383),(1583,12617969311018801094687),(1584,62871706577752443885592712),(1586,113260167282715),(1588,12987070831177165439005),(1589,132503232192542),(1590,279803768576604364068803043350),(1594,98967590600762),(1595,98967590600734),(1601,65289410570967669760229511),(1604,896308694488260742),(1605,76170628652458287555674268),(1607,435806883542358030672054009992),(1609,1058466322848006215),(1611,12987016787981905813536),(1612,123709890822174),(1614,13577348635934797389872),(1616,7969898747490334834833),(1620,1916958),(1625,1085491220020134100),(1626,1139544861244457148),(1627,1139544862318485692),(1632,1117024664621359272),(1636,62266321312731442619433038),(1638,1035941169227751463),(1640,1008905284121591904),(1643,119856566452358),(1644,7600761173241753772063),(1652,139103456174248),(1655,1117019159478525991),(1659,279803768724178316658479456278),(1667,23878056036510077672480790),(1670,9150688561780017922200),(1673,113253590360079),(1674,13208337187768711438383),(1676,8523413693231168536719),(1681,1917053),(1684,1085496717511073962),(1686,123705595469969),(1687,123709756252314),(1690,8486515704233438339277),(1692,1916982),(1695,9335137998015349260457),(1697,138550546104488),(1699,1013430876934668495),(1702,9664618512),(1703,123155772473377),(1707,14630977560),(1709,1139543212648358057),(1710,1116976276981882938),(1712,1121520017106231513),(1716,101166680875153),(1719,981888633891168346),(1724,1139543212648317100),(1725,2064618),(1727,16913465464),(1729,14631419982),(1730,8523373161384681005198),(1732,8117414155484147122321),(1741,10201489432),(1744,14630912016),(1745,981868291314892833),(1753,12323366350190788861966),(1769,15436824678),(1772,16643981427),(1774,1117015867252219962),(1775,15705309280),(1782,56825306493165181198278796),(1783,13825368142),(1784,1139531116342124698),(1785,16107913328),(1789,138552289910799),(1790,8670956116774760267930),(1796,8302021240799134081227),(1804,12416606359),(1807,8855419053355559501905),(1808,123709555286161),(1811,16926990787607296603275286),(1814,1080977166776803358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fa123c5331345 0x95e24a8a331932 0x95c2948e211931 0xa6e24a8e2084af) (w 0x1ec2152c2a50a51 0x14140e18a3d0c66 0x6cc12b81b5054a 0x26c04a82b50536)) (q (w 0x19dc1d0409583ce 0x205455f850709ea 0x71c3d182350366 0x1e9c6d14257812a) (w 0xd6c0e1875f0c66 0x14a42958a33074a 0x2543d181c704ae 0x2560d981e70136))) (q (q (w 0x8d455f86771029 0x126429484f50a5a 0xa4c0fb8bd48137 0x4a422a80f91262) (w 0xdd43bf817d024e 0x3e624c852d0a52 0x26c07c817f0ebd 0x6cc04a84990a52)) (q (w 0x5f63af83828137 0x26c1c1852902fe 0x34b40d980950932 0x7ba04dc0950136) (w 0x220a0bfc129009a 0x127447383a51702 0x54c15881930286 0x16c40bf814b0316)))) (q (q (q (w 0x194402282d505ee 0x50e0d9809504f2 0x3440438927064d 0x41c0a0813b0192) (w 0x42064c31102f6 0x2ca033c10100ce 0x21c03c8327066e 0xab42758477033e)) (q (w 0x32408381450276 0xc44167806702f6 0xbcc35d40b385ee 0x514156413b85de) (w 0x62e04281f10346 0x64e592802501dd 0x4ec592862f01dd 0x50c17b82ef05e6))) (q (q (w 0xb3c0a181928277 0x2540d9813b0622 0x308427e818a8387 0x62e0f8803f0e82) (w 0x13f40a0892701a5 0x1340bb819f0332 0x2540e180850316 0x62e0d9813b0622)) (q (w 0x404084849d1941 0x25409d818b024e 0x524239413b8366 0x19fc6f6851b01ea) (w 0x49c0808011010a 0x13ac027400d801a 0x2e1448580870a1e 0x14422381d7064e))))) (q (q (q (q (w 0x13e0bd847308ee 0x239c0a488cf18c1 0x34a027c17b009e 0x1460ca81d71216) (w 0x1af427586951649 0x10d402880b30192 0x41c0a2814108e6 0x3449882d9009e)) (q (w 0x335a027c311059e 0x340278129009a 0x25404d8311059e 0x3609d81430366) (w 0xbbc17982411add 0x360a1813b001a 0x1da027c1291579 0x3cc15b87e307d2))) (q (q (w 0x42458e81990a1a 0x30c063849f11ce 0x16c40a780470182 0x1da028c105024e) (w 0xada042c8cf1546 0x2e1404282950fc6 0x68c24f849d02ee 0x13403c814f0332)) (q (w 0x414027805103e6 0x64c66b404f859e 0x13c007800b0022 0x9cc0a181b3012a) (w 0xbbc6a1404f801a 0x34139804f05ee 0x6e4668400d8286 0x222027cb3118ee)))) (q (q (q (w 0x146473814907ae 0x2294285842d08e6 0x9cc18881270c6a 0x6e442380950366) (w 0xd942d9832680f3 0x1ec4e580d304ba 0x11cc23781f1027e 0x14410f807b95a6)) (q (w 0x6e404a850b0ed2 0x6cc13983111262 0x21e31a8458810b 0x6e44238079010a) (w 0x26c0068651009e 0x18d43d54079812a 0x642042c079001a 0x1ea044c4290c82))) (q (q (w 0x11cc0938e190ed2 0x1efc028850b0112 0x1eac1398311010a 0x254328804f0366) (w 0x1e603c800d0136 0xcf409389831779 0x1ee21486ab0fe6 0xca4086818f0fad)) (q (w 0x315c35587f300f6 0x18d422c80510c76 0xb643ef8509058e 0x77405b82730622) (w 0x254328804f0366 0x26c03c87d3001a 0x1f6c2d7848880a3 0x1944027807900a2)))))) (q (q (q (q (q (w 0x146006809b012a 0xbd4244407985fe 0x127c10e408580a2 0x1da40818b2a8113) (w 0x2bc2059c0e702aa 0x239c62b8ca90852 0xbf402280b3093a 0x14400681b318ee)) (q (w 0x1e604a8079010a 0x26c3e9863b03b9 0x14da03cc079001a 0x1e2042cd791ab6) (w 0x30604d800d0a16 0x323a061c8031139 0x8b44bc8211000e 0x169c2ef40c78aee))) (q (q (w 0x239c0638ddf0193 0x1140598089093a 0x34060804f05fa 0xc0417f81b3012a) (w 0x21a069c0510136 0x3442380d305ea 0x14a043c0510136 0x12ba069c1b905ea)) (q (w 0x127447380c70192 0x11416a80b30112 0x34c02782fd04f2 0x2540d980870372) (w 0x1e4028809b001a 0x153c57440798182 0x124c211872308de 0x173c5cb85d103da)))) (q (q (q (w 0x30402882591232 0x21e04a807904fe 0xb544c988e70165 0x21c02782fd008a) (w 0x144060807904fe 0x26c00680950366 0xac64e87d6808b 0xbc42eb85bf0b2a)) (q (w 0x14c2ba826280a3 0x17a4153815480f3 0x17fc4c18429008e 0x120432081dc810f) (w 0xecc47380870322 0xbc4285815b0bae 0x1e404a8045059e 0x2260d9809b001a))) (q (q (w 0x56c4c1849d010d 0x1e4044820518ae 0xb3c04d800d0366 0x56a006c095008a) (w 0x941318481066a 0x11604d800d1a9e 0x1e649c80f10195 0x21e10a81bf0911)) (q (w 0x114043808f1855 0x4140fc81f70502 0x346a782ef0622 0x6cc04a82cf0136) (w 0xd5c020800a808b 0x13400940418252 0x346a78095024e 0x88c18840878136))))) (q (q (q (q (w 0x11c2044c2d50296 0x4404585cd1912 0x21c00980f50112 0x6740d1805f122e) (w 0x346a780950366 0x353c16d80450136 0x4a008c09b001a 0x17e6a7817702ea)) (q (w 0x17c034859b1885 0xbfc4ed814b0092 0x6cc1798041010e 0x26c0068d4f012a) (w 0xc9a024c011008a 0x534021802d139a 0x4a4020808b11ce 0x1240ce81a300be))) (q (q (w 0x353c04a81b30022 0x46022809b001a 0x10624e81291905 0x534021c36b08ed) (w 0x13f424e8041010e 0x346a780950366 0x10a020c0110136 0x353c04a8249093a)) (q (w 0x104008809b001a 0x2a8c0564043810e 0x127459088cf17f2 0x53447383b50332) (w 0x52c17f8d4f0022 0x26c00680870086 0x175412881b3012a 0x239c1d988cf0082)))) (q (q (q (w 0x21c0218011029a 0x3302024c0950366 0xb6416a80490ba2 0x239c1d988cf0296) (w 0x21c0d98043029a 0x52c1828011012a 0x2540d980870086 0xd6447384768087)) (q (w 0x10c1288129068a 0x4604a80110082 0x31ac44381bf19a1 0x4a020c27b04ea) (w 0xce2007c00b001e 0x4e04d800d0c8a 0x16bc18882d5001d 0x1046a781b305ee))) (q (q (w 0x1e0c0df87e08087 0x10c0098049914a 0x2540088101008a 0x10e04d800d1a9e) (w 0x2ffc16c817f1711 0xb416e405f893e 0x182016c15308ee 0x17c007802d009a)) (q (w 0x6cc24f82d917fe 0x2540088101008a 0x3e04d800d1a9e 0xb604a8129010d) (w 0x26c016876500dd 0xca4214847880bf 0x80c31d887d0902 0x1ddc016809704e2))))))) (q (q (q (q (q (q (w 0x17c46d889b108e 0x3428487d31bbe 0x3c04d8043113e 0x239c3f94043816e) (w 0x315c030caf700bf 0x46432a86030002 0xa4c016800f020e 0xbdc02280110202)) (q (w 0x3400980491a9e 0x3682007c0950136 0xa4c016800100c2 0x443b7863b0202) (w 0x10c00781bf008a 0x4c0248d4f05ee 0x4604a809b001a 0x1d0449383371339))) (q (q (w 0x4419a8b8500ee 0x3c0df876f0c76 0xb400980490086 0x25404d800d1a9e) (w 0x3e216873c801b 0xf3a008c06f00d9 0x82c50f40139216 0x11dc5fe8478805b)) (q (w 0x11637680368087 0x1266bd892109fe 0x18660b85170186 0x14d460b80ef1241) (w 0x260c24e807a80d3 0x49c5bf8037009a 0x24840088d7b0252 0x1360348c170002)))) (q (q (q (w 0x136460b80451341 0x461c803680d3 0x13644d084610832 0x1edc4aa868f12da) (w 0x2204091884d00d2 0x1a63ec8835009a 0x11ec23f829f1175 0x136469188bd00d2)) (q (w 0x1a660b804d1102 0x80c00082830589 0xc6c05b87910412 0x1437186f9083e) (w 0x15400f80e105ae 0x314c3a8846108c6 0x1c3448786cb12e6 0x1843fe851d0e2e))) (q (q (w 0x20d402688810246 0x268460b84b70fb2 0x1a7c6bd400580d2 0x220423f88bb05b2) (w 0x1423d8c17009a 0x5c4145820e800b 0x1f64089801701ae 0xb3403088a70ffa)) (q (w 0x9c45d848d106a 0x200bc0050f32 0x44c1668aab0506 0x147400c8070803f) (w 0x1c3409b82c30a42 0x1a3c3468683129a 0x362200cc48d059a 0x37c427f8c3301d6))))) (q (q (q (q (w 0x641b38d7b05ee 0x1ff400f815702da 0x22ec05b8061114e 0x5c44887b7004e) (w 0x1e6441a87d90226 0x56a00bc84d000a 0x305c4908d7b09fe 0x7e08987d88033)) (q (w 0x5e3db8019002d 0x143cc801f1069 0xe7c1488742803f 0x187407e80fb06c6) (w 0x148428e8c690d9e 0x251c3a58135026e 0xb0436486c10d0a 0xb340008c170506))) (q (q (w 0x22ec00b801f091a 0x20d40028799004e 0x2a42002c8a700c2 0x13fc3d940178626) (w 0x1b2c0c282c0803f 0x58a026c7550e96 0x31b405b40618a66 0x1b64b7854680d3)) (q (w 0x1be41287f110a5 0x1c62ff82f9196d 0x1ee09180571051 0x21e1ef80ff12d1) (w 0x2260fd822b0e3d 0x2f22045c9470a39 0x32c6ee409583ca 0x24454c409b88f6)))) (q (q (q (w 0x1e6065807908f6 0x1f745e7819b0451 0xdca059c33b0a66 0x31d203ec3f100fa) (w 0x260c5b882771a7e 0x3062d0824b05d2 0x19cc32382eb013d 0x27e38b875507b2)) (q (w 0x30e1fa898300b9 0x37f41ea815700f1 0x32c1a1895f093a 0x256454040798716) (w 0x134451b86ad0722 0x1d5c292867909a6 0x1b640178628818f 0x6a2017c53309de))) (q (q (w 0x14cc30984250542 0x14941b7855081a7 0x13cc552833b064e 0x30640c340d78a66) (w 0x25746a384d30392 0x386011838b09e6 0x3ae4298673108d 0x10643868bbd09b2)) (q (w 0x3c60d78aad0d1a 0x1cc40f481eb0b09 0x3d621484ff0dda 0xe8a07dc7490029) (w 0x1f9455781eb07aa 0x434065847b02ae 0x13c42cb87ba81fb 0x38243d340ff89de)))))) (q (q (q (q (q (w 0x134a07fc0cb01fe 0x4060ab815d0f7a 0x8f2070c2bb01c1 0x13cc00f41038cc2) (w 0x195c2ee8b22803f 0x3ea083c5a113ea 0xc9a07dc10d0246 0x1e92084c90b1322)) (q (w 0x18b44f183a7066e 0xda447941198a6a 0x2adc15c8326826b 0x464021807f066e) (w 0x168409a89328087 0x4d6026861c8233 0x4de2d08a7511e5 0x133209dc4f30461))) (q (q (w 0x260c51c8b7d020e 0x1724298801b0076 0xd1c09b403b8b42 0x260c061840c820f) (w 0x4de2148a6f026e 0x5403d83f50431 0x49209bc10d026e 0x2cdc64b847b09b2)) (q (w 0x146459b88ae824b 0x244649413f88fe 0x13641ea805c8283 0x3820a1c67302d6) (w 0x189c65941459a6a 0x41e21481068293 0x30c1fa8b950175 0x2ee1c581110b42)))) (q (q (q (w 0x52e4738a1d064d 0x5360d581570905 0x53e2148a6f0ec1 0xf3419486db08f9) (w 0x2d42e481ec82e3 0xc5458f40b58b42 0x5d623f87370e72 0xa12072c0e51081)) (q (w 0x1bc437383c10656 0x6bc039869106fa 0x5ee36c84d282ef 0x5fe39282a109a1) (w 0x1fb40c2c0391241 0x14a419e8a3c830f 0x43440085a5137a 0xa34138803c8317))) (q (q (w 0x19d40ff810f050e 0x2840e88d4d0c86 0xc0c18481570d22 0x2dc6cd81db07aa) (w 0x14a429280c7035e 0x305c0ef87ab019a 0x62c012875f017e 0x214c3f58849030e)) (q (w 0x28ca01ec63b1082 0x1dba01ec03d0e0a 0x55c04c893b03b6 0x624166816f150e) (w 0x1d7c05f80cd0f1a 0x5431d88531082 0x28f201ec187007a 0x1292063c5291c42))))) (q (q (q (q (w 0x3dc6bd403d807a 0xf4077853301ef 0x76c063410f830e 0x1e84126802e818f) (w 0x56431482cd085e 0x13bc51e8d7f1af6 0x1ac3ac416f89e6 0x134c58381c9006e)) (q (w 0x14941ea83bf06f6 0x3cc0004037969e 0x14ac0e98bbd0542 0x55c1bd8ab507aa) (w 0x317c20c84d1099a 0x1bc40b7803708f6 0x1e44347869112da 0x5409180b7014e))) (q (q (w 0x1ae06980d6806f 0xba0b7c2df10de 0x76423d85290a06 0x1064217878d18be) (w 0x34c0ac8623059a 0x348c4b68d7f0a66 0xdc34786450c6a 0x54091816f0f22)) (q (w 0x61c01e80b7021e 0x8840358d38806f 0x61c01e803701da 0x3245ee4037804e) (w 0x14cc3168ba701b6 0x1dc4908883006a 0x1840348892806b 0x219c31a88991242)))) (q (q (q (w 0xf6320888b0be6 0x220c0308069109d 0x377442388411242 0xd400a8123007a) (w 0x1fb42918037004e 0xf601b8764806b 0x11cc23b842117b9 0x18ec3c6870511ce)) (q (w 0x4340918113002a 0x3046a64061806a 0x305c3af80e507be 0xaac1d881c880d3) (w 0x136427484e506f6 0xf64034851f077e 0x1a4434686f10e1a 0x1eac05b87911a26))) (q (q (w 0x212442980250c6e 0x12dc01e80610c76 0x5201ecdef006a 0xf408681230022) (w 0x1a60028dde80c3 0x1ae13382e30589 0x28c419380070319 0x3bc03581fd179e)) (q (w 0x18fc034853301a6 0xbb44c14007816e 0x1ba407a8bbd04fe 0x49c42783df1af6) (w 0x3642a285330252 0x4621480ef0022 0x10ec04f8b9b0265 0xe7c3b783d501ca)))))))) (q (q (q (q (q (q (q (w 0x21c0b58461166e 0x4400a8ddd01d6 0x5641ec82cd0f1a 0x1c4248853108e) (w 0x25344b686b30e1a 0x1a44346890f11c2 0x2dc3c880a70d1e 0xd401e80370a86)) (q (w 0x83459c401180c2 0x1bb45d9815b0fde 0x39a035c4ff180a 0x740ea80470042) (w 0x389c1598419058e 0x1ac6328aaf14e6 0xc9c23f8bcf03fa 0x3bc55280150676))) (q (q (w 0x21bc29980d30242 0x4443a886905be 0xd401b803d00c2 0x862528011804e) (w 0x8441480571a71 0x20da01ec0350022 0x34e409080b718da 0x20bc4c2803d0442)) (q (w 0x840768829006e 0x4601380350022 0x2702010c1eb0129 0xaec2bf825303ea) (w 0x30045e0812d14ca 0x8460780310a72 0x24e43f680230882 0x48c00a80cb0686)))) (q (q (q (w 0x305a010c011021a 0x32c3af87650eae 0x47403c84b48063 0x32c0188517182e) (w 0x160c07040318022 0xd63af8765182e 0x50c01bc8ef0299 0x376460b879b0716)) (q (w 0xc401a8010807b 0x145c01e40358fda 0x1fb40188015006a 0x8601380110042) (w 0x1292018c1d90151 0x68469c40218042 0xd601080110a46 0xf616c823900e9))) (q (q (w 0x1a2002c63f0009 0x4402bc63f0342 0xa4a030c5170042 0x5cc000801901aa) (w 0x53402a80a30716 0x48c25b8c530ea2 0x9aa034c1810fd6 0x10ec1a9839f1a46)) (q (w 0x118c075816b0286 0x1a344b6870d18be 0x12dc0c080690d1e 0x212428b80150246) (w 0x73c385406990a6 0xdfc1c5876f1af6 0x534048809702ae 0x1d60918c530ea2))))) (q (q (q (q (w 0x106426c8c390001 0x317c075814301e2 0xc1c4b6870d0122 0x145c091868f0d1a) (w 0x1a403a807990a6 0x145c05b80610136 0xd400a80210022 0x440d08dde80c3)) (q (w 0x3da030c0610042 0x18401080110342 0x160028dde80c3 0x84077853301fe) (w 0x1a4a03ac0610022 0x14746c287170122 0x3f403284d9089a 0x434065847b0046))) (q (q (w 0x211a043c4291542 0x3bc07f808700ea 0x186010801100c2 0xbdc0e78261064d) (w 0x314c549830f0122 0x14cc55380350246 0x8444180b70022 0x2ccc23140759242)) (q (w 0x1a3c183896d181e 0x11fc490853300ea 0xd409180210022 0xd40c2888a806b) (w 0x1840108641112e 0x10c40d44035802a 0x98405981510012 0x72c2998aa70262)))) (q (q (q (w 0x355c4a089211106 0x145c25e806f0c66 0x211400a80210022 0x211a004c061006a) (w 0x8401a8009030a 0x1c6435f400980c2 0xd0c06589210256 0x8400880610012)) (q (w 0x11fc01b4009804e 0x21d2008c38b0286 0x264495402182ca 0x26c412340358ade) (w 0x1c2419380378ace 0xcea030c53301a6 0x2ac4a9406f958e 0x211c01281dc80eb))) (q (q (w 0x121c06840878c76 0x26ac621803f044a 0x2f3c5188d190aa6 0x21e0438008807f) (w 0x1eac06681b51b35 0x1fb404ac0250ebe 0x21e31d80870012 0x26e0638d610941)) (q (w 0x1042043c027010d 0x100a04fc52b14a6 0x6d43b787ab0816 0x2ce02c878d0376) (w 0x2e9a02bc08700ad 0x2ee40e780ab0796 0x98403e81c1064e 0x64429982f700fb)))))) (q (q (q (q (q (w 0x2432089211106 0x1202055c057010e 0x15c00480ab025e 0x16b44ac815280af) (w 0xb141618283058e 0xc9c5e7804703fa 0x14cc1c883850e26 0x25fc36580068157)) (q (w 0x188c20c8c5f0e0e 0x14240918dfb067e 0x21c004800d002a 0x1e31a8027016e) (w 0x69417282e70d89 0x30600680150246 0x1fec0d882e30d11 0x19340358cd88193))) (q (q (w 0x7f406080c9014e 0x1c5528327179e 0x54284812301a6 0x2dc02b8009001a) (w 0x1e04380050a66 0x9cc2048c4b01a1 0x2e412389ab090e 0x36842ff8651049e)) (q (w 0x9840df80cf0b3a 0x220c240819105ee 0x14cc00380270c82 0x2400681b3000a) (w 0xda003c057010e 0x1c2419340378a66 0x15e441853301a6 0x142998131006e)))) (q (q (q (w 0x19a003c007010e 0x250427f82930ca2 0x348c6bd80190002 0x1dbc48981dd0366) (w 0x240038847037e 0x259c62f40199242 0x18a40bd84190156 0x54201bc5330246)) (q (w 0x56c60286510016 0xfc01b84ff05ee 0x132c0d4400b8a66 0x2c4f382a11772) (w 0x68406980271bba 0x142400680150366 0x77448981bf0ede 0x642998009108e))) (q (q (w 0x1f2005c007010e 0x1dbc31988831282 0x2442381dd037e 0x211404380190a66) (w 0x282a01bc0070016 0x2da45d38409058e 0x1bc19484970c96 0x9c01982451bba)) (q (w 0x2c42280371082 0x5428481230366 0x1c4238913001a 0x6429980b70012) (w 0xbb402b400b810e 0x14cc005827f0262 0x6fc3b780870032 0x1e0038009108e))))) (q (q (q (q (w 0xe945f8400b81ee 0xbc295893b013e 0xb4c01e8629085e 0x68406980d70a66) (w 0x132c5dc40198072 0x13d41b08bb302fe 0x1c4a017c0390a66 0x1e8c04d80c714a2)) (q (w 0xe40d08019005e 0x2400681b30016 0xe2004c007010e 0x21c004800b00c2) (w 0x9b40f04007800e 0x494436400984de 0x4f447f400b84aa 0x146400882de8033))) (q (q (w 0xbe01385871afe 0x222004c0091221 0x2074084403783c6 0x156c46c82668073) (w 0x374c6f98033139e 0x47c0d380fb006e 0x1c34005403d82ae 0x6bc446868d115e)) (q (w 0x37ec27f89348017 0x182c12a800b014e 0x4fa005c58100ca 0x22cc436896d0e1a) (w 0x314c446868f0d1a 0xb142ad866e807f 0x21b46668875006e 0xfc05380a30cce)))) (q (q (q (w 0x440808d7e807f 0x2c00a803f0716 0xb940ae8157004e 0x5b40b482e7007a) (w 0x2e2c0863b0c82 0x28c36380371515 0x273c446855b058a 0xfe6e98df30066)) (q (w 0x223404887ff0c99 0xf401f800b1136 0x5b40b482e505ce 0x190431d858102ae) (w 0x239c0a387a08017 0x13f43d38ae10b12 0x17bc47b403d8852 0x161c4d98d7f001e))) (q (q (w 0xd34011811102f2 0x11ec194803d15c6 0x1fcc297847914de 0x1c07d80ef0852) (w 0x540868113004e 0x1cec54c400f8246 0x219c70f80a70d4e 0x99c119803680af)) (q (w 0x1a4451186b30a92 0x3682030c1ad0d1e 0x18404880970072 0x273c2ad82a300ae) (w 0x37cc240803308ae 0x47c00a800f1ba6 0x160408681230236 0x2c31a86410c76))))))) (q (q (q (q (q (q (w 0xe60038005016e 0x15e3fa81251999 0xb8c436886b0011 0x29c051809d0cce) (w 0x15c004c0c9058a 0x1acc347894d0c76 0x6ac346870d0d22 0x26cc4dd8d1480af)) (q (w 0x14bc02b81110b0e 0x18d4013863b01de 0x15e0d5868f1446 0x24677813f1999) (w 0x1acc347896d129a 0x6ac346870d0d22 0x15340a080c88013 0x4429788b319de))) (q (q (w 0x15c00a80090a2a 0x1a3c5118027016e 0xa2401b40098356 0xb142a480a3013a) (w 0x309c46d80378192 0x15e31d889b113e 0xcc4e7855b006d 0x15c0048dd31be6)) (q (w 0x6ac347894d1446 0x142c0800b0072 0x9c31d8007016e 0x10944fb40098c82) (w 0x23540b8890b07ee 0x8c1c581430e1a 0x20a403d8c6c8017 0x2614410876d0016)))) (q (q (q (w 0x20ec076855b002a 0x20bc41b85230442 0x18ec01380091066 0x260028007016e) (w 0x282401bc6510dc1 0x161c27f82f7140e 0xfc1978355136a 0x6fc05b80c1111a)) (q (w 0x6cc0028581000e 0x142400680150246 0x6940ab86410c76 0xb940b4816d0012) (w 0x223405b403985ce 0xb9417380391136 0x540918007034a 0xe60048509001a))) (q (q (w 0x24462c80bd064d 0x51c06482610b4e 0x2c419c832f05ee 0x5409180071a9e) (w 0x2dc01c8509001a 0x6fc002863b0c82 0x301401b403f8012 0x1ed427f82f702b6)) (q (w 0x1c1aa888f0b0e 0x30143288cc8806f 0xbdc3768bb302b6 0x360c3c787ad09fe) (w 0xd441a740579bf6 0x19605e89e9064e 0xca4231899b1351 0xbdc130890b07a2))))) (q (q (q (q (w 0x220c01981910be6 0x15c40e80651be6 0x80c0648091014e 0x6e40de803f006e) (w 0x3400a8123000e 0x2dc01c80270a12 0x14004863b0c82 0x8645da8064807f)) (q (w 0x324048864d012e 0x2dc01f8481184e 0x1424091863b0072 0x14004800d002a) (w 0x2f9c62c4009800e 0x182c3ff872f0b12 0x4e201cc09101de 0x46200cc4290032))) (q (q (w 0xfe02184770792 0x220c0af80771239 0x21e2021c1570e92 0x10c02bc01500f6) (w 0x2adc01f4067821a 0x9c3a4803f9106 0x48c05d822080d7 0x1ac037c01510f2)) (q (w 0x1c086806700fe 0x51c2c3406782ae 0x182c4468589136a 0x1c07680ef0072) (w 0x223201cc157016e 0x374c2918d83014e 0x8846fd888c80fb 0xabc63240878b0e)))) (q (q (q (w 0x14bc13489b50f52 0x1684098803b028e 0x1f401c8015010e 0x60a01cc0b7000e) (w 0x57c01482f714ea 0x9c12a806b1106 0x1ae003807f02ae 0x9c00880bb1afd)) (q (w 0x16f413d808280fb 0x16bc2d082f700e2 0x5403e888302be 0xb9c033803900d6) (w 0x18ec003815d05ca 0xf457140398c82 0x10a4089834d14de 0x1d243f980ed01de))) (q (q (w 0x31201ec10d000e 0x29c32b80610602 0x273c08f811b0b42 0x220c0198d8300ee) (w 0x1c01e8dd30a46 0x18ec31f86350c82 0xf6320863b00ae 0x1fc0138019007d)) (q (w 0x43401e806f007f 0xf6320863b000e 0x37ec02bc2030191 0x9fc01d40618b0e) (w 0x1c0768061020e 0x1405b80270c76 0x29c06440678012 0x19042918d83139e)))))) (q (q (q (q (q (w 0x33a42eb8b2480df 0x4c401d827b04ea 0x5401780718b42 0x18ec003806f00ce) (w 0xf40d5868f12da 0x240028039016e 0x2adc040846e805f 0x220c4e780290262)) (q (w 0x2dc00c803f1ba6 0x244183401980fe 0x148c4e785f30192 0xbc00c801500fa) (w 0xf40d5868f1446 0x18ec00380b70072 0x240028641004e 0x32405781368033))) (q (q (w 0xec613864d04fe 0x51c3d9815d016e 0x120413185a10176 0x9c31d8007105e) (w 0xcba014c009000a 0xb9c060888d006e 0x18ec00381a505ca 0x6e40df80050c82)) (q (w 0x142400680150246 0xbe05b80290032 0xec4fe827f0081 0x1bc03085a1011e) (w 0x54091863b000e 0xa400c8509001a 0xbc0048005016e 0x24402b8586806f)))) (q (q (q (w 0xe631d80650176 0x220c6d085a10bc5 0xbc01b807f0072 0x14240df8123016e) (w 0xa400c800d002a 0x260038009000a 0x6616182990615 0x11cc194849f04f9)) (q (w 0x64162402988f2 0x6602a82030146 0xc9c0ea80470215 0x239c215842117e6) (w 0x39438280d90d6e 0x940ef85151082 0x156c42385370fda 0x80c0138853109e))) (q (q (w 0x434003884b016e 0x44c3c68123002a 0x1c9a017c009104a 0xa423d829d0116) (w 0x10a43f9838b146a 0x80c4278847001e 0x434003884b016e 0x44c3c68123002a)) (q (w 0x3e004802f104a 0x2444048801317e5 0x1524394897f04ce 0x1f3c553822f0a5e) (w 0x3c441814b0702 0x9c429884f0ab6 0x1c42580b70406 0x44c3c6802f0546))))) (q (q (q (q (w 0x244128123002a 0x130c422400f821a 0x11ec21482971532 0x1a9c194847708f2) (w 0x3c42080e51a26 0x4340918015005e 0x213c0138853108e 0x212c41280b70406)) (q (w 0x1fb2007c0070012 0x19ea009c5370a2a 0x152412a872902ae 0x1454008852f002a) (w 0x239c10d814a8023 0x65a014c327066e 0x21243c68d5d059a 0xa2017c8530fd6))) (q (q (w 0x6ba014caa70c5a 0x243c36581ab0032 0x118425c80ea8033 0x14bc01480151bba) (w 0x1c1c38b87290a92 0x2114441802f0032 0x214c42380130022 0x212c05b8203004e)) (q (w 0x16c25d81768023 0x1ac4039843f0736 0x3946898cf718da 0x160400780111082) (w 0x213c2ad88471092 0x2dc101802710a6 0x1c004884b104a 0x136438b80ea801f)))) (q (q (q (w 0x3cc09184d10032 0x3bc1498015085e 0x248460b80010b7e 0x2dc00785351af6) (w 0x2441280071096 0x1d44f44001804e 0x118c20c83291422 0x15243938acb08c2)) (q (w 0x3e25b85150a5e 0x259404182c71ad1 0x220c01285ef0bfe 0xb3c60681548053) (w 0x194c3c48589020a 0xc9c02380290b3a 0x984328890b14b6 0x80c007888305ee))) (q (q (w 0x212c427855b016e 0x244c0d98853000e 0x5409180271bba 0x6fc3b78825001a) (w 0x211c00081dd004a 0x2b5405b40298012 0x146419687030de2 0x212c014884101ca)) (q (w 0x48c0138853000e 0x4412800d002a 0x940248009108e 0x24423800103ba) (w 0x54035803e8003 0x211c412810d0246 0x1c00980010012 0xb0c30a85208053))))))))) (q (q (q (q (q (q (q (w 0x1a3c2e9894d07aa 0x25c12f81af04d2 0x156438b863d0ede 0x80c01480110032) (w 0x1c42580b70026 0x9c4298847104a 0x1d7a008c0010012 0x9c009c5370ed6)) (q (w 0xbe694805e8053 0x2114441882b0095 0x9941178269005e 0x1acc378870d04ce) (w 0x344c0d686910d1a 0xa402180b70406 0x48c08980150f1a 0x2094003884b021a))) (q (q (w 0x444208001108e 0xc147402f8012 0x1aa435c82c5046e 0xb2c3478663129a) (w 0x1e44358823f0592 0x80c6898d0702c2 0x21040178029016e 0x212c3f588490022)) (q (w 0x9c4298825000e 0xe2c080010012 0x156400d800f1105 0x80c13f863d07fa) (w 0x1992007c825016e 0xb0c11f80df0532 0x9944848201058a 0x25fc48786cb04ce)))) (q (q (q (w 0x210468985190e0e 0x9405b8203001e 0x7746ee81230ede 0xc0068015037e) (w 0x1c42587eb1092 0x9c4298847104a 0x6ba001c0010012 0x1e4231816b0666)) (q (w 0x6403487070e2e 0x214c423884b016e 0x5409180271bba 0x14d460b892101de) (w 0x2441280070006 0x1c1c00c80b6801f 0x212c00788410a32 0x48c0138853108e))) (q (q (w 0x305c49080ef002a 0x209400380030a6a 0x23c022400f8012 0x248460b800f03ba) (w 0x211c00080031af6 0xd1411340018012 0x322c07184750a26 0x152c0be84990152)) (q (w 0x200400a8ac3039a 0x408681230b4a 0x2fc1ba4003904a 0x5424c852d0a52) (w 0x48c2d288010006 0x382001c8250002 0x263f6875f0e0a 0x2b0c347894f0f19))))) (q (q (q (q (w 0x1c744228883022e 0x152429781fb0a2a 0x2dc10180190e52 0x1fac2c080010012) (w 0x9c429855b104a 0x1c42780031096 0x461038546801f 0x214c3c68745059a)) (q (w 0x2a5c4414019802a 0x2845f9878d05a6 0x210405b82031a0e 0x9c4298003001e) (w 0x4003884b104a 0x5424c80308007 0x3e00081230b4a 0x34d4052895b0ac1))) (q (q (w 0x3c1f980ed0392 0x3e0008023000e 0x43403d814f0029 0x941c5800e804b) (w 0x3e2007c001000e 0x21e422b88010706 0x96000800f0a46 0x8d40bc83e30631)) (q (w 0x8c00082550462 0xbe16681348053 0xc40e284850442 0x26cc6bf89bb0576) (w 0xa400a81451a6a 0x9431a8027000e 0x4001863b0c82 0xa6c1ca80b68053)))) (q (q (q (w 0x18d400387610276 0xc31d8641004a 0x23a2018c0290002 0x55c23d8ab306b6) (w 0x74c27a8d2f0a52 0x16aa01bc001000e 0x7c34b893b0132 0x57463289b500a6)) (q (w 0x428b800702ae 0x18e4562401f806e 0xe6294809f08f6 0x161c16f82171b65) (w 0xe427884f30ac2 0x18d400381d905a6 0x6ac34886f10002 0xa40188015003e))) (q (q (w 0xc31d8641004a 0x29f42c485ea8073 0x2c44212873f099a 0x14a45298d0d0966) (w 0xee2798a511276 0x21d400e802113e1 0x2cf200ec87110da 0x1e5c3bc811516de)) (q (w 0x25c2010c8af1166 0x841968697006a 0x25b4279803b03b6 0x6ac34788e1003a) (w 0x23a42a381c4803b 0x25b401c801d1afe 0xdc00f81ab0d1e 0x9c0038031002a)))))) (q (q (q (q (q (w 0xc31d8641004a 0x1db200ec0290002 0x25c44cc847b018e 0x1ea400a815d065a) (w 0x20dc1f9882901da 0x1c014801d1066 0x18ec32080250002 0xb465a401d8006)) (q (w 0x17bc4ae80150606 0x1345ba847b090a 0x2b0c6ab82cd005e 0x148c31d80250002) (w 0x156c00186411106 0x37cc0038dd30066 0x57c0374021803a 0x400380b706b6))) (q (q (w 0x1904441863b004a 0xe001801d0042 0x28f415d8e210159 0x2b9410c805d09e2) (w 0x4a00ec3f90046 0x4e0138003000e 0x6c041830d0bad 0x16842d781030c1a)) (q (w 0x41fc801d1106 0x6e00980270006 0x20542ec8b430ec5 0x8c43b0813b080a) (w 0x1d144cf80b6803b 0x1c42588410f1a 0x522010c015004e 0x9627985a10752)))) (q (q (q (w 0x8400f806d0355 0x23a40e28221002a 0x7400a80251afe 0x4003800f00b2) (w 0x6c00980270006 0x33a42eb8082801f 0x16842d781630206 0x400d800f1106)) (q (w 0xe00980270006 0x2a4007cd350575 0x431d80948027 0x6200dc0270006) (w 0x35fc47480610ab6 0xd6c0ab85871366 0x142400a81231a5e 0x6cc0068013004e))) (q (q (w 0x6600380010006 0xec02981b50389 0x340d980010032 0x6600d80270006) (w 0xb7c23d806104b5 0xd6c29481571366 0x5409184f51a5e 0x6cc00680130a12)) (q (w 0x6416980070006 0x84c3b7401b8002 0x26d200ec84b1082 0x7e17282e7111a) (w 0xcbc10181b70f69 0x18c00e801f0192 0x641698c590036 0x6cc0008013016e))))) (q (q (q (q (w 0x3400a8123000e 0x72009c0030a12 0x355c5618a9700de 0x57c05b820311fa) (w 0x220c019835b0ab6 0x1c0098dd31be6 0x3400a81230002 0x712009c0030a12)) (q (w 0x2cc049863501ba 0x14240d9800100b2 0x23ca00cc0130006 0x16845ef86271472) (w 0x4c00c87ed1106 0xc0d98001000e 0x3dc0004003804e 0x14dc5dc40018006))) (q (q (w 0x28443ff8415085e 0x31da001c0230716 0x9e43ef87db00a2 0xc44170826904fe) (w 0x2da003c2f71ad2 0x11fc2ad87671042 0x2ec00a87db0016 0x81401581110fae)) (q (w 0x9c0008ca90fbe 0x462b80010fa6 0x2992005c0010912 0xfd406185a1172a) (w 0x6600082048027 0x6e092816701dd 0x543d7847f002d 0x1f243e0855b0036)))) (q (q (q (w 0x1f6c01587d70f9a 0x1f7a00bc0011c5a 0x1f5c1018017004e 0x462b80010056) (w 0x122200bc0010fa6 0x5c62b800100e2 0x6465480010f8a 0x43e3800b0002)) (q (w 0xc24181855c8017 0x315c09d800e802f 0x26000895d0012 0x3e400a8213016d) (w 0x43eb8a970ece 0x315c09d803a801f 0x1f3400c835b001e 0x2600087db0012))) (q (q (w 0x3e000813b18ad 0x4007814518ad 0x12143d780108037 0x81400d800f002a) (w 0x240ec8787059a 0x1f7c3ed87d70ab6 0x722004c0f70002 0x315a007c38b0046)) (q (w 0x24a008c0010026 0x33a42eb4013802e 0x58c29b810318ee 0x16bc00080110026) (w 0x81401540118b42 0x3600680148027 0xf8c07482bb1941 0x3c0bc87cf1306))))))) (q (q (q (w 0xb1c61b80070476 0x23b430e80030bde 0x235439b874b0662 0x23f429787870a92) (w 0x8c05b82030a2a 0x156c006847f0366 0x643eb87df0fb6 0xe00580010fa6)) (q (w 0x204c47a839d0119 0x170c12180b70406 0x1ebc71681751562 0x1f0432280030f9a) (w 0x3423f85810faa 0x1f5c3ef87db0ab6 0x43e98019096e 0x42448c570016))) (q (q (w 0x13c04280b48007 0x23c0a389fd16aa 0x1f4c00585af0b42 0x400184890002) (w 0x14013800118ae 0x400980010f92 0x43e380011952 0xc00880088007)) (w 0x424480010026 0x1f1c00180f7004e 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h95 h96 h97 h114
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,Z2052,Z3001⟩,⟨⟨Z282,Z4119,Z282,Z282⟩,(R Z1231 u87 87),Z2230,Z3432⟩,⟨Z486,(R u96 (R u95 Z1634 95) 96),Z2367,Z3719⟩,⟨Z671,Z1881,Z2700,Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),Z2091,Z3112⟩,⟨⟨Z316,Z4138,Z316,Z316⟩,(R u18 Z1308 18),Z2261,Z3498⟩,⟨Z530,(R u98 Z1735 98),(R (R Z2460 u47 47) u64 64),Z3784⟩,⟨Z722,(R u34 Z1923 34),Z2781,Z3939⟩⟩,⟨⟨⟨Z175,(R Z4053 u93 93),Z175,Z175⟩,(R u18 Z1087 18),(R u34 Z2135 34),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z385,Z4164,Z385,Z385⟩,(R (R Z1364 u31 31) u59 59),(R u61 Z2295 61),Z3572⟩,⟨Z605,Z1782,(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨Z788,(R (R Z1983 u47 47) u55 55),(R (R Z2883 u55 55) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4097,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨(R u1 Z424 1),(R u61 Z1457 61),Z2333,Z3642⟩,⟨Z624,(R u34 Z1814 34),Z2665,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z2948,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4017 u87 87) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,Z2056,Z3010⟩,⟨⟨Z289,Z4123,Z289,Z289⟩,Z1247,Z2239,Z3445⟩,⟨(R Z509 u66 66),(R u96 (R u95 Z1640 95) 96),Z2371,Z3745⟩,⟨Z702,Z1888,Z2732,(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4038 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),Z2102,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z330,Z4147,Z330,Z330⟩,(R u82 Z1323 82),Z2267,Z3517⟩,⟨Z547,Z1746,(R (R Z2484 u111 111) u128 128),Z3792⟩,⟨(R Z745 u31 31),(R u98 Z1937 98),Z2788,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z187,(R Z4057 u93 93),Z187,Z187⟩,(R u82 Z1103 82),(R u98 Z2151 98),Z3220⟩,⟨Z400,Z1398,Z2311,Z3578⟩,⟨Z611,Z1792,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z814,Z1991,Z2901,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2200,Z3327⟩,⟨(R u65 Z437 65),(R Z1468 u31 31),Z2344,Z3668⟩,⟨Z630,(R u98 Z1828 98),Z2680,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z2029,(R (R Z2961 u123 123) u125 125),(R Z3984 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4023 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z969 u87 87) u91 91),Z2060,(R Z3017 u114 114)⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,Z1271,Z2252,Z3464⟩,⟨Z517,(R (R u96 Z1658 96) u128 128),Z2377,Z3761⟩,⟨Z706,Z1898,(R (R Z2750 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,(R Z2112 u97 97),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4155,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u82 Z1331 82),Z2271,Z3539⟩,⟨(R (R Z564 u79 79) u91 91),Z1766,Z2513,Z3813⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1944 98),Z2795,Z3951⟩⟩,⟨⟨⟨Z194,(R Z4062 u93 93),Z194,Z194⟩,(R u82 Z1113 82),(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z404,(R u96 Z1433 96),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z615,Z1799,(R (R Z2641 u119 119) u123 123),Z3862⟩,⟨Z818,(R (R Z2009 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,Z1192,(R Z2218 u111 111),Z3337⟩,⟨(R u65 Z447 65),(R u96 Z1539 96),Z2357,Z3684⟩,⟨Z634,(R u98 Z1838 98),Z2691,Z3906⟩,⟨(R u82 Z902 82),Z2041,Z2968,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4028 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z997 82),Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z309,Z4132,Z309,Z309⟩,(R u18 Z1290 18),Z2256,Z3491⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z718,Z1905,Z2757,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4047 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,Z2117,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z377,Z4159,Z377,Z377⟩,Z1344,(R u61 Z2282 61),Z3553⟩,⟨Z593,Z1778,(R (R Z2539 u97 97) u114 114),Z3828⟩,⟨Z781,Z1955,(R Z2805 u114 114),Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2166,(R Z3229 u128 128)⟩,⟨(R u1 Z414 1),(R u96 Z1439 96),Z2329,Z3635⟩,⟨Z619,(R u34 Z1803 34),Z2647,Z3868⟩,⟨(R u96 Z822 96),Z2016,(R u61 Z2919 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z275,Z4114,Z275,Z275⟩,(R u96 Z1225 96),(R (R Z2222 u111 111) u123 123),Z3399⟩,⟨Z460,Z1545,Z2362,Z3703⟩,⟨(R (R Z665 u79 79) u93 93),Z1850,(R Z2695 u114 114),Z3912⟩,⟨(R u82 Z910 82),Z2045,Z2994,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4012,(R u1 Z12 1),(R u1 Z12 1)⟩,Z935,Z2053,Z3003⟩,⟨⟨Z283,Z4120,Z283,Z283⟩,Z1235,Z2231,Z3434⟩,⟨Z489,(R u96 (R u95 Z1635 95) 96),Z2368,Z3721⟩,⟨Z694,Z1882,(R u61 Z2705 61),Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4033 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1008 82),Z2093,Z3113⟩,⟨⟨Z317,Z4139,Z317,Z317⟩,(R u82 Z1316 82),Z2262,Z3500⟩,⟨Z531,(R u98 Z1736 98),(R Z2461 u64 64),Z3787⟩,⟨Z723,(R u34 Z1924 34),Z2782,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z176,(R Z4054 u93 93),Z176,Z176⟩,(R u18 Z1089 18),(R u34 Z2137 34),(R u61 Z3149 61)⟩,⟨⟨Z391,Z4165,Z391,Z391⟩,(R (R Z1366 u31 31) u59 59),(R u61 Z2296 61),Z3574⟩,⟨Z606,Z1789,Z2594,Z3847⟩,⟨Z790,(R (R Z1984 u47 47) u55 55),(R (R Z2884 u55 55) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3323⟩,⟨(R u1 Z426 1),(R u61 Z1465 61),Z2341,Z3644⟩,⟨Z625,(R u34 Z1815 34),Z2670,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z2958,(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4018 u87 87) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,Z2057,(R Z3012 u114 114)⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,Z1248,Z2240,Z3458⟩,⟨(R Z510 u66 66),(R u96 Z1644 96),Z2374,Z3756⟩,⟨Z703,Z1892,Z2736,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4039 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z2103,(R Z3121 u123 123)⟩,⟨⟨Z333,Z4151,Z333,Z333⟩,(R u82 Z1325 82),Z2268,Z3527⟩,⟨(R (R Z559 u79 79) u91 91),Z1752,(R (R Z2485 u111 111) u128 128),Z3799⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1938 98),Z2789,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4059 u93 93),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1107 82),(R u98 Z2152 98),Z3221⟩,⟨Z401,Z1403,Z2320,Z3579⟩,⟨Z612,(R Z1794 u97 97),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R u96 Z815 96),Z1997,Z2904,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1185,Z2205,Z3328⟩,⟨(R u65 Z441 65),Z1500,Z2345,Z3670⟩,⟨Z631,(R u98 Z1829 98),Z2681,(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,(R Z2963 u125 125),(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4024 u87 87),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,Z2061,Z3071⟩,⟨⟨Z305,Z4129,Z305,Z305⟩,(R (R Z1282 u91 91) u93 93),Z2253,Z3465⟩,⟨Z518,(R u34 (R u1 Z1663 1) 34),Z2380,Z3762⟩,⟨Z714,(R Z1900 u97 97),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,(R Z2114 u97 97),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4156,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u82 Z1332 82),Z2273,Z3540⟩,⟨Z571,Z1768,Z2525,Z3817⟩,⟨Z777,(R u98 Z1948 98),Z2799,Z3952⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4063 u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1114 82),(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z405,Z1436,(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z616,(R u34 Z1800 34),(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨(R u96 Z819 96),(R (R Z2010 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z247,Z4111,Z247,Z247⟩,(R u96 Z1222 96),(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨(R u65 Z449 65),(R u96 Z1540 96),Z2358,Z3686⟩,⟨Z643,(R u98 Z1839 98),Z2692,Z3907⟩,⟨(R u82 Z903 82),Z2042,Z2977,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4029 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),Z2068,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z310,Z4135,Z310,Z310⟩,(R u18 Z1297 18),Z2257,Z3493⟩,⟨Z524,(R u34 Z1720 34),(R Z2457 u47 47),Z3771⟩,⟨Z719,(R u34 Z1910 34),Z2767,Z3936⟩⟩,⟨⟨⟨Z139,(R Z4048 u91 91),Z139,Z139⟩,(R (R Z1070 u87 87) u93 93),(R u34 Z2122 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z378,Z4160,Z378,Z378⟩,Z1349,(R u61 Z2284 61),Z3559⟩,⟨Z594,Z1779,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z782,Z1958,Z2859,Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z2170,Z3317⟩,⟨(R u1 Z417 1),Z1440,Z2330,Z3637⟩,⟨Z620,(R u34 Z1810 34),Z2652,Z3869⟩,⟨(R u96 Z823 96),Z2017,(R u61 Z2931 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z276,Z4115,Z276,Z276⟩,(R u96 Z1226 96),Z2223,Z3403⟩,⟨Z471,Z1546,Z2363,Z3704⟩,⟨(R (R Z667 u79 79) u93 93),Z1852,(R Z2696 u114 114),Z3913⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2046,Z2995,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4015,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z937,Z2054,Z3004⟩,⟨⟨Z287,Z4121,Z287,Z287⟩,Z1236,Z2233,Z3437⟩,⟨Z497,(R u96 (R u95 Z1637 95) 96),Z2369,Z3722⟩,⟨Z695,Z1886,(R u61 Z2708 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4034 u91 91) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1009 82),Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z319,Z4140,Z319,Z319⟩,(R u82 Z1319 82),Z2265,Z3505⟩,⟨Z534,(R u98 Z1739 98),(R (R Z2482 u111 111) u128 128),Z3789⟩,⟨Z726,(R u98 Z1932 98),Z2783,Z3942⟩⟩,⟨⟨⟨Z184,(R Z4055 u93 93),Z184,Z184⟩,(R u18 Z1094 18),(R u98 Z2145 98),Z3177⟩,⟨⟨Z395,Z4166,Z395,Z395⟩,(R (R Z1367 u31 31) u59 59),Z2307,Z3575⟩,⟨Z607,Z1790,Z2604,Z3848⟩,⟨Z792,Z1985,Z2897,(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3324⟩,⟨Z429,(R u61 Z1466 61),Z2342,Z3661⟩,⟨Z626,(R u98 Z1826 98),Z2678,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,(R (R Z2959 u123 123) u125 125),(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,Z953,Z2058,(R Z3013 u114 114)⟩,⟨⟨(R Z296 u66 66),Z4125,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1251,Z2242,Z3460⟩,⟨Z512,(R u96 Z1646 96),Z2375,Z3758⟩,⟨Z704,Z1893,(R (R Z2747 u119 119) u125 125),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,Z2106,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4153,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u82 Z1328 82),Z2269,Z3536⟩,⟨(R (R Z561 u79 79) u91 91),Z1763,(R (R Z2486 u111 111) u128 128),Z3800⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1942 98),Z2793,Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4060 u93 93),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3222⟩,⟨Z402,Z1404,(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z613,(R Z1795 u97 97),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),(R (R Z2906 u119 119) u128 128),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,Z2211,Z3333⟩,⟨(R u65 Z443 65),Z1508,Z2354,Z3680⟩,⟨Z632,(R u98 Z1836 98),Z2682,(R Z3901 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,(R (R Z2964 u123 123) u125 125),(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4025 u87 87),Z88,Z88⟩,(R u18 Z981 18),Z2062,Z3091⟩,⟨⟨Z307,Z4130,Z307,Z307⟩,(R (R Z1287 u91 91) u93 93),Z2254,Z3467⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),Z2381,Z3763⟩,⟨Z715,(R Z1901 u97 97),Z2753,Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4045 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R Z2115 u97 97),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z353,Z4157,Z353,Z353⟩,(R u82 Z1334 82),Z2275,Z3542⟩,⟨Z588,Z1769,(R (R Z2537 u97 97) u114 114),Z3823⟩,⟨Z778,(R u98 Z1949 98),(R Z2802 u114 114),Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4064 u93 93),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z406,(R u96 Z1437 96),(R Z2327 u125 125),Z3632⟩,⟨Z617,(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u96 Z820 96),Z2011,(R Z2911 u128 128),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z249,Z4112,Z249,Z249⟩,(R u96 Z1223 96),(R Z2220 u123 123),Z3395⟩,⟨(R u65 Z450 65),(R u96 Z1541 96),Z2359,Z3688⟩,⟨Z651,(R u98 Z1840 98),Z2693,Z3908⟩,⟨(R u82 Z906 82),Z2043,Z2990,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4030 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),Z2085,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z314,Z4136,Z314,Z314⟩,(R u18 Z1303 18),Z2258,Z3495⟩,⟨Z525,(R u34 Z1723 34),(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨Z720,(R u34 Z1911 34),Z2768,Z3937⟩⟩,⟨⟨⟨Z146,(R Z4049 u91 91),Z146,Z146⟩,Z1076,(R u34 Z2125 34),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z382,Z4161,Z382,Z382⟩,Z1355,(R u61 Z2286 61),Z3560⟩,⟨Z595,Z1780,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z784,(R (R Z1979 u47 47) u55 55),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4091,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,Z2179,Z3318⟩,⟨(R u1 Z421 1),(R u61 Z1454 61),Z2331,Z3639⟩,⟨Z621,(R u34 Z1811 34),Z2654,Z3872⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z2946,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z277,Z4116,Z277,Z277⟩,Z1227,Z2226,Z3418⟩,⟨Z472,(R Z1551 u93 93),Z2364,Z3706⟩,⟨(R (R Z668 u79 79) u93 93),Z1877,(R Z2697 u114 114),Z3914⟩,⟨Z917,Z2047,Z2997,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,Z938,Z2055,Z3007⟩,⟨⟨Z288,Z4122,Z288,Z288⟩,Z1239,Z2235,Z3439⟩,⟨Z498,(R u96 (R u95 Z1638 95) 96),Z2370,Z3724⟩,⟨Z700,Z1887,(R u61 Z2720 61),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4036 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1010 82),Z2100,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z320,Z4143,Z320,Z320⟩,(R u82 Z1322 82),Z2266,Z3506⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2483 u111 111),Z3791⟩,⟨Z735,(R u98 Z1936 98),Z2787,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z185,(R Z4056 u93 93),Z185,Z185⟩,Z1100,(R u98 Z2148 98),(R u61 Z3183 61)⟩,⟨⟨Z398,Z4167,Z398,Z398⟩,Z1394,Z2309,Z3577⟩,⟨Z608,Z1791,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z795,Z1988,Z2898,(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),Z2198,Z3325⟩,⟨(R u65 Z434 65),(R u61 Z1467 61),Z2343,Z3665⟩,⟨Z627,(R u98 Z1827 98),Z2679,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,(R (R Z2960 u123 123) u125 125),(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4022 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z964 u87 87) u91 91),Z2059,(R Z3015 u114 114)⟩,⟨⟨(R Z298 u66 66),Z4127,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1260,Z2250,Z3463⟩,⟨Z516,(R u96 Z1649 96),Z2376,Z3760⟩,⟨Z705,Z1894,(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4041 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z2109,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4154,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u82 Z1329 82),Z2270,Z3538⟩,⟨(R (R Z563 u79 79) u91 91),Z1765,Z2488,Z3810⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1943 98),Z2794,Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4061 u93 93),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3223⟩,⟨Z403,(R u96 Z1432 96),(R Z2324 u111 111),Z3596⟩,⟨Z614,(R Z1796 u97 97),Z2623,Z3861⟩,⟨(R u96 Z817 96),(R (R Z2008 u111 111) u119 119),(R (R Z2907 u119 119) u128 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1189,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨(R u65 Z446 65),(R u96 Z1538 96),Z2356,Z3683⟩,⟨Z633,(R u98 Z1837 98),Z2690,(R Z3902 u93 93)⟩,⟨(R u82 Z901 82),Z2040,Z2965,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4026 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),Z2063,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z308,Z4131,Z308,Z308⟩,Z1288,Z2255,Z3488⟩,⟨Z520,(R u34 (R u1 Z1668 1) 34),Z2435,Z3764⟩,⟨Z716,(R Z1903 u97 97),Z2755,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4046 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,(R Z2116 u97 97),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z361,Z4158,Z361,Z361⟩,Z1337,Z2276,Z3543⟩,⟨Z590,Z1777,(R (R Z2538 u97 97) u114 114),Z3826⟩,⟨Z779,(R u98 Z1950 98),(R Z2804 u114 114),Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4079,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z411 1),(R u96 Z1438 96),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨Z618,(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z821,Z2014,Z2912,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z261,Z4113,Z261,Z261⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3397⟩,⟨(R u65 Z452 65),(R u96 Z1542 96),Z2361,Z3697⟩,⟨Z653,(R u98 Z1841 98),(R Z2694 u114 114),Z3909⟩,⟨(R u82 Z907 82),Z2044,Z2992,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4031 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z2089,Z3111⟩,⟨⟨Z315,Z4137,Z315,Z315⟩,(R u18 Z1306 18),Z2259,Z3496⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z721,(R u34 Z1916 34),Z2778,Z3938⟩⟩,⟨⟨⟨Z172,(R Z4051 u93 93),Z172,Z172⟩,(R u18 Z1077 18),(R u34 Z2128 34),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z384,Z4162,Z384,Z384⟩,(R (R Z1363 u31 31) u59 59),(R u61 Z2293 61),Z3561⟩,⟨Z599,Z1781,(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z786,(R (R Z1982 u47 47) u55 55),(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4093,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1135,(R (R Z2191 u47 47) u59 59),Z3319⟩,⟨(R u1 Z423 1),(R u61 Z1456 61),Z2332,Z3641⟩,⟨Z622,(R u34 Z1812 34),Z2664,Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z2947,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z281,Z4118,Z281,Z281⟩,(R u96 Z1228 96),Z2229,Z3428⟩,⟨(R Z484 u2 2),(R u96 (R u95 Z1633 95) 96),Z2365,Z3716⟩,⟨(R (R Z670 u79 79) u93 93),Z1880,(R Z2699 u114 114),Z3915⟩,⟨Z922,Z2051,Z2998,Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
