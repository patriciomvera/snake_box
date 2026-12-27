import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115490054320) (lf 132507057660081) (lf 15033909344)) (node (lf 1253401) (lf 183623744045126) (lf 3162371) (lf 16242221170)) (node (lf 15637815465) (lf 123709622509769) (lf 3285391) (lf 15637815465)) (node (lf 7852236853) (lf 8634112179769926238370) (lf 117658213859356) (lf 7852236853))) (node (node (lf 13355835527) (lf 1876173) (lf 2007157) (lf 1876160)) (node (lf 51131384569869) (lf 132505178595533) (lf 3326245) (lf 51131384569869)) (node (lf 1417261) (lf 121510733439131) (lf 3375481) (lf 1417261)) (node (lf 12282388647) (lf 15504007335) (lf 14362632278) (lf 12282388647))) (node (node (lf 15944059559947) (lf 13490512009) (lf 2040023) (lf 16913031292)) (node (lf 811043) (lf 133605361344659) (lf 3359055) (lf 811043)) (node (lf 96768768688270) (lf 68725718556701) (lf 3383707) (lf 96768768688270)) (node (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 14362722390) (lf 9150418326558640242840))) (node (node (lf 10403094675) (lf 8043708269824413548682) (lf 1121530463204868280) (lf 15369715802)) (node (lf 96218610196615) (lf 14564384967) (lf 3440993) (lf 96218610196615)) (node (lf 106114751733905) (lf 9298154428528259072156) (lf 11678187544) (lf 106114751733905)) (node (lf 139101174472891) (lf 68727060930605) (lf 14362787926) (lf 139101174472891)))) (node (node (node (lf 1597575) (lf 581699) (lf 132506990543024) (lf 15704997994)) (node (lf 828750302635262088) (lf 114363102478478) (lf 3449251) (lf 133056342933606)) (node (lf 1400875) (lf 119311441666201) (lf 3457393) (lf 1400875)) (node (lf 12148170901) (lf 860261) (lf 131951865233436) (lf 12148170901))) (node (node (lf 900803498022609030) (lf 56630687899719) (lf 68727597867093) (lf 16241918066)) (node (lf 6936696433977169445004) (lf 132505178595473) (lf 3211569) (lf 6936696433977169445004)) (node (lf 7315234829) (lf 120960977617050) (lf 3473785) (lf 7315234829)) (node (lf 66524279021593) (lf 66528037642343) (lf 15436374118) (lf 66524279021593))) (node (node (lf 96216999387275) (lf 14564270217) (lf 1990839) (lf 131955220676686)) (node (lf 1859747) (lf 7852433429) (lf 3359063) (lf 1859747)) (node (lf 62125695672337) (lf 139103322218715) (lf 12483428368) (lf 62125695672337)) (node (lf 846779546229620890) (lf 1630362445917470762) (lf 1876142) (lf 846779546229620890))) (node (node (lf 14161436819) (lf 14027432139) (lf 68726792364093) (lf 136354072559706)) (node (lf 127005338427527) (lf 53332287348761) (lf 3342691) (lf 127005338427527)) (node (lf 1466419) (lf 193520556769360) (lf 13087473688) (lf 1466419)) (node (lf 139100906021037) (lf 139104396091597) (lf 1876150) (lf 139100906021037)))) (node (node (node (lf 1335443) (lf 1663171) (lf 1666395641519816754) (lf 16912957564)) (node (lf 102814874558611) (lf 62128917192783) (lf 3522833) (lf 138554169589866)) (node (lf 102815948431499) (lf 123709622395033) (lf 3359091) (lf 102815948431499)) (node (lf 16443187381) (lf 1908965) (lf 1425571) (lf 16443187381))) (node (node (lf 5033271307) (lf 127007486173319) (lf 139104664576181) (lf 14631329882)) (node (lf 106113677893777) (lf 1728595) (lf 3277117) (lf 106113677893777)) (node (lf 12685025453) (lf 1810525) (lf 3219847) (lf 12685025453)) (node (lf 106115288719529) (lf 108807751456828358694338600) (lf 16644333688) (lf 106115288719529))) (node (node (lf 113811198697611) (lf 58829979623499) (lf 1117025763931635894) (lf 126458199326806)) (node (lf 1482921) (lf 14295916693) (lf 3391835) (lf 1482921)) (node (lf 132503030849709) (lf 121510733389981) (lf 119856431841296) (lf 132503030849709)) (node (lf 102816283967642) (lf 129758144512202) (lf 16241770610) (lf 102816283967642))) (node (node (lf 29139004497941) (lf 15906513101) (lf 1711436585126035516) (lf 128657893703776)) (node (lf 3288670247) (lf 66526426865689) (lf 3457383) (lf 3288670247)) (node (lf 102816485367955) (lf 123709890896033) (lf 136349643374616) (lf 102816485367955)) (node (lf 106115557073053) (lf 8855504637150434525356) (lf 16241836146) (lf 106115557073053)))) (node (node (node (lf 9597689991) (lf 1679555) (lf 16443662515) (lf 14362869846)) (node (lf 120409073868939) (lf 62128917192777) (lf 3195173) (lf 136355683172466)) (node (lf 129204361715851) (lf 1558296054712647754) (lf 3506547) (lf 129204361715851)) (node (lf 9002857885867424759956) (lf 1612345848116297798) (lf 1523875) (lf 9002857885867424759956))) (node (node (lf 13624270987) (lf 7047094345) (lf 9150688575524852891828) (lf 15705071722)) (node (lf 123708011454609) (lf 120410819158163) (lf 3178821) (lf 123708011454609)) (node (lf 97318524510351) (lf 53332555816989) (lf 3441021) (lf 97318524510351)) (node (lf 106115288703129) (lf 136905372803241) (lf 1573038) (lf 106115288703129))) (node (node (lf 1225023080250834952) (lf 129207314784459) (lf 1693419988130267192) (lf 136353804124246)) (node (lf 1876149) (lf 16443416725) (lf 3539291) (lf 1876149)) (node (lf 106114751783057) (lf 139103322218653) (lf 133050571571216) (lf 106114751783057)) (node (lf 1423171020843745308) (lf 1941613) (lf 1573046) (lf 1423171020843745308))) (node (node (lf 204807) (lf 1695823) (lf 139104597410012) (lf 138553498501216)) (node (lf 12416524455) (lf 66526426767385) (lf 3441003) (lf 12416524455)) (node (lf 133603213598867) (lf 123709555343520) (lf 12483526684) (lf 133603213598867)) (node (lf 106115557171377) (lf 1657386792527921200) (lf 1523779) (lf 106115557171377))))) (node (node (node (node (lf 1138823) (lf 106115490054304) (lf 132506789224625) (lf 1523813)) (node (lf 5972893705) (lf 114912858300559) (lf 3293443) (lf 16644874360)) (node (lf 15637881001) (lf 136904298930391) (lf 3375473) (lf 15637881001)) (node (lf 7852171285) (lf 8929260084949279064226) (lf 119857237147676) (lf 7852171285))) (node (node (lf 13356032135) (lf 1026937276964864194) (lf 68727597867123) (lf 15436611686)) (node (lf 1279072875734867988) (lf 123709085573321) (lf 3162411) (lf 1279072875734867988)) (node (lf 3020251149) (lf 121510733373595) (lf 3408249) (lf 3020251149)) (node (lf 101167352135846) (lf 127008828350631) (lf 14630469667) (lf 101167352135846))) (node (node (lf 24740957921293) (lf 14564335817) (lf 2039991) (lf 117661569302606)) (node (lf 1368227) (lf 8929188018558074372242) (lf 3408207) (lf 1368227)) (node (lf 96768768655502) (lf 68725718491165) (lf 85771570872336) (lf 96768768655502)) (node (lf 103916399648939) (lf 1925227) (lf 14631157850) (lf 103916399648939))) (node (node (lf 12013707411) (lf 8634004080183119200394) (lf 2072701) (lf 128657491050586)) (node (lf 127005338443943) (lf 118761685926086) (lf 3473761) (lf 127005338443943)) (node (lf 132504104607913) (lf 1843297) (lf 12215058456) (lf 132504104607913)) (node (lf 103916399665309) (lf 139104396091627) (lf 14631223386) (lf 103916399665309)))) (node (node (node (lf 1204363) (lf 614467) (lf 132506722107568) (lf 16107651184)) (node (lf 972878685320454292) (lf 114363102445710) (lf 3482023) (lf 136354877866086)) (node (lf 1342096881098178570) (lf 136904298930389) (lf 3482023) (lf 1342096881098178570)) (node (lf 16443154611) (lf 893029) (lf 136349911810076) (lf 16443154611))) (node (node (lf 900812294115631238) (lf 56630687948871) (lf 68727597867061) (lf 16644571256)) (node (lf 8117414157133615939732) (lf 132506252353741) (lf 3162419) (lf 8117414157133615939732)) (node (lf 11879686315) (lf 120960977551514) (lf 3506553) (lf 11879686315)) (node (lf 1405154423310975000) (lf 62129454243913) (lf 15704809578) (lf 1405154423310975000))) (node (node (lf 96216999387271) (lf 15638012041) (lf 1892567) (lf 133054732320846)) (node (lf 10773348927599370633250) (lf 14564368595) (lf 3408215) (lf 10773348927599370633250)) (node (lf 62125695639569) (lf 139103053766869) (lf 12886081552) (lf 62125695639569)) (node (lf 103366643826858) (lf 1630362445917274154) (lf 15436464230) (lf 103366643826858))) (node (node (lf 945853788618653843) (lf 14832738507) (lf 1711436585663037532) (lf 138553095848026)) (node (lf 8486285992611741450374) (lf 66526426882073) (lf 3359079) (lf 8486285992611741450374)) (node (lf 1378130076700524562) (lf 1585320401323098192) (lf 117657945423896) (lf 1378130076700524562)) (node (lf 139100906021021) (lf 139104396091565) (lf 15436529766) (lf 139100906021021)))) (node (node (node (lf 1597587) (lf 1728707) (lf 1666395641519685682) (lf 1572931)) (node (lf 102814874558603) (lf 53331750412305) (lf 3522841) (lf 133057014022256)) (node (lf 129205167038635) (lf 9150562459341049888920) (lf 3391859) (lf 129205167038635)) (node (lf 12685058197) (lf 1941733) (lf 1490979) (lf 12685058197))) (node (node (lf 5033517067) (lf 8486466154191170060422) (lf 139104933028021) (lf 15033983072)) (node (lf 123708011454621) (lf 63227623530515) (lf 3309885) (lf 123708011454621)) (node (lf 15906250925) (lf 53332555817045) (lf 3375485) (lf 15906250925)) (node (lf 106115288719513) (lf 136905372803303) (lf 16912769148) (lf 106115288719513))) (node (node (lf 113811198697607) (lf 58829979639883) (lf 2039929) (lf 128657222615126)) (node (lf 1876137) (lf 14832836821) (lf 3440987) (lf 1876137)) (node (lf 106114751783081) (lf 139103053766813) (lf 123154966773776) (lf 106114751783081)) (node (lf 1548349) (lf 129758144512170) (lf 16644423800) (lf 1548349))) (node (node (lf 46731190542357) (lf 15906611405) (lf 139104664527069) (lf 131956428636256)) (node (lf 7046832169) (lf 66526963769417) (lf 3342697) (lf 7046832169)) (node (lf 133603213615283) (lf 123709823844560) (lf 10940022812) (lf 133603213615283)) (node (lf 139101174472877) (lf 9298226494919463764140) (lf 16644489336) (lf 139101174472877)))) (node (node (node (lf 11208302727) (lf 1679561) (lf 16309313715) (lf 14631305306)) (node (lf 981870491076804746) (lf 62127843385361) (lf 3227941) (lf 138555109113976)) (node (lf 129205167022219) (lf 190221686366290) (lf 3539315) (lf 129205167022219)) (node (lf 101717107957927) (lf 1612345848116297766) (lf 1572899) (lf 101717107957927))) (node (node (lf 11476885643) (lf 14027399367) (lf 9298276040562678857908) (lf 16107724912)) (node (lf 1008894837687255184) (lf 133604958691475) (lf 3293509) (lf 1008894837687255184)) (node (lf 96218744414351) (lf 68725718605853) (lf 3473789) (lf 96218744414351)) (node (lf 136902151184565) (lf 132506789159081) (lf 1425475) (lf 136902151184565))) (node (node (lf 1225023082331250700) (lf 129207314800843) (lf 1693419988130136120) (lf 138552827412566)) (node (lf 1026919682631073954) (lf 1761367) (lf 3318163) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 139103053717661) (lf 136349106503696) (lf 132504104607919)) (node (lf 106115557187765) (lf 68727060930667) (lf 1491011) (lf 106115557187765))) (node (node (lf 712729) (lf 1504246261309063238) (lf 139104597409980) (lf 15436914790)) (node (lf 15637749927) (lf 123709622509781) (lf 3457387) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 1859683) (lf 12886179868) (lf 8929043885775664726162)) (node (lf 106115557171361) (lf 1657386792527724592) (lf 1597626) (lf 106115557171361))))) (node (node (node (node (lf 1204359) (lf 106115489988768) (lf 132506990739664) (lf 1876154)) (node (lf 10330573028832560971784) (lf 114363102478534) (lf 3326211) (lf 16913309820)) (node (lf 15637749897) (lf 123709622509721) (lf 3408241) (lf 15637749897)) (node (lf 12416622771) (lf 8929278099347788546210) (lf 123155772080156) (lf 12416622771))) (node (node (lf 891803995215036551) (lf 1630279) (lf 66528306159669) (lf 15705047146)) (node (lf 1279072875734867980) (lf 132505178595529) (lf 3309867) (lf 1279072875734867980)) (node (lf 4094042157) (lf 120410684874907) (lf 3424633) (lf 4094042157)) (node (lf 1515577) (lf 1044962122311188646) (lf 14631067738) (lf 1515577))) (node (node (lf 918828891648401546) (lf 15638077641) (lf 1990887) (lf 119860592590926)) (node (lf 1400995) (lf 8929206032956583854226) (lf 3440975) (lf 1400995)) (node (lf 96218677297294) (lf 123709890978005) (lf 11678122000) (lf 96218677297294)) (node (lf 103916399583387) (lf 59930565173323) (lf 15033811040) (lf 103916399583387))) (node (node (lf 12013756563) (lf 8634058123378647646346) (lf 68727329366077) (lf 131956025983066)) (node (lf 100617059360903) (lf 1777753) (lf 3490145) (lf 100617059360903)) (node (lf 132504104607889) (lf 193520556802136) (lf 12483493912) (lf 132504104607889)) (node (lf 139100906021045) (lf 132507057873069) (lf 15033876576) (lf 139100906021045)))) (node (node (node (lf 1335435) (lf 811075) (lf 1990771) (lf 16241868914)) (node (lf 972878684850651272) (lf 113813011087502) (lf 3383707) (lf 138553901154406)) (node (lf 102816082665643) (lf 123709622493337) (lf 3506545) (lf 102816082665643)) (node (lf 12685090997) (lf 958565) (lf 138548935098396) (lf 12685090997))) (node (node (lf 900812294652502150) (lf 113812943986823) (lf 112434528969722038816768052) (lf 16913006716)) (node (lf 8117414155484147122316) (lf 132506252353737) (lf 3211577) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 990912328639266970) (lf 3539321) (lf 12684992683)) (node (lf 106115288719541) (lf 66528037642313) (lf 16107462768) (lf 106115288719541))) (node (node (lf 113809185431687) (lf 1663051) (lf 1892535) (lf 123159664394326)) (node (lf 1417379) (lf 14832804051) (lf 3490135) (lf 1417379)) (node (lf 1369121227708629008) (lf 121510733455517) (lf 113259361976336) (lf 1369121227708629008)) (node (lf 103366643826842) (lf 1630361895557480490) (lf 15704899690) (lf 103366643826842))) (node (node (lf 1220629) (lf 15906480331) (lf 1711436585663037500) (lf 15369764960)) (node (lf 8486322021408760414342) (lf 66526963769429) (lf 3408231) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 123709890961617) (lf 123155503644696) (lf 102816619602099)) (node (lf 106115557138589) (lf 132507057627309) (lf 15704965226) (lf 106115557138589)))) (node (node (node (lf 873787397950750854) (lf 1859779) (lf 1666395090623021106) (lf 1597632)) (node (lf 120409073885339) (lf 62127843434513) (lf 3522845) (lf 136355548954736)) (node (lf 102816082649227) (lf 9150593986187708924056) (lf 3424627) (lf 102816082649227)) (node (lf 16443220149) (lf 2007269) (lf 1491107) (lf 16443220149))) (node (node (lf 10403045515) (lf 1646665) (lf 9298276040563618513108) (lf 1876163)) (node (lf 106113677861009) (lf 63228026216531) (lf 3350935) (lf 106113677861009)) (node (lf 15906349229) (lf 53332555817037) (lf 3391869) (lf 15906349229)) (node (lf 136902151184567) (lf 132506789404873) (lf 1491118) (lf 136902151184567))) (node (node (lf 927820697673220230) (lf 99740291179273090748661770) (lf 66528306077785) (lf 131955757547606)) (node (lf 1482925) (lf 16443449557) (lf 3473755) (lf 1482925)) (node (lf 97318524493969) (lf 139103322218709) (lf 15369109520) (lf 97318524493969)) (node (lf 68723570810909) (lf 129758144315562) (lf 16912859260) (lf 68723570810909))) (node (node (lf 954848893111279762) (lf 14832738445) (lf 139104664395965) (lf 133055940280416)) (node (lf 7046897705) (lf 53332287234073) (lf 3359083) (lf 7046897705)) (node (lf 102816619585683) (lf 123709823844512) (lf 11678220316) (lf 102816619585683)) (node (lf 9298010295745849426076) (lf 9298240007367613317292) (lf 16912924796) (lf 9298010295745849426076)))) (node (node (node (lf 13355786375) (lf 1745097) (lf 16309182643) (lf 15033958496)) (node (lf 1286173) (lf 62128917192721) (lf 3260709) (lf 1286173)) (node (lf 8633859947400709554314) (lf 190221686366282) (lf 3309941) (lf 8633859947400709554314)) (node (lf 12416639155) (lf 1612345298024710182) (lf 1573027) (lf 12416639155))) (node (node (lf 13624369291) (lf 14564270279) (lf 2040051) (lf 16241942642)) (node (lf 352291) (lf 133605361377491) (lf 3342661) (lf 352291)) (node (lf 792729753094504590) (lf 68725987057741) (lf 3506557) (lf 792729753094504590)) (node (lf 106115288604825) (lf 8855486620552901755048) (lf 1597614) (lf 106115288604825))) (node (node (lf 114909770817679) (lf 129206509461643) (lf 1693419987324829752) (lf 123159932829786)) (node (lf 1368103) (lf 1540279456911474758) (lf 3375457) (lf 1368103)) (node (lf 106114751766673) (lf 139103053652125) (lf 138548129792016) (lf 106114751766673)) (node (lf 106115557187757) (lf 68726792478765) (lf 1597622) (lf 106115557187757))) (node (node (lf 712723) (lf 183623811194954) (lf 139104597278908) (lf 15705350250)) (node (lf 12416589993) (lf 136903762043093) (lf 3506539) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 63229100089443) (lf 13087506460) (lf 8929061900174174208146)) (node (lf 106115557105825) (lf 1657386792259289136) (lf 14362820694) (lf 106115557105825))))) (node (node (node (node (lf 1335431) (lf 106115221553312) (lf 132506990739632) (lf 15436562534)) (node (lf 119309428072601) (lf 936862535504150670) (lf 3350935) (lf 128658296356966)) (node (lf 8560118009301034123400) (lf 136903762043081) (lf 3441009) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 827491) (lf 15369207836) (lf 12685058227))) (node (node (lf 40133852274697) (lf 56630151028807) (lf 68727329415221) (lf 16107700336)) (node (lf 121506840682651) (lf 132506252353743) (lf 3326251) (lf 121506840682651)) (node (lf 4094009357) (lf 120960977617098) (lf 3449251) (lf 4094009357)) (node (lf 66524279119897) (lf 1908841) (lf 15033720928) (lf 66524279119897))) (node (node (lf 918828892453707914) (lf 15638143177) (lf 1990871) (lf 123159127523406)) (node (lf 1466531) (lf 5704933397) (lf 3457359) (lf 1466531)) (node (lf 1450033) (lf 123709890977997) (lf 12214992912) (lf 1450033)) (node (lf 102816351084699) (lf 1630362445917470794) (lf 1425509) (lf 102816351084699))) (node (node (lf 14161240211) (lf 5167996941) (lf 68727329235005) (lf 133055537627226)) (node (lf 127005875364007) (lf 66526963769431) (lf 3514795) (lf 127005875364007)) (node (lf 8855234388183685070992) (lf 193520556802128) (lf 12886147096) (lf 8855234388183685070992)) (node (lf 103916399599773) (lf 139104127639725) (lf 1491045) (lf 103916399599773)))) (node (node (node (lf 1597579) (lf 1630403) (lf 1666395641519816786) (lf 16644522104)) (node (lf 972878685320454280) (lf 1712209) (lf 3457297) (lf 136355146301546)) (node (lf 129204361732267) (lf 136904298930377) (lf 3539313) (lf 129204361732267)) (node (lf 12416622741) (lf 1876195) (lf 1425443) (lf 12416622741))) (node (node (lf 1138699) (lf 118211393151111) (lf 139104664576213) (lf 14630469699)) (node (lf 106113677893785) (lf 132505178546321) (lf 3244349) (lf 106113677893785)) (node (lf 15906218155) (lf 120410617757850) (lf 3187075) (lf 15906218155)) (node (lf 101717107974297) (lf 66528037642281) (lf 16241680498) (lf 101717107974297))) (node (node (lf 113811198713999) (lf 58829174317131) (lf 1761463) (lf 15369683030)) (node (lf 1417385) (lf 16443416787) (lf 3359067) (lf 1417385)) (node (lf 106114751783085) (lf 139103053766861) (lf 117657408552976) (lf 106114751783085)) (node (lf 103366643761306) (lf 130307900137643) (lf 16107552880) (lf 103366643761306))) (node (node (lf 15944596496403) (lf 14832771277) (lf 1711436585662906428) (lf 126458870415456)) (node (lf 1384489) (lf 53332287332377) (lf 3424615) (lf 1384489)) (node (lf 100617462112403) (lf 123709890961569) (lf 15369175064) (lf 100617462112403)) (node (lf 139101174472885) (lf 9298240007368016167084) (lf 16107618416) (lf 139101174472885)))) (node (node (node (lf 1105927) (lf 11953940565911115726914) (lf 16443662547) (lf 13825998926)) (node (lf 120409073868947) (lf 62127843418129) (lf 3178789) (lf 138554572243056)) (node (lf 129205167055019) (lf 1794139) (lf 3473779) (lf 129205167055019)) (node (lf 16443154581) (lf 57731273482311) (lf 1523747) (lf 16443154581))) (node (node (lf 11476787339) (lf 7047028807) (lf 9298276040563618513076) (lf 15436636262)) (node (lf 123708011454617) (lf 118211795902611) (lf 3547567) (lf 123708011454617)) (node (lf 97318524510375) (lf 68725987057755) (lf 3416479) (lf 97318524510375)) (node (lf 101717107875993) (lf 132506789404841) (lf 1523886) (lf 101717107875993))) (node (node (lf 1187857) (lf 120410416455883) (lf 1693419988130267224) (lf 133055269191766)) (node (lf 1876141) (lf 16443482325) (lf 3490139) (lf 1876141)) (node (lf 132503030849705) (lf 139103322218701) (lf 131951059927056) (lf 132503030849705)) (node (lf 68723570745373) (lf 129207784521898) (lf 1523894) (lf 68723570745373))) (node (node (lf 204819) (lf 15906480269) (lf 139104127525053) (lf 136354475212896)) (node (lf 11879653543) (lf 66526963769369) (lf 3391851) (lf 11879653543)) (node (lf 133603213631667) (lf 123709823778976) (lf 12215091228) (lf 133603213631667)) (node (lf 9298023808193998979228) (lf 1657386792527921232) (lf 1573050) (lf 9298023808193998979228)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 1099011914909499570) (lf 1572965)) (node (lf 51131384569877) (lf 123709085573325) (lf 3309861) (lf 51131384569877)) (node (lf 8633913990596238000266) (lf 190221619183690) (lf 3252619) (lf 8633913990596238000266)) (node (lf 12416639143) (lf 15638257831) (lf 1597603) (lf 12416639143))) (node (node (lf 13624500363) (lf 15638012103) (lf 2040039) (lf 16644595832)) (node (lf 417827) (lf 120410953375891) (lf 3162443) (lf 417827)) (node (lf 96768768688294) (lf 68725987057693) (lf 3539325) (lf 96768768688294)) (node (lf 136902151184553) (lf 9150634525732254580904) (lf 13825851470) (lf 136902151184553))) (node (node (lf 7674638247921714299016) (lf 129207314768011) (lf 16712114393) (lf 14630559834)) (node (lf 100617059377319) (lf 14564384979) (lf 3408225) (lf 100617059377319)) (node (lf 132504104607917) (lf 8265136760400524181660) (lf 10939990040) (lf 132504104607917)) (node (lf 106115557187741) (lf 68727060930637) (lf 13825917006) (lf 106115557187741))) (node (node (lf 712711) (lf 183623811194950) (lf 139104060407996) (lf 16108003440)) (node (lf 11879653513) (lf 119311441764505) (lf 3539307) (lf 11879653513)) (node (lf 1482805) (lf 106993846205060452603936802) (lf 113260167282716) (lf 1482805)) (node (lf 106115288670369) (lf 132507057856721) (lf 14631256154) (lf 106115288670369))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2234ec2430445 0x13aa34fc28d0476 0xea433b44eb8a82 0x149c29246a18cde) (w 0x149429385068d47 0xc2618482228d4b 0x1a9e292852709c1 0x1aae22d86a986d2)) (q (w 0x1482356c3a908ad 0xea4356839909d6 0x12ec26d849e8d5f 0x13c2358c2170196) (w 0x9a434e44f18916 0x1ace2a085028d3b 0xda235ac1170289 0x5e400a46b7853a))) (q (q (w 0x14bc25546b9818e 0x117435283f88957 0x1af61ed83a90d77 0x1afe0a0803907a9) (w 0xdd41bb82cb0d39 0x36a165c32b0652 0x14dc26f46c18372 0x139c27246c38a6a)) (q (w 0x131e28584c68d8b 0x133a363c163040d 0x1b2e26e86c98a82 0x169631885a50029) (w 0x52318c6c90a65 0x52320c5b30c82 0x522cec6150b3a 0x522d3c5a70c66)))) (q (q (q (w 0x88a2ccc5fb0b32 0x88a2fdc3470546 0x8121abc35706aa 0x6f436046338266) (w 0xbfe17f83088d83 0x88a184c0e7027d 0x188430b86cd853e 0x84410983268d9f)) (q (w 0x13262a084c88da3 0x1b4e2ee85950029 0x1b560f9814f0409 0x17ca36bc34f0445) (w 0x1b662f285e105ce 0x36a36dc5370a69 0x16d436ec1db02a6 0x4c42eb85e90b2a))) (q (q (w 0x168436e85c08b2b 0x1b7609885fd0c9e 0x78434285b30d81 0x53c06d46df83ba) (w 0x1b8634285b30baa 0x1b8637081530ba9 0x168632785a101b5 0x72a327c4b9042d)) (q (w 0x11ea371c0c5018e 0x1b04372c393072a 0x16cc06d46c18dc6 0x6f436085b38d0a) (w 0x121c25046c18372 0x45c09f44878196 0x1b8e08b83d48943 0x1302373c15b0401))))) (q (q (q (q (w 0x9fc26e86e98a82 0x134629b84d08dd7 0x83c11944cb8996 0x1bbe29384c48ddb) (w 0x16462c885bd0029 0x1bc602881150281 0x102a075c0c301d5 0x9141df46f381f6)) (q (w 0x50a37ac409080e 0x1be606f86f782a6 0x1bee0ed816d0395 0x91e12182470815) (w 0xe12245c48b0a11 0x1bf6007803d07aa 0x1bfe2e082e70ba5 0x161433c833b0cb9))) (q (q (w 0xe4c13883f48b0b 0x1c0e2a084f48e03 0x8c414547058a42 0x33c06a81c08e0f) (w 0x934158832e8e13 0x1c3629385148e17 0x102c203826f07e5 0x14462a085108e1f)) (q (w 0x122429c47118a06 0xfca244c52508de 0x86c1f947138726 0x73238ac3bf0dea) (w 0x148a38bc185031a 0x14bc24047198db6 0x32c00084970903 0x1c7629b85128e37)))) (q (q (q (w 0x104438fc5110a41 0x144c29b84ec8e43 0x926124802a8a27 0x1a2e345844b0cb1) (w 0x1a2c21f84410ca1 0x10f422086568d17 0x1a6422386588e47 0x112432b47238e46)) (q (w 0x111c2f847258bc2 0x1c963928727889e 0xf22394c23b0dd9 0x1412246c48d09ea) (w 0x1ca414444f58db6 0xa941114729851a 0x3241c783828e57 0x1cbe19f846a8e5b))) (q (q (w 0xf5a398c25b0519 0x1172399c0370072 0x13021b5c36b0d4e 0x8c0a146b38d66) (w 0x1cde1f184788e6b 0x1ce622184410bc1 0x1cee21f843d0705 0x1cf6224844d0705)) (q (w 0x10e21a5c34b0dad 0x62c23e46d785aa 0x1d0604b83288e7f 0x50227dc50b09f5) (w 0x5023a1c12d0262 0x14dc27b40f781ee 0x1d160d8820089ef 0xfc23a3c2a50515)))))) (q (q (q (q (q (w 0xdf439147498802 0x149c27c468b8d16 0xb5c23f45158a2a 0x844109832e8e47) (w 0xa741d4836a8e97 0x12fe29784be86d7 0x11f22fdc3450bf5 0x8fc083474d83c2)) (q (w 0xf6c238474f8482 0x1d4e15e832e8ea3 0x1b3a3aac3db07f5 0x1b3e30b86150546) (w 0x88a3abc0350511 0xd1c1934759868e 0x102408083be8eb7 0xc041114405880a))) (q (q (w 0xc3c111430185f6 0x1d7618082e2861f 0x18ca366c2a30d99 0x52319c701026a) (w 0x8122afc5690abe 0x12e22b4c207031a 0x120610b80010902 0x11d623a81950875)) (q (w 0xdd2156c2ad0445 0xc4c25cc37904de 0x73a3afc21b043e 0x90c1ba476183ba) (w 0xb5423c424386ee 0x1d3e3a782328ec7 0x14321c0c38f0701 0xd2423e450d89ce)))) (q (q (q (w 0xcbc13583288ecb 0x111c22583828ecf 0xc9c01e82628707 0x9cc1f947698652) (w 0x1dae15a85e087e7 0xf1a3b6c163080d 0x2bc101476f87b6 0xc4418682228ee3)) (q (w 0xc3e185830e8ee7 0xc72156c2ab0559 0x6540e5477584a6 0x1aa422e47778316) (w 0x1de61d486a985ee 0x5123bdc3370639 0xf43ab40f781ee 0xc6c36583648eaf))) (q (q (w 0x139628684e48efb 0xd92286c29107ed 0x137c1b2477f85ee 0x85a29ac5350a6e) (w 0x11242da44bd897a 0x133627384cc8a6f 0xa12014c029020d 0x841424781851e)) (q (w 0xa1411987838512 0x1e1614883668467 0x16d23c3c30306e5 0xd9a3c4c5b702ee) (w 0x1b2c1b3478b853a 0x142c27183688d97 0xdca284c3f70a12 0xe623c6c27304e2))))) (q (q (q (q (w 0x133c18d43998752 0x11aa267c5330a82 0x9fa3c7c3f709ea 0x9643ad47918456) (w 0x1504260827e8eb7 0x85e25d82168983 0xda225dc6a708ad 0x139c26b45418dd6)) (q (w 0x139e04c832e89af 0x982375c0b70b71 0xfe1e983d1007e 0x149c19b84e106c9) (w 0x1bbc27745258a4a 0x149e134837689df 0x16e213dc22b04f5 0x1cb2377c5b5036a))) (q (q (w 0x3241c0472d842a 0x5f6063817c8703 0x10e221ac3950869 0x3241c24439872a) (w 0x5ee063817a870b 0x47a162c2130589 0x31408e411f818a 0x9861088260823b)) (q (w 0x3b2109c2130585 0xe5421b40ed8186 0x10de1ca843a8587 0xfc2132c21104c9) (w 0x84413143f18726 0x10ee108869c84c7 0xf021dec3910779 0xe4c1fa43c18722)))) (q (q (q (w 0xfbe1c983ee87eb 0x1b5a1dfc391077d 0x32439d469d872a 0x1cee064873c8daf) (w 0xe0a23ac2d708e9 0x82c12a43838192 0xec61c483b084ab 0x5aa216c38d0859)) (q (w 0x2f408540bf817e 0x306060837e8217 0x1b020b5c3930e91 0x83c3a7437f8dbe) (w 0x32606486fc8d83 0x2241c4830001 0x125c0654001890a 0x125e24c80ca890b))) (q (q (w 0x32a24cc49b0195 0x127c065449b893a 0x123e285848e8197 0x124a248c4b70921) (w 0x12dc24a4493896e 0x127629784a2892b 0x126224bc531092d 0x140424d44998a3e)) (q (w 0x120e26d84828937 0x129a10bc4db042d 0x12d4000449f896a 0x30e06180148003) (w 0x52062c0c50029 0x33400a40c7818e 0x128e2d48014819b 0x52253c5af0029))))))) (q (q (q (q (q (q (w 0x15cc00a44b58b5a 0x136e2d88014896f 0x36a00ac5ab0029 0x3406d4007800e) (w 0x4600880da801b 0x30206dc59f01b5 0xe02060c387041a 0xe3c1c2420d842a)) (q (w 0xe1e10a86d6870b 0x11d2280c2150e75 0x8541c14475872a 0x36e31a80da8707) (w 0x128a0b5c27102d5 0x18f425344a38c6e 0x12d631d84b4894f 0x136a25bc57d096d))) (q (q (w 0x18e400a44db8c7e 0x32601d80c8802b 0x9ea285c2250509 0x1344261427b84a6) (w 0xa9c13d85be8a3f 0xefc205427b851e 0x14be3898133019e 0x6d42da4531880a)) (q (w 0x3400380c68ae7 0x167e01d811c8afb 0x9f2265c4cb063d 0x135c18e45a9898e) (w 0xa1401c826489af 0x18c418e45ab8516 0xebc1d686b08b5b 0x16c619d87748b5f)))) (q (q (q (w 0x1bac318c07b0ac1 0x18de27a846c8c6b 0x1c2c8463987f6 0x11fa31dc00d0022) (w 0x74c102463d83c2 0x14cc1fe846f028e 0x1b5e26a86c90916 0x170a27ac4f507ed)) (q (w 0x1b5c1e8824d063a 0x17341b8872d0c66 0xd14147878f07b6 0x17542e783310a6e) (w 0x16f42e4822306aa 0x108c2e783a90b72 0x88c1aa85d50ba2 0x14dc2e585bd0b92))) (q (q (w 0x131638684c48c67 0x114417581b30ac1 0x16d236bc5d30b82 0x116c36b86df889e) (w 0x81c29c81a50d46 0xfc1ec840108d6 0x17442e984230b7a 0xc6201fc2a70e5a)) (q (w 0x94c15a827b0a3e 0x9f213dc2a70b7e 0x1702200c411098a 0x173413d84c58dbe) (w 0x14dc2e88331007e 0x172c1b883550baa 0xd142e185d30c66 0xfe2de85c90446))))) (q (q (q (q (w 0x16e213dc2b50635 0x1b6c276403f807e 0x158403d84c4868b 0x16e428fc0b7098b) (w 0x88c16983790c67 0xfe01f85bd0b92 0xfc36bc44d0b69 0x1b7e22185b4807f)) (q (w 0x6fc31d403f807e 0x11aa37ec5c90376 0x1b6c18c840f078a 0x1cee05985b8878b) (w 0xfd239ec3af0d61 0xf441eb8749825e 0x18d631a85c08e9f 0xfe01f863306e9))) (q (q (w 0x18c2319c01f0185 0xfc17d85c1061a 0xfe2de85c90446 0x172a186c48908b5) (w 0x1dba244c5b5089a 0x108c1be86ad0e0a 0x1e4e14783768e0b 0x1e561f083df0d61)) (q (w 0x81c101813102cd 0xf761ee86b08f2f 0x1e660af81dd0409 0xc6a3a7c25b0e9d) (w 0x65423f479b8676 0x6560ca84388f3b 0x1dc2269c70d09a5 0x77c2db479f8366)))) (q (q (q (w 0x11e40ca847e8f43 0x11e62e4863a832b 0xc7a26bc4d709f9 0xa4413e44fd84a6) (w 0xd6c1ae82228c77 0x65416987628f47 0x1e961ed846a8ec7 0x1e9e2048245080d)) (q (w 0x11ba279c48709e5 0x108c3d245358a6a 0x1ea6126827c8f4b 0x7323d5c1e1039d) (w 0x61c0bd47ad812a 0x73a3d7c1d1039e 0x1ece08d87b18126 0x1ed619580670425))) (q (q (w 0x87c1a382590eb6 0x1ede15683768eb7 0xfd23dcc22b05b9 0x1eee1eb83d10226) (w 0xbee3db82fb06e9 0xcaa2d4c5a909a9 0xd3411147b784c6 0x9cc3a4434d86a2)) (q (w 0x193a1a8c3d107ae 0x1acc1fd44bf897e 0x1b0c238464f84fa 0xc1c17e82228e93) (w 0xc1e3da832685fb 0x1ed621981e508f9 0x5ea3dec04700bd 0x1efe0e581cf00ca)))))) (q (q (q (q (q (w 0x1276242849d0215 0x1f0610e821f007d 0x1ee2365c6cb0639 0x9bc11147b9856a) (w 0x1f161f5847a8f87 0x142a3e3c1dd0401 0x1b2416e8319049a 0x87c18343198992)) (q (w 0x8ca1a8c74f06a2 0x12a2285c285047a 0xf9c23d44a9892e 0xd4612d83508e9f) (w 0xd9c3e4c4e507f5 0x1f36211846e8f97 0xc623e7c6a706c9 0x1ab42444319856a))) (q (q (w 0x85c28e842c8fa3 0xb0404b832e885b 0xa86150872a8a3b 0x1016202826d0a5d) (w 0x742297c3b70ed9 0xd6c23e472b82f2 0x1db63e7845c86b7 0xda2118c2310519)) (q (w 0xfa40ca44bb8976 0x87c1f84195843e 0x1f5627283fc8fa7 0xb723ebc29d0d6e) (w 0xd1c18342dd856a 0x11ea3ecc30f0606 0x51c10047db8266 0xcfc3a483648fbb)))) (q (q (q (w 0x1f860ed84788fbf 0x1e242e847e38f8e 0x1f9e22285d08fcb 0x1f2614e87c90d6d) (w 0x15d43f4c33f0a69 0x75c35847eb8f42 0x1a9e35387d08d63 0x1f4605885450d6e)) (q (w 0x15d419f86a706c9 0x1742353c4230fa2 0x80c35385378a6e 0x1f462e982e50b8a) (w 0x1fb619f87a10ae9 0x14dc0e984230fd5 0xb942e287d10a6f 0xacc05f47d18ba6))) (q (q (w 0x12ac060840f0822 0x1e54243848509d2 0x3063e885ce817f 0x1adc23c815d0a89) (w 0xace07e85b5035a 0x1b14242c20505ca 0xb94211845b0a56 0x11142e544ab834a)) (q (w 0x1a8c22e84e98752 0x694172848509c2 0x1db2242c4ab0ba2 0xc32255c1a505ca) (w 0xcfc255452b8846 0xcfc29585d109d2 0x12140e987a10aea 0x1222242c1a505ca))))) (q (q (q (q (w 0x2c42a2829d0ef2 0x12140438561034a 0x108c3f385ca810f 0x1a8c22e845b0752) (w 0x12261b2848589c2 0xb940438575067e 0xcf42384087834a 0x1e5425884bd03b2)) (q (w 0x10a4090849b090e 0x11e41d783ad0856 0x6b40d8845d08b6 0x13842da86db0d46) (w 0x2c42a286b709be 0x163c2dd85c7013a 0x21c060449b834a 0x17542e786df0ba6))) (q (q (w 0x10a43ca40878b8a 0xeb405f40c18856 0x1ab40eb81d5075e 0x11bc3d2846b08ae) (w 0x1b6c26e85110846 0x2fe27086a309be 0x12ae1d781a908b9 0x40423085370ba5)) (q (w 0x4c42db81db08f2 0x12c62108203040e 0xa6614c83ad07f9 0x137c36d84b108dd) (w 0x12c61b2820303a6 0x11bc22a86df0ba5 0x137c24586db07fa 0x151414e836709c6)))) (q (q (q (w 0x16dc0ed847902c2 0x74c1038131028e 0x173c10187ed0962 0x13a622485d08963) (w 0x16d422185d30d4e 0x171404384b10b9e 0x75423745378baa 0xfec1d784550f2a)) (q (w 0x137c24586db07fa 0x151414e836709c6 0x15843b880b50aea 0x174c17682f305ee) (w 0x171c10081470dbe 0x11c2176c58f0b76 0x137c36d846f0182 0xa743f1836701de))) (q (q (w 0x158405a85450b6e 0x1b7c2e982f305ee 0x14dc17681d303fa 0x173c2c785bb0b8e) (w 0x17542e280870962 0x174c17b86a685db 0x7343c485d10886 0x15842db80950b6a)) (q (w 0x170c2ba80af0f42 0x12c41768337067e 0x21c2e285d50b9e 0x151406087c8810f) (w 0x574255829908b6 0x11e42b0848b0d46 0x6b40d984e309c2 0x16ec2e385b506ca)))))))) (q (q (q (q (q (q (q (w 0x3f40a381a50b1e 0x30610285730ba6 0xa662db81dd0df9 0x30414c84890ba5) (w 0x121415940c1834a 0x1fb410286ef0ba6 0x3060d285cf0182 0x158414cc1b30b69)) (q (w 0x3042b985d305ee 0x175424485ce8183 0x21c2b985d3034a 0x15cc2e942b38b8a) (w 0xcfc2ba849b05db 0x21c06085cf0566 0xbb2060c5d50b8a 0xa642b080c105ee))) (q (q (w 0x73a043c5c5010e 0xbdc2f940c1822a 0xeb41d787948567 0xbce12985e285db) (w 0x17a4008800d0da5 0x1226211840e890b 0x121224dc3390ef9 0xe7c09f4485800e)) (q (w 0x14de08b81ce8963 0x1142169c2d30eb1 0x9922b9c381083e 0x11f42fa46a784d2) (w 0xad426587b88ddf 0x1bf60b981ca8997 0x1bbe198833b0ddd 0xf5c1e9826d04c1)))) (q (q (q (w 0x12162f4848484c3 0x17ca3acc1790399 0x1ce617b82e90e72 0x1ab23b6c0fb01d9) (w 0x115423547898d46 0x1ee6281853307ee 0x12123e8c0e3027d 0x72a3f1c1dd03b6)) (q (w 0x177a032c1cf00ca 0x178c12d87e784fa 0x1b24374824d0ef6 0x178c04a85768ef7) (w 0x13741b38337067e 0x7c09f477b8ef6 0x1fae0a385b50282 0x151a3f3c0530fcd))) (q (q (w 0x10e23f6c5ef052a 0xa2a3f7c417059e 0xfea026c22f009a 0x54437a422f87b2) (w 0x1c7c20747f1819e 0x61c0fb471f8d5a 0xb343e141f78262 0xa2a3e1c32f0656)) (q (w 0x52406546a78d4e 0x31406181448197 0xa2411d87c28fe7 0x13ec1e6423b851a) (w 0x1fde0af87c68feb 0xf34276c4f709d9 0x1c2c20a44f7873a 0x4d41fa470b879a))))) (q (q (q (q (w 0x1fee1d383f88ff3 0xcaa3fec28f07f5 0x139e2738213059a 0x1d1a38cc71908d9) (w 0xdf41e44747845a 0x5f60c3817c8fff 0x10e02080430e35 0x1c6e1e9826d07ad)) (q (w 0x1422400c29507f9 0xf941e945098522 0xf4c3fc81ce9007 0x4640a247f98e36) (w 0x1b2e19c86ca900b 0x120e08584830949 0x1a040068007094d 0xf64198863c894b))) (q (q (w 0x54c0a78006900f 0x54c0a7857c9013 0x3400385989017 0x10242f7480d8c0a) (w 0xc72407c28f052a 0x30c09f45a98b52 0x36c0068007018a 0x1df6173877c9023)) (q (w 0x50409f80350c65 0x1942ee810d0c67 0x77408681cf021a 0x6f40dc81b3090a) (w 0x4440642998532 0x6cc14c85d6901b 0x16a612985a88533 0x1212409c2530d95)))) (q (q (q (w 0x6f40dc81b3029e 0x11fc2fa41b98532 0x16d214cc3310676 0x18ca0dcc1b30372) (w 0x44408481580ca 0x205640a81ce9023 0xb341624817821a 0xb5c21c42c58642)) (q (w 0x1d42190c47f08f6 0x11622d6c2530b5a 0x1c6422c47218e42 0x206e008859c9033) (w 0x18840868115000e 0x207e0ce81ca903b 0x17640d781b7103a 0x20860dc85f70b72))) (q (q (w 0x1884003800d1035 0x208e0a886329037 0x20661ed83a91031 0x4c4412c19f027d) (w 0x17dc40e881b1042 0x16e42ec81af036e 0x9c438941af8372 0x16b20dbc4070816)) (q (w 0x1f3c22d41b9866e 0x1f3e17386188b5b 0x72a410c069065d 0x14040ce83d3026a) (w 0x934200419d8226 0xf561e983d506f6 0x1006311822b0c31 0x4fa413c18d0395)))))) (q (q (q (q (q (w 0xe6a414c0fd01f2 0xad43be482b89d6 0x20b60f487be8efb 0x1fc2391c7230871) (w 0x1d0c0e7482f87d6 0x6144134831821a 0x1c8e39182c2904f 0x1926149829d0c91)) (q (w 0x163619b83390b19 0x1502419c2ad0815 0xa743bc45418526 0x123624684dc8ef3) (w 0x20d630083390af1 0xeb43aa82170195 0x1c3c17d40cb8956 0xa4436542fb82b6))) (q (q (w 0xcbc3b38262875b 0x1c0c288870a8957 0xf3428a84148d97 0xcac194824d0562) (w 0x1b2c26e83670662 0x6fc003451586fa 0x5ec0e646cb8376 0xcfc335470b8e2e)) (q (w 0x15622c6c58d0b06 0x16b22acc55d0846 0x14aa387c2f70846 0x17542e985d10676) (w 0x12e41b047678aea 0xdf42f544b986ea 0x20e60ed8202906f 0x45c41dc27307e1)))) (q (q (q (w 0x209c41ec47d08f6 0x81a420c191107f 0x6bc2cac2030b2a 0x1502421c5d90ac6) (w 0x9d402248458456 0x982054c0a90156 0x45c1eb40ab822e 0xe141d2845084c3)) (q (w 0x86c10e836084eb 0xe962c68584870b 0x178a2c2c2050bb1 0xb0615882c10f36) (w 0x81c1c081171051 0x1ae4160841f088a 0x1f3423785f10842 0x137426f86c90db6))) (q (q (w 0x142da82f706ca 0x12140e9800b0026 0xcfc42181dd03b6 0x77c2bb81e10bea) (w 0x81a160c5d90b0a 0xb6421b458d837e 0x111c222857300d6 0x20642f7406b8026)) (q (w 0x17642b985eb05f6 0xb662f685f30bea 0x112c17dc07b0bc1 0x17c421182d91033) (w 0x34c009806b0586 0x1ae2f985f5090a 0xafc16f82b70971 0x7140e1806b05f6))))) (q (q (q (q (w 0x74c2da84a11052 0x69442181df03c2 0x1794103810301f2 0x12142c685f30582) (w 0x17642c281dd03b6 0x45c222838080d7 0x1d640338065083e 0x24405442b78026)) (q (w 0x20ec23e40a98016 0xb060c882bf88f6 0x76c0328203022e 0xb663ff85ea8587) (w 0x1784299844b0e06 0xf6c14c807b08d6 0x25c2f683ef0bc6 0x1940e68109022e))) (q (q (w 0x17c42bb85f50846 0x63c2f982b70152 0x17bc42181bb0322 0x1214161817103b6) (w 0x5640a7815b02a6 0x16542da85d900d6 0x16542ec406b8bb2 0x63e17b87c88153)) (q (w 0xa3c14a87070bbd 0x108c22285f08533 0xfec28386a308b6 0xf6c35e85eb0532) (w 0x108c1d4878e8533 0x1c9414783310bd6 0x17841bc83750896 0x179414c82e505d6)))) (q (q (q (w 0x3142f683db031e 0x209c08b81150272 0x6942ee806b1086 0x151c0a381bb0be6) (w 0x17640ad85ef02b2 0x20fc2fa418f8b6a 0x3542da815b031e 0x17640ed80a90322)) (q (w 0x2a62ec81db040a 0xf6417684070bdd 0x1b6c351847108ba 0x10a421584df09c2) (w 0xbdc19f85ad06ca 0x63e2f385930bb6 0xa6609f8117036d 0x1f9c1fb824f0195))) (q (q (w 0x14e4374848b0d46 0x164c2ed85330a76 0x177c14a83db0bce 0x10a4025854700a6) (w 0xb2c2f142c38856 0x17a42ee83310676 0x1d44161830c8597 0xbb622585ea8587)) (q (w 0x9fc1e483f7072e 0x1ba4381848b0bc2 0xb0c3dc853b05d6 0xf6c14a82cb0ea2) (w 0x12c2f685df0a8e 0x4540e280c500a6 0x20a40a18109022e 0x6942ee806b1086))))))) (q (q (q (q (q (q (w 0x17cc0ef857703a6 0x40c14c85ef0b1a 0x8140ee87e301f2 0x17942da84630bb2) (w 0x163408185f3031e 0x74c0ef87e30aee 0x176442181a5040a 0x812035c5d90b2a)) (q (w 0x176403585f503c2 0x53c0a9848480d7 0x17642da80a900d6 0x76c420820280d7) (w 0xd5c1a5835e8153 0x63e16b87a304de 0x1e52087c10f1005 0x9be0d481a705f2))) (q (q (w 0xb0e0a18037023d 0x802165c3a907f1 0x1e7439b42d783c2 0x63c23f430d87c6) (w 0xaa405d418f88f6 0x26c15b811c86af 0x5cc0e581cd0076 0x61437385b4823b)) (q (w 0x254194418582da 0xdd610d83c086bf 0x69425e80270109 0x51c0a58201090e) (w 0x2160278288804f 0x17121bcc14f0281 0xbac2b243818dfe 0xbac2e043c18c1e)))) (q (q (q (w 0x1584221844f0ba6 0xbac2b143ef8b6a 0xbac2b6447f8be6 0xba433b448785ce) (w 0x15aa243c4870ae2 0x81a25cc64d05ee 0x5022b5c1530362 0x100e12283bd0806)) (q (w 0x12e624384b90cb1 0x8021a2c3450735 0x4fa2b6c14f03e6 0x1f3c3154037806e) (w 0x1afa2c2c443089e 0xdc0a141198232 0x40407d8142806f 0x86c132869e8203))) (q (q (w 0x16561dc81b68b1b 0xe3c10680e31021 0xe1e1c783868d7f 0xe0a280c38f0a01) (w 0x4cc0b54383871e 0x1bfe03585d682d7 0xfca162c0670589 0x442be43f38726)) (q (w 0x1cde06b882e8afb 0x672064c38f0191 0x1b443b4419d81ae 0xe361c6842c8ed3) (w 0x120a216c74b0f85 0x3540544483817a 0x165606785948153 0x1f621c5c38b0f29))))) (q (q (q (q (w 0x36c2be430b8616 0x5e60bc82b68afb 0x61215bc0d70fe1 0x4bc1f84185830e) (w 0x1b4c07086f68f2b 0x73c41881150afa 0x158a37bc5d90b6a 0x644100479d80f6)) (q (w 0x1940868137090a 0x1d62071c0e30fc6 0x10f404b832908ea 0x16d408b858c88eb) (w 0xec20b86d308ea 0x106620c81cd0396 0xa8c2f286d90975 0x17bc14583a9051e))) (q (q (w 0x177c20c8747045a 0x10f422385f30bd6 0x1cb2116c421088a 0x1f1a151c3a10836) (w 0xc8c13243a18e12 0x18144064419807a 0x11d615a849a8837 0x126e0ac815b0fd9)) (q (w 0x4fc01b812f023d 0x18160d682008b1b 0x6b440847599022 0x86c38947b98362) (w 0x1f3e19b877c8f87 0x11e23ecc3a7036d 0x101a3f8c1b1035a 0x10221c8c3910726)))) (q (q (q (w 0x163437a47ff80ba 0x1134280819f021e 0x4b418482b6821f 0x37c37a42b7826a) (w 0x11240be430981ce 0xefa0bec0050346 0x1b6c3a8458d8f86 0x12b40d547c389be)) (q (w 0xcc43c941ab892e 0x1a341d4869a892f 0xec627983b0895b 0x191a279c7f10405) (w 0x11f22a9c553052a 0x1c6c1fa479386e2 0xea434c471b87a6 0x443f946998d12))) (q (q (w 0x54c06d8809001a 0x4425147f3829e 0x54c0a78809001a 0x19ec31181ad101b) (w 0x3400884da9053 0x6d4417c683000e 0x20c607e814f035a 0x196a41dc3db0f91)) (q (w 0xf3232bc6570846 0xb84142483f84a6 0x14c4202878d0466 0x2e402a82a70812) (w 0x4c002815b0722 0x10a421583dc8467 0x11bc2388227049e 0x1ba436d827f04fa)))))) (q (q (q (q (q (w 0xa4c1b384dd09be 0xbdc2d64227867e 0x43441181ce849f 0x2b21eec009000a) (w 0x11405d82a50f46 0x50c1f4805d00aa 0x4c03184070816 0x704369810301f2)) (q (w 0x73c38b81cd022a 0x1142022c1af0722 0x88c1da823f05c6 0x47404d82c50026) (w 0x1d9408a836f06aa 0x644413871708fa 0x56c1c881031022 0x1d22031c0b303f6))) (q (q (w 0xa4c203836707b2 0xf8c3ef8610815b 0x45c119411d87b2 0xeec1dc8101076e) (w 0x1b9c16b87e303a2 0x1f7a119c00b02b6 0x1f8c2fa83b90566 0x56c37382d703a6)) (q (w 0x1ee40da82b6847f 0xe4410382050dfe 0x92c01641b582b6 0x177c07d80ac805b) (w 0x107a056c6f1006e 0xa842f8820d0576 0x1543e681170386 0x3ec08085f3027e)))) (q (q (q (w 0x101c204852f0772 0x11bc238842107b2 0x2b436980130722 0x17d40578577067e) (w 0x1b9c0e987e305ae 0x151c05b85e5035e 0x56c0da85d7016a 0x23403680a2815b)) (q (w 0xb94147840b020a 0x1254362836506ce 0xcfc056853f0a7a 0xb5c2fa80af0aee) (w 0x6bc37381d30fc6 0x6d42eb80b70bca 0x89c2f5406d82b6 0xedc2f685df0be6))) (q (q (w 0xa6408b80530772 0x1b4070813f0286 0x74c3f185f501de 0xb5c2a385e50aee) (w 0x2dc05786e70f8e 0x6d40ad81af016a 0x179c2c985db0bae 0x1dd419585e280db)) (q (w 0x11c420285330d92 0x17b41ec83ff07e6 0x16a42f140ad8bea 0x203c1558263085a) (w 0x17b41c880ad0812 0x9a420240ad8bbe 0xcec2f1832b04c6 0xeec1db80ad0662))))) (q (q (q (q (w 0x17d42ca85770176 0x7840ef81c5020e 0x6d41c881d303f6 0x4fc08b80cf00da) (w 0x2b62a3815b0bae 0x1fbc217875d04e9 0xe44419837108fa 0x416203840b04e2)) (q (w 0x11f43f3835305e5 0x1aac26e84210dd2 0x179405d82f706d2 0x102c14c828f020a) (w 0x69436581030be6 0x17b42ef80ad0dce 0x14c00c804b0042 0x38409f8143022e))) (q (q (w 0x56c1c880d1019e 0x1b42b185d7036a 0x2ea056c0090006 0x11f438b8371014e) (w 0x4160c8840b0532 0x1c4a083c2930d51 0x26c37a87650f1a 0x11fc2f087170896)) (q (w 0x14001839105ca 0x1c52113c1c10322 0x1d9403d85e10896 0x17b41c882530bc6) (w 0x1f9c1ec880e8497 0x1ba4381824b0796 0x2cc113845d0a42 0x4141d381070bca)))) (q (q (q (w 0x45c02585ed0a8e 0x6d409f81430212 0x6442f981a50ac6 0xe441ee86cb0382) (w 0x1f8c373806d02b6 0x1c4a082c5d7015a 0x1bd41df821b00c6 0x6da031c15b0722)) (q (w 0x56c031840b0f26 0xd2c2f142278dce 0xa3c157847d1026 0x17b41c8840b036e) (w 0xffc10d87bc8497 0x15dc05d824b077e 0xa662f283910dea 0x15041b483970919))) (q (q (w 0x151c08382f70526 0x89c2f282990162 0xf6408481170bda 0x6c2f586f50282) (w 0x6d408280e9003e 0x69400480030ac6 0x1b2c0e081910be6 0x1b40ad839107ba)) (q (w 0x175c05687e30dce 0x6dc1ad82a0820b 0xefa149c3910816 0xa4c1ab42998e8e) (w 0x45c11382990816 0x14c0a1814101d2 0x7040c881050bbe 0x1f8c37383dd0d96))))))))) (q (q (q (q (q (q (q (q (w 0x56c1c88009015a 0x2b603685d7036a 0x41615482a70175 0x17a023c277008d) (w 0x2064031405f809e 0xb4023805f0176 0x6d4082840b0812 0x440dd806d0ac6)) (q (w 0x454369815b0722 0x1f8c373810d015a 0x2440e6402d8bae 0x440c2802d008f) (w 0x4340ad83910fc6 0x2b42eb81150da6 0x6fc02281b6805b 0x2cc04886e70206))) (q (q (w 0x4340da815b03be 0x2b42eb81150da6 0x70c11985e480bf 0xf64373823f038a) (w 0x41420584090206 0x56c016805f0aee 0x1b4c0368563036a 0xb605685d7022a)) (q (w 0x50c080839f01d9 0x6d40ad80b900aa 0x1bbc3ba4063815a 0x148404b86c90bc6) (w 0x17cc17b845d0e2e 0x40c00881910376 0x40e1d381a503f6 0x1f8c1ec87ff0201)))) (q (q (q (w 0x2ec08186e7047e 0x56c1c880630bca 0x1b42b185d7036a 0x15dc2ef80ad0da6) (w 0x25c15c832c80c7 0xabc2f184730446 0x179405d88130496 0x15dc00985ed0722)) (q (w 0x101c2058271051e 0x3b2080c5d7036e 0x11f40a180f901c6 0x40405c837100aa) (w 0x9c416b81e104c6 0x18c203840b036e 0x17b403681b502b6 0x175c08a86d3021a))) (q (q (w 0x38e01685df015a 0x17cc02287d9020d 0x179400881a50376 0x24402f86e70a8e) (w 0x38c0ef80b10166 0x434369802d0bbe 0x6d40ad8391022a 0x2b403685630bae)) (q (w 0x175c01a81ce805b 0x11403286d2808b 0x50405685d703be 0x12c43b6405f82b6) (w 0x38e0ad81050816 0x1f8c0ee80fb036d 0x175c01a80450f56 0x56c0168141027e))))) (q (q (q (q (w 0x1db41d983a0808b 0x15402e840b00c6 0x50402f80e3008a 0x56c2f6802d027e) (w 0x2b403685d7036a 0x19407d87e2805b 0x12402e86d30816 0x50409f80ad036a)) (q (w 0x56c2eb802d022e 0x18e15181d0808b 0x50409f80350e66 0x175c016811702b6) (w 0x41437987e281c7 0x38c369805500ca 0x4fc0a0805f008a 0x1b4056802d022e))) (q (q (w 0xb60da815b0bae 0x1b9c022c19b0395 0x17e0ad802d027e 0x1b60ee81db1021) (w 0xe4409f80df00be 0x68a02fc02d02b6 0x1b9c0e1806d01be 0xe4402f810d0f72)) (q (w 0x159202fc02d02b6 0xb9c3ef406d80f6 0xf6403680b70c02 0x184430783090bfa) (w 0x7bc221844f0af2 0x56c1c8841b03da 0x17c01680df036a 0x110c15b406d83a6)))) (q (q (q (w 0xb40ad86e700da 0x43a036c02d033e 0x56c1c887b90362 0xa940578028815b) (w 0xf8c14281f507fe 0xf42014c12d079e 0xa4071c4090506 0x5bc08f841b0d82)) (q (w 0x68c0968501089e 0x166405686e7089a 0x50c09f8053009e 0x1022014c15b006e) (w 0xf042bc8601023a 0x2d405880b900ba 0x113c08f80550bfa 0x1b9c0e9812d02fa))) (q (q (w 0x56c01b8143027e 0xb402f806d0052 0x113437a4029836a 0x1ee40d8812f00bf) (w 0x4fc01683910052 0xb4221815b00da 0x732016c6df0053 0x76c06a86fb0b3e)) (q (w 0x1d421a819880db 0x3ac0d140ad8f82 0x21142df40eb800a 0x172c2a285c50b82) (w 0x7c01187310702 0x1bac057809b0346 0x80c1008165005a 0x3ac2c8806d089e)))))) (q (q (q (q (q (w 0xec06881ad089a 0x1bec0c281db039a 0x3ee01485b50b6e 0xf8c080c3490c79) (w 0xb404a80bb015a 0x112410081650406 0x76c0e680eb00da 0x6b42db8185089a)) (q (w 0x3ec01485b501a2 0x17043e785d4815b 0x17442e985c30b8a 0x26c39d80a7061a) (w 0x1b401d80eb015a 0x112422786fb039a 0x6b40c28203089a 0x16d42db80d103b6))) (q (q (w 0x18f2056c02d0052 0x58c3a240fb87c6 0x57c0b184788207 0x1fc2082c0ad0052) (w 0x16d42db82070f32 0x16d2083c1050052 0xdca087c0290fe2 0xfb41b0803f048e)) (q (w 0x1f04156840907d6 0x4762de80d70166 0xfac22e85250ba9 0x58e2058409074e) (w 0x175421187e50395 0xe9c203812f07d6 0x1aac27086a308ba 0xbdc0b1828f06d2)))) (q (q (q (w 0x7ec0d2811d0b8a 0x6bc2b085c30ba6 0x41401680290b6e 0x11e208ec10f020e) (w 0xa42db811d0f8e 0x170208ec105015a 0x1b243cd82b5089e 0xcec211846f0a66)) (q (w 0x170c2ea857509d2 0xb5c0e987a10ba6 0x16dc08e81b10402 0x41401680290b6a) (w 0xa9c1558768823b 0x58e20782b10812 0x5961f786eb0701 0xc4c3c6834702c5))) (q (q (w 0x1bac3e0803f0a22 0x1fa422b85c50a42 0x6dc1d383bb02ca 0x172c211837d089e) (w 0x17342ea85750ba2 0x47401685b50ba6 0x74c2db87c705ae 0x41c08282010f42)) (q (w 0xa42da844d0052 0xfc1dd883282c7 0x16f4069875b0f82 0x17141c087e882df) (w 0x15d42e8842302de 0x16d40b1844f0ba6 0x1e840e9811d005a 0x16dc16b85d50402))))) (q (q (q (q (w 0x16d42248029020a 0x16dc3e384790052 0x2b608280ad0052 0x58e1f587230f89) (w 0x43c06b810500bd 0xa42da80ad0362 0xcfc2d6405f805a 0xcc241410585ee)) (q (w 0x13ec1e483c700ee 0x172c1be84110a2e 0x16442118017089a 0x175404c81690fca) (w 0x1d840e580650b9a 0xf6409783e507d6 0x16ec2e9856100be 0x6bc0fd810f0242))) (q (q (w 0xb4083811d015a 0xa601485b70b6a 0x116c22c82f90e79 0x16c0418026805b) (w 0xfba013c29500b2 0x7542d740598102 0x11b41fc83410686 0x149c183405f88d6)) (q (w 0x14ac3b383310b86 0x174417283050ee6 0x11e407f8449011e 0x74c09881db03be) (w 0x6bc37582070406 0x114c3e085bd0b92 0x17542da85b7098a 0xdf41a2846c80ef)))) (q (q (q (w 0xcec18c408387b6 0xd4435685c30a42 0x1b3422781650b82 0x1f042de85c90b9e) (w 0x81a056c5d10ba6 0x174c03b81a50a3e 0xff2083c5b50886 0x1b6c245846f092e)) (q (w 0x43e35685230a52 0x80c0e9808f05ca 0x43a08ec3a90dd6 0x51c0e981fd00b2) (w 0x41c36b85cb0752 0x16d42ea84430ba6 0xe2a02cc0290b9e 0x43e1fc83fd0536))) (q (q (w 0x9bc17c86b108d9 0x141c36d86a30d5a 0xd041a1810f0a0a 0x9ba087c1a70752) (w 0x1a8c23586ad05e2 0x5be28285070db6 0xf6c2df80ad0b99 0x43c0b783f91002)) (q (w 0x16410180b30aea 0x3bc07f811d0ac2 0x51c2dd85c70b1e 0x1cb42e785cb0752) (w 0x1dc0d281070dae 0xa42da84430ba6 0xf4c2e640598baa 0x43c0b783f907b6))))))) (q (q (q (q (q (q (w 0x2dc2ba85610352 0x1e5c09581330166 0x163c396805902ce 0xea40a385bb0b8e) (w 0x69408386d70b96 0x175422185d300ee 0x15c01485cf0b6a 0x5743f0820280b3)) (q (w 0x1642a280b902c2 0x1dc0d281070892 0x16d42db84430ba6 0x174c21185d080b3) (w 0x175402c84430892 0x205c3dc40598b6a 0x1fca03bc1ff03f6 0x2b610281cb0272))) (q (q (w 0x1a12083c38f0f71 0x43e34186810846 0x136c32084230949 0x43c003800d0022) (w 0x116022813c823b 0x1640a7810d1049 0x1dc0fc80ac8257 0x6c40d680db0f72)) (q (w 0x6c409580590afa 0x1ec2d04059835a 0x4ac0d681b1089e 0x16602c81af0ade) (w 0x1f1a03bc16d0af9 0x108c34940ad829e 0x4dc100412b8d2e 0xfe209ec1db0df6)))) (q (q (q (w 0xdf41d484110e22 0x126425781d882bb 0x14cc236805f02c3 0x122c1fc83af0a22) (w 0x124402d416f8a2e 0x151c14e83fb0a1e 0x15dc05880b30bca 0x4941f081d7024e)) (q (w 0xa42f785d700d6 0x5fc0bd41258bb2 0x73403482bd03b2 0x85c04a835f0966) (w 0xcdc19e85e10bc6 0xba417a82ef0662 0x176c0e986b706ce 0xec2093c29d0bce))) (q (q (w 0x104c3d28235084e 0xac4198834d0a2a 0x1d4c197832b0be2 0x1d541fb824d0296) (w 0x5a42f683db0796 0x7343a58109022e 0x179c2c98095039e 0x5820c2c29d0bd2)) (q (w 0x1d54235814b0302 0x8bc371416187b6 0x73c369877b0fd6 0x17b408b87b300ca) (w 0x6142f1833702c2 0x179c2c981d30b6a 0x13742888703053a 0x137c36d84e30916))))) (q (q (q (q (w 0x151c0578563024e 0x1ac05985e50162 0xa42f781250aee 0x158c17d85d70bb2) (w 0x1ac2ec8577015e 0x10742f841278bae 0xf2c27c870d0826 0x4240b4824d0562)) (q (w 0x73c0e6832b0652 0xe9c23041618bae 0x66e36888148303 0x17cc1fc830b0301) (w 0x104c28b816f0916 0x176c36883270562 0x17c42f485e70b26 0x14c38385ea82df))) (q (q (w 0x1dbc2ef828f06fa 0x122c27d802707f6 0x146c28b84910926 0x6062f385930bb6) (w 0x84131837504e9 0x514225843f00a6 0x10441be85eb01d2 0x17c40b7824d0302)) (q (w 0x54c40581730316 0x5a40cd814703fe 0x26436885ed0396 0x158c05c8547012e) (w 0x862f4806b016e 0x17cc12b830f06e5 0xfec02f85df051e 0x124c2818533004e)))) (q (q (q (w 0xf2c27f87030922 0x179c2c985db049a 0xb3c0cc405f8bd2 0x1104183416f85a2) (w 0x1d40cc8417086a 0x202402f832702de 0x274231814703fe 0x158c05c85470da2)) (q (w 0x17e08485e9016e 0x5be02987350519 0x9c1e585df049a 0x148424884930e06) (w 0x1b2c2f9802d0a5a 0x71c02f8201034a 0x17a40108109021a 0x164c2f385470ac6))) (q (q (w 0x26404b86d30bb6 0xa42f785b502c2 0xcc40ea812503a6 0x28404f83410686) (w 0x2dc05c846908ce 0x17b419d85e30bb2 0xcfc2f285d700d6 0xe0c3ad4021824e)) (q (w 0x45c37183d707ea 0x177c14a83d4804f 0xfd4016c5470be2 0x5cc013825b04b2) (w 0x5a40a78153090a 0x72c03281cf0c66 0x178c3688021022e 0xcec23385e50172)))))) (q (q (q (q (q (w 0x16d42318331067e 0xa42f785d700d6 0x8609381d30bb2 0x1764014802d0bdd) (w 0x17c421185f2804f 0x5cc1c38027005b 0xfd424283d3004f 0x964319814f02a6)) (q (w 0xa42da846304b6 0x17642eb806b0172 0x118202fc1690422 0xc3c21f83730806) (w 0x27e108805304ae 0x27c2ef82950c9d 0x2e42da8547005a 0x17b41ed86d3049a))) (q (q (w 0xa42f785d700d6 0x126c2ef40a18bb2 0x11420b0c5d90b6a 0x95c04f87070602) (w 0xa3c1b9816100a6 0x11ac29d848b07f6 0x62c10081470142 0x34406c8173104e)) (q (w 0xc8c10880210b6a 0x17b41ed80990da6 0x72c03281cf00be 0xa42f785d703a6) (w 0x3dc242409f8bb2 0x16d42ec805306f2 0x88440588148303 0x17c04f818104c6)))) (q (q (q (w 0x1940e780990da6 0x74c2da85d70396 0xb202fc2110bb2 0x27e3658313088e) (w 0x1ac05b88090402 0x87c110821b021a 0xd1c2ec826906e6 0x454062811704c6)) (q (w 0x60610885d70b6a 0x10842ec809f0331 0xb43c38212813f 0x27c0e381730652) (w 0x74c06280750302 0x84405b8127013a 0x1c0c299846b021a 0xf6c084824d0796))) (q (q (w 0xa42f7806b0bda 0x87c110821b0042 0xd1c2ec826906e6 0x17c08a811704c6) (w 0x73203ac5d70b6a 0x1d404b874100d2 0x4540e98263068e 0x16d42eb805f022e)) (q (w 0x6fc0a9820080eb 0x5c40168485013f 0x16d42ec85d702f2 0x1fec23041718842) (w 0x364100830f028e 0x175c016817b0e16 0x10842ec80290bde 0x121406986f682f3))))) (q (q (q (q (w 0x314029817902e6 0x43408a81c702e2 0x175c08b85ed07b6 0x16d42ec80290bde) (w 0x107c222820c81a7 0xdcc12283bc82f3 0x3640dd830f08c2 0xb421f809f090a)) (q (w 0x734192832302f2 0x108403a825701a6 0x1c0c281853308d6 0x4342f683db0796) (w 0x16d402f8109022e 0x74c01485ef0bae 0x84412685d90042 0x454030809a80bf))) (q (q (w 0x1860e581cd0332 0x45c2f684d70795 0x9342eb85b50212 0xf404d40758bc6) (w 0x1d40bcc1cf01a7 0x12140dd806102e2 0x84093809d0bae 0x27c232842100be)) (q (w 0x1862ec85b503a6 0x4343b0806501a5 0x1d4030802c80eb 0x74c093809d00be) (w 0x34e2eb85d90b6a 0xc4a0b8c06502f1 0x11ac03080d3088e 0xf2c1b984fb0a76)))) (q (q (q (w 0x87c134826b07b6 0x45c13285ed0436 0x1d40b88109022a 0xa42f785b500be) (w 0x84093809d03a6 0x175c03585d9016e 0x1ff4144405f849a 0x1863788051028e)) (q (w 0x1fb203ac47f0bc1 0x158a069c5d90052 0x5ee05b817985f6 0x6062eb85d900d6) (w 0xf641ed86e30bd9 0x66e1c383d68333 0x1efa0cfc4410301 0x16d42eb8485021a))) (q (q (w 0x142c1078284834f 0x158c03d87248353 0x2dc22881b5881a 0x67c2eb85d900d6) (w 0x19408482d883af 0xfec0a3816f0da6 0x1a64381848b00c2 0x1e3c2f685330a76)) (q (w 0xe0c01687bb08d6 0xa3c14f81d7088e 0x66401081d308c6 0x176401485ef00be) (w 0x5be0cf85d70b6a 0x1144376851d0709 0x1a2c1d4845883af 0x14e438186a30792)))))))) (q (q (q (q (q (q (w 0x111c016846b0a66 0x176401485ef05b6 0x6a40eb837283b3 0x8040d285eb03b2) (w 0x42408b81390bda 0xa1402886d300ca 0x118c0b787830512 0x84093809d03a6)) (q (w 0xa42f7805f0332 0x67c2eb85b50bb2 0x1e6c3b585f082df 0x14cc36481270bc6) (w 0x6640cf802d08d6 0x176401485ef00be 0x6a601085d70b6a 0x75e04b88210399))) (q (q (w 0x6a20ecc0530461 0x1840ec86d303ae 0xb4235853b0916 0x74c0b784450896) (w 0x17bc02f81990042 0x175c2da85d90052 0x112c03a4061833e 0x17cc1d4845b0bd6)) (q (w 0xfec0a38201034a 0x14ec29c848b0d46 0x840e9846b0f1e 0x17bc02f8199016e) (w 0x34c0cf85b50052 0x1ac05c80610bbe 0xb202fc5d90bae 0x1ac05b805f036a)))) (q (q (q (w 0x17e0cf85d70bb2 0xfea030c3a90be5 0x18ec12681990fba 0x74c2da80bb035e) (w 0x1ba41488127013a 0x1e14271848b09ba 0x17bc01085d700d6 0x17c2f285d90052)) (q (w 0x3cc254814c80eb 0xa4428683fb01e7 0x5be08b8814829b 0xf6c0cc85ed0422) (w 0x1d402b8159029a 0x74c2da85930bce 0x122c09381d5024a 0x842eb878509c6))) (q (q (w 0x17942ec80290bde 0xa743e5407580be 0x5360a381590a8e 0x74c05d81af0401) (w 0x17940a68127013a 0x1ac01485ef00be 0x842eb85b50bb2 0xfec07983f68333)) (q (w 0x3cc147828881e7 0x45c2f683cb049a 0x15c02781410212 0x138c381848b0332) (w 0x49c0ea812509ba 0x17940a685e70b26 0xa42f7802100be 0x177c2eb85b50bb2))))) (q (q (q (q (w 0x112c076405780ea 0x17842f9804d013e 0x50c2b182e905ee 0xa742a3804f016a) (w 0x15c1b28367051e 0x17bc2eb806b029a 0x840e985d90052 0x1d42ef805f0bca)) (q (w 0x96c0b840218b6a 0xf6c2f681170dc6 0x1d42ef802107b2 0x175c0e98127013a) (w 0x176401485ef0b6a 0x514074872c8043 0x1b4c405805302e6 0x175c0e58065102a))) (q (q (w 0x1361c785b50bb2 0x82411b83a90719 0xe6c23781830592 0x13c429980a3073a) (w 0x136426a86c9092a 0x17ac396840d063a 0x4fc3e8833b01ba 0x77c0fe84850aee)) (q (w 0x178c02681dd03b6 0x84035825d04b6 0x1b8c108824d07be 0xf6408b83d306f6) (w 0x17bc1ed85ed0bae 0x15e2da85d90052 0x25c2f283ad0bc5 0x154369872b0172)))) (q (q (q (w 0x4643e880e10e5a 0x12142bb8141027e 0x7740ed81df03fa 0x176401485ef00d6) (w 0x1b8c126811707a6 0x17e2ef85b50bae 0x5a40ac80271015 0x17c0e58065102a)) (q (w 0xf4c108838f00ae 0xf6c2f681170dc6 0x17bc2eb85b507b2 0x66a013c5d90052) (w 0xb428186e90f52 0x121431c83fb02e6 0x51c0a7815302c2 0x842ec80290bde))) (q (q (w 0x72c2ef85b5004e 0x8643dd40578bae 0x179202fc2150422 0x1ac14880d30172) (w 0x176401485ef0bae 0x15401a806280eb 0x4fc00f806b0172 0x20540ee871b0282)) (q (w 0xa42eb85b500be 0x1e12031c4630bb2 0x179419f84710d86 0x20540ef857700c6) (w 0x17c01380210bde 0x175c2ec80290b6a 0x15a031c5df08c6 0x1ac2ec806303fa)))))) (q (q (q (q (q (w 0xe8c14340578bae 0x32439681450e02 0x1340b9825d00a2 0x1c6c24281cb039e) (w 0x1ac0a7815303fa 0x176401485b500be 0xeac25f404d8bae 0x82c12a82c70712)) (q (w 0xc6c1cd82670062 0x13ac05280a3063a 0x14fc29984950d92 0x25c2f1833b08e2) (w 0x1f442f5872d0e56 0x12142bb86d306f6 0x77c02980dd0e36 0x50409f81dd03b6))) (q (q (w 0x9e402686f1102a 0x118c1e1805f00ae 0xa42f785d70b6a 0x13601380210bb2) (w 0x16ac14780610f1d 0x10dc10e821f0dda 0x107c19d84470842 0x25c03385e3087a)) (q (w 0x17bc23186b90e56 0x1b4c00980270052 0x1afc378814100a6 0x77c2bb804d027e) (w 0x76c24287d10bd6 0x16d42eb85d903ba 0x17b41be85f080af 0x18e24f84bc80c3)))) (q (q (q (w 0xe6c08583890756 0x82c16383c90246 0xc7418d82670062 0x13ac38180a50146) (w 0x14fc29984950d92 0x25c2f1833b0ea2 0x176401485ef0bae 0x42a018c0270042)) (q (w 0xc6c09182c700c6 0xcc10580a50146 0xe6c1c483ab04a2 0x14cc24a86c909d6) (w 0x178c19d87510a7e 0xa42f7824d065e 0x178a031c0210bb2 0x175c198833b0e82))) (q (q (w 0xf24031876e80cf 0x19c3a885330e06 0x18401881d100d2 0x8401485ef00ae) (w 0x37402685ed004e 0x50402986d3027e 0x17ac0ef85770de2 0x7740ed84850fa2)) (q (w 0x1942da85d70bb2 0x1bc40a080530da6 0x1f22018c5b50bae 0x17942a385630e72) (w 0xa42f780af0166 0x16d40ac8147004e 0x15e2ec85d700d6 0x1202031c33f0299))))) (q (q (q (q (w 0x1040378073002e 0x1d5c05280a30da6 0x8e414b8065039e 0x122c1fd83f9051e) (w 0x1d4429f853b092a 0x51c02685ed0042 0x179c2c985db03fa 0x2dc2b181590a8e)) (q (w 0x15c2bb80630bca 0xa42f780270062 0x175c03585d90b6a 0xa3c0508638802f) (w 0x514011828b051a 0x5cc04c86d300a6 0x1940e581cf0eee 0x5c198833b0bc6))) (q (q (w 0xa42f780630bca 0x51c02680270042 0x175c03581fd03fe 0x54c0a7848501b2) (w 0x15c2bb85b50bb2 0x6e42f140178062 0x2cc0e785e5012a 0x17bc2eb806b03be)) (q (w 0x17b401085d90052 0x8e00b85df009a 0x28c03780710085 0xea427a4031814a) (w 0x110401685f308da 0x60422585eb088e 0x9c01080290bde 0x176400b85df00ea)))) (q (q (q (w 0xcfc3e187848087 0x8c2bb80430bca 0x1342f680170bbe 0x842ec80290bde) (w 0xa740428546802f 0xd9c12685df051e 0x1c0c36283cb0f0a 0x17bc3a885330a7a)) (q (w 0x9c01085d90052 0x5c08b85ed0212 0xcaa011c5b50bae 0x14cc38183cb049a) (w 0x122c0c282fa8087 0x138c0a487030a22 0x1ce41b487c909ba 0x151c2b1829d0086))) (q (q (w 0x77c05880af012a 0xcfc19b85770bc6 0x17bc03580230662 0x42401385d90052) (w 0x175c00b81170bda 0x115406540238b6a 0x80436585f30856 0x176c1fd83f7028e)) (w 0x10e2f485e70b26 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,12215206013),(16,12214837309),(17,12214837345),(19,12214837357),(20,1974465),(22,1117025760709681269),(24,386577386038278515699307387713842307014662),(27,96768768655499),(31,123708749971630),(33,154695909358929598827304130267735415905330150720615436259862716433),(34,465521978879489530049099808910),(35,846779546229514387),(44,9298172429181195329719),(47,1135039063264878779),(48,1089999764898766947),(50,103366643761299),(53,12550848672),(54,70729281732942006387622062),(58,12214476879),(59,8412557571359201657000),(65,2535588437306359771240771785031718),(67,1135039062526664878),(79,1121502422705234089),(84,76473413397078220452782240),(85,71032730812578761746538634),(86,869297544769167533),(95,480499473734255572127530993747382554083357),(96,846779546028163211),(97,873790146729820294),(98,873792345753075846),(99,873796743799586950),(102,873793445264703622),(109,107214464712872),(113,72846488553454369823391887),(117,69520023853916902682591379),(123,96218677321870),(125,9335137998014611202235),(128,9335115474518849102011),(129,1085473625686335657),(130,37783396497493886268317721),(131,68613661539609205741576364),(135,1135043461781430389),(140,1062978716488294539),(142,76171477310752275358351477),(143,1053944578930204810),(149,9298249016208954138736),(158,58337570707452373950128295),(174,2454458798891753094050231674617904),(177,76473708765689468830515373),(178,1117010367010316377),(181,130307833077937),(183,8670843516337842946223),(184,8043694750228364476572),(188,14362787992),(189,1013427576856035489),(190,6973707030560253460615),(192,15101247670),(199,76473265980763713637466300),(202,9335169527061703000269),(206,1058448729185902765),(211,1089974476131958952),(213,30225248653401504820248600),(215,1515673),(218,16308945048),(219,9298244509318241452204),(251,9298023808193931911324),(265,1089988771796639890),(278,606664068909815820600671846478),(285,68916852324294334302339214),(289,123709823721632),(292,977373487780929670),(295,4464634536726974890009),(304,1058470170803527855),(305,1053955576194228362),(317,1558308699163549783),(336,8892357580805304344770),(337,15235178663),(351,9335151511563211866284),(352,76473413581726355199271084),(353,70729023428980979902275750),(357,13577348635934797389872),(361,68917073748282960992862402),(363,1139516821147680944),(366,12618090910408166268998),(374,14429896806),(381,14362787865),(382,9187505488733838868674),(383,8412692696941886718105),(384,8412728726839155589314),(387,8929215044004330766538),(388,614091105974070521880817033383),(390,1139543212648267957),(391,9187505493132019597506),(400,9335169527061367193780),(421,9335079443522806939842),(424,623994928667413969166757707983),(431,990912328639144093),(437,299615645461932318731236999185),(447,7121285487298574753916),(456,16175112368),(460,13208413754460270772294),(464,74960522101592658407694488),(466,1135030266030686301),(480,1116994972370542679),(482,69293514628534381390676508779802746962),(503,11678187609),(504,1080994218401956012),(512,1035945574924935239),(524,1053963822531436699),(525,102266662387880),(538,1135043461982863572),(540,1117027414004367540),(541,1026940026280878283),(570,4243188036150737166365),(572,98967724851368),(578,100067639132328),(579,1117015863091470423),(580,13651153631026661310546),(581,3481969),(583,3481873),(586,3547421),(590,30225064149931420949954570),(592,1058448728581857446),(593,1035908187906162790),(594,8929034874177625145458),(595,1089951383434608754),(597,8634062630277010899082),(598,9298276032309361516649),(602,1080944184179867760),(603,702641815480746012),(604,1117015867252736089),(605,4464634540575601393744),(606,15052993570294320398402),(608,227054520492102),(611,3481935),(612,3383639),(613,34760417753075723381891146),(614,3514711),(615,209463139852370),(616,3416411),(617,3039579),(621,1116972981198831736),(626,3023201),(627,599229175598864247485581377675),(629,3383655),(630,2974055),(631,2941263),(633,7121289989798824870048),(635,32342566145363964701524006),(638,1558304301049856079),(640,1859767),(644,4169450606599229603919),(648,3383667),(649,3039591),(666,4612208489316651565116),(667,1058449279075868826),(681,8265069165717538734161),(684,9298248963432396005392),(687,684627416971264024),(692,106115020226720),(693,869295345141883040),(694,1139516820946280621),(697,5030641767175432444328564204421298),(702,1026919683100868776),(706,105565397983321),(710,623996741945458426917663637672),(718,105562915291270),(720,963869287847886934),(722,981864992377716826),(723,1008886590141939808),(726,4464634536726975152184),(728,12765709907790410670109),(729,1135006073687965820),(765,68917073748282960456048834),(770,869298094457921712),(792,11678187607),(793,7158129430352400441490),(794,123709420847265),(795,1661896989761962044),(798,1139540462862344379),(800,1134987379708313724),(804,1080977166776803345),(811,9298249001915302977622),(844,9150675058121249792105),(846,1117027414004408500),(847,113813011112078),(848,9150621011627119288416),(849,3449209),(850,3088753),(851,70730204160228680669446282),(853,4464634536726706651192),(854,13872496542763753201752),(855,36574286196931022469922886),(857,3023183),(858,1058448728514674830),(859,1585329197751664657),(861,36574175493949131160223792),(862,309521583996834513706558095408),(866,3514721),(867,1085473625417785504),(868,3383643),(871,1013426478418231374),(872,14765744323),(873,100065357152390),(874,1139516820342284448),(876,1117015867252981849),(877,3416445),(878,963876435814391894),(880,1135013221050491004),(881,1062978718233223343),(882,16980418748),(884,3383631),(890,74962293209726508034556072),(892,869295345141883022),(893,869297544702107818),(894,1094478076094881962),(895,1491104),(897,3383659),(898,309521584070648513799190675530),(899,1040445877024571527),(900,1116994424628682904),(903,37783396492990289057087513),(908,1697925786780926012),(909,9298240006267967209642),(910,3416435),(911,299616552599090951114170499154),(912,36574286205938771480215602),(913,9150688575525389566132),(914,933974),(915,1761394),(916,8486466158039661658246),(918,16242229475),(919,14020088509751603503133),(921,129207784038539),(923,9335169526511208620205),(927,1139531664621740211),(928,990912328639144083),(929,103915594293390),(933,14698438810),(934,1139544860908855483),(935,1139544861915447469),(936,14020088508102268911676),(938,13577366650333239574576),(940,564558995521729838427049132200),(943,9150598488137598763160),(945,9335169527061367455961),(952,869298094524833945),(954,1558304301117038671),(955,134702725243050),(956,36574175471427282584936465),(958,4464630033127347806295),(959,1585333595798208537),(960,113813011087441),(961,114363102478471),(962,1585329197751697487),(964,15532703509397612847192),(965,1585329197751697425),(966,130307229155533),(967,37783212016548400826384464),(968,1504258906229702735),(970,1080994218401956011),(972,1085473625619144864),(974,12215058519),(975,869298094457725081),(979,132506990485680),(981,1139516821147566234),(982,986391685037965469),(983,8929066404872709161106),(984,846779545692643467),(986,1139547609687875765),(987,70730278001249820706291850),(991,8929070911221921120426),(992,15101239470),(995,869297544769175725),(996,4169450602750334599185),(998,14020088512500852293692),(1001,1080994218402029740),(1002,1589832797848731696),(1003,4169432588351825117201),(1005,1139544858761240749),(1007,4612172460519363936285),(1012,4612208489316382900253),(1016,869296445190422700),(1017,8412584591307564245134),(1018,1914088672081821738),(1019,1085473625619234989),(1020,76171182131347188388020378),(1025,1085496717980573866),(1026,1058442130840731787),(1027,1139516821147066461),(1029,564559297937638673671957897362),(1030,69521647212432485109850214),(1032,8412526042313250930856),(1034,7158183480145401471146),(1037,105565197271208),(1038,7084391996402578055336),(1039,846779546699489450),(1043,102816753819818),(1044,8486335540454650929254),(1045,1860043827621675046),(1046,76473487157030168680571050),(1047,1116991675178483832),(1048,7121276479000144109688),(1050,1008908581582119003),(1051,1035927977571737699),(1052,869297544769216672),(1053,37783101309056312416796689),(1054,626471413208682846405227020459),(1055,13355924648408021327914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc94170830f0ae5 0x1c1c3c1828b04ae 0x25c36886d300a6 0xcc419d83730bc6) (w 0x15dc2f48117022a 0x5c0e3828f0166 0x2e42a382950bbe 0x175c03580230bca)) (q (w 0x16d42ec80290bde 0x12f403c8000809b 0x28c020806f00e6 0x1d4429f8495014a) (w 0xc4a020c2970536 0x1b4c2238053045a 0x117c16a8097086a 0xcec02683730bc6))) (q (q (w 0x118c0e280410662 0x45c2f681150042 0x164c2ed85b5002e 0x158c05985770bce) (w 0xa542ef828f016e 0x175c03580b90a8e 0x17942ec80290bde 0xb7c17d404d8046)) (q (w 0xcec1b985e30652 0x158c05985770662 0x175c035828f016e 0x13401185e50bb2) (w 0x8401485ef0082 0x16d400b81170bda 0x15dc2f385930bb6 0x158c05c85470166)))) (q (q (q (w 0x176401185e5016e 0x1c92020c5d700d6 0xb6c22585eb06fa 0x1c0c1e485ed0302) (w 0xa42f787510a66 0x17b408480270042 0x17942da8017022e 0x1362eb85d90046)) (q (w 0xca415e84410059 0x1c0c010853308da 0xcc4195824d0796 0x15dc026833b0bc6) (w 0x1ac01185e50166 0x5c08b85ed0212 0x176401385b50bae 0x179405b856305f6))) (q (q (w 0x175c03585d90046 0x179405b879c805b 0x175c03585d90046 0x14cc021846c809b) (w 0x13e438186a30a06 0x111c36980610792 0xcec1a085e3012e 0x8401485ef0686)) (q (w 0x43408a8109004e 0x151c05985770bda 0x1ac05b85630172 0x112c2f581c50082) (w 0x8c2f2804d0bc2 0x5c08b802d0bb2 0xfea016c5b50bae 0x125424580310296))))) (q (q (q (q (w 0x1d4429f853b00f2 0x151c2b18041005a 0x2cc05c80b70aee 0x164c2f380230bca) (w 0xa42f7806b0bb6 0x17b401380210bb2 0x16d42eb8017022e 0x73c0f38076802f)) (q (w 0x5b40e4402183a2 0x2fc1b2402383c6 0xb62728754804f 0x10e2018c0d50581) (w 0x10615f83210fa6 0x10e17b829d0d55 0x5c2026c1910081 0x24c01140578646))) (q (q (w 0xcec26787cc8047 0x1ccc35a4061856a 0x19e1ed815c80c7 0x1a621183a90105) (w 0x1be02081330641 0x1c638d813307a5 0x6da039c6b30ea9 0x3fc04740798b1a)) (q (w 0x81a041c0b7040e 0x152042c1bd016e 0x7940e6405580ba 0x34008855e80bb) (w 0x23e2b780070ade 0x4400680070029 0x43403240158cfa 0x4400380c4813b)))) (q (q (q (w 0x191c129865c8143 0x2960f081ca8147 0x2042064c1e108f5 0x134c20a40cb8722) (w 0x4400385a681a7 0x1ec2fe40d9801a 0x19b406c40ed8aca 0x4400384a281b3)) (q (w 0x80a079c67b001a 0x44252410b83de 0x8ac12986868247 0x50a092c27f04fa) (w 0x6c12440e181c2 0x6340c9808b0112 0x2263d3834a8037 0x1022045c1870e7d))) (q (q (w 0xc2409f412787c6 0x34400d81a28297 0x4543d8401b830e 0x3de02880f6829b) (w 0x155a0aec0530289 0x586324854d0522 0x1a520b8c0170be9 0xd9c1b2829d05ce)) (q (w 0xcfc05f878a82e7 0x36c00680a08303 0x36e41584dc8143 0x102a091c6810245) (w 0x1f543c241838776 0xcdc33241858522 0xcdc2a841878d2e 0x1404d41938aba)))))) (q (q (q (q (q (w 0x1dc02e41998006 0x4c369419b801a 0x15f2004c009001e 0x5d4023400f8316) (w 0x1c00884b68027 0x4425a4047801a 0x12f20cfc00d000e 0x198a0d4c3350666)) (q (w 0x206a0dbc691066e 0x1c2d241b983d2 0x67a003c011001a 0x198400340118cfe) (w 0x67e05080a4800f 0x162a0e2c6e500ee 0x1b1a0eac69b067e 0x11d432541d78362))) (q (q (w 0x766321857f0c8a 0x168c33280bf0ccd 0x18bc33485830cd6 0x7e610f8314817f) (w 0x19ea036c16d00d9 0x20bc03b811d0d5a 0xafa0fdc16d0022 0x7cc3a741fd8fb6)) (q (w 0x182c3bc85488413 0x822105c60f0c0e 0x7ce0f983e70e46 0x156a104c8350bfd) (w 0x161c023420d816a 0x1f1c0898070808f 0xf8c19183d08227 0xec036830d0136)))) (q (q (q (w 0x2940e680a101d6 0x78437287f700ee 0x150c14e85888077 0x3ae1ed87de8137) (w 0x412105c20b0ac9 0x183430785790846 0x93a10bc5650c22 0x866047882f023a)) (q (w 0x157c26d870f0c81 0x9ac20c421d894e 0x89e33d880c8443 0x7ca018c18d0061) (w 0x7c0be41f381aa 0x20e0de8082803f 0x58a0bec3910de9 0x2f424e416381aa))) (q (q (w 0x6e0c6801a817b 0x2fa02bc057039d 0x6b409e40bf8cbe 0xe601c84e6827b) (w 0xf4c0e583930af9 0xf6c397418d8df6 0x442d9811d008e 0x87c3db41bd802a)) (q (w 0x84e2558213059a 0x1622097c12f0141 0x1a4c332865508ea 0x67e2be819e843f) (w 0x8b630587c90a91 0x9ea117c3a90fad 0x8243bf84dd0d92 0x183430785650bfe))))) (q (q (q (q (w 0x42a104c3630bfa 0x28c265410b835a 0xf12051c6470cba 0x103a118c4d10e3a) (w 0x1a8c16e8457072e 0x14cc29c84c90a22 0x6b441c4233856a 0x8de24582ca846b)) (q (w 0x20ba11cc1b10835 0x20ba11fc1ed03e2 0xc1a122c1dd03b6 0x91e16983770876) (w 0xf9c09780770149 0x926372832100de 0x1ab2125c2950f21 0x594127c2cb0d4a))) (q (q (w 0x17342e5842307b6 0x1b842e885cf0ba6 0x946068814702a6 0x19d433880a30cdd) (w 0x70c0d140a38c9a 0xdc09f811f0387 0x804067808701be 0x47e0d8844d04a2)) (q (w 0xf6c12ac7190d59 0x17542e583ef0846 0x17442e785d30b9a 0x37c0e1813e84af) (w 0x21405981f504ae 0x94410081d3023e 0x6c406780d1089a 0x54c31a8086823f)))) (q (q (q (w 0x94605780ec8387 0x37c09f811703ea 0x80406780d1010e 0x1842e142578362) (w 0x9662e885d50aea 0x130212dc0df0941 0x16fc290822b052a 0xea4175835108ae)) (q (w 0x172c2b082590846 0x174c2ea85c10a8a 0x7d412d85d10b9e 0x95c04280b30172) (w 0x47c06780d10e5a 0x6c40e1820103a6 0x8243004085889a 0x69410c80d881a3))) (q (q (w 0x6f41738232823f 0x168408e8123000e 0x5b4336814f044e 0x68a003c14f00ee) (w 0x1c091c1cb026e 0x5cc14e802c800f 0x1a6c34a868f0ab6 0x1832016c6770cb2)) (q (w 0x18042ff85fd0efa 0x5641d2802d000e 0x48a003c1ff028e 0xd9427086a303f6) (w 0x19c33d41738972 0x43c34286810cfe 0x48c033c16900ee 0x43e0a38173036e))))))) (q (q (q (q (q (q (w 0x19bc1ed8423049d 0x19e433a86730ce2 0x51c25c810f02e7 0x18441ed860a821f) (w 0x43c0dbc22d0c12 0x43e25c814702e6 0x1a54347883b0ab5 0x12e408786770d36)) (q (w 0x7fc0ac8007015e 0x492003c147029e 0x137405f86570dd2 0xd942d6821f0522) (w 0x11402780a303b2 0x3441d281a5021a 0x1ec2b8404f8972 0x47c02780a38cb2))) (q (q (w 0x13e0d983a50176 0xdac34684230d11 0x2fe2d685590256 0x4740088043011d) (w 0x12b421186988087 0x138435586a308ba 0x64c0c386b7053a 0xdf438f40bf817e)) (q (w 0x19bc32e8423056a 0x193433a86730ce2 0x2c405180bf0cf2 0x6940d984b9009e) (w 0x21400386050402 0x19c33e4007810e 0x2540e6804f80ee 0x12e40b980bb036e)))) (q (q (q (w 0x19e0ac814f028e 0x7ec05fc13d0345 0x138436d86a3037a 0x1dc4100814f09be) (w 0x1a5c35b855c81a3 0xd941b4809b067e 0x5640a381b701a2 0x1e3a04dc7710402)) (q (w 0xf6c1d4833f053a 0x194c32885810a9e 0xb9c32b865b0caa 0x1dc410081590136) (w 0x2fe03b80be8137 0x26c33680d90c02 0x19c0438201029e 0x21c1008007010a))) (q (q (w 0x1f24057848680cf 0x156c01683db03aa 0x196434d86950d1e 0x51c0ac80670cee) (w 0x282016c0870402 0x73c08680430aaa 0x69405d820b012a 0x124025821c8087)) (q (w 0x47c086809d008a 0x19e0d981ad034a 0x16cc0478105008d 0x12c066409b823a) (w 0x43404e80450092 0x19c19886d10136 0x6cc0d681a5042e 0x7fc0d680430162))))) (q (q (q (q (w 0x4340e540438366 0xdf4390860102d2 0x19c433784230d42 0x36433c86750ce6) (w 0x10e0d681a50086 0x254066804b0175 0x27402281cf0132 0x18fc417860f021a)) (q (w 0x6b40ff81b30086 0x21c0428007005a 0x45c0c64007889a 0x15241178600805b) (w 0x1802021c60b0c0e 0x10c022c5fd05ce 0x183c10081470087 0x8040a78159005a))) (q (q (w 0x17c40a40678e5a 0x256105805f822e 0x27606c819d0c01 0x2c404d819d042d) (w 0x6b40d2809d012a 0x21403381b303fe 0x17c3078087000e 0x21c042806703fe)) (q (w 0x8da003c44d000e 0x1ab41008529028e 0x108c02c83db05d6 0x17542e085cb0ac2) (w 0x17442e785d30b9a 0x51c027812280cf 0x19c02c8201015a 0x28c00380b7010a)))) (q (q (q (w 0x2dc0768007016e 0x44c0b3404f800e 0x19c056802c80cf 0x17a033c0590402) (w 0x3b202fc02d029e 0x214396804f00ce 0x113400380b9016e 0x15240c08578800f)) (q (w 0x180c2fc85970c02 0x13e308860d0c16 0x4742d982e70fd1 0x77406c80470b42) (w 0x11e0e981df03b6 0x18042bc82e701d5 0x18242fe86110c16 0x7b40f8841a80cf))) (q (q (w 0x19e0e9804700ce 0x1f7c3c5820d090d 0x162c238853d0d8a 0x8fc34d867703aa) (w 0x1a6c34a868f07b6 0x19e0e980670cb2 0x15e417384230fd1 0x17f4308860d0c02)) (q (w 0x1c6a023c1d3008e 0x11a04ac1dd022e 0x19c04a860f04a2 0x214043844d0e5a) (w 0x1ab40794047800e 0xbac23685390d46 0x16cc008808f07b6 0x77400a85a1023a)))))) (q (q (q (q (q (w 0x952033c1d303b6 0x181c1ed83c10846 0x17f4308860d0c16 0x74c033809d8c12) (w 0x25423c40a18146 0x28407681db03ba 0x77423c40a18e5a 0x282051c5b703b6)) (q (w 0x1c02380b7089a 0x85c3004007810a 0x1e0148006808f 0x36203cc07902f9) (w 0x6940d688310136 0x2160a781530406 0x2c604a80670489 0x2163968153010a))) (q (q (w 0x6c406c809b105d 0x81410381dd034a 0x1e22042c0850ad2 0x474113853905ce) (w 0x4406c81bd105e 0x54c0ed80950dba 0x6cc1038203015a 0x216043872d010a)) (q (w 0x17c00886bd0029 0x53c41484b90dc2 0x6b407e8831028e 0x80c102879f034a) (w 0x1134396808503be 0x106a042c087000e 0x26e0a78153035a 0x12e40ac804f0c1d)))) (q (q (q (w 0x6e00d81f4809f 0x53c02781b30406 0x6cc023404f82b2 0x11e0278207034a) (w 0x80c027c1ed0835 0x53c0a980470136 0x81c0f882388173 0x11c05c8569040a)) (q (w 0x11e0038087010a 0x1b6c10181d30f99 0x1ab4198852300b2 0xfc21182eb0486) (w 0x17542e085cb0ac2 0x1d7c2e885cf0ba6 0x1af201fc007008e 0x23c00885a105d6))) (q (q (w 0x20c441480150dc2 0x80c02f81a5035a 0x2c40a78153028e 0x1c396803f02a6) (w 0x91c12c403f889a 0x1f0405180830622 0x11c2de85c90ba6 0x1c0d9820303a6)) (q (w 0xf6c31b82ca80bf 0x1cb41138095002a 0x54c00881d3028e 0x474226813103b6) (w 0x1b8402f8153048a 0x80c09881db0dba 0x46003803f0366 0x440ef80590405))))) (q (q (q (q (w 0x19a008c047000e 0x41c417844d012a 0x7740d981b10fe2 0x442b48205040e) (w 0x54c0504011800e 0x16dc226809b0406 0x6a00ac0070022 0x6cc101814f02b2)) (q (w 0x16dc0a78153009e 0x540d982030022 0xf4c04e4015800e 0x7d409a812d0e5a) (w 0x8e40f8860f03a6 0x6cc10285690022 0x11340038015040e 0x5605184f28023))) (q (q (w 0x540ad85690195 0x4b40a5401583ae 0x1e6410285b7026a 0x4400a80d702be) (w 0x1522003c449000e 0x1a008c6010d6e 0xcc05e4007889e 0xe6c1e383c901e2)) (q (w 0x109429084eb0e06 0xbac390845d0d76 0x6cc052856102d2 0x1f1c1ec812f034a) (w 0x1bc1be80cf0242 0x1b42e680410642 0x17442e381e10dca 0x6e2e985cf0752)))) (q (q (q (w 0x1f5c2a280b50c61 0x172c1d485c10b8a 0xce0a385d30b9e 0x59401980b70c61) (w 0x6c0f987f10402 0x1c0f085c10b96 0x6c4124401b889e 0x6c10282350406)) (q (w 0x6e224800703c2 0x6b407d80a70075 0x1dc085805d00da 0x1b943968163038a) (w 0x6c22481e10206 0x2fc037401b800e 0x1b940ff814f02a6 0xce003801b03c2))) (q (q (w 0x6c4190812f103d 0x1b9401982d70c0a 0x96a019c00703c2 0x7840f9802d02a6) (w 0x81411a806e805b 0x1cb401681e10066 0x1d62016c0070036 0xce081815b0e6e)) (q (w 0x6c01984490059 0x6e00381e10dca 0x10c307402d8b6e 0xfe0f786048077) (w 0x11e01d841b028e 0x13e06f82c3027d 0x15b40218047028e 0x183c07681b3016a)))))))) (q (q (q (q (q (q (q (w 0x13e0a9804e8087 0x10c02cc0b701d9 0x10e016801b000e 0x117202fc01b01d9) (w 0x12ec35184250356 0x441d4829d09c2 0x152402280ef0292 0x180c2cb86070c02)) (q (w 0xec307860d0c16 0x10c0f98081008e 0x6c02f80b5000e 0x4400d80588023) (w 0x15ac20d40118892 0x1c008810b0daa 0x46227802d0036 0xf8c09380e300a9))) (q (q (w 0x1be40278037003e 0xcc39681b101be 0xfc2248811002a 0xb40ad87370722) (w 0x1134003801b0022 0x4619f8026800f 0x16e200ac0df006d 0x442bd401b800e)) (q (w 0x166c313862d0c52 0x722008c6130c3e 0x1e0430b401f83ce 0x93411285090976) (w 0x108c382837d0d5e 0x17da013c3a907b6 0x9c312402d800e 0x9e311862d0c52)))) (q (q (q (w 0x1fe403880910c65 0x18540088027022e 0x1c31385b90e5a 0xb422480070b0a) (w 0x73c0f4819a8023 0xce03d8618804f 0xee0e8805d1039 0x24430d84750af5)) (q (w 0xca01fc03b012e 0xce0038567089e 0x18941b2837d01b5 0x15ec30d83d70672) (w 0x9c0498099007a 0x45431080dd01be 0x1243eb854a8087 0x10c01b8145028e))) (q (q (w 0x37c01f4037822a 0x5d422781a30c32 0x6bc31180370b3a 0x534009859c806f) (w 0xdc019401383d6 0x161400386230752 0xce39680070c52 0xb9c01bc44f0c31)) (q (w 0x6c2248032807f 0x189c00385f70022 0x4440cd4011800e 0x5d40624027804e) (w 0x742019c1cf039a 0x185a021c11702ea 0x116312861b09fa 0x4600380110c55))))) (q (q (q (q (w 0x18642bd82e708e9 0x112400380478c52 0x411481a88093 0x1fc03e82dd06ca) (w 0x188c314861905ce 0x1334309861f0b36 0x146424440018d8a 0x415a837d0c5a)) (q (w 0x18a430c86250026 0xbc00385b90c46 0x55c0a040018892 0x8c1c9800d0b72) (w 0x46c1e987331006 0x4400380490002 0x186a000c4490e5a 0x113c000800d800e))) (q (q (w 0xd9411884de8003 0x18b401f82b50846 0xcdc31486190c4a 0x11a017c0070c5a) (w 0x6c01780070026 0x8440634013889e 0x10c08b81d107ae 0x1cb400d8013005f)) (q (w 0xb400684490002 0x360ab80148003 0x4e0ab80df027d 0x1fd200ac0c10065) (w 0x103c00985170212 0xcac158881b049a 0xcc41af81e703c6 0x74c3f485350af6)))) (q (q (q (w 0xdf43a585b9002a 0x188c00886290c4a 0x97c2734033800e 0x16e4017c043005e) (w 0x1cb40008033089e 0x161400386290846 0x222019c0070c5a 0xa840c1403f88ee)) (q (w 0x65415c82630446 0x167401f83290656 0x188440d8157001a 0x794227802f0e96) (w 0xcc00d8737002a 0x400880070e96 0x232000c02d0e5a 0x2006c23d0482))) (q (q (w 0x11c30d40018892 0x25c04c859c8023 0x4622780108037 0x4003859d0126) (w 0x2440038010805f 0x1c00d8001005e 0x6224802d0002 0xc0c18082710ec5)) (q (w 0x9cc13586e28023 0xafc0fe83a08037 0x131c140402d83c2 0x6ec408402f89aa) (w 0xbc0224033837e 0x8ac1e1825304f2 0x1ec2b3402f862e 0x1134200403f835e)))))) (q (q (q (q (q (w 0xfe01f8618808f 0x55431382950a95 0x189408b825b0026 0x17dc140827f04a6) (w 0x2aa024c5d90b72 0x1344022850100c6 0xad418b80490986 0x16e406f84490c52)) (q (w 0x11c13c85f70bb2 0xa32022c5d90c32 0x5d40d140498d4e 0x57407b804f8b3a) (w 0x17dc2ec85b901be 0x13e029804e80ab 0xc5c2ec80df0092 0x11430b8055022a))) (q (q (w 0x16611285b90bee 0x16e408a804f0bb1 0x144c1cc404f8bee 0x110c0b4862b082a) (w 0x188c313837d0346 0x13c0a1844d02ae 0x15408b862500b2 0x18a415a80450c2e)) (q (w 0x17642dc80df0892 0xe62022c6190bee 0x93431383cd09da 0x14c070823b02ae) (w 0x5d40e380c70c56 0x11340d184430c46 0x176406f86150c42 0x16e42fb81150212)))) (q (q (q (w 0x13c1be8622809f 0x11243148225089a 0x13e022861b0bb2 0x14c07080ff0049) (w 0x13c0d18175018e 0x176406f86250c2a 0x962dc85f7022a 0x68c0ba81c70425)) (q (w 0x37c2248115004a 0x186c2fb85d90b72 0x13bc1254025808a 0xdf40aa83990a96) (w 0x110c311813f0c56 0x189c30b8047089a 0x1894012801300aa 0x16e406f84490c52))) (q (q (w 0xf4a012c6190bb2 0x140c1fd83d90a02 0x152c14a827f0dd2 0x5543138617008e) (w 0x96c0098055028e 0x16e42fb8025022e 0x4e2ec844f0bb2 0x206a012c1e50371)) (q (w 0x17dc0118093003e 0x17dc01281ca803f 0x264030861a8047 0x72c0e8862b03a6) (w 0x1864221857b0c5a 0x17dc227801f0046 0x9615a8036803f 0x9420a84d3063d))))) (q (q (q (q (w 0xf5c312837d04a6 0x188c04c803d0c36 0x7c0b4844d0e5a 0x16e42fb81150c52) (w 0x16c201bc5d90026 0x188c1be802501a6 0x1d0a012c5d9089a 0x9430d844f0072)) (q (w 0x7dc09a81190c4a 0x8400a862d0af6 0xc30a8037004e 0x7c03b81690016) (w 0x17642dc81150c52 0x11242fb80130c42 0xad401740038bb2 0x113c05586190c4a))) (q (q (w 0x39c311800b8e5a 0x9e42ec85b90bee 0x112431483170006 0x18a2010c5d90346) (w 0x188c01081770016 0x16e42fb8317089a 0x2e00182790bb2 0x92c31280730c59)) (q (w 0x189c1e98321052a 0x4c40a881330a96 0x51409f804b028e 0x1dc0638619103a) (w 0x113c221816d02ea 0x4c30a86210346 0x1cb431185f70006 0x862ec85b9089a)))) (q (q (q (w 0x18ac03c80690c4d 0x43409b81d30c4a 0x5402184430c5a 0x5d404b803b03a2) (w 0x8406e80e50b3a 0xc00986150c52 0x188c2fb800b0c36 0x11242ec85b9089a)) (q (w 0x68400f40038bb2 0x176400984490c52 0x45430b8051028a 0x2e00185b90bee) (w 0x5d406381a102b9 0x186c030857a802b 0x18b404b809103a6 0x7440e580e50186))) (q (q (w 0x4c00a81a30046 0x113c30c80030c2e 0x112431484430c56 0x18542fb85b90016) (w 0xae43a040158bb2 0x12414585fb0d9e 0x187412684f7044a 0x4ec06180010e52)) (q (w 0xdf40d180dd01ca 0x45c086862500ee 0x18ac31480150212 0x2c22784430892) (w 0xc30b844d0c46 0x17dc30a86210026 0xfa000c5d90b72 0x62ec8001089e))))))) (q (q (q (q (q (q (w 0x2052001c8270f7d 0x2e08681dd029e 0xa743c5880707f5 0x1bfc05b80008027) (w 0xda424784e2802b 0x154c339401f80b6 0x110c003402182c2 0x8e02886d2800f)) (q (w 0x1eac04580a700ad 0x702012c1e1014a 0x6bc019803101f2 0x78409b81170402) (w 0x941eb82be804f 0x2054405818b0546 0xa401380a500ca 0x40b8800b03c2))) (q (q (w 0x5140328022804f 0x5ac0c7402382ba 0x1e52017c69f0512 0xbc110863d04da) (w 0x50c3f9818b039a 0x7840058117057e 0xc40da8040805f 0x4e410081af0066)) (q (w 0x9c0118117005e 0x1bfc0f085e90052 0x16d400081710016 0x1c2ef85dd0bae) (w 0x84414640238002 0x3544164027841e 0xce1c9812e8063 0x201bc1eb0f59)))) (q (q (q (w 0xe62f780298052 0x4201dc0750045 0x1b940cf401186da 0x1d340b8403d83c2) (w 0xfe00080070bae 0x10e000800702e1 0x16d2022c0070bad 0x1e341f84047800e)) (q (w 0x12e00380008093 0x1600281990f5d 0x1bf2027c8370bd9 0x94054405183b6) (w 0x1c08b82610f7e 0x140c26e8012804b 0x13602682be8027 0xdfc223800702f1))) (q (q (w 0x78410084630016 0x2c00380088017 0x144218883c8013 0x56c0a9814f007a) (w 0x982004c1e10012 0x92005c2150422 0xa8c402405183c2 0x45c0e58537006a)) (q (w 0x1f242a3403583c2 0x1794172803900a7 0x141a480bb011a 0x31c07486b50032) (w 0x2c028872d006a 0x29c0e580650312 0xafc1ec8537022e 0x78400380c90e9a))))) (q (q (q (q (w 0x7fc0ac81470012 0x56c0a9803d0152 0x1f2409481aa800b 0x151c2d680f5003e) (w 0x6142c985e70be6 0x1c01180390bca 0x1c05d80810db2 0x1792005c331014e)) (q (w 0xf6436c803900a6 0x1c010800b0c7a 0x2a40bf8159028e 0x62c0e684330842) (w 0xf4002815b03c2 0x2a4003817b02a6 0x2e0a9803d02b6 0x7843728027005d))) (q (q (w 0x1ddc09c81370016 0x56c0a9803d000a 0x118c1bf8178800b 0x7840028201000e) (w 0x140868030800b 0x1602380070012 0x234006801d0055 0xe54007400985c6)) (q (w 0x400385f28017 0x3e2208004801b 0x1a7200cc40d0e59 0x10340d3401d881a) (w 0x862068040803f 0xa008c40d0021 0x10343df4003881a 0x962068024804f)))) (q (q (q (w 0x1c24015c40d0099 0x5640f082d702de 0xa42da80010176 0x10c035836f0bba) (w 0xc63ba85ec805f 0x16d41a7801b0bc6 0x17a4021802f05fe 0x137436480230bba)) (q (w 0xcc41b785e506ca 0xc2017c06b05ca 0x175c01185b50036 0xbf41a785e30662) (w 0x137436485dd0bd2 0xcc41b785e506ca 0x200dc6ff05ca 0x175c00d8005800a))) (q (q (w 0x78404f801e8037 0x1ed42da801f8002 0x6e0b885d70036 0x162eb800502e1) (w 0xb5c0a3824f05d9 0x108400e83d90322 0xe4000803f0c7a 0x17cc002802f02e2)) (q (w 0x6e17285d70036 0x1ed404f8033004d 0x7e200ec1e10c7a 0x2cc2ec40278436) (w 0x5e41ac801106ee 0x5c2fa85e90bba 0x17aa008c0150036 0x112c0024015800e)))))) (q (q (q (q (w 0x12ec210802c802f 0xec17f83a9004a 0x16d401480390002 0x5c2f58019000a) (w 0x17a42ee82e50be6 0x175c0f580110bca 0xbf400240178036 0x17a42ee8171002e)) (q (w 0x740578026802f 0x175c021800106ba 0x5c008801b0dfe 0x1c00240118b6a) (w 0x12c01c40178002 0x103c15880088037 0x4c0cb80bb0a22 0x2c2a38485006e))) (q (q (w 0x51c0ac81530842 0x1ac2b682d7057e 0x9402780110036 0x1c01481e10032) (w 0xd8c02380430896 0xac0c8801e8013 0x1c001810d057e 0xe02181e10052)) (q (w 0x242f280490201 0x6401280030ada 0x10c0f080110896 0x175c0238029000e) (w 0x3c0214009800e 0x1c0c41f400b808a 0x1ddc1fe81090a06 0xb5c01082bf028e)))) (q (q (w 0xc2f6804f015a 0x6400a80250752 0x10c0f080290046 0x1c2f1803b0036) (w 0x114023800d0012 0xe00b844b0016 0xc00387270009 0x2)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h13 h15 h16 h31 h95 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u11 := (R (R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47) u143 143)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1654 u95 95) u128 128),Z2901,(R Z4056 u29 29)⟩,⟨Z565,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3317,Z4148⟩,⟨(R u82 Z1009 82),Z2254,Z3823,(R u82 Z1009 82)⟩,⟨(R u18 Z1306 18),Z2537,Z3950,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1740 98),Z2965,(R Z4072 u32 32)⟩,⟨Z691,Z2040,Z3496,Z691⟩,⟨Z1076,Z2309,Z3858,Z1076⟩,⟨(R u123 Z1382 123),(R u123 Z2635 123),Z3996,(R u123 Z1382 123)⟩⟩,⟨⟨Z249,(R u98 Z1829 98),(R u127 (R u123 Z3050 123) 127),Z4102⟩,⟨(R u18 (R u1 Z840 1) 18),Z2109,Z3680,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2348,Z3881,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1444,Z2699,(R Z4023 u23 23),Z1444⟩⟩,⟨⟨(R u65 Z437 65),Z1900,(R Z3123 u128 128),Z4126⟩,⟨Z949,(R u123 Z2204 123),Z3760,Z949⟩,⟨Z1225,Z2380,(R Z3922 u23 23),Z1225⟩,⟨Z1530,Z2768,(R Z4039 u27 27),Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),(R Z4060 u29 29)⟩,⟨(R Z612 u75 75),(R (R Z2008 u111 111) u119 119),Z3333,Z4155⟩,⟨Z1023,Z2258,Z3829,Z1023⟩,⟨(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),Z3957,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1754,Z2977,(R Z4076 u32 32)⟩,⟨Z718,Z2047,Z3546,Z718⟩,⟨(R u18 Z1095 18),(R (R Z2325 u111 111) u125 125),Z3862,(R u18 Z1095 18)⟩,⟨Z1414,Z2652,Z4006,Z1414⟩⟩,⟨⟨Z329,(R u98 Z1840 98),(R u127 (R u123 Z3057 123) 127),Z4110⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2137 34),Z3716,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1198,Z2358,(R Z3902 u29 29),Z1198⟩,⟨(R Z1494 u95 95),(R (R Z2722 u55 55) u61 61),(R Z4027 u23 23),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1932 98),Z3197,Z4131⟩,⟨Z962,Z2230,Z3774,Z962⟩,⟨Z1235,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3927,Z1235⟩,⟨Z1535,Z2793,(R Z4043 u27 27),Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2934 u59 59) u61 61),(R Z4064 u29 29)⟩,⟨Z650,Z2019,Z3399,Z4161⟩,⟨Z1057,Z2267,Z3833,Z1057⟩,⟨(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),(R Z3982 u23 23),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z201 1),Z1791,Z2998,Z4084⟩,⟨Z817,Z2064,Z3602,Z817⟩,⟨(R u82 Z1113 82),Z2329,Z3868,(R u82 Z1113 82)⟩,⟨Z1425,Z2671,Z4014,Z1425⟩⟩,⟨⟨Z342,Z1860,(R u123 Z3068 123),Z4118⟩,⟨(R u82 Z907 82),(R u98 Z2152 98),Z3735,(R u82 Z907 82)⟩,⟨Z1212,Z2364,Z3908,Z1212⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z4031 u23 23),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z471,(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),Z4136⟩,⟨(R u18 Z971 18),Z2239,Z3789,(R u18 Z971 18)⟩,⟨Z1267,Z2476,Z3938,Z1267⟩,⟨Z1540,Z2802,(R Z4047 u27 27),Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1731 98),(R u123 Z2942 123),(R Z4068 u32 32)⟩,⟨Z664,Z2028,Z3489,Z4165⟩,⟨Z1065,(R (R Z2297 u47 47) u61 61),Z3840,Z1065⟩,⟨Z1337,(R (R Z2615 u55 55) u59 59),(R Z3986 u29 29),Z1337⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1811 34),Z3015,Z4094⟩,⟨Z823,Z2097,Z3632,Z823⟩,⟨Z1158,Z2333,Z3876,Z1158⟩,⟨Z1432,Z2691,(R (R Z4019 u23 23) u32 32),Z1432⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z1886,(R (R Z3093 u59 59) u64 64),Z4122⟩,⟨(R u82 Z914 82),(R u98 Z2163 98),Z3741,(R u82 Z914 82)⟩,⟨Z1216,Z2371,Z3915,Z1216⟩,⟨(R (R Z1521 u29 29) u32 32),Z2753,(R (R Z4035 u27 27) u32 32),(R (R Z1521 u29 29) u32 32)⟩⟩,⟨⟨(R u15 (R u11 Z517 11) 15),Z1958,(R (R Z3224 u125 125) u128 128),Z4140⟩,⟨(R u82 Z998 82),Z2243,Z3805,(R u82 Z998 82)⟩,⟨Z1280,(R (R Z2486 u111 111) u128 128),(R Z3945 u29 29),Z1280⟩,⟨Z1643,(R (R Z2881 u55 55) u64 64),(R Z4051 u29 29),Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1655 u95 95) u128 128),Z2904,(R Z4057 u29 29)⟩,⟨(R u11 Z574 11),Z1988,Z3325,Z4150⟩,⟨(R u82 Z1011 82),Z2255,Z3826,(R u82 Z1011 82)⟩,⟨(R u18 Z1308 18),Z2538,Z3951,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R Z1745 u66 66) 98),Z2966,(R Z4073 u32 32)⟩,⟨(R (R Z694 u13 13) u16 16),Z2042,Z3517,(R (R Z694 u13 13) u16 16)⟩,⟨(R u18 Z1082 18),Z2311,Z3859,(R u18 Z1082 18)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2636,Z3997,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z261,(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),Z4103⟩,⟨(R u82 (R u65 Z859 65) 82),Z2114,Z3682,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2349,Z3896,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1478,Z2700,(R Z4024 u23 23),Z1478⟩⟩,⟨⟨(R u65 Z440 65),Z1901,Z3177,Z4128⟩,⟨Z950,(R (R Z2218 u75 75) u111 111),Z3761,Z950⟩,⟨Z1226,Z2435,(R Z3923 u27 27),Z1226⟩,⟨Z1532,Z2781,(R Z4040 u27 27),Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4061 u29 29)⟩,⟨(R Z614 u75 75),(R (R Z2009 u111 111) u119 119),Z3335,Z4156⟩,⟨(R (R Z1044 u23 23) u29 29),Z2261,Z3830,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3959,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1763,Z2978,(R Z4077 u32 32)⟩,⟨Z720,Z2051,Z3553,Z720⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3863,(R u82 Z1103 82)⟩,⟨(R (R Z1415 u27 27) u32 32),Z2653,Z4008,(R (R Z1415 u27 27) u32 32)⟩⟩,⟨⟨Z332,(R u98 Z1841 98),(R u127 (R u123 Z3061 123) 127),Z4111⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2145 98),Z3718,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1201,Z2361,(R Z3903 u32 32),Z1201⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z4028 u23 23),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z455 u75 75),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4132⟩,⟨Z966,Z2233,Z3784,Z966⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2461 u16 16) u64 64),Z3929,(R (R Z1256 u27 27) u29 29)⟩,⟨Z1536,Z2794,(R Z4044 u27 27),Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2935 u59 59) u61 61),(R Z4065 u32 32)⟩,⟨Z652,Z2020,Z3439,Z4162⟩,⟨Z1058,Z2273,Z3835,Z1058⟩,⟨(R u82 Z1331 82),(R u98 (R u82 Z2586 82) 98),(R Z3983 u27 27),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1796,Z3004,Z4086⟩,⟨Z819,Z2074,Z3603,Z819⟩,⟨(R u82 Z1115 82),Z2330,Z3873,(R u82 Z1115 82)⟩,⟨Z1426,Z2678,Z4016,Z1426⟩⟩,⟨⟨Z345,Z1866,Z3071,Z4119⟩,⟨(R u82 Z909 82),(R u98 Z2154 98),Z3737,(R u82 Z909 82)⟩,⟨Z1213,Z2365,Z3909,Z1213⟩,⟨Z1500,(R (R Z2748 u119 119) u125 125),(R Z4032 u23 23),Z1500⟩⟩,⟨⟨Z472,(R u98 Z1948 98),Z3220,Z4137⟩,⟨(R u18 Z983 18),Z2240,Z3800,(R u18 Z983 18)⟩,⟨Z1268,(R (R Z2482 u111 111) u128 128),Z3942,Z1268⟩,⟨Z1541,Z2804,(R Z4048 u27 27),Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1735 98),(R u123 Z2953 123),(R Z4069 u32 32)⟩,⟨(R Z666 u79 79),Z2030,Z3491,Z4167⟩,⟨Z1069,(R (R (R Z2299 u13 13) u47 47) u61 61),Z3841,Z1069⟩,⟨Z1369,(R (R Z2616 u55 55) u59 59),(R Z3987 u32 32),Z1369⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z3017,Z4096⟩,⟨(R Z825 u79 79),Z2100,Z3639,(R Z825 u79 79)⟩,⟨Z1167,Z2339,Z3877,Z1167⟩,⟨Z1433,Z2692,(R Z4020 u23 23),Z1433⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1892,(R (R Z3094 u59 59) u64 64),Z4123⟩,⟨(R u82 (R Z916 u66 66) 82),Z2170,Z3756,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2374,Z3916,Z1217⟩,⟨Z1527,Z2755,(R Z4036 u27 27),Z1527⟩⟩,⟨⟨(R u15 (R u11 Z519 11) 15),(R (R Z1979 u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4142⟩,⟨(R u82 Z1000 82),Z2250,Z3806,(R u82 Z1000 82)⟩,⟨Z1285,Z2488,(R Z3946 u32 32),Z1285⟩,⟨Z1644,(R (R Z2883 u55 55) u64 64),(R Z4052 u29 29),Z1644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1656 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),(R Z4058 u29 29)⟩,⟨(R Z591 u16 16),(R (R Z2005 u111 111) u119 119),Z3327,Z4152⟩,⟨(R u82 Z1012 82),Z2256,Z3827,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2539,Z3952,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z139 u75 75),Z1746,Z2969,(R Z4074 u32 32)⟩,⟨(R (R Z695 u13 13) u16 16),Z2043,Z3524,(R (R Z695 u13 13) u16 16)⟩,⟨(R u18 Z1087 18),Z2320,Z3860,(R u18 Z1087 18)⟩,⟨Z1394,(R Z2643 u119 119),Z3998,Z1394⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),Z4104⟩,⟨(R u82 (R u65 Z862 65) 82),Z2115,Z3683,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2356,(R Z3900 u23 23),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1481,Z2706,(R Z4025 u23 23),Z1481⟩⟩,⟨⟨(R u65 Z449 65),Z1903,Z3195,Z4129⟩,⟨Z960,Z2223,Z3762,Z960⟩,⟨Z1228,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3924 u29 29),Z1228⟩,⟨Z1533,Z2783,(R Z4041 u27 27),Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1669 1) 34),Z2912,(R Z4062 u29 29)⟩,⟨(R Z615 u75 75),(R (R Z2010 u111 111) u119 119),Z3341,Z4157⟩,⟨Z1051,Z2262,Z3831,Z1051⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3960,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1779,Z2989,(R Z4078 u32 32)⟩,⟨Z722,Z2054,Z3582,Z722⟩,⟨(R u82 Z1107 82),(R Z2327 u125 125),Z3864,(R u82 Z1107 82)⟩,⟨Z1421,Z2664,Z4010,Z1421⟩⟩,⟨⟨Z333,Z1852,(R u127 (R u123 Z3062 123) 127),Z4115⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),Z3722,(R u82 Z902 82)⟩,⟨(R (R Z1203 u23 23) u32 32),Z2362,Z3906,(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z4029 u23 23),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z459,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z4134⟩,⟨Z967,Z2235,Z3786,Z967⟩,⟨Z1262,Z2472,Z3931,Z1262⟩,⟨Z1538,Z2795,(R Z4045 u27 27),Z1538⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1695 65) 98),(R (R Z2938 u59 59) u61 61),(R Z4066 u32 32)⟩,⟨Z654,Z2021,Z3458,Z4163⟩,⟨Z1063,Z2275,Z3837,Z1063⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2587 82) 98),(R Z3984 u27 27),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1799,Z3012,Z4090⟩,⟨Z820,Z2076,Z3613,Z820⟩,⟨(R u82 Z1120 82),Z2331,Z3874,(R u82 Z1120 82)⟩,⟨Z1427,Z2679,(R (R Z4017 u23 23) u27 27),Z1427⟩⟩,⟨⟨(R Z348 u79 79),Z1875,Z3085,Z4120⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3738,(R u82 Z910 82)⟩,⟨Z1214,Z2367,Z3911,Z1214⟩,⟨Z1519,(R (R Z2750 u119 119) u125 125),(R Z4033 u23 23),Z1519⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z1949 98),Z3222,Z4138⟩,⟨(R u18 Z985 18),Z2241,Z3801,(R u18 Z985 18)⟩,⟨Z1273,(R (R Z2484 u111 111) u128 128),(R Z3943 u23 23),Z1273⟩,⟨Z1551,Z2805,(R Z4049 u27 27),Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1736 98),(R u123 Z2954 123),(R Z4070 u32 32)⟩,⟨Z671,Z2031,Z3493,Z671⟩,⟨Z1072,(R (R (R Z2300 u13 13) u47 47) u61 61),Z3848,Z1072⟩,⟨(R u123 Z1371 123),(R (R Z2620 u55 55) u59 59),(R Z3988 u32 32),(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),(R u127 (R u123 Z3045 123) 127),Z4098⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3641,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),Z2343,Z3878,(R Z1176 u95 95)⟩,⟨Z1437,Z2696,(R Z4021 u23 23),Z1437⟩⟩,⟨⟨Z388,Z1894,(R (R Z3096 u59 59) u64 64),Z4124⟩,⟨Z917,(R (R Z2191 u47 47) u59 59),Z3758,Z917⟩,⟨Z1222,Z2375,Z3917,Z1222⟩,⟨Z1528,Z2762,(R Z4037 u27 27),Z1528⟩⟩,⟨⟨(R u15 (R u11 Z525 11) 15),(R (R (R Z1982 u7 7) u47 47) u55 55),(R (R Z3226 u125 125) u128 128),Z4144⟩,⟨(R u82 Z1007 82),Z2252,Z3808,(R u82 Z1007 82)⟩,⟨Z1286,Z2499,Z3948,Z1286⟩,⟨Z1646,(R (R Z2884 u55 55) u64 64),(R Z4054 u29 29),Z1646⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1657 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),(R Z4059 u29 29)⟩,⟨Z610,(R Z2006 u111 111),Z3328,Z4153⟩,⟨Z1021,Z2257,Z3828,Z1021⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3954,(R u82 Z1319 82)⟩⟩,⟨⟨Z159,Z1752,Z2972,(R Z4075 u32 32)⟩,⟨Z701,Z2045,Z3525,Z701⟩,⟨(R u18 Z1093 18),(R (R Z2323 u111 111) u125 125),Z3861,(R u18 Z1093 18)⟩,⟨Z1410,Z2647,Z4000,Z1410⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1839 98),(R u127 (R u123 Z3056 123) 127),Z4105⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2126 34),Z3684,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2357,(R Z3901 u27 27),Z1182⟩,⟨Z1490,(R (R Z2721 u55 55) u61 61),(R Z4026 u23 23),Z1490⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1912 34),Z3196,Z4130⟩,⟨Z961,Z2229,Z3763,Z961⟩,⟨Z1231,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3925 u32 32),Z1231⟩,⟨Z1534,Z2788,(R Z4042 u27 27),Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2933 u59 59) u61 61),(R Z4063 u29 29)⟩,⟨(R Z616 u75 75),Z2011,Z3395,Z4160⟩,⟨Z1053,Z2266,Z3832,Z1053⟩,⟨(R u82 Z1328 82),(R u98 (R u82 Z2577 82) 98),(R Z3981 u23 23),(R u82 Z1328 82)⟩⟩,⟨⟨Z194,Z1790,Z2997,Z4083⟩,⟨Z815,Z2056,Z3601,Z815⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3866,(R u82 Z1109 82)⟩,⟨Z1423,Z2665,Z4012,Z1423⟩⟩,⟨⟨Z336,Z1855,(R u127 (R u123 Z3063 123) 127),Z4117⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3733,(R u82 Z906 82)⟩,⟨Z1210,Z2363,Z3907,Z1210⟩,⟨(R (R Z1497 u95 95) u125 125),Z2736,(R Z4030 u23 23),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z460,(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),Z4135⟩,⟨Z970,Z2236,Z3787,Z970⟩,⟨Z1264,Z2474,Z3933,Z1264⟩,⟨Z1539,Z2801,(R Z4046 u27 27),Z1539⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R Z1729 u2 2) 34),(R u123 Z2941 123),(R Z4067 u32 32)⟩,⟨Z663,Z2027,Z3488,Z4164⟩,⟨Z1064,Z2276,Z3839,Z1064⟩,⟨(R u82 Z1334 82),Z2597,(R Z3985 u29 29),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1802 34),Z3013,Z4092⟩,⟨Z822,Z2094,Z3620,Z822⟩,⟨Z1156,Z2332,Z3875,Z1156⟩,⟨Z1428,Z2680,(R (R Z4018 u23 23) u29 29),Z1428⟩⟩,⟨⟨Z353,Z1880,(R (R Z3092 u59 59) u64 64),Z4121⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),Z3739,(R u82 Z912 82)⟩,⟨Z1215,Z2369,Z3914,Z1215⟩,⟨Z1520,(R (R Z2752 u119 119) u125 125),(R (R Z4034 u27 27) u29 29),Z1520⟩⟩,⟨⟨(R u15 (R u11 Z513 11) 15),(R u98 Z1950 98),Z3223,Z4139⟩,⟨(R u82 Z997 82),Z2242,Z3803,(R u82 Z997 82)⟩,⟨Z1274,(R (R Z2485 u111 111) u128 128),(R Z3944 u27 27),Z1274⟩,⟨Z1552,(R (R Z2880 u55 55) u64 64),(R (R Z4050 u29 29) u32 32),Z1552⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),(R Z2963 u125 125),(R Z4071 u32 32)⟩,⟨Z690,Z2039,Z3495,Z690⟩,⟨Z1074,(R (R (R Z2302 u13 13) u47 47) u61 61),Z3854,Z1074⟩,⟨(R u123 Z1376 123),(R u123 Z2629 123),Z3992,(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R u127 (R u123 Z3049 123) 127),Z4100⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,Z3661,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2345,Z3879,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1438,Z2697,(R Z4022 u23 23),Z1438⟩⟩,⟨⟨Z402,Z1898,(R u123 Z3100 123),Z4125⟩,⟨Z948,(R u123 Z2199 123),Z3759,Z948⟩,⟨Z1223,Z2377,Z3921,Z1223⟩,⟨Z1529,Z2767,(R Z4038 u27 27),Z1529⟩⟩,⟨⟨(R u15 (R u11 Z530 11) 15),(R (R (R Z1983 u7 7) u47 47) u55 55),(R (R Z3227 u125 125) u128 128),Z4146⟩,⟨(R u82 Z1008 82),Z2253,Z3809,(R u82 Z1008 82)⟩,⟨Z1288,Z2511,Z3949,Z1288⟩,⟨Z1649,Z2897,(R Z4055 u29 29),Z1649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
